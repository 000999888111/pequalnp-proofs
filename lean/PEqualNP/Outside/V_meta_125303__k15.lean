import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

/- SPDX-License-Identifier: Apache-2.0
   Adapted from PEqualNP/Outside/V_meta_125399__k14.lean (bose317), Apache-2.0.
   Compact completion covers follow bose317's V_meta_125443__k15.lean.
   The projection/extension certificate below is generated independently. -/
namespace PEqualNP.Outside.V_meta_125303__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def vbi : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => vbi k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, vbi k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, vbi k (insert z av))
def vai : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => vai u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, vai u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, vai u (insert z av0) av)
def vgn (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def vbc (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, vgn bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vm : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', vbc bop uop s z s' ∧ vm zs s'
variable {bop uop goal}
theorem vcb {k n : ℕ} {av : Finset α} (h : vbi bop uop goal k av) (hle : k ≤ n) :
    vbi bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem vb3 {k : ℕ} {av1 av2 : Finset α} (h : vbi bop uop goal k av1) (hsub : av1 ⊆ av2) :
    vbi bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem va6 {u : ℕ} {av0 av1 av2 : Finset α}
    (h : vai bop uop u av0 av1) (hsub : av2 ⊆ av1) : vai bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vd2 {u m : ℕ} {av0 av : Finset α}
    (hr : vai bop uop u av0 av) (hb : vbi bop uop goal m av) :
    vbi bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using vb3 hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vcd {u : ℕ} {av0 av : Finset α} (h : vai bop uop u av0 av) :
    vai bop uop (u + 1) av0 av := Or.inl h
theorem vcu {u : ℕ} {av0 av : Finset α} (h : vai bop uop u av0 av)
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
theorem vcv {u : ℕ} {av0 av : Finset α} (h : vai bop uop u av0 av)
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
    (hr : vai bop uop u av0 s) (hs : vbc bop uop s z s') :
    vai bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact va6 (vcu hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact va6 (vcv hr ha hz) (Finset.insert_subset_insert z hsub)
theorem vdm {k : ℕ} {av : Finset α} (h : vbi bop uop goal k av) :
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
    vbi bop uop goal zs.length s := by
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
theorem v8 {zs : List α} {s : Finset α} (h : vm bop uop goal zs s) :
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
theorem vbv (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : vm bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := v8 htl; rw [Finset.card_insert_of_notMem hzr] at ht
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
def vdr (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, vgn bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vbd : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', vdr bop uop ls s z s' ∧ vbd z zs s'
variable {bop uop goal}
theorem vp {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : vbd bop uop goal ls zs s) :
    vm bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : vbc bop uop s0 z1 s1) (h2 : vbc bop uop s1 z2 s2)
    (hnot : ¬ vdr bop uop z1 s1 z2 s2) :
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
def vef : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ vef xs ys)
  | _, _ => False
lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : vef xs ys) :
    vef (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ vef ys xs := by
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
  | z :: zs, s0, s => ∃ sm, vbc bop uop s0 z sm ∧ v3 bop uop zs sm s
lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : v3 bop uop p s0 s1) (h2 : v3 bop uop q s1 s2) :
    v3 bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : v3 bop uop p s0 s1) (h2 : vbc bop uop s1 z s2) :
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
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, vm bop uop goal ys s') → ¬ vef ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      v3 bop uop pfx s0 s →
      vm bop uop goal sfx s →
      vbd bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : vdr bop uop (pfx.getLastD 0) s z2 s_next := by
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
        have hsplit : ∃ s_prev, v3 bop uop prev_rev.reverse s0 s_prev ∧ vbc bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, v3 bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, v3 bop uop L s_cur s_prev ∧ vbc bop uop s_prev z1 s := by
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
              change ∃ sm, vbc bop uop s_cur u sm ∧ v3 bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : vai bop uop prev_rev.reverse.length av0 s' :=
            va6 (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : vm bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : vbi bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : vbi bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            vd2 hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := vdm hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : vm bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : vef ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : v3 bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩
theorem vdo {k : ℕ} {av0 : Finset ℕ} (h : vbi bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, vbd bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := vdm h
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
lemma vgl {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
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
lemma vep (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl
def vf (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma vdb (x l : ℕ) : vf x l = (x / 64 ^ l) % 64 := by
  unfold vf
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma vx (x : ℕ) : vf x 0 = x % 64 := by rw [vdb]; simp
lemma vw (x l : ℕ) : vf x (l + 1) = vf (x / 64) l := by
  rw [vdb, vdb, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma vat (x y l : ℕ) : vf (x &&& y) l = vf x l &&& vf y l := by
  unfold vf
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vbu (x y l : ℕ) : vf (x ||| y) l = vf x l ||| vf y l := by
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
def vk : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * vk L
def v2 (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * v2 K rest
lemma vae : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& vk L = vk L ↔ ∀ l < L, 32 ≤ vf x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [vk]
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
    unfold vk
    have hm : (32 + 64 * vk L) % 64 = 32 := by omega
    have hd : (32 + 64 * vk L) / 64 = vk L := by omega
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
lemma vbk (K : ℕ) (lanes : List (ℕ × ℕ))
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
lemma vag {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx
lemma vf5 {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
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
lemma vaw {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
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
lemma vgh (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma vr (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma v4 (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma vbf {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma vau {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma vce {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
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
      · rw [v4] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, vau (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, vau (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma vcf {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : vq M' av (a &&& M')) (hz : z ∈ uopM M a) :
    vq M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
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
def vg (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma vv (M' w : ℕ) : vg M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold vg; simp
theorem vaj {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      vm (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, vq M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => vg M' w = true)).card ≤ zs.length ∧
        vbi (bopM M') (uopM M') (target &&& M') m av := by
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
        · rw [v4]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : vg M' a = true ∨ vg M' b = true ∨ vg M' z = true
      · have hz_in : vq M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (vv M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vr, h0]; left; simp
              · rw [v4, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vr, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [v4, h1, Nat.or_comm, vau (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (vv M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vr, h0]; left; simp
              · rw [v4, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vr, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [v4, h1, vau (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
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
        rcases vce av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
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
        rw [hzeq, Bool.eq_iff_iff, vv, vv, vbf hsub]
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
      · rcases vcf hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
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
theorem vdt (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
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
lemma vdz {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]
lemma v6 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, vdt, vdz]
lemma v5 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, vdt, vdz]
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
def vax (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)
lemma vcn (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ vax M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [vax, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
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
theorem vbx (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def vgk (ls a b s : ℕ) : Bool :=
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
theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : vgk ls a b s = true := by
  unfold vgk; simp only [brec]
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
theorem vbm (d : Bool) : v0 d [] = 0 := rfl
theorem vaq (d : Bool) (w : W) (ws : List W) : v0 d (w :: ws) = (wsep d w) ||| v0 d ws := rfl
theorem ven (d : Bool) (l1 l2 : List W) : v0 d (l1 ++ l2) = v0 d l1 ||| v0 d l2 := by
  induction l1 with
  | nil => simp [vbm]
  | cons x xs ih => simp [vaq, ih, Nat.or_assoc]
theorem vcm (d : Bool) (ws : List W) (r : ℕ) :
    (v0 d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [vbm]
  | cons w ws ih => simp [vaq, ih]
def vbr (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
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
def vc9 (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (vbr m60 ws 0 0) true (Nat.beq (v0 false ws) m60)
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
def va3 (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)
theorem vd0 {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    va3 cell z ws = true := by
  unfold va3; simp only [brec, memW_eq]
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
theorem viu (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def vcj (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
theorem vda (target : ℕ) (ws : List W) : vcj target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [vcj]; rfl
    | cons _ _ => simp [vcj]
def vbo (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws
def vc4 (cell target ngoal : ℕ) (ws : List W) : Bool :=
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
theorem vit (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def vc2 (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (vc9 m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (v0 false c) m60))
    chkT
def vkh (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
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
            (vc2 m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vc2 m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vc2 m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (vc2 m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))
def vki (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vkh m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (va3 cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vki cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (vgk ls a.tt b.tt tt)
def vhx (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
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
def vhy (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (vhx cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut
def vkj (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (v0 d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (vc2 m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (vc2 m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))
def vkk (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vkj m60 guard d maxNext sz next a preCut pre post tt pz0)
        (va3 cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vkk cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (vfa ls a.tt tt)
def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def vgm (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (vcj target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (vhy cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (vhy cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (v0 false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))
def vfn (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vcj target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbo target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vc4 cell target ngoal ws)
            (fun k2 _ => vgm cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def vb6 (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (v0 false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if vc9 m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]
theorem vf0 (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    vc2 m60 chkT chkS next ls pz c = (vb6 m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold vc2 vb6; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (v0 false c) m60 <;> cases vc9 m60 c <;> simp
def vbb (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !vgk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !va3 cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor pmCut (v0 d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then vb6 m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then vb6 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then vb6 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then vb6 m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def vbe (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    vbb cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    vbb cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    vbe cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def vap (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    vbe cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    vap cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def vck (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !vfa ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !va3 cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor preCut (v0 d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then vb6 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then vb6 m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def vf7 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    vck cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    vf7 cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def vf6 (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (v0 false st0.ws) m60 then vap cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    vap cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    vf7 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma vdq {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp
theorem vip (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (vbb cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne vki vkh vbb rOfW
  simp only [vfd, brec, viu, vbx, vf0]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases vgk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases va3 cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vdq, hd, Bool.and_assoc]
  · cases vgk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases va3 cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vdq, hd, Bool.and_assoc]
theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      vhx cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (vbe cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (vhx cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [vfd, brec, brec, ih, vip, vip]
    simp only [vbe, List.any_append]
    cases (vbb cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (vbb cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      vhy cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vap cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (vhy cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (vhx cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [vfd, brec, ih, bInner_eq]
    simp only [vap, List.any_append]
    cases (vbe cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (vck cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne vkk vkj vck
  simp only [vfd, brec, viu, vbx, vf0]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases vfa ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases va3 cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, vdq, hd, Bool.and_assoc]
theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vf7 cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [vf7, List.any_append]
    cases (vck cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem vf8 (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    vgm cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (vcj target st0.ws || (vf6 cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold vgm vf6
  simp only [vfd, vbx, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (v0 false st0.ws) m60 <;> simp
def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def va8 (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (v0 (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then vc9 m60 l else true)
end FastEval
section Soundness
def vdp (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, vf x l ≤ 1 ∧ (vf x l = 1 → P l)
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
lemma vac {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    vdp w.c lanes.length (fun l => vg (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ vaw hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, vbu]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := vf5 ha1 hb1
  refine ⟨h1, fun he => (vv _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma vaz {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v6, v5]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma vbl {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v6, v5]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma va7 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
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
  · rw [vr, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨vaw ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [vbu]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := vf5 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [vr]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨vag ha.hb.1, fun l hl => ?_⟩
    rw [vat]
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
  · rw [v4, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨vag ha.ha.1, fun l hl => ?_⟩
    rw [vat]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := ve8 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v4, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨vaw ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [vbu]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := vf5 u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v4]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, vau (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, vau (by rw [Nat.and_assoc, Nat.and_self])]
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
      vf (a.c &&& b.c) l ≤ vf zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vat, vbu]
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
lemma vdy (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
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
lemma v9 {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    v0 true ws = 2 ^ pairs.length - 1 := by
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
    rw [va7 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [va7 (hwf w hw)] at hwr; simp [hr] at hwr
lemma vam {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    v0 false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := v8 h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [vcm, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := vbv (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (vdy M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [vaz (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [vaz (hwf w hw)] at hwr; simp [hr] at hwr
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
    have htcard := v8 htl; rw [Finset.card_insert_of_notMem hzr] at htcard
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
        obtain ⟨w, hw, hd⟩ := vbv (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (vdy M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases vdy M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
                rcases vdy M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
      obtain ⟨w, hw, hd⟩ := vbv (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (vdy M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩
lemma vdd {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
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
  rw [Nat.testBit_lor, Nat.testBit_lor, vcm, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [va7 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [va7 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [va7 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]
lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      vbr (2 ^ pairs.length - 1) ws r0 sA = true := by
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
          (Bool.rec false (vbr (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (vbr (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (vbr (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (vbr (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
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
        rw [vab, Nat.testBit_lor, vaz hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [vab, Nat.testBit_lor, vy, vbl hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [vab, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [vab, Nat.testBit_lor, vaz hwf_w]; simp [hr, hu1, hu2]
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
          · subst huw; right; left; rw [vab, Nat.testBit_lor, vy, vbl hwf_w]; simp [hr, hu1, hu2]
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
            · subst huw; left; rw [← heq_r, vab, Nat.testBit_lor, vaz hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [vab, Nat.testBit_lor, vy, vbl hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := vdd rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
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
              · subst huw; left; rw [vab, Nat.testBit_lor, vaz hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, vab, Nat.testBit_lor, vy, vbl hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := vdd rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, vbx, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := vdd rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := vdd rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma vba {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    vc9 (2 ^ pairs.length - 1) ws = true := by
  unfold vc9; rw [brec]
  by_cases h0 : Nat.beq (v0 false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := v8 h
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
lemma vbp {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    vbo target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := vak hnd h
    simp [vbo, vbx, ha]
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
        · rcases hz.1 with he | he <;> simp [vbo, vbx, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [vbo, vbx, Bool.or_eq_true, Nat.beq_eq, vy]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [vbo, vbx, Bool.or_eq_true, Nat.beq_eq, vab]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := vak hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [vbo, vbx, hx, hae]
lemma vct {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    vc4 M target (M ^^^ target) ws = true := by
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
  · have hr1 := vbp hnd h h1
    cases ws with
    | nil => simp [vbo] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [vc4, vbo] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [vbo, vbx, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [vc4, vfd, vbx, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [vbo] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := v8 h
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
            simp [vc4, vbx, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [vc4, vfd, vbx, Bool.or_eq_true, Nat.beq_eq, vy, vab, vep]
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
            simp only [vc4, vfd, vbx, Bool.or_eq_true, Nat.beq_eq, vy, vab]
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
def vbg (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    vf pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      vai (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, vq M_l av (w.tt &&& M_l)) ∧
      vf pz l + lb_l + vl ws l = 32 + u + k
lemma va4 {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbi (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbg avM_fn lanes k pz ws)
    (htr : vm (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& vk lanes.length = vk lanes.length := by
  rw [vae lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, vq (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := vaj hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := vd2 hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (vcb hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ vbb cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (v0 d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ vbb cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (v0 d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ vbe cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vbe, List.mem_append, List.reverse_nil, vbm, vab, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vbe, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vaq, vab, Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ vbb cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (v0 d l0)) (v0 d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ vbb cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (v0 d l0)) (v0 d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ vap cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, vap, List.mem_append, List.reverse_nil, vbm, vab, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, vap, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, vaq, vab, Nat.or_assoc] using hc
lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ vck cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (v0 d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ vf7 cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vf7, List.mem_append, List.reverse_nil, vbm, vab, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vf7, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vaq, vab, Nat.or_assoc] using hc
lemma vd3 {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : vl l1 l = vl l2 l :=
  (hp.map _).sum_eq
lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : vbg avM_fn lanes (k + 1) pz ws)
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
    vbg avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, vf pz0 l ≤ 62 ∧
      vf pz0 l + vf nw.c l = vf pz l + vf (a.c &&& b.c) l) := by
  have hac_bl := vac hwf_a
  have hbc_bl := vac hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := vag hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact vaw (vaw hwf_a.ha.1 hwf_b.ha.1) (vag hwf_a.hb.1)
    · exact vaw (vag hwf_a.ha.1) (vaw hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, vf nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vat, vbu]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, vf (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [vat]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (ve8 h1 h2).1
  have hadd := vb4 lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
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
      rw [vd3 hperm l]; simp only [vl, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : vl (nw :: r) l = vf nw.c l + vl r l := by
      simp only [vl, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : vf a.c l = 0 ∧ vf b.c l = 0
    · rcases vce av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, vcd hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : vf (a.c &&& b.c) l = 0 := by rw [vat, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vcu hr_av ha' hb' hab' hz', ?_, ?_⟩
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
        · have hab0 : vf (a.c &&& b.c) l = 0 := by rw [vat, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : vf a.c l = 1 ∨ vf b.c l = 1 := by omega
      have hz_in : vq (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (vv _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vr, h0]; left; simp
            · rw [v4, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vr, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [v4, h1, Nat.or_comm, vau (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (vv _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vr, h0]; left; simp
            · rw [v4, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vr, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [v4, h1, vau (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [vat] at hpz0_eq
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
    (hinv : vbg avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ vf pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    vbg avM_fn lanes k pz' cws ∧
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
      rw [vd3 hperm l]; simp only [vl, List.map_cons, List.sum_cons]
    have hsum_nwr : vl (nw :: r) l = vf a.c l + vl r l := by
      simp only [vl, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : vf a.c l = 0
    · rcases vcf (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, vcd hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vcv hr_av ha' hz', ?_, by omega⟩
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
        rw [hnw_tt, vbf (hL_sub _ hmem)]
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
lemma vf2 {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbi (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbg avM_fn lanes (k + 3) pz ws)
    (hpor : vbd (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ vf6 M (2 ^ pairs.length - 1) (vk lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        vbg avM_fn lanes (k + 2) c.pz c.ws ∧
        vbd (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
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
    have htr_card := v8 htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ vf pz l :=
      (vae lanes.length pz hinv.1).mp (va4 hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := vk lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ vb6 m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold vb6; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := vba hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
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
          ∃ c ∈ vap M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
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
        have hfr : va3 M z ws = true :=
          vd0 hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : vgk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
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
        have hcpz_gd : cpz &&& gd = gd := va4 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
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
          simp [r, ven, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ vbb M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (v0 d l0)) (v0 d l1)) r post isOr := by
          unfold vbb
          have hpor' : vgk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [vy, vab, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, vy, vab, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : va3 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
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
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, vy, vab, vep] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| v0 d r) m60 = true := by simpa [Nat.beq_eq, vaq] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| v0 d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, vab, ← hcut, vaq, vaq]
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
              rw [Nat.beq_eq, vab, ← hcut, vaq, vaq]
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
        have hmem_out : ⟨z, cpz, cws⟩ ∈ vap M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ vap M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold vf6; simp only [vit]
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
        obtain ⟨l0, l1, post, hws | hws⟩ := vgl hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (vgh M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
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
        obtain ⟨l0, l1, post, hws | hws⟩ := vgl hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => v9 hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (vgh M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => v9 hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : va3 M z ws = true :=
        vd0 hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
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
      have hcpz_gd : cpz &&& gd = gd := va4 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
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
      have hcut : v0 true cws = m60 := v9 hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (v0 true l0)) (v0 true post) = v0 true r := by
        simp [r, ven]
      have hun : ⟨z, cpz, cws⟩ ∈ vck M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (v0 true l0)) r post := by
        unfold vck
        have hpor' : vfa ls a.tt (Nat.xor M a.tt) = true := by simpa [vep, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : va3 M (Nat.xor M a.tt) ws = true := by simpa [vep, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨⟨⟨Nat.xor M a.tt, Nat.xor m60 a.lo⟩, ⟨Nat.xor m60 a.hi, Nat.land a.hi a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (v0 true l0)) (v0 true post)) a.s1 = wsep true nw ||| v0 true r := by
          rw [hbase_cut, vab, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| v0 true r) m60 = true := by simpa [Nat.beq_eq, vaq] using hcut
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
      have hmem_un : ⟨z, cpz, cws⟩ ∈ vf7 M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ vf7 M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold vf6; simp only [vit]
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
      vfn M target (M ^^^ target) (2 ^ pairs.length - 1) (vk lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vak hnd hpor
    simp [vfn, vda, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vbp hnd (vp hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vct hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vp hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change vgm M target (2 ^ pairs.length - 1) (vk lanes.length) (k + 2)
          (vfn M target (M ^^^ target) (2 ^ pairs.length - 1) (vk lanes.length) (k + 2)) ls pz ws = true
        have hst := vf8 M target (2 ^ pairs.length - 1) (vk lanes.length) (k + 2)
          (vfn M target (M ^^^ target) (2 ^ pairs.length - 1) (vk lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vda, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := vf2 hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def var (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * var tt rest
def vas (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * vas tt rest
lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vdp (var tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [var], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold var
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vx]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * var tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, vy] using he
      | succ l =>
        rw [vw]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * var tt rest) / 64 =
            var tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vdp (vas tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [vas], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold vas
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vx]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vas tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, vy] using he
      | succ l =>
        rw [vw]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vas tt rest) / 64 =
            vas tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma veg {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, vf (sumC ws) l = vl ws l ∧ vl ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, vl, vdb], by simp [vl]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := vac hwf_w
    have hadd := vb4 lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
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
def ve : ℕ := 68719476735
def vh : ℕ := 4801809954
lemma vgi : ve = 2 ^ NM - 1 := by decide +kernel
lemma vad (r : ℕ) : ve.testBit r = decide (r < NM) := by
  rw [vgi, Nat.testBit_two_pow_sub_one]
def vhw : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def vdx : List (List Bool) := vhw.map oneRow
def vbs : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def avM (M : ℕ) : Finset ℕ := (vbs.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def vc1 (M k : ℕ) : Prop := ¬ vbi (bopM M) (uopM M) (vh &&& M) k (avM M)
def vem (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (var w.tt lanes) && Nat.beq w.b (vas w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := var w lanes
  let b := vas w lanes
  ⟨⟨⟨w, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, a⟩, ⟨b, Nat.lor a b⟩⟩⟩
def va9 : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then va9 xs acc else va9 xs (x :: acc)
lemma vee {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : vem M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold vem at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, vy, vab, vep] at h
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
theorem vaf (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, vdt, getD_map_row]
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
theorem vhl {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vaf, vaf, ve9]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (vfc h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [vfb (Nat.le_of_not_lt h)]
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vaf, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (vfc h)]; exact hi)
  · rw [vfb (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [vaf, vfb (by omega)]; rfl
lemma vgj {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& ve = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, vad]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma vh0 {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| ve = ve := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, vad]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def vhn (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem vci {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vaf, ve9]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (vfc h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, vq ve av (beh W i))
    (g : Gate) (hg : vhn g) :
    ∃ z, (vq ve av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM ve a b) ∨
        (∃ a ∈ av, z ∈ uopM ve a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → ve.testBit r = false := fun r hr => by rw [vad]; simp; omega
  have hmk' : ∀ r, r < NM → ve.testBit r = true := fun r hr => by rw [vad]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨ve, Or.inl (Or.inr (Or.inl rfl)), vci hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), vci hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨ve, Or.inl (Or.inr (Or.inl rfl)), vci hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), vci hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vaf, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), vci hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vaf, GateOp.eval], hi i r⟩
    · refine ⟨ve ^^^ beh W i, ?_, vci hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : ve ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : ve ^^^ beh W i = ve
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, vaf, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, vci hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = ve
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, vgj (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, vgj (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vaf, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, vci hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = ve
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, vh0 (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, vh0 (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vaf, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨ve ^^^ beh W i, ?_, vci hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : ve ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : ve ^^^ beh W i = ve
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, vaf, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h
def vfe (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs : List Gate) :
    ∀ W, vfe gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [vfe]
  | cons g gs ih => intro W; show vfe gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, vhn g)
    (ht0 : vh ≠ 0) (ht1 : vh ≠ ve) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, vq ve av (beh W i)) → ∀ o, beh (vfe gs W) o = vh →
      vbi (bopM ve) (uopM ve) vh gs.length av := by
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
    · have hinv' : ∀ i, vq ve av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [vhl hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, vq ve (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vhl hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, vq ve (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vhl hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len : vdx.length = NM := by decide +kernel
lemma vis : ∀ w ∈ vdx, w.length = 12 := by decide +kernel
lemma vb5 : vh ≠ 0 ∧ vh ≠ ve ∧ vh &&& ve = vh := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh vdx i
    Nat.beq x 0 || Nat.beq x ve || (vbs.map (fun u => Nat.land u ve)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (vhw.map (fun p => (4801809954 : ℕ).testBit (6 * p.1.val + p.2.val))) = vh := by decide +kernel
def vav (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem swapGateWord_bit (i j w k : Nat) :
    (vav i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [vav]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [vav, if_pos h] using h
    · simp only [vav, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [vav, if_pos h] using h.symm
    · simp only [vav, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold vav
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def vn : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => vav i j (vn xs w)
def vcl : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (vcl xs)
theorem vay (xs : List (Nat × Nat)) (w k : Nat) :
    (vn xs w).testBit k = w.testBit (vcl xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (vn xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (vcl xs).surjective k
  simpa only [vay] using congrArg (fun z : Nat => z.testBit j) eq
theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    vn xs (a &&& b) = vn xs a &&& vn xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vay, Nat.testBit_land]
theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    vn xs (a ||| b) = vn xs a ||| vn xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vay, Nat.testBit_lor]
theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    vn xs (a ^^^ b) = vn xs a ^^^ vn xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vay, Nat.testBit_xor]
theorem permGateWord_zero (xs : List (Nat × Nat)) : vn xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [vay]
theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    vbi (bopM m) (uopM m) g k s →
    vbi (bopM (vn xs m)) (uopM (vn xs m))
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
def vbh (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbi (bopM M) (uopM M) (vh &&& M) k (avMA M A)
def vd1 : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: vd1 xs (am / 2) else vd1 xs (am / 2)
def inpA (am : ℕ) : List ℕ := vd1 vbs am
theorem subRefute_of_all {M k : ℕ} (h : vbh M vbs k) : vc1 M k := h
def vdw (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vbd (bopM M) (uopM M) (vh &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : vdw M A K []) :
    vbh M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vdo hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def vds (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def vbj (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := vax M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (va9 raw []).map (mkW pairs lanes)
def vc8 (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vax M target (List.range NM)
  Nat.beq (Nat.land M ve) M &&
  Nat.beq target (Nat.land vh M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vk lanes.length) &&
  Nat.beq binit (v2 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vh p.1) 0 && !Nat.beq (Nat.land vh p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vem M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
def ved (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vax M target (List.range NM)
  Nat.beq (Nat.land M ve) M &&
  Nat.beq target (Nat.land vh M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vk lanes.length) &&
  Nat.beq binit (v2 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vh p.1) 0 && !Nat.beq (Nat.land vh p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    vc8 M target ngoal m60 guard binit K lanes inpw A =
      (ved M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vem M (vax M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vc3 : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ va9 xs acc ↔ y ∈ xs ∨ y ∈ acc := by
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
theorem vdn : ∀ (xs acc : List ℕ), acc.Nodup → (va9 xs acc).Nodup := by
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
theorem vdc (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (vbj M target lanes A).map W.tt =
      va9 ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _
theorem vf1 {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    vem M pairs lanes (mkW pairs lanes y) = true := by
  have e : vem M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (var y lanes) (var y lanes) && Nat.beq (vas y lanes) (vas y lanes) &&
      Nat.beq (Nat.lor (var y lanes) (vas y lanes))
        (Nat.lor (var y lanes) (vas y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]
theorem vbw {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ vbj M target lanes A) :
    ∃ x ∈ A, w = mkW (vax M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [vbj, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (vc3 _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩
theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : ved M target ngoal m60 guard binit K lanes = true) :
    vc8 M target ngoal m60 guard binit K lanes (vbj M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vdc]; exact vdn _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vbw hw
    exact vf1 (by rw [vy, vy, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vbj M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vdc]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vc3 _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := vbw hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl
def vgo : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, h =>
    if Nat.beq (Nat.mod h 4096) 0 then []
    else (Nat.div (Nat.sub (Nat.mod h 4096) 1) 64, Nat.mod (Nat.sub (Nat.mod h 4096) 1) 64) :: vgo n (Nat.div h 4096)
abbrev vh2 (h : ℕ) : List (ℕ × ℕ) := vgo 96 h

theorem vbn : ∀ (L : List ℕ) (am : ℕ), (vd1 L am).Sublist L
  | [], _ => List.Sublist.slnil
  | x :: xs, am => by
    simp only [vd1]
    split_ifs
    · exact (vbn xs (am / 2)).cons₂ x
    · exact (vbn xs (am / 2)).cons x
lemma inpAll_cell_nodup : (vbs.map (· &&& ve)).Nodup := by decide +kernel
def viq (Ms Ks K : ℕ) (A : List ℕ) : Bool :=
  Nat.beq (Nat.land Ms ve) Ms && !Nat.beq (Nat.land vh Ms) 0 &&
  !Nat.beq (Nat.land vh Ms) Ms &&
  Nat.ble K ((A.filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks)
theorem va1 {Ms Ks K m : ℕ} (h : viq Ms Ks K (inpA m) = true) (hL : vbh Ms (inpA m) Ks) :
    vdw ve (inpA m) K (inpA m) := by
  unfold viq at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsubb, ht0b⟩, ht1b⟩, hlenb⟩ := h
  have hsub : Ms &&& ve = Ms := Nat.eq_of_beq_eq_true hsubb
  have ht0 : vh &&& Ms ≠ 0 := fun he => by simp [vy, he] at ht0b
  have ht1 : vh &&& Ms ≠ Ms := fun he => by simp [vy, he] at ht1b
  have hlen : K ≤ ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks :=
    Nat.le_of_ble_eq_true hlenb
  have hcm : ∀ u : ℕ, (u &&& ve) &&& Ms = u &&& Ms := fun u => by
    rw [Nat.and_assoc, Nat.and_comm ve Ms, hsub]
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
  obtain ⟨mc, hmc, hb⟩ := vaj (M := ve) (M' := Ms)
    (target := vh &&& ve) hsub (by rw [hcm]; exact ht0) (by rw [hcm]; exact ht1)
    zs S (avMA Ms (inpA m)) htr hinv
  have hcard : ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length ≤
      (S.filter (fun w => vg Ms w = true)).card := by
    have hsl : (((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).map
        (· &&& ve)).Sublist (vbs.map (· &&& ve)) :=
      (List.filter_sublist.trans (vbn vbs m)).map _
    have hnd := inpAll_cell_nodup.sublist hsl
    rw [← List.length_map (f := (· &&& ve)), ← List.toFinset_card_of_nodup hnd]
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
  have hb2 := vcb hb hmcK
  rw [hcm] at hb2
  exact hL hb2
theorem rootFree_roots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : vc8 M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vbh p.1 A (p.2 - 1))
    (hR : ∀ l ∈ inpw.sublists.filter (fun l => vds M req l && va8 m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K →
        ¬ vbd (bopM M) (uopM M) (vh &&& M) 0 zs (l.map W.tt).toFinset) :
    vdw M A K req := by
  unfold vc8 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vy, vep,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vax M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcn M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbi (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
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
  have hpor' : vbd (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vp hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v8 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbk K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := veg hwf_l (by omega)
  have hsub_bi := vi lanes.length (v2 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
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
    exact va4 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v9 hpairs hwf_l htr'
      rw [hl, vbm] at h1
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
          simp only [pairs, vax, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va8 m60 guard binit K l = true := by
    unfold va8
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vy]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v9 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vam hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vba hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vds M req l = true := by
    simp only [vds, List.all_eq_true, vy, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vds M req l && va8 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  rw [ht_eq] at hpor'
  exact hR l hl_root zs hzs_le hpor'
def m60F : ℕ := 2 ^ (vax ve vh (List.range NM)).length - 1
theorem coverTop {K : ℕ} {masks : List ℕ}
    (hcov : (ved ve vh (Nat.xor ve vh) m60F 0 0 K [] &&
      (((vbj ve vh [] vbs).sublists.filter (va8 m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all
      (fun (s : St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& ve)))) = true)
    (every : ∀ m ∈ masks, vdw ve (inpA m) K (inpA m)) : vbh ve vbs K := by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS, hc⟩ := hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req := []) (checkNodeA_mk (A := vbs) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl' := List.mem_filter.mp hl
  have hok : va8 m60F 0 0 K l = true := ((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub := List.mem_sublists.mp hl'.1
  have hmem : (⟨0, Nat.sub 0 (sumC l), l⟩ : St) ∈
      (((vbj ve vh [] vbs).sublists.filter (va8 m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))) :=
    List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl'.1, hok⟩, rfl⟩
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ hmem)
  have e : l.map W.tt = (inpA m).map (· &&& ve) := beq_iff_eq.mp he
  refine every m hm zs _ hzs ?_ ?_ hpor
  · intro x hx
    rw [List.mem_toFinset] at hx
    have hx' := hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, _, hwy, h0, h1⟩ := vbw (hlsub.subset hw)
    have htt : w.tt = y &&& ve := by rw [hwy]; rfl
    rw [e] at hx'
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx', ?_, ?_⟩
    · rw [htt]; intro hz; rw [vy, hz] at h0; exact absurd h0 (by decide)
    · rw [htt]; intro hz; rw [vy, hz] at h1; simp at h1
  · intro r hr
    rw [List.mem_toFinset, e]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
abbrev root (a:Nat):=vdw ve (inpA a) 14 (inpA a)
def vhz : List Nat := [2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈vhz,root a):vc1 ve 14 :=
 subRefute_of_all (coverTop (masks:=vhz) (by decide +kernel) ha)
theorem refute_core (main_refute:vc1 ve 14) (C : Circuit) (hF : ∀ g ∈ C.gates, vhn g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (4801809954 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, vq ve (avM ve) (beh vdx i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh vdx i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh vdx i = ve
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond vis (Nat.le_of_not_lt h))
  have hfin : beh (vfe C.gates vdx) C.output = vh := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold vdx; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := vcb (to_buildM C.gates hF vb5.1 vb5.2.1 12 vdx (avM ve) vis hX_len hinv C.output hfin) hs
  rw [← vb5.2.2] at hb
  exact main_refute hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (main_refute:vc1 ve 14) (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (4801809954 : ℕ).testBit (6 * u.val + v.val)) C) : 15 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125303__k15_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125303__k15_aux
namespace PEqualNP.Outside.V_meta_125303__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma ext_gate {M E : Nat} (sub:M &&& E=M) {a:Finset Nat} {z:Nat}
    (h: vgn (bopM M) (uopM M) a z) (f:Nat → Nat)
    (ok:∀x∈a,f x &&& M=x) :
    ∃ w, w &&& M=z ∧ vgn (bopM E) (uopM E) (a.image f) w := by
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
        ∃ w,w &&& M=z ∧ vgn (bopM E) (uopM E) (({x,y}:Finset Nat).image f) w :=
      ⟨w,hw,Or.inl ⟨f x,f y,diff,by simp,Finset.mem_filter.mpr
         ⟨by simpa only [Finset.mem_insert,Finset.mem_singleton] using hh,nonflat w hw nf⟩⟩⟩
    rcases hm with h1|h2
    · exact go _ (by rw [vr,hx,hy,h1]) (Or.inl rfl)
    · exact go _ (by rw [v4,hx,hy,h2]) (Or.inr rfl)
  · have hx:=ok x (by simp)
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    have hw:(E ^^^ f x) &&& M=z:=by rw [vbf sub,hx,Finset.mem_singleton.mp hm]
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
def Y (j:Nat):Nat:=4801809954+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& ve=vh) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [vgi,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=4801809954 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=4801809954+68719476736*j
  have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
  have hb:=Nat.mod_lt y (show 0<68719476736*2^d by positivity)
  refine ⟨y%(68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
section
variable {Q:Nat}
def vu (Q:Nat) (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbi (bopM M) (uopM M) (Q &&& M) k (avMA M A)
def ve7 (Q:Nat) (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vbd (bopM M) (uopM M) (Q &&& M) 0 zs S
theorem va5 {M K : ℕ} {A : List ℕ} (h : ve7 Q M A K []) :
    vu Q M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vdo hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def va2 (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vax M target (List.range NM)
  Nat.beq (Nat.land M ve) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vk lanes.length) &&
  Nat.beq binit (v2 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vem M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_rootFreeV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : va2 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vds M req l && va8 m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vfn M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    ve7 Q M A K req := by
  unfold va2 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vy, vep,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vax M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcn M target (List.range NM)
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
  have hpor' : vbd (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vp hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v8 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbk K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := veg hwf_l (by omega)
  have hsub_bi := vi lanes.length (v2 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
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
    exact va4 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v9 hpairs hwf_l htr'
      rw [hl, vbm] at h1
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
          simp only [pairs, vax, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va8 m60 guard binit K l = true := by
    unfold va8
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vy]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v9 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vam hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vba hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vds M req l = true := by
    simp only [vds, List.all_eq_true, vy, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vds M req l && va8 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vfn M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem vcc (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => vds M [] l && p l) = L.filter p := by
  have h : (fun l => vds M [] l && p l) = p := by
    funext l; simp [vds]
  rw [h]
theorem prove_submatAV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : va2 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (va8 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vfn M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vu Q M A K := by
  refine va5 (prove_rootFreeV (req := []) hchk hL ?_)
  rw [vcc]; exact hRoots
def vbt (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vax M target (List.range NM)
  Nat.beq (Nat.land M ve) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vk lanes.length) &&
  Nat.beq binit (v2 K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqSV (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    va2 Q M target ngoal m60 guard binit K lanes inpw A =
      (vbt Q M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vem M (vax M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vdl {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : vbt Q M target ngoal m60 guard binit K lanes = true) :
    va2 Q M target ngoal m60 guard binit K lanes (vbj M target lanes A) A = true := by
  rw [checkNodeA_eqSV, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vdc]; exact vdn _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vbw hw
    exact vf1 (by rw [vy, vy, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vbj M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vdc]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vc3 _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := vbw hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem va {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : vbt Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : (((vbj M target lanes A).sublists.filter (va8 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vfn M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vu Q M A K :=
  prove_submatAV (vdl hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125303__k15_aux
namespace PEqualNP.Outside.V_meta_125303__k15_aux
abbrev V (M T : Nat) (A:List Nat) (k:Nat) :=
 ¬vbi (bopM M) (uopM M) T k (avMA M A)
def vt (code M M' T T':Nat) (A A':List Nat):Bool :=
 let f:=vn (vh2 code)
 f M == M' && f T == T' && decide ((avMA M A).image f = avMA M' A')
lemma vtr (code:Nat) {M M' T T' k:Nat} {A A':List Nat} (h:vt code M M' T T' A A'=true)
   (l:V M' T' A' k):V M T A k:=by
 simp only [vt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
 intro hb
 have t:=permGateWord_build (vh2 code) M T k (avMA M A) hb
 rw [h.1.1,h.1.2,h.2] at t
 exact l t
def Cut (d j:Nat) (U:List Nat):Prop :=
 ∀ y zs,y &&& Ext d=Y j → zs.length≤14 →
 ¬vm (bopM (Ext d)) (uopM (Ext d)) y zs U.toFinset
def vkg (d j m k:Nat) (U:List Nat):Bool:=
 (m &&& Ext d == m) && (Y j &&& m != 0) && (Y j &&& m != m) &&
 decide (14≤k+(U.toFinset.filter (fun w=>vg m w=true)).card)
lemma vcut {d j m k:Nat} {U:List Nat} (h:vkg d j m k U=true) (l:V m (Y j &&& m) U k):Cut d j U:=by
 simp only [vkg,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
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
 exact l (vcb hb (by omega))
lemma vao (a d:Nat) (U:List Nat) (f:Nat → Nat)
    (sub:ve &&& Ext d=ve)
    (ok:(inpA a).all (fun w=> f (w &&& ve) &&& ve == w &&& ve)=true)
    (eq: (avMA ve (inpA a)).image f=U.toFinset)
    (all:∀j∈List.range (2^d),Cut d j U):root a:=by
 intro zs S hl hS req tr
 have es : S = avMA ve (inpA a) := by
   apply Finset.Subset.antisymm hS
   intro x hx
   simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx
   obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hx
   exact req w hw
 have hok:∀x∈S,f x &&& ve=x:=by
   intro x hx
   have hu:=hS hx
   simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hu
   obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hu
   exact beq_iff_eq.mp (List.all_eq_true.mp ok w hw)
 obtain ⟨y,vs,hy,hv,ht⟩:=ext_trace sub zs S f (vp tr) hok
 have et:vh &&& ve=vh:=by decide +kernel
 rw [et] at hy
 obtain ⟨j,hj,e⟩:=ext_range d y hy
 rw [es,eq] at ht
 exact all j (List.mem_range.mpr hj) y vs e (by omega) ht
end PEqualNP.Outside.V_meta_125303__k15_aux
namespace PEqualNP.Outside.V_meta_125303__k15_aux
abbrev veq:=Nat × Nat × List Nat
def viv (M T:Nat) (b:veq):Prop:=
 b.1 &&& M=b.1 ∧ T &&& b.1≠0 ∧ T &&& b.1≠b.1 ∧ vu T b.1 b.2.2 b.2.1
def vho (M T:Nat) (b:veq):Bool:=
 let m:=b.1
 let t:=T &&& m
 let k:=b.2.1
 let q:=2^(vax m t (List.range NM)).length-1
 (m &&& M == m) && (t != 0) && (t != m) && vbt T m t (m ^^^ t) q 0 0 k [] &&
 (((vbj m t [] b.2.2).sublists.filter (va8 q 0 0 k)).map
   (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))).all (fun (s:St)=> !vfn m t (m ^^^ t) q 0 k s.ls s.pz s.ws)
lemma verifiedB {M T} {b:veq} (h:vho M T b=true):viv M T b:=by
 simp only [vho,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
 obtain ⟨⟨⟨⟨hs,h0⟩,h1⟩,hk⟩,hv⟩:=h
 exact ⟨hs,h0,h1,va hk vc hv⟩
def evB (b:veq) (k:Nat) (ws:List W):Bool:=
 let words:=ws.map W.tt
 (Nat.ble k (b.2.1+(words.filter (vg b.1)).length)) &&
 words.all (fun x=>vg b.1 x || b.2.2.contains (x &&& b.1))
def Safe (M T:Nat) (f:Nat → List W → Bool):Prop:=
 ∀ k ws zs,(ws.map W.tt).Nodup → vm (bopM M) (uopM M) T zs (ws.map W.tt).toFinset →
 zs.length≤k → f k ws=false
lemma safeB {M T} {b:veq} (h:viv M T b):Safe M T (evB b):=by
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
  exact hb (vcb hv (by omega))
inductive vaa where
| leaf : veq → vaa
| branch : Nat → vaa → vaa → vaa
def vz (M T:Nat):vaa → Bool
| .leaf b => vho M T b
| .branch _ l r => vz M T l && vz M T r
def vif (x:Nat):vaa → veq
| .leaf b => b
| .branch n l r => if x < Nat.shiftLeft 1 n then vif x l else vif x r
lemma goodPick {M T} (t:vaa) (x:Nat) (h:vz M T t=true):viv M T (vif x t):=by
 induction t with
 | leaf b=>exact verifiedB h
 | branch a l r il ir =>
  simp only [vz,Bool.and_eq_true] at h
  simp only [vif];split
  · exact il h.1
  · exact ir h.2
def vja : vaa → List veq
 | .leaf x => [x]
 | .branch _ a b => vja a ++ vja b
def vjb (f: veq → Nat) (l:List veq):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 40)) l
def vd4 (f:Nat → List W → Bool) (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vcj target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbo target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vc4 cell target ngoal ws)
            (fun k2 _ ls pz ws => Bool.rec (motive:=fun _=>Bool) (vgm cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws) false (f (k2+3) ws))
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
      vd4 f M target (M ^^^ target) (2 ^ pairs.length - 1) (vk lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vak hnd hpor
    simp [vd4, vda, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vbp hnd (vp hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vct hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vp hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change Bool.rec (motive:=fun _=>Bool) (vgm M target (2 ^ pairs.length - 1) (vk lanes.length) (k + 2)
          (vd4 f M target (M ^^^ target) (2 ^ pairs.length - 1) (vk lanes.length) (k + 2)) ls pz ws) false (f (k+3) ws) = true
        rw [safe _ _ _ hnd (vp hpor) hle]
        dsimp only
        have hst := vf8 M target (2 ^ pairs.length - 1) (vk lanes.length) (k + 2)
          (vd4 f M target (M ^^^ target) (2 ^ pairs.length - 1) (vk lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vda, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := vf2 hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
section
variable {Q:Nat}
theorem prove_rootFreeVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : va2 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vds M req l && va8 m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vd4 f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    ve7 Q M A K req := by
  unfold va2 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vy, vep,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vax M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcn M target (List.range NM)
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
  have hpor' : vbd (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vp hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v8 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbk K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := veg hwf_l (by omega)
  have hsub_bi := vi lanes.length (v2 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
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
    exact va4 (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v9 hpairs hwf_l htr'
      rw [hl, vbm] at h1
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
          simp only [pairs, vax, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va8 m60 guard binit K l = true := by
    unfold va8
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vy]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v9 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vam hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vba hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vds M req l = true := by
    simp only [vds, List.all_eq_true, vy, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vds M req l && va8 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := vetoF_complete (avM_fn := fun M' => avMA M' A) safe ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vd4 f M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submatAVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : va2 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (va8 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vd4 f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vu Q M A K := by
  refine va5 (prove_rootFreeVX (req := []) safe hchk hL ?_)
  rw [vcc]; exact hRoots
theorem vd {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vbt Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vu Q p.1 A (p.2 - 1))
    (hRoots : (((vbj M target lanes A).sublists.filter (va8 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vd4 f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vu Q M A K :=
  prove_submatAVX safe (vdl hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125303__k15_aux
namespace PEqualNP.Outside.V_meta_125303__k15_aux
section
variable {Q:Nat}
end
def ve3 (x:Nat):List Nat → Bool :=
 List.rec (motive:=fun _=>Bool) false (fun y _ tail=> Bool.rec (motive:=fun _=>Bool) tail true (Nat.beq x y))
lemma allowedBeq (x:Nat) (ys:List Nat):ve3 x ys=ys.contains x:=by
 induction ys with
 | nil=>rfl
 | cons y t ih=>
   change Bool.rec (motive:=fun _=>Bool) (ve3 x t) true (Nat.beq x y)=_
   by_cases e:x=y
   · subst y; simp
   · have h:Nat.beq x y=false:=by cases hx:Nat.beq x y <;> simp_all [Nat.beq_eq]
     rw [h];simp [ih,e]
def scn (m:Nat) (pool:List Nat) (ws:List W):Nat → Bool :=
 List.rec (motive:=fun _=>Nat → Bool) (fun k=>Nat.beq k 0)
   (fun w _ ih k=> st (Nat.land w.tt m) fun x=>
      Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (ih k) (ve3 x pool))
        (ih (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m))) ws
lemma scn_ok (m:Nat) (pool:List Nat) (ws:List W):∀k,scn m pool ws k=true →
 k≤((ws.map W.tt).filter (vg m)).length ∧
 (ws.map W.tt).all (fun x=>vg m x || pool.contains (x &&& m))=true:=by
 induction ws with
 | nil=>intro k h;change Nat.beq k 0=true at h;simp [Nat.eq_of_beq_eq_true h]
 | cons w t ih=>
   intro k h
   change st (Nat.land w.tt m) (fun x=>Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (scn m pool t k) (ve3 x pool))
        (scn m pool t (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m)))=true at h
   rw [vfd,vy] at h
   have hh:orB (Nat.beq (w.tt &&& m) 0) (Nat.beq (w.tt &&& m) m)=vg m w.tt:=by
     apply Bool.eq_iff_iff.mpr
     simp [vbx,vg]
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
def veo (t:vaa) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=>Bool.rec (motive:=fun _=>Bool)
   (let b:=vif x t;scn b.1 b.2.2 ws (Nat.sub k b.2.1)) false (Nat.beq x 0)
lemma vj {M T} {t:vaa} (key:Nat → List W → Nat) (h:vz M T t=true):
 Safe M T (veo t key):=by
 intro k ws zs nd tr hl
 unfold veo
 rw [vfd]
 cases Nat.beq (key k ws) 0
 · let b:=vif (key k ws) t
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
def vh1 (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def vby (rep mask p q r s t lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (vh1 (gword rep mask p q r s t (Nat.shiftLeft rep 39)) ws))
def vhm (t:vaa):Nat → List W → Nat:=
 let a:=vja t
 let col:=fun (i:Nat)=>vjb (fun b=>b.2.2.getD i 0) a
 stT (vjb (fun _=>1) a) fun rep=>
 stT (vjb Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (vjb (fun b=>b.2.1) a) fun k=>vby rep m p q r s t k
end PEqualNP.Outside.V_meta_125303__k15_aux

namespace PEqualNP.Outside.V_meta_125303__k15_aux
abbrev vgA0 : List Nat := [519,1080,2496,4169,8338,16676]
abbrev vgA1 : List Nat := [15,240,61440,983040,69905,139810,559240]
abbrev vgA2 : List Nat := [15,240,3840,61440,74274,148548,297096]
abbrev vgA3 : List Nat := [65551,131312,265984,4369,8738,17476,34952]
abbrev vgA4 : List Nat := [65551,131312,323584,4369,8738,17476,34952]
abbrev vgA5 : List Nat := [4103,8248,16832,36352,66121,132242,264484]
abbrev vgN6 : Nat := 8390656
abbrev vgN7 : Nat := 4195328
abbrev vgN8 : Nat := 8521760
abbrev vgN9 : Nat := 1048575
abbrev vgNa : Nat := 1065220
abbrev vgNb : Nat := 2097672
abbrev vgNc : Nat := 2097160
abbrev vgNd : Nat := 2130440
abbrev vgNe : Nat := 4456448
abbrev vgNf : Nat := 8390688
abbrev vbq : Nat := 4260864
abbrev vbz : Nat := 1048832
abbrev vb1 : Nat := 4195344
abbrev vb2 : Nat := 5505024
abbrev vb7 : Nat := 4362076416
abbrev vb8 : Nat := 17452499968
abbrev vb9 : Nat := 4194372
abbrev vcg : Nat := 4260880
abbrev vch : Nat := 2181562496
abbrev vcp : Nat := 33554560
abbrev vcq : Nat := 4363124992
abbrev vcr : Nat := 34904999936
abbrev vcs : Nat := 34905131040
abbrev vcx : Nat := 34359738367
abbrev vcy : Nat := 8724152832
abbrev vcz : Nat := 1065216
abbrev vc0 : Nat := 8726249984
abbrev vc5 : Nat := 8650752
abbrev vc6 : Nat := 1048580
abbrev vc7 : Nat := 2105856
abbrev vdf : Nat := 13631488
abbrev vdg : Nat := 4194320
abbrev vdh : Nat := 4457536
abbrev vdi : Nat := 8592032256
abbrev vdj : Nat := 34078720
abbrev vdk : Nat := 33554431
abbrev vdu : Nat := 2181038208
abbrev vdv : Nat := 34078848
abbrev vd5 : Nat := 12845056
abbrev vd6 : Nat := 9223372036854775807
abbrev vd7 : Nat := 17184064528
abbrev vd8 : Nat := 34368129056
abbrev vd9 : Nat := 16515072
abbrev vea : Nat := 67645734912
abbrev vei : Nat := 167774754
abbrev vej : Nat := 17184064512
abbrev vek : Nat := 14646775
abbrev ver : Nat := 12884902656
abbrev ves : Nat := 8589935104
abbrev vet : Nat := 13893632
abbrev veu : Nat := 8589967872
abbrev vev : Nat := 47244640256
abbrev vew : Nat := 1056964608
abbrev vex : Nat := 1090785345
abbrev vey : Nat := 2181570690
abbrev vez : Nat := 4363141380
abbrev ve0 : Nat := 8726282760
abbrev ve1 : Nat := 17452565520
abbrev ve2 : Nat := 68719476799
abbrev vfg : Nat := 68719476735
abbrev vfh : Nat := 33554562
abbrev vfi : Nat := 1152921504606846975
abbrev vfj : Nat := 184549376
abbrev vfk : Nat := 17184130048
abbrev vfl : Nat := 34359740416
abbrev vfo : Nat := 2181038210
abbrev vfp : Nat := 134217736
abbrev vfq : Nat := 4362076164
abbrev vfr : Nat := 2181038082
abbrev vfs : Nat := 18446744073709551615
abbrev vft : Nat := 272629776
abbrev vfu : Nat := 8592065024
abbrev vfv : Nat := 385875968
abbrev vfw : Nat := 69810262081
abbrev vfx : Nat := 1134416758816
abbrev vfy : Nat := 137438957504
abbrev vfz : Nat := 1167157362688
abbrev vf9 : Nat := 4294967295
abbrev vga : Nat := 721420288
abbrev vgb : Nat := 545261568
abbrev vgc : Nat := 272630784
abbrev vgd : Nat := 17184129024
abbrev vge : Nat := 34359871488
abbrev vgf : Nat := 17448305664
abbrev vgt : Nat := 8724152840
abbrev vgu : Nat := 2147483778
abbrev vgv : Nat := 4294967556
abbrev vgw : Nat := 4294967552
abbrev vgx : Nat := 8724152328
abbrev vgy : Nat := 13958643712
abbrev vgz : Nat := 18258137088
abbrev vg0 : Nat := 34368260096
abbrev vg1 : Nat := 139620524162
abbrev vg2 : Nat := 567208379408
abbrev vg3 : Nat := 274878164992
abbrev vg4 : Nat := 550812778496
abbrev vhp : Nat := 8589935112
abbrev vhq : Nat := 4294967300
abbrev vhr : Nat := 47244806912
abbrev vhs : Nat := 4298493440
abbrev vht : Nat := 34896611328
abbrev vig : Nat := 72057594037927935
abbrev vih : Nat := 22548578304
abbrev vii : Nat := 51553242420
abbrev vij : Nat := 31138512896
abbrev vik : Nat := 18014398509481983
abbrev vil : Nat := 279241048324
abbrev vim : Nat := 283604189704
abbrev vin : Nat := 549772328960
abbrev vio : Nat := 274894422016
abbrev viw : Nat := 37479099070394009632
abbrev vjc : Nat := 36028797018963967
abbrev vgFullK : Nat := 14
abbrev veh := Nat × Nat × Nat

def vgCutEntryCheck (d K : Nat) (A : List Nat) (b : veh) : Bool :=
  (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
    decide (K ≤ b.2.2 + (A.toFinset.filter (fun w => vg b.1 w = true)).card)

def vcw (d K : Nat) (A : List Nat) (L : List veh) : Bool :=
  L.all (vgCutEntryCheck d K A) &&
    (List.range (2^d)).all (fun j => L.any (fun b => Y j &&& b.1 == b.2.1))

lemma v7 {d : Nat} {A : List Nat} {L : List veh}
    (checked : vcw d vgFullK A L = true)
    (pairs : ∀ b ∈ L, V b.1 b.2.1 A b.2.2) :
    ∀ j ∈ List.range (2^d), Cut d j A := by
  simp only [vcw,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at checked
  intro j hj
  obtain ⟨b,hb,eq⟩:=checked.2 j hj
  apply vcut (m := b.1) (k := b.2.2)
  · unfold vkg
    rw [eq]
    exact checked.1 b hb
  · rw [eq]; exact pairs b hb

lemma vco {α : Type} {xs : List α} {p : α → Bool} {n d : Nat}
    (h : ((xs.drop d).take n).all p = true)
    (suffix : (xs.drop (d+n)).all p = true) :
    (xs.drop d).all p = true := by
  rw [← List.take_append_drop n (xs.drop d),List.all_append,h,List.drop_drop,suffix]
  rfl

abbrev vff (M T K : Nat) (A : List Nat) (L : List (Nat × Nat)) :=
  let q := 2^(vax M T (List.range NM)).length-1
  let guard := vk L.length
  let init := v2 K L
  (((vbj M T L A).sublists.filter (va8 q guard init K)).map
    (fun ws => (⟨0,Nat.sub init (sumC ws),ws⟩ : St)))

abbrev vf3 (M bits guard K : Nat) (xs : List St) : List St :=
  xs.flatMap (vf6 M bits guard (K-1))

abbrev vgFreeDone (M T bits guard K : Nat) (s : St) : Bool :=
  !vfn M T (M^^^T) bits guard K s.ls s.pz s.ws

theorem vir (f:Nat → List W → Bool) (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !vcj target s.ws) = true)
    (h2 : (L.flatMap (vf6 cell m60 guard (k + 2))).all
      (fun (s : St) => !vd4 f cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !vd4 f cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !(Bool.rec (motive:=fun _=> Bool) (vgm cell target m60 guard (k + 2) (vd4 f cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) false (f (k+3) s.ws)) = true
  cases f (k+3) s.ws
  swap; rfl
  change !vgm cell target m60 guard (k+2) (vd4 f cell target ngoal m60 guard (k+2)) s.ls s.pz s.ws=true
  rw [vf8]
  have hng : vcj target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (vf6 cell m60 guard (k + 2) s).any (fun c => vd4 f cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (vf6 cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
abbrev vde (f : Nat → List W → Bool) (M T bits guard K : Nat) (s : St) :=
  !vd4 f M T (M^^^T) bits guard K s.ls s.pz s.ws
def ve6 (f : veq → Nat) (entries : List veq) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ rest => Nat.lor (f x) (Nat.shiftLeft rest 31)) entries

def vgGrade31 (rep mask p q r s t hi w : Nat) : Nat :=
  stT (Nat.land mask (Nat.mul w rep)) fun v =>
  stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat =>
  stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
              (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun good =>
    Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 30))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat good)))) 25)

def va0 (rep mask p q r s t lb k : Nat) (ws : List W) : Nat :=
  Nat.land (Nat.shiftLeft rep 10)
    (Nat.sub (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
      (vh1 (vgGrade31 rep mask p q r s t (Nat.shiftLeft rep 30)) ws))

def van (tree : vaa) : Nat → List W → Nat :=
  let a := vja tree
  let col := fun i => ve6 (fun b => b.2.2.getD i 0) a
  stT (ve6 (fun _ => 1) a) fun rep =>
  stT (ve6 Prod.fst a) fun mask =>
  stT (col 0) fun p => stT (col 1) fun q => stT (col 2) fun r =>
  stT (col 3) fun s => stT (col 4) fun t =>
  stT (ve6 (fun e => e.2.1) a) (va0 rep mask p q r s t)

lemma vgStock {m t k : Nat} {a b : List Nat}
    (sub : avMA m a ⊆ avMA m b) (h : V m t b k) : V m t a k := by
  intro trace
  exact h (vb3 trace sub)
lemma vb (code : Nat) {m t m' t' k : Nat} {a b : List Nat}
    (h : V m' t' b k) (p : vt code m m' t t' a b = true) : V m t a k :=
  vtr code p h
lemma vo {m t k : Nat} {a b : List Nat}
    (h : decide (avMA m a ⊆ avMA m b) = true) (p : V m t b k) : V m t a k :=
  vgStock (of_decide_eq_true h) p
lemma vgU0 : V 45801802410 vei [42,2688,704643072,vfo,vgt] 7 := va (Q:=vei) (M:=45801802410) (A:=[42,2688,704643072,vfo,vgt]) (K:=7) (target:=vei) (ngoal:=45634027656) (m60:=vfg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU1 : V 41439725952 4395632640 [2432,637534208,vdu,vb7] 6 := va (Q:=4395632640) (M:=41439725952) (A:=[2432,637534208,vdu,vb7]) (K:=6) (target:=4395632640) (ngoal:=37044093312) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU3 : V 40802191782 4294969378 [38,2432,vgu,vgv] 6 := va (Q:=4294969378) (M:=40802191782) (A:=[38,2432,vgu,vgv]) (K:=6) (target:=4294969378) (ngoal:=36507222404) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU5 : V 49392126894 4294969890 [46,2944,vgu,vgv,vhp] 8 := va (Q:=4294969890) (M:=49392126894) (A:=[46,2944,vgu,vgv,vhp]) (K:=8) (target:=4294969890) (ngoal:=45097157004) (m60:=vcx) (guard:=2080) (binit:=2145) (lanes:=[(40802191782,7),(47244643116,7)]) (by decide +kernel) (bc (vo rfl vgU3) (bc (vb 20838566201706466 vgU3 rfl) vc)) (by decide +kernel)
def vgKey6 : Nat → List W → Nat := vby 0x100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001 0x2200088000240000240028000028032c00002c01a6000980032c00002c032c00002c030c00030c018600018601a600098001a6000026032c000b00032c000b00030000030c018000018601a600002601a6000026030c000300032c000b0001860000060000000aaa0000000aaa0300000300018000000603ae000b8001a60009800300000b00032c00002c02aa000a800026000026002e000b80030c000300002c000b000186000006002a00002a01240000240124000900002a000a800026000980002c00002c022800002800a2000880030000030001800000060024000900002400002400220008800028000028 0x200008000040000040008000008000000002c0000000980000000002c000000002c000000000c0000000006000000098000000000260000000b000000000b00000000000c00000000060000000026000000002600000003000000000b000000000006000000002a0000000082000000030000000000060000000b8000000009800000000b00000000002c0000000a8000000000260000000b8000000003000000000b000000000006000000002a000000002400000009000000000a800000000980000000002c00000000280000000880000000030000000000060000000900000000002400000008800000000028 0x2200000000240000000028000000010400002c0082000080002c000000002c00000000000003000000000180002600000000820000020104000100002c0000000000000300000000018000260000000026000000000c000000002c00000000060000000000000082000000020802000002000080000002002e000b80008200008001000001000104000004002a000a8000020000020002000080000c0000000004000100000600000000020000020104000004010400010000020000800002000080000400000400280000280022000880010000010001000000040004000100000400000400020000800008000008 0x12c000004010400098002080000080104000004000c000000000600000000820000800104000004012c0001000208000200020000020800800000820082000002008200000202080002000104000100008200000200000002080000000a8000000000000000000000008200008001040001000000000000012c00002c00820000800004000004000400010001040001000008000200010400000400080000080000000000000000000000080002000004000100000800000802080000080082000080000000000000000000000000000000000000000000000000000000000000 0x2080000080126000100022800002801240000240208000208008200008200a200088001260000040208000200030c00030000000000000000000000018600000601040000040000000000020800020000000000000000000000000000000000000000000000000000010400010001260009800000000000020800000802080002000000000000000800020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x20800020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x300000000030000000003000000000500000000050000000006000000000600000000050000000005000000000600000000050000000005000000000600000000040000000004000000000600000000050000000004000000000500000000040000000004000000000400000000030000000003000000000700000000050000000003000000000500000000050000000004000000000500000000040000000004000000000400000000040000000003000000000300000000040000000004000000000400000000040000000004000000000300000000030000000003000000000300000000030000000003
def vgTree6 : vaa := (.branch 960 (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (671088680,3,[40,vfp])) (.branch 80 (.leaf (570427520,3,[2176,vcp])) (.leaf (603979812,3,[36,67108868])))) (.branch 160 (.leaf (603982080,3,[2304,67109120])) (.branch 200 (.leaf (6442450950,3,[6,vhq])) (.leaf (ver,3,[768,vgw]))))) (.branch 360 (.branch 280 (.leaf (2717911168,4,[2176,570427520,vdu])) (.branch 320 (.leaf (9261023272,4,[40,671088680,vgx])) (.leaf (738197548,4,[44,67108868,vfp])))) (.branch 400 (.leaf (637536640,4,[2432,vcp,67109120])) (.branch 440 (.leaf (704645760,4,[2688,vcp,134218240])) (.leaf (4898949376,3,[2304,vb7])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (4898947108,3,[36,vfq])) (.branch 560 (.leaf (704643114,4,[42,33554434,vfp])) (.leaf (6543114246,4,[6,100663296,vfq])))) (.branch 640 (.leaf (738200320,4,[2816,67109120,134218240])) (.branch 680 (.leaf (13086229248,4,[768,201326592,vb7])) (.leaf (771754880,5,[2944,vcp,67109120,134218240]))))) (.branch 840 (.branch 760 (.leaf (637534246,4,[38,33554434,67108868])) (.branch 800 (.leaf (11442064000,5,[2688,704645760,vdu,vcy])) (.leaf (13623099436,5,[44,vfq,5033164844,vgx])))) (.branch 880 (.leaf (12884904704,3,[2816,vgw])) (.branch 920 (.leaf (7079987584,5,[2432,vdu,vb7,4932503936])) (.leaf (15804140416,7,[2944,771754880,vdu,vb7,vcy]))))))) (.branch 1440 (.branch 1200 (.branch 1080 (.branch 1000 (.leaf (6442450950,3,[6,2147483650])) (.branch 1040 (.leaf (ver,3,[768,ves])) (.leaf (2730,4,[130,520,2688])))) (.branch 1120 (.leaf (2730,4,[42,130,520])) (.branch 1160 (.leaf (6543114246,4,[6,100663296,vfr])) (.leaf (13623102208,5,[2816,738197504,vb7,vcy]))))) (.branch 1320 (.branch 1240 (.leaf (13086229248,4,[768,201326592,vcy])) (.branch 1280 (.leaf (7079985190,5,[38,637534208,vfr,vfq])) (.leaf (7079985190,6,[38,637534208,vfr,6543114246])))) (.branch 1360 (.leaf (6442451334,4,[6,384,vgu])) (.branch 1400 (.leaf (12884902668,4,[12,768,vhp])) (.leaf (13623102208,6,[2816,738197504,vcy,13086229248])))))) (.branch 1680 (.branch 1560 (.branch 1480 (.leaf (13623102208,5,[2816,vb7,5033165056,vcy])) (.branch 1520 (.leaf (7079985190,5,[38,vfr,vfq,4932501508])) (.leaf (7079987584,6,[2432,637534208,vdu,2717911168])))) (.branch 1600 (.leaf (6543114630,5,[6,384,100663296,vfo])) (.branch 1640 (.leaf (13086229260,5,[12,768,201326592,vgt])) (.leaf (13623099436,6,[44,738197504,vfq,4898947108]))))) (.branch 1800 (.branch 1720 (.leaf (13623099436,6,[44,738197504,vgx,9261023272])) (.branch 1760 (.leaf (7079987584,5,[2432,vdu,4362078592,4932501760])) (.leaf (13623099436,5,[44,4362076204,5033164804,vgx])))) (.branch 1840 (.leaf (671088680,3,[vfp,671088640])) (.branch 1880 (.leaf (603979812,3,[67108868,603979776])) (.leaf (570427520,3,[vcp,570425344]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK6 : vz 50163878830 4529850914 vgTree6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU6 : V 50163878830 4529850914 [46,2944,771751936,vfo,4362076420,vgt] 10 := vd (Q:=4529850914) (M:=50163878830) (A:=[46,2944,771751936,vfo,4362076420,vgt]) (K:=10) (target:=4529850914) (ngoal:=45634027916) (m60:=vfs) (guard:=vgN8) (binit:=8796386) (lanes:=[(45801802410,8),(41439725952,7),(47982837804,7),(49392126894,9)]) (vj vgKey6 vgTreeOK6) (by decide +kernel) (bc (vo rfl vgU0) (bc (vo rfl vgU1) (bc (vb 38575821281413090 vgU1 rfl) (bc (vo rfl vgU5) vc)))) (by decide +kernel)
def viz : vaa := (.branch 124 (.branch 62 (.branch 31 (.leaf (6817306,5,[26,vgNb,vb1,6815744])) (.leaf (2621450,3,[10,vgNc]))) (.branch 93 (.leaf (11012650,4,[vgNb,8390698,11010048])) (.leaf (2621450,3,[vgNc,2621440])))) (.branch 186 (.branch 155 (.leaf (10488360,4,[40,vgNb,10485760])) (.leaf (2621962,4,[vgNb,2621440,2621450]))) (.branch 217 (.leaf (10485800,3,[vgNc,10485760])) (.branch 248 (.leaf (2621962,3,[10,vgNb])) (.leaf (11010090,3,[vgNc,11010048]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK7 : vz 15208122 2100770 viz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU7 : V 15208122 2100770 [58,15204352,vgNb,vb1,vgNf] 8 := vd (Q:=2100770) (M:=15208122) (A:=[58,15204352,vgNb,vb1,vgNf]) (K:=8) (target:=2100770) (ngoal:=13107352) (m60:=vfg) (guard:=0) (binit:=0) (lanes:=[]) (vj (van viz) vgTreeOK7) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU8 : V 903086133 336855072 [53,889192448,17039361,68157444,vft] 8 := va (Q:=336855072) (M:=903086133) (A:=[53,889192448,17039361,68157444,vft]) (K:=8) (target:=336855072) (ngoal:=566231061) (m60:=vcx) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjd : V 13847860 1133600 [3328,212992,vdf,vgNa,vgN8] 8 := va (Q:=1133600) (M:=13847860) (A:=[3328,212992,vdf,vgNa,vgN8]) (K:=8) (target:=1133600) (ngoal:=12714260) (m60:=vfg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vah : V 834928689 268697632 [49,822083584,17039361,vft] 7 := va (Q:=268697632) (M:=834928689) (A:=[49,822083584,17039361,vft]) (K:=7) (target:=268697632) (ngoal:=566231057) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkl : V 13045809 327712 [200704,266241,8519712,vd5] 7 := vb 0x1711815330540644141d45e319 vah rfl
set_option maxRecDepth 10000 in
lemma vkm : V 13048945 330784 [3136,200704,vd5,266305,vgN8] 8 := va (Q:=330784) (M:=13048945) (A:=[3136,200704,vd5,266305,vgN8]) (K:=8) (target:=330784) (ngoal:=12718161) (m60:=vcx) (guard:=32) (binit:=32) (lanes:=[(13045809,8)]) (by decide +kernel) (bc (vo rfl vkl) vc) (by decide +kernel)
def vh3 : vaa := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (2884171,6,[11,262209,vgNb,2883584])) (.branch 62 (.leaf (2621450,3,[vgNc,2621440])) (.leaf (786435,3,[262145,786432])))) (.branch 124 (.leaf (2883595,4,[262145,vgNc,2883584])) (.branch 155 (.leaf (7079515,7,[27,262209,vgNb,vb1,7077888])) (.leaf (11010090,3,[vgNc,11010048]))))) (.branch 279 (.branch 217 (.leaf (10485800,3,[vgNc,10485760])) (.branch 248 (.leaf (9175075,3,[262145,9175040])) (.leaf (8650785,3,[262145,vc5])))) (.branch 310 (.leaf (11272235,4,[262145,vgNc,11272192])) (.branch 341 (.leaf (10747945,4,[262145,vgNc,10747904])) (.leaf (2621962,4,[vgNb,2621440,2621450])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (6815770,4,[vgNc,vdg,6815744])) (.branch 434 (.leaf (6815770,3,[vgNc,6815760])) (.leaf (4980755,4,[262145,vdg,4980736])))) (.branch 496 (.leaf (2884171,5,[262209,vgNb,2883584,2883595])) (.branch 527 (.leaf (7077915,5,[262145,vgNc,vdg,7077888])) (.leaf (4980755,3,[262145,4980752]))))) (.branch 651 (.branch 589 (.leaf (7077915,4,[262145,vgNc,7077904])) (.branch 620 (.leaf (2884171,6,[576,262209,vgNb,2883584])) (.leaf (2621450,3,[10,vgNc])))) (.branch 682 (.leaf (786435,3,[3,262145])) (.branch 713 (.leaf (2883595,4,[11,262145,vgNc])) (.leaf (15204410,3,[vgNc,15204368])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK16 : vz 15470331 2362914 vh3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vje : V 15470331 2362914 [59,15466496,262209,vgNb,vb1,vgNf] 10 := vd (Q:=2362914) (M:=15470331) (A:=[59,15466496,262209,vgNb,vb1,vgNf]) (K:=10) (target:=2362914) (ngoal:=13107417) (m60:=vig) (guard:=vgN8) (binit:=8788065) (lanes:=[(15208122,9),(7079643,9),(11274987,9),(13372659,9)]) (vj (van vh3) vgTreeOK16) (by decide +kernel) (bc (vo rfl vgU7) (bc (vb 0x50460841971d825529329d4de55b199 vgU8 rfl) (bc (vb 0x180460940d210804c197201251282396495 vjd rfl) (bc (vb 0x1804611204c1971c529104b31430118d vkm rfl) vc)))) (by decide +kernel)
lemma vhu : V 10750569 2361888 [41,2624,262209,vgNb] 7 := va (Q:=2361888) (M:=10750569) (A:=[41,2624,262209,vgNb]) (K:=7) (target:=2361888) (ngoal:=8388681) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU20 : V 766771245 204734496 [45,754974720,17039361,68157444,136314888] 7 := va (Q:=204734496) (M:=766771245) (A:=[45,754974720,17039361,68157444,136314888]) (K:=7) (target:=204734496) (ngoal:=562036749) (m60:=vfg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU23 : V 11983725 3459616 [45,2880,184320,266305,vgNa,vgNd] 10 := va (Q:=3459616) (M:=11983725) (A:=[45,2880,184320,266305,vgNa,vgNd]) (K:=10) (target:=3459616) (ngoal:=8524109) (m60:=vfs) (guard:=vgN8) (binit:=9320610) (lanes:=[(10750569,8),(11537196,8),(9850917,7),(9853248,7)]) (by decide +kernel) (bc (vo rfl vhu) (bc (vb 51942549 vhu rfl) (bc (vb 0x904f1611cd2d34605065e4 vgU3 rfl) (bc (vb 0x4f0871550891cd2e146048c5e4 vgU3 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU24 : V 12516335 3459618 [47,3008,192512,266305,532610,vgNa,vgNd] 11 := va (Q:=3459618) (M:=12516335) (A:=[47,3008,192512,266305,532610,vgNa,vgNd]) (K:=11) (target:=3459618) (ngoal:=9056717) (m60:=0x7ffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(11983725,11)]) (by decide +kernel) (bc (vo rfl vgU23) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkn : V 5858710 1131522 [1408,90112,532610,vgNa,5767168] 8 := vb 0x804609e11821929334339b4154c541d vgU8 rfl
set_option maxRecDepth 10000 in
lemma vko : V 208050 68642 [3200,8322,133152,204800] 7 := vb 0xe0530d211815618824b24c406 vhu rfl
set_option maxRecDepth 10000 in
lemma vkp : V 14380470 1133602 [3456,221184,14155776,532610,vgNa,vgN8] 10 := va (Q:=1133602) (M:=14380470) (A:=[3456,221184,14155776,532610,vgNa,vgN8]) (K:=10) (target:=1133602) (ngoal:=13246868) (m60:=vd6) (guard:=vgN8) (binit:=9054305) (lanes:=[(13847860,9),(5858710,9),(208050,8),(5768598,8)]) (by decide +kernel) (bc (vo rfl vjd) (bc (vo rfl vkn) (bc (vo rfl vko) (bc (vb 0x805309711814b2054d951d09e vah rfl) vc)))) (by decide +kernel)
lemma vca : V 704645802 vei [42,704643072,vfh,134218248] 7 := va (Q:=vei) (M:=704645802) (A:=[42,704643072,vfh,134218248]) (K:=7) (target:=vei) (ngoal:=536871048) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vb0 : V 9853248 1329152 [151552,9699328,266304,vcz] 7 := va (Q:=1329152) (M:=9853248) (A:=[151552,9699328,266304,vcz]) (K:=7) (target:=1329152) (ngoal:=8524096) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkq : V 174762 35362 [42,172032,8322,33288] 6 := va (Q:=35362) (M:=174762) (A:=[42,172032,8322,33288]) (K:=6) (target:=35362) (ngoal:=139400) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjf : V 10750569 2361888 [41,10747904,262209,vgNb] 6 := va (Q:=2361888) (M:=10750569) (A:=[41,10747904,262209,vgNb]) (K:=6) (target:=2361888) (ngoal:=8388681) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgg : V 191406 51746 [46,188416,8322,16644,33288] 8 := va (Q:=51746) (M:=191406) (A:=[46,188416,8322,16644,33288]) (K:=8) (target:=51746) (ngoal:=139660) (m60:=vfg) (guard:=2080) (binit:=2145) (lanes:=[(174762,7),(183084,7)]) (by decide +kernel) (bc (vo rfl vkq) (bc (vb 871447039665240 vjf rfl) vc)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU37 : V 14114112 1395712 [217088,vet,266304,vcz,vbq] 8 := va (Q:=1395712) (M:=14114112) (A:=[217088,vet,266304,vcz,vbq]) (K:=8) (target:=1395712) (ngoal:=12718400) (m60:=vfg) (guard:=32) (binit:=32) (lanes:=[(9853248,8)]) (by decide +kernel) (bc (vo rfl vb0) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU38 : V 771943342 234932770 [46,188416,771751936,33562754,67125508,134251016] 10 := va (Q:=234932770) (M:=771943342) (A:=[46,188416,771751936,33562754,67125508,134251016]) (K:=10) (target:=234932770) (ngoal:=537010572) (m60:=vd6) (guard:=133152) (binit:=137378) (lanes:=[(704645802,8),(637692288,8),(191406,9)]) (by decide +kernel) (bc (vo rfl vca) (bc (vb 110391949270300126 vb0 rfl) (bc (vo rfl vgg) vc))) (by decide +kernel)
lemma vhv : V 13847808 1133568 [212992,vdf,vcz,vbq] 6 := va (Q:=1133568) (M:=13847808) (A:=[212992,vdf,vcz,vbq]) (K:=6) (target:=1133568) (ngoal:=12714240) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU44 : V 11983725 3459616 [2880,184320,11796480,266305,vgNa,vgNd] 10 := va (Q:=3459616) (M:=11983725) (A:=[2880,184320,11796480,266305,vgNa,vgNd]) (K:=10) (target:=3459616) (ngoal:=8524109) (m60:=vfs) (guard:=vgN8) (binit:=9320610) (lanes:=[(9850917,8),(10915881,8),(183084,7),(11537196,7)]) (by decide +kernel) (bc (vb 118001996 vb0 rfl) (bc (vb 1984143025571094 vb0 rfl) (bc (vb 0x980d214c2172512863953cf0c9 vhv rfl) (bc (vb 0x980d214c217251286396203 vhv rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU45 : V 12516335 3459618 [3008,192512,12320768,266305,532610,vgNa,vgNd] 11 := va (Q:=3459618) (M:=12516335) (A:=[3008,192512,12320768,266305,532610,vgNa,vgNd]) (K:=11) (target:=3459618) (ngoal:=9056717) (m60:=0x7ffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(11983725,11)]) (by decide +kernel) (bc (vo rfl vgU44) vc) (by decide +kernel)
lemma vj9 : V 5592405 1393664 [1344,86016,vb2,266305,vgNa] 7 := va (Q:=1393664) (M:=5592405) (A:=[1344,86016,vb2,266305,vgNa]) (K:=7) (target:=1393664) (ngoal:=4198741) (m60:=vcx) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU49 : V 65535 1993 [15,240,3840,4369,8738,17476] 9 := va (Q:=1993) (M:=65535) (A:=[15,240,3840,4369,8738,17476]) (K:=9) (target:=1993) (ngoal:=63542) (m60:=vd6) (guard:=2080) (binit:=2145) (lanes:=[(48059,8),(56797,8)]) (by decide +kernel) (bc (vb 0xf04d08409110914714a1cb1151531dc2d704334136e3c504605b3da2de3ed04804c0713ce3c2 vj9 rfl) (bc (vb 0x200300400610800918a10c01a19b29c11e32036d3a23e432c3ae3f1 vgU0 rfl) vc)) (by decide +kernel)
def vh4 : vaa := (.branch 434 (.branch 217 (.branch 93 (.branch 31 (.leaf (45,3,[5,9])) (.branch 62 (.leaf (390,3,[6,130])) (.leaf (557,3,[5,521])))) (.branch 155 (.branch 124 (.leaf (1414,3,[6,1154])) (.leaf (1599,5,[7,56,521,1042]))) (.branch 186 (.leaf (1991,5,[7,448,577,1154])) (.leaf (365,4,[5,73,320]))))) (.branch 310 (.branch 248 (.leaf (438,4,[6,48,146])) (.branch 279 (.leaf (877,4,[5,320,585])) (.leaf (1462,4,[6,48,1170])))) (.branch 372 (.branch 341 (.leaf (837,4,[5,64,577])) (.leaf (1078,4,[6,16,1042]))) (.branch 403 (.leaf (45,3,[9,40])) (.leaf (390,3,[130,384])))))) (.branch 651 (.branch 527 (.branch 465 (.leaf (1991,5,[7,64,577,1154])) (.branch 496 (.leaf (557,3,[1,40,521])) (.leaf (45,3,[1,9,40])))) (.branch 589 (.branch 558 (.leaf (1599,5,[7,16,521,1042])) (.leaf (1414,3,[2,384,1154]))) (.branch 620 (.leaf (390,3,[2,130,384])) (.leaf (557,4,[40,45,521]))))) (.branch 744 (.branch 682 (.leaf (1414,4,[384,390,1154])) (.branch 713 (.leaf (63,4,[9,18,56])) (.leaf (455,4,[65,130,448])))) (.branch 806 (.branch 775 (.leaf (45,3,[5,9,41])) (.leaf (557,3,[5,521,553]))) (.branch 837 (.leaf (390,3,[6,130,386])) (.leaf (1414,3,[6,1154,1410])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK56 : vz 2047 1676 vh4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vel : V 2047 1676 [7,56,448,585,1170] 8 := vd (Q:=1676) (M:=2047) (A:=[7,56,448,585,1170]) (K:=8) (target:=1676) (ngoal:=371) (m60:=1073741823) (guard:=0) (binit:=0) (lanes:=[]) (vj (van vh4) vgTreeOK56) (by decide +kernel) (vc) (by decide +kernel)
lemma vka : V 10652200 2132512 [40,163840,10485760,vgNd] 5 := va (Q:=2132512) (M:=10652200) (A:=[40,163840,10485760,vgNd]) (K:=5) (target:=2132512) (ngoal:=8519688) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vh5 : vaa := (.branch 403 (.branch 186 (.branch 93 (.branch 31 (.leaf (325,3,[65,320])) (.branch 62 (.leaf (365,4,[40,73,320])) (.leaf (325,3,[5,65,321])))) (.branch 124 (.leaf (390,3,[6,130,386])) (.branch 155 (.leaf (325,3,[5,65])) (.leaf (325,3,[1,65,320]))))) (.branch 279 (.branch 217 (.leaf (390,3,[6,130])) (.branch 248 (.leaf (902,3,[6,642,898])) (.leaf (566,3,[2,48,530])))) (.branch 341 (.branch 310 (.leaf (54,3,[2,18,48])) (.leaf (54,3,[18,48]))) (.branch 372 (.leaf (365,3,[105,320])) (.leaf (390,3,[130,384])))))) (.branch 589 (.branch 496 (.branch 434 (.leaf (54,3,[6,18,50])) (.branch 465 (.leaf (902,3,[2,384,642])) (.leaf (390,3,[2,130,384])))) (.branch 527 (.leaf (54,3,[6,18])) (.branch 558 (.leaf (455,4,[65,130,448])) (.leaf (455,4,[7,65,130]))))) (.branch 682 (.branch 620 (.leaf (566,3,[6,530,562])) (.branch 651 (.leaf (566,4,[48,54,530])) (.leaf (902,4,[384,390,642])))) (.branch 744 (.branch 713 (.leaf (365,4,[5,40,73,329])) (.leaf (365,4,[1,40,73,320]))) (.branch 775 (.leaf (325,3,[1,65,321])) (.leaf (575,4,[7,57,530])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK63 : vz 2047 1748 vh5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vkr : V 2047 1748 [7,56,448,73,658] 8 := vd (Q:=1748) (M:=2047) (A:=[7,56,448,73,658]) (K:=8) (target:=1748) (ngoal:=299) (m60:=1073741823) (guard:=32) (binit:=34) (lanes:=[(1974,6)]) (vj (van vh5) vgTreeOK63) (by decide +kernel) (bc (vb 0x4408604d1100921931d621828c2b1043385508 vka rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU66 : V 869007411 302252066 [51,855638016,17039361,34078722,vft] 8 := va (Q:=302252066) (M:=869007411) (A:=[51,855638016,17039361,34078722,vft]) (K:=8) (target:=302252066) (ngoal:=566755345) (m60:=vcx) (guard:=32) (binit:=32) (lanes:=[(834928689,8)]) (by decide +kernel) (bc (vo rfl vah) vc) (by decide +kernel)
def vgKey67 : Nat → List W → Nat := va0 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0xaaa0000240240002aaaa280035d6501a8004a000d3490001248000000d400128128003503500068068000c40c40012012000210210002aa8000084002100aaa00002400090001201200451000008a200001501500028028000440440 0x820000200200000002a000001041010800420001041000104000000084000080080001001000080080000400400020020000100100000a8000080002000082000020000800010010000410000002200000100100008008000040040 0x22a00002400000000a8000000410401200048000834800012000000009000020020000400400068000000c40000012000000210000000208000084000000208000024000000012000004400000008200000400400028000000440000 0x2082080020d6001a80000000d00000000000000000000128000003500000000000000000000000000000000000000820000000000000a80000000000000000000000000000000000001500000000000000000000 0x820820003500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x2a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x60000000c0000003000000050000000c000000100000001800000030000000800000010000000180000003000000060000000c000000200000003000000080000000c0000001800000030000000600000010000000180000003
def vgTree67 : vaa := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (vdh,3,[262208,vgNe])) (.branch 62 (.leaf (5244160,3,[vbz,5242880])) (.leaf (5506368,4,[262208,vbz,vb2])))) (.branch 124 (.leaf (4526080,3,[69632,266240])) (.branch 155 (.leaf (4526080,3,[266240,vgNe])) (.leaf (147492,3,[131104,147456]))))) (.branch 279 (.branch 217 (.leaf (9437220,3,[8388640,9437184])) (.branch 248 (.leaf (5591040,4,[266240,1064960,vb2])) (.leaf (8650785,3,[8388640,vc5])))) (.branch 310 (.leaf (5591040,4,[86016,266240,1064960])) (.branch 341 (.leaf (8652864,3,[262208,vc5])) (.leaf (9439488,3,[vbz,9437184])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (12848192,3,[262208,vd5])) (.branch 434 (.leaf (13634816,3,[vbz,vdf])) (.leaf (13897024,4,[262208,vbz,vet])))) (.branch 496 (.leaf (9701696,4,[262208,vbz,9699328])) (.branch 527 (.leaf (3392,3,[2112,2304])) (.leaf (149760,3,[133120,147456]))))) (.branch 651 (.branch 589 (.leaf (216356,4,[16644,134432,212992])) (.branch 620 (.leaf (13893669,6,[8650785,9437220,vet])) (.leaf (220517,5,[4161,16644,134496,217088])))) (.branch 682 (.leaf (5592389,6,[1344,86016,266305,vgNa,vb2])) (.branch 713 (.leaf (9439488,3,[vgN6,9437184])) (.leaf (5591040,3,[266240,1134592])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK67 : vz 14114165 1395744 vgTree67 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vkb : V 14114165 1395744 [3392,217088,vet,266305,vgNa,vgN8] 10 := vd (Q:=1395744) (M:=14114165) (A:=[3392,217088,vet,266305,vgNa,vgN8]) (K:=10) (target:=1395744) (ngoal:=12718421) (m60:=vd6) (guard:=133152) (binit:=141473) (lanes:=[(13847860,9),(5592405,8),(13045809,8)]) (vj vgKey67 vgTreeOK67) (by decide +kernel) (bc (vo rfl vjd) (bc (vo rfl vj9) (bc (vo rfl vkl) vc))) (by decide +kernel)
lemma vkc : V 374867350 370148354 [22,1408,5767168,34078850,68157700] 8 := va (Q:=370148354) (M:=374867350) (A:=[22,1408,5767168,34078850,68157700]) (K:=8) (target:=370148354) (ngoal:=4718996) (m60:=vfg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vks : V 838864050 301992994 [50,3200,vfh,536872992] 7 := vb 0x5c0c50de15a1c424b2462c22dd vca rfl
set_option maxRecDepth 10000 in
lemma vgU72 : V 855641331 301992994 [51,3264,16777281,vfh,536872992] 8 := va (Q:=301992994) (M:=855641331) (A:=[51,3264,16777281,vfh,536872992]) (K:=8) (target:=301992994) (ngoal:=553648337) (m60:=vfg) (guard:=32) (binit:=32) (lanes:=[(838864050,8)]) (by decide +kernel) (bc (vo rfl vks) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU74 : V 839068850 302058530 [50,3200,204800,33562754,537004064] 8 := va (Q:=302058530) (M:=839068850) (A:=[50,3200,204800,33562754,537004064]) (K:=8) (target:=302058530) (ngoal:=537010320) (m60:=vcx) (guard:=32) (binit:=32) (lanes:=[(838864050,8)]) (by decide +kernel) (bc (vo rfl vks) vc) (by decide +kernel)
def vh6 : vaa := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (106431872,6,[1408,5768576,vdv,68157696])) (.branch 62 (.leaf (106431872,5,[1408,5767168,vdv,68157696])) (.leaf (5244160,3,[1280,vbz])))) (.branch 124 (.leaf (5768576,4,[1408,524416,vbz])) (.branch 155 (.leaf (106431894,7,[22,1408,5767168,34078850,68157700])) (.leaf (1170,3,[18,130]))))) (.branch 279 (.branch 217 (.leaf (651693440,6,[3456,vdv,68157696,551028736])) (.branch 248 (.leaf (1170,3,[130,1152])) (.leaf (1430,4,[130,260,1408])))) (.branch 310 (.leaf (9439488,3,[2304,vbz])) (.branch 341 (.leaf (13634816,3,[3328,vbz])) (.leaf (9963904,4,[2432,524416,vbz])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (14159232,4,[3456,524416,vbz])) (.branch 434 (.leaf (583535744,4,[3200,vdv,549980160])) (.leaf (1430,4,[22,130,260])))) (.branch 496 (.leaf (100664726,6,[1408,1430,vfh,67109124])) (.branch 527 (.leaf (651690038,5,[54,34078722,68157444,551026720])) (.leaf (33555602,4,[18,1170,vfh]))))) (.branch 651 (.branch 589 (.leaf (647495718,5,[38,34078722,68157444,546832416])) (.branch 620 (.leaf (100664726,5,[22,1408,vfh,67109124])) (.leaf (647498112,6,[2432,vdv,68157696,546834816])))) (.branch 682 (.leaf (651693440,6,[3456,vdv,68157696,551030144])) (.branch 713 (.leaf (3250,4,[50,130,2080])) (.leaf (38274194,5,[18,1170,4718592,34078850])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK76 : vz 920128950 370150434 vh6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vkt : V 920128950 370150434 [54,3456,14155776,34078850,68157700,545261600] 10 := vd (Q:=370150434) (M:=920128950) (A:=[54,3456,14155776,34078850,68157700,545261600]) (K:=10) (target:=370150434) (ngoal:=549978516) (m60:=vfs) (guard:=vgN8) (binit:=8788065) (lanes:=[(374867350,9),(886050100,9),(851971250,9),(905973174,9)]) (vj (van vh6) vgTreeOK76) (by decide +kernel) (bc (vo rfl vkc) (bc (vb 0x550c50c914f1d724b2d035815b2dd45e vgg rfl) (bc (vb 27691527869345408409 vgU72 rfl) (bc (vb 87663149359318017051 vgU74 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkd : V 4981971 263170 [1216,262209,524418,4980736] 7 := vb 0x1705311814b1851c105d4d91de vah rfl
set_option maxRecDepth 10000 in
lemma vke : V 5059795 328706 [1216,77824,4980736,266305,532610] 8 := va (Q:=328706) (M:=5059795) (A:=[1216,77824,4980736,266305,532610]) (K:=8) (target:=328706) (ngoal:=4731089) (m60:=vf9) (guard:=32) (binit:=32) (lanes:=[(4981971,8)]) (by decide +kernel) (bc (vo rfl vkd) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vku : V 13581555 330786 [3264,208896,13369344,266305,532610,vgN8] 10 := va (Q:=330786) (M:=13581555) (A:=[3264,208896,13369344,266305,532610,vgN8]) (K:=10) (target:=330786) (ngoal:=13250769) (m60:=vfi) (guard:=545392672) (binit:=562436258) (lanes:=[(208050,8),(4981971,8),(5059795,9),(13048945,9),(13578291,9)]) (by decide +kernel) (bc (vo rfl vko) (bc (vo rfl vkd) (bc (vo rfl vke) (bc (vo rfl vkm) (bc (vb 0x1704b1511981d2046314348307 vke rfl) vc))))) (by decide +kernel)
lemma vkv : V 22554169365 4296359936 [21,vb2,vih,1074008065,4296032260] 7 := va (Q:=4296359936) (M:=22554169365) (A:=[21,vb2,vih,1074008065,4296032260]) (K:=7) (target:=4296359936) (ngoal:=18257809429) (m60:=vcx) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU85 : V 13045809 327712 [49,vd5,266241,8519712] 5 := va (Q:=327712) (M:=13045809) (A:=[49,vd5,266241,8519712]) (K:=5) (target:=327712) (ngoal:=12718097) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vh7 : vaa := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (8650785,3,[262145,vc5])) (.branch 62 (.leaf (10748521,6,[41,262209,vgNb,10747904])) (.leaf (8650849,3,[262209,vc5])))) (.branch 124 (.leaf (163880,3,[40,32776,163848])) (.branch 155 (.leaf (164392,3,[40,33288,164360])) (.leaf (8785953,4,[135168,266241,vc5]))))) (.branch 279 (.branch 217 (.leaf (8786017,4,[135168,266305,vc5])) (.branch 248 (.leaf (617,3,[41,520,585])) (.leaf (10485800,3,[40,vgNc,10485768])))) (.branch 310 (.leaf (10486312,3,[40,vgNb,10486280])) (.branch 341 (.leaf (168553,4,[41,33288,168001])) (.leaf (167977,3,[41,32776,167945])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (168553,3,[41,33288,168521])) (.branch 434 (.leaf (163880,3,[32776,163840])) (.leaf (8785953,3,[397313,vc5])))) (.branch 496 (.leaf (8650785,3,[33,262145])) (.branch 527 (.leaf (8786017,3,[397377,vc5])) (.leaf (164392,3,[8,33288,163840]))))) (.branch 651 (.branch 589 (.leaf (163880,3,[8,32776,163840])) (.branch 620 (.leaf (10485800,3,[vgNc,10485760])) (.leaf (10485800,3,[40,vgNc])))) (.branch 682 (.leaf (10650152,3,[40,vgNd,10650120])) (.branch 713 (.leaf (10649640,3,[40,2129928,10649608])) (.leaf (163880,3,[40,32776])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK87 : vz 10918505 2394656 vh7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vkw : V 10918505 2394656 [41,167936,10747904,266305,vgNd] 8 := vd (Q:=2394656) (M:=10918505) (A:=[41,167936,10747904,266305,vgNd]) (K:=8) (target:=2394656) (ngoal:=8523849) (m60:=vfg) (guard:=0) (binit:=0) (lanes:=[]) (vj (van vh7) vgTreeOK87) (by decide +kernel) (vc) (by decide +kernel)
lemma vkf : V 2990 2594 [46,130,260,520] 5 := va (Q:=2594) (M:=2990) (A:=[46,130,260,520]) (K:=5) (target:=2594) (ngoal:=396) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU91 : V 187200 51712 [184320,4160,16640,33280] 5 := va (Q:=51712) (M:=187200) (A:=[184320,4160,16640,33280]) (K:=5) (target:=51712) (ngoal:=135488) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU93 : V 162240 18432 [159744,4160,8320,16640] 5 := va (Q:=18432) (M:=162240) (A:=[159744,4160,8320,16640]) (K:=5) (target:=18432) (ngoal:=143808) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkx : V 9320640 264192 [143360,9175040,266304,532608] 5 := va (Q:=264192) (M:=9320640) (A:=[143360,9175040,266304,532608]) (K:=5) (target:=264192) (ngoal:=9056448) (m60:=16383) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vky : V 921326 132808 [14,224,131618,526472,917504] 8 := vb 0x430490cf10714410a1d004d10628c2920533551171d841f2822884ce4e410b111121123 vgg rfl
def vgKey100 : Nat → List W → Nat := va0 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0xa2a00002eec00000577000aa0a000155540001801800005050000aa00a0015541400002ffc0000577000700700000e6e0002802800005d8580000aee0000a0a000002b80000055500000a0a0000154000002ffc000057700000aee0015414000282aa80055005000a00aa0001c1c000034340000383800009090000141540002aaa80030030000a0aa00000c0c00028282800005550000aaa0001400140002a8280002828000a00a00001401400002a8000005050000a0a0 0x2220000002c00000007000000a0000001400000018000000500000000a000000140000047c000000700000070000000e00000028000000058000000e000020200000028000000050000000a00000140000003c000000070000000e000001400000002800000050000000a000001c00000034000000380000009000000014000000280000030000000a0000000c0000000280000005000000a000000014000000280000028000000a000000014000002800000005000000a0 0xa0000000888000000700002a020000544400010010000040400002a00200054404000007fc00000770001001000002220002002000001101000000a00000a00000000880000005000000808000011000000047c00000700000004400044040000002800011001000000a000004040000040400000808000010100000014000000280001001000020220000040400008080800000500000222000040004000088080000808000200200000400400000880000010100002020 0xccc00000111000a202000144440000000000000000000a2002001444040000088800001110005005000004440000000000001981800002220000000000002a8000004440000000000000000000008880000111000000e0000000000008088800000000002002200000000000000000001010000000000000404400008888000000000000000000000000000000000001110000000000000000000000000000000000000000000000000000000000000000000000 0x2c000000013300000000000000000000000000000000000000000000000000022200000444000000000000e00000000000000580000000aaa00000000000000000000000000000000000000000002220000044400000222000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0 0x600000014000000300000004000000080000000c00000018000000400000008000000140000002800000050000000c0000000c000000280000006000000060000001400000020000000300000006000000180000003000000060000000600000010000000180000004000000060000000c0000002000000030000000800000010000000180000003000000060000000c000000200000003000000060000000c000000180000003000000060000000c000000180000003
def vgTree100 : vaa := (.branch 744 (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (41120,3,[160,8224])) (.branch 62 (.leaf (2570,3,[10,514])) (.leaf (2720,3,[160,544])))) (.branch 124 (.leaf (40970,3,[10,8194])) (.branch 155 (.leaf (655520,3,[160,131104])) (.leaf (20560,3,[80,4112]))))) (.branch 279 (.branch 217 (.leaf (43530,3,[10,8706])) (.branch 248 (.leaf (655370,3,[10,131074])) (.leaf (43680,3,[160,8736])))) (.branch 310 (.leaf (2730,4,[10,160,546])) (.branch 341 (.leaf (657930,3,[10,131586])) (.leaf (24672,3,[96,8224])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (658080,3,[160,131616])) (.branch 434 (.leaf (393312,3,[96,131104])) (.leaf (43690,4,[10,160,8738])))) (.branch 496 (.leaf (41130,4,[10,160,8226])) (.branch 527 (.leaf (37008,3,[144,4112])) (.leaf (28784,4,[112,4112,8224]))))) (.branch 651 (.branch 589 (.leaf (53456,3,[208,4112])) (.branch 620 (.leaf (57568,3,[224,8224])) (.leaf (655530,4,[10,160,131106])))) (.branch 682 (.leaf (696330,3,[10,139266])) (.branch 713 (.leaf (658090,4,[10,160,131618])) (.leaf (696480,3,[160,139296]))))))) (.branch 1116 (.branch 930 (.branch 837 (.branch 775 (.leaf (2798,6,[14,68,224,546])) (.branch 806 (.leaf (2798,6,[14,224,546,2184])) (.leaf (3071,6,[240,287,546,2184])))) (.branch 868 (.leaf (2720,3,[160,2176])) (.branch 899 (.leaf (2570,3,[10,2056])) (.leaf (2730,4,[10,160,2184]))))) (.branch 1023 (.branch 961 (.leaf (2784,5,[160,544,2720])) (.branch 992 (.leaf (20560,3,[4112,20480])) (.leaf (2798,6,[14,160,546,2730])))) (.branch 1054 (.leaf (47883,5,[11,8706,13059,45056])) (.branch 1085 (.leaf (655520,3,[160,524416])) (.leaf (29552,6,[112,4368,8736,28672])))))) (.branch 1302 (.branch 1209 (.branch 1147 (.leaf (458864,5,[112,65552,327760])) (.branch 1178 (.leaf (2798,5,[14,238,546,2184])) (.leaf (3071,5,[287,511,546,2184])))) (.branch 1240 (.leaf (698890,4,[10,172546,664066])) (.branch 1271 (.leaf (696330,4,[10,172034,663554])) (.leaf (41120,3,[160,32896]))))) (.branch 1395 (.branch 1333 (.leaf (393312,3,[96,262208])) (.branch 1364 (.leaf (699040,4,[160,172576,664096])) (.leaf (696480,4,[160,172064,663584])))) (.branch 1426 (.leaf (2798,6,[14,224,546,614])) (.branch 1457 (.leaf (48048,5,[176,8736,13104,45056])) (.leaf (20816,3,[4368,20480]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK100 : vz vgN9 145096 vgTree100 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU100 : V vgN9 145096 vgA1 11 := vd (Q:=145096) (M:=vgN9) (A:=vgA1) (K:=11) (target:=145096) (ngoal:=903479) (m60:=0xffffffffffffffffffffffff) (guard:=585610922974906400) (binit:=622225009230883171) (lanes:=[(489223,8),(56589,6),(489328,9),(61152,7),(52428,6),(838668,6),(855309,6),(908544,6),(61166,9),(921326,9)]) (vj vgKey100 vgTreeOK100) (by decide +kernel) (bc (vb 0x430450c60470c904b1cc0cd24f0511d20d33552573d805f1e10e34e4 vkv rfl) (bc (vb 0x430450c60470c904b1cc0cd24f0511d20d33552573d805f1e10e34e4 vgU85 rfl) (bc (vb 0x1f0430450cb0411441861d120720c2233133563983d71cd4501d24e450e1cf1e1 vkw rfl) (bc (vb 0x430450cb0471440461c220d1cc21335039241f3a12234e451858f vkq rfl) (bc (vb 0x430490cf11714518a1d005818628c2923133550c71cd41f2a11e34e40cb0510c8 vgU91 rfl) (bc (vb 0x430490cf11714518b1d105824618c1923133550c73cd1df0e13c84ce4e40500e3 vgU93 rfl) (bc (vb 0x140430580d312314918b1d114824f18c3063552573c530e4610d200d01f0500020e4004 vkx rfl) (bc (vb 0x430450c605f0c918b1d10c724f0cc0c83133552583d40cd4610d23ce3e458a5900e3 vkx rfl) (bc (vb 0x430490cf10714410a1d004d10628c29205334210810e41f2a11234e451858b511 vgg rfl) (bc (vo rfl vky) vc)))))))))) (by decide +kernel)
lemma vi0 : V 15208122 2100770 [58,3712,524418,vb1,vgNf] 8 := va (Q:=2100770) (M:=15208122) (A:=[58,3712,524418,vb1,vgNf]) (K:=8) (target:=2100770) (ngoal:=13107352) (m60:=vfg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjg : V 13048945 330784 [49,200704,vd5,266305,vcg] 7 := va (Q:=330784) (M:=13048945) (A:=[49,200704,vd5,266305,vcg]) (K:=7) (target:=330784) (ngoal:=12718161) (m60:=vcx) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjh : V 7079616 2360832 [1728,262208,524416,vgN7] 5 := vb 0x4b0970c71531c32142462d6 vkf rfl
set_option maxRecDepth 10000 in
lemma vji : V 11274944 2361856 [2752,262208,524416,vgN6] 5 := vb 0x560980c71531c32142462c2 vkf rfl
set_option maxRecDepth 10000 in
lemma vjj : V 14945856 2362880 [3648,262208,vgN7,vgN6] 5 := vb 56036827276862551 vka rfl
lemma vgU110 : V 10226112 1312768 [10223616,262208,524416,vbz] 5 := va (Q:=1312768) (M:=10226112) (A:=[10223616,262208,524416,vbz]) (K:=5) (target:=1312768) (ngoal:=8913344) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey112 : Nat → List W → Nat := va0 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x118158002302300042043080840a690108148000300b2c066066000cc0ec00188188003103900042053480840a690000158002100084026036d804406590108108001101100046057580840a69011815d600300b2c0420534800c02cb01181580031031000620018804c06c00018059600200a28026000d80000ac00098002600000b2c022032000840a40011800560230008c0000145000c02cb010810c2011011000000145008400290018001602102100006000180840021 0x1580000023000000010800000290000148000000b00002002000040040000800800010010000005200000002900000480000000840000360000006400000108000001100000001580000029000000560000002c00000148000000b00001580000031000000018800006c00000001600000a00000000d800008400000002600000104000032000000a40000000560000008c0000041000002c000000042000011000000005000000290000001600002100000000180000021 0x8048000100100000042000000a4000080480001001040040040000800800080188001003900002002080000a40000010800010000400200208004004100080080001001000000560000400410000158000000b0000005200004004100100100010010000200008000800800000058000000a28004000100000880001000040000020802002000080080000100004002000080000140000002cb00001080010010000000041008000200010000402002000004000100800020 0x1081080021021000020020800400410108108000200208020066000400ec00100188002003900040041000040041000000000000000000400410040041900000000000000000020020808008200008008200100104002002080080082010010000200200004000100040040000080096002002080200008000000000080002000000b00022022000840840010000400200008000000000004004101001040000000000000000000000000000000000000000000000000000000 0x402490000000000300b00040066000800ec00000000000000000042052000800a600000000000000000020020d80000000000000000000000000400410084002900100104002002080400410000c000b010810800000000000000000044044000100104000000000000000000000000000000000000000000000000000000000000000000000000000000008008200000000000000000000000000000000000000000000000000000000000000 0x400570000000000100104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x80000001000000020000000600000008000000140000002800000050000000800000010000000300000005000000060000000c000000300000004000000060000000c0000003800000060000000e000000140000003000000060000000a000000100000002000000050000000a0000001000000020000000300000008000000100000002000000040000000800000010000000180000006000000080000000c000000180000003000000060000000c000000180000003
def vgTree112 : vaa := (.branch 744 (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (8650785,3,[33,8388640])) (.branch 62 (.leaf (786435,3,[3,524290])) (.leaf (8652864,3,[2112,vgN6])))) (.branch 124 (.leaf (786443,3,[11,524290])) (.branch 155 (.leaf (8650793,3,[41,8388640])) (.leaf (650,3,[10,130]))))) (.branch 279 (.branch 217 (.leaf (vdh,3,[1088,vgN7])) (.branch 248 (.leaf (8652897,4,[33,2112,vgNf])) (.leaf (787147,6,[704,715,262209,524418])))) (.branch 310 (.leaf (650,3,[130,640])) (.branch 341 (.leaf (9175075,4,[35,524290,8388640])) (.leaf (9175083,4,[43,524290,8388640])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (8653376,4,[2624,vgN6,8652864])) (.branch 434 (.leaf (4458048,4,[1600,vgN7,vdh])) (.leaf (715,4,[65,130,704])))) (.branch 496 (.leaf (4980755,4,[19,524290,vdg])) (.branch 527 (.leaf (2752,3,[2112,2176])) (.leaf (4980763,4,[27,524290,vdg]))))) (.branch 651 (.branch 589 (.leaf (524938,4,[640,650,524418])) (.branch 620 (.leaf (787147,5,[11,704,262219,524418])) (.leaf (4982464,5,[1728,524416,vgN7,vdh])))) (.branch 682 (.leaf (12845105,4,[49,vdg,8388640])) (.branch 713 (.leaf (12848192,4,[3136,vgN7,vgN6])) (.leaf (9177792,5,[2752,524416,vgN6,8652864]))))))) (.branch 1116 (.branch 930 (.branch 837 (.branch 775 (.leaf (787147,6,[11,262209,524418,786443])) (.branch 806 (.leaf (8653417,6,[41,2624,262209,vgNf])) (.leaf (787147,5,[11,704,262209,524418])))) (.branch 868 (.leaf (9177835,7,[43,2752,262209,524418,vgNf])) (.branch 899 (.leaf (8653417,6,[41,262209,vgNf,8650793])) (.leaf (9177835,7,[43,2752,262209,524418,8391392]))))) (.branch 1023 (.branch 961 (.leaf (vdh,3,[1088,262208])) (.branch 992 (.leaf (8652864,3,[2112,262208])) (.leaf (4458073,4,[1600,262209,4195353])))) (.branch 1054 (.leaf (4982491,6,[1728,262209,524418,4195355])) (.branch 1085 (.leaf (8650785,3,[33,262145])) (.leaf (2752,3,[576,2112])))))) (.branch 1302 (.branch 1209 (.branch 1147 (.leaf (8653417,5,[41,2624,262209,8391264])) (.branch 1178 (.leaf (8653417,6,[2624,262209,vgNf,8653376])) (.leaf (12848704,4,[262208,4197952,8392256])))) (.branch 1240 (.leaf (12848192,4,[262208,4197440,8391744])) (.branch 1271 (.leaf (13373120,5,[262208,524416,4198080,8392384])) (.leaf (13372608,5,[262208,524416,4197568,8391872]))))) (.branch 1395 (.branch 1333 (.leaf (787147,5,[704,262209,524418,787136])) (.branch 1364 (.leaf (8653376,4,[2624,262720,8652864])) (.leaf (8653417,6,[41,2624,262209,262729])))) (.branch 1426 (.leaf (8652897,4,[33,2112,262209])) (.branch 1457 (.leaf (9177280,4,[2240,262208,8652864])) (.leaf (9177792,4,[2752,262720,8652864]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK112 : vz 15470331 2362914 vgTree112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vh8 : V 15470331 2362914 [59,3776,262209,524418,vb1,vgNf] 10 := vd (Q:=2362914) (M:=15470331) (A:=[59,3776,262209,524418,vb1,vgNf]) (K:=10) (target:=2362914) (ngoal:=13107417) (m60:=vig) (guard:=142971416741920) (binit:=160842843564129) (lanes:=[(15208122,9),(14945913,9),(7079643,8),(11012778,7),(7079616,6),(11274944,6),(14945856,6),(15204410,6)]) (vj vgKey112 vgTreeOK112) (by decide +kernel) (bc (vo rfl vi0) (bc (vb 0xc710d1532902d6457 vkw rfl) (bc (vb 0x530c710d1420c51d724b2512d64484d8 vjg rfl) (bc (vb 0x550c914f1d724b2d12d6454458 vhv rfl) (bc (vo rfl vjh) (bc (vo rfl vji) (bc (vo rfl vjj) (bc (vb 0x530d81141551851d72042d6 vgU110 rfl) vc)))))))) (by decide +kernel)
lemma vjk : V 38168168675 33556514 [35,2240,587202560,1090519105,vfo] 6 := va (Q:=33556514) (M:=38168168675) (A:=[35,2240,587202560,1090519105,vfo]) (K:=6) (target:=33556514) (ngoal:=38134612161) (m60:=vf9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey116 : Nat → List W → Nat := vby 0x1000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001 0xac0000000002b0000000ac0000000002b0000000aaa0000000aaa0280000aaa000b0002cb02cb0002cb000b0002cb02cb0002cb02eb000ac002eb00002b02eb000ac002eb00002b00230008c00029000029002900002900230008c00022000880002800002802cb0002c002cb00000b002a00002a002900002900230008c0002a000a8002cb00000b02cb0002c000280000280022000880 0x800000000003000000024000000000030000000082000000002a000000002a00000002c000000002c0000000000b000000000b002b000000002b0000000000000ac0000000002b00000008c00000000029000800000800020000800000000880000000002800000002c0000000000b0002000002000100000100010000400002000080000b000000000b00000000080000080002000080 0x24000000000080000000280000000000a000000020800000000820000000a800002000082000b00000000020002c2000b0000000082000ac00082000002002b000000002b000000000100004000010000010029000001002300004000020000800008000008000b000000000b0000000008000008000800000800020000800008000200008200000200820002c000280000000022000000 0x280000000000a000000000000000000000000000a8000000002080080000082000800020b0082000082000800020800820002c20208000200020800002b0082000080008200000200020000800008000008000000000000000000000000000000000000000000820000800082000002002a00000000290000000023000000002a000000020800000b020800020000000000000000000000 0x200000208000b000000020800020b000b000000020800020802cb0002c002cb00000b020800020002080000080000000000000000000000000000000000000000000000000000000000000208000200020800000800000000000000000000000000000000000000000000000000000000000000000000000000000000 0x2eb0002c002eb00000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x3000000000300000000030000000003000000000400000000040000000004000000000400000000040000000004000000000400000000050000000005000000000500000000050000000004000000000400000000030000000003000000000300000000030000000003000000000300000000040000000004000000000400000000040000000003000000000300000000030000000003
def vgTree116 : vaa := (.branch 600 (.branch 280 (.branch 120 (.branch 40 (.leaf (570427520,3,[vcp,570425344])) (.branch 80 (.leaf (671088680,3,[vfp,671088640])) (.leaf (11995710144,3,[vfj,2181038784,vcy])))) (.branch 200 (.branch 160 (.leaf (11995709451,3,[vfj,vfr,8724152331])) (.leaf (704645760,4,[vcp,134218240,704643072]))) (.branch 240 (.leaf (587204800,4,[16777280,vcp,587202560])) (.leaf (687865897,4,[16777217,vfp,687865856]))))) (.branch 440 (.branch 360 (.branch 320 (.leaf (704643114,4,[33554434,vfp,704643072])) (.leaf (11995709451,3,[11,vfj,vfr,vgx]))) (.branch 400 (.leaf (11995710144,3,[704,vfj,vdu,vcy])) (.leaf (671088680,3,[40,vfp])))) (.branch 520 (.branch 480 (.leaf (570427520,3,[2176,vcp])) (.leaf (587204800,3,[vcp,587202624]))) (.branch 560 (.leaf (687865897,3,[vfp,687865857])) (.leaf (687865897,4,[41,16777217,vfp])))))) (.branch 920 (.branch 760 (.branch 680 (.branch 640 (.leaf (587204800,4,[2240,16777280,vcp])) (.leaf (12532580395,5,[43,vga,vfr,vgx,12532580363]))) (.branch 720 (.leaf (12532583104,5,[2752,vga,vdu,vcy,12532581056])) (.leaf (12532580395,5,[vga,vfr,8724152363,11995709451])))) (.branch 840 (.branch 800 (.leaf (12532583104,5,[vga,2181040832,vcy,11995710144])) (.leaf (11995710155,4,[11,vfj,2181038786,vgt]))) (.branch 880 (.leaf (184550091,4,[11,33555138,134218248,vfj])) (.leaf (11995710155,4,[704,vfj,vfo,8724152843]))))) (.branch 1080 (.branch 1000 (.branch 960 (.leaf (184550091,4,[704,vfh,134218251,vfj])) (.leaf (10737420970,4,[42,2688,vgu,vhp]))) (.branch 1040 (.leaf (2730,4,[42,130,520])) (.leaf (2730,4,[130,520,2688])))) (.branch 1160 (.branch 1120 (.leaf (43,3,[3,10])) (.leaf (2752,3,[576,640]))) (.branch 1200 (.leaf (43,3,[3,8,10])) (.leaf (2752,3,[128,576,640])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK116 : vz 46892321515 vei vgTree116 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vh9 : V 46892321515 vei [43,2752,vga,1090519105,vfo,vgt] 9 := vd (Q:=vei) (M:=46892321515) (A:=[43,2752,vga,1090519105,vfo,vgt]) (K:=9) (target:=vei) (ngoal:=46724546761) (m60:=vfi) (guard:=133152) (binit:=141473) (lanes:=[(45801802410,8),(38168168675,7),(44711283305,7)]) (vj vgKey116 vgTreeOK116) (by decide +kernel) (bc (vo rfl vgU0) (bc (vo rfl vjk) (bc (vb 8091293429996570594 vjk rfl) vc))) (by decide +kernel)
lemma vgU129 : V 58888249398 4664148002 [54,905969664,57982058496,2181046274,4362092548,34896740384] 8 := va (Q:=4664148002) (M:=58888249398) (A:=[54,905969664,57982058496,2181046274,4362092548,34896740384]) (K:=8) (target:=4664148002) (ngoal:=54224101396) (m60:=vfs) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU132 : V 14380416 1133568 [221184,14155776,532608,vcz,vbq] 7 := va (Q:=1133568) (M:=14380416) (A:=[221184,14155776,532608,vcz,vbq]) (K:=7) (target:=1133568) (ngoal:=13246848) (m60:=vcx) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU134 : V 178923 35362 [43,176128,4161,8322,33288] 7 := va (Q:=35362) (M:=178923) (A:=[43,176128,4161,8322,33288]) (K:=7) (target:=35362) (ngoal:=143561) (m60:=vcx) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vg5 : vaa := (.branch 62 (.branch 31 (.leaf (1170,3,[18,130])) (.leaf (805306416,3,[48,536870944]))) (.branch 93 (.leaf (9362,3,[18,8322])) (.leaf (805437488,3,[48,537002016]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK139 : vz 839068850 302058530 vg5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vhi : V 839068850 302058530 [50,3200,838860800,33562754,537004064] 8 := vd (Q:=302058530) (M:=839068850) (A:=[50,3200,838860800,33562754,537004064]) (K:=8) (target:=302058530) (ngoal:=537010320) (m60:=vcx) (guard:=2080) (binit:=2145) (lanes:=[(208050,7),(839065650,7)]) (vj (van vg5) vgTreeOK139) (by decide +kernel) (bc (vb 98072941789340046168 vhv rfl) (bc (vb 0x4f10915529d2da35240c35859e vhv rfl) vc)) (by decide +kernel)
def vgKey141 : Nat → List W → Nat := va0 0x800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x7f807800ee00e0000e0ee00002bb8003b9b800000aee000e00ee000005540000199800300030001b3a0000001540001981800000770001f7e0001c0dc0000757000007370000e06ee001c01dc00001bb80000303000180180001cddc0007d8780000bff0001f7e000000ddc00039bb80000377000e06e00003efc0000057700009090000000ee00000ddc000787800000377001e01e0003c2fc00006006000600600001b3ba0003efc0000002a800703770000e6ee0001cdc00007df80000f0f00001f7e00003434000070700000fbf000000606000001dc00500500000007700015554000282a80000507000a000a00019018000340340038038000600600001c01c00000ddc000055500000055000155400002a82800050500000c00c000015400000015400005050000a00a 0x78000000e0000000e0000003800000380000000e0000000e00000110000000180000003000001a000000110000000180000022000001e0000001c00000070000000700000000e0000001c000000380000003000100100000001c0000007800000f0000001e00000001c000000380000007000000e0000003c00000007000000900000000e0000001c000007800000007000000c0000003c00000006000200200000001a000003c00000002800000070000000e000001c00000078000000f0000001e0000003400000070000000f0000000060000001c000005000000011000000140000002800000070000000a00000018000000340000038000000600000001c000001c0000000500000011000001400000002800000500000000c000001400000001400000050000000a 0x88008002e002000000e0000003800008888000000e0000000e00000014000000180002000200011100000001400000880800000660000222000040440000444000000150000000e0000001c000000380000010100018000000001c000044040000011100002220000001c000000380000007000040440000189800000070000080800000004400000444000101000000070000001e000000980000200200060000000001a000008880000002200000070000000e000004440000088800001010000111000000404000010100000222000000404000000440040040000000220000014000000280000040400080008000110100000400400080080002002000010010000001dc00000500000005000011100000220200004040000080080000110000000044000040400008008 0x178010008800800002022000008180011110000002220002002200000154000008880000000000133200000000000018000000007000004440001405400007110000011100004044400080088000008880000000000000000000444400079010000022f0001110000000444000391100000222000e022000022200000011100000000000000cc0000088800030300000011100040040000808800000000000000000000808800018980000000000000266000022220001c8800001110000020200001332000020200000404000008880000000000000008800000000000007000011110000202200000000000000000000000000020020001001000000000000000000000044400004440000000000000000000000000000000000000000000000000000000000000000000000 0x44004000000000000e0440000088800380000000026600040044000000000000000000000000001a0000000000000000000000000000011100001c0000000000000000000000e0666001c00cc00000aa80000000000000000000889c0007981800008880001f5400000089c000399980000333000000000003c8800000444000000000000000000000c1c0004040000002220010010000202200000000000000000000111100002220000000000002022200004444000000000004440000080800001e44000000000000000000009990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088800000000000000000000000000000000000000000000000000000000000000000000000000000 0x3b80000000000000000000000000000000000000000000000000000000000000000000000000001e000000000000000000000000000000000000000000000000000000000000000000001c00000000000000088f00000000000000000000000000000000000000000000000000000000000000000000000000000000078000000000000000000000000000000000000000000001a0000003c0000000000000000000000e0e000000000000787800000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x2800000040000000a000000140000003000000060000000c000000100000002000000030000000a0000000c0000002000000050000000c000000140000002000000040000000c0000001800000030000000300000006000000180000003000000070000000c00000014000000300000006000000080000001800000030000000300000008000000180000003000000050000000a000000140000001800000030000000e000000180000001800000060000000e000000100000003800000050000000e000000100000002000000070000000600000010000000180000004000000080000001000000018000000300000006000000100000002000000030000000600000018000000200000003000000060000000c000000180000003000000060000000c000000180000003
def vgTree141 : vaa := (.branch 1209 (.branch 589 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (40970,3,[10,32776])) (.leaf (2570,3,[10,2056]))) (.branch 93 (.leaf (85,3,[5,17])) (.leaf (2720,3,[160,2176])))) (.branch 186 (.branch 155 (.leaf (49164,3,[12,32776])) (.leaf (41120,3,[160,32896]))) (.branch 217 (.leaf (43530,3,[10,34824])) (.branch 248 (.leaf (43680,3,[160,34944])) (.leaf (85,3,[17,80])))))) (.branch 434 (.branch 341 (.branch 310 (.leaf (2730,4,[10,160,2184])) (.leaf (887,6,[112,119,273,546]))) (.branch 372 (.leaf (57358,3,[14,32776])) (.branch 403 (.leaf (393312,3,[96,131104])) (.leaf (458864,4,[112,65552,131104]))))) (.branch 496 (.branch 465 (.leaf (53261,4,[13,4097,32776])) (.leaf (51212,3,[12,34824]))) (.branch 527 (.leaf (655370,3,[10,524296])) (.branch 558 (.leaf (2574,3,[14,2056])) (.leaf (41130,4,[10,160,32904]))))))) (.branch 899 (.branch 744 (.branch 651 (.branch 620 (.leaf (43690,4,[10,160,34952])) (.leaf (119,4,[17,34,112]))) (.branch 682 (.leaf (655520,3,[160,524416])) (.branch 713 (.leaf (119,4,[7,17,34])) (.leaf (771,3,[3,514]))))) (.branch 806 (.branch 775 (.leaf (64496,7,[240,8736,34944,39312,61440])) (.leaf (57568,4,[224,8224,32896]))) (.branch 837 (.leaf (53456,4,[208,4112,32896])) (.branch 868 (.leaf (64496,7,[240,34944,39312,61984])) (.leaf (61680,5,[240,4112,8224,32896])))))) (.branch 1054 (.branch 961 (.branch 930 (.leaf (64496,7,[240,4368,8736,34944,61680])) (.leaf (29552,4,[112,4368,29216]))) (.branch 992 (.leaf (29559,7,[7,112,4369,8738,28784])) (.branch 1023 (.leaf (459639,6,[7,112,614,131618])) (.leaf (85,3,[5,68]))))) (.branch 1116 (.branch 1085 (.leaf (64496,6,[240,8736,25184,34944,61440])) (.leaf (55773,7,[13,208,16452,34952,53248]))) (.branch 1147 (.leaf (393312,3,[131104,393216])) (.branch 1178 (.leaf (49164,3,[12,16388])) (.leaf (986096,5,[240,608,131616,526464])))))))) (.branch 1798 (.branch 1488 (.branch 1333 (.branch 1271 (.branch 1240 (.leaf (983280,5,[96,240,131104,524416])) (.leaf (887,5,[7,112,273,546]))) (.branch 1302 (.leaf (61680,6,[240,8224,24672,32896,61440])) (.leaf (887,6,[7,273,546,775])))) (.branch 1395 (.branch 1364 (.leaf (119,4,[7,34,102])) (.leaf (37008,3,[144,32896]))) (.branch 1426 (.leaf (2798,6,[14,224,546,2184])) (.branch 1457 (.leaf (64496,6,[240,25184,34944,61984])) (.leaf (459632,4,[112,131616,459024])))))) (.branch 1643 (.branch 1550 (.branch 1519 (.leaf (887,6,[7,112,546,819])) (.leaf (29559,6,[7,112,29218,29491]))) (.branch 1581 (.leaf (887,5,[7,112,273,551])) (.branch 1612 (.leaf (64496,6,[240,4368,34944,64160])) (.leaf (3071,7,[240,273,559,2184,2191]))))) (.branch 1705 (.branch 1674 (.leaf (64271,6,[15,34824,61954,62211])) (.leaf (29559,6,[7,112,4369,8743,28672]))) (.branch 1736 (.leaf (49164,3,[32776,49152])) (.branch 1767 (.leaf (771,3,[3,257])) (.leaf (887,6,[7,112,273,341]))))))) (.branch 2108 (.branch 1953 (.branch 1860 (.branch 1829 (.leaf (458871,6,[7,112,131106,458803])) (.leaf (459639,6,[7,112,131618,459571]))) (.branch 1891 (.leaf (29552,4,[112,336,4368])) (.branch 1922 (.leaf (60128,4,[224,34944,57888])) (.leaf (459632,5,[112,65808,328016,458752]))))) (.branch 2015 (.branch 1984 (.leaf (64496,6,[240,4368,8736,34944,61440])) (.leaf (119,5,[34,102,112]))) (.branch 2046 (.leaf (13059,4,[3,4353,12288])) (.branch 2077 (.leaf (85,3,[68,80])) (.leaf (55760,5,[208,34944,39312,53248])))))) (.branch 2263 (.branch 2170 (.branch 2139 (.leaf (196611,3,[3,131074])) (.leaf (819,4,[3,48,273]))) (.branch 2201 (.leaf (341,4,[68,80,85])) (.branch 2232 (.leaf (458871,6,[7,112,65553,131106])) (.leaf (2798,6,[14,224,546,614]))))) (.branch 2325 (.branch 2294 (.leaf (488304,6,[112,69904,139808,458752,487424])) (.leaf (2798,5,[14,224,518,546]))) (.branch 2356 (.leaf (28791,5,[7,112,4113,28706])) (.branch 2387 (.leaf (974862,4,[14,188418,557064])) (.leaf (1044495,5,[15,69633,192514,557064])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK141 : vz vgN9 161481 vgTree141 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU141 : V vgN9 161481 vgA1 11 := vd (Q:=161481) (M:=vgN9) (A:=vgA1) (K:=11) (target:=161481) (ngoal:=887094) (m60:=0xfffffffffffffffffffffffff) (guard:=2233928386592) (binit:=2373582731490) (lanes:=[(1048335,9),(460663,8),(855517,8),(987120,8),(3822,7),(56797,9),(921326,9)]) (vj vgKey141 vgTreeOK141) (by decide +kernel) (bc (vb 0x20030050c60080c918b00c0ce24f19101231a0db25d3de1a00214a34e4 vgU129 rfl) (bc (vb 0x130570980cf1011451861e120724b24c26331a35b0dd3de40d4512124e404304906034434a04e vjg rfl) (bc (vb 0x150430490cf11714518b1d105824618c19231a35b0dd3de1d41a148848e00226302448448a7c77c1 vgU132 rfl) (bc (vb 0x110430450cb0411441861c220720c20831a35b39d3de20d4504924ce2204c94a14e44a3 vgU134 rfl) (bc (vb 0x20870d310814408a11620e08628c29831a21b39d3de4204610a34e411129238b383 vjf rfl) (bc (vb 0x20030050c60080c918b00c0ce24f19101231a0db25d3de1a00214a34e4 vhi rfl) (bc (vo rfl vky) vc))))))) (by decide +kernel)
def vg6 : vaa := (.leaf (713558656,4,[2688,vdv,vgb,704643072]))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK143 : vz 988286592 438308352 vg6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU143 : V 988286592 438308352 [3712,973078528,vdv,vgc,vgb] 7 := vd (Q:=438308352) (M:=988286592) (A:=[3712,973078528,vdv,vgc,vgb]) (K:=7) (target:=438308352) (ngoal:=549978240) (m60:=vcx) (guard:=0) (binit:=0) (lanes:=[]) (vj (van vg6) vgTreeOK143) (by decide +kernel) (vc) (by decide +kernel)
def vg7 : vaa := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (163880,3,[40,32776,163848])) (.branch 62 (.leaf (196656,3,[48,65552,196624])) (.leaf (6293016,3,[24,vgNb,6291456])))) (.branch 124 (.leaf (164392,3,[40,33288,164360])) (.branch 155 (.leaf (197680,3,[48,66576,197648])) (.leaf (164392,3,[8,33288,163840]))))) (.branch 279 (.branch 217 (.leaf (163880,3,[8,32776,163840])) (.branch 248 (.leaf (14681656,5,[56,vgNb,vb1,14680064])) (.leaf (10486312,3,[8,vgNb,10485760])))) (.branch 310 (.leaf (10485800,3,[8,vgNc,10485760])) (.branch 341 (.leaf (196656,3,[16,65552,196608])) (.leaf (197680,3,[16,66576,196608])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (10650152,4,[8,163840,vgNd,10485760])) (.branch 434 (.leaf (10649640,4,[8,163840,2129928,10485760])) (.leaf (163880,3,[40,32776])))) (.branch 496 (.leaf (196656,3,[48,65552])) (.branch 527 (.leaf (10485800,3,[40,vgNc,10485768])) (.leaf (229432,4,[56,32776,65552]))))) (.branch 651 (.branch 589 (.leaf (10486312,3,[40,vgNb,10486280])) (.branch 620 (.leaf (12780592,4,[16,196608,vcg,12582912])) (.leaf (12779568,4,[16,196608,4259856,12582912])))) (.branch 713 (.branch 682 (.leaf (10485800,3,[40,vgNc])) (.leaf (12779568,4,[48,4259856,4390928,12582912]))) (.branch 744 (.leaf (12780592,4,[48,vcg,4391952,12582912])) (.leaf (163880,3,[8,32776,163848])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK144 : vz 14913080 2199072 vg7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vjl : V 14913080 2199072 [56,229376,14680064,vgNd,vcg] 8 := vd (Q:=2199072) (M:=14913080) (A:=[56,229376,14680064,vgNd,vcg]) (K:=8) (target:=2199072) (ngoal:=12714008) (m60:=vcx) (guard:=0) (binit:=0) (lanes:=[]) (vj (van vg7) vgTreeOK144) (by decide +kernel) (vc) (by decide +kernel)
def vgKey150 : Nat → List W → Nat := va0 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x560015808610210018600000b0c02c0061801808800220150005400044064052001480ac002b0004205200b0c0000328800000c3003010c2042029840a4056001580a8002a008a202202a000a802288000001101100186000000840840 0x1580000021000060000000002c0000001800000220000005400000064000001480040001000000520010400000208000000000300000042000000a400000158008000200000022000000a800208000000001100082000000000840 0x2000080840000000820000010c00400208018008000200100004000040040020000800800020000200200b000000320000000410010008200200104004002000080800020000820020020000802200000000100100180000000040040 0x40001008410010000000000208008006000000800022010000540000000004000148080002000000000000000000000000000c000001080000021840a4004000100a80000008800000200008000000000000000000000000000000000 0x400015800000000000000000b000000000000000000000000000000000000000000000ac000000000000000000000000000000000000000000002900000040001000000000000000000000000000000000000000000000000000000000 0 0x800000010000000180000005000000080000000c000000180000003000000060000001400000018000000300000006000000100000002000000060000000a00000010000000200000004000000060000000c000000180000003
def vgTree150 : vaa := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (8652864,3,[2112,262208])) (.branch 62 (.leaf (51118080,3,[17039360,50331648])) (.leaf (vdh,3,[1088,262208])))) (.branch 124 (.leaf (289669120,3,[17039360,285212672])) (.branch 155 (.leaf (704645760,4,[2688,vcp,536872960])) (.leaf (289670208,4,[1088,17039424,285212672]))))) (.branch 279 (.branch 217 (.leaf (704645760,4,[vcp,536872960,704643072])) (.branch 248 (.leaf (721423040,5,[2752,16777280,vcp,536872960])) (.leaf (696519232,6,[2624,17039424,562301504,687865856])))) (.branch 310 (.leaf (562300992,4,[2112,17039424,553648128])) (.branch 341 (.leaf (51118272,4,[192,17039424,50331648])) (.leaf (423886848,3,[17039360,419430400])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (185335808,3,[17039360,vfj])) (.branch 434 (.leaf (8653376,3,[2624,262208])) (.leaf (721423040,5,[16777280,vcp,536872960,vga])))) (.branch 496 (.leaf (687868480,3,[2624,16777280,536873536])) (.branch 527 (.leaf (4458048,3,[1600,262208])) (.leaf (704645760,3,[2688,vcp,536873600]))))) (.branch 651 (.branch 589 (.leaf (570427520,3,[2176,vcp,536873088])) (.branch 620 (.leaf (51118272,4,[192,17039552,50331648])) (.leaf (185336512,5,[704,17563712,vdv,vfj])))) (.branch 682 (.leaf (51118080,3,[786432,17039360])) (.branch 713 (.leaf (562300992,4,[2112,553648128,553910336])) (.leaf (721423040,4,[2752,16777280,vcp,536873664])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK150 : vz 1005326016 438570496 vgTree150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vjm : V 1005326016 438570496 [3776,989855744,17039424,vdv,vgc,vgb] 10 := vd (Q:=438570496) (M:=1005326016) (A:=[3776,989855744,17039424,vdv,vgc,vgb]) (K:=10) (target:=438570496) (ngoal:=566755520) (m60:=vig) (guard:=9150170671482912) (binit:=10293942004619362) (lanes:=[(988286592,8),(460064448,9),(732695232,9),(971247168,9),(7079616,6),(11274944,6),(14945856,6),(460062720,6),(732692480,6)]) (vj vgKey150 vgTreeOK150) (by decide +kernel) (bc (vo rfl vgU143) (bc (vb 0xd91071531d724b2512da3dd25c4484d854c vjl rfl) (bc (vb 0x5c09911e1891c325b2932d54c555d598642 vkc rfl) (bc (vb 0xc71191532902d629c41d45e592 vjl rfl) (bc (vo rfl vjh) (bc (vo rfl vji) (bc (vo rfl vjj) (bc (vb 0xd915325c2dd3da45454c598 vka rfl) (bc (vb 0x5a09e0d915c1d42182532d6 vkf rfl) vc))))))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU165 : V 10385856 1329152 [159744,10223616,266304,532608,vcz] 8 := va (Q:=1329152) (M:=10385856) (A:=[159744,10223616,266304,532608,vcz]) (K:=8) (target:=1329152) (ngoal:=9056704) (m60:=vf9) (guard:=32) (binit:=32) (lanes:=[(9853248,8)]) (by decide +kernel) (bc (vo rfl vb0) vc) (by decide +kernel)
def vgKey167 : Nat → List W → Nat := vby 0x1000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001 0xf4000000007400c00d00d340c00d00d3404005005140000d00d340c00d00d340c00d00d3400004404400000d00d00000090090000005005000000f00f3c0e00f00f0006007007000a00b00b000e00f00f0006007007000a00b00b2c0a00b00b000c00d00d340000d00d340a00b00b2c0000d00d340000f00f0000007007000c00d00d340000b00b000000d00d0000005005000000900900 0x240000000024000000000340000000d0000000000140000000d000000000d00000000003400000004400000400400000080080000004004000000000f000000000f0000000007000000000b000000f000000000700000000000002c0000b00000000000003400000000340000000b0000000000340000000f00000000070000000000340000000b000000000d0000000005000000000900 0x44000000004400000000d340000d0000000000005140000000d340000000d340000d000000000400400000080080000009000000000500000000020023c0000f00f0000007007000000b00b00020020020002002002000000000b0002002002000000000d000000000d000000b000000000000d00000020020000002002000000000d000000200200000040040000004004000000800800 0x80000000000000000d000000400400410000050000000004004100000d00000040040041000000000000000d00000000000000000000000000000400410020020020002002002000200200200040040040004004004000000b0000008008008000000d00d000000400410020020022c0000400410000040040000004004000000d000000000800800000080080000000000000000000000 0x40040041008008008200400400410000080082004004004100800800820000000000000000000000000000000000000000000008008200400400400040040040008008008000800800800060070000002002002080a00b0000004004004100000800820080080082000008008200000800800000000000004004004100000000000000000000000000000000000000000 0x8008008200c00d00d0000000000000000d0000008008008200c00d0003400000000000000000000000000000000000000000000f000000800800800000000000000000000000e00f0000000000000000800800820000000000008008008200000d00d0000000000000000d000000000000000000000000008008008200000000000000000000000000000000000000000 0x4000000000300000000060000000006000000000500000000060000000006000000000600000000030000000004000000000300000000030000000007000000000600000000050000000005000000000600000000050000000006000000000500000000060000000006000000000600000000060000000005000000000400000000060000000004000000000400000000030000000003
def vgTree167 : vaa := (.branch 600 (.branch 280 (.branch 120 (.branch 40 (.leaf (9439488,3,[2304,vgN6])) (.branch 80 (.leaf (5244160,3,[1280,vgN7])) (.leaf (13634816,4,[3328,vgN7,vgN6])))) (.branch 200 (.branch 160 (.leaf (11537152,4,[2816,2097664,vgN6])) (.leaf (vii,6,[52,3328,vdf,vd7,vd8]))) (.branch 240 (.leaf (7341824,4,[1792,2097664,vgN7])) (.leaf (15732480,5,[3840,2097664,vgN7,vgN6]))))) (.branch 440 (.branch 360 (.branch 320 (.leaf (13634868,6,[52,3328,vb1,vgNf,vdf])) (.leaf (42961210156,6,[2816,11534336,8592032300,vd8]))) (.branch 400 (.leaf (13634868,6,[52,3328,vb1,vgNf,13634816])) (.leaf (vii,6,[52,3328,13634816,vd7,vd8])))) (.branch 520 (.branch 480 (.leaf (42961210112,5,[11534336,vdi,34368129024,42961207296])) (.leaf (42961210156,6,[44,2816,11534336,8592032264,vd8]))) (.branch 560 (.leaf (25777145600,5,[7340032,vdi,vej,25777143808])) (.leaf (60145274624,6,[15728640,vdi,vej,34368129024,60145270784])))))) (.branch 920 (.branch 760 (.branch 680 (.branch 640 (.leaf (42961210112,5,[2816,11537152,vdi,34368129024])) (.leaf (25777145600,5,[1792,7341824,vdi,vej]))) (.branch 720 (.leaf (60145274624,6,[3840,15732480,vdi,vej,34368129024])) (.leaf (15732540,7,[3840,2097724,vb1,vgNf,15728640])))) (.branch 840 (.branch 800 (.leaf (5244160,3,[vgN7,5242880])) (.leaf (9439488,3,[vgN6,9437184]))) (.branch 880 (.leaf (13634816,4,[vgN7,vgN6,vdf])) (.leaf (vdh,3,[1088,vgN7]))))) (.branch 1080 (.branch 1000 (.branch 960 (.leaf (vii,6,[52,vdf,vd7,vd8,51553239092])) (.leaf (vii,6,[3328,3380,vdf,vd7,vd8]))) (.branch 1040 (.leaf (13634868,6,[3328,3380,vb1,vgNf,vdf])) (.leaf (17185113364,5,[20,1300,5242880,vd7])))) (.branch 1160 (.branch 1120 (.leaf (vii,6,[3328,vdf,vd7,vd8,51553242368])) (.leaf (vii,6,[52,3380,vdf,vd7,vd8]))) (.branch 1200 (.leaf (1856,3,[576,1088])) (.leaf (3904,4,[576,1088,2048])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK167 : vz 65514246013 4298378784 vgTree167 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU167 : V 65514246013 4298378784 [61,3904,15990784,1074004033,8592032264,vd7,vd8] 11 := vd (Q:=4298378784) (M:=65514246013) (A:=[61,3904,15990784,1074004033,8592032264,vd7,vd8]) (K:=11) (target:=4298378784) (ngoal:=61215867229) (m60:=0xffffffffffffffffffffffff) (guard:=vgN8) (binit:=9054370) (lanes:=[(31146116928,9),(48330181440,9),(47256177452,9),(56908320117,9)]) (vj vgKey167 vgTreeOK167) (by decide +kernel) (bc (vb 0x530c91071551df2462822e14e354c5885e2 vi0 rfl) (bc (vb 0x610c91071551e22462932c24e454c59f5c8 vi0 rfl) (bc (vb 0x870cd15324f2a12d54164622cb5a45d7 vgU37 rfl) (bc (vb 0xe09210d14f1941df2182932d51a32e1224 vgU165 rfl) vc)))) (by decide +kernel)
def vg8 : vaa := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (9439488,3,[2304,vgN6])) (.branch 62 (.leaf (9437220,3,[36,8388640])) (.leaf (5244160,3,[1280,vgN7])))) (.branch 124 (.leaf (1572870,3,[6,524290])) (.branch 155 (.leaf (13634816,4,[3328,vgN7,vgN6])) (.leaf (9961510,4,[38,524290,8388640]))))) (.branch 279 (.branch 217 (.leaf (9963904,4,[2432,524416,vgN6])) (.branch 248 (.leaf (13631540,4,[52,vdg,8388640])) (.leaf (5768576,4,[1408,524416,vgN7])))) (.branch 310 (.leaf (5767190,4,[22,524290,vdg])) (.branch 341 (.leaf (14159232,5,[3456,524416,vgN7,vgN6])) (.leaf (14155830,5,[54,524290,vdg,8388640])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (805306416,3,[48,268435472])) (.branch 434 (.leaf (817889328,4,[48,12582912,vft])) (.leaf (570427520,3,[2176,vcp])))) (.branch 496 (.leaf (580389248,5,[2432,9961472,vdv,vgb])) (.branch 527 (.leaf (818937908,5,[52,vdf,vft,545259552])) (.leaf (9963904,3,[526720,vgN6]))))) (.branch 651 (.branch 589 (.leaf (579340416,4,[2176,8912896,vdv])) (.branch 620 (.leaf (5768576,3,[525696,vgN7])) (.leaf (9439524,4,[36,2304,vgNf])))) (.branch 682 (.leaf (13631540,3,[4194356,8388640])) (.branch 713 (.leaf (14159232,4,[527744,vgN7,vgN6])) (.leaf (805306416,3,[48,536870944])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK172 : vz 920128950 370150434 vg8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU172 : V 920128950 370150434 [54,3456,14155776,34078850,272630800,545261600] 10 := vd (Q:=370150434) (M:=920128950) (A:=[54,3456,14155776,34078850,272630800,545261600]) (K:=10) (target:=370150434) (ngoal:=549978516) (m60:=vfs) (guard:=vgN8) (binit:=8796385) (lanes:=[(374867350,9),(647495718,7),(886050048,7),(905973174,9)]) (vj (van vg8) vgTreeOK172) (by decide +kernel) (bc (vb 37468341596149405 vkc rfl) (bc (vb 0x30560180d415319e25a2db155 vjf rfl) (bc (vb 0x90d715519e01825d2962d32db vjf rfl) (bc (vb 87663149359318017051 vhi rfl) vc)))) (by decide +kernel)
lemma vgU176 : V 15208122 2100770 [58,15204352,524418,vgNb,vb1] 7 := va (Q:=2100770) (M:=15208122) (A:=[58,15204352,524418,vgNb,vb1]) (K:=7) (target:=2100770) (ngoal:=13107352) (m60:=vfg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU178 : V 494143296 473171456 [1856,486539264,17039424,68157696,vgc] 7 := va (Q:=473171456) (M:=494143296) (A:=[1856,486539264,17039424,68157696,vgc]) (K:=7) (target:=473171456) (ngoal:=20971840) (m60:=vf9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjn : V 30072227584 4298229248 [1792,7340032,vfu,vfk,30064771072] 7 := vb 0x1a321725d3963dc40a4a139b622 vgU178 rfl
def vg9 : vaa := (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (13958681408,4,[1073746752,veu,vgy])) (.branch 80 (.leaf (13962088448,4,[1074008064,8593375232,vgy])) (.leaf (22548649280,4,[1073747264,17179935744,vih])))) (.branch 160 (.leaf (22554152960,6,[vb2,vgd,vgz,vih])) (.branch 200 (.leaf (22554152960,5,[vb2,1074008064,vgd,vih])) (.leaf (vdh,3,[vgN7,vgNe]))))) (.branch 360 (.branch 280 (.leaf (30072209408,4,[8597307392,vgd,30064771072])) (.branch 320 (.leaf (4526080,3,[4259840,vgNe])) (.leaf (vgz,4,[vgNe,vgd,18253611008])))) (.branch 400 (.leaf (13958680576,3,[8589967360,9663713280,vgy])) (.branch 440 (.leaf (31138617152,5,[1073747776,veu,17179935744,vij])) (.leaf (31146217472,6,[1074008064,8597569536,vgd,vij])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (13962089280,5,[3407872,1074008896,vfu,vgy])) (.branch 560 (.leaf (31138615296,5,[8589967360,17179934720,18253680640,vij])) (.leaf (5244160,3,[vgN7,5242880])))) (.branch 640 (.leaf (31146217472,6,[7602176,1074008064,8592064512,vgd,vij])) (.branch 680 (.leaf (12884935424,3,[veu,8589968128,12884901888])) (.leaf (ver,3,[ves,8589935360,12884901888]))))) (.branch 840 (.branch 760 (.leaf (ver,3,[768,ves])) (.branch 800 (.leaf (13962089280,4,[1074008896,8593375744,vgy])) (.leaf (13962052416,4,[1074004800,8593342976,vgy])))) (.branch 880 (.leaf (5506368,3,[vgN7,vb2])) (.branch 920 (.leaf (4527168,3,[vbq,vgNe])) (.leaf (18258138176,4,[vgNe,vfk,18253611008])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK180 : vz 31146235712 4298491392 vg9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU180 : V 31146235712 4298491392 [1856,7602176,vij,1074008128,vfu,vfk] 9 := vd (Q:=4298491392) (M:=31146235712) (A:=[1856,7602176,vij,1074008128,vfu,vfk]) (K:=9) (target:=4298491392) (ngoal:=26847744320) (m60:=vd6) (guard:=2080) (binit:=2145) (lanes:=[(22554170688,8),(30072227584,8)]) (vj (vhm vg9) vgTreeOK180) (by decide +kernel) (bc (vb 0x610df1231511941c92552822cf318496584 vgU176 rfl) (bc (vo rfl vjn) vc)) (by decide +kernel)
lemma vgU181 : V 1022365440 472911360 [3840,15728640,136315392,vgc,vgb] 7 := va (Q:=472911360) (M:=1022365440) (A:=[3840,15728640,136315392,vgc,vgb]) (K:=7) (target:=472911360) (ngoal:=549454080) (m60:=vf9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vha : vaa := (.branch 120 (.branch 40 (.leaf (vhr,6,[2816,veu,vge,vev])) (.branch 80 (.leaf (47256341248,6,[2816,8601502208,vg0,vev])) (.leaf (9439488,3,[2304,vgN6])))) (.branch 160 (.leaf (11537152,4,[2816,2097664,vgN6])) (.branch 200 (.leaf (38654707968,3,[2304,vfl])) (.leaf (ver,3,[768,ves])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK183 : vz 64440487680 4298231296 vha = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU183 : V 64440487680 4298231296 [3840,15728640,64424509440,vfu,vfk,vg0] 9 := vd (Q:=4298231296) (M:=64440487680) (A:=[3840,15728640,64424509440,vfu,vfk,vg0]) (K:=9) (target:=4298231296) (ngoal:=60142256384) (m60:=vd6) (guard:=2080) (binit:=2145) (lanes:=[(15978240,8),(30072227584,8)]) (vj (vhm vha) vgTreeOK183) (by decide +kernel) (bc (vb 63444657230942 vgU181 rfl) (bc (vo rfl vjn) vc)) (by decide +kernel)
def vgKey184 : Nat → List W → Nat := vby 0x10000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001 0x6590000b00028b0000004514400b40000b40000044044003400003400b40029b400000d00d000b00b28b000000b00b00094000094000005005000b40029b400d40d710000f400390000b00000b000b00b28b000300000300090000090004404510000b00028b00000045100000009009000b00028b000b00028b000b00028b00044045144000004514400d40d71000094000094007000007000f000380000d400310000340009340000090090009400009400d40031d400d00000d0005000005000000d30d0003403490000b00000b000300000300000044044004404510000540551000000045100009000009000b00028b000d00030d00 0x410000000000b00000004104002000002000000040040020000020002000082000000000d000000000b000000000b000800000800000000050002000082000000d40000020000800002000002000200b082000200000200080000080000004400000000000b000000041000000000090002000082000000000b000000000b00000044000000004104000000d4000000000009400000000700020000800004400110000040001340000080080000400009400040001d400000000d0000000005000000000d0000400410000000000b000000000300000040040000004400000000540000000041000000000009000000000b000000000d00 0x410000010000010000004400000800000800000044000003000000000240009b4000004004000200b0820000002002000900000000000040040008000208000140141000034000900008000008000200b08b000300000000090000000000400410000800020800000044000000008008000800020800020000820002000082000400410400000044000004004100000040000040020000020004000100000c0003000002000082000000900000080000080004000104000400000400040000040000004104000200348000020000020002000002000000440000040041000004004100000000440000080000080002000082000400010400 0x640000020000820000000000000b00000000000000000000000000000800020800000080080003003083000000800800000000000000000000000b00028000044045100004400110000b0000000008008208000000000000000000000004400000000900020900000000000000000000000b0000000008000208000300008300044000000000000000000440451000080000080004000004000c000300000d4000000003400000000000000000000000000008000208000800000800000000000000008208000340000000080000080000000000000000000000044000000004404510000000000000000000000008000208000800020800 0xb0000000000000000000000000000000000000000000000000b4000000000000000000b000000000000000000000000000000000000000b400000000d400000000f4000000000000000000b000000000000000000000000000000000000000b00000000000000000000000000000b000280000b000000000b00000000000000000000000000000800820000000000000000000000000f0000000000000000000000000000000000000000000000000d40000000000000000000000000000000d00000000000000000000000000000000000000000000000000000000540000000000000000000000000000b000000000d00000000 0xb000280000000000000000000000000000000000d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x40000000005000000000300000000040000000003000000000300000000060000000004000000000600000000040000000003000000000300000000060000000006000000000600000000040000000006000000000300000000030000000004000000000600000000030000000003000000000600000000060000000006000000000400000000030000000007000000000400000000040000000005000000000500000000040000000003000000000300000000060000000004000000000300000000060000000004000000000400000000030000000003000000000400000000060000000003000000000300000000060000000006
def vgTree184 : vaa := (.branch 1000 (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (55834774784,6,[3328,17179935744,vge,55834574848])) (.branch 80 (.leaf (vhr,6,[2816,veu,vge,vev])) (.leaf (38654707968,3,[2304,vfl])))) (.branch 160 (.leaf (4526080,3,[4259840,vgNe])) (.branch 200 (.leaf (22554152960,6,[vb2,vgd,vgz,vih])) (.leaf (vgz,4,[vgNe,vgd,18253611008]))))) (.branch 360 (.branch 280 (.leaf (vdh,3,[vgN7,vgNe])) (.branch 320 (.leaf (ver,3,[768,ves])) (.leaf (47244643072,4,[2816,ves,vfl])))) (.branch 400 (.leaf (13962088448,4,[1074008064,8593375232,vgy])) (.branch 440 (.leaf (13831424,6,[3328,vbq,8521728,vdf])) (.leaf (21474837760,3,[1280,17179870208])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (55834578176,4,[3328,17179870208,vfl])) (.branch 560 (.leaf (56908520768,6,[1073749312,17179935744,vge,56908316672])) (.leaf (39728449856,3,[1073744192,vfl])))) (.branch 640 (.leaf (9439488,3,[vgN6,9437184])) (.branch 680 (.leaf (13958681408,4,[1073746752,veu,vgy])) (.leaf (56908517376,5,[18253680640,51539804160,56908316672]))))) (.branch 840 (.branch 760 (.leaf (64424738816,5,[8589967360,17179934720,51539804160,64424509440])) (.branch 800 (.leaf (30064772864,4,[1792,ves,17179870208])) (.leaf (39728449856,4,[2368,1073741888,vfl])))) (.branch 920 (.branch 880 (.leaf (56922411008,7,[vet,vgd,vgz,34368258048,56908316672])) (.leaf (4527168,3,[vbq,vgNe]))) (.branch 960 (.leaf (18258138176,4,[vgNe,vfk,18253611008])) (.leaf (vhr,6,[2816,veu,12884935424,vev]))))))) (.branch 1480 (.branch 1240 (.branch 1120 (.branch 1040 (.leaf (vhr,6,[2816,veu,vge,vev,47244804096])) (.branch 1080 (.leaf (vhr,6,[veu,vge,vev,47244804096])) (.leaf (9439488,3,[2304,vgN6])))) (.branch 1160 (.leaf (4526080,3,[266240,vgNe])) (.branch 1200 (.leaf (vhr,6,[2816,vge,38654839040,vev])) (.leaf (vgz,4,[vgNe,1074008064,18253611008]))))) (.branch 1360 (.branch 1280 (.leaf (38654707968,3,[vfl,38654705664])) (.branch 1320 (.leaf (ver,3,[ves,12884901888])) (.leaf (47256341248,6,[8601502208,8601504512,vg0,vev])))) (.branch 1400 (.leaf (47244643072,4,[ves,vfl,vev])) (.branch 1440 (.leaf (65498484736,6,[8589967360,13958680576,18253680640,65498251264])) (.leaf (56922411008,6,[vet,5370023936,vgz,56908316672])))))) (.branch 1720 (.branch 1600 (.branch 1520 (.leaf (48318552896,6,[veu,vge,47244804096,48318382080])) (.branch 1560 (.leaf (5244160,3,[1280,vgN7])) (.leaf (39728449856,3,[vfl,38654705664])))) (.branch 1640 (.leaf (11537152,4,[2816,2097664,vgN6])) (.branch 1680 (.leaf (47256341248,6,[2816,8601502208,12888081152,vev])) (.leaf (13634816,4,[3328,vgN7,vgN6]))))) (.branch 1840 (.branch 1760 (.leaf (48318552896,6,[veu,9663716160,vge,48318382080])) (.branch 1800 (.leaf (13958644544,3,[ves,12884901888])) (.leaf (vdh,3,[262208,vgNe])))) (.branch 1920 (.branch 1880 (.leaf (48318384960,4,[ves,vfl,vev])) (.leaf (4527168,3,[266304,vgNe]))) (.branch 1960 (.leaf (vhr,5,[2816,vgw,veu,vev])) (.leaf (6656000,4,[266240,4259840,6553600]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK184 : vz 65514495808 vhs vgTree184 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU184 : V 65514495808 vhs [3904,15990784,65498251264,1074008128,vfu,vfk,vg0] 11 := vd (Q:=vhs) (M:=65514495808) (A:=[3904,15990784,65498251264,1074008128,vfu,vfk,vg0]) (K:=11) (target:=vhs) (ngoal:=61216002368) (m60:=0xfffffffffffffffffffffffff) (guard:=133152) (binit:=137314) (lanes:=[(14114112,9),(31146235712,10),(64440487680,10)]) (vj vgKey184 vgTreeOK184) (by decide +kernel) (bc (vb 0x530980d715518e1cd2122512902cf vgg rfl) (bc (vo rfl vgU180) (bc (vo rfl vgU183) vc))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU185 : V 67662512064 vhs [4032,vd9,vea,1074008128,2148016256,vfu,vfk,vg0] 12 := va (Q:=vhs) (M:=67662512064) (A:=[4032,vd9,vea,1074008128,2148016256,vfu,vfk,vg0]) (K:=12) (target:=vhs) (ngoal:=63364018624) (m60:=0xfffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(65514495808,12)]) (by decide +kernel) (bc (vo rfl vgU184) vc) (by decide +kernel)
def vhb : vaa := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (9439488,3,[2304,vgN6])) (.branch 62 (.leaf (73746,3,[8194,73728])) (.leaf (5244160,3,[1280,vgN7])))) (.branch 124 (.leaf (196656,3,[65552,196608])) (.branch 155 (.leaf (9439488,3,[vgN6,9437184])) (.leaf (13634816,4,[3328,vgN7,vgN6]))))) (.branch 279 (.branch 217 (.leaf (149760,3,[2304,133120])) (.branch 248 (.leaf (149760,3,[133120,147456])) (.leaf (196656,3,[131104,196608])))) (.branch 310 (.leaf (73746,3,[65552,73728])) (.branch 341 (.leaf (9963904,4,[2432,524416,vgN6])) (.leaf (1170,3,[130,1152])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (12779568,4,[196608,4259856,12582912])) (.branch 434 (.leaf (9439520,4,[32,2304,vgNf])) (.leaf (1170,3,[1040,1152])))) (.branch 496 (.leaf (5244160,3,[vgN7,5242880])) (.branch 527 (.leaf (4792338,4,[73728,4259856,4718592])) (.leaf (5768576,4,[1408,524416,vgN7]))))) (.branch 651 (.branch 589 (.leaf (213040,3,[131104,212992])) (.branch 620 (.leaf (74898,4,[1152,66576,73728])) (.leaf (9963938,5,[34,2432,524418,vgNf])))) (.branch 682 (.leaf (158080,4,[2432,8320,133120])) (.branch 713 (.leaf (90130,3,[8194,90112])) (.leaf (14159232,5,[3456,524416,vgN7,vgN6])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK191 : vz 14380470 1133602 vhb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU191 : V 14380470 1133602 [3456,221184,14155776,532610,vcg,vgN8] 10 := vd (Q:=1133602) (M:=14380470) (A:=[3456,221184,14155776,532610,vcg,vgN8]) (K:=10) (target:=1133602) (ngoal:=13246868) (m60:=vd6) (guard:=vgN8) (binit:=9320545) (lanes:=[(5858710,9),(14159286,9),(158118,7),(13844532,7)]) (vj (van vhb) vgTreeOK191) (by decide +kernel) (bc (vb 0x1404609811e1c521729d34339541b48f219 vgU8 rfl) (bc (vb 0x140530981171551d921e29d2db vgU8 rfl) (bc (vb 87668233643809707075 vgU3 rfl) (bc (vb 0x510a41201611d72182d5386443 vgU3 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU192 : V vek 1395746 [3520,225280,14417920,266305,532610,vcg,vgN8] 11 := va (Q:=1395746) (M:=vek) (A:=[3520,225280,14417920,266305,532610,vcg,vgN8]) (K:=11) (target:=1395746) (ngoal:=13251029) (m60:=0xffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(14380470,11)]) (by decide +kernel) (bc (vo rfl vgU191) vc) (by decide +kernel)
lemma vgU193 : V 8255424 3524096 [1984,126976,266304,vcz,2130432,vbq] 8 := va (Q:=3524096) (M:=8255424) (A:=[1984,126976,266304,vcz,2130432,vbq]) (K:=8) (target:=3524096) (ngoal:=4731328) (m60:=vig) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU195 : V 253821 118304 [61,3904,16644,33288,66576,133152] 8 := va (Q:=118304) (M:=253821) (A:=[61,3904,16644,33288,66576,133152]) (K:=8) (target:=118304) (ngoal:=135517) (m60:=vig) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU197 : V 32767 606 [7,56,448,3584,5266,10532] 8 := va (Q:=606) (M:=32767) (A:=[7,56,448,3584,5266,10532]) (K:=8) (target:=606) (ngoal:=32161) (m60:=vik) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU199 : V 7722845 3524096 [1856,118784,7602176,266305,vgNa,vgNd] 8 := va (Q:=3524096) (M:=7722845) (A:=[1856,118784,7602176,266305,vgNa,vgNd]) (K:=8) (target:=3524096) (ngoal:=4198749) (m60:=vfs) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjo : V vgN9 4990 vgA2 10 := va (Q:=4990) (M:=vgN9) (A:=vgA2) (K:=10) (target:=4990) (ngoal:=1043585) (m60:=0x7ffffffffffffffffffffffff) (guard:=vgN8) (binit:=8788065) (lanes:=[(751479,9),(900027,9),(974301,9),(987135,9)]) (by decide +kernel) (bc (vb 0x1705108b0cc11615018a1d221518f0890d831334d16404e07008110282282e885823 vgU193 rfl) (bc (vb 0x1204c0960c61100ca1951c42111cb1d704530f34932304334702f4814cd3701e45e28315ce4d81e14884d3 vgU195 rfl) (bc (vb 0x610820c31041501851c62072562882c930a36238b38c42e44d48e4cf5184635a45314ef4b04515925954d7 vgU197 rfl) (bc (vb 0x170560950d311115018f1cd20b2c71e13622e31641044431014c54704ef5ee1d22f14c84cc vgU199 rfl) vc)))) (by decide +kernel)
lemma vgU216 : V 49073356845 4496293920 [45,754974720,1090519041,vfq,vgx] 7 := va (Q:=4496293920) (M:=49073356845) (A:=[45,754974720,1090519041,vfq,vgx]) (K:=7) (target:=4496293920) (ngoal:=44577062925) (m60:=vf9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhj : V 323747859 302252034 [19,318767104,17039361,34078722,vft] 6 := va (Q:=302252034) (M:=323747859) (A:=[19,318767104,17039361,34078722,vft]) (K:=6) (target:=302252034) (ngoal:=21495825) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey220 : Nat → List W → Nat := vby 0x100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001 0x20000028a0000000780020028000a0500580580060068069a070000078000005805800300300300000068001a000000069a07000007800300300300000028000a0000000492000000028a000000069a00000004920300000380000000028a05005005000500000580000050050003000003000500000500 0xa0000000300000000000a0000000580000000001a000000078000000005800000000300000000001a000000001a00000007800000000300000000000a0000000012000000000a000000020800000004100000000380000000020800000005000000000580000000050000000003000000000500 0x28a0000000500000028000a0100100100000000069a0100000100000010010000003000000000200008000000020803000003000100300100000020000800000004100000000208000000041000000004800100000100000000028001001001000100000100000010010001000001000100000100 0x20000020800000000000200200008050058050000006800000300000300000058050001001001000000400010000000041005000005000000000000000000000000000000000000000000000000068000000000000300000300000000000000000000000500000500000000000000000000000000000000 0x2002002080400000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x4004004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x400000000030000000004000000000400000000070000000005000000000400000000040000000004000000000400000000060000000003000000000300000000030000000003000000000400000000030000000004000000000300000000030000000004000000000300000000030000000003
def vgTree220 : vaa := (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (21474837760,3,[1280,vgw])) (.branch 80 (.leaf (ver,3,[768,vgw])) (.leaf (5244160,3,[1280,vbz])))) (.branch 160 (.leaf (21474837888,4,[1408,vgw,21474837760])) (.branch 200 (.leaf (21480080640,3,[1280,4296016128])) (.leaf (650,3,[520,640]))))) (.branch 360 (.branch 280 (.leaf (12884902784,4,[896,vgw,ver])) (.branch 320 (.leaf (1170,3,[1040,1152])) (.leaf (1690,4,[520,1040,1664])))) (.branch 400 (.leaf (650,3,[10,520])) (.branch 440 (.leaf (1170,3,[18,1040])) (.leaf (2621450,3,[10,vgNc])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (12888048384,3,[768,4298113280])) (.branch 560 (.leaf (30064772992,6,[1920,ver,21474837760])) (.leaf (1690,4,[26,520,1040])))) (.branch 640 (.leaf (6815770,4,[26,vgNc,vdg])) (.branch 680 (.leaf (12888048384,4,[768,3145728,4296016128])) (.leaf (5768576,4,[1408,vbz,5768448]))))) (.branch 840 (.branch 760 (.leaf (30064772992,5,[1920,vgw,ver,17179870208])) (.branch 800 (.leaf (25776621210,7,[26,1690,6815744,8592032264,vd7])) (.leaf (21480605056,4,[1408,4296016128,21480604928])))) (.branch 880 (.leaf (8592556042,4,[10,2621450,8592031752])) (.branch 920 (.leaf (1920,3,[768,1280])) (.leaf (8589935242,4,[10,650,vhp])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK220 : vz 32220120990 4298114562 vgTree220 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU220 : V 32220120990 4298114562 [30,1920,7864320,4296016132,8592032264,vd7] 10 := vd (Q:=4298114562) (M:=32220120990) (A:=[30,1920,7864320,4296016132,8592032264,vd7]) (K:=10) (target:=4298114562) (ngoal:=27922006428) (m60:=vfi) (guard:=vgN8) (binit:=9316514) (lanes:=[(15032386446,8),(23622321558,8),(32220119070,8),(6817434,7)]) (vj vgKey220 vgTreeOK220) (by decide +kernel) (bc (vb 0x30460c51de21925d4a15a25e0 vah rfl) (bc (vb 0x30461de21929d4a15a35e0 vah rfl) (bc (vb 0x50464de51b55c5997a37e4 vgU216 rfl) (bc (vb 0x80530d910111425a28211755d vhj rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU223 : V 6030807 1311746 [1472,6029312,262209,524418,1048836] 8 := va (Q:=1311746) (M:=6030807) (A:=[1472,6029312,262209,524418,1048836]) (K:=8) (target:=1311746) (ngoal:=4719061) (m60:=vf9) (guard:=32) (binit:=32) (lanes:=[(4981971,8)]) (by decide +kernel) (bc (vo rfl vkd) vc) (by decide +kernel)
def vhc : vaa := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (4526080,3,[266240,vgNe])) (.branch 62 (.leaf (vdh,3,[262208,vgNe])) (.leaf (5244160,3,[vbz,5242880])))) (.branch 124 (.leaf (5506368,4,[262208,vbz,vb2])) (.branch 155 (.leaf (5591040,4,[266240,1064960,vb2])) (.leaf (91526,5,[1408,8322,16644,90112]))))) (.branch 279 (.branch 217 (.leaf (95687,6,[1472,4161,8322,16644,94208])) (.branch 248 (.leaf (24582,3,[8194,24576])) (.leaf (91526,6,[1408,8322,24966,90112])))) (.branch 310 (.leaf (5592389,6,[1344,86016,266305,vgNa,vb2])) (.branch 341 (.leaf (24966,4,[384,8322,24576])) (.leaf (5591045,5,[266241,1064964,vb2,5591040])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (5592384,6,[1344,86016,266304,vcz,vb2])) (.branch 434 (.leaf (5592389,6,[86016,266305,vgNa,vb2,5506368])) (.leaf (4981952,4,[262208,524416,4980736])))) (.branch 496 (.leaf (5244160,3,[1280,vbz])) (.branch 527 (.leaf (vdh,3,[1088,262208])) (.leaf (5506368,4,[1344,262208,vbz]))))) (.branch 651 (.branch 589 (.leaf (94215,5,[4097,16388,86021,94208])) (.branch 620 (.leaf (5768576,4,[524416,vbz,5767168])) (.leaf (5592389,6,[1344,266305,vgNa,vb2,5591040])))) (.branch 713 (.branch 682 (.leaf (95687,6,[1472,8322,12483,16644,94208])) (.leaf (6030784,5,[262208,524416,vbz,6029312]))) (.branch 744 (.leaf (4527168,4,[266304,vdh,4526080])) (.leaf (4526080,3,[69632,266240])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK224 : vz 6125015 1393666 vhc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU224 : V 6125015 1393666 [1472,94208,6029312,266305,532610,vgNa] 10 := vd (Q:=1393666) (M:=6125015) (A:=[1472,94208,6029312,266305,532610,vgNa]) (K:=10) (target:=1393666) (ngoal:=4731349) (m60:=vfi) (guard:=vgN8) (binit:=8788065) (lanes:=[(5858710,9),(6123543,9),(5059795,9),(6030807,9)]) (vj (van vhc) vgTreeOK224) (by decide +kernel) (bc (vo rfl vkn) (bc (vb 0x1705309411815130534138239d09951a35e vgU66 rfl) (bc (vo rfl vke) (bc (vo rfl vgU223) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjp : V vek 1395746 [55,3520,225280,266305,vgNa,vcg,vgN8] 11 := va (Q:=1395746) (M:=vek) (A:=[55,3520,225280,266305,vgNa,vcg,vgN8]) (K:=11) (target:=1395746) (ngoal:=13251029) (m60:=0xffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(6125015,11)]) (by decide +kernel) (bc (vb 9263360458934006805 vgU224 rfl) vc) (by decide +kernel)
lemma vgU230 : V 9320675 264226 [35,2240,143360,266305,532610] 7 := va (Q:=264226) (M:=9320675) (A:=[35,2240,143360,266305,532610]) (K:=7) (target:=264226) (ngoal:=9056449) (m60:=vf9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU232 : V 3933135 3408386 [15,960,262209,1048836,vgNb] 7 := va (Q:=3408386) (M:=3933135) (A:=[15,960,262209,1048836,vgNb]) (K:=7) (target:=3408386) (ngoal:=524749) (m60:=vcx) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU233 : V 41875933671 4294969378 [39,2496,1073741889,vgu,vgv] 7 := va (Q:=4294969378) (M:=41875933671) (A:=[39,2496,1073741889,vgu,vgv]) (K:=7) (target:=4294969378) (ngoal:=37580964293) (m60:=vf9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU235 : V 64424513340 4294970912 [60,3840,vgv,vhp,17179870224] 7 := va (Q:=4294970912) (M:=64424513340) (A:=[60,3840,vgv,vhp,17179870224]) (K:=7) (target:=4294970912) (ngoal:=60129542428) (m60:=vcx) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU237 : V 3994575 3457538 [15,960,61440,266305,vgNa,vgNd] 9 := va (Q:=3457538) (M:=3994575) (A:=[15,960,61440,266305,vgNa,vgNd]) (K:=9) (target:=3457538) (ngoal:=537037) (m60:=vd6) (guard:=133152) (binit:=137313) (lanes:=[(3933135,8),(1864135,8),(2929355,8)]) (by decide +kernel) (bc (vo rfl vgU232) (bc (vb 0x90611551df2d33083603824e4 vgU233 rfl) (bc (vb 0x30610c910d1531841e22902d63634e4 vgU235 rfl) vc))) (by decide +kernel)
def vgKey239 : Nat → List W → Nat := vby 0x100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001 0x2c900b000068001a00001c000700000c0003038000000e01c000000700005800160580000016000045101104404510110000184006038000000e0000594016018000000600001c5007000038000e000028000a000038000e0180000006000028000a0000180006000018000604404510000000451000 0xb000020000800000400010000040001000000000e010000000400001000040100000004000000001100000000110000000006010000000400000000160000000006000000000700001000040000200008000000000e0100000004000000000a0000100004000000000600004400000000041000 0x410010000400010000010000400000c0000010000000401c0000001000040001004000000100000041001000044000000001040040200000008000010400401000000040000041001000020000800002800000000100004018000000000002000080000180000000010000404400410000000440000 0x208008000068000000001c0000000000000002000000080000000000000058000005800000000000440000044004100100000000000380000000000041001000000000000000104004000038000000000000000000200008000000000000000000000000000000000000000000000000000000000000 0x2c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000580000000000000000001c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0 0x600000000040000000004000000000300000000040000000003000000000400000000040000000004000000000400000000030000000004000000000500000000030000000006000000000400000000030000000004000000000300000000030000000003000000000300000000030000000003
def vgTree239 : vaa := (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (4526080,3,[266240,vgNe])) (.branch 80 (.leaf (vgz,3,[vgNe,18253877248])) (.leaf (1572870,3,[6,vc6])))) (.branch 160 (.leaf (1572870,3,[vc6,1572864])) (.branch 200 (.leaf (2621450,3,[10,vgNc])) (.leaf (6442450950,3,[vhq,6442450944]))))) (.branch 360 (.branch 280 (.leaf (3670030,4,[14,vc6,vgNc])) (.branch 320 (.leaf (2621450,3,[vgNc,2621440])) (.leaf (3670030,4,[vc6,vgNc,3670016])))) (.branch 400 (.leaf (1855495,6,[7,266241,1064964,1835008])) (.branch 440 (.leaf (6442450950,3,[6,vhq])) (.leaf (5849110,5,[22,1064964,4259856,5767168])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (15032385550,4,[vhq,8589934600,15032385536])) (.branch 560 (.leaf (1589254,3,[6,1064964])) (.leaf (18258137105,4,[17,vgNe,18253877249])))) (.branch 640 (.leaf (4526097,4,[17,266241,vgNe])) (.branch 680 (.leaf (23622320150,4,[vhq,17179869200,23622320128])) (.leaf (5767190,4,[vc6,vdg,5767168]))))) (.branch 840 (.branch 760 (.leaf (7516192775,3,[vhq,7516192769])) (.branch 800 (.leaf (15032385550,4,[14,vhq,8589934600])) (.leaf (786435,3,[262145,786432])))) (.branch 880 (.leaf (1835015,4,[262145,vc6,1835008])) (.branch 920 (.leaf (6815770,4,[vgNc,vdg,6815744])) (.leaf (2920459,6,[11,266241,2129928,2883584])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK239 : vz 33294250015 4298489858 vgTree239 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU239 : V 33294250015 4298489858 [31,8126464,33285996544,1074008065,4296032260,8592064520,17184129040] 11 := vd (Q:=4298489858) (M:=33294250015) (A:=[31,8126464,33285996544,1074008065,4296032260,8592064520,17184129040]) (K:=11) (target:=4298489858) (ngoal:=28995760157) (m60:=0xffffffffffffffffffffffff) (guard:=545392672) (binit:=562968738) (lanes:=[(6123543,9),(7188507,9),(7987230,8),(16106188815,8),(32220241950,10)]) (vj vgKey239 vgTreeOK239) (by decide +kernel) (bc (vb 0x504631735839541341d4de39b319 vgU8 rfl) (bc (vb 0x50460843173583d541341d4de55b319 vgU8 rfl) (bc (vb 0x50463583953d64134de39b3dc599 vgU20 rfl) (bc (vb 0xd0530810c714f1e22d00923580614e035f vgU230 rfl) (bc (vb 0x50841a31e02222613173543963d5413 vgU237 rfl) vc))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjq : V vek 1395746 [55,225280,14417920,266305,vgNa,vcg,vgN8] 11 := va (Q:=1395746) (M:=vek) (A:=[55,225280,14417920,266305,vgNa,vcg,vgN8]) (K:=11) (target:=1395746) (ngoal:=13251029) (m60:=0xffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(14380470,11)]) (by decide +kernel) (bc (vb 0x1404609811204c18e1c521729104b30818339504f309482 vkb rfl) vc) (by decide +kernel)
lemma vgU255 : V 51254397888 4529850880 [3008,788529152,vdu,vb7,vcy,vht] 7 := va (Q:=4529850880) (M:=51254397888) (A:=[3008,788529152,vdu,vb7,vcy,vht]) (K:=7) (target:=4529850880) (ngoal:=46724547008) (m60:=vik) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjr : V 59978547255 4664066082 [55,922746880,1090519041,vfr,vfq,34896609312] 7 := va (Q:=4664066082) (M:=59978547255) (A:=[55,922746880,1090519041,vfr,vfq,34896609312]) (K:=7) (target:=4664066082) (ngoal:=55314481173) (m60:=vik) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjs : V 16361718720 4533256704 [960,3932160,251658240,vch,vcq,vc0] 8 := va (Q:=4533256704) (M:=16361718720) (A:=[960,3932160,251658240,vch,vcq,vc0]) (K:=8) (target:=4533256704) (ngoal:=11828462016) (m60:=vfs) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjt : V 25087968704 4665377792 [1472,6029312,vfv,vch,vcq,vb8] 8 := va (Q:=4665377792) (M:=25087968704) (A:=[1472,6029312,vfv,vch,vcq,vb8]) (K:=8) (target:=4665377792) (ngoal:=20422590912) (m60:=vd6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vi1 : V 29451093696 438568448 [1728,7077888,452984832,vch,vc0,vb8] 8 := va (Q:=438568448) (M:=29451093696) (A:=[1728,7077888,452984832,vch,vc0,vb8]) (K:=8) (target:=438568448) (ngoal:=29012525248) (m60:=vd6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey261 : Nat → List W → Nat := vby 0x100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001 0x1b6c0000000b2c00000015540000038f0003c000134c000000030c0000000070070000007407400000540540038f0003c005970005c005970005c0000050050006196400000411440000060064064000196400000011440000000064064000004404400515540540070074074005155405400700740740 0x6c000000002c0000000054000000000003c000004c000000000c0000000000070000000007400000000540000f000000001700000000000005c0000000050000006400000000440000000000064000006400000000440000000000064000000004400000000540000000074000000005400000000740 0x208000000020800000004100000000f0000000002080000000208000000002002000000200200000040040000820003c000820005c00017000000000040040000196400000011440000000064064000082000000010400000000020020000004004000015000000010074010000005400000000740000 0x820000000082000000010400000008200008000104000000000000000000040040000004004000000000000010400010001040001000082000080000000000002082000000410400000020020020000104000000000000000000040040000000000000104540100020020020000150000000100100100 0x1040000000000000000000000000010400010000000000000000000000000000000000000000000000000000020800020004100004000104000100000000000004104000000000000000040040040000000000000000000000000000000000000000000410400400040040040001041001000200200200 0x20800020000000000000000000000000000000000000000000000000000000000000000000000000410000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004104004000400400400 0x500000000040000000004000000000600000000040000000003000000000400000000040000000003000000000600000000060000000006000000000300000000050000000004000000000500000000040000000003000000000400000000030000000005000000000500000000060000000006
def vgTree261 : vaa := (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (30072375104,6,[1856,7602176,4296016128,vdi,vej])) (.branch 80 (.leaf (21832664384,6,[1344,vb2,352321536,vcq,vb8])) (.leaf (30072375104,5,[1856,4302569728,vdi,vej])))) (.branch 160 (.leaf (21832664384,5,[1344,352321536,4367581440,vb8])) (.branch 200 (.leaf (vdh,3,[1088,vgN7])) (.leaf (6555200,4,[1600,2097664,vgN7]))))) (.branch 360 (.branch 280 (.leaf (289669120,3,[vgNe,272629760])) (.branch 320 (.leaf (425984000,4,[6553600,136314880,272629760])) (.leaf (25776358976,5,[1600,6555200,vdi,vej])))) (.branch 400 (.leaf (17469538304,4,[vgNe,289669120,17452498944])) (.branch 440 (.leaf (26195787776,5,[6553600,425984000,8726249472,17452498944])) (.leaf (5244160,3,[1280,vgN7])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (24008197568,6,[1472,vfv,vdu,vb7,vgf])) (.branch 560 (.leaf (24008197568,6,[vfv,2181039552,vb7,vgf])) (.leaf (15284044736,6,[251658240,2181039040,vb7,vcy])))) (.branch 640 (.leaf (5506368,3,[1344,vgN7])) (.branch 680 (.leaf (7604032,4,[1856,2097664,vgN7])) (.leaf (7341824,4,[1792,2097664,vgN7]))))) (.branch 840 (.branch 760 (.leaf (51118080,3,[786432,vdj])) (.branch 800 (.leaf (323747840,4,[4980736,vdj,272629760])) (.leaf (15284044736,6,[960,251658240,vdu,vb7,vcy])))) (.branch 880 (.leaf (357826560,4,[vb2,68157440,272629760])) (.branch 920 (.leaf (187432960,4,[2883584,vdj,136314880])) (.leaf (460062720,5,[7077888,vdj,136314880,272629760])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK261 : vz 33814218688 4801693184 vgTree261 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU261 : V 33814218688 4801693184 [1984,8126464,520093696,vch,vcq,vc0,vb8] 10 := vd (Q:=4801693184) (M:=33814218688) (A:=[1984,8126464,520093696,vch,vcq,vc0,vb8]) (K:=10) (target:=4801693184) (ngoal:=29012525504) (m60:=0xfffffffffffffffffffffffff) (guard:=133152) (binit:=137313) (lanes:=[(16361718720,9),(25087968704,9),(29451093696,9)]) (vj vgKey261 vgTreeOK261) (by decide +kernel) (bc (vo rfl vjs) (bc (vo rfl vjt) (bc (vo rfl vi1) vc))) (by decide +kernel)
lemma vgU263 : V 255591375 238289410 [15,3932160,251658240,34078850,68157700,136315400] 8 := va (Q:=238289410) (M:=255591375) (A:=[15,3932160,251658240,34078850,68157700,136315400]) (K:=8) (target:=238289410) (ngoal:=17301965) (m60:=vfs) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vju : V 49085156160 4499704320 [2880,11796480,754974720,vcq,vc0,vcr] 8 := vb 0x2404c09e0d818819f21425a48a22251651c6094a1695 vgU263 rfl
lemma vgU265 : V 11451115 2394658 [43,2752,11272192,532610,vgNd,vgN8] 8 := va (Q:=2394658) (M:=11451115) (A:=[43,2752,11272192,532610,vgNd,vgN8]) (K:=8) (target:=2394658) (ngoal:=9056457) (m60:=vd6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjv : V 57811406144 4631825408 [3392,vet,889192448,vcq,vb8,vcr] 8 := vb 0x1905d0c914b1811de25b2c231f3643e14634d75164d8 vgU265 rfl
set_option maxRecDepth 10000 in
lemma vjw : V 62174531136 405016064 [3648,14942208,956301312,vc0,vb8,vcr] 8 := vb 0x1991de25c29d2da4d87e4 vi1 rfl
def vgKey268 : Nat → List W → Nat := vby 0x100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001 0x61964064000005405400b2d000b4000005005000d35000d400000e40e4006196400000000a40a400000c40c400000840840001964000000009009000600640640041144000005155405400d35000d4000114400000b2d000b40000064064000004404400900000900070074074005155405400700740740 0x64000000005400000000b4000000005000000000d400000000e4000006400000000000a400000000c400000000840000064000000000009000000000640000044000000000005400000000d4000004400000000000b40000000064000000004400000000900000000074000000005400000000740 0x6406400000400400002d00000000004004000035000000000020020000196400000000200200000040040000008008000008200000000080080000006406400011440000001500000000350000000010400000002d000000000020020000004004000800000800010074010000005400000000740000 0x1900000000000000000104000100000000000001040001000000400400020820000000008008000000800800000000000000104000000000000000020020020004104000000104540100041000040000000000000208000200000040040000000000000000000000020020020000150000000100100100 0x20820020000000000000208000200000000000004100004000000800800041040000000000000000000000000000000000000000000000000000000040040040000000000000410400400082000080000000000000820000800000000000000000000000000000000040040040001041001000200200200 0x41040040000000000000820000800000000000008200008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000092400090000000000000924000900000000000000000000000000000000000000000004104004000400400400 0x600000000030000000006000000000300000000060000000005000000000500000000040000000004000000000300000000040000000003000000000500000000040000000005000000000700000000030000000007000000000400000000030000000003000000000500000000060000000006
def vgTree268 : vaa := (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (30072375104,6,[1856,7602176,4296016128,vdi,vej])) (.branch 80 (.leaf (21832664384,6,[1344,vb2,352321536,vcq,vb8])) (.leaf (30072375104,5,[1856,4302569728,vdi,vej])))) (.branch 160 (.leaf (38654707968,3,[2304,vfl])) (.branch 200 (.leaf (vdh,3,[1088,vgN7])) (.leaf (6555200,4,[1600,2097664,vgN7]))))) (.branch 360 (.branch 280 (.leaf (47999617856,7,[2880,754974720,vcy,vht,39258687744])) (.branch 320 (.leaf (289669120,3,[vgNe,272629760])) (.leaf (56723770688,7,[3392,889192448,vgf,vht,39258687744])))) (.branch 400 (.leaf (21832664384,5,[1344,352321536,4367581440,vb8])) (.branch 440 (.leaf (17469538304,4,[vgNe,289669120,17452498944])) (.leaf (25776358976,5,[1600,6555200,vdi,vej])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (9439488,3,[2304,vgN6])) (.branch 560 (.leaf (425984000,4,[6553600,136314880,272629760])) (.leaf (8652864,3,[2112,vgN6])))) (.branch 640 (.leaf (12848192,4,[3136,vgN7,vgN6])) (.branch 680 (.leaf (10750528,4,[2624,2097664,vgN6])) (.leaf (26195787776,5,[6553600,425984000,8726249472,17452498944]))))) (.branch 840 (.branch 760 (.leaf (14945856,5,[3648,2097664,vgN7,vgN6])) (.branch 800 (.leaf (56723770688,6,[3392,889192448,vb7,vgf,vht])) (.leaf (5244160,3,[1280,vgN7])))) (.branch 880 (.leaf (47999617856,6,[2880,754974720,vb7,vcy,vht])) (.branch 920 (.leaf (5506368,3,[1344,vgN7])) (.leaf (26195789376,6,[1600,6555200,419430400,vc0,vb8])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK268 : vz 66537656128 4768140800 vgTree268 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU268 : V 66537656128 4768140800 [3904,15990784,1023410176,vcq,vc0,vb8,vcr] 10 := vd (Q:=4768140800) (M:=66537656128) (A:=[3904,15990784,1023410176,vcq,vc0,vb8,vcr]) (K:=10) (target:=4768140800) (ngoal:=61769515328) (m60:=0xfffffffffffffffffffffffff) (guard:=133152) (binit:=137313) (lanes:=[(49085156160,9),(57811406144,9),(62174531136,9)]) (vj vgKey268 vgTreeOK268) (by decide +kernel) (bc (vo rfl vju) (bc (vo rfl vjv) (bc (vo rfl vjw) vc))) (by decide +kernel)
def vhd : vaa := (.leaf (43648289344,6,[2624,10747904,687865856,vc0,vcr]))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK270 : vz 46903593664 170134016 vhd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma via : V 46903593664 170134016 [2752,11272192,vga,vch,vc0,vcr] 8 := vd (Q:=170134016) (M:=46903593664) (A:=[2752,11272192,vga,vch,vc0,vcr]) (K:=8) (target:=170134016) (ngoal:=46733459648) (m60:=vfi) (guard:=0) (binit:=0) (lanes:=[]) (vj (vhm vhd) vgTreeOK270) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU271 : V 42540468672 4396943360 [2496,10223616,654311424,vch,vcq,vcr] 7 := va (Q:=4396943360) (M:=42540468672) (A:=[2496,10223616,654311424,vch,vcq,vcr]) (K:=7) (target:=4396943360) (ngoal:=38143525312) (m60:=vfi) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey273 : Nat → List W → Nat := vby 0x100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001 0xac0ac0000b2c00000a00a40a40000b2c000000279c000000071c000000279c000000238c0000030c00030008a38c000000830c000000009009000000940940038f0003c0030030030000008c08c000008c08c00000a40a4000071c000000238c000000030c000000030c000003000003000000840840 0x80ac000020800000000000a4000002c000000009c000000001c000000020800000002080000000000030000008c000000000c000000000009000000000940000f000000000000030000000808c000000008c00000000a40000208000000008c0000000208000000000c000000000003000000000840 0x20020000082000000000a40a4000020800000002080000000208000000041000000020800000000c00000000238c000000030c00000000800800000080080000820003c00000300000000080080000000800800000200200000410000000020800000003000000000208000002000002000000800800 0x800800000b0000000200200200000820000000041000000004100000002080000000230000000208000200008208000000820800000000000000000000000001040001000200200200000000000000008008000000800800000700000000208000000000000000000000000000000000000000000000 0x800800800000000000000208000000000000000002700000000000000000000000000082080000000000000000000000000000000000002080002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0 0x400000000040000000005000000000400000000050000000004000000000500000000040000000004000000000500000000040000000003000000000300000000060000000004000000000300000000040000000004000000000400000000040000000003000000000300000000030000000003
def vgTree273 : vaa := (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (8652864,3,[2112,vgN6])) (.branch 80 (.leaf (ver,3,[768,ves])) (.leaf (51118080,3,[786432,vdj])))) (.branch 160 (.leaf (51118080,3,[vdj,50331648])) (.branch 200 (.leaf (596377600,4,[9175040,vdj,545259520])) (.leaf (119275520,4,[vdj,68157440,117440512]))))) (.branch 360 (.branch 280 (.leaf (10750528,4,[2624,2097664,vgN6])) (.branch 320 (.leaf (9177280,4,[2240,524416,vgN6])) (.leaf (9177280,3,[526528,vgN6])))) (.branch 400 (.leaf (12888048384,4,[768,3145728,vdi])) (.branch 440 (.leaf (15284044736,6,[251658240,2181039040,vb7,vcy])) (.leaf (9701696,3,[2368,vgN6])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (9439488,3,[2304,vgN6])) (.branch 560 (.leaf (2198601728,4,[786432,51118080,2181562368])) (.leaf (37103599616,5,[9175040,596377600,2181562368,34904997888])))) (.branch 640 (.leaf (13086229248,4,[768,201326592,vcy])) (.branch 680 (.leaf (596377600,4,[vdj,545259520,587202560])) (.leaf (664535040,5,[vdj,68157440,545259520,654311424]))))) (.branch 840 (.branch 760 (.leaf (119275520,4,[1835008,vdj,68157440])) (.branch 800 (.leaf (664535040,5,[10223616,vdj,68157440,545259520])) (.leaf (187432960,4,[2883584,vdj,136314880])))) (.branch 880 (.leaf (42960423488,5,[2624,10750528,vdi,34368129024])) (.branch 920 (.leaf (187432960,4,[vdj,136314880,vfj])) (.leaf (11274944,4,[527040,2097664,vgN6])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK273 : vz 51266718656 4533258752 vgTree273 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vjx : V 51266718656 4533258752 [3008,12320768,788529152,vch,vcq,vc0,vcr] 10 := vd (Q:=4533258752) (M:=51266718656) (A:=[3008,12320768,788529152,vch,vcq,vc0,vcr]) (K:=10) (target:=4533258752) (ngoal:=46733459904) (m60:=0x7ffffffffffffffffffffffff) (guard:=vcs) (binit:=37069924449) (lanes:=[(16361718720,9),(46903593664,9),(51254397888,8),(42540468672,8),(49085156160,9),(50478189504,8)]) (vj vgKey273 vgTreeOK273) (by decide +kernel) (bc (vo rfl vjs) (bc (vo rfl via) (bc (vo rfl vgU255) (bc (vo rfl vgU271) (bc (vo rfl vju) (bc (vb 0x804a08910714c49d4d951b55a5de7a37df860 vjr rfl) vc)))))) (by decide +kernel)
def vhe : vaa := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (8650785,3,[262145,vc5])) (.branch 62 (.leaf (196656,3,[65552,196608])) (.leaf (12845105,4,[262145,vdg,vd5])))) (.branch 124 (.leaf (200753,4,[4097,65552,200704])) (.branch 155 (.leaf (12779568,4,[196608,4259856,12582912])) (.leaf (8650785,3,[33,262145]))))) (.branch 279 (.branch 217 (.leaf (8785953,4,[135168,266241,vc5])) (.branch 248 (.leaf (196656,3,[48,65552])) (.leaf (147492,3,[16388,147456])))) (.branch 310 (.leaf (9437220,3,[vc6,9437184])) (.branch 341 (.leaf (12845105,4,[49,262145,vdg])) (.leaf (200753,4,[49,4097,65552])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (9699365,4,[262145,vc6,9699328])) (.branch 434 (.leaf (13045809,5,[200704,266241,4259856,vd5])) (.leaf (13045809,6,[49,266241,4259856,vd5])))) (.branch 496 (.leaf (213044,4,[16388,65552,212992])) (.branch 527 (.leaf (13631540,4,[vc6,vdg,vdf])) (.leaf (200753,3,[65552,200705]))))) (.branch 651 (.branch 589 (.leaf (13045809,6,[49,200704,266241,4259856])) (.branch 620 (.leaf (13893685,5,[262145,vc6,vdg,vet])) (.leaf (151589,4,[4097,16388,151552])))) (.branch 682 (.leaf (12845105,3,[262145,12845072])) (.branch 713 (.leaf (8785953,3,[397313,vc5])) (.leaf (217141,5,[4097,16388,65552,217088])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK277 : vz 14110773 1392672 vhe = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU277 : V 14110773 1392672 [53,217088,vet,266241,1064964,4259856] 8 := vd (Q:=1392672) (M:=14110773) (A:=[53,217088,vet,266241,1064964,4259856]) (K:=8) (target:=1392672) (ngoal:=12718101) (m60:=vcx) (guard:=2080) (binit:=2145) (lanes:=[(9850917,7),(13844532,7)]) (vj (van vhe) vgTreeOK277) (by decide +kernel) (bc (vb 0x4609910d05339d4574d851a vhj rfl) (bc (vb 0x1805109910115339a45451d585 vhj rfl) vc)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjy : V 869010624 302255104 [3264,13369344,vdv,vgc,vgb,855638016] 8 := vb 0x1409e11915a1921cd28f2d148651d5835c5 vgU277 rfl
def vgKey279 : Nat → List W → Nat := vby 0x100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001 0xd35000d4000071c00000000cc0cc000004c04c000030c000005155405400c31c40c400000d40d400000d00d00000054054000008c08c000008c08c00500500500000094094005970005c000009009000d35000d4005970005c005140005000000c40c400000440440000050050000008408400500000500 0xd4000020800000000080cc000000804c0000208000000000005400000000c400000000d400000000d00000000054000000008c000000808c00000000500000000094000000005c000000009000000000d40001700000000000005000000000c400000000440000000050000000008400000000500 0x104000100000410000000004004000000400400000300000000005400000000c40000000040040000004004000000400400000008008000008008000400400400000080080000170000000000800800003500000000820005c0001400000000004004000000400400000040040000008008000400000400 0x41000040000070000000000800800000000000000000000000015000000003100000000008008000000800800000000000000008008000000000000000000000000000000000082000080000000000001040001000104000100041000040000008008000000000000000000000000000000000000000000 0x83500080000000000000000000000000000000000000000000104100100041040040000000000000000000000000000000000000000000000000000000000000000000000000104000100000000000004100004000410000400000000000000000000000000000000000000000000000000000000000000 0x410400400082080080000000000000000000000000000000000000000000000000000000000000000000000000410000400000000000008200008000000000000000000000000000000000000000000000000000000000000000000000000 0x600000000040000000004000000000300000000030000000006000000000600000000040000000004000000000300000000040000000003000000000300000000030000000006000000000300000000060000000006000000000400000000040000000003000000000300000000030000000003
def vgTree279 : vaa := (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (21474837760,3,[1280,17179870208])) (.branch 80 (.leaf (8652864,3,[2112,vgN6])) (.leaf (5244160,3,[1280,vgN7])))) (.branch 160 (.leaf (vdh,3,[1088,vgN7])) (.branch 200 (.leaf (12848192,4,[3136,vgN7,vgN6])) (.leaf (21810382080,4,[1280,335544320,vgf]))))) (.branch 360 (.branch 280 (.leaf (24008197568,6,[vfv,2181039552,vb7,vgf])) (.branch 320 (.leaf (56723770688,6,[3392,889192448,vb7,vgf,vht])) (.leaf (9439488,3,[2304,vgN6])))) (.branch 400 (.leaf (24008197568,6,[1472,vfv,vdu,vb7,vgf])) (.branch 440 (.leaf (9701696,3,[2368,vgN6])) (.leaf (21480080640,3,[1280,vej])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (9177280,3,[526528,vgN6])) (.branch 560 (.leaf (9177280,4,[2240,524416,vgN6])) (.leaf (5506368,3,[1344,vgN7])))) (.branch 640 (.leaf (13634816,4,[3328,vgN7,vgN6])) (.branch 680 (.leaf (13897024,4,[3392,vgN7,vgN6])) (.leaf (52374539328,6,[3136,vd5,822083584,vb8,vcr]))))) (.branch 840 (.branch 760 (.leaf (21832664384,6,[1344,vb2,352321536,vcq,vb8])) (.branch 800 (.leaf (51118080,3,[vdj,50331648])) (.leaf (4981952,3,[525504,vgN7])))) (.branch 880 (.leaf (13372608,4,[527552,vgN7,vgN6])) (.branch 920 (.leaf (119275520,4,[vdj,68157440,117440512])) (.leaf (56723770688,6,[3392,vb7,vgf,35248932864])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK279 : vz 59992968640 4665379840 vgTree279 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU279 : V 59992968640 4665379840 [3520,14417920,922746880,vch,vcq,vb8,vcr] 10 := vd (Q:=4665379840) (M:=59992968640) (A:=[3520,14417920,922746880,vch,vcq,vb8,vcr]) (K:=10) (target:=4665379840) (ngoal:=55327588800) (m60:=0xffffffffffffffffffffffff) (guard:=133152) (binit:=137313) (lanes:=[(25087968704,9),(57811406144,9),(869010624,9)]) (vj vgKey279 vgTreeOK279) (by decide +kernel) (bc (vo rfl vjt) (bc (vo rfl vjv) (bc (vo rfl vjy) vc))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjz : V 64356093632 438570496 [3776,15466496,989855744,vch,vc0,vb8,vcr] 10 := va (Q:=438570496) (M:=64356093632) (A:=[3776,15466496,989855744,vch,vc0,vb8,vcr]) (K:=10) (target:=438570496) (ngoal:=63917523136) (m60:=0xffffffffffffffffffffffff) (guard:=vgN8) (binit:=8788065) (lanes:=[(29451093696,9),(46903593664,9),(62174531136,9),(869010624,9)]) (by decide +kernel) (bc (vo rfl vi1) (bc (vo rfl via) (bc (vo rfl vjw) (bc (vo rfl vjy) vc)))) (by decide +kernel)
def ve4 : Nat → List W → Nat := va0 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x5165800124d34c075d74000ebbec001c01cf2028029a405805b68070075d01453480028a28000180006006006590155758002aaaa000009a6980a29a6901a69a00034d75000618e388061964000e00eba000c71c4071cf2000e38e0000c32c80000e79000000679800008e30003ef80000c710000079e0000175c00000e380000039e40000534800004d30003ae8000001964000db6000015540000165800004d300000186000000c71000010c20006590000002288001144001c73c8000001c7000003ae8000051400000aaa00001b6c000026980d350350002288001e7c07c000db6d8028b2cb0071e01e01801964069a81a80000e79000014d2000031c40000430804934d300b2e02e0004d34c000032c80000451 0x5800000004c000074000000ec000001c800000290000000168000001d00001480000028000000006000006400000158000002a0000000098000002900001a00000035000000018800006400000003a000000c4000072000000e0000032000000208000000041000000820000410000041000000104000002080000041000000082000001040000008200008200000008200001040000041000000410000008200000104000000410000010400002080000002080001040000001c8000000070000000e800000140000002a0000026c000004980000035000008800007c0000000360000002c00001e00000000064000001a8000003900000052000000c40000010800004c00002e00000001300000000c80000011 0x10410000001300004104000082080004004100080082000805a20010074400411480008228000080002002002080010410000208200000026000000a4000209a000041350000006200020820000000e8000003100010472000208e0000032c80000410000000208000008200000820000082000000208000004100000082000000104000004100000041000010400000010400004100000104000001040000041000000180000000820000010800004100000002200001100000410400000008200000104000004100000082000000820000020800035000000208000020807c000104d8000b0000010401e0000196400820020000020800000410000010400000410000130000010402e0000824c000010400000410 0x4104000004c000010474000208ec0008008200200208001805a60030074c01053000020a20000000000004004100041158000822a0000010410002900000820800010410000018800004104000020023a0004104002082000041040000410400000820000000410000008c000010400000c40000004100000104000000e000000020800000520000004c00002080000001900000820000015000000160000004c000000000000000c40000000000006400000000000000000000820800000010400000208000000000000000000001040000000000104004000000000041001000041040008208b002080080080082002080080000041000001040000020800000000000820930020800800041040000020800000000 0x500580002082080208200004104000100104002802900040041000400410000000000000000000000000060064001057000020aa00000082080020820801069000020d60000208208006006400040041000082080041cc000083880000820800000e4000000066000000000000208000000000000078000001700000000000000039000000000000000000003a00000000000000d80000000000000000000000000000000000000000000000000000000000000000000000000107300000000000000000000000000000000000000000000000000041001000000000008200200008208002082080041001001001040041a810000008200000000000000000000000000410410008200200004c000000000000000000 0x1041040041d4000083b80001c01c800000000000000000000000000000000000000000000000000000000000000000000000000980000820820000000000000000004104100000000000800820000c400000000000000000000000000000000000000000000000000003e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008200200000000001040040000d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0xa000000180000003800000070000000c0000001400000030000000600000008000000100000001800000050000000c000000180000003000000060000000a000000140000003000000050000000c000000180000003000000060000000a000000140000002800000040000000c0000001000000028000000500000008000000140000002000000040000000a00000010000000280000004000000080000001000000018000000400000006000000100000001800000030000000a000000100000002000000030000000600000010000000180000006000000060000001c0000003800000060000000c0000001400000030000000500000008000000100000001800000060000000c00000018000000200000003
def veb : vaa := (.branch 1116 (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (1105,3,[17,1040])) (.leaf (1625,4,[25,520,1040]))) (.branch 93 (.leaf (79059,6,[1216,8339,66576,77824])) (.leaf (5861399,6,[94208,532503,1064964,4259856])))) (.branch 186 (.branch 155 (.leaf (4797651,6,[1216,77824,532627,vcg])) (.leaf (2145,3,[33,2080]))) (.branch 217 (.leaf (3185,4,[49,1040,2080])) (.branch 248 (.leaf (2665,4,[41,520,2080])) (.leaf (3705,5,[57,520,1040,2080])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (13848629,6,[53,1064964,4259856,8605728])) (.leaf (6293081,5,[25,1625,vgNb,vb1]))) (.branch 372 (.leaf (3731471,6,[61440,532495,1064964,2129928])) (.leaf (2667211,6,[704,45056,532619,vgNd])))) (.branch 465 (.branch 434 (.leaf (112347,7,[1728,8347,33288,66576,110592])) (.leaf (7991327,7,[126976,532511,1064964,2129928,4259856]))) (.branch 496 (.leaf (70720,3,[1088,66560])) (.branch 527 (.leaf (13848629,6,[53,217088,1064964,4259856,8519712])) (.leaf (1235,3,[147,1040]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (1755,4,[155,520,1040])) (.leaf (1365,3,[21,1040]))) (.branch 651 (.leaf (1300,3,[20,1040])) (.leaf (1885,4,[29,520,1040])))) (.branch 744 (.branch 713 (.leaf (1820,4,[28,520,1040])) (.leaf (14917184,5,[3648,2130432,vbq,8624128]))) (.branch 775 (.leaf (70720,3,[66560,69632])) (.branch 806 (.leaf (1105,3,[1040,1088])) (.leaf (104000,4,[33280,66560,102400])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (2145,3,[2080,2112])) (.leaf (3185,4,[1040,2080,3136]))) (.branch 930 (.leaf (12480,3,[8320,12288])) (.leaf (79040,4,[8320,66560,77824])))) (.branch 1023 (.branch 992 (.leaf (45760,4,[8320,33280,45056])) (.leaf (87360,4,[16640,66560,86016]))) (.branch 1054 (.leaf (112320,5,[8320,33280,66560,110592])) (.branch 1085 (.leaf (1625,4,[520,1040,1600])) (.leaf (120640,5,[16640,33280,66560,118784])))))))) (.branch 1674 (.branch 1395 (.branch 1240 (.branch 1178 (.branch 1147 (.leaf (1235,4,[130,1040,1216])) (.leaf (2665,4,[520,2080,2624]))) (.branch 1209 (.leaf (3705,5,[520,1040,2080,3648])) (.leaf (29120,4,[8320,16640,28672])))) (.branch 1302 (.branch 1271 (.leaf (95680,5,[8320,16640,66560,94208])) (.leaf (62400,5,[8320,16640,33280,61440]))) (.branch 1333 (.leaf (203840,4,[66560,133120,200704])) (.branch 1364 (.leaf (128960,6,[8320,16640,33280,66560,126976])) (.leaf (2275,4,[130,2080,2240])))))) (.branch 1519 (.branch 1457 (.branch 1426 (.leaf (3315,5,[130,1040,2080,3264])) (.leaf (237120,5,[33280,66560,133120,233472]))) (.branch 1488 (.leaf (6395456,5,[102400,104000,2130432,vbq])) (.leaf (14913024,6,[3584,2133504,vbq,8620032])))) (.branch 1581 (.branch 1550 (.leaf (14917184,6,[3648,2133568,vbq,8624128])) (.leaf (203889,6,[49,3136,66576,133152,200704]))) (.branch 1612 (.leaf (7341917,6,[29,1856,1048861,vgNb,vb1])) (.branch 1643 (.leaf (6395456,5,[1600,2130432,vbq,6293056])) (.leaf (12786801,6,[49,3136,200704,vcg,vgN8]))))))) (.branch 1953 (.branch 1798 (.branch 1736 (.branch 1705 (.leaf (13851968,5,[3392,1068352,vbq,8607744])) (.leaf (13847808,5,[3328,1068288,vbq,8603648]))) (.branch 1767 (.leaf (10656361,6,[41,2624,167936,vgNd,vgN8])) (.leaf (79059,6,[19,1216,8322,66576,77824])))) (.branch 1860 (.branch 1829 (.leaf (11184768,6,[2688,532608,2132608,8562688])) (.leaf (11188928,6,[2752,532608,2132672,8566784]))) (.branch 1891 (.leaf (6293081,5,[1600,vgNb,vb1,6293056])) (.branch 1922 (.leaf (3145740,3,[12,vc6])) (.leaf (10652160,4,[2560,2132480,8554496])))))) (.branch 2077 (.branch 2015 (.branch 1984 (.leaf (10656320,4,[2624,2132544,8558592])) (.leaf (7341917,6,[29,1050436,3147596,vb1]))) (.branch 2046 (.leaf (11537261,6,[45,1051460,3148620,vgNf])) (.leaf (10488425,5,[2624,vgNb,vgNf,10488384])))) (.branch 2139 (.branch 2108 (.leaf (14683769,6,[3648,vgNb,vb1,vgNf,14683712])) (.leaf (15449792,7,[3776,532608,2133696,vbq,8632320]))) (.branch 2170 (.leaf (15445632,7,[3712,532608,2133632,vbq,8628224])) (.branch 2201 (.leaf (4797651,6,[19,1216,77824,532610,vcg])) (.leaf (2667200,5,[704,532608,2130432,2622144])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK283 : vz 16777215 1172344 veb = true := by decide +kernel
abbrev vgP283 : List (Nat × Nat) := [(8128479,8),(8255455,11),(16244605,11),(12516335,11),(vek,11),(15711995,11)]
abbrev vix := vff 16777215 1172344 12 [63,4032,258048,532610,vgNa,vgNd,vcg,vgN8] vgP283
abbrev vgp := vf3 16777215 0x7fffffffffffffffffffffffffffffffffff vcs 12 vix
abbrev vgr := vde (veo veb ve4) 16777215 1172344 0x7fffffffffffffffffffffffffffffffffff vcs 11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck283_0 : ((vgp.drop 0).take 6).all vgr = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck283_1 : ((vgp.drop 6).take 3).all vgr = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck283_2 : (vgp.drop 9).all vgr = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved283 : vix.all (vde (veo veb ve4) 16777215 1172344 0x7fffffffffffffffffffffffffffffffffff vcs 12) = true := vir (veo veb ve4) 16777215 1172344 15604871 0x7fffffffffffffffffffffffffffffffffff vcs 9 vix (by decide +kernel) (vco (xs:=vgp) (p:=vgr) (d:=0) vgCheck283_0 (vco (xs:=vgp) (p:=vgr) (d:=6) vgCheck283_1 vgCheck283_2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU283 : V 16777215 1172344 [63,4032,258048,532610,vgNa,vgNd,vcg,vgN8] 12 := vd (Q:=1172344) (M:=16777215) (A:=[63,4032,258048,532610,vgNa,vgNd,vcg,vgN8]) (K:=12) (target:=1172344) (ngoal:=15604871) (m60:=0x7fffffffffffffffffffffffffffffffffff) (guard:=vcs) (binit:=35995916388) (lanes:=[(8128479,8),(8255455,11),(16244605,11),(12516335,11),(vek,11),(15711995,11)]) (vj ve4 vgTreeOK283) (by decide +kernel) (bc (vb 0x50410c20c60cc19d1d921b25a29e0d83143563953dc41345742331f3a13604640e21cd24e20f191292 vjr rfl) (bc (vb 0x70480890ca10b14c0130540950d611715831935a39b3dc41d45e01f0600a10e2123164 vgU261 rfl) (bc (vb 0x70480890ca10b14c0130540950d611715831935a39b3dc41d45e01f0600a10e2123164 vgU268 rfl) (bc (vb 0x70480890ca10b14c0130540950d611715831935a39b3dc41d45e01f0600a10e2123164 vjx rfl) (bc (vb 0x70480890ca10b14c0130540950d611715831935a39b3dc41d45e01f0600a10e2123164 vgU279 rfl) (bc (vb 0x70480890ca10b14c0130540950d611715831935a39b3dc41d45e01f0600a10e2123164 vjz rfl) vc)))))) vgSolved283
set_option maxRecDepth 10000 in
lemma vgU291 : V 392000960 370492416 [1472,94208,vfv,34087040,68174080,272696320] 10 := va (Q:=370492416) (M:=392000960) (A:=[1472,94208,vfv,34087040,68174080,272696320]) (K:=10) (target:=370492416) (ngoal:=21508544) (m60:=vfs) (guard:=545392672) (binit:=596519074) (lanes:=[(323749056,8),(323825664,8),(119304640,8),(5592384,7),(357827904,7)]) (by decide +kernel) (bc (vb 0x1921cd21728f2da19448c51d5d9 vb0 rfl) (bc (vb 0x1942172da31234d39148c51d5d9 vb0 rfl) (bc (vb 0x808910732335f3a141a4914cd50f599695 vkv rfl) (bc (vb 0x1982172952d3312391 vhv rfl) (bc (vb 0x1982172952d339d41b459 vhv rfl) vc))))) (by decide +kernel)
lemma vi2 : V 32767 3170 [7,56,448,3584,5266,10532] 8 := va (Q:=3170) (M:=32767) (A:=[7,56,448,3584,5266,10532]) (K:=8) (target:=3170) (ngoal:=29597) (m60:=1125899906842623) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vib : V 65535 458 [15,240,3840,4642,9284,18568] 8 := va (Q:=458) (M:=65535) (A:=[15,240,3840,4642,9284,18568]) (K:=8) (target:=458) (ngoal:=65077) (m60:=vjc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU303 : V 38177343680 33818624 [2240,9175040,587202560,vch,vcr] 6 := va (Q:=33818624) (M:=38177343680) (A:=[2240,9175040,587202560,vch,vcr]) (K:=6) (target:=33818624) (ngoal:=38143525056) (m60:=134217727) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU305 : V vgN9 25034 vgA2 10 := va (Q:=25034) (M:=vgN9) (A:=vgA2) (K:=10) (target:=25034) (ngoal:=1023541) (m60:=0x7ffffffffffffffffffffff) (guard:=2233928386592) (binit:=2441177602145) (lanes:=[(751479,9),(900027,9),(974301,9),(987135,9),(1048335,9),(1048560,9),(722807,7)]) (by decide +kernel) (bc (vb 0xda1041451861dd2072482892d830a34b38c3de40d44e4b04cf59459362c46f431611 vi2 rfl) (bc (vb 0xa04c09e0cb10114319a1c22071090d830434639d3c540e47048d4cf59462c3ef5b1410611612617 vi2 rfl) (bc (vb 0x5a0c210a15e18c1cb2071181c930435d3863c543044e48d4cf5943d362c3ef471590611592617 vi2 rfl) (bc (vb 0x31935a39d3de40d44e48f4d042c46f4b04f1 vib rfl) (bc (vb 0x50480860c701909e0da05d24c28a3013443823c340f44d48e4d046c4af4304f1451492 vib rfl) (bc (vb 0x1905a09e0dd18828c3013423843c340d44f48e4d042c4af4704f1492 vib rfl) (bc (vb 0x704c0880c61190de01a08221325829409730134b39d3c542446023035f2443cd3ce25027146f42c vgU303 rfl) vc))))))) (by decide +kernel)
lemma vgU316 : V 32767 705 [4111,8432,273,546,1092,2184] 7 := va (Q:=705) (M:=32767) (A:=[4111,8432,273,546,1092,2184]) (K:=7) (target:=705) (ngoal:=32062) (m60:=17592186044415) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU318 : V 65535 1441 [4103,8248,16832,585,1170,2340] 7 := va (Q:=1441) (M:=65535) (A:=[4103,8248,16832,585,1170,2340]) (K:=7) (target:=1441) (ngoal:=64094) (m60:=vjc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU320 : V vgN9 9921 vgA3 9 := va (Q:=9921) (M:=vgN9) (A:=vgA3) (K:=9) (target:=9921) (ngoal:=1038654) (m60:=0xfffffffffffffffffffff) (guard:=2080) (binit:=2145) (lanes:=[(782591,8),(1013623,8)]) (by decide +kernel) (bc (vb 0x2142552962d730934a38b3cc40d44e4a840f4614223e37e54664317d1 vgU316 rfl) (bc (vb 0xd61041451861e12072482892d730a34b38c3e340d44e48f4d05144554a27e54264a84717d17d2 vgU318 rfl) vc)) (by decide +kernel)
lemma vgU322 : V 385877463 369099778 [23,vfv,vfh,67109124,268436496] 6 := va (Q:=369099778) (M:=385877463) (A:=[23,vfv,vfh,67109124,268436496]) (K:=6) (target:=369099778) (ngoal:=16777685) (m60:=vcx) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vhf : vaa := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (445632,3,[17472,34944,131264,265216])) (.branch 62 (.leaf (415056,3,[4368,17472,131152,263424])) (.leaf (450000,4,[4368,17472,34944,131280,265472])))) (.branch 124 (.leaf (445632,3,[17472,166080,265216])) (.branch 155 (.leaf (415056,3,[17472,135504,263424])) (.leaf (450000,4,[17472,34944,135632,265472]))))) (.branch 279 (.branch 217 (.leaf (454368,4,[8736,17472,34944,131296,265728])) (.branch 248 (.leaf (450000,4,[4368,17472,166096,265472])) (.leaf (423792,4,[8736,17472,135536,263936])))) (.branch 310 (.leaf (423792,4,[4368,8736,17472,131184,263936])) (.branch 341 (.leaf (358151,6,[4353,8706,65543,82951,263936])) (.leaf (358151,6,[4353,8706,82951,263936])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (349445,3,[4353,17412,65541,263424])) (.branch 434 (.leaf (454368,4,[8736,17472,166112,265728])) (.leaf (349445,3,[4353,82949,263424])))) (.branch 496 (.leaf (366857,3,[4353,34824,65545,264448])) (.branch 527 (.leaf (480597,4,[4369,17476,65541,131152,263424])) (.leaf (458736,5,[8736,17472,34944,135664,265984]))))) (.branch 651 (.branch 589 (.leaf (460117,4,[273,1092,65541,131152,263424])) (.branch 620 (.leaf (460117,4,[273,66629,131152,263424])) (.leaf (480597,4,[4369,83013,131152,263424])))) (.branch 682 (.leaf (323072,3,[26112,43520,265728])) (.branch 713 (.leaf (375563,6,[4353,8706,100363,264960])) (.leaf (375563,6,[4353,8706,65547,100363,264960])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK324 : vz vgN9 12129 vhf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU324 : V vgN9 12129 vgA3 9 := vd (Q:=12129) (M:=vgN9) (A:=vgA3) (K:=9) (target:=12129) (ngoal:=1036446) (m60:=0xffffffffffffffffffffffff) (guard:=32) (binit:=34) (lanes:=[(899851,7)]) (vj (van vhf) vgTreeOK324) (by decide +kernel) (bc (vb 0x20050840141551961d721a25d29c2db30834b3a23c94014684994074313204a93e32ca361911 vgU322 rfl) vc) (by decide +kernel)
def vgKey326 : Nat → List W → Nat := va0 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x666026ec02c00300300003030300000606025dc01c003803b809770070006006600dc01dc03807770003300301eccccc03c19998001800180b660660160c0cc000cc0cc00198018003003300dc1dc0000c000c03b0333007006660175415400e802a8003033300abb0b0014ee0e002aa8280003333000a66060014ee0e000a80280055d85800260060000c0cc001b83b8001d805d80066066000c00cc00dc01dc0033030000aa0aa000c00c0002802a80055050000a00a0 0x600044004000003000000003000000060004400400000380002200200000006000800880000111000000030004444400008888000000180022022000040440000000c000000180000003000404400000000c001011100000222000440440008008800000030002202000044040000880800000030000220200002202000080080000880800020020000000c0000808800008008800000060000000c0004004400000300000000a000000c0000000280000050000000a0 0x6000088008002002000020202000004040008800800100110003300300000060000c00cc0000444000030000028888c004111180008000801440460020808c000000c0000180000000030000808800008000800a02230010044600154154002802a800000300008808000088080002a8280000030000066060000440400028028000110100006006000000c0000101100001001100000060000000c0000800880003000000000a00004004000000280000500000020020 0x444002200200000000000000000000000000110010001801980144007000200220050011c008022700011001004000c000800180000000000200060004000c00000c000001100100020022001011000000000001000300020006000200014004000280000300002110b0004220e00080028000030000020006000088080008002800044040002000600004044000202200005005500006000000400440018019800110100000a0000000000000080088001101000000000 0x40002c000000000000000000000000040001c00200238080700000000000008001c001000700000000000844c44010098880000000008260220100c04400088088000000000000000004001c000000000021031100400622004001400080028000101110080b0000100e00002028000001111000806000004000e0000000000100058000000000000000000800380008000580022022000000000040001c0000000000220220000000000000000000000000000000 0x202c000000000000000000000000000201c00000000000000000000000000000000000200711000000000100c00002018000000000000000000000000000000000000000000000000000841c4000000000000000000000000010140000000000000000000000000000000000000000000000000000000000100e00000000000040580000000000000000000100380001000580000000000000000008001c00000000000000000000000000000000000000000000000 0x800000018000000180000003000000060000001800000030000000600000008000000180000003800000040000000e0000001c0000001800000060000000c000000140000002000000040000000c0000000c0000003000000060000000c000000140000002800000060000000c000000140000002800000050000000c000000100000003000000040000000800000018000000380000005000000080000001c0000002000000050000000600000010000000200000003
def vgTree326 : vaa := (.branch 744 (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (655520,3,[160,131104])) (.branch 62 (.leaf (696480,4,[160,40960,139296])) (.leaf (655530,4,[10,160,131106])))) (.branch 124 (.leaf (393312,3,[96,131104])) (.branch 155 (.leaf (696490,5,[10,160,40960,139298])) (.leaf (417888,4,[96,24576,139296]))))) (.branch 279 (.branch 217 (.leaf (3604599,7,[65553,131106,393318,1048583,2097264])) (.branch 248 (.leaf (393318,4,[6,96,131106])) (.leaf (417894,5,[6,96,24576,139298])))) (.branch 310 (.leaf (3866811,7,[65553,131106,655530,1048587,2097328])) (.branch 341 (.leaf (7212768,6,[131616,263232,526464,2097376,4197888])) (.leaf (394848,4,[96,1536,131616])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (2490464,4,[131104,393312,2097248])) (.branch 434 (.leaf (11251888,6,[69648,139296,557184,2097328,8433664])) (.leaf (2752672,4,[131104,655520,2097312])))) (.branch 496 (.leaf (10973296,6,[69648,139296,278592,2097264,8417280])) (.branch 527 (.leaf (10903648,5,[139296,417888,2097248,8413184])) (.leaf (419424,5,[96,1536,24576,139808]))))) (.branch 651 (.branch 589 (.leaf (11182240,5,[139296,696480,2097312,8429568])) (.branch 620 (.leaf (10973296,6,[139296,278592,2166896,8417280])) (.leaf (11251888,6,[139296,557184,2166960,8433664])))) (.branch 682 (.leaf (394854,5,[6,96,1536,131618])) (.branch 713 (.leaf (3801258,5,[131106,655530,1048586,2097312])) (.leaf (12230826,6,[139298,696490,1048586,2097312,8429568]))))))) (.branch 1116 (.branch 930 (.branch 837 (.branch 775 (.leaf (7341670,6,[546,1049670,2097248,4195874])) (.branch 806 (.leaf (7734886,6,[131618,1311814,2097248,4326946])) (.leaf (196611,3,[3,131074])))) (.branch 868 (.leaf (7212768,6,[131616,263232,526464,2097376,4328992])) (.branch 899 (.leaf (196659,4,[3,48,131106])) (.leaf (208899,4,[3,12288,139266]))))) (.branch 1023 (.branch 961 (.leaf (208947,5,[3,48,12288,139298])) (.branch 992 (.leaf (11559014,6,[8226,1065030,2097248,8413218])) (.leaf (11952230,6,[139298,1327174,2097248,8544290])))) (.branch 1054 (.leaf (196611,3,[3,65537])) (.branch 1085 (.leaf (15754854,7,[8738,1066054,2097248,4204066,8413184])) (.leaf (16148070,7,[139810,1328198,2097248,4335138,8413184])))))) (.branch 1302 (.branch 1209 (.branch 1147 (.leaf (208899,4,[3,12288,69633])) (.branch 1178 (.leaf (7343854,7,[546,2184,1049678,2097376,4197922])) (.leaf (3604599,6,[131106,196659,1310791,2097264])))) (.branch 1240 (.leaf (196659,4,[3,48,65553])) (.branch 1271 (.leaf (9924615,6,[139266,208899,1327111,8417280])) (.leaf (458871,6,[112,131106,196659,262215]))))) (.branch 1395 (.branch 1333 (.leaf (9924615,6,[69633,139266,278532,1048583,8417280])) (.branch 1364 (.leaf (771,3,[3,514])) (.leaf (197379,3,[3,131586])))) (.branch 1426 (.leaf (393312,3,[96,262208])) (.branch 1457 (.leaf (10203147,6,[69633,139266,557064,1048587,8433664])) (.leaf (819,4,[3,48,546]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK326 : vz vdk 194241 vgTree326 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU326 : V vdk 194241 [1048591,2097392,4198144,8450048,69905,139810,279620,559240] 11 := vd (Q:=194241) (M:=vdk) (A:=[1048591,2097392,4198144,8450048,69905,139810,279620,559240]) (K:=11) (target:=194241) (ngoal:=33360190) (m60:=0x3fffffffffffffffffffffffffffffffffffff) (guard:=vgN8) (binit:=8788130) (lanes:=[(28799095,9),(29077691,9),(25104383,10),(31457039,10)]) (vj vgKey326 vgTreeOK326) (by decide +kernel) (bc (vb 0x1a0540880c50de15818c08b20325521b19731c35638a3dd4194534470633a036446816241f00d20e00f431011812161046226929201909 via rfl) (bc (vb 0x1a05408408811e15819d08c20325529b21731c3563823ca4194534693873e036422816241f00d28e00f0104310118121618862a692328120b909 via rfl) (bc (vb 0x31a35b39c3dd40d44e48f4d05115525935e96145205615a26235255665a8631 vgU320 rfl) (bc (vb 0x11715a19b1dc2052462872c830934a38b3cc40d44e48f4d05115665125d36145205e16227235255e86297157167315dd618 vgU324 rfl) vc)))) (by decide +kernel)
lemma vj0 : V 12848241 265248 [3136,vd5,262209,vgNf] 5 := va (Q:=265248) (M:=12848241) (A:=[3136,vd5,262209,vgNf]) (K:=5) (target:=265248) (ngoal:=12582993) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vhg : vaa := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (147492,3,[16388,147456])) (.branch 62 (.leaf (8650785,3,[262145,vc5])) (.leaf (24582,3,[16388,24576])))) (.branch 124 (.leaf (8652864,3,[262208,vc5])) (.branch 155 (.leaf (149760,3,[16640,147456])) (.leaf (786435,3,[262145,786432]))))) (.branch 279 (.branch 217 (.leaf (9439488,3,[vbz,9437184])) (.branch 248 (.leaf (9437220,3,[vc6,9437184])) (.leaf (9586944,4,[147456,vcz,9437184])))) (.branch 310 (.leaf (1572870,3,[vc6,1572864])) (.branch 341 (.leaf (1835015,4,[262145,vc6,1835008])) (.leaf (9584676,4,[147456,1064964,9437184])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (9699365,4,[262145,vc6,9699328])) (.branch 434 (.leaf (149796,3,[16644,147456])) (.leaf (8652897,3,[262209,vc5])))) (.branch 496 (.leaf (9175075,3,[262145,9175040])) (.branch 527 (.leaf (155686,3,[16388,155648])) (.leaf (9439524,3,[1048836,9437184]))))) (.branch 651 (.branch 589 (.leaf (9586980,4,[147456,vgNa,9437184])) (.branch 620 (.leaf (9961510,3,[vc6,9961472])) (.leaf (28679,3,[16388,28673])))) (.branch 682 (.leaf (8788032,3,[397376,vc5])) (.branch 713 (.leaf (10223655,4,[262145,vc6,10223616])) (.leaf (8788032,4,[135168,266304,vc5])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK336 : vz 10385895 1329186 vhg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU336 : V 10385895 1329186 [39,159744,10223616,266305,vgNa,vgN8] 9 := vd (Q:=1329186) (M:=10385895) (A:=[39,159744,10223616,266305,vgNa,vgN8]) (K:=9) (target:=1329186) (ngoal:=9056709) (m60:=vfi) (guard:=vgN8) (binit:=9320610) (lanes:=[(1863687,7),(9853248,7),(158118,6),(9177315,6)]) (vj (van vhg) vgTreeOK336) (by decide +kernel) (bc (vb 95735569053692581146 vhj rfl) (bc (vb 0x1204f10d1972142d32dd51a5d9 vhj rfl) (bc (vb 0x904b08710814c357393458 vj0 rfl) (bc (vb 1975483228275927 vj0 rfl) vc)))) (by decide +kernel)
lemma vgU339 : V 255 139 [67,12,21,42] 6 := va (Q:=139) (M:=255) (A:=[67,12,21,42]) (K:=6) (target:=139) (ngoal:=116) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU341 : V 255 137 [67,12,21,42] 5 := va (Q:=137) (M:=255) (A:=[67,12,21,42]) (K:=5) (target:=137) (ngoal:=118) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vj1 : V 2047 1077 [519,56,73,146,292] 8 := va (Q:=1077) (M:=2047) (A:=[519,56,73,146,292]) (K:=8) (target:=1077) (ngoal:=970) (m60:=1073741823) (guard:=2080) (binit:=2209) (lanes:=[(1901,7),(1755,6)]) (by decide +kernel) (bc (vb 0x4c0820c310a1441851e22062882317e52a4289 vgU339 rfl) (bc (vb 0xa20c310414c1851c62242472882b17e5 vgU341 rfl) vc)) (by decide +kernel)
lemma vj2 : V 14646720 1395712 [3520,225280,266304,vcz,vbq,8521728] 8 := va (Q:=1395712) (M:=14646720) (A:=[3520,225280,266304,vcz,vbq,8521728]) (K:=8) (target:=1395712) (ngoal:=13251008) (m60:=vik) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vj3 : V 62292233914 2100770 [58,3712,15204352,2148008066,vd7,vd8] 8 := va (Q:=2100770) (M:=62292233914) (A:=[58,3712,15204352,2148008066,vd7,vd8]) (K:=8) (target:=2100770) (ngoal:=62290133144) (m60:=vfi) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU362 : V 32767 1628 [4111,12032,273,546,1092,2184] 7 := va (Q:=1628) (M:=32767) (A:=[4111,12032,273,546,1092,2184]) (K:=7) (target:=1628) (ngoal:=31139) (m60:=vik) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU364 : V vgN9 26058 vgA4 10 := va (Q:=26058) (M:=vgN9) (A:=vgA4) (K:=10) (target:=26058) (ngoal:=1022517) (m60:=0xffffffffffffffffffffffff) (guard:=vcs) (binit:=37069658209) (lanes:=[(724991,9),(917263,9),(1013623,9),(1031099,9),(1039837,9),(983024,8)]) (by decide +kernel) (bc (vb 0x704c0890cb10d15200f1d10932580d505711935a01c3de14e0a90d60c60712431010e610a9020e5104 vj2 rfl) (bc (vb 0x704b0890cc10116510a1c60931170550d83513d23483e608e0561310c36697500da vj2 rfl) (bc (vb 0x140880da11714518b09c21624418a2d931834638c3de4204634a402221334730338d425031466229 vj3 rfl) (bc (vb 0xc04809810a19429630b34739c3c340f44d48e49045a5994974ac46f430771911952a13a26 vib rfl) (bc (vb 0x140530880c211814714c08621624128a08431735a38b3c54204640a33a221c3193c320f750425231769466749 vj3 rfl) (bc (vb 0x1605809e0d41011421831c42052462872c830934a38b3cc42544d48e3cf45c49a6264a9471612499 vgU362 rfl) vc)))))) (by decide +kernel)
lemma vgU375 : V 46182173419 2361890 [43,2752,11272192,1074004033,2148008066,vd8] 8 := va (Q:=2361890) (M:=46182173419) (A:=[43,2752,11272192,1074004033,2148008066,vd8]) (K:=8) (target:=2361890) (ngoal:=46179811529) (m60:=vfi) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU378 : V 32767 888 [4111,12032,273,546,1092,2184] 7 := va (Q:=888) (M:=32767) (A:=[4111,12032,273,546,1092,2184]) (K:=7) (target:=888) (ngoal:=31879) (m60:=vik) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU380 : V 8255424 3524096 [1984,8126464,266304,vcz,2130432,vbq] 7 := va (Q:=3524096) (M:=8255424) (A:=[1984,8126464,266304,vcz,2130432,vbq]) (K:=7) (target:=3524096) (ngoal:=4731328) (m60:=vig) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU382 : V 65535 2032 [4103,8248,19968,585,1170,2340] 7 := va (Q:=2032) (M:=65535) (A:=[4103,8248,19968,585,1170,2340]) (K:=7) (target:=2032) (ngoal:=63503) (m60:=vd6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgKey384 : Nat → List W → Nat := va0 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0xceee00001ddc0000484800000aaa00001332000026640033bb800030ccc0000aaaa00033030000666600005550000caaa00000242400004848000099000061bba001955400000505000009900000199800015540000660600000c0c 0x2220000001c000000480000000a00000012000000240001110000008880000000a0000003000000060000005000008880000000240000004800000900000022200004440000000500000090000000180000014000000060000000c 0x4440000045c00000808000000a00000012000000240000222000000ccc000000a000032020000006000001150000400a00000202000000808000088000000888000155400000404000001100000018000004440000440400000808 0xaaa000008880000000000000888000002220000222000100380001000c0000222200000000000444400004440000422a00000000000000000000000000001332000801400000000000000000000111000014000000600000000000 0x400e000011100000000000000000000000000000000000108b8000200c00000a000000000000006000000050000008a000000000000000000000000000002001a001140000000000000000000000000000000000000000000000000 0x8e0000001c000000000000000000000000000000000000238000000000000000000000000000000000000000000000000000000000000000000000000000401a0000000000000000000000000000000000000000000000000000000 0xc0000001400000018000000400000008000000100000002800000050000000a0000000c000000280000004000000080000000c0000001800000030000000e000000140000001800000030000000800000010000000200000003
def vgTree384 : vaa := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (3084,3,[12,2056])) (.branch 62 (.leaf (52236,4,[12,34824,49152])) (.leaf (21840,4,[80,4368,20480])))) (.branch 124 (.leaf (3276,4,[12,192,2184])) (.branch 155 (.leaf (2448,3,[144,272])) (.leaf (2570,3,[10,2056]))))) (.branch 279 (.branch 217 (.leaf (415056,5,[4368,21840,131152,282624])) (.branch 248 (.leaf (200157,7,[273,1092,2457,65549,131280])) (.leaf (2448,3,[144,2176])))) (.branch 310 (.leaf (2313,3,[9,257])) (.branch 341 (.leaf (2313,3,[9,2056])) (.leaf (415056,4,[17472,131152,135504,282624])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (21840,4,[80,4432,17472,20480])) (.branch 434 (.leaf (52428,5,[12,192,34952,49152])) (.leaf (52236,3,[12,51208])))) (.branch 496 (.leaf (21845,5,[5,80,4369,20480])) (.branch 527 (.leaf (199884,5,[2184,3276,65548,131264])) (.leaf (423792,5,[8736,17472,131184,135536,290816]))))) (.branch 651 (.branch 589 (.leaf (2457,4,[9,144,2184])) (.branch 620 (.leaf (2457,4,[9,144,273])) (.leaf (2730,4,[10,160,2184])))) (.branch 682 (.leaf (37008,3,[144,4112])) (.branch 713 (.leaf (30576,5,[112,4464,8736,17472,28672])) (.leaf (423792,6,[4368,8736,21840,131184,290816])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK384 : vz vgN9 14312 vgTree384 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU384 : V vgN9 14312 vgA4 10 := vd (Q:=14312) (M:=vgN9) (A:=vgA4) (K:=10) (target:=14312) (ngoal:=1034263) (m60:=0x7ffffffffffffffffffffffff) (guard:=545392672) (binit:=579479713) (lanes:=[(1039837,9),(723899,8),(917263,8),(983024,8),(1013623,8)]) (vj vgKey384 vgTreeOK384) (by decide +kernel) (bc (vb 0x140520880c211815118c08621625028a18431334f3472810a036431f2a250d20e58910b5280a51315a6097085 vgU375 rfl) (bc (vb 0x704d0b10d310914f00a1d510b0111102d704c3561521181430e84c51c40654c24e64c84c6 vj9 rfl) (bc (vb 0x1151561971d82052462872c830934a38b3cc40d46648e4cf4254a84f1 vgU378 rfl) (bc (vb 0x30440050460170561951d321125028f2cd2cb34a2c93472e545444e0715c22d896894c vgU380 rfl) (bc (vb 0xd61041451861d72072482892d230a34b38c3d840d38e48f4d05254a64154d14e84b14d3 vgU382 rfl) vc))))) (by decide +kernel)
lemma vic : V 65535 470 [4103,8248,16832,585,1170,2340] 6 := va (Q:=470) (M:=65535) (A:=[4103,8248,16832,585,1170,2340]) (K:=6) (target:=470) (ngoal:=65065) (m60:=vfi) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vid : V 65535 468 vgA0 6 := va (Q:=468) (M:=65535) (A:=vgA0) (K:=6) (target:=468) (ngoal:=65067) (m60:=vjc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU423 : V 65535 478 vgA0 6 := va (Q:=478) (M:=65535) (A:=vgA0) (K:=6) (target:=478) (ngoal:=65057) (m60:=vd6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vj4 : V 65535 94 vgA0 6 := va (Q:=94) (M:=65535) (A:=vgA0) (K:=6) (target:=94) (ngoal:=65441) (m60:=vjc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vi3 : V 27924104832 2098688 [1664,6815744,vdi,vej] 3 := va (Q:=2098688) (M:=27924104832) (A:=[1664,6815744,vdi,vej]) (K:=3) (target:=2098688) (ngoal:=27922006144) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vhh : vaa := (.branch 372 (.branch 186 (.branch 93 (.branch 31 (.leaf (379712,3,[16704,35328,66112,264448])) (.branch 62 (.leaf (348485,3,[4101,16704,65601,262404])) (.leaf (217283,3,[4099,16576,65601,131202])))) (.branch 124 (.leaf (247488,3,[16576,34304,66112,132224])) (.branch 155 (.leaf (479687,4,[4103,16832,65601,131202,262404])) (.leaf (217283,3,[16576,69699,131202]))))) (.branch 279 (.branch 217 (.leaf (348485,3,[16704,69701,262404])) (.branch 248 (.leaf (511936,4,[16832,36352,66112,132224,264448])) (.leaf (383813,4,[4101,16704,35328,66113,264452])))) (.branch 310 (.leaf (56133,4,[577,2308,4101,16704,35328])) (.branch 341 (.leaf (352616,3,[8232,16704,65608,262432])) (.leaf (251587,4,[4099,16576,34304,66113,132226])))))) (.branch 558 (.branch 465 (.branch 403 (.leaf (54979,4,[577,1154,4099,16576,34304])) (.branch 434 (.leaf (479687,4,[16832,69703,131202,262404])) (.leaf (383813,4,[16704,35328,70213,264452])))) (.branch 496 (.leaf (56133,4,[2308,4677,16704,35328])) (.branch 527 (.leaf (251587,4,[16576,34304,70211,132226])) (.leaf (54979,4,[1154,4675,16576,34304]))))) (.branch 651 (.branch 589 (.leaf (356717,4,[4101,8232,16704,65609,262436])) (.branch 620 (.leaf (29037,4,[73,292,4101,8232,16704])) (.leaf (387944,4,[8232,16704,35328,66120,264480])))) (.branch 682 (.leaf (418224,3,[8240,16768,131216,262432])) (.branch 713 (.leaf (379712,3,[16704,66112,297728])) (.leaf (247488,3,[16576,66112,165504])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK431 : vz vgN9 990 vhh = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU431 : V vgN9 990 vgA5 8 := vd (Q:=990) (M:=vgN9) (A:=vgA5) (K:=8) (target:=990) (ngoal:=1047585) (m60:=0xffffffffffffffffffffffff) (guard:=32) (binit:=33) (lanes:=[(1031743,7)]) (vj (van vhh) vgTreeOK431) (by decide +kernel) (bc (vb 0x19b1dc21d2472882c930a34b3a93cc40d44e48f4d04214624e34264684ea42d46e4af4f1 vj4 rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU437 : V vgN9 3948 [4111,8432,20224,33041,66082,132164,264328] 8 := va (Q:=3948) (M:=vgN9) (A:=[4111,8432,20224,33041,66082,132164,264328]) (K:=8) (target:=3948) (ngoal:=1044627) (m60:=0xffffffffffffffffffffffff) (guard:=vgN8) (binit:=8788065) (lanes:=[(784247,7),(916411,7),(982493,7),(1015534,7)]) (by decide +kernel) (bc (vb 0x40410870551061031091dd2422882db30a34c38b3ce40d44f4af4d041755a41c5604e241446356d42e46c471551552 vic rfl) (bc (vb 0xa60c31041451961c620724829c2c930a34b38c3cd40e46e48f4d051749a51b49d5284144a942c52d4af431511 vid rfl) (bc (vb 0x605d0890c31040151c125b2882c230c34a38b3ce42d44f48d4d045755a45c5604e24544a356c46e4af571 vic rfl) (bc (vb 0x1c0410820c31141441851c621a2472882c930a34b38c3ec40d44e48f41051755b51d4a65684554694ad56e46f431491552553 vgU423 rfl) vc)))) (by decide +kernel)
def ve5 : Nat → List W → Nat := va0 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x1c001dc001c2eec031803300070bbb00ee0eee025c2664035303000b50b0b00faee0e02f6ec2c0777770000dbb0b016e177600f4cc0c06306600076077001860198019c1998052850500a70aaa00c600cc01f5dc1c006bb8380d60dd001c01ddc002f83b8075f07700e0e0ee007a66060034cc0c0730770000dbb0b000e1ddc038383b80738777000eeee00001c1dc038383b8075f0770057055500ac0aa003583740007666000bdbb0b00ae0aaa0035981800307f8006d6606000e1776001c0ccc01b8199806e666000d8cc0002baaa800072aa800b70bbb00f8ee0002f2ec0003b83bb80060dd00159540001dc1ddc03b03b800e60ee000d4c0c001b1980002a8282809509090159540002d42c2c02802aa80bdbb0b01a1a1ba0003437406b86ee80770777012a12120036ec2c05edd85803e333000ac0aa002b2a8000363300007c770000f8ee000358374001b0198000b606600d6c0cc01dc1ddc02a8282807e777001c001dc034003740718077006c660000fceee0018c019801b01980095090901ec1fe000f0cc0001e198000d60dd0001d9980018c01980565500003c3300014a141402942828070777000e0e0e001ac1ba0001c3bb800385dd80070ddd00ac0aa0001c2aa8003819980370333000e13320254242400383bb80e0e0e001c001dc00c0ccc001b019800070aaa000e06660282aa8001f199800aeaaa0018c198001541414053055000fcff00016c17600039ddc003e3b80000eeee001d9dc00001c2eec0618066006c6600014a1414003b7740006dd85800d770700ae0aaa015c15540072aa800c300cc001d998000f8ccc002b02a800360330015d554001c1c1dc000383b80e300ee00e000ee018c019804a84848070707000d6c0cc002d8198063066000bcbb0001860198038003b806180660065060601a001ba00f0cc0005285050070707000e000ee02b2a800035303000630066 0x1c000000888001003000000111000400e000040024001003000040b0000080e0000102c00003077000002202000816000004000c00100600002007000040180000801800020500000200a00002000c00101c000001101000200d0000001c00000808800080070000000e00080600000088080010070000022020000044400000038001007000002220000001c000000380000800700010005000400a000103400000222000040b00000400a000008808000011000010006000004440000088800201800002006000080c0000102800000222000040b0000080e0000102c0000203800000055000081400000801c00010038000200e00010c000001018000020280000100090008140000102c00000028280040b000000001a000000340008006800200700008120000008808002058000020030000400a00022800000203000008700000080e0000103400001001800004044000400c000101c00000800280040700000001c000000034001007000086000000400e000080180001001800010009000401e000100c000041800000200d00000888000040018002050000040300000814000004002800007000000e000000401a000001110000008880000111000400a00000222000000888002003000000222000400240000088800000e00000001c00000cc00010018000002220000022200002a80003019800060aa00004018000101400002050000040f00000816000000444000203800000222000081c00000008880008006000406000008140000004440000110100002202000a0a0a0004001400008880001000c0000888000100c0000202800004030000040140000001c00000038000200e00000000e00080180000800480000070000400c000010110002060000040b0000020018000003800008006000406000000001a00100c00002050000000070000000e000102800001003000020060 0x40005c0000222001000110000022200080e0000080240004300000100101000a0e0e0032ec000047000000088080024036200140c0c00206000020022000800088001018000108105000300aa000400c00031dc00000220200040d0000400444000303300010070002020220030620200100c000120710000088080000199800000380010011100004440000040440080808801010110005050500080a000018374000144600018b101000a0a0a0004001800002a80004060000001110000804c4009009880202220004044000080888000108a8001201b1006066000040440000900b880000cc00040440000101c000120390002002200040404000218000008008080040900001140000044042c00002a80008b0000001a00000010110002068000040700002002020002202000285858004030000080a00008088000043000001011000010e000004807400080088000120260010c00000141c1c0080080800870000040005c0100011001080170020220000080e000084009800201800010010100081e000020c000008088000040d000004018000080180010110000083000004004040010280000070000020202000081a000000222000004440000044400080a00000408a80000111000403000002001200102400000022200202020000001c00000cc00002018000000888000204460002a8000061980000caa000008180000440414010011000101100002403600000888000808800000444000404400000022200200022002022000042041400011100000440400004404000c0aa0001014000002220000200c0000111000020c00000900a800120130000814000001c00000010138021002e000000e0008000880020480002020200010c0000004809802002200010110000040180008000b8020002200210206000001a00060c4000108105000070000040004e00808800010101000210026 0x800088000408ac0200022000008880042044e0018264002020200021020b0030e2020044442c01011100001110b004004440020c00002002200024072001000110008c0998040040400040a00004000440044441c00088838010011000401c5c000400380101011004040440040440400148c0c02207200001220b000401c0008080880128717000288e00000405c008080b80202022000605500080088001401540002060000202202000c0aa0001018000000660002022020004036200100c000100111002426200090c800020a22800020280002002220090e80000808800010011100040d000109140000941c9c018019800240e200080808000808800020020200100101010110000084082c02002220011110b00808088000203600200222002102270100101000102c0000c588080083000002002200202200002022000020220000606600010011000100110000200600042404c004805c4020020200121170004001c4020003600110071004044000020222000880188008008800800808004004400040440001011000050055000081800008400980404400001831000042041400800808010111000404040002403a0000408b800081158001000d002402a0000802800010018001001110004113000400404000811380404040004000440040444000800880001000a0004006000808880008088800202220008008800100101004104500020220000400440000111000101100000088800091c8000004002c0400044004864000048140400022200000800580010007002002220048054400100280040004400040180004844c0020022000200220004044400080809c00020220040004400400044008400980088084804070400042404c0008018004104600020220000800088010001100410064004004040080008800808800040040400202020008000880222a000020202000400044 0x1800198000806c4031003000050b0b00600666004004440252020008008080040440400808808022272000040b0000420456004044040400440004407400184018000941898042040000200222008000880080880800203800080088000801c88000803800247022008080e8004a46060020c404030033000040b0000081c8801038110022072200040e000001819801038110041407400100111008c08800300330000000000021220b00200222001198180020780004864040008160000140c8c01281918044464000c8cc000222a200000000000250b2b00c0cc0002122c000128393800000000111500000c00ccc020022000440e4000d0c0000101100002a0280001501010119100002002020000000000202202010101b000034000041046c003103370128120000142c2c010110100101110002c022002a280000262200004044000080880002082340019001800022062004440c4008008880288002802022200080008800000000020002200686000004044400100011000b00880091000900a00aa00070440001c180000c00cc0001191000100011004454000020220001001010020020200202220008080e000800880000803800010058000208d800800880001028000020180002002220008120002002020001003800c0e0c000800088008088800100110000200a00008060002022200010111000808880010411800000000000000000048f40001001100000801c00243a00000200e001011000000806c4041006400000000010010100008034000205800004070000800888010011100020280008200c8000818000080888000000000000000001115100010101100003800008000880080008801000110040040400000000008080880021800000000000088b800010001100200022000000000000000001000110000000000000000004040400000000000000000024302000000000 0x102c00000000000060bb0008008880200222000000000094090000808808020220200606660000cbb000100111000808808000000000500550000000000100111000000000080088800000000010110100063b8000c00cc0018019980023811006060660080e088000000000000000004004400008b101000a1c5c030303300600666000000000001c0880303033004470440040044400000000000000000000000008088080080088800219010000000000646606000a1656000000000000000004864400000000000000000000000000800888000000000222e000020022200000000000000000100111002203a000c00cc000000000000000000000000000000000000000000000000000000000808808000000000000000004904ec80400444000000000022c4040404404001e1110000000000000000000000000078700000c0cc0000000000000000000086000008080880100111000000000040444001000110000000000400044000000000090e880000000000000000000000000180198000000000000000000000000000000000000000000000000000000000000000000000000404470000000000100110000103800002058000040d00000000000000000000000000000000000000000000000000020380000000000100011000000000000000000040a00000000000000000000000000000000000000000000000000000000008088000000000000101c00000000000040e000000000000102c00000000000000000000000000010340000458808008710100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x6000000140000002000000040000000c000000140000002000000040000000a000000140000002000000050000000a00000014000000180000004000000080000001000000018000000600000006000000140000002800000050000000800000014000000280000005000000060000000c00000020000000500000008000000140000002000000040000000800000010000000280000004000000080000001000000018000000500000008000000100000002000000040000000a0000000c000000180000004000000060000001000000018000000500000008000000100000002800000030000000600000014000000200000004000000080000000c0000002000000040000000800000010000000180000006000000060000000c0000002800000050000000800000014000000280000005000000080000001000000020000000500000008000000100000002000000040000000800000018000000200000006000000080000000c0000002000000040000000c0000000c0000002000000040000000c00000010000000200000004000000060000000c000000180000003000000060000000c00000020000000300000008000000140000002800000040000000600000010000000180000003000000060000000c000000200000003000000080000000c000000180000004000000060000000c000000200000004000000060000000c000000180000005000000080000001000000020000000400000008000000180000001800000030000000600000010000000300000006000000080000001000000018000000300000006000000100000001800000030000000800000010000000200000004000000060000000c00000018000000300000008000000100000001800000040000000600000010000000180000003000000060000000c000000180000003000000060000000c000000180000003
def vec : vaa := (.branch 2790 (.branch 1395 (.branch 682 (.branch 341 (.branch 155 (.branch 62 (.branch 31 (.leaf (6488166,3,[131168,2162726,vb9])) (.leaf (6971488,3,[131168,2105376,4210752,4743232]))) (.branch 93 (.leaf (11315712,3,[264704,vc7,8955904])) (.branch 124 (.leaf (7340151,3,[112,2097191,vb9])) (.leaf (7368816,3,[112,28672,2105376,4210752]))))) (.branch 248 (.branch 186 (.leaf (10816010,3,[264704,2163210,8390664])) (.branch 217 (.leaf (3945216,3,[262912,1585408,vc7])) (.leaf (13631709,3,[13,208,vb9,8388744])))) (.branch 279 (.leaf (6620678,3,[263680,2163206,4195332])) (.branch 310 (.leaf (12779724,3,[65548,vb9,8519880])) (.leaf (14680302,4,[224,2097198,vb9,8388744])))))) (.branch 496 (.branch 403 (.branch 372 (.leaf (12779724,3,[65548,131264,vb9,8388744])) (.leaf (12368640,4,[264960,1052928,vc7,8960000]))) (.branch 434 (.leaf (12979392,3,[265216,4195392,8521920])) (.branch 465 (.leaf (745574,4,[16452,73766,131168,548864])) (.leaf (7037030,4,[131168,548864,2170918,4210756]))))) (.branch 589 (.branch 527 (.leaf (7368816,3,[112,2105376,4223040])) (.branch 558 (.leaf (9767177,3,[65545,264448,1114377,8390664])) (.leaf (6488166,3,[131168,2097186,2162726,vb9])))) (.branch 620 (.leaf (7340151,3,[7,112,2097186,vb9])) (.branch 651 (.leaf (14876910,4,[131296,2162734,vb9,8388744])) (.leaf (28791,4,[112,8231,16452,28672]))))))) (.branch 1023 (.branch 837 (.branch 744 (.branch 713 (.leaf (7368823,4,[112,28672,2105383,4210756])) (.leaf (11446944,4,[131232,264704,2105888,8956032]))) (.branch 775 (.leaf (3539760,3,[262912,1179952,2097696])) (.branch 806 (.leaf (5637456,3,[263424,1179984,4195392])) (.leaf (4076336,4,[262912,536576,1184048,2105888]))))) (.branch 930 (.branch 868 (.leaf (969920,3,[17472,34944,131264,265216])) (.branch 899 (.leaf (12779724,3,[65548,131264,vb9,8519880])) (.leaf (939344,3,[4368,17472,131152,263424])))) (.branch 961 (.leaf (5702997,4,[65541,263424,1179985,4195396])) (.branch 992 (.leaf (5702997,4,[328965,394576,1048849,4195396])) (.leaf (882439,6,[8706,17412,65543,263936,553217])))))) (.branch 1209 (.branch 1116 (.branch 1054 (.leaf (899851,6,[8706,34824,65547,264960,569601])) (.branch 1085 (.leaf (974288,4,[4368,17472,34944,131280,265472])) (.leaf (10816010,3,[264704,2163210,2361858,8390664])))) (.branch 1147 (.leaf (7104000,3,[263680,vc7,4744192])) (.branch 1178 (.leaf (12779724,3,[65548,vb9,8388744,8519880])) (.leaf (461755,6,[546,2184,65547,131505,264960]))))) (.branch 1302 (.branch 1240 (.leaf (15527424,4,[265728,vc7,4776960,8423424])) (.branch 1271 (.leaf (978656,4,[8736,17472,34944,131296,265728])) (.leaf (8156928,4,[263936,1052928,vc7,4748288])))) (.branch 1333 (.leaf (948080,4,[4368,8736,17472,131184,263936])) (.branch 1364 (.leaf (11930544,4,[264960,1180080,2097696,8390784])) (.leaf (16580352,5,[265984,1052928,vc7,4781056,8423424])))))))) (.branch 2077 (.branch 1736 (.branch 1550 (.branch 1457 (.branch 1426 (.leaf (10881696,3,[264704,2097696,8521888])) (.leaf (5571845,3,[263424,1114373,4195332]))) (.branch 1488 (.leaf (12979392,3,[131264,265216,4195392,8521920])) (.branch 1519 (.leaf (11446944,4,[395936,829952,2105888,8423552])) (.leaf (4076336,4,[394032,799488,1052944,2105888]))))) (.branch 1643 (.branch 1581 (.leaf (10529440,3,[2720,43520,2105888,8423552])) (.branch 1612 (.leaf (459571,3,[273,66083,131120,262912])) (.leaf (461482,4,[546,2184,65546,131232,264704])))) (.branch 1674 (.leaf (3539760,3,[131120,262912,1048848,2097696])) (.branch 1705 (.leaf (3158832,3,[816,13056,1052944,2105888])) (.leaf (14680302,4,[14,224,2097186,vb9,8388744])))))) (.branch 1891 (.branch 1798 (.branch 1767 (.leaf (14737632,3,[224,2105376,4210752,12640448])) (.leaf (460663,4,[273,1092,66087,131184,263936]))) (.branch 1829 (.leaf (9767177,3,[65545,264448,1048833,8390664])) (.branch 1860 (.leaf (461209,3,[273,65545,133272,264448])) (.leaf (3605299,3,[131120,262912,1048849,2097698]))))) (.branch 1984 (.branch 1922 (.leaf (459571,3,[273,546,131120,262912])) (.branch 1953 (.leaf (461482,4,[2184,66090,131232,264704])) (.leaf (5637456,3,[131152,263424,1179984,4195392])))) (.branch 2015 (.leaf (462301,4,[273,1092,65549,133336,265472])) (.branch 2046 (.leaf (461755,5,[273,2184,66091,131248,264960])) (.leaf (462574,5,[1092,2184,66094,131296,265728]))))))) (.branch 2418 (.branch 2232 (.branch 2139 (.branch 2108 (.leaf (14028240,4,[131280,265472,1180112,4195392,8390784])) (.leaf (14737632,3,[57344,2105376,4210752,8421600]))) (.branch 2170 (.leaf (14741216,4,[3584,57344,2105888,4211776,8423648])) (.branch 2201 (.leaf (10816010,3,[65546,264704,2097666,8390664])) (.leaf (10816010,3,[264704,2097666,2163210,8390664]))))) (.branch 2325 (.branch 2263 (.leaf (3945216,3,[262912,536576,1585408,vc7])) (.branch 2294 (.leaf (11315712,3,[264704,vc7,8423424,8955904])) (.leaf (6488166,3,[65542,131168,2162726,vb9])))) (.branch 2356 (.leaf (969920,3,[17472,131264,265216,575616])) (.branch 2387 (.leaf (14028240,4,[131280,265472,5244240,12586176])) (.leaf (3945216,4,[536576,1052928,vc7,3682304])))))) (.branch 2604 (.branch 2511 (.branch 2449 (.leaf (3945216,4,[262912,536576,1052928,1839360])) (.branch 2480 (.leaf (16125936,6,[131312,265984,2097696,5244240,12586176])) (.leaf (9767177,4,[65545,1048833,8390664,9502729])))) (.branch 2542 (.leaf (3539760,4,[131120,262912,1048848,1442064])) (.branch 2573 (.leaf (6488166,3,[131168,2162726,2228322,vb9])) (.leaf (8288112,6,[131184,263936,1052944,2105888,4748352]))))) (.branch 2697 (.branch 2635 (.leaf (7104000,4,[548864,vc7,4211712,6840320])) (.branch 2666 (.leaf (14876910,4,[131296,2162734,2228450,vb9,8388744])) (.leaf (13631709,3,[13,vb9,8388824])))) (.branch 2728 (.leaf (14680302,4,[224,2097198,2097378,vb9,8388744])) (.branch 2759 (.leaf (8288112,6,[263936,552960,1184112,2105888,4211776])) (.leaf (5571845,4,[65541,1048833,4195332,5308421]))))))))) (.branch 4185 (.branch 3472 (.branch 3131 (.branch 2945 (.branch 2852 (.branch 2821 (.leaf (7800695,6,[263936,329479,1180017,2097698,4195396])) (.leaf (7037030,4,[131168,548864,2170918,2236514,4210756]))) (.branch 2883 (.leaf (745574,4,[16452,73766,131168,139362,548864])) (.branch 2914 (.leaf (3539760,4,[131120,1048848,2097696,3276848])) (.leaf (14028240,4,[265472,1180112,4195392,8521936]))))) (.branch 3038 (.branch 2976 (.leaf (8156928,4,[263936,552960,3158784,4211712,6317568])) (.branch 3007 (.leaf (8156928,5,[552960,1052928,vc7,4211712,7892992])) (.leaf (7104000,4,[263680,548864,4211712,4998144])))) (.branch 3069 (.leaf (11315712,4,[565248,vc7,8423424,11051008])) (.branch 3100 (.leaf (5637456,4,[131152,263424,1048848,1442064])) (.leaf (4076336,5,[131120,262912,536576,1052944,1970448])))))) (.branch 3286 (.branch 3193 (.branch 3162 (.leaf (12434187,5,[264960,330507,1618177,2105858,8423432])) (.leaf (899851,5,[8706,34824,264960,330507,569601]))) (.branch 3224 (.leaf (9767177,4,[264448,1048833,8390664,9701632])) (.branch 3255 (.leaf (7800695,5,[131184,263936,2163239,3212087,4195396])) (.leaf (14093789,5,[65549,265472,4195396,8521944,9570777]))))) (.branch 3379 (.branch 3317 (.leaf (53469,3,[13,16452,32984,53248])) (.branch 3348 (.leaf (13684957,3,[13,53248,4210756,8421592])) (.leaf (12434187,6,[264960,569344,1118475,2105858,8423432])))) (.branch 3410 (.leaf (5244245,3,[1285,1360,4195396])) (.branch 3441 (.leaf (11864843,4,[264960,1114379,2163211,8390664])) (.leaf (11315712,4,[264704,565248,8423424,9209856]))))))) (.branch 3813 (.branch 3627 (.branch 3534 (.branch 3503 (.leaf (9767177,4,[65545,264448,1048833,1376513])) (.leaf (5571845,4,[263424,1048833,4195332,5506304]))) (.branch 3565 (.leaf (7104000,3,[263680,548864,vc7,4211712])) (.branch 3596 (.leaf (6971488,4,[548864,2105376,4210752,6840320])) (.leaf (15077088,4,[131296,2097696,2362912,4460096,12586176]))))) (.branch 3720 (.branch 3658 (.leaf (7735152,4,[131184,2361120,3146544,4195392,4458304])) (.branch 3689 (.leaf (7800695,5,[131184,263936,2426663,3146547,4195396])) (.leaf (11315712,3,[264704,vc7,8686080,8955904])))) (.branch 3751 (.leaf (396752,3,[1360,3264,265472])) (.branch 3782 (.leaf (7800695,5,[263936,1180017,2097698,2426663,4195396])) (.leaf (12368640,4,[264960,1052928,vc7,8686336,8960000])))))) (.branch 3999 (.branch 3906 (.branch 3844 (.leaf (8156928,4,[263936,3158784,4748288,6317568])) (.branch 3875 (.leaf (11996091,5,[264960,1180081,2097698,2427691,8390792])) (.leaf (939344,3,[17472,135504,263424])))) (.branch 3937 (.leaf (11446944,4,[264704,2105888,8554656,8956032])) (.branch 3968 (.leaf (7104000,3,[263680,vc7,4744192,6579712])) (.leaf (7235168,4,[131168,2105888,2369056,4474432,4744256]))))) (.branch 4092 (.branch 4030 (.leaf (3605299,3,[262912,1179953,2097698,2425635])) (.branch 4061 (.leaf (459571,3,[546,131377,262912,328483])) (.leaf (461755,5,[546,2184,131505,264960,330539])))) (.branch 4123 (.leaf (7169542,4,[65542,263680,2105858,4744196,6579718])) (.branch 4154 (.leaf (397296,4,[544,1360,3264,265984])) (.leaf (878086,4,[8706,65542,263680,288262,549892])))))))) (.branch 4867 (.branch 4526 (.branch 4340 (.branch 4247 (.branch 4216 (.leaf (5702997,4,[131152,328965,394576,1048849,4195396])) (.leaf (12434187,5,[264960,1618177,2105858,2171403,8423432]))) (.branch 4278 (.leaf (969920,3,[17472,166080,265216])) (.branch 4309 (.leaf (14028240,4,[265472,396752,5244240,12586176])) (.leaf (5637456,4,[131152,263424,4195392,4588608]))))) (.branch 4433 (.branch 4371 (.leaf (5702997,4,[65541,328965,394576,1048849,4195396])) (.branch 4402 (.leaf (15458542,5,[65550,2105378,4210756,8552680,8970376])) (.leaf (14737646,4,[224,2105378,2105390,4251716,12632268])))) (.branch 4464 (.leaf (57582,4,[224,8226,8238,49356,57412])) (.branch 4495 (.leaf (978656,4,[8736,17472,166112,265728])) (.leaf (15142638,4,[131296,2097698,2428462,4460100,12586188])))))) (.branch 4681 (.branch 4588 (.branch 4557 (.leaf (14737646,5,[14,224,2105378,4251716,12632268])) (.leaf (462574,4,[546,3276,131296,265796,331310]))) (.branch 4619 (.leaf (899851,5,[8706,34824,74251,264960,569601])) (.branch 4650 (.leaf (15077088,4,[131296,2362912,4460096,6293088,8390784])) (.leaf (865027,3,[8706,262912,336643,536833]))))) (.branch 4774 (.branch 4712 (.leaf (4010755,3,[262912,1585409,2105858,2433795])) (.branch 4743 (.leaf (14737646,5,[14,2105378,4210756,8421608,8446088])) (.leaf (15458542,5,[65550,131296,2105378,4776004,12632268])))) (.branch 4805 (.leaf (778478,5,[8226,49356,65550,131296,581700])) (.branch 4836 (.leaf (14683886,4,[224,2097698,2100782,4197956,12586188])) (.leaf (14028240,5,[131280,265472,1048848,8390784,12586176]))))))) (.branch 5208 (.branch 5022 (.branch 4929 (.branch 4898 (.leaf (882439,5,[8706,17412,69895,263936,816896])) (.leaf (8222471,5,[263936,816896,1118471,2105858,4211716]))) (.branch 4960 (.leaf (6488166,3,[65542,131168,2097186,vb9])) (.branch 4991 (.leaf (10947242,6,[131232,196778,264704,2097698,8390792])) (.leaf (10816010,3,[264704,2163210,8390664,8652800]))))) (.branch 5115 (.branch 5053 (.leaf (6751846,4,[131168,263680,2294374,2426406,4195396])) (.branch 5084 (.leaf (12779724,4,[131264,vb9,8388744,12714176])) (.leaf (7735152,4,[131184,2097696,2361120,4458304,5244240])))) (.branch 5146 (.leaf (12979392,3,[131264,265216,4195392,8390784])) (.branch 5177 (.leaf (4010755,5,[65539,328451,536576,1052929,2105858])) (.leaf (11996091,5,[264960,1180081,2097698,2163243,8390792])))))) (.branch 5394 (.branch 5301 (.branch 5239 (.leaf (899851,5,[8706,34824,69899,264960,834304])) (.branch 5270 (.leaf (15658720,4,[397024,581632,2105888,4476480,12635328])) (.leaf (12434187,5,[264960,834304,1118475,2105858,8423432])))) (.branch 5332 (.leaf (8222471,5,[263936,329479,1601793,2105858,4211716])) (.branch 5363 (.leaf (11864843,4,[264960,1048833,2163211,8390664,9701632])) (.leaf (6971488,4,[131168,548864,4210752,4866112]))))) (.branch 5487 (.branch 5425 (.leaf (9898393,5,[65545,131216,395664,1048849,8390792])) (.branch 5456 (.leaf (7800695,6,[131184,263936,2163239,3146547,4195396])) (.leaf (461755,4,[273,546,2184,330507,396208])))) (.branch 5518 (.leaf (6488166,4,[131168,2097186,vb9,6422624])) (.branch 5549 (.leaf (461755,5,[546,2184,66091,131505,264960])) (.leaf (14680302,3,[224,2097198,vb9,12583116]))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK439 : vz vdk 12140 vec = true := by decide +kernel
abbrev vgP439 : List (Nat × Nat) := [(24999687,7),(25065328,7),(28773307,7),(29211403,7),(30871005,7),(32235758,7),(22349061,4),(22414672,4),(23748704,4),(32501486,9),(32968703,9)]
abbrev viy := vff vdk 12140 10 [65551,131312,265984,585728,1052945,2105890,4211780,8423560] vgP439
abbrev vgq := vf3 vdk 0xffffffffffffffffffffffffffffffffffff viw 10 viy
abbrev vgs := vde (veo vec ve5) vdk 12140 0xffffffffffffffffffffffffffffffffffff viw 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck439_0 : ((vgq.drop 0).take 11).all vgs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck439_1 : ((vgq.drop 11).take 13).all vgs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck439_2 : (vgq.drop 24).all vgs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved439 : viy.all (vde (veo vec ve5) vdk 12140 0xffffffffffffffffffffffffffffffffffff viw 10) = true := vir (veo vec ve5) vdk 12140 33542291 0xffffffffffffffffffffffffffffffffffff viw 7 viy (by decide +kernel) (vco (xs:=vgq) (p:=vgs) (d:=0) vgCheck439_0 (vco (xs:=vgq) (p:=vgs) (d:=11) vgCheck439_1 vgCheck439_2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU439 : V vdk 12140 [65551,131312,265984,585728,1052945,2105890,4211780,8423560] 10 := vd (Q:=12140) (M:=vdk) (A:=[65551,131312,265984,585728,1052945,2105890,4211780,8423560]) (K:=10) (target:=12140) (ngoal:=33542291) (m60:=0xffffffffffffffffffffffffffffffffffff) (guard:=viw) (binit:=38651750627238885603) (lanes:=[(24999687,7),(25065328,7),(28773307,7),(29211403,7),(30871005,7),(32235758,7),(22349061,4),(22414672,4),(23748704,4),(32501486,9),(32968703,9)]) (vj ve5 vgTreeOK439) (by decide +kernel) (bc (vb 0xe61201611961e22072482892dc3043453863e340a46a48c4cb50d4ce58f5ee61065d6a84946694ac5ad42f6315116926536956575db vid rfl) (bc (vb 0x2d05d09b0e11061091831ea2482822d53043473813ec42e44c48b4ca44e54f58d5ef6106604626d44a36665a84694b16515925936d66176da vic rfl) (bc (vb 0xa60c31041451961c620724829c2c93203613a23e340a44b48c4ea50d48e5ae5cf61065d6a845466952c4ad5ef631692653695697 vid rfl) (bc (vb 0xa60c31201611961e320724829c2c93043453a23c640a46a48c4cb50d48e5ae5cf61065d6a86694ac62d5ef43151169265369565761a61b vid rfl) (bc (vb 0x605d0890c31040151c125b2882c232c3613ae3ef40c44a48b4ea48e56d58f5cd6106604626d44236664a84694316514926d65d76da5dc618 vic rfl) (bc (vb 0x220410820c31141441851c621a25b29c2dd3203473883c940a44b4a934c52c54d58e5cf6106264284555aa56d82e5ef8b1611612596617621623 vj4 rfl) (bc (vb 0x170490960da12615519c1e904b25b04a2dd3313613ae3ec41446848842a1630ad0225ef6200c20c318460d00f150111 vi3 rfl) (bc (vb 0x2904909c0da1171551961e804b25b04a2dd3313613ae3ec42645448846a1631ad1225ef6200c20c360d10f150492013005 vi3 rfl) (bc (vb 0x280490950e112a14a18b1ed05a15b19c2dd3313563973ee4264484a90ac3623a35ef62014318460d18e18f190012007 vi3 rfl) (bc (vb 0x1c0410820c31311441851c621a2472882c932034a38b3cc40d44e48f4d052c5515925d36146216a25d57235666286a972a56d62e6af7165d771b61d618 vgU431 rfl) (bc (vb 0x3203613a23e340d44e48f4ea5105515925d36145665a85e952c56d5ae5ef631 vgU437 rfl) vc))))))))))) vgSolved439
lemma vf4 : V 8191 2206 [519,1080,2496,73,4242,292] 8 := va (Q:=2206) (M:=8191) (A:=[519,1080,2496,73,4242,292]) (K:=8) (target:=2206) (ngoal:=5985) (m60:=4398046511103) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vi4 : V 4095 1524 [7,56,960,1097,146,2340] 8 := va (Q:=1524) (M:=4095) (A:=[7,56,960,1097,146,2340]) (K:=8) (target:=1524) (ngoal:=2571) (m60:=vcx) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vie : V 1023 403 [67,140,304,21,42] 7 := va (Q:=403) (M:=1023) (A:=[67,140,304,21,42]) (K:=7) (target:=403) (ngoal:=620) (m60:=vdk) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vi5 : V 1023 411 [67,140,304,533,42] 7 := va (Q:=411) (M:=1023) (A:=[67,140,304,533,42]) (K:=7) (target:=411) (ngoal:=612) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU452 : V 511 201 [3,12,48,85,170] 6 := va (Q:=201) (M:=511) (A:=[3,12,48,85,170]) (K:=6) (target:=201) (ngoal:=310) (m60:=vgN9) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU454 : V 1023 465 [7,56,73,146,292] 6 := va (Q:=465) (M:=1023) (A:=[7,56,73,146,292]) (K:=6) (target:=465) (ngoal:=558) (m60:=vdk) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vj5 : V 8191 3601 [7,56,448,585,1170,2340] 8 := va (Q:=3601) (M:=8191) (A:=[7,56,448,585,1170,2340]) (K:=8) (target:=3601) (ngoal:=4590) (m60:=1099511627775) (guard:=2080) (binit:=2145) (lanes:=[(5851,7),(7743,7)]) (by decide +kernel) (bc (vb 0xa00c31041571851c62232472882ef3094d62a226c2ae331 vgU452 rfl) (bc (vb 0x1a01e22232472882c930a32c2ae2ef331 vgU454 rfl) vc)) (by decide +kernel)
lemma vi6 : V 127 56 [19,12,37,10] 6 := va (Q:=56) (M:=127) (A:=[19,12,37,10]) (K:=6) (target:=56) (ngoal:=71) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU465 : V 16383 3317 [519,56,1472,73,2194,4388] 8 := va (Q:=3317) (M:=16383) (A:=[519,56,1472,73,2194,4388]) (K:=8) (target:=3317) (ngoal:=13066) (m60:=281474976710655) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vi7 : V 1023 865 [3,76,176,277,554] 7 := va (Q:=865) (M:=1023) (A:=[3,76,176,277,554]) (K:=7) (target:=865) (ngoal:=158) (m60:=vdk) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vj6 : V 127 71 [19,12,37,10] 6 := va (Q:=71) (M:=127) (A:=[19,12,37,10]) (K:=6) (target:=71) (ngoal:=56) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vj7 : V 1023 565 [7,56,73,146,292] 7 := va (Q:=565) (M:=1023) (A:=[7,56,73,146,292]) (K:=7) (target:=565) (ngoal:=458) (m60:=vdk) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vfm : V 1023 756 [71,56,137,18,292] 7 := va (Q:=756) (M:=1023) (A:=[71,56,137,18,292]) (K:=7) (target:=756) (ngoal:=267) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vi8 : V 255 156 [19,44,69,138] 6 := va (Q:=156) (M:=255) (A:=[19,44,69,138]) (K:=6) (target:=156) (ngoal:=99) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vj8 : V 1023 849 [71,56,137,18,292] 7 := va (Q:=849) (M:=1023) (A:=[71,56,137,18,292]) (K:=7) (target:=849) (ngoal:=174) (m60:=vdk) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU499 : V 65535 65122 vgA0 7 := va (Q:=65122) (M:=65535) (A:=vgA0) (K:=7) (target:=65122) (ngoal:=413) (m60:=vfi) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vi9 : V 65535 65058 vgA0 7 := va (Q:=65058) (M:=65535) (A:=vgA0) (K:=7) (target:=65058) (ngoal:=477) (m60:=vd6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU505 : V vgN9 1044578 vgA5 9 := va (Q:=1044578) (M:=vgN9) (A:=vgA5) (K:=9) (target:=1044578) (ngoal:=3997) (m60:=0x7ffffffffffffffffffffffff) (guard:=vgN8) (binit:=8788065) (lanes:=[(1012223,8),(1031743,8),(1040327,8),(1044472,8)]) (by decide +kernel) (bc (vb 0x25f2a02e330a34b38c3ea40d44e48f4d04254664a842b46c4af4f1 vgU499 rfl) (bc (vb 0x1931d42172472882c930a34b3a83cc40d44e40f4504637a57e646a7ab7ec42f4717917d2 vi9 rfl) (bc (vb 0x30d71141531861c52042492882c730a36838b3cc40f44e3cd4104237a57e642a7ab7ec46f4317917d27df vi9 rfl) (bc (vb 0x170530940c31011421861c42052492872c832834a38b3cc40f44d40e4237a57e642a7ab7ec46f4317917d27df vi9 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma sol2015 : root 2015 := va1 (Ms:=50163878830) (Ks:=10) (by decide +kernel) (vo rfl vgU6)
set_option maxRecDepth 10000 in
lemma sol2031 : root 2031 := va1 (Ms:=937164855) (Ks:=10) (by decide +kernel) (vb 0x460841991de25b29d2da4d8516 vje rfl)
set_option maxRecDepth 10000 in
lemma sol2039 : root 2039 := va1 (Ms:=12516335) (Ks:=11) (by decide +kernel) (vo rfl vgU24)
set_option maxRecDepth 10000 in
lemma sol2043 : root 2043 := va1 (Ms:=14114165) (Ks:=10) (by decide +kernel) (vb 0x1405308e10814219810d21228c28611708739138b205395 vkp rfl)
set_option maxRecDepth 10000 in
lemma sol2045 : root 2045 := va1 (Ms:=771943342) (Ks:=10) (by decide +kernel) (vo rfl vgU38)
set_option maxRecDepth 10000 in
lemma sol2046 : root 2046 := va1 (Ms:=12516335) (Ks:=11) (by decide +kernel) (vo rfl vgU45)
abbrev vgExt2047 : List Nat := [63,4032,258048,vd9,vew,vea,vfw,vg1,vil,558482096648,1116964193296]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2047 : root 2047 := vao 2047 6 vgExt2047 (fun w : Nat => if w = vex then vfw else if w = vey then vg1 else if w = vez then vil else if w = ve0 then 558482096648 else if w = ve1 then 1116964193296 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(3161867684782,234883618,9),(2817498714153,68719509536,7),(2405190863040,137439217664,7),(3161095932846,274877909538,8),(3070901616684,554050781216,7),(3023656979244,824633723424,7),(1169066033201,1168499802144,8),(2543251095552,2199091675136,7),(3070901796864,2203318272000,7),(3436812700800,2336764201984,7),(2473911013413,2473902489632,8),(2886922666026,2748946841634,7)]) (by decide +kernel) (bc (vb 0x1a0410820c311e14419b1c520624729c2c832c36d3ae3f194d98e9cfa50 vgU49 rfl) (bc (vb 0xd910d1533dd4571655ea768 vah rfl) (bc (vb 0x81141661992d32dd5aa5d7765 vah rfl) (bc (vb 138985804826858 vgU5 rfl) (bc (vb 0x40991221531685a45ea721767 vah rfl) (bc (vb 871451671823850 vhu rfl) (bc (vb 0x570980d31021431991dd21e26b2af90aa0b vel rfl) (bc (vb 0x19e2272ea31939b46548f5c9 vb0 rfl) (bc (vb 0x1a42282ea3223953cf4494a15e7 vb0 rfl) (bc (vb 0x5d0e91661c426a29c2ca642748 vca rfl) (bc (vb 0x520820cd10f1431931d521826d2b198aa4b vkr rfl) (bc (vb 0x5c14a1e61682ea748 vca rfl) vc)))))))))))))
set_option maxRecDepth 10000 in
lemma sol3039 : root 3039 := va1 (Ms:=57982283190) (Ks:=10) (by decide +kernel) (vb 0x2005309811715518e1cd2122912cf1611230a4 vkb rfl)
set_option maxRecDepth 10000 in
lemma sol3055 : root 3055 := va1 (Ms:=58888031670) (Ks:=10) (by decide +kernel) (vb 85783941363172 vkt rfl)
set_option maxRecDepth 10000 in
lemma sol3063 : root 3063 := va1 (Ms:=6125015) (Ks:=10) (by decide +kernel) (vb 0x1405309811715518e1cd2122912cf vku rfl)
set_option maxRecDepth 10000 in
lemma sol3067 : root 3067 := va1 (Ms:=56922430837) (Ks:=11) (by decide +kernel) (vb 0x5f0820e31031441851e12062572872c830935538a3d840b44c48d4e4 vgU100 rfl)
set_option maxRecDepth 10000 in
lemma sol3069 : root 3069 := va1 (Ms:=937168320) (Ks:=10) (by decide +kernel) (vb 0x905b0d911e1551941d701825d2962d32c218529a1c4 vh8 rfl)
set_option maxRecDepth 10000 in
lemma sol3070 : root 3070 := va1 (Ms:=13581555) (Ks:=10) (by decide +kernel) (vo rfl vku)
abbrev vgExt3071 : List Nat := [63,4032,258048,vd9,vew,vea,vfw,vg1,vil,558482096648,vfx]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3071 : root 3071 := vao 3071 6 vgExt3071 (fun w : Nat => if w = vex then vfw else if w = vey then vg1 else if w = vez then vil else if w = ve0 then 558482096648 else if w = vcs then vfx else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(3505548954867,301992994,9),(2565169218880,73014445056,7),(2405186667712,137439216640,7),(2611340117398,274877907970,7),(412322629014,412317910018,8),(3367267405824,1099511955456,7),(2565174722560,2203319533568,7),(2542978465792,2268079587328,7),(3573426425140,2473902214176,8),(3436812697650,3298836873250,7)]) (by decide +kernel) (bc (vb 0x1905a0c50de15c24b24c15d7a57e68698ea vh9 rfl) (bc (vb 0x711f1652192935a35ea721767 vah rfl) (bc (vb 0x811416619929329d5ea765 vah rfl) (bc (vb 0x905d0850971671d92935ea766 vah rfl) (bc (vb 0x1d0440850530860af1991c120226b2832174c75085de94a98b vel rfl) (bc (vb 0x1212a16931941341d5c5765 vah rfl) (bc (vb 0x1a32172ea31f3a146548f5e7 vb0 rfl) (bc (vb 0x530d91651d725d2ea51a69c767 vca rfl) (bc (vb 0x550c50c914f1d724b2d03581672ea469 vgg rfl) (bc (vb 0x5a0e610814225d2ea15c169744 vca rfl) vc)))))))))))
set_option maxRecDepth 10000 in
lemma sol3551 : root 3551 := va1 (Ms:=49392315310) (Ks:=10) (by decide +kernel) (vb 0x200530980d712215518e1cd2122512902cf1610a4 vkb rfl)
set_option maxRecDepth 10000 in
lemma sol3567 : root 3567 := va1 (Ms:=732695275) (Ks:=10) (by decide +kernel) (vb 0x1804c0810de10419420725a28a49555b5996dd vkt rfl)
set_option maxRecDepth 10000 in
lemma sol3575 : root 3575 := va1 (Ms:=15470331) (Ks:=10) (by decide +kernel) (vo rfl vh8)
set_option maxRecDepth 10000 in
lemma sol3579 : root 3579 := va1 (Ms:=50164067246) (Ks:=11) (by decide +kernel) (vb 0x210410820c311b1441a01c520624729d2c831a34938a3cb41e44c4a34e444e6cf3dc410853 vgU141 rfl)
set_option maxRecDepth 10000 in
lemma sol3581 : root 3581 := va1 (Ms:=800852928) (Ks:=10) (by decide +kernel) (vb 0x1981d42172562952d361e69d vjm rfl)
set_option maxRecDepth 10000 in
lemma sol3582 : root 3582 := va1 (Ms:=49392315310) (Ks:=10) (by decide +kernel) (vb 0xc524b3d14e05215a25e4 vkp rfl)
abbrev vgExt3583 : List Nat := [63,4032,258048,vd9,vew,vea,vfw,vg1,vil,vg2,vfx]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3583 : root 3583 := vao 3583 6 vgExt3583 (fun w : Nat => if w = vex then vfw else if w = vey then vg1 else if w = vez then vil else if w = ve1 then vg2 else if w = vcs then vfx else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(3505414736619,vei,9),(2556579283776,73014444544,7),(2626372502400,141733921280,7),(2611340116878,274877907458,7),(427349246862,416611828226,8),(3620657613568,1103806646784,8),(3436678482602,2199191030306,8),(2626372558862,2340757225474,8),(3436678479914,3298702655522,7)]) (by decide +kernel) (bc (vb 0x1905a0de15c24c7a57e68698ea vh9 rfl) (bc (vb 0x711f1652192535a25ea721767 vah rfl) (bc (vb 0x81201662192535a25ea721767 vah rfl) (bc (vb 0x905d0850d71671d92535ea766 vah rfl) (bc (vb 0x1d04408504609e06b1991c12022432af4974981a01e126224994a98b vel rfl) (bc (vb 0xa712a16924b3d15215a25e4 vjd rfl) (bc (vb 0xc524b36642a4696dd vhi rfl) (bc (vb 0x8e0c81660e02222612ea08439038a467 vgg rfl) (bc (vb 0x5a0c81420e62692ea15c14a744 vca rfl) vc))))))))))
set_option maxRecDepth 10000 in
lemma sol3807 : root 3807 := va1 (Ms:=65514246013) (Ks:=11) (by decide +kernel) (vo rfl vgU167)
set_option maxRecDepth 10000 in
lemma sol3823 : root 3823 := va1 (Ms:=50163878830) (Ks:=10) (by decide +kernel) (vb 0xc524b4e05215a25e46dd vgU172 rfl)
set_option maxRecDepth 10000 in
lemma sol3831 : root 3831 := va1 (Ms:=937168320) (Ks:=10) (by decide +kernel) (vb 0x1905d0c911e15a1811c525b2862c24d75164d8 vh8 rfl)
set_option maxRecDepth 10000 in
lemma sol3835 : root 3835 := va1 (Ms:=67662512064) (Ks:=12) (by decide +kernel) (vo rfl vgU185)
set_option maxRecDepth 10000 in
lemma sol3837 : root 3837 := va1 (Ms:=16256958) (Ks:=10) (by decide +kernel) (vb 0x30530140d81171561891c724c055 vje rfl)
set_option maxRecDepth 10000 in
lemma sol3838 : root 3838 := va1 (Ms:=vek) (Ks:=11) (by decide +kernel) (vo rfl vgU192)
abbrev vgExt3839 : List Nat := [63,4032,258048,vd9,vew,vea,vfw,vg1,vim,vg2,vfx]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3839 : root 3839 := vao 3839 6 vgExt3839 (fun w : Nat => if w = vex then vfw else if w = vey then vg1 else if w = ve0 then vim else if w = ve1 then vg2 else if w = vcs then vfx else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(4187609091840,4298231296,10),(2405181714439,68719493122,7),(3435973994880,137438971904,7),(2626372501518,279172874242,7),(2886223790102,549756862466,7),(687200535958,687195816962,8),(3505357848576,1099613601792,8),(3436611526656,1237051260928,7),(3435973839270,2199023257634,7),(3848290700596,2199023258656,7),(3436611371046,3298635546658,7),(3848290913536,3298534968320,7)]) (by decide +kernel) (bc (vb 0x150560970d81231641ae1ef2012422832c43213623853c64074484b04f19919d2a13a54 vjo rfl) (bc (vb 0x505d09700d1653593935ea766 vah rfl) (bc (vb 0xe1081662172dd3934595ea769 vah rfl) (bc (vb 0x2205d0970c51674a15ea620766 vah rfl) (bc (vb 0x305d0171684954d95ea766 vah rfl) (bc (vb 0x140440860530951991c726b28805729d2af94a9cb vel rfl) (bc (vb 0x530980d41551d921e25a2db7e58298668ea vgU5 rfl) (bc (vb 0x120ce14f19e25a2db4a95665ea vhu rfl) (bc (vb 0x4f0891551831cd2d34662ea5e9 vb0 rfl) (bc (vb 0x8710d15328f2d54682ea5e9 vb0 rfl) (bc (vb 0x5a0880e614225b2ea15c169744 vca rfl) (bc (vb 0x6a0d21691c924f29a2c241c768 vca rfl) vc)))))))))))))
set_option maxRecDepth 10000 in
lemma sol3935 : root 3935 := va1 (Ms:=32220120990) (Ks:=10) (by decide +kernel) (vo rfl vgU220)
set_option maxRecDepth 10000 in
lemma sol3951 : root 3951 := va1 (Ms:=374957462) (Ks:=10) (by decide +kernel) (vb 0x530871191d420825b29a2d535738b41d21854f35e6d1 vjm rfl)
set_option maxRecDepth 10000 in
lemma sol3959 : root 3959 := va1 (Ms:=vek) (Ks:=11) (by decide +kernel) (vo rfl vjp)
set_option maxRecDepth 10000 in
lemma sol3963 : root 3963 := va1 (Ms:=33294250015) (Ks:=11) (by decide +kernel) (vo rfl vgU239)
set_option maxRecDepth 10000 in
lemma sol3965 : root 3965 := va1 (Ms:=vek) (Ks:=11) (by decide +kernel) (vo rfl vjq)
set_option maxRecDepth 10000 in
lemma sol3966 : root 3966 := va1 (Ms:=937164855) (Ks:=10) (by decide +kernel) (vb 0x140560980c311715319e1d925a29d2db142004506 vh8 rfl)
abbrev vgExt3967 : List Nat := [63,4032,258048,vd9,vew,vea,vfw,141802094852,vim,vg2,vfx]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3967 : root 3967 := vao 3967 6 vgExt3967 (fun w : Nat => if w = vex then vfw else if w = vez then 141802094852 else if w = ve0 then vim else if w = ve1 then vg2 else if w = vcs then vfx else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(3642853690091,vei,9),(2542620639947,68719477250,7),(2886218024342,137438954498,7),(2626372501518,279172874242,7),(687200535958,687195816962,8),(3367850737664,1099545444352,7),(2412699713536,2203319533568,7),(2405300961280,2267844706304,7),(2542623523520,2199025615360,7),(2542808072192,2267912863744,7),(3573412793002,2473901165090,7),(3849129561216,3298836876288,7)]) (by decide +kernel) (bc (vb 0x704c0c814a0190de15a05c7a57e78698ea vh9 rfl) (bc (vb 0x530d91071651d725d5ea767 vah rfl) (bc (vb 0x30531191661d720529d5ea768 vah rfl) (bc (vb 0x40530991221675a05ea721766 vah rfl) (bc (vb 0x180430d31011571991c620526b2842af4c95085074dd51e4d594b9ca vel rfl) (bc (vb 0x2512a16949d4d75c5653741 vah rfl) (bc (vb 0x1a02142ea31f3a146548f5e6 vb0 rfl) (bc (vb 0x530d91651d42552ea25a69c766 vca rfl) (bc (vb 0x18d1c72142532ea38a4655165e7 vb0 rfl) (bc (vb 0x530d91651d42562ea25a767 vca rfl) (bc (vb 85414194810537277289 vca rfl) (bc (vb 0x6a0e816924b25a2c26dd744 vca rfl) vc)))))))))))))
set_option maxRecDepth 10000 in
lemma sol3999 : root 3999 := va1 (Ms:=68719218624) (Ks:=12) (by decide +kernel) (vb 0x1f0600a10e21231641811c22032442852c631935a39b3dc41d45e4874c850954a58b5cc vgU283 rfl)
set_option maxRecDepth 10000 in
lemma sol4015 : root 4015 := va1 (Ms:=937164855) (Ks:=10) (by decide +kernel) (vb 0x140560980c311715319e1d925a29d2db142004506 vje rfl)
set_option maxRecDepth 10000 in
lemma sol4023 : root 4023 := va1 (Ms:=392000960) (Ks:=10) (by decide +kernel) (vo rfl vgU291)
set_option maxRecDepth 10000 in
lemma sol4027 : root 4027 := va1 (Ms:=vek) (Ks:=11) (by decide +kernel) (vb 0x1405309811715518e1cd2122912cf vjq rfl)
set_option maxRecDepth 10000 in
lemma sol4029 : root 4029 := va1 (Ms:=15470331) (Ks:=10) (by decide +kernel) (vb 0x140530d811715618824c vje rfl)
set_option maxRecDepth 10000 in
lemma sol4030 : root 4030 := va1 (Ms:=vek) (Ks:=11) (by decide +kernel) (vb 0x1405309811715518e1cd2122912cf vjp rfl)
abbrev vgExt4031 : List Nat := [63,4032,258048,vd9,vew,vea,70901047426,141802094852,vim,vg2,vfx]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4031 : root 4031 := vao 4031 6 vgExt4031 (fun w : Nat => if w = vey then 70901047426 else if w = vez then 141802094852 else if w = ve0 then vim else if w = ve1 then vg2 else if w = vcs then vfx else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(3917879184627,302255138,10),(2817503528128,68719739904,7),(3848303542321,549756076064,7),(618480272595,618475553794,8),(3367850737664,1099545444352,7),(3848290901056,2199023324160,7),(3367841562659,2199056810018,7),(3298544060643,3298535147554,8)]) (by decide +kernel) (bc (vb 0x970d81031441851c62302712872c831935a39d3de42c46f4894ca9119d2a13a54 vgU305 rfl) (bc (vb 0x1410816519729d1995ea768 vah rfl) (bc (vb 26615532271288354665 vah rfl) (bc (vb 0x60440980530171891c71de26b2880434c14c261d62f29990a9cb vel rfl) (bc (vb 0x2a1251694d95945c165d745 vah rfl) (bc (vb 0x1891a92952cf3072ea41344d5e8 vb0 rfl) (bc (vb 0x905514f1992ea31e46949a5e5 vb0 rfl) (bc (vb 0x90470940cd10f14804604401826d2b12c5055453443441052a0aa4b vkr rfl) vc)))))))))
abbrev vgExt4063 : List Nat := [ve2,vfy,vg3,vin,1100568592384,vex,vey,vez,ve0,ve1,vcs]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4063 : root 4063 := vao 4063 6 vgExt4063 (fun w : Nat => if w = 63 then ve2 else if w = 4032 then vfy else if w = 258048 then vg3 else if w = vd9 then vin else if w = vew then 1100568592384 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(4087172564894,4801431042,11),(2418066588428,73014444544,7),(2411624137094,141733920770,7),(221190816654,210453398018,8),(3010785709364,554051832864,9),(4034814806848,1104011332096,10),(2312839891626,2199023258146,8),(2381559368362,2199023258146,8)]) (by decide +kernel) (bc (vb 0x260410820c31041631a51c52062472882e831a35b39c3dd4204614a24c950a54b58c5e9631a59 vgU326 rfl) (bc (vb 0x30c516521925d4a15a25ea766 vah rfl) (bc (vb 0x905d0991081664a15a05ea765 vah rfl) (bc (vb 0x1804408104711e1610591c52022482af49749d0a021322b26208624990a94b vel rfl) (bc (vb 0x1706809210d14f1a31ea2182932d53651610a44e62c6203 vgU336 rfl) (bc (vb 0x1881a649a4e851b55c5de6144a97a07aa vjx rfl) (bc (vb 0x2204108c0c21251431a01c42242452b1a4b vj1 rfl) (bc (vb 0x2204508c0651a01c22242412b1188247266a4b vj1 rfl) vc)))))))))
abbrev vgExt4079 : List Nat := [ve2,vfy,vg3,vin,vfz,vex,vey,vez,ve0,ve1,vcs]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4079 : root 4079 := vao 4079 6 vgExt4079 (fun w : Nat => if w = 63 then ve2 else if w = 4032 then vfy else if w = 258048 then vg3 else if w = vd9 then vin else if w = vea then vfz else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(3550495115946,vei,9),(2817788215313,68988174336,7),(2886269141184,137472770048,7),(2818316435504,550024249376,7),(619310219313,618743988256,8),(3410875121704,1099645845536,7),(2405886331562,2199191030306,8),(2818129002533,2267811151904,8),(2405752113314,2336495765538,7)]) (by decide +kernel) (bc (vb 0x250c815a1a62dc62a7a97c18478d9 vh9 rfl) (bc (vb 5865175271469918056 vah rfl) (bc (vb 0x810716649d4d95945ea653768 vah rfl) (bc (vb 0x2511915d4a85815c55ea153757 vah rfl) (bc (vb 0x50570980d300214819915d21e26b2af08708690b9ca vel rfl) (bc (vb 0x220d912415d49c5a55ea169757 vah rfl) (bc (vb 0x5a0c810414211e24c29c24636542a46625d vhi rfl) (bc (vb 0x30650041421de21925b2ea3583933d5468 vgg rfl) (bc (vb 0x5c0e515a1c42662c214a2ea748 vca rfl) vc))))))))))
abbrev vgExt4087 : List Nat := [ve2,vfy,vg3,vg4,vfz,vex,vey,vez,ve0,ve1,vcs]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4087 : root 4087 := vao 4087 6 vgExt4087 (fun w : Nat => if w = 63 then ve2 else if w = 4032 then vfy else if w = 258048 then vg3 else if w = vew then vg4 else if w = vea then vfz else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(2955670194923,170134050,10),(2542625165329,68719804416,7),(2405182472387,137439215618,7),(2611348904000,274878171136,7),(2405184045641,206160790016,7),(2818060845089,549756076064,7),(687791147200,687228585984,8),(2405190600866,2199023257634,7),(2405192174120,2267744832032,7),(2886558811392,2336798802944,7)]) (by decide +kernel) (bc (vb 0x980c31311441851c62292472962c831935a39c3de4254664894ca9d3a54 vgU364 rfl) (bc (vb 100541078903367527 vah rfl) (bc (vb 0x1905d1081661814d75ea765 vah rfl) (bc (vb 0xd1121671992dd5aa5d7766 vah rfl) (bc (vb 5992506858 vhu rfl) (bc (vb 0x1912515d5aa5d7168745 vah rfl) (bc (vb 0x140570980d311915a1821c521e26b2af2c80c300619d0c92c12c418c94b9ca vel rfl) (bc (vb 0x531551941cd2252cf2ea4665c9 vb0 rfl) (bc (vb 0x651421d825c2da54a2ea766 vca rfl) (bc (vb 0x4b0c91661d72552ea65d69c768 vca rfl) vc)))))))))))
abbrev vgExt4091 : List Nat := [ve2,vfy,vio,vg4,vfz,vex,vey,vez,ve0,ve1,vcs]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4091 : root 4091 := vao 4091 6 vgExt4091 (fun w : Nat => if w = 63 then ve2 else if w = 4032 then vfy else if w = vd9 then vio else if w = vew then vg4 else if w = vea then vfz else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(2680075571004,3264032,10),(2542625165329,68719804416,7),(2405181710726,137438969858,7),(2542633418800,274877972512,7),(343602442259,343597711362,8),(2405181827234,2199023257634,7),(2405181852200,2267742767648,7),(2611349969216,2336463538176,8),(2818069110818,2199056810018,7),(2955508066466,2886251579426,8)]) (by decide +kernel) (bc (vb 0x170580810c21031441a51e62052462872c83153563893ca40b44c4a84f1993a54 vgU384 rfl) (bc (vb 0x516531741341d3195ea767 vah rfl) (bc (vb 0x905d0991081663573935ea765 vah rfl) (bc (vb 0x1211915d4130175c55ea167765 vah rfl) (bc (vb 0x50480980d300215119901d21e26b2af3063493034c758190b98a vel rfl) (bc (vb 0x5315518e1cd2262cf2ea4495e5 vb0 rfl) (bc (vb 0x651421d225c2da3ca2ea766 vca rfl) (bc (vb 0x6a0870cd1661e72042532c235838a3d5448 vgg rfl) (bc (vb 0x551531a820e2ea31e39a4475e5 vb0 rfl) (bc (vb 20146186004264 vhi rfl) vc)))))))))))
abbrev vgExt4093 : List Nat := [ve2,137439211520,vio,vg4,vfz,vex,vey,vez,ve0,ve1,vcs]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4093 : root 4093 := vao 4093 6 vgExt4093 (fun w : Nat => if w = 63 then ve2 else if w = 258048 then 137439211520 else if w = vd9 then vio else if w = vew then vg4 else if w = vea then vfz else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(4188615479040,4767878656,10),(2542625358994,274877907970,7),(2542626932248,343599482368,7),(3024219277376,549756078080,7),(825230100672,824667539456,8),(3591670858816,1099511890944,7),(2817599209862,2199123918850,7),(2817666318986,2267910504962,7),(3578782810432,2203319533568,7),(3586300838656,3302832996864,7)]) (by decide +kernel) (bc (vb 0x150560970d81231641ae1ef2012452892cd2e136239b3dc41d45e4b04f12830470cf0c23c640a44e2c444840c9929d1a13a54 vjo rfl) (bc (vb 0x805d1191670172934c55ea765 vah rfl) (bc (vb 0x51651972562932e75ea vhu rfl) (bc (vb 0x2712a1681972d32dd5d95c5741 vah rfl) (bc (vb 0x190570980d311d14c1861c91de26b2af1834c705404104564805a98a9cb vel rfl) (bc (vb 0x2311f16919729329d1995ea767 vah rfl) (bc (vb 0x4f08d1881892ea46549b51a5e8 vb0 rfl) (bc (vb 5992523624 vca rfl) (bc (vb 210035255078720999 vb0 rfl) (bc (vb 0x610e21691c92ea51a55c767 vca rfl) vc)))))))))))
abbrev vgExt4094 : List Nat := [68719480768,137439211520,vio,vg4,vfz,vex,vey,vez,ve0,ve1,vcs]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4094 : root 4094 := vao 4094 6 vgExt4094 (fun w : Nat => if w = 4032 then 68719480768 else if w = 258048 then 137439211520 else if w = vd9 then vio else if w = vew then vg4 else if w = vea then vfz else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(4207159018382,4532994562,10),(3373696811398,73014444034,7),(2542625358994,274877907970,7),(3024219275297,549756076064,7),(825468649521,824902418464,8),(3584152829962,1099513724930,7),(1183263490958,1172526072322,8),(3586300837900,2203321368576,7),(2405181735692,2199023305216,7),(2817666318986,2267910504962,7),(2405181852200,2336462244384,7)]) (by decide +kernel) (bc (vb 0x530870d91d420825a2952e121755d5e525668a7687aa7d885e8a78e9 vjz rfl) (bc (vb 0x80530971091655ea620721769 vah rfl) (bc (vb 0x140531171671d929d5ea765 vah rfl) (bc (vb 0x1712a15315d0275d95c5168741 vah rfl) (bc (vb 0x60570980d31090031991dd11e26b2af04704598a9cb vel rfl) (bc (vb 0x200530d71221694d955d5ea767 vah rfl) (bc (vb 0x200430460c911d0571991c20c52482af4a125e1a20eb25324490ba0a vel rfl) (bc (vb 0x890c72ea3223a14694965e7 vb0 rfl) (bc (vb 0x870c90cd24f2ea2533d54655e6 vb0 rfl) (bc (vb 85372510881624475496 vca rfl) (bc (vb 0x500c814a0d215a2dc1662ea765 vca rfl) vc))))))))))))
abbrev vgExt4095 : List Nat := [ve2,vfy,vg3,vin,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4095 : root 4095 := vao 4095 13 vgExt4095 (fun w : Nat => if w = 63 then ve2 else if w = 4032 then vfy else if w = 258048 then vg3 else if w = vd9 then vin else if w = vew then 1100568592384 else if w = vea then 2266668990464 else if w = vex then 4399137296449 else if w = vey then 8798274592898 else if w = vez then 17596549185796 else if w = ve0 then 35193098371592 else if w = ve1 then 70386196743184 else if w = vcs then 140772393486368 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v7 (L:=[(417434825131904,4801431040,10),(36971265917632,137609085440,8),(36834082555520,550194120192,8),(36971777100352,1099648207360,8),(283193048825861,1168299524096,7),(10102333507746,1236984137762,7),(283262500998144,1649535880192,7),(18554264044800,687195898880,7),(282987392547008,1511862044672,8),(21463383146496,2203655077888,8),(80264718017920,8796462203904,8),(290408508711296,8933531992064,6),(97856903972246,17592555144194,8),(299204601708934,17729624997890,6),(62687430049806,35188901937154,8),(458565772905130,36284051491362,8),(55057185768204,52849572577792,7),(115449163939866,70369182482434,8),(378232005812224,79164838330368,7),(510173395291444,87960930225184,7),(395852110102554,114349211385858,8),(176060253605376,140737893109248,8),(423312538992640,141837000245248,6),(168225916583974,158329775063074,7),(299342045986816,281474977841152,6),(422349904022056,281474976713248,6),(501377302269106,281474976713762,7),(308138135547904,290545948966912,7),(158535832832292,17729624999968,6),(439873370589996,299135882234400,7),(360708539154454,351912441413634,7),(423381258469409,423311976955936,7),(492856926216192,422487645028352,7),(212481427570688,141837268484096,6),(26800595952006,26525718036482,7),(319038760684072,318858372057632,7),(325592883659456,290408511046144,7),(282780814541450,281475144483330,7),(290614667258018,290545947641890,7),(22608709156869,17660906831872,6),(75385270960147,70987219730434,7),(288631619321856,288072183054336,7),(368013203997907,367992798184450,9)]) (by decide +kernel) (bc (vb 0x2e05a09b0dc12a16c1ad1c12022432842dd3203613a23e34264684a94c55065475885ef631 vgU439 rfl) (bc (vb 0x190660a90d31161581891c71de2482a82da32e0c34c110215c4c62c44c525424c28a vf4 rfl) (bc (vb 0x1b05d0ac0ce10f15119a1c22142482852ef0d729615c2012872832291492469cb24cb4a vi4 rfl) (bc (vb 0x190660a90d31161581811dc21e2422a82c332e vf4 rfl) (bc (vb 0x404c01811d15e1a61e82292712950532816066859081a5 vie rfl) (bc (vb 0x1e0410a60cc11a1421a51c322926c vi5 rfl) (bc (vb 0xb04c0970d811d15e1a61e8229271 vie rfl) (bc (vb 0x1e04f0a60cc11a1511a51e920326c2840411425055861a72089c926d vi5 rfl) (bc (vb 0x1405a0960e210e15718818222326c2ae2c53092c344601e2ef6076016047d933194b98ca0a vj5 rfl) (bc (vb 0x190660a90d31161581971dc21e2552a82dd32e0c324211b1811631861e12c421f26a28a2cbb0d vf4 rfl) (bc (vb 0x1b05d0ac0ce10f15119a1c12022692832ef vi4 rfl) (bc (vb 0x804908e0cf12616c1b1 vi6 rfl) (bc (vb 0x190430490d310611819c1c104725a2842e632e2a855d1161de24268825b2692ec2af24d2cab0c vf4 rfl) (bc (vb 0x804408208f12616c1b100320110612d vi6 rfl) (bc (vb 0x190430460c91160581a01dc0de25a2a82e632e4a111b0690222420d31812ec2ad24d2ca vf4 rfl) (bc (vb 0x1c0410ae0c212514319a1c421e2452a92c6330371 vgU465 rfl) (bc (vb 0x2706d08410e14f1a61ec20224112216190726a24826e20a vi7 rfl) (bc (vb 0x190430690c61090d81941dc11e25a2a82e632e49d1815445875532421c55482ec2af24d2ca2cb vf4 rfl) (bc (vb 0xb04c0970d811d15e1a61e822927100f0553434054c43461ad1ec22f vie rfl) (bc (vb 0xb04c0840981061021a61e82032710055a921771e1b01ed22f vie rfl) (bc (vb 0x140410960c21031571a01e222326c2ae2ef331 vj5 rfl) (bc (vb 0x1b05d0ac0ce10f15119a1d82172492882c70de12915c5432422812ef29624594a2b0b4c vi4 rfl) (bc (vb 0x804908e0cf12616c1b101e0580990d3130a06 vi6 rfl) (bc (vb 0x1e0860cc11a0841a51e622926c09b1010851ad1f020a207 vi5 rfl) (bc (vb 0xf0510950d712716d1b1 vj6 rfl) (bc (vb 0xf0510951271431b12422c116d945170 vj6 rfl) (bc (vb 0xb04108c0ef1021431ac1c4230271 vj7 rfl) (bc (vb 0xc07008e0cd13114f1a51ed2142530150c20811432452041a7ac8ac9 vfm rfl) (bc (vb 0x90530810d51251431ab1ed1422c4168107948170126 vi8 rfl) (bc (vb 0xc0700810c21311431a51ed204245 vfm rfl) (bc (vb 0x150410820d41031571a51ec22f271 vj8 rfl) (bc (vb 0x405709801411e1411a51ec22f271485155153059082086188a091b0 vj8 rfl) (bc (vb 0xc0700920ce1311511a51ed21e25a01d0c21431412452041a71ef1c9 vfm rfl) (bc (vb 0x1205309e0d51251681ab1ed4030510dd13098716fa08 vi8 rfl) (bc (vb 0x270410820ec10e14f1a61c320426d vi7 rfl) (bc (vb 0xc0700a20c21311451a51ed2242430062412041ae949a48 vfm rfl) (bc (vb 0xc0700ad0e51311531821c12142431d61452041c6226207ac826cb49 vfm rfl) (bc (vb 0xb04108c12f15a1ac1c22302451f109c143907948a09266 vj7 rfl) (bc (vb 0xc04304e0ed1311a51c22122700051c1204189988ac7ae726c vfm rfl) (bc (vb 0x530820d51251681ab1ed vi8 rfl) (bc (vb 0x50410940ec04314f1a61ce21726d1e71532049091af1eb9ca vi7 rfl) (bc (vb 0xc07009f0d91311531a51ed22225c0161430060c22452041ab9c9a48 vfm rfl) (bc (vb 0xb10ef1031601841c521725f2862e33253663a83ea42b46c4874c8 vgU505 rfl) vc))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgAll : vc1 ve 14 := finish (bc sol2015 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3039 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3551 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3807 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3935 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3999 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4063 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 vc)))))))))))))))))))))))))))))))))))))))))))))))))
def vhk : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or,[1,7]⟩,⟨.or,[3,8]⟩,⟨.or,[0,10]⟩,⟨.or,[4,11]⟩,⟨.or,[14,9]⟩,⟨.or,[12,14]⟩,⟨.or,[12,15]⟩,⟨.or,[18,2]⟩,⟨.or,[17,11]⟩,⟨.not,[20]⟩,⟨.and,[13,21]⟩,⟨.and,[16,19]⟩,⟨.and,[17,15]⟩,⟨.or,[22,23]⟩,⟨.or,[25,24]⟩],26⟩
end PEqualNP.Outside.V_meta_125303__k15_aux
theorem PEqualNP.Outside.V_meta_125303__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4801809954 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4801809954 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_125303__k15_aux.vhk, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.V_meta_125303__k15_aux.vhk], by decide,  by decide, by decide +kernel⟩, ?_⟩
  intro C hf rb hr
  exact PEqualNP.Outside.V_meta_125303__k15_aux.lower PEqualNP.Outside.V_meta_125303__k15_aux.vgAll C hf rb hr
