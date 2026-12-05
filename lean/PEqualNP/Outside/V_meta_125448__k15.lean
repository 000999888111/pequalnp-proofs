import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

/- SPDX-License-Identifier: Apache-2.0
   Adapted from PEqualNP/Outside/V_meta_125399__k14.lean (bose317), Apache-2.0.
   Compact completion covers follow bose317's V_meta_125443__k15.lean.
   The projection/extension certificate below is generated independently. -/
namespace PEqualNP.Outside.V_meta_125448__k15_aux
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
def vgb (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def vbi (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, vgb bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vp : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', vbi bop uop s z s' ∧ vp zs s'
variable {bop uop goal}
theorem vb3 {k n : ℕ} {av : Finset α} (h : vbp bop uop goal k av) (hle : k ≤ n) :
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
theorem vd1 {u m : ℕ} {av0 av : Finset α}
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
theorem vcn {u : ℕ} {av0 av : Finset α} (h : van bop uop u av0 av) :
    van bop uop (u + 1) av0 av := Or.inl h
theorem vcx {u : ℕ} {av0 av : Finset α} (h : van bop uop u av0 av)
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
theorem vcy {u : ℕ} {av0 av : Finset α} (h : van bop uop u av0 av)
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
    exact vbe (vcx hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact vbe (vcy hr ha hz) (Finset.insert_subset_insert z hsub)
theorem vdj {k : ℕ} {av : Finset α} (h : vbp bop uop goal k av) :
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
theorem vcc {zs : List α} {s : Finset α} (h : vp bop uop goal zs s) :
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
theorem vae {zs : List α} {s : Finset α} (h : vp bop uop goal zs s) :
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
theorem vb7 (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : vp bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := vae htl; rw [Finset.card_insert_of_notMem hzr] at ht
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
def vdo (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, vgb bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vbj : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', vdo bop uop ls s z s' ∧ vbj z zs s'
variable {bop uop goal}
theorem vq {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : vbj bop uop goal ls zs s) :
    vp bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : vbi bop uop s0 z1 s1) (h2 : vbi bop uop s1 z2 s2)
    (hnot : ¬ vdo bop uop z1 s1 z2 s2) :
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
def vdn : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ vdn xs ys)
  | _, _ => False
lemma listLex_irrefl : ∀ xs, ¬ vdn xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl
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
def v7 (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, vbi bop uop s0 z sm ∧ v7 bop uop zs sm s
lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : v7 bop uop p s0 s1) (h2 : v7 bop uop q s1 s2) :
    v7 bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : v7 bop uop p s0 s1) (h2 : vbi bop uop s1 z s2) :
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
    van bop uop p.length av0 s := by
  have h0 : van bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      van bop uop u av0 s1 → v7 bop uop p s1 s2 → van bop uop (u + p.length) av0 s2 := by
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
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, vp bop uop goal ys s') → ¬ vdn ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      v7 bop uop pfx s0 s →
      vp bop uop goal sfx s →
      vbj bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : vdo bop uop (pfx.getLastD 0) s z2 s_next := by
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
        have hsplit : ∃ s_prev, v7 bop uop prev_rev.reverse s0 s_prev ∧ vbi bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, v7 bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, v7 bop uop L s_cur s_prev ∧ vbi bop uop s_prev z1 s := by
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
              change ∃ sm, vbi bop uop s_cur u sm ∧ v7 bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : van bop uop prev_rev.reverse.length av0 s' :=
            vbe (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : vp bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : vbp bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using vcc htr_short
          have hb_all : vbp bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            vd1 hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := vdj hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : vp bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : vdn ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : v7 bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩
theorem vdk {k : ℕ} {av0 : Finset ℕ} (h : vbp bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, vbj bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := vdj h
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
lemma vga {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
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
lemma vag (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma veh (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl
def ve (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma vb5 (x l : ℕ) : ve x l = (x / 64 ^ l) % 64 := by
  unfold ve
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma vz (x : ℕ) : ve x 0 = x % 64 := by rw [vb5]; simp
lemma vy (x l : ℕ) : ve x (l + 1) = ve (x / 64) l := by
  rw [vb5, vb5, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma laneVal_lt64 (x l : ℕ) : ve x l < 64 := by
  rw [vb5]; exact Nat.mod_lt _ (by decide)
lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : ve x l = 0 := by
  rw [vb5]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]
lemma vaz (x y l : ℕ) : ve (x &&& y) l = ve x l &&& ve y l := by
  unfold ve
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vb6 (x y l : ℕ) : ve (x ||| y) l = ve x l ||| ve y l := by
  unfold ve
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vcb : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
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
lemma vaj : ∀ (L x : ℕ), x < 64 ^ L →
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
lemma vbu (K : ℕ) (lanes : List (ℕ × ℕ))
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
lemma vam {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx
lemma vfw {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma vez {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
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
lemma va3 {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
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
lemma vf5 (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma v0 (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma v8 (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma vbm {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma land_self_of_sub {M x : ℕ} (h : x &&& M = x) : x &&& M = x := h
lemma va0 {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma vco {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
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
        · rw [ha1, Nat.or_comm, va0 (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, va0 (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma vcp {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : vv M' av (a &&& M')) (hz : z ∈ uopM M a) :
    vv M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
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
def vh (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma v5 (M' w : ℕ) : vh M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold vh; simp
theorem vao {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      vp (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, vv M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => vh M' w = true)).card ≤ zs.length ∧
        vbp (bopM M') (uopM M') (target &&& M') m av := by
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
              · rw [v8, h1, Nat.or_comm, va0 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (v5 M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [v0, h0]; left; simp
              · rw [v8, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [v0, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [v8, h1, va0 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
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
        rcases vco av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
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
        rw [hzeq, Bool.eq_iff_iff, v5, v5, vbm hsub]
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
      · rcases vcp hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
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
theorem vdq (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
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
lemma vab (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, vdq, vdz]
lemma vaa (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, vdq, vdz]
lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, vab, vab, vab]
  split_ifs <;> simp
lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, vab, vab, vab]
  split_ifs <;> simp
lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, vaa, vaa, vaa]
  split_ifs <;> simp
lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, vaa, vaa, vaa]
  split_ifs <;> simp
lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, vab, vab]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, vaa, vaa]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
def vas (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)
lemma vcu (M target : ℕ) (cells : List ℕ) :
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
theorem vb8 (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def vf9 (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def ve1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : vf9 ls a b s = true := by
  unfold vf9; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : ve1 ls a s = true := by
  unfold ve1; simp only [brec]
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
theorem vbx (d : Bool) : v6 d [] = 0 := rfl
theorem vaw (d : Bool) (w : W) (ws : List W) : v6 d (w :: ws) = (wsep d w) ||| v6 d ws := rfl
theorem vef (d : Bool) (l1 l2 : List W) : v6 d (l1 ++ l2) = v6 d l1 ||| v6 d l2 := by
  induction l1 with
  | nil => simp [vbx]
  | cons x xs ih => simp [vaw, ih, Nat.or_assoc]
theorem vct (d : Bool) (ws : List W) (r : ℕ) :
    (v6 d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [vbx]
  | cons w ws ih => simp [vaw, ih]
def vb4 (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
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
def vc7 (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (vb4 m60 ws 0 0) true (Nat.beq (v6 false ws) m60)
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
theorem vd0 {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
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
theorem vif (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def vby (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
theorem vc8 (target : ℕ) (ws : List W) : vby target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [vby]; rfl
    | cons _ _ => simp [vby]
def vb0 (target ngoal : ℕ) (ws : List W) : Bool :=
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
theorem vid (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def vc2 (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (vc7 m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (v6 false c) m60))
    chkT
def vkb (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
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
def vkc (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vkb m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (va9 cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vkc cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (vf9 ls a.tt b.tt tt)
def vhl (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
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
def vhm (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (vhl cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut
def vkf (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (v6 d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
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
def vkg (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vkf m60 guard d maxNext sz next a preCut pre post tt pz0)
        (va9 cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vkg cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (ve1 ls a.tt tt)
def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def vfy (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (vby target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (vhm cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (vhm cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (v6 false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))
def vdb (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vby target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vb0 target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vc4 cell target ngoal ws)
            (fun k2 _ => vfy cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def vcj (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (v6 false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if vc7 m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]
theorem vfr (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    vc2 m60 chkT chkS next ls pz c = (vcj m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold vc2 vcj; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (v6 false c) m60 <;> cases vc7 m60 c <;> simp
def vbh (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !vf9 ls a.tt b.tt tt then [] else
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
  let baseZ := Nat.lor (Nat.lor pmCut (v6 d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then vcj m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then vcj m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then vcj m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then vcj m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def vbl (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    vbh cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    vbh cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    vbl cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def vav (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    vbl cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    vav cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def vcr (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !ve1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !va9 cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor preCut (v6 d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then vcj m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then vcj m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def vfx (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    vcr cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    vfx cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def vea (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (v6 false st0.ws) m60 then vav cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    vav cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    vfx cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma vdm {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp
theorem via (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (vbh cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne vkc vkb vbh rOfW
  simp only [vei, brec, vif, vb8, vfr]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases vf9 ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases va9 cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vdm, hd, Bool.and_assoc]
  · cases vf9 ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases va9 cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vdm, hd, Bool.and_assoc]
theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      vhl cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (vbl cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (vhl cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [vei, brec, brec, ih, via, via]
    simp only [vbl, List.any_append]
    cases (vbh cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (vbh cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      vhm cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vav cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (vhm cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (vhl cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [vei, brec, ih, bInner_eq]
    simp only [vav, List.any_append]
    cases (vbl cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (vcr cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne vkg vkf vcr
  simp only [vei, brec, vif, vb8, vfr]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases ve1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases va9 cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, vdm, hd, Bool.and_assoc]
theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vfx cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [vfx, List.any_append]
    cases (vcr cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem vex (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    vfy cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (vby target st0.ws || (vea cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold vfy vea
  simp only [vei, vb8, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (v6 false st0.ws) m60 <;> simp
theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !vby target s.ws) = true)
    (h2 : (L.flatMap (vea cell m60 guard (k + 2))).all
      (fun (s : St) => !vdb cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !vdb cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !vfy cell target m60 guard (k + 2) (vdb cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws = true
  rw [vex]
  have hng : vby target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (vea cell m60 guard (k + 2) s).any (fun c => vdb cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (vea cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def vbb (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (v6 (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then vc7 m60 l else true)
end FastEval
section Soundness
def vdl (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, ve x l ≤ 1 ∧ (ve x l = 1 → P l)
def WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop :=
  (w.tt &&& M = w.tt) ∧ (w.lo = loOf pairs w.tt) ∧ (w.hi = hiOf pairs w.tt) ∧ (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  vdl w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) ∧
  vdl w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) ∧
  (w.c = w.a ||| w.b)
section WWFacc
variable {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W}
theorem WWF.sub (h : WWF M pairs lanes w) : w.tt &&& M = w.tt := h.1
theorem WWF.hlo (h : WWF M pairs lanes w) : w.lo = loOf pairs w.tt := h.2.1
theorem WWF.hhi (h : WWF M pairs lanes w) : w.hi = hiOf pairs w.tt := h.2.2.1
theorem WWF.hs1 (h : WWF M pairs lanes w) : w.s1 = w.lo ^^^ w.hi := h.2.2.2.1
theorem WWF.hs0 (h : WWF M pairs lanes w) : w.s0 = w.lo &&& w.s1 := h.2.2.2.2.1
theorem WWF.ha (h : WWF M pairs lanes w) : vdl w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) := h.2.2.2.2.2.1
theorem WWF.hb (h : WWF M pairs lanes w) : vdl w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := h.2.2.2.2.2.2.1
theorem WWF.hc (h : WWF M pairs lanes w) : w.c = w.a ||| w.b := h.2.2.2.2.2.2.2
end WWFacc
lemma vah {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    vdl w.c lanes.length (fun l => vh (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ va3 hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, vb6]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := vfw ha1 hb1
  refine ⟨h1, fun he => (v5 _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma va5 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, vab, vaa]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma vbv {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, vab, vaa]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma vbf {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, vab, vaa]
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
  · refine ⟨va3 ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [vb6]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := vfw u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v0]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨vam ha.hb.1, fun l hl => ?_⟩
    rw [vaz]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := vez u1 v1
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
  · refine ⟨vam ha.ha.1, fun l hl => ?_⟩
    rw [vaz]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := vez u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v8, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨va3 ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [vb6]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := vfw u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [v8]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, va0 (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, va0 (by rw [Nat.and_assoc, Nat.and_self])]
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
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, vab, vaa]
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
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vaz, vb6]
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
lemma vdx (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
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
lemma vaf {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vp (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    v6 true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vct, Nat.testBit_two_pow_sub_one]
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
lemma vat {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vp (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    v6 false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := vae h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [vct, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := vb7 (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (vdx M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [va5 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [va5 (hwf w hw)] at hwr; simp [hr] at hwr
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
    have htcard := vae htl; rw [Finset.card_insert_of_notMem hzr] at htcard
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
          ⟨hpr.2.1, hpr.2.2.2⟩ (vdx M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases vdx M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
                rcases vdx M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
        ⟨hpr.2.1, hpr.2.2.2⟩ (vdx M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩
lemma vc9 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (v6 true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, vag, vag]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, vct, Nat.testBit_two_pow_sub_one]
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
      vb4 (2 ^ pairs.length - 1) ws r0 sA = true := by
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
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (v6 true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (vb4 (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (vb4 (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (vb4 (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (vb4 (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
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
        rw [vag, Nat.testBit_lor, va5 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [vag, Nat.testBit_lor, v3, vbv hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [vag, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [vag, Nat.testBit_lor, va5 hwf_w]; simp [hr, hu1, hu2]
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
          · subst huw; right; left; rw [vag, Nat.testBit_lor, v3, vbv hwf_w]; simp [hr, hu1, hu2]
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
            · subst huw; left; rw [← heq_r, vag, Nat.testBit_lor, va5 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [vag, Nat.testBit_lor, v3, vbv hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := vc9 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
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
              · subst huw; left; rw [vag, Nat.testBit_lor, va5 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, vag, Nat.testBit_lor, v3, vbv hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := vc9 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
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
            have hsuf := vc9 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := vc9 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma vbg {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vp (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    vc7 (2 ^ pairs.length - 1) ws = true := by
  unfold vc7; rw [brec]
  by_cases h0 : Nat.beq (v6 false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := vae h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := vat hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma vb1 {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : vp (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    vb0 target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := vap hnd h
    simp [vb0, vb8, ha]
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
        · rcases hz.1 with he | he <;> simp [vb0, vb8, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [vb0, vb8, Bool.or_eq_true, Nat.beq_eq, v3]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [vb0, vb8, Bool.or_eq_true, Nat.beq_eq, vag]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := vap hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [vb0, vb8, hx, hae]
lemma vcw {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : vp (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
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
  · have hr1 := vb1 hnd h h1
    cases ws with
    | nil => simp [vb0] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [vc4, vb0] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [vb0, vb8, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [vc4, vei, vb8, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [vb0] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := vae h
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
            simp [vc4, vb8, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [vc4, vei, vb8, Bool.or_eq_true, Nat.beq_eq, v3, vag, veh]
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
            simp only [vc4, vei, vb8, Bool.or_eq_true, Nat.beq_eq, v3, vag]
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
    have ⟨hc1, hcP⟩ := (vah hwf_w).2 l hl
    simp only [vn, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => vh (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : vh (lanes.getD l (0, 0)).1 w.tt = true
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
      (∀ w ∈ ws, vv M_l av (w.tt &&& M_l)) ∧
      ve pz l + lb_l + vn ws l = 32 + u + k
lemma vba {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbp (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbn avM_fn lanes k pz ws)
    (htr : vp (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& vi lanes.length = vi lanes.length := by
  rw [vaj lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, vv (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := vao hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := vd1 hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (vb3 hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ vbh cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (v6 d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ vbh cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (v6 d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ vbl cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vbl, List.mem_append, List.reverse_nil, vbx, vag, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vbl, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vaw, vag, Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ vbh cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (v6 d l0)) (v6 d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ vbh cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (v6 d l0)) (v6 d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ vav cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, vav, List.mem_append, List.reverse_nil, vbx, vag, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, vav, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, vaw, vag, Nat.or_assoc] using hc
lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ vcr cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (v6 d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ vfx cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vfx, List.mem_append, List.reverse_nil, vbx, vag, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vfx, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vaw, vag, Nat.or_assoc] using hc
lemma vd3 {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : vn l1 l = vn l2 l :=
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
    · exact va3 (va3 hwf_a.ha.1 hwf_b.ha.1) (vam hwf_a.hb.1)
    · exact va3 (vam hwf_a.ha.1) (va3 hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, ve nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, vaz, vb6]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, ve (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [vaz]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (vez h1 h2).1
  have hadd := vcb lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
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
        van (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), vv M_l av' (w.tt &&& M_l)) ∧
        ve ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + vn (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vn ws l = ve a.c l + ve b.c l + vn r l := by
      rw [vd3 hperm l]; simp only [vn, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : vn (nw :: r) l = ve nw.c l + vn r l := by
      simp only [vn, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : ve a.c l = 0 ∧ ve b.c l = 0
    · rcases vco av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, vcn hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : ve (a.c &&& b.c) l = 0 := by rw [vaz, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vcx hr_av ha' hb' hab' hz', ?_, ?_⟩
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
        · have hab0 : ve (a.c &&& b.c) l = 0 := by rw [vaz, hboth0.1, hboth0.2]; rfl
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
            · rw [v8, h1, Nat.or_comm, va0 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (v5 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [v0, h0]; left; simp
            · rw [v8, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [v0, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [v8, h1, va0 (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [vaz] at hpz0_eq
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
    (hinv : vbn avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ ve pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    vbn avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, ve pz0 l ≤ 62 ∧ ve pz0 l = ve pz l - ve a.c l) := by
  have hac_bl := vah hwf_a
  have hsub0 := vj lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        van (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), vv M_l av' (w.tt &&& M_l)) ∧
        ve (pz - a.c) l + lb_l + vn (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vn ws l = ve a.c l + vn r l := by
      rw [vd3 hperm l]; simp only [vn, List.map_cons, List.sum_cons]
    have hsum_nwr : vn (nw :: r) l = ve a.c l + vn r l := by
      simp only [vn, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : ve a.c l = 0
    · rcases vcp (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, vcn hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vcy hr_av ha' hz', ?_, by omega⟩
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
        rw [hnw_tt, vbm (hL_sub _ hmem)]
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
lemma vft {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbp (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbn avM_fn lanes (k + 3) pz ws)
    (hpor : vbj (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ vea M (2 ^ pairs.length - 1) (vi lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        vbn avM_fn lanes (k + 2) c.pz c.ws ∧
        vbj (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := vq hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := vap hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := vq htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := vae htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ ve pz l :=
      (vaj lanes.length pz hinv.1).mp (vba hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := vi lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ vcj m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold vcj; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := vbg hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := vat hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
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
          ∃ c ∈ vav M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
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
          vd0 hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : vf9 ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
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
          simp [r, vef, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ vbh M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (v6 d l0)) (v6 d l1)) r post isOr := by
          unfold vbh
          have hpor' : vf9 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [v3, vag, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, v3, vag, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : va9 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [v3, vag, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (v6 d l0)) (v6 d l1)) (v6 d post)) (if d then zs1 else zs0) =
              wsep d nw ||| v6 d r := by
            rw [hbase_cut, vag, Nat.or_comm]; cases d <;> rfl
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
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, v3, vag, veh] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| v6 d r) m60 = true := by simpa [Nat.beq_eq, vaw] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| v6 d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, vag, ← hcut, vaw, vaw]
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
              rw [Nat.beq_eq, vag, ← hcut, vaw, vaw]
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
        have hmem_out : ⟨z, cpz, cws⟩ ∈ vav M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ vav M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold vea; simp only [vid]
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
          exact vat hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := vga hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (vf5 M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := vat hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := vga hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => vaf hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (vf5 M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => vaf hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : va9 M z ws = true :=
        vd0 hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : ve1 ls a.tt z = true := porOk1_of ls a.tt z (by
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
          have hsa := vj lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : v6 true cws = m60 := vaf hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (v6 true l0)) (v6 true post) = v6 true r := by
        simp [r, vef]
      have hun : ⟨z, cpz, cws⟩ ∈ vcr M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (v6 true l0)) r post := by
        unfold vcr
        have hpor' : ve1 ls a.tt (Nat.xor M a.tt) = true := by simpa [veh, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : va9 M (Nat.xor M a.tt) ws = true := by simpa [veh, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨⟨⟨Nat.xor M a.tt, Nat.xor m60 a.lo⟩, ⟨Nat.xor m60 a.hi, Nat.land a.hi a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (v6 true l0)) (v6 true post)) a.s1 = wsep true nw ||| v6 true r := by
          rw [hbase_cut, vag, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| v6 true r) m60 = true := by simpa [Nat.beq_eq, vaw] using hcut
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
      have hmem_un : ⟨z, cpz, cws⟩ ∈ vfx M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ vfx M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold vea; simp only [vid]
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
      vdb M target (M ^^^ target) (2 ^ pairs.length - 1) (vi lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vap hnd hpor
    simp [vdb, vc8, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vb1 hnd (vq hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vcw hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vq hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change vfy M target (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)
          (vdb M target (M ^^^ target) (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)) ls pz ws = true
        have hst := vex M target (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)
          (vdb M target (M ^^^ target) (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vc8, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := vft hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def vax (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * vax tt rest
def vay (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * vay tt rest
lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vdl (vax tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [vax], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold vax
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vz]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * vax tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, v3] using he
      | succ l =>
        rw [vy]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * vax tt rest) / 64 =
            vax tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vdl (vay tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [vay], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold vay
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vz]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vay tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, v3] using he
      | succ l =>
        rw [vy]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vay tt rest) / 64 =
            vay tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma veb {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, ve (sumC ws) l = vn ws l ∧ vn ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, vn, vb5], by simp [vn]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := vah hwf_w
    have hadd := vcb lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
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
def vf : ℕ := 15787934791
lemma vf6 : vd = 2 ^ NM - 1 := by decide +kernel
lemma vai (r : ℕ) : vd.testBit r = decide (r < NM) := by
  rw [vf6, Nat.testBit_two_pow_sub_one]
def vhk : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def vdw : List (List Bool) := vhk.map oneRow
def vbd : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def avM (M : ℕ) : Finset ℕ := (vbd.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def vbw (M k : ℕ) : Prop := ¬ vbp (bopM M) (uopM M) (vf &&& M) k (avM M)
def vdy (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (vax w.tt lanes) && Nat.beq w.b (vay w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := vax w lanes
  let b := vay w lanes
  ⟨⟨⟨w, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, a⟩, ⟨b, Nat.lor a b⟩⟩⟩
def va8 : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then va8 xs acc else va8 xs (x :: acc)
def mkInpw (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := vas M target (List.range NM)
  let raw := (vbd.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (va8 raw []).map (mkW pairs lanes)
def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := vas M target (List.range NM)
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
  inpw.all (vdy M pairs lanes) &&
  vbd.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (vbd.map (fun x => Nat.land x M)).contains w.tt)
lemma vd9 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : vdy M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold vdy at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, v3, vag, veh] at h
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
  rw [beh, vdq, getD_map_row]
theorem ve3 {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h
theorem ve2 {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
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
theorem ve0 (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]
theorem vha {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vak, vak, ve0]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (ve3 h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [ve2 (Nat.le_of_not_lt h)]
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vak, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (ve3 h)]; exact hi)
  · rw [ve2 (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [vak, ve2 (by omega)]; rfl
lemma vf7 {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& vd = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, vai]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma vhp {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| vd = vd := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, vai]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def vhc (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem vcq {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vak, ve0]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (ve3 h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, vv vd av (beh W i))
    (g : Gate) (hg : vhc g) :
    ∃ z, (vv vd av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM vd a b) ∨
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
    · refine ⟨vd, Or.inl (Or.inr (Or.inl rfl)), vcq hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), vcq hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨vd, Or.inl (Or.inr (Or.inl rfl)), vcq hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), vcq hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vak, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), vcq hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vak, GateOp.eval], hi i r⟩
    · refine ⟨vd ^^^ beh W i, ?_, vcq hl hN _ _ ?_⟩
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
    · refine ⟨beh W i &&& beh W j, ?_, vcq hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = vd
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, vf7 (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, vf7 (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vak, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, vcq hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = vd
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, vhp (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, vhp (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vak, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨vd ^^^ beh W i, ?_, vcq hl hN _ _ ?_⟩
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
def ve4 (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs : List Gate) :
    ∀ W, ve4 gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [ve4]
  | cons g gs ih => intro W; show ve4 gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, vhc g)
    (ht0 : vf ≠ 0) (ht1 : vf ≠ vd) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, vv vd av (beh W i)) → ∀ o, beh (ve4 gs W) o = vf →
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
    · have hinv' : ∀ i, vv vd av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [vha hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, vv vd (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vha hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, vv vd (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [vha hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len : vdw.length = NM := by decide +kernel
lemma vic : ∀ w ∈ vdw, w.length = 12 := by decide +kernel
lemma vci : vf ≠ 0 ∧ vf ≠ vd ∧ vf &&& vd = vf := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh vdw i
    Nat.beq x 0 || Nat.beq x vd || (vbd.map (fun u => Nat.land u vd)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (vhk.map (fun p => (15787934791 : ℕ).testBit (6 * p.1.val + p.2.val))) = vf := by decide +kernel
def va1 (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem swapGateWord_bit (i j w k : Nat) :
    (va1 i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [va1]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [va1, if_pos h] using h
    · simp only [va1, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [va1, if_pos h] using h.symm
    · simp only [va1, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold va1
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def vk : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => va1 i j (vk xs w)
def vcs : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (vcs xs)
theorem va4 (xs : List (Nat × Nat)) (w k : Nat) :
    (vk xs w).testBit k = w.testBit (vcs xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (vk xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (vcs xs).surjective k
  simpa only [va4] using congrArg (fun z : Nat => z.testBit j) eq
theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    vk xs (a &&& b) = vk xs a &&& vk xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [va4, Nat.testBit_land]
theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    vk xs (a ||| b) = vk xs a ||| vk xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [va4, Nat.testBit_lor]
theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    vk xs (a ^^^ b) = vk xs a ^^^ vk xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [va4, Nat.testBit_xor]
theorem permGateWord_zero (xs : List (Nat × Nat)) : vk xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [va4]
theorem vce (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    vbp (bopM m) (uopM m) g k s →
    vbp (bopM (vk xs m)) (uopM (vk xs m))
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
  ¬ vbp (bopM M) (uopM M) (vf &&& M) k (avMA M A)
def vcd : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: vcd xs (am / 2) else vcd xs (am / 2)
def inpA (am : ℕ) : List ℕ := vcd vbd am
theorem subRefuteFrom_all {M k : ℕ} (h : vbw M k) : vm M vbd k := h
theorem subRefute_of_all {M k : ℕ} (h : vm M vbd k) : vbw M k := h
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
theorem maskList_sub (L : List ℕ) : ∀ (am a : ℕ), a ∈ vcd L am → a ∈ L := by
  induction L with
  | nil => intro am a ha; simp [vcd] at ha
  | cons x xs ih =>
    intro am a ha
    simp only [vcd] at ha
    split_ifs at ha
    · rcases List.mem_cons.mp ha with rfl | h'
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
    · exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem subRefuteFrom_of_full (am : ℕ) {M k : ℕ} (h : vbw M k) : vm M (inpA am) k :=
  vb9 (fun a ha => maskList_sub vbd am a ha) h
theorem ball_full (am : ℕ) {lanes : List (ℕ × ℕ)} (h : ∀ p ∈ lanes, vbw p.1 (p.2 - 1)) :
    ∀ p ∈ lanes, vm p.1 (inpA am) (p.2 - 1) :=
  fun p hp => subRefuteFrom_of_full am (h p hp)
def vbo (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vbj (bopM M) (uopM M) (vf &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : vbo M A K []) :
    vm M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vdk hb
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
def vdp (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def var (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := vas M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (va8 raw []).map (mkW pairs lanes)
def vc6 (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vas M target (List.range NM)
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
  inpw.all (vdy M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem transportA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : vk xs M = M')
    (hT : vk xs (vf &&& M) = vf &&& M')
    (hA : (avMA M A).image (vk xs) = avMA M' A')
    (h : vm M' A' k) : vm M A k := by
  intro hb
  have hb' := vce xs M (vf &&& M) k (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'
def vd8 (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vas M target (List.range NM)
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
    vc6 M target ngoal m60 guard binit K lanes inpw A =
      (vd8 M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vdy M (vas M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vc3 : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ va8 xs acc ↔ y ∈ xs ∨ y ∈ acc := by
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
theorem vch : ∀ (xs acc : List ℕ), acc.Nodup → (va8 xs acc).Nodup := by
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
theorem vcm (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (var M target lanes A).map W.tt =
      va8 ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _
theorem vfs {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    vdy M pairs lanes (mkW pairs lanes y) = true := by
  have e : vdy M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (vax y lanes) (vax y lanes) && Nat.beq (vay y lanes) (vay y lanes) &&
      Nat.beq (Nat.lor (vax y lanes) (vay y lanes))
        (Nat.lor (vax y lanes) (vay y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]
theorem vbt {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ var M target lanes A) :
    ∃ x ∈ A, w = mkW (vas M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [var, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (vc3 _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩
theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : vd8 M target ngoal m60 guard binit K lanes = true) :
    vc6 M target ngoal m60 guard binit K lanes (var M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vcm]; exact vch _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vbt hw
    exact vfs (by rw [v3, v3, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((var M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vcm]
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
    obtain ⟨x, hx, rfl, _, _⟩ := vbt hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl
theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : vm M A K) :
    vbo M A K req := by
  intro zs S hle hS _ hpor
  exact h (vbk (vb3 (vcc (vq hpor)) hle) hS)

def vgc : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, h =>
    if Nat.beq (Nat.mod h 4096) 0 then []
    else (Nat.div (Nat.sub (Nat.mod h 4096) 1) 64, Nat.mod (Nat.sub (Nat.mod h 4096) 1) 64) :: vgc n (Nat.div h 4096)
abbrev vhr (h : ℕ) : List (ℕ × ℕ) := vgc 96 h

def vkd (xs : List (ℕ × ℕ)) (M M' : ℕ) (A A' : List ℕ) : Bool :=
  Nat.beq (vk xs M) M' &&
  Nat.beq (vk xs (Nat.land vf M)) (Nat.land vf M') &&
  decide ((avMA M A).image (vk xs) = avMA M' A')
theorem transportP (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (h : vkd xs M M' A A' = true) (hs : vm M' A' k) : vm M A k := by
  unfold vkd at h
  simp only [Bool.and_eq_true, Nat.beq_eq, v3, decide_eq_true_eq] at h
  exact transportA xs h.1.1 h.1.2 h.2 hs

theorem andL {a b : Bool} (h : (a && b) = true) : a = true := (Bool.and_eq_true a b).mp h |>.1
theorem andR {a b : Bool} (h : (a && b) = true) : b = true := (Bool.and_eq_true a b).mp h |>.2

theorem weakA {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (hs : vm M A' k) : vm M A k := subRefuteFrom_mono h hs

theorem expandR (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !vby target s.ws) = true)
    (h2 : (L.flatMap (vea cell m60 guard (k + 2))).all
      (fun (s : St) => !vdb cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !vdb cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true :=
  expand_refute cell target ngoal m60 guard k L h1 h2
theorem rootFree_reqMono {M K : ℕ} {A req req' : List ℕ} (h : req.all (fun r => req'.contains r) = true)
    (h1 : vbo M A K req) : vbo M A K req' :=
  fun zs S hle hS hreq hpor =>
    h1 zs S hle hS (fun r hr => hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp h r hr))) hpor
theorem vbz : ∀ (L : List ℕ) (am : ℕ), (vcd L am).Sublist L
  | [], _ => List.Sublist.slnil
  | x :: xs, am => by
    simp only [vcd]
    split_ifs
    · exact (vbz xs (am / 2)).cons₂ x
    · exact (vbz xs (am / 2)).cons x
lemma inpAll_cell_nodup : (vbd.map (· &&& vd)).Nodup := by decide +kernel
def vib (Ms Ks K : ℕ) (A : List ℕ) : Bool :=
  Nat.beq (Nat.land Ms vd) Ms && !Nat.beq (Nat.land vf Ms) 0 &&
  !Nat.beq (Nat.land vf Ms) Ms &&
  Nat.ble K ((A.filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks)
theorem va6 {Ms Ks K m : ℕ} (h : vib Ms Ks K (inpA m) = true) (hL : vm Ms (inpA m) Ks) :
    vbo vd (inpA m) K (inpA m) := by
  unfold vib at h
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
  obtain ⟨mc, hmc, hb⟩ := vao (M := vd) (M' := Ms)
    (target := vf &&& vd) hsub (by rw [hcm]; exact ht0) (by rw [hcm]; exact ht1)
    zs S (avMA Ms (inpA m)) htr hinv
  have hcard : ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length ≤
      (S.filter (fun w => vh Ms w = true)).card := by
    have hsl : (((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).map
        (· &&& vd)).Sublist (vbd.map (· &&& vd)) :=
      (List.filter_sublist.trans (vbz vbd m)).map _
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
  have hb2 := vb3 hb hmcK
  rw [hcm] at hb2
  exact hL hb2
theorem rootFree_roots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : vc6 M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vm p.1 A (p.2 - 1))
    (hR : ∀ l ∈ inpw.sublists.filter (fun l => vdp M req l && vbb m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K →
        ¬ vbj (bopM M) (uopM M) (vf &&& M) 0 zs (l.map W.tt).toFinset) :
    vbo M A K req := by
  unfold vc6 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, v3, veh,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vas M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcu M target (List.range NM)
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
    vd9 (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have htr' := vq hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := vae htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbu K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := veb hwf_l (by omega)
  have hsub_bi := vj lanes.length (v4 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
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
      have h1 := vaf hpairs hwf_l htr'
      rw [hl, vbx] at h1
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
          simp only [pairs, vas, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : vbb m60 guard binit K l = true := by
    unfold vbb
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, v3]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact vaf hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vat hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vbg hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vdp M req l = true := by
    simp only [vdp, List.all_eq_true, v3, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vdp M req l && vbb m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  rw [ht_eq] at hpor'
  exact hR l hl_root zs hzs_le hpor'
def m60F : ℕ := 2 ^ (vas vd vf (List.range NM)).length - 1
theorem coverTop {K : ℕ} {masks : List ℕ}
    (hcov : (vd8 vd vf (Nat.xor vd vf) m60F 0 0 K [] &&
      (((var vd vf [] vbd).sublists.filter (vbb m60F 0 0 K)).map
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
      (((var vd vf [] vbd).sublists.filter (vbb m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))) :=
    List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl'.1, hok⟩, rfl⟩
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ hmem)
  have e : l.map W.tt = (inpA m).map (· &&& vd) := beq_iff_eq.mp he
  refine every m hm zs _ hzs ?_ ?_ hpor
  · intro x hx
    rw [List.mem_toFinset] at hx
    have hx' := hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, _, hwy, h0, h1⟩ := vbt (hlsub.subset hw)
    have htt : w.tt = y &&& vd := by rw [hwy]; rfl
    rw [e] at hx'
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx', ?_, ?_⟩
    · rw [htt]; intro hz; rw [v3, hz] at h0; exact absurd h0 (by decide)
    · rw [htt]; intro hz; rw [v3, hz] at h1; simp at h1
  · intro r hr
    rw [List.mem_toFinset, e]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
abbrev bank (m a k:Nat):=vm m (inpA a) k
abbrev root (a:Nat):=vbo vd (inpA a) 14 (inpA a)
def vhn : List Nat := [2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈vhn,root a):vbw vd 14 :=
 subRefute_of_all (coverTop (masks:=vhn) (by decide +kernel) ha)
theorem refute_core (main_refute:vbw vd 14) (C : Circuit) (hF : ∀ g ∈ C.gates, vhc g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (15787934791 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, vv vd (avM vd) (beh vdw i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh vdw i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh vdw i = vd
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond vic (Nat.le_of_not_lt h))
  have hfin : beh (ve4 C.gates vdw) C.output = vf := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold vdw; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := vb3 (to_buildM C.gates hF vci.1 vci.2.1 12 vdw (avM vd) vic hX_len hinv C.output hfin) hs
  rw [← vci.2.2] at hb
  exact main_refute hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (main_refute:vbw vd 14) (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (15787934791 : ℕ).testBit (6 * u.val + v.val)) C) : 15 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125448__k15_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125448__k15_aux
namespace PEqualNP.Outside.V_meta_125448__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma ext_gate {M E : Nat} (sub:M &&& E=M) {a:Finset Nat} {z:Nat}
    (h: vgb (bopM M) (uopM M) a z) (f:Nat → Nat)
    (ok:∀x∈a,f x &&& M=x) :
    ∃ w, w &&& M=z ∧ vgb (bopM E) (uopM E) (a.image f) w := by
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
        ∃ w,w &&& M=z ∧ vgb (bopM E) (uopM E) (({x,y}:Finset Nat).image f) w :=
      ⟨w,hw,Or.inl ⟨f x,f y,diff,by simp,Finset.mem_filter.mpr
         ⟨by simpa only [Finset.mem_insert,Finset.mem_singleton] using hh,nonflat w hw nf⟩⟩⟩
    rcases hm with h1|h2
    · exact go _ (by rw [v0,hx,hy,h1]) (Or.inl rfl)
    · exact go _ (by rw [v8,hx,hy,h2]) (Or.inr rfl)
  · have hx:=ok x (by simp)
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    have hw:(E ^^^ f x) &&& M=z:=by rw [vbm sub,hx,Finset.mem_singleton.mp hm]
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
def Y (j:Nat):Nat:=15787934791+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& vd=vf) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [vf6,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=15787934791 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=15787934791+68719476736*j
  have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
  have hb:=Nat.mod_lt y (show 0<68719476736*2^d by positivity)
  refine ⟨y%(68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
section
variable {Q:Nat}
def vw (Q:Nat) (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbp (bopM M) (uopM M) (Q &&& M) k (avMA M A)
def vdv (Q:Nat) (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ vbj (bopM M) (uopM M) (Q &&& M) 0 zs S
theorem vbc {M K : ℕ} {A : List ℕ} (h : vdv Q M A K []) :
    vw Q M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vdk hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def va7 (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vas M target (List.range NM)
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
  inpw.all (vdy M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_rootFreeV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : va7 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vw Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vdp M req l && vbb m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdb M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vdv Q M A K req := by
  unfold va7 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, v3, veh,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vas M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcu M target (List.range NM)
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
    vd9 (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have htr' := vq hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := vae htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbu K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := veb hwf_l (by omega)
  have hsub_bi := vj lanes.length (v4 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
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
      have h1 := vaf hpairs hwf_l htr'
      rw [hl, vbx] at h1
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
          simp only [pairs, vas, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : vbb m60 guard binit K l = true := by
    unfold vbb
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, v3]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact vaf hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vat hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vbg hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vdp M req l = true := by
    simp only [vdp, List.all_eq_true, v3, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vdp M req l && vbb m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vdb M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem vcl (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => vdp M [] l && p l) = L.filter p := by
  have h : (fun l => vdp M [] l && p l) = p := by
    funext l; simp [vdp]
  rw [h]
theorem prove_submatAV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : va7 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vw Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (vbb m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdb M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vw Q M A K := by
  refine vbc (prove_rootFreeV (req := []) hchk hL ?_)
  rw [vcl]; exact hRoots
def vbs (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vas M target (List.range NM)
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
    va7 Q M target ngoal m60 guard binit K lanes inpw A =
      (vbs Q M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vdy M (vas M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vcg {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : vbs Q M target ngoal m60 guard binit K lanes = true) :
    va7 Q M target ngoal m60 guard binit K lanes (var M target lanes A) A = true := by
  rw [checkNodeA_eqSV, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vcm]; exact vch _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vbt hw
    exact vfs (by rw [v3, v3, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((var M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vcm]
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
    obtain ⟨x, hx, rfl, _, _⟩ := vbt hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem va {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : vbs Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vw Q p.1 A (p.2 - 1))
    (hRoots : (((var M target lanes A).sublists.filter (vbb m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdb M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vw Q M A K :=
  prove_submatAV (vcg hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125448__k15_aux
namespace PEqualNP.Outside.V_meta_125448__k15_aux
abbrev V (M T : Nat) (A:List Nat) (k:Nat) :=
 ¬vbp (bopM M) (uopM M) T k (avMA M A)
def vt (code M M' T T':Nat) (A A':List Nat):Bool :=
 let f:=vk (vhr code)
 f M == M' && f T == T' && decide ((avMA M A).image f = avMA M' A')
lemma vtr (code:Nat) {M M' T T' k:Nat} {A A':List Nat} (h:vt code M M' T T' A A'=true)
   (l:V M' T' A' k):V M T A k:=by
 simp only [vt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
 intro hb
 have t:=vce (vhr code) M T k (avMA M A) hb
 rw [h.1.1,h.1.2,h.2] at t
 exact l t
def Cut (d j:Nat) (U:List Nat):Prop :=
 ∀ y zs,y &&& Ext d=Y j → zs.length≤14 →
 ¬vp (bopM (Ext d)) (uopM (Ext d)) y zs U.toFinset
def vka (d j m k:Nat) (U:List Nat):Bool:=
 (m &&& Ext d == m) && (Y j &&& m != 0) && (Y j &&& m != m) &&
 decide (14≤k+(U.toFinset.filter (fun w=>vh m w=true)).card)
lemma vcut {d j m k:Nat} {U:List Nat} (h:vka d j m k U=true) (l:V m (Y j &&& m) U k):Cut d j U:=by
 simp only [vka,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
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
 obtain ⟨n,hn,hb⟩:=vao sub (by rw [eq];exact h0) (by rw [eq];exact h1) zs _ _ tr hinv
 rw [eq] at hb
 exact l (vb3 hb (by omega))
lemma vau (a d:Nat) (U:List Nat) (f:Nat → Nat)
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
end PEqualNP.Outside.V_meta_125448__k15_aux
namespace PEqualNP.Outside.V_meta_125448__k15_aux
abbrev vd7:=Nat × Nat × List Nat
def vih (M T:Nat) (b:vd7):Prop:=
 b.1 &&& M=b.1 ∧ T &&& b.1≠0 ∧ T &&& b.1≠b.1 ∧ vw T b.1 b.2.2 b.2.1
def vhe (M T:Nat) (b:vd7):Bool:=
 let m:=b.1
 let t:=T &&& m
 let k:=b.2.1
 let q:=2^(vas m t (List.range NM)).length-1
 (m &&& M == m) && (t != 0) && (t != m) && vbs T m t (m ^^^ t) q 0 0 k [] &&
 (((var m t [] b.2.2).sublists.filter (vbb q 0 0 k)).map
   (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))).all (fun (s:St)=> !vdb m t (m ^^^ t) q 0 k s.ls s.pz s.ws)
lemma verifiedB {M T} {b:vd7} (h:vhe M T b=true):vih M T b:=by
 simp only [vhe,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
 obtain ⟨⟨⟨⟨hs,h0⟩,h1⟩,hk⟩,hv⟩:=h
 exact ⟨hs,h0,h1,va hk vc hv⟩
def evB (b:vd7) (k:Nat) (ws:List W):Bool:=
 let words:=ws.map W.tt
 (Nat.ble k (b.2.1+(words.filter (vh b.1)).length)) &&
 words.all (fun x=>vh b.1 x || b.2.2.contains (x &&& b.1))
def Safe (M T:Nat) (f:Nat → List W → Bool):Prop:=
 ∀ k ws zs,(ws.map W.tt).Nodup → vp (bopM M) (uopM M) T zs (ws.map W.tt).toFinset →
 zs.length≤k → f k ws=false
lemma vke {M T} {b:vd7} (h:vih M T b):Safe M T (evB b):=by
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
  obtain ⟨n,hn,hv⟩:=vao hs h0 h1 zs xs.toFinset _ tr inv
  rw [cnt] at hn
  exact hb (vb3 hv (by omega))
inductive va2 where
| leaf : vd7 → va2
| branch : Nat → va2 → va2 → va2
def vaq (M T:Nat):va2 → Bool
| .leaf b => vhe M T b
| .branch _ l r => vaq M T l && vaq M T r
def vhd (x:Nat):va2 → vd7
| .leaf b => b
| .branch n l r => if x < Nat.shiftLeft 1 n then vhd x l else vhd x r
lemma vho {M T} (t:va2) (x:Nat) (h:vaq M T t=true):vih M T (vhd x t):=by
 induction t with
 | leaf b=>exact verifiedB h
 | branch a l r il ir =>
  simp only [vaq,Bool.and_eq_true] at h
  simp only [vhd];split
  · exact il h.1
  · exact ir h.2
def vig (t:va2) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=> if x=0 then false else evB (vhd x t) k ws
lemma safePick {M T} {t:va2} (key:Nat → List W → Nat) (h:vaq M T t=true):
 Safe M T (vig t key):=by
 intro k ws zs nd tr hl
 unfold vig
 rw [vei]
 split
 · rfl
 · exact vke (vho t _ h) k ws zs nd tr hl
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
def vie : va2 → List vd7
 | .leaf x => [x]
 | .branch _ a b => vie a ++ vie b
def vf8 (f: vd7 → Nat) (l:List vd7):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 40)) l
def marker (t:va2):Nat → List W → Nat:=
 let a:=vie t
 let col:=fun (i:Nat)=>vf8 (fun b=>b.2.2.getD i 0) a
 stT (vf8 (fun _=>1) a) fun rep=>
 stT (vf8 Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>
 stT (vf8 (fun b=>b.2.1) a) fun k=>packedB rep m p q r s k
def vdr (f:Nat → List W → Bool) (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vby target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vb0 target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vc4 cell target ngoal ws)
            (fun k2 _ ls pz ws => Bool.rec (motive:=fun _=>Bool) (vfy cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws) false (f (k2+3) ws))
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
      vdr f M target (M ^^^ target) (2 ^ pairs.length - 1) (vi lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vap hnd hpor
    simp [vdr, vc8, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vb1 hnd (vq hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vcw hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vq hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change Bool.rec (motive:=fun _=>Bool) (vfy M target (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)
          (vdr f M target (M ^^^ target) (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)) ls pz ws) false (f (k+3) ws) = true
        rw [safe _ _ _ hnd (vq hpor) hle]
        dsimp only
        have hst := vex M target (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)
          (vdr f M target (M ^^^ target) (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vc8, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := vft hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
section
variable {Q:Nat}
theorem vcv {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : va7 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vw Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vdp M req l && vbb m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdr f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vdv Q M A K req := by
  unfold va7 at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, v3, veh,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vas M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcu M target (List.range NM)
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
    vd9 (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have htr' := vq hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := vae htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbu K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := veb hwf_l (by omega)
  have hsub_bi := vj lanes.length (v4 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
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
      have h1 := vaf hpairs hwf_l htr'
      rw [hl, vbx] at h1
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
          simp only [pairs, vas, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : vbb m60 guard binit K l = true := by
    unfold vbb
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, v3]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact vaf hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vat hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact vbg hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vdp M req l = true := by
    simp only [vdp, List.all_eq_true, v3, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vdp M req l && vbb m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := vetoF_complete (avM_fn := fun M' => avMA M' A) safe ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vdr f M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submatAVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : va7 Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vw Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (vbb m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdr f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vw Q M A K := by
  refine vbc (vcv (req := []) safe hchk hL ?_)
  rw [vcl]; exact hRoots
theorem vg {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vbs Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vw Q p.1 A (p.2 - 1))
    (hRoots : (((var M target lanes A).sublists.filter (vbb m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdr f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vw Q M A K :=
  prove_submatAVX safe (vcg hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125448__k15_aux
namespace PEqualNP.Outside.V_meta_125448__k15_aux
section
variable {Q:Nat}
theorem prove_rootFreeExactVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vbs Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vw Q p.1 A (p.2 - 1))
    (hOne : (!vbb m60 guard binit K (var M target lanes A) ||
      !vdr f M target ngoal m60 guard K 0 (Nat.sub binit (sumC (var M target lanes A))) (var M target lanes A)) = true) :
    vdv Q M A K A := by
  apply vcv safe (vcg hchk) hL
  rw [List.all_eq_true]
  intro s hs
  obtain ⟨l, hl_filt, rfl⟩ := List.mem_map.mp hs
  obtain ⟨hl_sub, hl_cond⟩ := List.mem_filter.mp hl_filt
  have hl_s : l.Sublist (var M target lanes A) := List.mem_sublists.mp hl_sub
  obtain ⟨hreq, hok⟩ := Bool.and_eq_true _ _ |>.mp hl_cond
  have hsub_len : (var M target lanes A).length ≤ l.length := by
    have hnd : ((var M target lanes A).map W.tt).Nodup := by
      rw [vcm]; exact vch _ _ List.nodup_nil
    have hfs : ((var M target lanes A).map W.tt).toFinset ⊆ (l.map W.tt).toFinset := by
      intro tt htt
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp htt)
      obtain ⟨x, hx, hxe, _, _⟩ := vbt hw
      have hmem := List.contains_iff_mem.mp (List.all_eq_true.mp hreq x hx)
      subst hxe
      simpa [mkW, v3] using List.mem_toFinset.mpr hmem
    have hc := Finset.card_le_card hfs
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at hc
    have h2 : (l.map W.tt).toFinset.card ≤ l.length := by
      simpa [List.length_map] using List.toFinset_card_le (l.map W.tt)
    omega
  have hleq : l = var M target lanes A := hl_s.eq_of_length (Nat.le_antisymm hl_s.length_le hsub_len)
  subst hleq
  simpa [hok] using hOne
end
def vew (x:Nat):List Nat → Bool :=
 List.rec (motive:=fun _=>Bool) false (fun y _ tail=> Bool.rec (motive:=fun _=>Bool) tail true (Nat.beq x y))
lemma allowedBeq (x:Nat) (ys:List Nat):vew x ys=ys.contains x:=by
 induction ys with
 | nil=>rfl
 | cons y t ih=>
   change Bool.rec (motive:=fun _=>Bool) (vew x t) true (Nat.beq x y)=_
   by_cases e:x=y
   · subst y; simp
   · have h:Nat.beq x y=false:=by cases hx:Nat.beq x y <;> simp_all [Nat.beq_eq]
     rw [h];simp [ih,e]
def scn (m:Nat) (pool:List Nat) (ws:List W):Nat → Bool :=
 List.rec (motive:=fun _=>Nat → Bool) (fun k=>Nat.beq k 0)
   (fun w _ ih k=> st (Nat.land w.tt m) fun x=>
      Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (ih k) (vew x pool))
        (ih (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m))) ws
lemma scn_ok (m:Nat) (pool:List Nat) (ws:List W):∀k,scn m pool ws k=true →
 k≤((ws.map W.tt).filter (vh m)).length ∧
 (ws.map W.tt).all (fun x=>vh m x || pool.contains (x &&& m))=true:=by
 induction ws with
 | nil=>intro k h;change Nat.beq k 0=true at h;simp [Nat.eq_of_beq_eq_true h]
 | cons w t ih=>
   intro k h
   change st (Nat.land w.tt m) (fun x=>Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (scn m pool t k) (vew x pool))
        (scn m pool t (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m)))=true at h
   rw [vei,v3] at h
   have hh:orB (Nat.beq (w.tt &&& m) 0) (Nat.beq (w.tt &&& m) m)=vh m w.tt:=by
     apply Bool.eq_iff_iff.mpr
     simp [vb8,vh]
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
def vd2 (t:va2) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=>Bool.rec (motive:=fun _=>Bool)
   (let b:=vhd x t;scn b.1 b.2.2 ws (Nat.sub k b.2.1)) false (Nat.beq x 0)
lemma v2 {M T} {t:va2} (key:Nat → List W → Nat) (h:vaq M T t=true):
 Safe M T (vd2 t key):=by
 intro k ws zs nd tr hl
 unfold vd2
 rw [vei]
 cases Nat.beq (key k ws) 0
 · let b:=vhd (key k ws) t
   change scn b.1 b.2.2 ws (k-b.2.1)=false
   cases hh:scn b.1 b.2.2 ws (k-b.2.1)
   · rfl
   · have hv:=scn_ok _ _ _ _ hh
     have he:evB b k ws=true:=by
       simp only [evB,Bool.and_eq_true,Nat.ble_eq]
       exact ⟨by omega,hv.2⟩
     have hg:=vke (vho t (key k ws) h) k ws zs nd tr hl
     rw [he] at hg;contradiction
 · rfl
def gword (rep mask p q r s t hi w:Nat):Nat:=
 stT (Nat.land mask (Nat.mul w rep)) fun v=>
 stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
 stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun a=>
 Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 39))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat a)))) 34)
def vhq (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def packed5 (rep mask p q r s t lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (vhq (gword rep mask p q r s t (Nat.shiftLeft rep 39)) ws))
def marker5 (t:va2):Nat → List W → Nat:=
 let a:=vie t
 let col:=fun (i:Nat)=>vf8 (fun b=>b.2.2.getD i 0) a
 stT (vf8 (fun _=>1) a) fun rep=>
 stT (vf8 Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (vf8 (fun b=>b.2.1) a) fun k=>packed5 rep m p q r s t k
end PEqualNP.Outside.V_meta_125448__k15_aux

namespace PEqualNP.Outside.V_meta_125448__k15_aux
abbrev vgA0 : List Nat := [15,240,3840,61440,69905,139810,279620]
abbrev vgA1 : List Nat := [15,240,3840,4369,8738,17476]
abbrev vgA2 : List Nat := [519,1080,2496,4169,8338,16676]
abbrev vgA3 : List Nat := [7,56,448,3584,4681,9362]
abbrev vgN4 : Nat := 1048575
abbrev vgN5 : Nat := 2181038208
abbrev vgN6 : Nat := 34359738367
abbrev vgN7 : Nat := 1090519104
abbrev vgN8 : Nat := 33562754
abbrev vgN9 : Nat := 33562626
abbrev vgNa : Nat := 16781377
abbrev vgNb : Nat := 537004064
abbrev vgNc : Nat := 10223616
abbrev vgNd : Nat := 34905131040
abbrev vgNe : Nat := 17448305664
abbrev vgNf : Nat := 2181038082
abbrev vdc : Nat := 9223372036854775807
abbrev vdd : Nat := 268502032
abbrev vde : Nat := 654311424
abbrev vdf : Nat := 4362076416
abbrev vdg : Nat := 41875931136
abbrev vdh : Nat := 184549376
abbrev vdi : Nat := 34896611328
abbrev vds : Nat := 68719476735
abbrev vdt : Nat := 4294967295
abbrev vdu : Nat := 12516335
abbrev vd5 : Nat := 2181038210
abbrev vd6 : Nat := 2147491970
abbrev vee : Nat := 1152921504606846975
abbrev vej : Nat := 1090519041
abbrev vek : Nat := 2181562370
abbrev vel : Nat := 18446744073709551615
abbrev vem : Nat := 167772160
abbrev ven : Nat := 16515072
abbrev veo : Nat := 1056964608
abbrev vep : Nat := 67645734912
abbrev veq : Nat := 1090785345
abbrev ver : Nat := 2181570690
abbrev ves : Nat := 4363141380
abbrev vet : Nat := 8726282760
abbrev veu : Nat := 17452565520
abbrev vev : Nat := 68719476799
abbrev ve7 : Nat := 33554434
abbrev ve8 : Nat := 704643072
abbrev ve9 : Nat := 134250504
abbrev vfc : Nat := 1090519105
abbrev vfd : Nat := 2147483778
abbrev vfe : Nat := 855638016
abbrev vff : Nat := 2181570562
abbrev vfg : Nat := 72057594037927935
abbrev vfh : Nat := 117440512
abbrev vfi : Nat := 654473703
abbrev vfj : Nat := 620773447
abbrev vfk : Nat := 136347656
abbrev vfl : Nat := 8589967880
abbrev vfm : Nat := 1073745985
abbrev vfn : Nat := 69810262081
abbrev vfo : Nat := 1134416758816
abbrev vfp : Nat := 137438957504
abbrev vfq : Nat := 1167157362688
abbrev vfz : Nat := 18014398509481983
abbrev vf0 : Nat := 620774471
abbrev vf1 : Nat := 620773383
abbrev vf2 : Nat := 939524096
abbrev vf3 : Nat := 134251016
abbrev vf4 : Nat := 973078528
abbrev vgs : Nat := 17448305680
abbrev vgt : Nat := 1073741889
abbrev vgu : Nat := 49392123904
abbrev vgv : Nat := 8724152840
abbrev vgw : Nat := 139620524162
abbrev vgx : Nat := 567208379408
abbrev vgy : Nat := 274878164992
abbrev vgz : Nat := 550812778496
abbrev vhh : Nat := 8589935112
abbrev vhi : Nat := 63250108032
abbrev vhj : Nat := 15032435718
abbrev vhy : Nat := 17179870224
abbrev vhz : Nat := 10737418307
abbrev vh0 : Nat := 11408507904
abbrev vh1 : Nat := 32212379550
abbrev vh2 : Nat := 10872160258
abbrev vh3 : Nat := 10871635970
abbrev vh4 : Nat := 17179935760
abbrev vh5 : Nat := 279241048324
abbrev vh6 : Nat := 283604189704
abbrev vh7 : Nat := 549772328960
abbrev vh8 : Nat := 274894422016
abbrev vil : Nat := 36028797018963967
abbrev vgFullK : Nat := 14
abbrev vec := Nat × Nat × Nat

def vgCutEntryCheck (d K : Nat) (A : List Nat) (b : vec) : Bool :=
  (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
    decide (K ≤ b.2.2 + (A.toFinset.filter (fun w => vh b.1 w = true)).card)

def vcz (d K : Nat) (A : List Nat) (L : List vec) : Bool :=
  L.all (vgCutEntryCheck d K A) &&
    (List.range (2^d)).all (fun j => L.any (fun b => Y j &&& b.1 == b.2.1))

lemma vac {d : Nat} {A : List Nat} {L : List vec}
    (checked : vcz d vgFullK A L = true)
    (pairs : ∀ b ∈ L, V b.1 b.2.1 A b.2.2) :
    ∀ j ∈ List.range (2^d), Cut d j A := by
  simp only [vcz,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at checked
  intro j hj
  obtain ⟨b,hb,eq⟩:=checked.2 j hj
  apply vcut (m := b.1) (k := b.2.2)
  · unfold vka
    rw [eq]
    exact checked.1 b hb
  · rw [eq]; exact pairs b hb

lemma v9 {α : Type} {xs : List α} {p : α → Bool} {n d : Nat}
    (h : ((xs.drop d).take n).all p = true)
    (suffix : (xs.drop (d+n)).all p = true) :
    (xs.drop d).all p = true := by
  rw [← List.take_append_drop n (xs.drop d),List.all_append,h,List.drop_drop,suffix]
  rfl

abbrev vgFreeRoots (M T K : Nat) (A : List Nat) (L : List (Nat × Nat)) :=
  let q := 2^(vas M T (List.range NM)).length-1
  let guard := vi L.length
  let init := v4 K L
  (((var M T L A).sublists.filter (vbb q guard init K)).map
    (fun ws => (⟨0,Nat.sub init (sumC ws),ws⟩ : St)))

abbrev ved (M bits guard K : Nat) (xs : List St) : List St :=
  xs.flatMap (vea M bits guard (K-1))

abbrev vgFreeDone (M T bits guard K : Nat) (s : St) : Bool :=
  !vdb M T (M^^^T) bits guard K s.ls s.pz s.ws

theorem vhb (f:Nat → List W → Bool) (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !vby target s.ws) = true)
    (h2 : (L.flatMap (vea cell m60 guard (k + 2))).all
      (fun (s : St) => !vdr f cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !vdr f cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !(Bool.rec (motive:=fun _=> Bool) (vfy cell target m60 guard (k + 2) (vdr f cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) false (f (k+3) s.ws)) = true
  cases f (k+3) s.ws
  swap; rfl
  change !vfy cell target m60 guard (k+2) (vdr f cell target ngoal m60 guard (k+2)) s.ls s.pz s.ws=true
  rw [vex]
  have hng : vby target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (vea cell m60 guard (k + 2) s).any (fun c => vdr f cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (vea cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
abbrev vda (f : Nat → List W → Bool) (M T bits guard K : Nat) (s : St) :=
  !vdr f M T (M^^^T) bits guard K s.ls s.pz s.ws
def vey (f : vd7 → Nat) (entries : List vd7) : Nat :=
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
      (vhq (vgGrade31 rep mask p q r s t (Nat.shiftLeft rep 30)) ws))

def vd4 (tree : va2) : Nat → List W → Nat :=
  let a := vie tree
  let col := fun i => vey (fun b => b.2.2.getD i 0) a
  stT (vey (fun _ => 1) a) fun rep =>
  stT (vey Prod.fst a) fun mask =>
  stT (col 0) fun p => stT (col 1) fun q => stT (col 2) fun r =>
  stT (col 3) fun s => stT (col 4) fun t =>
  stT (vey (fun e => e.2.1) a) (vgPacked31 rep mask p q r s t)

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

def vgr (pitch i : Nat) (d : vo) : vd7 :=
  vx (fun _ m a b c e g k =>
    let read := fun x => (Nat.shiftRight x (pitch*i)) &&& (Nat.shiftLeft 1 pitch - 1)
    (read m, read k, [read a, read b, read c, read e, read g].filter (· != 0))) d

def vck (pitch : Nat) (d : vo) : Nat → Nat → Nat → va2
  | 0, l, _ => .leaf (vgr pitch l d)
  | k+1, l, r =>
    if r ≤ l+1 then .leaf (vgr pitch l d)
    else
      let mid := (l+r)/2
      .branch (pitch*mid) (vck pitch d k l mid) (vck pitch d k mid r)

abbrev vu (pitch count height : Nat) (d : vo) :=
  vck pitch d height 0 count

lemma vgStock {m t k : Nat} {a b : List Nat}
    (sub : avMA m a ⊆ avMA m b) (h : V m t b k) : V m t a k := by
  intro trace
  exact h (vbk trace sub)
lemma vb (code : Nat) {m t m' t' k : Nat} {a b : List Nat}
    (h : V m' t' b k) (p : vt code m m' t t' a b = true) : V m t a k :=
  vtr code p h
lemma vl {m t k : Nat} {a b : List Nat}
    (h : decide (avMA m a ⊆ avMA m b) = true) (p : V m t b k) : V m t a k :=
  vgStock (of_decide_eq_true h) p
lemma vad (Q m t : Nat) {k : Nat} {a : List Nat}
    (h : V m t a k)
    (e : t = Q &&& m := by decide +kernel) : V m (Q &&& m) a k :=
  e ▸ h
lemma vgU0 : V 54525955200 2684355584 [3200,838860800,vgN5,vgNe] 7 := va (Q:=2684355584) (M:=54525955200) (A:=[3200,838860800,vgN5,vgNe]) (K:=7) (target:=2684355584) (ngoal:=51841599616) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU1 : V 38168168675 2701131843 [35,2240,587202560,vfc,vd5] 7 := va (Q:=2701131843) (M:=38168168675) (A:=[35,2240,587202560,vfc,vd5]) (K:=7) (target:=2701131843) (ngoal:=35467036832) (m60:=vds) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU2 : V 38168168640 2701131840 [2240,587202560,vgN7,vgN5] 6 := va (Q:=2701131840) (M:=38168168640) (A:=[2240,587202560,vgN7,vgN5]) (K:=6) (target:=2701131840) (ngoal:=35467036800) (m60:=vgN4) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU3 : V 53435436145 553649217 [49,3136,822083584,vfc,vgs] 6 := va (Q:=553649217) (M:=53435436145) (A:=[49,3136,822083584,vfc,vgs]) (K:=6) (target:=553649217) (ngoal:=52881786928) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU4 : V 54760836339 2147484739 [51,3264,vgt,vfd,vhy] 6 := va (Q:=2147484739) (M:=54760836339) (A:=[51,3264,vgt,vfd,vhy]) (K:=6) (target:=2147484739) (ngoal:=52613351600) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU5 : V 55616471091 2701131779 [51,vfe,vej,vgNf,17448304656] 6 := va (Q:=2701131779) (M:=55616471091) (A:=[51,vfe,vej,vgNf,17448304656]) (K:=6) (target:=2701131779) (ngoal:=52915339312) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU6 : V 38168166435 2701131779 [35,587202560,vej,vgNf] 5 := va (Q:=2701131779) (M:=38168166435) (A:=[35,587202560,vej,vgNf]) (K:=5) (target:=2701131779) (ngoal:=35467034656) (m60:=vgN4) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU7 : V 55616474304 2701132864 [3264,vfe,vgN7,vgN5,vgNe] 8 := va (Q:=2701132864) (M:=55616474304) (A:=[3264,vfe,vgN7,vgN5,vgNe]) (K:=8) (target:=2701132864) (ngoal:=52915341440) (m60:=vgN6) (guard:=32) (binit:=32) (lanes:=[(54525955200,8)]) (by decide +kernel) (bc (vl rfl vgU0) vc) (by decide +kernel)
def vik : vo := (0x800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001,0x600000603300003300044000044cf3000cc006180000033000033008a2000022cb200000065900064031c40031c40440000448e300002345100000022880000019800019e6000000492660000679a38c00238d1800011c68e3000023638800638b1c40031c51c6000046480000480659000640030c00000c046000046030000c004600004600000001248900000900030000c0045100000003000003000440000440c3000000,0x600000003300040000040000000cc000180000000000033000220000000320000000000006400000003100000000044023000000041000000008800000000000198000000041000000001980000023000000000460000000230000000188000003100046000000000000480000000640000000000c002000002000000c0000000046000000002080000009000100004000110000000000000300004000004003000000,0x20000020020000020004400000007300004002080000003000003000a200000241000000001900000000c40000000040000040630000014400000002080000000080000082000000480000000660008c00000000000118002300000000000062000c4000000082000002400000400019000000000c00000000400000401000040004000004000000012001000001000300000000410000000200000200044000000082000000,0x3000003000000000000820000800000000001200001200820000022c3000000004100004001c4000104000000000082000002000000000000000000010000010400000000002000002081040001040800000820630000010188000000104000104104000004000000000041000040020800000804600000000000000006000006000000000000000000000000000000000000000000000000000000000000000000,0x12000012000000000000b3000080000000000000000000000000000000000000005900064010400010c40000000000820000230000000000000000000800000866000000000040000041020800020810000118408200000202080002090400010c4104000046000000000208000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x410000400000000000000000000000000000000000000020800020000000000000000000000000000000000000000000000000000000000000000000200000208020800028c0000000000000000002080002080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1800000001400000000600000000700000000180000000180000000080000000050000000030000000018000000006000000005000000001800000000c00000000c000000003000000003000000001c000000008000000005000000003000000001800000000a0000000030000000038000000010000000008000000003000000002000000000c000000006000000003000000001800000000c000000006000000003)
def vgKey8 : Nat → List W → Nat := vx (vr 36) vik
def vgTree8 : va2 := vu 37 36 6 vik
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK8 : vaq 55616474355 2701132867 vgTree8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU8 : V 55616474355 2701132867 [51,3264,vfe,vfc,vd5,vgs] 10 := vg (Q:=2701132867) (M:=55616474355) (A:=[51,3264,vfe,vfc,vd5,vgs]) (K:=10) (target:=2701132867) (ngoal:=52915341488) (m60:=vdc) (guard:=142971416741920) (binit:=147647613515938) (lanes:=[(54525955200,8),(38168168675,8),(38168168640,7),(53435436145,7),(54760836339,7),(55616471091,7),(38168166435,6),(55616474304,9)]) (v2 vgKey8 vgTreeOK8) (by decide +kernel) (bc (vl rfl vgU0) (bc (vl rfl vgU1) (bc (vl rfl vgU2) (bc (vl rfl vgU3) (bc (vl rfl vgU4) (bc (vl rfl vgU5) (bc (vl rfl vgU6) (bc (vl rfl vgU7) vc)))))))) (by decide +kernel)
lemma vgU9 : V 11814044363 10737942595 [11,704,2883584,1074004033,2148008066] 8 := va (Q:=10737942595) (M:=11814044363) (A:=[11,704,2883584,1074004033,2148008066]) (K:=8) (target:=10737942595) (ngoal:=1076101768) (m60:=vds) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkh : V 45801971754 11408539650 [42,172032,2181046274,8724185096,45097156608] 8 := vb 0x1c0470c814a05e0e43533d445665f020062 vgU9 rfl
set_option maxRecDepth 10000 in
lemma vgU13 : V 50164064302 15770632198 [46,188416,vgu,2181046274,4362092548,8724185096] 9 := va (Q:=15770632198) (M:=50164064302) (A:=[46,188416,vgu,2181046274,4362092548,8724185096]) (K:=9) (target:=15770632198) (ngoal:=34393432104) (m60:=vee) (guard:=32) (binit:=32) (lanes:=[(45801971754,9)]) (by decide +kernel) (bc (vl rfl vkh) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU14 : V 45812981802 11409063938 [42,172032,11010048,45097156608,vff,8726282248] 9 := va (Q:=11409063938) (M:=45812981802) (A:=[42,172032,11010048,45097156608,vff,8726282248]) (K:=9) (target:=11409063938) (ngoal:=34403917864) (m60:=vfg) (guard:=32) (binit:=32) (lanes:=[(45801971754,9)]) (by decide +kernel) (bc (vl rfl vkh) vc) (by decide +kernel)
lemma vgU15 : V 50163875886 15770583046 [46,vgu,vgNf,4362076164,8724152328] 7 := va (Q:=15770583046) (M:=50163875886) (A:=[46,vgu,vgNf,4362076164,8724152328]) (K:=7) (target:=15770583046) (ngoal:=34393292840) (m60:=vdt) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vki : V 255590415 218628103 [15,251658240,17039361,68157444,136314888] 7 := va (Q:=218628103) (M:=255590415) (A:=[15,251658240,17039361,68157444,136314888]) (K:=7) (target:=218628103) (ngoal:=36962312) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU18 : V 783810606 738721798 [46,771751936,68157444,136314888,545259552] 7 := va (Q:=738721798) (M:=783810606) (A:=[46,771751936,68157444,136314888,545259552]) (K:=7) (target:=738721798) (ngoal:=45088808) (m60:=vds) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU20 : V 50175934510 15771107334 [46,12058624,vgu,vek,4363124740,8726249480] 9 := va (Q:=15771107334) (M:=50175934510) (A:=[46,12058624,vgu,vek,4363124740,8726249480]) (K:=9) (target:=15771107334) (ngoal:=34404827176) (m60:=vdc) (guard:=133152) (binit:=137313) (lanes:=[(50163875886,8),(41449685030,8),(45812809770,8)]) (by decide +kernel) (bc (vl rfl vgU15) (bc (vb 0x210590810e41534dc5045580606824de vki rfl) (bc (vb 0x5c0a21564de5246a0 vgU18 rfl) vc))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU21 : V 50176122926 15771156486 [46,188416,12058624,vgu,vff,4363141124,8726282248] 11 := va (Q:=15771156486) (M:=50176122926) (A:=[46,188416,12058624,vgu,vff,4363141124,8726282248]) (K:=11) (target:=15771156486) (ngoal:=34404966440) (m60:=0x7ffffffffffffffffffffffff) (guard:=545392672) (binit:=562436258) (lanes:=[(647651366,9),(41449840640,9),(50164064302,10),(45812981802,10),(50175934510,10)]) (by decide +kernel) (bc (vb 0x30410c618f1d525835319445665f6a0762 vgU9 rfl) (bc (vb 0x1b0610e418f1d525835319445665f020762 vgU9 rfl) (bc (vl rfl vgU13) (bc (vl rfl vgU14) (bc (vl rfl vgU20) vc))))) (by decide +kernel)
lemma vi8 : V 195567 49223 [47,3008,4161,8322,16644,33288] 8 := va (Q:=49223) (M:=195567) (A:=[47,3008,4161,8322,16644,33288]) (K:=8) (target:=49223) (ngoal:=146344) (m60:=vfz) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma viw : V 11983725 49221 [45,2880,11796480,266305,1065220,2130440] 8 := va (Q:=49221) (M:=11983725) (A:=[45,2880,11796480,266305,1065220,2130440]) (K:=8) (target:=49221) (ngoal:=11934504) (m60:=vil) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU25 : V 11717420 49156 [44,2816,11534336,1065220,2130440] 5 := va (Q:=49156) (M:=11717420) (A:=[44,2816,11534336,1065220,2130440]) (K:=5) (target:=49156) (ngoal:=11668264) (m60:=134217727) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vj7 : V 10385895 540743 [39,2496,159744,266305,532610,1065220] 8 := va (Q:=540743) (M:=10385895) (A:=[39,2496,159744,266305,532610,1065220]) (K:=8) (target:=540743) (ngoal:=9845152) (m60:=vee) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vj8 : V 10385895 540743 [39,2496,266305,532610,1065220,vgNc] 8 := vb 77374428969558426712 vj7 rfl
lemma vi9 : V 46170901227 vhz [43,2752,vgt,vfd,vhh] 7 := va (Q:=vhz) (M:=46170901227) (A:=[43,2752,vgt,vfd,vhh]) (K:=7) (target:=vhz) (ngoal:=35433482920) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vkj : V 12247086 573446 [46,532482,1064964,2129928,12058624] 7 := vb 0x30411941d52562d835f3a03e2464 vi9 rfl
lemma vja : V 20719862976 2164261952 [1216,318767104,vgN7,vgN5,vgNe] 6 := va (Q:=2164261952) (M:=20719862976) (A:=[1216,318767104,vgN7,vgN5,vgNe]) (K:=6) (target:=2164261952) (ngoal:=18555601024) (m60:=vgN4) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma viz : V 31146115101 12884901893 [7602176,31138512896,1074003969,4296015876,8592031752] 6 := va (Q:=12884901893) (M:=31146115101) (A:=[7602176,31138512896,1074003969,4296015876,8592031752]) (K:=6) (target:=12884901893) (ngoal:=18261213208) (m60:=vdt) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkk : V 10385856 540736 [2496,159744,266304,532608,1065216] 6 := va (Q:=540736) (M:=10385856) (A:=[2496,159744,266304,532608,1065216]) (K:=6) (target:=540736) (ngoal:=9845120) (m60:=134217727) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU44 : V 855641280 553649216 [3264,vfe,16777280,33554560,268436480] 5 := va (Q:=553649216) (M:=855641280) (A:=[3264,vfe,16777280,33554560,268436480]) (K:=5) (target:=553649216) (ngoal:=301992064) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vh9 : V 838864000 536871936 [3200,838860800,33554560,268436480] 4 := va (Q:=536871936) (M:=838864000) (A:=[3200,838860800,33554560,268436480]) (K:=4) (target:=536871936) (ngoal:=301992064) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkl : V 7633633280 6526337024 [vfh,1090519040,2181038080,4362076160] 4 := va (Q:=6526337024) (M:=7633633280) (A:=[vfh,1090519040,2181038080,4362076160]) (K:=4) (target:=6526337024) (ngoal:=1107296256) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU52 : V 822086720 553649216 [3136,822083584,16777280,268436480] 4 := va (Q:=553649216) (M:=822086720) (A:=[3136,822083584,16777280,268436480]) (K:=4) (target:=553649216) (ngoal:=268437504) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU57 : V 3271557312 2164260928 [192,50331648,vgN7,vgN5] 4 := va (Q:=2164260928) (M:=3271557312) (A:=[192,50331648,vgN7,vgN5]) (K:=4) (target:=2164260928) (ngoal:=1107296384) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU60 : V 57982061952 6442451968 [3456,2147483776,4294967552,17179870208] 4 := va (Q:=6442451968) (M:=57982061952) (A:=[3456,2147483776,4294967552,17179870208]) (K:=4) (target:=6442451968) (ngoal:=51539609984) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vkm : V 12848241 1089 [49,12845056,262209,4195344] 4 := va (Q:=1089) (M:=12848241) (A:=[49,12845056,262209,4195344]) (K:=4) (target:=1089) (ngoal:=12847152) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU64 : V 153957 16453 [37,2368,151552,4161,16644] 4 := va (Q:=16453) (M:=153957) (A:=[37,2368,151552,4161,16644]) (K:=4) (target:=16453) (ngoal:=137504) (m60:=vgN4) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjb : V 805309440 536871936 [3072,805306368,268436480] 3 := va (Q:=536871936) (M:=805309440) (A:=[3072,805306368,268436480]) (K:=3) (target:=536871936) (ngoal:=268437504) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU74 : V 119304640 84426816 [448,28672,vfh,17043520,34087040,68174080] 8 := va (Q:=84426816) (M:=119304640) (A:=[448,28672,vfh,17043520,34087040,68174080]) (K:=8) (target:=84426816) (ngoal:=34877824) (m60:=vgN6) (guard:=2080) (binit:=2145) (lanes:=[(119275968,7),(119304192,7)]) (by decide +kernel) (bc (vb 0x1991da21d29b49f4e0523 vja rfl) (bc (vb 0x19b1ce28f31d1da2994a34e051f vja rfl) vc)) (by decide +kernel)
def vhs : vo := (0x800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001,0x4d301329a40a404f3ce0259654e04f380b6db404f3ce0259654f3813809e79d3ce04e8c08e35b6816809e79d75c05c02fbef00596580b6db55d6056bae02e5f781780b6db575c05c02ebae014814abac0ad34c000bae02e012ca000a80a85140000092400c300000280280120120051405d70172aa80000534800092495d70170a280280120121860000050050014500514000009240,0x1301040040013800000250004f38002d0000004e000025000013800009c00004e000023000016800009c00005c00002f00000580000b400005600002e00001780000b410400400002e00001480000ac20800000002e0004a000000a84100000002400820000000028000012000140000017020800000148000000900001700000280000120820000000050000500104000000240,0x5300108200200020820009400200208004104001380000940020800800279c0820020008c0082002000410405c05c0010410008208002d000540540820020410010002d00208008002b82004004010400430c00010400400208000200205000000082000c000000200200100100041000410010a2800000208000024004100102080080020021800000010010004100500000001040,0x82002290000000410400104104004100104100020820041040410010004104104004040041104004000a708104004002bc20011610004104104004208008082002000410420805c00410400480488200213000001860060028a0002802800000000000000000000000000000000000000820022a000000124800010410c30030a000000000000000000000000000000000000000000,0x4c000029000a400820800410408008200104b400410402504108200200082082080080800825a080080104102080080041040041040010410410010b800001040040012d104100100082080000000a2802800000020800800000000000000000000000000000000000000000000000000104017000000000000000000010400400000000000000000000000000000000000000000000,0x4f3800250004e001380208200082080000004e0000001041138004e8c0000000000000000041001000820800000000208b4000000b840045e080080208217000000000000000002b00000000000b80000000000000000000000000000000000000000000000000000005c000000000000000000000005c000000000000000000000000000000000000000000000000,0x2000001400000e000004000002000001c00000c000004000003000001800000c000004000003000001800000e000008000003000001c00000e000007000004000001c00000e000006000002000001c0000080000080000020000010000006000003000001800000c00000600000300000380000100000080000040000040000010000006000003000001800000c000006000003)
def vc5 : Nat → List W → Nat := vx (vr 24) vhs
def vcf : va2 := vu 25 48 6 vhs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK76 : vaq vdu 573511 vcf = true := by decide +kernel
abbrev vgP76 : List (Nat × Nat) := [(195567,9),(11983725,9),(11717420,6),(12513327,9),(10385895,9),(12250030,9),(187245,8),(12247086,8),(45771,7),(2928651,7),(162279,7),(191406,7),(10383399,7),(10385856,7),(11451072,7),(11980845,7),(1331525,6),(41610,5),(53261,5),(57358,5),(1331520,5),(1597446,5),(1597824,5),(2396169,5),(2396736,5),(2662410,5),(2663040,5),(12247040,5),(183084,5),(9177315,5),(11714604,5),(20800,4),(36873,4),(37440,4),(40970,4),(2929355,9)]
abbrev vj6 := vgFreeRoots vdu 573511 11 [47,3008,12320768,266305,532610,1065220,2130440] vgP76
abbrev vb2 := ved vdu 0x7ffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 11 vj6
abbrev vca := vda (vd2 vcf vc5) vdu 573511 0x7ffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 10
abbrev vii := ((vb2.drop 0).take 1)
abbrev ve5 := ved vdu 0x7ffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 10 vii
abbrev ve6 := vda (vd2 vcf vc5) vdu 573511 0x7ffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgNested76_0_0 : ((ve5.drop 0).take 17).all ve6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgNested76_0_1 : ((ve5.drop 17).take 28).all ve6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgNested76_0_2 : (ve5.drop 45).all ve6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck76_0 : ((vb2.drop 0).take 1).all vca = true := vhb (vd2 vcf vc5) vdu 573511 11942824 0x7ffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 vii (by decide +kernel) (v9 (xs:=ve5) (p:=ve6) (d:=0) vgNested76_0_0 (v9 (xs:=ve5) (p:=ve6) (d:=17) vgNested76_0_1 vgNested76_0_2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck76_1 : ((vb2.drop 1).take 1).all vca = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck76_2 : ((vb2.drop 2).take 1).all vca = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck76_3 : ((vb2.drop 3).take 3).all vca = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck76_4 : ((vb2.drop 6).take 4).all vca = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck76_5 : ((vb2.drop 10).take 5).all vca = true := by decide +kernel
abbrev vij := ((vb2.drop 15).take 1)
abbrev vhf := ved vdu 0x7ffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 10 vij
abbrev vhg := vda (vd2 vcf vc5) vdu 573511 0x7ffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgNested76_6_0 : ((vhf.drop 0).take 25).all vhg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgNested76_6_1 : (vhf.drop 25).all vhg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck76_6 : ((vb2.drop 15).take 1).all vca = true := vhb (vd2 vcf vc5) vdu 573511 11942824 0x7ffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 7 vij (by decide +kernel) (v9 (xs:=vhf) (p:=vhg) (d:=0) vgNested76_6_0 vgNested76_6_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck76_7 : ((vb2.drop 16).take 1).all vca = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck76_8 : ((vb2.drop 17).take 4).all vca = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck76_9 : ((vb2.drop 21).take 8).all vca = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck76_10 : ((vb2.drop 29).take 16).all vca = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgCheck76_11 : (vb2.drop 45).all vca = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgSolved76 : vj6.all (vda (vd2 vcf vc5) vdu 573511 0x7ffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 11) = true := vhb (vd2 vcf vc5) vdu 573511 11942824 0x7ffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820 8 vj6 (by decide +kernel) (v9 (xs:=vb2) (p:=vca) (d:=0) vgCheck76_0 (v9 (xs:=vb2) (p:=vca) (d:=1) vgCheck76_1 (v9 (xs:=vb2) (p:=vca) (d:=2) vgCheck76_2 (v9 (xs:=vb2) (p:=vca) (d:=3) vgCheck76_3 (v9 (xs:=vb2) (p:=vca) (d:=6) vgCheck76_4 (v9 (xs:=vb2) (p:=vca) (d:=10) vgCheck76_5 (v9 (xs:=vb2) (p:=vca) (d:=15) vgCheck76_6 (v9 (xs:=vb2) (p:=vca) (d:=16) vgCheck76_7 (v9 (xs:=vb2) (p:=vca) (d:=17) vgCheck76_8 (v9 (xs:=vb2) (p:=vca) (d:=21) vgCheck76_9 (v9 (xs:=vb2) (p:=vca) (d:=29) vgCheck76_10 vgCheck76_11)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU76 : V vdu 573511 [47,3008,12320768,266305,532610,1065220,2130440] 11 := vg (Q:=573511) (M:=vdu) (A:=[47,3008,12320768,266305,532610,1065220,2130440]) (K:=11) (target:=573511) (ngoal:=11942824) (m60:=0x7ffffffffffffffffffffff) (guard:=0x820820820820820820820820820820820820820820820820820820) (binit:=0x8a79e79e69a69a69a69a69a69a69a59249249249248e38a28a58a2) (lanes:=[(195567,9),(11983725,9),(11717420,6),(12513327,9),(10385895,9),(12250030,9),(187245,8),(12247086,8),(45771,7),(2928651,7),(162279,7),(191406,7),(10383399,7),(10385856,7),(11451072,7),(11980845,7),(1331525,6),(41610,5),(53261,5),(57358,5),(1331520,5),(1597446,5),(1597824,5),(2396169,5),(2396736,5),(2662410,5),(2663040,5),(12247040,5),(183084,5),(9177315,5),(11714604,5),(20800,4),(36873,4),(37440,4),(40970,4),(2929355,9)]) (v2 vc5 vgTreeOK76) (by decide +kernel) (bc (vad 573511 195567 49223 (vl rfl vi8)) (bc (vad 573511 11983725 49221 (vl rfl viw)) (bc (vad 573511 11717420 49156 (vl rfl vgU25)) (bc (vad 573511 12513327 573447 (vb 0x21941d32152562d830e vi8 rfl)) (bc (vad 573511 10385895 540743 (vl rfl vj8)) (bc (vad 573511 12250030 573446 (vb 0x21941d32152562d830e viw rfl)) (bc (vad 573511 187245 49221 (vb 77374429795450758244 vi9 rfl)) (bc (vad 573511 12247086 573446 (vl rfl vkj)) (bc (vad 573511 45771 32835 (vb 0x704b0c80190dd25a31f3633e0 vja rfl)) (bc (vad 573511 2928651 557059 (vb 0xb0470c832335f3e049d4d955a vja rfl)) (bc (vad 573511 162279 16455 (vb 0x704109910815f04b21d2e330c34639e464 vgU3 rfl)) (bc (vad 573511 191406 49158 (vb 0x100620a10df1121631d62152532d7344383 viz rfl)) (bc (vad 573511 10383399 540679 (vb 0x4709911315f2942ce30639e46451d5e3 vgU3 rfl)) (bc (vad 573511 10385856 540736 (vb 128688160899679320 vkk rfl)) (bc (vad 573511 11451072 557120 (vb 0x1c91ca313355390394458356 vkk rfl)) (bc (vad 573511 11980845 49157 (vb 0x220a10df1121633043833c1496598 viz rfl)) (bc (vad 573511 1331525 16453 (vb 0x709900b1d321d2cd39e51a vgU44 rfl)) (bc (vad 573511 41610 32770 (vb 21125820360483806 vh9 rfl)) (bc (vad 573511 53261 49157 (vb 28866681230816056288 vkl rfl)) (bc (vad 573511 57358 49158 (vb 0x5909b0da35f3a13e0 vkl rfl)) (bc (vad 573511 1331520 16448 (vb 0x18b1d321d2cd39e51a vh9 rfl)) (bc (vad 573511 1597446 540678 (vb 81900537865427346717 vgU52 rfl)) (bc (vad 573511 1597824 540672 (vb 151478904374813981 vh9 rfl)) (bc (vad 573511 2396169 32769 (vb 12744374624557327706 vh9 rfl)) (bc (vad 573511 2396736 32832 (vb 0x18b1d325d2cd3de55a vh9 rfl)) (bc (vad 573511 2662410 557058 (vb 81913781143984772442 vgU57 rfl)) (bc (vad 573511 2663040 557056 (vb 169493302884558173 vh9 rfl)) (bc (vad 573511 12247040 573440 (vb 0x1d52162942d83633a03e1464 vgU60 rfl)) (bc (vad 573511 183084 49156 (vb 0x30c518f2132572902d844c vkm rfl)) (bc (vad 573511 9177315 524355 (vb 18890241447904344 vgU64 rfl)) (bc (vad 573511 11714604 49156 (vb 0x30c518f2902d2495557 vkm rfl)) (bc (vad 573511 20800 16448 (vb 27153272722334 vjb rfl)) (bc (vad 573511 36873 32769 (vb 759624946654 vjb rfl)) (bc (vad 573511 37440 32832 (vb 27154346464222 vjb rfl)) (bc (vad 573511 40970 32770 (vb 5157671461854 vjb rfl)) (bc (vad 573511 2929355 557123 (vb 0x1905b0da1c91ca313355390394356 vgU74 rfl)) vc)))))))))))))))))))))))))))))))))))) vgSolved76
set_option maxRecDepth 10000 in
lemma vkn : V 838864050 536871938 [50,33554562,268436496,838860800] 7 := vb 0x4b10814c12306016465d vgU0 rfl
def vht : vo := (0x2000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x47181180c00030c11c60471b0c00c00440011448c00008d1440000220000220090090000001249860061830000c30618018000030030c024024930000c00019819e600300300000024900480480,0x2080080000000c0046000000c0000004000104040000041040000020000020080080000000048000001800000030018000000000000c0000009100004000000006600200200000000900080080,0x4100100000030c0082002080c00c004400000008000009100000022000000009000000000104006000001000041020800800002002080040041300000000008008200300000000004100480000,0x4600000040001040104004110400400440000448c000000000000000000000000000000000000082002083000000060000000003000000240000000000000010010400000000000000000000000,0x47180000000000011800000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000080082000000000000000000000000,0x11800011800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000198000000000000000000000000000,0xc000000140000003800000050000000800000010000000180000003000000060000000c00000028000000400000008000000100000002000000030000000e0000000c000000180000003)
def vgKey80 : Nat → List W → Nat := vx (vr 30) vht
def vgTree80 : va2 := vu 31 20 5 vht
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK80 : vaq 869010675 554173507 vgTree80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU80 : V 869010675 554173507 [51,13369344,vfe,17039425,34078850,272630800] 10 := vg (Q:=554173507) (M:=869010675) (A:=[51,13369344,vfe,17039425,34078850,272630800]) (K:=10) (target:=554173507) (ngoal:=314837168) (m60:=vdc) (guard:=133152) (binit:=141474) (lanes:=[(838864050,8),(851971200,8),(13372659,8)]) (v2 vgKey80 vgTreeOK80) (by decide +kernel) (bc (vl rfl vkn) (bc (vb 0x1e32a02e44cb5885cc65d vgU0 rfl) (bc (vb 0x20c51a01df2572a22e44884c75cc vi9 rfl) vc))) (by decide +kernel)
lemma vko : V 228855 17479 [3520,225280,4161,8322,16644,66576] 8 := va (Q:=17479) (M:=228855) (A:=[3520,225280,4161,8322,16644,66576]) (K:=8) (target:=17479) (ngoal:=211376) (m60:=vfz) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU82 : V 889412981 620774469 [3392,217088,889192448,vgNa,67125508,vdd] 8 := va (Q:=620774469) (M:=889412981) (A:=[3392,217088,889192448,vgNa,67125508,vdd]) (K:=8) (target:=620774469) (ngoal:=268638512) (m60:=vel) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU83 : V 922746935 620756999 [922746880,16777217,ve7,67108868,268435472] 6 := va (Q:=620756999) (M:=922746935) (A:=[922746880,16777217,ve7,67108868,268435472]) (K:=6) (target:=620756999) (ngoal:=301989936) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU84 : V 220533 17477 [3392,217088,4161,16644,66576] 6 := va (Q:=17477) (M:=220533) (A:=[3392,217088,4161,16644,66576]) (K:=6) (target:=17477) (ngoal:=203056) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU85 : V 654313959 620757063 [2496,vde,16777281,33554562,67109124] 6 := va (Q:=620757063) (M:=654313959) (A:=[2496,vde,16777281,33554562,67109124]) (K:=6) (target:=620757063) (ngoal:=33556896) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU86 : V 906190902 603996166 [221184,905969664,vgN9,67125252,268501008] 6 := va (Q:=603996166) (M:=906190902) (A:=[221184,905969664,vgN9,67125252,268501008]) (K:=6) (target:=603996166) (ngoal:=302194736) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU89 : V 62277029562 10737419266 [58,3712,vfd,vhh,vhy] 6 := va (Q:=10737419266) (M:=62277029562) (A:=[58,3712,vfd,vhh,vhy]) (K:=6) (target:=10737419266) (ngoal:=51539610296) (m60:=vdt) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU91 : V 7604061 1093 [1856,7602176,262209,1048836,2097672] 6 := va (Q:=1093) (M:=7604061) (A:=[1856,7602176,262209,1048836,2097672]) (K:=6) (target:=1093) (ngoal:=7602968) (m60:=vdt) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vj9 : V 241338 33794 [58,3712,8322,33288,133152] 8 := va (Q:=33794) (M:=241338) (A:=[58,3712,8322,33288,133152]) (K:=8) (target:=33794) (ngoal:=207544) (m60:=134217727) (guard:=32) (binit:=32) (lanes:=[(108186,8)]) (by decide +kernel) (bc (vb 0x4b0c810c0dd25a05e3633e0424 vgU0 rfl) vc) (by decide +kernel)
lemma vgU96 : V 162279 16455 [2496,159744,4161,8322,16644] 6 := va (Q:=16455) (M:=162279) (A:=[2496,159744,4161,8322,16644]) (K:=6) (target:=16455) (ngoal:=145824) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU97 : V 654311463 620756999 [vde,16777217,ve7,67108868] 5 := va (Q:=620756999) (M:=654311463) (A:=[vde,16777217,ve7,67108868]) (K:=5) (target:=620756999) (ngoal:=33554464) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU98 : V 579479680 537395200 [2176,139264,570425344,34087040] 5 := va (Q:=537395200) (M:=579479680) (A:=[2176,139264,570425344,34087040]) (K:=5) (target:=537395200) (ngoal:=42084480) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjc : V 822086769 553649217 [49,822083584,16777281,268436496] 5 := va (Q:=553649217) (M:=822086769) (A:=[49,822083584,16777281,268436496]) (K:=5) (target:=553649217) (ngoal:=268437552) (m60:=vgN4) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjd : V 41439725952 7046430720 [2432,637534208,vgN5,vdf] 5 := va (Q:=7046430720) (M:=41439725952) (A:=[2432,637534208,vgN5,vdf]) (K:=5) (target:=7046430720) (ngoal:=34393295232) (m60:=vgN4) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgd : vo := (0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x4c04c04c0c00c00c00028a2800051450004b2ca000965953813813860001860004b2ca9c00279c0012cb2800259650004b2ca0009659538004f3a30230234600004698002699300001323023023460460469c09c09d100001100005145440440448800228800028a2a60009a60004f3ce0009e79c00134d3000238e30004e04e0000279c0013cf380025965,0x4c0000800800800000a00000014000001280000025000013800020000820000128000002700000082080001041000012800000250000004e0010010010200000200002600200000200023000020020020009c001000001000000140000440000000220000000a002000082000013800000270000004c0000008c0000020020000020800004e000000940,0x40040040c0000000002082000010410000820800004104080080086000000000020820800020800020820000194100002082000041041000041020020024200004210000411200001201001001040040040400400510000000000104100044044000022880002082040001040000410400004104000104100001041000040040000030c000082080001041,0xc00c00c0c00c0000002800000041440004a00000012510100100106000180000082080c00030c001280000004104000082080001451420000822300200246000000900024913000000210210214600000008008008000000000005000040040040800020800028002600000000006186000082080002082000020820000c00c00000410000104100004104,0x4c04c000000000000002820800050000004a082000940003003003000000000004b280100004100012ca0000250000004a208000940013800020a30230000000000098000000000000023000000460460009c010010000000000000000000000000000000000000002600098000008208000186180013000000230000004e00000002700000208200025000,0x1380000000000000000000009c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e0000009c0000000000000000000000000000000000001380000000000,0xa0000000c00000020000000400000008000000100000003000000030000000a00000018000000280000004000000080000001400000030000000500000008000000180000002000000060000000a000000180000001800000040000000a000000140000002000000050000000c000000180000002000000040000000800000010000000300000004)
def vgKey106 : Nat → List W → Nat := vx (vr 30) vgd
def vgTree106 : va2 := vu 31 36 6 vgd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK106 : vaq vfi vfj vgTree106 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU106 : V vfi vfj [2496,159744,vde,vgNa,vgN8,67125508] 9 := vg (Q:=vfj) (M:=vfi) (A:=[2496,159744,vde,vgNa,vgN8,67125508]) (K:=9) (target:=vfj) (ngoal:=33700256) (m60:=vel) (guard:=2233928386592) (binit:=2443359172834) (lanes:=[(162279,7),(654311463,6),(570566818,6),(587204835,6),(587345955,6),(637536678,6),(637689894,6)]) (v2 vgKey106 vgTreeOK106) (by decide +kernel) (bc (vl rfl vgU96) (bc (vl rfl vgU97) (bc (vb 344408 vgU98 rfl) (bc (vb 1975483228276317 vjc rfl) (bc (vb 0x210601641ce20d2d261b vjd rfl) (bc (vb 1611272548 vjd rfl) (bc (vb 0xf04b08710e14c15261b65d vjc rfl) vc))))))) (by decide +kernel)
def vge : vo := (0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x679e6c40031013813813800004920004b2ca000d75d580006002700002700024924000db6d8001aeba80005145640659649c09c09c001aeba80035d7500001aeacc0cc0cd301301332000cb2460460460000279c00028a2b60360360006db6cc80032c91811811b300003344000044d80000d8000024934000d3464001964c80000c8001aeba80035d756200188088000089a00069a27000027640640649c09c09d8000600230000230000092488088089300001322000022,0x11c6040001000013800000000120000128000004104800020003000003000041040000360000006a000000140000019000009c00000006a000000d400000082004004004001101100000c80020020020000020800000a00200200200001b00000032000011800010000014000004010000010000020800000d00000019004000004000006a000000d400000188000000088200008201000001000640000009c0000000600010000010000010400088000100000102000002,0x19804000100008008008000008200008208000104118000000060000060002400000008208000208200004104040059040800800800026a200001041000008a208008008001300002000082040040040000030c0000820900360100000410440001040080080090000010440000004000004000002400400010400001964c00000c0000082080001041020000800800000880002080200000200064064040040048000200020000020000090000088088200000222000000,0x2082c40000001001001000000000000a28a00041040000000027000000000240240001041000028a280005000200648209c004004001aa080000410400001a8040040040100100110000410460000000000270000028003600000000008208c00030c10810810b100003100000000d00000d000000001000041004000104c80000000002082000041042000080000000001a0000000400000404004004080080080000000230000000000000008008009300000000000000,0x4104000000013802002000000000004a000000d40000000000000000000000000000049248000820800000000640000009c014014001aa288003541000001a88cc00000130000003200000046046000000027100000000360040040006c820c800000118000003300000000000000d80000000000000340000002000082000000000001aa08000104100000000000000001a0006802700000020020020180180180000000000000000000000000000000000000000000000,0xd40d400000000000000000000000000d8000001a800000000000000000000000000000000000035d5000000000cc0cc000000000032000c820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006400000000000000000000000035d400000000000000000000000000000000000000009c0000000000000000000000000000000000000000000000000000,0xc000000100000003000000030000000a000000180000001800000050000000a0000001c0000003800000040000000e000000180000002800000060000000a000000180000002800000060000000a000000140000002000000060000000c0000001c00000030000000600000006000000180000001800000050000000e00000014000000300000007000000080000000c0000003800000050000000c0000001c0000001800000040000000600000014000000200000003)
def vgKey107 : Nat → List W → Nat := vx (vr 30) vge
def vgTree107 : va2 := vu 31 48 6 vge
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK107 : vaq 922975735 vf0 vgTree107 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU107 : V 922975735 vf0 [3520,225280,922746880,vgNa,vgN8,67125508,vdd] 11 := vg (Q:=vf0) (M:=922975735) (A:=[3520,225280,922746880,vgNa,vgN8,67125508,vdd]) (K:=11) (target:=vf0) (ngoal:=302201264) (m60:=0x7ffffffffffffffffffffffff) (guard:=0x820820820820820820) (binit:=0x8629249239249248a2) (lanes:=[(228855,9),(889412981,9),(922746935,7),(220533,7),(654313959,7),(906190902,7),(838864050,8),(212211,7),(224694,7),(855846963,7),(839068850,9),(vfi,10)]) (v2 vgKey107 vgTreeOK107) (by decide +kernel) (bc (vl rfl vko) (bc (vl rfl vgU82) (bc (vl rfl vgU83) (bc (vl rfl vgU84) (bc (vl rfl vgU85) (bc (vl rfl vgU86) (bc (vb 1611805028 vgU0 rfl) (bc (vb 0x30410c61041a11df2a22e3315353416457 viz rfl) (bc (vb 0x620a00ce1231641ca208382405446 vgU89 rfl) (bc (vb 0x430c610419921a25d29e313355416457 vgU91 rfl) (bc (vb 86531341983933064158 vj9 rfl) (bc (vl rfl vgU106) vc)))))))))))) (by decide +kernel)
lemma vgU108 : V vgN4 41539 vgA0 9 := va (Q:=41539) (M:=vgN4) (A:=vgA0) (K:=9) (target:=41539) (ngoal:=1007036) (m60:=0xfffffffffffffffffffff) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU110 : V 41886317031 6442991687 [39,2496,vgNc,vdg,1074008129,2148016258,4296032516] 9 := va (Q:=6442991687) (M:=41886317031) (A:=[39,2496,vgNc,vdg,1074008129,2148016258,4296032516]) (K:=9) (target:=6442991687) (ngoal:=35443325344) (m60:=0xffffffffffffffffffffffff) (guard:=32) (binit:=32) (lanes:=[(10385895,9)]) (by decide +kernel) (bc (vl rfl vj8) vc) (by decide +kernel)
lemma vgU112 : V 903089525 620758085 [53,3392,889192448,17039425,68157700,272630800] 7 := va (Q:=620758085) (M:=903089525) (A:=[53,3392,889192448,17039425,68157700,272630800]) (K:=7) (target:=620758085) (ngoal:=282331440) (m60:=vdc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU115 : V 8191 171 [7,56,448,585,1170,2340] 6 := va (Q:=171) (M:=8191) (A:=[7,56,448,585,1170,2340]) (K:=6) (target:=171) (ngoal:=8020) (m60:=1099511627775) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgf : vo := (0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,0x2e868174374e1e1e500dd3ff879c03fc0177630bbb1dd858c2c2ce1e1e700ff2e86e8eec2cba1a00d0d01d85d930300181805d0dd0c84c8aa828ba1a05d0dd1dd858c2eec0177630bbb005dd802eec617763b0bb185858c2c2c60176300bb,0x680000340001e0000d0000780003c000160000b0000580002c0001e0000f0000680002c1a0000101000005830000080800000d00004800028001a0000d00000580002c000160000b0000580002c000160000b0000580002c000160000b,0x680000034040404000d0078000803c800160000b00580004040401e00000f000068002c001a1a0040400580583030018000000d000048002800220200d000058000002c00016000b00000888002c0001600b00008580802c000016010011,0x2202002400081e081001108880900110002221011108880842c0440404200220680002c02c220200d00008808910100000000d00d04804828028880801101108d80842c4400444101110015900044401600110111010104040420022200b2,0x26060044044a1e0a4004d111011401540044410b1108d808808088080840044088088444048808000000110590000000000011011088088888089a0804404d1110108088801622202b20058000088820222220b2000000808084004400000,0x110134000000000022782000000016222022211101000000a0a0a500552a82a888808000000000000000000000000004404400000000000000000000000000000000000000000000000002c004044400000000000000000000000000,0x280001000008000030000300001400008000040000200000c0000a00005000030000140000a000040000280001000006000060000200001000008000060000200001000008000040000200001000008000040000180000c0000600003)
def vgKey117 : Nat → List W → Nat := vx (vr 20) vgf
def vgTree117 : va2 := vu 21 36 6 vgf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK117 : vaq vgN4 45651 vgTree117 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU117 : V vgN4 45651 vgA0 9 := vg (Q:=45651) (M:=vgN4) (A:=vgA0) (K:=9) (target:=45651) (ngoal:=1002924) (m60:=0xffffffffffffffffffffffff) (guard:=133152) (binit:=141473) (lanes:=[(1044735,8),(905437,7),(984951,7)]) (v2 vgKey117 vgTreeOK117) (by decide +kernel) (bc (vb 0x430450c60470c904b1cc0cd24f0511d20d935b25d3de0531d50574d81ed06f4f1a82 vgU112 rfl) (bc (vb 0x430450c60470c904b1cc0cd24f0511d20d935b25d3de05f1ed4a34e406b4af4f1 vgU3 rfl) (bc (vb 0xed1041451861ef2072482892d231935b39d3de40a2cb48c4cd4f13ab39148f vgU115 rfl) vc))) (by decide +kernel)
lemma vje : V 41886314535 6442991623 [39,vgNc,vdg,1074008065,2148016130,4296032260] 7 := va (Q:=6442991623) (M:=41886314535) (A:=[39,vgNc,vdg,1074008065,2148016130,4296032260]) (K:=7) (target:=6442991623) (ngoal:=35443322912) (m60:=vdc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU124 : V 65535 1047 vgA1 6 := va (Q:=1047) (M:=65535) (A:=vgA1) (K:=6) (target:=1047) (ngoal:=64488) (m60:=vil) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU126 : V 32767 3723 vgA3 5 := va (Q:=3723) (M:=32767) (A:=vgA3) (K:=5) (target:=3723) (ngoal:=29044) (m60:=vfg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vg0 : va2 := (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (331021,3,[13,68865,263172])) (.leaf (327901,3,[13,65553,262356]))) (.branch 93 (.leaf (3549,4,[13,208,1092,3345])) (.leaf (331229,4,[13,208,68881,263236])))) (.branch 186 (.branch 155 (.leaf (327901,3,[13,208,65553,262212])) (.leaf (331021,3,[13,3328,65793,263172]))) (.branch 217 (.leaf (384269,4,[13,53248,122113,279556])) (.branch 248 (.leaf (331229,4,[13,208,3328,65809,263236])) (.leaf (3549,4,[13,208,273,1092,3328])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (3549,4,[13,273,1236,3328])) (.leaf (331229,4,[13,3328,65809,263380]))) (.branch 372 (.leaf (3549,3,[13,1236,3345])) (.leaf (40970,3,[8194,40960])))) (.branch 465 (.branch 434 (.leaf (172042,4,[40960,40970,139266])) (.leaf (57358,4,[8194,16388,57344]))) (.branch 496 (.leaf (45067,4,[4097,8194,45056])) (.branch 527 (.leaf (450574,5,[57344,57358,139266,278532])) (.leaf (241675,5,[45056,45067,69633,139266]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (61455,5,[4097,8194,16388,61440])) (.leaf (454158,6,[3584,57344,57358,139778,279556]))) (.branch 651 (.leaf (241851,6,[176,45056,45067,69649,139298])) (.leaf (520207,6,[61440,61455,69633,139266,278532])))) (.branch 744 (.branch 713 (.leaf (459007,5,[15,240,131106,196659,262212])) (.leaf (462607,5,[15,3840,65793,131586,394758]))) (.branch 775 (.leaf (255,4,[15,34,51,68])) (.branch 806 (.leaf (241675,5,[45056,69633,139266,241664])) (.leaf (450574,5,[57344,139266,278532,450560])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (459007,5,[15,255,131106,196659,262212])) (.leaf (520207,5,[15,126977,139266,323588]))) (.branch 930 (.leaf (40970,3,[10,8194])) (.leaf (3855,4,[15,257,514,1542])))) (.branch 1023 (.branch 992 (.leaf (45067,4,[11,4097,8194])) (.leaf (57358,4,[14,8194,16388]))) (.branch 1054 (.leaf (450574,5,[14,57358,139266,278532])) (.branch 1085 (.leaf (241675,5,[11,45067,69633,139266])) (.leaf (241851,5,[11,176,45056,139307,208947]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK128 : vaq vgN4 54295 vg0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU128 : V vgN4 54295 vgA0 9 := vg (Q:=54295) (M:=vgN4) (A:=vgA0) (K:=9) (target:=54295) (ngoal:=994280) (m60:=0xffffffffffffffffffffffff) (guard:=vgNd) (binit:=38160443489) (lanes:=[(1044735,8),(1048335,8),(766139,7),(978446,7),(987135,7),(908765,6)]) (v2 (vd4 vg0) vgTreeOK128) (by decide +kernel) (bc (vb 0x20140a00ce10115319f1cd20c26b29e2311c30d53a13cf4064584241120da12c6050ca68b6901891d942d0d11c4 vje rfl) (bc (vb 0x200540820ce10714810914c11f25328114d1610d53833cf4244582463d20da3ec6050ca68b75063169e0d942b684 vje rfl) (bc (vb 0x704b0cc1011451491c61cd24e04f0d21d925d05b3de41f0e34ad4e464a42b0ec4f1 vgU3 rfl) (bc (vb 0xf04b0870cc10314810915210d2450410c625b35d0593de42b0e349f4e404e64a6424ad0ec4f1 vgU3 rfl) (bc (vb 0x31935a39b3de40d44e48f4d042b46c4ad4f1 vgU124 rfl) (bc (vb 0x5e0820c31041711851c620726d2882c930a35a38b3cc40d46c48e4cf612499a914ab vgU126 rfl) vc)))))) (by decide +kernel)
def vgg : vo := (0x40000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001000000400000100000040000010000004000001,0x2400ce43982732f60d803002732720ce4def41d1ad60583982730e609cc7b80171415ad49c83202f60d80b581600e6004c3982732f60d809c83393bde078ad035a3380e700d83600340d006b58162720c809c83390320c800c03002b40d680c0300026004c3982732b40d680900121ad60586b58160e609cc9c83392720ce4398273,0xc800000130000d8000001300000640074000000058000013000004c00001700000540c8000036000005800002600000000130000d80000019000007800001a00000700003600000d000000160000c800000190000c800003000000068040100000004c0002600000d000000120000058005800000004c0003200000064000013,0x40008400026003600001000210000c800e8000001600000026002600001b80010000a80108020076008015802004200040002600360d8000032003c000000035a0000e7000802000401000b00000320c80000320002008004010003400000c00000020004098000034000001000200160000b000002600000c80000000c80000260,0x20004640980000420080200262042008410840102c000010802106600842100020015a808401000840d80210160084000809801304200800c800008420080d00000380000010040010040021580204200800c832001004000000000340d000000000040008098013034006800000002c00000b001604200841080210320000098000,0x1080210c601800000002100420421004108401021004208409884b800404010849c800021004008401000e60000108021084010010802110840102100421080210040100000000042100421004001080210000000000000084010800000000000001080210840108000000084200821080208409888401190420084108021,0x31806321004000000002400ce484201d18c601830027300000000000001004210000000000000000000000000002100422100400840119211e0208401082100420000000000000000000000000008401080000000000000210042000000000000002100422100420000000108401042100400000000000002100420210042,0xc00000600000180000030000018000006000001800000600000180000060000018000005000001800000600000140000070000018000006000001c000007000001c000005000001000000600000140000070000010000003000001c0000030000010000007000001c000003000001800000700000180000060000018000006)
def vgKey130 : Nat → List W → Nat := vx (vr 25) vgg
def vgTree130 : va2 := vu 26 40 6 vgg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK130 : vaq 33554431 692519 vgTree130 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU130 : V 33554431 692519 [31,992,31744,1015808,1082401,2164802,4329604,8659208] 11 := vg (Q:=692519) (M:=33554431) (A:=[31,992,31744,1015808,1082401,2164802,4329604,8659208]) (K:=11) (target:=692519) (ngoal:=32861912) (m60:=0xffffffffffffffffffffffffffffffffffff) (guard:=8521760) (binit:=8788065) (lanes:=[(32472030,10),(33522687,10),(31389629,10),(24895223,10)]) (v2 vgKey130 vgTreeOK130) (by decide +kernel) (bc (vb 0x2d0410820c310416c1851c620724829a2c930a34b38c3d940d44e48f4d052b5515925d359d5af7715d7 vgU108 rfl) (bc (vb 0x20140a00c810e1411930df20724d2af2eb25e1113b13c311546114f1065585a454c61264a68470564b69d3d93db5ad55aad6 vgU110 rfl) (bc (vb 0x6b0820c31041451ad1c62072482892db30a34b38c3cd41a44e48f4d051156c5925d361451d5d952f7715d5 vgU117 rfl) (bc (vb 0xd91041451861c721b2482892ca30b36b38c3cd40e44f49d4d05115525935ef55456c5ad771 vgU128 rfl) vc)))) (by decide +kernel)
lemma vjf : V 57797512565 4915725381 [53,3392,889192448,vfc,4362076420,vgs] 8 := va (Q:=4915725381) (M:=57797512565) (A:=[53,3392,889192448,vfc,4362076420,vgs]) (K:=8) (target:=4915725381) (ngoal:=52881787184) (m60:=vel) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vim : V 65535 5671 vgA1 8 := va (Q:=5671) (M:=65535) (A:=vgA1) (K:=8) (target:=5671) (ngoal:=59864) (m60:=vdc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU136 : V 732868651 688422915 [43,11272192,721420288,17043457,34086914,vfk] 8 := va (Q:=688422915) (M:=732868651) (A:=[43,11272192,721420288,17043457,34086914,vfk]) (K:=8) (target:=688422915) (ngoal:=44445736) (m60:=vdc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vg1 : va2 := (.branch 465 (.branch 217 (.branch 93 (.branch 31 (.leaf (244491,6,[11,2816,45056,69889,139778])) (.branch 62 (.leaf (524032,6,[3840,61440,69888,139776,279552])) (.leaf (244491,5,[11,45056,72449,139778])))) (.branch 155 (.branch 124 (.leaf (2720,3,[160,544])) (.leaf (454368,7,[224,3808,57344,139808,279616]))) (.branch 186 (.leaf (397038,7,[14,224,3808,131618,263236])) (.leaf (208896,3,[12288,139264]))))) (.branch 341 (.branch 279 (.branch 248 (.leaf (208899,4,[3,12288,139266])) (.leaf (348160,3,[20480,69632]))) (.branch 310 (.leaf (524032,5,[61440,73472,139776,279552])) (.leaf (524047,6,[15,61440,73473,139778,279556])))) (.branch 403 (.branch 372 (.leaf (241675,5,[11,45056,139266,208899])) (.leaf (208896,3,[12288,69632]))) (.branch 434 (.leaf (196656,3,[48,65552])) (.leaf (208944,4,[48,12288,69648])))))) (.branch 682 (.branch 558 (.branch 496 (.leaf (208899,4,[3,12288,69633])) (.branch 527 (.leaf (241664,4,[45056,69632,208896])) (.leaf (244480,5,[2816,45056,69888,209664])))) (.branch 620 (.branch 589 (.leaf (244491,6,[2816,45056,69889,69899,139778])) (.leaf (47872,5,[2816,4352,13056,45056]))) (.branch 651 (.leaf (196659,4,[3,48,65553])) (.leaf (208947,5,[3,48,12288,69649]))))) (.branch 806 (.branch 744 (.branch 713 (.leaf (454368,6,[224,3584,57344,139808,279616])) (.leaf (2570,3,[514,2560]))) (.branch 775 (.leaf (241675,5,[11,45056,69633,102409])) (.leaf (381136,5,[208,53456,69648,278592])))) (.branch 868 (.branch 837 (.leaf (348160,3,[20480,278528])) (.leaf (348165,4,[5,20480,278532]))) (.branch 899 (.leaf (349440,4,[1280,20480,279552])) (.leaf (349445,5,[5,1280,20480,279556])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK138 : vaq vgN4 93479 vg1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU138 : V vgN4 93479 vgA0 10 := vg (Q:=93479) (M:=vgN4) (A:=vgA0) (K:=10) (target:=93479) (ngoal:=955096) (m60:=0xfffffffffffffffffffffffff) (guard:=133152) (binit:=137313) (lanes:=[(987135,9),(1044735,9),(1048560,9)]) (v2 (vd4 vg1) vgTreeOK138) (by decide +kernel) (bc (vb 0x190470810df11d14b0451e321b2491432e132d3603ab3f141e44c4864e45025c849a48a49451342c0cd44f5104510d5 vjf rfl) (bc (vb 0x21925a29b2de30934a38b3cc40d44e48f4d041f4604a14e442b46c4ad4f1 vim rfl) (bc (vb 0x210600e41161541931d821c25a2992de3043423813c641044e18d41250711528968b7ad42c12b111131785 vgU136 rfl) vc))) (by decide +kernel)
lemma vgU141 : V vfi vfj [39,2496,vde,vgNa,vgN8,67125508] 8 := va (Q:=vfj) (M:=vfi) (A:=[39,2496,vde,vgNa,vgN8,67125508]) (K:=8) (target:=vfj) (ngoal:=33700256) (m60:=vel) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU142 : V 647653798 604520454 [38,2432,9961472,637534208,34087042,68174084] 7 := va (Q:=604520454) (M:=647653798) (A:=[38,2432,9961472,637534208,34087042,68174084]) (K:=7) (target:=604520454) (ngoal:=43133344) (m60:=vfz) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU143 : V 664697280 621297728 [2496,vgNc,vde,17043520,34087040,68174080] 7 := va (Q:=621297728) (M:=664697280) (A:=[2496,vgNc,vde,17043520,34087040,68174080]) (K:=7) (target:=621297728) (ngoal:=43399552) (m60:=vee) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU145 : V 14421495 525383 [55,3520,262209,524418,1048836,4195344] 7 := va (Q:=525383) (M:=14421495) (A:=[55,3520,262209,524418,1048836,4195344]) (K:=7) (target:=525383) (ngoal:=13896112) (m60:=vfz) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgh : vo := (0x800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x11000011238c0023013ce04e0009e7011c71811a30238e3012cb2ca9a6980013cf3800269a60004d34c0009659650134d3000001861800030c000025965011811c71a38e30230030c3009800009828028a0001860060028a2800001450000028a0269a69800134c0008800008934d300000186000,0x1000001000000230000004e000027000000011800000230000004a022880000ce080000980000013000000000250004c0000000001800020800000002500000001180000023001043000000009800000a000000006000002800000050000000a000000980001040000000008804c000000082000,0x11000000018c000100082002000082000c60800810010410000128002600000104100004104000082080000650410010410000010410000300000004104000800820818c1001003000000800000808008200008200200208200000104000000820009800000030c00008000008104100000180000,0x2080002001040040000c3001041001020028c200208208082080002082000249240000c30c000104104002082000001800000000000002504100100146102082002000000001000001028000000018000000280000000000000000000020820800130000000000000208200000000000,0x20000020002080080001040100100102002002001282082000000013800000260000004c000000940000013041000000000000000000000000001180000023000000000000000000000000000000000000000000000000000000000000041041000000000000000001300000000000000,0x230000000138000000000001180000023000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000260000000000000000000000000000000000000,0x1800000050000000c000000140000002800000050000000a000000100000003000000050000000c0000001400000028000000400000006000000100000003000000060000000600000010000000200000004000000080000000c000000180000006000000080000000c000000280000003)
def vgKey147 : Nat → List W → Nat := vx (vr 30) vgh
def vgTree147 : va2 := vu 31 30 5 vgh
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK147 : vaq 664697319 621297735 vgTree147 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU147 : V 664697319 621297735 [39,2496,vgNc,vde,17043521,34087042,68174084] 10 := vg (Q:=621297735) (M:=664697319) (A:=[39,2496,vgNc,vde,17043521,34087042,68174084]) (K:=10) (target:=621297735) (ngoal:=43399584) (m60:=0x7ffffffffffffffffffffffff) (guard:=vgNd) (binit:=37069662369) (lanes:=[(vfi,9),(647653798,8),(664697280,8),(10385895,9),(664694823,9),(596523235,8)]) (v2 vgKey147 vgTreeOK147) (by decide +kernel) (bc (vl rfl vgU141) (bc (vl rfl vgU142) (bc (vl rfl vgU143) (bc (vl rfl vj8) (bc (vb 0x4709911315f21a2942ce30639e46451d5e33a1 vjf rfl) (bc (vb 0x4709910d1530431c91da29e2d510634c4584cb592 vgU145 rfl) vc)))))) (by decide +kernel)
lemma vin : V 715825194 671645698 [42,11010048,ve8,34086914,vfk] 6 := va (Q:=671645698) (M:=715825194) (A:=[42,11010048,ve8,34086914,vfk]) (K:=6) (target:=671645698) (ngoal:=44179496) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU150 : V 57797512512 4915725376 [3392,889192448,vgN7,vdf,vgNe] 6 := va (Q:=4915725376) (M:=57797512512) (A:=[3392,889192448,vgN7,vdf,vgNe]) (K:=6) (target:=4915725376) (ngoal:=52881787136) (m60:=vds) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vg2 : va2 := (.branch 558 (.branch 279 (.branch 124 (.branch 62 (.branch 31 (.leaf (704815146,5,[42,vgN9,ve9,ve8])) (.leaf (715825152,5,[11010048,34086912,136347648,ve8]))) (.branch 93 (.leaf (2662400,3,[532480,2621440])) (.leaf (40970,3,[10,8194])))) (.branch 186 (.branch 155 (.leaf (579338240,3,[8912896,34078720])) (.leaf (170393600,3,[2621440,34078720]))) (.branch 217 (.leaf (167772170,3,[10,ve7])) (.branch 248 (.leaf (647651328,5,[9961472,34086912,68173824,637534208])) (.leaf (2662410,4,[10,532482,2621440])))))) (.branch 403 (.branch 341 (.branch 310 (.leaf (570425378,3,[34,ve7])) (.leaf (1597440,3,[532480,1572864]))) (.branch 372 (.leaf (11182080,4,[532480,2662400,11010048])) (.leaf (704815146,5,[42,vgN9,ve9,704651266])))) (.branch 465 (.branch 434 (.leaf (704815146,5,[42,vgN9,134250538,ve8])) (.leaf (40970,3,[10,32776]))) (.branch 496 (.leaf (704815146,5,[42,ve9,671252520,ve8])) (.branch 527 (.leaf (1597440,3,[1064960,1572864])) (.leaf (715825152,5,[11010048,34086912,145260544,ve8]))))))) (.branch 837 (.branch 682 (.branch 620 (.branch 589 (.leaf (771940398,6,[46,vgN9,67125252,134250542,771751936])) (.leaf (715825152,5,[11010048,34086912,136347648,705175552]))) (.branch 651 (.leaf (715825152,6,[11010048,136347648,170434560,ve8])) (.leaf (704815146,6,[42,ve9,167813130,ve8])))) (.branch 744 (.branch 713 (.leaf (647651328,5,[9961472,34086912,68173824,638066688])) (.leaf (2662400,3,[2129920,2621440]))) (.branch 775 (.leaf (771940398,6,[46,vgN9,ve9,771768324])) (.branch 806 (.leaf (704815146,6,[42,172074,vgN9,ve9])) (.leaf (647651328,5,[9961472,68173824,613564416,637534208])))))) (.branch 961 (.branch 899 (.branch 868 (.leaf (715825152,6,[11010048,11182080,34086912,136347648])) (.leaf (11714604,4,[44,1064964,2129928,11534380]))) (.branch 930 (.leaf (771940398,6,[46,vgN9,ve9,201375756,771751936])) (.leaf (10117158,4,[38,147456,532482,1064964,9961472])))) (.branch 1023 (.branch 992 (.leaf (647651328,4,[9052160,9961472,34086912])) (.leaf (704815146,4,[42,139298,vgN9]))) (.branch 1054 (.leaf (647651328,5,[9961472,34086912,77086720,637534208])) (.branch 1085 (.leaf (715825152,4,[34086912,44572672,145260544,ve8])) (.leaf (11714604,4,[1064964,2129964,11534380]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK152 : vaq 783999022 738770950 vg2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU152 : V 783999022 738770950 [46,12058624,771751936,34086914,68173828,vfk] 9 := vg (Q:=738770950) (M:=783999022) (A:=[46,12058624,771751936,34086914,68173828,vfk]) (K:=9) (target:=738770950) (ngoal:=45228072) (m60:=vel) (guard:=133152) (binit:=141410) (lanes:=[(715825194,7),(12247086,8),(647651366,7)]) (v2 (vd4 vg2) vgTreeOK152) (by decide +kernel) (bc (vl rfl vin) (bc (vl rfl vkj) (bc (vb 0x4709915f21a2942ce39e46451d5e33a1 vgU150 rfl) vc))) (by decide +kernel)
lemma vc0 : V 2047 1809 [7,56,448,585,1170] 8 := va (Q:=1809) (M:=2047) (A:=[7,56,448,585,1170]) (K:=8) (target:=1809) (ngoal:=238) (m60:=1073741823) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU157 : V 255 139 [7,56,73,18] 6 := va (Q:=139) (M:=255) (A:=[7,56,73,18]) (K:=6) (target:=139) (ngoal:=116) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU159 : V 255 147 [7,56,73,18] 5 := va (Q:=147) (M:=255) (A:=[7,56,73,18]) (K:=5) (target:=147) (ngoal:=108) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vio : V 2047 1107 [7,56,448,585,146] 8 := va (Q:=1107) (M:=2047) (A:=[7,56,448,585,146]) (K:=8) (target:=1107) (ngoal:=940) (m60:=1073741823) (guard:=2080) (binit:=2209) (lanes:=[(1991,7),(1599,6)]) (by decide +kernel) (bc (vb 0xce10f1521841c520624728825429521826c2b1 vgU157 rfl) (bc (vb 0x1941d521824728826c2b1 vgU159 rfl) vc)) (by decide +kernel)
lemma vbq : V 11995709451 10888413187 [11,vdh,vej,vgNf] 7 := va (Q:=10888413187) (M:=11995709451) (A:=[11,vdh,vej,vgNf]) (K:=7) (target:=10888413187) (ngoal:=1107296264) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vip : V 654471207 vf1 [39,vde,16781313,vgN9,537002016] 7 := va (Q:=vf1) (M:=654471207) (A:=[39,vde,16781313,vgN9,537002016]) (K:=7) (target:=vf1) (ngoal:=33697824) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma viq : V 162279 16455 [39,2496,4161,8322,133152] 7 := va (Q:=16455) (M:=162279) (A:=[39,2496,4161,8322,133152]) (K:=7) (target:=16455) (ngoal:=145824) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgi : vo := (0x800040002000100008000400020001,0x33301ddc0c1dc6ee03ff80eec0ffe03330,0x300001c0001c0e000078002c001e00030,0x3300444001dc0ee0088802c001e000300,0x1110088804044222011100444022201110,0x222011d008088444027a00888044400000,2290089984,0x280014000a0005000280010000c0004)
def vgKey170 : Nat → List W → Nat := vx (vr 16) vgi
def vgTree170 : va2 := vu 17 8 4 vgi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK170 : vaq 65535 45651 vgTree170 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU170 : V 65535 45651 vgA1 9 := vg (Q:=45651) (M:=65535) (A:=vgA1) (K:=9) (target:=45651) (ngoal:=19884) (m60:=vel) (guard:=2080) (binit:=2145) (lanes:=[(48059,8),(56797,8)]) (v2 vgKey170 vgTreeOK170) (by decide +kernel) (bc (vb 0x590850cd08215a18b1ce20625e1912d20c31db3af3cf2c80eb2ed2713ca vip rfl) (bc (vb 0x202b0880ce10116f08d20627128c2920ed3893cf40b4054043ca viq rfl) vc)) (by decide +kernel)
lemma vgU172 : V 66571997118 15032386566 [62,3968,vfd,4294967556,vhh,34359740448] 8 := va (Q:=15032386566) (M:=66571997118) (A:=[62,3968,vfd,4294967556,vhh,34359740448]) (K:=8) (target:=15032386566) (ngoal:=51539610552) (m60:=vfz) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vg6 : V vhi vh0 [3712,62277025792,vgN5,8724152832,vdi] 8 := va (Q:=vh0) (M:=vhi) (A:=[3712,62277025792,vgN5,8724152832,vdi]) (K:=8) (target:=vh0) (ngoal:=51841600128) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vir : V 61069069824 9261024256 [3584,60129542144,8724152832,vdi] 6 := va (Q:=9261024256) (M:=61069069824) (A:=[3584,60129542144,8724152832,vdi]) (K:=6) (target:=9261024256) (ngoal:=51808045568) (m60:=vgN4) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU179 : V 28353496730 10871636994 [26,1664,436207616,vd5,vgv] 8 := va (Q:=10871636994) (M:=28353496730) (A:=[26,1664,436207616,vd5,vgv]) (K:=8) (target:=10871636994) (ngoal:=17481859736) (m60:=vgN6) (guard:=2080) (binit:=2145) (lanes:=[(27917289114,7),(28353496704,7)]) (by decide +kernel) (bc (vb 0x620e41231ca1cc6e0705742 vir rfl) (bc (vb 129590943919781728 vir rfl) vc)) (by decide +kernel)
lemma vgU180 : V 249660 50180 [60,3840,16644,33288,133152] 7 := va (Q:=50180) (M:=249660) (A:=[60,3840,16644,33288,133152]) (K:=7) (target:=50180) (ngoal:=199480) (m60:=vdt) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU181 : V 939757112 671122432 [56,3584,vf2,vf3,vgNb] 7 := va (Q:=671122432) (M:=939757112) (A:=[56,3584,vf2,vf3,vgNb]) (K:=7) (target:=671122432) (ngoal:=268634680) (m60:=vdt) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU182 : V 1006882560 738247680 [3840,1006632960,67125504,134251008,537004032] 7 := va (Q:=738247680) (M:=1006882560) (A:=[3840,1006632960,67125504,134251008,537004032]) (K:=7) (target:=738247680) (ngoal:=268634880) (m60:=vds) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU183 : V 1006882620 738247684 [60,3840,1006632960,67125508,vf3,vgNb] 9 := va (Q:=738247684) (M:=1006882620) (A:=[60,3840,1006632960,67125508,vf3,vgNb]) (K:=9) (target:=738247684) (ngoal:=268634936) (m60:=vdc) (guard:=133152) (binit:=137313) (lanes:=[(249660,8),(939757112,8),(1006882560,8)]) (by decide +kernel) (bc (vl rfl vgU180) (bc (vl rfl vgU181) (bc (vl rfl vgU182) vc))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU185 : V 67612184510 15770584070 [62,3968,1040187392,vd5,4362076420,vgv,34896611360] 11 := va (Q:=15770584070) (M:=67612184510) (A:=[62,3968,1040187392,vd5,4362076420,vgv,34896611360]) (K:=11) (target:=15770584070) (ngoal:=51841600440) (m60:=0x7ffffffffffffffffffffffff) (guard:=545392672) (binit:=562702498) (lanes:=[(66571997118,9),(58888031616,9),(vhi,9),(28353496730,9),(65431146300,10)]) (by decide +kernel) (bc (vl rfl vgU172) (bc (vb 0x1cc20a6646a26e1723760 vg6 rfl) (bc (vb 129590943919781728 vg6 rfl) (bc (vl rfl vgU179) (bc (vb 63857074779236 vgU183 rfl) vc))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU188 : V 973082298 671089666 [58,3712,33554562,134218248,536872992] 8 := va (Q:=671089666) (M:=973082298) (A:=[58,3712,33554562,134218248,536872992]) (K:=8) (target:=671089666) (ngoal:=301992632) (m60:=vdt) (guard:=32) (binit:=32) (lanes:=[(436209306,8)]) (by decide +kernel) (bc (vb 0x4b0c810c0dd25a05e2636e00e4 vgU0 rfl) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vis : V 851971250 537396226 [50,13107200,838860800,34078850,272630800] 8 := va (Q:=537396226) (M:=851971250) (A:=[50,13107200,838860800,34078850,272630800]) (K:=8) (target:=537396226) (ngoal:=314575024) (m60:=vdt) (guard:=32) (binit:=32) (lanes:=[(838864050,8)]) (by decide +kernel) (bc (vl rfl vkn) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vhu : V 63250108090 11408507906 [58,3712,62277025792,vd5,vgv,34896611360] 10 := va (Q:=11408507906) (M:=63250108090) (A:=[58,3712,62277025792,vd5,vgv,34896611360]) (K:=10) (target:=11408507906) (ngoal:=51841600184) (m60:=vee) (guard:=8521760) (binit:=8788065) (lanes:=[(vhi,9),(28353496730,9),(973082298,9),(54525955250,9)]) (by decide +kernel) (bc (vl rfl vg6) (bc (vb 0x4b0dd12318225a1a02ca6226de0e4785 vgU7 rfl) (bc (vl rfl vgU188) (bc (vb 0x1061da29e2dd4e05a45e3 vis rfl) vc)))) (by decide +kernel)
def vg3 : va2 := (.branch 465 (.branch 217 (.branch 93 (.branch 31 (.leaf (939757112,6,[3584,vf3,537102368,vf2])) (.branch 62 (.leaf (436209306,6,[1664,33554562,134218248,436207616])) (.leaf (939757056,6,[3584,134251008,537102336,vf2])))) (.branch 155 (.branch 124 (.leaf (973316154,6,[vgN9,ve9,537108512,vf4])) (.leaf (704815146,6,[vgN9,ve9,537042976,ve8]))) (.branch 186 (.leaf (402654720,3,[1536,134218240])) (.leaf (167772170,3,[ve7,vem]))))) (.branch 341 (.branch 279 (.branch 248 (.leaf (40970,3,[8194,40960])) (.leaf (805309440,3,[3072,536872960]))) (.branch 310 (.leaf (939527680,4,[3584,134218240,536872960])) (.leaf (167813130,4,[40960,vgN9,vem])))) (.branch 403 (.branch 372 (.leaf (436207642,4,[ve7,167772170,436207616])) (.leaf (570425378,3,[ve7,570425344]))) (.branch 434 (.leaf (99840,3,[1536,33280])) (.leaf (939757112,6,[3584,229376,vf3,vgNb,vf2])))))) (.branch 682 (.branch 558 (.branch 496 (.leaf (973316154,6,[237568,vgN9,ve9,537002016,vf4])) (.branch 527 (.leaf (570564642,4,[139264,vgN9,570425344])) (.leaf (232960,4,[3584,33280,133120])))) (.branch 620 (.branch 589 (.leaf (939757112,7,[3584,232960,vf3,vgNb,vf2])) (.leaf (838860850,4,[ve7,570425378,838860800]))) (.branch 651 (.leaf (973078586,5,[ve7,134217736,570425378,vf4])) (.leaf (99864,4,[1536,33288,99840]))))) (.branch 806 (.branch 744 (.branch 713 (.leaf (99840,3,[33280,98304])) (.leaf (570425378,3,[536870944,570425344]))) (.branch 775 (.leaf (167772170,3,[134217736,vem])) (.leaf (40970,3,[32776,40960])))) (.branch 868 (.branch 837 (.leaf (167813130,4,[40960,ve9,vem])) (.leaf (402654720,3,[134218240,402653184]))) (.branch 899 (.leaf (805309440,3,[536872960,805306368])) (.leaf (939527680,4,[134218240,536872960,vf2])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK196 : vaq 973319866 671122434 vg3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vjg : V 973319866 671122434 [3712,237568,vf4,vgN8,vf3,vgNb] 10 := vg (Q:=671122434) (M:=973319866) (A:=[3712,237568,vf4,vgN8,vf3,vgNb]) (K:=10) (target:=671122434) (ngoal:=302197432) (m60:=vil) (guard:=8521760) (binit:=8788065) (lanes:=[(241338,9),(839068850,9),(436315802,9),(973082298,9)]) (v2 (vd4 vg3) vgTreeOK196) (by decide +kernel) (bc (vb 22532158930624970 vj9 rfl) (bc (vb 0x4b0dd1111451ca1da0502c434c05e152 vj9 rfl) (bc (vb 0x4b0c810c1510dd25a05e10e3c24dc58a5c4 vis rfl) (bc (vb 0x5e0c610c0d81dd2452574dc4c2 vis rfl) vc)))) (by decide +kernel)
lemma vbr : V 119304192 84426752 [28672,vfh,17043456,68173824] 7 := va (Q:=84426752) (M:=119304192) (A:=[28672,vfh,17043456,68173824]) (K:=7) (target:=84426752) (ngoal:=34877440) (m60:=vgN4) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjh : V 91542 17414 [22,8322,16644,90112] 7 := vb 0x5909b11a1d321529431134d vbr rfl
set_option maxRecDepth 10000 in
lemma vji : V 255651840 218677248 [61440,251658240,17043456,68173824,136347648] 8 := va (Q:=218677248) (M:=255651840) (A:=[61440,251658240,17043456,68173824,136347648]) (K:=8) (target:=218677248) (ngoal:=36974592) (m60:=vds) (guard:=32) (binit:=32) (lanes:=[(119304192,8)]) (by decide +kernel) (bc (vl rfl vbr) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU205 : V 124830 50182 [30,122880,8322,16644,33288] 8 := va (Q:=50182) (M:=124830) (A:=[30,122880,8322,16644,33288]) (K:=8) (target:=50182) (ngoal:=74648) (m60:=vgN6) (guard:=32) (binit:=32) (lanes:=[(91542,8)]) (by decide +kernel) (bc (vl rfl vjh) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU207 : V vh1 vhj [30,122880,32212254720,vd6,4294983940,vfl] 10 := va (Q:=vhj) (M:=vh1) (A:=[30,122880,32212254720,vd6,4294983940,vfl]) (K:=10) (target:=vhj) (ngoal:=17179943832) (m60:=vel) (guard:=545392672) (binit:=562436258) (lanes:=[(91542,8),(116508,8),(32212256670,9),(32212379520,9),(27917395610,9)]) (by decide +kernel) (bc (vl rfl vjh) (bc (vb 0x8f0cd10e21525329409b3d941a vbr rfl) (bc (vb 0x4f0900cd10e1d52162532946226636a06e1 vji rfl) (bc (vb 0x1d321525629431134d6206636a16e2 vji rfl) (bc (vb 0xa00ce1082232513a2 vgU205 rfl) vc))))) (by decide +kernel)
lemma vgU208 : V 32767 1697 vgA3 8 := va (Q:=1697) (M:=32767) (A:=vgA3) (K:=8) (target:=1697) (ngoal:=31070) (m60:=1125899906842623) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vit : V 65535 1667 vgA1 8 := va (Q:=1667) (M:=65535) (A:=vgA1) (K:=8) (target:=1667) (ngoal:=63868) (m60:=vil) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjj : V 32767 1699 vgA3 7 := va (Q:=1699) (M:=32767) (A:=vgA3) (K:=7) (target:=1699) (ngoal:=31068) (m60:=vfz) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjk : V 65535 1923 vgA1 7 := va (Q:=1923) (M:=65535) (A:=vgA1) (K:=7) (target:=1923) (ngoal:=63612) (m60:=vee) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjl : V 4095 225 [7,56,448,585,1170] 6 := va (Q:=225) (M:=4095) (A:=[7,56,448,585,1170]) (K:=6) (target:=225) (ngoal:=3870) (m60:=vdt) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vg4 : va2 := (.branch 465 (.branch 217 (.branch 93 (.branch 31 (.leaf (2720,3,[544,2560])) (.branch 62 (.leaf (3264,3,[1088,3072])) (.leaf (3808,4,[544,1088,3584])))) (.branch 155 (.branch 124 (.leaf (41120,3,[160,8224])) (.leaf (170,3,[10,34]))) (.branch 186 (.leaf (172192,4,[160,41120,139296])) (.leaf (49344,3,[192,16448]))))) (.branch 341 (.branch 279 (.branch 248 (.leaf (57568,4,[224,8224,16448])) (.leaf (37008,3,[144,4112]))) (.branch 310 (.leaf (45232,4,[176,4112,8224])) (.leaf (153,3,[9,17])))) (.branch 403 (.branch 372 (.leaf (187,4,[11,17,34])) (.leaf (2720,3,[160,544]))) (.branch 434 (.leaf (170,3,[34,160])) (.leaf (450798,6,[14,224,57344,139298,278596])))))) (.branch 682 (.branch 558 (.branch 496 (.leaf (3264,3,[192,1088])) (.branch 527 (.leaf (450798,6,[224,57344,139298,278606])) (.leaf (3808,4,[224,544,1088])))) (.branch 620 (.branch 589 (.leaf (153,3,[17,144])) (.leaf (187,4,[17,34,176]))) (.branch 651 (.leaf (393454,5,[14,224,262212,393318])) (.leaf (199600,5,[176,2816,65808,197424]))))) (.branch 806 (.branch 744 (.branch 713 (.leaf (57582,6,[224,8226,16462,57344])) (.leaf (131242,4,[160,170,131106]))) (.branch 775 (.leaf (450798,6,[14,57344,139298,278596,278756])) (.leaf (311500,5,[12,192,49164,278596])))) (.branch 868 (.branch 837 (.leaf (104848,5,[144,2304,39168,69904])) (.leaf (244656,6,[2816,45056,69904,70064,139808]))) (.branch 899 (.leaf (450798,6,[14,224,57358,139298,278596])) (.leaf (244656,6,[176,2816,47872,69904,139808])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK220 : vaq vgN4 30339 vg4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU220 : V vgN4 30339 vgA0 10 := vg (Q:=30339) (M:=vgN4) (A:=vgA0) (K:=10) (target:=30339) (ngoal:=1018236) (m60:=0xffffffffffffffffffffffff) (guard:=2233928386592) (binit:=2442268387425) (lanes:=[(908765,9),(987135,9),(768955,8),(978670,8),(1044735,8),(1048560,8),(768944,7)]) (v2 (vd4 vg4) vgTreeOK220) (by decide +kernel) (bc (vb 0x600820c31041511851c62072712882c930a36138b3cc38d46d48e4cf3ec4a24ae890 vgU208 rfl) (bc (vb 0x3203613a23e340d44e48f4d042c46d4ae4f1 vit rfl) (bc (vb 0xb10c31041451a01c62072482902c930a34b3a234c40d44e4ae4cf46c4ed8914634d2 vjj rfl) (bc (vb 0x100480870c91201450840460b12422812c332234b38a34c42e44e48d4cf4ec4ad8914e34924d3 vjj rfl) (bc (vb 0x22d26e2b12d130934a38b3cc3cd44e48f4d07ec8208618a24d24d3 vjk rfl) (bc (vb 0x2e0710ad0d11071452032412822c430b34938a3cc3cf44d48e4d07ec8208618a24924d3 vjk rfl) (bc (vb 0xf06c08e0d11441a31c62022412902c33082c726128930b44a4ad4cc7cd46e8604e24f1492 vjl rfl) vc))))))) (by decide +kernel)
lemma vgU229 : V 11995710155 10888413251 [11,704,vdh,vfc,vd5] 8 := va (Q:=10888413251) (M:=11995710155) (A:=[11,704,vdh,vfc,vd5]) (K:=8) (target:=10888413251) (ngoal:=1107296904) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU230 : V 11998593035 10888937475 [11,2883584,vdh,1090781185,vek] 8 := va (Q:=10888937475) (M:=11998593035) (A:=[11,2883584,vdh,1090781185,vek]) (K:=8) (target:=10888937475) (ngoal:=1109655560) (m60:=vgN6) (guard:=32) (binit:=32) (lanes:=[(11995709451,8)]) (by decide +kernel) (bc (vl rfl vbq) vc) (by decide +kernel)
lemma viu : V 11995710144 10888413248 [704,vdh,vgN7,vgN5] 6 := va (Q:=10888413248) (M:=11995710144) (A:=[704,vdh,vgN7,vgN5]) (K:=6) (target:=10888413248) (ngoal:=1107296896) (m60:=vgN4) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma viv : V 11998593024 10888937472 [2883584,vdh,1090781184,2181562368] 6 := va (Q:=10888937472) (M:=11998593024) (A:=[2883584,vdh,1090781184,2181562368]) (K:=6) (target:=10888937472) (ngoal:=1109655552) (m60:=vgN4) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vfa : V 11998593728 10888937536 [704,2883584,vdh,1090781248,2181562496] 8 := va (Q:=10888937536) (M:=11998593728) (A:=[704,2883584,vdh,1090781248,2181562496]) (K:=8) (target:=10888937536) (ngoal:=1109656192) (m60:=vds) (guard:=2080) (binit:=2145) (lanes:=[(11995710144,7),(11998593024,7)]) (by decide +kernel) (bc (vl rfl viu) (bc (vl rfl viv) vc)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vfu : V 11998593739 10888937539 [11,704,2883584,vdh,1090781249,2181562498] 10 := va (Q:=10888937539) (M:=11998593739) (A:=[11,704,2883584,vdh,1090781249,2181562498]) (K:=10) (target:=10888937539) (ngoal:=1109656200) (m60:=vfg) (guard:=8521760) (binit:=8788065) (lanes:=[(11814044363,9),(11995710155,9),(11998593035,9),(11998593728,9)]) (by decide +kernel) (bc (vl rfl vgU9) (bc (vl rfl vgU229) (bc (vl rfl vgU230) (bc (vl rfl vfa) vc)))) (by decide +kernel)
lemma vgU237 : V 973319866 671122434 [58,3712,vf4,vgN8,vdd,vgNb] 8 := va (Q:=671122434) (M:=973319866) (A:=[58,3712,vf4,vgN8,vdd,vgNb]) (K:=8) (target:=671122434) (ngoal:=302197432) (m60:=vil) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU243 : V 7866270 525318 [30,7864320,524418,1048836,2097672] 8 := va (Q:=525318) (M:=7866270) (A:=[30,7864320,524418,1048836,2097672]) (K:=8) (target:=525318) (ngoal:=7340952) (m60:=vdt) (guard:=32) (binit:=32) (lanes:=[(5768598,8)]) (by decide +kernel) (bc (vb 0x5b09911a1d521329430835738b vbr rfl) vc) (by decide +kernel)
def vgj : vo := (0x800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x150150001860000032cb20002cb2c000db6d8000a00a72072072ac0aeb01d01d01d1800060034000d0028000028d00000d38038e3874075d00a80aaaa9c01c7002a02a02a00071c002c02c02c00150150000a28a32032c800006186000049200001a6800001201200068068000c3000000a00a,0x150000060000000c800000002c00008208000000a020020020400410010010010000060004000d0000000028100000100000e0004005d00000000a800007000000002a00001c000000002c00000150000000a00000c8000000060000012000000680000000120000006800003000000000a,0x10010000082000000208200004104000136100008008200200720800ab00800801d100004002000080008000008800000d10010438200208000800aa08800820002002002000208000400400400010010000028002002080000018000000820000020800000200200008008000820000002002,0x11011000000000002083200008b08000820d800000004004004080082001801801d000000000000000000000000000000030030c3844045d008808aa89801860022022022000410000800800800100100000208220020800000410400000000000104000000000000040040000000000000000,0x22cb20000cb2c0009b6d8000000072000000ac000001d00000000000000000000000000000000000003800000074000000a8000001c0000002a000000000000002c00000000000000000000032000000000000000000000000000000000000000000000000000000000000,0,0x2800000030000000a000000140000002800000030000000c00000018000000300000003000000060000000c0000001800000060000000c0000001800000030000000600000008000000180000002000000040000000c000000100000001800000040000000600000010000000180000003)
def vgKey245 : Nat → List W → Nat := vx (vr 30) vgj
def vgTree245 : va2 := vu 31 30 5 vgj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK245 : vaq 990101243 687899715 vgTree245 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU245 : V 990101243 687899715 [59,3776,989855744,vgNa,vgN8,vdd,vgNb] 11 := vg (Q:=687899715) (M:=990101243) (A:=[59,3776,989855744,vgNa,vgN8,vdd,vgNb]) (K:=11) (target:=687899715) (ngoal:=302201528) (m60:=0xffffffffffffffffffffffff) (guard:=vgNd) (binit:=37103741090) (lanes:=[(973319866,9),(721596459,9),(956538432,9),(45771,8),(104025,8),(178923,9)]) (v2 vgKey245 vgTreeOK245) (by decide +kernel) (bc (vl rfl vgU237) (bc (vb 0x470df1530591da24e3043e24564de6e0 vgU9 rfl) (bc (vb 0xb0590cd1811dd25f2d33e240a4564de6e0 vgU9 rfl) (bc (vb 0x1b0590da18f1cd24e1d52533d4 vbr rfl) (bc (vb 0xf0ce10d19b25a2991153d4413 vbr rfl) (bc (vb 0x20030c50c61941d520e2572902d630844a vgU243 rfl) vc)))))) (by decide +kernel)
lemma vc1 : V 419534400 151028800 [102400,419430400,16781376,268502016] 7 := va (Q:=151028800) (M:=419534400) (A:=[102400,419430400,16781376,268502016]) (K:=7) (target:=151028800) (ngoal:=268505600) (m60:=vgN4) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjm : V 426088000 151028800 [102400,6553600,419430400,17043520,272696320] 8 := va (Q:=151028800) (M:=426088000) (A:=[102400,6553600,419430400,17043520,272696320]) (K:=8) (target:=151028800) (ngoal:=275059200) (m60:=vgN6) (guard:=32) (binit:=32) (lanes:=[(419534400,8)]) (by decide +kernel) (bc (vl rfl vc1) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjn : V 58888031616 7046431744 [3456,905969664,vgN5,vdf,vgNe] 8 := va (Q:=7046431744) (M:=58888031616) (A:=[3456,905969664,vgN5,vdf,vgNe]) (K:=8) (target:=7046431744) (ngoal:=51841599872) (m60:=vgN6) (guard:=32) (binit:=32) (lanes:=[(54525955200,8)]) (by decide +kernel) (bc (vl rfl vgU0) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vhv : V 460175040 151553088 [110592,7077888,452984832,17043520,34087040,272696320] 10 := va (Q:=151553088) (M:=460175040) (A:=[110592,7077888,452984832,17043520,34087040,272696320]) (K:=10) (target:=151553088) (ngoal:=308621952) (m60:=vee) (guard:=545392672) (binit:=562436258) (lanes:=[(2929344,8),(6923904,8),(426088000,9),(460064448,9),(453097152,9)]) (by decide +kernel) (bc (vb 0x1a01e32642942d631a35d3de488 vgU0 rfl) (bc (vb 0x1e32642a02d635d3de41a4cb588 vgU0 rfl) (bc (vl rfl vjm) (bc (vb 0x1a11e32132642a02d64cb58861b65d6de vjn rfl) (bc (vb 0x19c1d629031d35749a vjm rfl) vc))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU257 : V 419534425 151028801 [25,102400,419430400,vgNa,vdd] 8 := va (Q:=151028801) (M:=419534425) (A:=[25,102400,419430400,vgNa,vdd]) (K:=8) (target:=151028801) (ngoal:=268505624) (m60:=vds) (guard:=32) (binit:=32) (lanes:=[(419534400,8)]) (by decide +kernel) (bc (vl rfl vc1) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vix : V 453097179 151028803 [27,110592,452984832,vgNa,vgN8,vdd] 10 := va (Q:=151028803) (M:=453097179) (A:=[27,110592,452984832,vgNa,vgN8,vdd]) (K:=10) (target:=151028803) (ngoal:=302068376) (m60:=vdc) (guard:=545392672) (binit:=562702434) (lanes:=[(419534400,8),(112347,9),(108186,8),(436209306,8),(419534425,9)]) (by decide +kernel) (bc (vl rfl vc1) (bc (vb 0x220600e312419c1da25d29e2d130a3483cb vg6 rfl) (bc (vb 0x4b0cc10812326406035d3de41a vgU0 rfl) (bc (vb 0x4b0cc10812326406065d6de vgU0 rfl) (bc (vl rfl vgU257) vc))))) (by decide +kernel)
lemma vjo : V 4095 427 [7,56,448,585,1170] 7 := va (Q:=427) (M:=4095) (A:=[7,56,448,585,1170]) (K:=7) (target:=427) (ngoal:=3668) (m60:=vds) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU264 : V 9320675 524355 [2240,143360,9175040,266305,532610] 6 := va (Q:=524355) (M:=9320675) (A:=[2240,143360,9175040,266305,532610]) (K:=6) (target:=524355) (ngoal:=8796320) (m60:=vdt) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgk : vo := (0x800040002000100008000400020001000080004000200010000800040002000100008000400020001,0x1bb80ddc00ee00770387f9fc3cdc1c50dd028280198f61670bb003b81c1c01dc0d0d385d9ec2c00cc0505,0x38001c002200070007803c00001c000d0080800880016000b00038001c001c000d00058002c000c0005,0x38001c00044001100808844041c0000d0028000180160000b000088040400440101080886c0400440101,0x888088800e00022010110880844041011000000000220210110011008080110080810590880800000000,0x19980ccc00000000020479203cd4145099000000000440420220000000000000000000000000000000000,0,0x280014000800040002800140008000400018000c000600030002000100008000400018000c00060003)
def vgKey266 : Nat → List W → Nat := vx (vr 16) vgk
def vgTree266 : va2 := vu 17 20 5 vgk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK266 : vaq 65535 1619 vgTree266 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vjp : V 65535 1619 [15,240,3840,4369,8738,18568] 9 := vg (Q:=1619) (M:=65535) (A:=[15,240,3840,4369,8738,18568]) (K:=9) (target:=1619) (ngoal:=63916) (m60:=vee) (guard:=8521760) (binit:=9054369) (lanes:=[(46967,8),(56797,7),(61166,7),(65520,7)]) (v2 vgKey266 vgTreeOK266) (by decide +kernel) (bc (vb 0xda1041451861dd2072482892e330a34b3af3cc35c35f32036232b36c3f1 vjo rfl) (bc (vb 0x2208409612115a1831d521f2602812d332336c3973c52eb1dd1b13af61c6073d930c viz rfl) (bc (vb 0x1c06208409611915f1811d321a2612832d532b3633973c51dd2ec2b13af3c22067ca3cb34c viz rfl) (bc (vb 0x1c0620840850871530811cd2082542822ce20c2183923c63af3da26022c6033f171f7098ab89d vgU264 rfl) vc)))) (by decide +kernel)
lemma vgU275 : V 46892321472 11425284160 [2752,721420288,vgN7,vgN5,vdi] 8 := va (Q:=11425284160) (M:=46892321472) (A:=[2752,721420288,vgN7,vgN5,vdi]) (K:=8) (target:=11425284160) (ngoal:=35467037312) (m60:=vds) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU276 : V vhi vh0 [3712,vf4,vgN5,vgNe,vdi] 7 := va (Q:=vh0) (M:=vhi) (A:=[3712,vf4,vgN5,vgNe,vdi]) (K:=7) (target:=vh0) (ngoal:=51841600128) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma viy : V 11811160779 vhz [11,704,vgt,vfd] 6 := va (Q:=vhz) (M:=11811160779) (A:=[11,704,vgt,vfd]) (K:=6) (target:=vhz) (ngoal:=1073742472) (m60:=vgN4) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU280 : V 10907812490 vh2 [10,640,2621440,vem,2181562498] 6 := va (Q:=vh2) (M:=10907812490) (A:=[10,640,2621440,vem,2181562498]) (K:=6) (target:=vh2) (ngoal:=35652232) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjq : V 10905191050 vh3 [10,640,vem,vd5] 5 := va (Q:=vh3) (M:=10905191050) (A:=[10,640,vem,vd5]) (K:=5) (target:=vh3) (ngoal:=33555080) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU284 : V 9666036297 8589934657 [9,576,2359296,1074004033] 5 := va (Q:=8589934657) (M:=9666036297) (A:=[9,576,2359296,1074004033]) (K:=5) (target:=8589934657) (ngoal:=1076101640) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU287 : V 11811205824 10737451072 [704,45056,1073745984,2147491968] 5 := va (Q:=10737451072) (M:=11811205824) (A:=[704,45056,1073745984,2147491968]) (K:=5) (target:=10737451072) (ngoal:=1073754752) (m60:=vgN4) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgl : vo := (0x20000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001,0xcb2000c800c30000c04510000001964001900c80000c802cb0002c071c0007002aa8000000d34000d00e00000e0000c0003001a68001a00cb2000c80eba000e80320000320090000090155400000060000060030c000300030c000301144000000018000600340000340030c000000900000900e00000e003200003200900000900180000180600000600,0xc800000000c00110000000000001900000000c800000002c00000007000208000000000000d00000000e000080002000000001a00000000c80000000e80020000020010000010005400000040000040000c0000000000000300044000000000000600000000340000c000000000000900000000e000000003200000000900000000180000000600,0x32000000003000000041000000006400190080000080000b00000001c000000208000000010400010080000080000c000000006800000003200000003a000000200000200090000000010400000060000000000c000300000c00000104000000001000040020000020001040000008000008004000004000200000200100000100080000080400000400,0xb20000800430000400000000000164000100c00000c0004b0000402080002002a00000000820000800c00000c000000000000208001a00082000080082000e803200000000000000001040000000000000000208000200010400010000000000000000000000000000000000000000000000008000008002000002000000000000000000000000000000,0x8200008000820000c000000000010400010000000000000820002c041c0007000000000000d00000d0000000000000000000010400010008200008004100004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x8200008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0xc000000006000000001800000001800000000a000000006000000002800000001000000000c000000005000000001800000001400000000c000000007000000002000000000c0000000080000000030000000028000000010000000006000000003000000001800000000c000000006000000004000000002000000000c000000006000000003)
def vgKey289 : Nat → List W → Nat := vx (vr 36) vgl
def vgTree289 : va2 := vu 37 30 5 vgl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK289 : vaq 64340627136 11425285184 vgTree289 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vjr : V 64340627136 11425285184 [3776,989855744,vgN7,vgN5,vgNe,vdi] 10 := vg (Q:=11425285184) (M:=64340627136) (A:=[3776,989855744,vgN7,vgN5,vgNe,vdi]) (K:=10) (target:=11425285184) (ngoal:=52915341952) (m60:=vfg) (guard:=585610922974906400) (binit:=658812287255460001) (lanes:=[(46892321472,9),(vhi,8),(11995710144,7),(62159588928,9),(27262977600,7),(64340623360,7),(29444014080,6),(61203287616,6),(63250104320,6),(28353496704,6)]) (v2 vgKey289 vgTreeOK289) (by decide +kernel) (bc (vl rfl vgU275) (bc (vl rfl vgU276) (bc (vl rfl viu) (bc (vb 0xb0590e31811dd25f2d34de5646e0244 vgU9 rfl) (bc (vb 0xb0590e31811dd25f6e0244 viy rfl) (bc (vb 0x590df1dd2634de5646e0 vgU280 rfl) (bc (vb 25066605375796960 vjq rfl) (bc (vb 0xb0e318125f2d3564244 vgU284 rfl) (bc (vb 26474323856733920 vjq rfl) (bc (vb 111237399622567843 vgU287 rfl) vc)))))))))) (by decide +kernel)
lemma vgU291 : V 7635496967 6526877703 [7,28672,1835008,7516192768,1090785281,vff] 8 := va (Q:=6526877703) (M:=7635496967) (A:=[7,28672,1835008,7516192768,1090785281,vff]) (K:=8) (target:=6526877703) (ngoal:=1108619264) (m60:=vfz) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU292 : V 41449840678 7046971398 [38,155648,9961472,40802189312,vff,34905128992] 8 := va (Q:=7046971398) (M:=41449840678) (A:=[38,155648,9961472,40802189312,vff,34905128992]) (K:=8) (target:=7046971398) (ngoal:=34402869280) (m60:=vfg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhw : V 11995755200 10888446016 [704,45056,vdh,1090523200,2181046400] 7 := va (Q:=10888446016) (M:=11995755200) (A:=[704,45056,vdh,1090523200,2181046400]) (K:=7) (target:=10888446016) (ngoal:=1107309184) (m60:=vds) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjs : V 654471207 vf1 [39,159744,16781313,vgN9,537002016] 7 := va (Q:=vf1) (M:=654471207) (A:=[39,159744,16781313,vgN9,537002016]) (K:=7) (target:=vf1) (ngoal:=33697824) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU297 : V 42530402343 7063224327 [39,159744,vdg,1090523137,2181046274,34896740384] 9 := va (Q:=7063224327) (M:=42530402343) (A:=[39,159744,vdg,1090523137,2181046274,34896740384]) (K:=9) (target:=7063224327) (ngoal:=35467178016) (m60:=vdc) (guard:=32) (binit:=33) (lanes:=[(654471207,8)]) (by decide +kernel) (bc (vl rfl vjs) vc) (by decide +kernel)
lemma vgU298 : V 7635468295 6526861319 [7,1835008,7516192768,1090781185,vek] 7 := va (Q:=6526861319) (M:=7635468295) (A:=[7,1835008,7516192768,1090781185,vek]) (K:=7) (target:=6526861319) (ngoal:=1108606976) (m60:=vdt) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU299 : V 41449685030 7046955014 [38,9961472,40802189312,vek,34904997920] 7 := va (Q:=7046955014) (M:=41449685030) (A:=[38,9961472,40802189312,vek,34904997920]) (K:=7) (target:=7046955014) (ngoal:=34402730016) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjt : V 42530242599 7063207943 [39,vdg,vej,vgNf,34896609312] 7 := va (Q:=7063207943) (M:=42530242599) (A:=[39,vdg,vej,vgNf,34896609312]) (K:=7) (target:=7063207943) (ngoal:=35467034656) (m60:=vdt) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU301 : V 42540466215 7063732231 [39,vgNc,vdg,1090781185,vek,34904997920] 9 := va (Q:=7063732231) (M:=42540466215) (A:=[39,vgNc,vdg,1090781185,vek,34904997920]) (K:=9) (target:=7063732231) (ngoal:=35476733984) (m60:=vdc) (guard:=133152) (binit:=137313) (lanes:=[(7635468295,8),(41449685030,8),(42530242599,8)]) (by decide +kernel) (bc (vl rfl vgU298) (bc (vl rfl vgU299) (bc (vl rfl vjt) vc))) (by decide +kernel)
lemma vgU303 : V 7633633728 6526337088 [448,vfh,vgN7,vgN5,vdf] 6 := va (Q:=6526337088) (M:=7633633728) (A:=[448,vfh,vgN7,vgN5,vdf]) (K:=6) (target:=6526337088) (ngoal:=1107296640) (m60:=vgN4) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU305 : V 664694823 621297671 [39,159744,vgNc,17043457,34086914,545390624] 9 := va (Q:=621297671) (M:=664694823) (A:=[39,159744,vgNc,17043457,34086914,545390624]) (K:=9) (target:=621297671) (ngoal:=43397152) (m60:=vel) (guard:=133152) (binit:=141409) (lanes:=[(654471207,8),(647651366,8),(596377635,7)]) (by decide +kernel) (bc (vl rfl vjs) (bc (vb 0x5909c15a1941d825531234d39015f6a2760 vhw rfl) (bc (vb 0x1b05915a1941d821306115f760 vgU303 rfl) vc))) (by decide +kernel)
def vgm : vo := (0x20000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001,0x492480489a69800000e38e0000000269809928128004a90090002401144000006186000001861860000c3003000001861800269a6000001861800000c3000000001860000269a60000000c3000001c71c00000e3800000269a69800134c0000008a2000000011440000071c7000001860000009a6980000001860000001860000134d34c0001c71c7000,0x48082080000020820000000000009800000004a0000000240004400000000600000000006000000003000000001800000260000000018000004100000000006000000026000000003000000001c00000208000000000098000104000000082000000000440000000070000010400000000098000000006000000006000000013000000001c0000,0x48000820800000041040000000020800800128004a000900024010400000041040000000018000004100100000006000002082000000820800000c00000000008200002082000000008200000041040000041000000000260000104000000088000000000104000001041000001800000000820800000010400000008200000104104000041041000,0x12000489800000000e0000000000208008008008000280080002000000000006000000000820820000c0000000000820800208200000018000000000000000000000000024924000000000000001451400000e000000002082080013000000000000000000000000000208200000000000000820800000000000000000000000010414c000082082000,0x410400409809800000e00e000000026000990010000400000000000000000000000000000180000000000000000000000000249240000000000000000000000000000000026000000000000000001c0000000000000000228a28800000000000000000000000000000007000000000000000009800000000000000000000000001041040000082087000,0x260000000000000000000000000000000000000000000000000000000000000000000000002600000000000000000000000000000000000000000000000000000000000000000000000000000000013000000001c0000000,0xa0000000060000000030000000018000000008000000003000000001800000001000000000a00000000400000000200000000180000000080000000030000000018000000018000000006000000006000000002000000001c0000000080000000030000000018000000018000000006000000006000000001800000000c00000000e000000007)
def vgKey306 : Nat → List W → Nat := vx (vr 36) vgm
def vgTree306 : va2 := vu 37 30 5 vgm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK306 : vaq 42540625959 7063748615 vgTree306 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU306 : V 42540625959 7063748615 [39,159744,vgNc,vdg,1090785281,vff,34905128992] 11 := vg (Q:=7063748615) (M:=42540625959) (A:=[39,159744,vgNc,vdg,1090785281,vff,34905128992]) (K:=11) (target:=7063748615) (ngoal:=35476877344) (m60:=0xfffffffffffffffffffffffff) (guard:=2233928386592) (binit:=2303739181218) (lanes:=[(7635496967,9),(41449840678,9),(7635496960,8),(41449840640,8),(42530402343,10),(42540466215,10),(664694823,10)]) (v2 vgKey306 vgTreeOK306) (by decide +kernel) (bc (vl rfl vgU291) (bc (vl rfl vgU292) (bc (vb 0x1941d325530e39062065f6a26e1 vhw rfl) (bc (vb 0x1941d825531234d39061e65f6a26e1620664 vhw rfl) (bc (vl rfl vgU297) (bc (vl rfl vgU301) (bc (vl rfl vgU305) vc))))))) (by decide +kernel)
lemma vgU308 : V 906194358 603997190 [54,3456,905969664,vgN8,vdd,vgNb] 8 := va (Q:=603997190) (M:=906194358) (A:=[54,3456,905969664,vgN8,vdd,vgNb]) (K:=8) (target:=603997190) (ngoal:=302197168) (m60:=vee) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vju : V 95703 17479 [23,1472,4161,8322,66576] 8 := vb 0x20140a00cd10818111321f2512873563a2 vgU9 rfl
set_option maxRecDepth 10000 in
lemma vgU311 : V 922972215 vf1 [55,922746880,16781313,vgN9,268501008,537002016] 8 := va (Q:=vf1) (M:=922972215) (A:=[55,922746880,16781313,vgN9,268501008,537002016]) (K:=8) (target:=vf1) (ngoal:=302198832) (m60:=vfg) (guard:=32) (binit:=32) (lanes:=[(654471207,8)]) (by decide +kernel) (bc (vl rfl vip) vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjv : V 228855 17479 [55,3520,4161,8322,66576,133152] 9 := va (Q:=17479) (M:=228855) (A:=[55,3520,4161,8322,66576,133152]) (K:=9) (target:=17479) (ngoal:=211376) (m60:=vfz) (guard:=32) (binit:=32) (lanes:=[(95703,9)]) (by decide +kernel) (bc (vl rfl vju) vc) (by decide +kernel)
lemma vgU314 : V 117469639 83902535 [7,448,vfh,vgNa,vgN8] 6 := va (Q:=83902535) (M:=117469639) (A:=[7,448,vfh,vgNa,vgN8]) (K:=6) (target:=83902535) (ngoal:=33567104) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU316 : V vfi vfj [39,2496,vde,vgNa,vgN8,vgNb] 9 := va (Q:=vfj) (M:=vfi) (A:=[39,2496,vde,vgNa,vgN8,vgNb]) (K:=9) (target:=vfj) (ngoal:=33700256) (m60:=vel) (guard:=8521760) (binit:=8792161) (lanes:=[(162279,8),(654471207,8),(117469639,7),(654473664,8)]) (by decide +kernel) (bc (vl rfl viq) (bc (vl rfl vip) (bc (vl rfl vgU314) (bc (vb 28849506920307671890 viq rfl) vc)))) (by decide +kernel)
def vgn : vo := (0x2000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x2cb2cd00d3400000a280370370006c06c06cd80db6013013013260260264c04c00000098098b0002c01600058000000a28d00d3400b80b80bb503503500028a0050001400000b2cb36036036,0x2c000034000008200030030000000006c0800b600000001300000026040040000000009810002c0000005800000082000003400000000b8000003500000a000000140000002c000000036,0xb0040041000000a000110110000400400440041001001001002002002400400000000800880002000200008000000a0040041000080080081001001000208004000100000002cb02002002,0x20820c00c3000000000020020000200200208808b6011011011220220224c0000000008008000000001000040000000000800820001001001110110110000000000000000000104110010010,0x24924d000000000000003700000044044044d8000001300000026000000000000000000000000000000000000000000000d00034008808808a00200200000000000000000000820820020020,0x6c0000000000000000000000000000000000000000000000000000000000000000000000000000b800000350000000000000000000000000000036000000,0xc000000180000001800000060000000c00000018000000280000005000000060000000c0000001800000040000000600000018000000300000006000000060000000c000000300000006)
def vgKey317 : Nat → List W → Nat := vx (vr 30) vgn
def vgTree317 : va2 := vu 31 20 5 vgn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK317 : vaq 922975735 vf0 vgTree317 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU317 : V 922975735 vf0 [55,3520,922746880,vgNa,vgN8,vdd,vgNb] 11 := vg (Q:=vf0) (M:=922975735) (A:=[55,3520,922746880,vgNa,vgN8,vdd,vgNb]) (K:=11) (target:=vf0) (ngoal:=302201264) (m60:=0x7ffffffffffffffffffffffff) (guard:=2233928386592) (binit:=2303738914978) (lanes:=[(906194358,9),(95703,9),(889412928,9),(922972215,9),(228855,10),(922975680,10),(vfi,10)]) (v2 vgKey317 vgTreeOK317) (by decide +kernel) (bc (vl rfl vgU308) (bc (vl rfl vju) (bc (vb 0xb0590cd1811dd21f2512d33a24564de6a0 vgU9 rfl) (bc (vl rfl vgU311) (bc (vl rfl vjv) (bc (vb 0x1905e09b11d15a1cc352 vjv rfl) (bc (vl rfl vgU316) vc))))))) (by decide +kernel)
lemma vgU319 : V vh1 vhj [1920,122880,32212254720,vd6,vfl,vh4] 8 := va (Q:=vhj) (M:=vh1) (A:=[1920,122880,32212254720,vd6,vfl,vh4]) (K:=8) (target:=vhj) (ngoal:=17179943832) (m60:=vel) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU320 : V 59978547255 7063207943 [55,59055800320,vej,vgNf,17448304656,34896609312] 8 := va (Q:=7063207943) (M:=59978547255) (A:=[55,59055800320,vej,vgNf,17448304656,34896609312]) (K:=8) (target:=7063207943) (ngoal:=52915339312) (m60:=vfg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vjw : V 7516221895 6442467399 [448,28672,7516192768,vfm,vd6] 7 := va (Q:=6442467399) (M:=7516221895) (A:=[448,28672,7516192768,vfm,vd6]) (K:=7) (target:=6442467399) (ngoal:=1073754496) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU326 : V 42540466176 7063732224 [vgNc,vdg,1090781184,2181562368,34904997888] 7 := va (Q:=7063732224) (M:=42540466176) (A:=[vgNc,vdg,1090781184,2181562368,34904997888]) (K:=7) (target:=7063732224) (ngoal:=35476733952) (m60:=vds) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU329 : V 24696157655 6442468423 [1472,94208,24696061952,vfm,vd6,vh4] 9 := va (Q:=6442468423) (M:=24696157655) (A:=[1472,94208,24696061952,vfm,vd6,vh4]) (K:=9) (target:=6442468423) (ngoal:=18253689232) (m60:=vel) (guard:=8521760) (binit:=9050209) (lanes:=[(7516221895,8),(95703,8),(22548665685,8),(87381,7)]) (by decide +kernel) (bc (vl rfl vjw) (bc (vb 0x1c0500a210a1991cd21f2871da3a0408 vhw rfl) (bc (vb 0x2109b1151a021a29431f3994135e3741324 vgU326 rfl) (bc (vb 0x1c0a210a1991d121f28731a3a0 viu rfl) vc)))) (by decide +kernel)
lemma vgU330 : V 42530245056 7063208000 [2496,vdg,vgN7,vgN5,vdi] 7 := va (Q:=7063208000) (M:=42530245056) (A:=[2496,vdg,vgN7,vgN5,vdi]) (K:=7) (target:=7063208000) (ngoal:=35467037056) (m60:=vds) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU335 : V 16106189775 15032434759 [960,61440,16106127360,vfm,vd6,vfl] 9 := va (Q:=15032434759) (M:=16106189775) (A:=[960,61440,16106127360,vfm,vd6,vfl]) (K:=9) (target:=15032434759) (ngoal:=1073755016) (m60:=vdc) (guard:=545392672) (binit:=579475553) (lanes:=[(7516221895,8),(62415,8),(16106188815,8),(54093,7),(13958644557,7)]) (by decide +kernel) (bc (vl rfl vjw) (bc (vb 0x1905e09b0da1cc24831f3643a13e0 vgU330 rfl) (bc (vb 0x1e05909b0da14e32415f3a13e006208f010 vjt rfl) (bc (vb 0x200a20df19421625331a39c3d9 viv rfl) (bc (vb 0x200a20df1942162536036446e1 viv rfl) vc))))) (by decide +kernel)
def vgo : vo := (0x1000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001,0x28000a00a00000a00a00000e00e38000e00e28000a28a00000e00e00000a28a2c000b00b0c00030c30c00000c328000a00a00000a00a0000071c000001c70000001860000001c71c00001658074000001d34000000d00001c71c00001658000001554000000514000001450000001d01d00000f00f38000e00e00001e01e24000900924000000950000050034000d00d00000900934000000d00000d00d00000e00e,0xa00000000200200000200200000e00000000a00000000800800000828800000b0000000000c00000000c000000a0000000080080000001c000000070000000060000000070000000258004000000104000000100000070000000058000000054000000014000000050000000100100000100100000e00000000200200000900004000000100000050000000d000000001001040000001000001001000002002,0x8000200200000a00000000a00a20000800820000828800000a00a00000a00004000100100000300004000004120000800800000a000000001040000010400000010400000010410000010400200000008200000008000008208000002080000001040000001040000010400000009009000002002080002002000008008040001001240000000400000400040001001000009000240000009000009009000008008,0x28000000000000000000000e00028000a00a28000000000000e0000000000002000080080400010410c000000028000000000000000000000208000000000000000000000001c70000000000040000001034000000000001041000001040000001040000000000000000000000001001000000900920000800800001001024000000000000000000000000024000900900000000034000000000000d00000000e000,0x3800000000000000000000000000000000002c00000000c000000000000000000000000000000000000000000000000000000000000000001c70800000000074000000000000000000001c70000000000000000000000000000000000000000001d00000000f00038000000000001e000000000000000000000000000000340000000000000000000000000000000000000000000,0,0x4000000003000000005000000005000000004000000004000000003000000006000000005000000004000000004000000003000000004000000003000000003000000006000000003000000005000000004000000006000000004000000004000000003000000003000000006000000006000000005000000005000000004000000003000000003000000006000000003000000005000000005000000004)
def vgKey336 : Nat → List W → Nat := vx (vr 35) vgo
def vgTree336 : va2 := vu 36 36 6 vgo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK336 : vaq 33286125535 15032435783 vgTree336 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU336 : V 33286125535 15032435783 [1984,126976,33285996544,vfm,vd6,vfl,vh4] 11 := vg (Q:=15032435783) (M:=33286125535) (A:=[1984,126976,33285996544,vfm,vd6,vfl,vh4]) (K:=11) (target:=15032435783) (ngoal:=18253689752) (m60:=0xfffffffffffffffffffffffff) (guard:=vgNd) (binit:=35996182690) (lanes:=[(vh1,9),(33286123551,9),(120669,9),(31138514781,9),(24696157655,10),(16106189775,10)]) (v2 vgKey336 vgTreeOK336) (by decide +kernel) (bc (vl rfl vgU319) (bc (vb 0x1e05909b0da11d14e32415f3a13e042306208f111010 vgU320 rfl) (bc (vb 0x1c0a20d610a1991d121f11328731a3a03d4 vfa rfl) (bc (vb 0x1c0a20d610a1991e321f1132874c36497e1 vfa rfl) (bc (vl rfl vgU329) (bc (vl rfl vgU335) vc)))))) (by decide +kernel)
lemma vjx : V 32767 1237 [7,56,448,3584,4681,10532] 8 := va (Q:=1237) (M:=32767) (A:=[7,56,448,3584,4681,10532]) (K:=8) (target:=1237) (ngoal:=31530) (m60:=vfz) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU341 : V 46171077355 10737451075 [2752,176128,46170898432,vfm,vd6,vfl] 8 := va (Q:=10737451075) (M:=46171077355) (A:=[2752,176128,46170898432,vfm,vd6,vfl]) (K:=8) (target:=10737451075) (ngoal:=35433626280) (m60:=vee) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgp : vo := (0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,0x2806e9740340ee00377000078003fc006ee007ff003ff801434341ba1a5dd0d07077133030dc1dc40ccc3770703fc000ee007ff003070710303001c1c00c0c007070383b8001fe6e0ee0003b830030ffe00000ee00606000374000aa000cc,0x680003400e000070000180003c0000e0000f00007800034000001200009000070030000001c000c000700003c0000e0000f00007000030000040400808000070000200001e000080000380003001e000000e000060000340000a0000c,0x68034000022000700000480008800222001f1000888004040401a0000d00010110030301c00000c0000707004400022000f000007070030300101000c000010100038000022000e0000088200201e00000022004040000440002200088,0x200441200200440011100000000264002e2002220011100142424132121d101040440300004404400c0c0700000880004400111001010110202001c000000000404008088000440e000000110000002220000088000000002200000000000,0x200661300300e200333000000003c40044400599002cc801434001a20259909040741220209011040888111010220000000022200204040000000000000000000000202200011022022000000000004440000000000000000000000000000,0x2fc80000000000000000007000000000901d00000024404000000000004880000000000000000000000000000038000000004808800000000000b320000000000000000000000000000,0x28000140000800005000018000100000800004000028000140000a00005000028000140000a00005000030000140000800006000028000100000800003000020000140000a000050000200000c0000a00004000018000100000600003)
def vgKey343 : Nat → List W → Nat := vx (vr 20) vgp
def vgTree343 : va2 := vu 21 36 6 vgp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK343 : vaq vgN4 25929 vgTree343 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU343 : V vgN4 25929 [15,240,3840,61440,69905,139810,297096] 10 := vg (Q:=25929) (M:=vgN4) (A:=[15,240,3840,61440,69905,139810,297096]) (K:=10) (target:=25929) (ngoal:=1022646) (m60:=0x7ffffffffffffffffffffff) (guard:=8521760) (binit:=8788065) (lanes:=[(751479,9),(908765,9),(987135,9),(1048335,9)]) (v2 vgKey343 vgTreeOK343) (by decide +kernel) (bc (vb 0xb0510850d908814e18209a20724d2dd24914f1433e324c4af4c60e14ca6844eb7f14e0 vko rfl) (bc (vb 0x5b0820c310416f1851c620725a2882c930a36038b3cc40d46c48e4cf62141f3eb7234314917104d3 vjx rfl) (bc (vb 0x5308d0c71041561101ca2031d528f2c92df3602a112340645804c4d21da40e4ec1d169d6af0451eb05b1c24f1 viw rfl) (bc (vb 0x2204a08409012315d18f1d12200482822ce31f2c72c108d2a444c4924c66036894ec6056b149948b4ab49b4ef4d3 vgU341 rfl) vc)))) (by decide +kernel)
lemma vgU356 : V 238608398 201900038 [14,57344,234881024,68173828,vfk] 7 := va (Q:=201900038) (M:=238608398) (A:=[14,57344,234881024,68173828,vfk]) (K:=7) (target:=201900038) (ngoal:=36708360) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU359 : V 255651855 218677255 [15,61440,251658240,17043457,68173828,vfk] 10 := va (Q:=218677255) (M:=255651855) (A:=[15,61440,251658240,17043457,68173828,vfk]) (K:=10) (target:=218677255) (ngoal:=36974600) (m60:=vdc) (guard:=545392672) (binit:=579217570) (lanes:=[(119304192,8),(238608398,8),(255590415,8),(3993615,9),(187478016,8)]) (by decide +kernel) (bc (vl rfl vbr) (bc (vl rfl vgU356) (bc (vl rfl vki) (bc (vb 0x140600820c81900d524d25335f3812563a2 vgU9 rfl) (bc (vb 15306155676 vbr rfl) vc))))) (by decide +kernel)
lemma vgU363 : V 50466058287 15032434695 [192512,50465865728,1073745921,2147491842,4294983684,8589967368] 8 := va (Q:=15032434695) (M:=50466058287) (A:=[192512,50465865728,1073745921,2147491842,4294983684,8589967368]) (K:=8) (target:=15032434695) (ngoal:=35433623592) (m60:=vfg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU365 : V 32767 1931 [7,56,448,3584,5266,10532] 8 := va (Q:=1931) (M:=32767) (A:=[7,56,448,3584,5266,10532]) (K:=8) (target:=1931) (ngoal:=30836) (m60:=vfg) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU368 : V 65535 3603 [15,240,3840,4642,9284,18568] 8 := va (Q:=3603) (M:=65535) (A:=[15,240,3840,4642,9284,18568]) (K:=8) (target:=3603) (ngoal:=61932) (m60:=vee) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU370 : V vgN4 32275 [15,240,3840,61440,74274,148548,297096] 10 := va (Q:=32275) (M:=vgN4) (A:=[15,240,3840,61440,74274,148548,297096]) (K:=10) (target:=32275) (ngoal:=1016300) (m60:=0x7ffffffffffffffffffffffff) (guard:=8521760) (binit:=8788065) (lanes:=[(751479,9),(900027,9),(974301,9),(987135,9)]) (by decide +kernel) (bc (vb 0x202008e0f110115f18d1d82042622902de1831a12ad4244b04c651454764968a6cb11611a41c vgU363 rfl) (bc (vb 0x940c31041451961c620724829c2c930a34b3a23cc40d46e48e40f5183da51b3de5204a13e452d4b0431511 vgU365 rfl) (bc (vb 0x506108408600b09518a1cc2021a01c33083543873c942d44d48e48f45955c5db4625df55e7245635d64ab3ef45d4504ae4924b0 vjx rfl) (bc (vb 0x3203613a23e440d44e48f4d042d46e4b04f1 vgU368 rfl) vc)))) (by decide +kernel)
lemma vgU381 : V 7518028231 6442975303 [7,448,1835008,2148008066,4296016132] 7 := va (Q:=6442975303) (M:=7518028231) (A:=[7,448,1835008,2148008066,4296016132]) (K:=7) (target:=6442975303) (ngoal:=1075052928) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU384 : V 32220120960 15032910848 [1920,7864320,2148008064,4296016128,8592032256] 7 := va (Q:=15032910848) (M:=32220120960) (A:=[1920,7864320,2148008064,4296016128,8592032256]) (K:=7) (target:=15032910848) (ngoal:=17187210112) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vg5 : va2 := (.branch 400 (.branch 200 (.branch 80 (.branch 40 (.leaf (5368709440,3,[320,4294967552])) (.leaf (9663676992,3,[576,8589935104]))) (.branch 120 (.leaf (3221225664,3,[192,2147483776])) (.branch 160 (.leaf (5370020160,4,[320,1310720,4296016128])) (.leaf (9666036288,4,[576,2359296,8592032256]))))) (.branch 280 (.branch 240 (.leaf (9663676425,3,[9,8589934600])) (.leaf (11814044352,6,[704,2883584,2148008064,8592032256]))) (.branch 320 (.leaf (13958644544,4,[832,4294967552,8589935104])) (.branch 360 (.leaf (7518028224,6,[448,1835456,2148008064,4296016128])) (.leaf (786624,3,[192,524416])))))) (.branch 600 (.branch 480 (.branch 440 (.leaf (13958644557,6,[13,832,4294967556,vhh])) (.leaf (9666035721,4,[9,2359296,8592031752]))) (.branch 520 (.leaf (5370020160,5,[1310720,4296016128,5370019840])) (.branch 560 (.leaf (9666036288,5,[2359296,8592032256,9666035712])) (.leaf (5368709440,3,[4294967552,5368709120]))))) (.branch 680 (.branch 640 (.leaf (9663676992,3,[8589935104,9663676416])) (.leaf (7518028224,6,[448,1835008,2148008064,4296016128,7518027776]))) (.branch 720 (.leaf (7516193216,5,[448,2147483776,3221225664])) (.branch 760 (.leaf (13958644544,4,[4294967552,8589935104,13958643712])) (.leaf (9666035721,5,[2359296,8592031752,9666035712])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK387 : vaq 16110060495 15032909895 vg5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU387 : V 16110060495 15032909895 [15,960,3932160,2148008066,4296016132,8592032264] 10 := vg (Q:=15032909895) (M:=16110060495) (A:=[15,960,3932160,2148008066,4296016132,8592032264]) (K:=10) (target:=15032909895) (ngoal:=1077150600) (m60:=vel) (guard:=545392672) (binit:=596256930) (lanes:=[(7518028231,8),(11811160779,8),(13958644557,8),(16110060480,8),(7518028224,7)]) (v2 (marker5 vg5) vgTreeOK387) (by decide +kernel) (bc (vl rfl vgU381) (bc (vb 0x1c0590dd1901cd2512a21a025f vc1 rfl) (bc (vb 0x1c0990dd19020d2512a21a125f vc1 rfl) (bc (vb 6631815075 vgU384 rfl) (bc (vb 0x18b1ca20c4a34e25246e071f761 vir rfl) vc))))) (by decide +kernel)
lemma vjy : V 25081939392 6526338112 [1472,24696061952,vgN7,vgN5,vdf] 8 := va (Q:=6526338112) (M:=25081939392) (A:=[1472,24696061952,vgN7,vgN5,vdf]) (K:=8) (target:=6526338112) (ngoal:=18555601280) (m60:=vds) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU390 : V 57797512512 4915725376 [3392,56908316672,vgN7,vdf,vdi] 8 := va (Q:=4915725376) (M:=57797512512) (A:=[3392,56908316672,vgN7,vdf,vdi]) (K:=8) (target:=4915725376) (ngoal:=52881787136) (m60:=vds) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU393 : V 59978550720 7063209024 [3520,59055800320,vgN7,vgN5,vdf,vdi] 10 := va (Q:=7063209024) (M:=59978550720) (A:=[3520,59055800320,vgN7,vgN5,vdf,vdi]) (K:=10) (target:=7063209024) (ngoal:=52915341696) (m60:=vfg) (guard:=8521760) (binit:=8788065) (lanes:=[(25081939392,9),(57797512512,9),(58888031616,9),(55616474304,9)]) (by decide +kernel) (bc (vl rfl vjy) (bc (vl rfl vgU390) (bc (vb 8764639266 vg6 rfl) (bc (vb 0x19b1dd21f29e2da6212e31e42a0 vjn rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vi0 : V 65535 3403 [4103,8248,16832,585,1170,2340] 9 := va (Q:=3403) (M:=65535) (A:=[4103,8248,16832,585,1170,2340]) (K:=9) (target:=3403) (ngoal:=62132) (m60:=vdc) (guard:=2080) (binit:=2145) (lanes:=[(48703,8),(57287,8)]) (by decide +kernel) (bc (vb 0x8408710814a09911a21c15f2a02e230634c3a93e43253663f1 vi9 rfl) (bc (vb 0x4408705f12016b0821c52082432862c930a36638b3cc6e231c3ec33190da0fa253e9 vjo rfl) vc)) (by decide +kernel)
lemma vgU418 : V 255 229 [3,76,21,42] 5 := va (Q:=229) (M:=255) (A:=[3,76,21,42]) (K:=5) (target:=229) (ngoal:=26) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU420 : V 255 216 [3,76,21,42] 5 := va (Q:=216) (M:=255) (A:=[3,76,21,42]) (K:=5) (target:=216) (ngoal:=39) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU422 : V 10907811850 vh2 [10,2621440,vem,vek] 5 := va (Q:=vh2) (M:=10907811850) (A:=[10,2621440,vem,vek]) (K:=5) (target:=vh2) (ngoal:=35651592) (m60:=32767) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU424 : V 10905190410 vh3 [10,vem,vgNf] 4 := va (Q:=vh3) (M:=10905190410) (A:=[10,vem,vgNf]) (K:=4) (target:=vh3) (ngoal:=33554440) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vjz : V 2047 1705 [7,568,73,146,292] 8 := va (Q:=1705) (M:=2047) (A:=[7,568,73,146,292]) (K:=8) (target:=1705) (ngoal:=342) (m60:=1073741823) (guard:=8521760) (binit:=9316514) (lanes:=[(1755,6),(1974,6),(2040,6),(1752,5)]) (by decide +kernel) (bc (vb 0x8c0c310415e1851c622424728825925a25f2a02692b1 vgU418 rfl) (bc (vb 0x290410820d910314419f1c52062472882da21e2e022427128a vgU420 rfl) (bc (vb 0x704808c0c211a15400401c2162602a215e22461f0296012592b1 vgU422 rfl) (bc (vb 0x704808c0c211a15e00401c2242602a261f0296012592b1 vgU424 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU437 : V 46892318763 11425284099 [43,46170898432,vej,vgNf,8724152328] 8 := va (Q:=11425284099) (M:=46892318763) (A:=[43,46170898432,vej,vgNf,8724152328]) (K:=8) (target:=11425284099) (ngoal:=35467034664) (m60:=vgN6) (guard:=2080) (binit:=2145) (lanes:=[(38168166435,7),(45801799722,7)]) (by decide +kernel) (bc (vb 0x20c61991da2641a01df762 viy rfl) (bc (vb 0x1c0470c814a05e0e465f020062 viy rfl) vc)) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vj0 : V vgN4 21775 [32775,65592,131520,290816,4681,9362,18724] 10 := va (Q:=21775) (M:=vgN4) (A:=[32775,65592,131520,290816,4681,9362,18724]) (K:=10) (target:=21775) (ngoal:=1026800) (m60:=0xffffffffffffffffffffffff) (guard:=8521760) (binit:=8788065) (lanes:=[(757759,9),(917055,9),(982983,9),(1015800,9)]) (by decide +kernel) (bc (vb 0xc71081490cd10e14f2532942d50d911a15b3c640c2692984262b13e5 vj7 rfl) (bc (vb 0x20c60c70eb1ec22d24e28d2cf28a2892cb3c440846748c4d05245e66146536a579a7d981b5298315d1520 vim rfl) (bc (vb 0x30410d511815f1c520624f28d2ce2c93c442644848c4d04e44676146536a57db8198297f1820aadaeb vim rfl) (bc (vb 0x3106e0990c11491831c714b24414830234638a3e540d44f48e4d05114ac6536ad4db955992a1aa264e94e7 vit rfl) vc)))) (by decide +kernel)
lemma vgU447 : V 1023 114 [7,56,73,146,292] 6 := va (Q:=114) (M:=1023) (A:=[7,56,73,146,292]) (K:=6) (target:=114) (ngoal:=909) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vj1 : V 61069069880 9261024256 [56,3584,vf2,vgv,vgs] 6 := va (Q:=9261024256) (M:=61069069880) (A:=[56,3584,vf2,vgv,vgs]) (K:=6) (target:=9261024256) (ngoal:=51808045624) (m60:=vdt) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vj2 : V 56706993408 4898948096 [3328,872415232,vdf,vgNe] 5 := va (Q:=4898948096) (M:=56706993408) (A:=[3328,872415232,vdf,vgNe]) (K:=5) (target:=4898948096) (ngoal:=51808045312) (m60:=vgN4) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU458 : V 65535 7249 [4103,8248,19968,585,1170,2340] 9 := va (Q:=7249) (M:=65535) (A:=[4103,8248,19968,585,1170,2340]) (K:=9) (target:=7249) (ngoal:=58286) (m60:=vee) (guard:=142971416741920) (binit:=156373896276130) (lanes:=[(64566,7),(45567,7),(57287,7),(61432,7),(63195,7),(64365,7),(45275,6),(54979,6)]) (by decide +kernel) (bc (vb 0x1404408104e10610319e1d621825a2852c23072c93883ca4554a12ab3ac2ed3f16cb30c7dc49090d993a0f7e57e7 vgU447 rfl) (bc (vb 0x1c04a08409d10b14519e1cc20605a2021d43223633a93e44431c75485c901044e325467031441 vj1 rfl) (bc (vb 0x1c04409606912517119e1c621825a2822d431036738e3123032c730800b10d381 vin rfl) (bc (vb 0x1e0520ae0c50c81421860c90c32442872c132534b38a3cc36c4e055a5e354e6d43f18505d69a2a0f5e95e7 vjl rfl) (bc (vb 0x1c05a0a71021711901ce2292562942e531e1c639819218328724838910a00b30c vin rfl) (bc (vb 0x1c04e09d1101451a21d62232822cb31e2c638c3a44434c75c90254673293b100d44144f vj1 rfl) (bc (vb 0x1b0490860dd10b09219e1cc05825a11c1d43213633a93e41c754804400211000e325027131 vj2 rfl) (bc (vb 0x1b0490860ce11009219e1cc05825d1d43210e73a31241c754804464a0023253a9131 vj2 rfl) vc)))))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU473 : V vgN4 11287 [65551,131312,323584,4369,8738,17476,34952] 10 := va (Q:=11287) (M:=vgN4) (A:=[65551,131312,323584,4369,8738,17476,34952]) (K:=10) (target:=11287) (ngoal:=1037288) (m60:=0x7ffffffffffffffffffffff) (guard:=vgNd) (binit:=35995916385) (lanes:=[(724991,9),(917263,9),(1013623,9),(1031099,9),(1039837,9),(1044206,9)]) (by decide +kernel) (bc (vb 0x10714810914a10d14e28f2d01131542952d640644c128412426911931 vi8 rfl) (bc (vb 0x21141531951d620e24d28f2d02482072892ca40646640c112428911131905 vi8 rfl) (bc (vb 0x4310714910810a1531152942d034f2d640644c41229810b426131911928905 vj7 rfl) (bc (vb 0x200a0b10c61010c91931c51cc2ae30334b3953c740e44d3cf4d05519169529ec9e6b25b28 vit rfl) (bc (vb 0x10714810914a10d14e28f2d01131542952d640644c118412426128911931 viw rfl) (bc (vb 0x21141531951d620e24d28f2d02482072892ca40645840c112428126911131905 viw rfl) vc)))))) (by decide +kernel)
lemma vi1 : V 65535 431 vgA2 6 := va (Q:=431) (M:=65535) (A:=vgA2) (K:=6) (target:=431) (ngoal:=65104) (m60:=vdc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU506 : V 65535 427 vgA2 6 := va (Q:=427) (M:=65535) (A:=vgA2) (K:=6) (target:=427) (ngoal:=65108) (m60:=vee) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vfv : V 4095 39 [67,140,304,533,1066] 4 := va (Q:=39) (M:=4095) (A:=[67,140,304,533,1066]) (K:=4) (target:=39) (ngoal:=4056) (m60:=vdt) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vg7 : V 4095 47 [67,140,304,533,1066] 4 := va (Q:=47) (M:=4095) (A:=[67,140,304,533,1066]) (K:=4) (target:=47) (ngoal:=4048) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vfb : V 52613352561 1089 [49,3136,vgt,vhy] 3 := va (Q:=1089) (M:=52613352561) (A:=[49,3136,vgt,vhy]) (K:=3) (target:=1089) (ngoal:=52613351472) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
def vgq : vo := (0x200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,0x3a6061b0332ad0512c264ad5404e9903186601eaa8cb8181d303274c806c0cc9d32055a0a2584c956828ad54056aa00e98192c2643606655a0a16a828cc198c61984e9902b5501970305caa036660,0x2006010030250000824009400020900080600088802018010030104800400c041200100a0080480402804140020a0008018082400200604a0000802804018041800209002500013000040a004600,0x1020208011081010200442044008110010600022200980004300024800080c00920004a00010480128000940004a0006180820044100221020206280848188400880c9100915008101018a2012260,0x186021002220404100220245400c91010022004028408080c30106488020044102201020204008840808245401022008101104224240644180a102020801108211840880204401060304088020440,0x204041203220c051042248110040880200440082808101010202204400480c8811004180a208449020208110040880000000000000000000000000000000000000000000000000000000000000000,0x128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x6000030000180000c00006000030000180001000006000030000180000c00006000030000180000c00006000030000180000c00006000030000180000c00006000030000180000c0000600003)
def vgKey531 : Nat → List W → Nat := vx (vr 20) vgq
def vgTree531 : va2 := vu 21 30 5 vgq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgTreeOK531 : vaq vgN4 3799 vgTree531 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgU531 : V vgN4 3799 [4111,8432,20224,33041,66082,132164,264328] 9 := vg (Q:=3799) (M:=vgN4) (A:=[4111,8432,20224,33041,66082,132164,264328]) (K:=9) (target:=3799) (ngoal:=1044776) (m60:=0x7ffffffffffffffffffffffff) (guard:=0x820820820820820820820820820820820) (binit:=0x9659659659649249249249249248a28a2) (lanes:=[(784247,7),(916411,7),(982493,7),(1015534,7),(850329,5),(883370,5),(908043,5),(912304,5),(949452,5),(962781,5),(974093,5),(978384,5),(995566,5),(1007118,5),(1011424,5),(634931,4),(643843,4),(709893,4),(714064,4),(733286,4),(747104,4),(831641,4)]) (v2 vgKey531 vgTreeOK531) (by decide +kernel) (bc (vb 0xd91041451861dc2072482892e230a34b38c3cd40e44f4ae4d041a41b41f4e04214e542946a4eb42c46d4f1 vi1 rfl) (bc (vb 0x990c310414519b1c62072482a12c930a34b38c3cd40e46d48f4d04da4dc49f4e04a24e54294aa4eb42c4ae4f1 vgU506 rfl) (bc (vb 0x405c0860050991831c22072622892c830b34a38c3cd42e44f48e4d04da4db4df4604e14654e94aa46b4ec4ad4714d14924d3 vi1 rfl) (bc (vb 0x1c0440860450620870890992412832c230b34c38a3ee40d44f48e4d041a41b41f4604214654294aa46b42c4ad4714924d3 vi1 rfl) (bc (vb 0x305c01910115a19b1c22052622a12c63083473893ca42e46d48b4cc39f4e03653293aa4eb4ac3f134d4d0491 vfv rfl) (bc (vb 0x1c04305912214519b1c621a2412a12c23083493873ee40a46d48b4cc4df3603a54294ea36b4ac33138d40e4cf410491 vfv rfl) (bc (vb 0x30410590c50e215a19b1dc2042422a12c630a36e38b3c840746d4894cc31f4e04253e932a4eb3ac4b140d3ce40f4d04d3 vfv rfl) (bc (vb 0x1c0620990da10314519b1c12042462a12c232e34a38b3c840946d4874cc35f4204a53e936a42b3ac4f148d3ce3cf410 vfv rfl) (bc (vb 0x1c0590860c50e209a1821c121b2602842c33093473883ee42c44b48a4cc35f4e13253a936a4ab4ed47138e4904d2 vg7 rfl) (bc (vb 0x590c50c215a1841c621b26029c2e230a34b3ae3c742c4484894cc3df4614a53693ea32b46d4f148d3cf490 vg7 rfl) (bc (vb 0x30610c50d915a19b1dc2042622822c630a36d38b3c842e4474894cc49f4e04653e94aa4eb3ac33144d3ce48f4d04914d2 vfv rfl) (bc (vb 0x2205909c0db10611a1821c42052602812c332e34b38a3c942c4474884cc45f3e14a54e946a3ab3ed37148d4ce44f450 vg7 rfl) (bc (vb 0x190430410c50db1441821c621a25c2a12e230a34b3ae3ed4084474894cc45f4a042532946a4ab36c4f140d40e44f490492 vfv rfl) (bc (vb 0x190410c50e015a1a21dc21b2422842c630a36e38b3ec4074484894cc31f4e14a546932a3ab4ed43148d44e48f4904914d24d3 vg7 rfl) (bc (vb 0x220590a00db11c1451811c321a2462822c432c34a38b3ee4094474884cc39f4214e53693aa4ab42d4714cd4904d14d2 vg7 rfl) (bc (vb 0x704b10114515b1dc22b2600612e230c3463aa3df42346d4ae4e461a6293593c932542c4f1 vfb rfl) (bc (vb 0xb04711915a05b1dc2052412612e230c3693863e341f46d4ae4e422c3aa4097ca3253eb4f1 vfb rfl) (bc (vb 0xb08711915a09b1dc2052602e230c3693863e342c45f4ae4e422d3aa4493253eb4f1 vfb rfl) (bc (vb 0x2110b15a1dc2052602012e232534c3863e342c45f4ae4e462d3aa4494593693eb4f1 vfb rfl) (bc (vb 0x1b04b0871191450811dc22d2600612e230c3463aa3eb42345f4ae4e435a36944932542c4f1 vfb rfl) (bc (vb 0x1b1191451811dc22d24b2472e232534638c3eb42345f4ae4e435a3692614497ca3aa42c4f1 vfb rfl) (bc (vb 0xc50c715a0db1cb22b2601e12e230634c3aa3df42c46d4a34e46043256c83c93694ae4f1 vfb rfl) vc)))))))))))))))))))))) (by decide +kernel)
lemma vi2 : V 8191 4239 [519,56,448,1097,2194,4388] 8 := va (Q:=4239) (M:=8191) (A:=[519,56,448,1097,2194,4388]) (K:=8) (target:=4239) (ngoal:=3952) (m60:=4398046511103) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vi3 : V 1023 370 [7,56,73,146,292] 7 := va (Q:=370) (M:=1023) (A:=[7,56,73,146,292]) (K:=7) (target:=370) (ngoal:=653) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU537 : V 511 209 [71,184,9,18,36] 6 := va (Q:=209) (M:=511) (A:=[71,184,9,18,36]) (K:=6) (target:=209) (ngoal:=302) (m60:=vgN4) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU539 : V 1023 457 [67,140,304,21,42] 6 := va (Q:=457) (M:=1023) (A:=[67,140,304,21,42]) (K:=6) (target:=457) (ngoal:=566) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vj3 : V 8191 3601 [519,1080,2496,73,146,292] 8 := va (Q:=3601) (M:=8191) (A:=[519,1080,2496,73,146,292]) (K:=8) (target:=3601) (ngoal:=4590) (m60:=1099511627775) (guard:=2080) (binit:=2145) (lanes:=[(5695,7),(7899,7)]) (by decide +kernel) (bc (vb 0x18e1d12122472882e73092652a6331 vgU537 rfl) (bc (vb 0x910c310414c1851c621224728828930a36530b32737194e326 vgU539 rfl) vc)) (by decide +kernel)
lemma vi4 : V 1023 249 [67,140,304,533,42] 7 := va (Q:=249) (M:=1023) (A:=[67,140,304,533,42]) (K:=7) (target:=249) (ngoal:=774) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vhx : V 4095 2383 [519,56,448,1097,2194,292] 8 := va (Q:=2383) (M:=4095) (A:=[519,56,448,1097,2194,292]) (K:=8) (target:=2383) (ngoal:=1712) (m60:=vgN6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU551 : V 16383 2987 [519,56,1472,2121,146,4388] 8 := va (Q:=2987) (M:=16383) (A:=[519,56,1472,2121,146,4388]) (K:=8) (target:=2987) (ngoal:=13396) (m60:=281474976710655) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vi5 : V 255 99 [19,44,69,138] 6 := va (Q:=99) (M:=255) (A:=[19,44,69,138]) (K:=6) (target:=99) (ngoal:=156) (m60:=65535) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vi6 : V 127 56 [19,12,37,10] 6 := va (Q:=56) (M:=127) (A:=[19,12,37,10]) (K:=6) (target:=56) (ngoal:=71) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vj4 : V 1023 865 [3,76,176,277,554] 7 := va (Q:=865) (M:=1023) (A:=[3,76,176,277,554]) (K:=7) (target:=865) (ngoal:=158) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU566 : V 16383 3464 [7,56,960,1097,2194,4388] 8 := va (Q:=3464) (M:=16383) (A:=[7,56,960,1097,2194,4388]) (K:=8) (target:=3464) (ngoal:=12919) (m60:=35184372088831) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vg8 : V 127 71 [19,12,37,10] 6 := va (Q:=71) (M:=127) (A:=[19,12,37,10]) (K:=6) (target:=71) (ngoal:=56) (m60:=4095) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vj5 : V 1023 566 [67,140,304,21,42] 7 := va (Q:=566) (M:=1023) (A:=[67,140,304,21,42]) (K:=7) (target:=566) (ngoal:=457) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma veg : V 1023 756 [71,56,137,18,292] 7 := va (Q:=756) (M:=1023) (A:=[71,56,137,18,292]) (K:=7) (target:=756) (ngoal:=267) (m60:=16777215) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU588 : V 1023 737 [7,120,9,146,292] 7 := va (Q:=737) (M:=1023) (A:=[7,120,9,146,292]) (K:=7) (target:=737) (ngoal:=286) (m60:=33554431) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vi7 : V 65535 65041 vgA2 7 := va (Q:=65041) (M:=65535) (A:=vgA2) (K:=7) (target:=65041) (ngoal:=494) (m60:=vdc) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
lemma vgU594 : V 65535 65297 vgA2 7 := va (Q:=65297) (M:=65535) (A:=vgA2) (K:=7) (target:=65297) (ngoal:=238) (m60:=vee) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) (vc) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma vgU598 : V vgN4 1046545 [4103,8248,16832,36352,66121,132242,264484] 9 := va (Q:=1046545) (M:=vgN4) (A:=[4103,8248,16832,36352,66121,132242,264484]) (K:=9) (target:=1046545) (ngoal:=2030) (m60:=0x7ffffffffffffffffffffffff) (guard:=8521760) (binit:=8788065) (lanes:=[(1012223,8),(1031743,8),(1040327,8),(1044472,8)]) (by decide +kernel) (bc (vb 0x25a29d2de30a34b38c3e940d44e48f4d04254664a742c46f4b04f1 vi7 rfl) (bc (vb 0x1af1d12122472882c930a34b3a73cc34d3ce48f4d066572676966c71a4b07714de vgU594 rfl) (bc (vb 0x430da11e15d1c92442862c530a36938c3cb40d44f48e4d04254e646742c4ef4704b14d24d3 vi7 rfl) (bc (vb 0x1e05a09d0c31011421891c72462842c532934a38c3cb40f44d48e4d04a54e64274ac4ef4304714914d2 vi7 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma sol2015 : root 2015 := va6 (Ms:=55616474355) (Ks:=10) (by decide +kernel) (vl rfl vgU8)
set_option maxRecDepth 10000 in
lemma sol2031 : root 2031 := va6 (Ms:=50176122926) (Ks:=11) (by decide +kernel) (vl rfl vgU21)
set_option maxRecDepth 10000 in
lemma sol2039 : root 2039 := va6 (Ms:=869010675) (Ks:=10) (by decide +kernel) (vb 81316084856292 vgU8 rfl)
set_option maxRecDepth 10000 in
lemma sol2043 : root 2043 := va6 (Ms:=vdu) (Ks:=11) (by decide +kernel) (vl rfl vgU76)
set_option maxRecDepth 10000 in
lemma sol2045 : root 2045 := va6 (Ms:=869010675) (Ks:=10) (by decide +kernel) (vl rfl vgU80)
set_option maxRecDepth 10000 in
lemma sol2046 : root 2046 := va6 (Ms:=922975735) (Ks:=11) (by decide +kernel) (vl rfl vgU107)
abbrev vgExt2047 : List Nat := [63,4032,258048,ven,veo,vep,vfn,vgw,vh5,558482096648,1116964193296]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2047 : root 2047 := vau 2047 6 vgExt2047 (fun w : Nat => if w = veq then vfn else if w = ver then vgw else if w = ves then vh5 else if w = vet then 558482096648 else if w = veu then 1116964193296 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vac (L:=[(3780494196215,vf0,11),(2722600058919,75783208967,10),(3436812700800,137975825408,7),(2680724130279,275499188295,10),(2722600058880,350661115904,9),(3490499788800,1102195982336,7),(1237789445298,1237487453186,8),(2336472326182,2199023796230,8),(2611977650214,2337066188806,7),(2405768888355,2337015857155,7),(3642132487541,2542620656709,9)]) (by decide +kernel) (bc (vb 0xdb1041451861c720825a2892ca30b34c38d3f140e44f49d4de52b56c5ad5ef610915956997a18a59 vgU130 rfl) (bc (vb 0xf112d1441951d821925a29b2de31f3603a13e442b46c4854c6911952993a54 vgU138 rfl) (bc (vb 33932613866 vgU0 rfl) (bc (vb 55333778781290 vgU147 rfl) (bc (vb 0x600a10df1643663a73e546a49661c vgU152 rfl) (bc (vb 0x1e62a92ea65d7cb8888cc vgU0 rfl) (bc (vb 0x2f04108c0dd10214319a1c421e26c28594aa0b vc0 rfl) (bc (vb 0x120410820ce10f1431941d521826c2b194aa4b vio rfl) (bc (vb 0x30c661b6de7a77e686a vbq rfl) (bc (vb 55852887070107754 vbq rfl) (bc (vb 0x510820eb1031441851d220626f2872c830936d38a3f190d98ea0fa50 vgU170 rfl) vc))))))))))))
set_option maxRecDepth 10000 in
lemma sol3039 : root 3039 := va6 (Ms:=67612184510) (Ks:=11) (by decide +kernel) (vl rfl vgU185)
set_option maxRecDepth 10000 in
lemma sol3055 : root 3055 := va6 (Ms:=63250108090) (Ks:=10) (by decide +kernel) (vl rfl vhu)
set_option maxRecDepth 10000 in
lemma sol3063 : root 3063 := va6 (Ms:=920350080) (Ks:=10) (by decide +kernel) (vb 0x540d511715820a39069c vjg rfl)
set_option maxRecDepth 10000 in
lemma sol3067 : root 3067 := va6 (Ms:=7989150) (Ks:=10) (by decide +kernel) (vb 0x600a20e412315620a20c35a39c3de41d4c2504585 vhu rfl)
set_option maxRecDepth 10000 in
lemma sol3069 : root 3069 := va6 (Ms:=vh1) (Ks:=10) (by decide +kernel) (vl rfl vgU207)
set_option maxRecDepth 10000 in
lemma sol3070 : root 3070 := va6 (Ms:=973319866) (Ks:=10) (by decide +kernel) (vl rfl vjg)
abbrev vgExt3071 : List Nat := [63,4032,258048,ven,veo,vep,vfn,vgw,vh5,558482096648,vfo]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3071 : root 3071 := vau 3071 6 vgExt3071 (fun w : Nat => if w = veq then vfn else if w = ver then vgw else if w = ves then vh5 else if w = vet then 558482096648 else if w = vgNd then vfo else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vac (L:=[(3193308309406,vhj,10),(3436812700800,137975825408,7),(2611345884544,274878432256,7),(2886224840320,549756339200,7),(1237789445298,1237487453186,8),(2336837074966,2199090888710,8),(3909359763456,2208284278784,7),(687194875546,687194801154,8)]) (by decide +kernel) (bc (vb 0x230410820c31041611a21c52062472882ec32034938a3cb40c46d4ae4f19519929d3a54 vgU220 rfl) (bc (vb 0x1da29e2dd7e68a98ea vgU0 rfl) (bc (vb 0x1dd21a29e2d74cb5087e78a68ea vgU0 rfl) (bc (vb 0x1dd25a29e2d74cb5487e88a68ea vgU0 rfl) (bc (vb 0x2f04108c0dd10314219a1c721e26c28910810410628594aa0b vc0 rfl) (bc (vb 0x120410820ce10314f1941d521826c2b10da15b11d58914594aa4b vio rfl) (bc (vb 0x3243633a24a94ea52861e65d69c vbr rfl) (bc (vb 0x2f04108c0c210315d19a1c721e2482891113443c53c624e3ec29094a9cb9e6 vc0 rfl) vc)))))))))
set_option maxRecDepth 10000 in
lemma sol3551 : root 3551 := va6 (Ms:=11998593739) (Ks:=10) (by decide +kernel) (vl rfl vfu)
set_option maxRecDepth 10000 in
lemma sol3567 : root 3567 := va6 (Ms:=11998593739) (Ks:=10) (by decide +kernel) (vb 0x21941d325662065f6e2 vfu rfl)
set_option maxRecDepth 10000 in
lemma sol3575 : root 3575 := va6 (Ms:=460175040) (Ks:=10) (by decide +kernel) (vb 0x540d61171511a025a2822ce3243de4a30dd622 vhu rfl)
set_option maxRecDepth 10000 in
lemma sol3579 : root 3579 := va6 (Ms:=990101243) (Ks:=11) (by decide +kernel) (vl rfl vgU245)
set_option maxRecDepth 10000 in
lemma sol3581 : root 3581 := va6 (Ms:=460175040) (Ks:=10) (by decide +kernel) (vl rfl vhv)
set_option maxRecDepth 10000 in
lemma sol3582 : root 3582 := va6 (Ms:=453097179) (Ks:=10) (by decide +kernel) (vb 8091575041268192861 vix rfl)
abbrev vgExt3583 : List Nat := [63,4032,258048,ven,veo,vep,vfn,vgw,vh5,vgx,vfo]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3583 : root 3583 := vau 3583 6 vgExt3583 (fun w : Nat => if w = veq then vfn else if w = ver then vgw else if w = ves then vh5 else if w = veu then vgx else if w = vgNd then vfo else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vac (L:=[(2984381513755,10888413187,9),(2405184614400,68720033792,7),(2405181731520,137438986304,7),(206161359552,206158987328,8),(2886224945152,549756370944,7),(2405181686475,2199023255619,7),(2416992845835,2278480150531,7),(2405366235147,2336613203971,7)]) (by decide +kernel) (bc (vb 0x990c310415a19c1dd21f2602a22e332b36c3af3f190d94e9cfa50 vjp rfl) (bc (vb 0x1d32942d631a35d3de7e58a68ea vgU0 rfl) (bc (vb 0x18b24c31d35a3de7e68a58ea vgU0 rfl) (bc (vb 0x2f05a08c0dd11316c1811c221e2432942563073483c910428524634d28e90a94b vc0 rfl) (bc (vb 0x1d72942d635d3de41a7e88a68ea vgU0 rfl) (bc (vb 0x1b0590da18f1cd24e4a64ea525 vbr rfl) (bc (vb 0x26256666ea79a7d985c vbq rfl) (bc (vb 32841295978 vbq rfl) vc)))))))))
set_option maxRecDepth 10000 in
lemma sol3807 : root 3807 := va6 (Ms:=59978550720) (Ks:=10) (by decide +kernel) (vb 8764639266 vjr rfl)
set_option maxRecDepth 10000 in
lemma sol3823 : root 3823 := va6 (Ms:=42540625959) (Ks:=11) (by decide +kernel) (vl rfl vgU306)
set_option maxRecDepth 10000 in
lemma sol3831 : root 3831 := va6 (Ms:=392000960) (Ks:=10) (by decide +kernel) (vb 0x540d51171511a021a2492822ce32439e4a30dd62269c vhu rfl)
set_option maxRecDepth 10000 in
lemma sol3835 : root 3835 := va6 (Ms:=922975735) (Ks:=11) (by decide +kernel) (vl rfl vgU317)
set_option maxRecDepth 10000 in
lemma sol3837 : root 3837 := va6 (Ms:=6125015) (Ks:=10) (by decide +kernel) (vb 0x190410870d510d09c1c420a29011d34538b49a4c258e vix rfl)
set_option maxRecDepth 10000 in
lemma sol3838 : root 3838 := va6 (Ms:=33286125535) (Ks:=11) (by decide +kernel) (vl rfl vgU336)
abbrev vgExt3839 : List Nat := [63,4032,258048,ven,veo,vep,vfn,vgw,vh6,vgx,vfo]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3839 : root 3839 := vau 3839 6 vgExt3839 (fun w : Nat => if w = veq then vfn else if w = ver then vgw else if w = vet then vh6 else if w = veu then vgx else if w = vgNd then vfo else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vac (L:=[(2980019533248,6526354496,10),(2405183549440,68720017408,7),(2886218114432,137438970880,7),(206160294336,206158970944,8),(2886223880192,549756354560,7),(2909840433152,693637234688,7),(2954937501143,2199023256647,8),(2412699713984,2274185707584,8),(2405300961728,2336546619456,8),(2817850869056,2748862956608,7)]) (by decide +kernel) (bc (vb 0x2106b0990db11f1601811c220325a2842dd3053463873e340846c4af4f19119529d3a54 vgU343 rfl) (bc (vb 0x1d32942d531a35d39e7e58a68ea vgU0 rfl) (bc (vb 0x20c35a39e41d7e68a88ea vgU0 rfl) (bc (vb 0x2f05a08c0dd11315e1811c220326c29421530734838910428538634d28e90a94b vc0 rfl) (bc (vb 0x1d72942d535d39e41a7e88a68ea vgU0 rfl) (bc (vb 0x1a626a2a830e3906206e1723 vc1 rfl) (bc (vb 0x20140a00e510818111321f26828756686a vgU9 rfl) (bc (vb 0x1941d32162556256666e179a7d986a vfa rfl) (bc (vb 0x20a51669c7a57e686a vfa rfl) (bc (vb 0x704b0c965d69c7a57e886a vbq rfl) vc)))))))))))
set_option maxRecDepth 10000 in
lemma sol3935 : root 3935 := va6 (Ms:=11995755211) (Ks:=10) (by decide +kernel) (vb 0x1905c0da1ca3133563d47e2 vfu rfl)
set_option maxRecDepth 10000 in
lemma sol3951 : root 3951 := va6 (Ms:=511182750) (Ks:=10) (by decide +kernel) (vb 0x5c0990dd11a19b1d62132572943153453c24042901d124e vhv rfl)
set_option maxRecDepth 10000 in
lemma sol3959 : root 3959 := va6 (Ms:=255651855) (Ks:=10) (by decide +kernel) (vl rfl vgU359)
set_option maxRecDepth 10000 in
lemma sol3963 : root 3963 := va6 (Ms:=7989150) (Ks:=10) (by decide +kernel) (vb 0x5c0990dd11a18f1d621325729431534a3cb408 vhv rfl)
set_option maxRecDepth 10000 in
lemma sol3965 : root 3965 := va6 (Ms:=7190235) (Ks:=10) (by decide +kernel) (vb 0x1905c0da11d1ca3133563d4417 vhv rfl)
set_option maxRecDepth 10000 in
lemma sol3966 : root 3966 := va6 (Ms:=11995755211) (Ks:=10) (by decide +kernel) (vb 0x200620df1941d625330834a3c76026446c1 vfu rfl)
abbrev vgExt3967 : List Nat := [63,4032,258048,ven,veo,vep,vfn,141802094852,vh6,vgx,vfo]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3967 : root 3967 := vau 3967 6 vgExt3967 (fun w : Nat => if w = veq then vfn else if w = ves then 141802094852 else if w = vet then vh6 else if w = veu then vgx else if w = vgNd then vfo else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vac (L:=[(3761027678254,15771107334,10),(2886223791488,137439478784,7),(206160294336,206158970944,8),(3023656978074,274877907970,7),(3023657082906,549755846658,7),(3051574263834,835371139074,7),(3848290700466,1099511628802,7),(2817817314496,2199040033856,7),(2412815319040,2274269069312,7),(2817498547411,2748779070531,7)]) (by decide +kernel) (bc (vb 0x150410820c31311441961d821a25b29c2de3203613a23e442d46e4b04c5951992a13a54 vgU370 rfl) (bc (vb 0x1cc2084de51a59d7e68a88ea vgU0 rfl) (bc (vb 0x2f05a08c0dd11e14d1811c320226c28f1ce1441c62854874c95084d329490a94b vc0 rfl) (bc (vb 0x5e0da11d1cc2487e78a88ea vgU0 rfl) (bc (vb 0x5e0dd11a1d12902ce7e88a78ea vgU0 rfl) (bc (vb 0x500cd1111a726a2a86226e0723 vc1 rfl) (bc (vb 0x5e11d15a1cc7e98a88ea vgU0 rfl) (bc (vb 0x19b1da29931d34838b4a84ea525 vbr rfl) (bc (vb 0x1b0610e66026446e579a7dc86a vbq rfl) (bc (vb 0x1905c0c811a1812827a57e886a vbq rfl) vc)))))))))))
set_option maxRecDepth 10000 in
lemma sol3999 : root 3999 := va6 (Ms:=16110060495) (Ks:=10) (by decide +kernel) (vl rfl vgU387)
set_option maxRecDepth 10000 in
lemma sol4015 : root 4015 := va6 (Ms:=11998638091) (Ks:=10) (by decide +kernel) (vb 0x1c0590da1901cd24e1d62531940620df020 vfu rfl)
set_option maxRecDepth 10000 in
lemma sol4023 : root 4023 := va6 (Ms:=187478731) (Ks:=10) (by decide +kernel) (vb 0x190470df05e1cc20d2642941ce21a3e049d56301b6e1 vgU393 rfl)
set_option maxRecDepth 10000 in
lemma sol4027 : root 4027 := va6 (Ms:=3994575) (Ks:=10) (by decide +kernel) (vb 0x70410990cd11304b1c521d2510540ca34439c35651a vix rfl)
set_option maxRecDepth 10000 in
lemma sol4029 : root 4029 := va6 (Ms:=128991) (Ks:=10) (by decide +kernel) (vb 0x1c05e0990dd11a1a21e421f2632a02ce30a3873cb408 vjr rfl)
set_option maxRecDepth 10000 in
lemma sol4030 : root 4030 := va6 (Ms:=11998638091) (Ks:=10) (by decide +kernel) (vb 0x220600df1901ce24d49661c vfu rfl)
abbrev vgExt4031 : List Nat := [63,4032,258048,ven,veo,vep,70901047426,141802094852,vh6,vgx,vfo]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4031 : root 4031 := vau 4031 6 vgExt4031 (fun w : Nat => if w = ver then 70901047426 else if w = ves then 141802094852 else if w = vet then vh6 else if w = veu then vgx else if w = vgNd then vfo else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vac (L:=[(3121820467227,10888413187,9),(2542620684992,68719509568,7),(206160294336,206158970944,8),(2542623523520,274878431296,7),(2542805189312,343748378688,7),(3023657078809,549755846657,7),(2554434682880,2209761198080,7),(2412815319040,2274269069312,7),(2554431799307,2484638580739,7)]) (by decide +kernel) (bc (vb 0x70450990c60480da01c05d21f2602a22e332b36c3af3f108b0c900a04c0c30c290d98e9cfa50 vjp rfl) (bc (vb 0x19e1da25d2902cd3487e58a78ea vgU0 rfl) (bc (vb 0x2f04f08c0dd10e14d18926c29409314310210128550465e90b94a vc0 rfl) (bc (vb 0x19e1dd25a2942d35487e78a58ea vgU0 rfl) (bc (vb 0x1901d124d2a526a1a761c65d vc1 rfl) (bc (vb 0x1e0dd11a1d12902cd7e88a78ea vgU0 rfl) (bc (vb 0x3163673aa48e4cf52562265f6a0 vbr rfl) (bc (vb 0x210650e661c6997847c286a vbq rfl) (bc (vb 0x1c0590da06a0e50277847c1842 vbq rfl) vc))))))))))
abbrev vgExt4063 : List Nat := [vev,vfp,vgy,vh7,1100568592384,veq,ver,ves,vet,veu,vgNd]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4063 : root 4063 := vau 4063 6 vgExt4063 (fun w : Nat => if w = 63 then vev else if w = 4032 then vfp else if w = 258048 then vgy else if w = ven then vh7 else if w = veo then 1100568592384 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vac (L:=[(3516689023691,10888413251,9),(2430951491096,77309412352,7),(3473051486336,140123308032,7),(3455603180672,1101659112448,7),(3442516951424,1243460141056,7),(2423435297873,2199023256641,7),(3377069031433,2276483661825,7),(2408402911427,2338609692739,7),(3336703051968,3301236015168,8)]) (by decide +kernel) (bc (vb 0x990c311a15f1841c521c2462a02e23253663a93f1a50 vi0 rfl) (bc (vb 0xda10825d2e67627e588c8ea vgU0 rfl) (bc (vb 0x1da2a62c82dd2ea74b7de8a98cc vgU0 rfl) (bc (vb 0x1dd2e67697de88c8ea vgU0 rfl) (bc (vb 0x1a11d120d26a2a03e661b65d6e9 vc1 rfl) (bc (vb 0x1910d19b28f3634a54ea52665f vbr rfl) (bc (vb 0x202a0da6010e96d97847e585c vbq rfl) (bc (vb 0x590e51821da6e67847dc86a vbq rfl) (bc (vb 0x1f06008c0d911a15e1811c22242692b1a4b vjz rfl) vc))))))))))
abbrev vgExt4079 : List Nat := [vev,vfp,vgy,vh7,vfq,veq,ver,ves,vet,veu,vgNd]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4079 : root 4079 := vau 4079 6 vgExt4079 (fun w : Nat => if w = 63 then vev else if w = 4032 then vfp else if w = 258048 then vgy else if w = ven then vh7 else if w = vep then vfq else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vac (L:=[(3929008766987,10888937475,9),(2405584340504,68853695488,7),(2886320259456,137506586624,7),(2886558811392,549822923776,7),(2886303220032,687278653504,7),(3488318753792,1100048499712,7),(1291476536448,1239634936832,8),(3379250069515,2209911668739,8),(3378159550474,2278614368258,7),(3456693699776,3300699145280,8)]) (by decide +kernel) (bc (vb 0x20990c311a15f1941d321c2562a02e23253663a93f11c518424618b1ca20c368a50 vi0 rfl) (bc (vb 0xda10825d2ca6de7e58a68ea vgU0 rfl) (bc (vb 0x21a2942c951d69e7e68a88ea vgU0 rfl) (bc (vb 0x1d721d2c951a69e7e88a68ea vgU0 rfl) (bc (vb 0x19920d26a2a83db41549d19c1a6 vc1 rfl) (bc (vb 0x1e62dd66a7e98888da vgU0 rfl) (bc (vb 0x2f06008c0dd12316419a1c221e26c2850881830c618128428794ba0a vc0 rfl) (bc (vb 5997242601 vgU437 rfl) (bc (vb 42719565687618803801 vbq rfl) (bc (vb 0x1991d325d2871e34e956629c65679a7d486a vfa rfl) vc)))))))))))
abbrev vgExt4087 : List Nat := [vev,vfp,vgy,vgz,vfq,veq,ver,ves,vet,veu,vgNd]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4087 : root 4087 := vau 4087 6 vgExt4087 (fun w : Nat => if w = 63 then vev else if w = 4032 then vfp else if w = 258048 then vgy else if w = veo then vgz else if w = vep then vfq else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vac (L:=[(3229934711239,84426823,10),(3093092278314,69391122434,9),(2886320259456,137506586624,7),(2611344909440,274878432256,7),(2886524732544,549756339200,7),(688046738560,687732163584,8),(2337297140800,2199576904768,8),(3024270540800,2199627251712,7),(412322719104,412317402112,8)]) (by decide +kernel) (bc (vb 0xd911a15b1841c52062692b12d53073483893e542646748a4cb9d3a54 vj0 rfl) (bc (vb 0x270410920c21311431941d621825a29c2de3253443a93c59cfa50 vgU458 rfl) (bc (vb 0x1da20829b2d54de21d7e68a88ea vgU0 rfl) (bc (vb 0x1dd2d735a4084de7e78a68ea vgU0 rfl) (bc (vb 0x1dd2d74de7e88a68ea vgU0 rfl) (bc (vb 0x2f05408c0dd11815719a1c721e26c28108404914310610294a9cb vc0 rfl) (bc (vb 0x120540990ce10f1531811d521826c2872c411e2971430711dd28928628294aa4b vio rfl) (bc (vb 0x3123583994a74ea51a39e528 vbr rfl) (bc (vb 0x2f04f08c0dd11e15519a20226c2850973472014044c914329494b98a vc0 rfl) vc))))))))))
abbrev vgExt4091 : List Nat := [vev,vfp,vh8,vgz,vfq,veq,ver,ves,vet,veu,vgNd]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4091 : root 4091 := vau 4091 6 vgExt4091 (fun w : Nat => if w = 63 then vev else if w = 4032 then vfp else if w = ven then vh8 else if w = veo then vgz else if w = vep then vfq else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vac (L:=[(2680063587279,573511,10),(2405181785624,68719510528,7),(2405181727370,137438986242,7),(2405181735692,206158479364,7),(2611345442048,274877924352,7),(2405181698243,2199023255619,7),(2267745660939,2267743289347,8),(2405181706565,2336462225477,7)]) (by decide +kernel) (bc (vb 0x1281711851c62072482952d630934a38b3cc42546648d4ce993a54 vgU473 rfl) (bc (vb 0xda10825d2d13de7e58a68ea vgU0 rfl) (bc (vb 0x4b0dd25a2ce3de7e68a58ea vgU0 rfl) (bc (vb 0x990cd1a521d2512a639c26a vc1 rfl) (bc (vb 0x1d721d2d139e51a7e78a68ea vgU0 rfl) (bc (vb 0x1b04f1991cd1da4a64ea525 vbr rfl) (bc (vb 0x604408c04505a01e1941d62242692b10933093473c83413c26203d935f90aa4b vjz rfl) (bc (vb 0x470990cd21a39c7a57e686a vbq rfl) vc)))))))))
abbrev vgExt4093 : List Nat := [vev,137439211520,vh8,vgz,vfq,veq,ver,ves,vet,veu,vgNd]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4093 : root 4093 := vau 4093 6 vgExt4093 (fun w : Nat => if w = 63 then vev else if w = 258048 then 137439211520 else if w = ven then vh8 else if w = veo then vgz else if w = vep then vfq else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vac (L:=[(3787089277383,6442991687,10),(2818303855664,69256348672,7),(2405181760658,137438954498,7),(2611341447488,274877923392,7),(3023963686016,549756339200,7),(618911499930,618609509378,8),(3900635614208,1100048499712,7),(2405181710726,2199023271942,7),(2886822152448,2199627251712,7),(2886301929792,2336546111552,7),(2405181706565,2336462225477,7)]) (by decide +kernel) (bc (vb 0x20030d911a15b18b1cc20a2291b11d53053463843e54264674884c94873a131f36030e30f4d3a54 vj0 rfl) (bc (vb 0x11a14829e7e58a88ea vgU0 rfl) (bc (vb 0x4b11d1cc05e1ce41a7e68a58ea vgU0 rfl) (bc (vb 0x19e1d520c28f31d49a7e78a68ea vgU0 rfl) (bc (vb 0x1cc29e1d74cb1dd6487e88a78ea vgU0 rfl) (bc (vb 0x2f04108c10715d11a1c321e2462891ec1026c524829c90a9cb vc0 rfl) (bc (vb 0x1ea29e6687e989a8c8 vgU0 rfl) (bc (vb 0x4f09b1ce21a3080594a64ea525 vbr rfl) (bc (vb 0x21a2ce3123994a64ea52839e vbr rfl) (bc (vb 0x1b04f0c919c31a7a87e686a vbq rfl) (bc (vb 0x1904f0810c919c31a7a57e686a vbq rfl) vc))))))))))))
abbrev vgExt4094 : List Nat := [68719480768,137439211520,vh8,vgz,vfq,veq,ver,ves,vet,veu,vgNd]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4094 : root 4094 := vau 4094 6 vgExt4094 (fun w : Nat => if w = 4032 then 68719480768 else if w = 258048 then 137439211520 else if w = ven then vh8 else if w = veo then vgz else if w = vep then vfq else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vac (L:=[(3997725405195,10888445955,9),(2405181727370,68719509506,7),(2405181760658,137438954498,7),(2405181710726,206158446598,7),(2817800537234,549755814914,7),(619314154674,619012162562,8),(3387655455955,1101659112515,8),(2886889275432,2199694376960,7),(2886369054729,2336613236737,7),(3859195887626,2759650705410,7),(3394097907289,3307124819009,8)]) (by decide +kernel) (bc (vb 0xb04c0990ca11a15f1b11e521c0e60200623053463a93c40823032013483073683ce3cda50 vi0 rfl) (bc (vb 0x5e0cc1da24829035d7e58a68ea vgU0 rfl) (bc (vb 0x5e10c1dd35a4087e68a58ea vgU0 rfl) (bc (vb 0x4b0871d120d26a35d3993e56e6 vc1 rfl) (bc (vb 0x5e10c1dd7e88a58ea vgU0 rfl) (bc (vb 0x2f04908c0dd10319a1c705e26c28110410290a9cb vc0 rfl) (bc (vb 0x1b05911a1a11df2252a072a1c92872a9888 vjy rfl) (bc (vb 0xda14e31239e3d94a64ea52869c vbr rfl) (bc (vb 32304374723284723818 vbq rfl) (bc (vb 48448707226148640833 vbq rfl) (bc (vb 0x1c0d610a1991e31132874ea66579a7e9854 vfa rfl) vc))))))))))))
abbrev vgExt4095 : List Nat := [vev,vfp,vgy,vh7,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4095 : root 4095 := vau 4095 13 vgExt4095 (fun w : Nat => if w = 63 then vev else if w = 4032 then vfp else if w = 258048 then vgy else if w = ven then vh7 else if w = veo then 1100568592384 else if w = vep then 2266668990464 else if w = veq then 4399137296449 else if w = ver then 8798274592898 else if w = ves then 17596549185796 else if w = vet then 35193098371592 else if w = veu then 70386196743184 else if w = vgNd then 140772393486368 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vac (L:=[(350829286522895,15250489351,9),(5704136001113,68870472769,8),(281956013097740,206158479364,7),(281956013255858,481036338178,8),(5704035337427,1099528406083,8),(12174252572682,1179102740482,7),(282780747432326,1237017690118,7),(20931070132261,2203938979845,8),(284929489372224,3298551661632,7),(13270377037831,4404489486343,8),(323337133752331,4477654401027,8),(77121506509888,6597069767744,6),(13262976451015,8796176908359,8),(291370883351680,9895604651008,6),(49490018959360,13205027946496,7),(14018774053056,13469017964608,7),(30855046889927,17592186568775,8),(53188875043584,17729625047040,6),(40682148332365,35184590192709,8),(316728068277784,35253091566592,6),(57243324174349,39582418649093,7),(449700903258496,26388883570688,8),(79783317209106,70437464178690,6),(352394294591488,70919036862464,6),(448600754252160,167125767962624,8),(285941742698691,281474976710723,6),(299342040711180,281474976759812,6),(318869109514240,281485714161664,6),(286010747388992,281474993488960,6),(329865484042240,281485865123840,7),(321344084422656,286158638579712,7),(294806672638400,290408592572480,7),(105759274698394,35390530520066,7),(319421015916556,317221989515268,7),(292480830406666,281485714128898,6),(284505077735424,281481419702272,7),(317071665709836,316796787802116,7),(286216621404163,286147901652995,7),(354198721922112,354042760922176,7),(493681559732274,352943769387010,7),(287522375880704,286422862938112,7),(433245162307619,424413635805187,7),(502958689299634,502958387102722,9)]) (by decide +kernel) (bc (vb 0x11915a19b1dc21f2602a12e23253693aa3eb42c46d4ae4f1 vgU531 rfl) (bc (vb 0x305902b0c91061151811dd0d42472842ec32d4a529c11328828528d94ba0c vi2 rfl) (bc (vb 0x130540860c31200e11ab1ec2042413853c227151f52d215909947988 vi3 rfl) (bc (vb 0x260410a70d110214318e1c42122652852c6331 vj3 rfl) (bc (vb 0x440990531071551021c521a2652882ec32d2942ab15d20624b94ca0d vi2 rfl) (bc (vb 0x1c04109a0c21201621a51e922a26c vi4 rfl) (bc (vb 0x130850df0a01611ab1c12042711ec51a50368622d908947a09 vi3 rfl) (bc (vb 0x90610d911a19e1e401b2652ab2ec0c711f10826da0ba4c vhx rfl) (bc (vb 0x130540950df1201611851ec22d27128202309d6061ab948a09a47 vi3 rfl) (bc (vb 0x20d911a15b1941d32152652ab2ec1c51842061a01df22128c vhx rfl) (bc (vb 0x990c311a15c19f1e02222652aa2eb32e371 vgU551 rfl) (bc (vb 0x2b04b09f0e312616a1811ef vi5 rfl) (bc (vb 0xd911a15b1841c52062652ab2ec vhx rfl) (bc (vb 0xb06508a0da10816e1b110209d00412ca06 vi6 rfl) (bc (vb 0x1c05909a0df1201621a51e922a26c0410450c21ab1ca22e vi4 rfl) (bc (vb 0x2706808d0ce1131541811c222b26c vj4 rfl) (bc (vb 0xd31141551841c52062652ab2ec32d vi2 rfl) (bc (vb 0x2b04b09f0e312616a18f1ef2032440501811069851adb48 vi5 rfl) (bc (vb 0x705c0890c811a15b0040250862452ab2ec6012592692ee vhx rfl) (bc (vb 0xb06508a0c110216e1b1 vi6 rfl) (bc (vb 0x5c0850c30e01621a51e922a26c3023863c464d65018a1ee22da87 vi4 rfl) (bc (vb 0x1b05e0ad0d411515819a1c12022692ac2c3330371 vgU566 rfl) (bc (vb 0x2b04109f0e310316a18b1ef19418258412690712c9c8168 vi5 rfl) (bc (vb 0xb06508a0d711816e1b109d01e0c110212816f vi6 rfl) (bc (vb 0x2604f0a70d111515218e1c62032652942c93311840411981c728528226d2ac2f0 vj3 rfl) (bc (vb 49834819690344835 vg8 rfl) (bc (vb 0xf05012516b1b112716d vg8 rfl) (bc (vb 0x220600b10c812516b1900ce18312a16e vg8 rfl) (bc (vb 0x1904b0b10c812516b1810dd183126 vg8 rfl) (bc (vb 0xe04f0940d51201611a71e822a27101f0590a20da6c61031ab1ec22e vj5 rfl) (bc (vb 0xd04e0900df1201621a71eb22e271 veg rfl) (bc (vb 0xd04e0900df1201621831c12022711eb22e1a76066446859471c9ac8 veg rfl) (bc (vb 0x2704108d0c31541a81c222b24428624e26c90994a1ee1af1c7 vj4 rfl) (bc (vb 0xd04e0850c20a01621a71eb22e2710160df3e15040900861aa9c8189 veg rfl) (bc (vb 0x2004307112516b1a218212a16c vg8 rfl) (bc (vb 0xe04f0940d51201611a71e822a271 vj5 rfl) (bc (vb 0xd04e0850c20a01621a71eb20424127121f3863c322e948189 veg rfl) (bc (vb 0x30460100df1200621a71eb22e2713013444824c5353909188 veg rfl) (bc (vb 0xd04e0900df1201621861eb22e27128302305d6051a79491afa48 veg rfl) (bc (vb 0x1d04109e0da1021431a91ef230271 vgU588 rfl) (bc (vb 0xd04e0900df1201621a71eb22e2710020133850995046861a8188a09 veg rfl) (bc (vb 0x50460900df0200441a71eb22e27132436208d0031aa1f0ac9 veg rfl) (bc (vb 0x1d04109e0ec1021431a61c422f25a2852c63253473a73e94084494b04f1 vgU598 rfl) vc))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vgAll : vbw vd 14 := finish (bc sol2015 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3039 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3551 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3807 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3935 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3999 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4063 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 vc)))))))))))))))))))))))))))))))))))))))))))))))))
def vg9 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or,[5,6]⟩,⟨.or,[1,7]⟩,⟨.or,[4,8]⟩,⟨.or,[0,9]⟩,⟨.or,[3,10]⟩,⟨.or,[12,2]⟩,⟨.or,[17,7]⟩,⟨.or,[12,16]⟩,⟨.or,[13,16]⟩,⟨.not,[20]⟩,⟨.and,[14,21]⟩,⟨.and,[18,15]⟩,⟨.and,[13,19]⟩,⟨.or,[22,23]⟩,⟨.or,[25,24]⟩],26⟩
end PEqualNP.Outside.V_meta_125448__k15_aux
theorem PEqualNP.Outside.V_meta_125448__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15787934791 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15787934791 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_125448__k15_aux.vg9, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.V_meta_125448__k15_aux.vg9], by decide,  by decide, by decide +kernel⟩, ?_⟩
  intro C hf rb hr
  exact PEqualNP.Outside.V_meta_125448__k15_aux.lower PEqualNP.Outside.V_meta_125448__k15_aux.vgAll C hf rb hr
