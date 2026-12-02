import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123957__k12_aux
namespace Floor708
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))
def reachAv : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => reachAv u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, reachAv u (insert z av0) av)
def stepOk (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def liveStep (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def liveTrace : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', liveStep bop uop s z s' ∧ liveTrace zs s'
variable {bop uop goal}
theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem build_subset {k : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem reachAv_subset_right {u : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem reachAv_build {u m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u av0 av) (hb : build bop uop goal m av) :
    build bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using build_subset hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem reachAv_snoc_noop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av) :
    reachAv bop uop (u + 1) av0 av := Or.inl h
theorem reachAv_snoc_bop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem reachAv_snoc_uop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAv bop uop u av0 s) (hs : liveStep bop uop s z s') :
    reachAv bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)
theorem compress_trace {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal zs s := by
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
theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    build bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset hb hsub⟩)
theorem liveTrace_card {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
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
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) : ∃ w ∈ s, D w := by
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
theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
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
def liveStepPor (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def livePor : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', liveStepPor bop uop ls s z s' ∧ livePor z zs s'
variable {bop uop goal}
theorem livePor_to_trace {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal ls zs s) :
    liveTrace bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 z1 s1) (h2 : liveStep bop uop s1 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 z2 sm ∧ liveStep bop uop sm z1 s2) := by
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
def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False
lemma listLex_irrefl : ∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl
lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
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
def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, liveStep bop uop s0 z sm ∧ traceReach bop uop zs sm s
lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : traceReach bop uop q s1 s2) :
    traceReach bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveStep bop uop s1 z s2) :
    traceReach bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩
lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveTrace bop uop goal q s1) :
    liveTrace bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p s0 s) :
    reachAv bop uop p.length av0 s := by
  have h0 : reachAv bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u av0 s1 → traceReach bop uop p s1 s2 → reachAv bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h
lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx s0 s →
      liveTrace bop uop goal sfx s →
      livePor bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s z2 s_next := by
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
        have hsplit : ∃ s_prev, traceReach bop uop prev_rev.reverse s0 s_prev ∧ liveStep bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, traceReach bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, traceReach bop uop L s_cur s_prev ∧ liveStep bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold traceReach at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold traceReach at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, liveStep bop uop s_cur u sm ∧ traceReach bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : reachAv bop uop prev_rev.reverse.length av0 s' :=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : liveTrace bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : build bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : liveTrace bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩
theorem exists_min_por {k : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal xs s) ht_spec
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
theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc
lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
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
lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl
def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp
lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma laneVal_lt64 (x l : ℕ) : laneVal x l < 64 := by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)
lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : laneVal x l = 0 := by
  rw [laneVal_eq]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]
lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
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
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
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
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L
def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest
lemma packedGuard_lt (L : ℕ) : packedGuard L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold packedGuard; rw [Nat.pow_succ, Nat.mul_comm]; omega
lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : laneVal (packedGuard L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold packedGuard
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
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
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx
lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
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
lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av
lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma land_self_of_sub {M x : ℕ} (h : x &&& M = x) : x &&& M = x := h
lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp
theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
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
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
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
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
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
theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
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
lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]
lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]
lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]
lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp
lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp
lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp
lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp
lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)
lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩
end Encoding
structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
structure St where
  ls : ℕ
  pz : ℕ
  ws : List W
section FastEval
def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n
def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d
def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl
theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]
theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]
def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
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
def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)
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
def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)
theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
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
theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]
def reach1W (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws
def reach2W (cell target ngoal : ℕ) (ws : List W) : Bool :=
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
theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
       st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
       st (Nat.lor x y) fun zc =>
       st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
         Bool.rec (motive := fun _ => Bool) false
           (Bool.rec (motive := fun _ => Bool) false
             (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
              st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
              st (Nat.xor zlo zhi) fun zs1 =>
              st (Nat.land zlo zs1) fun zs0 =>
              st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
               revK mid post fun m => revK pre m fun r =>
                 orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (Bool.rec (motive := fun _ => Bool) false
                       (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
                       (Nat.beq baseZ m60))
                     (Nat.ble (Nat.sub sz 1) maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 a.c) fun pza =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                           (Nat.beq (Nat.lor baseZ sa) m60))
                         (Nat.beq (Nat.land pza guard) guard))
                     (Nat.ble sz maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 b.c) fun pzb =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                           (Nat.beq (Nat.lor baseZ sb) m60))
                         (Nat.beq (Nat.land pzb guard) guard))
                     (Nat.ble sz maxNext))
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
                       Bool.rec (motive := fun _ => Bool) false
                         (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
                         (Nat.beq (Nat.land pzab guard) guard))
                     (Nat.ble (Nat.succ sz) maxNext)))))
             (isFreshW cell tt ws))
           (Nat.beq (Nat.land pz0 guard) guard))
      (porOk ls a.tt b.tt tt)
def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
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
def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut
def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub pz a.c) fun pz0 =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (st (Nat.xor m60 a.lo) fun zlo =>
             st (Nat.xor m60 a.hi) fun zhi =>
             st (Nat.land a.hi a.s1) fun zs0 =>
             st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
              revK pre post fun r =>
                orB
                  (Bool.rec (motive := fun _ => Bool) false
                    (Bool.rec (motive := fun _ => Bool) false
                      (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
                      (Nat.beq baseZ m60))
                    (Nat.ble sz maxNext))
                  (Bool.rec (motive := fun _ => Bool) false
                    (st (Nat.sub pz0 a.c) fun pza =>
                      Bool.rec (motive := fun _ => Bool) false
                        (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
                        (Nat.beq (Nat.land pza guard) guard))
                    (Nat.ble (Nat.succ sz) maxNext)))
            (isFreshW cell tt ws))
          (Nat.beq (Nat.land pz0 guard) guard))
      (porOk1 ls a.tt tt)
def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def stepF (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))
def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ => stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]
theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp
def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def kidsL (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp
theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]
theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp
theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws = true
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (kidsL cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)
end FastEval
section Soundness
def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)
structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
  sub : w.tt &&& M = w.tt
  hlo : w.lo = loOf pairs w.tt
  hhi : w.hi = hiOf pairs w.tt
  hs1 : w.s1 = w.lo ^^^ w.hi
  hs0 : w.s0 = w.lo &&& w.s1
  ha : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
  hb : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
  hc : w.c = w.a ||| w.b
lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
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
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]
lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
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
lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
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
lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr
theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target zs s → s.card = zs.length →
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
    have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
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
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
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
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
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
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩
lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]
lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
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
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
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
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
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
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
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
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma reach1W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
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
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hx, hae]
lemma reach2W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W M target (M ^^^ target) ws = true := by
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
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTrace_card h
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
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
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
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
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
def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum
lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht
def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      reachAv (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k
lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAv_build hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc
lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc
lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq
lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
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
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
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
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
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
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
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
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega
lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := livePor_to_trace htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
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
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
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
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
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
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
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
        have hstep_inv' : LaneInv avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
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
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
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
      let nw : W := ⟨z, m60 ^^^ a.lo, m60 ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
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
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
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
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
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
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes k pz ws →
      livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws = true
        have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest
def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest
lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM : ℕ := 25
def CELL_FULL : ℕ := 33554431
def TARGET_FULL : ℕ := 22658243
lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]
def allCells : List (Fin 5 × Fin 5) := [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4),(3,0),(3,1),(3,2),(3,3),(3,4),(4,0),(4,1),(4,2),(4,3),(4,4)]
def oneRow (p : Fin 5 × Fin 5) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]
def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefute (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM M)
def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩
def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)
def mkInpw (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)
def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 30 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 31) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt)
lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes
theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31 := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_por hb
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avM, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv avM lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avM (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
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
    rw [hguard]; exact laneInv_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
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
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)
theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp
theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]
theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h
theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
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
theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]
theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl
lemma land_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma lor_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h
def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length av := by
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
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 10 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 10).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (22658243 : ℕ).testBit (5 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
def runNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let inpw := mkInpw M target lanes
  checkNode M target ngoal m60 guard binit K lanes inpw &&
  ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
    (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws)
theorem prove_node {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (h : runNode M target ngoal m60 guard binit K lanes = true) : SubRefute M K := by
  unfold runNode at h
  simp only [Bool.and_eq_true] at h
  exact prove_submat h.1 hL h.2
end CircP
end Floor708
namespace Floor708
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem refute_core {K : Nat} (main_refute : SubRefute CELL_FULL K) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ K)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 5) (v : Fin 5) => (22658243 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 10
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 10 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb
theorem lower {K : Nat} (h : SubRefute CELL_FULL K) (C : Circuit) (hf : FanInTwo C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 5) => (22658243 : ℕ).testBit (5 * u.val + v.val)) C) : K+1 ≤ C.size := by
  by_contra! hlt
  exact refute_core h C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end Floor708
namespace Floor708.Bank
def avM (stock : List ℕ) (M : ℕ) : Finset ℕ := (stock.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefute (stock : List ℕ) (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM stock M)
def mkInpw (stock : List ℕ) (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (stock.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)
def checkNode (stock : List ℕ) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 30 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 31) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  stock.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (stock.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_submat {stock : List ℕ} {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode stock M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute stock p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute stock M K := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM stock p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31 := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_por hb
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avM, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (avM stock) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avM stock (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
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
    rw [hguard]; exact laneInv_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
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
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
def runNode (stock : List ℕ) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let inpw := mkInpw stock M target lanes
  checkNode stock M target ngoal m60 guard binit K lanes inpw &&
  ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
    (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws)
theorem prove_node {stock : List ℕ} {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    (hL : ∀ p ∈ lanes, SubRefute stock p.1 (p.2 - 1))
    (h : runNode stock M target ngoal m60 guard binit K lanes = true) : SubRefute stock M K := by
  unfold runNode at h
  simp only [Bool.and_eq_true] at h
  exact prove_submat h.1 hL h.2
end Floor708.Bank
namespace Floor708
namespace Supports
structure Claim where
  mask : Nat
  stock : List Nat
  budget : Nat
  deriving Inhabited
def Valid (c : Claim) : Prop := Bank.SubRefute c.stock c.mask c.budget
def compatible (c : Claim) (w : Nat) := inAvailM c.mask (Bank.avM c.stock c.mask) (w &&& c.mask)
instance (c : Claim) (w : Nat) : Decidable (compatible c w) := by unfold compatible inAvailM; infer_instance
def fits (M T K : Nat) (ws : List Nat) (c : Claim) : Bool := decide (
  c.mask &&& M = c.mask ∧ T &&& c.mask = TARGET_FULL &&& c.mask ∧
  T &&& c.mask ≠ 0 ∧ T &&& c.mask ≠ c.mask ∧
  (∀ w ∈ ws, compatible c w) ∧ K ≤ c.budget + (ws.toFinset.filter (isFlatOn c.mask · = true)).card)
theorem denied {M T K : Nat} {ws : List Nat} {c : Claim} (ok : fits M T K ws c = true)
    (valid : Valid c) {zs : List Nat} (len : zs.length ≤ K)
    (tr : liveTrace (bopM M) (uopM M) T zs ws.toFinset) : False := by
  have ⟨sm,eq,p0,p1,co,sz⟩ := of_decide_eq_true ok
  obtain ⟨n,hn,bu⟩ := liveTrace_proj_submat sm p0 p1 zs _ (Bank.avM c.stock c.mask) tr
    (fun w hw => co _ (List.mem_toFinset.mp hw))
  rw [eq] at bu
  exact valid (build_mono bu (by omega))
def badPair (M T : Nat) (ws : List Nat) (p n : Nat) : Bool :=
  M.testBit p && M.testBit n && (T.testBit p != T.testBit n) && ws.all (fun w => w.testBit p == w.testBit n)
theorem badDenied {M T p n : Nat} {ws : List Nat} (h : badPair M T ws p n = true) {zs : List Nat}
    (tr : liveTrace (bopM M) (uopM M) T zs ws.toFinset) : False := by
  simp only [badPair,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨hp,hn⟩,ne⟩,re⟩ := h
  obtain ⟨w,hw,sep⟩ := liveTrace_separates (fun w : Nat => w.testBit p ≠ w.testBit n) ne
    (bopM_sep M p n) (uopM_sep M p n hp hn) tr
  exact sep (re w (List.mem_toFinset.mp hw))
def tag (M : Nat) (ws : List Nat) : Nat := INP_ALL.foldr (fun w acc => 2*acc + (ws.contains (w &&& M)).toNat) 0
def leafTest (M T K : Nat) (cuts : List Claim) (table : Nat → Nat) (ws : List Nat) : Bool :=
  let k := table (tag M ws)
  if k < 1296 then badPair M T ws (k/36) (k%36)
  else if h : k-1296 < cuts.length then fits M T K ws cuts[k-1296] else false
theorem combine {M K : Nat} {stock raws : List Nat} {cuts : List Claim} {table : Nat → Nat}
    (coverage : Bank.avM stock M ⊆ raws.toFinset) (valid : ∀ c ∈ cuts, Valid c)
    (checked : raws.sublists.all (leafTest M (TARGET_FULL &&& M) K cuts table) = true) :
    Bank.SubRefute stock M K := by
  intro hb
  obtain ⟨zs,hlen,S,hsub,tr⟩ := compress_trace hb
  let l := raws.filter (fun w => w ∈ S)
  have eq : l.toFinset = S := by
    ext w
    simp only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right, fun hw => ⟨List.mem_toFinset.mp (coverage (hsub hw)), hw⟩⟩
  rw [← eq] at tr
  have mem : l ∈ raws.sublists := List.mem_sublists.mpr List.filter_sublist
  have ok := List.all_eq_true.mp checked l mem
  simp only [leafTest] at ok
  split at ok
  · exact badDenied ok tr
  · split at ok
    · exact denied ok (valid _ (List.getElem_mem _)) hlen tr
    · contradiction
end Supports
end Floor708
namespace Floor708.Tree
open Supports
inductive Plan where
 | bad (p n : Nat)
 | cut (i : Nat)
 | branch (off on_ : Plan)
def check (M T K : Nat) (cuts : List Claim) : Plan → List Nat → List Nat → Bool
 | .bad p n, lo, rem => badPair M T (lo ++ rem) p n
 | .cut i, lo, [] => if h : i < cuts.length then fits M T K lo cuts[i] else false
 | .branch off on_, lo, w :: rem => check M T K cuts off lo rem && check M T K cuts on_ (w :: lo) rem
 | _, _, _ => false
theorem sound {M T K : Nat} {cuts : List Claim} (hv : ∀ c ∈ cuts, Valid c) (p : Plan) (lo rem : List Nat)
  (ok : check M T K cuts p lo rem = true) {s : Finset Nat} (hle : lo.toFinset ⊆ s) (hhi : s ⊆ (lo ++ rem).toFinset)
  {zs : List Nat} (len : zs.length ≤ K) (tr : liveTrace (bopM M) (uopM M) T zs s) : False := by
  induction p generalizing lo rem with
  | bad p n =>
    simp only [check,badPair,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨hp,hn⟩,ne⟩,re⟩ := ok
    obtain ⟨w,hw,sep⟩ := liveTrace_separates (fun w : Nat => w.testBit p ≠ w.testBit n) ne
      (bopM_sep M p n) (uopM_sep M p n hp hn) tr
    exact sep (re _ (List.mem_toFinset.mp (hhi hw)))
  | cut i =>
    cases rem with
    | cons w rs => contradiction
    | nil =>
      simp only [check] at ok
      split at ok
      · have eq : lo.toFinset = s := Finset.Subset.antisymm hle (by simpa using hhi)
        rw [← eq] at tr
        exact denied ok (hv _ (List.getElem_mem _)) len tr
      · contradiction
  | branch off on_ iho ihn =>
    cases rem with
    | nil => contradiction
    | cons w rs =>
      obtain ⟨aa,bb⟩ := Bool.and_eq_true_iff.mp ok
      by_cases hw : w ∈ s
      · apply ihn (w::lo) rs bb
        · simpa [Finset.insert_subset_iff] using And.intro hw hle
        · simpa [List.toFinset_append, Finset.union_comm,Finset.union_left_comm,Finset.union_assoc] using hhi
      · apply iho lo rs aa hle
        intro u hu
        have hh := hhi hu
        simp only [List.mem_toFinset,List.mem_append,List.mem_cons] at hh ⊢
        rcases hh with h|h|h
        · exact Or.inl h
        · exact False.elim (hw (h ▸ hu))
        · exact Or.inr h
theorem close {K : Nat} {cuts : List Claim} {p : Plan} (hv : ∀ c ∈ cuts, Valid c)
    (ok : check CELL_FULL (TARGET_FULL &&& CELL_FULL) K cuts p [] INP_ALL = true)
    (cov : avM CELL_FULL ⊆ INP_ALL.toFinset) : SubRefute CELL_FULL K := by
  intro hb
  obtain ⟨zs,len,s,sub,tr⟩ := compress_trace hb
  exact sound hv p [] INP_ALL ok (by simp) (sub.trans cov) len tr
end Floor708.Tree
namespace Floor708.Dispatch
open Supports
def Exact (M T K : Nat) (ws : List Nat) := ∀ {zs : List Nat}, zs.length ≤ K → ¬livePor (bopM M) (uopM M) T 0 zs ws.toFinset
inductive Entry where
  | cut (c : Claim)
  | exact (stock : List Nat)
  deriving Inhabited
def Valid (M T K : Nat) : Entry → Prop
  | .cut c => Supports.Valid c
  | .exact stock => Exact M T K stock
def accepts (M T K : Nat) (ws : List Nat) : Entry → Bool
  | .cut c => fits M T K ws c
  | .exact stock => decide (ws.toFinset = stock.toFinset)
theorem leaf {M T K : Nat} {ws : List Nat} (e : Entry) (h : Valid M T K e) (ok : accepts M T K ws e = true) : Exact M T K ws := by
  intro zs len tr
  cases e with
  | cut c => exact denied ok h len (livePor_to_trace tr)
  | exact stock => apply h len; rwa [← of_decide_eq_true ok]
def check (M T K : Nat) (cs : List Entry) : Tree.Plan → List Nat → List Nat → Bool
 | .bad p n, lo, rem => badPair M T (lo ++ rem) p n
 | .cut i, lo, [] => if h : i < cs.length then accepts M T K lo cs[i] else false
 | .branch off on_, lo, w :: rem => check M T K cs off lo rem && check M T K cs on_ (w :: lo) rem
 | _, _, _ => false
theorem sound {M T K : Nat} {cs : List Entry} (hv : ∀ c ∈ cs, Valid M T K c) (p : Tree.Plan) (lo rem : List Nat)
  (ok : check M T K cs p lo rem = true) {s : Finset Nat} (hle : lo.toFinset ⊆ s) (hhi : s ⊆ (lo ++ rem).toFinset)
  {zs : List Nat} (len : zs.length ≤ K) (tr : livePor (bopM M) (uopM M) T 0 zs s) : False := by
  induction p generalizing lo rem with
  | bad p n =>
    simp only [check,badPair,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨hp,hn⟩,ne⟩,re⟩ := ok
    obtain ⟨w,hw,sep⟩ := liveTrace_separates (fun w : Nat => w.testBit p ≠ w.testBit n) ne
      (bopM_sep M p n) (uopM_sep M p n hp hn) (livePor_to_trace tr)
    exact sep (re _ (List.mem_toFinset.mp (hhi hw)))
  | cut i =>
    cases rem with
    | cons w rs => contradiction
    | nil =>
      simp only [check] at ok
      split at ok
      · have eq : lo.toFinset = s := Finset.Subset.antisymm hle (by simpa using hhi)
        exact leaf _ (hv _ (List.getElem_mem _)) ok len (eq ▸ tr)
      · contradiction
  | branch off on_ iho ihn =>
    cases rem with
    | nil => contradiction
    | cons w rs =>
      obtain ⟨aa,bb⟩ := Bool.and_eq_true_iff.mp ok
      by_cases hw : w ∈ s
      · apply ihn (w::lo) rs bb
        · simpa [Finset.insert_subset_iff] using And.intro hw hle
        · simpa [List.toFinset_append, Finset.union_comm,Finset.union_left_comm,Finset.union_assoc] using hhi
      · apply iho lo rs aa hle
        intro u hu
        have hh := hhi hu
        simp only [List.mem_toFinset,List.mem_append,List.mem_cons] at hh ⊢
        rcases hh with h|h|h
        · exact Or.inl h
        · exact False.elim (hw (h ▸ hu))
        · exact Or.inr h
theorem close {K : Nat} {cs : List Entry} {p : Tree.Plan} (hv : ∀ c ∈ cs, Valid CELL_FULL (TARGET_FULL &&& CELL_FULL) K c)
    (ok : check CELL_FULL (TARGET_FULL &&& CELL_FULL) K cs p [] INP_ALL = true)
    (cov : avM CELL_FULL ⊆ INP_ALL.toFinset) : SubRefute CELL_FULL K := by
  intro hb
  obtain ⟨zs,len,s,sub,tr⟩ := exists_min_por hb
  exact sound hv p [] INP_ALL ok (by simp) (sub.trans cov) len tr
theorem bankClose {M K : Nat} {stock raws : List Nat} {cs : List Entry} {p : Tree.Plan}
    (hv : ∀ c ∈ cs, Valid M (TARGET_FULL &&& M) K c)
    (ok : check M (TARGET_FULL &&& M) K cs p [] raws = true)
    (cov : Bank.avM stock M ⊆ raws.toFinset) : Bank.SubRefute stock M K := by
  intro hb
  obtain ⟨zs,len,s,sub,tr⟩ := exists_min_por hb
  exact sound hv p [] raws ok (by simp) (sub.trans cov) len tr
end Floor708.Dispatch
namespace Floor708.Slice
structure Cfg where
 m : Nat
 t : Nat
 ng : Nat
 f : Nat
 gd : Nat
 bi : Nat
 k : Nat
 ls : List (Nat × Nat)
def word (t l h a b : Nat) : W := ⟨t,l,h,l &&& (l ^^^ h),l ^^^ h,a,b,a ||| b⟩
def ww (w : W) := [w.tt,w.lo,w.hi,w.s0,w.s1,w.a,w.b,w.c]
theorem wordInj : Function.Injective ww := by
  rintro ⟨t,l,h,p,q,a,b,c⟩ ⟨u,v,w,x,y,g,z,r⟩ e
  simpa [ww] using e
def ss (s : St) := (s.ls,s.pz,s.ws.map ww)
theorem stInj : Function.Injective ss := by
  rintro ⟨i,j,l⟩ ⟨a,b,q⟩ h
  simp [ss] at h
  obtain ⟨rfl,rfl,h⟩ := h
  obtain rfl := List.map_injective_iff.mpr wordInj h
  rfl
def test (p : Cfg) (k : Nat) (s : St) := !noptF p.m p.t p.ng p.f p.gd k s.ls s.pz s.ws
abbrev Deny (p : Cfg) (k : Nat) (xs : List St) := xs.all (test p k) = true
theorem join {p : Cfg} {k} {a b : List St} (x : Deny p k a) (y : Deny p k b) : Deny p k (a++b) := by
  simpa [Deny,List.all_append] using Bool.and_eq_true_iff.mpr ⟨x,y⟩
theorem branch (p : Cfg) {k} (s : St) {xs : List St} (hd : Deny p (k+2) xs)
    (eq : (kidsL p.m p.f p.gd (k+2) s).map ss = xs.map ss)
    (hg : isGoalW p.t s.ws = false) : Deny p (k+3) [s] := by
  have eq' := List.map_injective_iff.mpr stInj eq
  rw [← eq'] at hd
  exact expand_refute p.m p.t p.ng p.f p.gd k [s] (by simp [hg]) (by simpa [Deny,test] using hd)
def roots (p : Cfg) (stock : List Nat) := ((Bank.mkInpw stock p.m p.t p.ls).sublists.filter (okRoot p.f p.gd p.bi p.k)).map fun l => (⟨0,p.bi-sumC l,l⟩ : St)
theorem close (p : Cfg) {stock : List Nat} {xs : List St}
    (hs : ∀ q ∈ p.ls, Bank.SubRefute stock q.1 (q.2-1)) (hd : Deny p p.k xs)
    (eq : (roots p stock).all (fun s => (xs.map ss).contains (ss s)) = true)
    (ck : Bank.checkNode stock p.m p.t p.ng p.f p.gd p.bi p.k p.ls (Bank.mkInpw stock p.m p.t p.ls) = true) :
    Bank.SubRefute stock p.m p.k := by
  apply Bank.prove_submat ck hs
  apply List.all_eq_true.mpr
  intro s hm
  obtain ⟨j,hj,he⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp eq s hm))
  exact stInj he ▸ List.all_eq_true.mp hd j hj
end Floor708.Slice
namespace Floor708.Bank
theorem semantic {stock : List ℕ} {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode stock M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute stock p.1 (p.2 - 1))
    (hRoots : ∀ l ∈ inpw.sublists.filter (okRoot m60 guard binit K), ∀ zs : List Nat,
      (l.map W.tt).Nodup → (∀ w ∈ l, WWF M (mkPairs M target (List.range NM)) lanes w) →
      LaneInv (avM stock) lanes K (binit - sumC l) l →
      livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset → zs.length ≤ K → False) : SubRefute stock M K := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM stock p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31 := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_por hb
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avM, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (avM stock) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avM stock (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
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
    rw [hguard]; exact laneInv_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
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
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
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
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact hRoots l hl_root zs hl_nd hwf_l hinv_l hpor' hzs_le
theorem semanticExact {stock : List ℕ} {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode stock M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute stock p.1 (p.2 - 1))
    (same : (inpw.map W.tt).toFinset = stock.toFinset)
    (terminal : ∀ zs : List Nat, (inpw.map W.tt).Nodup → (∀ w ∈ inpw, WWF M (mkPairs M target (List.range NM)) lanes w) → LaneInv (avM stock) lanes K (binit-sumC inpw) inpw → livePor (bopM M) (uopM M) target 0 zs (inpw.map W.tt).toFinset → zs.length ≤ K → False) : Dispatch.Exact M target K stock := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM stock p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31 := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs hzs_le hpor
  let l := inpw
  have hl_nd : (l.map W.tt).Nodup := hnd_inpw
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw => checkW_WWF (hwf_inpw w hw)
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := same ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (avM stock) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avM stock (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := hw
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  exact terminal zs hl_nd hwf_l hinv_l hpor' hzs_le
end Floor708.Bank
namespace Floor708
namespace FrontPlan
structure Chart where
  stock : List Nat
  m : Nat
  mask : Nat
  guard : Nat
  init : Nat
  lanes : List (Nat × Nat)
def tgt (c : Chart) := TARGET_FULL &&& c.m
def prs (c : Chart) := mkPairs c.m (tgt c) (List.range NM)
structure Good (c : Chart) : Prop where
  nonzero : tgt c ≠ 0
  nonfull : tgt c ≠ c.m
  f : c.mask = 2 ^ (prs c).length - 1
  g : c.guard = packedGuard c.lanes.length
  ls : ∀ p ∈ c.lanes, p.1 &&& c.m = p.1 ∧ tgt c &&& p.1 ≠ 0 ∧ tgt c &&& p.1 ≠ p.1 ∧ 1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (tgt c &&& p.1) (p.2 - 1) (Bank.avM c.stock p.1)
def Alive (c : Chart) (k : Nat) (s : St) : Prop := (s.ws.map W.tt).Nodup ∧ (∀ w ∈ s.ws, WWF c.m (prs c) c.lanes w) ∧ LaneInv (Bank.avM c.stock) c.lanes k s.pz s.ws ∧ ∃ zs : List Nat, livePor (bopM c.m) (uopM c.m) (tgt c) s.ls zs (s.ws.map W.tt).toFinset ∧ zs.length ≤ k
def common (m k : Nat) (ws : List Nat) : Bool :=
  let t := TARGET_FULL &&& m
  let f := 2 ^ (mkPairs m t (List.range NM)).length - 1
  Bank.runNode ws m t (m ^^^ t) f 0 0 k []
def probe (c : Chart) (k m : Nat) (ws : List Nat) :=
  let leaves := (ws.filter (isFlatOn m)).length
  Nat.beq (Nat.land m c.m) m && !(Nat.beq (Nat.land (tgt c) m) 0) && !(Nat.beq (Nat.land (tgt c) m) m) && common m (k-leaves) ws
theorem probe_sound {c : Chart} {k m : Nat} {s : St} (h : probe c k m (s.ws.map W.tt) = true) : ¬ Alive c k s := by
  rintro ⟨nd,_,_,zs,tr,le⟩
  simp only [probe,Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,land_eq] at h
  obtain ⟨⟨⟨sub,z⟩,u⟩,hc⟩ := h
  have np : tgt c &&& m ≠ 0 := fun q => by simp [q] at z
  have nf : tgt c &&& m ≠ m := fun q => by simp [q] at u
  let ws := s.ws.map W.tt
  have av : ∀ w ∈ ws.toFinset, inAvailM m (Bank.avM ws m) (w &&& m) := by
    intro w hw
    by_cases a : w &&& m = 0
    · exact Or.inl a
    by_cases b : w &&& m = m
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,List.mem_toFinset.mp hw,rfl⟩),a,b⟩))
  obtain ⟨j,sz,b⟩ := liveTrace_proj_submat sub np nf zs _ _ (livePor_to_trace tr) av
  have ef : (ws.toFinset.filter (fun w => isFlatOn m w = true)) = (ws.filter (isFlatOn m)).toFinset := by ext; simp
  rw [ef,List.toFinset_card_of_nodup (nd.filter _)] at sz
  have te : tgt c &&& m = TARGET_FULL &&& m := by simp [tgt,Nat.and_assoc,Nat.and_comm c.m m,sub]
  rw [te] at b
  exact Bank.prove_node ball_nil hc (build_mono b (by omega))
inductive Plan where
  | endp
  | cut (m : Nat)
  | known (p : Supports.Claim) (proof : Supports.Valid p)
  | split (ls : List Plan)
def fact (m k : Nat) (ws : List Nat) (h : common m k ws = true := by decide +kernel) : Plan :=
  .known ⟨m,ws,k⟩ (Bank.prove_node ball_nil h)
def both {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x::xs, y::ys => f x y && both f xs ys
  | _, _ => false
theorem both_ok {α β : Type} {f : α → β → Bool} {xs : List α} {ys : List β} (h : both f xs ys = true) : ∀ y ∈ ys, ∃ x ∈ xs, f x y = true := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [both]
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys =>
      obtain ⟨ab,tail⟩ := Bool.and_eq_true_iff.mp h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | mem
      · exact ⟨a,by simp,ab⟩
      · obtain ⟨x,hx,v⟩ := ih tail y mem; exact ⟨x,List.mem_cons_of_mem _ hx,v⟩
def leaf (c : Chart) (k : Nat) (s : St) := !noptF c.m (tgt c) (c.m ^^^ tgt c) c.mask c.guard k s.ls s.pz s.ws
def eval (c : Chart) : Nat → Plan → St → Bool
  | k, .endp, s => leaf c k s
  | k, .cut m, s => probe c k m (s.ws.map W.tt)
  | k, .known p _, s => Supports.fits c.m (tgt c) k (s.ws.map W.tt) p
  | n+3, .split xs, s => !isGoalW (tgt c) s.ws && both (eval c (n+2)) xs (kidsL c.m c.mask c.guard (n+2) s)
  | _, .split _, _ => false
theorem sound {c : Chart} (g : Good c) : ∀ (k : Nat) (x : Plan) (s : St), eval c k x s = true → ¬ Alive c k s := by
  have hp : ∀ pq ∈ prs c, c.m.testBit pq.1 = true ∧ (tgt c).testBit pq.1 = true ∧ c.m.testBit pq.2 = true ∧ (tgt c).testBit pq.2 = false := valid_mkPairs c.m (tgt c) (List.range NM)
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x s h al
    obtain ⟨nd,wf,inv,zs,tr,le⟩ := al
    cases x with
    | endp =>
      simp only [eval,leaf] at h
      rw [g.f,g.g,noptF_complete g.nonzero g.nonfull hp g.ls k s.ls s.pz zs s.ws nd wf inv tr le] at h
      contradiction
    | cut m =>
      simp only [eval] at h
      exact probe_sound (s:=s) h ⟨nd,wf,inv,zs,tr,le⟩
    | known p hP =>
      simp only [eval] at h
      exact Supports.denied h hP le (livePor_to_trace tr)
    | split xs =>
      cases k with
      | zero => contradiction
      | succ k => cases k with
        | zero => contradiction
        | succ k => cases k with
          | zero => contradiction
          | succ n =>
            obtain ⟨ng,ok⟩ := Bool.and_eq_true_iff.mp h
            have notg : s.ws.map W.tt ≠ [tgt c] := by
              intro one; simp [isGoalW_eq,one] at ng
            obtain ⟨child,hch,zs',le',nd',wf',inv',tr'⟩ := step_kidsL hp g.ls nd wf inv tr le notg
            rw [←g.g,←g.f] at hch
            obtain ⟨p,_,cert⟩ := both_ok ok child hch
            exact ih (n+2) (by omega) p child cert ⟨nd',wf',inv',zs',tr',le'⟩
def initial (c : Chart) (k : Nat) := ((Bank.mkInpw c.stock c.m (tgt c) c.lanes).sublists.filter (okRoot c.mask c.guard c.init k)).map fun l => (⟨0,c.init - sumC l,l⟩ : St)
theorem closeNode {c : Chart} {k : Nat} (prev : ∀ p ∈ c.lanes, Bank.SubRefute c.stock p.1 (p.2-1))
    (hc : Bank.checkNode c.stock c.m (tgt c) (c.m ^^^ tgt c) c.mask c.guard c.init k c.lanes (Bank.mkInpw c.stock c.m (tgt c) c.lanes) = true)
    (ds : ∀ s ∈ initial c k, ¬ Alive c k s) : Bank.SubRefute c.stock c.m k := by
  apply Bank.semantic hc prev
  intro l mem zs nd wf inv tr le
  exact ds ⟨0,c.init - sumC l,l⟩ (List.mem_map.mpr ⟨l,mem,rfl⟩) ⟨nd,wf,inv,zs,tr,le⟩
theorem good {c : Chart} (prev : ∀ p ∈ c.lanes, Bank.SubRefute c.stock p.1 (p.2-1))
    (a : decide (tgt c ≠ 0 ∧ tgt c ≠ c.m ∧ c.mask = 2 ^ (prs c).length - 1 ∧ c.guard = packedGuard c.lanes.length ∧ ∀ p ∈ c.lanes, p.1 &&& c.m = p.1 ∧ tgt c &&& p.1 ≠ 0 ∧ tgt c &&& p.1 ≠ p.1 ∧ 1 ≤ p.2) = true) : Good c := by
  obtain ⟨z,u,m,g,ps⟩ := of_decide_eq_true a
  refine ⟨z,u,m,g,?_⟩
  intro p hp
  obtain ⟨sub,zn,un,le⟩ := ps p hp
  have eq : tgt c &&& p.1 = TARGET_FULL &&& p.1 := by simp [tgt,Nat.and_assoc,Nat.and_comm c.m p.1,sub]
  exact ⟨sub,zn,un,le,eq ▸ prev _ hp⟩
end FrontPlan
end Floor708
namespace Floor708.FrontPlan
abbrev ends957 (n : Nat) := List.replicate n Plan.endp
abbrev Safe (c : Chart) (k : Nat) (s : St) := Good c → ¬ Alive c k s
abbrev SafeList (c : Chart) (k : Nat) (l : List St) := ∀ s ∈ l, Safe c k s
theorem chain {c : Chart} {k : Nat} {l : List St} {i : Nat} (n : Nat)
    (a : SafeList c k ((l.drop i).take n)) (b : SafeList c k (l.drop (i+n))) : SafeList c k (l.drop i) := by
  intro s hs; rw [← List.take_append_drop n (l.drop i),List.mem_append] at hs
  rcases hs with h | h
  · exact a s h
  · exact b s (by simpa [List.drop_drop] using h)
theorem group {c : Chart} {k : Nat} {l : List St} {i : Nat} (xs : List Plan) (b : SafeList c k (l.drop (i+xs.length)))
    (ok : both (eval c k) xs ((l.drop i).take xs.length) = true := by decide +kernel) : SafeList c k (l.drop i) := by
  apply chain xs.length _ b
  intro s hs g
  obtain ⟨p,_,h⟩ := both_ok ok s hs
  exact sound g k p s h
theorem one {c : Chart} {k : Nat} {l : List St} {i : Nat} {s : St} (h : Safe c k s) (b : SafeList c k (l.drop (i+1)))
    (eq : ((l.drop i).take 1).map Slice.ss = [Slice.ss s] := by decide +kernel) : SafeList c k (l.drop i) := by
  apply chain 1 _ b
  have eql : (l.drop i).take 1 = [s] := List.map_injective_iff.mpr Slice.stInj eq
  simpa [SafeList,eql] using h
theorem done {c : Chart} {k : Nat} {l : List St} {i : Nat}
    (e : (l.drop i).isEmpty = true := by decide +kernel) : SafeList c k (l.drop i) := by
  simpa [SafeList,List.isEmpty_iff.mp e]
def childList (c : Chart) (n : Nat) (s : St) := kidsL c.m c.mask c.guard n s
theorem childSafe {c : Chart} {n : Nat} {s : St} (a : SafeList c (n+2) (childList c (n+2) s))
    (ng : isGoalW (tgt c) s.ws = false := by decide +kernel) : Safe c (n+3) s := by
  rintro g ⟨nd,wf,inv,zs,tr,le⟩
  have hp : ∀ pq ∈ prs c, c.m.testBit pq.1 = true ∧ (tgt c).testBit pq.1 = true ∧ c.m.testBit pq.2 = true ∧ (tgt c).testBit pq.2 = false := valid_mkPairs c.m (tgt c) (List.range NM)
  have notg : s.ws.map W.tt ≠ [tgt c] := by intro one; simp [isGoalW_eq,one] at ng
  obtain ⟨child,hch,zz,cz,nd',wf',inv',tr'⟩ := step_kidsL hp g.ls nd wf inv tr le notg
  rw [←g.g,←g.f] at hch
  exact a child hch g ⟨nd',wf',inv',zz,tr',cz⟩
theorem rootsBound {c : Chart} {k : Nat} {rr : List St}
    (a : SafeList c k rr) (prev : ∀ p ∈ c.lanes, Bank.SubRefute c.stock p.1 (p.2-1))
    (eq : (initial c k).all (fun s => (rr.map Slice.ss).contains (Slice.ss s)) = true := by decide +kernel)
    (hc : Bank.checkNode c.stock c.m (tgt c) (c.m ^^^ tgt c) c.mask c.guard c.init k c.lanes (Bank.mkInpw c.stock c.m (tgt c) c.lanes) = true := by decide +kernel)
    (gg : decide (tgt c ≠ 0 ∧ tgt c ≠ c.m ∧ c.mask = 2 ^ (prs c).length - 1 ∧ c.guard = packedGuard c.lanes.length ∧ ∀ p ∈ c.lanes, p.1 &&& c.m = p.1 ∧ tgt c &&& p.1 ≠ 0 ∧ tgt c &&& p.1 ≠ p.1 ∧ 1 ≤ p.2) = true := by decide +kernel) : Bank.SubRefute c.stock c.m k := by
  apply closeNode prev hc
  intro s hs
  obtain ⟨j,hj,he⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp eq s hs))
  exact Slice.stInj he ▸ a j hj (good prev gg)
def exactRoot (c : Chart) := let l := Bank.mkInpw c.stock c.m (tgt c) c.lanes; (⟨0,c.init-sumC l,l⟩ : St)
theorem exactBound {c : Chart} {k : Nat} {s : St} (a : Safe c k s) (prev : ∀ p ∈ c.lanes, Bank.SubRefute c.stock p.1 (p.2-1))
    (eq : Slice.ss (exactRoot c) = Slice.ss s := by decide +kernel)
    (same : (Bank.mkInpw c.stock c.m (tgt c) c.lanes |>.map W.tt).toFinset = c.stock.toFinset := by decide +kernel)
    (hc : Bank.checkNode c.stock c.m (tgt c) (c.m ^^^ tgt c) c.mask c.guard c.init k c.lanes (Bank.mkInpw c.stock c.m (tgt c) c.lanes) = true := by decide +kernel)
    (gg : decide (tgt c ≠ 0 ∧ tgt c ≠ c.m ∧ c.mask = 2 ^ (prs c).length - 1 ∧ c.guard = packedGuard c.lanes.length ∧ ∀ p ∈ c.lanes, p.1 &&& c.m = p.1 ∧ tgt c &&& p.1 ≠ 0 ∧ tgt c &&& p.1 ≠ p.1 ∧ 1 ≤ p.2) = true := by decide +kernel) : Dispatch.Exact c.m (tgt c) k c.stock := by
  apply Bank.semanticExact hc prev same
  intro zs nd wf inv tr le
  have h : Safe c k (exactRoot c) := Slice.stInj eq ▸ a
  exact h (good prev gg) ⟨nd,wf,inv,zs,tr,le⟩
end Floor708.FrontPlan
namespace Floor708.FrontPlan
def subStock957 {α : Type} : List α → List (List α)
  | [] => [[]]
  | a::xs => let z := subStock957 xs; z ++ z.map (a :: ·)
def rootStock957 (c : Chart) (k : Nat) : List St := ((subStock957 (Bank.mkInpw c.stock c.m (tgt c) c.lanes)).filter (okRoot c.mask c.guard c.init k)).map fun l => ⟨0,c.init - sumC l,l⟩
end Floor708.FrontPlan
namespace Floor708
open FrontPlan
def z495 : Chart := ⟨[31,31744,2164802,8659208],27289626,(2^20-1),packedGuard 0,packedBInit 7 [],[]⟩
abbrev r495 := initial z495 7
theorem F495 : Bank.SubRefute [31,31744,2164802,8659208] 27289626 7 := Bank.prove_node (M:=27289626) (target:=16787458) (ngoal:=10502168) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=7) (lanes:=[]) ball_nil (by decide +kernel)
end Floor708
namespace Floor708
open FrontPlan
def z503 : Chart := ⟨[992,31744,4329604,8659208],947072,(2^20-1),packedGuard 0,packedBInit 7 [],[]⟩
abbrev r503 := initial z503 7
theorem F503 : Bank.SubRefute [992,31744,4329604,8659208] 947072 7 := Bank.prove_node (M:=947072) (target:=536704) (ngoal:=410368) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=7) (lanes:=[]) ball_nil (by decide +kernel)
end Floor708
namespace Floor708
open FrontPlan
def z507 : Chart := ⟨[1015808,32505856,2164802,8659208],28141568,(2^20-1),packedGuard 0,packedBInit 7 [],[]⟩
abbrev r507 := initial z507 7
theorem F507 : Bank.SubRefute [1015808,32505856,2164802,8659208] 28141568 7 := Bank.prove_node (M:=28141568) (target:=17377280) (ngoal:=10764288) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=7) (lanes:=[]) ball_nil (by decide +kernel)
end Floor708
namespace Floor708
open FrontPlan
theorem j49 : Bank.SubRefute [31,31744,32505856,1082401,2164802,8659208] 26240825 6 := Bank.prove_node (M:=26240825) (target:=17835009) (ngoal:=8405816) (m60:=(2^35-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j50 : Bank.SubRefute [31,31744,32505856,1082401,2164802,8659208] 27290432 5 := Bank.prove_node (M:=27290432) (target:=16787520) (ngoal:=10502912) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j51 : Bank.SubRefute [31,31744,32505856,1082401,2164802,8659208] 19943008 5 := Bank.prove_node (M:=19943008) (target:=17828928) (ngoal:=2114080) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j52 : Bank.SubRefute [31,31744,32505856,1082401,2164802,8659208] 28312443 6 := Bank.prove_node (M:=28312443) (target:=17825859) (ngoal:=10486584) (m60:=(2^35-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j53 : Bank.SubRefute [31,31744,32505856,1082401,2164802,8659208] 28340064 6 := Bank.prove_node (M:=28340064) (target:=17837120) (ngoal:=10502944) (m60:=(2^36-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j54 : Bank.SubRefute [31,31744,32505856,1082401,2164802,8659208] 28312416 4 := Bank.prove_node (M:=28312416) (target:=17825856) (ngoal:=10486560) (m60:=(2^15-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j55 : Bank.SubRefute [31,31744,32505856,1082401,2164802,8659208] 28339227 7 := Bank.prove_node (M:=28339227) (target:=17837059) (ngoal:=10502168) (m60:=(2^35-1)) (guard:=0) (binit:=0) (K:=7) (lanes:=[]) ball_nil (by decide +kernel)
theorem j56 : Bank.SubRefute [31,31744,32505856,1082401,2164802,8659208] 19943027 6 := Bank.prove_node (M:=19943027) (target:=17828931) (ngoal:=2114096) (m60:=(2^35-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
def z509 : Chart := ⟨[31,31744,32505856,1082401,2164802,8659208],28340091,(2^64-1),packedGuard 8,packedBInit 9 [(26240825,7),(27290432,6),(19943008,6),(28312443,7),(28340064,7),(28312416,5),(28339227,8),(19943027,7)],[(26240825,7),(27290432,6),(19943008,6),(28312443,7),(28340064,7),(28312416,5),(28339227,8),(19943027,7)]⟩
abbrev r509 := initial z509 9
abbrev j154 := r509.getD 0 ⟨0,0,[]⟩
abbrev j12 := childList z509 8 j154
theorem j180 : SafeList z509 8 (j12.drop 32) := group (ends957 8) (done)
theorem j179 : SafeList z509 8 (j12.drop 30) := group (ends957 2) (j180)
theorem j178 : SafeList z509 8 (j12.drop 25) := group (ends957 5) (j179)
theorem j176 : SafeList z509 8 (j12.drop 19) := group (ends957 6) (j178)
theorem j175 : SafeList z509 8 (j12.drop 17) := group (ends957 2) (j176)
theorem j174 : SafeList z509 8 (j12.drop 15) := group (ends957 2) (j175)
theorem j173 : SafeList z509 8 (j12.drop 10) := group (ends957 5) (j174)
theorem j182 : SafeList z509 8 (j12.drop 8) := group (ends957 2) (j173)
theorem j181 : SafeList z509 8 (j12.drop 7) := group (ends957 1) (j182)
theorem j177 : SafeList z509 8 (j12.drop 2) := group (ends957 5) (j181)
theorem j172 : SafeList z509 8 (j12.drop 0) := group (ends957 2) (j177)
set_option maxRecDepth 100000 in
theorem j1 : Safe z509 9 j154 := childSafe j172 (by decide +kernel)
theorem j183 : SafeList z509 9 (r509.drop 0) := one j1 (done)
theorem F509 : Bank.SubRefute [31,31744,32505856,1082401,2164802,8659208] 28340091 9 := by
  apply @rootsBound z509 9 r509
  · exact j183
  · exact (ball_cons j49 (ball_cons j50 (ball_cons j51 (ball_cons j52 (ball_cons j53 (ball_cons j54 (ball_cons j55 (ball_cons j56 ball_nil))))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
theorem j57 : Bank.SubRefute [992,31744,32505856,2164802,4329604,8659208] 27289626 5 := Bank.prove_node (M:=27289626) (target:=16787458) (ngoal:=10502168) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j58 : Bank.SubRefute [992,31744,32505856,2164802,4329604,8659208] 31488960 7 := Bank.prove_node (M:=31488960) (target:=20986048) (ngoal:=10502912) (m60:=(2^35-1)) (guard:=0) (binit:=0) (K:=7) (lanes:=[]) ball_nil (by decide +kernel)
theorem j59 : Bank.SubRefute [992,31744,32505856,2164802,4329604,8659208] 31488030 6 := Bank.prove_node (M:=31488030) (target:=20985858) (ngoal:=10502172) (m60:=(2^36-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j60 : Bank.SubRefute [992,31744,32505856,2164802,4329604,8659208] 27290458 6 := Bank.prove_node (M:=27290458) (target:=16787522) (ngoal:=10502936) (m60:=(2^35-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j61 : Bank.SubRefute [992,31744,32505856,2164802,4329604,8659208] 29389724 6 := Bank.prove_node (M:=29389724) (target:=20983936) (ngoal:=8405788) (m60:=(2^35-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j62 : Bank.SubRefute [992,31744,32505856,2164802,4329604,8659208] 23069398 5 := Bank.prove_node (M:=23069398) (target:=20971714) (ngoal:=2097684) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j63 : Bank.SubRefute [992,31744,32505856,2164802,4329604,8659208] 27289600 4 := Bank.prove_node (M:=27289600) (target:=16787456) (ngoal:=10502144) (m60:=(2^9-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j64 : Bank.SubRefute [992,31744,32505856,2164802,4329604,8659208] 23091926 6 := Bank.prove_node (M:=23091926) (target:=20977858) (ngoal:=2114068) (m60:=(2^35-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
def z510 : Chart := ⟨[992,31744,32505856,2164802,4329604,8659208],31488990,(2^64-1),packedGuard 8,packedBInit 9 [(27289626,6),(31488960,8),(31488030,7),(27290458,7),(29389724,7),(23069398,6),(27289600,5),(23091926,7)],[(27289626,6),(31488960,8),(31488030,7),(27290458,7),(29389724,7),(23069398,6),(27289600,5),(23091926,7)]⟩
abbrev r510 := initial z510 9
abbrev j155 := r510.getD 0 ⟨0,0,[]⟩
abbrev j13 := childList z510 8 j155
theorem j190 : SafeList z510 8 (j13.drop 29) := group (ends957 10) (done)
theorem j189 : SafeList z510 8 (j13.drop 27) := group (ends957 2) (j190)
theorem j188 : SafeList z510 8 (j13.drop 24) := group (ends957 3) (j189)
theorem j186 : SafeList z510 8 (j13.drop 17) := group (ends957 7) (j188)
theorem j185 : SafeList z510 8 (j13.drop 12) := group (ends957 5) (j186)
theorem j191 : SafeList z510 8 (j13.drop 7) := group (ends957 5) (j185)
theorem j187 : SafeList z510 8 (j13.drop 2) := group (ends957 5) (j191)
theorem j184 : SafeList z510 8 (j13.drop 0) := group (ends957 2) (j187)
set_option maxRecDepth 100000 in
theorem j2 : Safe z510 9 j155 := childSafe j184 (by decide +kernel)
theorem j192 : SafeList z510 9 (r510.drop 0) := one j2 (done)
theorem F510 : Bank.SubRefute [992,31744,32505856,2164802,4329604,8659208] 31488990 9 := by
  apply @rootsBound z510 9 r510
  · exact j192
  · exact (ball_cons j57 (ball_cons j58 (ball_cons j59 (ball_cons j60 (ball_cons j61 (ball_cons j62 (ball_cons j63 (ball_cons j64 ball_nil))))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
theorem j65 : Bank.SubRefute [31744,1015808,32505856,2164802,4329604,8659208] 30306304 6 := Bank.prove_node (M:=30306304) (target:=21508096) (ngoal:=8798208) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j66 : Bank.SubRefute [31744,1015808,32505856,2164802,4329604,8659208] 743424 4 := Bank.prove_node (M:=743424) (target:=595968) (ngoal:=147456) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j67 : Bank.SubRefute [31744,1015808,32505856,2164802,4329604,8659208] 27289600 4 := Bank.prove_node (M:=27289600) (target:=16787456) (ngoal:=10502144) (m60:=(2^9-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j68 : Bank.SubRefute [31744,1015808,32505856,2164802,4329604,8659208] 28141568 6 := Bank.prove_node (M:=28141568) (target:=17377280) (ngoal:=10764288) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
def z511 : Chart := ⟨[31744,1015808,32505856,2164802,4329604,8659208],32471040,(2^35-1),packedGuard 4,packedBInit 8 [(30306304,7),(743424,5),(27289600,5),(28141568,7)],[(30306304,7),(743424,5),(27289600,5),(28141568,7)]⟩
abbrev r511 := initial z511 8
theorem j193 : SafeList z511 8 (r511.drop 0) := group (ends957 4) (done)
theorem F511 : Bank.SubRefute [31744,1015808,32505856,2164802,4329604,8659208] 32471040 8 := by
  apply @rootsBound z511 8 r511
  · exact j193
  · exact (ball_cons j65 (ball_cons j66 (ball_cons j67 (ball_cons j68 ball_nil))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
theorem j69 : Bank.SubRefute [31,992,31744,1082401,2164802,17318416] 19943027 7 := Bank.prove_node (M:=19943027) (target:=17828931) (ngoal:=2114096) (m60:=(2^35-1)) (guard:=0) (binit:=0) (K:=7) (lanes:=[]) ball_nil (by decide +kernel)
theorem j70 : Bank.SubRefute [31,992,31744,1082401,2164802,17318416] 25191192 5 := Bank.prove_node (M:=25191192) (target:=16785408) (ngoal:=8405784) (m60:=(2^12-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j71 : Bank.SubRefute [31,992,31744,1082401,2164802,17318416] 28339227 6 := Bank.prove_node (M:=28339227) (target:=17837059) (ngoal:=10502168) (m60:=(2^35-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j72 : Bank.SubRefute [31,992,31744,1082401,2164802,17318416] 27289626 5 := Bank.prove_node (M:=27289626) (target:=16787458) (ngoal:=10502168) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j73 : Bank.SubRefute [31,992,31744,1082401,2164802,17318416] 27290432 5 := Bank.prove_node (M:=27290432) (target:=16787520) (ngoal:=10502912) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j74 : Bank.SubRefute [31,992,31744,1082401,2164802,17318416] 28312443 6 := Bank.prove_node (M:=28312443) (target:=17825859) (ngoal:=10486584) (m60:=(2^35-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j75 : Bank.SubRefute [31,992,31744,1082401,2164802,17318416] 26240025 5 := Bank.prove_node (M:=26240025) (target:=17835009) (ngoal:=8405016) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j76 : Bank.SubRefute [31,992,31744,1082401,2164802,17318416] 3148896 4 := Bank.prove_node (M:=3148896) (target:=1051712) (ngoal:=2097184) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j77 : Bank.SubRefute [31,992,31744,1082401,2164802,17318416] 19922963 4 := Bank.prove_node (M:=19922963) (target:=17825795) (ngoal:=2097168) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
def z751 : Chart := ⟨[31,992,31744,1082401,2164802,17318416],28340091,(2^64-1),packedGuard 9,packedBInit 9 [(19943027,8),(25191192,6),(28339227,7),(27289626,6),(27290432,6),(28312443,7),(26240025,6),(3148896,5),(19922963,5)],[(19943027,8),(25191192,6),(28339227,7),(27289626,6),(27290432,6),(28312443,7),(26240025,6),(3148896,5),(19922963,5)]⟩
abbrev r751 := initial z751 9
abbrev j156 := r751.getD 0 ⟨0,0,[]⟩
abbrev j14 := childList z751 8 j156
theorem j197 : SafeList z751 8 (j14.drop 26) := group (ends957 12) (done)
theorem j196 : SafeList z751 8 (j14.drop 17) := group (ends957 9) (j197)
theorem j195 : SafeList z751 8 (j14.drop 13) := group (ends957 4) (j196)
theorem j199 : SafeList z751 8 (j14.drop 5) := group (ends957 8) (j195)
theorem j198 : SafeList z751 8 (j14.drop 3) := group (ends957 2) (j199)
theorem j194 : SafeList z751 8 (j14.drop 0) := group (ends957 3) (j198)
set_option maxRecDepth 100000 in
theorem j3 : Safe z751 9 j156 := childSafe j194 (by decide +kernel)
theorem j200 : SafeList z751 9 (r751.drop 0) := one j3 (done)
theorem F751 : Bank.SubRefute [31,992,31744,1082401,2164802,17318416] 28340091 9 := by
  apply @rootsBound z751 9 r751
  · exact j200
  · exact (ball_cons j69 (ball_cons j70 (ball_cons j71 (ball_cons j72 (ball_cons j73 (ball_cons j74 (ball_cons j75 (ball_cons j76 (ball_cons j77 ball_nil)))))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
theorem j78 : Bank.SubRefute [992,31744,32505856,2164802,4329604,17318416] 30307200 6 := Bank.prove_node (M:=30307200) (target:=21508224) (ngoal:=8798976) (m60:=(2^36-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j79 : Bank.SubRefute [992,31744,32505856,2164802,4329604,17318416] 28142400 6 := Bank.prove_node (M:=28142400) (target:=17377344) (ngoal:=10765056) (m60:=(2^36-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j80 : Bank.SubRefute [992,31744,32505856,2164802,4329604,17318416] 879424 5 := Bank.prove_node (M:=879424) (target:=600128) (ngoal:=279296) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j81 : Bank.SubRefute [992,31744,32505856,2164802,4329604,17318416] 28141568 5 := Bank.prove_node (M:=28141568) (target:=17377280) (ngoal:=10764288) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j82 : Bank.SubRefute [992,31744,32505856,2164802,4329604,17318416] 947072 5 := Bank.prove_node (M:=947072) (target:=536704) (ngoal:=410368) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j83 : Bank.SubRefute [992,31744,32505856,2164802,4329604,17318416] 30278528 4 := Bank.prove_node (M:=30278528) (target:=21495936) (ngoal:=8782592) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j84 : Bank.SubRefute [992,31744,32505856,2164802,4329604,17318416] 1013760 4 := Bank.prove_node (M:=1013760) (target:=604160) (ngoal:=409600) (m60:=(2^15-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j85 : Bank.SubRefute [992,31744,32505856,2164802,4329604,17318416] 23812800 6 := Bank.prove_node (M:=23812800) (target:=21567680) (ngoal:=2245120) (m60:=(2^32-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j86 : Bank.SubRefute [992,31744,32505856,2164802,4329604,17318416] 1014720 6 := Bank.prove_node (M:=1014720) (target:=604352) (ngoal:=410368) (m60:=(2^35-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
def z759 : Chart := ⟨[992,31744,32505856,2164802,4329604,17318416],32472000,(2^63-1),packedGuard 9,packedBInit 9 [(30307200,7),(28142400,7),(879424,6),(28141568,6),(947072,6),(30278528,5),(1013760,5),(23812800,7),(1014720,7)],[(30307200,7),(28142400,7),(879424,6),(28141568,6),(947072,6),(30278528,5),(1013760,5),(23812800,7),(1014720,7)]⟩
abbrev r759 := initial z759 9
abbrev j157 := r759.getD 0 ⟨0,0,[]⟩
abbrev j15 := childList z759 8 j157
theorem j203 : SafeList z759 8 (j15.drop 29) := group (ends957 12) (done)
theorem j202 : SafeList z759 8 (j15.drop 17) := group (ends957 12) (j203)
theorem j204 : SafeList z759 8 (j15.drop 5) := group (ends957 12) (j202)
theorem j201 : SafeList z759 8 (j15.drop 0) := group (ends957 5) (j204)
set_option maxRecDepth 100000 in
theorem j4 : Safe z759 9 j157 := childSafe j201 (by decide +kernel)
theorem j205 : SafeList z759 9 (r759.drop 0) := one j4 (done)
theorem F759 : Bank.SubRefute [992,31744,32505856,2164802,4329604,17318416] 32472000 9 := by
  apply @rootsBound z759 9 r759
  · exact j205
  · exact (ball_cons j78 (ball_cons j79 (ball_cons j80 (ball_cons j81 (ball_cons j82 (ball_cons j83 (ball_cons j84 (ball_cons j85 (ball_cons j86 ball_nil)))))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
theorem j87 : Bank.SubRefute [31,1015808,32505856,2164802,17318416] 878618 5 := Bank.prove_node (M:=878618) (target:=600066) (ngoal:=278552) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j88 : Bank.SubRefute [31,1015808,32505856,2164802,17318416] 28141568 5 := Bank.prove_node (M:=28141568) (target:=17377280) (ngoal:=10764288) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j89 : Bank.SubRefute [31,1015808,32505856,2164802,17318416] 19482624 4 := Bank.prove_node (M:=19482624) (target:=17369088) (ngoal:=2113536) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j90 : Bank.SubRefute [31,1015808,32505856,2164802,17318416] 25976856 5 := Bank.prove_node (M:=25976856) (target:=17309696) (ngoal:=8667160) (m60:=(2^15-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j91 : Bank.SubRefute [31,1015808,32505856,2164802,17318416] 27289626 5 := Bank.prove_node (M:=27289626) (target:=16787458) (ngoal:=10502168) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j92 : Bank.SubRefute [31,1015808,32505856,2164802,17318416] 28114970 4 := Bank.prove_node (M:=28114970) (target:=17367042) (ngoal:=10747928) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j93 : Bank.SubRefute [31,1015808,32505856,2164802,17318416] 10823690 4 := Bank.prove_node (M:=10823690) (target:=75778) (ngoal:=10747912) (m60:=(2^16-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j94 : Bank.SubRefute [31,1015808,32505856,2164802,17318416] 19482642 4 := Bank.prove_node (M:=19482642) (target:=17369090) (ngoal:=2113552) (m60:=(2^15-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
def z763 : Chart := ⟨[31,1015808,32505856,2164802,17318416],28141594,(2^36-1),packedGuard 8,packedBInit 8 [(878618,6),(28141568,6),(19482624,5),(25976856,6),(27289626,6),(28114970,5),(10823690,5),(19482642,5)],[(878618,6),(28141568,6),(19482624,5),(25976856,6),(27289626,6),(28114970,5),(10823690,5),(19482642,5)]⟩
abbrev r763 := initial z763 8
theorem j206 : SafeList z763 8 (r763.drop 0) := group (ends957 1) (done)
theorem F763 : Bank.SubRefute [31,1015808,32505856,2164802,17318416] 28141594 8 := by
  apply @rootsBound z763 8 r763
  · exact j206
  · exact (ball_cons j87 (ball_cons j88 (ball_cons j89 (ball_cons j90 (ball_cons j91 (ball_cons j92 (ball_cons j93 (ball_cons j94 ball_nil))))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
theorem j95 : Bank.SubRefute [31744,1015808,32505856,2164802,4329604,17318416] 27290432 5 := Bank.prove_node (M:=27290432) (target:=16787520) (ngoal:=10502912) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j96 : Bank.SubRefute [31744,1015808,32505856,2164802,4329604,17318416] 32471040 7 := Bank.prove_node (M:=32471040) (target:=21575680) (ngoal:=10895360) (m60:=(2^35-1)) (guard:=0) (binit:=0) (K:=7) (lanes:=[]) ball_nil (by decide +kernel)
theorem j97 : Bank.SubRefute [31744,1015808,32505856,2164802,4329604,17318416] 30278528 4 := Bank.prove_node (M:=30278528) (target:=21495936) (ngoal:=8782592) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j98 : Bank.SubRefute [31744,1015808,32505856,2164802,4329604,17318416] 947072 5 := Bank.prove_node (M:=947072) (target:=536704) (ngoal:=410368) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
def z765 : Chart := ⟨[31744,1015808,32505856,2164802,4329604,17318416],32472000,(2^63-1),packedGuard 4,packedBInit 9 [(27290432,6),(32471040,8),(30278528,5),(947072,6)],[(27290432,6),(32471040,8),(30278528,5),(947072,6)]⟩
abbrev r765 := initial z765 9
abbrev j158 := r765.getD 0 ⟨0,0,[]⟩
abbrev j16 := childList z765 8 j158
theorem j209 : SafeList z765 8 (j16.drop 33) := group (ends957 12) (done)
theorem j208 : SafeList z765 8 (j16.drop 21) := group (ends957 12) (j209)
theorem j210 : SafeList z765 8 (j16.drop 9) := group (ends957 12) (j208)
theorem j207 : SafeList z765 8 (j16.drop 0) := group (ends957 9) (j210)
set_option maxRecDepth 100000 in
theorem j5 : Safe z765 9 j158 := childSafe j207 (by decide +kernel)
theorem j211 : SafeList z765 9 (r765.drop 0) := one j5 (done)
theorem F765 : Bank.SubRefute [31744,1015808,32505856,2164802,4329604,17318416] 32472000 9 := by
  apply @rootsBound z765 9 r765
  · exact j211
  · exact (ball_cons j95 (ball_cons j96 (ball_cons j97 (ball_cons j98 ball_nil))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
theorem j99 : Bank.SubRefute [992,32505856,1082401,2164802,4329604,17318416] 31458270 6 := Bank.prove_node (M:=31458270) (target:=20971714) (ngoal:=10486556) (m60:=(2^35-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j100 : Bank.SubRefute [992,32505856,1082401,2164802,4329604,17318416] 28312443 6 := Bank.prove_node (M:=28312443) (target:=17825859) (ngoal:=10486584) (m60:=(2^35-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j101 : Bank.SubRefute [992,32505856,1082401,2164802,4329604,17318416] 30409661 6 := Bank.prove_node (M:=30409661) (target:=22020225) (ngoal:=8389436) (m60:=(2^35-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j102 : Bank.SubRefute [992,32505856,1082401,2164802,4329604,17318416] 23069398 5 := Bank.prove_node (M:=23069398) (target:=20971714) (ngoal:=2097684) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j103 : Bank.SubRefute [992,32505856,1082401,2164802,4329604,17318416] 11534699 4 := Bank.prove_node (M:=11534699) (target:=1048643) (ngoal:=10486056) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j104 : Bank.SubRefute [992,32505856,1082401,2164802,4329604,17318416] 15729135 6 := Bank.prove_node (M:=15729135) (target:=5243075) (ngoal:=10486060) (m60:=(2^36-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j105 : Bank.SubRefute [992,32505856,1082401,2164802,4329604,17318416] 5243045 4 := Bank.prove_node (M:=5243045) (target:=5243009) (ngoal:=36) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j106 : Bank.SubRefute [992,32505856,1082401,2164802,4329604,17318416] 19923571 5 := Bank.prove_node (M:=19923571) (target:=17825859) (ngoal:=2097712) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
def z766 : Chart := ⟨[992,32505856,1082401,2164802,4329604,17318416],32506879,(2^56-1),packedGuard 8,packedBInit 9 [(31458270,7),(28312443,7),(30409661,7),(23069398,6),(11534699,5),(15729135,7),(5243045,5),(19923571,6)],[(31458270,7),(28312443,7),(30409661,7),(23069398,6),(11534699,5),(15729135,7),(5243045,5),(19923571,6)]⟩
abbrev r766 := initial z766 9
abbrev j159 := r766.getD 0 ⟨0,0,[]⟩
abbrev j17 := childList z766 8 j159
theorem j216 : SafeList z766 8 (j17.drop 33) := group (ends957 12) (done)
theorem j215 : SafeList z766 8 (j17.drop 21) := group (ends957 12) (j216)
theorem j214 : SafeList z766 8 (j17.drop 10) := group (ends957 11) (j215)
theorem j217 : SafeList z766 8 (j17.drop 4) := group (ends957 6) (j214)
theorem j213 : SafeList z766 8 (j17.drop 1) := group (ends957 3) (j217)
theorem j212 : SafeList z766 8 (j17.drop 0) := group (ends957 1) (j213)
set_option maxRecDepth 100000 in
theorem j6 : Safe z766 9 j159 := childSafe j212 (by decide +kernel)
theorem j218 : SafeList z766 9 (r766.drop 0) := one j6 (done)
theorem F766 : Bank.SubRefute [992,32505856,1082401,2164802,4329604,17318416] 32506879 9 := by
  apply @rootsBound z766 9 r766
  · exact j218
  · exact (ball_cons j99 (ball_cons j100 (ball_cons j101 (ball_cons j102 (ball_cons j103 (ball_cons j104 (ball_cons j105 (ball_cons j106 ball_nil))))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
theorem j107 : Bank.SubRefute [992,31744,1015808,32505856,2164802,4329604,17318416] 32471040 7 := Bank.prove_node (M:=32471040) (target:=21575680) (ngoal:=10895360) (m60:=(2^35-1)) (guard:=0) (binit:=0) (K:=7) (lanes:=[]) ball_nil (by decide +kernel)
theorem j108 : Bank.SubRefute [992,31744,1015808,32505856,2164802,4329604,17318416] 878592 4 := Bank.prove_node (M:=878592) (target:=600064) (ngoal:=278528) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j109 : Bank.SubRefute [992,31744,1015808,32505856,2164802,4329604,17318416] 32441280 6 := Bank.prove_node (M:=32441280) (target:=21561536) (ngoal:=10879744) (m60:=(2^36-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j110 : Bank.SubRefute [992,31744,1015808,32505856,2164802,4329604,17318416] 28141568 5 := Bank.prove_node (M:=28141568) (target:=17377280) (ngoal:=10764288) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j111 : Bank.SubRefute [992,31744,1015808,32505856,2164802,4329604,17318416] 30307200 6 := Bank.prove_node (M:=30307200) (target:=21508224) (ngoal:=8798976) (m60:=(2^36-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j112 : Bank.SubRefute [992,31744,1015808,32505856,2164802,4329604,17318416] 29388800 4 := Bank.prove_node (M:=29388800) (target:=20983808) (ngoal:=8404992) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j113 : Bank.SubRefute [992,31744,1015808,32505856,2164802,4329604,17318416] 31488960 6 := Bank.prove_node (M:=31488960) (target:=20986048) (ngoal:=10502912) (m60:=(2^35-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j114 : Bank.SubRefute [992,31744,1015808,32505856,2164802,4329604,17318416] 28142400 6 := Bank.prove_node (M:=28142400) (target:=17377344) (ngoal:=10765056) (m60:=(2^36-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j115 : Bank.SubRefute [992,31744,1015808,32505856,2164802,4329604,17318416] 25977600 4 := Bank.prove_node (M:=25977600) (target:=17309696) (ngoal:=8667904) (m60:=(2^15-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
def z767 : Chart := ⟨[992,31744,1015808,32505856,2164802,4329604,17318416],32472000,(2^63-1),packedGuard 9,packedBInit 9 [(32471040,8),(878592,5),(32441280,7),(28141568,6),(30307200,7),(29388800,5),(31488960,7),(28142400,7),(25977600,5)],[(32471040,8),(878592,5),(32441280,7),(28141568,6),(30307200,7),(29388800,5),(31488960,7),(28142400,7),(25977600,5)]⟩
abbrev r767 := rootStock957 z767 9
abbrev j160 := r767.getD 0 ⟨0,0,[]⟩
abbrev j18 := childList z767 8 j160
theorem j224 : SafeList z767 8 (j18.drop 35) := group (ends957 12) (done)
theorem j223 : SafeList z767 8 (j18.drop 30) := group (ends957 5) (j224)
theorem j221 : SafeList z767 8 (j18.drop 18) := group (ends957 12) (j223)
theorem j220 : SafeList z767 8 (j18.drop 11) := group (ends957 7) (j221)
theorem j222 : SafeList z767 8 (j18.drop 2) := group (ends957 9) (j220)
theorem j219 : SafeList z767 8 (j18.drop 0) := group (ends957 2) (j222)
set_option maxRecDepth 100000 in
theorem j7 : Safe z767 9 j160 := childSafe j219 (by decide +kernel)
abbrev j161 := r767.getD 4 ⟨0,0,[]⟩
abbrev j19 := childList z767 8 j161
theorem j229 : SafeList z767 8 (j19.drop 39) := group (ends957 12) (done)
theorem j228 : SafeList z767 8 (j19.drop 27) := group (ends957 12) (j229)
theorem j227 : SafeList z767 8 (j19.drop 18) := group (ends957 9) (j228)
theorem j230 : SafeList z767 8 (j19.drop 6) := group (ends957 12) (j227)
theorem j226 : SafeList z767 8 (j19.drop 1) := group (ends957 5) (j230)
theorem j225 : SafeList z767 8 (j19.drop 0) := group (ends957 1) (j226)
set_option maxRecDepth 100000 in
theorem j8 : Safe z767 9 j161 := childSafe j225 (by decide +kernel)
theorem j235 : SafeList z767 9 (r767.drop 4) := one j8 (done)
theorem j234 : SafeList z767 9 (r767.drop 3) := group (ends957 1) (j235)
theorem j233 : SafeList z767 9 (r767.drop 2) := group (ends957 1) (j234)
theorem j232 : SafeList z767 9 (r767.drop 1) := group (ends957 1) (j233)
theorem j231 : SafeList z767 9 (r767.drop 0) := one j7 (j232)
theorem F767 : Bank.SubRefute [992,31744,1015808,32505856,2164802,4329604,17318416] 32472000 9 := by
  apply @rootsBound z767 9 r767
  · exact j231
  · exact (ball_cons j107 (ball_cons j108 (ball_cons j109 (ball_cons j110 (ball_cons j111 (ball_cons j112 (ball_cons j113 (ball_cons j114 (ball_cons j115 ball_nil)))))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z879 : Chart := ⟨[31,992,1082401,2164802],7340263,(2^18-1),packedGuard 0,packedBInit 7 [],[]⟩
abbrev r879 := initial z879 7
theorem j236 : SafeList z879 7 (r879.drop 0) := group (ends957 1) (done)
theorem F879 : Bank.SubRefute [31,992,1082401,2164802] 7340263 7 := by
  apply @rootsBound z879 7 r879
  · exact j236
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z887 : Chart := ⟨[992,31744,1082401,17318416],710304,(2^20-1),packedGuard 0,packedBInit 7 [],[]⟩
abbrev r887 := initial z887 7
theorem F887 : Bank.SubRefute [992,31744,1082401,17318416] 710304 7 := Bank.prove_node (M:=710304) (target:=562304) (ngoal:=148000) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=7) (lanes:=[]) ball_nil (by decide +kernel)
end Floor708
namespace Floor708
open FrontPlan
def z891 : Chart := ⟨[1015808,32505856,2164802,17318416],23812096,(2^18-1),packedGuard 0,packedBInit 7 [],[]⟩
abbrev r891 := initial z891 7
theorem F891 : Bank.SubRefute [1015808,32505856,2164802,17318416] 23812096 7 := Bank.prove_node (M:=23812096) (target:=21567488) (ngoal:=2244608) (m60:=(2^18-1)) (guard:=0) (binit:=0) (K:=7) (lanes:=[]) ball_nil (by decide +kernel)
end Floor708
namespace Floor708
open FrontPlan
def z893 : Chart := ⟨[31,1015808,1082401,17318416],688821,(2^20-1),packedGuard 0,packedBInit 7 [],[]⟩
abbrev r893 := initial z893 7
theorem F893 : Bank.SubRefute [31,1015808,1082401,17318416] 688821 7 := Bank.prove_node (M:=688821) (target:=557185) (ngoal:=131636) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=7) (lanes:=[]) ball_nil (by decide +kernel)
end Floor708
namespace Floor708
open FrontPlan
theorem j116 : Bank.SubRefute [992,31744,1015808,32505856,1082401,8659208,17318416] 710304 6 := Bank.prove_node (M:=710304) (target:=562304) (ngoal:=148000) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j117 : Bank.SubRefute [992,31744,1015808,32505856,1082401,8659208,17318416] 980896 7 := Bank.prove_node (M:=980896) (target:=570496) (ngoal:=410400) (m60:=(2^36-1)) (guard:=0) (binit:=0) (K:=7) (lanes:=[]) ball_nil (by decide +kernel)
theorem j118 : Bank.SubRefute [992,31744,1015808,32505856,1082401,8659208,17318416] 22730400 7 := Bank.prove_node (M:=22730400) (target:=22582400) (ngoal:=148000) (m60:=(2^32-1)) (guard:=0) (binit:=0) (K:=7) (lanes:=[]) ball_nil (by decide +kernel)
theorem j119 : Bank.SubRefute [992,31744,1015808,32505856,1082401,8659208,17318416] 31359904 6 := Bank.prove_node (M:=31359904) (target:=22577280) (ngoal:=8782624) (m60:=(2^36-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j120 : Bank.SubRefute [992,31744,1015808,32505856,1082401,8659208,17318416] 5406880 4 := Bank.prove_node (M:=5406880) (target:=5275776) (ngoal:=131104) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j121 : Bank.SubRefute [992,31744,1015808,32505856,1082401,8659208,17318416] 14057888 5 := Bank.prove_node (M:=14057888) (target:=5275776) (ngoal:=8782112) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j122 : Bank.SubRefute [992,31744,1015808,32505856,1082401,8659208,17318416] 709632 4 := Bank.prove_node (M:=709632) (target:=562176) (ngoal:=147456) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j123 : Bank.SubRefute [992,31744,1015808,32505856,1082401,8659208,17318416] 30306304 5 := Bank.prove_node (M:=30306304) (target:=21508096) (ngoal:=8798208) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j124 : Bank.SubRefute [992,31744,1015808,32505856,1082401,8659208,17318416] 31388672 6 := Bank.prove_node (M:=31388672) (target:=22590464) (ngoal:=8798208) (m60:=(2^32-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
def z895 : Chart := ⟨[992,31744,1015808,32505856,1082401,8659208,17318416],31389600,(2^63-1),packedGuard 9,packedBInit 9 [(710304,7),(980896,8),(22730400,8),(31359904,7),(5406880,5),(14057888,6),(709632,5),(30306304,6),(31388672,7)],[(710304,7),(980896,8),(22730400,8),(31359904,7),(5406880,5),(14057888,6),(709632,5),(30306304,6),(31388672,7)]⟩
abbrev r895 := rootStock957 z895 9
abbrev j162 := r895.getD 3 ⟨0,0,[]⟩
abbrev j20 := childList z895 8 j162
theorem j238 : SafeList z895 8 (j20.drop 20) := group (ends957 12) (done)
theorem j239 : SafeList z895 8 (j20.drop 9) := group (ends957 11) (j238)
theorem j237 : SafeList z895 8 (j20.drop 0) := group (ends957 9) (j239)
set_option maxRecDepth 100000 in
theorem j9 : Safe z895 9 j162 := childSafe j237 (by decide +kernel)
theorem j243 : SafeList z895 9 (r895.drop 4) := group (ends957 1) (done)
theorem j242 : SafeList z895 9 (r895.drop 3) := one j9 (j243)
theorem j241 : SafeList z895 9 (r895.drop 1) := group (ends957 2) (j242)
theorem j240 : SafeList z895 9 (r895.drop 0) := group (ends957 1) (j241)
theorem F895 : Bank.SubRefute [992,31744,1015808,32505856,1082401,8659208,17318416] 31389600 9 := by
  apply @rootsBound z895 9 r895
  · exact j240
  · exact (ball_cons j116 (ball_cons j117 (ball_cons j118 (ball_cons j119 (ball_cons j120 (ball_cons j121 (ball_cons j122 (ball_cons j123 (ball_cons j124 ball_nil)))))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z943 : Chart := ⟨[31,992,1082401,17318416],19923571,(2^20-1),packedGuard 0,packedBInit 7 [],[]⟩
abbrev r943 := initial z943 7
theorem F943 : Bank.SubRefute [31,992,1082401,17318416] 19923571 7 := Bank.prove_node (M:=19923571) (target:=17825859) (ngoal:=2097712) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=7) (lanes:=[]) ball_nil (by decide +kernel)
end Floor708
namespace Floor708
open FrontPlan
theorem j125 : Bank.SubRefute [992,32505856,1082401,4329604] 5406880 4 := Bank.prove_node (M:=5406880) (target:=5275776) (ngoal:=131104) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j126 : Bank.SubRefute [992,32505856,1082401,4329604] 7340256 4 := Bank.prove_node (M:=7340256) (target:=5243072) (ngoal:=2097184) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
def z951 : Chart := ⟨[992,32505856,1082401,4329604],7569632,(2^18-1),packedGuard 2,packedBInit 7 [(5406880,5),(7340256,5)],[(5406880,5),(7340256,5)]⟩
abbrev r951 := initial z951 7
theorem j244 : SafeList z951 7 (r951.drop 0) := group (ends957 1) (done)
theorem F951 : Bank.SubRefute [992,32505856,1082401,4329604] 7569632 7 := by
  apply @rootsBound z951 7 r951
  · exact j244
  · exact (ball_cons j125 (ball_cons j126 ball_nil))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z955 : Chart := ⟨[1015808,32505856,4329604,17318416],23812096,(2^18-1),packedGuard 0,packedBInit 7 [],[]⟩
abbrev r955 := initial z955 7
theorem F955 : Bank.SubRefute [1015808,32505856,4329604,17318416] 23812096 7 := Bank.prove_node (M:=23812096) (target:=21567488) (ngoal:=2244608) (m60:=(2^18-1)) (guard:=0) (binit:=0) (K:=7) (lanes:=[]) ball_nil (by decide +kernel)
end Floor708
namespace Floor708
open FrontPlan
def z957 : Chart := ⟨[31,32505856,1082401,4329604],7340263,(2^18-1),packedGuard 0,packedBInit 7 [],[]⟩
abbrev r957 := initial z957 7
theorem j245 : SafeList z957 7 (r957.drop 0) := group (ends957 1) (done)
theorem F957 : Bank.SubRefute [31,32505856,1082401,4329604] 7340263 7 := by
  apply @rootsBound z957 7 r957
  · exact j245
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z958 : Chart := ⟨[992,32505856,1082401,4329604],7340263,(2^18-1),packedGuard 0,packedBInit 7 [],[]⟩
abbrev r958 := initial z958 7
theorem F958 : Bank.SubRefute [992,32505856,1082401,4329604] 7340263 7 := Bank.prove_node (M:=7340263) (target:=5243075) (ngoal:=2097188) (m60:=(2^18-1)) (guard:=0) (binit:=0) (K:=7) (lanes:=[]) ball_nil (by decide +kernel)
end Floor708
namespace Floor708
open FrontPlan
theorem j127 : Bank.SubRefute [31,992,32505856,1082401,4329604,17318416] 19923571 6 := Bank.prove_node (M:=19923571) (target:=17825859) (ngoal:=2097712) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j128 : Bank.SubRefute [31,992,32505856,1082401,4329604,17318416] 19922963 4 := Bank.prove_node (M:=19922963) (target:=17825795) (ngoal:=2097168) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j129 : Bank.SubRefute [31,992,32505856,1082401,4329604,17318416] 23068694 4 := Bank.prove_node (M:=23068694) (target:=20971522) (ngoal:=2097172) (m60:=(2^9-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j130 : Bank.SubRefute [31,992,32505856,1082401,4329604,17318416] 7340263 5 := Bank.prove_node (M:=7340263) (target:=5243075) (ngoal:=2097188) (m60:=(2^18-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j131 : Bank.SubRefute [31,992,32505856,1082401,4329604,17318416] 3145827 4 := Bank.prove_node (M:=3145827) (target:=1048643) (ngoal:=2097184) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j132 : Bank.SubRefute [31,992,32505856,1082401,4329604,17318416] 24117984 5 := Bank.prove_node (M:=24117984) (target:=22020288) (ngoal:=2097696) (m60:=(2^15-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j133 : Bank.SubRefute [31,992,32505856,1082401,4329604,17318416] 23069398 6 := Bank.prove_node (M:=23069398) (target:=20971714) (ngoal:=2097684) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j134 : Bank.SubRefute [31,992,32505856,1082401,4329604,17318416] 7340039 4 := Bank.prove_node (M:=7340039) (target:=5242883) (ngoal:=2097156) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j135 : Bank.SubRefute [31,992,32505856,1082401,4329604,17318416] 24117271 5 := Bank.prove_node (M:=24117271) (target:=22020099) (ngoal:=2097172) (m60:=(2^15-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
def z959 : Chart := ⟨[31,992,32505856,1082401,4329604,17318416],24118007,(2^35-1),packedGuard 9,packedBInit 8 [(19923571,7),(19922963,5),(23068694,5),(7340263,6),(3145827,5),(24117984,6),(23069398,7),(7340039,5),(24117271,6)],[(19923571,7),(19922963,5),(23068694,5),(7340263,6),(3145827,5),(24117984,6),(23069398,7),(7340039,5),(24117271,6)]⟩
abbrev r959 := initial z959 8
theorem j246 : SafeList z959 8 (r959.drop 0) := group (ends957 4) (done)
theorem F959 : Bank.SubRefute [31,992,32505856,1082401,4329604,17318416] 24118007 8 := by
  apply @rootsBound z959 8 r959
  · exact j246
  · exact (ball_cons j127 (ball_cons j128 (ball_cons j129 (ball_cons j130 (ball_cons j131 (ball_cons j132 (ball_cons j133 (ball_cons j134 (ball_cons j135 ball_nil)))))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z975 : Chart := ⟨[31,992,2164802,4329604],7340263,(2^18-1),packedGuard 0,packedBInit 7 [],[]⟩
abbrev r975 := initial z975 7
theorem j247 : SafeList z975 7 (r975.drop 0) := group (ends957 1) (done)
theorem F975 : Bank.SubRefute [31,992,2164802,4329604] 7340263 7 := by
  apply @rootsBound z975 7 r975
  · exact j247
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
theorem j136 : Bank.SubRefute [992,32505856,2164802,4329604] 6488256 4 := Bank.prove_node (M:=6488256) (target:=4260032) (ngoal:=2228224) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j137 : Bank.SubRefute [992,32505856,2164802,4329604] 7340256 4 := Bank.prove_node (M:=7340256) (target:=5243072) (ngoal:=2097184) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
def z983 : Chart := ⟨[992,32505856,2164802,4329604],7569632,(2^18-1),packedGuard 2,packedBInit 7 [(6488256,5),(7340256,5)],[(6488256,5),(7340256,5)]⟩
abbrev r983 := initial z983 7
theorem j248 : SafeList z983 7 (r983.drop 0) := group (ends957 1) (done)
theorem F983 : Bank.SubRefute [992,32505856,2164802,4329604] 7569632 7 := by
  apply @rootsBound z983 7 r983
  · exact j248
  · exact (ball_cons j136 (ball_cons j137 ball_nil))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
theorem j138 : Bank.SubRefute [992,1015808,32505856,2164802,8659208,17318416] 28339200 5 := Bank.prove_node (M:=28339200) (target:=17837056) (ngoal:=10502144) (m60:=(2^15-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j139 : Bank.SubRefute [992,1015808,32505856,2164802,8659208,17318416] 27060000 6 := Bank.prove_node (M:=27060000) (target:=18392064) (ngoal:=8667936) (m60:=(2^36-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j140 : Bank.SubRefute [992,1015808,32505856,2164802,8659208,17318416] 913248 6 := Bank.prove_node (M:=913248) (target:=633920) (ngoal:=279328) (m60:=(2^35-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j141 : Bank.SubRefute [992,1015808,32505856,2164802,8659208,17318416] 845600 5 := Bank.prove_node (M:=845600) (target:=566272) (ngoal:=279328) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j142 : Bank.SubRefute [992,1015808,32505856,2164802,8659208,17318416] 29223936 6 := Bank.prove_node (M:=29223936) (target:=18459648) (ngoal:=10764288) (m60:=(2^32-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j143 : Bank.SubRefute [992,1015808,32505856,2164802,8659208,17318416] 20564992 5 := Bank.prove_node (M:=20564992) (target:=18451456) (ngoal:=2113536) (m60:=(2^14-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j144 : Bank.SubRefute [992,1015808,32505856,2164802,8659208,17318416] 11545952 5 := Bank.prove_node (M:=11545952) (target:=1059904) (ngoal:=10486048) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j145 : Bank.SubRefute [992,1015808,32505856,2164802,8659208,17318416] 19943008 5 := Bank.prove_node (M:=19943008) (target:=17828928) (ngoal:=2114080) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j146 : Bank.SubRefute [992,1015808,32505856,2164802,8659208,17318416] 3247200 4 := Bank.prove_node (M:=3247200) (target:=1150016) (ngoal:=2097184) (m60:=(2^12-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
def z987 : Chart := ⟨[992,1015808,32505856,2164802,8659208,17318416],29224800,(2^63-1),packedGuard 9,packedBInit 9 [(28339200,6),(27060000,7),(913248,7),(845600,6),(29223936,7),(20564992,6),(11545952,6),(19943008,6),(3247200,5)],[(28339200,6),(27060000,7),(913248,7),(845600,6),(29223936,7),(20564992,6),(11545952,6),(19943008,6),(3247200,5)]⟩
abbrev r987 := initial z987 9
abbrev j163 := r987.getD 0 ⟨0,0,[]⟩
abbrev j21 := childList z987 8 j163
theorem j251 : SafeList z987 8 (j21.drop 26) := group (ends957 12) (done)
theorem j250 : SafeList z987 8 (j21.drop 16) := group (ends957 10) (j251)
theorem j252 : SafeList z987 8 (j21.drop 4) := group (ends957 12) (j250)
theorem j249 : SafeList z987 8 (j21.drop 0) := group (ends957 4) (j252)
set_option maxRecDepth 100000 in
theorem j10 : Safe z987 9 j163 := childSafe j249 (by decide +kernel)
theorem j253 : SafeList z987 9 (r987.drop 0) := one j10 (done)
theorem F987 : Bank.SubRefute [992,1015808,32505856,2164802,8659208,17318416] 29224800 9 := by
  apply @rootsBound z987 9 r987
  · exact j253
  · exact (ball_cons j138 (ball_cons j139 (ball_cons j140 (ball_cons j141 (ball_cons j142 (ball_cons j143 (ball_cons j144 (ball_cons j145 (ball_cons j146 ball_nil)))))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
theorem j147 : Bank.SubRefute [31,31744,1015808,4329604,17318416] 710304 5 := Bank.prove_node (M:=710304) (target:=562304) (ngoal:=148000) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j148 : Bank.SubRefute [31,31744,1015808,4329604,17318416] 688821 5 := Bank.prove_node (M:=688821) (target:=557185) (ngoal:=131636) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j149 : Bank.SubRefute [31,31744,1015808,4329604,17318416] 169125 5 := Bank.prove_node (M:=169125) (target:=38017) (ngoal:=131108) (m60:=(2^15-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j150 : Bank.SubRefute [31,31744,1015808,4329604,17318416] 22197 5 := Bank.prove_node (M:=22197) (target:=5249) (ngoal:=16948) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
def z989 : Chart := ⟨[31,31744,1015808,4329604,17318416],710325,(2^36-1),packedGuard 4,packedBInit 8 [(710304,6),(688821,6),(169125,6),(22197,6)],[(710304,6),(688821,6),(169125,6),(22197,6)]⟩
abbrev r989 := initial z989 8
theorem j254 : SafeList z989 8 (r989.drop 0) := group (ends957 1) (done)
theorem F989 : Bank.SubRefute [31,31744,1015808,4329604,17318416] 710325 8 := by
  apply @rootsBound z989 8 r989
  · exact j254
  · exact (ball_cons j147 (ball_cons j148 (ball_cons j149 (ball_cons j150 ball_nil))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
theorem j151 : Bank.SubRefute [992,32505856,2164802,4329604] 7340256 4 := Bank.prove_node (M:=7340256) (target:=5243072) (ngoal:=2097184) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j152 : Bank.SubRefute [992,32505856,2164802,4329604] 6291654 4 := Bank.prove_node (M:=6291654) (target:=4194498) (ngoal:=2097156) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
def z990 : Chart := ⟨[992,32505856,2164802,4329604],7340263,(2^18-1),packedGuard 2,packedBInit 7 [(7340256,5),(6291654,5)],[(7340256,5),(6291654,5)]⟩
abbrev r990 := initial z990 7
theorem j255 : SafeList z990 7 (r990.drop 0) := group (ends957 1) (done)
theorem F990 : Bank.SubRefute [992,32505856,2164802,4329604] 7340263 7 := by
  apply @rootsBound z990 7 r990
  · exact j255
  · exact (ball_cons j151 (ball_cons j152 ball_nil))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
theorem j22 : Bank.SubRefute [31,992,1015808,2164802,4329604,17318416] 23069398 6 := Bank.prove_node (M:=23069398) (target:=20971714) (ngoal:=2097684) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j23 : Bank.SubRefute [31,992,1015808,2164802,4329604,17318416] 19464210 4 := Bank.prove_node (M:=19464210) (target:=17367042) (ngoal:=2097168) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j24 : Bank.SubRefute [31,992,1015808,2164802,4329604,17318416] 23789590 6 := Bank.prove_node (M:=23789590) (target:=21561346) (ngoal:=2228244) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j25 : Bank.SubRefute [31,992,1015808,2164802,4329604,17318416] 6488262 5 := Bank.prove_node (M:=6488262) (target:=4260034) (ngoal:=2228228) (m60:=(2^15-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j26 : Bank.SubRefute [31,992,1015808,2164802,4329604,17318416] 6488070 4 := Bank.prove_node (M:=6488070) (target:=4259842) (ngoal:=2228228) (m60:=(2^9-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j27 : Bank.SubRefute [31,992,1015808,2164802,4329604,17318416] 23790272 5 := Bank.prove_node (M:=23790272) (target:=21561536) (ngoal:=2228736) (m60:=(2^18-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j28 : Bank.SubRefute [31,992,1015808,2164802,4329604,17318416] 6291654 4 := Bank.prove_node (M:=6291654) (target:=4194498) (ngoal:=2097156) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j29 : Bank.SubRefute [31,992,1015808,2164802,4329604,17318416] 21627520 3 := Bank.prove_node (M:=21627520) (target:=21495936) (ngoal:=131584) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
theorem j30 : Bank.SubRefute [31,992,1015808,2164802,4329604,17318416] 23789568 4 := Bank.prove_node (M:=23789568) (target:=21561344) (ngoal:=2228224) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
def z1007 : Chart := ⟨[31,992,1015808,2164802,4329604,17318416],23790294,(2^35-1),packedGuard 9,packedBInit 8 [(23069398,7),(19464210,5),(23789590,7),(6488262,6),(6488070,5),(23790272,6),(6291654,5),(21627520,4),(23789568,5)],[(23069398,7),(19464210,5),(23789590,7),(6488262,6),(6488070,5),(23790272,6),(6291654,5),(21627520,4),(23789568,5)]⟩
abbrev r1007 := initial z1007 8
theorem j164 : SafeList z1007 8 (r1007.drop 0) := group (ends957 4) (done)
theorem F1007 : Bank.SubRefute [31,992,1015808,2164802,4329604,17318416] 23790294 8 := by
  apply @rootsBound z1007 8 r1007
  · exact j164
  · exact (ball_cons j22 (ball_cons j23 (ball_cons j24 (ball_cons j25 (ball_cons j26 (ball_cons j27 (ball_cons j28 (ball_cons j29 (ball_cons j30 ball_nil)))))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
theorem j31 : Bank.SubRefute [992,31744,32505856,2164802,4329604,8659208,17318416] 30307200 7 := Bank.prove_node (M:=30307200) (target:=21508224) (ngoal:=8798976) (m60:=(2^36-1)) (guard:=0) (binit:=0) (K:=7) (lanes:=[]) ball_nil (by decide +kernel)
theorem j32 : Bank.SubRefute [992,31744,32505856,2164802,4329604,8659208,17318416] 1014720 7 := Bank.prove_node (M:=1014720) (target:=604352) (ngoal:=410368) (m60:=(2^35-1)) (guard:=0) (binit:=0) (K:=7) (lanes:=[]) ball_nil (by decide +kernel)
theorem j33 : Bank.SubRefute [992,31744,32505856,2164802,4329604,8659208,17318416] 947072 6 := Bank.prove_node (M:=947072) (target:=536704) (ngoal:=410368) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j34 : Bank.SubRefute [992,31744,32505856,2164802,4329604,8659208,17318416] 811776 4 := Bank.prove_node (M:=811776) (target:=532480) (ngoal:=279296) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j35 : Bank.SubRefute [992,31744,32505856,2164802,4329604,8659208,17318416] 6488256 4 := Bank.prove_node (M:=6488256) (target:=4260032) (ngoal:=2228224) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j36 : Bank.SubRefute [992,31744,32505856,2164802,4329604,8659208,17318416] 28142400 6 := Bank.prove_node (M:=28142400) (target:=17377344) (ngoal:=10765056) (m60:=(2^36-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j37 : Bank.SubRefute [992,31744,32505856,2164802,4329604,8659208,17318416] 6494208 4 := Bank.prove_node (M:=6494208) (target:=4265984) (ngoal:=2228224) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j38 : Bank.SubRefute [992,31744,32505856,2164802,4329604,8659208,17318416] 6494400 5 := Bank.prove_node (M:=6494400) (target:=4266176) (ngoal:=2228224) (m60:=(2^12-1)) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
theorem j39 : Bank.SubRefute [992,31744,32505856,2164802,4329604,8659208,17318416] 21627520 4 := Bank.prove_node (M:=21627520) (target:=21495936) (ngoal:=131584) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
def z1015 : Chart := ⟨[992,31744,32505856,2164802,4329604,8659208,17318416],32472000,(2^63-1),packedGuard 9,packedBInit 9 [(30307200,8),(1014720,8),(947072,7),(811776,5),(6488256,5),(28142400,7),(6494208,5),(6494400,6),(21627520,5)],[(30307200,8),(1014720,8),(947072,7),(811776,5),(6488256,5),(28142400,7),(6494208,5),(6494400,6),(21627520,5)]⟩
abbrev r1015 := rootStock957 z1015 9
abbrev j153 := r1015.getD 2 ⟨0,0,[]⟩
abbrev j11 := childList z1015 8 j153
theorem j166 : SafeList z1015 8 (j11.drop 16) := group (ends957 12) (done)
theorem j167 : SafeList z1015 8 (j11.drop 4) := group (ends957 12) (j166)
theorem j165 : SafeList z1015 8 (j11.drop 0) := group (ends957 4) (j167)
set_option maxRecDepth 100000 in
theorem j0 : Safe z1015 9 j153 := childSafe j165 (by decide +kernel)
theorem j170 : SafeList z1015 9 (r1015.drop 3) := group (ends957 2) (done)
theorem j169 : SafeList z1015 9 (r1015.drop 2) := one j0 (j170)
theorem j168 : SafeList z1015 9 (r1015.drop 0) := group (ends957 2) (j169)
theorem F1015 : Bank.SubRefute [992,31744,32505856,2164802,4329604,8659208,17318416] 32472000 9 := by
  apply @rootsBound z1015 9 r1015
  · exact j168
  · exact (ball_cons j31 (ball_cons j32 (ball_cons j33 (ball_cons j34 (ball_cons j35 (ball_cons j36 (ball_cons j37 (ball_cons j38 (ball_cons j39 ball_nil)))))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
theorem j40 : Bank.SubRefute [1015808,32505856,2164802,4329604,8659208,17318416] 29388800 4 := Bank.prove_node (M:=29388800) (target:=20983808) (ngoal:=8404992) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j41 : Bank.SubRefute [1015808,32505856,2164802,4329604,8659208,17318416] 28141568 6 := Bank.prove_node (M:=28141568) (target:=17377280) (ngoal:=10764288) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j42 : Bank.SubRefute [1015808,32505856,2164802,4329604,8659208,17318416] 30306304 6 := Bank.prove_node (M:=30306304) (target:=21508096) (ngoal:=8798208) (m60:=(2^20-1)) (guard:=0) (binit:=0) (K:=6) (lanes:=[]) ball_nil (by decide +kernel)
theorem j43 : Bank.SubRefute [1015808,32505856,2164802,4329604,8659208,17318416] 19482624 4 := Bank.prove_node (M:=19482624) (target:=17369088) (ngoal:=2113536) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j44 : Bank.SubRefute [1015808,32505856,2164802,4329604,8659208,17318416] 25976832 4 := Bank.prove_node (M:=25976832) (target:=17309696) (ngoal:=8667136) (m60:=(2^9-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j45 : Bank.SubRefute [1015808,32505856,2164802,4329604,8659208,17318416] 23091200 4 := Bank.prove_node (M:=23091200) (target:=20977664) (ngoal:=2113536) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j46 : Bank.SubRefute [1015808,32505856,2164802,4329604,8659208,17318416] 878592 4 := Bank.prove_node (M:=878592) (target:=600064) (ngoal:=278528) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j47 : Bank.SubRefute [1015808,32505856,2164802,4329604,8659208,17318416] 21647360 4 := Bank.prove_node (M:=21647360) (target:=21499904) (ngoal:=147456) (m60:=(2^8-1)) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
theorem j48 : Bank.SubRefute [1015808,32505856,2164802,4329604,8659208,17318416] 27289600 3 := Bank.prove_node (M:=27289600) (target:=16787456) (ngoal:=10502144) (m60:=(2^9-1)) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
def z1019 : Chart := ⟨[1015808,32505856,2164802,4329604,8659208,17318416],32471040,(2^35-1),packedGuard 9,packedBInit 8 [(29388800,5),(28141568,7),(30306304,7),(19482624,5),(25976832,5),(23091200,5),(878592,5),(21647360,5),(27289600,4)],[(29388800,5),(28141568,7),(30306304,7),(19482624,5),(25976832,5),(23091200,5),(878592,5),(21647360,5),(27289600,4)]⟩
abbrev r1019 := initial z1019 8
theorem j171 : SafeList z1019 8 (r1019.drop 0) := group (ends957 5) (done)
theorem F1019 : Bank.SubRefute [1015808,32505856,2164802,4329604,8659208,17318416] 32471040 8 := by
  apply @rootsBound z1019 8 r1019
  · exact j171
  · exact (ball_cons j40 (ball_cons j41 (ball_cons j42 (ball_cons j43 (ball_cons j44 (ball_cons j45 (ball_cons j46 (ball_cons j47 (ball_cons j48 ball_nil)))))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def ww957 (tt lo hi a b : Nat) : W := ⟨tt,lo,hi,lo &&& (lo ^^^ hi),lo ^^^ hi,a,b,a ||| b⟩
theorem node957 {c : FrontPlan.Chart} {n : Nat} {s : St} (h : FrontPlan.SafeList c (n+2) ((FrontPlan.childList c (n+2) s).drop 0)) (ng : isGoalW (FrontPlan.tgt c) s.ws = false := by decide +kernel) : FrontPlan.Safe c (n+3) s := FrontPlan.childSafe h ng
theorem bucket957 {u v : List Nat} {m k : Nat} (h : Bank.SubRefute v m k) (e : Bank.avM u m = Bank.avM v m := by decide +kernel) : Bank.SubRefute u m k := by
  unfold Bank.SubRefute
  rw [e]; exact h
theorem checked957 {u : List Nat} {m k : Nat} (f : Nat) (ok : Bank.runNode u m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) f 0 0 k [] = true := by decide +kernel) : Bank.SubRefute u m k := Bank.prove_node ball_nil ok
end Floor708
namespace Floor708
open FrontPlan
theorem min0 : Bank.SubRefute [31,992,31744,1015808,1082401,4329604,17318416] 710325 6 := checked957 (2^36-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min1 : Bank.SubRefute [992,1015808,32505856,1082401,2164802,4329604] 7569632 5 := checked957 (2^18-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min10 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,4329604,17318416] 24895200 7 := checked957 (2^55-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min11 : Bank.SubRefute [31744,1015808,32505856,2164802,8659208,17318416] 28141568 5 := checked957 (2^20-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min12 : Bank.SubRefute [992,31744,1015808,32505856,2164802,8659208,17318416] 28142400 6 := checked957 (2^36-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min13 : Bank.SubRefute [31,31744,32505856,1082401,2164802,8659208,17318416] 28339227 6 := checked957 (2^35-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min14 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 29224800 7 := checked957 (2^63-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min15 : Bank.SubRefute [31744,1015808,32505856,4329604,8659208,17318416] 30306304 5 := checked957 (2^20-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min16 : Bank.SubRefute [31,992,31744,1015808,32505856,4329604,8659208,17318416] 30307228 7 := checked957 (2^54-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min17 : Bank.SubRefute [31,1015808,32505856,2164802,4329604,8659208,17318416] 32440350 6 := checked957 (2^35-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min18 : Bank.SubRefute [31,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 33521695 7 := checked957 (2^56-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min19 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 33554400 8 := checked957 (2^96-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min2 : Bank.SubRefute [31,992,31744,32505856,1082401,2164802,4329604,8659208] 15744495 7 := checked957 (2^60-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min20 : Bank.SubRefute [31,992,2164802,4329604] 231 4 := checked957 (2^8-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min21 : Bank.SubRefute [31,992,31744,4329604,8659208] 13741 5 := checked957 (2^20-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min22 : Bank.SubRefute [31,992,31744,2164802,4329604,17318416] 24311 6 := checked957 (2^35-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min23 : Bank.SubRefute [992,31744,1015808,4329604,8659208] 439712 5 := checked957 (2^20-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min24 : Bank.SubRefute [992,1015808,2164802,4329604,8659208] 492000 5 := checked957 (2^16-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min25 : Bank.SubRefute [31,992,31744,1015808,4329604,17318416] 710325 6 := checked957 (2^36-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min26 : Bank.SubRefute [31,992,31744,1015808,2164802,4329604,17318416] 777975 7 := checked957 (2^60-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min27 : Bank.SubRefute [31,992,1015808,4329604,8659208,17318416] 951229 6 := checked957 (2^32-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min28 : Bank.SubRefute [992,31744,1015808,2164802,4329604,8659208,17318416] 1048544 7 := checked957 (2^54-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min29 : Bank.SubRefute [992,31744,32505856,2164802] 3148896 4 := checked957 (2^8-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min3 : Bank.SubRefute [992,31744,32505856,1082401,2164802,17318416] 19943008 5 := checked957 (2^20-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min30 : Bank.SubRefute [992,1015808,32505856,2164802] 3244128 4 := checked957 (2^8-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min31 : Bank.SubRefute [992,31744,1015808,32505856,2164802,4329604] 7576800 6 := checked957 (2^27-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min32 : Bank.SubRefute [31,992,32505856,4329604,8659208] 13631917 5 := checked957 (2^20-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min33 : Bank.SubRefute [31,992,31744,32505856,2164802,4329604,8659208] 15744495 7 := checked957 (2^60-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min34 : Bank.SubRefute [992,1015808,32505856,2164802,4329604,8659208] 16220640 6 := checked957 (2^36-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min35 : Bank.SubRefute [992,31744,1015808,32505856,2164802,4329604,8659208] 16236000 7 := checked957 (2^60-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min36 : Bank.SubRefute [31,992,32505856,4329604,17318416] 22020789 5 := checked957 (2^20-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min37 : Bank.SubRefute [992,31744,1015808,32505856,4329604,17318416] 22730400 6 := checked957 (2^32-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min38 : Bank.SubRefute [31,31744,32505856,2164802,4329604,17318416] 24140823 6 := checked957 (2^32-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min39 : Bank.SubRefute [31,31744,1015808,32505856,2164802,8659208,17318416] 29223963 7 := checked957 (2^60-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min4 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,17318416] 20565600 6 := checked957 (2^32-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min40 : Bank.SubRefute [31,992,1015808,32505856,4329604,8659208,17318416] 31359933 7 := checked957 (2^63-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min41 : Bank.SubRefute [31,992,1015808,32505856,2164802,4329604,8659208,17318416] 33522687 8 := checked957 (2^100-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min42 : Bank.SubRefute [31744,1015808,32505856,2164802,4329604,8659208,17318416] 33553408 7 := checked957 (2^50-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min43 : Bank.SubRefute [992,1015808,32505856,2164802,4329604,17318416] 23790294 7 := checked957 (2^35-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min44 : Bank.SubRefute [31744,1015808,32505856,2164802,4329604,17318416] 23812118 7 := checked957 (2^35-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min45 : Bank.SubRefute [992,32505856,2164802,4329604] 6291654 4 := checked957 (2^8-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min46 : Bank.SubRefute [992,31744,1082401,4329604] 5285 4 := checked957 (2^8-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min47 : Bank.SubRefute [992,32505856,1082401,2164802,4329604] 7340263 5 := checked957 (2^18-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min48 : Bank.SubRefute [992,32505856,1082401,2164802,4329604,8659208] 15729135 6 := checked957 (2^36-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min49 : Bank.SubRefute [31744,32505856,2164802,4329604,17318416] 23091222 5 := checked957 (2^20-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min5 : Bank.SubRefute [992,31744,1015808,32505856,1082401,4329604,17318416] 22730400 6 := checked957 (2^32-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min50 : Bank.SubRefute [31744,32505856,1082401,2164802,4329604,8659208,17318416] 32537631 7 := checked957 (2^54-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min51 : Bank.SubRefute [992,32505856,1082401,4329604] 5243045 4 := checked957 (2^8-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min52 : Bank.SubRefute [992,31744,32505856,1082401,2164802,8659208,17318416] 28340091 7 := checked957 (2^64-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min53 : Bank.SubRefute [32505856,1082401,2164802,4329604] 7340039 4 := checked957 (2^8-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min54 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 29224827 8 := checked957 (2^99-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min55 : Bank.SubRefute [992,1015808,1082401,4329604,17318416] 688821 5 := checked957 (2^20-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min56 : Bank.SubRefute [992,1082401,2164802,4329604] 231 4 := checked957 (2^8-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min57 : Bank.SubRefute [992,32505856,1082401,2164802,8659208,17318416] 28312443 6 := checked957 (2^35-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min58 : Bank.SubRefute [31744,32505856,1082401,2164802,4329604] 7347207 5 := checked957 (2^14-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min59 : Bank.SubRefute [32505856,1082401,2164802,17318416] 19922963 4 := checked957 (2^8-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min6 : Bank.SubRefute [992,1015808,32505856,2164802,4329604,17318416] 23790272 5 := checked957 (2^18-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min60 : Bank.SubRefute [31744,1015808,32505856,2164802,8659208,17318416] 28141594 6 := checked957 (2^36-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min61 : Bank.SubRefute [992,31744,1015808,1082401,2164802,4329604,17318416] 777975 7 := checked957 (2^60-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min62 : Bank.SubRefute [992,1082401,8659208,17318416] 957 5 := checked957 (2^12-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min63 : Bank.SubRefute [992,31744,1082401,2164802,8659208] 15855 6 := checked957 (2^32-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min64 : Bank.SubRefute [992,1015808,1082401,17318416] 688800 4 := checked957 (2^9-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min65 : Bank.SubRefute [992,31744,1015808,1082401,17318416] 710304 6 := checked957 (2^20-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min66 : Bank.SubRefute [992,31744,1015808,1082401,2164802,17318416] 777975 7 := checked957 (2^60-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min67 : Bank.SubRefute [992,31744,1015808,8659208,17318416] 947100 6 := checked957 (2^32-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min68 : Bank.SubRefute [992,1015808,1082401,8659208,17318416] 951229 6 := checked957 (2^32-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min69 : Bank.SubRefute [31744,32505856,1082401,2164802] 7347207 5 := checked957 (2^14-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min7 : Bank.SubRefute [31,992,32505856,1082401,2164802,4329604,17318416] 24118007 6 := checked957 (2^35-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min70 : Bank.SubRefute [992,32505856,1082401,8659208] 13631917 5 := checked957 (2^20-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min71 : Bank.SubRefute [992,32505856,2164802,8659208] 14680526 5 := checked957 (2^20-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min72 : Bank.SubRefute [992,31744,1015808,32505856,17318416] 21648020 5 := checked957 (2^25-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min73 : Bank.SubRefute [992,32505856,1082401,17318416] 22020789 5 := checked957 (2^20-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min74 : Bank.SubRefute [992,31744,32505856,1082401,17318416] 22042293 6 := checked957 (2^35-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min75 : Bank.SubRefute [31744,1015808,32505856,1082401,17318416] 22729749 5 := checked957 (2^32-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min76 : Bank.SubRefute [992,32505856,2164802,17318416] 23069398 5 := checked957 (2^20-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min77 : Bank.SubRefute [992,1015808,32505856,2164802,17318416] 23790294 6 := checked957 (2^35-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min78 : Bank.SubRefute [31744,1015808,32505856,2164802,17318416] 23812118 6 := checked957 (2^35-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min79 : Bank.SubRefute [31744,32505856,1082401,2164802,17318416] 24140823 6 := checked957 (2^32-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min8 : Bank.SubRefute [31,31744,32505856,1082401,2164802,4329604,17318416] 24140823 6 := checked957 (2^32-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min80 : Bank.SubRefute [1015808,32505856,1082401,2164802,17318416] 24870935 6 := checked957 (2^32-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min81 : Bank.SubRefute [31744,1015808,32505856,1082401,2164802,17318416] 24894487 7 := checked957 (2^55-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min82 : Bank.SubRefute [992,1015808,32505856,8659208,17318416] 30278556 6 := checked957 (2^32-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min83 : Bank.SubRefute [31744,1015808,32505856,8659208,17318416] 30306332 6 := checked957 (2^35-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min84 : Bank.SubRefute [992,31744,1015808,32505856,8659208,17318416] 30307228 7 := checked957 (2^54-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min85 : Bank.SubRefute [992,32505856,1082401,8659208,17318416] 30409661 6 := checked957 (2^35-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min86 : Bank.SubRefute [992,31744,1015808,32505856,1082401,8659208,17318416] 31389629 8 := checked957 (2^100-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min87 : Bank.SubRefute [1015808,32505856,2164802,8659208,17318416] 32440350 6 := checked957 (2^35-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min88 : Bank.SubRefute [992,1015808,32505856,2164802,8659208,17318416] 32441310 7 := checked957 (2^63-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min89 : Bank.SubRefute [31744,1015808,1082401,2164802,4329604] 236768 5 := checked957 (2^14-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min9 : Bank.SubRefute [992,31744,32505856,1082401,2164802,4329604,17318416] 24141536 6 := checked957 (2^32-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min90 : Bank.SubRefute [31,1015808,1082401,4329604,17318416] 688821 6 := checked957 (2^20-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min91 : Bank.SubRefute [31,31744,1015808,1082401,4329604,17318416] 710325 7 := checked957 (2^36-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min92 : Bank.SubRefute [31,31744,1015808,1082401,8659208,17318416] 845625 6 := checked957 (2^35-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min93 : Bank.SubRefute [31,32505856,1082401,2164802] 3145827 4 := checked957 (2^8-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min94 : Bank.SubRefute [1015808,32505856,1082401,4329604] 5406880 4 := checked957 (2^8-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min95 : Bank.SubRefute [32505856,1082401,2164802,4329604] 7340256 4 := checked957 (2^8-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min96 : Bank.SubRefute [31,32505856,1082401,2164802,4329604] 7340263 5 := checked957 (2^18-1)
end Floor708
namespace Floor708
open FrontPlan
theorem min97 : Bank.SubRefute [31744,1015808,32505856,1082401,2164802,4329604,17318416] 24895200 7 := checked957 (2^55-1)
end Floor708
namespace Floor708
open FrontPlan
def w1023_0 := ww957 31 4194303 ((234995768*576460752303423488+15770299037123456)*576460752303423488+252324784593975303) (36028799200010370*576460752303423488+18014468319739968) 0
def w1023_1 := ww957 992 17592181850112 ((1879966144*576460752303423488+126162392296987651)*576460752303423488+289216019841531960) (571748194451584*576460752303423488+281474976710656) 0
def w1023_2 := ww957 31744 (536870911*576460752303423488+576443160117379072) ((2148532736*576460752303423488+144185591196557316)*576460752303423488+1126449931223104) (571746046443520*576460752303423488+4466765987904) 0
def w1023_3 := ww957 1015808 (4611686017890516992*576460752303423488+0) ((12891196417*576460752303423488+288652794875920408)*576460752303423488+6758699587338624) (524288*576460752303423488+18300271532969984) 0
def w1023_4 := ww957 32505856 ((68719476728*576460752303423488+0)*576460752303423488+0) ((51564785670*576460752303423488+1689674896834656)*576460752303423488+27034798349354496) 1 0
def w1023_5 := ww957 1082401 ((16376*576460752303423488+1098974756864)*576460752303423488+36011204832921599) ((268566592*576460752303423488+18023198899569664)*576460752303423488+288371182393114632) (8935679467648*576460752303423488+68719476736) 0
def w1023_6 := ww957 2164802 (2250700302057599*576460752303423488+540431963874392064) ((17188261890*576460752303423488+563224965611552)*576460752303423488+9011599449784832) (139586437120*576460752303423488+1073741825) 0
def w1023_7 := ww957 4329604 ((33538048*576460752303423488+262016)*576460752303423488+17583596109824) ((4330636296*576460752303423488+290624082255560840)*576460752303423488+38299297661585537) (34087040*576460752303423488+17039360) 0
def w1023_8 := ww957 8659208 (536608768*576460752303423488+0) ((43574929557*576460752303423488+41960259938060625)*576460752303423488+94903406705546514) 1171221845949808705 0
def w1023_9 := ww957 17318416 ((68685922311*576460752303423488+574208952489738240)*576460752303423488+0) ((3357082400*576460752303423488+225289986244620806)*576460752303423488+145875266093391972) 4160 0
def w1023_10 := ww957 31775 (536870911*576460752303423488+576443160121573375) ((2383528504*576460752303423488+159955890233680772)*576460752303423488+253451234525198407) 68719476800 0
def w1023_11 := ww957 32736 (536870911*576460752303423488+576460752299229184) ((4028498880*576460752303423488+270347983493544967)*576460752303423488+290342469772755064) (571746046443520*576460752303423488+0) 0
def w1023_12 := ww957 1083361 ((16376*576460752303423488+1098974756864)*576460752303423488+36028797014771711) ((1879966144*576460752303423488+126162392296987651)*576460752303423488+289216019841531960) (8798240505984*576460752303423488+0) 0
def w1023_13 := ww957 5214340 ((33538055*576460752303423488+576460751766814592)*576460752303423488+17583596109824) ((12924767241*576460752303423488+290905694738366616)*576460752303423488+42805097386477953) (524288*576460752303423488+262144) 0
def w1023_14 := ww957 1015839 (4611686017890516992*576460752303423488+4194303) ((13126192185*576460752303423488+304423093913043864)*576460752303423488+259083484181313927) 18014398509744128 0
def w1023_15 := ww957 1 2047 0 (36037732731986050*576460752303423488+18014468319739968) 0
def w1023_16 := ww957 1082431 ((16376*576460752303423488+1098974756864)*576460752303423488+36011204837113855) ((503562360*576460752303423488+33793497936693120)*576460752303423488+540695966987089935) (2147491968*576460752303423488+68719476736) 0
def w1023_17 := ww957 2194498 (2250700838928383*576460752303423488+576443168707311616) ((19336794626*576460752303423488+144748816162168868)*576460752303423488+10138049381007936) 0 0
def w1023_18 := ww957 3115074 (4611686017890517119*576460752303423488+540431963874392064) ((30079458307*576460752303423488+289216019841531960)*576460752303423488+15770299037123456) 0 0
def w1023_19 := ww957 2164831 (2250700302057599*576460752303423488+540431963874394111) ((17423257658*576460752303423488+16333524002735008)*576460752303423488+261336384043760135) (2147483648*576460752303423488+1073741824) 0
def w1023_20 := ww957 4329631 ((33538048*576460752303423488+262016)*576460752303423488+17583600304127) ((4532061240*576460752303423488+304141481430238088)*576460752303423488+254577684456421511) (33562752*576460752303423488+17039360) 0
def w1023_21 := ww957 8 0 ((67141648*576460752303423488+4505799724892416)*576460752303423488+72092795598278658) (36028799200010370*576460752303423488+18300341342961729) 0
def w1023_22 := ww957 8659231 (536608768*576460752303423488+4194303) ((43742783677*576460752303423488+53224759250291665)*576460752303423488+275135395701243159) 1170935972926586944 0
def w1023_23 := ww957 17318896 ((68685922311*576460752303423488+574208952489738240)*576460752303423488+17592181850112) ((4162782176*576460752303423488+279359582943329799)*576460752303423488+434528060969312380) 0 0
def w1023_24 := ww957 17318431 ((68685922311*576460752303423488+574208952489738240)*576460752303423488+4194303) ((3457794872*576460752303423488+232048685831959430)*576460752303423488+254014459490809959) 64 0
def w1023_25 := ww957 5214367 ((33538055*576460752303423488+576460751766814592)*576460752303423488+17583600304127) ((13126192185*576460752303423488+304423093913043864)*576460752303423488+259083484181313927) 262144 0
def w1023_26 := ww957 2165730 (2250700302057599*576460752303423488+540449547470501888) ((19068228034*576460752303423488+126725617262599203)*576460752303423488+298227619291316792) (2147483648*576460752303423488+0) 0
def w1023_27 := ww957 4357252 ((33538048*576460752303423488+536870911)*576460752303423488+576460743713488896) ((6479169032*576460752303423488+434809673452118156)*576460752303423488+39425747592808641) 0 0
def w1023_28 := ww957 128 17583596109824 0 (571748228014208*576460752303423488+281474993750016) 0
def w1023_29 := ww957 4330468 ((33538048*576460752303423488+262016)*576460752303423488+17592181850112) ((6210602440*576460752303423488+416786474552548491)*576460752303423488+327515317503117497) (524416*576460752303423488+0) 0
def w1023_30 := ww957 8659944 (536608768*576460752303423488+17592181850112) ((44917762517*576460752303423488+132076254435908947)*576460752303423488+383837814064272698) 281474976710656 0
def w1023_31 := ww957 1113121 ((16376*576460752303423488+1099511627775)*576460752303423488+576443160117381119) ((2417099328*576460752303423488+162208790096126980)*576460752303423488+289497632324337736) (8796093022208*576460752303423488+68719476736) 0
def w1023_32 := ww957 8682760 (536870911*576460752303423488+576443160117379072) ((45723462293*576460752303423488+186145851134617941)*576460752303423488+96029856636769618) 4466765987904 0
def w1023_33 := ww957 17333776 ((68685922311*576460752303423488+574208953026609151)*576460752303423488+576443160117379072) ((3357082400*576460752303423488+225289986244620806)*576460752303423488+145875266093391972) 64 0
def w1023_34 := ww957 2065441 ((16383*576460752303423488+576460751766552576)*576460752303423488+36011204832921599) ((13159763009*576460752303423488+306675993775490072)*576460752303423488+295129881980453256) 0 0
def w1023_35 := ww957 33047056 ((68719476735*576460752303423488+574208952489738240)*576460752303423488+0) ((54921868070*576460752303423488+226979661141455462)*576460752303423488+172910064442746468) 0 0
def w1023_36 := ww957 13611404 ((33538055*576460752303423488+576460752303423360)*576460752303423488+17583596109824) ((47905565853*576460752303423488+332584342193621465)*576460752303423488+133202704367132051) 262144 0
def w1023_37 := ww957 9741609 ((16376*576460752303423488+1099511365632)*576460752303423488+36011204832921599) ((43843496149*576460752303423488+59983458837630289)*576460752303423488+383274589098661146) 68719476736 0
def w1023_38 := ww957 9412872 (4611686018427125760*576460752303423488+0) ((47871995029*576460752303423488+330331442331175257)*576460752303423488+97156306567992722) 18300271532965888 0
def w1023_39 := ww957 17809936 ((68685922311*576460752303423488+576460751766552576)*576460752303423488+0) ((16248278817*576460752303423488+513942781120541214)*576460752303423488+152633965680730596) 4096 0
def w1023_40 := ww957 2097152 0 ((17188261890*576460752303423488+563224965611552)*576460752303423488+9011599449784832) (139586437120*576460752303423488+1073741825) 0
def w1023_41 := ww957 10824010 (2250700838666367*576460752303423488+540431963874392064) ((60763191447*576460752303423488+42523484903672177)*576460752303423488+103915006155331346) 1073741825 0
def w1023_42 := ww957 12988812 ((33538048*576460752303423488+536870784)*576460752303423488+17583596109824) ((47905565853*576460752303423488+332584342193621465)*576460752303423488+133202704367132051) 17039360 0
def w1023_43 := ww957 1048575 (4611686018427387903*576460752303423488+576460752303423487) ((17154691065*576460752303423488+574771077406588831)*576460752303423488+549425953954068991) 0 1
theorem bank1023_0 : Bank.SubRefute [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 710325 6 := bucket957 min0
theorem bank1023_1 : Bank.SubRefute [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 7569632 5 := bucket957 min1
theorem bank1023_2 : Bank.SubRefute [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 15744495 7 := bucket957 min2
theorem bank1023_3 : Bank.SubRefute [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 19943008 5 := bucket957 min3
theorem bank1023_4 : Bank.SubRefute [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 20565600 6 := bucket957 min4
theorem bank1023_5 : Bank.SubRefute [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 22730400 6 := bucket957 min5
theorem bank1023_6 : Bank.SubRefute [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 23790272 5 := bucket957 min6
theorem bank1023_7 : Bank.SubRefute [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 24118007 6 := bucket957 min7
theorem bank1023_8 : Bank.SubRefute [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 24140823 6 := bucket957 min8
theorem bank1023_9 : Bank.SubRefute [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 24141536 6 := bucket957 min9
theorem bank1023_10 : Bank.SubRefute [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 24895200 7 := bucket957 min10
theorem bank1023_11 : Bank.SubRefute [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 28141568 5 := bucket957 min11
theorem bank1023_12 : Bank.SubRefute [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 28142400 6 := bucket957 min12
theorem bank1023_13 : Bank.SubRefute [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 28339227 6 := bucket957 min13
theorem bank1023_14 : Bank.SubRefute [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 29224800 7 := bucket957 min14
theorem bank1023_15 : Bank.SubRefute [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 30306304 5 := bucket957 min15
theorem bank1023_16 : Bank.SubRefute [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 30307228 7 := bucket957 min16
theorem bank1023_17 : Bank.SubRefute [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 32440350 6 := bucket957 min17
theorem bank1023_18 : Bank.SubRefute [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 33521695 7 := bucket957 min18
theorem bank1023_19 : Bank.SubRefute [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 33554400 8 := bucket957 min19
def z1023 : Chart := ⟨[31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416],33554431,(2^154-1),packedGuard 20,packedBInit 11 [(710325,7),(7569632,6),(15744495,8),(19943008,6),(20565600,7),(22730400,7),(23790272,6),(24118007,7),(24140823,7),(24141536,7),(24895200,8),(28141568,6),(28142400,7),(28339227,7),(29224800,8),(30306304,6),(30307228,8),(32440350,7),(33521695,8),(33554400,9)],[(710325,7),(7569632,6),(15744495,8),(19943008,6),(20565600,7),(22730400,7),(23790272,6),(24118007,7),(24140823,7),(24141536,7),(24895200,8),(28141568,6),(28142400,7),(28339227,7),(29224800,8),(30306304,6),(30307228,8),(32440350,7),(33521695,8),(33554400,9)]⟩
def n1023_0 : St := ⟨0,(1207822528635744451*576460752303423488+27450512014448737),[w1023_0,w1023_1,w1023_2,w1023_3,w1023_4,w1023_5,w1023_6,w1023_7,w1023_8,w1023_9]⟩
def n1023_1 : St := ⟨31775,(1171793729435734081*576460752303423488+9436043694708769),[w1023_10,w1023_0,w1023_1,w1023_3,w1023_4,w1023_5,w1023_6,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_1 : Safe z1023 10 n1023_1 := node957 (group (ends957 2) (group (ends957 2) (group (ends957 1) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 3) (group (ends957 3) done))))))))))
def n1023_2 : St := ⟨31775,(1207250782589300931*576460752303423488+27446045248460833),[w1023_10,w1023_2,w1023_1,w1023_3,w1023_4,w1023_5,w1023_6,w1023_7,w1023_8,w1023_9]⟩
def n1023_3 : St := ⟨32736,(1207250782589300931*576460752303423488+27446045248460833),[w1023_11,w1023_10,w1023_3,w1023_4,w1023_5,w1023_6,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_3 : Safe z1023 9 n1023_3 := node957 (group (ends957 1) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 3) (group [Plan.endp,(.cut 10496330),Plan.endp] done))))))
def n1023_4 : St := ⟨1083361,(1207250782589300931*576460752303423488+27446045248460833),[w1023_12,w1023_10,w1023_2,w1023_3,w1023_4,w1023_6,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_4 : Safe z1023 9 n1023_4 := node957 (group (ends957 2) (group (ends957 2) (group [(.cut 7569632),Plan.endp,(.cut 19923571),Plan.endp] (group (ends957 2) (group (ends957 2) done)))))
def n1023_5 : St := ⟨5214340,(1207250782589300931*576460752303423488+27446045248460833),[w1023_13,w1023_10,w1023_2,w1023_1,w1023_4,w1023_5,w1023_6,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_5 : Safe z1023 9 n1023_5 := node957 (group (ends957 1) (group (ends957 3) (group [Plan.endp,(.cut 23789590),Plan.endp] (group (ends957 3) done))))
set_option maxRecDepth 100000 in
theorem h1023_2 : Safe z1023 10 n1023_2 := node957 (group [(.cut 21525)] (group [(.cut 22550),Plan.endp,Plan.endp] (one h1023_3 (group (ends957 1) (group (ends957 2) (one h1023_4 (group (ends957 2) (group (ends957 2) (group (ends957 2) (one h1023_5 (group (ends957 2) (group [Plan.endp,Plan.endp,(.cut 22550),Plan.endp] (group (ends957 3) (group (ends957 3) (group (ends957 2) done)))))))))))))))
def n1023_6 : St := ⟨1015839,(1171793729435734081*576460752303423488+9436043694708769),[w1023_14,w1023_0,w1023_1,w1023_2,w1023_4,w1023_5,w1023_6,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_6 : Safe z1023 10 n1023_6 := node957 (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 3) (group (ends957 3) (group (ends957 3) done)))))))))
def n1023_7 : St := ⟨1015839,(1207822528635220163*576460752303423488+9150240481478753),[w1023_14,w1023_3,w1023_1,w1023_2,w1023_4,w1023_5,w1023_6,w1023_7,w1023_8,w1023_9]⟩
def n1023_8 : St := ⟨1083361,(1207822528635220163*576460752303423488+9150240481478753),[w1023_12,w1023_14,w1023_3,w1023_2,w1023_4,w1023_6,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_8 : Safe z1023 9 n1023_8 := node957 (group (ends957 1) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group [Plan.endp,(.cut 19923571),Plan.endp] (group (ends957 3) done))))))
def n1023_9 : St := ⟨1083361,(1207813592955752515*576460752303423488+9150171762002017),[w1023_12,w1023_5,w1023_14,w1023_3,w1023_2,w1023_4,w1023_6,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_9 : Safe z1023 9 n1023_9 := node957 (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 3) (group (ends957 3) done)))))
set_option maxRecDepth 100000 in
theorem h1023_7 : Safe z1023 10 n1023_7 := node957 (group [(.cut 819225),(.cut 983070),Plan.endp,Plan.endp] (group (ends957 2) (group (ends957 2) (group (ends957 1) (one h1023_8 (one h1023_9 (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 3) (group (ends957 3) (group (ends957 2) (group (ends957 2) done)))))))))))))))
def n1023_10 : St := ⟨1,(1171784798051250369*576460752303423488+9436112414185505),[w1023_15,w1023_1,w1023_2,w1023_3,w1023_4,w1023_6,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_10 : Safe z1023 10 n1023_10 := node957 (group [(.cut 7340262),(.cut 7340262),Plan.endp,(.cut 7340263),(.cut 11534698),(.cut 19943026),(.cut 28339226),(.cut 7569414)] done)
def n1023_11 : St := ⟨1082431,(1207822528635744451*576460752303423488+27450512014448737),[w1023_16,w1023_1,w1023_2,w1023_3,w1023_4,w1023_6,w1023_7,w1023_8,w1023_9]⟩
def n1023_12 : St := ⟨2194498,(1207822528635744451*576460752303423488+27450512014448737),[w1023_17,w1023_16,w1023_1,w1023_3,w1023_4,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_12 : Safe z1023 9 n1023_12 := node957 (group [Plan.endp,(.cut 19942419),Plan.endp] (group [(.cut 19942419),Plan.endp] (group [(.cut 19942419),(.cut 19942419),Plan.endp] (group [(.cut 19942419),(.cut 11545611),Plan.endp] (group [(.cut 11545611),(.cut 19942419),(.cut 19942419),(.cut 11545611),(.cut 11545611),(.cut 19942419),(.cut 19942419),(.cut 19942419),(.cut 19942419),(.cut 11545611)] done)))))
def n1023_13 : St := ⟨3115074,(1207822528635744451*576460752303423488+27450512014448737),[w1023_18,w1023_16,w1023_1,w1023_2,w1023_4,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_13 : Safe z1023 9 n1023_13 := node957 (group [(.cut 7569415),Plan.endp] (group [(.cut 20546163),(.cut 229607),Plan.endp,(.cut 229607),(.cut 7569415),(.cut 229607)] (group (ends957 2) (group [(.cut 229607),(.cut 229607),(.cut 429),(.cut 429),(.cut 229607),(.cut 6488064),(.cut 229607),(.cut 229607)] done))))
set_option maxRecDepth 100000 in
theorem h1023_11 : Safe z1023 10 n1023_11 := node957 (group (ends957 1) (group [(.cut 21525),Plan.endp] (group [(.cut 819225),Plan.endp,Plan.endp] (group [(.cut 688821),Plan.endp,Plan.endp] (group (ends957 2) (one h1023_12 (group (ends957 2) (group (ends957 2) (group (ends957 2) (one h1023_13 (group (ends957 1) (group (ends957 2) (group [Plan.endp,(.cut 26215291),Plan.endp] (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group [Plan.endp,(.cut 429),(.cut 429),Plan.endp] (group (ends957 2) (group [(.cut 165),Plan.endp,Plan.endp] done))))))))))))))))))))
def n1023_14 : St := ⟨1082431,(1171793729435734081*576460752303423488+9436043694708769),[w1023_16,w1023_0,w1023_1,w1023_2,w1023_3,w1023_4,w1023_6,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_14 : Safe z1023 10 n1023_14 := node957 (group (ends957 1) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 3) done))))))
def n1023_15 : St := ⟨1082431,(1207813592956276803*576460752303423488+27450443294972001),[w1023_16,w1023_5,w1023_1,w1023_2,w1023_3,w1023_4,w1023_6,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_15 : Safe z1023 10 n1023_15 := node957 (group (ends957 1) (group (ends957 2) (group (ends957 3) (group (ends957 3) (group (ends957 3) done)))))
def n1023_16 : St := ⟨2164831,(1207822528635744451*576460752303423488+27450512014448737),[w1023_19,w1023_1,w1023_2,w1023_3,w1023_4,w1023_5,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_16 : Safe z1023 10 n1023_16 := node957 (group [Plan.endp,(.cut 22550),Plan.endp] (group [(.cut 983070),Plan.endp,Plan.endp] (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group [(.cut 27289626),Plan.endp,Plan.endp] (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group [Plan.endp,(.cut 6291462),Plan.endp,(.cut 18874386)] done)))))))))))))))
def n1023_17 : St := ⟨2164831,(1207822389049307331*576460752303423488+27450510940706912),[w1023_19,w1023_6,w1023_1,w1023_2,w1023_3,w1023_4,w1023_5,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_17 : Safe z1023 10 n1023_17 := node957 (group (ends957 2) (group (ends957 2) (group (ends957 3) (group (ends957 3) done))))
def n1023_18 : St := ⟨4329631,(1207822528635744451*576460752303423488+27450512014448737),[w1023_20,w1023_1,w1023_2,w1023_3,w1023_4,w1023_5,w1023_6,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_18 : Safe z1023 10 n1023_18 := node957 (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group [(.cut 688821),Plan.endp,Plan.endp] (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 3) (group (ends957 2) (group (ends957 2) (group [(.cut 14680526),Plan.endp,Plan.endp] (group (ends957 3) (group (ends957 3) (group (ends957 3) done))))))))))))))))))))
def n1023_19 : St := ⟨4329631,(1207822528601657411*576460752303423488+27450511997409377),[w1023_20,w1023_7,w1023_1,w1023_2,w1023_3,w1023_4,w1023_5,w1023_6,w1023_8,w1023_9]⟩
def n1023_20 : St := ⟨5214340,(1207822528601657411*576460752303423488+27450511997409377),[w1023_13,w1023_20,w1023_1,w1023_2,w1023_4,w1023_5,w1023_6,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_20 : Safe z1023 9 n1023_20 := node957 (group (ends957 1) (group [Plan.endp,Plan.endp,(.cut 426413)] (group (ends957 3) (group [Plan.endp,Plan.endp,(.cut 23789590),Plan.endp] (group [Plan.endp,(.cut 15138830),Plan.endp,Plan.endp] done)))))
set_option maxRecDepth 100000 in
theorem h1023_19 : Safe z1023 10 n1023_19 := node957 (group (ends957 1) (group (ends957 3) (one h1023_20 (group (ends957 1) (group (ends957 2) (group (ends957 3) (group (ends957 2) (group (ends957 3) (group (ends957 3) (group (ends957 3) done))))))))))
def n1023_21 : St := ⟨8,(1171793729435734083*576460752303423488+27164638991226976),[w1023_21,w1023_1,w1023_2,w1023_3,w1023_4,w1023_5,w1023_6,w1023_7,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_21 : Safe z1023 10 n1023_21 := node957 (group (ends957 2) (group (ends957 3) (group [(.cut 28312435),Plan.endp,(.cut 28141586),Plan.endp] done)))
def n1023_22 : St := ⟨8659231,(1207822528635744451*576460752303423488+27450512014448737),[w1023_22,w1023_1,w1023_2,w1023_3,w1023_4,w1023_5,w1023_6,w1023_7,w1023_9]⟩
def n1023_23 : St := ⟨17318896,(1207822528635744451*576460752303423488+27450512014448737),[w1023_23,w1023_22,w1023_2,w1023_3,w1023_4,w1023_5,w1023_6,w1023_7]⟩
set_option maxRecDepth 100000 in
theorem h1023_23 : Safe z1023 9 n1023_23 := node957 (group (ends957 1) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group [Plan.endp,(.cut 820025),(.cut 30653),(.cut 29596),Plan.endp] (group (ends957 2) (group [(.cut 820025),Plan.endp,Plan.endp] (group (ends957 2) (group (ends957 2) (group (ends957 2) done))))))))))))
set_option maxRecDepth 100000 in
theorem h1023_22 : Safe z1023 10 n1023_22 := node957 (group (ends957 2) (group (ends957 2) (group (ends957 3) (one h1023_23 (group (ends957 1) (group (ends957 3) (group (ends957 3) (group (ends957 3) (group (ends957 3) (group [(.cut 11364378),(.cut 27289626),Plan.endp,Plan.endp] (group (ends957 2) (group [Plan.endp,(.cut 11534699),Plan.endp] (group (ends957 3) (group (ends957 2) (group (ends957 2) done)))))))))))))))
def n1023_24 : St := ⟨17318431,(1207822528635744451*576460752303423488+27450512014448737),[w1023_24,w1023_1,w1023_2,w1023_3,w1023_4,w1023_5,w1023_6,w1023_7,w1023_8]⟩
set_option maxRecDepth 100000 in
theorem h1023_24 : Safe z1023 10 n1023_24 := node957 (group (ends957 1) (group [Plan.endp,Plan.endp,(.cut 19464210)] (group (ends957 3) (group (ends957 3) (group [(.cut 688821),Plan.endp,Plan.endp,Plan.endp] (group (ends957 2) (group (ends957 3) (group (ends957 3) (group (ends957 3) (group (ends957 3) done))))))))))
def n1023_25 : St := ⟨17318431,(1207822528635744451*576460752303423488+27450512014444577),[w1023_24,w1023_9,w1023_1,w1023_2,w1023_3,w1023_4,w1023_5,w1023_6,w1023_7,w1023_8]⟩
set_option maxRecDepth 100000 in
theorem h1023_25 : Safe z1023 10 n1023_25 := node957 (group (ends957 1) (group (ends957 3) (group (ends957 3) (group (ends957 3) (group (ends957 3) done)))))
def n1023_26 : St := ⟨32736,(1207250780441292867*576460752303423488+27169037037738081),[w1023_11,w1023_1,w1023_0,w1023_3,w1023_4,w1023_5,w1023_6,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_26 : Safe z1023 10 n1023_26 := node957 (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 3) (group (ends957 3) done)))))))))
def n1023_27 : St := ⟨32736,(1207250782589300931*576460752303423488+27446045248460833),[w1023_11,w1023_2,w1023_0,w1023_3,w1023_4,w1023_5,w1023_6,w1023_7,w1023_8,w1023_9]⟩
def n1023_28 : St := ⟨5214340,(1207250782589300931*576460752303423488+27446045248460833),[w1023_13,w1023_11,w1023_2,w1023_0,w1023_4,w1023_5,w1023_6,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_28 : Safe z1023 9 n1023_28 := node957 (group (ends957 1) (group (ends957 2) (group (ends957 2) (group [(.cut 710304),Plan.endp,(.cut 23789590),Plan.endp] (group (ends957 3) done)))))
set_option maxRecDepth 100000 in
theorem h1023_27 : Safe z1023 10 n1023_27 := node957 (group [(.cut 2117216),(.cut 22176),Plan.endp] (group (ends957 2) (group (ends957 1) (group (ends957 2) (group (ends957 2) (group (ends957 1) (group (ends957 2) (group (ends957 2) (one h1023_28 (group (ends957 1) (group (ends957 3) (group [(.cut 25193280),Plan.endp,Plan.endp,Plan.endp] (group (ends957 3) (group (ends957 3) done))))))))))))))
def n1023_29 : St := ⟨1083361,(1207822528635744451*576460752303423488+27450512014448737),[w1023_12,w1023_0,w1023_2,w1023_3,w1023_4,w1023_6,w1023_7,w1023_8,w1023_9]⟩
def n1023_30 : St := ⟨4329631,(1207822528635744451*576460752303423488+27450512014448737),[w1023_20,w1023_12,w1023_2,w1023_3,w1023_4,w1023_6,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_30 : Safe z1023 9 n1023_30 := node957 (group (ends957 1) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group [(.cut 688821),Plan.endp,(.cut 7340263),(.cut 22197),(.cut 7340263)] (group [(.cut 7340263),Plan.endp,Plan.endp] (group (ends957 2) (group [(.cut 7340263),Plan.endp,Plan.endp] (group [(.cut 7340263),(.cut 13631917),(.cut 22197),(.cut 22197),Plan.endp] (group (ends957 2) (group (ends957 2) done)))))))))))))))
def n1023_31 : St := ⟨4329631,(1207822528601657411*576460752303423488+27450511997409377),[w1023_20,w1023_7,w1023_12,w1023_2,w1023_3,w1023_4,w1023_6,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_31 : Safe z1023 9 n1023_31 := node957 (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group [(.cut 19923571),Plan.endp,Plan.endp] (group (ends957 2) done))))))
def n1023_32 : St := ⟨5214340,(1207822528635744451*576460752303423488+27450512014448737),[w1023_13,w1023_12,w1023_0,w1023_2,w1023_4,w1023_6,w1023_8,w1023_9]⟩
def n1023_33 : St := ⟨5214367,(1207822528635220163*576460752303423488+27450512014186593),[w1023_25,w1023_13,w1023_12,w1023_2,w1023_4,w1023_6,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_33 : Safe z1023 8 n1023_33 := node957 (group (ends957 1) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group [(.cut 19923571),Plan.endp,Plan.endp] (group (ends957 2) done)))))))
set_option maxRecDepth 100000 in
theorem h1023_32 : Safe z1023 9 n1023_32 := node957 (group (ends957 1) (one h1023_33 (group [(.cut 710304),Plan.endp,Plan.endp] (group (ends957 2) (group [(.cut 710304),Plan.endp,Plan.endp] (group [Plan.endp,(.cut 710304),Plan.endp] (group (ends957 2) (group (ends957 2) (group [(.cut 7569632),(.cut 7569632),(.cut 688821),(.cut 7569632),(.cut 7569632),Plan.endp] (group [(.cut 710304),(.cut 710304),(.cut 710304),(.cut 7569632),Plan.endp] (group [(.cut 710304),(.cut 7569632),(.cut 14057888),(.cut 14057888),(.cut 14057888),(.cut 688821),(.cut 710304),(.cut 710304),(.cut 710304),(.cut 710304)] done)))))))))))
def n1023_34 : St := ⟨5214340,(1207822528635220163*576460752303423488+9150240481478753),[w1023_13,w1023_3,w1023_12,w1023_0,w1023_2,w1023_4,w1023_6,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_34 : Safe z1023 9 n1023_34 := node957 (group (ends957 1) (group (ends957 2) (group (ends957 2) (group [(.cut 19923571),Plan.endp,Plan.endp] (group (ends957 2) done)))))
set_option maxRecDepth 100000 in
theorem h1023_29 : Safe z1023 10 n1023_29 := node957 (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (one h1023_30 (group (ends957 1) (one h1023_31 (group (ends957 2) (group (ends957 2) (group (ends957 2) (group [(.cut 13631917),Plan.endp] (group [(.cut 19923571),Plan.endp,Plan.endp] (group [Plan.endp,Plan.endp,(.cut 13631917)] (one h1023_32 (one h1023_34 (group (ends957 1) (group (ends957 1) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group [Plan.endp,(.cut 845600),Plan.endp] (group (ends957 2) (group (ends957 2) (group [(.cut 11534699),Plan.endp,Plan.endp] (group (ends957 2) (group (ends957 2) (group (ends957 2) done)))))))))))))))))))))))))))))
def n1023_35 : St := ⟨1083361,(1207250780441292867*576460752303423488+27169037037738081),[w1023_12,w1023_1,w1023_0,w1023_2,w1023_3,w1023_4,w1023_6,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_35 : Safe z1023 10 n1023_35 := node957 (group (ends957 3) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 3) done))))))
def n1023_36 : St := ⟨1083361,(1207813592956276803*576460752303423488+27450443294972001),[w1023_12,w1023_5,w1023_0,w1023_2,w1023_3,w1023_4,w1023_6,w1023_7,w1023_8,w1023_9]⟩
def n1023_37 : St := ⟨5214340,(1207813592956276803*576460752303423488+27450443294972001),[w1023_13,w1023_12,w1023_5,w1023_0,w1023_2,w1023_4,w1023_6,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_37 : Safe z1023 9 n1023_37 := node957 (group (ends957 1) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group [Plan.endp,Plan.endp,(.cut 30306304)] (group [Plan.endp,(.cut 23789590),Plan.endp,Plan.endp] done)))))))
set_option maxRecDepth 100000 in
theorem h1023_36 : Safe z1023 10 n1023_36 := node957 (group (ends957 3) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 3) (one h1023_37 (group (ends957 1) (group (ends957 1) (group (ends957 2) (group (ends957 3) done)))))))))))
def n1023_38 : St := ⟨2165730,(1207822528635744451*576460752303423488+27450512014448737),[w1023_26,w1023_0,w1023_2,w1023_3,w1023_4,w1023_5,w1023_7,w1023_8,w1023_9]⟩
def n1023_39 : St := ⟨4357252,(1207822528635744451*576460752303423488+27450512014448737),[w1023_27,w1023_26,w1023_0,w1023_3,w1023_4,w1023_5,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_39 : Safe z1023 9 n1023_39 := node957 (group (ends957 1) (group [(.cut 14694848),(.cut 14798),(.cut 14798),Plan.endp] (group [(.cut 14798),(.cut 14798),Plan.endp,(.cut 14798)] (group [(.cut 14798),(.cut 14798),(.cut 744128),(.cut 14798),(.cut 14798),(.cut 14798),(.cut 744128),(.cut 473536),(.cut 675840),(.cut 14798),(.cut 744128),(.cut 675840)] done))))
set_option maxRecDepth 100000 in
theorem h1023_38 : Safe z1023 10 n1023_38 := node957 (group [Plan.endp,(.cut 2117216)] (group (ends957 2) (one h1023_39 (group (ends957 1) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group [(.cut 27290432),Plan.endp,Plan.endp] (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group [(.cut 19923552),Plan.endp,Plan.endp,(.cut 18874944)] done)))))))))))))))))
def n1023_40 : St := ⟨2165730,(1207250780441292867*576460752303423488+27169037037738081),[w1023_26,w1023_1,w1023_0,w1023_2,w1023_3,w1023_4,w1023_5,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_40 : Safe z1023 10 n1023_40 := node957 (group (ends957 2) (group (ends957 3) (group (ends957 3) done)))
def n1023_41 : St := ⟨128,(1207250780408254659*576460752303423488+27169037020698721),[w1023_28,w1023_0,w1023_2,w1023_3,w1023_4,w1023_5,w1023_6,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_41 : Safe z1023 10 n1023_41 := node957 (group [(.cut 7340135),Plan.endp,(.cut 7569632),(.cut 14680398),(.cut 710197),(.cut 23091776),(.cut 15139136)] done)
def n1023_42 : St := ⟨4330468,(1207822528635744451*576460752303423488+27450512014448737),[w1023_29,w1023_0,w1023_2,w1023_3,w1023_4,w1023_5,w1023_6,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_42 : Safe z1023 10 n1023_42 := node957 (group (ends957 1) (group [(.cut 22176),Plan.endp,(.cut 688821),Plan.endp] (group (ends957 2) (group [(.cut 688821),Plan.endp,Plan.endp] (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group [Plan.endp,(.cut 429),(.cut 165),Plan.endp] (group [(.cut 656000),(.cut 165),Plan.endp,Plan.endp,(.cut 656000)] done)))))))))))
def n1023_43 : St := ⟨8659944,(1207822528635744451*576460752303423488+27450512014448737),[w1023_30,w1023_0,w1023_2,w1023_3,w1023_4,w1023_5,w1023_6,w1023_7,w1023_9]⟩
def n1023_44 : St := ⟨17318431,(1207822528635744451*576460752303423488+27450512014448737),[w1023_24,w1023_30,w1023_2,w1023_3,w1023_4,w1023_5,w1023_6,w1023_7]⟩
set_option maxRecDepth 100000 in
theorem h1023_44 : Safe z1023 9 n1023_44 := node957 (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) done))))))))))))
set_option maxRecDepth 100000 in
theorem h1023_43 : Safe z1023 10 n1023_43 := node957 (group (ends957 1) (group (ends957 3) (group (ends957 3) (group [Plan.endp,Plan.endp,(.cut 845600)] (one h1023_44 (group (ends957 1) (group (ends957 2) (group (ends957 2) (group [Plan.endp,(.cut 947072),Plan.endp] (group (ends957 2) (group [Plan.endp,(.cut 845600),(.cut 11562848),Plan.endp] (group (ends957 2) (group [Plan.endp,(.cut 14680526),(.cut 14057888),(.cut 11895136),Plan.endp] (group (ends957 3) (group (ends957 2) (group (ends957 2) done))))))))))))))))
def n1023_45 : St := ⟨17318896,(1207822528635744451*576460752303423488+27450512014448737),[w1023_23,w1023_0,w1023_2,w1023_3,w1023_4,w1023_5,w1023_6,w1023_7,w1023_8]⟩
set_option maxRecDepth 100000 in
theorem h1023_45 : Safe z1023 10 n1023_45 := node957 (group (ends957 2) (group (ends957 2) (group (ends957 3) (group (ends957 2) (group (ends957 3) (group [Plan.endp,(.cut 688821),(.cut 22197),Plan.endp] (group (ends957 2) (group (ends957 3) (group (ends957 3) (group (ends957 2) (group (ends957 3) (group (ends957 3) done))))))))))))
def n1023_46 : St := ⟨1113121,(1207822528635744451*576460752303423488+27450512014448737),[w1023_31,w1023_0,w1023_1,w1023_3,w1023_4,w1023_6,w1023_7,w1023_8,w1023_9]⟩
def n1023_47 : St := ⟨2164831,(1207822528635744451*576460752303423488+27450512014448737),[w1023_19,w1023_31,w1023_1,w1023_3,w1023_4,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_47 : Safe z1023 9 n1023_47 := node957 (group (ends957 1) (group [(.cut 11627),Plan.endp] (group [(.cut 19942419),(.cut 11627),(.cut 11627),Plan.endp] (group [(.cut 11627),(.cut 11627),Plan.endp] (group [(.cut 11627),(.cut 11627),(.cut 11627),(.cut 19942419),(.cut 7399),(.cut 7399),(.cut 19942419),(.cut 11627),(.cut 11627),(.cut 19942419),(.cut 18874386)] done)))))
def n1023_48 : St := ⟨3115074,(1207822528635744451*576460752303423488+27450512014448737),[w1023_18,w1023_31,w1023_0,w1023_1,w1023_4,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_48 : Safe z1023 9 n1023_48 := node957 (group (ends957 1) (group [(.cut 372064),Plan.endp] (group [(.cut 11906048),(.cut 777952),Plan.endp] (group [(.cut 372064),(.cut 372064),(.cut 29223936),(.cut 372064),Plan.endp] (group [(.cut 777216),(.cut 236768),(.cut 372064),(.cut 236768),(.cut 6488064),Plan.endp,(.cut 372064)] done)))))
def n1023_49 : St := ⟨5214340,(1207822528635744451*576460752303423488+27450512014448737),[w1023_13,w1023_31,w1023_0,w1023_1,w1023_4,w1023_6,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_49 : Safe z1023 9 n1023_49 := node957 (group (ends957 1) (group [Plan.endp,(.cut 24894464)] done))
set_option maxRecDepth 100000 in
theorem h1023_46 : Safe z1023 10 n1023_46 := node957 (group (ends957 1) (group (ends957 1) (group (ends957 2) (one h1023_47 (group (ends957 1) (group (ends957 2) (group (ends957 1) (group (ends957 1) (group (ends957 2) (group (ends957 2) (one h1023_48 (group [Plan.endp,(.cut 710304)] (one h1023_49 (group (ends957 1) (group (ends957 2) (group [(.cut 9448800),(.cut 11627),Plan.endp,(.cut 17847317)] (group (ends957 2) (group [Plan.endp,(.cut 17851417),Plan.endp] (group (ends957 2) (group [Plan.endp,(.cut 710304),Plan.endp] (group [(.cut 710304),Plan.endp,Plan.endp] (group (ends957 2) (group (ends957 2) (group (ends957 2) done))))))))))))))))))))))))
def n1023_50 : St := ⟨1113121,(1207250782589300931*576460752303423488+27446045248460833),[w1023_31,w1023_2,w1023_0,w1023_1,w1023_3,w1023_4,w1023_6,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_50 : Safe z1023 10 n1023_50 := node957 (group [(.cut 21525),Plan.endp] (group (ends957 2) (group (ends957 2) (group (ends957 3) (group [(.cut 20972246),Plan.endp,Plan.endp] done)))))
def n1023_51 : St := ⟨1113121,(1207813592956276803*576460752303423488+27450443294972001),[w1023_31,w1023_5,w1023_0,w1023_1,w1023_3,w1023_4,w1023_6,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_51 : Safe z1023 10 n1023_51 := node957 (group [(.cut 9446688),Plan.endp] (group (ends957 2) (group (ends957 3) (group (ends957 3) done))))
def n1023_52 : St := ⟨2194498,(1207822528635744451*576460752303423488+27450512014448737),[w1023_17,w1023_0,w1023_1,w1023_3,w1023_4,w1023_5,w1023_7,w1023_8,w1023_9]⟩
def n1023_53 : St := ⟨4330468,(1207822528635744451*576460752303423488+27450512014448737),[w1023_29,w1023_17,w1023_0,w1023_3,w1023_4,w1023_5,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_53 : Safe z1023 9 n1023_53 := node957 (group (ends957 1) (group [(.cut 14798),Plan.endp] (group [Plan.endp,(.cut 14694848),(.cut 14694848),(.cut 744128)] (group [(.cut 14694848),(.cut 23091904),(.cut 744128),(.cut 744128),(.cut 14694848),(.cut 14694848),(.cut 14694848),(.cut 165),(.cut 656000),(.cut 165),(.cut 744128),(.cut 656000)] done))))
set_option maxRecDepth 100000 in
theorem h1023_52 : Safe z1023 10 n1023_52 := node957 (group (ends957 1) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 1) (one h1023_53 (group (ends957 1) (group (ends957 2) (group (ends957 1) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group [Plan.endp,(.cut 27289626),Plan.endp] (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group [Plan.endp,Plan.endp,(.cut 18892800)] done))))))))))))))))))))
def n1023_54 : St := ⟨2194498,(1207250643002863811*576460752303423488+27446044174719008),[w1023_17,w1023_2,w1023_6,w1023_0,w1023_1,w1023_3,w1023_4,w1023_5,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_54 : Safe z1023 10 n1023_54 := node957 (group (ends957 3) (group [(.cut 688821),Plan.endp,(.cut 688821),(.cut 14057888),Plan.endp,(.cut 14057888),(.cut 14057888),(.cut 13631917)] done))
def n1023_55 : St := ⟨4357252,(1207822528635744451*576460752303423488+27450512014448737),[w1023_27,w1023_0,w1023_1,w1023_3,w1023_4,w1023_5,w1023_6,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_55 : Safe z1023 10 n1023_55 := node957 (group (ends957 1) (group (ends957 2) (group (ends957 2) (group (ends957 1) (group [(.cut 947072),Plan.endp,Plan.endp] (group (ends957 2) (group (ends957 2) (group [(.cut 21917696),Plan.endp,Plan.endp] (group (ends957 2) (group (ends957 2) (group (ends957 2) (group [Plan.endp,(.cut 675860),Plan.endp] (group [Plan.endp,(.cut 675840),Plan.endp] (group [Plan.endp,Plan.endp,(.cut 675840)] done))))))))))))))
def n1023_56 : St := ⟨4357252,(1207250782555213891*576460752303423488+27446045231421473),[w1023_27,w1023_2,w1023_7,w1023_0,w1023_1,w1023_3,w1023_4,w1023_5,w1023_6,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_56 : Safe z1023 10 n1023_56 := node957 (group (ends957 1) (group (ends957 3) (group [(.cut 11534699),(.cut 28114970),(.cut 11895136),(.cut 28115776),Plan.endp,(.cut 11534699),(.cut 11895136)] done)))
def n1023_57 : St := ⟨8682760,(1207822528635744451*576460752303423488+27450512014448737),[w1023_32,w1023_0,w1023_1,w1023_3,w1023_4,w1023_5,w1023_6,w1023_7,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_57 : Safe z1023 10 n1023_57 := node957 (group [Plan.endp,(.cut 9446688),Plan.endp] (group [(.cut 10496320),Plan.endp,(.cut 12595212),Plan.endp] (group [Plan.endp,(.cut 947072),Plan.endp] (group (ends957 2) (group (ends957 3) (group [(.cut 27290432),Plan.endp,Plan.endp] (group (ends957 2) (group (ends957 2) (group [Plan.endp,(.cut 25976832),Plan.endp] (group [Plan.endp,Plan.endp,(.cut 811008)] done))))))))))
def n1023_58 : St := ⟨8682760,(1207822528635744449*576460752303423488+9150170671487008),[w1023_32,w1023_8,w1023_0,w1023_1,w1023_3,w1023_4,w1023_5,w1023_6,w1023_7,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_58 : Safe z1023 10 n1023_58 := node957 (group (ends957 1) (group (ends957 3) (group (ends957 3) (group (ends957 3) done))))
def n1023_59 : St := ⟨17333776,(1207822528635744451*576460752303423488+27450512014448737),[w1023_33,w1023_0,w1023_1,w1023_3,w1023_4,w1023_5,w1023_6,w1023_7,w1023_8]⟩
set_option maxRecDepth 100000 in
theorem h1023_59 : Safe z1023 10 n1023_59 := node957 (group (ends957 1) (group (ends957 2) (group (ends957 2) (group (ends957 3) (group [Plan.endp,Plan.endp,(.cut 30298112),Plan.endp] (group (ends957 3) (group (ends957 2) (group (ends957 3) (group (ends957 3) (group (ends957 3) (group (ends957 3) (group (ends957 3) done))))))))))))
def n1023_60 : St := ⟨2065441,(1207822528635744451*576460752303423488+27450512014448737),[w1023_34,w1023_0,w1023_1,w1023_2,w1023_4,w1023_6,w1023_7,w1023_8,w1023_9]⟩
def n1023_61 : St := ⟨2164831,(1207822528635744451*576460752303423488+27450512014448737),[w1023_19,w1023_34,w1023_1,w1023_2,w1023_4,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_61 : Safe z1023 9 n1023_61 := node957 (group (ends957 1) (group [(.cut 22550),Plan.endp,(.cut 229607)] (group [(.cut 7569415),(.cut 623219),(.cut 229607),(.cut 623219),(.cut 229607),(.cut 229607),(.cut 229607),Plan.endp] (group [(.cut 27289626),(.cut 229607),(.cut 229607),(.cut 623219),(.cut 229607),(.cut 229607),(.cut 623219),(.cut 164000),(.cut 229607),(.cut 6291462),(.cut 229607),(.cut 18874386)] done))))
def n1023_62 : St := ⟨2194498,(1207822528635744451*576460752303423488+27450512014448737),[w1023_17,w1023_34,w1023_0,w1023_1,w1023_4,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_62 : Safe z1023 9 n1023_62 := node957 (group (ends957 1) (group [(.cut 11906048),Plan.endp] (group [(.cut 372064),Plan.endp] (group [(.cut 372064),Plan.endp] (group [(.cut 11906048),(.cut 688821),(.cut 11906048),(.cut 11906048),Plan.endp] (group [(.cut 27289626),(.cut 642656),(.cut 11906048),(.cut 11906048),(.cut 642656),(.cut 642656),(.cut 642656),(.cut 11906048),(.cut 164000),(.cut 11906048),(.cut 642656),(.cut 11906048)] done))))))
def n1023_63 : St := ⟨33047056,(1207822528635744451*576460752303423488+27450512014448737),[w1023_35,w1023_34,w1023_0,w1023_1,w1023_2,w1023_6,w1023_7,w1023_8]⟩
set_option maxRecDepth 100000 in
theorem h1023_63 : Safe z1023 9 n1023_63 := node957 (group [(.cut 27274048),(.cut 25192474),(.cut 22708245),(.cut 22708896),(.cut 164000),(.cut 18892800)] done)
set_option maxRecDepth 100000 in
theorem h1023_60 : Safe z1023 10 n1023_60 := node957 (group (ends957 1) (group (ends957 1) (group (ends957 2) (one h1023_61 (group (ends957 1) (group (ends957 2) (group (ends957 2) (group [(.cut 688821),Plan.endp,Plan.endp] (group (ends957 1) (one h1023_62 (group (ends957 1) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group [(.cut 25193280),(.cut 623219),Plan.endp] (group [Plan.endp,Plan.endp,(.cut 5931029)] (one h1023_63 (group (ends957 1) (group (ends957 2) (group (ends957 2) (group [Plan.endp,(.cut 426400),Plan.endp] (group [(.cut 164000),Plan.endp,Plan.endp] (group [(.cut 426400),Plan.endp,Plan.endp] done)))))))))))))))))))))))
def n1023_64 : St := ⟨2065441,(1207822528635220163*576460752303423488+9150240481478753),[w1023_34,w1023_3,w1023_0,w1023_1,w1023_2,w1023_4,w1023_6,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_64 : Safe z1023 10 n1023_64 := node957 (group [(.cut 819225),Plan.endp,Plan.endp] (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) done)))))
def n1023_65 : St := ⟨2065441,(1207813592956276803*576460752303423488+27450443294972001),[w1023_34,w1023_5,w1023_0,w1023_1,w1023_2,w1023_4,w1023_6,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_65 : Safe z1023 10 n1023_65 := node957 (group [(.cut 557617),Plan.endp,Plan.endp] (group (ends957 2) (group (ends957 2) (group (ends957 3) done))))
def n1023_66 : St := ⟨2065441,(1207813592955752515*576460752303423488+9150171762002017),[w1023_34,w1023_3,w1023_5,w1023_0,w1023_1,w1023_2,w1023_4,w1023_6,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_66 : Safe z1023 10 n1023_66 := node957 (group (ends957 2) (group (ends957 3) (group [(.cut 29388828),(.cut 23069398),(.cut 14680526),(.cut 23069398),Plan.endp,(.cut 27290432),(.cut 27289626)] done)))
def n1023_67 : St := ⟨3115074,(1207822528635744451*576460752303423488+27450512014448737),[w1023_18,w1023_0,w1023_1,w1023_2,w1023_4,w1023_5,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_67 : Safe z1023 10 n1023_67 := node957 (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group [(.cut 6488064),Plan.endp,Plan.endp] done))))))))))))))))
def n1023_68 : St := ⟨3115074,(1207822389048783043*576460752303423488+9150239407736928),[w1023_18,w1023_3,w1023_6,w1023_0,w1023_1,w1023_2,w1023_4,w1023_5,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_68 : Safe z1023 10 n1023_68 := node957 (group (ends957 3) (group [Plan.endp,(.cut 22197),(.cut 29388828),Plan.endp,(.cut 26240800),(.cut 22197),(.cut 22197),(.cut 13631917)] done))
def n1023_69 : St := ⟨5214340,(1207822528635744451*576460752303423488+27450512014448737),[w1023_13,w1023_0,w1023_1,w1023_2,w1023_4,w1023_5,w1023_6,w1023_8,w1023_9]⟩
def n1023_70 : St := ⟨5214367,(1207822528635220163*576460752303423488+27450512014186593),[w1023_25,w1023_13,w1023_1,w1023_2,w1023_4,w1023_5,w1023_6,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_70 : Safe z1023 9 n1023_70 := node957 (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) done))))))))))
def n1023_71 : St := ⟨13611404,(1207822528635220163*576460752303423488+27450512014186593),[w1023_36,w1023_13,w1023_0,w1023_1,w1023_2,w1023_4,w1023_5,w1023_6,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_71 : Safe z1023 9 n1023_71 := node957 (group (ends957 2) (group [(.cut 14057888),Plan.endp,Plan.endp] (group (ends957 2) (group (ends957 2) (group (ends957 3) (group (ends957 3) done))))))
def n1023_72 : St := ⟨8659231,(1207822528635744451*576460752303423488+27450512014448737),[w1023_22,w1023_13,w1023_1,w1023_2,w1023_4,w1023_5,w1023_6,w1023_9]⟩
def n1023_73 : St := ⟨17318896,(1207822528635744451*576460752303423488+27450512014448737),[w1023_23,w1023_22,w1023_13,w1023_2,w1023_4,w1023_5,w1023_6]⟩
set_option maxRecDepth 100000 in
theorem h1023_73 : Safe z1023 8 n1023_73 := node957 (group (ends957 2) (group (ends957 2) (group [(.cut 15138830),Plan.endp,Plan.endp] (group [Plan.endp,(.cut 15138830),Plan.endp] (group [(.cut 710304),Plan.endp,(.cut 951229),(.cut 947100),Plan.endp] (group [(.cut 710304),(.cut 710304),(.cut 15138830),(.cut 710304),(.cut 710304),Plan.endp,(.cut 710304),(.cut 710304)] done))))))
set_option maxRecDepth 100000 in
theorem h1023_72 : Safe z1023 9 n1023_72 := node957 (group (ends957 2) (group (ends957 2) (group [Plan.endp,Plan.endp,(.cut 946204)] (one h1023_73 (group (ends957 1) (group [Plan.endp,(.cut 15138830),(.cut 426413),Plan.endp] (group [Plan.endp,(.cut 946204),Plan.endp] (group [Plan.endp,(.cut 27289626),(.cut 426413),Plan.endp] (group [Plan.endp,(.cut 15138830),(.cut 426413),Plan.endp] (group (ends957 2) (group (ends957 2) (group (ends957 2) done))))))))))))
def n1023_74 : St := ⟨17318896,(1207822528635744451*576460752303423488+27450512014448737),[w1023_23,w1023_13,w1023_0,w1023_2,w1023_4,w1023_5,w1023_6,w1023_8]⟩
set_option maxRecDepth 100000 in
theorem h1023_74 : Safe z1023 9 n1023_74 := node957 (group (ends957 1) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 3) (group [(.cut 710304),Plan.endp,(.cut 947072),Plan.endp] (group [(.cut 710304),(.cut 710304),(.cut 710304),(.cut 710304),(.cut 30278528),Plan.endp] (group [(.cut 710304),(.cut 710304),Plan.endp,(.cut 710304),(.cut 710304),(.cut 710304)] done)))))))))
def n1023_75 : St := ⟨17333776,(1207822528635744451*576460752303423488+27450512014448737),[w1023_33,w1023_13,w1023_0,w1023_1,w1023_4,w1023_5,w1023_6,w1023_8]⟩
set_option maxRecDepth 100000 in
theorem h1023_75 : Safe z1023 9 n1023_75 := node957 (group (ends957 2) (group [(.cut 30306304),Plan.endp,(.cut 30306304),Plan.endp] (group (ends957 3) (group [(.cut 30298112),Plan.endp,(.cut 710304),Plan.endp] (group [Plan.endp,(.cut 947072),Plan.endp] (group [(.cut 710304),(.cut 30306304),(.cut 710304),(.cut 30306304),(.cut 710304),(.cut 710304),(.cut 30306304),(.cut 30306304),(.cut 30306304),(.cut 30306304),(.cut 710304)] done))))))
def n1023_76 : St := ⟨9741609,(1207813592956276803*576460752303423488+27450443294972001),[w1023_37,w1023_5,w1023_13,w1023_0,w1023_1,w1023_2,w1023_4,w1023_6,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_76 : Safe z1023 9 n1023_76 := node957 (group [(.cut 14057888),(.cut 13926688),Plan.endp] (group (ends957 2) (group (ends957 2) (group [(.cut 30306304),Plan.endp,(.cut 23789590),Plan.endp] done))))
set_option maxRecDepth 100000 in
theorem h1023_69 : Safe z1023 10 n1023_69 := node957 (one h1023_70 (group (ends957 1) (group (ends957 2) (group (ends957 2) (one h1023_71 (group [Plan.endp,Plan.endp,(.cut 710304)] (one h1023_72 (group (ends957 1) (group (ends957 2) (group (ends957 2) (group (ends957 2) (one h1023_74 (group (ends957 2) (group (ends957 2) (one h1023_75 (group (ends957 1) (group (ends957 2) (group [(.cut 947072),Plan.endp,Plan.endp] (group (ends957 2) (group (ends957 3) (one h1023_76 (group (ends957 1) (group (ends957 2) (group [(.cut 15139264),Plan.endp,Plan.endp] (group [(.cut 14057888),Plan.endp,Plan.endp] (group (ends957 3) (group (ends957 3) done)))))))))))))))))))))))))))
def n1023_77 : St := ⟨5214340,(1207822528635220163*576460752303423488+9150240481478753),[w1023_13,w1023_3,w1023_0,w1023_1,w1023_2,w1023_4,w1023_5,w1023_6,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_77 : Safe z1023 10 n1023_77 := node957 (group (ends957 2) (group (ends957 2) (group (ends957 3) (group (ends957 3) (group (ends957 3) (group (ends957 3) done))))))
def n1023_78 : St := ⟨5214340,(1207822528601657411*576460752303423488+27450511997409377),[w1023_13,w1023_7,w1023_0,w1023_1,w1023_2,w1023_4,w1023_5,w1023_6,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_78 : Safe z1023 10 n1023_78 := node957 (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 3) (group (ends957 3) done)))))))))
def n1023_79 : St := ⟨9412872,(1207822528635744451*576460752303423488+27450512014448737),[w1023_38,w1023_0,w1023_1,w1023_2,w1023_4,w1023_5,w1023_6,w1023_7,w1023_9]⟩
def n1023_80 : St := ⟨17333776,(1207822528635744451*576460752303423488+27450512014448737),[w1023_33,w1023_38,w1023_0,w1023_1,w1023_4,w1023_5,w1023_6,w1023_7]⟩
set_option maxRecDepth 100000 in
theorem h1023_80 : Safe z1023 9 n1023_80 := node957 (group (ends957 2) (group [(.cut 30306304),Plan.endp,(.cut 30306304),Plan.endp] (group (ends957 2) (group (ends957 2) (group [Plan.endp,(.cut 947072),Plan.endp,(.cut 947072),(.cut 28141568),(.cut 30306304)] (group [(.cut 32471040),Plan.endp,(.cut 845600),(.cut 845600),(.cut 30306304),(.cut 30306304),(.cut 30306304),(.cut 28141568),(.cut 30306304)] done))))))
set_option maxRecDepth 100000 in
theorem h1023_79 : Safe z1023 10 n1023_79 := node957 (group (ends957 1) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 3) (one h1023_80 (group (ends957 2) (group [(.cut 947072),Plan.endp,Plan.endp] (group (ends957 3) (group [Plan.endp,Plan.endp,(.cut 15139264),(.cut 14057888)] (group (ends957 3) (group (ends957 3) (group (ends957 3) done))))))))))))))))
def n1023_81 : St := ⟨9412872,(1207822528635220163*576460752303423488+9150240481478753),[w1023_38,w1023_3,w1023_0,w1023_1,w1023_2,w1023_4,w1023_5,w1023_6,w1023_7,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_81 : Safe z1023 10 n1023_81 := node957 (group (ends957 3) (group (ends957 3) (group (ends957 3) (group (ends957 3) done))))
def n1023_82 : St := ⟨17809936,(1207822528635744451*576460752303423488+27450512014448737),[w1023_39,w1023_0,w1023_1,w1023_2,w1023_4,w1023_5,w1023_6,w1023_7,w1023_8]⟩
set_option maxRecDepth 100000 in
theorem h1023_82 : Safe z1023 10 n1023_82 := node957 (group [(.cut 675844),Plan.endp,(.cut 557617),Plan.endp] (group (ends957 3) (group [Plan.endp,Plan.endp,(.cut 656020),Plan.endp] (group [(.cut 656020),(.cut 675840),Plan.endp,Plan.endp,(.cut 656000),(.cut 811008)] done))))
def n1023_83 : St := ⟨2097152,(1207822389049307331*576460752303423488+27450510940706912),[w1023_40,w1023_4,w1023_0,w1023_1,w1023_2,w1023_3,w1023_5,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_83 : Safe z1023 10 n1023_83 := node957 (group (ends957 2) (group (ends957 2) (group [Plan.endp,(.cut 17826419),(.cut 20972246),(.cut 25192474),(.cut 721622),(.cut 743446),(.cut 878618),(.cut 721622)] done)))
def n1023_84 : St := ⟨33047056,(1207822528635744451*576460752303423488+27450512014448737),[w1023_35,w1023_0,w1023_1,w1023_2,w1023_3,w1023_5,w1023_6,w1023_7,w1023_8]⟩
set_option maxRecDepth 100000 in
theorem h1023_84 : Safe z1023 10 n1023_84 := node957 (group [(.cut 27274048),Plan.endp] (group [(.cut 26214961),(.cut 25192474),Plan.endp,(.cut 18892818),(.cut 18874944),(.cut 18892800)] done))
def n1023_85 : St := ⟨9741609,(1207813592956276803*576460752303423488+27450443294972001),[w1023_37,w1023_5,w1023_0,w1023_1,w1023_2,w1023_3,w1023_4,w1023_6,w1023_7,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_85 : Safe z1023 10 n1023_85 := node957 (group [Plan.endp,(.cut 9446688),Plan.endp] (group (ends957 3) (group (ends957 3) (group (ends957 2) (group (ends957 3) (group (ends957 3) done))))))
def n1023_86 : St := ⟨10824010,(1207822389049307331*576460752303423488+27450510940706912),[w1023_41,w1023_6,w1023_0,w1023_1,w1023_2,w1023_3,w1023_4,w1023_5,w1023_7,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_86 : Safe z1023 10 n1023_86 := node957 (group [(.cut 10496320),Plan.endp] (group (ends957 3) (group (ends957 3) (group (ends957 3) (group (ends957 3) (group (ends957 3) done))))))
def n1023_87 : St := ⟨12988812,(1207822528601657411*576460752303423488+27450511997409377),[w1023_42,w1023_7,w1023_0,w1023_1,w1023_2,w1023_3,w1023_4,w1023_5,w1023_6,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_87 : Safe z1023 10 n1023_87 := node957 (group [Plan.endp,(.cut 12595212),Plan.endp] (group [Plan.endp,(.cut 14680526),Plan.endp,Plan.endp] (group (ends957 2) (group (ends957 2) (group (ends957 2) (group (ends957 3) (group (ends957 3) done)))))))
def n1023_88 : St := ⟨1048575,(1207822528635744451*576460752303423488+27450512014448736),[w1023_43,w1023_0,w1023_1,w1023_2,w1023_3,w1023_5,w1023_6,w1023_7,w1023_8,w1023_9]⟩
set_option maxRecDepth 100000 in
theorem h1023_88 : Safe z1023 10 n1023_88 := node957 (group [(.cut 6488064),Plan.endp] (group [(.cut 6291462),Plan.endp,Plan.endp] (group (ends957 2) (group [(.cut 19923552),Plan.endp,Plan.endp] (group (ends957 2) (group [(.cut 18892800),Plan.endp,(.cut 25976832),Plan.endp] (group [Plan.endp,(.cut 6488064),Plan.endp] (group (ends957 2) done))))))))
set_option maxRecDepth 100000 in
theorem h1023_0 : Safe z1023 11 n1023_0 := node957 (one h1023_1 (one h1023_2 (one h1023_6 (one h1023_7 (group (ends957 1) (one h1023_10 (one h1023_11 (one h1023_14 (one h1023_15 (group [(.cut 19923569)] (one h1023_16 (group (ends957 1) (one h1023_17 (group [(.cut 688817)] (one h1023_18 (group (ends957 1) (one h1023_19 (one h1023_21 (one h1023_22 (group [Plan.endp,Plan.endp,(.cut 27289610)] (one h1023_24 (group (ends957 1) (one h1023_25 (one h1023_26 (one h1023_27 (group [Plan.endp,(.cut 688789)] (one h1023_29 (one h1023_35 (one h1023_36 (group [(.cut 721558)] (one h1023_38 (one h1023_40 (group (ends957 1) (one h1023_41 (one h1023_42 (group (ends957 1) (group (ends957 2) (one h1023_43 (group [Plan.endp,Plan.endp,(.cut 27289920)] (one h1023_45 (group (ends957 2) (group [Plan.endp,Plan.endp,(.cut 843801)] (one h1023_46 (one h1023_50 (one h1023_51 (group [(.cut 11543904)] (one h1023_52 (group (ends957 1) (group (ends957 1) (one h1023_54 (group [(.cut 9645)] (one h1023_55 (group (ends957 2) (one h1023_56 (group (ends957 1) (one h1023_57 (group (ends957 1) (one h1023_58 (group [(.cut 930688)] (one h1023_59 (group (ends957 1) (group [Plan.endp,Plan.endp,(.cut 677536)] (one h1023_60 (one h1023_64 (one h1023_65 (one h1023_66 (group [(.cut 677910)] (one h1023_67 (group (ends957 2) (one h1023_68 (group [(.cut 816000)] (one h1023_69 (one h1023_77 (one h1023_78 (group [(.cut 684928)] (one h1023_79 (one h1023_81 (group [Plan.endp,(.cut 27617280)] (one h1023_82 (group (ends957 2) (group [(.cut 6291687),Plan.endp] (group [Plan.endp,Plan.endp,Plan.endp,(.cut 25193280)] (one h1023_83 (group (ends957 2) (group [Plan.endp,(.cut 17826485),Plan.endp] (group [Plan.endp,Plan.endp,Plan.endp,(.cut 18901018)] (group [Plan.endp,Plan.endp,Plan.endp,(.cut 7012374)] (one h1023_84 (group (ends957 3) (one h1023_85 (group (ends957 1) (group (ends957 2) (group (ends957 2) (one h1023_86 (group (ends957 2) (one h1023_87 (group (ends957 3) (group (ends957 3) (one h1023_88 (group (ends957 3) (group (ends957 2) done)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
theorem F1023 : Dispatch.Exact 33554431 22658243 11 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] := by
  apply @exactBound z1023 11 (exactRoot z1023)
  · exact h1023_0
  · exact (ball_cons bank1023_0 (ball_cons bank1023_1 (ball_cons bank1023_2 (ball_cons bank1023_3 (ball_cons bank1023_4 (ball_cons bank1023_5 (ball_cons bank1023_6 (ball_cons bank1023_7 (ball_cons bank1023_8 (ball_cons bank1023_9 (ball_cons bank1023_10 (ball_cons bank1023_11 (ball_cons bank1023_12 (ball_cons bank1023_13 (ball_cons bank1023_14 (ball_cons bank1023_15 (ball_cons bank1023_16 (ball_cons bank1023_17 (ball_cons bank1023_18 (ball_cons bank1023_19 ball_nil))))))))))))))))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def w991_0 := ww957 31 4194303 ((234995768*576460752303423488+15770299037123456)*576460752303423488+252324784593975303) ((16384*576460752303423488+8798274060418)*576460752303423488+18295873503232000) 0
def w991_1 := ww957 992 17592181850112 ((1879966144*576460752303423488+126162392296987651)*576460752303423488+289216019841531960) ((16384*576460752303423488+36591746972385280)*576460752303423488+0) 0
def w991_2 := ww957 31744 (536870911*576460752303423488+576443160117379072) ((2148532736*576460752303423488+144185591196557316)*576460752303423488+1126449931223104) ((260*576460752303423488+137472516098)*576460752303423488+4398063288321) 0
def w991_3 := ww957 1015808 (4611686017890516992*576460752303423488+0) ((12891196417*576460752303423488+288652794875920408)*576460752303423488+6758699587338624) (563087392907264*576460752303423488+18014398509486145) 0
def w991_4 := ww957 32505856 ((68719476728*576460752303423488+0)*576460752303423488+0) ((51564785670*576460752303423488+1689674896834656)*576460752303423488+27034798349354496) 285942833483841 0
def w991_5 := ww957 2164802 (2250700302057599*576460752303423488+540431963874392064) ((17188261890*576460752303423488+563224965611552)*576460752303423488+9011599449784832) (2305851942745677824*576460752303423488+4399120515136) 0
def w991_6 := ww957 4329604 ((33538048*576460752303423488+262016)*576460752303423488+17583596109824) ((4330636296*576460752303423488+290624082255560840)*576460752303423488+38299297661585537) (36028797018963970*576460752303423488+18014398509481984) 0
def w991_7 := ww957 8659208 (536608768*576460752303423488+0) ((43574929557*576460752303423488+41960259938060625)*576460752303423488+94903406705546514) (571883485397122*576460752303423488+18014468302704641) 0
def w991_8 := ww957 17318416 ((68685922311*576460752303423488+574208952489738240)*576460752303423488+0) ((3357082400*576460752303423488+225289986244620806)*576460752303423488+145875266093391972) (2181570690*576460752303423488+18014398526521409) 0
def w991_9 := ww957 31775 (536870911*576460752303423488+576443160121573375) ((2383528504*576460752303423488+159955890233680772)*576460752303423488+253451234525198407) (33554434*576460752303423488+16777216) 0
def w991_10 := ww957 2164831 (2250700302057599*576460752303423488+540431963874394111) ((17423257658*576460752303423488+16333524002735008)*576460752303423488+261336384043760135) (8796093022208*576460752303423488+262144) 0
def w991_11 := ww957 4329631 ((33538048*576460752303423488+262016)*576460752303423488+17583600304127) ((4532061240*576460752303423488+304141481430238088)*576460752303423488+254577684456421511) 1170935903116328960 0
def w991_12 := ww957 32736 (536870911*576460752303423488+576460752299229184) ((4028498880*576460752303423488+270347983493544967)*576460752303423488+290342469772755064) 0 0
def w991_13 := ww957 2165730 (2250700302057599*576460752303423488+540449547470501888) ((19068228034*576460752303423488+126725617262599203)*576460752303423488+298227619291316792) 0 0
def w991_14 := ww957 4330468 ((33538048*576460752303423488+262016)*576460752303423488+17592181850112) ((6210602440*576460752303423488+416786474552548491)*576460752303423488+327515317503117497) (36028797018963968*576460752303423488+0) 0
def w991_15 := ww957 8659944 (536608768*576460752303423488+17592181850112) ((44917762517*576460752303423488+132076254435908947)*576460752303423488+383837814064272698) (562949953421312*576460752303423488+0) 0
def w991_16 := ww957 17318896 ((68685922311*576460752303423488+574208952489738240)*576460752303423488+17592181850112) ((4162782176*576460752303423488+279359582943329799)*576460752303423488+434528060969312380) 0 0
def w991_17 := ww957 2194498 (2250700838928383*576460752303423488+576443168707311616) ((19336794626*576460752303423488+144748816162168868)*576460752303423488+10138049381007936) (2305843146652655616*576460752303423488+4398046511104) 0
def w991_18 := ww957 4357252 ((33538048*576460752303423488+536870911)*576460752303423488+576460743713488896) ((6479169032*576460752303423488+434809673452118156)*576460752303423488+39425747592808641) 1152921504606846976 0
def w991_19 := ww957 8682760 (536870911*576460752303423488+576443160117379072) ((45723462293*576460752303423488+186145851134617941)*576460752303423488+96029856636769618) (137438953474*576460752303423488+1) 0
def w991_20 := ww957 3115074 (4611686017890517119*576460752303423488+540431963874392064) ((30079458307*576460752303423488+289216019841531960)*576460752303423488+15770299037123456) (137438961664*576460752303423488+64) 0
def w991_21 := ww957 32641156 ((68719476728*576460752303423488+262016)*576460752303423488+17583596109824) ((55895421966*576460752303423488+292313757152395496)*576460752303423488+65334096010940033) 0 0
def w991_22 := ww957 6494406 ((33538048*576460752303423488+2250700302319615)*576460752303423488+540449547470501888) ((21518898186*576460752303423488+291187307221172392)*576460752303423488+47310897111370369) 0 0
theorem bank991_20 : Bank.SubRefute [31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416] 231 4 := bucket957 min20
theorem bank991_21 : Bank.SubRefute [31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416] 13741 5 := bucket957 min21
theorem bank991_22 : Bank.SubRefute [31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416] 24311 6 := bucket957 min22
theorem bank991_23 : Bank.SubRefute [31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416] 439712 5 := bucket957 min23
theorem bank991_24 : Bank.SubRefute [31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416] 492000 5 := bucket957 min24
theorem bank991_25 : Bank.SubRefute [31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416] 710325 6 := bucket957 min25
theorem bank991_26 : Bank.SubRefute [31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416] 777975 7 := bucket957 min26
theorem bank991_27 : Bank.SubRefute [31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416] 951229 6 := bucket957 min27
theorem bank991_28 : Bank.SubRefute [31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416] 1048544 7 := bucket957 min28
theorem bank991_29 : Bank.SubRefute [31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416] 3148896 4 := bucket957 min29
theorem bank991_30 : Bank.SubRefute [31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416] 3244128 4 := bucket957 min30
theorem bank991_31 : Bank.SubRefute [31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416] 7576800 6 := bucket957 min31
theorem bank991_32 : Bank.SubRefute [31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416] 13631917 5 := bucket957 min32
theorem bank991_33 : Bank.SubRefute [31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416] 15744495 7 := bucket957 min33
theorem bank991_34 : Bank.SubRefute [31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416] 16220640 6 := bucket957 min34
theorem bank991_35 : Bank.SubRefute [31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416] 16236000 7 := bucket957 min35
theorem bank991_36 : Bank.SubRefute [31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416] 22020789 5 := bucket957 min36
theorem bank991_37 : Bank.SubRefute [31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416] 22730400 6 := bucket957 min37
theorem bank991_38 : Bank.SubRefute [31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416] 24140823 6 := bucket957 min38
theorem bank991_39 : Bank.SubRefute [31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416] 29223963 7 := bucket957 min39
theorem bank991_40 : Bank.SubRefute [31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416] 31359933 7 := bucket957 min40
theorem bank991_41 : Bank.SubRefute [31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416] 33522687 8 := bucket957 min41
theorem bank991_42 : Bank.SubRefute [31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416] 33553408 7 := bucket957 min42
def z991 : Chart := ⟨[31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416],33554431,(2^154-1),packedGuard 23,packedBInit 11 [(231,5),(13741,6),(24311,7),(439712,6),(492000,6),(710325,7),(777975,8),(951229,7),(1048544,8),(3148896,5),(3244128,5),(7576800,7),(13631917,6),(15744495,8),(16220640,7),(16236000,8),(22020789,6),(22730400,7),(24140823,7),(29223963,8),(31359933,8),(33522687,9),(33553408,8)],[(231,5),(13741,6),(24311,7),(439712,6),(492000,6),(710325,7),(777975,8),(951229,7),(1048544,8),(3148896,5),(3244128,5),(7576800,7),(13631917,6),(15744495,8),(16220640,7),(16236000,8),(22020789,6),(22730400,7),(24140823,7),(29223963,8),(31359933,8),(33522687,9),(33553408,8)]⟩
def n991_0 : St := ⟨0,((549254*576460752303423488+54901024028897475)*576460752303423488+27450512014448737),[w991_0,w991_1,w991_2,w991_3,w991_4,w991_5,w991_6,w991_7,w991_8]⟩
def n991_1 : St := ⟨31775,((548994*576460752303423488+54900886556381377)*576460752303423488+27446113951160416),[w991_9,w991_2,w991_1,w991_3,w991_4,w991_5,w991_6,w991_7,w991_8]⟩
set_option maxRecDepth 100000 in
theorem h991_1 : Safe z991 10 n991_1 := node957 (group (ends957 5) (group (ends957 6) done))
def n991_2 : St := ⟨2164831,((549254*576460752303423488+54901024028897475)*576460752303423488+27450512014448737),[w991_10,w991_1,w991_2,w991_3,w991_4,w991_6,w991_7,w991_8]⟩
set_option maxRecDepth 100000 in
theorem h991_2 : Safe z991 10 n991_2 := node957 (group [(.cut 2097383),Plan.endp] (group [Plan.endp,Plan.endp,Plan.endp,(.cut 6291655),Plan.endp,Plan.endp] (group [(.cut 18874395),Plan.endp,(.cut 11534688),(.cut 228),Plan.endp,Plan.endp,Plan.endp] (group [Plan.endp,(.cut 26240000),(.cut 26240000),Plan.endp,Plan.endp,Plan.endp,Plan.endp] (group (ends957 7) (group (ends957 5) (group (ends957 8) (group (ends957 7) done))))))))
def n991_3 : St := ⟨2164831,((549250*576460752303423488+54892090496913603)*576460752303423488+27446112893933601),[w991_10,w991_5,w991_1,w991_2,w991_3,w991_4,w991_6,w991_7,w991_8]⟩
set_option maxRecDepth 100000 in
theorem h991_3 : Safe z991 10 n991_3 := node957 (group (ends957 2) (group [Plan.endp,Plan.endp,(.cut 165),Plan.endp,(.cut 710304)] (group [(.cut 709653),Plan.endp,(.cut 844825),(.cut 709653),Plan.endp,Plan.endp,Plan.endp,Plan.endp] done)))
def n991_4 : St := ⟨4329631,((549254*576460752303423488+18872227009933505)*576460752303423488+9436113504966753),[w991_11,w991_6,w991_1,w991_2,w991_3,w991_4,w991_5,w991_7,w991_8]⟩
set_option maxRecDepth 100000 in
theorem h991_4 : Safe z991 10 n991_4 := node957 (group [(.cut 6291655),(.cut 164005),Plan.endp] (group [Plan.endp,Plan.endp,(.cut 4237),(.cut 19923571),(.cut 844825),Plan.endp,Plan.endp,(.cut 4198421),Plan.endp] done))
def n991_5 : St := ⟨32736,((532870*576460752303423488+18309277056512195)*576460752303423488+27450512014448737),[w991_12,w991_1,w991_0,w991_3,w991_4,w991_5,w991_6,w991_7,w991_8]⟩
set_option maxRecDepth 100000 in
theorem h991_5 : Safe z991 10 n991_5 := node957 (group [(.cut 844825),(.cut 169120),(.cut 3148896),Plan.endp] (group [Plan.endp,Plan.endp,(.cut 709653),Plan.endp,(.cut 26240025)] done))
def n991_6 : St := ⟨2165730,((549250*576460752303423488+54892090496913603)*576460752303423488+27446112893933601),[w991_13,w991_5,w991_0,w991_2,w991_3,w991_4,w991_6,w991_7,w991_8]⟩
set_option maxRecDepth 100000 in
theorem h991_6 : Safe z991 10 n991_6 := node957 (group [(.cut 165),Plan.endp,(.cut 18874976),Plan.endp,Plan.endp] (group [(.cut 7340263),(.cut 3145824),(.cut 709653),(.cut 3145824),(.cut 844825),(.cut 709653),(.cut 2097376),Plan.endp,Plan.endp,(.cut 3145824)] done))
def n991_7 : St := ⟨4330468,((549254*576460752303423488+18872227009933505)*576460752303423488+9436113504966753),[w991_14,w991_6,w991_0,w991_2,w991_3,w991_4,w991_5,w991_7,w991_8]⟩
set_option maxRecDepth 100000 in
theorem h991_7 : Safe z991 10 n991_7 := node957 (group [(.cut 165),Plan.endp] (group [(.cut 656096),Plan.endp,Plan.endp,(.cut 7340263),(.cut 165),(.cut 844825),(.cut 710304),Plan.endp,(.cut 165)] done))
def n991_8 : St := ⟨8659944,((549254*576460752303423488+54901024028897475)*576460752303423488+27450512014448737),[w991_15,w991_0,w991_2,w991_3,w991_4,w991_5,w991_6,w991_8]⟩
set_option maxRecDepth 100000 in
theorem h991_8 : Safe z991 10 n991_8 := node957 (group [(.cut 9149),Plan.endp,(.cut 583456),(.cut 434592),(.cut 15729120),Plan.endp,Plan.endp] (group [Plan.endp,Plan.endp,Plan.endp,(.cut 19922963),Plan.endp,Plan.endp,(.cut 26240000),Plan.endp] (group [Plan.endp,(.cut 16220160),Plan.endp,Plan.endp,Plan.endp,(.cut 11534400),Plan.endp] (group [Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 28312416),Plan.endp] (group [(.cut 951200),Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp] done)))))
def n991_9 : St := ⟨17318896,((549254*576460752303423488+54901024028897475)*576460752303423488+27450512014448737),[w991_16,w991_0,w991_2,w991_3,w991_4,w991_5,w991_6,w991_7]⟩
set_option maxRecDepth 100000 in
theorem h991_9 : Safe z991 10 n991_9 := node957 (group [(.cut 19923555),(.cut 693),(.cut 5813)] (group [Plan.endp,(.cut 20021856),(.cut 688800),(.cut 3146336),(.cut 19923552),(.cut 18874976),(.cut 656096),Plan.endp,Plan.endp] (group [Plan.endp,Plan.endp,(.cut 26240000),(.cut 26240000),(.cut 19923571),Plan.endp,Plan.endp,(.cut 22708917),Plan.endp] (group [(.cut 19923571),Plan.endp,Plan.endp,Plan.endp,(.cut 19923571),(.cut 19923571),Plan.endp,(.cut 19923571),Plan.endp] done))))
def n991_10 : St := ⟨2194498,((549254*576460752303423488+54901024028897475)*576460752303423488+27450512014448737),[w991_17,w991_0,w991_1,w991_3,w991_4,w991_6,w991_7,w991_8]⟩
def n991_11 : St := ⟨8659944,((549254*576460752303423488+54901024028897475)*576460752303423488+27450512014448737),[w991_15,w991_17,w991_0,w991_3,w991_4,w991_6,w991_8]⟩
set_option maxRecDepth 100000 in
theorem h991_11 : Safe z991 9 n991_11 := node957 (group (ends957 1) (group [(.cut 8687),(.cut 7576576),(.cut 500192),(.cut 11542880),(.cut 28340064),Plan.endp,(.cut 951200),(.cut 11545952),(.cut 15728655),(.cut 19922963),Plan.endp] (group [(.cut 11906400),(.cut 16220160),(.cut 15744480),Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp] (group [Plan.endp,Plan.endp,(.cut 951200),Plan.endp,(.cut 11545952),Plan.endp,(.cut 11545952),(.cut 15744480),Plan.endp] done))))
set_option maxRecDepth 100000 in
theorem h991_10 : Safe z991 10 n991_10 := node957 (group (ends957 2) (group [Plan.endp,(.cut 912384),Plan.endp,Plan.endp,(.cut 6298630)] (group [Plan.endp,Plan.endp,Plan.endp,(.cut 19483648),Plan.endp,Plan.endp] (group [Plan.endp,Plan.endp,Plan.endp,(.cut 19943008),(.cut 11534688),Plan.endp] (one h991_11 (group [Plan.endp,Plan.endp,(.cut 19943008),Plan.endp,Plan.endp,(.cut 16220160),Plan.endp] (group [Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 11542528),Plan.endp] (group (ends957 7) (group [Plan.endp,(.cut 11545952),Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp] done)))))))))
def n991_12 : St := ⟨2194498,((549250*576460752303423488+54892090496913603)*576460752303423488+27446112893933601),[w991_17,w991_5,w991_0,w991_1,w991_3,w991_4,w991_6,w991_7,w991_8]⟩
set_option maxRecDepth 100000 in
theorem h991_12 : Safe z991 10 n991_12 := node957 (group [(.cut 6495232)] (group [Plan.endp,(.cut 844825),Plan.endp,(.cut 7576576),Plan.endp,Plan.endp] (group [(.cut 165),Plan.endp,(.cut 710304),(.cut 709653),Plan.endp,Plan.endp,Plan.endp,Plan.endp] done)))
def n991_13 : St := ⟨4357252,((549254*576460752303423488+54901024028897475)*576460752303423488+27450512014448737),[w991_18,w991_0,w991_1,w991_3,w991_4,w991_5,w991_7,w991_8]⟩
def n991_14 : St := ⟨8659944,((549254*576460752303423488+54901024028897475)*576460752303423488+27450512014448737),[w991_15,w991_18,w991_0,w991_3,w991_4,w991_5,w991_8]⟩
set_option maxRecDepth 100000 in
theorem h991_14 : Safe z991 9 n991_14 := node957 (group [Plan.endp,(.cut 8687),(.cut 434592),Plan.endp,(.cut 13741)] (group [(.cut 980896),(.cut 13741),(.cut 24140800),Plan.endp,(.cut 13741),(.cut 439712),(.cut 13741),(.cut 13741),(.cut 13741),(.cut 13741),(.cut 980925),(.cut 13741)] (group [(.cut 13741),(.cut 11534400),(.cut 13741),(.cut 13741),(.cut 13741),(.cut 13741),Plan.endp,(.cut 13741),(.cut 439712),(.cut 13741),(.cut 13741),(.cut 13741)] done)))
set_option maxRecDepth 100000 in
theorem h991_13 : Safe z991 10 n991_13 := node957 (group [(.cut 439305),Plan.endp,(.cut 24140800)] (group [Plan.endp,Plan.endp,(.cut 6495232),Plan.endp,Plan.endp] (group [Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 8221),Plan.endp,Plan.endp,(.cut 11534688)] (one h991_14 (group [(.cut 709653),Plan.endp] (group [Plan.endp,Plan.endp,Plan.endp,(.cut 16220160),Plan.endp,Plan.endp,Plan.endp] (group [Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 709653),Plan.endp,Plan.endp,Plan.endp] (group [Plan.endp,Plan.endp,(.cut 13741),Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp] done))))))))
def n991_15 : St := ⟨4357252,((549254*576460752303423488+18872227009933505)*576460752303423488+9436113504966753),[w991_18,w991_6,w991_0,w991_1,w991_3,w991_4,w991_5,w991_7,w991_8]⟩
set_option maxRecDepth 100000 in
theorem h991_15 : Safe z991 10 n991_15 := node957 (group [(.cut 6298630),Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp] (group [Plan.endp,Plan.endp,(.cut 19923571),Plan.endp,Plan.endp,Plan.endp] done))
def n991_16 : St := ⟨8682760,((549254*576460752303423488+54901024028897475)*576460752303423488+27450512014448737),[w991_19,w991_0,w991_1,w991_3,w991_4,w991_5,w991_6,w991_8]⟩
set_option maxRecDepth 100000 in
theorem h991_16 : Safe z991 10 n991_16 := node957 (group [(.cut 844825),Plan.endp] (group [(.cut 844825),(.cut 13741),Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 26240025),Plan.endp,(.cut 11534688)] (group [Plan.endp,(.cut 844825),Plan.endp,Plan.endp,Plan.endp,Plan.endp] (group [(.cut 26240025),Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 844825),Plan.endp,(.cut 844825)] (group [Plan.endp,(.cut 844825),Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 439712),Plan.endp,(.cut 13741),Plan.endp] done)))))
def n991_17 : St := ⟨3115074,((549254*576460752303423488+54901024028897475)*576460752303423488+27450512014448737),[w991_20,w991_0,w991_1,w991_2,w991_4,w991_6,w991_7,w991_8]⟩
def n991_18 : St := ⟨17318896,((549254*576460752303423488+54901024028897475)*576460752303423488+27450512014448737),[w991_16,w991_20,w991_0,w991_2,w991_4,w991_6,w991_7]⟩
set_option maxRecDepth 100000 in
theorem h991_18 : Safe z991 9 n991_18 := node957 (group [(.cut 19628768)] (group [(.cut 29197163),(.cut 693),(.cut 5813),Plan.endp,(.cut 28836704),(.cut 21627616),(.cut 29197152),(.cut 20546163),(.cut 15728655),(.cut 19922963),(.cut 26240000),(.cut 26240000)] (group [(.cut 24871671),Plan.endp,(.cut 20546163),(.cut 20546163),Plan.endp,Plan.endp,(.cut 20546163),(.cut 20546163),(.cut 20546163),(.cut 20546163)] done)))
set_option maxRecDepth 100000 in
theorem h991_17 : Safe z991 10 n991_17 := node957 (group (ends957 1) (group [Plan.endp,(.cut 229600),(.cut 3009536),(.cut 912384),(.cut 6520832),Plan.endp,Plan.endp] (group [Plan.endp,(.cut 19496978),Plan.endp,(.cut 19922963),Plan.endp,Plan.endp] (group [Plan.endp,(.cut 3244128),(.cut 11534688),Plan.endp,Plan.endp,Plan.endp] (one h991_18 (group (ends957 1) (group [Plan.endp,(.cut 26240000),Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp] (group (ends957 4) (group [Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 754400),Plan.endp] (group [Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 7569632),Plan.endp,Plan.endp] done))))))))))
def n991_19 : St := ⟨3115074,((549250*576460752303423488+54892090496913603)*576460752303423488+27446112893933601),[w991_20,w991_5,w991_0,w991_1,w991_2,w991_4,w991_6,w991_7,w991_8]⟩
set_option maxRecDepth 100000 in
theorem h991_19 : Safe z991 10 n991_19 := node957 (group [(.cut 19497536),Plan.endp,Plan.endp,(.cut 165),Plan.endp] (group [(.cut 710304),(.cut 709653),Plan.endp,(.cut 844825),Plan.endp,Plan.endp,Plan.endp,Plan.endp] done))
def n991_20 : St := ⟨32641156,((549254*576460752303423488+54901024028897475)*576460752303423488+27450512014448737),[w991_21,w991_0,w991_1,w991_2,w991_3,w991_5,w991_7,w991_8]⟩
set_option maxRecDepth 100000 in
theorem h991_20 : Safe z991 10 n991_20 := node957 (group [(.cut 31359001),(.cut 22020661),(.cut 15729120),(.cut 22037525),(.cut 24140800),Plan.endp,(.cut 844800)] (group [(.cut 7536640),Plan.endp,Plan.endp,Plan.endp,(.cut 22676096),(.cut 22020789),(.cut 13631917),Plan.endp,Plan.endp] done))
def n991_21 : St := ⟨6494406,((549254*576460752303423488+18872227009933505)*576460752303423488+9436113504966753),[w991_22,w991_6,w991_0,w991_1,w991_2,w991_3,w991_4,w991_7,w991_8]⟩
set_option maxRecDepth 100000 in
theorem h991_21 : Safe z991 10 n991_21 := node957 (group [(.cut 6291655),(.cut 6298630)] (group [(.cut 6520832),Plan.endp,Plan.endp,Plan.endp,(.cut 19923571),(.cut 844825),Plan.endp,Plan.endp] done))
set_option maxRecDepth 100000 in
theorem h991_0 : Safe z991 11 n991_0 := node957 (group [(.cut 165),(.cut 231),Plan.endp] (one h991_1 (group (ends957 1) (group (ends957 3) (one h991_2 (group (ends957 1) (one h991_3 (one h991_4 (group (ends957 2) (one h991_5 (group [Plan.endp,(.cut 229600),(.cut 229600),Plan.endp,(.cut 11534688)] (one h991_6 (one h991_7 (one h991_8 (group (ends957 2) (one h991_9 (group [Plan.endp,Plan.endp,(.cut 844800),(.cut 979968),Plan.endp,Plan.endp] (one h991_10 (group (ends957 1) (one h991_12 (one h991_13 (group (ends957 1) (one h991_15 (one h991_16 (group (ends957 5) (one h991_17 (group (ends957 1) (one h991_19 (group (ends957 1) (group (ends957 5) (one h991_20 (group (ends957 3) (group (ends957 4) (one h991_21 (group (ends957 1) (group (ends957 2) (group (ends957 5) (group (ends957 7) (group (ends957 5) done)))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
theorem F991 : Dispatch.Exact 33554431 22658243 11 [31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416] := by
  apply @exactBound z991 11 (exactRoot z991)
  · exact h991_0
  · exact (ball_cons bank991_20 (ball_cons bank991_21 (ball_cons bank991_22 (ball_cons bank991_23 (ball_cons bank991_24 (ball_cons bank991_25 (ball_cons bank991_26 (ball_cons bank991_27 (ball_cons bank991_28 (ball_cons bank991_29 (ball_cons bank991_30 (ball_cons bank991_31 (ball_cons bank991_32 (ball_cons bank991_33 (ball_cons bank991_34 (ball_cons bank991_35 (ball_cons bank991_36 (ball_cons bank991_37 (ball_cons bank991_38 (ball_cons bank991_39 (ball_cons bank991_40 (ball_cons bank991_41 (ball_cons bank991_42 ball_nil)))))))))))))))))))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def w1022_0 := ww957 992 17592181850112 ((1879966144*576460752303423488+126162392296987651)*576460752303423488+289216019841531960) (8935679459330*576460752303423488+4466765987904) 0
def w1022_1 := ww957 31744 (536870911*576460752303423488+576443160117379072) ((2148532736*576460752303423488+144185591196557316)*576460752303423488+1126449931223104) (137473040386*576460752303423488+281476067233793) 0
def w1022_2 := ww957 1015808 (4611686017890516992*576460752303423488+0) ((12891196417*576460752303423488+288652794875920408)*576460752303423488+6758699587338624) (139620515842*576460752303423488+18300341342965760) 0
def w1022_3 := ww957 32505856 ((68719476728*576460752303423488+0)*576460752303423488+0) ((51564785670*576460752303423488+1689674896834656)*576460752303423488+27034798349354496) (562949953953792*576460752303423488+262144) 0
def w1022_4 := ww957 1082401 ((16376*576460752303423488+1098974756864)*576460752303423488+36011204832921599) ((268566592*576460752303423488+18023198899569664)*576460752303423488+288371182393114632) (8796093022208*576460752303423488+68719480897) 0
def w1022_5 := ww957 2164802 (2250700302057599*576460752303423488+540431963874392064) ((17188261890*576460752303423488+563224965611552)*576460752303423488+9011599449784832) (8192*576460752303423488+281474976972800) 0
def w1022_6 := ww957 4329604 ((33538048*576460752303423488+262016)*576460752303423488+17583596109824) ((4330636296*576460752303423488+290624082255560840)*576460752303423488+38299297661585537) (8933565530240*576460752303423488+18014398509481984) 0
def w1022_7 := ww957 8659208 (536608768*576460752303423488+0) ((43574929557*576460752303423488+41960259938060625)*576460752303423488+94903406705546514) (563089540390914*576460752303423488+281543713230913) 0
def w1022_8 := ww957 17318416 ((68685922311*576460752303423488+574208952489738240)*576460752303423488+0) ((3357082400*576460752303423488+225289986244620806)*576460752303423488+145875266093391972) (2148007938*576460752303423488+281476067495936) 0
def w1022_9 := ww957 2165730 (2250700302057599*576460752303423488+540449547470501888) ((19068228034*576460752303423488+126725617262599203)*576460752303423488+298227619291316792) 0 0
def w1022_10 := ww957 8659944 (536608768*576460752303423488+17592181850112) ((44917762517*576460752303423488+132076254435908947)*576460752303423488+383837814064272698) (139586437122*576460752303423488+68719476800) 0
def w1022_11 := ww957 17318896 ((68685922311*576460752303423488+574208952489738240)*576460752303423488+17592181850112) ((4162782176*576460752303423488+279359582943329799)*576460752303423488+434528060969312380) (2147483650*576460752303423488+0) 0
def w1022_12 := ww957 1113121 ((16376*576460752303423488+1099511627775)*576460752303423488+576443160117381119) ((2417099328*576460752303423488+162208790096126980)*576460752303423488+289497632324337736) 4097 0
def w1022_13 := ww957 2194498 (2250700838928383*576460752303423488+576443168707311616) ((19336794626*576460752303423488+144748816162168868)*576460752303423488+10138049381007936) (8192*576460752303423488+281474976710656) 0
def w1022_14 := ww957 17333776 ((68685922311*576460752303423488+574208953026609151)*576460752303423488+576443160117379072) ((3357082400*576460752303423488+225289986244620806)*576460752303423488+145875266093391972) (524290*576460752303423488+281476067233792) 0
def w1022_15 := ww957 2065441 ((16383*576460752303423488+576460751766552576)*576460752303423488+36011204832921599) ((13159763009*576460752303423488+306675993775490072)*576460752303423488+295129881980453256) 68719480832 0
def w1022_16 := ww957 3115074 (4611686017890517119*576460752303423488+540431963874392064) ((30079458307*576460752303423488+289216019841531960)*576460752303423488+15770299037123456) 281474976972800 0
def w1022_17 := ww957 5214340 ((33538055*576460752303423488+576460751766814592)*576460752303423488+17583596109824) ((12924767241*576460752303423488+290905694738366616)*576460752303423488+42805097386477953) (137472507904*576460752303423488+18014398509481984) 0
def w1022_18 := ww957 9412872 (4611686018427125760*576460752303423488+0) ((47871995029*576460752303423488+330331442331175257)*576460752303423488+97156306567992722) (139586961410*576460752303423488+281543713230848) 0
def w1022_19 := ww957 32539681 ((68719476728*576460752303423488+1098974756864)*576460752303423488+36011204832921599) ((51833352262*576460752303423488+19712873796404320)*576460752303423488+315405980742469128) 0 0
theorem bank1022_43 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 23790294 7 := bucket957 min43
theorem bank1022_44 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 23812118 7 := bucket957 min44
theorem bank1022_45 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 6291654 4 := bucket957 min45
theorem bank1022_46 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 5285 4 := bucket957 min46
theorem bank1022_47 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 7340263 5 := bucket957 min47
theorem bank1022_48 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 15729135 6 := bucket957 min48
theorem bank1022_49 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 23091222 5 := bucket957 min49
theorem bank1022_50 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 32537631 7 := bucket957 min50
theorem bank1022_51 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 5243045 4 := bucket957 min51
theorem bank1022_52 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 28340091 7 := bucket957 min52
theorem bank1022_53 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 7340039 4 := bucket957 min53
theorem bank1022_54 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 29224827 8 := bucket957 min54
theorem bank1022_55 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 688821 5 := bucket957 min55
theorem bank1022_56 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 231 4 := bucket957 min56
theorem bank1022_57 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 28312443 6 := bucket957 min57
theorem bank1022_58 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 7347207 5 := bucket957 min58
theorem bank1022_59 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 19922963 4 := bucket957 min59
theorem bank1022_60 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 28141594 6 := bucket957 min60
theorem bank1022_61 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 777975 7 := bucket957 min61
def z1022 : Chart := ⟨[992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416],33554431,(2^154-1),packedGuard 19,packedBInit 11 [(23790294,8),(23812118,8),(6291654,5),(5285,5),(7340263,6),(15729135,7),(23091222,6),(32537631,8),(5243045,5),(28340091,8),(7340039,5),(29224827,9),(688821,6),(231,5),(28312443,7),(7347207,6),(19922963,5),(28141594,7),(777975,8)],[(23790294,8),(23812118,8),(6291654,5),(5285,5),(7340263,6),(15729135,7),(23091222,6),(32537631,8),(5243045,5),(28340091,8),(7340039,5),(29224827,9),(688821,6),(231,5),(28312443,7),(7347207,6),(19922963,5),(28141594,7),(777975,8)]⟩
def n1022_0 : St := ⟨0,(18872227009933507*576460752303423488+27450512014448672),[w1022_0,w1022_1,w1022_2,w1022_3,w1022_4,w1022_5,w1022_6,w1022_7,w1022_8]⟩
def n1022_1 : St := ⟨2165730,(18872227009933507*576460752303423488+27450512014448672),[w1022_9,w1022_1,w1022_2,w1022_3,w1022_4,w1022_6,w1022_7,w1022_8]⟩
set_option maxRecDepth 100000 in
theorem h1022_1 : Safe z1022 10 n1022_1 := node957 (group (ends957 1) (group [Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 6291526),(.cut 6291654),(.cut 18874450),Plan.endp] (group [Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 19923571),(.cut 19923571),Plan.endp] (group (ends957 7) (group [(.cut 231),Plan.endp,(.cut 19923571),(.cut 721622),Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 19923571),Plan.endp] done)))))
def n1022_2 : St := ⟨2165730,(18872227009925315*576460752303423488+27169037037475872),[w1022_9,w1022_5,w1022_1,w1022_2,w1022_3,w1022_4,w1022_6,w1022_7,w1022_8]⟩
set_option maxRecDepth 100000 in
theorem h1022_2 : Safe z1022 10 n1022_2 := node957 (group (ends957 3) (group (ends957 7) done))
def n1022_3 : St := ⟨8659944,(18872227009933507*576460752303423488+27450512014448672),[w1022_10,w1022_1,w1022_2,w1022_3,w1022_4,w1022_5,w1022_6,w1022_8]⟩
set_option maxRecDepth 100000 in
theorem h1022_3 : Safe z1022 10 n1022_3 := node957 (group (ends957 1) (group (ends957 10) (group [Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 18874386),Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp] done)))
def n1022_4 : St := ⟨17318896,(18872227009933507*576460752303423488+27450512014448672),[w1022_11,w1022_1,w1022_2,w1022_3,w1022_4,w1022_5,w1022_6,w1022_7]⟩
set_option maxRecDepth 100000 in
theorem h1022_4 : Safe z1022 10 n1022_4 := node957 (group (ends957 2) (group (ends957 5) (group [Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 23069398),Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp] done)))
def n1022_5 : St := ⟨1113121,(18872227009933507*576460752303423488+27450512014448672),[w1022_12,w1022_0,w1022_2,w1022_3,w1022_5,w1022_6,w1022_7,w1022_8]⟩
set_option maxRecDepth 100000 in
theorem h1022_5 : Safe z1022 10 n1022_5 := node957 (group [Plan.endp,Plan.endp,(.cut 3148899),Plan.endp] (group (ends957 3) (group (ends957 4) (group (ends957 3) (group (ends957 3) (group [Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 6291462),(.cut 6291654),Plan.endp] (group (ends957 10) done)))))))
def n1022_6 : St := ⟨2194498,(18872227009933507*576460752303423488+27450512014448672),[w1022_13,w1022_0,w1022_2,w1022_3,w1022_4,w1022_6,w1022_7,w1022_8]⟩
set_option maxRecDepth 100000 in
theorem h1022_6 : Safe z1022 10 n1022_6 := node957 (group [Plan.endp,Plan.endp,(.cut 743426),Plan.endp,(.cut 3148899),Plan.endp,Plan.endp] (group (ends957 7) (group (ends957 8) (group [Plan.endp,(.cut 5285),Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp] done))))
def n1022_7 : St := ⟨2194498,(18872227009925315*576460752303423488+27169037037475872),[w1022_13,w1022_5,w1022_0,w1022_2,w1022_3,w1022_4,w1022_6,w1022_7,w1022_8]⟩
set_option maxRecDepth 100000 in
theorem h1022_7 : Safe z1022 10 n1022_7 := node957 (group [(.cut 3148899),Plan.endp,Plan.endp] (group [(.cut 3148899),Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp] done))
def n1022_8 : St := ⟨17333776,(18872227009933507*576460752303423488+27450512014448672),[w1022_14,w1022_0,w1022_2,w1022_3,w1022_4,w1022_5,w1022_6,w1022_7]⟩
set_option maxRecDepth 100000 in
theorem h1022_8 : Safe z1022 10 n1022_8 := node957 (group (ends957 6) (group (ends957 12) done))
def n1022_9 : St := ⟨2065441,(18872227009933507*576460752303423488+27450512014448672),[w1022_15,w1022_0,w1022_1,w1022_3,w1022_5,w1022_6,w1022_7,w1022_8]⟩
def n1022_10 : St := ⟨2194498,(18872227009933507*576460752303423488+27450512014448672),[w1022_13,w1022_15,w1022_0,w1022_3,w1022_6,w1022_7,w1022_8]⟩
set_option maxRecDepth 100000 in
theorem h1022_10 : Safe z1022 9 n1022_10 := node957 (group (ends957 6) (group [Plan.endp,Plan.endp,Plan.endp,(.cut 164005),Plan.endp,Plan.endp,Plan.endp,(.cut 7576583),Plan.endp] (group [Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 912411),Plan.endp,Plan.endp,Plan.endp,(.cut 7576583)] done)))
set_option maxRecDepth 100000 in
theorem h1022_9 : Safe z1022 10 n1022_9 := node957 (group [Plan.endp,Plan.endp,Plan.endp,(.cut 3375203),Plan.endp] (group [(.cut 164005),Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp] (one h1022_10 (group (ends957 1) (group [Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 6291462),(.cut 6291654),Plan.endp] (group (ends957 10) done))))))
def n1022_11 : St := ⟨3115074,(18872227009933507*576460752303423488+27450512014448672),[w1022_16,w1022_0,w1022_1,w1022_3,w1022_4,w1022_6,w1022_7,w1022_8]⟩
set_option maxRecDepth 100000 in
theorem h1022_11 : Safe z1022 10 n1022_11 := node957 (group [(.cut 229607),Plan.endp,Plan.endp,(.cut 3244131),(.cut 6488262),(.cut 20021267),Plan.endp,Plan.endp] (group (ends957 7) (group [Plan.endp,Plan.endp,Plan.endp,(.cut 5285),Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp] done)))
def n1022_12 : St := ⟨3115074,(18872227009925315*576460752303423488+27169037037475872),[w1022_16,w1022_5,w1022_0,w1022_1,w1022_3,w1022_4,w1022_6,w1022_7,w1022_8]⟩
set_option maxRecDepth 100000 in
theorem h1022_12 : Safe z1022 10 n1022_12 := node957 (group [Plan.endp,(.cut 6488070),Plan.endp,(.cut 19464210),(.cut 3244131),Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp] done)
def n1022_13 : St := ⟨5214340,(18872227009933507*576460752303423488+27450512014448672),[w1022_17,w1022_0,w1022_1,w1022_3,w1022_4,w1022_5,w1022_7,w1022_8]⟩
def n1022_14 : St := ⟨17318896,(18872227009933507*576460752303423488+27450512014448672),[w1022_11,w1022_17,w1022_1,w1022_3,w1022_4,w1022_5,w1022_7]⟩
set_option maxRecDepth 100000 in
theorem h1022_14 : Safe z1022 9 n1022_14 := node957 (group (ends957 4) (group (ends957 10) done))
set_option maxRecDepth 100000 in
theorem h1022_13 : Safe z1022 10 n1022_13 := node957 (group [Plan.endp,(.cut 6488070),Plan.endp,Plan.endp] (one h1022_14 (group (ends957 6) (group (ends957 11) done))))
def n1022_15 : St := ⟨9412872,(18872227009933507*576460752303423488+27450512014448672),[w1022_18,w1022_0,w1022_1,w1022_3,w1022_4,w1022_5,w1022_6,w1022_8]⟩
set_option maxRecDepth 100000 in
theorem h1022_15 : Safe z1022 10 n1022_15 := node957 (group (ends957 1) (group (ends957 11) (group (ends957 12) done)))
def n1022_16 : St := ⟨32539681,(18872227009933507*576460752303423488+27450512014448672),[w1022_19,w1022_0,w1022_1,w1022_2,w1022_5,w1022_6,w1022_7,w1022_8]⟩
set_option maxRecDepth 100000 in
theorem h1022_16 : Safe z1022 10 n1022_16 := node957 (group (ends957 1) (group [Plan.endp,Plan.endp,Plan.endp,(.cut 1048741),(.cut 5243045),Plan.endp,Plan.endp,Plan.endp] done))
set_option maxRecDepth 100000 in
theorem h1022_0 : Safe z1022 11 n1022_0 := node957 (group [(.cut 164005),Plan.endp] (one h1022_1 (one h1022_2 (one h1022_3 (one h1022_4 (group (ends957 3) (one h1022_5 (one h1022_6 (one h1022_7 (one h1022_8 (group (ends957 3) (one h1022_9 (group (ends957 1) (one h1022_11 (group (ends957 1) (one h1022_12 (one h1022_13 (group (ends957 2) (one h1022_15 (group [Plan.endp,(.cut 27617306),Plan.endp,Plan.endp] (one h1022_16 (group [Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 3145827),(.cut 5285)] (group [Plan.endp,(.cut 6291462),(.cut 6291654),Plan.endp,(.cut 18874386),Plan.endp,Plan.endp,Plan.endp] (group (ends957 7) done))))))))))))))))))))))))
set_option maxRecDepth 100000 in
theorem F1022 : Dispatch.Exact 33554431 22658243 11 [992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] := by
  apply @exactBound z1022 11 (exactRoot z1022)
  · exact h1022_0
  · exact (ball_cons bank1022_43 (ball_cons bank1022_44 (ball_cons bank1022_45 (ball_cons bank1022_46 (ball_cons bank1022_47 (ball_cons bank1022_48 (ball_cons bank1022_49 (ball_cons bank1022_50 (ball_cons bank1022_51 (ball_cons bank1022_52 (ball_cons bank1022_53 (ball_cons bank1022_54 (ball_cons bank1022_55 (ball_cons bank1022_56 (ball_cons bank1022_57 (ball_cons bank1022_58 (ball_cons bank1022_59 (ball_cons bank1022_60 (ball_cons bank1022_61 ball_nil)))))))))))))))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def w894_0 := ww957 992 17592181850112 ((1879966144*576460752303423488+126162392296987651)*576460752303423488+289216019841531960) ((4294967552*576460752303423488+36600680504885248)*576460752303423488+4398046511104) 0
def w894_1 := ww957 31744 (536870911*576460752303423488+576443160117379072) ((2148532736*576460752303423488+144185591196557316)*576460752303423488+1126449931223104) ((279173922820*576460752303423488+562952134459520)*576460752303423488+18295942205673473) 0
def w894_2 := ww957 1015808 (4611686017890516992*576460752303423488+0) ((12891196417*576460752303423488+288652794875920408)*576460752303423488+6758699587338624) ((1048576*576460752303423488+8796126584960)*576460752303423488+18300271532703809) 0
def w894_3 := ww957 32505856 ((68719476728*576460752303423488+0)*576460752303423488+0) ((51564785670*576460752303423488+1689674896834656)*576460752303423488+27034798349354496) 69810262081 0
def w894_4 := ww957 1082401 ((16376*576460752303423488+1098974756864)*576460752303423488+36011204832921599) ((268566592*576460752303423488+18023198899569664)*576460752303423488+288371182393114632) ((279172890884*576460752303423488+139619991554)*576460752303423488+18014399583223808) 0
def w894_5 := ww957 2164802 (2250700302057599*576460752303423488+540431963874392064) ((17188261890*576460752303423488+563224965611552)*576460752303423488+9011599449784832) ((68174084*576460752303423488+532610)*576460752303423488+281544770195457) 0
def w894_6 := ww957 8659208 (536608768*576460752303423488+0) ((43574929557*576460752303423488+41960259938060625)*576460752303423488+94903406705546514) (36600682685931650*576460752303423488+4398063554560) 0
def w894_7 := ww957 17318416 ((68685922311*576460752303423488+574208952489738240)*576460752303423488+0) ((3357082400*576460752303423488+225289986244620806)*576460752303423488+145875266093391972) 18300271532703808 0
def w894_8 := ww957 32736 (536870911*576460752303423488+576460752299229184) ((4028498880*576460752303423488+270347983493544967)*576460752303423488+290342469772755064) ((4294967296*576460752303423488+562949953421312)*576460752303423488+0) 0
def w894_9 := ww957 1016800 (4611686017890516992*576460752303423488+17592181850112) ((14771162561*576460752303423488+414815187172908059)*576460752303423488+295974719428870584) (8796093022208*576460752303423488+4398046511104) 0
def w894_10 := ww957 2165730 (2250700302057599*576460752303423488+540449547470501888) ((19068228034*576460752303423488+126725617262599203)*576460752303423488+298227619291316792) ((256*576460752303423488+524288)*576460752303423488+0) 0
def w894_11 := ww957 32539681 ((68719476728*576460752303423488+1098974756864)*576460752303423488+36011204832921599) ((51833352262*576460752303423488+19712873796404320)*576460752303423488+315405980742469128) 1073741824 0
def w894_12 := ww957 524288 (4609434218613702656*576460752303423488+0) 0 ((1048576*576460752303423488+8796126584960)*576460752303423488+18300271532703809) 0
theorem bank894_62 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 957 5 := bucket957 min62
theorem bank894_63 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 15855 6 := bucket957 min63
theorem bank894_64 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 688800 4 := bucket957 min64
theorem bank894_65 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 710304 6 := bucket957 min65
theorem bank894_66 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 777975 7 := bucket957 min66
theorem bank894_67 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 947100 6 := bucket957 min67
theorem bank894_68 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 951229 6 := bucket957 min68
theorem bank894_69 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 7347207 5 := bucket957 min69
theorem bank894_70 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 13631917 5 := bucket957 min70
theorem bank894_71 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 14680526 5 := bucket957 min71
theorem bank894_72 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 21648020 5 := bucket957 min72
theorem bank894_73 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 22020789 5 := bucket957 min73
theorem bank894_74 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 22042293 6 := bucket957 min74
theorem bank894_75 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 22729749 5 := bucket957 min75
theorem bank894_76 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 23069398 5 := bucket957 min76
theorem bank894_77 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 23790294 6 := bucket957 min77
theorem bank894_78 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 23812118 6 := bucket957 min78
theorem bank894_79 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 24140823 6 := bucket957 min79
theorem bank894_80 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 24870935 6 := bucket957 min80
theorem bank894_81 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 24894487 7 := bucket957 min81
theorem bank894_82 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 30278556 6 := bucket957 min82
theorem bank894_83 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 30306332 6 := bucket957 min83
theorem bank894_84 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 30307228 7 := bucket957 min84
theorem bank894_85 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 30409661 6 := bucket957 min85
theorem bank894_86 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 31389629 8 := bucket957 min86
theorem bank894_87 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 32440350 6 := bucket957 min87
theorem bank894_88 : Bank.SubRefute [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] 32441310 7 := bucket957 min88
def z894 : Chart := ⟨[992,31744,1015808,32505856,1082401,2164802,8659208,17318416],33554431,(2^154-1),packedGuard 27,packedBInit 11 [(957,6),(15855,7),(688800,5),(710304,7),(777975,8),(947100,7),(951229,7),(7347207,6),(13631917,6),(14680526,6),(21648020,6),(22020789,6),(22042293,7),(22729749,6),(23069398,6),(23790294,7),(23812118,7),(24140823,7),(24870935,7),(24894487,8),(30278556,7),(30306332,7),(30307228,8),(30409661,7),(31389629,9),(32440350,7),(32441310,8)],[(957,6),(15855,7),(688800,5),(710304,7),(777975,8),(947100,7),(951229,7),(7347207,6),(13631917,6),(14680526,6),(21648020,6),(22020789,6),(22042293,7),(22729749,6),(23069398,6),(23790294,7),(23812118,7),(24140823,7),(24870935,7),(24894487,8),(30278556,7),(30306332,7),(30307228,8),(30409661,7),(31389629,9),(32440350,7),(32441310,8)]⟩
def n894_0 : St := ⟨0,((9214954594694*576460752303423488+54901024029421765)*576460752303423488+27450512014452833),[w894_0,w894_1,w894_2,w894_3,w894_4,w894_5,w894_6,w894_7]⟩
def n894_1 : St := ⟨32736,((9210659627142*576460752303423488+18300343524536517)*576460752303423488+27446113967941729),[w894_8,w894_0,w894_2,w894_3,w894_4,w894_5,w894_6,w894_7]⟩
set_option maxRecDepth 100000 in
theorem h894_1 : Safe z894 10 n894_1 := node957 (group [Plan.endp,(.cut 23812118),(.cut 710325),Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 6291462)] done)
def n894_2 : St := ⟨1016800,((9210659627142*576460752303423488+18300343524536517)*576460752303423488+27446113967941729),[w894_9,w894_0,w894_1,w894_3,w894_4,w894_5,w894_6,w894_7]⟩
set_option maxRecDepth 100000 in
theorem h894_2 : Safe z894 10 n894_2 := node957 (group [Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 23812118),Plan.endp,Plan.endp,Plan.endp,Plan.endp] done)
def n894_3 : St := ⟨2165730,((9214954594694*576460752303423488+54901024029421765)*576460752303423488+27450512014452833),[w894_10,w894_1,w894_2,w894_3,w894_4,w894_6,w894_7]⟩
def n894_4 : St := ⟨32539681,((9214954594694*576460752303423488+54901024029421765)*576460752303423488+27450512014452833),[w894_11,w894_10,w894_1,w894_2,w894_6,w894_7]⟩
set_option maxRecDepth 100000 in
theorem h894_4 : Safe z894 9 n894_4 := node957 (group (ends957 2) (group [Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 24118007),Plan.endp] done))
set_option maxRecDepth 100000 in
theorem h894_3 : Safe z894 10 n894_3 := node957 (group [(.cut 14694862),(.cut 23790294),Plan.endp,Plan.endp,Plan.endp,Plan.endp] (group [(.cut 23790294),Plan.endp,(.cut 31458270),Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 23091926),Plan.endp,Plan.endp,Plan.endp,(.cut 23790294)] (one h894_4 (group (ends957 4) (group [Plan.endp,(.cut 23790294),Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 14680526),Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp] done)))))
def n894_5 : St := ⟨524288,((9214953546118*576460752303423488+54892227902836805)*576460752303423488+9150240481749024),[w894_12,w894_7,w894_0,w894_1,w894_3,w894_4,w894_5,w894_6]⟩
set_option maxRecDepth 100000 in
theorem h894_5 : Safe z894 10 n894_5 := node957 (group (ends957 8) done)
def n894_6 : St := ⟨32539681,((9214954594694*576460752303423488+54901024029421765)*576460752303423488+27450512014452833),[w894_11,w894_0,w894_1,w894_2,w894_5,w894_6,w894_7]⟩
set_option maxRecDepth 100000 in
theorem h894_6 : Safe z894 10 n894_6 := node957 (group [Plan.endp,(.cut 13645229),Plan.endp] (group [Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 13631917),Plan.endp,Plan.endp] done))
set_option maxRecDepth 100000 in
theorem h894_0 : Safe z894 11 n894_0 := node957 (one h894_1 (group [(.cut 22197)] (one h894_2 (group [(.cut 164005),(.cut 14680526),(.cut 23069398),Plan.endp] (one h894_3 (group (ends957 1) (group [Plan.endp,(.cut 688821),Plan.endp,Plan.endp] (group [Plan.endp,Plan.endp,Plan.endp,(.cut 7347431),Plan.endp] (group [Plan.endp,(.cut 7347431),Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp] (group (ends957 4) (one h894_5 (one h894_6 (group (ends957 5) (group (ends957 7) (group [Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 13631917),Plan.endp,Plan.endp,Plan.endp,Plan.endp] done)))))))))))))))
set_option maxRecDepth 100000 in
theorem F894 : Dispatch.Exact 33554431 22658243 11 [992,31744,1015808,32505856,1082401,2164802,8659208,17318416] := by
  apply @exactBound z894 11 (exactRoot z894)
  · exact h894_0
  · exact (ball_cons bank894_62 (ball_cons bank894_63 (ball_cons bank894_64 (ball_cons bank894_65 (ball_cons bank894_66 (ball_cons bank894_67 (ball_cons bank894_68 (ball_cons bank894_69 (ball_cons bank894_70 (ball_cons bank894_71 (ball_cons bank894_72 (ball_cons bank894_73 (ball_cons bank894_74 (ball_cons bank894_75 (ball_cons bank894_76 (ball_cons bank894_77 (ball_cons bank894_78 (ball_cons bank894_79 (ball_cons bank894_80 (ball_cons bank894_81 (ball_cons bank894_82 (ball_cons bank894_83 (ball_cons bank894_84 (ball_cons bank894_85 (ball_cons bank894_86 (ball_cons bank894_87 (ball_cons bank894_88 ball_nil)))))))))))))))))))))))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def w1021_0 := ww957 31 4194303 ((234995768*576460752303423488+15770299037123456)*576460752303423488+252324784593975303) 281544769929217 0
def w1021_1 := ww957 31744 (536870911*576460752303423488+576443160117379072) ((2148532736*576460752303423488+144185591196557316)*576460752303423488+1126449931223104) 4467856506944 0
def w1021_2 := ww957 1015808 (4611686017890516992*576460752303423488+0) ((12891196417*576460752303423488+288652794875920408)*576460752303423488+6758699587338624) 4466782765056 0
def w1021_3 := ww957 32505856 ((68719476728*576460752303423488+0)*576460752303423488+0) ((51564785670*576460752303423488+1689674896834656)*576460752303423488+27034798349354496) 266305 0
def w1021_4 := ww957 1082401 ((16376*576460752303423488+1098974756864)*576460752303423488+36011204832921599) ((268566592*576460752303423488+18023198899569664)*576460752303423488+288371182393114632) 0 0
def w1021_5 := ww957 2164802 (2250700302057599*576460752303423488+540431963874392064) ((17188261890*576460752303423488+563224965611552)*576460752303423488+9011599449784832) 1074008128 0
def w1021_6 := ww957 4329604 ((33538048*576460752303423488+262016)*576460752303423488+17583596109824) ((4330636296*576460752303423488+290624082255560840)*576460752303423488+38299297661585537) 17039360 0
def w1021_7 := ww957 8659208 (536608768*576460752303423488+0) ((43574929557*576460752303423488+41960259938060625)*576460752303423488+94903406705546514) 285942833221697 0
def w1021_8 := ww957 17318416 ((68685922311*576460752303423488+574208952489738240)*576460752303423488+0) ((3357082400*576460752303423488+225289986244620806)*576460752303423488+145875266093391972) 4467856506881 0
def w1021_9 := ww957 2164831 (2250700302057599*576460752303423488+540431963874394111) ((17423257658*576460752303423488+16333524002735008)*576460752303423488+261336384043760135) 1073741824 0
def w1021_10 := ww957 2194498 (2250700838928383*576460752303423488+576443168707311616) ((19336794626*576460752303423488+144748816162168868)*576460752303423488+10138049381007936) 1073741888 0
def w1021_11 := ww957 3115074 (4611686017890517119*576460752303423488+540431963874392064) ((30079458307*576460752303423488+289216019841531960)*576460752303423488+15770299037123456) 0 0
def w1021_12 := ww957 9412872 (4611686018427125760*576460752303423488+0) ((47871995029*576460752303423488+330331442331175257)*576460752303423488+97156306567992722) 4466782765056 0
theorem bank1021_89 : Bank.SubRefute [31,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 236768 5 := bucket957 min89
theorem bank1021_90 : Bank.SubRefute [31,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 688821 6 := bucket957 min90
theorem bank1021_91 : Bank.SubRefute [31,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 710325 7 := bucket957 min91
theorem bank1021_92 : Bank.SubRefute [31,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 845625 6 := bucket957 min92
theorem bank1021_93 : Bank.SubRefute [31,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 3145827 4 := bucket957 min93
theorem bank1021_94 : Bank.SubRefute [31,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 5406880 4 := bucket957 min94
theorem bank1021_95 : Bank.SubRefute [31,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 7340256 4 := bucket957 min95
theorem bank1021_96 : Bank.SubRefute [31,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 7340263 5 := bucket957 min96
theorem bank1021_97 : Bank.SubRefute [31,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 24895200 7 := bucket957 min97
def z1021 : Chart := ⟨[31,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416],33554431,(2^154-1),packedGuard 9,packedBInit 11 [(236768,6),(688821,7),(710325,8),(845625,7),(3145827,5),(5406880,5),(7340256,5),(7340263,6),(24895200,8)],[(236768,6),(688821,7),(710325,8),(845625,7),(3145827,5),(5406880,5),(7340256,5),(7340263,6),(24895200,8)]⟩
def n1021_0 : St := ⟨0,9436113504962593,[w1021_0,w1021_1,w1021_2,w1021_3,w1021_4,w1021_5,w1021_6,w1021_7,w1021_8]⟩
def n1021_1 : St := ⟨2164831,9436113504962593,[w1021_9,w1021_1,w1021_2,w1021_3,w1021_4,w1021_6,w1021_7,w1021_8]⟩
set_option maxRecDepth 100000 in
theorem h1021_1 : Safe z1021 10 n1021_1 := node957 (group [Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 726)] (group [Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 23790294),Plan.endp,Plan.endp,(.cut 164000),Plan.endp] (group (ends957 12) done)))
def n1021_2 : St := ⟨2194498,9436113504962593,[w1021_10,w1021_0,w1021_2,w1021_3,w1021_4,w1021_6,w1021_7,w1021_8]⟩
set_option maxRecDepth 100000 in
theorem h1021_2 : Safe z1021 10 n1021_2 := node957 (group [Plan.endp,Plan.endp,(.cut 6297798),Plan.endp,Plan.endp,Plan.endp,Plan.endp] (group [Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 164000),(.cut 165)] (group (ends957 12) done)))
def n1021_3 : St := ⟨3115074,9436113504962593,[w1021_11,w1021_0,w1021_1,w1021_3,w1021_4,w1021_6,w1021_7,w1021_8]⟩
set_option maxRecDepth 100000 in
theorem h1021_3 : Safe z1021 10 n1021_3 := node957 (group (ends957 3) (group [(.cut 165),(.cut 3244128),Plan.endp,Plan.endp,(.cut 19595840),Plan.endp,(.cut 196806),Plan.endp,Plan.endp,Plan.endp] (group [Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 164000),(.cut 165)] (group [Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 656020),Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp] done))))
def n1021_4 : St := ⟨9412872,9436113504962593,[w1021_12,w1021_0,w1021_1,w1021_3,w1021_4,w1021_5,w1021_6,w1021_8]⟩
set_option maxRecDepth 100000 in
theorem h1021_4 : Safe z1021 10 n1021_4 := node957 (group [Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 23069376),Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp] (group [(.cut 16220640),Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp] done))
set_option maxRecDepth 100000 in
theorem h1021_0 : Safe z1021 11 n1021_0 := node957 (group (ends957 2) (group (ends957 3) (one h1021_1 (group (ends957 3) (group (ends957 5) (one h1021_2 (group (ends957 2) (group (ends957 4) (one h1021_3 (group (ends957 2) (one h1021_4 (group (ends957 1) (group [(.cut 23069376),Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 3145827),(.cut 164000),(.cut 165),Plan.endp,Plan.endp] (group [Plan.endp,Plan.endp,Plan.endp,Plan.endp,(.cut 656020),Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp,Plan.endp] done))))))))))))))
set_option maxRecDepth 100000 in
theorem F1021 : Dispatch.Exact 33554431 22658243 11 [31,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] := by
  apply @exactBound z1021 11 (exactRoot z1021)
  · exact h1021_0
  · exact (ball_cons bank1021_89 (ball_cons bank1021_90 (ball_cons bank1021_91 (ball_cons bank1021_92 (ball_cons bank1021_93 (ball_cons bank1021_94 (ball_cons bank1021_95 (ball_cons bank1021_96 (ball_cons bank1021_97 ball_nil)))))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def wholeCuts : List Dispatch.Entry := [.cut ⟨27289626,[31,31744,2164802,8659208],7⟩,.cut ⟨947072,[992,31744,4329604,8659208],7⟩,.cut ⟨28141568,[1015808,32505856,2164802,8659208],7⟩,.cut ⟨28340091,[31,31744,32505856,1082401,2164802,8659208],9⟩,.cut ⟨31488990,[992,31744,32505856,2164802,4329604,8659208],9⟩,.cut ⟨32471040,[31744,1015808,32505856,2164802,4329604,8659208],8⟩,.cut ⟨28340091,[31,992,31744,1082401,2164802,17318416],9⟩,.cut ⟨32472000,[992,31744,32505856,2164802,4329604,17318416],9⟩,.cut ⟨28141594,[31,1015808,32505856,2164802,17318416],8⟩,.cut ⟨32472000,[31744,1015808,32505856,2164802,4329604,17318416],9⟩,.cut ⟨32506879,[992,32505856,1082401,2164802,4329604,17318416],9⟩,.cut ⟨32472000,[992,31744,1015808,32505856,2164802,4329604,17318416],9⟩,.cut ⟨7340263,[31,992,1082401,2164802],7⟩,.cut ⟨710304,[992,31744,1082401,17318416],7⟩,.cut ⟨23812096,[1015808,32505856,2164802,17318416],7⟩,.cut ⟨688821,[31,1015808,1082401,17318416],7⟩,.exact [992,31744,1015808,32505856,1082401,2164802,8659208,17318416],.cut ⟨31389600,[992,31744,1015808,32505856,1082401,8659208,17318416],9⟩,.cut ⟨19923571,[31,992,1082401,17318416],7⟩,.cut ⟨7569632,[992,32505856,1082401,4329604],7⟩,.cut ⟨23812096,[1015808,32505856,4329604,17318416],7⟩,.cut ⟨7340263,[31,32505856,1082401,4329604],7⟩,.cut ⟨7340263,[992,32505856,1082401,4329604],7⟩,.cut ⟨24118007,[31,992,32505856,1082401,4329604,17318416],8⟩,.cut ⟨7340263,[31,992,2164802,4329604],7⟩,.cut ⟨7569632,[992,32505856,2164802,4329604],7⟩,.cut ⟨29224800,[992,1015808,32505856,2164802,8659208,17318416],9⟩,.cut ⟨710325,[31,31744,1015808,4329604,17318416],8⟩,.cut ⟨7340263,[992,32505856,2164802,4329604],7⟩,.exact [31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416],.cut ⟨23790294,[31,992,1015808,2164802,4329604,17318416],8⟩,.cut ⟨32472000,[992,31744,32505856,2164802,4329604,8659208,17318416],9⟩,.cut ⟨32471040,[1015808,32505856,2164802,4329604,8659208,17318416],8⟩,.exact [31,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416],.exact [992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416],.exact [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def wholePlan : Tree.Plan := (.branch (.branch (.bad 0 5) (.branch (.bad 12 2) (.branch (.bad 19 4) (.branch (.bad 1 21) (.branch (.branch (.bad 6 5) (.branch (.bad 0 2) (.branch (.bad 0 3) (.branch (.bad 0 4) (.cut 28))))) (.branch (.branch (.bad 1 2) (.branch (.bad 1 3) (.branch (.bad 1 4) (.cut 22)))) (.branch (.branch (.bad 7 8) (.branch (.bad 7 9) (.cut 16))) (.branch (.branch (.bad 13 14) (.cut 10)) (.branch (.cut 4) (.cut 34)))))))))) (.branch (.branch (.bad 10 5) (.branch (.bad 7 17) (.branch (.bad 6 21) (.branch (.branch (.bad 6 5) (.branch (.bad 0 2) (.branch (.bad 0 3) (.branch (.bad 0 4) (.cut 27))))) (.branch (.branch (.bad 1 2) (.branch (.bad 1 3) (.branch (.bad 1 4) (.cut 21)))) (.branch (.branch (.bad 7 8) (.branch (.bad 7 9) (.cut 15))) (.branch (.branch (.bad 13 14) (.cut 9)) (.branch (.cut 3) (.cut 33))))))))) (.branch (.branch (.bad 12 17) (.branch (.bad 11 21) (.branch (.branch (.bad 6 5) (.branch (.bad 0 2) (.branch (.bad 0 3) (.branch (.bad 0 4) (.cut 26))))) (.branch (.branch (.bad 1 2) (.branch (.bad 1 3) (.branch (.bad 1 4) (.cut 20)))) (.branch (.branch (.bad 7 8) (.branch (.bad 7 9) (.cut 14))) (.branch (.branch (.bad 13 14) (.cut 8)) (.branch (.cut 2) (.cut 32)))))))) (.branch (.branch (.bad 16 21) (.branch (.branch (.bad 6 5) (.branch (.bad 0 2) (.branch (.bad 0 3) (.branch (.bad 0 4) (.cut 25))))) (.branch (.branch (.bad 1 2) (.branch (.bad 1 3) (.branch (.bad 1 4) (.cut 19)))) (.branch (.branch (.bad 7 8) (.branch (.bad 7 9) (.cut 13))) (.branch (.branch (.bad 13 14) (.cut 7)) (.branch (.cut 1) (.cut 31))))))) (.branch (.branch (.branch (.bad 6 5) (.branch (.bad 0 2) (.branch (.bad 0 3) (.branch (.bad 0 4) (.cut 24))))) (.branch (.branch (.bad 1 2) (.branch (.bad 1 3) (.branch (.bad 1 4) (.cut 18)))) (.branch (.branch (.bad 7 8) (.branch (.bad 7 9) (.cut 12))) (.branch (.branch (.bad 13 14) (.cut 6)) (.branch (.cut 0) (.cut 30)))))) (.branch (.branch (.bad 6 5) (.branch (.bad 0 2) (.branch (.bad 0 3) (.branch (.bad 0 4) (.cut 29))))) (.branch (.branch (.bad 1 2) (.branch (.bad 1 3) (.branch (.bad 1 4) (.cut 23)))) (.branch (.branch (.bad 7 8) (.branch (.bad 7 9) (.cut 17))) (.branch (.branch (.bad 13 14) (.cut 11)) (.branch (.cut 5) (.cut 35)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finalFloor : SubRefute CELL_FULL 11 := Dispatch.close (p:=wholePlan) (cs:=wholeCuts) (ball_cons F495 (ball_cons F503 (ball_cons F507 (ball_cons F509 (ball_cons F510 (ball_cons F511 (ball_cons F751 (ball_cons F759 (ball_cons F763 (ball_cons F765 (ball_cons F766 (ball_cons F767 (ball_cons F879 (ball_cons F887 (ball_cons F891 (ball_cons F893 (ball_cons F894 (ball_cons F895 (ball_cons F943 (ball_cons F951 (ball_cons F955 (ball_cons F957 (ball_cons F958 (ball_cons F959 (ball_cons F975 (ball_cons F983 (ball_cons F987 (ball_cons F989 (ball_cons F990 (ball_cons F991 (ball_cons F1007 (ball_cons F1015 (ball_cons F1019 (ball_cons F1021 (ball_cons F1022 (ball_cons F1023 ball_nil)))))))))))))))))))))))))))))))))))) (by decide +kernel) (by decide +kernel)
end Floor708
end PEqualNP.Outside.V_meta_123957__k12_aux
namespace PEqualNP.Outside.V_meta_123957__k12_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 9]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [16, 17]⟩, ⟨.not, [18]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [19, 20]⟩], 21⟩
theorem witnessFan : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem witnessBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  have h : ∀ j : Fin witness.gates.length, ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witness j.val).inputs, i < 10 + j.val := by decide
  intro j hj
  exact h ⟨j, hj⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem attainable : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 12 ∧ PEqualNP.Represents.Represents (fun (i j : Fin 5) => Nat.testBit 22658243 (5*i.val+j.val)) C := by
  refine ⟨witness, witnessFan, witnessBack, by decide, ?_⟩
  decide +kernel
end PEqualNP.Outside.V_meta_123957__k12_aux

theorem PEqualNP.Outside.V_meta_123957__k12 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658243 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658243 (5 * i.val + j.val)) C →
  12 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_123957__k12_aux.attainable, ?_⟩
  intro C hf _ hr
  exact PEqualNP.Outside.V_meta_123957__k12_aux.Floor708.lower PEqualNP.Outside.V_meta_123957__k12_aux.Floor708.finalFloor C hf hr
