import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_127333__k13_aux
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
def NM : ℕ := 64
def CELL_FULL : ℕ := 18446744073709551615
def TARGET_FULL : ℕ := 3675912938462018138
lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]
def allCells : List Nat := List.range 64
def point (p : Nat) : Fin 6 → Bool := fun i => p.testBit i.val
def oneRow (p : Nat) : List Bool := List.ofFn (point p)
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]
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
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 6 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 6).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (3675912938462018138 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (point p)))) = TARGET_FULL := by decide +kernel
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
    (hrep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (3675912938462018138 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 6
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
    apply List.map_congr_left; intro p _; exact hrep (point p)
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 6 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb
theorem lower {K : Nat} (h : SubRefute CELL_FULL K) (C : Circuit) (hf : FanInTwo C)
    (hr : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (3675912938462018138 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) : K+1 ≤ C.size := by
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
def ww957 (tt lo hi a b : Nat) : W := ⟨tt,lo,hi,lo &&& (lo ^^^ hi),lo ^^^ hi,a,b,a ||| b⟩
theorem node333 {c : FrontPlan.Chart} {n : Nat} {s : St} (h : FrontPlan.SafeList c (n+2) ((FrontPlan.childList c (n+2) s).drop 0)) (ng : isGoalW (FrontPlan.tgt c) s.ws = false := by decide +kernel) : FrontPlan.Safe c (n+3) s := FrontPlan.childSafe h ng
abbrev ends333 (n : Nat) := List.replicate n FrontPlan.Plan.endp
end Floor708
namespace Floor708
open FrontPlan
def z3 : Chart := ⟨INP_ALL,13369344,(2^4-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r3 := rootStock957 z3 3
set_option maxRecDepth 100000 in
theorem tR3_0 : SafeList z3 3 (r3.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F3 : Bank.SubRefute INP_ALL 13369344 3 := by
  apply @rootsBound z3 3 r3
  · exact tR3_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z4 : Chart := ⟨INP_ALL,23925373025976320,(2^12-1),packedGuard 0,packedBInit 5 [],[]⟩
abbrev r4 := rootStock957 z4 5
set_option maxRecDepth 100000 in
theorem tR4_0 : SafeList z4 5 (r4.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F4 : Bank.SubRefute INP_ALL 23925373025976320 5 := by
  apply @rootsBound z4 5 r4
  · exact tR4_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z5 : Chart := ⟨INP_ALL,57420895262343168,(2^12-1),packedGuard 0,packedBInit 4 [],[]⟩
abbrev r5 := rootStock957 z5 4
set_option maxRecDepth 100000 in
theorem tR5_0 : SafeList z5 4 (r5.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F5 : Bank.SubRefute INP_ALL 57420895262343168 4 := by
  apply @rootsBound z5 4 r5
  · exact tR5_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z6 : Chart := ⟨INP_ALL,16711680,(2^15-1),packedGuard 0,packedBInit 4 [],[]⟩
abbrev r6 := rootStock957 z6 4
set_option maxRecDepth 100000 in
theorem tR6_0 : SafeList z6 4 (r6.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F6 : Bank.SubRefute INP_ALL 16711680 4 := by
  apply @rootsBound z6 4 r6
  · exact tR6_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z7 : Chart := ⟨INP_ALL,67553994426286080,(2^7-1),packedGuard 0,packedBInit 2 [],[]⟩
abbrev r7 := rootStock957 z7 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F7 : Bank.SubRefute INP_ALL 67553994426286080 2 := by
  apply @rootsBound z7 2 r7
  · exact done (l:=r7) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z8 : Chart := ⟨INP_ALL,4222124651642880,(2^16-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r8 := rootStock957 z8 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F8 : Bank.SubRefute INP_ALL 4222124651642880 3 := by
  apply @rootsBound z8 3 r8
  · exact done (l:=r8) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z9 : Chart := ⟨INP_ALL,14355223815585792,(2^15-1),packedGuard 0,packedBInit 2 [],[]⟩
abbrev r9 := rootStock957 z9 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F9 : Bank.SubRefute INP_ALL 14355223815585792 2 := by
  apply @rootsBound z9 2 r9
  · exact done (l:=r9) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z10 : Chart := ⟨INP_ALL,47850746051952640,(2^15-1),packedGuard 0,packedBInit 2 [],[]⟩
abbrev r10 := rootStock957 z10 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F10 : Bank.SubRefute INP_ALL 47850746051952640 2 := by
  apply @rootsBound z10 2 r10
  · exact done (l:=r10) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z2 : Chart := ⟨INP_ALL,71776119077928960,(2^55-1),packedGuard 8,packedBInit 7 [(13369344,4),(23925373025976320,6),(57420895262343168,5),(16711680,5),(67553994426286080,3),(4222124651642880,4),(14355223815585792,3),(47850746051952640,3)],[(13369344,4),(23925373025976320,6),(57420895262343168,5),(16711680,5),(67553994426286080,3),(4222124651642880,4),(14355223815585792,3),(47850746051952640,3)]⟩
abbrev r2 := rootStock957 z2 7
set_option maxRecDepth 100000 in
theorem tR2_0 : SafeList z2 7 (r2.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F2 : Bank.SubRefute INP_ALL 71776119077928960 7 := by
  apply @rootsBound z2 7 r2
  · exact tR2_0
  · exact (ball_cons F3 (ball_cons F4 (ball_cons F5 (ball_cons F6 (ball_cons F7 (ball_cons F8 (ball_cons F9 (ball_cons F10 ball_nil))))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z12 : Chart := ⟨INP_ALL,204,(2^4-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r12 := rootStock957 z12 3
set_option maxRecDepth 100000 in
theorem tR12_0 : SafeList z12 3 (r12.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F12 : Bank.SubRefute INP_ALL 204 3 := by
  apply @rootsBound z12 3 r12
  · exact tR12_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z13 : Chart := ⟨INP_ALL,51,(2^4-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r13 := rootStock957 z13 3
set_option maxRecDepth 100000 in
theorem tR13_0 : SafeList z13 3 (r13.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F13 : Bank.SubRefute INP_ALL 51 3 := by
  apply @rootsBound z13 3 r13
  · exact tR13_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z14 : Chart := ⟨INP_ALL,51539607564,(2^4-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r14 := rootStock957 z14 3
set_option maxRecDepth 100000 in
theorem tR14_0 : SafeList z14 3 (r14.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F14 : Bank.SubRefute INP_ALL 51539607564 3 := by
  apply @rootsBound z14 3 r14
  · exact tR14_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z15 : Chart := ⟨INP_ALL,876173328588,(2^16-1),packedGuard 0,packedBInit 4 [],[]⟩
abbrev r15 := rootStock957 z15 4
set_option maxRecDepth 100000 in
theorem tR15_0 : SafeList z15 4 (r15.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F15 : Bank.SubRefute INP_ALL 876173328588 4 := by
  apply @rootsBound z15 4 r15
  · exact tR15_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z16 : Chart := ⟨INP_ALL,219043332147,(2^15-1),packedGuard 0,packedBInit 4 [],[]⟩
abbrev r16 := rootStock957 z16 4
set_option maxRecDepth 100000 in
theorem tR16_0 : SafeList z16 4 (r16.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F16 : Bank.SubRefute INP_ALL 219043332147 4 := by
  apply @rootsBound z16 4 r16
  · exact tR16_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z11 : Chart := ⟨INP_ALL,1095216660735,(2^63-1),packedGuard 5,packedBInit 6 [(204,4),(51,4),(51539607564,4),(876173328588,5),(219043332147,5)],[(204,4),(51,4),(51539607564,4),(876173328588,5),(219043332147,5)]⟩
abbrev r11 := rootStock957 z11 6
set_option maxRecDepth 100000 in
theorem tR11_0 : SafeList z11 6 (r11.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F11 : Bank.SubRefute INP_ALL 1095216660735 6 := by
  apply @rootsBound z11 6 r11
  · exact tR11_0
  · exact (ball_cons F12 (ball_cons F13 (ball_cons F14 (ball_cons F15 (ball_cons F16 ball_nil)))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z18 : Chart := ⟨INP_ALL,3377751260921868,(2^15-1),packedGuard 0,packedBInit 4 [],[]⟩
abbrev r18 := rootStock957 z18 4
set_option maxRecDepth 100000 in
theorem tR18_0 : SafeList z18 4 (r18.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F18 : Bank.SubRefute INP_ALL 3377751260921868 4 := by
  apply @rootsBound z18 4 r18
  · exact tR18_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z17 : Chart := ⟨INP_ALL,57421771435671756,(2^60-1),packedGuard 5,packedBInit 6 [(204,4),(13369344,4),(57420895262343168,5),(51539607564,4),(3377751260921868,5)],[(204,4),(13369344,4),(57420895262343168,5),(51539607564,4),(3377751260921868,5)]⟩
abbrev r17 := rootStock957 z17 6
set_option maxRecDepth 100000 in
theorem tR17_0 : SafeList z17 6 (r17.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F17 : Bank.SubRefute INP_ALL 57421771435671756 6 := by
  apply @rootsBound z17 6 r17
  · exact tR17_0
  · exact (ball_cons F12 (ball_cons F3 (ball_cons F5 (ball_cons F14 (ball_cons F18 ball_nil)))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def w19_0 := ww957 19140590478557252 71777214294654720 (21*576460752303423488+192153584101141162) 0 0
def w19_1 := ww957 22518341739479120 72056494543077375 (26*576460752303423488+58776390430937296) 0 0
def w19_2 := ww957 23925373025976320 (31*576460752303423488+504403158282207232) (31*576460752303423488+359440233789193468) 0 0
def w19_3 := ww957 23925738092625920 (31*576460752303423488+576460752286646272) (28*576460752303423488+63297651233317088) 0 0
def z19 : Chart := ⟨INP_ALL,23925738098196565,(2^64-1),packedGuard 0,packedBInit 7 [],[]⟩
abbrev r19 := rootStock957 z19 7
def n19_0 : St := ⟨0,0,[w19_0,w19_1,w19_2,w19_3]⟩
set_option maxRecDepth 100000 in
theorem h19_0 : Safe z19 7 n19_0 := node333 (group (ends333 9) (group (ends333 12) done))
set_option maxRecDepth 100000 in
theorem tR19_0 : SafeList z19 7 (r19.drop 0) := one h19_0 (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F19 : Bank.SubRefute INP_ALL 23925738098196565 7 := by
  apply @rootsBound z19 7 r19
  · exact tR19_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def w1_0 := ww957 47851476196393130 ((((65535*576460752303423488+432345564227567616)*576460752303423488+17592118935552)*576460752303423488+562949953413120)*576460752303423488+68719476735) ((((44003*576460752303423488+96763989439380581)*576460752303423488+214143900543061163)*576460752303423488+511536542040298876)*576460752303423488+228268280793706380) 4398046773248 0
def w1_1 := ww957 57421771435671756 (((549753716743*576460752303423488+576443160117379327)*576460752303423488+576460750155948031)*576460752303423488+558446422513156096) ((((52938*576460752303423488+404643812847769942)*576460752303423488+266465460453321422)*576460752303423488+456444202258356697)*576460752303423488+194695664681827114) 16777216 69793222656
def w1_2 := ww957 67555025218437360 (((549755813880*576460752303423488+255)*576460752303423488+575897802350010367)*576460752303423488+576460683583946752) ((((62323*576460752303423488+137050249160978023)*576460752303423488+350382707027332339)*576460752303423488+259492331109588590)*576460752303423488+233304063258906060) 1073741824 0
def w1_3 := ww957 71776119077928960 ((((65535*576460752303423488+576460202547609600)*576460752303423488+255)*576460752303423488+576460752303415296)*576460752303423488+0) ((((64636*576460752303423488+142136609353994119)*576460752303423488+513146233203847420)*576460752303423488+279778398027259791)*576460752303423488+305997452320961008) 69809995840 4398046511105
def w1_4 := ww957 71777214277877760 ((((65535*576460752303423488+576460752303423487)*576460752303423488+576460752303423232)*576460752303423488+0)*576460752303423488+0) ((((65408*576460752303423488+143834261783310343)*576460752303423488+567471110941966591)*576460752303423488+288792228736802800)*576460752303423488+17979282722913792) 68719476736 0
def w1_5 := ww957 70369817935872250 ((((65535*576460752303423488+432346113983381496)*576460752303423488+17592118935807)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487) ((((64499*576460752303423488+141835342018739815)*576460752303423488+503505678475709691)*576460752303423488+547741399030275966)*576460752303423488+233902199866126284) 0 0
def w1_6 := ww957 71777214289019050 ((((65535*576460752303423488+576460752303423487)*576460752303423488+576460752303423232)*576460752303423488+562949953413120)*576460752303423488+68719476735) ((((65507*576460752303423488+144051965916085351)*576460752303423488+574437643190766847)*576460752303423488+511721260698411004)*576460752303423488+234179277853294476) 0 0
def w1_7 := ww957 57421771422302208 (((549753716743*576460752303423488+576443160117379072)*576460752303423488+0)*576460752303423488+0) ((((52864*576460752303423488+116249608838565894)*576460752303423488+261222969013567694)*576460752303423488+288684476186237392)*576460752303423488+14531201104820736) 68736253952 0
def w1_8 := ww957 71777214293606640 ((((65535*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+575897802350010367)*576460752303423488+576460683583946752) ((((65523*576460752303423488+144087150422392423)*576460752303423488+575563547392593151)*576460752303423488+547750195156852734)*576460752303423488+234183675916582860) 0 0
def w1_9 := ww957 4222189076152335 ((((65535*576460752303423488+576460202547609607)*576460752303423488+576460752303423232)*576460752303423488+562949953413120)*576460752303423488+68719476735) ((((3212*576460752303423488+439410503142445464)*576460752303423488+226078045276091148)*576460752303423488+316968421193834897)*576460752303423488+343156689044517427) 0 1073741824
def w1_10 := ww957 16711935 ((255*576460752303423488+576460752303423487)*576460752303423488+576460752303423487) ((((127*576460752303423488+432626490520113144)*576460752303423488+8989641361456896)*576460752303423488+287668523566620687)*576460752303423488+558481469580509695) 0 68719476736
def z1 : Chart := ⟨INP_ALL,71777214294589695,(2^252-1),packedGuard 8,packedBInit 10 [(71776119077928960,8),(1095216660735,7),(57421771435671756,7),(23925738098196565,8),(219043332147,5),(51539607564,4),(204,4),(23925373025976320,6)],[(71776119077928960,8),(1095216660735,7),(57421771435671756,7),(23925738098196565,8),(219043332147,5),(51539607564,4),(204,4),(23925373025976320,6)]⟩
abbrev r1 := rootStock957 z1 10
def n1_0 : St := ⟨0,151976940021921,[w1_0,w1_1,w1_2,w1_3,w1_4]⟩
def n1_1 : St := ⟨70369817935872250,147577819506849,[w1_5,w1_0,w1_2,w1_1,w1_3,w1_4]⟩
set_option maxRecDepth 100000 in
theorem h1_1 : Safe z1 9 n1_1 := node333 (group (ends333 4) (group (ends333 12) done))
def n1_2 : St := ⟨71777214289019050,147510173771937,[w1_6,w1_0,w1_4,w1_1,w1_2,w1_3]⟩
set_option maxRecDepth 100000 in
theorem h1_2 : Safe z1 9 n1_2 := node333 (group (ends333 7) (group (ends333 8) done))
def n1_3 : St := ⟨57421771422302208,151838393768097,[w1_7,w1_1,w1_4,w1_0,w1_2,w1_3]⟩
set_option maxRecDepth 100000 in
theorem h1_3 : Safe z1 9 n1_3 := node333 (group (ends333 5) (group (ends333 12) done))
def n1_4 : St := ⟨71777214293606640,151907146803361,[w1_8,w1_2,w1_4,w1_0,w1_1,w1_3]⟩
set_option maxRecDepth 100000 in
theorem h1_4 : Safe z1 9 n1_4 := node333 (group (ends333 5) (group (ends333 9) done))
def n1_5 : St := ⟨4222189076152335,151974792538273,[w1_9,w1_2,w1_0,w1_1,w1_3,w1_4]⟩
set_option maxRecDepth 100000 in
theorem h1_5 : Safe z1 9 n1_5 := node333 (group (ends333 8) (group (ends333 12) done))
def n1_6 : St := ⟨16711935,151908220545185,[w1_10,w1_0,w1_1,w1_2,w1_3]⟩
set_option maxRecDepth 100000 in
theorem h1_6 : Safe z1 9 n1_6 := node333 (group (ends333 9) (group (ends333 12) done))
def n1_7 : St := ⟨16711935,151839501068449,[w1_10,w1_4,w1_0,w1_1,w1_2,w1_3]⟩
set_option maxRecDepth 100000 in
theorem h1_7 : Safe z1 9 n1_7 := node333 (group (ends333 11) (group (ends333 12) done))
set_option maxRecDepth 100000 in
theorem h1_0 : Safe z1 10 n1_0 := node333 (group (ends333 1) (one h1_1 (group (ends333 1) (one h1_2 (group (ends333 3) (one h1_3 (group (ends333 3) (one h1_4 (group (ends333 2) (group (ends333 3) (one h1_5 (group (ends333 1) (one h1_6 (one h1_7 done))))))))))))))
set_option maxRecDepth 100000 in
theorem tR1_0 : SafeList z1 10 (r1.drop 0) := one h1_0 (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F1 : Bank.SubRefute INP_ALL 71777214294589695 10 := by
  apply @rootsBound z1 10 r1
  · exact tR1_0
  · exact (ball_cons F2 (ball_cons F11 (ball_cons F17 (ball_cons F19 (ball_cons F16 (ball_cons F14 (ball_cons F12 (ball_cons F4 ball_nil))))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z22 : Chart := ⟨INP_ALL,5787125522518507520,(2^16-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r22 := rootStock957 z22 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F22 : Bank.SubRefute INP_ALL 5787125522518507520 3 := by
  apply @rootsBound z22 3 r22
  · exact done (l:=r22) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z23 : Chart := ⟨INP_ALL,1229764173535182848,(2^16-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r23 := rootStock957 z23 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F23 : Bank.SubRefute INP_ALL 1229764173535182848 3 := by
  apply @rootsBound z23 3 r23
  · exact done (l:=r23) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z24 : Chart := ⟨INP_ALL,6148820866244280320,(2^15-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r24 := rootStock957 z24 3
set_option maxRecDepth 100000 in
theorem tR24_0 : SafeList z24 3 (r24.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F24 : Bank.SubRefute INP_ALL 6148820866244280320 3 := by
  apply @rootsBound z24 3 r24
  · exact tR24_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z25 : Chart := ⟨INP_ALL,6124895494649937920,(2^16-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r25 := rootStock957 z25 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F25 : Bank.SubRefute INP_ALL 6124895494649937920 3 := by
  apply @rootsBound z25 3 r25
  · exact done (l:=r25) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z21 : Chart := ⟨INP_ALL,6148820867675914240,(2^60-1),packedGuard 5,packedBInit 7 [(23925373025976320,6),(5787125522518507520,4),(1229764173535182848,4),(6148820866244280320,4),(6124895494649937920,4)],[(23925373025976320,6),(5787125522518507520,4),(1229764173535182848,4),(6148820866244280320,4),(6124895494649937920,4)]⟩
abbrev r21 := rootStock957 z21 7
set_option maxRecDepth 100000 in
theorem tR21_0 : SafeList z21 7 (r21.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F21 : Bank.SubRefute INP_ALL 6148820867675914240 7 := by
  apply @rootsBound z21 7 r21
  · exact tR21_0
  · exact (ball_cons F4 (ball_cons F22 (ball_cons F23 (ball_cons F24 (ball_cons F25 ball_nil)))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z27 : Chart := ⟨INP_ALL,4278190080,(2^15-1),packedGuard 0,packedBInit 4 [],[]⟩
abbrev r27 := rootStock957 z27 4
set_option maxRecDepth 100000 in
theorem tR27_0 : SafeList z27 4 (r27.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F27 : Bank.SubRefute INP_ALL 4278190080 4 := by
  apply @rootsBound z27 4 r27
  · exact tR27_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z28 : Chart := ⟨INP_ALL,3422552064,(2^4-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r28 := rootStock957 z28 3
set_option maxRecDepth 100000 in
theorem tR28_0 : SafeList z28 3 (r28.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F28 : Bank.SubRefute INP_ALL 3422552064 3 := by
  apply @rootsBound z28 3 r28
  · exact tR28_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z29 : Chart := ⟨INP_ALL,2863267840,(2^15-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r29 := rootStock957 z29 3
set_option maxRecDepth 100000 in
theorem tR29_0 : SafeList z29 3 (r29.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F29 : Bank.SubRefute INP_ALL 2863267840 3 := by
  apply @rootsBound z29 3 r29
  · exact tR29_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z30 : Chart := ⟨INP_ALL,4042260480,(2^16-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r30 := rootStock957 z30 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F30 : Bank.SubRefute INP_ALL 4042260480 3 := by
  apply @rootsBound z30 3 r30
  · exact done (l:=r30) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z31 : Chart := ⟨INP_ALL,3435921408,(2^16-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r31 := rootStock957 z31 3
set_option maxRecDepth 100000 in
theorem tR31_0 : SafeList z31 3 (r31.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F31 : Bank.SubRefute INP_ALL 3435921408 3 := by
  apply @rootsBound z31 3 r31
  · exact tR31_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z32 : Chart := ⟨INP_ALL,858980352,(2^16-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r32 := rootStock957 z32 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F32 : Bank.SubRefute INP_ALL 858980352 3 := by
  apply @rootsBound z32 3 r32
  · exact done (l:=r32) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z26 : Chart := ⟨INP_ALL,4294901760,(2^64-1),packedGuard 8,packedBInit 7 [(4278190080,5),(13369344,4),(3422552064,4),(16711680,5),(2863267840,4),(4042260480,4),(3435921408,4),(858980352,4)],[(4278190080,5),(13369344,4),(3422552064,4),(16711680,5),(2863267840,4),(4042260480,4),(3435921408,4),(858980352,4)]⟩
abbrev r26 := rootStock957 z26 7
set_option maxRecDepth 100000 in
theorem tR26_0 : SafeList z26 7 (r26.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F26 : Bank.SubRefute INP_ALL 4294901760 7 := by
  apply @rootsBound z26 7 r26
  · exact tR26_0
  · exact (ball_cons F27 (ball_cons F3 (ball_cons F28 (ball_cons F6 (ball_cons F29 (ball_cons F30 (ball_cons F31 (ball_cons F32 ball_nil))))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z33 : Chart := ⟨INP_ALL,18374686483949813760,(2^63-1),packedGuard 0,packedBInit 6 [],[]⟩
abbrev r33 := rootStock957 z33 6
set_option maxRecDepth 100000 in
theorem tR33_0 : SafeList z33 6 (r33.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F33 : Bank.SubRefute INP_ALL 18374686483949813760 6 := by
  apply @rootsBound z33 6 r33
  · exact tR33_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z34 : Chart := ⟨INP_ALL,14699749187159851008,(2^12-1),packedGuard 0,packedBInit 4 [],[]⟩
abbrev r34 := rootStock957 z34 4
set_option maxRecDepth 100000 in
theorem tR34_0 : SafeList z34 4 (r34.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F34 : Bank.SubRefute INP_ALL 14699749187159851008 4 := by
  apply @rootsBound z34 4 r34
  · exact tR34_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def w20_0 := ww957 (21*576460752303423488+191965936979935232) ((((65535*576460752303423488+432346113981284359)*576460752303423488+576443160117379327)*576460752303423488+575897804497485823)*576460752303423488+558446422513418239) ((((43686*576460752303423488+96066896408171717)*576460752303423488+191836923544377514)*576460752303423488+374174030385845588)*576460752303423488+444353926278589080) 262145 0
def w20_1 := ww957 (25*576460752303423488+345651274836606976) ((67108608*576460752303423488+2147475456)*576460752303423488+18014398509219840) ((((64756*576460752303423488+430631968818830999)*576460752303423488+521625699223851772)*576460752303423488+551121310667399070)*576460752303423488+342059372254065618) 0 4466765987840
def w20_2 := ww957 (30*576460752303423488+67553998452817920) ((((65535*576460752303423488+576460202547609600)*576460752303423488+67108863)*576460752303423488+576460750155939840)*576460752303423488+18014329790005248) ((((53031*576460752303423488+116616847123145958)*576460752303423488+272974594120129743)*576460752303423488+88275727292799460)*576460752303423488+518980264155888796) 0 0
def w20_3 := ww957 (31*576460752303423488+504403162543685632) ((((65535*576460752303423488+576460752303423480)*576460752303423488+67108863)*576460752303423488+576460752303423487)*576460752303423488+558446353793941504) ((((61496*576460752303423488+135231649991231239)*576460752303423488+292187533595435248)*576460752303423488+126629038199152135)*576460752303423488+16903956248903904) 4399120519168 68736253952
def w20_4 := ww957 (31*576460752303423488+576179277326712832) ((((65535*576460752303423488+576460752303423487)*576460752303423488+576460752236314624)*576460752303423488+0)*576460752303423488+0) ((((65472*576460752303423488+143974999808538631)*576460752303423488+571974727749271807)*576460752303423488+432907966570569720)*576460752303423488+17996874976067328) 4399120252992 0
def w20_5 := ww957 (31*576460752303423488+214483936464207872) ((((65535*576460752303423488+576460752301326343)*576460752303423488+576443160184487935)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487) ((((61351*576460752303423488+134912790402823399)*576460752303423488+281984026766384367)*576460752303423488+376577571972947444)*576460752303423488+521267257065848476) 0 0
def w20_6 := ww957 (31*576460752303423488+576179280189980672) ((((65535*576460752303423488+576460752303423487)*576460752303423488+576460752236314879)*576460752303423488+575897804497485823)*576460752303423488+558446422513418239) ((((65510*576460752303423488+144058563011017927)*576460752303423488+574648750228609279)*576460752303423488+518476685909368828)*576460752303423488+450352884603944856) 0 0
def w20_7 := ww957 (31*576460752303423488+576179281368973312) ((((65535*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460750155939840)*576460752303423488+18014329790005248) ((((65511*576460752303423488+144060762042662119)*576460752303423488+574719119241223423)*576460752303423488+520728494313021436)*576460752303423488+522410753520828316) 0 0
def w20_8 := ww957 1431633920 ((67108608*576460752303423488+562947805937664)*576460752303423488+18014329790005248) ((((25*576460752303423488+432402189292405560)*576460752303423488+1812002074814208)*576460752303423488+57984066394054659)*576460752303423488+126107867699478631) 0 0
def w20_9 := ww957 (24*576460752303423488+54043198762254336) ((67108608*576460752303423488+0)*576460752303423488+18014329790005248) ((((52260*576460752303423488+114921393725473926)*576460752303423488+218720085394624716)*576460752303423488+81513704986909060)*576460752303423488+302595550367395984) 0 0
def w20_10 := ww957 (31*576460752303423488+561824057806028800) ((((65535*576460752303423488+576460752303423480)*576460752303423488+67108863)*576460752303423488+576460752303423487)*576460752303423488+576460752303161344) ((((64764*576460752303423488+430649561071984535)*576460752303423488+522188651324764924)*576460752303423488+569135777896619935)*576460752303423488+342061571285709810) 0 4466782765056
def w20_11 := ww957 (30*576460752303423488+4026531840) ((((65535*576460752303423488+576460202547609600)*576460752303423488+67108863)*576460752303423488+576460750155939840)*576460752303423488+0) ((((49184*576460752303423488+108157172387939334)*576460752303423488+2265002593517760)*576460752303423488+72480082992568324)*576460752303423488+13519646548492416) 4399120519168 0
def w20_12 := ww957 3689292520605548544 ((((65535*576460752303423488+576460752303423487)*576460752303423488+576460752236314879)*576460752303423488+576460750155948031)*576460752303423488+558446353794203647) ((((779*576460752303423488+145828783484592488)*576460752303423488+54835053079571715)*576460752303423488+25339441636024417)*576460752303423488+234401380049357869) 4466765987840 0
def w20_13 := ww957 1085086035472220160 (((549755813887*576460752303423488+576460752236314624)*576460752303423488+2147483647)*576460752303423488+558446422513418239) ((((12504*576460752303423488+459843905180277529)*576460752303423488+303486158183293744)*576460752303423488+488185025010624027)*576460752303423488+57480488147534691) 0 0
def w20_14 := ww957 71776119077928960 ((4611686018360279040*576460752303423488+0)*576460752303423488+18014398509481983) ((((4039*576460752303423488+441229102312192248)*576460752303423488+284273218707988239)*576460752303423488+449831714104271352)*576460752303423488+559556796054519583) 68736253952 4399120519168
def w20_15 := ww957 4294901760 ((67108863*576460752303423488+576460752303423487)*576460752303423488+576460752303423487) ((((63*576460752303423488+432485752494884856)*576460752303423488+4486024554151680)*576460752303423488+143552785732853767)*576460752303423488+558463877327356159) 0 4399120252992
def z20 : Chart := ⟨INP_ALL,18446462603027742720,(2^252-1),packedGuard 8,packedBInit 10 [(6148820867675914240,8),(4294901760,8),(71776119077928960,8),(23925373025976320,6),(18374686483949813760,7),(16711680,5),(14699749187159851008,5),(13369344,4)],[(6148820867675914240,8),(4294901760,8),(71776119077928960,8),(23925373025976320,6),(18374686483949813760,7),(16711680,5),(14699749187159851008,5),(13369344,4)]⟩
abbrev r20 := rootStock957 z20 10
def n20_0 : St := ⟨0,156374970013793,[w20_0,w20_1,w20_2,w20_3,w20_4]⟩
def n20_1 : St := ⟨(31*576460752303423488+214483936464207872),156374969751648,[w20_5,w20_0,w20_2,w20_1,w20_3,w20_4]⟩
set_option maxRecDepth 100000 in
theorem h20_1 : Safe z20 9 n20_1 := node333 (group (ends333 1) (group (ends333 11) (group (ends333 8) done)))
def n20_2 : St := ⟨(31*576460752303423488+576179280189980672),151975849760801,[w20_6,w20_4,w20_1,w20_2,w20_3]⟩
def n20_3 : St := ⟨(31*576460752303423488+576179281368973312),151975849760801,[w20_7,w20_2,w20_6,w20_1,w20_3]⟩
set_option maxRecDepth 100000 in
theorem h20_3 : Safe z20 8 n20_3 := node333 (group (ends333 5) (group (ends333 9) done))
def n20_4 : St := ⟨1431633920,151975849760801,[w20_8,w20_4,w20_1,w20_2,w20_3]⟩
set_option maxRecDepth 100000 in
theorem h20_4 : Safe z20 8 n20_4 := node333 (group (ends333 8) (group (ends333 12) done))
set_option maxRecDepth 100000 in
theorem h20_2 : Safe z20 9 n20_2 := node333 (group (ends333 1) (group (ends333 4) (one h20_3 (one h20_4 (group (ends333 1) done)))))
def n20_5 : St := ⟨(31*576460752303423488+576179280189980672),151975849498656,[w20_6,w20_0,w20_4,w20_1,w20_2,w20_3]⟩
set_option maxRecDepth 100000 in
theorem h20_5 : Safe z20 9 n20_5 := node333 (group (ends333 7) (group (ends333 6) done))
def n20_6 : St := ⟨(24*576460752303423488+54043198762254336),151908204025953,[w20_9,w20_1,w20_2,w20_0,w20_3,w20_4]⟩
set_option maxRecDepth 100000 in
theorem h20_6 : Safe z20 9 n20_6 := node333 (group (ends333 7) (group (ends333 12) (group (ends333 6) done)))
def n20_7 : St := ⟨(31*576460752303423488+561824057806028800),151908187248737,[w20_10,w20_1,w20_0,w20_2,w20_4]⟩
def n20_8 : St := ⟨(31*576460752303423488+576179280189980672),147509066995745,[w20_6,w20_4,w20_10,w20_1,w20_2]⟩
set_option maxRecDepth 100000 in
theorem h20_8 : Safe z20 8 n20_8 := node333 (group (ends333 8) done)
set_option maxRecDepth 100000 in
theorem h20_7 : Safe z20 9 n20_7 := node333 (group (ends333 3) (one h20_8 (group (ends333 3) done)))
def n20_9 : St := ⟨(30*576460752303423488+4026531840),151975849494625,[w20_11,w20_2,w20_0,w20_1,w20_4]⟩
set_option maxRecDepth 100000 in
theorem h20_9 : Safe z20 9 n20_9 := node333 (group (ends333 7) done)
def n20_10 : St := ⟨(31*576460752303423488+576179281368973312),151975849760801,[w20_7,w20_2,w20_4,w20_0,w20_1,w20_3]⟩
set_option maxRecDepth 100000 in
theorem h20_10 : Safe z20 9 n20_10 := node333 (group (ends333 1) (group (ends333 3) (group (ends333 2) (group (ends333 8) done))))
def n20_11 : St := ⟨3689292520605548544,151908204025953,[w20_12,w20_0,w20_2,w20_3,w20_4]⟩
set_option maxRecDepth 100000 in
theorem h20_11 : Safe z20 9 n20_11 := node333 (group (ends333 5) (group (ends333 12) done))
def n20_12 : St := ⟨3689292520605548544,147441438038113,[w20_12,w20_1,w20_0,w20_2,w20_3,w20_4]⟩
set_option maxRecDepth 100000 in
theorem h20_12 : Safe z20 9 n20_12 := node333 (group (ends333 11) (group (ends333 12) done))
def n20_13 : St := ⟨1085086035472220160,156374970013793,[w20_13,w20_0,w20_1,w20_3,w20_4]⟩
set_option maxRecDepth 100000 in
theorem h20_13 : Safe z20 9 n20_13 := node333 (group (ends333 6) (group (ends333 9) (group (ends333 4) done)))
def n20_14 : St := ⟨1085086035472220160,156374970013793,[w20_13,w20_2,w20_0,w20_1,w20_3,w20_4]⟩
set_option maxRecDepth 100000 in
theorem h20_14 : Safe z20 9 n20_14 := node333 (group (ends333 1) (group (ends333 4) (group (ends333 6) (group (ends333 5) (group (ends333 7) (group (ends333 4) (group (ends333 3) (group (ends333 5) done))))))))
def n20_15 : St := ⟨71776119077928960,151907113240673,[w20_14,w20_0,w20_1,w20_2,w20_4]⟩
set_option maxRecDepth 100000 in
theorem h20_15 : Safe z20 9 n20_15 := node333 (group (ends333 4) (group (ends333 10) done))
def n20_16 : St := ⟨4294901760,151975849760801,[w20_15,w20_0,w20_1,w20_2,w20_3]⟩
set_option maxRecDepth 100000 in
theorem h20_16 : Safe z20 9 n20_16 := node333 (group (ends333 3) (group (ends333 12) done))
set_option maxRecDepth 100000 in
theorem h20_0 : Safe z20 10 n20_0 := node333 (group (ends333 1) (one h20_1 (group (ends333 1) (one h20_2 (one h20_5 (one h20_6 (group (ends333 1) (one h20_7 (group (ends333 2) (one h20_9 (group (ends333 1) (one h20_10 (group (ends333 2) (one h20_11 (one h20_12 (one h20_13 (one h20_14 (one h20_15 (one h20_16 done)))))))))))))))))))
set_option maxRecDepth 100000 in
theorem tR20_0 : SafeList z20 10 (r20.drop 0) := one h20_0 (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F20 : Bank.SubRefute INP_ALL 18446462603027742720 10 := by
  apply @rootsBound z20 10 r20
  · exact tR20_0
  · exact (ball_cons F21 (ball_cons F26 (ball_cons F2 (ball_cons F4 (ball_cons F33 (ball_cons F6 (ball_cons F34 (ball_cons F3 ball_nil))))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z36 : Chart := ⟨INP_ALL,65535,(2^63-1),packedGuard 0,packedBInit 6 [],[]⟩
abbrev r36 := rootStock957 z36 6
set_option maxRecDepth 100000 in
theorem tR36_0 : SafeList z36 6 (r36.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F36 : Bank.SubRefute INP_ALL 65535 6 := by
  apply @rootsBound z36 6 r36
  · exact tR36_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z37 : Chart := ⟨INP_ALL,16492674420480,(2^15-1),packedGuard 0,packedBInit 4 [],[]⟩
abbrev r37 := rootStock957 z37 4
set_option maxRecDepth 100000 in
theorem tR37_0 : SafeList z37 4 (r37.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F37 : Bank.SubRefute INP_ALL 16492674420480 4 := by
  apply @rootsBound z37 4 r37
  · exact tR37_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z39 : Chart := ⟨INP_ALL,224300372118528,(2^16-1),packedGuard 0,packedBInit 4 [],[]⟩
abbrev r39 := rootStock957 z39 4
set_option maxRecDepth 100000 in
theorem tR39_0 : SafeList z39 4 (r39.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F39 : Bank.SubRefute INP_ALL 224300372118528 4 := by
  apply @rootsBound z39 4 r39
  · exact tR39_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z40 : Chart := ⟨INP_ALL,65280,(2^15-1),packedGuard 0,packedBInit 4 [],[]⟩
abbrev r40 := rootStock957 z40 4
set_option maxRecDepth 100000 in
theorem tR40_0 : SafeList z40 4 (r40.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F40 : Bank.SubRefute INP_ALL 65280 4 := by
  apply @rootsBound z40 4 r40
  · exact tR40_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z41 : Chart := ⟨INP_ALL,52224,(2^4-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r41 := rootStock957 z41 3
set_option maxRecDepth 100000 in
theorem tR41_0 : SafeList z41 3 (r41.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F41 : Bank.SubRefute INP_ALL 52224 3 := by
  apply @rootsBound z41 3 r41
  · exact tR41_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z42 : Chart := ⟨INP_ALL,13194139536384,(2^4-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r42 := rootStock957 z42 3
set_option maxRecDepth 100000 in
theorem tR42_0 : SafeList z42 3 (r42.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F42 : Bank.SubRefute INP_ALL 13194139536384 3 := by
  apply @rootsBound z42 3 r42
  · exact tR42_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z38 : Chart := ⟨INP_ALL,280375465148160,(2^55-1),packedGuard 5,packedBInit 5 [(224300372118528,5),(65280,5),(52224,4),(13194139536384,4),(16492674420480,5)],[(224300372118528,5),(65280,5),(52224,4),(13194139536384,4),(16492674420480,5)]⟩
abbrev r38 := rootStock957 z38 5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F38 : Bank.SubRefute INP_ALL 280375465148160 5 := by
  apply @rootsBound z38 5 r38
  · exact done (l:=r38) (i:=0)
  · exact (ball_cons F39 (ball_cons F40 (ball_cons F41 (ball_cons F42 (ball_cons F37 ball_nil)))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z35 : Chart := ⟨INP_ALL,281470681808895,(2^240-1),packedGuard 5,packedBInit 8 [(65535,7),(16492674420480,5),(280375465148160,6),(13194139536384,4),(51,4)],[(65535,7),(16492674420480,5),(280375465148160,6),(13194139536384,4),(51,4)]⟩
abbrev r35 := rootStock957 z35 8
set_option maxRecDepth 100000 in
theorem tR35_0 : SafeList z35 8 (r35.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F35 : Bank.SubRefute INP_ALL 281470681808895 8 := by
  apply @rootsBound z35 8 r35
  · exact tR35_0
  · exact (ball_cons F36 (ball_cons F37 (ball_cons F38 (ball_cons F42 (ball_cons F13 ball_nil)))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z45 : Chart := ⟨INP_ALL,255,(2^16-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r45 := rootStock957 z45 3
set_option maxRecDepth 100000 in
theorem tR45_0 : SafeList z45 3 (r45.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F45 : Bank.SubRefute INP_ALL 255 3 := by
  apply @rootsBound z45 3 r45
  · exact tR45_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z46 : Chart := ⟨INP_ALL,3342387,(2^15-1),packedGuard 0,packedBInit 4 [],[]⟩
abbrev r46 := rootStock957 z46 4
set_option maxRecDepth 100000 in
theorem tR46_0 : SafeList z46 4 (r46.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F46 : Bank.SubRefute INP_ALL 3342387 4 := by
  apply @rootsBound z46 4 r46
  · exact tR46_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z44 : Chart := ⟨INP_ALL,16711935,(2^63-1),packedGuard 5,packedBInit 6 [(13369344,4),(51,4),(204,4),(255,4),(3342387,5)],[(13369344,4),(51,4),(204,4),(255,4),(3342387,5)]⟩
abbrev r44 := rootStock957 z44 6
set_option maxRecDepth 100000 in
theorem tR44_0 : SafeList z44 6 (r44.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F44 : Bank.SubRefute INP_ALL 16711935 6 := by
  apply @rootsBound z44 6 r44
  · exact tR44_0
  · exact (ball_cons F3 (ball_cons F13 (ball_cons F12 (ball_cons F45 (ball_cons F46 ball_nil)))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z43 : Chart := ⟨INP_ALL,4294967295,(2^255-1),packedGuard 5,packedBInit 8 [(4294901760,8),(16711935,7),(52224,4),(51,4),(204,4)],[(4294901760,8),(16711935,7),(52224,4),(51,4),(204,4)]⟩
abbrev r43 := rootStock957 z43 8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F43 : Bank.SubRefute INP_ALL 4294967295 8 := by
  apply @rootsBound z43 8 r43
  · exact done (l:=r43) (i:=0)
  · exact (ball_cons F26 (ball_cons F44 (ball_cons F41 (ball_cons F13 (ball_cons F12 ball_nil)))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z49 : Chart := ⟨INP_ALL,5787213825698693120,(2^15-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r49 := rootStock957 z49 3
set_option maxRecDepth 100000 in
theorem tR49_0 : SafeList z49 3 (r49.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F49 : Bank.SubRefute INP_ALL 5787213825698693120 3 := by
  apply @rootsBound z49 3 r49
  · exact tR49_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z50 : Chart := ⟨INP_ALL,5764695485306654720,(2^7-1),packedGuard 0,packedBInit 2 [],[]⟩
abbrev r50 := rootStock957 z50 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F50 : Bank.SubRefute INP_ALL 5764695485306654720 2 := by
  apply @rootsBound z50 2 r50
  · exact done (l:=r50) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z51 : Chart := ⟨INP_ALL,22518341739479120,(2^15-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r51 := rootStock957 z51 3
set_option maxRecDepth 100000 in
theorem tR51_0 : SafeList z51 3 (r51.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F51 : Bank.SubRefute INP_ALL 22518341739479120 3 := by
  apply @rootsBound z51 3 r51
  · exact tR51_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z52 : Chart := ⟨INP_ALL,1347440720,(2^7-1),packedGuard 0,packedBInit 2 [],[]⟩
abbrev r52 := rootStock957 z52 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F52 : Bank.SubRefute INP_ALL 1347440720 2 := by
  apply @rootsBound z52 2 r52
  · exact done (l:=r52) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z48 : Chart := ⟨INP_ALL,5787213827046133840,(2^48-1),packedGuard 5,packedBInit 5 [(5787213825698693120,4),(5787125522518507520,4),(5764695485306654720,3),(22518341739479120,4),(1347440720,3)],[(5787213825698693120,4),(5787125522518507520,4),(5764695485306654720,3),(22518341739479120,4),(1347440720,3)]⟩
abbrev r48 := rootStock957 z48 5
set_option maxRecDepth 100000 in
theorem tR48_0 : SafeList z48 5 (r48.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F48 : Bank.SubRefute INP_ALL 5787213827046133840 5 := by
  apply @rootsBound z48 5 r48
  · exact tR48_0
  · exact (ball_cons F49 (ball_cons F22 (ball_cons F50 (ball_cons F51 (ball_cons F52 ball_nil)))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z47 : Chart := ⟨INP_ALL,6148914691236517205,(2^252-1),packedGuard 8,packedBInit 8 [(23925738098196565,8),(6148820867675914240,8),(23925373025976320,6),(5787213827046133840,6),(1229764173535182848,4),(5787125522518507520,4),(6148820866244280320,4),(6124895494649937920,4)],[(23925738098196565,8),(6148820867675914240,8),(23925373025976320,6),(5787213827046133840,6),(1229764173535182848,4),(5787125522518507520,4),(6148820866244280320,4),(6124895494649937920,4)]⟩
abbrev r47 := rootStock957 z47 8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F47 : Bank.SubRefute INP_ALL 6148914691236517205 8 := by
  apply @rootsBound z47 8 r47
  · exact done (l:=r47) (i:=0)
  · exact (ball_cons F19 (ball_cons F21 (ball_cons F4 (ball_cons F48 (ball_cons F23 (ball_cons F22 (ball_cons F24 (ball_cons F25 ball_nil))))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z53 : Chart := ⟨INP_ALL,18374966859414961920,(2^240-1),packedGuard 0,packedBInit 7 [],[]⟩
abbrev r53 := rootStock957 z53 7
set_option maxRecDepth 100000 in
theorem tR53_0 : SafeList z53 7 (r53.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F53 : Bank.SubRefute INP_ALL 18374966859414961920 7 := by
  apply @rootsBound z53 7 r53
  · exact tR53_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z54 : Chart := ⟨INP_ALL,14699973487531969536,(2^60-1),packedGuard 0,packedBInit 6 [],[]⟩
abbrev r54 := rootStock957 z54 6
set_option maxRecDepth 100000 in
theorem tR54_0 : SafeList z54 6 (r54.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F54 : Bank.SubRefute INP_ALL 14699973487531969536 6 := by
  apply @rootsBound z54 6 r54
  · exact tR54_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z55 : Chart := ⟨INP_ALL,858993459,(2^63-1),packedGuard 0,packedBInit 5 [],[]⟩
abbrev r55 := rootStock957 z55 5
set_option maxRecDepth 100000 in
theorem tR55_0 : SafeList z55 5 (r55.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F55 : Bank.SubRefute INP_ALL 858993459 5 := by
  apply @rootsBound z55 5 r55
  · exact tR55_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z57 : Chart := ⟨INP_ALL,4785147619639313,(2^16-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r57 := rootStock957 z57 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F57 : Bank.SubRefute INP_ALL 4785147619639313 3 := by
  apply @rootsBound z57 3 r57
  · exact done (l:=r57) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z58 : Chart := ⟨INP_ALL,14355442855575552,(2^15-1),packedGuard 0,packedBInit 2 [],[]⟩
abbrev r58 := rootStock957 z58 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F58 : Bank.SubRefute INP_ALL 14355442855575552 2 := by
  apply @rootsBound z58 2 r58
  · exact done (l:=r58) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z56 : Chart := ⟨INP_ALL,14355442858917939,(2^64-1),packedGuard 6,packedBInit 5 [(219043332147,5),(51,4),(3342387,5),(4785147619639313,4),(14355223815585792,3),(14355442855575552,3)],[(219043332147,5),(51,4),(3342387,5),(4785147619639313,4),(14355223815585792,3),(14355442855575552,3)]⟩
abbrev r56 := rootStock957 z56 5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F56 : Bank.SubRefute INP_ALL 14355442858917939 5 := by
  apply @rootsBound z56 5 r56
  · exact done (l:=r56) (i:=0)
  · exact (ball_cons F16 (ball_cons F13 (ball_cons F46 (ball_cons F57 (ball_cons F9 (ball_cons F58 ball_nil))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z59 : Chart := ⟨INP_ALL,13107,(2^15-1),packedGuard 0,packedBInit 4 [],[]⟩
abbrev r59 := rootStock957 z59 4
set_option maxRecDepth 100000 in
theorem tR59_0 : SafeList z59 4 (r59.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F59 : Bank.SubRefute INP_ALL 13107 4 := by
  apply @rootsBound z59 4 r59
  · exact tR59_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z61 : Chart := ⟨INP_ALL,12297641732488560640,(2^15-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r61 := rootStock957 z61 3
set_option maxRecDepth 100000 in
theorem tR61_0 : SafeList z61 3 (r61.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F61 : Bank.SubRefute INP_ALL 12297641732488560640 3 := by
  apply @rootsBound z61 3 r61
  · exact tR61_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z62 : Chart := ⟨INP_ALL,12249790989299875840,(2^15-1),packedGuard 0,packedBInit 2 [],[]⟩
abbrev r62 := rootStock957 z62 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F62 : Bank.SubRefute INP_ALL 12249790989299875840 2 := by
  apply @rootsBound z62 2 r62
  · exact done (l:=r62) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z60 : Chart := ⟨INP_ALL,12297641735351828480,(2^64-1),packedGuard 4,packedBInit 5 [(12297641732488560640,4),(47850746051952640,3),(12249790989299875840,3),(2863267840,4)],[(12297641732488560640,4),(47850746051952640,3),(12249790989299875840,3),(2863267840,4)]⟩
abbrev r60 := rootStock957 z60 5
set_option maxRecDepth 100000 in
theorem tR60_0 : SafeList z60 5 (r60.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F60 : Bank.SubRefute INP_ALL 12297641735351828480 5 := by
  apply @rootsBound z60 5 r60
  · exact tR60_0
  · exact (ball_cons F61 (ball_cons F10 (ball_cons F62 (ball_cons F29 ball_nil))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z63 : Chart := ⟨INP_ALL,14757395258967641292,(2^240-1),packedGuard 0,packedBInit 6 [],[]⟩
abbrev r63 := rootStock957 z63 6
set_option maxRecDepth 100000 in
theorem tR63_1 : SafeList z63 6 (r63.drop 1) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
theorem tR63_0 : SafeList z63 6 (r63.drop 0) := group [Plan.endp] (tR63_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F63 : Bank.SubRefute INP_ALL 14757395258967641292 6 := by
  apply @rootsBound z63 6 r63
  · exact tR63_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z64 : Chart := ⟨INP_ALL,3689348814741910323,(2^220-1),packedGuard 5,packedBInit 6 [(3342387,5),(14355442858917939,6),(858993459,6),(858980352,4),(13107,5)],[(3342387,5),(14355442858917939,6),(858993459,6),(858980352,4),(13107,5)]⟩
abbrev r64 := rootStock957 z64 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F64 : Bank.SubRefute INP_ALL 3689348814741910323 6 := by
  apply @rootsBound z64 6 r64
  · exact done (l:=r64) (i:=0)
  · exact (ball_cons F46 (ball_cons F56 (ball_cons F55 (ball_cons F32 (ball_cons F59 ball_nil)))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z66 : Chart := ⟨INP_ALL,864704322795998208,(2^15-1),packedGuard 0,packedBInit 4 [],[]⟩
abbrev r66 := rootStock957 z66 4
set_option maxRecDepth 100000 in
theorem tR66_0 : SafeList z66 4 (r66.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F66 : Bank.SubRefute INP_ALL 864704322795998208 4 := by
  apply @rootsBound z66 4 r66
  · exact tR66_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z67 : Chart := ⟨INP_ALL,1080880403243335680,(2^15-1),packedGuard 0,packedBInit 2 [],[]⟩
abbrev r67 := rootStock957 z67 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F67 : Bank.SubRefute INP_ALL 1080880403243335680 2 := by
  apply @rootsBound z67 2 r67
  · exact done (l:=r67) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z68 : Chart := ⟨INP_ALL,360293467831665920,(2^15-1),packedGuard 0,packedBInit 2 [],[]⟩
abbrev r68 := rootStock957 z68 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F68 : Bank.SubRefute INP_ALL 360293467831665920 2 := by
  apply @rootsBound z68 2 r68
  · exact done (l:=r68) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z69 : Chart := ⟨INP_ALL,1080863910820577280,(2^16-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r69 := rootStock957 z69 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F69 : Bank.SubRefute INP_ALL 1080863910820577280 3 := by
  apply @rootsBound z69 3 r69
  · exact done (l:=r69) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z65 : Chart := ⟨INP_ALL,1080880403494997760,(2^63-1),packedGuard 6,packedBInit 5 [(13194139536384,4),(16492674420480,5),(864704322795998208,5),(1080880403243335680,3),(360293467831665920,3),(1080863910820577280,4)],[(13194139536384,4),(16492674420480,5),(864704322795998208,5),(1080880403243335680,3),(360293467831665920,3),(1080863910820577280,4)]⟩
abbrev r65 := rootStock957 z65 5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F65 : Bank.SubRefute INP_ALL 1080880403494997760 5 := by
  apply @rootsBound z65 5 r65
  · exact done (l:=r65) (i:=0)
  · exact (ball_cons F42 (ball_cons F37 (ball_cons F66 (ball_cons F67 (ball_cons F68 (ball_cons F69 ball_nil))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z71 : Chart := ⟨INP_ALL,43690,(2^15-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r71 := rootStock957 z71 3
set_option maxRecDepth 100000 in
theorem tR71_0 : SafeList z71 3 (r71.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F71 : Bank.SubRefute INP_ALL 43690 3 := by
  apply @rootsBound z71 3 r71
  · exact tR71_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z72 : Chart := ⟨INP_ALL,187647121162240,(2^15-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r72 := rootStock957 z72 3
set_option maxRecDepth 100000 in
theorem tR72_0 : SafeList z72 3 (r72.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F72 : Bank.SubRefute INP_ALL 187647121162240 3 := by
  apply @rootsBound z72 3 r72
  · exact tR72_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z73 : Chart := ⟨INP_ALL,186916976765440,(2^15-1),packedGuard 0,packedBInit 2 [],[]⟩
abbrev r73 := rootStock957 z73 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F73 : Bank.SubRefute INP_ALL 186916976765440 2 := by
  apply @rootsBound z73 2 r73
  · exact done (l:=r73) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z74 : Chart := ⟨INP_ALL,730144440490,(2^15-1),packedGuard 0,packedBInit 2 [],[]⟩
abbrev r74 := rootStock957 z74 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F74 : Bank.SubRefute INP_ALL 730144440490 2 := by
  apply @rootsBound z74 2 r74
  · exact done (l:=r74) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z70 : Chart := ⟨INP_ALL,187647121205930,(2^64-1),packedGuard 4,packedBInit 5 [(43690,4),(187647121162240,4),(186916976765440,3),(730144440490,3)],[(43690,4),(187647121162240,4),(186916976765440,3),(730144440490,3)]⟩
abbrev r70 := rootStock957 z70 5
set_option maxRecDepth 100000 in
theorem tR70_0 : SafeList z70 5 (r70.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F70 : Bank.SubRefute INP_ALL 187647121205930 5 := by
  apply @rootsBound z70 5 r70
  · exact tR70_0
  · exact (ball_cons F71 (ball_cons F72 (ball_cons F73 (ball_cons F74 ball_nil))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z75 : Chart := ⟨INP_ALL,64424509455,(2^15-1),packedGuard 0,packedBInit 4 [],[]⟩
abbrev r75 := rootStock957 z75 4
set_option maxRecDepth 100000 in
theorem tR75_0 : SafeList z75 4 (r75.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F75 : Bank.SubRefute INP_ALL 64424509455 4 := by
  apply @rootsBound z75 4 r75
  · exact tR75_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z78 : Chart := ⟨INP_ALL,15728880,(2^15-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r78 := rootStock957 z78 3
set_option maxRecDepth 100000 in
theorem tR78_0 : SafeList z78 3 (r78.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F78 : Bank.SubRefute INP_ALL 15728880 3 := by
  apply @rootsBound z78 3 r78
  · exact tR78_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z79 : Chart := ⟨INP_ALL,54044020174749888,(2^15-1),packedGuard 0,packedBInit 2 [],[]⟩
abbrev r79 := rootStock957 z79 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F79 : Bank.SubRefute INP_ALL 54044020174749888 2 := by
  apply @rootsBound z79 2 r79
  · exact done (l:=r79) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z77 : Chart := ⟨INP_ALL,67555025218437360,(2^55-1),packedGuard 4,packedBInit 4 [(22518341739479120,4),(15728880,4),(54044020174749888,3),(67553994426286080,3)],[(22518341739479120,4),(15728880,4),(54044020174749888,3),(67553994426286080,3)]⟩
abbrev r77 := rootStock957 z77 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F77 : Bank.SubRefute INP_ALL 67555025218437360 4 := by
  apply @rootsBound z77 4 r77
  · exact done (l:=r77) (i:=0)
  · exact (ball_cons F51 (ball_cons F78 (ball_cons F79 (ball_cons F7 ball_nil))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z81 : Chart := ⟨INP_ALL,3472328295419215872,(2^15-1),packedGuard 0,packedBInit 2 [],[]⟩
abbrev r81 := rootStock957 z81 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F81 : Bank.SubRefute INP_ALL 3472328295419215872 2 := by
  apply @rootsBound z81 2 r81
  · exact done (l:=r81) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z82 : Chart := ⟨INP_ALL,264913582817280,(2^15-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r82 := rootStock957 z82 3
set_option maxRecDepth 100000 in
theorem tR82_0 : SafeList z82 3 (r82.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F82 : Bank.SubRefute INP_ALL 264913582817280 3 := by
  apply @rootsBound z82 3 r82
  · exact tR82_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z83 : Chart := ⟨INP_ALL,17294086451893370880,(2^15-1),packedGuard 0,packedBInit 2 [],[]⟩
abbrev r83 := rootStock957 z83 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F83 : Bank.SubRefute INP_ALL 17294086451893370880 2 := by
  apply @rootsBound z83 2 r83
  · exact done (l:=r83) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z80 : Chart := ⟨INP_ALL,17361641477096079360,(2^63-1),packedGuard 4,packedBInit 4 [(5787213825698693120,4),(3472328295419215872,3),(264913582817280,4),(17294086451893370880,3)],[(5787213825698693120,4),(3472328295419215872,3),(264913582817280,4),(17294086451893370880,3)]⟩
abbrev r80 := rootStock957 z80 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F80 : Bank.SubRefute INP_ALL 17361641477096079360 4 := by
  apply @rootsBound z80 4 r80
  · exact done (l:=r80) (i:=0)
  · exact (ball_cons F49 (ball_cons F81 (ball_cons F82 (ball_cons F83 ball_nil))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z84 : Chart := ⟨INP_ALL,17361376567555522560,(2^60-1),packedGuard 0,packedBInit 4 [],[]⟩
abbrev r84 := rootStock957 z84 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F84 : Bank.SubRefute INP_ALL 17361376567555522560 4 := by
  apply @rootsBound z84 4 r84
  · exact done (l:=r84) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z76 : Chart := ⟨INP_ALL,17361641481138401520,(2^256-1),packedGuard 5,packedBInit 6 [(67555025218437360,5),(4042260480,4),(5787213827046133840,6),(17361641477096079360,5),(17361376567555522560,5)],[(67555025218437360,5),(4042260480,4),(5787213827046133840,6),(17361641477096079360,5),(17361376567555522560,5)]⟩
abbrev r76 := rootStock957 z76 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F76 : Bank.SubRefute INP_ALL 17361641481138401520 6 := by
  apply @rootsBound z76 6 r76
  · exact done (l:=r76) (i:=0)
  · exact (ball_cons F77 (ball_cons F30 (ball_cons F48 (ball_cons F80 (ball_cons F84 ball_nil)))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z86 : Chart := ⟨INP_ALL,56294136348672,(2^7-1),packedGuard 0,packedBInit 2 [],[]⟩
abbrev r86 := rootStock957 z86 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F86 : Bank.SubRefute INP_ALL 56294136348672 2 := by
  apply @rootsBound z86 2 r86
  · exact done (l:=r86) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z85 : Chart := ⟨INP_ALL,56294136361779,(2^48-1),packedGuard 4,packedBInit 5 [(13107,5),(219043332147,5),(51,4),(56294136348672,3)],[(13107,5),(219043332147,5),(51,4),(56294136348672,3)]⟩
abbrev r85 := rootStock957 z85 5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F85 : Bank.SubRefute INP_ALL 56294136361779 5 := by
  apply @rootsBound z85 5 r85
  · exact done (l:=r85) (i:=0)
  · exact (ball_cons F59 (ball_cons F16 (ball_cons F13 (ball_cons F86 ball_nil))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z88 : Chart := ⟨INP_ALL,61680,(2^15-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r88 := rootStock957 z88 3
set_option maxRecDepth 100000 in
theorem tR88_0 : SafeList z88 3 (r88.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F88 : Bank.SubRefute INP_ALL 61680 3 := by
  apply @rootsBound z88 3 r88
  · exact tR88_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z89 : Chart := ⟨INP_ALL,808464432,(2^15-1),packedGuard 0,packedBInit 2 [],[]⟩
abbrev r89 := rootStock957 z89 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F89 : Bank.SubRefute INP_ALL 808464432 2 := by
  apply @rootsBound z89 2 r89
  · exact done (l:=r89) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z87 : Chart := ⟨INP_ALL,4042322160,(2^63-1),packedGuard 5,packedBInit 5 [(4042260480,4),(15728880,4),(61680,4),(808464432,3),(1347440720,3)],[(4042260480,4),(15728880,4),(61680,4),(808464432,3),(1347440720,3)]⟩
abbrev r87 := rootStock957 z87 5
set_option maxRecDepth 100000 in
theorem tR87_0 : SafeList z87 5 (r87.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F87 : Bank.SubRefute INP_ALL 4042322160 5 := by
  apply @rootsBound z87 5 r87
  · exact tR87_0
  · exact (ball_cons F30 (ball_cons F78 (ball_cons F88 (ball_cons F89 (ball_cons F52 ball_nil)))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z91 : Chart := ⟨INP_ALL,4899991162510656512,(2^16-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r91 := rootStock957 z91 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F91 : Bank.SubRefute INP_ALL 4899991162510656512 3 := by
  apply @rootsBound z91 3 r91
  · exact done (l:=r91) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z90 : Chart := ⟨INP_ALL,6124988953138320640,(2^60-1),packedGuard 4,packedBInit 4 [(6124895494649937920,4),(4899991162510656512,4),(5764695485306654720,3),(360293467831665920,3)],[(6124895494649937920,4),(4899991162510656512,4),(5764695485306654720,3),(360293467831665920,3)]⟩
abbrev r90 := rootStock957 z90 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F90 : Bank.SubRefute INP_ALL 6124988953138320640 4 := by
  apply @rootsBound z90 4 r90
  · exact done (l:=r90) (i:=0)
  · exact (ball_cons F25 (ball_cons F91 (ball_cons F50 (ball_cons F68 ball_nil))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z94 : Chart := ⟨INP_ALL,13245679143948,(2^16-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r94 := rootStock957 z94 3
set_option maxRecDepth 100000 in
theorem tR94_0 : SafeList z94 3 (r94.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F94 : Bank.SubRefute INP_ALL 13245679143948 3 := by
  apply @rootsBound z94 3 r94
  · exact tR94_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z93 : Chart := ⟨INP_ALL,16557098929935,(2^60-1),packedGuard 5,packedBInit 4 [(64424509455,5),(16492674420480,5),(13194139536384,4),(51539607564,4),(13245679143948,4)],[(64424509455,5),(16492674420480,5),(13194139536384,4),(51539607564,4),(13245679143948,4)]⟩
abbrev r93 := rootStock957 z93 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F93 : Bank.SubRefute INP_ALL 16557098929935 4 := by
  apply @rootsBound z93 4 r93
  · exact done (l:=r93) (i:=0)
  · exact (ball_cons F75 (ball_cons F37 (ball_cons F42 (ball_cons F14 (ball_cons F94 ball_nil)))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z92 : Chart := ⟨INP_ALL,1085102592571150095,(2^252-1),packedGuard 5,packedBInit 5 [(64424509455,5),(864704322795998208,5),(16492674420480,5),(3377751260921868,5),(16557098929935,5)],[(64424509455,5),(864704322795998208,5),(16492674420480,5),(3377751260921868,5),(16557098929935,5)]⟩
abbrev r92 := rootStock957 z92 5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F92 : Bank.SubRefute INP_ALL 1085102592571150095 5 := by
  apply @rootsBound z92 5 r92
  · exact done (l:=r92) (i:=0)
  · exact (ball_cons F75 (ball_cons F66 (ball_cons F37 (ball_cons F18 (ball_cons F93 ball_nil)))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z95 : Chart := ⟨INP_ALL,13369548,(2^16-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r95 := rootStock957 z95 3
set_option maxRecDepth 100000 in
theorem tR95_0 : SafeList z95 3 (r95.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F95 : Bank.SubRefute INP_ALL 13369548 3 := by
  apply @rootsBound z95 3 r95
  · exact tR95_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z96 : Chart := ⟨INP_ALL,6148914689804861440,(2^55-1),packedGuard 0,packedBInit 4 [],[]⟩
abbrev r96 := rootStock957 z96 4
set_option maxRecDepth 100000 in
theorem tR96_0 : SafeList z96 4 (r96.drop 0) := group [Plan.endp] (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F96 : Bank.SubRefute INP_ALL 6148914689804861440 4 := by
  apply @rootsBound z96 4 r96
  · exact tR96_0
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z98 : Chart := ⟨INP_ALL,1407396358717445,(2^15-1),packedGuard 0,packedBInit 2 [],[]⟩
abbrev r98 := rootStock957 z98 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F98 : Bank.SubRefute INP_ALL 1407396358717445 2 := by
  apply @rootsBound z98 2 r98
  · exact done (l:=r98) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z99 : Chart := ⟨INP_ALL,4222189075169280,(2^15-1),packedGuard 0,packedBInit 2 [],[]⟩
abbrev r99 := rootStock957 z99 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F99 : Bank.SubRefute INP_ALL 4222189075169280 2 := by
  apply @rootsBound z99 2 r99
  · exact done (l:=r99) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z97 : Chart := ⟨INP_ALL,4222189076152335,(2^63-1),packedGuard 6,packedBInit 5 [(64424509455,5),(3377751260921868,5),(51539607564,4),(4222124651642880,4),(1407396358717445,3),(4222189075169280,3)],[(64424509455,5),(3377751260921868,5),(51539607564,4),(4222124651642880,4),(1407396358717445,3),(4222189075169280,3)]⟩
abbrev r97 := rootStock957 z97 5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F97 : Bank.SubRefute INP_ALL 4222189076152335 5 := by
  apply @rootsBound z97 5 r97
  · exact done (l:=r97) (i:=0)
  · exact (ball_cons F75 (ball_cons F18 (ball_cons F14 (ball_cons F8 (ball_cons F98 (ball_cons F99 ball_nil))))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z100 : Chart := ⟨INP_ALL,14757170082422194176,(2^48-1),packedGuard 5,packedBInit 4 [(3435921408,4),(57420895262343168,5),(13369344,4),(3422552064,4),(14699749187159851008,5)],[(3435921408,4),(57420895262343168,5),(13369344,4),(3422552064,4),(14699749187159851008,5)]⟩
abbrev r100 := rootStock957 z100 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F100 : Bank.SubRefute INP_ALL 14757170082422194176 4 := by
  apply @rootsBound z100 4 r100
  · exact done (l:=r100) (i:=0)
  · exact (ball_cons F31 (ball_cons F5 (ball_cons F3 (ball_cons F28 (ball_cons F34 ball_nil)))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z101 : Chart := ⟨INP_ALL,19140590478557252,(2^16-1),packedGuard 0,packedBInit 3 [],[]⟩
abbrev r101 := rootStock957 z101 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F101 : Bank.SubRefute INP_ALL 19140590478557252 3 := by
  apply @rootsBound z101 3 r101
  · exact done (l:=r101) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z103 : Chart := ⟨INP_ALL,1095216660480,(2^15-1),packedGuard 0,packedBInit 2 [],[]⟩
abbrev r103 := rootStock957 z103 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F103 : Bank.SubRefute INP_ALL 1095216660480 2 := by
  apply @rootsBound z103 2 r103
  · exact done (l:=r103) (i:=0)
  · exact ball_nil
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def z102 : Chart := ⟨INP_ALL,281470681743360,(2^55-1),packedGuard 4,packedBInit 4 [(187647121162240,4),(264913582817280,4),(1095216660480,3),(56294136348672,3)],[(187647121162240,4),(264913582817280,4),(1095216660480,3),(56294136348672,3)]⟩
abbrev r102 := rootStock957 z102 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F102 : Bank.SubRefute INP_ALL 281470681743360 4 := by
  apply @rootsBound z102 4 r102
  · exact done (l:=r102) (i:=0)
  · exact (ball_cons F72 (ball_cons F82 (ball_cons F103 (ball_cons F86 ball_nil))))
  all_goals decide +kernel
end Floor708
namespace Floor708
open FrontPlan
def w0_0 := ww957 (21*576460752303423488+192153584101141162) (((((((((((((((((131071*576460752303423488+576390383559311359)*576460752303423488+576425567931367423)*576460752303423488+576443160117379072)*576460752303423488+8796093014016)*576460752303423488+4095)*576460752303423488+576458553280167936)*576460752303423488+0)*576460752303423488+549755813376)*576460752303423488+255)*576460752303423488+576460614864470143)*576460752303423488+576460752303423424)*576460752303423488+34359738367)*576460752303423488+576460735123554319)*576460752303423488+576460743713488903)*576460752303423488+576460752303423484)*576460752303423488+1)*576460752303423488+576460752303423487) (((((((((((((((((87422*576460752303423488+221567741206506175)*576460752303423488+110783870603253087)*576460752303423488+343622311453338287)*576460752303423488+460041531878380887)*576460752303423488+518251142090902187)*576460752303423488+547355947197162837)*576460752303423488+561908349750293162)*576460752303423488+569184551026858325)*576460752303423488+284592275513429162)*576460752303423488+430526513908426325)*576460752303423488+215263256954213162)*576460752303423488+395862004628818325)*576460752303423488+197931002314409162)*576460752303423488+387195877308916325)*576460752303423488+193597938654458162)*576460752303423488+385029345478940825)*576460752303423488+192514672739470412) (((((((128*576460752303423488+4467839729664)*576460752303423488+2199023257600)*576460752303423488+1116691496960)*576460752303423488+0)*576460752303423488+1048576)*576460752303423488+128)*576460752303423488+69793480704) ((((((1153202979583819776*576460752303423488+0)*576460752303423488+0)*576460752303423488+32768)*576460752303423488+16384)*576460752303423488+0)*576460752303423488+0)
def w0_1 := ww957 (25*576460752303423488+345876451382054092) ((((((((((((((16383*576460752303423488+576451956210401280)*576460752303423488+4398046507008)*576460752303423488+2047)*576460752303423488+576459652791796735)*576460752303423488+576460202547609600)*576460752303423488+274877906688)*576460752303423488+127)*576460752303423488+576460683583946815)*576460752303423488+576460752303423456)*576460752303423488+17179869168)*576460752303423488+7)*576460752303423488+576460748008456195)*576460752303423488+576460750155939841)*576460752303423488+576460751229681664) (((((((((((((((((129527*576460752303423488+169658212904795387)*576460752303423488+373059482604109437)*576460752303423488+474760117453766462)*576460752303423488+525610434878594975)*576460752303423488+262805217439297487)*576460752303423488+419632984871360487)*576460752303423488+498046868587391987)*576460752303423488+537253810445407737)*576460752303423488+556857281374415612)*576460752303423488+566659016838919550)*576460752303423488+283329508419459775)*576460752303423488+141664754209729887)*576460752303423488+359062753256576687)*576460752303423488+467761752780000087)*576460752303423488+522111252541711787)*576460752303423488+549286002422567637)*576460752303423488+562873377362995562) (((((140737488355328*576460752303423488+1099511627776)*576460752303423488+144115188075855880)*576460752303423488+279172874500)*576460752303423488+8796093022208)*576460752303423488+0) (((((((128*576460752303423488+68736254016)*576460752303423488+34904997920)*576460752303423488+288300745168519184)*576460752303423488+35192962023936)*576460752303423488+72057594105036800)*576460752303423488+562952100904962)*576460752303423488+0)
def w0_2 := ww957 (30*576460752303423488+67818912035696880) (((((((((((((((((131071*576460752303423488+576460752303357952)*576460752303423488+0)*576460752303423488+16383)*576460752303423488+576460752303423487)*576460752303423488+576456354256912384)*576460752303423488+2047)*576460752303423488+576460752303422464)*576460752303423488+0)*576460752303423488+274877906943)*576460752303423488+576460752303423360)*576460752303423488+63)*576460752303423488+576460717943685120)*576460752303423488+17179869183)*576460752303423488+576460752303423480)*576460752303423488+3)*576460752303423488+576460752303423486)*576460752303423488+0) (((((((((((((((((106074*576460752303423488+257606551975284525)*576460752303423488+128803275987642262)*576460752303423488+352632014145532875)*576460752303423488+176316007072766437)*576460752303423488+376388379688094962)*576460752303423488+476424565995759225)*576460752303423488+238212282997879612)*576460752303423488+407336517650651550)*576460752303423488+203668258825325775)*576460752303423488+101834129412662887)*576460752303423488+339147440858043187)*576460752303423488+457804096580733337)*576460752303423488+517132424442078412)*576460752303423488+546796588372750950)*576460752303423488+273398294186375475)*576460752303423488+136699147093187737)*576460752303423488+356579949698305612) ((((((65*576460752303423488+9007199254740992)*576460752303423488+292804344523259904)*576460752303423488+35193096241152)*576460752303423488+1125899906842624)*576460752303423488+36028797018963968)*576460752303423488+0) ((((((18018797629739008*576460752303423488+0)*576460752303423488+1024)*576460752303423488+2251799813685248)*576460752303423488+1048576)*576460752303423488+0)*576460752303423488+0)
def w0_3 := ww957 (31*576460752303423488+504683538008833792) (((((((((((((((((131071*576460752303423488+576460752303423487)*576460752303423488+576460752303390720)*576460752303423488+16383)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303421440)*576460752303423488+0)*576460752303423488+0)*576460752303423488+274877906943)*576460752303423488+576460752303423487)*576460752303423488+576460752303423424)*576460752303423488+0)*576460752303423488+17179869183)*576460752303423488+576460752303423487)*576460752303423488+576460752303423484)*576460752303423488+0)*576460752303423488+0) (((((((((((((((((122979*576460752303423488+296177699623333937)*576460752303423488+436319225963378712)*576460752303423488+506389989133401100)*576460752303423488+253194994566700550)*576460752303423488+126597497283350275)*576460752303423488+63298748641675137)*576460752303423488+319879750472549312)*576460752303423488+448170251387986400)*576460752303423488+224085125693993200)*576460752303423488+112042562846996600)*576460752303423488+56021281423498300)*576460752303423488+28010640711749150)*576460752303423488+14005320355874575)*576460752303423488+7002660177937287)*576460752303423488+291731706240680387)*576460752303423488+434096229272051937)*576460752303423488+505278490787737712) (((((((128*576460752303423488+18014398509481984)*576460752303423488+9147971639836672)*576460752303423488+70368744177680)*576460752303423488+35184506307080)*576460752303423488+72075190518939652)*576460752303423488+137439477890)*576460752303423488+281474976972801) ((((((68719476736*576460752303423488+32)*576460752303423488+288230393604276224)*576460752303423488+558347845632)*576460752303423488+1125899906842624)*576460752303423488+36591749153431552)*576460752303423488+0)
def w0_4 := ww957 (31*576460752303423488+576179281621614592) (((((((((((((((((131071*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303407104)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+274877906943)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460735123554304)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0) (((((((((((((((((130947*576460752303423488+567523855212543937)*576460752303423488+571992303757983712)*576460752303423488+574226528030703600)*576460752303423488+287113264015351800)*576460752303423488+143556632007675900)*576460752303423488+71778316003837950)*576460752303423488+35889158001918975)*576460752303423488+17944579000959487)*576460752303423488+297202665652191487)*576460752303423488+436831708977807487)*576460752303423488+506646230640615487)*576460752303423488+541553491472019487)*576460752303423488+559007121887721487)*576460752303423488+567733937095572487)*576460752303423488+572097344699497987)*576460752303423488+574279048501460737)*576460752303423488+575369900402442112) (((((((8192*576460752303423488+281474976710721)*576460752303423488+140738025357344)*576460752303423488+288230376155906048)*576460752303423488+144150922340106248)*576460752303423488+72057594037928192)*576460752303423488+36028797019488256)*576460752303423488+18014398509486080) ((((((1152921505697628160*576460752303423488+8390656)*576460752303423488+1099780128784)*576460752303423488+512)*576460752303423488+17592186060800)*576460752303423488+562949986975872)*576460752303423488+285941742698560)
def w0_5 := ww957 (31*576460752303423488+576460748008456192) (((((((((((((((((131071*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460477425516544)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0) (((((((((((((((((131068*576460752303423488+70366596759550)*576460752303423488+35183298379775)*576460752303423488+17591649189887)*576460752303423488+288239171976306687)*576460752303423488+432349962139865087)*576460752303423488+504405357221644287)*576460752303423488+540433054762533887)*576460752303423488+558446903532978687)*576460752303423488+567453827918201087)*576460752303423488+571957290110812287)*576460752303423488+574209021207117887)*576460752303423488+575334886755270687)*576460752303423488+575897819529347087)*576460752303423488+576179285916385287)*576460752303423488+576320019109904387)*576460752303423488+576390385706663937)*576460752303423488+576425569005043712) ((((((281474976972800*576460752303423488+140771856613376)*576460752303423488+272696336)*576460752303423488+2097152)*576460752303423488+72075190518939904)*576460752303423488+8933531975680)*576460752303423488+18018796572770304) (((((((8194*576460752303423488+4398046515200)*576460752303423488+2199023257600)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)
def w0_6 := ww957 9838263505978427528 (((((((127*576460752303423488+576460683583946752)*576460752303423488+34359738336)*576460752303423488+0)*576460752303423488+7)*576460752303423488+576460748008456192)*576460752303423488+1)*576460752303423488+576460751229681664) (((((((((((((((((86390*576460752303423488+149228118073714875)*576460752303423488+74614059036857437)*576460752303423488+325537405670140462)*576460752303423488+450999078986781975)*576460752303423488+225499539493390987)*576460752303423488+400980145898407237)*576460752303423488+488720449100915362)*576460752303423488+532590600702169425)*576460752303423488+266295300351084712)*576460752303423488+421378026327254100)*576460752303423488+210689013163627050)*576460752303423488+105344506581813525)*576460752303423488+52672253290906762)*576460752303423488+314566502797165125)*576460752303423488+157283251398582562)*576460752303423488+366872001851003025)*576460752303423488+183436000925501512) (((((((128*576460752303423488+4467839729664)*576460752303423488+142936511612928)*576460752303423488+1116691496960)*576460752303423488+144115188075855880)*576460752303423488+279173923076)*576460752303423488+8796093022336)*576460752303423488+69793480704) 0
def w0_7 := ww957 (29*576460752303423488+499599318662967022) (((((((((((((((((131071*576460752303423488+576390383559311359)*576460752303423488+576425567931367423)*576460752303423488+576443160117395455)*576460752303423488+576460752303415296)*576460752303423488+4398046511103)*576460752303423488+576458553280169983)*576460752303423488+576459652791796735)*576460752303423488+576460752303422976)*576460752303423488+274877906943)*576460752303423488+576460614864470143)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460743713488903)*576460752303423488+576460752303423487)*576460752303423488+576460750155939841)*576460752303423488+576460752303423487) (((((((((((((((((130559*576460752303423488+241997836037586687)*576460752303423488+409229294170505087)*576460752303423488+492845023236964287)*576460752303423488+534652887770193887)*576460752303423488+555556820036808687)*576460752303423488+566008786170116087)*576460752303423488+571234769236769787)*576460752303423488+573847760770096637)*576460752303423488+575154256536760062)*576460752303423488+575807504420091775)*576460752303423488+287903752210045887)*576460752303423488+432182252256734687)*576460752303423488+504321502280079087)*576460752303423488+540391127291751287)*576460752303423488+558425939797587387)*576460752303423488+567443346050505437)*576460752303423488+571952049176964462) ((((1099511627776*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0) (((((((130*576460752303423488+281543713226816)*576460752303423488+34904997920)*576460752303423488+288300745168519184)*576460752303423488+35192962056704)*576460752303423488+72057594105053184)*576460752303423488+562952100904962)*576460752303423488+0)
def w0_8 := ww957 (20*576460752303423488+45212608023797920) (((((((((((((((((131071*576460752303423488+576390383559245824)*576460752303423488+0)*576460752303423488+0)*576460752303423488+8796093014016)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+255)*576460752303423488+576460614864470016)*576460752303423488+0)*576460752303423488+0)*576460752303423488+15)*576460752303423488+576460743713488896)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0) (((((((((((((((((70746*576460752303423488+221558788347169325)*576460752303423488+110779394173584662)*576460752303423488+343620073238504075)*576460752303423488+171810036619252037)*576460752303423488+374135394461337762)*576460752303423488+475298073382380625)*576460752303423488+237649036691190312)*576460752303423488+407054894497306900)*576460752303423488+203527447248653450)*576460752303423488+101763723624326725)*576460752303423488+50881861812163362)*576460752303423488+313671307057793425)*576460752303423488+156835653528896712)*576460752303423488+366648202916160100)*576460752303423488+183324101458080050)*576460752303423488+91662050729040025)*576460752303423488+45831025364520012) (((((((128*576460752303423488+4467839729729)*576460752303423488+9009398277998592)*576460752303423488+292805461214756864)*576460752303423488+35193096241152)*576460752303423488+1125899907891200)*576460752303423488+36028797018964096)*576460752303423488+69793480704) 0
def w0_9 := ww957 (31*576460752303423488+576460750703337632) (((((((((((((((((131071*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460477425516799)*576460752303423488+576460614864470016)*576460752303423488+0)*576460752303423488+0)*576460752303423488+15)*576460752303423488+576460743713488896)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0) (((((((((((((((((131070*576460752303423488+221591174548094975)*576460752303423488+110795587274047487)*576460752303423488+343628169788735487)*576460752303423488+460044461046079487)*576460752303423488+518252606674751487)*576460752303423488+547356679489087487)*576460752303423488+561908715896255487)*576460752303423488+569184734099839487)*576460752303423488+572822743201631487)*576460752303423488+574641747752527487)*576460752303423488+575551250027975487)*576460752303423488+576006001165699487)*576460752303423488+576233376734561487)*576460752303423488+576347064518992487)*576460752303423488+576403908411207987)*576460752303423488+576432330357315737)*576460752303423488+576446541330369612) 0 (((((((8194*576460752303423488+4398046515200)*576460752303423488+2199023257600)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)
def w0_10 := ww957 (31*576460752303423488+562105309444505548) (((((((((((((((((131071*576460752303423488+576460752303423487)*576460752303423488+576460752303390720)*576460752303423488+16383)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576459652791796735)*576460752303423488+576460202547609600)*576460752303423488+274877906943)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423456)*576460752303423488+17179869183)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460750155939841)*576460752303423488+576460751229681664) (((((((((((((((((129527*576460752303423488+459014489232833787)*576460752303423488+517737620768128637)*576460752303423488+547099186535776062)*576460752303423488+561779969419599775)*576460752303423488+280889984709799887)*576460752303423488+428675368506611687)*576460752303423488+502568060405017587)*576460752303423488+539514406354220537)*576460752303423488+557987579328822012)*576460752303423488+567224165816122750)*576460752303423488+283612082908061375)*576460752303423488+141806041454030687)*576460752303423488+359133396878727087)*576460752303423488+467797074591075287)*576460752303423488+522128913447249387)*576460752303423488+549294832875336437)*576460752303423488+562877792589379962) (((((140737488355328*576460752303423488+0)*576460752303423488+8)*576460752303423488+4294967300)*576460752303423488+0)*576460752303423488+0) (((((((128*576460752303423488+68736254016)*576460752303423488+34904997920)*576460752303423488+288300762348453904)*576460752303423488+35742719934976)*576460752303423488+73183494011879424)*576460752303423488+36591749153431554)*576460752303423488+0)
def w0_11 := ww957 (31*576460752303423488+214759888113040122) (((((((((((((((((131071*576460752303423488+576460752303423487)*576460752303423488+576425567931367423)*576460752303423488+576443160117395455)*576460752303423488+576460752303423487)*576460752303423488+576456354256916479)*576460752303423488+576458553280169983)*576460752303423488+576460752303422464)*576460752303423488+549755813376)*576460752303423488+274877906943)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487) (((((((((((((((((122750*576460752303423488+257615504834621375)*576460752303423488+128807752417310687)*576460752303423488+352634252360367087)*576460752303423488+464547502331895287)*576460752303423488+520504127317659387)*576460752303423488+548482439810541437)*576460752303423488+562471596056982462)*576460752303423488+569466174180202975)*576460752303423488+284733087090101487)*576460752303423488+430596919696762487)*576460752303423488+503528836000092987)*576460752303423488+539994794151758237)*576460752303423488+558227773227590862)*576460752303423488+567344262765507175)*576460752303423488+283672131382753587)*576460752303423488+430066441843088537)*576460752303423488+503263597073256012) 0 ((((((1171221777213558784*576460752303423488+0)*576460752303423488+1024)*576460752303423488+2251799813718016)*576460752303423488+1064960)*576460752303423488+0)*576460752303423488+0)
def w0_12 := ww957 (25*576460752303423488+56515760029747400) ((((((((((((((16383*576460752303423488+576451956210401280)*576460752303423488+0)*576460752303423488+2047)*576460752303423488+576459652791795712)*576460752303423488+0)*576460752303423488+274877906688)*576460752303423488+127)*576460752303423488+576460683583946815)*576460752303423488+576460752303423456)*576460752303423488+17179869168)*576460752303423488+7)*576460752303423488+576460748008456195)*576460752303423488+576460750155939841)*576460752303423488+576460751229681664) (((((((((((((((((121206*576460752303423488+149246809771404475)*576460752303423488+74623404885702237)*576460752303423488+325542078594562862)*576460752303423488+451001415448993175)*576460752303423488+225500707724496587)*576460752303423488+400980730013960037)*576460752303423488+488720741158691762)*576460752303423488+532590746731057625)*576460752303423488+266295373365528812)*576460752303423488+421378062834476150)*576460752303423488+210689031417238075)*576460752303423488+105344515708619037)*576460752303423488+340902634006021262)*576460752303423488+458681693154722375)*576460752303423488+229340846577361187)*576460752303423488+402900799440392337)*576460752303423488+489680775871907912) (((((140737488355328*576460752303423488+1099511627776)*576460752303423488+144115188075855880)*576460752303423488+279172874500)*576460752303423488+8796093022208)*576460752303423488+0) 0
def w0_13 := ww957 (31*576460752303423488+576460752219208442) (((((((((((((((((131071*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487) (((((((((((((((((131070*576460752303423488+257619971600613375)*576460752303423488+128809985800306687)*576460752303423488+352635369051865087)*576460752303423488+464548060677644287)*576460752303423488+520504406490533887)*576460752303423488+548482579396978687)*576460752303423488+562471665850201087)*576460752303423488+569466209076812287)*576460752303423488+572963480690117887)*576460752303423488+574712116496770687)*576460752303423488+575586434400097087)*576460752303423488+576023593351760287)*576460752303423488+576242172827591887)*576460752303423488+576351462565507687)*576460752303423488+576406107434465587)*576460752303423488+576433429868944537)*576460752303423488+576447091086184012) 0 (((((((8194*576460752303423488+18300272606711808)*576460752303423488+2199023257600)*576460752303423488+1024)*576460752303423488+2251799813718016)*576460752303423488+1064960)*576460752303423488+0)*576460752303423488+0)
def w0_14 := ww957 361700864190383365 (((((((((((((((35184372056064*576460752303423488+17592186028032)*576460752303423488+0)*576460752303423488+4398046507008)*576460752303423488+2199023253504)*576460752303423488+1023)*576460752303423488+576460202547610111)*576460752303423488+576460477425516544)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0) (((((((((((((((((8321*576460752303423488+318845247468802112)*576460752303423488+447652999886112800)*576460752303423488+223826499943056400)*576460752303423488+111913249971528200)*576460752303423488+55956624985764100)*576460752303423488+27978312492882050)*576460752303423488+13989156246441025)*576460752303423488+6994578123220512)*576460752303423488+291727665213322000)*576460752303423488+145863832606661000)*576460752303423488+72931916303330500)*576460752303423488+36465958151665250)*576460752303423488+18232979075832625)*576460752303423488+9116489537916312)*576460752303423488+292788620920669900)*576460752303423488+146394310460334950)*576460752303423488+73197155230167475) ((((((1171221777213558784*576460752303423488+0)*576460752303423488+1024)*576460752303423488+2251799813718016)*576460752303423488+1064960)*576460752303423488+0)*576460752303423488+0) 0
def w0_15 := ww957 (31*576460752303423488+576460750871767722) (((((((((((((((((131071*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460477425516799)*576460752303423488+576460614864470143)*576460752303423488+576460752303423424)*576460752303423488+34359738367)*576460752303423488+576460735123554319)*576460752303423488+576460743713488903)*576460752303423488+576460752303423484)*576460752303423488+1)*576460752303423488+576460752303423487) (((((((((((((((((131070*576460752303423488+221591174548094975)*576460752303423488+110795587274047487)*576460752303423488+343628169788735487)*576460752303423488+460044461046079487)*576460752303423488+518252606674751487)*576460752303423488+547356679489087487)*576460752303423488+561908715896255487)*576460752303423488+569184734099839487)*576460752303423488+572822743201631487)*576460752303423488+574641747752527487)*576460752303423488+575551250027975487)*576460752303423488+576006001165699487)*576460752303423488+576233376734561487)*576460752303423488+576347064518992487)*576460752303423488+576403908411207987)*576460752303423488+576432330357315737)*576460752303423488+576446541330369612) 0 (((((((8194*576460752303423488+285873023488000)*576460752303423488+2199023257600)*576460752303423488+0)*576460752303423488+32768)*576460752303423488+16384)*576460752303423488+0)*576460752303423488+0)
def w0_16 := ww957 (25*576460752303423488+345876450236729480) ((((((((((((((16383*576460752303423488+576451956210401280)*576460752303423488+4398046507008)*576460752303423488+2047)*576460752303423488+576459652791796735)*576460752303423488+576460202547609600)*576460752303423488+0)*576460752303423488+127)*576460752303423488+576460683583946752)*576460752303423488+34359738336)*576460752303423488+0)*576460752303423488+7)*576460752303423488+576460748008456192)*576460752303423488+1)*576460752303423488+576460751229681664) (((((((((((((((((129526*576460752303423488+149251276537396475)*576460752303423488+74625638268698237)*576460752303423488+325543195286060862)*576460752303423488+451001973794742175)*576460752303423488+225500986897371087)*576460752303423488+400980869600397287)*576460752303423488+488720810951910387)*576460752303423488+532590781627666937)*576460752303423488+554525766965545212)*576460752303423488+565493259634484350)*576460752303423488+282746629817242175)*576460752303423488+141373314908621087)*576460752303423488+358917033606022287)*576460752303423488+467688892954722887)*576460752303423488+522074822629073187)*576460752303423488+549267787466248337)*576460752303423488+562864269884835912) (((((140737488355328*576460752303423488+1099511627776)*576460752303423488+144115188075855880)*576460752303423488+279172874500)*576460752303423488+8796093022208)*576460752303423488+0) 0
def w0_17 := ww957 (30*576460752303423488+67818910688256160) (((((((((((((((((131071*576460752303423488+576460752303357952)*576460752303423488+0)*576460752303423488+16383)*576460752303423488+576460752303423487)*576460752303423488+576456354256912384)*576460752303423488+2047)*576460752303423488+576460752303422464)*576460752303423488+0)*576460752303423488+255)*576460752303423488+576460614864470016)*576460752303423488+0)*576460752303423488+0)*576460752303423488+15)*576460752303423488+576460743713488896)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0) (((((((((((((((((106074*576460752303423488+221577754922766125)*576460752303423488+110788877461383062)*576460752303423488+343624814882403275)*576460752303423488+171812407441201637)*576460752303423488+374136579872312562)*576460752303423488+475298666087868025)*576460752303423488+237649333043934012)*576460752303423488+407055042673678750)*576460752303423488+203527521336839375)*576460752303423488+101763760668419687)*576460752303423488+339112256485921587)*576460752303423488+457786504394672537)*576460752303423488+517123628349048012)*576460752303423488+546792190326235750)*576460752303423488+273396095163117875)*576460752303423488+136698047581558937)*576460752303423488+356579399942491212) ((((((65*576460752303423488+9007199254740992)*576460752303423488+292804344523259904)*576460752303423488+35193096241152)*576460752303423488+1125899906842624)*576460752303423488+36028797018963968)*576460752303423488+0) ((((((4398046515200*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)
def w0_18 := ww957 (31*576460752303423488+576460752050778352) (((((((((((((((((131071*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423360)*576460752303423488+63)*576460752303423488+576460717943685120)*576460752303423488+17179869183)*576460752303423488+576460752303423480)*576460752303423488+3)*576460752303423488+576460752303423486)*576460752303423488+0) (((((((((((((((((131070*576460752303423488+257619971600613375)*576460752303423488+128809985800306687)*576460752303423488+352635369051865087)*576460752303423488+464548060677644287)*576460752303423488+520504406490533887)*576460752303423488+548482579396978687)*576460752303423488+562471665850201087)*576460752303423488+569466209076812287)*576460752303423488+572963480690117887)*576460752303423488+574712116496770687)*576460752303423488+575586434400097087)*576460752303423488+576023593351760287)*576460752303423488+576242172827591887)*576460752303423488+576351462565507687)*576460752303423488+576406107434465587)*576460752303423488+576433429868944537)*576460752303423488+576447091086184012) 0 (((((((8194*576460752303423488+18018797629739008)*576460752303423488+2199023257600)*576460752303423488+1024)*576460752303423488+2251799813685248)*576460752303423488+1048576)*576460752303423488+0)*576460752303423488+0)
def w0_19 := ww957 1431655765 ((((((((274877906688*576460752303423488+137438953344)*576460752303423488+63)*576460752303423488+576460717943685120)*576460752303423488+17179869168)*576460752303423488+8589934584)*576460752303423488+3)*576460752303423488+576460752303423486)*576460752303423488+0) ((((((((((((((((931330330058752000*576460752303423488+465665165029376000)*576460752303423488+232832582514688000)*576460752303423488+116416291257344000)*576460752303423488+58208145628672000)*576460752303423488+29104072814336000)*576460752303423488+14552036407168000)*576460752303423488+7276018203584000)*576460752303423488+3638009101792000)*576460752303423488+1819004550896000)*576460752303423488+909502275448000)*576460752303423488+454751137724000)*576460752303423488+227375568862000)*576460752303423488+113687784431000)*576460752303423488+56843892215500)*576460752303423488+28421946107750)*576460752303423488+14210973053875) (((((((8194*576460752303423488+285873023488000)*576460752303423488+2199023257600)*576460752303423488+0)*576460752303423488+32768)*576460752303423488+16384)*576460752303423488+0)*576460752303423488+0) 0
def w0_20 := ww957 (24*576460752303423488+54255129628557504) ((((((((((((((16383*576460752303423488+576451956210401280)*576460752303423488+0)*576460752303423488+2047)*576460752303423488+576459652791795712)*576460752303423488+0)*576460752303423488+274877906688)*576460752303423488+0)*576460752303423488+63)*576460752303423488+576460717943685120)*576460752303423488+17179869168)*576460752303423488+0)*576460752303423488+3)*576460752303423488+576460750155939840)*576460752303423488+0) (((((((((((((((((104530*576460752303423488+149237856912067625)*576460752303423488+74618928456033812)*576460752303423488+325539840379728650)*576460752303423488+162769920189864325)*576460752303423488+81384960094932162)*576460752303423488+328922856199177825)*576460752303423488+164461428099588912)*576460752303423488+370461090201506200)*576460752303423488+185230545100753100)*576460752303423488+92615272550376550)*576460752303423488+46307636275188275)*576460752303423488+23153818137594137)*576460752303423488+299807285220508812)*576460752303423488+438134018761966150)*576460752303423488+219067009380983075)*576460752303423488+109533504690491537)*576460752303423488+342997128496957512) ((((((65*576460752303423488+9147936743096320)*576460752303423488+292805444034887680)*576460752303423488+144150381172097032)*576460752303423488+1126179079717124)*576460752303423488+36037593111986176)*576460752303423488+0) 0
def w0_21 := ww957 (29*576460752303423488+210238627310660330) (((((((((((((((((131071*576460752303423488+576390383559311359)*576460752303423488+576425567931367423)*576460752303423488+576443160117395455)*576460752303423488+576460752303415296)*576460752303423488+4095)*576460752303423488+576458553280169983)*576460752303423488+576459652791795712)*576460752303423488+549755813376)*576460752303423488+274877906943)*576460752303423488+576460614864470143)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460743713488903)*576460752303423488+576460752303423487)*576460752303423488+576460750155939841)*576460752303423488+576460752303423487) (((((((((((((((((122238*576460752303423488+221586432904195775)*576460752303423488+110793216452097887)*576460752303423488+343626984377760687)*576460752303423488+460043868340592087)*576460752303423488+518252310322007787)*576460752303423488+547356531312715637)*576460752303423488+561908641808069562)*576460752303423488+569184697055746525)*576460752303423488+284592348527873262)*576460752303423488+430526550415648375)*576460752303423488+215263275207824187)*576460752303423488+395862013755623837)*576460752303423488+486161383029523662)*576460752303423488+531311067666473575)*576460752303423488+265655533833236787)*576460752303423488+421058143068330137)*576460752303423488+498759447685876812) ((((1099511627776*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0) ((((((1153202979583819776*576460752303423488+0)*576460752303423488+0)*576460752303423488+32768)*576460752303423488+16384)*576460752303423488+0)*576460752303423488+0)
def w0_22 := ww957 4557430888798830399 (((((((((((((((((131071*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303407104)*576460752303423488+8796093022207)*576460752303423488+576460752303423487)*576460752303423488+576460752303421440)*576460752303423488+1099511627775)*576460752303423488+576460752303423487)*576460752303423488+576460477425516799)*576460752303423488+576460752303423487)*576460752303423488+576460752303423424)*576460752303423488+34359738367)*576460752303423488+576460735123554319)*576460752303423488+576460752303423487)*576460752303423488+576460752303423484)*576460752303423488+2147483647)*576460752303423488+576460752303423487) (((((((((((((((((26541*576460752303423488+427222895391355862)*576460752303423488+501841823847389675)*576460752303423488+250920911923694837)*576460752303423488+413690832113559162)*576460752303423488+495075792208491325)*576460752303423488+247537896104245662)*576460752303423488+411999324203834575)*576460752303423488+205999662101917287)*576460752303423488+391230207202670387)*576460752303423488+483845479753046937)*576460752303423488+530153116028235212)*576460752303423488+553306934165829350)*576460752303423488+276653467082914675)*576460752303423488+138326733541457337)*576460752303423488+357393742922440412)*576460752303423488+466927247612931950)*576460752303423488+233463623806465975) 0 ((((((65*576460752303423488+9147936743096320)*576460752303423488+292805444034887680)*576460752303423488+144150381172097032)*576460752303423488+1126179079717124)*576460752303423488+36037593111986176)*576460752303423488+0)
def w0_23 := ww957 (31*576460752303423488+359440233789193468) (((((((((((((((((131071*576460752303423488+576460752303357952)*576460752303423488+0)*576460752303423488+16383)*576460752303423488+576460752303423487)*576460752303423488+576460752303419392)*576460752303423488+2047)*576460752303423488+576460752303423487)*576460752303423488+576460202547609600)*576460752303423488+274877906943)*576460752303423488+576460752303423487)*576460752303423488+576460683583946815)*576460752303423488+576460752303423456)*576460752303423488+17179869183)*576460752303423488+576460752303423487)*576460752303423488+576460748008456195)*576460752303423488+576460752303423487)*576460752303423488+576460751229681664) (((((((((((((((((131071*576460752303423488+278026907968012287)*576460752303423488+427243830135717887)*576460752303423488+501852291219570687)*576460752303423488+539156521761497087)*576460752303423488+557808637032460287)*576460752303423488+567134694667941887)*576460752303423488+571797723485682687)*576460752303423488+574129237894553087)*576460752303423488+575294995098988287)*576460752303423488+575877873701205887)*576460752303423488+576169313002314687)*576460752303423488+576315032652869087)*576460752303423488+576387892478146287)*576460752303423488+576424322390784887)*576460752303423488+576442537347104187)*576460752303423488+576451644825263837)*576460752303423488+576456198564343662) 0 (((((((128*576460752303423488+18018866365993024)*576460752303423488+34904997920)*576460752303423488+288300745168520208)*576460752303423488+2286992775709184)*576460752303423488+72057594106085376)*576460752303423488+562952100904962)*576460752303423488+0)
def w0_24 := ww957 (30*576460752303423488+54307906992009408) (((((((((((((((((131071*576460752303423488+576460752303357952)*576460752303423488+0)*576460752303423488+16383)*576460752303423488+576460752303423487)*576460752303423488+576456354256912384)*576460752303423488+2047)*576460752303423488+576459652791795712)*576460752303423488+0)*576460752303423488+274877906943)*576460752303423488+576460752303423360)*576460752303423488+63)*576460752303423488+576460717943685120)*576460752303423488+17179869183)*576460752303423488+576460752303423480)*576460752303423488+3)*576460752303423488+576460750155939840)*576460752303423488+0) (((((((((((((((((104530*576460752303423488+149237856912067625)*576460752303423488+74618928456033812)*576460752303423488+325539840379728650)*576460752303423488+162769920189864325)*576460752303423488+81384960094932162)*576460752303423488+328922856199177825)*576460752303423488+164461428099588912)*576460752303423488+370461090201506200)*576460752303423488+185230545100753100)*576460752303423488+92615272550376550)*576460752303423488+46307636275188275)*576460752303423488+23153818137594137)*576460752303423488+299807285220508812)*576460752303423488+438134018761966150)*576460752303423488+219067009380983075)*576460752303423488+109533504690491537)*576460752303423488+342997128496957512) ((((((65*576460752303423488+9147936743096320)*576460752303423488+292804344523259904)*576460752303423488+35193096241160)*576460752303423488+1125904201809924)*576460752303423488+36028797018963968)*576460752303423488+0) 0
def w0_25 := ww957 (31*576460752303423488+562105305152880640) (((((((((((((((((131071*576460752303423488+576460752303423487)*576460752303423488+576460752303390720)*576460752303423488+16383)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576459652791796735)*576460752303423488+576460202547609600)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0) (((((((((((((((((129524*576460752303423488+69537668070650)*576460752303423488+34768834035325)*576460752303423488+17384417017662)*576460752303423488+288239068360220575)*576460752303423488+144119534180110287)*576460752303423488+360290143241766887)*576460752303423488+468375447772595187)*576460752303423488+522418100038009337)*576460752303423488+549439426170716412)*576460752303423488+562950089237069950)*576460752303423488+281475044618534975)*576460752303423488+140737522309267487)*576460752303423488+358599137306345487)*576460752303423488+467529944804884487)*576460752303423488+521995348554153987)*576460752303423488+549228050428788737)*576460752303423488+562844401366106112) ((((((281474976972800*576460752303423488+140771856613376)*576460752303423488+272696336)*576460752303423488+2097160)*576460752303423488+72075190518939908)*576460752303423488+8933531975680)*576460752303423488+18018796572770304) 0
def w0_26 := ww957 252645135 (((((((127*576460752303423488+576460752303423424)*576460752303423488+34359738367)*576460752303423488+576460735123554304)*576460752303423488+7)*576460752303423488+576460752303423484)*576460752303423488+1)*576460752303423488+576460752303423487) ((((((((((((((((895301533006233600*576460752303423488+447650766503116800)*576460752303423488+223825383251558400)*576460752303423488+111912691625779200)*576460752303423488+55956345812889600)*576460752303423488+27978172906444800)*576460752303423488+13989086453222400)*576460752303423488+6994543226611200)*576460752303423488+3497271613305600)*576460752303423488+1748635806652800)*576460752303423488+874317903326400)*576460752303423488+437158951663200)*576460752303423488+218579475831600)*576460752303423488+109289737915800)*576460752303423488+54644868957900)*576460752303423488+27322434478950)*576460752303423488+13661217239475) (((((((8194*576460752303423488+18018797629739008)*576460752303423488+2199023257600)*576460752303423488+1024)*576460752303423488+2251799813685248)*576460752303423488+1048576)*576460752303423488+0)*576460752303423488+0) 0
def w0_27 := ww957 14355442858917939 (((((((((((((((32767*576460752303423488+576460752303407104)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+1099511626752)*576460752303423488+549755813887)*576460752303423488+576460477425516544)*576460752303423488+0)*576460752303423488+0)*576460752303423488+31)*576460752303423488+576460735123554304)*576460752303423488+0)*576460752303423488+0)*576460752303423488+2147483646)*576460752303423488+1073741823) (((((((((((((((((1544*576460752303423488+117446263070589700)*576460752303423488+58723131535294850)*576460752303423488+29361565767647425)*576460752303423488+14680782883823712)*576460752303423488+295570767593623600)*576460752303423488+147785383796811800)*576460752303423488+73892691898405900)*576460752303423488+36946345949202950)*576460752303423488+18473172974601475)*576460752303423488+9236586487300737)*576460752303423488+292848669395362112)*576460752303423488+434654710849392800)*576460752303423488+217327355424696400)*576460752303423488+108663677712348200)*576460752303423488+54331838856174100)*576460752303423488+27165919428087050)*576460752303423488+13582959714043525) (((((((128*576460752303423488+68736254016)*576460752303423488+34904997920)*576460752303423488+288300762348453904)*576460752303423488+35742719934976)*576460752303423488+73183494011879424)*576460752303423488+36591749153431554)*576460752303423488+0) (((((140737488355328*576460752303423488+0)*576460752303423488+8)*576460752303423488+4294967300)*576460752303423488+0)*576460752303423488+0)
def w0_28 := ww957 (25*576460752303423488+345876447946080256) ((((((((((((((16383*576460752303423488+576451956210401280)*576460752303423488+4398046507008)*576460752303423488+2047)*576460752303423488+576459652791796735)*576460752303423488+576460202547609600)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0) (((((((((((((((((129524*576460752303423488+69537668070650)*576460752303423488+34768834035325)*576460752303423488+17384417017662)*576460752303423488+288239068360220575)*576460752303423488+144119534180110287)*576460752303423488+360290143241766887)*576460752303423488+468375447772595187)*576460752303423488+522418100038009337)*576460752303423488+549439426170716412)*576460752303423488+562950089237069950)*576460752303423488+281475044618534975)*576460752303423488+140737522309267487)*576460752303423488+358599137306345487)*576460752303423488+467529944804884487)*576460752303423488+521995348554153987)*576460752303423488+549228050428788737)*576460752303423488+562844401366106112) ((((((281474976972800*576460752303423488+140771856613376)*576460752303423488+1099784324112)*576460752303423488+144115188077953032)*576460752303423488+72075465396846852)*576460752303423488+8933531975680)*576460752303423488+18018796572770304) 0
def w0_29 := ww957 (29*576460752303423488+499599317517642410) (((((((((((((((((131071*576460752303423488+576390383559311359)*576460752303423488+576425567931367423)*576460752303423488+576443160117395455)*576460752303423488+576460752303415296)*576460752303423488+4398046511103)*576460752303423488+576458553280169983)*576460752303423488+576459652791796735)*576460752303423488+576460752303422976)*576460752303423488+255)*576460752303423488+576460614864470143)*576460752303423488+576460752303423424)*576460752303423488+34359738367)*576460752303423488+576460735123554319)*576460752303423488+576460743713488903)*576460752303423488+576460752303423484)*576460752303423488+1)*576460752303423488+576460752303423487) (((((((((((((((((130558*576460752303423488+221590899670187775)*576460752303423488+110795449835093887)*576460752303423488+343628101069258687)*576460752303423488+460044426686341087)*576460752303423488+518252589494882287)*576460752303423488+547356670899152887)*576460752303423488+561908711601288187)*576460752303423488+569184731952355837)*576460752303423488+572822742127889662)*576460752303423488+574641747215656575)*576460752303423488+287320873607828287)*576460752303423488+431890812955625887)*576460752303423488+504175782629524687)*576460752303423488+540318267466474087)*576460752303423488+558389509884948787)*576460752303423488+567425131094186137)*576460752303423488+571942941698804812) ((((1099511627776*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0) ((((((1153202979583819776*576460752303423488+0)*576460752303423488+0)*576460752303423488+32768)*576460752303423488+16384)*576460752303423488+0)*576460752303423488+0)
def w0_30 := ww957 (31*576460752303423488+359440233587077360) (((((((((((((((((131071*576460752303423488+576460752303357952)*576460752303423488+0)*576460752303423488+16383)*576460752303423488+576460752303423487)*576460752303423488+576460752303419392)*576460752303423488+2047)*576460752303423488+576460752303423487)*576460752303423488+576460202547609600)*576460752303423488+274877906943)*576460752303423488+576460752303423360)*576460752303423488+63)*576460752303423488+576460717943685120)*576460752303423488+17179869183)*576460752303423488+576460752303423480)*576460752303423488+3)*576460752303423488+576460752303423486)*576460752303423488+0) (((((((((((((((((131070*576460752303423488+257619971600613375)*576460752303423488+128809985800306687)*576460752303423488+352635369051865087)*576460752303423488+464548060677644287)*576460752303423488+520504406490533887)*576460752303423488+548482579396978687)*576460752303423488+562471665850201087)*576460752303423488+569466209076812287)*576460752303423488+572963480690117887)*576460752303423488+574712116496770687)*576460752303423488+575586434400097087)*576460752303423488+576023593351760287)*576460752303423488+576242172827591887)*576460752303423488+576351462565507687)*576460752303423488+576406107434465587)*576460752303423488+576433429868944537)*576460752303423488+576447091086184012) 0 ((((((18018797629739008*576460752303423488+0)*576460752303423488+1024)*576460752303423488+2251799813685248)*576460752303423488+1048576)*576460752303423488+0)*576460752303423488+0)
def w0_31 := ww957 (31*576460752303423488+576460751444430028) (((((((((((((((((131071*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423232)*576460752303423488+127)*576460752303423488+576460683583946815)*576460752303423488+576460752303423456)*576460752303423488+17179869168)*576460752303423488+7)*576460752303423488+576460748008456195)*576460752303423488+576460750155939841)*576460752303423488+576460751229681664) (((((((((((((((((131071*576460752303423488+169659041833484287)*576460752303423488+373059897068453887)*576460752303423488+474760324685938687)*576460752303423488+525610538494681087)*576460752303423488+551035645399052287)*576460752303423488+563748198851237887)*576460752303423488+570104475577330687)*576460752303423488+573282613940377087)*576460752303423488+574871683121900287)*576460752303423488+575666217712661887)*576460752303423488+576063485008042687)*576460752303423488+576262118655733087)*576460752303423488+576361435479578287)*576460752303423488+576411093891500887)*576460752303423488+576435923097462187)*576460752303423488+576448337700442837)*576460752303423488+576454545001933162) (((((140737488355328*576460752303423488+0)*576460752303423488+0)*576460752303423488+4294967552)*576460752303423488+8796093022208)*576460752303423488+0) (((((((8322*576460752303423488+4466782769216)*576460752303423488+2233928255520)*576460752303423488+288300745168519184)*576460752303423488+35192962023936)*576460752303423488+72057594105036800)*576460752303423488+562952100904962)*576460752303423488+0)
def w0_32 := ww957 (30*576460752303423488+67818907993374720) (((((((((((((((((131071*576460752303423488+576460752303357952)*576460752303423488+0)*576460752303423488+16383)*576460752303423488+576460752303423487)*576460752303423488+576456354256912384)*576460752303423488+2047)*576460752303423488+576460752303422464)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0) (((((((((((((((((106072*576460752303423488+56946971430700)*576460752303423488+28473485715350)*576460752303423488+14236742857675)*576460752303423488+7118371428837)*576460752303423488+288233935337426162)*576460752303423488+432347343820424825)*576460752303423488+216173671910212412)*576460752303423488+396317212106817950)*576460752303423488+198158606053408975)*576460752303423488+99079303026704487)*576460752303423488+337770027665063987)*576460752303423488+457115389984243737)*576460752303423488+516788071143833612)*576460752303423488+546624411723628550)*576460752303423488+273312205861814275)*576460752303423488+136656102930907137)*576460752303423488+356558427617165312) ((((((281474976972865*576460752303423488+9147971111354368)*576460752303423488+292804344795956240)*576460752303423488+35193098338304)*576460752303423488+73201090425782528)*576460752303423488+36037730550939648)*576460752303423488+18018796572770304) ((((((4398046515200*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)
def w0_33 := ww957 (21*576460752303423488+192153583932711072) (((((((((((((((((131071*576460752303423488+576390383559311359)*576460752303423488+576425567931367423)*576460752303423488+576443160117379072)*576460752303423488+8796093014016)*576460752303423488+4095)*576460752303423488+576458553280167936)*576460752303423488+0)*576460752303423488+549755813376)*576460752303423488+255)*576460752303423488+576460614864470016)*576460752303423488+0)*576460752303423488+0)*576460752303423488+15)*576460752303423488+576460743713488896)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0) (((((((((((((((((87422*576460752303423488+221567741206506175)*576460752303423488+110783870603253087)*576460752303423488+343622311453338287)*576460752303423488+460041531878380887)*576460752303423488+518251142090902187)*576460752303423488+547355947197162837)*576460752303423488+561908349750293162)*576460752303423488+569184551026858325)*576460752303423488+284592275513429162)*576460752303423488+430526513908426325)*576460752303423488+215263256954213162)*576460752303423488+395862004628818325)*576460752303423488+197931002314409162)*576460752303423488+387195877308916325)*576460752303423488+193597938654458162)*576460752303423488+385029345478940825)*576460752303423488+192514672739470412) (((((((128*576460752303423488+4467839729664)*576460752303423488+2199023257600)*576460752303423488+1116691496960)*576460752303423488+0)*576460752303423488+1048576)*576460752303423488+128)*576460752303423488+69793480704) ((((((1152921504606846976*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)
def w0_34 := ww957 (25*576460752303423488+345876451179937984) ((((((((((((((16383*576460752303423488+576451956210401280)*576460752303423488+4398046507008)*576460752303423488+2047)*576460752303423488+576459652791796735)*576460752303423488+576460202547609600)*576460752303423488+274877906688)*576460752303423488+0)*576460752303423488+63)*576460752303423488+576460717943685120)*576460752303423488+17179869168)*576460752303423488+0)*576460752303423488+3)*576460752303423488+576460750155939840)*576460752303423488+0) (((((((((((((((((129526*576460752303423488+149251276537396475)*576460752303423488+74625638268698237)*576460752303423488+325543195286060862)*576460752303423488+451001973794742175)*576460752303423488+225500986897371087)*576460752303423488+400980869600397287)*576460752303423488+488720810951910387)*576460752303423488+532590781627666937)*576460752303423488+554525766965545212)*576460752303423488+565493259634484350)*576460752303423488+282746629817242175)*576460752303423488+141373314908621087)*576460752303423488+358917033606022287)*576460752303423488+467688892954722887)*576460752303423488+522074822629073187)*576460752303423488+549267787466248337)*576460752303423488+562864269884835912) (((((140737488355328*576460752303423488+1099511627776)*576460752303423488+144115188075855880)*576460752303423488+279172874500)*576460752303423488+8796093022208)*576460752303423488+0) 0
def w0_35 := ww957 (31*576460752303423488+576179281368973312) (((((((((((((((((131071*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303407104)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+274877906943)*576460752303423488+576460752303423360)*576460752303423488+63)*576460752303423488+576460717943685120)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0) (((((((((((((((((130946*576460752303423488+252271880466137025)*576460752303423488+126135940233068512)*576460752303423488+351298346268246000)*576460752303423488+175649173134123000)*576460752303423488+87824586567061500)*576460752303423488+43912293283530750)*576460752303423488+21956146641765375)*576460752303423488+10978073320882687)*576460752303423488+293719412812153087)*576460752303423488+435090082557788287)*576460752303423488+505775417430605887)*576460752303423488+541118084867014687)*576460752303423488+558789418585219087)*576460752303423488+567625085444321287)*576460752303423488+572042918873872387)*576460752303423488+574251835588647937)*576460752303423488+575356293946035712) (((((((8192*576460752303423488+281474976710721)*576460752303423488+140738025357344)*576460752303423488+288230376155906048)*576460752303423488+144150922340106248)*576460752303423488+72057594037928192)*576460752303423488+36028797019488256)*576460752303423488+18014398509486080) ((((((1152921505680588800*576460752303423488+2048)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)
def w0_36 := ww957 6148914691236517205 ((((((((((((((((70368744112128*576460752303423488+35184372056064)*576460752303423488+17592186044415)*576460752303423488+576451956210409471)*576460752303423488+576460752303419392)*576460752303423488+2199023255551)*576460752303423488+576460752303423487)*576460752303423488+576460202547610111)*576460752303423488+576460752303423232)*576460752303423488+137438953344)*576460752303423488+63)*576460752303423488+576460717943685120)*576460752303423488+17179869168)*576460752303423488+8589934584)*576460752303423488+3)*576460752303423488+576460752303423486)*576460752303423488+0) (((((((((((((((((43649*576460752303423488+354893011096917312)*576460752303423488+465676881700170400)*576460752303423488+232838440850085200)*576460752303423488+116419220425042600)*576460752303423488+58209610212521300)*576460752303423488+29104805106260650)*576460752303423488+14552402553130325)*576460752303423488+7276201276565162)*576460752303423488+291868476789994325)*576460752303423488+145934238394997162)*576460752303423488+361197495349210325)*576460752303423488+180598747674605162)*576460752303423488+378529749989014325)*576460752303423488+189264874994507162)*576460752303423488+382862813648965325)*576460752303423488+191431406824482662)*576460752303423488+383946079563953075) ((((((1153202979583819776*576460752303423488+0)*576460752303423488+0)*576460752303423488+32768)*576460752303423488+16384)*576460752303423488+0)*576460752303423488+0) (((((((128*576460752303423488+4467839729664)*576460752303423488+2199023257600)*576460752303423488+1116691496960)*576460752303423488+0)*576460752303423488+1048576)*576460752303423488+128)*576460752303423488+69793480704)
def w0_37 := ww957 4919131752989213764 ((((((((((((((16383*576460752303423488+576451956210401280)*576460752303423488+4398046507008)*576460752303423488+2047)*576460752303423488+576459652791796735)*576460752303423488+576460202547609600)*576460752303423488+274877906688)*576460752303423488+0)*576460752303423488+63)*576460752303423488+576460717943685120)*576460752303423488+17179869168)*576460752303423488+0)*576460752303423488+3)*576460752303423488+576460750155939840)*576460752303423488+0) (((((((((((((((((43137*576460752303423488+20430094831080512)*576460752303423488+298445423567252000)*576460752303423488+149222711783626000)*576460752303423488+74611355891813000)*576460752303423488+37305677945906500)*576460752303423488+18652838972953250)*576460752303423488+9326419486476625)*576460752303423488+4663209743238312)*576460752303423488+290561981023330900)*576460752303423488+145280990511665450)*576460752303423488+72640495255832725)*576460752303423488+36320247627916362)*576460752303423488+306390499965669925)*576460752303423488+153195249982834962)*576460752303423488+364828001143129225)*576460752303423488+182414000571564612)*576460752303423488+379437376437494050) ((((((1153202979583819776*576460752303423488+140737488355328)*576460752303423488+1099511627776)*576460752303423488+144115188075888648)*576460752303423488+279172890884)*576460752303423488+8796093022208)*576460752303423488+0) (((((((128*576460752303423488+68719476736)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)
def w0_38 := ww957 3689348814741910323 (((((((((((((((((131071*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303407104)*576460752303423488+8796093022207)*576460752303423488+576456354256916479)*576460752303423488+576460752303421440)*576460752303423488+1099511626752)*576460752303423488+549755813887)*576460752303423488+576460477425516799)*576460752303423488+576460752303423360)*576460752303423488+68719476672)*576460752303423488+31)*576460752303423488+576460735123554319)*576460752303423488+576460752303423480)*576460752303423488+4294967292)*576460752303423488+2147483646)*576460752303423488+1073741823) (((((((((((((((((1544*576460752303423488+406802539398628100)*576460752303423488+203401269699314050)*576460752303423488+101700634849657025)*576460752303423488+50850317424828512)*576460752303423488+313655534864126000)*576460752303423488+156827767432063000)*576460752303423488+78413883716031500)*576460752303423488+39206941858015750)*576460752303423488+19603470929007875)*576460752303423488+9801735464503937)*576460752303423488+293131243883963712)*576460752303423488+434795998093693600)*576460752303423488+217397999046846800)*576460752303423488+108698999523423400)*576460752303423488+54349499761711700)*576460752303423488+27174749880855850)*576460752303423488+13587374940427925) (((((((128*576460752303423488+68736254016)*576460752303423488+34904997920)*576460752303423488+288300745168519184)*576460752303423488+35192962023936)*576460752303423488+72057594105036800)*576460752303423488+562952100904962)*576460752303423488+0) (((((140737488355328*576460752303423488+1099511627776)*576460752303423488+144115188075855880)*576460752303423488+279172874500)*576460752303423488+8796093022208)*576460752303423488+0)
def w0_39 := ww957 (31*576460752303423488+576460748867449651) (((((((((((((((((131071*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460477425516799)*576460752303423488+576460752303423360)*576460752303423488+68719476672)*576460752303423488+31)*576460752303423488+576460735123554319)*576460752303423488+576460752303423480)*576460752303423488+4294967292)*576460752303423488+2147483646)*576460752303423488+1073741823) (((((((((((((((((131068*576460752303423488+406872077066698750)*576460752303423488+203436038533349375)*576460752303423488+101718019266674687)*576460752303423488+339089385785049087)*576460752303423488+457775069044236287)*576460752303423488+517117910673829887)*576460752303423488+546789331488626687)*576460752303423488+561625041896025087)*576460752303423488+569042897099724287)*576460752303423488+572751824701573887)*576460752303423488+574606288502498687)*576460752303423488+575533520402961087)*576460752303423488+575997136353192287)*576460752303423488+576228944328307887)*576460752303423488+576344848315865687)*576460752303423488+576402800309644587)*576460752303423488+576431776306534037) (((((34368126976*576460752303423488+272629776)*576460752303423488+0)*576460752303423488+72057594037927936)*576460752303423488+0)*576460752303423488+0) (((((((8194*576460752303423488+4398046515200)*576460752303423488+142936511612928)*576460752303423488+1099511627776)*576460752303423488+144115188075855880)*576460752303423488+279172874500)*576460752303423488+8796093022208)*576460752303423488+0)
def w0_40 := ww957 3472328296227680304 (((((((((((((((((131071*576460752303423488+576460752303357952)*576460752303423488+0)*576460752303423488+0)*576460752303423488+8796093022207)*576460752303423488+576456354256912384)*576460752303423488+0)*576460752303423488+1099511626752)*576460752303423488+0)*576460752303423488+255)*576460752303423488+576460752303423360)*576460752303423488+0)*576460752303423488+0)*576460752303423488+15)*576460752303423488+576460752303423480)*576460752303423488+0)*576460752303423488+2147483646)*576460752303423488+0) (((((((((((((((((1544*576460752303423488+108368695063216900)*576460752303423488+54184347531608450)*576460752303423488+27092173765804225)*576460752303423488+13546086882902112)*576460752303423488+295003419593162800)*576460752303423488+147501709796581400)*576460752303423488+73750854898290700)*576460752303423488+36875427449145350)*576460752303423488+18437713724572675)*576460752303423488+9218856862286337)*576460752303423488+292839804582854912)*576460752303423488+434650278443139200)*576460752303423488+217325139221569600)*576460752303423488+108662569610784800)*576460752303423488+54331284805392400)*576460752303423488+27165642402696200)*576460752303423488+13582821201348100) (((((((128*576460752303423488+68736254017)*576460752303423488+9007234159738912)*576460752303423488+292804344795889680)*576460752303423488+35193096241664)*576460752303423488+73183494011879424)*576460752303423488+36591749119868930)*576460752303423488+0) 0
def w0_41 := ww957 1085102592571150095 ((((((((((((((((65535*576460752303423488+576460752303423487)*576460752303423488+576460752303407104)*576460752303423488+0)*576460752303423488+4398046511103)*576460752303423488+576460752303421440)*576460752303423488+1023)*576460752303423488+576460752303423487)*576460752303423488+576460477425516544)*576460752303423488+127)*576460752303423488+576460752303423424)*576460752303423488+34359738367)*576460752303423488+576460735123554304)*576460752303423488+7)*576460752303423488+576460752303423484)*576460752303423488+1)*576460752303423488+576460752303423487) (((((((((((((((((24997*576460752303423488+318854200328138962)*576460752303423488+447657476315781225)*576460752303423488+223828738157890612)*576460752303423488+400144745230657050)*576460752303423488+200072372615328525)*576460752303423488+100036186307664262)*576460752303423488+338248469305543875)*576460752303423488+169124234652771937)*576460752303423488+372792493478097712)*576460752303423488+474626622890760600)*576460752303423488+237313311445380300)*576460752303423488+118656655722690150)*576460752303423488+59328327861345075)*576460752303423488+29664163930672537)*576460752303423488+303062458117048012)*576460752303423488+439761605210235750)*576460752303423488+219880802605117875) ((((((18018797629739008*576460752303423488+0)*576460752303423488+1024)*576460752303423488+2251799813685248)*576460752303423488+1048576)*576460752303423488+0)*576460752303423488+0) ((((((65*576460752303423488+9007199254740992)*576460752303423488+292804344523259904)*576460752303423488+35193096241152)*576460752303423488+1125899906842624)*576460752303423488+36028797018963968)*576460752303423488+0)
def w0_42 := ww957 (25*576460752303423488+562896969896284111) ((((((((((((((((65535*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576451956210401280)*576460752303423488+4398046511103)*576460752303423488+576460752303423487)*576460752303423488+576459652791796735)*576460752303423488+576460752303423487)*576460752303423488+576460752303423232)*576460752303423488+127)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423472)*576460752303423488+7)*576460752303423488+576460752303423487)*576460752303423488+576460750155939841)*576460752303423488+576460752303423487) (((((((((((((((((129527*576460752303423488+468092057240206587)*576460752303423488+522276404771815037)*576460752303423488+549368578537619262)*576460752303423488+562914665420521375)*576460752303423488+281457332710260687)*576460752303423488+428959042506842087)*576460752303423488+502709897405132787)*576460752303423488+539585324854278137)*576460752303423488+558023038578850812)*576460752303423488+567241895441137150)*576460752303423488+283620947720568575)*576460752303423488+141810473860284287)*576460752303423488+359135613081853887)*576460752303423488+467798182692638687)*576460752303423488+522129467498031087)*576460752303423488+549295109900727287)*576460752303423488+562877931102075387) 0 (((((((128*576460752303423488+68736254017)*576460752303423488+9007234159738912)*576460752303423488+292804344795889680)*576460752303423488+35193096241664)*576460752303423488+73183494011879424)*576460752303423488+36591749119868930)*576460752303423488+0)
def w0_43 := ww957 (31*576460752303423488+508905727084986127) (((((((((((((((((131071*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303421440)*576460752303423488+1023)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423424)*576460752303423488+34359738367)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423484)*576460752303423488+1)*576460752303423488+576460752303423487) (((((((((((((((((123367*576460752303423488+323410611951366387)*576460752303423488+449935682127394937)*576460752303423488+513198217215409212)*576460752303423488+544829484759416350)*576460752303423488+272414742379708175)*576460752303423488+136207371189854087)*576460752303423488+356334061746638787)*576460752303423488+466397407025031137)*576460752303423488+521429079664227312)*576460752303423488+548944915983825400)*576460752303423488+274472457991912700)*576460752303423488+137236228995956350)*576460752303423488+68618114497978175)*576460752303423488+34309057248989087)*576460752303423488+305384904776206287)*576460752303423488+440922828539814887)*576460752303423488+508691790421619187) ((((((18014398509481984*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0) ((((((68719476801*576460752303423488+9007199254741024)*576460752303423488+292804361975824384)*576460752303423488+35742854152192)*576460752303423488+1125899906842624)*576460752303423488+36591749153431552)*576460752303423488+0)
def w0_44 := ww957 4294967295 ((((((((274877906943*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487)*576460752303423488+576460752303423487) ((((((((((((((((2305772642616934401*576460752303423488+576425569005043712)*576460752303423488+576443160654233600)*576460752303423488+288221580327116800)*576460752303423488+144110790163558400)*576460752303423488+72055395081779200)*576460752303423488+36027697540889600)*576460752303423488+18013848770444800)*576460752303423488+9006924385222400)*576460752303423488+4503462192611200)*576460752303423488+2251731096305600)*576460752303423488+1125865548152800)*576460752303423488+562932774076400)*576460752303423488+281466387038200)*576460752303423488+140733193519100)*576460752303423488+70366596759550)*576460752303423488+35183298379775) (((((((8194*576460752303423488+4398046515200)*576460752303423488+2199023257600)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0) ((((((281474976972800*576460752303423488+140771856613376)*576460752303423488+272696336)*576460752303423488+2097152)*576460752303423488+72075190518939904)*576460752303423488+8933531975680)*576460752303423488+18018796572770304)
def w0_45 := ww957 3435973836 ((((((((274877906688*576460752303423488+127)*576460752303423488+576460683583946815)*576460752303423488+576460752303423456)*576460752303423488+17179869168)*576460752303423488+7)*576460752303423488+576460748008456195)*576460752303423488+576460750155939841)*576460752303423488+576460751229681664) ((((((((((((((((1898970932146995201*576460752303423488+373024713770074112)*576460752303423488+474742733036748800)*576460752303423488+237371366518374400)*576460752303423488+118685683259187200)*576460752303423488+59342841629593600)*576460752303423488+29671420814796800)*576460752303423488+14835710407398400)*576460752303423488+7417855203699200)*576460752303423488+3708927601849600)*576460752303423488+1854463800924800)*576460752303423488+927231900462400)*576460752303423488+463615950231200)*576460752303423488+231807975115600)*576460752303423488+115903987557800)*576460752303423488+57951993778900)*576460752303423488+28975996889450) (((((((8194*576460752303423488+4398046515200)*576460752303423488+142936511612928)*576460752303423488+1099511627776)*576460752303423488+144115188075855880)*576460752303423488+279172874500)*576460752303423488+8796093022208)*576460752303423488+0) (((((34368126976*576460752303423488+272629776)*576460752303423488+0)*576460752303423488+72057594037927936)*576460752303423488+0)*576460752303423488+0)
def w0_46 := ww957 4042322160 ((((((((274877906943*576460752303423488+576460752303423360)*576460752303423488+63)*576460752303423488+576460717943685120)*576460752303423488+17179869183)*576460752303423488+576460752303423480)*576460752303423488+3)*576460752303423488+576460752303423486)*576460752303423488+0) ((((((((((((((((1410471109610700801*576460752303423488+128774802501926912)*576460752303423488+352617777402675200)*576460752303423488+176308888701337600)*576460752303423488+88154444350668800)*576460752303423488+44077222175334400)*576460752303423488+22038611087667200)*576460752303423488+11019305543833600)*576460752303423488+5509652771916800)*576460752303423488+2754826385958400)*576460752303423488+1377413192979200)*576460752303423488+688706596489600)*576460752303423488+344353298244800)*576460752303423488+172176649122400)*576460752303423488+86088324561200)*576460752303423488+43044162280600)*576460752303423488+21522081140300) (((((((8194*576460752303423488+4398046515265)*576460752303423488+9009398277998592)*576460752303423488+292804344523259904)*576460752303423488+35193096241152)*576460752303423488+1125899906842624)*576460752303423488+36028797018963968)*576460752303423488+0) ((((1024*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)*576460752303423488+0)
def z0 : Chart := ⟨INP_ALL,18446744073709551615,(2^1020-1),packedGuard 72,packedBInit 12 [(71777214294589695,11),(18446462603027742720,11),(281470681808895,9),(23925738098196565,8),(4294967295,9),(6148914691236517205,9),(6148820867675914240,8),(4294901760,8),(71776119077928960,8),(65535,7),(57421771435671756,7),(23925373025976320,6),(18374966859414961920,8),(1095216660735,7),(18374686483949813760,7),(14699973487531969536,7),(16711935,7),(858993459,6),(14699749187159851008,5),(16492674420480,5),(14355442858917939,6),(13107,5),(12297641735351828480,6),(5787213827046133840,6),(14757395258967641292,7),(3342387,5),(3689348814741910323,7),(16711680,5),(1080880403494997760,6),(204,4),(219043332147,5),(57420895262343168,5),(187647121205930,6),(65280,5),(64424509455,5),(864704322795998208,5),(280375465148160,6),(51539607564,4),(17361641481138401520,7),(56294136361779,6),(13369344,4),(4042322160,6),(4278190080,5),(52224,4),(3422552064,4),(6124988953138320640,5),(1229764173535182848,4),(3377751260921868,5),(1085102592571150095,6),(13194139536384,4),(224300372118528,5),(6148820866244280320,4),(255,4),(3435921408,4),(876173328588,5),(13369548,4),(6148914689804861440,5),(51,4),(4222189076152335,6),(16557098929935,5),(13245679143948,4),(17361641477096079360,5),(2863267840,4),(14757170082422194176,5),(5787125522518507520,4),(4899991162510656512,4),(5787213825698693120,4),(43690,4),(67555025218437360,5),(12297641732488560640,4),(19140590478557252,4),(281470681743360,5)],[(71777214294589695,11),(18446462603027742720,11),(281470681808895,9),(23925738098196565,8),(4294967295,9),(6148914691236517205,9),(6148820867675914240,8),(4294901760,8),(71776119077928960,8),(65535,7),(57421771435671756,7),(23925373025976320,6),(18374966859414961920,8),(1095216660735,7),(18374686483949813760,7),(14699973487531969536,7),(16711935,7),(858993459,6),(14699749187159851008,5),(16492674420480,5),(14355442858917939,6),(13107,5),(12297641735351828480,6),(5787213827046133840,6),(14757395258967641292,7),(3342387,5),(3689348814741910323,7),(16711680,5),(1080880403494997760,6),(204,4),(219043332147,5),(57420895262343168,5),(187647121205930,6),(65280,5),(64424509455,5),(864704322795998208,5),(280375465148160,6),(51539607564,4),(17361641481138401520,7),(56294136361779,6),(13369344,4),(4042322160,6),(4278190080,5),(52224,4),(3422552064,4),(6124988953138320640,5),(1229764173535182848,4),(3377751260921868,5),(1085102592571150095,6),(13194139536384,4),(224300372118528,5),(6148820866244280320,4),(255,4),(3435921408,4),(876173328588,5),(13369548,4),(6148914689804861440,5),(51,4),(4222189076152335,6),(16557098929935,5),(13245679143948,4),(17361641477096079360,5),(2863267840,4),(14757170082422194176,5),(5787125522518507520,4),(4899991162510656512,4),(5787213825698693120,4),(43690,4),(67555025218437360,5),(12297641732488560640,4),(19140590478557252,4),(281470681743360,5)]⟩
abbrev r0 := rootStock957 z0 12
def n0_0 : St := ⟨0,(((((((307915*576460752303423488+100651877386312037)*576460752303423488+329408377564900498)*576460752303423488+169207788405559881)*576460752303423488+82351536043346212)*576460752303423488+329406144173384850)*576460752303423488+164702932466168263)*576460752303423488+63765251866896416),[w0_0,w0_1,w0_2,w0_3,w0_4,w0_5]⟩
def n0_1 : St := ⟨9838263505978427528,(((((((307657*576460752303423488+100361466713102629)*576460752303423488+329122469636676721)*576460752303423488+457365562157470264)*576460752303423488+370546719233001236)*576460752303423488+257347991720485514)*576460752303423488+164122388179218629)*576460752303423488+63765112279935008),[w0_6,w0_0,w0_1,w0_2,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_1 : Safe z0 11 n0_1 := node333 (group (ends333 1) (group (ends333 10) done))
def n0_2 : St := ⟨(29*576460752303423488+499599318662967022),(((((((307655*576460752303423488+100084390839605477)*576460752303423488+329265371243291729)*576460752303423488+169064834168820264)*576460752303423488+514626714346800412)*576460752303423488+185290676789355406)*576460752303423488+163568232171336003)*576460752303423488+63765182073415712),[w0_7,w0_0,w0_1,w0_2,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_2 : Safe z0 11 n0_2 := node333 (group (ends333 1) (group (ends333 6) (group (ends333 5) done)))
def n0_3 : St := ⟨(20*576460752303423488+45212608023797920),(((((((307657*576460752303423488+82347068220393699)*576460752303423488+311389581008903313)*576460752303423488+160057618279468617)*576460752303423488+80029350037145892)*576460752303423488+327154344357586066)*576460752303423488+92645338428240071)*576460752303423488+63765112279935008),[w0_8,w0_0,w0_2,w0_1,w0_3,w0_4,w0_5]⟩
def n0_4 : St := ⟨(31*576460752303423488+576460750703337632),(((((((299463*576460752303423488+82347068220389603)*576460752303423488+311389581008903313)*576460752303423488+160057618279468617)*576460752303423488+80029350037145892)*576460752303423488+327154344357586066)*576460752303423488+92645338428240071)*576460752303423488+63765112279935008),[w0_9,w0_0,w0_2,w0_1,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_4 : Safe z0 10 n0_4 := node333 (group (ends333 6) done)
def n0_5 : St := ⟨(31*576460752303423488+576460750703337632),(((((((291269*576460752303423488+82061195196901603)*576460752303423488+311246610129032337)*576460752303423488+160057618006772281)*576460752303423488+80029350035048740)*576460752303423488+255079153838646162)*576460752303423488+92636404896264391)*576460752303423488+45746315707164704),[w0_9,w0_5,w0_0,w0_2,w0_1,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_5 : Safe z0 10 n0_5 := node333 (group (ends333 5) (group (ends333 9) done))
def n0_6 : St := ⟨(31*576460752303423488+562105309444505548),(((((((307529*576460752303423488+82346999467362403)*576460752303423488+311248808607161456)*576460752303423488+448216508722810424)*576460752303423488+512339171544778524)*576460752303423488+253970571105723278)*576460752303423488+56044793181786309)*576460752303423488+63765112279935008),[w0_10,w0_1,w0_8,w0_0,w0_2,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_6 : Safe z0 10 n0_6 := node333 (group (ends333 7) done)
set_option maxRecDepth 100000 in
theorem h0_3 : Safe z0 11 n0_3 := node333 (group (ends333 1) (one h0_4 (one h0_5 (group (ends333 5) (one h0_6 (group (ends333 2) done))))))
def n0_7 : St := ⟨(31*576460752303423488+214759888113040122),(((((((307783*576460752303423488+64051263453411620)*576460752303423488+320398979286901905)*576460752303423488+452863079494224457)*576460752303423488+77812743319669028)*576460752303423488+328280244264412306)*576460752303423488+128674135447204167)*576460752303423488+63765182073415712),[w0_11,w0_0,w0_2,w0_1,w0_3,w0_4,w0_5]⟩
def n0_8 : St := ⟨(25*576460752303423488+56515760029747400),(((((((307655*576460752303423488+64051194717157604)*576460752303423488+320117469405193329)*576460752303423488+164560135302449720)*576460752303423488+366007926509356820)*576460752303423488+256222091813626506)*576460752303423488+128093591160254789)*576460752303423488+63765182073415712),[w0_12,w0_1,w0_0,w0_2,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_8 : Safe z0 10 n0_8 := node333 (group (ends333 4) (group (ends333 12) (group (ends333 10) done)))
def n0_9 : St := ⟨(31*576460752303423488+576460752219208442),(((((((291397*576460752303423488+45750990846699812)*576460752303423488+320253809383773329)*576460752303423488+452863079221528121)*576460752303423488+75560943503853860)*576460752303423488+256205053744407442)*576460752303423488+128665201915228487)*576460752303423488+45746385500645408),[w0_13,w0_5,w0_0,w0_2,w0_1,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_9 : Safe z0 10 n0_9 := node333 (group (ends333 8) done)
def n0_10 : St := ⟨(31*576460752303423488+562105309444505548),(((((((307655*576460752303423488+64051194700380324)*576460752303423488+320258206885160049)*576460752303423488+164561217634142776)*576460752303423488+510122564827301660)*576460752303423488+255096471012549518)*576460752303423488+92073590200750405)*576460752303423488+63765182073415712),[w0_10,w0_1,w0_11,w0_0,w0_2,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_10 : Safe z0 10 n0_10 := node333 (group (ends333 6) (group (ends333 9) (group (ends333 4) done)))
def n0_11 : St := ⟨361700864190383365,(((((((307781*576460752303423488+45750990846699812)*576460752303423488+320398979286901905)*576460752303423488+452863079494223433)*576460752303423488+75560943505951012)*576460752303423488+328280244263347346)*576460752303423488+128674135447204167)*576460752303423488+63765182073415712),[w0_14,w0_0,w0_2,w0_1,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_11 : Safe z0 10 n0_11 := node333 (group (ends333 6) (group (ends333 8) (group (ends333 6) done)))
set_option maxRecDepth 100000 in
theorem h0_7 : Safe z0 11 n0_7 := node333 (one h0_8 (group (ends333 5) (one h0_9 (group (ends333 4) (one h0_10 (group (ends333 1) (one h0_11 (group (ends333 1) done))))))))
def n0_12 : St := ⟨(31*576460752303423488+576460750871767722),(((((((291399*576460752303423488+100080061546117477)*576460752303423488+329263207661771922)*576460752303423488+169206671441366585)*576460752303423488+82351536041183524)*576460752303423488+257330953653363602)*576460752303423488+164693998934192455)*576460752303423488+45746385500645408),[w0_15,w0_0,w0_5,w0_1,w0_2,w0_3,w0_4]⟩
def n0_13 : St := ⟨(25*576460752303423488+345876450236729480),(((((((291271*576460752303423488+100079992809863461)*576460752303423488+328981697780063345)*576460752303423488+457364479553015336)*576460752303423488+370546719230871316)*576460752303423488+185272801202577802)*576460752303423488+164113454647243077)*576460752303423488+45746385500645408),[w0_16,w0_1,w0_0,w0_5,w0_2,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_13 : Safe z0 10 n0_13 := node333 (group (ends333 7) (group (ends333 12) done))
def n0_14 : St := ⟨(25*576460752303423488+345876450236729480),(((((((283077*576460752303423488+99794119786375461)*576460752303423488+328979498756805745)*576460752303423488+457364479553015336)*576460752303423488+370546719230838548)*576460752303423488+185272801202561418)*576460752303423488+164113454647243077)*576460752303423488+45746385500645408),[w0_16,w0_15,w0_1,w0_0,w0_5,w0_2,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_14 : Safe z0 10 n0_14 := node333 (group (ends333 2) (group (ends333 9) (group (ends333 8) done)))
def n0_15 : St := ⟨(30*576460752303423488+67818910688256160),(((((((291399*576460752303423488+82061263916378339)*576460752303423488+311248809152289937)*576460752303423488+160058734698269241)*576460752303423488+80029350035015972)*576460752303423488+255079153838629778)*576460752303423488+92636404896264519)*576460752303423488+45746385500645408),[w0_17,w0_2,w0_0,w0_5,w0_1,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_15 : Safe z0 10 n0_15 := node333 (group (ends333 9) (group (ends333 12) done))
def n0_16 : St := ⟨(30*576460752303423488+67818910688256160),(((((((283205*576460752303423488+81775390892890339)*576460752303423488+311246610129032337)*576460752303423488+160058734698269241)*576460752303423488+80029350034983204)*576460752303423488+255079153838613394)*576460752303423488+92636404896264519)*576460752303423488+45746385500645408),[w0_17,w0_15,w0_2,w0_0,w0_5,w0_1,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_16 : Safe z0 10 n0_16 := node333 (group (ends333 2) (group (ends333 11) done))
def n0_17 : St := ⟨(31*576460752303423488+576460752219208442),(((((((283205*576460752303423488+63765389356181796)*576460752303423488+320253809383773329)*576460752303423488+452863079221528121)*576460752303423488+77812743317539108)*576460752303423488+256205053744407442)*576460752303423488+128665201915228487)*576460752303423488+45746385500645408),[w0_13,w0_2,w0_0,w0_5,w0_1,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_17 : Safe z0 10 n0_17 := node333 (group (ends333 8) done)
def n0_18 : St := ⟨(31*576460752303423488+576460752050778352),(((((((283205*576460752303423488+64046864333154596)*576460752303423488+320253809383773329)*576460752303423488+452863079221529145)*576460752303423488+77812743317571876)*576460752303423488+256205053744423826)*576460752303423488+128665201915228487)*576460752303423488+45746385500645408),[w0_18,w0_2,w0_15,w0_0,w0_1,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_18 : Safe z0 10 n0_18 := node333 (group (ends333 6) (group (ends333 5) done))
def n0_19 : St := ⟨(31*576460752303423488+576460752050778352),(((((((275011*576460752303423488+63760991309666596)*576460752303423488+320110838503902353)*576460752303423488+452863078948832809)*576460752303423488+77812743315474724)*576460752303423488+184129863225483922)*576460752303423488+128656268383252807)*576460752303423488+27727588927875104),[w0_18,w0_5,w0_2,w0_15,w0_0,w0_1,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_19 : Safe z0 10 n0_19 := node333 (group (ends333 4) (group (ends333 12) done))
def n0_20 : St := ⟨1431655765,(((((((283205*576460752303423488+99794188522629477)*576460752303423488+329261008638514322)*576460752303423488+169206671441366585)*576460752303423488+82351536041150756)*576460752303423488+257330953653347218)*576460752303423488+164693998934192455)*576460752303423488+45746385500645408),[w0_19,w0_0,w0_5,w0_1,w0_2,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_20 : Safe z0 10 n0_20 := node333 (group (ends333 3) (group (ends333 7) (group (ends333 6) (group (ends333 5) (group (ends333 4) done)))))
def n0_21 : St := ⟨1431655765,(((((((275011*576460752303423488+99508315499141477)*576460752303423488+329258809615256722)*576460752303423488+169206671441366585)*576460752303423488+82351536041117988)*576460752303423488+257330953653330834)*576460752303423488+164693998934192455)*576460752303423488+45746385500645408),[w0_19,w0_15,w0_0,w0_5,w0_1,w0_2,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_21 : Safe z0 10 n0_21 := node333 (group (ends333 5) (group (ends333 8) done))
set_option maxRecDepth 100000 in
theorem h0_12 : Safe z0 11 n0_12 := node333 (one h0_13 (one h0_14 (group (ends333 2) (one h0_15 (one h0_16 (one h0_17 (group (ends333 2) (one h0_18 (one h0_19 (one h0_20 (one h0_21 done)))))))))))
def n0_22 : St := ⟨(24*576460752303423488+54255129628557504),(((((((307787*576460752303423488+82633011020318947)*576460752303423488+311112469173709937)*576460752303423488+160057652366577208)*576460752303423488+368259726188889876)*576460752303423488+255096191907865226)*576460752303423488+92064794141290949)*576460752303423488+63765251866896416),[w0_20,w0_1,w0_2,w0_0,w0_3,w0_4,w0_5]⟩
def n0_23 : St := ⟨(29*576460752303423488+210238627310660330),(((((((307655*576460752303423488+82065593226643683)*576460752303423488+311110270150452337)*576460752303423488+160056535675080248)*576460752303423488+368259726188824340)*576460752303423488+255096191906783882)*576460752303423488+92064794141290821)*576460752303423488+63765182073415712),[w0_21,w0_0,w0_1,w0_2,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_23 : Safe z0 10 n0_23 := node333 (group (ends333 11) (group (ends333 11) done))
def n0_24 : St := ⟨(31*576460752303423488+576460750871767722),(((((((291271*576460752303423488+82061195180124387)*576460752303423488+310967299270581361)*576460752303423488+160056535402383912)*576460752303423488+368259726186727188)*576460752303423488+183021001387843978)*576460752303423488+92055860609315141)*576460752303423488+45746385500645408),[w0_15,w0_0,w0_5,w0_20,w0_1,w0_2,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_24 : Safe z0 10 n0_24 := node333 (group (ends333 9) (group (ends333 9) done))
def n0_25 : St := ⟨4557430888798830399,(((((((307787*576460752303423488+82633011020318882)*576460752303423488+301964532430613616)*576460752303423488+443712960635113016)*576460752303423488+224109345016792844)*576460752303423488+253970012828148102)*576460752303423488+56027201029304773)*576460752303423488+63765251866896416),[w0_22,w0_1,w0_2,w0_0,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_25 : Safe z0 10 n0_25 := node333 (group (ends333 8) (group (ends333 11) done))
set_option maxRecDepth 100000 in
theorem h0_22 : Safe z0 11 n0_22 := node333 (group (ends333 2) (one h0_23 (group (ends333 1) (group (ends333 2) (group (ends333 6) (group (ends333 5) (group (ends333 4) (one h0_24 (one h0_25 (group (ends333 1) done))))))))))
def n0_26 : St := ⟨(31*576460752303423488+359440233789193468),(((((((307659*576460752303423488+64614144654325988)*576460752303423488+320260371011808337)*576460752303423488+164562351232944680)*576460752303423488+510123114585277724)*576460752303423488+184164776881496974)*576460752303423488+127539435152372163)*576460752303423488+63765251866896416),[w0_23,w0_1,w0_2,w0_0,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_26 : Safe z0 11 n0_26 := node333 (group (ends333 4) (group (ends333 5) (group (ends333 4) done)))
def n0_27 : St := ⟨(31*576460752303423488+562105309444505548),(((((((307787*576460752303423488+100651808633280741)*576460752303423488+329267605163158641)*576460752303423488+457366678848901688)*576460752303423488+514661357550978844)*576460752303423488+256222370921522062)*576460752303423488+128102387219714501)*576460752303423488+63765251866896416),[w0_10,w0_1,w0_0,w0_2,w0_4,w0_5]⟩
def n0_28 : St := ⟨(30*576460752303423488+54307906992009408),(((((((307787*576460752303423488+82633011003541667)*576460752303423488+311112469165321329)*576460752303423488+160058734698270264)*576460752303423488+512374364506834708)*576460752303423488+255096466718663562)*576460752303423488+92073590200750533)*576460752303423488+63765251866896416),[w0_24,w0_2,w0_1,w0_0,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_28 : Safe z0 10 n0_28 := node333 (group (ends333 9) (group (ends333 7) done))
def n0_29 : St := ⟨(31*576460752303423488+562105305152880640),(((((((299465*576460752303423488+100084391896565925)*576460752303423488+328983861889803345)*576460752303423488+169065916227750424)*576460752303423488+514625614828946700)*576460752303423488+110946089909690758)*576460752303423488+91492771002331587)*576460752303423488+27727658721355808),[w0_25,w0_10,w0_5,w0_1,w0_0,w0_2,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_29 : Safe z0 10 n0_29 := node333 (group (ends333 5) done)
def n0_30 : St := ⟨(31*576460752303423488+576460750871767722),(((((((291271*576460752303423488+100079992793086181)*576460752303423488+329122435260030065)*576460752303423488+457365561884708392)*576460752303423488+514661357548816156)*576460752303423488+184147180401500814)*576460752303423488+128093453687738693)*576460752303423488+45746385500645408),[w0_15,w0_0,w0_5,w0_10,w0_1,w0_2,w0_4]⟩
def n0_31 : St := ⟨1431655765,(((((((283077*576460752303423488+99794119769598181)*576460752303423488+329120236236772465)*576460752303423488+457365561884708392)*576460752303423488+514661357548783388)*576460752303423488+184147180401484430)*576460752303423488+128093453687738693)*576460752303423488+45746385500645408),[w0_19,w0_0,w0_5,w0_10,w0_1,w0_2,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_31 : Safe z0 9 n0_31 := node333 (group (ends333 1) (group (ends333 9) (group (ends333 8) (group (ends333 7) done))))
set_option maxRecDepth 100000 in
theorem h0_30 : Safe z0 10 n0_30 := node333 (group (ends333 7) (group (ends333 6) (group (ends333 5) (one h0_31 (group (ends333 1) done)))))
def n0_32 : St := ⟨(31*576460752303423488+576460752050778352),(((((((291399*576460752303423488+64332738396829860)*576460752303423488+320115236005289073)*576460752303423488+164562334052944424)*576460752303423488+510122564825270044)*576460752303423488+183021280493642382)*576460752303423488+92064656668774853)*576460752303423488+45746455294126112),[w0_18,w0_2,w0_5,w0_10,w0_1,w0_0,w0_4]⟩
def n0_33 : St := ⟨252645135,(((((((283205*576460752303423488+46313940767090852)*576460752303423488+320113036982031473)*576460752303423488+164562334052943400)*576460752303423488+507870765011584796)*576460752303423488+183021280492593806)*576460752303423488+92064656668774853)*576460752303423488+45746455294126112),[w0_26,w0_2,w0_5,w0_10,w0_1,w0_0,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_33 : Safe z0 9 n0_33 := node333 (group (ends333 2) (group (ends333 10) (group (ends333 9) (group (ends333 7) done))))
set_option maxRecDepth 100000 in
theorem h0_32 : Safe z0 10 n0_32 := node333 (group (ends333 7) (group (ends333 7) (group (ends333 5) (one h0_33 (group (ends333 1) done)))))
def n0_34 : St := ⟨14355442858917939,(((((((307659*576460752303423488+100651739897026725)*576460752303423488+329126832769805393)*576460752303423488+169065916500447784)*576460752303423488+514625614831043860)*576460752303423488+183038872614675338)*576460752303423488+91510638066282947)*576460752303423488+63765251866896416),[w0_27,w0_1,w0_0,w0_2,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_34 : Safe z0 10 n0_34 := node333 (group (ends333 7) (group (ends333 6) (group (ends333 5) (group (ends333 3) done))))
set_option maxRecDepth 100000 in
theorem h0_27 : Safe z0 11 n0_27 := node333 (group (ends333 2) (one h0_28 (group (ends333 2) (one h0_29 (group (ends333 2) (one h0_30 (one h0_32 (one h0_34 (group (ends333 1) done)))))))))
def n0_35 : St := ⟨(25*576460752303423488+345876447946080256),(((((((299593*576460752303423488+100084460649597221)*576460752303423488+329124634291545201)*576460752303423488+457365596244445736)*576460752303423488+370546719228839700)*576460752303423488+185255213312582282)*576460752303423488+164122113301311941)*576460752303423488+27727658721355808),[w0_28,w0_1,w0_5,w0_0,w0_2,w0_3,w0_4]⟩
def n0_36 : St := ⟨(29*576460752303423488+499599317517642410),(((((((299461*576460752303423488+99798517832894757)*576460752303423488+329122435268287601)*576460752303423488+457364479552948776)*576460752303423488+370546719228774164)*576460752303423488+185255213311500938)*576460752303423488+164122113301311813)*576460752303423488+27727588927875104),[w0_29,w0_0,w0_1,w0_5,w0_2,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_36 : Safe z0 10 n0_36 := node333 (group (ends333 4) (group (ends333 11) done))
def n0_37 : St := ⟨(31*576460752303423488+359440233587077360),(((((((299593*576460752303423488+82065663019858213)*576460752303423488+329124634291545201)*576460752303423488+457365596244445736)*576460752303423488+368294919415154452)*576460752303423488+185255213311533706)*576460752303423488+164122113301311941)*576460752303423488+27727658721355808),[w0_30,w0_1,w0_5,w0_0,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_37 : Safe z0 10 n0_37 := node333 (group (ends333 7) (group (ends333 3) done))
def n0_38 : St := ⟨(31*576460752303423488+359440233587077360),(((((((299593*576460752303423488+64046865390119140)*576460752303423488+320117435036804209)*576460752303423488+164561251721184808)*576460752303423488+366007926505228052)*576460752303423488+184129313403642506)*576460752303423488+128093316282347973)*576460752303423488+27727658721355808),[w0_30,w0_2,w0_1,w0_5,w0_0,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_38 : Safe z0 10 n0_38 := node333 (group (ends333 6) (group (ends333 8) done))
set_option maxRecDepth 100000 in
theorem h0_35 : Safe z0 11 n0_35 := node333 (one h0_36 (one h0_37 (one h0_38 (group (ends333 4) (group (ends333 2) (group (ends333 2) done))))))
def n0_39 : St := ⟨(31*576460752303423488+576460751444430028),(((((((291271*576460752303423488+100361468843800805)*576460752303423488+329122434731547729)*576460752303423488+169065950860250664)*576460752303423488+514626714344768796)*576460752303423488+185273080309424782)*576460752303423488+163559298639360451)*576460752303423488+45746455294126112),[w0_31,w0_1,w0_5,w0_0,w0_2,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_39 : Safe z0 11 n0_39 := node333 (group (ends333 8) done)
def n0_40 : St := ⟨(30*576460752303423488+67818907993374720),(((((((299721*576460752303423488+82065731756112099)*576460752303423488+311110236318934161)*576460752303423488+160059851117070889)*576460752303423488+80029350032984356)*576460752303423488+183003963320771218)*576460752303423488+92627471364288967)*576460752303423488+27727658721355808),[w0_32,w0_2,w0_5,w0_0,w0_1,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_40 : Safe z0 11 n0_40 := node333 (group (ends333 6) done)
def n0_41 : St := ⟨(31*576460752303423488+576460752050778352),(((((((291527*576460752303423488+64332807149861156)*576460752303423488+320256008407030929)*576460752303423488+452864195913026105)*576460752303423488+77812743317637412)*576460752303423488+256205053745505170)*576460752303423488+128665201915228615)*576460752303423488+45746455294126112),[w0_18,w0_2,w0_5,w0_0,w0_1,w0_3,w0_4]⟩
def n0_42 : St := ⟨(21*576460752303423488+192153583932711072),(((((((283075*576460752303423488+46027997983942948)*576460752303423488+320251610360515729)*576460752303423488+452861962530031161)*576460752303423488+75560943503919396)*576460752303423488+256205053743391634)*576460752303423488+128665201915228359)*576460752303423488+45746315707164704),[w0_33,w0_18,w0_0,w0_2,w0_5,w0_1,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_42 : Safe z0 10 n0_42 := node333 (group (ends333 5) (group (ends333 6) done))
def n0_43 : St := ⟨(31*576460752303423488+576460752219208442),(((((((283205*576460752303423488+45750990846699812)*576460752303423488+320253809383773329)*576460752303423488+452863079221528121)*576460752303423488+75560943503886628)*576460752303423488+256205053744423826)*576460752303423488+128665201915228487)*576460752303423488+45746385500645408),[w0_13,w0_0,w0_2,w0_5,w0_1,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_43 : Safe z0 10 n0_43 := node333 (group (ends333 1) (group (ends333 7) done))
def n0_44 : St := ⟨(25*576460752303423488+345876451179937984),(((((((291527*576460752303423488+64332807149861156)*576460752303423488+320115270918675601)*576460752303423488+452863096401398328)*576460752303423488+510158307545205020)*576460752303423488+256204774572630670)*576460752303423488+128656405822206407)*576460752303423488+45746455294126112),[w0_34,w0_2,w0_5,w0_0,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_44 : Safe z0 10 n0_44 := node333 (group (ends333 6) (group (ends333 7) done))
def n0_45 : St := ⟨(25*576460752303423488+345876451179937984),(((((((283333*576460752303423488+46314009520122148)*576460752303423488+320113071895418001)*576460752303423488+452863096401397304)*576460752303423488+507906507731519772)*576460752303423488+256204774571582094)*576460752303423488+128656405822206407)*576460752303423488+45746455294126112),[w0_34,w0_18,w0_2,w0_5,w0_0,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_45 : Safe z0 10 n0_45 := node333 (group (ends333 8) (group (ends333 6) done))
def n0_46 : St := ⟨(25*576460752303423488+345876451179937984),(((((((291399*576460752303423488+64332738413607140)*576460752303423488+319974498525322353)*576460752303423488+164561251721251368)*576460752303423488+366007926507325204)*576460752303423488+184146901294719370)*576460752303423488+128084657628279237)*576460752303423488+45746455294126112),[w0_34,w0_1,w0_2,w0_5,w0_0,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_46 : Safe z0 10 n0_46 := node333 (group (ends333 12) (group (ends333 12) done))
def n0_47 : St := ⟨(25*576460752303423488+345876451179937984),(((((((283205*576460752303423488+46313940783868132)*576460752303423488+319972299502064753)*576460752303423488+164561251721250344)*576460752303423488+363756126693639956)*576460752303423488+184146901293670794)*576460752303423488+128084657628279237)*576460752303423488+45746455294126112),[w0_34,w0_18,w0_1,w0_2,w0_5,w0_0,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_47 : Safe z0 10 n0_47 := node333 (group (ends333 3) (group (ends333 12) (group (ends333 10) done)))
def n0_48 : St := ⟨(31*576460752303423488+576179281368973312),(((((((283333*576460752303423488+46032534543411427)*576460752303423488+320113071358415985)*576460752303423488+164633819757119032)*576460752303423488+507870773467269404)*576460752303423488+184147459706528402)*576460752303423488+92636404895740359)*576460752303423488+27732056784640032),[w0_35,w0_18,w0_2,w0_5,w0_0,w0_1,w0_3]⟩
set_option maxRecDepth 100000 in
theorem h0_48 : Safe z0 10 n0_48 := node333 (group (ends333 9) done)
def n0_49 : St := ⟨252645135,(((((((283333*576460752303423488+46314009520122148)*576460752303423488+320253809383773329)*576460752303423488+452864195913025081)*576460752303423488+75560943503952164)*576460752303423488+256205053744456594)*576460752303423488+128665201915228615)*576460752303423488+45746455294126112),[w0_26,w0_2,w0_5,w0_0,w0_1,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_49 : Safe z0 10 n0_49 := node333 (group (ends333 2) (group (ends333 8) (group (ends333 9) (group (ends333 6) (group (ends333 3) done)))))
def n0_50 : St := ⟨252645135,(((((((275139*576460752303423488+28295211890383140)*576460752303423488+320251610360515729)*576460752303423488+452864195913024057)*576460752303423488+73309143690266916)*576460752303423488+256205053743408018)*576460752303423488+128665201915228615)*576460752303423488+45746455294126112),[w0_26,w0_18,w0_2,w0_5,w0_0,w0_1,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_50 : Safe z0 10 n0_50 := node333 (group (ends333 5) (group (ends333 5) done))
set_option maxRecDepth 100000 in
theorem h0_41 : Safe z0 11 n0_41 := node333 (group (ends333 1) (one h0_42 (one h0_43 (group (ends333 1) (one h0_44 (one h0_45 (one h0_46 (one h0_47 (group (ends333 3) (one h0_48 (one h0_49 (one h0_50 done))))))))))))
def n0_51 : St := ⟨6148914691236517205,(((((((307785*576460752303423488+100365934569609573)*576460752303423488+329406178541642898)*576460752303423488+169206671714062921)*576460752303423488+82351536043313444)*576460752303423488+329406144172319890)*576460752303423488+164702932466168135)*576460752303423488+63765182073415712),[w0_36,w0_1,w0_2,w0_3,w0_4,w0_5]⟩
def n0_52 : St := ⟨4919131752989213764,(((((((307525*576460752303423488+99798448039680293)*576460752303423488+329122469636676721)*576460752303423488+457364462645842488)*576460752303423488+370546719232935700)*576460752303423488+257347991720452746)*576460752303423488+164122388179218629)*576460752303423488+63765112279935008),[w0_37,w0_36,w0_1,w0_2,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_52 : Safe z0 10 n0_52 := node333 (group (ends333 4) (group (ends333 12) done))
def n0_53 : St := ⟨(24*576460752303423488+54255129628557504),(((((((307657*576460752303423488+82347068203616483)*576460752303423488+311110270150452337)*576460752303423488+160056535675080248)*576460752303423488+368259726188857108)*576460752303423488+255096191906800266)*576460752303423488+92064794141290821)*576460752303423488+63765182073415712),[w0_20,w0_1,w0_2,w0_36,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_53 : Safe z0 10 n0_53 := node333 (group (ends333 7) (group (ends333 12) done))
def n0_54 : St := ⟨(31*576460752303423488+562105309444505548),(((((((307657*576460752303423488+100365865816578277)*576460752303423488+329265406139901041)*576460752303423488+457365562157404728)*576460752303423488+514661357550946076)*576460752303423488+256222370920457102)*576460752303423488+128102387219714373)*576460752303423488+63765182073415712),[w0_10,w0_1,w0_36,w0_2,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_54 : Safe z0 10 n0_54 := node333 (group (ends333 5) (group (ends333 5) done))
def n0_55 : St := ⟨(25*576460752303423488+345876447946080256),(((((((299463*576460752303423488+99798517832894757)*576460752303423488+329122435268287601)*576460752303423488+457364479552948776)*576460752303423488+370546719228806932)*576460752303423488+185255213311517322)*576460752303423488+164122113301311813)*576460752303423488+27727588927875104),[w0_28,w0_1,w0_5,w0_36,w0_2,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_55 : Safe z0 10 n0_55 := node333 (group (ends333 7) done)
def n0_56 : St := ⟨(31*576460752303423488+576460752050778352),(((((((291397*576460752303423488+64046864333158692)*576460752303423488+320253809383773329)*576460752303423488+452863079221529145)*576460752303423488+77812743317604644)*576460752303423488+256205053744440210)*576460752303423488+128665201915228487)*576460752303423488+45746385500645408),[w0_18,w0_2,w0_5,w0_36,w0_1,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_56 : Safe z0 10 n0_56 := node333 (group (ends333 2) (group (ends333 7) done))
def n0_57 : St := ⟨(21*576460752303423488+192153584101141162),(((((((307655*576460752303423488+100079991752907109)*576460752303423488+329403979518385298)*576460752303423488+169205555022565961)*576460752303423488+82351536043280676)*576460752303423488+329406144171254930)*576460752303423488+164702932466168007)*576460752303423488+63765112279935008),[w0_0,w0_1,w0_2,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_57 : Safe z0 10 n0_57 := node333 (group (ends333 7) done)
set_option maxRecDepth 100000 in
theorem h0_51 : Safe z0 11 n0_51 := node333 (one h0_52 (group (ends333 1) (group (ends333 2) (one h0_53 (group (ends333 1) (one h0_54 (one h0_55 (group (ends333 2) (one h0_56 (one h0_57 done))))))))))
def n0_58 : St := ⟨6148914691236517205,(((((((307655*576460752303423488+100079991752907109)*576460752303423488+329403979518385298)*576460752303423488+169205555022565961)*576460752303423488+82351536043280676)*576460752303423488+329406144171254930)*576460752303423488+164702932466168007)*576460752303423488+63765112279935008),[w0_36,w0_0,w0_1,w0_2,w0_3,w0_4,w0_5]⟩
def n0_59 : St := ⟨4919131752989213764,(((((((307525*576460752303423488+99798448039680293)*576460752303423488+329122469636676721)*576460752303423488+457364462645842488)*576460752303423488+370546719232935700)*576460752303423488+257347991720452746)*576460752303423488+164122388179218629)*576460752303423488+63765112279935008),[w0_37,w0_1,w0_0,w0_2,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_59 : Safe z0 10 n0_59 := node333 (group (ends333 6) (group (ends333 12) done))
def n0_60 : St := ⟨(31*576460752303423488+214759888113040122),(((((((307653*576460752303423488+63765320636709156)*576460752303423488+320396780263644305)*576460752303423488+452861962802727497)*576460752303423488+77812743319636260)*576460752303423488+328280244263347346)*576460752303423488+128674135447204039)*576460752303423488+63765112279935008),[w0_11,w0_2,w0_36,w0_1,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_60 : Safe z0 10 n0_60 := node333 (group (ends333 1) (group (ends333 9) done))
def n0_61 : St := ⟨(31*576460752303423488+576460750871767722),(((((((291269*576460752303423488+99794118729415013)*576460752303423488+329261008638514322)*576460752303423488+169205554749869625)*576460752303423488+82351536041150756)*576460752303423488+257330953652298642)*576460752303423488+164693998934192327)*576460752303423488+45746315707164704),[w0_15,w0_5,w0_36,w0_1,w0_2,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_61 : Safe z0 10 n0_61 := node333 (group (ends333 2) (group (ends333 9) done))
def n0_62 : St := ⟨(24*576460752303423488+54255129628557504),(((((((307527*576460752303423488+82061125386914019)*576460752303423488+311108071127194737)*576460752303423488+160055418983583288)*576460752303423488+368259726188824340)*576460752303423488+255096191905735306)*576460752303423488+92064794141290693)*576460752303423488+63765112279935008),[w0_20,w0_1,w0_2,w0_36,w0_0,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_62 : Safe z0 10 n0_62 := node333 (group (ends333 4) (group (ends333 11) done))
def n0_63 : St := ⟨(31*576460752303423488+562105309444505548),(((((((307527*576460752303423488+100079922999875813)*576460752303423488+329263207116643441)*576460752303423488+457364445465907768)*576460752303423488+514661357550913308)*576460752303423488+256222370919392142)*576460752303423488+128102387219714245)*576460752303423488+63765112279935008),[w0_10,w0_1,w0_36,w0_0,w0_2,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_63 : Safe z0 10 n0_63 := node333 (group (ends333 2) (group (ends333 7) (group (ends333 3) done)))
def n0_64 : St := ⟨(25*576460752303423488+345876447946080256),(((((((299333*576460752303423488+99512575016192293)*576460752303423488+329120236245030001)*576460752303423488+457363362861451816)*576460752303423488+370546719228774164)*576460752303423488+185255213310452362)*576460752303423488+164122113301311685)*576460752303423488+27727519134394400),[w0_28,w0_1,w0_5,w0_36,w0_0,w0_2,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_64 : Safe z0 10 n0_64 := node333 (group (ends333 10) done)
set_option maxRecDepth 100000 in
theorem h0_58 : Safe z0 11 n0_58 := node333 (one h0_59 (group (ends333 1) (group (ends333 3) (one h0_60 (one h0_61 (one h0_62 (group (ends333 1) (one h0_63 (one h0_64 (group (ends333 3) done))))))))))
def n0_65 : St := ⟨3689348814741910323,(((((((307787*576460752303423488+100651808650058021)*576460752303423488+329267605171547249)*576460752303423488+457366696028836408)*576460752303423488+514661907308889884)*576460752303423488+257348270895473550)*576460752303423488+164131184272241093)*576460752303423488+63765251866896416),[w0_38,w0_0,w0_2,w0_3,w0_4,w0_5]⟩
def n0_66 : St := ⟨(31*576460752303423488+576460748867449651),(((((((291271*576460752303423488+100361468843800805)*576460752303423488+328981662875065425)*576460752303423488+169063751564365336)*576460752303423488+226396338193057036)*576460752303423488+113214932220715398)*576460752303423488+163550502546338243)*576460752303423488+45746455294126112),[w0_39,w0_38,w0_5,w0_0,w0_2,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_66 : Safe z0 10 n0_66 := node333 (group (ends333 2) (group (ends333 9) done))
def n0_67 : St := ⟨(31*576460752303423488+214759888113040122),(((((((307655*576460752303423488+64051194717157604)*576460752303423488+320258206893548657)*576460752303423488+164561234814077496)*576460752303423488+510123114585212700)*576460752303423488+256222370986501006)*576460752303423488+128102387253276997)*576460752303423488+63765182073415712),[w0_11,w0_0,w0_2,w0_38,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_67 : Safe z0 10 n0_67 := node333 (group (ends333 7) (group (ends333 6) done))
def n0_68 : St := ⟨(31*576460752303423488+576460750871767722),(((((((291271*576460752303423488+100079992809863461)*576460752303423488+329122435268418673)*576460752303423488+457365579064643112)*576460752303423488+514661907306727196)*576460752303423488+185273080375452302)*576460752303423488+164122250740265285)*576460752303423488+45746385500645408),[w0_15,w0_0,w0_5,w0_38,w0_2,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_68 : Safe z0 10 n0_68 := node333 (group (ends333 7) (group (ends333 5) done))
def n0_69 : St := ⟨(31*576460752303423488+576460752050778352),(((((((291399*576460752303423488+64332738413607140)*576460752303423488+320115236013677681)*576460752303423488+164562351232879144)*576460752303423488+510123114583181084)*576460752303423488+184147180467593870)*576460752303423488+128093453721301445)*576460752303423488+45746455294126112),[w0_18,w0_2,w0_5,w0_38,w0_0,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_69 : Safe z0 10 n0_69 := node333 (group (ends333 2) (group (ends333 8) (group (ends333 4) done)))
def n0_70 : St := ⟨6148914691236517205,(((((((307657*576460752303423488+100365865833355557)*576460752303423488+329265406148289649)*576460752303423488+457365579337339448)*576460752303423488+514661907308857116)*576460752303423488+257348270894408590)*576460752303423488+164131184272240965)*576460752303423488+63765182073415712),[w0_36,w0_38,w0_2,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_70 : Safe z0 10 n0_70 := node333 (group (ends333 3) (group (ends333 8) done))
def n0_71 : St := ⟨6148914691236517205,(((((((307527*576460752303423488+100079923016653093)*576460752303423488+329263207125032049)*576460752303423488+457364462645842488)*576460752303423488+514661907308824348)*576460752303423488+257348270893343630)*576460752303423488+164131184272240837)*576460752303423488+63765112279935008),[w0_36,w0_0,w0_38,w0_2,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_71 : Safe z0 10 n0_71 := node333 (group (ends333 5) (group (ends333 8) done))
set_option maxRecDepth 100000 in
theorem h0_65 : Safe z0 11 n0_65 := node333 (group (ends333 2) (group (ends333 3) (one h0_66 (group (ends333 1) (one h0_67 (group (ends333 1) (one h0_68 (group (ends333 1) (one h0_69 (group (ends333 2) (one h0_70 (one h0_71 done))))))))))))
def n0_72 : St := ⟨3689348814741910323,(((((((307659*576460752303423488+100651739913804005)*576460752303423488+329126832778194001)*576460752303423488+169064851348689448)*576460752303423488+370511526271010068)*576460752303423488+185290397617562250)*576460752303423488+163559436078313923)*576460752303423488+63765251866896416),[w0_38,w0_1,w0_0,w0_2,w0_3,w0_4,w0_5]⟩
def n0_73 : St := ⟨3472328296227680304,(((((((307531*576460752303423488+82632873547810979)*576460752303423488+311112399363714096)*576460752303423488+448217659228851736)*576460752303423488+368224533226865428)*576460752303423488+110981003697791626)*576460752303423488+90938889939481025)*576460752303423488+63765251866896416),[w0_40,w0_2,w0_1,w0_0,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_73 : Safe z0 10 n0_73 := node333 (group (ends333 1) (group (ends333 9) done))
def n0_74 : St := ⟨(31*576460752303423488+576460748867449651),(((((((291271*576460752303423488+100361468843800805)*576460752303423488+328981662875065425)*576460752303423488+169063751564365336)*576460752303423488+226396338193057036)*576460752303423488+113214932220715398)*576460752303423488+163550502546338243)*576460752303423488+45746455294126112),[w0_39,w0_5,w0_1,w0_0,w0_2,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_74 : Safe z0 10 n0_74 := node333 (group (ends333 7) (group (ends333 6) done))
def n0_75 : St := ⟨(31*576460752303423488+562105309444505548),(((((((307659*576460752303423488+100651739897026725)*576460752303423488+329126832769805393)*576460752303423488+169064834168754728)*576460752303423488+370510976513099028)*576460752303423488+184164497643610762)*576460752303423488+127530639025787331)*576460752303423488+63765251866896416),[w0_10,w0_38,w0_0,w0_2,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_75 : Safe z0 10 n0_75 := node333 (group (ends333 5) (group (ends333 5) done))
def n0_76 : St := ⟨(25*576460752303423488+345876447946080256),(((((((299465*576460752303423488+100084391913343205)*576460752303423488+328983861898191953)*576460752303423488+169063751564298776)*576460752303423488+226396338190959884)*576460752303423488+113197340034670982)*576460752303423488+163550365107384771)*576460752303423488+27727658721355808),[w0_28,w0_5,w0_38,w0_0,w0_2,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_76 : Safe z0 10 n0_76 := node333 (group (ends333 1) (group (ends333 8) done))
def n0_77 : St := ⟨(31*576460752303423488+214759888113040122),(((((((307527*576460752303423488+64051125980903588)*576460752303423488+320117434500195408)*576460752303423488+452720142437354024)*576460752303423488+365972733547332884)*576460752303423488+184164497708589706)*576460752303423488+127530639059349827)*576460752303423488+63765182073415712),[w0_11,w0_0,w0_2,w0_38,w0_1,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_77 : Safe z0 10 n0_77 := node333 (group (ends333 4) (group (ends333 8) (group (ends333 6) (group (ends333 5) done))))
def n0_78 : St := ⟨(31*576460752303423488+576460750871767722),(((((((291143*576460752303423488+100079924073609445)*576460752303423488+328981662875065425)*576460752303423488+169063734384496152)*576460752303423488+370511526268847380)*576460752303423488+113215207097541002)*576460752303423488+163550502546338115)*576460752303423488+45746385500645408),[w0_15,w0_0,w0_5,w0_38,w0_1,w0_2,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_78 : Safe z0 10 n0_78 := node333 (group (ends333 9) (group (ends333 7) done))
def n0_79 : St := ⟨(31*576460752303423488+576460752050778352),(((((((291271*576460752303423488+64332669677353124)*576460752303423488+319974463620324432)*576460752303423488+452721258856155672)*576460752303423488+365972733545301268)*576460752303423488+112089307189682570)*576460752303423488+127521705527374275)*576460752303423488+45746455294126112),[w0_18,w0_2,w0_5,w0_38,w0_1,w0_0,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_79 : Safe z0 10 n0_79 := node333 (group (ends333 9) (group (ends333 6) done))
def n0_80 : St := ⟨6148914691236517205,(((((((307529*576460752303423488+100365797097101541)*576460752303423488+329124633754936401)*576460752303423488+169063734657192488)*576460752303423488+370511526270977300)*576460752303423488+185290397616497290)*576460752303423488+163559436078313795)*576460752303423488+63765182073415712),[w0_36,w0_38,w0_1,w0_2,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_80 : Safe z0 10 n0_80 := node333 (group (ends333 6) (group (ends333 8) (group (ends333 7) done)))
def n0_81 : St := ⟨6148914691236517205,(((((((307399*576460752303423488+100079854280399077)*576460752303423488+329122434731678801)*576460752303423488+169062617965695528)*576460752303423488+370511526270944532)*576460752303423488+185290397615432330)*576460752303423488+163559436078313667)*576460752303423488+63765112279935008),[w0_36,w0_0,w0_38,w0_1,w0_2,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_81 : Safe z0 10 n0_81 := node333 (group (ends333 4) (group (ends333 7) (group (ends333 9) done)))
set_option maxRecDepth 100000 in
theorem h0_72 : Safe z0 11 n0_72 := node333 (group (ends333 3) (one h0_73 (group (ends333 3) (one h0_74 (group (ends333 2) (group (ends333 5) (one h0_75 (group (ends333 1) (one h0_76 (group (ends333 3) (one h0_77 (group (ends333 1) (one h0_78 (group (ends333 1) (one h0_79 (one h0_80 (one h0_81 done)))))))))))))))))
def n0_82 : St := ⟨1085102592571150095,(((((((307915*576460752303423488+82633079756572964)*576460752303423488+320401178310159505)*576460752303423488+452864196185722441)*576460752303423488+80064543133419812)*576460752303423488+328280244265493650)*576460752303423488+128674135447204295)*576460752303423488+63765251866896416),[w0_41,w0_0,w0_1,w0_3,w0_4,w0_5]⟩
def n0_83 : St := ⟨(25*576460752303423488+562896969896284111),(((((((307659*576460752303423488+64614144654325922)*576460752303423488+302245972502326352)*576460752303423488+443715159385737768)*576460752303423488+510087921354818844)*576460752303423488+181912977067811726)*576460752303423488+55481841114444227)*576460752303423488+63765251866896416),[w0_42,w0_41,w0_1,w0_0,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_83 : Safe z0 10 n0_83 := node333 (group (ends333 4) (group (ends333 12) done))
def n0_84 : St := ⟨(31*576460752303423488+508905727084986127),(((((((307915*576460752303423488+64614213407357090)*576460752303423488+311393979055418481)*576460752303423488+155556234582526537)*576460752303423488+77777000465582372)*576460752303423488+327154344357602450)*576460752303423488+92082386293772743)*576460752303423488+63765251866896416),[w0_43,w0_41,w0_0,w0_1,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_84 : Safe z0 10 n0_84 := node333 (group (ends333 3) (group (ends333 10) done))
def n0_85 : St := ⟨(31*576460752303423488+576460750871767722),(((((((291399*576460752303423488+82061263916378404)*576460752303423488+320256008407030929)*576460752303423488+452863079221529145)*576460752303423488+80064543131257124)*576460752303423488+256205053745472402)*576460752303423488+128665201915228487)*576460752303423488+45746385500645408),[w0_15,w0_0,w0_5,w0_41,w0_1,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_85 : Safe z0 10 n0_85 := node333 (group (ends333 4) (group (ends333 7) done))
def n0_86 : St := ⟨(31*576460752303423488+562105309444505548),(((((((307787*576460752303423488+82633011003541668)*576460752303423488+320260405908417649)*576460752303423488+164562334325640760)*576460752303423488+512374364641052444)*576460752303423488+255096471013630862)*576460752303423488+92073590200750533)*576460752303423488+63765251866896416),[w0_10,w0_1,w0_41,w0_0,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_86 : Safe z0 10 n0_86 := node333 (group (ends333 4) (group (ends333 8) done))
def n0_87 : St := ⟨6148914691236517205,(((((((307785*576460752303423488+82347136939870500)*576460752303423488+320398979286901905)*576460752303423488+452863079494225481)*576460752303423488+80064543133387044)*576460752303423488+328280244264428690)*576460752303423488+128674135447204167)*576460752303423488+63765182073415712),[w0_36,w0_41,w0_1,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_87 : Safe z0 10 n0_87 := node333 (group (ends333 1) (group (ends333 5) (group (ends333 7) done)))
def n0_88 : St := ⟨6148914691236517205,(((((((307655*576460752303423488+82061194123168036)*576460752303423488+320396780263644305)*576460752303423488+452861962802728521)*576460752303423488+80064543133354276)*576460752303423488+328280244263363730)*576460752303423488+128674135447204039)*576460752303423488+63765112279935008),[w0_36,w0_0,w0_41,w0_1,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_88 : Safe z0 10 n0_88 := node333 (group (ends333 5) (group (ends333 9) done))
def n0_89 : St := ⟨3689348814741910323,(((((((307787*576460752303423488+82633011020318948)*576460752303423488+320260405916806257)*576460752303423488+164562351505575480)*576460752303423488+512374914398963484)*576460752303423488+256222370987582350)*576460752303423488+128102387253277125)*576460752303423488+63765251866896416),[w0_38,w0_41,w0_0,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_89 : Safe z0 10 n0_89 := node333 (group (ends333 10) (group (ends333 7) done))
def n0_90 : St := ⟨3689348814741910323,(((((((307659*576460752303423488+82632942284064932)*576460752303423488+320119633523453008)*576460752303423488+452721259128852008)*576460752303423488+368224533361083668)*576460752303423488+184164497709671050)*576460752303423488+127530639059349955)*576460752303423488+63765251866896416),[w0_38,w0_1,w0_41,w0_0,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_90 : Safe z0 10 n0_90 := node333 (group (ends333 4) (group (ends333 11) (group (ends333 8) done)))
set_option maxRecDepth 100000 in
theorem h0_82 : Safe z0 11 n0_82 := node333 (group (ends333 3) (one h0_83 (one h0_84 (group (ends333 1) (group (ends333 4) (one h0_85 (one h0_86 (group (ends333 1) (group (ends333 3) (one h0_87 (one h0_88 (one h0_89 (one h0_90 done)))))))))))))
def n0_91 : St := ⟨1085102592571150095,(((((((307915*576460752303423488+64614282126833891)*576460752303423488+311393979055418513)*576460752303423488+160059851662461513)*576460752303423488+77777550223493412)*576460752303423488+327154344357602450)*576460752303423488+92645338428240327)*576460752303423488+63765251866896416),[w0_41,w0_2,w0_0,w0_1,w0_3,w0_4,w0_5]⟩
def n0_92 : St := ⟨(25*576460752303423488+562896969896284111),(((((((307659*576460752303423488+64614144654325922)*576460752303423488+302245972502326352)*576460752303423488+443715159385737768)*576460752303423488+510087921354818844)*576460752303423488+181912977067811726)*576460752303423488+55481841114444227)*576460752303423488+63765251866896416),[w0_42,w0_1,w0_2,w0_0,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_92 : Safe z0 10 n0_92 := node333 (group (ends333 10) (group (ends333 9) done))
def n0_93 : St := ⟨(31*576460752303423488+508905727084986127),(((((((307915*576460752303423488+64614213407357090)*576460752303423488+311393979055418481)*576460752303423488+155556234582526537)*576460752303423488+77777000465582372)*576460752303423488+327154344357602450)*576460752303423488+92082386293772743)*576460752303423488+63765251866896416),[w0_43,w0_2,w0_0,w0_1,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_93 : Safe z0 10 n0_93 := node333 (group (ends333 3) (group (ends333 8) (group (ends333 5) done)))
def n0_94 : St := ⟨(31*576460752303423488+214759888113040122),(((((((307783*576460752303423488+46032465823672547)*576460752303423488+311391780032160913)*576460752303423488+160058734970963529)*576460752303423488+75525750409742628)*576460752303423488+327154344356521106)*576460752303423488+92645338428240199)*576460752303423488+63765182073415712),[w0_11,w0_0,w0_41,w0_1,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_94 : Safe z0 10 n0_94 := node333 (group (ends333 2) (group (ends333 10) done))
def n0_95 : St := ⟨(24*576460752303423488+54255129628557504),(((((((307787*576460752303423488+64614213390579874)*576460752303423488+302105269918968944)*576460752303423488+443714060146739768)*576460752303423488+365972733278963476)*576460752303423488+253970291999974026)*576460752303423488+56035997122326981)*576460752303423488+63765251866896416),[w0_20,w0_1,w0_41,w0_0,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_95 : Safe z0 10 n0_95 := node333 (group (ends333 8) (group (ends333 10) done))
def n0_96 : St := ⟨(31*576460752303423488+576460752050778352),(((((((291527*576460752303423488+46314009520122083)*576460752303423488+311248809152289937)*576460752303423488+160059851389765177)*576460752303423488+75525750407711012)*576460752303423488+255079153837613970)*576460752303423488+92636404896264647)*576460752303423488+45746455294126112),[w0_18,w0_5,w0_41,w0_0,w0_1,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_96 : Safe z0 10 n0_96 := node333 (group (ends333 6) (group (ends333 6) done))
def n0_97 : St := ⟨(31*576460752303423488+576460750871767722),(((((((291399*576460752303423488+64042466286639331)*576460752303423488+311248809152289937)*576460752303423488+160058734698268217)*576460752303423488+77777550221330724)*576460752303423488+255079153837581202)*576460752303423488+92636404896264519)*576460752303423488+45746385500645408),[w0_15,w0_0,w0_5,w0_41,w0_2,w0_1,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_97 : Safe z0 10 n0_97 := node333 (group (ends333 10) (group (ends333 6) done))
def n0_98 : St := ⟨(31*576460752303423488+562105309444505548),(((((((307787*576460752303423488+64614213373802595)*576460752303423488+311253206653676656)*576460752303423488+448218742105803320)*576460752303423488+510087371731126044)*576460752303423488+253970571105739662)*576460752303423488+56044793181786565)*576460752303423488+63765251866896416),[w0_10,w0_1,w0_41,w0_2,w0_0,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_98 : Safe z0 10 n0_98 := node333 (group (ends333 4) (group (ends333 8) (group (ends333 3) done)))
def n0_99 : St := ⟨6148914691236517205,(((((((307785*576460752303423488+64328339310131427)*576460752303423488+311391780032160913)*576460752303423488+160058734970964553)*576460752303423488+77777550223460644)*576460752303423488+327154344356537490)*576460752303423488+92645338428240199)*576460752303423488+63765182073415712),[w0_36,w0_41,w0_2,w0_1,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_99 : Safe z0 10 n0_99 := node333 (group (ends333 7) (group (ends333 7) (group (ends333 7) done)))
def n0_100 : St := ⟨6148914691236517205,(((((((307655*576460752303423488+64042396493428963)*576460752303423488+311389581008903313)*576460752303423488+160057618279467593)*576460752303423488+77777550223427876)*576460752303423488+327154344355472530)*576460752303423488+92645338428240071)*576460752303423488+63765112279935008),[w0_36,w0_0,w0_41,w0_2,w0_1,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_100 : Safe z0 10 n0_100 := node333 (group (ends333 6) (group (ends333 9) done))
def n0_101 : St := ⟨3689348814741910323,(((((((307787*576460752303423488+64614213390579875)*576460752303423488+311253206662065264)*576460752303423488+448218759285738040)*576460752303423488+510087921489037084)*576460752303423488+255096471079691150)*576460752303423488+92073590234313157)*576460752303423488+63765251866896416),[w0_38,w0_41,w0_2,w0_0,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_101 : Safe z0 10 n0_101 := node333 (group (ends333 4) (group (ends333 9) (group (ends333 8) done)))
def n0_102 : St := ⟨3689348814741910323,(((((((307659*576460752303423488+64614144654325859)*576460752303423488+311112434268712016)*576460752303423488+159916914605591080)*576460752303423488+365937540451157268)*576460752303423488+183038597801779850)*576460752303423488+91501842040385987)*576460752303423488+63765251866896416),[w0_38,w0_1,w0_41,w0_2,w0_0,w0_3,w0_4,w0_5]⟩
set_option maxRecDepth 100000 in
theorem h0_102 : Safe z0 10 n0_102 := node333 (group (ends333 2) (group (ends333 8) (group (ends333 7) done)))
set_option maxRecDepth 100000 in
theorem h0_91 : Safe z0 11 n0_91 := node333 (group (ends333 1) (group (ends333 5) (one h0_92 (group (ends333 1) (one h0_93 (group (ends333 2) (group (ends333 5) (one h0_94 (group (ends333 1) (one h0_95 (group (ends333 5) (one h0_96 (group (ends333 1) (group (ends333 3) (one h0_97 (one h0_98 (group (ends333 2) (one h0_99 (one h0_100 (one h0_101 (one h0_102 done)))))))))))))))))))))
def n0_103 : St := ⟨4294967295,(((((((299721*576460752303423488+100366004362824037)*576460752303423488+329265406685029522)*576460752303423488+169207788132863545)*576460752303423488+82351536041249060)*576460752303423488+257330953654444946)*576460752303423488+164693998934192583)*576460752303423488+45746455294126112),[w0_44,w0_0,w0_1,w0_2,w0_3,w0_4]⟩
def n0_104 : St := ⟨3435973836,(((((((283205*576460752303423488+100075664556566821)*576460752303423488+328979464388547697)*576460752303423488+457365595971815960)*576460752303423488+370546719228839700)*576460752303423488+113197614979686794)*576460752303423488+164113317208289733)*576460752303423488+27727658721355808),[w0_45,w0_44,w0_1,w0_0,w0_2,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_104 : Safe z0 10 n0_104 := node333 (group (ends333 4) (group (ends333 11) done))
def n0_105 : St := ⟨6148914691236517205,(((((((299591*576460752303423488+100080061546121573)*576460752303423488+329263207661771922)*576460752303423488+169206671441366585)*576460752303423488+82351536041216292)*576460752303423488+257330953653379986)*576460752303423488+164693998934192455)*576460752303423488+45746385500645408),[w0_36,w0_44,w0_1,w0_2,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_105 : Safe z0 10 n0_105 := node333 (group (ends333 1) (group (ends333 8) done))
def n0_106 : St := ⟨6148914691236517205,(((((((299461*576460752303423488+99794118729419109)*576460752303423488+329261008638514322)*576460752303423488+169205554749869625)*576460752303423488+82351536041183524)*576460752303423488+257330953652315026)*576460752303423488+164693998934192327)*576460752303423488+45746315707164704),[w0_36,w0_0,w0_44,w0_1,w0_2,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_106 : Safe z0 10 n0_106 := node333 (group (ends333 1) (group (ends333 9) done))
def n0_107 : St := ⟨3689348814741910323,(((((((299465*576460752303423488+100365866890316005)*576460752303423488+328983861898323025)*576460752303423488+169064851075993112)*576460752303423488+370511526268912916)*576460752303423488+113215207098622346)*576460752303423488+163550502546338243)*576460752303423488+45746455294126112),[w0_38,w0_1,w0_44,w0_0,w0_2,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_107 : Safe z0 10 n0_107 := node333 (group (ends333 5) (group (ends333 11) done))
def n0_108 : St := ⟨1085102592571150095,(((((((299721*576460752303423488+82347206733084964)*576460752303423488+320258207430288529)*576460752303423488+452864195913026105)*576460752303423488+80064543131322660)*576460752303423488+256205053746553746)*576460752303423488+128665201915228615)*576460752303423488+45746455294126112),[w0_41,w0_44,w0_0,w0_1,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_108 : Safe z0 10 n0_108 := node333 (group (ends333 6) (group (ends333 7) (group (ends333 3) done)))
def n0_109 : St := ⟨1085102592571150095,(((((((299721*576460752303423488+64328409103345891)*576460752303423488+311251008175547537)*576460752303423488+160059851389765177)*576460752303423488+77777550221396260)*576460752303423488+255079153838662546)*576460752303423488+92636404896264647)*576460752303423488+45746455294126112),[w0_41,w0_2,w0_44,w0_0,w0_1,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_109 : Safe z0 10 n0_109 := node333 (group (ends333 2) (group (ends333 7) (group (ends333 9) (group (ends333 5) done))))
set_option maxRecDepth 100000 in
theorem h0_103 : Safe z0 11 n0_103 := node333 (group (ends333 1) (one h0_104 (group (ends333 1) (group (ends333 3) (group (ends333 2) (group (ends333 3) (one h0_105 (one h0_106 (group (ends333 1) (one h0_107 (one h0_108 (one h0_109 done))))))))))))
def n0_110 : St := ⟨4294967295,(((((((291527*576460752303423488+100080131339336037)*576460752303423488+329122435805158546)*576460752303423488+169207787860167209)*576460752303423488+82351536039151908)*576460752303423488+185255763135505042)*576460752303423488+164685065402216903)*576460752303423488+27727658721355808),[w0_44,w0_5,w0_0,w0_1,w0_2,w0_3,w0_4]⟩
def n0_111 : St := ⟨3435973836,(((((((283205*576460752303423488+100075664556566821)*576460752303423488+328979464388547697)*576460752303423488+457365595971815960)*576460752303423488+370546719228839700)*576460752303423488+113197614979686794)*576460752303423488+164113317208289733)*576460752303423488+27727658721355808),[w0_45,w0_1,w0_5,w0_0,w0_2,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_111 : Safe z0 10 n0_111 := node333 (group (ends333 10) (group (ends333 9) done))
def n0_112 : St := ⟨4042322160,(((((((283333*576460752303423488+82061333709596899)*576460752303423488+311105838272418961)*576460752303423488+160059851117069865)*576460752303423488+80029350032984356)*576460752303423488+183003963320771218)*576460752303423488+92627471364288967)*576460752303423488+27727658721355808),[w0_46,w0_2,w0_5,w0_0,w0_1,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_112 : Safe z0 10 n0_112 := node333 (group (ends333 8) (group (ends333 12) done))
def n0_113 : St := ⟨6148914691236517205,(((((((291397*576460752303423488+99794188522633573)*576460752303423488+329120236781900946)*576460752303423488+169206671168670249)*576460752303423488+82351536039119140)*576460752303423488+185255763134440082)*576460752303423488+164685065402216775)*576460752303423488+27727588927875104),[w0_36,w0_44,w0_5,w0_1,w0_2,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_113 : Safe z0 10 n0_113 := node333 (group (ends333 10) done)
def n0_114 : St := ⟨1085102592571150095,(((((((291527*576460752303423488+82061333709596964)*576460752303423488+320115236550417553)*576460752303423488+452864195640329769)*576460752303423488+80064543129225508)*576460752303423488+184129863227613842)*576460752303423488+128656268383252935)*576460752303423488+27727658721355808),[w0_41,w0_44,w0_5,w0_0,w0_1,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_114 : Safe z0 10 n0_114 := node333 (group (ends333 4) (group (ends333 11) done))
def n0_115 : St := ⟨1085102592571150095,(((((((291527*576460752303423488+64042536079857891)*576460752303423488+311108037295676561)*576460752303423488+160059851117068841)*576460752303423488+77777550219299108)*576460752303423488+183003963319722642)*576460752303423488+92627471364288967)*576460752303423488+27727658721355808),[w0_41,w0_2,w0_44,w0_5,w0_0,w0_1,w0_3,w0_4]⟩
set_option maxRecDepth 100000 in
theorem h0_115 : Safe z0 10 n0_115 := node333 (group (ends333 4) (group (ends333 9) done))
set_option maxRecDepth 100000 in
theorem h0_110 : Safe z0 11 n0_110 := node333 (group (ends333 1) (one h0_111 (one h0_112 (group (ends333 1) (group (ends333 2) (group (ends333 4) (group (ends333 3) (one h0_113 (group (ends333 1) (group (ends333 2) (one h0_114 (one h0_115 done))))))))))))
set_option maxRecDepth 100000 in
theorem h0_0 : Safe z0 12 n0_0 := node333 (one h0_1 (one h0_2 (one h0_3 (one h0_7 (group (ends333 1) (one h0_12 (one h0_22 (one h0_26 (one h0_27 (one h0_35 (one h0_39 (one h0_40 (one h0_41 (one h0_51 (one h0_58 (one h0_65 (one h0_72 (one h0_82 (one h0_91 (one h0_103 (one h0_110 done)))))))))))))))))))))
set_option maxRecDepth 100000 in
theorem tR0_0 : SafeList z0 12 (r0.drop 0) := one h0_0 (done)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem F0 : Bank.SubRefute INP_ALL 18446744073709551615 12 := by
  apply @rootsBound z0 12 r0
  · exact tR0_0
  · exact (ball_cons F1 (ball_cons F20 (ball_cons F35 (ball_cons F19 (ball_cons F43 (ball_cons F47 (ball_cons F21 (ball_cons F26 (ball_cons F2 (ball_cons F36 (ball_cons F17 (ball_cons F4 (ball_cons F53 (ball_cons F11 (ball_cons F33 (ball_cons F54 (ball_cons F44 (ball_cons F55 (ball_cons F34 (ball_cons F37 (ball_cons F56 (ball_cons F59 (ball_cons F60 (ball_cons F48 (ball_cons F63 (ball_cons F46 (ball_cons F64 (ball_cons F6 (ball_cons F65 (ball_cons F12 (ball_cons F16 (ball_cons F5 (ball_cons F70 (ball_cons F40 (ball_cons F75 (ball_cons F66 (ball_cons F38 (ball_cons F14 (ball_cons F76 (ball_cons F85 (ball_cons F3 (ball_cons F87 (ball_cons F27 (ball_cons F41 (ball_cons F28 (ball_cons F90 (ball_cons F23 (ball_cons F18 (ball_cons F92 (ball_cons F42 (ball_cons F39 (ball_cons F24 (ball_cons F45 (ball_cons F31 (ball_cons F15 (ball_cons F95 (ball_cons F96 (ball_cons F13 (ball_cons F97 (ball_cons F93 (ball_cons F94 (ball_cons F80 (ball_cons F29 (ball_cons F100 (ball_cons F22 (ball_cons F91 (ball_cons F49 (ball_cons F71 (ball_cons F77 (ball_cons F61 (ball_cons F101 (ball_cons F102 ball_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  all_goals decide +kernel
end Floor708
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [8, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem upper : HasCircuitSize 6
    (fun x : Fin 6 → Bool => (3675912938462018138 : ℕ).testBit (tableIndex x)) 13 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst g <;> simp
  · decide +kernel
end PEqualNP.Outside.V_meta_127333__k13_aux

theorem PEqualNP.Outside.V_meta_127333__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3675912938462018138 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3675912938462018138 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  refine ⟨PEqualNP.Outside.V_meta_127333__k13_aux.upper, ?_⟩
  intro t h
  obtain ⟨C,hf,hs,hr⟩ := h
  exact (PEqualNP.Outside.V_meta_127333__k13_aux.Floor708.lower (K:=12) PEqualNP.Outside.V_meta_127333__k13_aux.Floor708.F0 C hf hr).trans hs
