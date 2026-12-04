import PEqualNP.Defs
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124935__k14_aux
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
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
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
def bOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))
def bOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (bOneG m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (bOneL cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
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
def uOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))
def uOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (uOneG m60 guard d maxNext sz next a preCut pre post tt pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (uOneL cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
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
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩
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
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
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
  unfold bOne bOneL bOneG kidsBOne rOfW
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
  unfold uOne uOneL uOneG kidsUOne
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
      (fun (s : St) => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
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
def WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop :=
  (w.tt &&& M = w.tt) ∧ (w.lo = loOf pairs w.tt) ∧ (w.hi = hiOf pairs w.tt) ∧ (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) ∧
  bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) ∧
  (w.c = w.a ||| w.b)
section WWFacc
variable {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W}
theorem WWF.sub (h : WWF M pairs lanes w) : w.tt &&& M = w.tt := h.1
theorem WWF.hlo (h : WWF M pairs lanes w) : w.lo = loOf pairs w.tt := h.2.1
theorem WWF.hhi (h : WWF M pairs lanes w) : w.hi = hiOf pairs w.tt := h.2.2.1
theorem WWF.hs1 (h : WWF M pairs lanes w) : w.s1 = w.lo ^^^ w.hi := h.2.2.2.1
theorem WWF.hs0 (h : WWF M pairs lanes w) : w.s0 = w.lo &&& w.s1 := h.2.2.2.2.1
theorem WWF.ha (h : WWF M pairs lanes w) : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) := h.2.2.2.2.2.1
theorem WWF.hb (h : WWF M pairs lanes w) : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := h.2.2.2.2.2.2.1
theorem WWF.hc (h : WWF M pairs lanes w) : w.c = w.a ||| w.b := h.2.2.2.2.2.2.2
end WWFacc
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
    WWF M pairs lanes ⟨⟨⟨tt, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, xa⟩, ⟨xb, xa ||| xb⟩⟩⟩ := by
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
    WWF M pairs lanes ⟨⟨⟨tt, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, xa⟩, ⟨xb, xa ||| xb⟩⟩⟩ := by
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
          have hnw_eq : (⟨⟨⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt, if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo⟩, ⟨if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi, Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))⟩⟩, ⟨⟨Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi), if isOr then Nat.land a.a b.a else Nat.lor a.a b.a⟩, ⟨if isOr then Nat.lor a.b b.b else Nat.land a.b b.b, Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩⟩⟩ : W) = nw := by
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
        have hnw_eq : (⟨⟨⟨Nat.xor M a.tt, Nat.xor m60 a.lo⟩, ⟨Nat.xor m60 a.hi, Nat.land a.hi a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ : W) = nw := by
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
def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 16380445745
lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]
def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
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
  ⟨⟨⟨w, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, a⟩, ⟨b, Nat.lor a b⟩⟩⟩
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
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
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
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (16380445745 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
def swapGateWord (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem swapGateWord_bit (i j w k : Nat) :
    (swapGateWord i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [swapGateWord]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h.symm
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold swapGateWord
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def permGateWord : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => swapGateWord i j (permGateWord xs w)
def permGateIndex : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (permGateIndex xs)
theorem permGateWord_bit (xs : List (Nat × Nat)) (w k : Nat) :
    (permGateWord xs w).testBit k = w.testBit (permGateIndex xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (permGateWord xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (permGateIndex xs).surjective k
  simpa only [permGateWord_bit] using congrArg (fun z : Nat => z.testBit j) eq
theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a &&& b) = permGateWord xs a &&& permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_land]
theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ||| b) = permGateWord xs a ||| permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_lor]
theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ^^^ b) = permGateWord xs a ^^^ permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_xor]
theorem permGateWord_zero (xs : List (Nat × Nat)) : permGateWord xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [permGateWord_bit]
theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    build (bopM m) (uopM m) g k s →
    build (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) k (s.image (permGateWord xs)) := by
  let f := permGateWord xs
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
def SubRefuteFrom (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avMA M A)
def maskList : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: maskList xs (am / 2) else maskList xs (am / 2)
def inpA (am : ℕ) : List ℕ := maskList INP_ALL am
theorem subRefuteFrom_all {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M INP_ALL k := h
theorem subRefute_of_all {M k : ℕ} (h : SubRefuteFrom M INP_ALL k) : SubRefute M k := h
theorem avMA_mono {M : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A') : avMA M A ⊆ avMA M A' := by
  intro x hx
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hx
  exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩
theorem subRefuteFrom_mono' {M k : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  fun hb => h' (build_subset hb (avMA_mono h))
theorem subRefuteFrom_mono {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  subRefuteFrom_mono' (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem maskList_sub (L : List ℕ) : ∀ (am a : ℕ), a ∈ maskList L am → a ∈ L := by
  induction L with
  | nil => intro am a ha; simp [maskList] at ha
  | cons x xs ih =>
    intro am a ha
    simp only [maskList] at ha
    split_ifs at ha
    · rcases List.mem_cons.mp ha with rfl | h'
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
    · exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem subRefuteFrom_of_full (am : ℕ) {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M (inpA am) k :=
  subRefuteFrom_mono' (fun a ha => maskList_sub INP_ALL am a ha) h
theorem ball_full (am : ℕ) {lanes : List (ℕ × ℕ)} (h : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1)) :
    ∀ p ∈ lanes, SubRefuteFrom p.1 (inpA am) (p.2 - 1) :=
  fun p hp => subRefuteFrom_of_full am (h p hp)
def RootFree (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : RootFree M A K []) :
    SubRefuteFrom M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
theorem rootFree_split (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
    (hA : A.all (fun a => a == w || A'.contains a) = true)
    (h1 : RootFree M A' K req) (h2 : RootFree M A K (w :: req)) : RootFree M A K req := by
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
def reqIn (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def mkInpwA (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)
def checkNodeA (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem transportA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : permGateWord xs M = M')
    (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMA M A).image (permGateWord xs) = avMA M' A')
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  intro hb
  have hb' := permGateWord_build xs M (TARGET_FULL &&& M) k (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'
def checkNodeS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    checkNodeA M target ngoal m60 guard binit K lanes inpw A =
      (checkNodeS M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem dedupNat_mem : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ dedupNat xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [dedupNat]
  | cons x xs ih =>
    intro acc y
    by_cases hc : acc.contains x = true
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      rw [dedupNat, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [dedupNat, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto
theorem dedupNat_nodup : ∀ (xs acc : List ℕ), acc.Nodup → (dedupNat xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [dedupNat]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [dedupNat, if_pos hc]; exact ih acc h
    · rw [dedupNat, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)
theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl
theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
    ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]
theorem mkInpwA_tt (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (mkInpwA M target lanes A).map W.tt =
      dedupNat ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _
theorem checkW_mkW {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    checkW M pairs lanes (mkW pairs lanes y) = true := by
  have e : checkW M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (packFlatA y lanes) (packFlatA y lanes) && Nat.beq (packFlatB y lanes) (packFlatB y lanes) &&
      Nat.beq (Nat.lor (packFlatA y lanes) (packFlatB y lanes))
        (Nat.lor (packFlatA y lanes) (packFlatB y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]
theorem mem_mkInpwA {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ mkInpwA M target lanes A) :
    ∃ x ∈ A, w = mkW (mkPairs M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [mkInpwA, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (dedupNat_mem _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩
theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : checkNodeS M target ngoal m60 guard binit K lanes = true) :
    checkNodeA M target ngoal m60 guard binit K lanes (mkInpwA M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((mkInpwA M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [mkInpwA_tt]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (dedupNat_mem _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl
theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)

def unpackSwF : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, h =>
    if Nat.beq (Nat.mod h 4096) 0 then []
    else (Nat.div (Nat.sub (Nat.mod h 4096) 1) 64, Nat.mod (Nat.sub (Nat.mod h 4096) 1) 64) :: unpackSwF n (Nat.div h 4096)
abbrev unpackSw (h : ℕ) : List (ℕ × ℕ) := unpackSwF 96 h

def chkTr (xs : List (ℕ × ℕ)) (M M' : ℕ) (A A' : List ℕ) : Bool :=
  Nat.beq (permGateWord xs M) M' &&
  Nat.beq (permGateWord xs (Nat.land TARGET_FULL M)) (Nat.land TARGET_FULL M') &&
  decide ((avMA M A).image (permGateWord xs) = avMA M' A')
theorem transportP (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (h : chkTr xs M M' A A' = true) (hs : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  unfold chkTr at h
  simp only [Bool.and_eq_true, Nat.beq_eq, land_eq, decide_eq_true_eq] at h
  exact transportA xs h.1.1 h.1.2 h.2 hs

theorem andL {a b : Bool} (h : (a && b) = true) : a = true := (Bool.and_eq_true a b).mp h |>.1
theorem andR {a b : Bool} (h : (a && b) = true) : b = true := (Bool.and_eq_true a b).mp h |>.2

theorem weakA {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (hs : SubRefuteFrom M A' k) : SubRefuteFrom M A k := subRefuteFrom_mono h hs

theorem expandR (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun (s : St) => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true :=
  expand_refute cell target ngoal m60 guard k L h1 h2
theorem rootFree_reqMono {M K : ℕ} {A req req' : List ℕ} (h : req.all (fun r => req'.contains r) = true)
    (h1 : RootFree M A K req) : RootFree M A K req' :=
  fun zs S hle hS hreq hpor =>
    h1 zs S hle hS (fun r hr => hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp h r hr))) hpor
theorem maskList_sublist : ∀ (L : List ℕ) (am : ℕ), (maskList L am).Sublist L
  | [], _ => List.Sublist.slnil
  | x :: xs, am => by
    simp only [maskList]
    split_ifs
    · exact (maskList_sublist xs (am / 2)).cons₂ x
    · exact (maskList_sublist xs (am / 2)).cons x
lemma inpAll_cell_nodup : (INP_ALL.map (· &&& CELL_FULL)).Nodup := by decide +kernel
def chkKill (Ms Ks K : ℕ) (A : List ℕ) : Bool :=
  Nat.beq (Nat.land Ms CELL_FULL) Ms && !Nat.beq (Nat.land TARGET_FULL Ms) 0 &&
  !Nat.beq (Nat.land TARGET_FULL Ms) Ms &&
  Nat.ble K ((A.filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks)
theorem killP {Ms Ks K m : ℕ} (h : chkKill Ms Ks K (inpA m) = true) (hL : SubRefuteFrom Ms (inpA m) Ks) :
    RootFree CELL_FULL (inpA m) K (inpA m) := by
  unfold chkKill at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsubb, ht0b⟩, ht1b⟩, hlenb⟩ := h
  have hsub : Ms &&& CELL_FULL = Ms := Nat.eq_of_beq_eq_true hsubb
  have ht0 : TARGET_FULL &&& Ms ≠ 0 := fun he => by simp [land_eq, he] at ht0b
  have ht1 : TARGET_FULL &&& Ms ≠ Ms := fun he => by simp [land_eq, he] at ht1b
  have hlen : K ≤ ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks :=
    Nat.le_of_ble_eq_true hlenb
  have hcm : ∀ u : ℕ, (u &&& CELL_FULL) &&& Ms = u &&& Ms := fun u => by
    rw [Nat.and_assoc, Nat.and_comm CELL_FULL Ms, hsub]
  intro zs S hzs hS hreq hpor
  have htr := livePor_to_trace hpor
  have hinv : ∀ w ∈ S, inAvailM Ms (avMA Ms (inpA m)) (w &&& Ms) := by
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
  obtain ⟨mc, hmc, hb⟩ := liveTrace_proj_submat (M := CELL_FULL) (M' := Ms)
    (target := TARGET_FULL &&& CELL_FULL) hsub (by rw [hcm]; exact ht0) (by rw [hcm]; exact ht1)
    zs S (avMA Ms (inpA m)) htr hinv
  have hcard : ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length ≤
      (S.filter (fun w => isFlatOn Ms w = true)).card := by
    have hsl : (((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).map
        (· &&& CELL_FULL)).Sublist (INP_ALL.map (· &&& CELL_FULL)) :=
      (List.filter_sublist.trans (maskList_sublist INP_ALL m)).map _
    have hnd := inpAll_cell_nodup.sublist hsl
    rw [← List.length_map (f := (· &&& CELL_FULL)), ← List.toFinset_card_of_nodup hnd]
    apply Finset.card_le_card
    intro y hy
    rw [List.mem_toFinset] at hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hu1, hu2⟩ := List.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hreq u hu1, (isFlatOn_iff _ _).mpr ?_⟩
    rw [hcm u]
    simp only [Bool.or_eq_true] at hu2
    rcases hu2 with h2 | h2
    · exact Or.inl (Nat.eq_of_beq_eq_true h2)
    · exact Or.inr (Nat.eq_of_beq_eq_true h2)
  have hmcK : mc ≤ Ks := by omega
  have hb2 := build_mono hb hmcK
  rw [hcm] at hb2
  exact hL hb2
theorem rootFree_roots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hR : ∀ l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K →
        ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) 0 zs (l.map W.tt).toFinset) :
    RootFree M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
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
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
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
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  rw [ht_eq] at hpor'
  exact hR l hl_root zs hzs_le hpor'
def m60F : ℕ := 2 ^ (mkPairs CELL_FULL TARGET_FULL (List.range NM)).length - 1
theorem coverTop {K : ℕ} {masks : List ℕ}
    (hcov : (checkNodeS CELL_FULL TARGET_FULL (Nat.xor CELL_FULL TARGET_FULL) m60F 0 0 K [] &&
      (((mkInpwA CELL_FULL TARGET_FULL [] INP_ALL).sublists.filter (okRoot m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all
      (fun (s : St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& CELL_FULL)))) = true)
    (every : ∀ m ∈ masks, RootFree CELL_FULL (inpA m) K (inpA m)) : SubRefuteFrom CELL_FULL INP_ALL K := by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS, hc⟩ := hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req := []) (checkNodeA_mk (A := INP_ALL) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl' := List.mem_filter.mp hl
  have hok : okRoot m60F 0 0 K l = true := ((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub := List.mem_sublists.mp hl'.1
  have hmem : (⟨0, Nat.sub 0 (sumC l), l⟩ : St) ∈
      (((mkInpwA CELL_FULL TARGET_FULL [] INP_ALL).sublists.filter (okRoot m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))) :=
    List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl'.1, hok⟩, rfl⟩
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ hmem)
  have e : l.map W.tt = (inpA m).map (· &&& CELL_FULL) := beq_iff_eq.mp he
  refine every m hm zs _ hzs ?_ ?_ hpor
  · intro x hx
    rw [List.mem_toFinset] at hx
    have hx' := hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, _, hwy, h0, h1⟩ := mem_mkInpwA (hlsub.subset hw)
    have htt : w.tt = y &&& CELL_FULL := by rw [hwy]; rfl
    rw [e] at hx'
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx', ?_, ?_⟩
    · rw [htt]; intro hz; rw [land_eq, hz] at h0; exact absurd h0 (by decide)
    · rw [htt]; intro hz; rw [land_eq, hz] at h1; simp at h1
  · intro r hr
    rw [List.mem_toFinset, e]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
abbrev bank (m a k:Nat):=SubRefuteFrom m (inpA a) k
abbrev root (a:Nat):=RootFree CELL_FULL (inpA a) 13 (inpA a)
def cases935:List Nat:=[2015, 2029, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3053, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3565, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3821, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3949, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4013, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4077, 4079, 4087, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈cases935,root a):SubRefute CELL_FULL 13 :=
 subRefute_of_all (coverTop (masks:=cases935) (by decide +kernel) ha)
def rot1:List (Nat × Nat):=[(6, 24), (7, 25), (8, 26), (9, 27), (10, 28), (11, 29)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iso4093 (h:bank CELL_FULL 4079 13):root 4093:=
 rootFree_of_subRefuteFrom _ (transportP rot1 (M:=CELL_FULL) (A:=inpA 4093) (by decide +kernel) h)
theorem refute_core (main_refute:SubRefute CELL_FULL 13) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (16380445745 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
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
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (main_refute:SubRefute CELL_FULL 13) (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (16380445745 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_124935__k14_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_124935__k14_aux
namespace PEqualNP.Outside.V_meta_124935__k14_aux
def duplicate (x:Nat):Nat:= (x &&& 68719472703) ||| ((x >>> 18) &&& 4032)
lemma dupbit (x i:Nat): (duplicate x).testBit i =
    if Nat.testBit 4032 i then x.testBit (18+i) else x.testBit i && Nat.testBit 68719472703 i:=by
  have hh:4032 &&& 68719472703=0:=by decide +kernel
  have t:=congrArg (fun y:Nat=>y.testBit i) hh
  simp only [Nat.testBit_land] at t
  unfold duplicate
  simp only [Nat.testBit_lor,Nat.testBit_land,Nat.testBit_shiftRight]
  cases h:Nat.testBit 4032 i <;> cases h': Nat.testBit 68719472703 i <;> simp_all [Nat.add_comm]
lemma dupA (x y:Nat):duplicate (x &&& y)=duplicate x &&& duplicate y:=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [dupbit,Nat.testBit_land]
 cases Nat.testBit 4032 i <;> cases Nat.testBit 68719472703 i <;> simp
lemma dupO (x y:Nat):duplicate (x ||| y)=duplicate x ||| duplicate y:=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [dupbit,Nat.testBit_lor]
 cases Nat.testBit 4032 i <;> cases Nat.testBit 68719472703 i <;> simp
lemma dupX (x y:Nat):duplicate (x ^^^ y)=duplicate x ^^^ duplicate y:=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [dupbit,Nat.testBit_xor]
 cases Nat.testBit 4032 i <;> cases Nat.testBit 68719472703 i <;> simp
lemma dupF:duplicate CELL_FULL=CELL_FULL:=by decide +kernel
lemma dupT:duplicate (TARGET_FULL &&& CELL_FULL)=TARGET_FULL &&& CELL_FULL:=by decide +kernel
lemma dupSub (x:Nat):duplicate x &&& CELL_FULL=duplicate x:=by
 unfold duplicate
 rw [restrict_or,Nat.and_assoc,Nat.and_assoc]
 rw [show 68719472703 &&& CELL_FULL=68719472703 by decide +kernel,show 4032 &&& CELL_FULL=4032 by decide +kernel]
abbrev Bd:=build (bopM CELL_FULL) (uopM CELL_FULL) (TARGET_FULL &&& CELL_FULL)
lemma dupBuild (k:Nat):∀ (av av':Finset Nat),Bd k av →
 (∀x∈av,inAvailM CELL_FULL av' (duplicate x)) → Bd k av':=by
 induction k with
 | zero =>
   intro av av' h inv
   have hh:=inv _ h
   rw [dupT] at hh
   rcases hh with hh|hh|hh
   · exact absurd hh (by decide +kernel)
   · exact absurd hh (by decide +kernel)
   · exact hh
 | succ k ih =>
   intro av av' h inv
   have cont (z:Nat) (hv:Bd k (insert z av))
       (step: inAvailM CELL_FULL av' (duplicate z) ∨
       (∃ a∈av',∃ b∈av',a≠b ∧ duplicate z∈bopM CELL_FULL a b) ∨
       (∃ a∈av',duplicate z∈uopM CELL_FULL a)):Bd (k+1) av':=by
     have more:Bd k (insert (duplicate z) av'):=by
       apply ih _ _ hv
       intro x hx
       rcases Finset.mem_insert.mp hx with rfl|he
       · exact Or.inr (Or.inr (by simp))
       · rcases inv x he with g|g|g
         · exact Or.inl g
         · exact Or.inr (Or.inl g)
         · exact Or.inr (Or.inr (Finset.mem_insert_of_mem g))
     rcases step with g|⟨a,ha,b,hb,ne,hm⟩|⟨a,ha,hm⟩
     · left;apply ih _ _ hv
       intro x hx
       rcases Finset.mem_insert.mp hx with rfl|he
       · exact g
       · exact inv x he
     · exact Or.inr (Or.inl ⟨a,ha,b,hb,ne,_,hm,more⟩)
     · exact Or.inr (Or.inr ⟨a,ha,_,hm,more⟩)
   rcases h with h|⟨a,ha,b,hb,_,z,hz,h⟩|⟨a,ha,z,hz,h⟩
   · exact Or.inl (ih _ _ h inv)
   · apply cont z h
     by_cases h0:duplicate z=0
     · exact Or.inl (Or.inl h0)
     by_cases h1:duplicate z=CELL_FULL
     · exact Or.inl (Or.inr (Or.inl h1))
     have hm:duplicate z∈bopM CELL_FULL (duplicate a) (duplicate b):=by
       simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz ⊢
       refine ⟨?_,h0,h1⟩
       rcases hz.1 with eq|eq
       · left;rw [eq,dupA]
       · right;rw [eq,dupO]
     have hv:=restrict_step_bop (M':=CELL_FULL) av' (by rw [dupSub];exact inv a ha)
       (by rw [dupSub];exact inv b hb) hm
     rw [dupSub] at hv
     exact hv.imp_right Or.inl
   · apply cont z h
     by_cases h0:duplicate z=0
     · exact Or.inl (Or.inl h0)
     by_cases h1:duplicate z=CELL_FULL
     · exact Or.inl (Or.inr (Or.inl h1))
     have hm:duplicate z∈uopM CELL_FULL (duplicate a):=by
       simp only [uopM,Finset.mem_filter,Finset.mem_singleton] at hz ⊢
       exact ⟨by rw [hz.1,dupX,dupF],h0,h1⟩
     have hv:=restrict_step_uop (Nat.and_self CELL_FULL) av' (by rw [dupSub];exact inv a ha) hm
     rw [dupSub] at hv
     exact hv.imp_right Or.inr
lemma dupB (h:bank CELL_FULL 4077 13):bank CELL_FULL 4079 13:=by
  intro hb
  apply h (dupBuild _ _ _ hb ?_)
  have e:(avMA CELL_FULL (inpA 4079)).image duplicate ⊆ insert 0 (avMA CELL_FULL (inpA 4077)):=by decide +kernel
  intro x hx
  rcases Finset.mem_insert.mp (e (Finset.mem_image.mpr ⟨x,hx,rfl⟩)) with z|hm
  · exact Or.inl z
  · exact Or.inr (Or.inr hm)
theorem coverDup {K : ℕ} {masks : List ℕ}
    (hcov : (checkNodeS CELL_FULL TARGET_FULL (Nat.xor CELL_FULL TARGET_FULL) m60F 0 0 K [] &&
      (((mkInpwA CELL_FULL TARGET_FULL [] (inpA 4077)).sublists.filter (okRoot m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all
      (fun (s : St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& CELL_FULL)))) = true)
    (every : ∀ m ∈ masks, RootFree CELL_FULL (inpA m) K (inpA m)) : SubRefuteFrom CELL_FULL (inpA 4077) K := by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS, hc⟩ := hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req := []) (checkNodeA_mk (A := (inpA 4077)) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl' := List.mem_filter.mp hl
  have hok : okRoot m60F 0 0 K l = true := ((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub := List.mem_sublists.mp hl'.1
  have hmem : (⟨0, Nat.sub 0 (sumC l), l⟩ : St) ∈
      (((mkInpwA CELL_FULL TARGET_FULL [] (inpA 4077)).sublists.filter (okRoot m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))) :=
    List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl'.1, hok⟩, rfl⟩
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ hmem)
  have e : l.map W.tt = (inpA m).map (· &&& CELL_FULL) := beq_iff_eq.mp he
  refine every m hm zs _ hzs ?_ ?_ hpor
  · intro x hx
    rw [List.mem_toFinset] at hx
    have hx' := hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, _, hwy, h0, h1⟩ := mem_mkInpwA (hlsub.subset hw)
    have htt : w.tt = y &&& CELL_FULL := by rw [hwy]; rfl
    rw [e] at hx'
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx', ?_, ?_⟩
    · rw [htt]; intro hz; rw [land_eq, hz] at h0; exact absurd h0 (by decide)
    · rw [htt]; intro hz; rw [land_eq, hz] at h1; simp at h1
  · intro r hr
    rw [List.mem_toFinset, e]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
end PEqualNP.Outside.V_meta_124935__k14_aux
namespace PEqualNP.Outside.V_meta_124935__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma ext_gate {M E : Nat} (sub:M &&& E=M) {a:Finset Nat} {z:Nat}
    (h: stepOk (bopM M) (uopM M) a z) (f:Nat → Nat)
    (ok:∀x∈a,f x &&& M=x) :
    ∃ w, w &&& M=z ∧ stepOk (bopM E) (uopM E) (a.image f) w := by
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
        ∃ w,w &&& M=z ∧ stepOk (bopM E) (uopM E) (({x,y}:Finset Nat).image f) w :=
      ⟨w,hw,Or.inl ⟨f x,f y,diff,by simp,Finset.mem_filter.mpr
         ⟨by simpa only [Finset.mem_insert,Finset.mem_singleton] using hh,nonflat w hw nf⟩⟩⟩
    rcases hm with h1|h2
    · exact go _ (by rw [restrict_and,hx,hy,h1]) (Or.inl rfl)
    · exact go _ (by rw [restrict_or,hx,hy,h2]) (Or.inr rfl)
  · have hx:=ok x (by simp)
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    have hw:(E ^^^ f x) &&& M=z:=by rw [restrict_xor sub,hx,Finset.mem_singleton.mp hm]
    exact ⟨_,hw,Or.inr ⟨f x,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ hw nf⟩⟩⟩
lemma ext_trace {M E t:Nat} (sub:M &&& E=M) (zs:List Nat):
    ∀ (s:Finset Nat) (f:Nat → Nat), liveTrace (bopM M) (uopM M) t zs s →
      (∀x∈s,f x &&& M=x) →
      ∃ y vs,y &&& M=t ∧ vs.length=zs.length ∧ liveTrace (bopM E) (uopM E) y vs (s.image f) := by
  induction zs with
  | nil =>
    intro s f tr ok
    change s={t} at tr
    subst s
    exact ⟨f t,[],ok t (by simp),rfl,by simp [liveTrace]⟩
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
def Y (j:Nat):Nat:=16380445745+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& CELL_FULL=TARGET_FULL) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [hCELL_def,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=16380445745 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=16380445745+68719476736*j
  have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
  have hb:=Nat.mod_lt y (show 0<68719476736*2^d by positivity)
  refine ⟨y%(68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
section
variable {Q:Nat}
def SubRefuteFromV (Q:Nat) (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ build (bopM M) (uopM M) (Q &&& M) k (avMA M A)
def RootFreeV (Q:Nat) (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (Q &&& M) 0 zs S
theorem subRefuteFrom_of_rootFreeV {M K : ℕ} {A : List ℕ} (h : RootFreeV Q M A K []) :
    SubRefuteFromV Q M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def checkNodeAV (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_rootFreeV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeAV Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFromV Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFreeV Q M A K req := by
  unfold checkNodeAV at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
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
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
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
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem filter_reqIn_nilV (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => reqIn M [] l && p l) = L.filter p := by
  have h : (fun l => reqIn M [] l && p l) = p := by
    funext l; simp [reqIn]
  rw [h]
theorem prove_submatAV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : checkNodeAV Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFromV Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFromV Q M A K := by
  refine subRefuteFrom_of_rootFreeV (prove_rootFreeV (req := []) hchk hL ?_)
  rw [filter_reqIn_nilV]; exact hRoots
def checkNodeSV (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqSV (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    checkNodeAV Q M target ngoal m60 guard binit K lanes inpw A =
      (checkNodeSV Q M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem checkNodeA_mkV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : checkNodeSV Q M target ngoal m60 guard binit K lanes = true) :
    checkNodeAV Q M target ngoal m60 guard binit K lanes (mkInpwA M target lanes A) A = true := by
  rw [checkNodeA_eqSV, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((mkInpwA M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [mkInpwA_tt]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (dedupNat_mem _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem prove_submatASV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeSV Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFromV Q p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFromV Q M A K :=
  prove_submatAV (checkNodeA_mkV hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_124935__k14_aux
namespace PEqualNP.Outside.V_meta_124935__k14_aux
abbrev V (M T : Nat) (A:List Nat) (k:Nat) :=
 ¬build (bopM M) (uopM M) T k (avMA M A)
def vt (code M M' T T':Nat) (A A':List Nat):Bool :=
 let f:=permGateWord (unpackSw code)
 f M == M' && f T == T' && decide ((avMA M A).image f = avMA M' A')
lemma vtr (code:Nat) {M M' T T' k:Nat} {A A':List Nat} (h:vt code M M' T T' A A'=true)
   (l:V M' T' A' k):V M T A k:=by
 simp only [vt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
 intro hb
 have t:=permGateWord_build (unpackSw code) M T k (avMA M A) hb
 rw [h.1.1,h.1.2,h.2] at t
 exact l t
def Cut (d j:Nat) (U:List Nat):Prop :=
 ∀ y zs,y &&& Ext d=Y j → zs.length≤13 →
 ¬liveTrace (bopM (Ext d)) (uopM (Ext d)) y zs U.toFinset
def vkill (d j m k:Nat) (U:List Nat):Bool:=
 (m &&& Ext d == m) && (Y j &&& m != 0) && (Y j &&& m != m) &&
 decide (13≤k+(U.toFinset.filter (fun w=>isFlatOn m w=true)).card)
lemma vcut {d j m k:Nat} {U:List Nat} (h:vkill d j m k U=true) (l:V m (Y j &&& m) U k):Cut d j U:=by
 simp only [vkill,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
 obtain ⟨⟨⟨sub,h0⟩,h1⟩,len⟩:=h
 intro y zs hy hl tr
 have eq:y &&& m=Y j &&& m:=by rw [←hy,Nat.and_assoc,Nat.and_comm (Ext d),sub]
 have hinv : ∀ w ∈ U.toFinset, inAvailM m (avMA m U) (w &&& m) := by
   intro w hw
   by_cases e:w &&& m=0
   · exact Or.inl e
   by_cases e':w &&& m=m
   · exact Or.inr (Or.inl e')
   exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
     ⟨w,List.mem_toFinset.mp hw,rfl⟩),e,e'⟩))
 obtain ⟨n,hn,hb⟩:=liveTrace_proj_submat sub (by rw [eq];exact h0) (by rw [eq];exact h1) zs _ _ tr hinv
 rw [eq] at hb
 exact l (build_mono hb (by omega))
lemma extension (a d:Nat) (U:List Nat) (f:Nat → Nat)
    (sub:CELL_FULL &&& Ext d=CELL_FULL)
    (ok:(inpA a).all (fun w=> f (w &&& CELL_FULL) &&& CELL_FULL == w &&& CELL_FULL)=true)
    (eq: (avMA CELL_FULL (inpA a)).image f=U.toFinset)
    (all:∀j∈List.range (2^d),Cut d j U):root a:=by
 intro zs S hl hS req tr
 have es : S = avMA CELL_FULL (inpA a) := by
   apply Finset.Subset.antisymm hS
   intro x hx
   simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx
   obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hx
   exact req w hw
 have hok:∀x∈S,f x &&& CELL_FULL=x:=by
   intro x hx
   have hu:=hS hx
   simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hu
   obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hu
   exact beq_iff_eq.mp (List.all_eq_true.mp ok w hw)
 obtain ⟨y,vs,hy,hv,ht⟩:=ext_trace sub zs S f (livePor_to_trace tr) hok
 have et:TARGET_FULL &&& CELL_FULL=TARGET_FULL:=by decide +kernel
 rw [et] at hy
 obtain ⟨j,hj,e⟩:=ext_range d y hy
 rw [es,eq] at ht
 exact all j (List.mem_range.mpr hj) y vs e (by omega) ht
end PEqualNP.Outside.V_meta_124935__k14_aux
namespace PEqualNP.Outside.V_meta_124935__k14_aux
abbrev Entry:=Nat × Nat × List Nat
def validB (M T:Nat) (b:Entry):Prop:=
 b.1 &&& M=b.1 ∧ T &&& b.1≠0 ∧ T &&& b.1≠b.1 ∧ SubRefuteFromV T b.1 b.2.2 b.2.1
def verifyB (M T:Nat) (b:Entry):Bool:=
 let m:=b.1
 let t:=T &&& m
 let k:=b.2.1
 let q:=2^(mkPairs m t (List.range NM)).length-1
 (m &&& M == m) && (t != 0) && (t != m) && checkNodeSV T m t (m ^^^ t) q 0 0 k [] &&
 (((mkInpwA m t [] b.2.2).sublists.filter (okRoot q 0 0 k)).map
   (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))).all (fun (s:St)=> !noptF m t (m ^^^ t) q 0 k s.ls s.pz s.ws)
lemma verifiedB {M T} {b:Entry} (h:verifyB M T b=true):validB M T b:=by
 simp only [verifyB,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
 obtain ⟨⟨⟨⟨hs,h0⟩,h1⟩,hk⟩,hv⟩:=h
 exact ⟨hs,h0,h1,prove_submatASV hk ball_nil hv⟩
def evB (b:Entry) (k:Nat) (ws:List W):Bool:=
 let words:=ws.map W.tt
 (Nat.ble k (b.2.1+(words.filter (isFlatOn b.1)).length)) &&
 words.all (fun x=>isFlatOn b.1 x || b.2.2.contains (x &&& b.1))
def Safe (M T:Nat) (f:Nat → List W → Bool):Prop:=
 ∀ k ws zs,(ws.map W.tt).Nodup → liveTrace (bopM M) (uopM M) T zs (ws.map W.tt).toFinset →
 zs.length≤k → f k ws=false
lemma safeB {M T} {b:Entry} (h:validB M T b):Safe M T (evB b):=by
 intro k ws zs nd tr hl
 cases he:evB b k ws with
 | false=>rfl
 | true=>
  exfalso
  simp only [evB,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at he
  obtain ⟨hs,h0,h1,hb⟩:=h
  let xs:=ws.map W.tt
  have inv:∀x∈xs.toFinset,inAvailM b.1 (avMA b.1 b.2.2) (x &&& b.1):=by
   intro x hx
   by_cases e:x &&& b.1=0
   · exact Or.inl e
   by_cases g:x &&& b.1=b.1
   · exact Or.inr (Or.inl g)
   rcases he.2 x (List.mem_toFinset.mp hx) with a|a
   · rcases (isFlatOn_iff _ _).mp a with a|a <;> contradiction
   · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
       (List.mem_map.mpr ⟨_,a,by rw [Nat.and_assoc,Nat.and_self]⟩),e,g⟩))
  have eq: (xs.filter (isFlatOn b.1)).toFinset=xs.toFinset.filter (fun w=>isFlatOn b.1 w=true):=by
    ext y;simp
  have cnt:= List.toFinset_card_of_nodup (nd.filter (isFlatOn b.1))
  change (xs.filter (isFlatOn b.1)).toFinset.card=_ at cnt
  rw [eq] at cnt
  obtain ⟨n,hn,hv⟩:=liveTrace_proj_submat hs h0 h1 zs xs.toFinset _ tr inv
  rw [cnt] at hn
  exact hb (build_mono hv (by omega))
inductive TreeB where
| leaf : Entry → TreeB
| branch : Nat → TreeB → TreeB → TreeB
def treeOK (M T:Nat):TreeB → Bool
| .leaf b => verifyB M T b
| .branch _ l r => treeOK M T l && treeOK M T r
def pickB (x:Nat):TreeB → Entry
| .leaf b => b
| .branch n l r => if x < Nat.shiftLeft 1 n then pickB x l else pickB x r
lemma goodPick {M T} (t:TreeB) (x:Nat) (h:treeOK M T t=true):validB M T (pickB x t):=by
 induction t with
 | leaf b=>exact verifiedB h
 | branch a l r il ir =>
  simp only [treeOK,Bool.and_eq_true] at h
  simp only [pickB];split
  · exact il h.1
  · exact ir h.2
def selectB (t:TreeB) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=> if x=0 then false else evB (pickB x t) k ws
lemma safePick {M T} {t:TreeB} (key:Nat → List W → Nat) (h:treeOK M T t=true):
 Safe M T (selectB t key):=by
 intro k ws zs nd tr hl
 unfold selectB
 rw [st_eq]
 split
 · rfl
 · exact safeB (goodPick t _ h) k ws zs nd tr hl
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
def listB : TreeB → List Entry
 | .leaf x => [x]
 | .branch _ a b => listB a ++ listB b
def packB (f: Entry → Nat) (l:List Entry):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 40)) l
def marker (t:TreeB):Nat → List W → Nat:=
 let a:=listB t
 let col:=fun (i:Nat)=>packB (fun b=>b.2.2.getD i 0) a
 stT (packB (fun _=>1) a) fun rep=>
 stT (packB Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>
 stT (packB (fun b=>b.2.1) a) fun k=>packedB rep m p q r s k
def vetoF (f:Nat → List W → Bool) (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ ls pz ws => Bool.rec (motive:=fun _=>Bool) (stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws) false (f (k2+3) ws))
            k1)
        k)
theorem vetoF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {f:Nat → List W → Bool} (safe:Safe M target f) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes k pz ws →
      livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vetoF f M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [vetoF, isGoalW_eq, hx]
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
        change Bool.rec (motive:=fun _=>Bool) (stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (vetoF f M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws) false (f (k+3) ws) = true
        rw [safe _ _ _ hnd (livePor_to_trace hpor) hle]
        dsimp only
        have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (vetoF f M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
section
variable {Q:Nat}
theorem prove_rootFreeVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : checkNodeAV Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFromV Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vetoF f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFreeV Q M A K req := by
  unfold checkNodeAV at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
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
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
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
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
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
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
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
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := vetoF_complete (avM_fn := fun M' => avMA M' A) safe ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vetoF f M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submatAVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : checkNodeAV Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFromV Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vetoF f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFromV Q M A K := by
  refine subRefuteFrom_of_rootFreeV (prove_rootFreeVX (req := []) safe hchk hL ?_)
  rw [filter_reqIn_nilV]; exact hRoots
theorem prove_submatASVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : checkNodeSV Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFromV Q p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vetoF f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFromV Q M A K :=
  prove_submatAVX safe (checkNodeA_mkV hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_124935__k14_aux
namespace PEqualNP.Outside.V_meta_124935__k14_aux
def allowedB (x:Nat):List Nat → Bool :=
 List.rec (motive:=fun _=>Bool) false (fun y _ tail=> Bool.rec (motive:=fun _=>Bool) tail true (Nat.beq x y))
lemma allowedBeq (x:Nat) (ys:List Nat):allowedB x ys=ys.contains x:=by
 induction ys with
 | nil=>rfl
 | cons y t ih=>
   change Bool.rec (motive:=fun _=>Bool) (allowedB x t) true (Nat.beq x y)=_
   by_cases e:x=y
   · subst y; simp
   · have h:Nat.beq x y=false:=by cases hx:Nat.beq x y <;> simp_all [Nat.beq_eq]
     rw [h];simp [ih,e]
def scn (m:Nat) (pool:List Nat) (ws:List W):Nat → Bool :=
 List.rec (motive:=fun _=>Nat → Bool) (fun k=>Nat.beq k 0)
   (fun w _ ih k=> st (Nat.land w.tt m) fun x=>
      Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (ih k) (allowedB x pool))
        (ih (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m))) ws
lemma scn_ok (m:Nat) (pool:List Nat) (ws:List W):∀k,scn m pool ws k=true →
 k≤((ws.map W.tt).filter (isFlatOn m)).length ∧
 (ws.map W.tt).all (fun x=>isFlatOn m x || pool.contains (x &&& m))=true:=by
 induction ws with
 | nil=>intro k h;change Nat.beq k 0=true at h;simp [Nat.eq_of_beq_eq_true h]
 | cons w t ih=>
   intro k h
   change st (Nat.land w.tt m) (fun x=>Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (scn m pool t k) (allowedB x pool))
        (scn m pool t (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m)))=true at h
   rw [st_eq,land_eq] at h
   have hh:orB (Nat.beq (w.tt &&& m) 0) (Nat.beq (w.tt &&& m) m)=isFlatOn m w.tt:=by
     apply Bool.eq_iff_iff.mpr
     simp [orB_eq,isFlatOn]
   rw [hh,allowedBeq] at h
   cases hf:isFlatOn m w.tt with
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
def speedB (t:TreeB) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=>Bool.rec (motive:=fun _=>Bool)
   (let b:=pickB x t;scn b.1 b.2.2 ws (Nat.sub k b.2.1)) false (Nat.beq x 0)
lemma speedPick {M T} {t:TreeB} (key:Nat → List W → Nat) (h:treeOK M T t=true):
 Safe M T (speedB t key):=by
 intro k ws zs nd tr hl
 unfold speedB
 rw [st_eq]
 cases Nat.beq (key k ws) 0
 · let b:=pickB (key k ws) t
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
def sumgrade (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def packed5 (rep mask p q r s t lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (sumgrade (gword rep mask p q r s t (Nat.shiftLeft rep 39)) ws))
def marker5 (t:TreeB):Nat → List W → Nat:=
 let a:=listB t
 let col:=fun (i:Nat)=>packB (fun b=>b.2.2.getD i 0) a
 stT (packB (fun _=>1) a) fun rep=>
 stT (packB Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (packB (fun b=>b.2.1) a) fun k=>packed5 rep m p q r s t k
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u0 : V 4095 868 [240, 3840, 273, 546, 1092] 6 := prove_submatASV (Q:=868) (M:=4095) (A:=[240, 3840, 273, 546, 1092]) (K:=6) (target:=868) (ngoal:=3227) (m60:=34359738367) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u1 : V 11443462 8947714 [102470, 25113, 7080064, 4260384, 22784, 533506, 1048769, 10518544] 6 := vtr 0x4442012825c35c83052863c748c4894ca54b (M' :=4095) (T' :=868) (A' :=[240, 3840, 273, 546, 1092]) (by decide +kernel) u0
lemma u2 : V 11946393 8407184 [102470, 25113, 7080064, 4260384, 22784, 533506, 1048769, 10518544] 6 := vtr 0x4445012025c344850538650748c44948a54b (M' :=4095) (T' :=868) (A' :=[240, 3840, 273, 546, 1092]) (by decide +kernel) u0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u3 : V 511 202 [7, 56, 448, 73, 146] 4 := prove_submatASV (Q:=202) (M:=511) (A:=[7, 56, 448, 73, 146]) (K:=4) (target:=202) (ngoal:=309) (m60:=1048575) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u4 : V 3822 1572 [15, 240, 3840, 273, 546, 1092] 4 := vtr 0xc31c62c90411c42471c2245288 (M' :=511) (T' :=202) (A' :=[7, 56, 448, 73, 146]) (by decide +kernel) u3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u5 : V 4095 1828 [15, 240, 3840, 273, 546, 1092] 6 := prove_submatASV (Q:=1828) (M:=4095) (A:=[15, 240, 3840, 273, 546, 1092]) (K:=6) (target:=1828) (ngoal:=2267) (m60:=34359738367) (guard:=32) (binit:=33) (lanes:=[(3822, 5)]) (by decide +kernel) (bc u4 ball_nil) (by decide +kernel)
lemma u6 : V 65520 29248 [240, 3840, 61440, 4369, 8738, 17476] 6 := vtr 0x1c41011421832c82052462873cc30934a38b (M' :=4095) (T' :=1828) (A' :=[15, 240, 3840, 273, 546, 1092]) (by decide +kernel) u5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u7 : V 65535 29248 [240, 3840, 61440, 4369, 8738, 17476] 6 := prove_submatASV (Q:=29248) (M:=65535) (A:=[240, 3840, 61440, 4369, 8738, 17476]) (K:=6) (target:=29248) (ngoal:=36287) (m60:=36028797018963967) (guard:=32) (binit:=31) (lanes:=[(65520, 7)]) (by decide +kernel) (bc u6 ball_nil) (by decide +kernel)
lemma u8 : V 913275 362752 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 6 := vtr 0x10424838c4d01452894cd18638a40e18328740b48f (M' :=65535) (T' :=29248) (A' :=[240, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u9 : V 511 208 [56, 448, 73, 146] 3 := prove_submatASV (Q:=208) (M:=511) (A:=[56, 448, 73, 146]) (K:=3) (target:=208) (ngoal:=303) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u10 : V 852826 327936 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 3 := vtr 0x1030410c22461842054c9407488 (M' :=511) (T' :=208) (A' :=[56, 448, 73, 146]) (by decide +kernel) u9
lemma u11 : V 29596 4480 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 3 := vtr 0x1030c1102386344305249247 (M' :=511) (T' :=208) (A' :=[56, 448, 73, 146]) (by decide +kernel) u9
lemma u12 : V 946204 397312 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 3 := vtr 0x1030c11023863443054c9487448 (M' :=511) (T' :=208) (A' :=[56, 448, 73, 146]) (by decide +kernel) u9
lemma u13 : V 47883 12800 [240, 3840, 61440, 4369, 8738, 17476] 3 := vtr 0xc32c62042453c9307348 (M' :=511) (T' :=208) (A' :=[56, 448, 73, 146]) (by decide +kernel) u9
lemma u14 : V 53469 20544 [240, 3840, 61440, 4369, 8738, 17476] 3 := vtr 0xc30c21c61041853c9307388 (M' :=511) (T' :=208) (A' :=[56, 448, 73, 146]) (by decide +kernel) u9
lemma u15 : V 56589 21504 [240, 3840, 61440, 4369, 8738, 17476] 3 := vtr 0xc30c22c62042853c9307388 (M' :=511) (T' :=208) (A' :=[56, 448, 73, 146]) (by decide +kernel) u9
lemma u16 : V 3822 1600 [240, 3840, 61440, 4369, 8738, 17476] 3 := vtr 0xc30410c21c61c41852c9247288 (M' :=511) (T' :=208) (A' :=[56, 448, 73, 146]) (by decide +kernel) u9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u17 : V 65535 30272 [240, 3840, 61440, 4369, 8738, 17476] 6 := prove_submatASV (Q:=30272) (M:=65535) (A:=[240, 3840, 61440, 4369, 8738, 17476]) (K:=6) (target:=30272) (ngoal:=35263) (m60:=1152921504606846975) (guard:=8521760) (binit:=9054370) (lanes:=[(47883, 4), (53469, 4), (56589, 4), (3822, 4)]) (by decide +kernel) (bc u13 (bc u14 (bc u15 (bc u16 ball_nil)))) (by decide +kernel)
lemma u18 : V 777975 235648 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 6 := vtr 0x10424814518624738c28938a30b4d04cd40e44f (M' :=65535) (T' :=30272) (A' :=[240, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u17
lemma u19 : V 980925 430464 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 6 := vtr 0x10410238828534630724c34934a38b4d04cd48e44f (M' :=65535) (T' :=30272) (A' :=[240, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u17
lemma u20 : V 511 208 [56, 448, 3584, 585, 1170] 3 := vtr 0x0 (M' :=511) (T' :=208) (A' :=[56, 448, 73, 146]) (by decide +kernel) u9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u21 : V 4095 1744 [56, 448, 3584, 585, 1170] 4 := prove_submatASV (Q:=1744) (M:=4095) (A:=[56, 448, 3584, 585, 1170]) (K:=4) (target:=1744) (ngoal:=2351) (m60:=34359738367) (guard:=32) (binit:=32) (lanes:=[(511, 4)]) (by decide +kernel) (bc u20 ball_nil) (by decide +kernel)
lemma u22 : V 48059 13088 [240, 3840, 61440, 4369, 8738, 17476] 4 := vtr 0xc31c62c93cc1043c730a1c530834b (M' :=4095) (T' :=1744) (A' :=[56, 448, 3584, 585, 1170]) (by decide +kernel) u21
lemma u23 : V 3647 1552 [56, 448, 3584, 585, 1170] 3 := vtr 0x2c9247288 (M' :=511) (T' :=208) (A' :=[56, 448, 73, 146]) (by decide +kernel) u9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u24 : V 4095 1616 [56, 448, 3584, 585, 1170] 4 := prove_submatASV (Q:=1616) (M:=4095) (A:=[56, 448, 3584, 585, 1170]) (K:=4) (target:=1616) (ngoal:=2479) (m60:=4294967295) (guard:=32) (binit:=32) (lanes:=[(3647, 4)]) (by decide +kernel) (bc u23 ball_nil) (by decide +kernel)
lemma u25 : V 56797 20800 [240, 3840, 61440, 4369, 8738, 17476] 4 := vtr 0xc31c62c93cc1043c730a1023c528838b (M' :=4095) (T' :=1616) (A' :=[56, 448, 3584, 585, 1170]) (by decide +kernel) u24
lemma u26 : V 61166 25184 [240, 3840, 61440, 4369, 8738, 17476] 4 := vtr 0xc32c61c93cc0c128438a3853c834b (M' :=4095) (T' :=1744) (A' :=[56, 448, 3584, 585, 1170]) (by decide +kernel) u21
lemma u27 : V 4095 864 [240, 3840, 61440, 4369, 8738, 17476] 4 := vtr 0xc30060c904c1c11041ca288 (M' :=4095) (T' :=1616) (A' :=[56, 448, 3584, 585, 1170]) (by decide +kernel) u24
lemma u28 : V 61695 28768 [240, 3840, 61440, 4369, 8738, 17476] 4 := vtr 0xc30060490cc1c11041c71ca3c230534838b (M' :=4095) (T' :=1744) (A' :=[56, 448, 3584, 585, 1170]) (by decide +kernel) u21
lemma u29 : V 65295 29440 [240, 3840, 61440, 4369, 8738, 17476] 4 := vtr 0xc30c600904c0412840473c238530834b (M' :=4095) (T' :=1744) (A' :=[56, 448, 3584, 585, 1170]) (by decide +kernel) u21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u30 : V 65535 29536 [240, 3840, 61440, 4369, 8738, 17476] 6 := prove_submatASV (Q:=29536) (M:=65535) (A:=[240, 3840, 61440, 4369, 8738, 17476]) (K:=6) (target:=29536) (ngoal:=35999) (m60:=9223372036854775807) (guard:=34905131040) (binit:=35995916385) (lanes:=[(48059, 5), (56797, 5), (61166, 5), (4095, 5), (61695, 5), (65295, 5)]) (by decide +kernel) (bc u22 (bc u25 (bc u26 (bc u27 (bc u28 (bc u29 ball_nil)))))) (by decide +kernel)
lemma u31 : V 1014750 465280 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 6 := vtr 0x10404110310224818520724638c38934b30a4d040d48f44e (M' :=65535) (T' :=29536) (A' :=[240, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u32 : V 1048575 498048 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 8 := prove_submatASV (Q:=498048) (M:=1048575) (A:=[992, 31744, 1015808, 33825, 67650, 135300, 270600]) (K:=8) (target:=498048) (ngoal:=550527) (m60:=79228162514264337593543950335) (guard:=2233928386592) (binit:=2303739447585) (lanes:=[(913275, 7), (852826, 4), (29596, 4), (946204, 4), (777975, 7), (980925, 7), (1014750, 7)]) (by decide +kernel) (bc u8 (bc u10 (bc u11 (bc u12 (bc u18 (bc u19 (bc u31 ball_nil))))))) (by decide +kernel)
lemma u33 : V 6258671 4745410 [102470, 25113, 7080064, 4260384, 22784, 533506, 1048769, 10518544] 8 := vtr 0x44514120250428328a40630730930850f50c40e40d494590511513512 (M' :=1048575) (T' :=498048) (A' :=[992, 31744, 1015808, 33825, 67650, 135300, 270600]) (by decide +kernel) u32
lemma u34 : V 777975 232640 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 6 := vtr 0x10424814524724638c28930b38a4d04cd44f40e (M' :=65535) (T' :=29536) (A' :=[240, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u30
lemma u35 : V 885627 98632 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 6 := vtr 0x1041032481451862074cc3c940a48b (M' :=4095) (T' :=868) (A' :=[240, 3840, 273, 546, 1092]) (by decide +kernel) u0
lemma u36 : V 951229 164232 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 6 := vtr 0x1040821032481452462074cc3c944a48b (M' :=4095) (T' :=868) (A' :=[240, 3840, 273, 546, 1092]) (by decide +kernel) u0
lemma u37 : V 1013790 206856 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 6 := vtr 0x1040811033883052c63474cc44940a48b (M' :=4095) (T' :=868) (A' :=[240, 3840, 273, 546, 1092]) (by decide +kernel) u0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u38 : V 1048575 241096 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 9 := prove_submatASV (Q:=241096) (M:=1048575) (A:=[992, 31744, 1015808, 33825, 67650, 135300, 270600]) (K:=9) (target:=241096) (ngoal:=807479) (m60:=1267650600228229401496703205375) (guard:=8521760) (binit:=9054370) (lanes:=[(777975, 7), (885627, 7), (951229, 7), (1013790, 7)]) (by decide +kernel) (bc u34 (bc u35 (bc u36 (bc u37 ball_nil)))) (by decide +kernel)
lemma u39 : V 12516831 8972498 [102470, 25113, 7080064, 4260384, 22784, 533506, 1048769, 10518544] 9 := vtr 0x4452015032825c450a3061882873c95cf5cb3cd34c44e4944505d2491553 (M' :=1048575) (T' :=241096) (A' :=[992, 31744, 1015808, 33825, 67650, 135300, 270600]) (by decide +kernel) u38
lemma u40 : V 912411 108552 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 6 := vtr 0x1041033882852c63474cc3c940a48b (M' :=4095) (T' :=868) (A' :=[240, 3840, 273, 546, 1092]) (by decide +kernel) u0
lemma u41 : V 984030 197000 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 6 := vtr 0x1040410821032481852462074cc40944a48b (M' :=4095) (T' :=868) (A' :=[240, 3840, 273, 546, 1092]) (by decide +kernel) u0
def tru42:TreeB:=(.branch 120 (.branch 40 (.leaf (22724,3,[192, 2112, 4228, 22528])) (.branch 80 (.leaf (23172,3,[2688, 4228, 22528])) (.leaf (294921,3,[262152, 294912])))) (.branch 160 (.leaf (327690,3,[262152, 327680])) (.branch 200 (.leaf (688772,3,[4, 33408, 131204, 688128])) (.leaf (393228,3,[262152, 393216])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oku42:treeOK 1048575 244104 tru42=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u42 : V 1048575 244104 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 9 := prove_submatASVX (Q:=244104) (M:=1048575) (A:=[992, 31744, 1015808, 33825, 67650, 135300, 270600]) (K:=9) (target:=244104) (ngoal:=804471) (m60:=633825300114114700748351602687) (guard:=8521760) (binit:=9054370) (lanes:=[(777975, 7), (912411, 7), (951229, 7), (984030, 7)]) (speedPick (marker5 tru42) oku42) (by decide +kernel) (bc u18 (bc u40 (bc u36 (bc u41 ball_nil)))) (by decide +kernel)
lemma u43 : V 15728446 13166610 [102470, 25113, 7080064, 4260384, 22784, 533506, 1048769, 10518544] 9 := vtr 0x4451412022835c428a4063072083c95cf5cc34d44e4945905d1492553 (M' :=1048575) (T' :=244104) (A' :=[992, 31744, 1015808, 33825, 67650, 135300, 270600]) (by decide +kernel) u42
lemma u44 : V 16754431 13148370 [102470, 25113, 7080064, 4260384, 22784, 533506, 1048769, 10518544] 9 := vtr 0x4451415022835c45ca5c65c734844928f40b5cc50d3ce494590591492553 (M' :=1048575) (T' :=244104) (A' :=[992, 31744, 1015808, 33825, 67650, 135300, 270600]) (by decide +kernel) u42
lemma u45 : V 777975 231552 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 6 := vtr 0x10424838c4d01452894cd18638a40e3874cb44f (M' :=65535) (T' :=29248) (A' :=[240, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u7
def tru46:TreeB:=(.branch 240 (.branch 120 (.branch 40 (.leaf (721092,3,[192, 65600, 131204, 720896])) (.branch 80 (.leaf (721540,3,[4, 66176, 131204, 720896])) (.leaf (688772,3,[640, 33412, 131204, 688128])))) (.branch 160 (.leaf (327690,3,[262152, 327680])) (.branch 200 (.leaf (739330,3,[2, 67586, 149504, 720896])) (.leaf (294921,3,[262152, 294912]))))) (.branch 360 (.branch 280 (.leaf (912411,6,[27648, 27675, 33793, 67586, 270344])) (.branch 320 (.leaf (393228,3,[262152, 393216])) (.leaf (851994,3,[18, 65538, 851968])))) (.branch 400 (.leaf (739330,3,[67586, 149504, 149506, 720896])) (.branch 440 (.leaf (984030,5,[990, 66498, 131204, 262408, 983040])) (.leaf (656260,3,[896, 900, 131204, 655616]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oku46:treeOK 1048575 240008 tru46=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u46 : V 1048575 240008 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 9 := prove_submatASVX (Q:=240008) (M:=1048575) (A:=[992, 31744, 1015808, 33825, 67650, 135300, 270600]) (K:=9) (target:=240008) (ngoal:=808567) (m60:=79228162514264337593543950335) (guard:=8521760) (binit:=9054370) (lanes:=[(777975, 7), (912411, 7), (951229, 7), (984030, 7)]) (speedPick (marker5 tru46) oku46) (by decide +kernel) (bc u45 (bc u40 (bc u36 (bc u41 ball_nil)))) (by decide +kernel)
lemma u47 : V 16243709 12634320 [102470, 25113, 7080064, 4260384, 22784, 533506, 1048769, 10518544] 9 := vtr 0x4451412025035c450a4063073083c95cf50b5cc40d44e4945905d15d2553 (M' :=1048575) (T' :=240008) (A' :=[992, 31744, 1015808, 33825, 67650, 135300, 270600]) (by decide +kernel) u46
def treeD0:TreeB:=(.branch 960 (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (9287,3,[65, 70, 8193, 9218])) (.branch 80 (.leaf (1057862,3,[70, 9218, 1056832])) (.leaf (29706,3,[4098, 9218, 20482, 24584])))) (.branch 160 (.leaf (11011072,3,[2621440, 10485760])) (.branch 200 (.leaf (10488064,3,[2099200, 10485760])) (.leaf (11534464,3,[2097280, 10485760]))))) (.branch 360 (.branch 280 (.leaf (14680096,3,[6291456, 10485760])) (.branch 320 (.leaf (11043846,4,[32774, 525314, 2621440, 8389632, 10518528])) (.leaf (4475648,3,[16896, 18688, 4211200, 4458496])))) (.branch 400 (.leaf (5570752,3,[65600, 1048768, 4259904, 4456576])) (.branch 440 (.leaf (11404288,3,[132096, 525312, 2883584])) (.leaf (9294,3,[70, 8200, 8264, 9218])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (280968,3,[256, 16520, 18688, 264320])) (.branch 560 (.leaf (11443462,6,[36870, 39174, 525314, 2885632, 10518528])) (.leaf (8397838,3,[6, 9218, 8388614, 8396808])))) (.branch 640 (.leaf (10488064,3,[8388864, 10485760])) (.branch 680 (.leaf (12461209,6,[8217, 533504, 1056921, 2883712, 10485776])) (.leaf (9287,4,[65, 70, 1094, 9218]))))) (.branch 840 (.branch 760 (.leaf (11798912,5,[2361472, 10488064, 11534464])) (.branch 800 (.leaf (29706,4,[9218, 20480, 24584, 25608])) (.leaf (9610335,5,[8217, 9218, 32838, 1048641, 1188943])))) (.branch 880 (.leaf (15467552,5,[7077888, 11011072, 14680096])) (.branch 920 (.leaf (11011072,3,[8389632, 10485760])) (.leaf (16220388,6,[98372, 1048768, 4292708, 6553728, 10518528]))))))) (.branch 1440 (.branch 1200 (.branch 1080 (.branch 1000 (.leaf (1317056,3,[6208, 264320, 1048576, 1048768])) (.branch 1040 (.leaf (12321920,5,[2883712, 11011072, 11534464])) (.leaf (2130133,4,[17, 193, 32836, 2097280, 2129936])))) (.branch 1120 (.leaf (11275520,5,[2885632, 10488064, 11011072])) (.branch 1160 (.leaf (11281545,6,[129, 533504, 2883712, 10485760, 10493961])) (.leaf (11279366,6,[6144, 525314, 2885632, 10485760, 10489862]))))) (.branch 1320 (.branch 1240 (.leaf (11534532,4,[68, 1048768, 2097280, 10485888])) (.branch 1280 (.leaf (15092536,6,[18688, 4211256, 6555648, 10485776])) (.leaf (1317056,3,[4160, 6144, 264320, 1048768])))) (.branch 1360 (.leaf (795777,4,[129, 8193, 9217, 533504])) (.branch 1400 (.leaf (11019288,4,[8216, 533504, 8389632, 11010064])) (.leaf (11043846,4,[32774, 525314, 8389632, 11042816])))))) (.branch 1680 (.branch 1560 (.branch 1480 (.leaf (2136064,3,[2099200, 2129920])) (.branch 1520 (.leaf (11534464,3,[9437184, 10485760])) (.leaf (6291984,3,[2097168, 6291456])))) (.branch 1600 (.leaf (11966916,6,[1048768, 2361472, 10518528, 10522692, 10524996])) (.branch 1640 (.leaf (4475648,3,[16896, 18688, 4194816, 4458496])) (.leaf (1057862,4,[70, 1030, 9218]))))) (.branch 1800 (.branch 1720 (.leaf (29706,3,[9218, 9224, 20482, 24584])) (.branch 1760 (.leaf (10519558,4,[1026, 32774, 2129926, 10518528])) (.leaf (11443462,6,[6400, 36870, 525314, 8557830, 10518528])))) (.branch 1880 (.branch 1840 (.leaf (11412609,6,[129, 8193, 533504, 926849, 2883712])) (.leaf (11437062,5,[525314, 2883584, 10518528, 11404288]))) (.branch 1920 (.leaf (11410434,6,[4098, 6144, 525314, 924674, 2885632])) (.leaf (4475648,3,[256, 18688, 4211200, 4458496]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okD0:treeOK 16777215 13166802 treeD0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u48 : V 16777215 13166802 [102470, 25113, 7080064, 4260384, 22784, 533506, 1048769, 10518544] 11 := prove_submatASVX (Q:=13166802) (M:=16777215) (A:=[102470, 25113, 7080064, 4260384, 22784, 533506, 1048769, 10518544]) (K:=11) (target:=13166802) (ngoal:=3610413) (m60:=11150372599265311570767859136324180752990207) (guard:=2233928386592) (binit:=2303738652964) (lanes:=[(11443462, 7), (11946393, 7), (6258671, 9), (12516831, 10), (15728446, 10), (16754431, 10), (16243709, 10)]) (speedPick (marker5 treeD0) okD0) (by decide +kernel) (bc u1 (bc u2 (bc u33 (bc u39 (bc u43 (bc u44 (bc u47 ball_nil))))))) (by decide +kernel)
lemma u49 : V 2094878554048 16112010240 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] 11 := vtr 0x9521861c92551cb1d898331134d3c73823509c448a4cf54148e585a137977cc848814896 (M' :=16777215) (T' :=13166802) (A' :=[102470, 25113, 7080064, 4260384, 22784, 533506, 1048769, 10518544]) (by decide +kernel) u48
lemma cut0 : Cut 5 0 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=2094878554048) (k:=11) (by decide +kernel) u49
lemma u50 : V 28539 3400 [992, 31744, 1057, 2114, 4228, 8456] 6 := vtr 0x10410324814518620738c28938a34b (M' :=4095) (T' :=868) (A' :=[240, 3840, 273, 546, 1092]) (by decide +kernel) u0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u51 : V 32767 7624 [992, 31744, 1057, 2114, 4228, 8456] 7 := prove_submatASV (Q:=7624) (M:=32767) (A:=[992, 31744, 1057, 2114, 4228, 8456]) (K:=7) (target:=7624) (ngoal:=25143) (m60:=72057594037927935) (guard:=32) (binit:=32) (lanes:=[(28539, 7)]) (by decide +kernel) (bc u50 ball_nil) (by decide +kernel)
lemma u52 : V 32538592 7354624 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 7 := vtr 0x2451411821c320438a2862c730834960f50b54c58d5ce (M' :=32767) (T' :=7624) (A' :=[992, 31744, 1057, 2114, 4228, 8456]) (by decide +kernel) u51
lemma u53 : V 33522656 7700736 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 7 := vtr 0x2451c11421832044ca4463c740848960f58b50c54d5ce (M' :=32767) (T' :=7624) (A' :=[992, 31744, 1057, 2114, 4228, 8456]) (by decide +kernel) u51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u54 : V 511 86 [7, 448, 73, 146] 5 := prove_submatASV (Q:=86) (M:=511) (A:=[7, 448, 73, 146]) (K:=5) (target:=86) (ngoal:=425) (m60:=1048575) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u55 : V 53469 4172 [15, 3840, 61440, 4369, 8738, 17476] 5 := vtr 0x1c61041853c9307388303302 (M' :=511) (T' :=86) (A' :=[7, 448, 73, 146]) (by decide +kernel) u54
lemma u56 : V 57582 8268 [15, 3840, 61440, 4369, 8738, 17476] 5 := vtr 0x1c61c41853c9347388383041382 (M' :=511) (T' :=86) (A' :=[7, 448, 73, 146]) (by decide +kernel) u54
lemma u57 : V 65520 13888 [15, 3840, 61440, 4369, 8738, 17476] 6 := vtr 0x1c41011421832c82052462873cc30934a38b (M' :=4095) (T' :=868) (A' :=[240, 3840, 273, 546, 1092]) (by decide +kernel) u0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u58 : V 15 6 [3, 12, 5] 3 := prove_submatASV (Q:=6) (M:=15) (A:=[3, 12, 5]) (K:=3) (target:=6) (ngoal:=9) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u59 : V 325 68 [7, 56, 448, 73, 146] 3 := vtr 0x204082183 (M' :=15) (T' :=6) (A' :=[3, 12, 5]) (by decide +kernel) u58
lemma u60 : V 54 20 [7, 56, 448, 73, 146] 3 := vtr 0x144082103101 (M' :=15) (T' :=6) (A' :=[3, 12, 5]) (by decide +kernel) u58
lemma u61 : V 390 132 [7, 56, 448, 73, 146] 3 := vtr 0x2040821c31c1 (M' :=15) (T' :=6) (A' :=[3, 12, 5]) (by decide +kernel) u58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u62 : V 511 212 [7, 56, 448, 73, 146] 6 := prove_submatASV (Q:=212) (M:=511) (A:=[7, 56, 448, 73, 146]) (K:=6) (target:=212) (ngoal:=299) (m60:=1048575) (guard:=133152) (binit:=141474) (lanes:=[(325, 4), (54, 4), (390, 4)]) (by decide +kernel) (bc u59 (bc u60 (bc u61 ball_nil))) (by decide +kernel)
lemma u63 : V 47883 12808 [15, 3840, 61440, 4369, 8738, 17476] 6 := vtr 0x2c63c90c33c4307245348 (M' :=511) (T' :=212) (A' :=[7, 56, 448, 73, 146]) (by decide +kernel) u62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u64 : V 65535 13900 [15, 3840, 61440, 4369, 8738, 17476] 8 := prove_submatASV (Q:=13900) (M:=65535) (A:=[15, 3840, 61440, 4369, 8738, 17476]) (K:=8) (target:=13900) (ngoal:=51635) (m60:=9223372036854775807) (guard:=8521760) (binit:=8788130) (lanes:=[(53469, 6), (57582, 6), (65520, 7), (47883, 7)]) (by decide +kernel) (bc u55 (bc u56 (bc u57 (bc u63 ball_nil)))) (by decide +kernel)
lemma u65 : V 28340091 3156248 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 8 := vtr 0x24838c61010414528950d18638a54e28754b5cf543 (M' :=65535) (T' :=13900) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u64
lemma u66 : V 30439357 5255448 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 8 := vtr 0x24838c61010414528950d24650a58e08228758b5cf503 (M' :=65535) (T' :=13900) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u64
lemma u67 : V 32441310 6619416 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 8 := vtr 0x2484cc61010424544958d08118640a54e44748b5cf403 (M' :=65535) (T' :=13900) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u68 : V 4095 644 [7, 448, 3584, 585, 1170] 6 := prove_submatASV (Q:=644) (M:=4095) (A:=[7, 448, 3584, 585, 1170]) (K:=6) (target:=644) (ngoal:=3451) (m60:=134217727) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u69 : V 56797 5128 [15, 3840, 61440, 4369, 8738, 17476] 6 := vtr 0x1c62c93cc0c31043c730a3c528838b3c2 (M' :=4095) (T' :=644) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u68
lemma u70 : V 60942 9736 [15, 3840, 61440, 4369, 8738, 17476] 6 := vtr 0x3c62c90c3384287381345248 (M' :=511) (T' :=212) (A' :=[7, 56, 448, 73, 146]) (by decide +kernel) u62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u71 : V 65535 13832 [15, 3840, 61440, 4369, 8738, 17476] 8 := prove_submatASV (Q:=13832) (M:=65535) (A:=[15, 3840, 61440, 4369, 8738, 17476]) (K:=8) (target:=13832) (ngoal:=51703) (m60:=36028797018963967) (guard:=133152) (binit:=137313) (lanes:=[(56797, 7), (47883, 7), (60942, 7)]) (by decide +kernel) (bc u69 (bc u63 (bc u70 ball_nil))) (by decide +kernel)
lemma u72 : V 777975 104464 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 8 := vtr 0x24838c4d01041452894cd2474cb44f24644a40e (M' :=65535) (T' :=13832) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u73 : V 33554431 7715096 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 11 := prove_submatASV (Q:=7715096) (M:=33554431) (A:=[31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208]) (K:=11) (target:=7715096) (ngoal:=25839335) (m60:=91343852333181432387730302044767688728495783935) (guard:=34905131040) (binit:=37086701795) (lanes:=[(32538592, 8), (33522656, 8), (28340091, 9), (30439357, 9), (32441310, 9), (777975, 9)]) (by decide +kernel) (bc u52 (bc u53 (bc u65 (bc u66 (bc u67 (bc u72 ball_nil)))))) (by decide +kernel)
lemma u74 : V 2162524022686 83757745168 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] 11 := vtr 0x94a98f9d4a199051c634b9d07d50419489cd5528570c320798c7d18160c23497ce853898904 (M' :=33554431) (T' :=7715096) (A' :=[31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208]) (by decide +kernel) u73
lemma cut1 : Cut 5 1 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=2162524022686) (k:=11) (by decide +kernel) u74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u75 : V 15 9 [3, 5] 3 := prove_submatASV (Q:=9) (M:=15) (A:=[3, 5]) (K:=3) (target:=9) (ngoal:=6) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u76 : V 45 33 [7, 448, 73, 146] 3 := vtr 0x144143142 (M' :=15) (T' :=9) (A' :=[3, 5]) (by decide +kernel) u75
lemma u77 : V 360 96 [7, 448, 73, 146] 3 := vtr 0x144143202181 (M' :=15) (T' :=9) (A' :=[3, 5]) (by decide +kernel) u75
lemma u78 : V 54 34 [7, 448, 73, 146] 3 := vtr 0x144103102101 (M' :=15) (T' :=9) (A' :=[3, 5]) (by decide +kernel) u75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u79 : V 511 99 [7, 448, 73, 146] 7 := prove_submatASV (Q:=99) (M:=511) (A:=[7, 448, 73, 146]) (K:=7) (target:=99) (ngoal:=412) (m60:=1048575) (guard:=133152) (binit:=145635) (lanes:=[(45, 4), (360, 4), (54, 4)]) (by decide +kernel) (bc u76 (bc u77 (bc u78 ball_nil))) (by decide +kernel)
lemma u80 : V 1341103540321 138512695329 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] 7 := vtr 0x9462c5184a098c8787903942 (M' :=511) (T' :=99) (A' :=[7, 448, 73, 146]) (by decide +kernel) u79
lemma cut2 : Cut 5 2 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=1341103540321) (k:=7) (by decide +kernel) u80
lemma u81 : V 1799594443520 150324903936 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] 7 := vtr 0x9462452049c9548507a03842801 (M' :=511) (T' :=99) (A' :=[7, 448, 73, 146]) (by decide +kernel) u79
lemma cut3 : Cut 5 3 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=1799594443520) (k:=7) (by decide +kernel) u81
lemma u82 : V 852826 66312 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 5 := vtr 0x1060440454c94074882434014c2 (M' :=511) (T' :=86) (A' :=[7, 448, 73, 146]) (by decide +kernel) u54
lemma u83 : V 913275 109320 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 8 := vtr 0x10838c4d02440052894cd14104638a40e18238740b48f403 (M' :=65535) (T' :=13900) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u64
lemma u84 : V 48048 12928 [240, 3840, 61440, 4369, 8738, 17476] 6 := vtr 0x2c63c91c33c43071012453482c2 (M' :=511) (T' :=212) (A' :=[7, 56, 448, 73, 146]) (by decide +kernel) u62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u85 : V 4095 1712 [56, 448, 3584, 585, 1170] 6 := prove_submatASV (Q:=1712) (M:=4095) (A:=[56, 448, 3584, 585, 1170]) (K:=6) (target:=1712) (ngoal:=2383) (m60:=34359738367) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u86 : V 56797 21696 [240, 3840, 61440, 4369, 8738, 17476] 6 := vtr 0xc32c93cc1c63c730a10410228838b3c5 (M' :=4095) (T' :=1712) (A' :=[56, 448, 3584, 585, 1170]) (by decide +kernel) u85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u87 : V 65535 30400 [240, 3840, 61440, 4369, 8738, 17476] 8 := prove_submatASV (Q:=30400) (M:=65535) (A:=[240, 3840, 61440, 4369, 8738, 17476]) (K:=8) (target:=30400) (ngoal:=35135) (m60:=9223372036854775807) (guard:=2080) (binit:=2145) (lanes:=[(48048, 7), (56797, 7)]) (by decide +kernel) (bc u84 (bc u86 ball_nil)) (by decide +kernel)
lemma u88 : V 777975 236160 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 8 := vtr 0x10438c4d02482894cd14538a40e1864cb44f447 (M' :=65535) (T' :=30400) (A' :=[240, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u87
lemma u89 : V 53469 4292 [240, 3840, 61440, 4369, 8738, 17476] 5 := vtr 0xc60040853c9307388383381302 (M' :=511) (T' :=86) (A' :=[7, 448, 73, 146]) (by decide +kernel) u54
lemma u90 : V 65295 13828 [240, 3840, 61440, 4369, 8738, 17476] 6 := vtr 0x2c82052462873cc30934a38b (M' :=4095) (T' :=868) (A' :=[240, 3840, 273, 546, 1092]) (by decide +kernel) u0
lemma u91 : V 48059 12960 [240, 3840, 61440, 4369, 8738, 17476] 6 := vtr 0xc32c93cc1c63c730a10430834b305 (M' :=4095) (T' :=1712) (A' :=[56, 448, 3584, 585, 1170]) (by decide +kernel) u85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u92 : V 65535 14052 [240, 3840, 61440, 4369, 8738, 17476] 8 := prove_submatASV (Q:=14052) (M:=65535) (A:=[240, 3840, 61440, 4369, 8738, 17476]) (K:=8) (target:=14052) (ngoal:=51483) (m60:=18446744073709551615) (guard:=133152) (binit:=137314) (lanes:=[(53469, 6), (65295, 7), (48059, 7)]) (by decide +kernel) (bc u89 (bc u90 (bc u91 ball_nil))) (by decide +kernel)
lemma u93 : V 980925 177032 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 8 := vtr 0x10408210338c28930a34b4d04cd44e48f4c81454c6447 (M' :=65535) (T' :=14052) (A' :=[240, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u92
def tru94:TreeB:=(.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (590400,3,[65600, 589824])) (.leaf (19008,3,[576, 2112]))) (.branch 120 (.leaf (294921,3,[32769, 294912])) (.leaf (590400,3,[576, 65600])))) (.branch 240 (.branch 200 (.leaf (721604,5,[704, 708, 65600, 131204])) (.leaf (983644,6,[576, 65600, 131652, 262152, 983040]))) (.branch 280 (.leaf (393228,3,[262152, 393216])) (.branch 320 (.leaf (19008,3,[2112, 18432])) (.leaf (20083,5,[608, 1057, 3171, 19456])))))) (.branch 520 (.branch 440 (.branch 400 (.leaf (852826,5,[65602, 262408, 851968, 851994])) (.leaf (4644,3,[544, 4128]))) (.branch 480 (.leaf (2672,4,[608, 2080, 2112])) (.leaf (912411,6,[27648, 101379, 304137, 884736])))) (.branch 600 (.branch 560 (.leaf (327690,3,[65538, 327680])) (.leaf (626290,6,[608, 3072, 33824, 67650, 622592]))) (.branch 640 (.leaf (852826,4,[65602, 589842, 851968])) (.branch 680 (.leaf (852826,5,[832, 65602, 851968, 852232])) (.leaf (642675,7,[608, 20064, 33825, 67650, 622592])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oku94:treeOK 1048575 244616 tru94=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u94 : V 1048575 244616 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 10 := prove_submatASVX (Q:=244616) (M:=1048575) (A:=[992, 31744, 1015808, 33825, 67650, 135300, 270600]) (K:=10) (target:=244616) (ngoal:=803959) (m60:=1267650600228229401496703205375) (guard:=8521760) (binit:=8788068) (lanes:=[(852826, 6), (913275, 9), (777975, 9), (980925, 9)]) (speedPick (marker5 tru94) oku94) (by decide +kernel) (bc u82 (bc u83 (bc u88 (bc u93 ball_nil)))) (by decide +kernel)
lemma u95 : V 2086286489024 282399949824 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] 10 := vtr 0x9451811c220328498a3063473884099cf48b4cc50d58ea147907d1812893 (M' :=1048575) (T' :=244616) (A' :=[992, 31744, 1015808, 33825, 67650, 135300, 270600]) (by decide +kernel) u94
lemma cut4 : Cut 5 4 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=2086286489024) (k:=10) (by decide +kernel) u95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u96 : V 4095 1925 [7, 448, 3584, 585, 1170] 7 := prove_submatASV (Q:=1925) (M:=4095) (A:=[7, 448, 3584, 585, 1170]) (K:=7) (target:=1925) (ngoal:=2170) (m60:=68719476735) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u97 : V 56797 23561 [15, 3840, 61440, 4369, 8738, 17476] 7 := vtr 0x1c63cc3c90c310430a3c73c538b3883c2 (M' :=4095) (T' :=1925) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u98 : V 4095 1797 [7, 448, 3584, 585, 1170] 7 := prove_submatASV (Q:=1797) (M:=4095) (A:=[7, 448, 3584, 585, 1170]) (K:=7) (target:=1797) (ngoal:=2298) (m60:=34359738367) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u99 : V 48059 14345 [15, 3840, 61440, 4369, 8738, 17476] 7 := vtr 0x1c63cc3c90c31c534b24824430a3c7 (M' :=4095) (T' :=1797) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u98
lemma u100 : V 61166 27656 [15, 3840, 61440, 4369, 8738, 17476] 7 := vtr 0x1c63cc0c93c31c534b04824218438a3c7341 (M' :=4095) (T' :=1797) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u101 : V 65535 31753 [15, 3840, 61440, 4369, 8738, 17476] 9 := prove_submatASV (Q:=31753) (M:=65535) (A:=[15, 3840, 61440, 4369, 8738, 17476]) (K:=9) (target:=31753) (ngoal:=33782) (m60:=9223372036854775807) (guard:=133152) (binit:=137313) (lanes:=[(56797, 8), (48059, 8), (61166, 8)]) (by decide +kernel) (bc u97 (bc u99 (bc u100 ball_nil))) (by decide +kernel)
lemma u102 : V 1592359170763 355408576513 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] 9 := vtr 0x948a1098c9049467ce7ca18578d7897c784fa0b903 (M' :=65535) (T' :=31753) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u101
lemma cut5 : Cut 5 5 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=1592359170763) (k:=9) (by decide +kernel) u102
lemma cut6 : Cut 5 6 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=1341103540321) (k:=7) (by decide +kernel) u80
lemma cut7 : Cut 5 7 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=1799594443520) (k:=7) (by decide +kernel) u81
lemma u103 : V 2092730537792 563719816192 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] 10 := vtr 0x9451812422032849ca48654750858998f30b3cc98d40ea14790851812893 (M' :=1048575) (T' :=244616) (A' :=[992, 31744, 1015808, 33825, 67650, 135300, 270600]) (by decide +kernel) u94
lemma cut8 : Cut 5 8 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=2092730537792) (k:=10) (by decide +kernel) u103
lemma u104 : V 1869387924301 632434982913 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] 9 := vtr 0x948a109cc90424684e54a90218578d48948780f50b (M' :=65535) (T' :=31753) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u101
lemma cut9 : Cut 5 9 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=1869387924301) (k:=9) (by decide +kernel) u104
lemma cut10 : Cut 5 10 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=1341103540321) (k:=7) (by decide +kernel) u80
lemma u105 : V 1522565948032 148176404480 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] 7 := vtr 0x9461c52449893483c7a037c2841 (M' :=511) (T' :=99) (A' :=[7, 448, 73, 146]) (by decide +kernel) u79
lemma cut11 : Cut 5 11 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=1522565948032) (k:=7) (by decide +kernel) u105
lemma u106 : V 2073398391488 836445437952 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] 9 := vtr 0x948a1098c9c418678e30a4829457cd7894c17c784fa0b543 (M' :=65535) (T' :=31753) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u101
lemma cut12 : Cut 5 12 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=2073398391488) (k:=9) (by decide +kernel) u106
lemma cut13 : Cut 5 13 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=1869387924301) (k:=9) (by decide +kernel) u104
lemma cut14 : Cut 5 14 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=1341103540321) (k:=7) (by decide +kernel) u80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u107 : V 63 27 [3, 48, 21] 4 := prove_submatASV (Q:=27) (M:=63) (A:=[3, 48, 21]) (K:=4) (target:=27) (ngoal:=36) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u108 : V 2605 549 [7, 448, 3584, 585, 1170] 4 := vtr 0x1442c60822c3245 (M' :=63) (T' :=27) (A' :=[3, 48, 21]) (by decide +kernel) u107
lemma u109 : V 3120 1056 [7, 448, 3584, 585, 1170] 3 := vtr 0x1441032c2281 (M' :=15) (T' :=9) (A' :=[3, 5]) (by decide +kernel) u75
lemma u110 : V 432 160 [7, 448, 73, 146] 3 := vtr 0x1441032021c1 (M' :=15) (T' :=9) (A' :=[3, 5]) (by decide +kernel) u75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u111 : V 511 229 [7, 448, 73, 146] 6 := prove_submatASV (Q:=229) (M:=511) (A:=[7, 448, 73, 146]) (K:=6) (target:=229) (ngoal:=282) (m60:=1048575) (guard:=2080) (binit:=2210) (lanes:=[(360, 4), (432, 4)]) (by decide +kernel) (bc u77 (bc u110 ball_nil)) (by decide +kernel)
lemma u112 : V 3647 1573 [7, 448, 3584, 585, 1170] 6 := vtr 0x2c9288247 (M' :=511) (T' :=229) (A' :=[7, 448, 73, 146]) (by decide +kernel) u111
lemma u113 : V 4088 1952 [7, 448, 3584, 585, 1170] 6 := vtr 0x2c92c30c5248182287241 (M' :=511) (T' :=229) (A' :=[7, 448, 73, 146]) (by decide +kernel) u111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u114 : V 4095 1957 [7, 448, 3584, 585, 1170] 8 := prove_submatASV (Q:=1957) (M:=4095) (A:=[7, 448, 3584, 585, 1170]) (K:=8) (target:=1957) (ngoal:=2138) (m60:=34359738367) (guard:=8521760) (binit:=8788259) (lanes:=[(2605, 5), (3120, 4), (3647, 7), (4088, 7)]) (by decide +kernel) (bc u108 (bc u109 (bc u112 (bc u113 ball_nil)))) (by decide +kernel)
lemma u115 : V 1858647883971 759135993857 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] 8 := vtr 0x946a0c9c990318478a4871c57cb4c8 (M' :=4095) (T' :=1957) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u114
lemma cut15 : Cut 5 15 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=1858647883971) (k:=8) (by decide +kernel) u115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u116 : V 15 9 [12, 5] 3 := prove_submatASV (Q:=9) (M:=15) (A:=[12, 5]) (K:=3) (target:=9) (ngoal:=6) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u117 : V 360 264 [7, 448, 73, 146] 3 := vtr 0x1420c1204183 (M' :=15) (T' :=9) (A' :=[12, 5]) (by decide +kernel) u116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u118 : V 511 267 [7, 448, 73, 146] 6 := prove_submatASV (Q:=267) (M:=511) (A:=[7, 448, 73, 146]) (K:=6) (target:=267) (ngoal:=244) (m60:=1048575) (guard:=32) (binit:=34) (lanes:=[(360, 4)]) (by decide +kernel) (bc u117 ball_nil) (by decide +kernel)
lemma u119 : V 57582 32806 [15, 3840, 61440, 4369, 8738, 17476] 6 := vtr 0x1c60c33c91850c2388384381347 (M' :=511) (T' :=267) (A' :=[7, 448, 73, 146]) (by decide +kernel) u118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u120 : V 65535 37670 [15, 3840, 61440, 4369, 8738, 17476] 8 := prove_submatASV (Q:=37670) (M:=65535) (A:=[15, 3840, 61440, 4369, 8738, 17476]) (K:=8) (target:=37670) (ngoal:=27865) (m60:=9223372036854775807) (guard:=32) (binit:=33) (lanes:=[(57582, 7)]) (by decide +kernel) (bc u119 ball_nil) (by decide +kernel)
lemma u121 : V 33036221 17306764 [1048606, 2624513, 483328, 29396992, 1061920, 100418, 9044100, 6553864] 8 := vtr 0x24800c10461020754b10358f1455495012464ca4c25ce (M' :=65535) (T' :=37670) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u120
lemma u122 : V 30831548 16920716 [1048606, 2624513, 483328, 29396992, 1061920, 100418, 9044100, 6553864] 8 := vtr 0x24838c10461020748b10358f14534950124644a4425ce (M' :=65535) (T' :=37670) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u123 : V 63 37 [12, 48, 21] 3 := prove_submatASV (Q:=37) (M:=63) (A:=[12, 48, 21]) (K:=3) (target:=37) (ngoal:=26) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u124 : V 438 274 [56, 448, 73, 146] 3 := vtr 0x821442060811031c5 (M' :=63) (T' :=37) (A' :=[12, 48, 21]) (by decide +kernel) u123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u125 : V 511 346 [56, 448, 73, 146] 5 := prove_submatASV (Q:=346) (M:=511) (A:=[56, 448, 73, 146]) (K:=5) (target:=346) (ngoal:=165) (m60:=1048575) (guard:=32) (binit:=33) (lanes:=[(438, 4)]) (by decide +kernel) (bc u124 ball_nil) (by decide +kernel)
lemma u126 : V 25326240 16920704 [1048606, 2624513, 483328, 29396992, 1061920, 100418, 9044100, 6553864] 5 := vtr 0x2431411c26093075c8386344445 (M' :=511) (T' :=346) (A' :=[56, 448, 73, 146]) (by decide +kernel) u125
lemma u127 : V 25725633 17336448 [1048606, 2624513, 483328, 29396992, 1061920, 100418, 9044100, 6553864] 5 := vtr 0x2431811c26093c75c83c62c44c5 (M' :=511) (T' :=346) (A' :=[56, 448, 73, 146]) (by decide +kernel) u125
lemma u128 : V 511 88 [56, 448, 3584, 585, 1170] 3 := vtr 0x412061c4185 (M' :=511) (T' :=208) (A' :=[56, 448, 73, 146]) (by decide +kernel) u9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u129 : V 4095 3672 [56, 448, 3584, 585, 1170] 4 := prove_submatASV (Q:=3672) (M:=4095) (A:=[56, 448, 3584, 585, 1170]) (K:=4) (target:=3672) (ngoal:=423) (m60:=68719476735) (guard:=32) (binit:=32) (lanes:=[(511, 4)]) (by decide +kernel) (bc u128 ball_nil) (by decide +kernel)
lemma u130 : V 768944 725760 [15, 3840, 61440, 983040, 69905, 139810, 279620] 4 := vtr 0x1c33c92c64cc4c234824544b2413073c440a (M' :=4095) (T' :=3672) (A' :=[56, 448, 3584, 585, 1170]) (by decide +kernel) u129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u131 : V 1048575 725764 [15, 3840, 61440, 983040, 69905, 139810, 279620] 8 := prove_submatASV (Q:=725764) (M:=1048575) (A:=[15, 3840, 61440, 983040, 69905, 139810, 279620]) (K:=8) (target:=725764) (ngoal:=322811) (m60:=2475880078570760549798248447) (guard:=32) (binit:=35) (lanes:=[(768944, 5)]) (by decide +kernel) (bc u130 ball_nil) (by decide +kernel)
lemma u132 : V 24510331 16825352 [1048606, 2624513, 483328, 29396992, 1061920, 100418, 9044100, 6553864] 8 := vtr 0x24839000c10461420748f54b10359320640e00a59220540d549501 (M' :=1048575) (T' :=725764) (A' :=[15, 3840, 61440, 983040, 69905, 139810, 279620]) (by decide +kernel) u131
lemma u133 : V 56589 38148 [240, 3840, 61440, 4369, 8738, 17476] 5 := vtr 0xc30c23c93073882c63c4285 (M' :=511) (T' :=346) (A' :=[56, 448, 73, 146]) (by decide +kernel) u125
lemma u134 : V 57582 41060 [240, 3840, 61440, 4369, 8738, 17476] 5 := vtr 0xc30410c23c9347388386384345 (M' :=511) (T' :=346) (A' :=[56, 448, 73, 146]) (by decide +kernel) u125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u135 : V 65535 46452 [240, 3840, 61440, 4369, 8738, 17476] 8 := prove_submatASV (Q:=46452) (M:=65535) (A:=[240, 3840, 61440, 4369, 8738, 17476]) (K:=8) (target:=46452) (ngoal:=19083) (m60:=9223372036854775807) (guard:=2080) (binit:=2210) (lanes:=[(56589, 6), (57582, 6)]) (by decide +kernel) (bc u133 (bc u134 ball_nil)) (by decide +kernel)
lemma u136 : V 25951969 17480832 [1048606, 2624513, 483328, 29396992, 1061920, 100418, 9044100, 6553864] 8 := vtr 0x2441821411c338c40a34944b61060e5cf1485c64454c7 (M' :=65535) (T' :=46452) (A' :=[240, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u135
def treeD16:TreeB:=(.branch 880 (.branch 440 (.branch 200 (.branch 80 (.branch 40 (.leaf (20971544,3,[4194312, 20971520])) (.leaf (8392864,3,[8388736, 8392704]))) (.branch 120 (.leaf (8421568,3,[8388736, 8421376])) (.branch 160 (.leaf (25690113,3,[8912896, 25165824])) (.leaf (25313280,3,[8519680, 25165824]))))) (.branch 320 (.branch 240 (.leaf (76833,3,[3073, 9248, 67584, 73728])) (.branch 280 (.leaf (29361052,6,[28, 924, 4194568, 8388740])) (.leaf (20972576,3,[4195328, 20971520])))) (.branch 360 (.leaf (25691169,5,[1056, 8912896, 8913921, 25165824])) (.branch 400 (.leaf (20973632,3,[4196352, 20971520])) (.leaf (8617984,3,[8421376, 8519680])))))) (.branch 640 (.branch 520 (.branch 480 (.leaf (20979744,3,[4202496, 20971520])) (.leaf (29360512,3,[8388736, 12583296, 29360128]))) (.branch 560 (.leaf (29360768,5,[4194304, 20972032, 29360128])) (.branch 600 (.leaf (25326240,5,[8519808, 8532128, 25169920, 25325568])) (.leaf (25951969,7,[100416, 527361, 9057440, 9134208, 25202688]))))) (.branch 760 (.branch 680 (.leaf (25951969,7,[100416, 221184, 9047169, 9057440, 25202688])) (.branch 720 (.leaf (29361052,6,[28, 924, 4194568, 8388740, 29360128])) (.leaf (25165844,3,[8388612, 25165824])))) (.branch 800 (.leaf (32505825,7,[13344, 483328, 9144512, 15601025, 29396992])) (.branch 840 (.leaf (22311736,6,[1048600, 1060896, 1335320, 4456712, 20975616])) (.leaf (25851553,6,[13344, 9045121, 9068672, 25169920]))))))) (.branch 1320 (.branch 1080 (.branch 960 (.branch 920 (.leaf (25730785,6,[527361, 8913024, 25202688, 25203744, 25204800])) (.leaf (31987617,6,[5152, 6817025, 8913024, 29364224]))) (.branch 1000 (.leaf (11045056,5,[2623488, 8421376, 8913024, 11010176])) (.branch 1040 (.leaf (25851553,6,[13344, 9044096, 9045121, 25169920, 25325568])) (.leaf (25695905,5,[8913024, 8918176, 25169920, 25695233]))))) (.branch 1200 (.branch 1120 (.leaf (25168065,5,[2049, 8388736, 25165824, 25167936])) (.branch 1160 (.leaf (25695905,5,[5152, 8913024, 16781856, 25169920])) (.leaf (25730785,6,[527361, 8918176, 8947904, 25202688])))) (.branch 1240 (.leaf (76833,3,[3073, 9248, 75776])) (.branch 1280 (.leaf (25725633,5,[8913024, 8947904, 25198592, 25724929])) (.leaf (25166464,3,[640, 8388736])))))) (.branch 1560 (.branch 1440 (.branch 1360 (.leaf (8617986,4,[8421376, 8519682, 8585216])) (.branch 1400 (.leaf (25321504,5,[8224, 8519680, 8544256, 25165824])) (.leaf (25692225,5,[2112, 8912896, 8914945, 25165824])))) (.branch 1480 (.leaf (25851553,6,[13344, 9044096, 25169920, 25325568, 25695233])) (.branch 1520 (.leaf (29770652,6,[4456712, 8519812, 8798340, 8798364, 29360128])) (.leaf (29360536,5,[4194568, 8388760, 29360128, 29360256]))))) (.branch 1680 (.branch 1600 (.leaf (32405409,7,[13344, 7079169, 9044096, 29364224, 29782016])) (.branch 1640 (.leaf (25692225,5,[8912896, 8914945, 25165824, 25167936])) (.leaf (25326240,5,[12320, 8519808, 16781856, 25169920])))) (.branch 1720 (.leaf (25851553,6,[13344, 9044096, 9068672, 25169920, 25695233])) (.branch 1760 (.leaf (32017345,6,[34880, 6818049, 8913024, 29392896])) (.leaf (25730785,6,[527361, 8913024, 8918176, 25202688, 25204800]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okD16:treeOK 33554431 17480844 treeD16=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u137 : V 33554431 17480844 [1048606, 2624513, 483328, 29396992, 1061920, 100418, 9044100, 6553864] 11 := prove_submatASVX (Q:=17480844) (M:=33554431) (A:=[1048606, 2624513, 483328, 29396992, 1061920, 100418, 9044100, 6553864]) (K:=11) (target:=17480844) (ngoal:=16073587) (m60:=22835963083295358096932575511191922182123945983) (guard:=34905131040) (binit:=37087500450) (lanes:=[(33036221, 9), (30831548, 9), (25326240, 6), (25725633, 6), (24510331, 9), (25951969, 9)]) (speedPick (marker5 treeD16) okD16) (by decide +kernel) (bc u121 (bc u122 (bc u126 (bc u127 (bc u132 (bc u136 ball_nil)))))) (by decide +kernel)
lemma u138 : V 2194744266556 1112401888304 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] 11 := vtr 0x94a9cf981905a192c95d34561448d79474513cc14285084650e9cb09580d9c88d28d4903898 (M' :=33554431) (T' :=17480844) (A' :=[1048606, 2624513, 483328, 29396992, 1061920, 100418, 9044100, 6553864]) (by decide +kernel) u137
lemma cut16 : Cut 5 16 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=2194744266556) (k:=11) (by decide +kernel) u138
lemma u139 : V 65535 13832 [15, 3840, 61440, 983040, 69905, 139810, 279620] 8 := vtr 0x0 (M' :=65535) (T' :=13832) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u140 : V 1048575 996872 [15, 3840, 61440, 983040, 69905, 139810, 279620] 9 := prove_submatASV (Q:=996872) (M:=1048575) (A:=[15, 3840, 61440, 983040, 69905, 139810, 279620]) (K:=9) (target:=996872) (ngoal:=51703) (m60:=633825300114114700748351602687) (guard:=32) (binit:=32) (lanes:=[(65535, 9)]) (by decide +kernel) (bc u139 ball_nil) (by decide +kernel)
lemma u141 : V 24895223 24221712 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 9 := vtr 0x24838c4d010461414528960d51124760b44f59324644a50e552 (M' :=1048575) (T' :=996872) (A' :=[15, 3840, 61440, 983040, 69905, 139810, 279620]) (by decide +kernel) u140
lemma u142 : V 60 36 [3, 48, 21] 3 := vtr 0xc2081144103 (M' :=15) (T' :=9) (A' :=[12, 5]) (by decide +kernel) u116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u143 : V 63 39 [3, 48, 21] 4 := prove_submatASV (Q:=39) (M:=63) (A:=[3, 48, 21]) (K:=4) (target:=39) (ngoal:=24) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(60, 4)]) (by decide +kernel) (bc u142 ball_nil) (by decide +kernel)
lemma u144 : V 3126 2070 [7, 448, 3584, 585, 1170] 4 := vtr 0x1442c6082103285281 (M' :=63) (T' :=39) (A' :=[3, 48, 21]) (by decide +kernel) u143
lemma u145 : V 4088 2768 [7, 448, 3584, 585, 1170] 5 := vtr 0x1430c11022c92472882c6244285 (M' :=511) (T' :=346) (A' :=[56, 448, 73, 146]) (by decide +kernel) u125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u146 : V 4095 2774 [7, 448, 3584, 585, 1170] 7 := prove_submatASV (Q:=2774) (M:=4095) (A:=[7, 448, 3584, 585, 1170]) (K:=7) (target:=2774) (ngoal:=1321) (m60:=34359738367) (guard:=2080) (binit:=2146) (lanes:=[(3126, 5), (4088, 6)]) (by decide +kernel) (bc u144 (bc u145 ball_nil)) (by decide +kernel)
lemma u147 : V 61166 42572 [15, 3840, 61440, 4369, 8738, 17476] 7 := vtr 0x1c62c90c33cc1c424704134a34528828238b (M' :=4095) (T' :=2774) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u148 : V 65535 46668 [15, 3840, 61440, 4369, 8738, 17476] 8 := prove_submatASV (Q:=46668) (M:=65535) (A:=[15, 3840, 61440, 4369, 8738, 17476]) (K:=8) (target:=46668) (ngoal:=18867) (m60:=18446744073709551615) (guard:=32) (binit:=32) (lanes:=[(61166, 8)]) (by decide +kernel) (bc u147 ball_nil) (by decide +kernel)
lemma u149 : V 28340091 19933464 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 8 := vtr 0x24838c10461014528950d18638a54e28754b5435cf (M' :=65535) (T' :=46668) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u148
lemma u150 : V 30439357 22032664 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 8 := vtr 0x24838c10461014528950d24650a08258e28758b5035cf (M' :=65535) (T' :=46668) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u148
lemma u151 : V 32441310 23396632 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 8 := vtr 0x2484cc10461024544908158d18640a54e44748b4035cf (M' :=65535) (T' :=46668) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u148
lemma u152 : V 777975 104464 [31, 31744, 1015808, 33825, 67650, 135300, 270600] 8 := vtr 0x24838c4d01041452894cd2474cb44f24644a40e (M' :=65535) (T' :=13832) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u153 : V 1048575 375064 [31, 31744, 1015808, 33825, 67650, 135300, 270600] 9 := prove_submatASV (Q:=375064) (M:=1048575) (A:=[31, 31744, 1015808, 33825, 67650, 135300, 270600]) (K:=9) (target:=375064) (ngoal:=673511) (m60:=633825300114114700748351602687) (guard:=32) (binit:=32) (lanes:=[(777975, 9)]) (by decide +kernel) (bc u152 ball_nil) (by decide +kernel)
lemma u154 : V 1048575 375064 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 9 := vtr 0x0 (M' :=1048575) (T' :=375064) (A' :=[31, 31744, 1015808, 33825, 67650, 135300, 270600]) (by decide +kernel) u153
lemma u155 : V 913275 634184 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 8 := vtr 0x10400210324c14a18918b4d04ce40d48f4881861854c7 (M' :=65535) (T' :=46452) (A' :=[240, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u135
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u156 : V 1048575 765384 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 9 := prove_submatASV (Q:=765384) (M:=1048575) (A:=[992, 31744, 1015808, 33825, 67650, 135300, 270600]) (K:=9) (target:=765384) (ngoal:=283191) (m60:=633825300114114700748351602687) (guard:=32) (binit:=32) (lanes:=[(913275, 9)]) (by decide +kernel) (bc u155 ball_nil) (by decide +kernel)
lemma u157 : V 33554400 24492288 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 9 := vtr 0x2451411c318220438a2863082c73494cf3cb44d40c48e6145105925515d3 (M' :=1048575) (T' :=765384) (A' :=[992, 31744, 1015808, 33825, 67650, 135300, 270600]) (by decide +kernel) u156
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u158 : V 33554431 24492312 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 11 := prove_submatASV (Q:=24492312) (M:=33554431) (A:=[31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208]) (K:=11) (target:=24492312) (ngoal:=9062119) (m60:=91343852333181432387730302044767688728495783935) (guard:=34905131040) (binit:=35996182689) (lanes:=[(24895223, 10), (28340091, 9), (30439357, 9), (32441310, 9), (1048575, 10), (33554400, 10)]) (by decide +kernel) (bc u141 (bc u149 (bc u150 (bc u151 (bc u154 (bc u157 ball_nil)))))) (by decide +kernel)
lemma u159 : V 2162524022686 1183269372944 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] 11 := vtr 0x94a98f9d4905a191c634b9d00417d59489cd5520c385720798c7d10c28163497ce853904898 (M' :=33554431) (T' :=24492312) (A' :=[31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208]) (by decide +kernel) u158
lemma cut17 : Cut 5 17 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=2162524022686) (k:=11) (by decide +kernel) u159
lemma u160 : V 45 12 [56, 448, 73, 146] 3 := vtr 0x84003142 (M' :=15) (T' :=9) (A' :=[3, 5]) (by decide +kernel) u75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u161 : V 63 39 [12, 48, 21] 4 := prove_submatASV (Q:=39) (M:=63) (A:=[12, 48, 21]) (K:=4) (target:=39) (ngoal:=24) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u162 : V 438 278 [56, 448, 73, 146] 4 := vtr 0x821442060811031c5 (M' :=63) (T' :=39) (A' :=[12, 48, 21]) (by decide +kernel) u161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u163 : V 511 350 [56, 448, 73, 146] 7 := prove_submatASV (Q:=350) (M:=511) (A:=[56, 448, 73, 146]) (K:=7) (target:=350) (ngoal:=161) (m60:=262143) (guard:=2080) (binit:=2211) (lanes:=[(45, 4), (438, 5)]) (by decide +kernel) (bc u160 (bc u162 ball_nil)) (by decide +kernel)
lemma u164 : V 1537598391808 1245540615168 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] 7 := vtr 0x943241282a098478889863c4405 (M' :=511) (T' :=350) (A' :=[56, 448, 73, 146]) (by decide +kernel) u163
lemma cut18 : Cut 5 18 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=1537598391808) (k:=7) (by decide +kernel) u164
lemma cut19 : Cut 5 19 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=1537598391808) (k:=7) (by decide +kernel) u164
lemma u165 : V 2730 2210 [240, 3840, 273, 546, 1092] 4 := vtr 0x2c61c21c32452c1 (M' :=63) (T' :=39) (A' :=[3, 48, 21]) (by decide +kernel) u143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u166 : V 4095 2466 [240, 3840, 273, 546, 1092] 6 := prove_submatASV (Q:=2466) (M:=4095) (A:=[240, 3840, 273, 546, 1092]) (K:=6) (target:=2466) (ngoal:=1629) (m60:=34359738367) (guard:=32) (binit:=33) (lanes:=[(2730, 5)]) (by decide +kernel) (bc u165 ball_nil) (by decide +kernel)
lemma u167 : V 65520 39456 [15, 3840, 61440, 4369, 8738, 17476] 6 := vtr 0x1c41831011422c82872052463cc38b30934a (M' :=4095) (T' :=2466) (A' :=[240, 3840, 273, 546, 1092]) (by decide +kernel) u166
lemma u168 : V 48059 39459 [15, 3840, 61440, 4369, 8738, 17476] 7 := vtr 0x1c60c92c33cc10400710130a1c504830234b (M' :=4095) (T' :=2774) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u146
lemma u169 : V 56797 38917 [15, 3840, 61440, 4369, 8738, 17476] 7 := vtr 0x1c60cc0c93c31853cb3c838218400a301 (M' :=4095) (T' :=1797) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u170 : V 65535 39463 [15, 3840, 61440, 4369, 8738, 17476] 9 := prove_submatASV (Q:=39463) (M:=65535) (A:=[15, 3840, 61440, 4369, 8738, 17476]) (K:=9) (target:=39463) (ngoal:=26072) (m60:=18446744073709551615) (guard:=8521760) (binit:=8788130) (lanes:=[(65520, 7), (57582, 7), (48059, 8), (56797, 8)]) (by decide +kernel) (bc u167 (bc u119 (bc u168 (bc u169 ball_nil)))) (by decide +kernel)
lemma u171 : V 1633161518193 1375463343153 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] 9 := vtr 0x94890498ca1098714344b8cf98530978d44698240a88e (M' :=65535) (T' :=39463) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u170
lemma cut20 : Cut 5 20 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=1633161518193) (k:=9) (by decide +kernel) u171
lemma u172 : V 908752 613440 [15, 3840, 61440, 983040, 69905, 139810, 279620] 7 := vtr 0x1c63c92c34cc1043073c140a30538828248b (M' :=4095) (T' :=2774) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u146
lemma u173 : V 975086 680012 [15, 3840, 61440, 983040, 69905, 139810, 279620] 7 := vtr 0x1c63c90c34cc1c434704144a34538838248b (M' :=4095) (T' :=2774) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u146
lemma u174 : V 49344 32832 [15, 3840, 61440, 4369, 8738, 17476] 3 := vtr 0x1c21813c4383 (M' :=15) (T' :=9) (A' :=[12, 5]) (by decide +kernel) u116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u175 : V 511 388 [7, 448, 73, 146] 4 := prove_submatASV (Q:=388) (M:=511) (A:=[7, 448, 73, 146]) (K:=4) (target:=388) (ngoal:=123) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u176 : V 3003 2568 [15, 3840, 61440, 4369, 8738, 17476] 4 := vtr 0x1c60c32c91042c71c5248 (M' :=511) (T' :=388) (A' :=[7, 448, 73, 146]) (by decide +kernel) u175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u177 : V 65535 48716 [15, 3840, 61440, 4369, 8738, 17476] 8 := prove_submatASV (Q:=48716) (M:=65535) (A:=[15, 3840, 61440, 4369, 8738, 17476]) (K:=8) (target:=48716) (ngoal:=16819) (m60:=9223372036854775807) (guard:=2080) (binit:=2276) (lanes:=[(49344, 4), (3003, 5)]) (by decide +kernel) (bc u174 (bc u176 ball_nil)) (by decide +kernel)
lemma u178 : V 987135 724556 [15, 3840, 61440, 983040, 69905, 139810, 279620] 8 := vtr 0x4d040d44e48f (M' :=65535) (T' :=48716) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u177
lemma u179 : V 48059 14856 [15, 3840, 61440, 983040, 69905, 139810, 279620] 7 := vtr 0x1c63cc0c93c330b0080c200434a007341 (M' :=4095) (T' :=1797) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u180 : V 1048575 753228 [15, 3840, 61440, 983040, 69905, 139810, 279620] 10 := prove_submatASV (Q:=753228) (M:=1048575) (A:=[15, 3840, 61440, 983040, 69905, 139810, 279620]) (K:=10) (target:=753228) (ngoal:=295347) (m60:=79228162514264337593543950335) (guard:=8521760) (binit:=9050274) (lanes:=[(908752, 8), (975086, 8), (987135, 9), (48059, 8)]) (by decide +kernel) (bc u172 (bc u173 (bc u178 (bc u179 ball_nil)))) (by decide +kernel)
lemma u181 : V 2153931957654 1449557312528 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] 10 := vtr 0x9489d090498ca14945a0d0413497d134650e08238a81228758f9437cb893 (M' :=1048575) (T' :=753228) (A' :=[15, 3840, 61440, 983040, 69905, 139810, 279620]) (by decide +kernel) u180
lemma cut21 : Cut 5 21 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=2153931957654) (k:=10) (by decide +kernel) u181
lemma u182 : V 1808186475776 1241250792448 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] 7 := vtr 0x943201282a098078889c6504585 (M' :=511) (T' :=350) (A' :=[56, 448, 73, 146]) (by decide +kernel) u163
lemma cut22 : Cut 5 22 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=1808186475776) (k:=7) (by decide +kernel) u182
lemma cut23 : Cut 5 23 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=1808186475776) (k:=7) (by decide +kernel) u182
lemma u183 : V 1908052069489 1650345378865 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] 9 := vtr 0x9489049cca109c71435cb8cf9c548978d5c69c258a88e (M' :=65535) (T' :=39463) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u170
lemma cut24 : Cut 5 24 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=1908052069489) (k:=9) (by decide +kernel) u183
lemma u184 : V 2160376006428 1730877178896 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] 10 := vtr 0x9489909049cca1424598d90154985154638e08250a81228784f50358b893 (M' :=1048575) (T' :=753228) (A' :=[15, 3840, 61440, 983040, 69905, 139810, 279620]) (by decide +kernel) u180
lemma cut25 : Cut 5 25 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=2160376006428) (k:=10) (by decide +kernel) u184
lemma cut26 : Cut 5 26 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=1537598391808) (k:=7) (by decide +kernel) u164
lemma cut27 : Cut 5 27 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=1537598391808) (k:=7) (by decide +kernel) u164
lemma cut28 : Cut 5 28 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=1633161518193) (k:=9) (by decide +kernel) u171
lemma u185 : V 3003 2568 [15, 3840, 273, 546, 1092] 4 := vtr 0x1c60c32c91042c71c5248 (M' :=511) (T' :=388) (A' :=[7, 448, 73, 146]) (by decide +kernel) u175
lemma u186 : V 3549 2060 [15, 3840, 273, 546, 1092] 4 := vtr 0x1c62c30c91041011072822c8 (M' :=511) (T' :=388) (A' :=[7, 448, 73, 146]) (by decide +kernel) u175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u187 : V 511 326 [7, 448, 73, 146] 4 := prove_submatASV (Q:=326) (M:=511) (A:=[7, 448, 73, 146]) (K:=4) (target:=326) (ngoal:=185) (m60:=1048575) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u188 : V 3822 2572 [15, 3840, 273, 546, 1092] 4 := vtr 0x1c60c32c91c40412472451c2288 (M' :=511) (T' :=326) (A' :=[7, 448, 73, 146]) (by decide +kernel) u187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u189 : V 4095 2572 [15, 3840, 273, 546, 1092] 6 := prove_submatASV (Q:=2572) (M:=4095) (A:=[15, 3840, 273, 546, 1092]) (K:=6) (target:=2572) (ngoal:=1523) (m60:=4294967295) (guard:=133152) (binit:=137313) (lanes:=[(3003, 5), (3549, 5), (3822, 5)]) (by decide +kernel) (bc u185 (bc u186 (bc u188 ball_nil))) (by decide +kernel)
lemma u190 : V 4095 2572 [15, 3840, 61440, 4369, 8738, 17476] 6 := vtr 0x0 (M' :=4095) (T' :=2572) (A' :=[15, 3840, 273, 546, 1092]) (by decide +kernel) u189
lemma u191 : V 61695 36876 [15, 3840, 61440, 4369, 8738, 17476] 6 := vtr 0x1450413cc34930a38b (M' :=4095) (T' :=2572) (A' :=[15, 3840, 273, 546, 1092]) (by decide +kernel) u189
lemma u192 : V 65520 39424 [15, 3840, 61440, 4369, 8738, 17476] 6 := vtr 0x1851862c42812022433cc38930a34b (M' :=4095) (T' :=2572) (A' :=[15, 3840, 273, 546, 1092]) (by decide +kernel) u189
lemma u193 : V 511 388 [7, 448, 3584, 585, 1170] 4 := vtr 0x0 (M' :=511) (T' :=388) (A' :=[7, 448, 73, 146]) (by decide +kernel) u175
lemma u194 : V 3647 2564 [7, 448, 3584, 585, 1170] 4 := vtr 0x2c9104041287248 (M' :=511) (T' :=388) (A' :=[7, 448, 73, 146]) (by decide +kernel) u175
lemma u195 : V 4088 2944 [7, 448, 3584, 585, 1170] 4 := vtr 0x2032c91812471c2288 (M' :=511) (T' :=326) (A' :=[7, 448, 73, 146]) (by decide +kernel) u187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u196 : V 4095 2948 [7, 448, 3584, 585, 1170] 6 := prove_submatASV (Q:=2948) (M:=4095) (A:=[7, 448, 3584, 585, 1170]) (K:=6) (target:=2948) (ngoal:=1147) (m60:=34359738367) (guard:=133152) (binit:=137313) (lanes:=[(511, 5), (3647, 5), (4088, 5)]) (by decide +kernel) (bc u193 (bc u194 (bc u195 ball_nil))) (by decide +kernel)
lemma u197 : V 48059 39432 [15, 3840, 61440, 4369, 8738, 17476] 6 := vtr 0x1c60c32c93cc1043c730a1c530834b (M' :=4095) (T' :=2948) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u196
lemma u198 : V 56797 38924 [15, 3840, 61440, 4369, 8738, 17476] 6 := vtr 0x1c62c30c93cc10410110730a2823c838b (M' :=4095) (T' :=2948) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u196
lemma u199 : V 61166 35340 [15, 3840, 61440, 4369, 8738, 17476] 6 := vtr 0x1c63c30c91c43410470453823c8 (M' :=4095) (T' :=2948) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u200 : V 65535 39436 [15, 3840, 61440, 4369, 8738, 17476] 8 := prove_submatASV (Q:=39436) (M:=65535) (A:=[15, 3840, 61440, 4369, 8738, 17476]) (K:=8) (target:=39436) (ngoal:=26099) (m60:=1152921504606846975) (guard:=34905131040) (binit:=35995916385) (lanes:=[(4095, 7), (61695, 7), (65520, 7), (48059, 7), (56797, 7), (61166, 7)]) (by decide +kernel) (bc u190 (bc u191 (bc u192 (bc u197 (bc u198 (bc u199 ball_nil)))))) (by decide +kernel)
lemma u201 : V 913275 575512 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 8 := vtr 0x24810438c4d01452894cd18638a40e28728340b48f (M' :=65535) (T' :=39436) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u200
lemma u202 : V 913248 575488 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 6 := vtr 0x2482053843412822c34cc4893ca40b (M' :=4095) (T' :=2572) (A' :=[15, 3840, 273, 546, 1092]) (by decide +kernel) u189
lemma u203 : V 41130 32810 [15, 3840, 61440, 4369, 8738, 17476] 4 := vtr 0x1c43c61c23c33451c1 (M' :=63) (T' :=39) (A' :=[3, 48, 21]) (by decide +kernel) u143
lemma u204 : V 43680 35360 [15, 3840, 61440, 4369, 8738, 17476] 4 := vtr 0x1c43c62c23c3345241 (M' :=63) (T' :=39) (A' :=[3, 48, 21]) (by decide +kernel) u143
lemma u205 : V 3549 2060 [15, 3840, 61440, 4369, 8738, 17476] 4 := vtr 0x1c62c30c91041011072822c8 (M' :=511) (T' :=388) (A' :=[7, 448, 73, 146]) (by decide +kernel) u175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u206 : V 65535 39470 [15, 3840, 61440, 4369, 8738, 17476] 8 := prove_submatASV (Q:=39470) (M:=65535) (A:=[15, 3840, 61440, 4369, 8738, 17476]) (K:=8) (target:=39470) (ngoal:=26065) (m60:=18446744073709551615) (guard:=8521760) (binit:=8796387) (lanes:=[(41130, 5), (43680, 5), (3549, 5), (56797, 7)]) (by decide +kernel) (bc u203 (bc u204 (bc u205 (bc u198 ball_nil)))) (by decide +kernel)
lemma u207 : V 30439357 17846428 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 8 := vtr 0x24838c61010420734b5cf10314534950d24650a58e502 (M' :=65535) (T' :=39470) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u206
lemma u208 : V 32441310 19529884 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 8 := vtr 0x2484cc61010420748b5cf10320540954d04124644a58e402 (M' :=65535) (T' :=39470) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u206
lemma u209 : V 49164 32772 [240, 3840, 61440, 4369, 8738, 17476] 3 := vtr 0xc20813c4383 (M' :=15) (T' :=9) (A' :=[12, 5]) (by decide +kernel) u116
lemma u210 : V 3003 2464 [240, 3840, 61440, 4369, 8738, 17476] 4 := vtr 0xc61c32c90041012c7045248 (M' :=511) (T' :=326) (A' :=[7, 448, 73, 146]) (by decide +kernel) u187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u211 : V 65535 48612 [240, 3840, 61440, 4369, 8738, 17476] 8 := prove_submatASV (Q:=48612) (M:=65535) (A:=[240, 3840, 61440, 4369, 8738, 17476]) (K:=8) (target:=48612) (ngoal:=16923) (m60:=1152921504606846975) (guard:=2080) (binit:=2276) (lanes:=[(49164, 4), (3003, 5)]) (by decide +kernel) (bc u209 (bc u210 ball_nil)) (by decide +kernel)
lemma u212 : V 24895200 20633728 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 8 := vtr 0x2443884cc61014128560950d1824c640a54e38350744b58f (M' :=65535) (T' :=48612) (A' :=[240, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u211
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u213 : V 4095 3972 [7, 448, 3584, 585, 1170] 5 := prove_submatASV (Q:=3972) (M:=4095) (A:=[7, 448, 3584, 585, 1170]) (K:=5) (target:=3972) (ngoal:=123) (m60:=68719476735) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u214 : V 48059 47624 [15, 3840, 61440, 4369, 8738, 17476] 5 := vtr 0x1c60c32c93cc1043c730a1c530834b (M' :=4095) (T' :=3972) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u213
lemma u215 : V 56784 38912 [15, 3840, 61440, 4369, 8738, 17476] 4 := vtr 0x1c62c33c91842813873c2308 (M' :=511) (T' :=388) (A' :=[7, 448, 73, 146]) (by decide +kernel) u175
lemma u216 : V 57582 40972 [15, 3840, 61440, 4369, 8738, 17476] 4 := vtr 0x1c60c33c91c40413473451c2388 (M' :=511) (T' :=326) (A' :=[7, 448, 73, 146]) (by decide +kernel) u187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u217 : V 65535 47628 [15, 3840, 61440, 4369, 8738, 17476] 8 := prove_submatASV (Q:=47628) (M:=65535) (A:=[15, 3840, 61440, 4369, 8738, 17476]) (K:=8) (target:=47628) (ngoal:=17907) (m60:=9223372036854775807) (guard:=545392672) (binit:=562444514) (lanes:=[(48059, 6), (56784, 5), (57582, 5), (4095, 7), (56797, 7)]) (by decide +kernel) (bc u214 (bc u215 (bc u216 (bc u190 (bc u198 ball_nil))))) (by decide +kernel)
lemma u218 : V 28340091 19941400 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 8 := vtr 0x24838c10461014528950d28734b1435cf3465ca54e (M' :=65535) (T' :=47628) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u217
lemma u219 : V 29197179 20480024 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 8 := vtr 0x2484cc10461018540904154d40748b4035cf60a50e (M' :=65535) (T' :=47628) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u220 : V 33554431 20633756 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 11 := prove_submatASV (Q:=20633756) (M:=33554431) (A:=[31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208]) (K:=11) (target:=20633756) (ngoal:=12920675) (m60:=91343852333181432387730302044767688728495783935) (guard:=2233928386592) (binit:=2373548910882) (lanes:=[(913275, 9), (913248, 7), (30439357, 9), (32441310, 9), (24895200, 9), (28340091, 9), (29197179, 9)]) (by decide +kernel) (bc u201 (bc u202 (bc u207 (bc u208 (bc u212 (bc u218 (bc u219 ball_nil))))))) (by decide +kernel)
lemma u221 : V 2192596250298 2003607061552 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] 11 := vtr 0x94a98f9d4a199052c944e5d38d81441c644b9d07d50419479cc5518561c244884d592897903 (M' :=33554431) (T' :=20633756) (A' :=[31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208]) (by decide +kernel) u220
lemma cut29 : Cut 5 29 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=2192596250298) (k:=11) (by decide +kernel) u221
lemma u222 : V 1323923670097 1238024324113 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] 7 := vtr 0x943181282a09787888906784 (M' :=511) (T' :=350) (A' :=[56, 448, 73, 146]) (by decide +kernel) u163
lemma cut30 : Cut 5 30 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=1323923670097) (k:=7) (by decide +kernel) u222
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u223 : V 63 52 [56, 9, 18] 3 := prove_submatASV (Q:=52) (M:=63) (A:=[56, 9, 18]) (K:=3) (target:=52) (ngoal:=11) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u224 : V 187 168 [240, 3840, 273, 546, 1092] 3 := vtr 0xc31c61041c5 (M' :=63) (T' :=52) (A' :=[56, 9, 18]) (by decide +kernel) u223
lemma u225 : V 3341 2316 [240, 3840, 273, 546, 1092] 4 := vtr 0xc20040862c1203285 (M' :=63) (T' :=39) (A' :=[12, 48, 21]) (by decide +kernel) u161
lemma u226 : V 3598 2572 [240, 3840, 273, 546, 1092] 4 := vtr 0xc20862c1243285 (M' :=63) (T' :=39) (A' :=[12, 48, 21]) (by decide +kernel) u161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u227 : V 4095 3052 [240, 3840, 273, 546, 1092] 7 := prove_submatASV (Q:=3052) (M:=4095) (A:=[240, 3840, 273, 546, 1092]) (K:=7) (target:=3052) (ngoal:=1043) (m60:=4294967295) (guard:=133152) (binit:=141475) (lanes:=[(187, 4), (3341, 5), (3598, 5)]) (by decide +kernel) (bc u224 (bc u225 (bc u226 ball_nil))) (by decide +kernel)
lemma u228 : V 885627 623448 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 7 := vtr 0x1041032481451862074cc3c940a48b (M' :=4095) (T' :=3052) (A' :=[240, 3840, 273, 546, 1092]) (by decide +kernel) u227
lemma u229 : V 951229 689048 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 7 := vtr 0x1040821032481452462074cc3c944a48b (M' :=4095) (T' :=3052) (A' :=[240, 3840, 273, 546, 1092]) (by decide +kernel) u227
lemma u230 : V 1013790 747544 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 7 := vtr 0x1040811033883052c63474cc44940a48b (M' :=4095) (T' :=3052) (A' :=[240, 3840, 273, 546, 1092]) (by decide +kernel) u227
lemma u231 : V 221 200 [240, 3840, 273, 546, 1092] 3 := vtr 0xc30c21c6104185 (M' :=63) (T' :=52) (A' :=[56, 9, 18]) (by decide +kernel) u223
lemma u232 : V 3341 2312 [240, 3840, 273, 546, 1092] 3 := vtr 0xc30c10c22c6284205 (M' :=63) (T' :=52) (A' :=[56, 9, 18]) (by decide +kernel) u223
lemma u233 : V 3598 2568 [240, 3840, 273, 546, 1092] 3 := vtr 0xc30c12c6284245 (M' :=63) (T' :=52) (A' :=[56, 9, 18]) (by decide +kernel) u223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u234 : V 4095 3048 [240, 3840, 273, 546, 1092] 7 := prove_submatASV (Q:=3048) (M:=4095) (A:=[240, 3840, 273, 546, 1092]) (K:=7) (target:=3048) (ngoal:=1047) (m60:=34359738367) (guard:=8521760) (binit:=9320675) (lanes:=[(187, 4), (221, 4), (3341, 4), (3598, 4)]) (by decide +kernel) (bc u224 (bc u231 (bc u232 (bc u233 ball_nil)))) (by decide +kernel)
lemma u235 : V 24311 20176 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 7 := vtr 0x10424814524724638c28930b38a (M' :=4095) (T' :=3048) (A' :=[240, 3840, 273, 546, 1092]) (by decide +kernel) u234
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u236 : V 1048575 782296 [992, 31744, 1015808, 33825, 67650, 135300, 270600] 10 := prove_submatASV (Q:=782296) (M:=1048575) (A:=[992, 31744, 1015808, 33825, 67650, 135300, 270600]) (K:=10) (target:=782296) (ngoal:=266279) (m60:=19342813113834066795298815) (guard:=8521760) (binit:=9054370) (lanes:=[(885627, 8), (951229, 8), (1013790, 8), (24311, 8)]) (by decide +kernel) (bc u228 (bc u229 (bc u230 (bc u235 ball_nil)))) (by decide +kernel)
lemma u237 : V 2093804545920 2076622570496 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] 10 := vtr 0x9451c124320228498a3463c83874099cf4cb54d50c58ea147d0852811893 (M' :=1048575) (T' :=782296) (A' :=[992, 31744, 1015808, 33825, 67650, 135300, 270600]) (by decide +kernel) u236
lemma cut31 : Cut 5 31 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] := vcut (m:=2093804545920) (k:=10) (by decide +kernel) u237
lemma u238 : V 1632 576 [15, 240, 61440, 4369, 8738, 17476, 34952] 3 := vtr 0x284242183141 (M' :=15) (T' :=6) (A' :=[3, 12, 5]) (by decide +kernel) u58
lemma u239 : V 771 513 [15, 240, 61440, 4369, 8738, 17476, 34952] 3 := vtr 0x204242003241 (M' :=15) (T' :=6) (A' :=[3, 12, 5]) (by decide +kernel) u58
lemma u240 : V 45 12 [56, 9, 18, 36] 3 := vtr 0x4082003141 (M' :=15) (T' :=6) (A' :=[3, 12, 5]) (by decide +kernel) u58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u241 : V 63 30 [56, 9, 18, 36] 4 := prove_submatASV (Q:=30) (M:=63) (A:=[56, 9, 18, 36]) (K:=4) (target:=30) (ngoal:=33) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(45, 4)]) (by decide +kernel) (bc u240 ball_nil) (by decide +kernel)
lemma u242 : V 47872 14848 [15, 240, 61440, 4369, 8738, 17476, 34952] 4 := vtr 0x2012c32423043c6345 (M' :=63) (T' :=30) (A' :=[56, 9, 18, 36]) (by decide +kernel) u241
lemma u243 : V 3808 2752 [15, 240, 61440, 4369, 8738, 17476, 34952] 4 := vtr 0x2812432c21841c5 (M' :=63) (T' :=30) (A' :=[56, 9, 18, 36]) (by decide +kernel) u241
lemma u244 : V 60928 27136 [15, 240, 61440, 4369, 8738, 17476, 34952] 4 := vtr 0x2812c32423843c6345 (M' :=63) (T' :=30) (A' :=[56, 9, 18, 36]) (by decide +kernel) u241
lemma u245 : V 60 24 [3, 48, 21, 42] 3 := vtr 0x84082103141 (M' :=15) (T' :=6) (A' :=[3, 12, 5]) (by decide +kernel) u58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u246 : V 63 27 [3, 48, 21, 42] 4 := prove_submatASV (Q:=27) (M:=63) (A:=[3, 48, 21, 42]) (K:=4) (target:=27) (ngoal:=36) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(60, 4)]) (by decide +kernel) (bc u245 ball_nil) (by decide +kernel)
lemma u247 : V 2885 773 [7, 56, 3584, 585, 1170, 2340] 4 := vtr 0x2042c6082183245 (M' :=63) (T' :=27) (A' :=[3, 48, 21, 42]) (by decide +kernel) u246
lemma u248 : V 3504 1328 [7, 56, 3584, 585, 1170, 2340] 4 := vtr 0x2042c62c21c3285281 (M' :=63) (T' :=27) (A' :=[3, 48, 21, 42]) (by decide +kernel) u246
lemma u249 : V 365 101 [7, 448, 73, 146, 292] 4 := vtr 0x144206082203185 (M' :=63) (T' :=27) (A' :=[3, 48, 21, 42]) (by decide +kernel) u246
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u250 : V 63 26 [3, 48, 21, 42] 3 := prove_submatASV (Q:=26) (M:=63) (A:=[3, 48, 21, 42]) (K:=3) (target:=26) (ngoal:=37) (m60:=511) (guard:=32) (binit:=31) (lanes:=[(60, 4)]) (by decide +kernel) (bc u245 ball_nil) (by decide +kernel)
lemma u251 : V 438 164 [7, 448, 73, 146, 292] 3 := vtr 0x1030411c51441c2206 (M' :=63) (T' :=26) (A' :=[3, 48, 21, 42]) (by decide +kernel) u250
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u252 : V 511 229 [7, 448, 73, 146, 292] 5 := prove_submatASV (Q:=229) (M:=511) (A:=[7, 448, 73, 146, 292]) (K:=5) (target:=229) (ngoal:=282) (m60:=1048575) (guard:=2080) (binit:=2144) (lanes:=[(365, 5), (438, 4)]) (by decide +kernel) (bc u249 (bc u251 ball_nil)) (by decide +kernel)
lemma u253 : V 4039 1797 [7, 56, 3584, 585, 1170, 2340] 5 := vtr 0x1c51842062882472c9 (M' :=511) (T' :=229) (A' :=[7, 448, 73, 146, 292]) (by decide +kernel) u252
lemma u254 : V 4088 1840 [7, 56, 3584, 585, 1170, 2340] 5 := vtr 0x1851c42061c21812032482872c9 (M' :=511) (T' :=229) (A' :=[7, 448, 73, 146, 292]) (by decide +kernel) u252
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u255 : V 4095 1845 [7, 56, 3584, 585, 1170, 2340] 7 := prove_submatASV (Q:=1845) (M:=4095) (A:=[7, 56, 3584, 585, 1170, 2340]) (K:=7) (target:=1845) (ngoal:=2250) (m60:=34359738367) (guard:=8521760) (binit:=8788130) (lanes:=[(2885, 5), (3504, 5), (4039, 6), (4088, 6)]) (by decide +kernel) (bc u247 (bc u248 (bc u253 (bc u254 ball_nil)))) (by decide +kernel)
lemma u256 : V 56797 22729 [15, 240, 61440, 4369, 8738, 17476, 34952] 7 := vtr 0x20710430a28820508238b2c93862c33cc (M' :=4095) (T' :=1845) (A' :=[7, 56, 3584, 585, 1170, 2340]) (by decide +kernel) u255
def tru257:TreeB:=(.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (1632,3,[96, 1088])) (.branch 80 (.leaf (1632,3,[96, 544])) (.leaf (37008,3,[32896, 36864])))) (.branch 160 (.leaf (771,3,[3, 257])) (.branch 200 (.leaf (85,3,[17, 80])) (.leaf (85,3,[5, 68]))))) (.branch 360 (.branch 280 (.leaf (771,3,[3, 514])) (.branch 320 (.leaf (52224,3,[17408, 49152])) (.leaf (52224,3,[34816, 49152])))) (.branch 400 (.leaf (39168,3,[4352, 36864])) (.branch 440 (.leaf (1911,6,[7, 112, 273, 546])) (.leaf (1911,6,[7, 112, 546, 1092])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (2827,4,[11, 257, 514])) (.branch 560 (.leaf (39168,3,[34816, 36864])) (.leaf (3003,5,[11, 273, 546, 2232])))) (.branch 640 (.leaf (50696,5,[32776, 49152, 50184])) (.branch 680 (.leaf (47883,6,[11, 4353, 8706, 45056])) (.leaf (3822,5,[224, 546, 1092, 2190]))))) (.branch 840 (.branch 760 (.leaf (39680,5,[34816, 36864, 39168])) (.branch 800 (.leaf (41632,5,[32896, 40960, 41120])) (.leaf (43530,4,[10, 34824, 40960])))) (.branch 880 (.leaf (30583,6,[7, 112, 1365, 4369, 17476])) (.branch 920 (.leaf (1911,6,[112, 119, 273, 546])) (.leaf (56576,5,[4352, 39168, 53248])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oku257:treeOK 65535 31433 tru257=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u257 : V 65535 31433 [15, 240, 61440, 4369, 8738, 17476, 34952] 9 := prove_submatASVX (Q:=31433) (M:=65535) (A:=[15, 240, 61440, 4369, 8738, 17476, 34952]) (K:=9) (target:=31433) (ngoal:=34102) (m60:=9223372036854775807) (guard:=34905131040) (binit:=36047047013) (lanes:=[(1632, 4), (771, 4), (47872, 5), (3808, 5), (60928, 5), (56797, 8)]) (speedPick (marker5 tru257) oku257) (by decide +kernel) (bc u238 (bc u239 (bc u242 (bc u243 (bc u244 (bc u256 ball_nil)))))) (by decide +kernel)
lemma u258 : V 28998217755 11815976977 (inpA 4087) 9 := vtr 0x54b4894ca58c0c31043c730534640884f78d7ce890 (M' :=65535) (T' :=31433) (A' :=[15, 240, 61440, 4369, 8738, 17476, 34952]) (by decide +kernel) u257
lemma sol4087 : root 4087 := killP (Ms:=28998217755) (Ks:=9) (by decide +kernel) u258
lemma u259 : V 28998217755 11815976977 (inpA 4091) 9 := vtr 0x34b3093ca40c0430c21044c74855465887cf78d84e890 (M' :=65535) (T' :=31433) (A' :=[15, 240, 61440, 4369, 8738, 17476, 34952]) (by decide +kernel) u257
lemma sol4091 : root 4091 := killP (Ms:=28998217755) (Ks:=9) (by decide +kernel) u259
lemma u260 : V 26253036 1050344 [11543552, 180416, 264451, 4723232, 4333840, 8389189, 2705408, 267400] 7 := vtr 0x6063c950360c5045c150528230b (M' :=4095) (T' :=2774) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u146
lemma u261 : V 26482223 1312297 [11543552, 180416, 264451, 4723232, 4333840, 8389189, 2705408, 267400] 7 := vtr 0x60604950360c5040075c150548828230b (M' :=4095) (T' :=2774) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u146
lemma u262 : V 771 513 [15, 240, 3840, 546, 1092, 2184] 3 := vtr 0x204002243 (M' :=15) (T' :=6) (A' :=[3, 12, 5]) (by decide +kernel) u58
lemma u263 : V 85 65 [15, 240, 3840, 546, 1092, 2184] 3 := vtr 0x104002183181 (M' :=15) (T' :=6) (A' :=[3, 12, 5]) (by decide +kernel) u58
lemma u264 : V 153 129 [15, 240, 3840, 546, 1092, 2184] 3 := vtr 0x1040021c3101 (M' :=15) (T' :=6) (A' :=[3, 12, 5]) (by decide +kernel) u58
lemma u265 : V 1911 1601 [15, 240, 3840, 546, 1092, 2184] 6 := vtr 0x106003104247041245288 (M' :=511) (T' :=212) (A' :=[7, 56, 448, 73, 146]) (by decide +kernel) u62
lemma u266 : V 3549 1217 [15, 240, 3840, 546, 1092, 2184] 6 := vtr 0x2061090032c41c72c12852c2 (M' :=511) (T' :=212) (A' :=[7, 56, 448, 73, 146]) (by decide +kernel) u62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u267 : V 4095 1729 [15, 240, 3840, 546, 1092, 2184] 8 := prove_submatASV (Q:=1729) (M:=4095) (A:=[15, 240, 3840, 546, 1092, 2184]) (K:=8) (target:=1729) (ngoal:=2366) (m60:=34359738367) (guard:=545392672) (binit:=562448676) (lanes:=[(771, 4), (85, 4), (153, 4), (1911, 7), (3549, 7)]) (by decide +kernel) (bc u262 (bc u263 (bc u264 (bc u265 (bc u266 ball_nil))))) (by decide +kernel)
lemma u268 : V 11725123 1065281 [11543552, 180416, 264451, 4723232, 4333840, 8389189, 2705408, 267400] 8 := vtr 0x5013425445c33c544638834934a50b (M' :=4095) (T' :=1729) (A' :=[15, 240, 3840, 546, 1092, 2184]) (by decide +kernel) u267
lemma u269 : V 30471 9729 [15, 3840, 61440, 983040, 139810, 279620, 559240] 6 := vtr 0x306003384287345248 (M' :=511) (T' :=212) (A' :=[7, 56, 448, 73, 146]) (by decide +kernel) u62
lemma u270 : V 723899 199305 [15, 3840, 61440, 983040, 139810, 279620, 559240] 7 := vtr 0x10600340c10424704144a1c54084024cb (M' :=4095) (T' :=2774) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u146
lemma u271 : V 766139 237705 [15, 3840, 61440, 983040, 139810, 279620, 559240] 7 := vtr 0x10630900340c10434704144a1c53c83c24cb (M' :=4095) (T' :=2774) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u146
lemma u272 : V 855517 330889 [15, 3840, 61440, 983040, 139810, 279620, 559240] 7 := vtr 0x10600340c18428748a1c54082824cb (M' :=4095) (T' :=2774) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u146
lemma u273 : V 1048560 503424 [15, 3840, 61440, 983040, 139810, 279620, 559240] 8 := vtr 0x1041821411c330c38a3493cb41048e44d4cf4884064c5447 (M' :=65535) (T' :=46452) (A' :=[240, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u135
def tru274:TreeB:=(.branch 280 (.branch 120 (.branch 40 (.leaf (592128,3,[526336, 589824])) (.branch 80 (.leaf (626688,3,[557056, 589824])) (.leaf (786624,3,[524416, 786432])))) (.branch 200 (.branch 160 (.leaf (655520,3,[524416, 655360])) (.leaf (771,3,[3, 514]))) (.branch 240 (.leaf (30583,6,[7, 1792, 8738, 29764])) (.leaf (12291,3,[3, 8194]))))) (.branch 440 (.branch 360 (.branch 320 (.leaf (1911,5,[7, 1092, 1365, 1792])) (.leaf (30583,6,[1792, 8738, 17476, 28672, 30576]))) (.branch 400 (.leaf (1285,3,[1028, 1280])) (.leaf (1911,5,[7, 546, 819, 1792])))) (.branch 520 (.branch 480 (.leaf (12291,3,[8194, 12288])) (.leaf (655537,5,[524416, 655360, 655392, 655393]))) (.branch 560 (.leaf (855504,5,[263232, 327760, 526464, 851968])) (.leaf (786641,5,[524416, 786432, 786496, 786497]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oku274:treeOK 1048575 503433 tru274=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u274 : V 1048575 503433 [15, 3840, 61440, 983040, 139810, 279620, 559240] 10 := prove_submatASVX (Q:=503433) (M:=1048575) (A:=[15, 3840, 61440, 983040, 139810, 279620, 559240]) (K:=10) (target:=503433) (ngoal:=545142) (m60:=633825300114114700748351602687) (guard:=545392672) (binit:=562702499) (lanes:=[(30471, 7), (723899, 8), (766139, 8), (855517, 8), (1048560, 9)]) (speedPick (marker5 tru274) oku274) (by decide +kernel) (bc u269 (bc u270 (bc u271 (bc u272 (bc u273 ball_nil))))) (by decide +kernel)
lemma u275 : V 29220591 1853161 [11543552, 180416, 264451, 4723232, 4333840, 8389189, 2705408, 267400] 10 := vtr 0x60504d3c95011511472cf2cb5434d354650e54a5c25520c84d00cc5d4 (M' :=1048575) (T' :=503433) (A' :=[15, 3840, 61440, 983040, 139810, 279620, 559240]) (by decide +kernel) u274
lemma u276 : V 30849023 5507049 [11543552, 180416, 264451, 4723232, 4333840, 8389189, 2705408, 267400] 10 := vtr 0x6053cd04950115160744f04b34359334660e50a5c25120c80d058c5c45d4 (M' :=1048575) (T' :=503433) (A' :=[15, 3840, 61440, 983040, 139810, 279620, 559240]) (by decide +kernel) u274
lemma u277 : V 589968 65664 [15, 3840, 61440, 983040, 139810, 279620, 559240] 3 := vtr 0x1021c14044c3 (M' :=15) (T' :=9) (A' :=[12, 5]) (by decide +kernel) u116
lemma u278 : V 30583 9217 [15, 3840, 61440, 983040, 139810, 279620, 559240] 6 := vtr 0x10630c00310424734a04134528838b (M' :=4095) (T' :=644) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u68
def tru279:TreeB:=(.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (592128,3,[526336, 589824])) (.branch 80 (.leaf (626688,3,[557056, 589824])) (.leaf (655520,3,[524416, 655360])))) (.branch 160 (.leaf (786624,3,[524416, 786432])) (.branch 200 (.leaf (1285,3,[5, 1028])) (.leaf (12291,3,[3, 8194]))))) (.branch 360 (.branch 280 (.leaf (1285,3,[1028, 1280])) (.branch 320 (.leaf (12291,3,[8194, 12288])) (.leaf (721083,6,[11, 524424, 655530, 720896])))) (.branch 400 (.leaf (589968,3,[144, 524416])) (.branch 440 (.leaf (1367,5,[2, 7, 275, 1280])) (.leaf (30583,6,[1792, 8738, 17476, 28672, 30576])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (983295,6,[15, 524424, 983074, 983108])) (.branch 560 (.leaf (12343,5,[4, 7, 4117, 12288])) (.leaf (655537,5,[524416, 655360, 655392, 655393])))) (.branch 640 (.leaf (852189,6,[13, 524424, 786636, 851968])) (.branch 680 (.leaf (589968,3,[65552, 589824])) (.leaf (766128,5,[139296, 196656, 557184, 720896]))))) (.branch 840 (.branch 760 (.leaf (721083,6,[131106, 524424, 720896, 720907])) (.branch 800 (.leaf (855504,5,[263232, 327760, 526464, 851968])) (.leaf (723899,6,[11, 526472, 720896, 723746])))) (.branch 880 (.leaf (667808,5,[12288, 524416, 655360, 663584])) (.branch 920 (.leaf (852189,6,[13, 262212, 524424, 851981])) (.leaf (3662,5,[14, 1092, 2062, 3586])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oku279:treeOK 1048575 502921 tru279=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u279 : V 1048575 502921 [15, 3840, 61440, 983040, 139810, 279620, 559240] 10 := prove_submatASVX (Q:=502921) (M:=1048575) (A:=[15, 3840, 61440, 983040, 139810, 279620, 559240]) (K:=10) (target:=502921) (ngoal:=545654) (m60:=1267650600228229401496703205375) (guard:=8521760) (binit:=9054438) (lanes:=[(589968, 4), (30583, 7), (766139, 8), (855517, 8)]) (speedPick (marker5 tru279) oku279) (by decide +kernel) (bc u277 (bc u278 (bc u271 (bc u272 ball_nil)))) (by decide +kernel)
lemma u280 : V 25165242 6047144 [11543552, 180416, 264451, 4723232, 4333840, 8389189, 2705408, 267400] 10 := vtr 0x6053c904d50115160644a3ce3c259260738b2cf5434d30c80cc4d0 (M' :=1048575) (T' :=502921) (A' :=[15, 3840, 61440, 983040, 139810, 279620, 559240]) (by decide +kernel) u279
def treeD4013:TreeB:=(.branch 2480 (.branch 1240 (.branch 600 (.branch 280 (.branch 120 (.branch 40 (.leaf (9437187,3,[3, 8388609])) (.branch 80 (.leaf (593928,3,[4104, 528384])) (.leaf (37024,3,[4128, 4224])))) (.branch 200 (.branch 160 (.leaf (4620,3,[4104, 4608])) (.leaf (266274,3,[4128, 266240]))) (.branch 240 (.leaf (4198424,3,[4104, 4198400])) (.leaf (16781352,3,[4104, 4128]))))) (.branch 440 (.branch 360 (.branch 320 (.leaf (1057026,3,[8448, 1056768])) (.leaf (9470016,3,[32832, 8388672]))) (.branch 400 (.leaf (3194880,3,[2113536, 3145728])) (.leaf (19947520,4,[24576, 2113536, 3153920])))) (.branch 520 (.branch 480 (.leaf (26386774,6,[258, 139536, 163904, 8388676, 9445376])) (.leaf (28311553,4,[2097153, 8388609, 11534336]))) (.branch 560 (.leaf (26353991,6,[259, 139584, 8388677, 9445376, 9445635])) (.leaf (28426309,6,[49216, 2179073, 8388677, 11534336, 11583552])))))) (.branch 920 (.branch 760 (.branch 680 (.branch 640 (.leaf (266274,3,[262146, 266240])) (.leaf (20517928,6,[5128, 528416, 2692104, 3146752]))) (.branch 720 (.leaf (37024,3,[4224, 32896])) (.leaf (20179218,7,[2306, 139536, 182530, 2181120, 3153920])))) (.branch 840 (.branch 800 (.leaf (20179218,7,[139536, 180224, 182530, 2181120, 3153920])) (.leaf (28428295,6,[2051, 49152, 2181120, 8388613, 11534336]))) (.branch 880 (.leaf (16781352,3,[4128, 16777248])) (.leaf (16814248,5,[4232, 32896, 37024]))))) (.branch 1080 (.branch 1000 (.branch 960 (.leaf (28428359,7,[49216, 2181120, 8388677, 11534336, 11536387])) (.leaf (26386775,7,[259, 139536, 8388677, 9445376, 9609280]))) (.branch 1040 (.leaf (24720440,6,[5128, 3154944, 4730928, 6885408])) (.leaf (17043498,5,[262146, 266248, 266274])))) (.branch 1160 (.branch 1120 (.leaf (22033464,6,[5128, 1057792, 4198432, 4207640])) (.leaf (26386775,6,[259, 139536, 163904, 8388677, 16941399]))) (.branch 1200 (.leaf (26219016,5,[4104, 4608, 8393216, 9441792])) (.leaf (26220072,6,[4640, 5128, 8389120, 9442848]))))))) (.branch 1840 (.branch 1520 (.branch 1360 (.branch 1280 (.leaf (17829928,5,[4104, 4128, 16781352])) (.branch 1320 (.leaf (26220072,6,[5128, 8389120, 9438208, 9442848])) (.leaf (26220076,6,[4640, 5128, 8394252, 9438208])))) (.branch 1440 (.branch 1400 (.leaf (28532805,7,[155712, 2179073, 8388677, 11542528])) (.leaf (17421036,6,[4232, 49344, 528996, 610848]))) (.branch 1480 (.leaf (21238591,6,[262403, 266248, 4198949, 4199216])) (.leaf (9442816,5,[4608, 5120, 8394240]))))) (.branch 1680 (.branch 1600 (.branch 1560 (.leaf (20048146,6,[2306, 8464, 49152, 2181120, 3153920])) (.leaf (28379143,5,[2051, 2164736, 10553349, 11534336]))) (.branch 1640 (.leaf (26386759,7,[259, 139520, 163904, 8388677, 9445635])) (.leaf (26386516,5,[139280, 163904, 8527956, 9445376])))) (.branch 1760 (.branch 1720 (.leaf (28362823,7,[2051, 49216, 2115584, 8388677, 11583552])) (.leaf (26386775,6,[259, 164163, 172368, 8388677, 9445376]))) (.branch 1800 (.leaf (19998994,4,[8464, 2164994, 3153920])) (.leaf (2692104,5,[5128, 2098176, 2626560])))))) (.branch 2160 (.branch 2000 (.branch 1920 (.branch 1880 (.leaf (16781352,3,[4104, 16777224])) (.leaf (26386775,6,[259, 163904, 172368, 8388677, 16941399]))) (.branch 1960 (.leaf (26386775,6,[259, 8388677, 9445376, 26214407])) (.leaf (28428359,6,[49216, 8388677, 11534336, 26247236])))) (.branch 2080 (.branch 2040 (.leaf (28428359,6,[49216, 51267, 2181123, 8388677, 11534336])) (.leaf (11583553,5,[49216, 2113537, 8388673]))) (.branch 2120 (.leaf (28428359,6,[2051, 49216, 2181123, 8388677, 16894023])) (.leaf (12062720,5,[4096, 2625536, 8916992]))))) (.branch 2320 (.branch 2240 (.branch 2200 (.leaf (4198682,5,[258, 4104, 4198400, 4198672])) (.leaf (4207640,5,[5128, 9216, 4207616]))) (.branch 2280 (.leaf (643080,5,[4104, 49152, 528384, 610304])) (.leaf (28426308,5,[49216, 8388676, 11534336, 26247236])))) (.branch 2400 (.branch 2360 (.leaf (37452,5,[4104, 4608, 4676, 32832])) (.leaf (4623,5,[3, 4104, 4608, 4613]))) (.branch 2440 (.leaf (28428359,6,[2051, 2181120, 8388677, 11534336, 28379143])) (.leaf (9470023,5,[8388677, 9437184, 9437187, 9470016])))))))) (.branch 3720 (.branch 3080 (.branch 2760 (.branch 2600 (.branch 2520 (.leaf (28428359,6,[49216, 2181120, 8388677, 11534336, 28426308])) (.branch 2560 (.leaf (13643776,5,[4096, 4206592, 12587008])) (.leaf (17044015,6,[517, 4640, 266248, 16781868])))) (.branch 2680 (.branch 2640 (.leaf (19998994,5,[2306, 2164736, 2173200, 3153920])) (.leaf (3675136,5,[5120, 528384, 2626560]))) (.branch 2720 (.leaf (28428359,7,[2051, 49216, 2181120, 11534336, 20039682])) (.leaf (16814828,6,[580, 4232, 4640, 16781868]))))) (.branch 2920 (.branch 2840 (.branch 2800 (.leaf (28691663,7,[49344, 2443267, 8388677, 11535360, 11797640])) (.leaf (26650079,7,[172496, 262403, 8388677, 9446400, 9708680]))) (.branch 2880 (.leaf (5256192,5,[5120, 4198400, 4207616])) (.leaf (20176912,5,[139280, 180224, 2318352, 3153920])))) (.branch 3000 (.branch 2960 (.leaf (299170,5,[32896, 37024, 266368])) (.leaf (299170,5,[262146, 266274, 266368]))) (.branch 3040 (.leaf (266279,5,[5, 4128, 266240, 266243])) (.leaf (37092,5,[68, 4128, 4224, 37056])))))) (.branch 3400 (.branch 3240 (.branch 3160 (.branch 3120 (.leaf (26222871,5,[259, 8388613, 9445376, 26214407])) (.leaf (28428359,6,[2051, 49216, 2181120, 8388677, 16894023]))) (.branch 3200 (.leaf (26386775,6,[259, 172368, 172371, 8388677, 9445376])) (.leaf (8394252,5,[5128, 8389632, 8394240])))) (.branch 3320 (.branch 3280 (.leaf (22197432,6,[5256, 1057792, 4198432, 4370608])) (.leaf (28428359,6,[49216, 2181123, 11534336, 20039682]))) (.branch 3360 (.leaf (18093098,6,[4128, 262146, 267272, 1311746])) (.leaf (28567895,7,[2307, 188752, 8388677, 10569797, 11542528]))))) (.branch 3560 (.branch 3480 (.branch 3440 (.leaf (28387607,6,[2307, 2173200, 10553349, 11542528])) (.leaf (28428359,6,[49216, 2181123, 2213955, 8388677, 11534336]))) (.branch 3520 (.leaf (16814828,5,[580, 4232, 4640, 16777764])) (.leaf (17044015,5,[517, 4640, 266248, 16777764])))) (.branch 3640 (.branch 3600 (.leaf (20782122,6,[267272, 528416, 2955298, 3146752])) (.leaf (16781352,3,[16777224, 16777248]))) (.branch 3680 (.leaf (3336450,6,[139520, 180224, 2115584, 3153920])) (.leaf (3675168,4,[5120, 2621440, 3146752]))))))) (.branch 4320 (.branch 4000 (.branch 3840 (.branch 3760 (.leaf (28428359,7,[2051, 49216, 8388677, 11534336, 26247239])) (.branch 3800 (.leaf (3336450,6,[2306, 139520, 2115584, 3153920])) (.leaf (28567895,7,[180288, 2181379, 8388677, 8528213, 11542528])))) (.branch 3920 (.branch 3880 (.leaf (20179218,6,[180224, 182530, 188688, 2181120, 3153920])) (.leaf (17076975,7,[581, 37600, 266376, 266787]))) (.branch 3960 (.leaf (28565588,6,[180288, 2318352, 8527956, 11542528])) (.leaf (26251364,6,[4128, 32832, 8388676, 16810084]))))) (.branch 4160 (.branch 4080 (.branch 4040 (.leaf (26386775,7,[259, 163904, 8388677, 9445376, 26247239])) (.leaf (20442522,6,[180352, 188816, 264450, 2181120, 3417224]))) (.branch 4120 (.leaf (20179218,6,[2306, 139536, 180224, 2181120, 17025298])) (.leaf (20179218,6,[139536, 180224, 2181120, 3153920, 20176912])))) (.branch 4240 (.branch 4200 (.leaf (20179218,6,[2306, 139536, 2181120, 3153920, 19998994])) (.leaf (20442522,6,[139536, 180352, 264450, 2443522, 3417224]))) (.branch 4280 (.leaf (24720440,7,[2692104, 3154944, 4207640, 4722720])) (.leaf (28428359,6,[51267, 2181120, 8388677, 11534336, 11536387])))))) (.branch 4640 (.branch 4480 (.branch 4400 (.branch 4360 (.leaf (26386775,6,[139536, 164163, 8388677, 9445376, 9609280])) (.leaf (26386775,6,[139536, 163904, 8388677, 9445376, 26386516]))) (.branch 4440 (.leaf (9470019,5,[32832, 8388673, 9470016])) (.leaf (20442522,6,[180352, 188816, 264450, 2443522, 3417224])))) (.branch 4560 (.branch 4520 (.leaf (9470019,5,[3, 8388673, 9437187])) (.leaf (24305680,6,[180224, 2113536, 3153920, 4333584, 4374528]))) (.branch 4600 (.leaf (28428359,6,[2051, 49216, 2181123, 8388677, 11534336])) (.leaf (20523266,6,[2306, 8448, 526594, 2689024, 3153920]))))) (.branch 4800 (.branch 4720 (.branch 4680 (.leaf (7352320,5,[4096, 4206592, 6295552])) (.leaf (28428359,6,[2051, 2181123, 8388677, 11534336, 28379143]))) (.branch 4760 (.leaf (26386775,6,[163904, 172368, 8388677, 9445376, 26386516])) (.leaf (17863848,6,[4128, 5256, 32896, 1082496])))) (.branch 4880 (.branch 4840 (.leaf (20037632,4,[2179072, 16891904, 19988480])) (.leaf (26386775,6,[259, 163904, 172368, 8388677, 9445376]))) (.branch 4920 (.leaf (26220076,6,[5128, 8389124, 9438208, 16777228])) (.leaf (3336450,6,[139520, 2115584, 3153920, 3334144])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okD4013:treeOK 33554431 6047721 treeD4013=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u281 : V 33554431 6047721 [11543552, 180416, 264451, 4723232, 4333840, 8389189, 2705408, 267400] 12 := prove_submatASVX (Q:=6047721) (M:=33554431) (A:=[11543552, 180416, 264451, 4723232, 4333840, 8389189, 2705408, 267400]) (K:=12) (target:=6047721) (ngoal:=27506710) (m60:=91343852333181432387730302044767688728495783935) (guard:=34905131040) (binit:=35995924772) (lanes:=[(26253036, 8), (26482223, 8), (11725123, 9), (29220591, 11), (30849023, 11), (25165242, 11)]) (speedPick (marker5 treeD4013) okD4013) (by decide +kernel) (bc u260 (bc u261 (bc u268 (bc u275 (bc u276 (bc u280 ball_nil)))))) (by decide +kernel)
lemma u282 : V 33294251999 16112010257 (inpA 4013) 12 := vtr 0x1993104820157861c53524c948e7d725130f54c0d685484330785880a2848087d380b88d (M' :=33554431) (T' :=6047721) (A' :=[11543552, 180416, 264451, 4723232, 4333840, 8389189, 2705408, 267400]) (by decide +kernel) u281
lemma sol4013 : root 4013 := killP (Ms:=33294251999) (Ks:=12) (by decide +kernel) u282
lemma u283 : V 150182479 12653131 [83895440, 643136, 1442338, 314572805, 5285888, 50348320, 2294785, 67112974, 806092928] 8 := vtr 0x6c824418c5d01855015c958d54644240a50e40744358b44f (M' :=65535) (T' :=48716) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u177
lemma u284 : V 952674512 12591296 [83895440, 643136, 1442338, 314572805, 5285888, 50348320, 2294785, 67112974, 806092928] 7 := vtr 0x6c610c1895c37451cb4c870274434a3c7581 (M' :=4095) (T' :=1797) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u98
lemma u285 : V 953428624 12591744 [83895440, 643136, 1442338, 314572805, 5285888, 50348320, 2294785, 67112974, 806092928] 7 := vtr 0x6c610c2495c37451cb48870274434a507581 (M' :=4095) (T' :=1797) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u98
lemma u286 : V 30576 13824 [15, 3840, 61440, 4369, 17476, 34952] 4 := vtr 0x243349104341307305282388 (M' :=511) (T' :=326) (A' :=[7, 448, 73, 146]) (by decide +kernel) u187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u287 : V 4095 1668 [7, 448, 3584, 585, 2340] 6 := prove_submatASV (Q:=1668) (M:=4095) (A:=[7, 448, 3584, 585, 2340]) (K:=6) (target:=1668) (ngoal:=2427) (m60:=4294967295) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u288 : V 48059 12808 [15, 3840, 61440, 4369, 17476, 34952] 6 := vtr 0x14524834b14420730a3063032c93cc (M' :=4095) (T' :=1668) (A' :=[7, 448, 3584, 585, 2340]) (by decide +kernel) u287
lemma u289 : V 61166 9736 [15, 3840, 61440, 4369, 17476, 34952] 6 := vtr 0x14534824b1840813873463833c9 (M' :=4095) (T' :=1668) (A' :=[7, 448, 3584, 585, 2340]) (by decide +kernel) u287
lemma u290 : V 65520 13824 [15, 3840, 61440, 4369, 17476, 34952] 6 := vtr 0x1481452442c120228334c3c930a38b (M' :=4095) (T' :=2572) (A' :=[15, 3840, 273, 546, 1092]) (by decide +kernel) u189
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u291 : V 65535 13832 [15, 3840, 61440, 4369, 17476, 34952] 8 := prove_submatASV (Q:=13832) (M:=65535) (A:=[15, 3840, 61440, 4369, 17476, 34952]) (K:=8) (target:=13832) (ngoal:=51703) (m60:=36028797018963967) (guard:=8521760) (binit:=8788067) (lanes:=[(30576, 5), (48059, 7), (61166, 7), (65520, 7)]) (by decide +kernel) (bc u286 (bc u288 (bc u289 (bc u290 ball_nil)))) (by decide +kernel)
lemma u292 : V 690964464 66272 [83895440, 643136, 1442338, 314572805, 5285888, 50348320, 2294785, 67112974, 806092928] 8 := vtr 0x6c610218a18e2056013896cd54728340b44f7487444cc490 (M' :=65535) (T' :=13832) (A' :=[15, 3840, 61440, 4369, 17476, 34952]) (by decide +kernel) u291
lemma u293 : V 1019787484 79704264 [83895440, 643136, 1442338, 314572805, 5285888, 50348320, 2294785, 67112974, 806092928] 9 := vtr 0x6c810418c5d07476c34cb70f7453415c958d74668258a6ce (M' :=65535) (T' :=39463) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u170
lemma u294 : V 1020537502 79700618 [83895440, 643136, 1442338, 314572805, 5285888, 50348320, 2294785, 67112974, 806092928] 9 := vtr 0x6c810424c5d07476c348b70f24534150958d24668268a6ce (M' :=65535) (T' :=39463) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u170
lemma u295 : V 10486080 2097408 [31, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416] 3 := vtr 0x1822015445c3 (M' :=15) (T' :=9) (A' :=[12, 5]) (by decide +kernel) u116
lemma u296 : V 19943027 3147792 [31, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416] 6 := vtr 0x1852c854b14454750a50654338960c (M' :=4095) (T' :=1668) (A' :=[7, 448, 3584, 585, 2340]) (by decide +kernel) u287
lemma u297 : V 23790294 6357008 [31, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416] 6 := vtr 0x18540854b40408144758a5864434c960c (M' :=4095) (T' :=1668) (A' :=[7, 448, 3584, 585, 2340]) (by decide +kernel) u287
lemma u298 : V 27263834 2097432 [31, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416] 6 := vtr 0x1860435492452426085445415c7 (M' :=511) (T' :=267) (A' :=[7, 448, 73, 146]) (by decide +kernel) u118
lemma u299 : V 16236000 7715072 [31, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416] 8 := vtr 0x1842c840c55014128554950d40250644a58e54358748b5cf (M' :=65535) (T' :=48612) (A' :=[240, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u211
lemma u300 : V 777975 104464 [31, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416] 8 := vtr 0x1862ca40e1852893cd1c73cb44f2c82c444c4d0 (M' :=65535) (T' :=13832) (A' :=[15, 3840, 61440, 4369, 17476, 34952]) (by decide +kernel) u291
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u301 : V 33554431 7715096 [31, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416] 11 := prove_submatASV (Q:=7715096) (M:=33554431) (A:=[31, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416]) (K:=11) (target:=7715096) (ngoal:=25839335) (m60:=91343852333181432387730302044767688728495783935) (guard:=34905131040) (binit:=37087234343) (lanes:=[(10486080, 4), (19943027, 7), (23790294, 7), (27263834, 7), (16236000, 9), (777975, 9)]) (by decide +kernel) (bc u295 (bc u296 (bc u297 (bc u298 (bc u299 (bc u300 ball_nil)))))) (by decide +kernel)
lemma u302 : V 1068455935 109122283 [83895440, 643136, 1442338, 314572805, 5285888, 50348320, 2294785, 67112974, 806092928] 11 := vtr 0x6c71026cc2515d674a1c54cf49471920670148b2106555c848374d7170c968474e5d3 (M' :=33554431) (T' :=7715096) (A' :=[31, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416]) (by decide +kernel) u301
lemma u303 : V 655380 131088 [992, 31744, 1015808, 33825, 67650, 270600, 541200] 3 := vtr 0x821014444c3 (M' :=15) (T' :=9) (A' :=[12, 5]) (by decide +kernel) u116
lemma u304 : V 15855 6528 [992, 31744, 1015808, 33825, 67650, 270600, 541200] 6 := vtr 0x880050460c708404108220330c28930a34b (M' :=4095) (T' :=2572) (A' :=[15, 3840, 273, 546, 1092]) (by decide +kernel) u189
lemma u305 : V 777975 252560 [992, 31744, 1015808, 33825, 67650, 270600, 541200] 8 := vtr 0x8808430c45000514128944d04618244a40e44338b4cf (M' :=65535) (T' :=48716) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u177
lemma u306 : V 980925 447376 [992, 31744, 1015808, 33825, 67650, 270600, 541200] 8 := vtr 0x8830408c45000528114944d44634244a48e28738344b4cf (M' :=65535) (T' :=48716) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u177
lemma u307 : V 1014750 482192 [992, 31744, 1015808, 33825, 67650, 270600, 541200] 8 := vtr 0x8430c45004118530940d08240634a48e18348738b4cf (M' :=65535) (T' :=48612) (A' :=[240, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u211
def tru308:TreeB:=(.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (14784,4,[2112, 8448, 14336])) (.branch 80 (.leaf (14784,4,[448, 2112, 8448])) (.leaf (589842,3,[524304, 589824])))) (.branch 160 (.leaf (786456,3,[524304, 786432])) (.branch 200 (.leaf (655380,3,[131076, 655360])) (.leaf (655380,3,[20, 524304]))))) (.branch 360 (.branch 280 (.leaf (557073,3,[524304, 557056])) (.branch 320 (.leaf (786696,3,[524544, 786432])) (.leaf (657410,3,[526336, 655360])))) (.branch 400 (.leaf (946176,4,[270336, 540672, 917504])) (.branch 440 (.leaf (721600,4,[65600, 524800, 720896])) (.leaf (655540,5,[524304, 655360, 655392, 655520])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (659476,5,[524304, 655360, 655380])) (.branch 560 (.leaf (19652,4,[192, 1024, 2112, 19456])) (.leaf (655508,5,[524304, 655360, 655380])))) (.branch 640 (.leaf (14269,4,[944, 1057, 8456, 13312])) (.branch 680 (.leaf (721622,6,[704, 524816, 590418, 720896])) (.leaf (812044,5,[1024, 17412, 549888, 786432]))))) (.branch 840 (.branch 760 (.leaf (946204,6,[28672, 540688, 811032, 917504])) (.branch 800 (.leaf (655974,5,[32, 548, 524896, 655360])) (.leaf (710325,6,[672, 33825, 164005, 541200, 688128])))) (.branch 880 (.leaf (710325,6,[21504, 33825, 168965, 541200, 688128])) (.branch 920 (.leaf (660500,5,[524304, 655360, 656384, 660480])) (.leaf (688820,6,[32800, 524816, 688128, 688800])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oku308:treeOK 1048575 514960 tru308=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u308 : V 1048575 514960 [992, 31744, 1015808, 33825, 67650, 270600, 541200] 10 := prove_submatASVX (Q:=514960) (M:=1048575) (A:=[992, 31744, 1015808, 33825, 67650, 270600, 541200]) (K:=10) (target:=514960) (ngoal:=533615) (m60:=633825300114114700748351602687) (guard:=545392672) (binit:=562436326) (lanes:=[(655380, 4), (15855, 7), (777975, 9), (980925, 9), (1014750, 9)]) (speedPick (marker5 tru308) oku308) (by decide +kernel) (bc u303 (bc u304 (bc u305 (bc u306 (bc u307 ball_nil))))) (by decide +kernel)
lemma u309 : V 183753583 46207595 [83895440, 643136, 1442338, 314572805, 5285888, 50348320, 2294785, 67112974, 806092928] 10 := vtr 0x6c32c12025445451883c638740930a50b3cc44e40f5d25906515936d4 (M' :=1048575) (T' :=514960) (A' :=[992, 31744, 1015808, 33825, 67650, 270600, 541200]) (by decide +kernel) u308
lemma u310 : V 30583 30272 [240, 3840, 61440, 4369, 8738, 34952] 5 := vtr 0x8618328938c00410128730a04528230834b (M' :=4095) (T' :=3972) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u213
lemma u311 : V 511 208 [56, 448, 3584, 585, 2340] 4 := vtr 0x461031c91040411c7045 (M' :=511) (T' :=388) (A' :=[7, 448, 73, 146]) (by decide +kernel) u175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u312 : V 4095 1744 [56, 448, 3584, 585, 2340] 5 := prove_submatASV (Q:=1744) (M:=4095) (A:=[56, 448, 3584, 585, 2340]) (K:=5) (target:=1744) (ngoal:=2351) (m60:=34359738367) (guard:=32) (binit:=32) (lanes:=[(511, 5)]) (by decide +kernel) (bc u311 ball_nil) (by decide +kernel)
lemma u313 : V 61166 26176 [240, 3840, 61440, 4369, 8738, 34952] 5 := vtr 0x8218528838b0c33862c93cc0c138424734a (M' :=4095) (T' :=1744) (A' :=[56, 448, 3584, 585, 2340]) (by decide +kernel) u312
lemma u314 : V 1911 1600 [240, 3840, 273, 546, 2184] 4 := vtr 0x86183289004101287045282248 (M' :=511) (T' :=388) (A' :=[7, 448, 73, 146]) (by decide +kernel) u175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u315 : V 4095 1600 [240, 3840, 273, 546, 2184] 5 := prove_submatASV (Q:=1600) (M:=4095) (A:=[240, 3840, 273, 546, 2184]) (K:=5) (target:=1600) (ngoal:=2495) (m60:=134217727) (guard:=32) (binit:=32) (lanes:=[(1911, 5)]) (by decide +kernel) (bc u314 ball_nil) (by decide +kernel)
lemma u316 : V 4095 1600 [240, 3840, 61440, 4369, 8738, 34952] 5 := vtr 0x0 (M' :=4095) (T' :=1600) (A' :=[240, 3840, 273, 546, 2184]) (by decide +kernel) u315
lemma u317 : V 53469 20544 [240, 3840, 61440, 4369, 8738, 34952] 4 := vtr 0x861833891c13c71c51c2308 (M' :=511) (T' :=388) (A' :=[7, 448, 73, 146]) (by decide +kernel) u175
lemma u318 : V 56589 21504 [240, 3840, 61440, 4369, 8738, 34952] 4 := vtr 0x862833892c13c72c5382308 (M' :=511) (T' :=388) (A' :=[7, 448, 73, 146]) (by decide +kernel) u175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u319 : V 65535 30272 [240, 3840, 61440, 4369, 8738, 34952] 7 := prove_submatASV (Q:=30272) (M:=65535) (A:=[240, 3840, 61440, 4369, 8738, 34952]) (K:=7) (target:=30272) (ngoal:=35263) (m60:=1152921504606846975) (guard:=545392672) (binit:=579475553) (lanes:=[(30583, 6), (61166, 6), (4095, 6), (53469, 5), (56589, 5)]) (by decide +kernel) (bc u310 (bc u313 (bc u316 (bc u317 (bc u318 ball_nil))))) (by decide +kernel)
lemma u320 : V 1048560 484352 [15, 3840, 61440, 983040, 69905, 139810, 559240] 7 := vtr 0x18328738b48f1c42c83cc4d010120530940d14224634a44e (M' :=65535) (T' :=30272) (A' :=[240, 3840, 61440, 4369, 8738, 34952]) (by decide +kernel) u319
lemma u321 : V 30583 25601 [15, 3840, 61440, 983040, 69905, 139810, 559240] 6 := vtr 0x18508228838b14408124734a34630c (M' :=4095) (T' :=1668) (A' :=[7, 448, 3584, 585, 2340]) (by decide +kernel) u287
lemma u322 : V 61166 25608 [15, 3840, 61440, 983040, 69905, 139810, 559240] 6 := vtr 0x18508228838b14408124734a3863832c93cc (M' :=4095) (T' :=1668) (A' :=[7, 448, 3584, 585, 2340]) (by decide +kernel) u287
lemma u323 : V 855517 328713 [15, 3840, 61440, 983040, 69905, 139810, 559240] 7 := vtr 0x18608c2894831c50cb4884c248400a487401 (M' :=4095) (T' :=1797) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u98
lemma u324 : V 905437 344073 [15, 3840, 61440, 983040, 69905, 139810, 559240] 7 := vtr 0x18608c3894831c50cb3c84c23c400a307401 (M' :=4095) (T' :=1797) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u98
def tru325:TreeB:=(.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (1285,3,[5, 257])) (.branch 80 (.leaf (49164,3,[12, 32776])) (.leaf (30272,4,[1536, 4096, 8704, 28672])))) (.branch 160 (.leaf (13888,4,[4096, 5632, 8704, 12288])) (.branch 200 (.leaf (61166,6,[14, 3584, 8750, 34952, 57344])) (.leaf (786444,3,[12, 524296]))))) (.branch 360 (.branch 280 (.leaf (591104,3,[65792, 524288, 589824])) (.branch 320 (.leaf (30583,6,[7, 1792, 4369, 8743, 28672])) (.leaf (921312,4,[131616, 526464, 528000, 917504])))) (.branch 400 (.leaf (853312,4,[66816, 524288, 590080, 851968])) (.branch 440 (.leaf (20485,3,[4, 5, 4097])) (.leaf (3084,3,[4, 12, 2056])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (42560,4,[1536, 32768, 40960, 41472])) (.branch 560 (.leaf (58944,4,[1536, 8704, 32768, 57344])) (.leaf (13824,3,[4096, 8704, 12288])))) (.branch 640 (.leaf (30583,6,[1792, 4369, 8738, 28672, 30576])) (.branch 680 (.leaf (921326,6,[14, 3584, 131618, 526472, 917504])) (.leaf (591104,3,[524288, 589824, 590080]))))) (.branch 840 (.branch 760 (.leaf (21845,5,[5, 4369, 20480, 20565])) (.branch 800 (.leaf (21845,5,[5, 1280, 1365, 4369])) (.leaf (901184,4,[114688, 622592, 851968])))) (.branch 880 (.leaf (50240,3,[33792, 49152])) (.branch 920 (.leaf (987135,6,[15, 65809, 526984, 528264, 983040])) (.leaf (987135,6,[15, 3840, 329045, 592281, 983040])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oku325:treeOK 1048575 484361 tru325=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u325 : V 1048575 484361 [15, 3840, 61440, 983040, 69905, 139810, 559240] 10 := prove_submatASVX (Q:=484361) (M:=1048575) (A:=[15, 3840, 61440, 983040, 69905, 139810, 559240]) (K:=10) (target:=484361) (ngoal:=564214) (m60:=79228162514264337593543950335) (guard:=545392672) (binit:=579483874) (lanes:=[(1048560, 8), (30583, 7), (61166, 7), (855517, 8), (905437, 8)]) (speedPick (marker5 tru325) oku325) (by decide +kernel) (bc u320 (bc u321 (bc u322 (bc u323 (bc u324 ball_nil))))) (by decide +kernel)
lemma u326 : V 1004334064 46146272 [83895440, 643136, 1442338, 314572805, 5285888, 50348320, 2294785, 67112974, 806092928] 10 := vtr 0x6c71036cb24f5d37487444cc5d071420660220e6527052015c950d591 (M' :=1048575) (T' :=484361) (A' :=[15, 3840, 61440, 983040, 69905, 139810, 559240]) (by decide +kernel) u325
def treeD3821:TreeB:=(.branch 1240 (.branch 600 (.branch 280 (.branch 120 (.branch 40 (.leaf (276824208,3,[268435584, 276824064])) (.branch 80 (.leaf (41040,3,[32832, 40960])) (.leaf (1057296,3,[1049088, 1056768])))) (.branch 200 (.branch 160 (.leaf (134758592,4,[16512, 524416, 540736])) (.leaf (134611584,4,[131200, 262272, 393728]))) (.branch 240 (.leaf (12619844,4,[4100, 4227072, 12582916])) (.leaf (13632006,4,[6, 5242880, 12582916]))))) (.branch 440 (.branch 360 (.branch 320 (.leaf (33554724,3,[36, 33554436])) (.leaf (10551300,3,[65540, 8388612]))) (.branch 400 (.leaf (1057296,3,[8208, 1056768])) (.leaf (41040,3,[8208, 40960])))) (.branch 520 (.branch 480 (.leaf (688669680,6,[262688, 540736, 16777360, 16793888, 537657472])) (.leaf (674170576,6,[1168, 393728, 589888, 2294784, 537657472]))) (.branch 560 (.leaf (213600,4,[16416, 131616, 196608])) (.leaf (213600,4,[16416, 81984, 196608])))))) (.branch 920 (.branch 760 (.branch 680 (.branch 640 (.leaf (277348560,5,[268959872, 276824064, 276824208])) (.leaf (135309904,5,[8208, 32832, 1091584, 134260816]))) (.branch 720 (.leaf (135309904,5,[8208, 1049088, 1091584, 135277072])) (.leaf (344195220,5,[67371012, 268697728, 276824068])))) (.branch 840 (.branch 800 (.leaf (344457364,5,[67633156, 268959872, 276824068])) (.leaf (136424528,5,[9232, 98368, 2163712, 2206720]))) (.branch 880 (.leaf (137604688,6,[98368, 1091584, 1180160, 2302992])) (.leaf (152103792,6,[49216, 1049120, 1091584, 16802096]))))) (.branch 1080 (.branch 1000 (.branch 960 (.leaf (277086864,5,[268697728, 276824064, 276824208])) (.leaf (154398576,7,[114752, 1091584, 1180192, 19080208, 19096880]))) (.branch 1040 (.leaf (152054576,5,[1049120, 16777504, 16785424, 17836320])) (.leaf (154398576,7,[114752, 1091584, 1180192, 16803120, 19096880])))) (.branch 1160 (.branch 1120 (.leaf (213024,3,[81920, 196608])) (.leaf (213024,3,[16416, 131104]))) (.branch 1200 (.leaf (41963620,5,[4132, 33570848, 41943044])) (.leaf (33570916,5,[36, 33554436, 33570852]))))))) (.branch 1840 (.branch 1520 (.branch 1360 (.branch 1280 (.leaf (674170576,6,[393728, 589888, 2819280, 537657472])) (.branch 1320 (.leaf (152103792,6,[49216, 1049120, 1091584, 17851184])) (.leaf (142606348,3,[12, 8388612])))) (.branch 1440 (.branch 1400 (.leaf (8589829,5,[69636, 196609, 8388613])) (.leaf (146837580,6,[4108, 4227072, 12582916, 12619844]))) (.branch 1480 (.leaf (953428624,7,[8336, 1311232, 281018368, 282077184, 805568640])) (.leaf (276824208,3,[144, 268435584]))))) (.branch 1680 (.branch 1600 (.branch 1560 (.leaf (952674512,7,[8336, 557120, 281018368, 281061376, 805830784])) (.leaf (343933076,5,[268435584, 276824068, 276824208]))) (.branch 1640 (.leaf (147849742,6,[14, 5242880, 12582916, 13632006, 134217736])) (.leaf (137604688,7,[9232, 98368, 1180160, 2294784, 3386368])))) (.branch 1760 (.branch 1720 (.leaf (318768256,4,[268435584, 301990912, 318767104])) (.leaf (131591,5,[5, 6, 131079]))) (.branch 1800 (.leaf (1015550100,7,[67637252, 276824068, 343933076, 805830784])) (.leaf (1015284372,7,[67371524, 276824068, 343933076, 805568640])))))) (.branch 2160 (.branch 2000 (.branch 1920 (.branch 1880 (.leaf (146839628,6,[4108, 4229120, 12582916, 134219784])) (.leaf (152103792,6,[1049120, 1091584, 16802096, 16834928]))) (.branch 1960 (.leaf (152103792,7,[49216, 1049120, 16785424, 16793888, 17885472])) (.leaf (137604688,6,[98368, 1091584, 2302992, 3352080])))) (.branch 2080 (.branch 2040 (.leaf (135406080,4,[1056768, 1180160, 135266816])) (.leaf (134275136,4,[40960, 49216, 134250560]))) (.branch 2120 (.leaf (152103792,6,[49216, 1049120, 1091584, 16785424, 17842976])) (.leaf (137604688,6,[9232, 98368, 1091584, 1180160, 2327616]))))) (.branch 2320 (.branch 2240 (.branch 2200 (.leaf (302203457,6,[196609, 268435456, 302006273, 302121473])) (.leaf (310526560,6,[33570848, 268435456, 310394944, 310509568]))) (.branch 2280 (.leaf (204717658,6,[1091584, 2294784, 68293130, 68302362, 68391498])) (.leaf (202435120,6,[16416, 1091584, 67158016, 67166224, 68207136])))) (.branch 2400 (.branch 2360 (.leaf (213024,3,[16416, 81920])) (.leaf (1015284382,6,[67371534, 276824068, 805568640, 947912704]))) (.branch 2440 (.leaf (1015550172,6,[67637324, 276824068, 805830784, 947912704])) (.leaf (10551812,5,[65540, 8388612, 10551300]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okD3821:treeOK 1073741823 113324779 treeD3821=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u327 : V 1073741823 113324779 [83895440, 643136, 1442338, 314572805, 5285888, 50348320, 2294785, 67112974, 806092928] 13 := prove_submatASVX (Q:=113324779) (M:=1073741823) (A:=[83895440, 643136, 1442338, 314572805, 5285888, 50348320, 2294785, 67112974, 806092928]) (K:=13) (target:=113324779) (ngoal:=960417044) (m60:=26959946667150639794667015087019630673637144422540572481103610249215) (guard:=9150170671482912) (binit:=9721988710029668) (lanes:=[(150182479, 9), (952674512, 8), (953428624, 8), (690964464, 9), (1019787484, 10), (1020537502, 10), (1068455935, 12), (183753583, 11), (1004334064, 11)]) (speedPick (marker5 treeD3821) okD3821) (by decide +kernel) (bc u283 (bc u284 (bc u285 (bc u292 (bc u293 (bc u294 (bc u302 (bc u309 (bc u326 ball_nil))))))))) (by decide +kernel)
lemma u328 : V 67662512127 16112010289 (inpA 3821) 13 := vtr 0x21c2de18c1c925628438745431034f31150a5d35d54465d25820855c800e59909b8188dd7977da841883 (M' :=1073741823) (T' :=113324779) (A' :=[83895440, 643136, 1442338, 314572805, 5285888, 50348320, 2294785, 67112974, 806092928]) (by decide +kernel) u327
lemma sol3821 : root 3821 := killP (Ms:=67662512127) (Ks:=13) (by decide +kernel) u328
lemma u329 : V 12583296 4194560 [31, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416] 3 := vtr 0x1c22015845c3 (M' :=15) (T' :=9) (A' :=[12, 5]) (by decide +kernel) u116
lemma u330 : V 13645229 5255433 [31, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416] 7 := vtr 0x1c608930358c1c400728150a3053425cb (M' :=4095) (T' :=2774) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u146
lemma u331 : V 30439357 5255449 [31, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416] 9 := vtr 0x8430c59024710338b60f14560950d60660234a5ce (M' :=65535) (T' :=39463) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u170
lemma u332 : V 393312 131136 [15, 3840, 61440, 983040, 69905, 279620, 559240] 3 := vtr 0x142181444483 (M' :=15) (T' :=9) (A' :=[12, 5]) (by decide +kernel) u116
lemma u333 : V 48059 4616 [15, 3840, 61440, 983040, 69905, 279620, 559240] 6 := vtr 0x4934c24310400730a0411c53cb342 (M' :=4095) (T' :=644) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u68
lemma u334 : V 917742 131148 [15, 3840, 61440, 983040, 69905, 279620, 559240] 6 := vtr 0x434491c50c24c8184181487 (M' :=511) (T' :=267) (A' :=[7, 448, 73, 146]) (by decide +kernel) u118
lemma u335 : V 489328 218688 [15, 3840, 61440, 983040, 69905, 279620, 559240] 7 := vtr 0x34924344c10430734140a30538828248b (M' :=4095) (T' :=2774) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u146
lemma u336 : V 4095 644 [7, 448, 3584, 28672, 4681, 18724] 6 := vtr 0x10604928c1c3007 (M' :=4095) (T' :=644) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u68
lemma u337 : V 29183 12420 [7, 448, 3584, 28672, 4681, 18724] 6 := vtr 0x34b30a38c (M' :=4095) (T' :=1668) (A' :=[7, 448, 3584, 585, 2340]) (by decide +kernel) u287
lemma u338 : V 3647 1552 [56, 448, 3584, 585, 2340] 4 := vtr 0x461032891040412c7045248 (M' :=511) (T' :=388) (A' :=[7, 448, 73, 146]) (by decide +kernel) u175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u339 : V 4095 1616 [56, 448, 3584, 585, 2340] 6 := prove_submatASV (Q:=1616) (M:=4095) (A:=[56, 448, 3584, 585, 2340]) (K:=6) (target:=1616) (ngoal:=2479) (m60:=4294967295) (guard:=32) (binit:=33) (lanes:=[(3647, 5)]) (by decide +kernel) (bc u338 ball_nil) (by decide +kernel)
lemma u340 : V 32760 12928 [7, 448, 3584, 28672, 4681, 18724] 6 := vtr 0x10228828534b1432c92c638c0c124724430a (M' :=4095) (T' :=1616) (A' :=[56, 448, 3584, 585, 2340]) (by decide +kernel) u339
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u341 : V 32767 12932 [7, 448, 3584, 28672, 4681, 18724] 8 := prove_submatASV (Q:=12932) (M:=32767) (A:=[7, 448, 3584, 28672, 4681, 18724]) (K:=8) (target:=12932) (ngoal:=19835) (m60:=1125899906842623) (guard:=133152) (binit:=137313) (lanes:=[(4095, 7), (29183, 7), (32760, 7)]) (by decide +kernel) (bc u336 (bc u337 (bc u340 ball_nil))) (by decide +kernel)
lemma u342 : V 768955 201224 [15, 3840, 61440, 983040, 69905, 279620, 559240] 8 := vtr 0x14534b24844e2463cc0c33c94cf24430a3c740d (M' :=32767) (T' :=12932) (A' :=[7, 448, 3584, 28672, 4681, 18724]) (by decide +kernel) u341
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u343 : V 1048575 218700 [15, 3840, 61440, 983040, 69905, 279620, 559240] 10 := prove_submatASV (Q:=218700) (M:=1048575) (A:=[15, 3840, 61440, 983040, 69905, 279620, 559240]) (K:=10) (target:=218700) (ngoal:=829875) (m60:=633825300114114700748351602687) (guard:=545392672) (binit:=562706662) (lanes:=[(393312, 4), (48059, 7), (917742, 7), (489328, 8), (768955, 9)]) (by decide +kernel) (bc u332 (bc u333 (bc u334 (bc u335 (bc u342 ball_nil))))) (by decide +kernel)
lemma u344 : V 32472030 6631704 [31, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416] 10 := vtr 0x1c644e08230a5923084d010438c61418540d08138955138748f48358b5d3 (M' :=1048575) (T' :=218700) (A' :=[15, 3840, 61440, 983040, 69905, 279620, 559240]) (by decide +kernel) u343
lemma u345 : V 16236015 7680265 [31, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416] 10 := vtr 0x1c544908d0815913ca08e28251258b58f2c355350854c0d05445d4 (M' :=1048575) (T' :=502921) (A' :=[15, 3840, 61440, 983040, 139810, 279620, 559240]) (by decide +kernel) u279
lemma u346 : V 30583 9217 [15, 3840, 61440, 983040, 69905, 139810, 559240] 6 := vtr 0x18638908c28310430700a38130534804b382 (M' :=4095) (T' :=644) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u68
lemma u347 : V 978670 402440 [15, 3840, 61440, 983040, 69905, 139810, 559240] 8 := vtr 0x18538b08238848e3863cc0c33c94cf4c448a4c148744d (M' :=32767) (T' :=12932) (A' :=[7, 448, 3584, 28672, 4681, 18724]) (by decide +kernel) u341
def tru348:TreeB:=(.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (1285,3,[5, 257])) (.branch 80 (.leaf (786444,3,[524296, 786432])) (.leaf (26112,3,[1536, 8704])))) (.branch 160 (.leaf (26112,3,[8704, 24576])) (.branch 200 (.leaf (30576,4,[1792, 8736, 28944])) (.leaf (1285,3,[257, 1280]))))) (.branch 360 (.branch 280 (.leaf (786444,3,[12, 524296])) (.branch 320 (.leaf (1857,4,[257, 513, 1792])) (.leaf (11840,4,[3584, 8704, 10240])))) (.branch 400 (.leaf (30576,4,[1632, 1792, 8736])) (.branch 440 (.leaf (30583,6,[7, 1792, 4369, 8738, 28679])) (.leaf (1911,4,[119, 273, 551])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (921326,6,[3584, 526472, 917504, 918062])) (.branch 560 (.leaf (855517,6,[13, 3328, 65809, 526472, 851968])) (.leaf (3822,4,[558, 2184, 3584])))) (.branch 640 (.leaf (1911,4,[273, 1360, 1792])) (.branch 680 (.leaf (30583,6,[7, 4369, 8738, 28672, 28791])) (.leaf (157472,5,[1792, 24832, 132864, 139808]))))) (.branch 840 (.branch 760 (.leaf (30583,6,[7, 1792, 1911, 4369, 8738])) (.branch 800 (.leaf (61166,6,[14, 3584, 8738, 34952, 57344])) (.leaf (978656,6,[2048, 3584, 139808, 583808, 917504])))) (.branch 880 (.leaf (30576,4,[8736, 28784, 28944])) (.branch 920 (.leaf (921326,6,[3584, 131630, 526472, 917504])) (.leaf (30583,6,[7, 1792, 4369, 21845, 28672])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oku348:treeOK 1048575 467977 tru348=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u348 : V 1048575 467977 [15, 3840, 61440, 983040, 69905, 139810, 559240] 10 := prove_submatASVX (Q:=467977) (M:=1048575) (A:=[15, 3840, 61440, 983040, 69905, 139810, 559240]) (K:=10) (target:=467977) (ngoal:=580598) (m60:=2475880078570760549798248447) (guard:=133152) (binit:=137379) (lanes:=[(30583, 7), (855517, 8), (978670, 9)]) (speedPick (marker5 tru348) oku348) (by decide +kernel) (bc u346 (bc u323 (bc u347 ball_nil))) (by decide +kernel)
lemma u349 : V 24895223 7409681 [31, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416] 10 := vtr 0x1c744f30b5932484d010444c61414560d60951124650e44a552 (M' :=1048575) (T' :=467977) (A' :=[15, 3840, 61440, 983040, 69905, 139810, 559240]) (by decide +kernel) u348
def treeD3565:TreeB:=(.branch 1920 (.branch 960 (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (12976128,3,[8650752, 12582912])) (.branch 80 (.leaf (20971540,3,[16777232, 20971520])) (.leaf (20500,3,[20, 16400])))) (.branch 160 (.leaf (20500,3,[16400, 20480])) (.branch 200 (.leaf (12582924,3,[12, 8388616])) (.leaf (202752,3,[6144, 67584]))))) (.branch 360 (.branch 280 (.leaf (202752,3,[67584, 196608])) (.branch 320 (.leaf (12976128,3,[393216, 8650752])) (.leaf (29361052,6,[28, 924, 8388872, 16777744, 29360128])))) (.branch 400 (.leaf (22672,4,[2064, 16400, 22528])) (.branch 440 (.leaf (203968,5,[1024, 7168, 136320, 196608])) (.leaf (13645184,6,[1049600, 8397056, 13631488, 13644800])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (21037120,3,[16842752, 20971520])) (.branch 560 (.leaf (29361052,6,[896, 8388872, 16777744, 29360128])) (.leaf (24140800,5,[16793600, 24118272, 24119296])))) (.branch 640 (.leaf (744150,6,[22, 22528, 23254, 67650, 541200])) (.branch 680 (.leaf (30409661,7,[1048609, 8388872, 16777744, 30408704, 30408733])) (.leaf (744150,6,[22, 67650, 541200, 720896, 721622]))))) (.branch 840 (.branch 760 (.leaf (744128,4,[22528, 67648, 737792])) (.branch 800 (.leaf (29360512,5,[16777216, 20971648, 29360128])) (.leaf (30409661,7,[29, 8388872, 16777744, 30408704, 30408737])))) (.branch 880 (.leaf (12976140,5,[12, 8650760, 12582924])) (.branch 920 (.leaf (10682688,5,[196608, 8388864, 10485760, 10551360])) (.leaf (612564,6,[20, 22528, 67648, 540688, 589844]))))))) (.branch 1440 (.branch 1200 (.branch 1080 (.branch 1000 (.leaf (72832,4,[7168, 66560, 67584])) (.branch 1040 (.leaf (12582924,3,[8388616, 12582912])) (.leaf (12583308,5,[12, 8388872, 12582924])))) (.branch 1120 (.leaf (13644800,4,[1049600, 8396800, 13631488])) (.branch 1160 (.leaf (31359520,4,[8650752, 17728000, 30408704])) (.leaf (12583296,3,[384, 8388864]))))) (.branch 1320 (.branch 1240 (.leaf (24311,6,[23, 2135, 16912, 23254, 23552])) (.branch 1280 (.leaf (744128,4,[6336, 22528, 67648])) (.leaf (15744480,6,[15360, 8397056, 15729696, 15730752])))) (.branch 1360 (.leaf (20992020,5,[16793616, 20971520, 20971540])) (.branch 1400 (.leaf (32441280,6,[2162752, 8651008, 17760768, 31457280, 32440832])) (.leaf (470080,5,[11264, 67648, 273408, 459776])))))) (.branch 1680 (.branch 1560 (.branch 1480 (.leaf (744128,5,[22528, 541184, 676480, 720896])) (.branch 1520 (.leaf (23254,4,[726, 2134, 16912])) (.leaf (12988800,6,[393216, 405504, 8659200, 12582912])))) (.branch 1600 (.leaf (744150,7,[22, 22528, 67650, 541200, 720918])) (.branch 1640 (.leaf (744150,6,[22, 22528, 67650, 541200, 720896])) (.leaf (13645216,6,[416, 1049632, 8397056, 13631488]))))) (.branch 1800 (.branch 1720 (.leaf (13645216,6,[13312, 13728, 1049632, 8397056])) (.branch 1760 (.leaf (22197,5,[21, 16912, 21140, 21504])) (.leaf (7297,4,[1025, 2049, 7168])))) (.branch 1840 (.leaf (13645184,6,[13312, 1049600, 8397056, 13644800])) (.branch 1880 (.leaf (12587392,5,[8388864, 12582912, 12583296])) (.leaf (29388828,5,[28, 8417288, 16793616, 29360128])))))))) (.branch 2880 (.branch 2400 (.branch 2160 (.branch 2040 (.branch 1960 (.leaf (11369,5,[1057, 2121, 11264, 11272])) (.branch 2000 (.leaf (20992660,6,[20500, 16794128, 20971520, 20971540])) (.leaf (236549,6,[5, 7168, 33793, 67584])))) (.branch 2080 (.leaf (1014750,6,[30, 67678, 293128, 541200, 983040])) (.branch 2120 (.leaf (12588416,5,[8388864, 12582912, 12583936, 12588032])) (.leaf (29361052,6,[8388872, 16777744, 29360128, 29361024]))))) (.branch 2280 (.branch 2200 (.leaf (30409661,7,[29, 924, 8388872, 16777744, 30408704])) (.branch 2240 (.leaf (744150,7,[22528, 22550, 67650, 541200, 720896])) (.leaf (7399,5,[7, 2114, 3171, 7168])))) (.branch 2320 (.leaf (744150,7,[22, 22528, 67650, 541200, 743424])) (.branch 2360 (.leaf (21584064,6,[22528, 544896, 17383424, 20971520, 21039168])) (.leaf (20994768,7,[22528, 16794128, 20971520, 20973648])))))) (.branch 2640 (.branch 2520 (.branch 2440 (.leaf (32441280,6,[2162752, 8651008, 14680512, 31457280])) (.branch 2480 (.leaf (744150,6,[22528, 67650, 541200, 720896, 744128])) (.leaf (14071200,6,[13312, 1475616, 8659200, 13631488, 14058528])))) (.branch 2560 (.leaf (12980224,5,[8650752, 12582912, 12976128])) (.branch 2600 (.leaf (20992660,6,[20480, 21140, 16794128, 20971540])) (.leaf (22045877,7,[21, 25600, 1049633, 16793616, 22020096]))))) (.branch 2760 (.branch 2680 (.leaf (507375,7,[15, 33825, 277768, 439725, 491520])) (.branch 2720 (.leaf (30409661,6,[29, 8388872, 16777744, 30408733, 30408737])) (.leaf (29389724,7,[8397064, 16794128, 29360128, 29360156, 29388800])))) (.branch 2800 (.leaf (12976128,3,[4325376, 12582912])) (.branch 2840 (.leaf (236775,6,[7168, 7175, 33825, 67650, 229383])) (.leaf (17373184,5,[16777216, 16844800, 17367040]))))))) (.branch 3360 (.branch 3120 (.branch 3000 (.branch 2920 (.leaf (744150,6,[22528, 22550, 67650, 737808])) (.branch 2960 (.leaf (203969,6,[1025, 7168, 7361, 67649])) (.leaf (870996,6,[67648, 280576, 280596, 541200, 870400])))) (.branch 3040 (.leaf (14694848,6,[2099264, 2111552, 8397056, 14680064])) (.branch 3080 (.leaf (30409661,7,[29, 957, 8388872, 16777744, 30408737])) (.leaf (236775,6,[7168, 33825, 67655, 236544]))))) (.branch 3240 (.branch 3160 (.leaf (29361052,6,[28, 896, 8388872, 16777744, 29360128])) (.branch 3200 (.leaf (14694412,5,[14336, 2099212, 8396808, 14680064])) (.leaf (16236000,7,[15360, 1541152, 8659200, 15728640, 15796288])))) (.branch 3280 (.leaf (13645229,7,[13, 8397064, 13631488, 13632545, 13644800])) (.branch 3320 (.leaf (12594400,5,[8390656, 8399872, 12583968, 12585024])) (.leaf (32441310,7,[30, 990, 8651016, 17302032, 31522882])))))) (.branch 3600 (.branch 3480 (.branch 3400 (.leaf (236551,6,[7168, 7175, 33793, 67586])) (.branch 3440 (.leaf (31389600,7,[29696, 8659200, 17744384, 18794016, 30408704])) (.leaf (21584064,7,[22528, 17383424, 20971520, 21039168])))) (.branch 3520 (.leaf (30277660,6,[8650760, 17301520, 29360128, 30277632])) (.branch 3560 (.leaf (29360156,5,[16777232, 20971540, 29360128])) (.leaf (29361044,6,[20, 8388864, 16777744, 20972180, 29360128]))))) (.branch 3720 (.branch 3640 (.leaf (13645229,7,[13, 13741, 1049633, 8397064, 13644800])) (.branch 3680 (.leaf (20971540,3,[20, 16777232])) (.leaf (31389600,7,[29696, 1999904, 8659200, 18794016, 30408704])))) (.branch 3760 (.leaf (30307200,6,[28672, 8659200, 17711616, 29360128, 30294528])) (.branch 3800 (.leaf (2104320,3,[5120, 2098176])) (.leaf (29360156,5,[8388616, 12582924, 29360128])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okD3565:treeOK 33554431 7680281 treeD3565=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u350 : V 33554431 7680281 [31, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416] 12 := prove_submatASVX (Q:=7680281) (M:=33554431) (A:=[31, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416]) (K:=12) (target:=7680281) (ngoal:=25874150) (m60:=22835963083295358096932575511191922182123945983) (guard:=34905131040) (binit:=35995920680) (lanes:=[(12583296, 4), (13645229, 8), (30439357, 10), (32472030, 11), (16236015, 11), (24895223, 11)]) (speedPick (marker5 treeD3565) okD3565) (by decide +kernel) (bc u329 (bc u330 (bc u331 (bc u344 (bc u345 (bc u349 ball_nil)))))) (by decide +kernel)
lemma u351 : V 63366479611 11815978033 (inpA 3565) 12 := vtr 0x2485520c33cd8572ca5d414554f8d918649048b7952c75d134c7d64898533445ce898 (M' :=33554431) (T' :=7680281) (A' :=[31, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416]) (by decide +kernel) u350
lemma sol3565 : root 3565 := killP (Ms:=63366479611) (Ks:=12) (by decide +kernel) u351
lemma u352 : V 63366479611 11815978033 (inpA 3949) 12 := vtr 0x3520434cd7d72ca3541455cf8d918635048b7952c73510c254c8564893538447ce898 (M' :=33554431) (T' :=7680281) (A' :=[31, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416]) (by decide +kernel) u350
lemma sol3949 : root 3949 := killP (Ms:=63366479611) (Ks:=12) (by decide +kernel) u352
lemma u353 : V 12250030 1622048 [63, 258048, 16515072, 1056964608, 17043521, 34087042, 68174084, 136348168, 272696336] 8 := vtr 0x2c844c5d01444453494cd0412475cb54f14334654a50e502 (M' :=65535) (T' :=13832) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u71
lemma u354 : V 913275 108824 [31, 31744, 1015808, 33825, 67650, 135300, 270600] 8 := vtr 0x24838c4d01041452894cd18638a40e28740b48f403 (M' :=65535) (T' :=13900) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u355 : V 1048575 243992 [31, 31744, 1015808, 33825, 67650, 135300, 270600] 9 := prove_submatASV (Q:=243992) (M:=1048575) (A:=[31, 31744, 1015808, 33825, 67650, 135300, 270600]) (K:=9) (target:=243992) (ngoal:=804583) (m60:=633825300114114700748351602687) (guard:=32) (binit:=32) (lanes:=[(913275, 9)]) (by decide +kernel) (bc u354 ball_nil) (by decide +kernel)
lemma u356 : V 1040445374 234996784 [63, 258048, 16515072, 1056964608, 17043521, 34087042, 68174084, 136348168, 272696336] 9 := vtr 0x2ca1c62072c82892c50410820c32c444f34b44c3cd40e7546506916d2713 (M' :=1048575) (T' :=243992) (A' :=[31, 31744, 1015808, 33825, 67650, 135300, 270600]) (by decide +kernel) u355
lemma u357 : V 1056444350 240649264 [63, 258048, 16515072, 1056964608, 17043521, 34087042, 68174084, 136348168, 272696336] 9 := vtr 0x2ca2c61c72082892c50c12c45cf54b4cc50d58e7546d0651692713 (M' :=1048575) (T' :=243992) (A' :=[31, 31744, 1015808, 33825, 67650, 135300, 270600]) (by decide +kernel) u355
lemma u358 : V 1014750 209176 [31, 31744, 1015808, 33825, 67650, 135300, 270600] 8 := vtr 0x24838c4d010418538940d04124640a44e08238744b48f483 (M' :=65535) (T' :=13900) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u359 : V 1048575 241945 [31, 31744, 1015808, 33825, 67650, 135300, 270600] 9 := prove_submatASV (Q:=241945) (M:=1048575) (A:=[31, 31744, 1015808, 33825, 67650, 135300, 270600]) (K:=9) (target:=241945) (ngoal:=806630) (m60:=633825300114114700748351602687) (guard:=32) (binit:=32) (lanes:=[(1014750, 9)]) (by decide +kernel) (bc u358 ball_nil) (by decide +kernel)
lemma u360 : V 922975735 117523505 [63, 258048, 16515072, 1056964608, 17043521, 34087042, 68174084, 136348168, 272696336] 9 := vtr 0x2ca1c71c620828944f34c30b44d40e445444754651610692713 (M' :=1048575) (T' :=241945) (A' :=[31, 31744, 1015808, 33825, 67650, 135300, 270600]) (by decide +kernel) u359
lemma u361 : V 1039404925 223347761 [63, 258048, 16515072, 1056964608, 17043521, 34087042, 68174084, 136348168, 272696336] 9 := vtr 0x2ca2c72c62082895cf54c48b50d58e5450c25447546d1610692713 (M' :=1048575) (T' :=241945) (A' :=[31, 31744, 1015808, 33825, 67650, 135300, 270600]) (by decide +kernel) u359
lemma u362 : V 3549 332 [15, 3840, 273, 546, 1092] 5 := vtr 0x1c61041852c92c72882c32c2 (M' :=511) (T' :=86) (A' :=[7, 448, 73, 146]) (by decide +kernel) u54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u363 : V 4095 844 [15, 3840, 273, 546, 1092] 6 := prove_submatASV (Q:=844) (M:=4095) (A:=[15, 3840, 273, 546, 1092]) (K:=6) (target:=844) (ngoal:=3251) (m60:=34359738367) (guard:=32) (binit:=32) (lanes:=[(3549, 6)]) (by decide +kernel) (bc u362 ball_nil) (by decide +kernel)
lemma u364 : V 973082298 167773232 [63, 258048, 16515072, 1056964608, 17043521, 34087042, 68174084, 136348168, 272696336] 6 := vtr 0x2c82c52462872440412422c374c6496ca70b (M' :=4095) (T' :=844) (A' :=[15, 3840, 273, 546, 1092]) (by decide +kernel) u363
lemma u365 : V 743446 200720 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 6 := vtr 0x3864c91032c4407041305448302 (M' :=511) (T' :=212) (A' :=[7, 56, 448, 73, 146]) (by decide +kernel) u62
lemma u366 : V 31488990 6304024 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 8 := vtr 0x24838c61010418538954d04124654a58e08238758b5cf5c3 (M' :=65535) (T' :=13900) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u64
lemma u367 : V 766139 204809 [15, 3840, 61440, 983040, 69905, 139810, 279620] 6 := vtr 0x1c43c14c21c31083054063c740c34944a4cb (M' :=4095) (T' :=868) (A' :=[240, 3840, 273, 546, 1092]) (by decide +kernel) u0
lemma u368 : V 855517 328713 [15, 3840, 61440, 983040, 69905, 139810, 279620] 6 := vtr 0x1c42c14c21c31082054062c728948a (M' :=4095) (T' :=868) (A' :=[240, 3840, 273, 546, 1092]) (by decide +kernel) u0
lemma u369 : V 60942 25608 [15, 3840, 61440, 983040, 69905, 139810, 279620] 6 := vtr 0x2c63c90c3244347041285388242 (M' :=511) (T' :=212) (A' :=[7, 56, 448, 73, 146]) (by decide +kernel) u62
lemma u370 : V 921102 394248 [15, 3840, 61440, 983040, 69905, 139810, 279620] 6 := vtr 0x2c64c90c3244447041285488242 (M' :=511) (T' :=212) (A' :=[7, 56, 448, 73, 146]) (by decide +kernel) u62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u371 : V 1048575 484361 [15, 3840, 61440, 983040, 69905, 139810, 279620] 9 := prove_submatASV (Q:=484361) (M:=1048575) (A:=[15, 3840, 61440, 983040, 69905, 139810, 279620]) (K:=9) (target:=484361) (ngoal:=564214) (m60:=79228162514264337593543950335) (guard:=8521760) (binit:=9054370) (lanes:=[(766139, 7), (855517, 7), (60942, 7), (921102, 7)]) (by decide +kernel) (bc u367 (bc u368 (bc u369 (bc u370 ball_nil)))) (by decide +kernel)
lemma u372 : V 24895223 7540753 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 9 := vtr 0x24838c4d061410414528960d51118638a50e55238760b54f593 (M' :=1048575) (T' :=484361) (A' :=[15, 3840, 61440, 983040, 69905, 139810, 279620]) (by decide +kernel) u371
lemma u373 : V 48059 12809 [15, 3840, 61440, 4369, 8738, 17476] 6 := vtr 0x1c42c13c21c31082053062c730c24934a3cb (M' :=4095) (T' :=868) (A' :=[240, 3840, 273, 546, 1092]) (by decide +kernel) u0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u374 : V 65535 13901 [15, 3840, 61440, 4369, 8738, 17476] 8 := prove_submatASV (Q:=13901) (M:=65535) (A:=[15, 3840, 61440, 4369, 8738, 17476]) (K:=8) (target:=13901) (ngoal:=51634) (m60:=18446744073709551615) (guard:=133152) (binit:=137314) (lanes:=[(57582, 6), (65520, 7), (48059, 7)]) (by decide +kernel) (bc u56 (bc u57 (bc u373 ball_nil))) (by decide +kernel)
lemma u375 : V 29197179 3473689 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 8 := vtr 0x2481451862074cc3c940a48b61050d54e5cf604603 (M' :=65535) (T' :=13901) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u374
lemma u376 : V 31359933 5636377 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 8 := vtr 0x2481452462074cc3c944a48b61050d58e5cf444082443 (M' :=65535) (T' :=13901) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u374
lemma u377 : V 33554400 7811328 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 9 := vtr 0x2451411821c320438a2862c73083494cf3cb40c44d48e6145105515925d3 (M' :=1048575) (T' :=244104) (A' :=[992, 31744, 1015808, 33825, 67650, 135300, 270600]) (by decide +kernel) u42
def tru378:TreeB:=(.branch 160 (.branch 80 (.branch 40 (.leaf (18874386,3,[2097154, 18874368])) (.leaf (589842,3,[18, 65538]))) (.branch 120 (.leaf (20500,3,[20, 4100])) (.leaf (744150,6,[22, 22528, 23254, 67650, 135300])))) (.branch 240 (.branch 200 (.leaf (744150,6,[22, 67650, 135300, 720896, 721622])) (.leaf (30409661,6,[4194436, 8388893, 9437501, 30408704]))) (.branch 280 (.leaf (29361052,4,[4194436, 8388892, 29360128])) (.branch 320 (.leaf (744150,6,[22, 22528, 67650, 135300, 743424])) (.leaf (589842,3,[65538, 589824]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oku378:treeOK 33554431 7811353 tru378=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u378 : V 33554431 7811353 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 11 := prove_submatASVX (Q:=7811353) (M:=33554431) (A:=[31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208]) (K:=11) (target:=7811353) (ngoal:=25743078) (m60:=91343852333181432387730302044767688728495783935) (guard:=34905131040) (binit:=36012955812) (lanes:=[(743446, 7), (31488990, 9), (24895223, 10), (29197179, 9), (31359933, 9), (33554400, 10)]) (speedPick (marker5 tru378) oku378) (by decide +kernel) (bc u365 (bc u366 (bc u372 (bc u375 (bc u376 (bc u377 ball_nil)))))) (by decide +kernel)
lemma u379 : V 937393655 123290673 [63, 258048, 16515072, 1056964608, 17043521, 34087042, 68174084, 136348168, 272696336] 11 := vtr 0x2ca44f5d475914518630b4907551c734c5d165620844d7526977495ce693718744 (M' :=33554431) (T' :=7811353) (A' :=[31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208]) (by decide +kernel) u378
lemma u380 : V 1039654781 223462449 [63, 258048, 16515072, 1056964608, 17043521, 34087042, 68174084, 136348168, 272696336] 11 := vtr 0x2ca5cf45475914518648b3107552c754c3116d60c220874d5d269748968e7537186c4 (M' :=33554431) (T' :=7811353) (A' :=[31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208]) (by decide +kernel) u378
lemma u381 : V 325 68 [7, 56, 448, 3584, 585, 1170] 3 := vtr 0x204082183 (M' :=15) (T' :=6) (A' :=[3, 12, 5]) (by decide +kernel) u58
lemma u382 : V 2565 516 [7, 56, 448, 3584, 585, 1170] 3 := vtr 0x2c4082243 (M' :=15) (T' :=6) (A' :=[3, 12, 5]) (by decide +kernel) u58
lemma u383 : V 54 20 [7, 56, 448, 3584, 585, 1170] 3 := vtr 0x144082103101 (M' :=15) (T' :=6) (A' :=[3, 12, 5]) (by decide +kernel) u58
lemma u384 : V 3647 1556 [7, 56, 448, 3584, 585, 1170] 6 := vtr 0x2c9247288 (M' :=511) (T' :=212) (A' :=[7, 56, 448, 73, 146]) (by decide +kernel) u62
lemma u385 : V 4039 1604 [7, 56, 448, 3584, 585, 1170] 6 := vtr 0x2062c91c4287041285248 (M' :=511) (T' :=212) (A' :=[7, 56, 448, 73, 146]) (by decide +kernel) u62
def tru386:TreeB:=(.branch 400 (.branch 200 (.branch 80 (.branch 40 (.leaf (3078,3,[6, 1026])) (.leaf (325,3,[5, 65]))) (.branch 120 (.leaf (54,3,[6, 18])) (.branch 160 (.leaf (3078,3,[1026, 3072])) (.leaf (216,3,[144, 192]))))) (.branch 280 (.branch 240 (.leaf (216,3,[24, 72])) (.leaf (54,3,[6, 36]))) (.branch 320 (.leaf (325,3,[5, 260])) (.branch 360 (.leaf (3784,3,[584, 1216, 2048, 3584])) (.leaf (325,3,[65, 320])))))) (.branch 600 (.branch 480 (.branch 440 (.leaf (511,6,[7, 56, 73, 146, 457])) (.leaf (511,6,[7, 73, 146, 448]))) (.branch 520 (.leaf (3800,4,[24, 192, 584, 1168, 3584])) (.branch 560 (.leaf (54,3,[18, 48])) (.leaf (509,5,[5, 73, 144, 448]))))) (.branch 720 (.branch 640 (.leaf (510,5,[6, 56, 72, 146])) (.branch 680 (.leaf (3591,5,[7, 513, 2565, 3584])) (.leaf (3783,5,[7, 577, 1218, 1731, 3584])))) (.branch 760 (.leaf (511,6,[7, 73, 146, 455])) (.branch 800 (.leaf (3639,6,[7, 561, 1042, 3584])) (.leaf (511,6,[7, 63, 73, 146])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oku386:treeOK 4095 1620 tru386=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u386 : V 4095 1620 [7, 56, 448, 3584, 585, 1170] 8 := prove_submatASVX (Q:=1620) (M:=4095) (A:=[7, 56, 448, 3584, 585, 1170]) (K:=8) (target:=1620) (ngoal:=2475) (m60:=34359738367) (guard:=545392672) (binit:=562448676) (lanes:=[(325, 4), (2565, 4), (54, 4), (3647, 7), (4039, 7)]) (speedPick (marker5 tru386) oku386) (by decide +kernel) (bc u381 (bc u382 (bc u383 (bc u384 (bc u385 ball_nil))))) (by decide +kernel)
lemma u387 : V 32711 12932 [7, 448, 3584, 28672, 4681, 9362] 8 := vtr 0x2062c938c18424730a1c528834b (M' :=4095) (T' :=1620) (A' :=[7, 56, 448, 3584, 585, 1170]) (by decide +kernel) u386
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u388 : V 32767 12932 [7, 448, 3584, 28672, 4681, 9362] 8 := prove_submatASV (Q:=12932) (M:=32767) (A:=[7, 448, 3584, 28672, 4681, 9362]) (K:=8) (target:=12932) (ngoal:=19835) (m60:=1125899906842623) (guard:=32) (binit:=31) (lanes:=[(32711, 9)]) (by decide +kernel) (bc u387 ball_nil) (by decide +kernel)
lemma u389 : V 908765 332808 [15, 3840, 61440, 983040, 69905, 139810, 279620] 8 := vtr 0x1c62c93cc4cf0c31043c730a40d3c52884cb48e3c2 (M' :=32767) (T' :=12932) (A' :=[7, 448, 3584, 28672, 4681, 9362]) (by decide +kernel) u388
lemma u390 : V 4039 1668 [7, 448, 3584, 585, 1170] 6 := vtr 0x2062c91842471c5288 (M' :=511) (T' :=212) (A' :=[7, 56, 448, 73, 146]) (by decide +kernel) u62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u391 : V 4095 1668 [7, 448, 3584, 585, 1170] 6 := prove_submatASV (Q:=1668) (M:=4095) (A:=[7, 448, 3584, 585, 1170]) (K:=6) (target:=1668) (ngoal:=2427) (m60:=4294967295) (guard:=32) (binit:=31) (lanes:=[(4039, 7)]) (by decide +kernel) (bc u390 ball_nil) (by decide +kernel)
lemma u392 : V 723899 197128 [15, 3840, 61440, 983040, 69905, 139810, 279620] 6 := vtr 0x1c62c94cc0c31044c740a1c540844b (M' :=4095) (T' :=1668) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u391
lemma u393 : V 975086 401416 [15, 3840, 61440, 983040, 69905, 139810, 279620] 6 := vtr 0x1c63c94cc0c318438748a3811c534844b (M' :=4095) (T' :=1668) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u391
def tru394:TreeB:=(.branch 400 (.branch 200 (.branch 80 (.branch 40 (.leaf (40970,3,[8194, 40960])) (.leaf (2570,3,[514, 2560]))) (.branch 120 (.leaf (655370,3,[10, 131074])) (.branch 160 (.leaf (2570,3,[10, 514])) (.leaf (40970,3,[10, 8194]))))) (.branch 280 (.branch 240 (.leaf (723899,6,[11, 2816, 65809, 197427, 720896])) (.leaf (975086,6,[14, 57344, 278596, 417894, 917504]))) (.branch 320 (.leaf (723627,6,[11, 2560, 68097, 131618, 720896])) (.branch 360 (.leaf (975086,6,[14, 57344, 139298, 319556, 917504])) (.leaf (942314,6,[24576, 139298, 278592, 278602, 917504])))))) (.branch 600 (.branch 480 (.branch 440 (.leaf (61166,6,[14, 8738, 17476, 57344, 60928])) (.leaf (723899,6,[11, 2816, 65809, 131618, 723712]))) (.branch 520 (.leaf (975086,6,[57344, 139298, 278596, 917504, 975072])) (.branch 560 (.leaf (723899,6,[2816, 65809, 131618, 720896, 723888])) (.leaf (786444,3,[262148, 786432]))))) (.branch 720 (.branch 640 (.leaf (917742,5,[14, 131106, 655530, 917504])) (.branch 680 (.leaf (975086,6,[14, 57344, 139298, 278596, 974848])) (.leaf (975086,6,[14, 139298, 278596, 917504, 917742])))) (.branch 760 (.leaf (3003,4,[283, 819, 2816])) (.branch 800 (.leaf (8334,4,[14, 8194, 8196])) (.leaf (905437,7,[13, 53261, 69649, 278596, 851968])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oku394:treeOK 1048575 472584 tru394=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u394 : V 1048575 472584 [15, 3840, 61440, 983040, 69905, 139810, 279620] 10 := prove_submatASVX (Q:=472584) (M:=1048575) (A:=[15, 3840, 61440, 983040, 69905, 139810, 279620]) (K:=10) (target:=472584) (ngoal:=575991) (m60:=79228162514264337593543950335) (guard:=8521760) (binit:=9320545) (lanes:=[(908765, 9), (65535, 9), (723899, 7), (975086, 7)]) (speedPick (marker5 tru394) oku394) (by decide +kernel) (bc u389 (bc u139 (bc u392 (bc u393 ball_nil)))) (by decide +kernel)
lemma u395 : V 784001966 236503072 [63, 258048, 16515072, 1056964608, 17043521, 34087042, 68174084, 136348168, 272696336] 10 := vtr 0x2c844c5d075414444534974d6510412475cb54f6d314334654a50e692502 (M' :=1048575) (T' :=472584) (A' :=[15, 3840, 61440, 983040, 69905, 139810, 279620]) (by decide +kernel) u394
lemma u396 : V 61695 12388 [240, 3840, 61440, 4369, 8738, 17476] 6 := vtr 0x3cc30934a38b (M' :=4095) (T' :=868) (A' :=[240, 3840, 273, 546, 1092]) (by decide +kernel) u0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u397 : V 65535 13668 [240, 3840, 61440, 4369, 8738, 17476] 7 := prove_submatASV (Q:=13668) (M:=65535) (A:=[240, 3840, 61440, 4369, 8738, 17476]) (K:=7) (target:=13668) (ngoal:=51867) (m60:=9223372036854775807) (guard:=32) (binit:=32) (lanes:=[(61695, 7)]) (by decide +kernel) (bc u396 ball_nil) (by decide +kernel)
lemma u398 : V 1048560 218688 [15, 3840, 61440, 983040, 69905, 139810, 279620] 7 := vtr 0x1c41011421832c82052462873cc30934a38b4d040d44e48f (M' :=65535) (T' :=13668) (A' :=[240, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u397
lemma u399 : V 852189 65612 [15, 3840, 61440, 983040, 69905, 139810, 279620] 5 := vtr 0x1c61041854c9407488403402 (M' :=511) (T' :=86) (A' :=[7, 448, 73, 146]) (by decide +kernel) u54
lemma u400 : V 917742 131148 [15, 3840, 61440, 983040, 69905, 139810, 279620] 5 := vtr 0x1c61c41854c9447488483041482 (M' :=511) (T' :=86) (A' :=[7, 448, 73, 146]) (by decide +kernel) u54
lemma u401 : V 987135 198220 [15, 3840, 61440, 983040, 69905, 139810, 279620] 8 := vtr 0x4d040d44e48f (M' :=65535) (T' :=13900) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u64
lemma u402 : V 1044735 217164 [15, 3840, 61440, 983040, 69905, 139810, 279620] 8 := vtr 0x3cc4d014534944d04144a40e38b48f (M' :=65535) (T' :=13900) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u64
lemma u403 : V 768779 201224 [15, 3840, 61440, 983040, 69905, 139810, 279620] 8 := vtr 0x2c63c94cc0c33c430740a40534844b (M' :=4095) (T' :=1620) (A' :=[7, 56, 448, 3584, 585, 1170]) (by decide +kernel) u386
def tru404:TreeB:=(.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (589833,3,[65537, 589824])) (.branch 80 (.leaf (733200,3,[69648, 143360, 720896])) (.leaf (2570,3,[10, 514])))) (.branch 160 (.leaf (733200,3,[12288, 69648, 139264, 720896])) (.branch 200 (.leaf (36873,3,[9, 4097])) (.leaf (393312,3,[131104, 393216]))))) (.branch 360 (.branch 280 (.leaf (327760,3,[65552, 327680])) (.branch 320 (.leaf (655370,3,[10, 131074])) (.leaf (655370,3,[131074, 655360])))) (.branch 400 (.leaf (48059,6,[11, 2816, 4369, 8738, 45056])) (.branch 440 (.leaf (917742,5,[131106, 131118, 262212, 917504])) (.leaf (396896,5,[3584, 263232, 265280, 393216])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (651,4,[11, 513, 514])) (.branch 560 (.leaf (721696,3,[66304, 131616, 720896])) (.leaf (2570,3,[514, 2560])))) (.branch 640 (.leaf (4235,4,[11, 4097, 4098])) (.branch 680 (.leaf (381008,5,[53248, 278592, 311360, 327680])) (.leaf (917742,5,[14, 131106, 917504, 917572]))))) (.branch 840 (.branch 760 (.leaf (36873,3,[4097, 36864])) (.branch 800 (.leaf (917742,5,[14, 238, 131106, 262212])) (.leaf (48059,6,[11, 2816, 8738, 13107, 45056])))) (.branch 880 (.leaf (328960,3,[65792, 327680])) (.branch 920 (.leaf (855517,6,[13, 68881, 263236, 851968])) (.leaf (852189,5,[65553, 65565, 262212, 851968])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oku404:treeOK 1048575 218700 tru404=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u404 : V 1048575 218700 [15, 3840, 61440, 983040, 69905, 139810, 279620] 10 := prove_submatASVX (Q:=218700) (M:=1048575) (A:=[15, 3840, 61440, 983040, 69905, 139810, 279620]) (K:=10) (target:=218700) (ngoal:=829875) (m60:=633825300114114700748351602687) (guard:=34905131040) (binit:=35995928866) (lanes:=[(1048560, 8), (852189, 6), (917742, 6), (987135, 9), (1044735, 9), (768779, 9)]) (speedPick (marker5 tru404) oku404) (by decide +kernel) (bc u398 (bc u399 (bc u400 (bc u401 (bc u402 (bc u403 ball_nil)))))) (by decide +kernel)
lemma u405 : V 988524218 172590128 [63, 258048, 16515072, 1056964608, 17043521, 34087042, 68174084, 136348168, 272696336] 10 := vtr 0x2c844c5d075414444534974d6510412465ca54e6d25c228764b58f7136c3 (M' :=1048575) (T' :=218700) (A' :=[15, 3840, 61440, 983040, 69905, 139810, 279620]) (by decide +kernel) u404
lemma u406 : V 1073741760 257541120 [63, 258048, 16515072, 1056964608, 17043521, 34087042, 68174084, 136348168, 272696336] 11 := vtr 0x2d21861c92551cb1d82c331134d3c73823501c448a4cf54148e58575361764c6c8694716 (M' :=16777215) (T' :=13166802) (A' :=[102470, 25113, 7080064, 4260384, 22784, 533506, 1048769, 10518544]) (by decide +kernel) u48
def treeD2029:TreeB:=(.branch 1520 (.branch 760 (.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (603979812,3,[67108868, 603979776])) (.leaf (147492,3,[16388, 147456]))) (.branch 120 (.leaf (9437220,3,[1048580, 9437184])) (.leaf (603979812,3,[36, 67108868])))) (.branch 240 (.branch 200 (.leaf (9437220,3,[36, 1048580])) (.leaf (147492,3,[36, 16388]))) (.branch 280 (.leaf (11717420,6,[44, 180224, 1065220, 2130440, 11534336])) (.branch 320 (.leaf (620757093,5,[37, 101, 16777281, 67108868])) (.leaf (855641331,6,[33554562, 268436531, 285213811, 855638016])))))) (.branch 560 (.branch 440 (.branch 400 (.leaf (838864050,4,[33554562, 570427520, 838860800])) (.leaf (749734700,6,[44, 2860, 68157700, 136315400, 738197504]))) (.branch 480 (.leaf (872418612,5,[52, 67109124, 872415232, 872416272])) (.branch 520 (.leaf (637692326,6,[38, 2470, 33562754, 67125508, 637534208])) (.leaf (838864050,4,[33554562, 268436530, 838860800]))))) (.branch 640 (.branch 600 (.leaf (158118,4,[38, 16644, 155778])) (.leaf (11537196,4,[44, 1048836, 11534856]))) (.branch 680 (.leaf (11184810,7,[42, 532610, 2130440, 11010048, 11182080])) (.branch 720 (.leaf (11184810,7,[42, 172032, 532610, 2130440, 11182080])) (.leaf (889195893,6,[3445, 16777281, 67109124, 268436533]))))))) (.branch 1120 (.branch 920 (.branch 840 (.branch 800 (.leaf (872631604,7,[212992, 213044, 67125508, 268502032, 872415232])) (.leaf (285212737,3,[268435457, 285212672]))) (.branch 880 (.leaf (11184810,6,[42, 174762, 532610, 2130440, 11182080])) (.leaf (749734188,7,[11534336, 68157700, 136314888, 738197504, 738197548])))) (.branch 1000 (.branch 960 (.leaf (975703178,7,[2621440, 34078850, 136314888, 707266688, 973078528])) (.leaf (11717420,6,[44, 1065220, 2130440, 11537196, 11714560]))) (.branch 1040 (.leaf (889195893,7,[53, 3445, 16777281, 67109124, 268436496])) (.branch 1080 (.leaf (637692198,7,[155648, 33562626, 67125508, 637534208, 637534246])) (.leaf (11717420,6,[44, 180224, 183084, 1065220, 11567624])))))) (.branch 1320 (.branch 1200 (.branch 1160 (.leaf (872631604,6,[67125508, 268502068, 268649524, 872415232])) (.leaf (1022365440,7,[15728640, 68157696, 136315392, 272630784, 1022361600]))) (.branch 1240 (.leaf (886050100,6,[68157700, 272630836, 282068020, 872415232])) (.branch 1280 (.leaf (10119590,7,[38, 155686, 532610, 1065220, 9961472])) (.leaf (988286650,7,[15204352, 34078850, 149422600, 272630842, 973078528]))))) (.branch 1400 (.branch 1360 (.leaf (10111270,6,[38, 671746, 1065220, 9961472, 9963814])) (.leaf (9584676,5,[147456, 147492, 1064964]))) (.branch 1440 (.leaf (9584676,5,[1064964, 9437184, 9437220])) (.branch 1480 (.leaf (973319866,7,[237568, 33562754, 134251016, 704817792, 973078528])) (.leaf (886050100,7,[13631488, 13631540, 68157700, 272630800, 872415232])))))))) (.branch 2280 (.branch 1880 (.branch 1680 (.branch 1600 (.branch 1560 (.leaf (872631604,6,[3380, 67125508, 268502032, 872415284, 872628224])) (.leaf (637692326,6,[38, 158118, 33562754, 67125508, 637689856]))) (.branch 1640 (.leaf (10119590,6,[38, 155648, 158118, 680066, 1065220])) (.leaf (747637036,6,[9439488, 68157700, 143654920, 738197504, 738197548])))) (.branch 1760 (.branch 1720 (.leaf (15909644,7,[180224, 1065220, 2130440, 4194316, 15728652])) (.leaf (906194304,7,[221184, 33562752, 67125504, 268502016, 906190848]))) (.branch 1800 (.leaf (889195844,6,[67109124, 268436484, 285213764, 620759360, 889192448])) (.branch 1840 (.leaf (988286650,7,[3770, 34078850, 136315400, 272630842, 973078528])) (.leaf (939527736,6,[56, 134218248, 268436496, 939524152])))))) (.branch 2080 (.branch 1960 (.branch 1920 (.leaf (715655338,7,[11010048, 11012224, 34078850, 136314888, 704643072])) (.leaf (956305017,6,[134218248, 268436537, 671091200, 956301312]))) (.branch 2000 (.leaf (637692326,6,[38, 33710210, 67125508, 637534208, 637689986])) (.branch 2040 (.leaf (637692326,6,[33710210, 67125508, 637534208, 637534246])) (.leaf (637692326,6,[38, 33710210, 67125508, 637534208, 637689856]))))) (.branch 2160 (.branch 2120 (.leaf (906194358,7,[3510, 33562754, 67125508, 268502070, 905969664])) (.leaf (838864050,4,[3250, 33554562, 570427520]))) (.branch 2200 (.leaf (872418596,6,[67109124, 268436480, 872415232, 872418560])) (.branch 2240 (.leaf (851971250,6,[34078850, 272630834, 838860800, 838864050])) (.leaf (886050100,6,[3380, 68157700, 272630800, 872415284, 886046720]))))))) (.branch 2680 (.branch 2480 (.branch 2360 (.branch 2320 (.leaf (889343236,6,[16924672, 67125508, 268436484, 620906752, 889192448])) (.leaf (864554114,6,[25690112, 34078850, 268436482, 596117632, 855638016]))) (.branch 2400 (.leaf (604130596,6,[36, 147456, 150820, 67125508, 603980800])) (.branch 2440 (.leaf (15443002,6,[532482, 2129928, 4260922, 15270970])) (.leaf (15443002,6,[532482, 2129928, 4260922, 4432954]))))) (.branch 2560 (.branch 2520 (.leaf (11717420,6,[44, 1065220, 11534336, 11537196, 11567624])) (.leaf (749734700,6,[44, 11537196, 68157700, 136315400, 749731840]))) (.branch 2600 (.leaf (715655850,6,[42, 11010048, 34078850, 136315400, 704643072])) (.branch 2640 (.leaf (637692326,6,[38, 155648, 33562754, 67125508, 637534208])) (.leaf (973319866,7,[237568, 33792130, 134251016, 268502074, 973078528])))))) (.branch 2880 (.branch 2760 (.branch 2720 (.leaf (939757112,6,[134251016, 268502072, 939524096, 939527736])) (.leaf (988283962,6,[15204352, 34078722, 136314888, 272630842, 973078528]))) (.branch 2800 (.leaf (906191926,6,[221184, 33562626, 67125252, 268502070, 905969664])) (.branch 2840 (.leaf (988286650,7,[34078850, 136315400, 272630842, 973078528, 988282880])) (.leaf (10119462,7,[155648, 532482, 1065220, 9961472, 9961510]))))) (.branch 2960 (.branch 2920 (.leaf (749734700,6,[44, 68157700, 145752584, 738197504, 749732360])) (.leaf (10119590,7,[155648, 155686, 532610, 1065220, 9961472]))) (.branch 3000 (.leaf (973319866,7,[33562754, 134251016, 268502074, 973078528, 973316096])) (.branch 3040 (.leaf (10385895,7,[39, 421953, 946371, 1065220, 10223616])) (.leaf (11983725,7,[45, 184320, 1065220, 11800641, 11833929])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okD2029:treeOK 1073741823 257541169 treeD2029=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u407 : V 1073741823 257541169 [63, 258048, 16515072, 1056964608, 17043521, 34087042, 68174084, 136348168, 272696336] 13 := prove_submatASVX (Q:=257541169) (M:=1073741823) (A:=[63, 258048, 16515072, 1056964608, 17043521, 34087042, 68174084, 136348168, 272696336]) (K:=13) (target:=257541169) (ngoal:=816200654) (m60:=26959946667150639794667015087019630673637144422540572481103610249215) (guard:=37479099070394009632) (binit:=38668616795232811236) (lanes:=[(12250030, 9), (1040445374, 10), (1056444350, 10), (922975735, 10), (1039404925, 10), (973082298, 7), (937393655, 12), (1039654781, 12), (784001966, 11), (988524218, 11), (1073741760, 12)]) (speedPick (marker5 treeD2029) okD2029) (by decide +kernel) (bc u353 (bc u356 (bc u357 (bc u360 (bc u361 (bc u364 (bc u379 (bc u380 (bc u395 (bc u405 (bc u406 ball_nil))))))))))) (by decide +kernel)
lemma u408 : V 67662512127 16112010289 (inpA 2029) 13 := vtr 0x8de7da85c81b79989d (M' :=1073741823) (T' :=257541169) (A' :=[63, 258048, 16515072, 1056964608, 17043521, 34087042, 68174084, 136348168, 272696336]) (by decide +kernel) u407
lemma sol2029 : root 2029 := killP (Ms:=67662512127) (Ks:=13) (by decide +kernel) u408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u409 : V 511 202 [7, 56, 448, 73, 146, 292] 4 := prove_submatASV (Q:=202) (M:=511) (A:=[7, 56, 448, 73, 146, 292]) (K:=4) (target:=202) (ngoal:=309) (m60:=1048575) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u410 : V 3003 786 [15, 240, 3840, 273, 546, 1092, 2184] 4 := vtr 0xc31c61041c52c92c7248 (M' :=511) (T' :=202) (A' :=[7, 56, 448, 73, 146, 292]) (by decide +kernel) u409
lemma u411 : V 3549 340 [15, 240, 3840, 273, 546, 1092, 2184] 4 := vtr 0xc30c22c62042851c9287288 (M' :=511) (T' :=202) (A' :=[7, 56, 448, 73, 146, 292]) (by decide +kernel) u409
lemma u412 : V 3822 582 [15, 240, 3840, 273, 546, 1092, 2184] 4 := vtr 0x1c31411822c6244285249 (M' :=511) (T' :=202) (A' :=[7, 56, 448, 73, 146, 292]) (by decide +kernel) u409
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u413 : V 511 238 [7, 56, 448, 73, 146, 292] 5 := prove_submatASV (Q:=238) (M:=511) (A:=[7, 56, 448, 73, 146, 292]) (K:=5) (target:=238) (ngoal:=273) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u414 : V 1911 854 [15, 240, 3840, 273, 546, 1092, 2184] 5 := vtr 0x104145186207248289 (M' :=511) (T' :=238) (A' :=[7, 56, 448, 73, 146, 292]) (by decide +kernel) u413
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u415 : V 4095 854 [15, 240, 3840, 273, 546, 1092, 2184] 6 := prove_submatASV (Q:=854) (M:=4095) (A:=[15, 240, 3840, 273, 546, 1092, 2184]) (K:=6) (target:=854) (ngoal:=3241) (m60:=68719476735) (guard:=8521760) (binit:=8525921) (lanes:=[(3003, 5), (3549, 5), (3822, 5), (1911, 6)]) (by decide +kernel) (bc u410 (bc u411 (bc u412 (bc u414 ball_nil)))) (by decide +kernel)
lemma u416 : V 759501 99016 [16690, 173184, 530504, 328197, 131594, 272416, 69776, 49217, 525572] 6 := vtr 0x2844411c23c34c82853063cc24940a44b (M' :=4095) (T' :=854) (A' :=[15, 240, 3840, 273, 546, 1092, 2184]) (by decide +kernel) u415
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u417 : V 63 22 [3, 12, 48, 21, 42] 3 := prove_submatASV (Q:=22) (M:=63) (A:=[3, 12, 48, 21, 42]) (K:=3) (target:=22) (ngoal:=41) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u418 : V 438 148 [7, 56, 448, 73, 146, 292] 3 := vtr 0x1442060821031c51c1 (M' :=63) (T' :=22) (A' :=[3, 12, 48, 21, 42]) (by decide +kernel) u417
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u419 : V 511 212 [7, 56, 448, 73, 146, 292] 5 := prove_submatASV (Q:=212) (M:=511) (A:=[7, 56, 448, 73, 146, 292]) (K:=5) (target:=212) (ngoal:=299) (m60:=1048575) (guard:=32) (binit:=33) (lanes:=[(438, 4)]) (by decide +kernel) (bc u418 ball_nil) (by decide +kernel)
lemma u420 : V 666922 10504 [16690, 173184, 530504, 328197, 131594, 272416, 69776, 49217, 525572] 5 := vtr 0x4442863450412032824474c92c8 (M' :=511) (T' :=212) (A' :=[7, 56, 448, 73, 146, 292]) (by decide +kernel) u419
lemma u421 : V 187 56 [15, 240, 3840, 273, 546, 1092, 2184] 3 := vtr 0x40460021030051c1 (M' :=63) (T' :=22) (A' :=[3, 12, 48, 21, 42]) (by decide +kernel) u417
lemma u422 : V 2827 776 [15, 240, 3840, 273, 546, 1092, 2184] 3 := vtr 0x40460022032452c1 (M' :=63) (T' :=22) (A' :=[3, 12, 48, 21, 42]) (by decide +kernel) u417
lemma u423 : V 455 196 [7, 56, 448, 73, 146, 292] 3 := vtr 0x40460821831c5201 (M' :=63) (T' :=22) (A' :=[3, 12, 48, 21, 42]) (by decide +kernel) u417
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u424 : V 511 252 [7, 56, 448, 73, 146, 292] 4 := prove_submatASV (Q:=252) (M:=511) (A:=[7, 56, 448, 73, 146, 292]) (K:=4) (target:=252) (ngoal:=259) (m60:=262143) (guard:=32) (binit:=32) (lanes:=[(455, 4)]) (by decide +kernel) (bc u423 ball_nil) (by decide +kernel)
lemma u425 : V 1911 884 [15, 240, 3840, 273, 546, 1092, 2184] 4 := vtr 0x207104248145289286 (M' :=511) (T' :=252) (A' :=[7, 56, 448, 73, 146, 292]) (by decide +kernel) u424
lemma u426 : V 365 76 [7, 56, 448, 73, 146, 292] 3 := vtr 0x144206082203185 (M' :=63) (T' :=22) (A' :=[3, 12, 48, 21, 42]) (by decide +kernel) u417
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u427 : V 511 94 [7, 56, 448, 73, 146, 292] 5 := prove_submatASV (Q:=94) (M:=511) (A:=[7, 56, 448, 73, 146, 292]) (K:=5) (target:=94) (ngoal:=417) (m60:=1048575) (guard:=32) (binit:=33) (lanes:=[(365, 4)]) (by decide +kernel) (bc u426 ball_nil) (by decide +kernel)
lemma u428 : V 3549 348 [15, 240, 3840, 273, 546, 1092, 2184] 5 := vtr 0x2c92882c72862c52c42c32c2 (M' :=511) (T' :=94) (A' :=[7, 56, 448, 73, 146, 292]) (by decide +kernel) u427
lemma u429 : V 3822 620 [15, 240, 3840, 273, 546, 1092, 2184] 5 := vtr 0x2c9288247286245284283282281 (M' :=511) (T' :=94) (A' :=[7, 56, 448, 73, 146, 292]) (by decide +kernel) u427
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u430 : V 4095 892 [15, 240, 3840, 273, 546, 1092, 2184] 6 := prove_submatASV (Q:=892) (M:=4095) (A:=[15, 240, 3840, 273, 546, 1092, 2184]) (K:=6) (target:=892) (ngoal:=3203) (m60:=34359738367) (guard:=545392672) (binit:=545396898) (lanes:=[(187, 4), (2827, 4), (1911, 5), (3549, 6), (3822, 6)]) (by decide +kernel) (bc u421 (bc u422 (bc u425 (bc u428 (bc u429 ball_nil))))) (by decide +kernel)
lemma u431 : V 65295 14092 [15, 240, 3840, 61440, 4369, 8738, 17476, 34952] 6 := vtr 0x3cc38b30934a3c8387305346 (M' :=4095) (T' :=892) (A' :=[15, 240, 3840, 273, 546, 1092, 2184]) (by decide +kernel) u430
lemma u432 : V 3003 808 [15, 240, 3840, 273, 546, 1092, 2184] 5 := vtr 0x1041c61c51c32072c9248 (M' :=511) (T' :=212) (A' :=[7, 56, 448, 73, 146, 292]) (by decide +kernel) u419
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u433 : V 4095 1900 [15, 240, 3840, 273, 546, 1092, 2184] 6 := prove_submatASV (Q:=1900) (M:=4095) (A:=[15, 240, 3840, 273, 546, 1092, 2184]) (K:=6) (target:=1900) (ngoal:=2195) (m60:=34359738367) (guard:=32) (binit:=32) (lanes:=[(3003, 6)]) (by decide +kernel) (bc u432 ball_nil) (by decide +kernel)
lemma u434 : V 4095 1900 [15, 240, 3840, 61440, 4369, 8738, 17476, 34952] 6 := vtr 0x0 (M' :=4095) (T' :=1900) (A' :=[15, 240, 3840, 273, 546, 1092, 2184]) (by decide +kernel) u433
lemma u435 : V 56589 5388 [15, 240, 3840, 61440, 4369, 8738, 17476, 34952] 5 := vtr 0x3c93883072c62853c43c33c2 (M' :=511) (T' :=94) (A' :=[7, 56, 448, 73, 146, 292]) (by decide +kernel) u427
lemma u436 : V 60942 9740 [15, 240, 3840, 61440, 4369, 8738, 17476, 34952] 5 := vtr 0x3c93883472c6285244243242241 (M' :=511) (T' :=94) (A' :=[7, 56, 448, 73, 146, 292]) (by decide +kernel) u427
lemma u437 : V 3003 808 [15, 240, 3840, 61440, 4369, 8738, 17476, 34952] 5 := vtr 0x1041c61c51c32072c9248 (M' :=511) (T' :=212) (A' :=[7, 56, 448, 73, 146, 292]) (by decide +kernel) u419
lemma u438 : V 4039 1988 [7, 56, 448, 3584, 585, 1170, 2340] 4 := vtr 0x2472442882852c92c6 (M' :=511) (T' :=252) (A' :=[7, 56, 448, 73, 146, 292]) (by decide +kernel) u424
lemma u439 : V 3647 1588 [7, 56, 448, 3584, 585, 1170, 2340] 5 := vtr 0x90480870c62432822c1 (M' :=511) (T' :=94) (A' :=[7, 56, 448, 73, 146, 292]) (by decide +kernel) u427
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u440 : V 4095 2036 [7, 56, 448, 3584, 585, 1170, 2340] 6 := prove_submatASV (Q:=2036) (M:=4095) (A:=[7, 56, 448, 3584, 585, 1170, 2340]) (K:=6) (target:=2036) (ngoal:=2059) (m60:=4294967295) (guard:=2080) (binit:=2081) (lanes:=[(4039, 5), (3647, 6)]) (by decide +kernel) (bc u438 (bc u439 ball_nil)) (by decide +kernel)
lemma u441 : V 30583 14180 [15, 240, 3840, 61440, 4369, 8738, 17476, 34952] 6 := vtr 0x10430a20714534b30820638c349 (M' :=4095) (T' :=2036) (A' :=[7, 56, 448, 3584, 585, 1170, 2340]) (by decide +kernel) u440
lemma u442 : V 1911 868 [15, 240, 3840, 273, 546, 1092, 2184] 5 := vtr 0x9048087106084003242281 (M' :=511) (T' :=94) (A' :=[7, 56, 448, 73, 146, 292]) (by decide +kernel) u427
lemma u443 : V 3549 332 [15, 240, 3840, 273, 546, 1092, 2184] 5 := vtr 0x1c41061852c12032821c72c92c8 (M' :=511) (T' :=212) (A' :=[7, 56, 448, 73, 146, 292]) (by decide +kernel) u419
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u444 : V 4095 876 [15, 240, 3840, 273, 546, 1092, 2184] 7 := prove_submatASV (Q:=876) (M:=4095) (A:=[15, 240, 3840, 273, 546, 1092, 2184]) (K:=7) (target:=876) (ngoal:=3219) (m60:=68719476735) (guard:=8521760) (binit:=8788065) (lanes:=[(1911, 6), (3822, 6), (3003, 6), (3549, 6)]) (by decide +kernel) (bc u442 (bc u429 (bc u432 (bc u443 ball_nil)))) (by decide +kernel)
lemma u445 : V 61695 12396 [15, 240, 3840, 61440, 4369, 8738, 17476, 34952] 7 := vtr 0x3093cc34a38b (M' :=4095) (T' :=876) (A' :=[15, 240, 3840, 273, 546, 1092, 2184]) (by decide +kernel) u444
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u446 : V 65535 14188 [15, 240, 3840, 61440, 4369, 8738, 17476, 34952] 8 := prove_submatASV (Q:=14188) (M:=65535) (A:=[15, 240, 3840, 61440, 4369, 8738, 17476, 34952]) (K:=8) (target:=14188) (ngoal:=51347) (m60:=9223372036854775807) (guard:=2233928386592) (binit:=2235036215393) (lanes:=[(65295, 7), (4095, 7), (56589, 6), (60942, 6), (3003, 6), (30583, 7), (61695, 8)]) (by decide +kernel) (bc u431 (bc u434 (bc u435 (bc u436 (bc u437 (bc u441 (bc u445 ball_nil))))))) (by decide +kernel)
lemma u447 : V 978799 322376 [16690, 173184, 530504, 328197, 131594, 272416, 69776, 49217, 525572] 8 := vtr 0x2884453c734609024d00f48e2040410434824cc48b4ca (M' :=65535) (T' :=14188) (A' :=[15, 240, 3840, 61440, 4369, 8738, 17476, 34952]) (by decide +kernel) u446
lemma u448 : V 916981 387520 [16690, 173184, 530504, 328197, 131594, 272416, 69776, 49217, 525572] 8 := vtr 0x4c83052c609040d00f48e2044014032c228c4c940b48a (M' :=65535) (T' :=14188) (A' :=[15, 240, 3840, 61440, 4369, 8738, 17476, 34952]) (by decide +kernel) u446
lemma u449 : V 452391 320256 [16690, 173184, 530504, 328197, 131594, 272416, 69776, 49217, 525572] 7 := vtr 0x4452883463c704120434238324938c48a34b (M' :=4095) (T' :=876) (A' :=[15, 240, 3840, 273, 546, 1092, 2184]) (by decide +kernel) u444
lemma u450 : V 247703 115584 [16690, 173184, 530504, 328197, 131594, 272416, 69776, 49217, 525572] 7 := vtr 0x4452882863c704120444238324938c40a44b (M' :=4095) (T' :=876) (A' :=[15, 240, 3840, 273, 546, 1092, 2184]) (by decide +kernel) u444
lemma u451 : V 611167 82760 [16690, 173184, 530504, 328197, 131594, 272416, 69776, 49217, 525572] 7 := vtr 0x3054c80c630120438340938c30b (M' :=4095) (T' :=876) (A' :=[15, 240, 3840, 273, 546, 1092, 2184]) (by decide +kernel) u444
lemma u452 : V 874869 346432 [16690, 173184, 530504, 328197, 131594, 272416, 69776, 49217, 525572] 7 := vtr 0x3054c82c63012042c238340938c48a30b (M' :=4095) (T' :=876) (A' :=[15, 240, 3840, 273, 546, 1092, 2184]) (by decide +kernel) u444
lemma u453 : V 45243 12456 [15, 240, 3840, 61440, 4369, 8738, 17476, 34952] 5 := vtr 0x90480c71060443033423c1 (M' :=511) (T' :=94) (A' :=[7, 56, 448, 73, 146, 292]) (by decide +kernel) u427
lemma u454 : V 53469 20680 [15, 240, 3840, 61440, 4369, 8738, 17476, 34952] 5 := vtr 0x90880c71060c50843033823c1 (M' :=511) (T' :=94) (A' :=[7, 56, 448, 73, 146, 292]) (by decide +kernel) u427
lemma u455 : V 60942 27144 [15, 240, 3840, 61440, 4369, 8738, 17476, 34952] 5 := vtr 0x890480c72862452c43833423c1 (M' :=511) (T' :=94) (A' :=[7, 56, 448, 73, 146, 292]) (by decide +kernel) u427
lemma u456 : V 56784 22976 [15, 240, 3840, 61440, 4369, 8738, 17476, 34952] 5 := vtr 0x1011821c32042852c63073883c9 (M' :=511) (T' :=238) (A' :=[7, 56, 448, 73, 146, 292]) (by decide +kernel) u413
lemma u457 : V 48059 15272 [15, 240, 3840, 61440, 4369, 8738, 17476, 34952] 6 := vtr 0x10430a20714534b3081433063cc3c9 (M' :=4095) (T' :=2036) (A' :=[7, 56, 448, 3584, 585, 1170, 2340]) (by decide +kernel) u440
lemma u458 : V 61166 27368 [15, 240, 3840, 61440, 4369, 8738, 17476, 34952] 6 := vtr 0x8128438a38534b1483432c63cc3c9 (M' :=4095) (T' :=2036) (A' :=[7, 56, 448, 3584, 585, 1170, 2340]) (by decide +kernel) u440
def tru459:TreeB:=(.branch 400 (.branch 200 (.branch 80 (.branch 40 (.leaf (1904,4,[272, 1088, 1792])) (.leaf (1904,4,[112, 272, 1088]))) (.branch 120 (.leaf (1360,3,[80, 1088])) (.branch 160 (.leaf (1360,3,[272, 1280])) (.leaf (1360,3,[1088, 1280]))))) (.branch 280 (.branch 240 (.leaf (1360,3,[80, 272])) (.leaf (45232,4,[176, 4112, 32896]))) (.branch 320 (.leaf (1906,4,[112, 272, 546, 1088, 1792])) (.branch 360 (.leaf (40970,3,[32776, 32778, 40960])) (.leaf (40970,3,[10, 32768, 32776])))))) (.branch 600 (.branch 480 (.branch 440 (.leaf (36873,3,[9, 32776])) (.leaf (37008,3,[32896, 36864]))) (.branch 520 (.leaf (60992,5,[17472, 34880, 57344])) (.branch 560 (.leaf (40970,3,[8194, 40960])) (.leaf (47408,5,[4368, 35072, 45056]))))) (.branch 720 (.branch 640 (.leaf (36873,3,[32776, 36864])) (.branch 680 (.leaf (56589,5,[13, 7425, 17412, 34824, 53248])) (.leaf (49164,3,[12, 32776])))) (.branch 760 (.leaf (56784,6,[208, 17472, 34944, 53248])) (.branch 800 (.leaf (60942,6,[14, 3584, 17412, 34824])) (.leaf (52224,3,[34816, 49152])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oku459:treeOK 65535 31720 tru459=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u459 : V 65535 31720 [15, 240, 3840, 61440, 4369, 8738, 17476, 34952] 8 := prove_submatASVX (Q:=31720) (M:=65535) (A:=[15, 240, 3840, 61440, 4369, 8738, 17476, 34952]) (K:=8) (target:=31720) (ngoal:=33815) (m60:=1152921504606846975) (guard:=34905131040) (binit:=35996182690) (lanes:=[(45243, 6), (53469, 6), (60942, 6), (56784, 6), (48059, 7), (61166, 7)]) (speedPick (marker5 tru459) oku459) (by decide +kernel) (bc u453 (bc u454 (bc u455 (bc u456 (bc u457 (bc u458 ball_nil)))))) (by decide +kernel)
lemma u460 : V 523003 387784 [16690, 173184, 530504, 328197, 131594, 272416, 69776, 49217, 525572] 8 := vtr 0x414450c924d4431c724b40f1423462ca48e4043c83cc490 (M' :=65535) (T' :=31720) (A' :=[15, 240, 3840, 61440, 4369, 8738, 17476, 34952]) (by decide +kernel) u459
def treeD4095:TreeB:=(.branch 1480 (.branch 720 (.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (135304,3,[4104, 4224])) (.leaf (135304,3,[131080, 131200]))) (.branch 120 (.leaf (135304,3,[4104, 131080])) (.leaf (135304,3,[4224, 131200])))) (.branch 240 (.branch 200 (.leaf (9504,3,[288, 1280])) (.leaf (164353,3,[513, 32769]))) (.branch 280 (.leaf (526624,3,[288, 524544])) (.branch 320 (.leaf (69697,3,[65, 65537])) (.leaf (278561,3,[16385, 16416])))))) (.branch 520 (.branch 440 (.branch 400 (.leaf (278561,3,[16385, 262145])) (.leaf (145544,4,[4224, 6152, 131080]))) (.branch 480 (.leaf (145544,4,[4224, 131080, 139392])) (.leaf (69697,3,[65, 4160])))) (.branch 600 (.branch 560 (.leaf (164353,3,[32769, 163840])) (.leaf (81937,3,[16385, 65537]))) (.branch 640 (.leaf (201356,4,[4104, 66052, 69760, 131200, 131592])) (.branch 680 (.leaf (164353,3,[513, 131584])) (.leaf (81937,3,[16400, 16401, 65552]))))))) (.branch 1080 (.branch 880 (.branch 800 (.branch 760 (.leaf (81937,3,[65537, 65552])) (.leaf (16899,3,[513, 16385]))) (.branch 840 (.leaf (9504,3,[288, 8224])) (.leaf (69697,3,[65537, 69632])))) (.branch 960 (.branch 920 (.leaf (1424,3,[272, 1280])) (.leaf (660890,6,[274, 4240, 525568, 528392]))) (.branch 1000 (.leaf (526624,3,[288, 2080])) (.branch 1040 (.leaf (660890,6,[274, 131082, 132224, 525568])) (.leaf (366657,5,[6208, 32833, 102400])))))) (.branch 1280 (.branch 1160 (.branch 1120 (.leaf (319521,4,[16416, 49153, 262145])) (.leaf (666922,5,[10272, 131082, 140288, 525602, 526344]))) (.branch 1200 (.leaf (524554,3,[258, 524544])) (.branch 1240 (.leaf (540080,6,[4240, 9344, 10272, 525568, 530432])) (.leaf (280673,4,[16416, 16449, 262145]))))) (.branch 1360 (.branch 1320 (.leaf (145576,4,[4224, 6152, 10272, 131080, 139392])) (.leaf (234185,6,[4168, 32833, 131592, 163968]))) (.branch 1400 (.leaf (540080,5,[304, 10272, 13456, 525568, 530432])) (.branch 1440 (.leaf (234185,6,[4168, 32833, 69760, 163968])) (.leaf (180739,5,[16386, 16899, 49153, 131586])))))))) (.branch 2240 (.branch 1840 (.branch 1640 (.branch 1560 (.branch 1520 (.leaf (86097,5,[16400, 16449, 69648, 81937])) (.leaf (540080,6,[304, 4240, 9344, 10272, 530432]))) (.branch 1600 (.leaf (434689,4,[32769, 131584, 172032])) (.leaf (408072,5,[6152, 131592, 266752])))) (.branch 1720 (.branch 1680 (.leaf (69705,5,[65, 65537, 69697])) (.leaf (671162,6,[4530, 131082, 140416, 525568, 530440]))) (.branch 1760 (.leaf (164481,5,[513, 32769, 164353])) (.branch 1800 (.leaf (473216,5,[69760, 139392, 458752])) (.leaf (164353,3,[131584, 163840])))))) (.branch 2040 (.branch 1920 (.branch 1880 (.leaf (401956,3,[4, 139776, 262660, 270368])) (.leaf (660890,6,[4240, 132224, 525568, 528392]))) (.branch 1960 (.leaf (234185,6,[32833, 66049, 69760, 163968])) (.branch 2000 (.leaf (234185,6,[4168, 32833, 66049, 131592])) (.leaf (671162,6,[4240, 131386, 140416, 525568, 530440]))))) (.branch 2120 (.branch 2080 (.leaf (65812,3,[260, 272])) (.leaf (168136,4,[4224, 131080, 163968]))) (.branch 2160 (.leaf (168136,4,[4168, 4224, 131080])) (.branch 2200 (.leaf (434689,4,[32769, 131584, 262657])) (.leaf (234185,5,[4168, 69760, 98881, 131592, 163968]))))))) (.branch 2600 (.branch 2400 (.branch 2320 (.branch 2280 (.leaf (145576,4,[4256, 6152, 10272, 131080, 139392])) (.leaf (145576,4,[4224, 6152, 10272, 131112, 139392]))) (.branch 2360 (.leaf (333889,4,[65, 69632, 327681])) (.leaf (666922,5,[290, 10272, 140298, 525568, 526344])))) (.branch 2480 (.branch 2440 (.leaf (436289,5,[32833, 133184, 172032])) (.leaf (234185,7,[32833, 66049, 69760, 163968]))) (.branch 2520 (.leaf (671144,6,[10528, 131080, 140416, 525568, 530440])) (.branch 2560 (.leaf (660890,6,[274, 131354, 132224, 525568])) (.leaf (234185,7,[4168, 32833, 66049, 131592])))))) (.branch 2800 (.branch 2680 (.branch 2640 (.leaf (666922,5,[290, 131082, 142368, 525568, 526344])) (.leaf (671144,6,[4224, 10528, 140416, 525568, 530440]))) (.branch 2720 (.leaf (184538,5,[4168, 4240, 49234, 131082])) (.branch 2760 (.leaf (184538,5,[4240, 49234, 131082, 163968])) (.leaf (182022,5,[1284, 16642, 131586, 164864]))))) (.branch 2880 (.branch 2840 (.leaf (774,3,[258, 260])) (.leaf (71745,5,[65, 65537, 69697]))) (.branch 2920 (.leaf (58656,4,[1280, 8224, 16672])) (.branch 2960 (.leaf (660890,6,[274, 4498, 525568, 528392])) (.leaf (660890,5,[131082, 136336, 525586, 528392])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma okD4095:treeOK 1048575 388040 treeD4095=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u461 : V 1048575 388040 [16690, 173184, 530504, 328197, 131594, 272416, 69776, 49217, 525572] 10 := prove_submatASVX (Q:=388040) (M:=1048575) (A:=[16690, 173184, 530504, 328197, 131594, 272416, 69776, 49217, 525572]) (K:=10) (target:=388040) (ngoal:=660535) (m60:=633825300114114700748351602687) (guard:=9150170671482912) (binit:=9440581361473827) (lanes:=[(759501, 7), (666922, 6), (978799, 9), (916981, 9), (452391, 8), (247703, 8), (611167, 8), (874869, 8), (523003, 9)]) (speedPick (marker5 treeD4095) okD4095) (by decide +kernel) (bc u416 (bc u420 (bc u447 (bc u448 (bc u449 (bc u450 (bc u451 (bc u452 (bc u460 ball_nil))))))))) (by decide +kernel)
lemma u462 : V 66588500030 15038267440 (inpA 4095) 10 := vtr 0xc50860890cf3523c80ce0cb4104c454d50c5d45877ca8518138c3881 (M' :=1048575) (T' :=388040) (A' :=[16690, 173184, 530504, 328197, 131594, 272416, 69776, 49217, 525572]) (by decide +kernel) u461
lemma sol4095 : root 4095 := killP (Ms:=66588500030) (Ks:=10) (by decide +kernel) u462
lemma u463 : V 2827 777 [15, 240, 273, 546, 1092] 4 := vtr 0x2c42462022c3205 (M' :=63) (T' :=39) (A' :=[3, 48, 21]) (by decide +kernel) u143
lemma u464 : V 3084 1032 [15, 240, 273, 546, 1092] 3 := vtr 0x2c2281 (M' :=15) (T' :=9) (A' :=[12, 5]) (by decide +kernel) u116
lemma u465 : V 325 68 [7, 56, 73, 146] 3 := vtr 0x202181084183 (M' :=15) (T' :=9) (A' :=[12, 5]) (by decide +kernel) u116
lemma u466 : V 390 132 [7, 56, 73, 146] 3 := vtr 0x2021c1084203 (M' :=15) (T' :=9) (A' :=[12, 5]) (by decide +kernel) u116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u467 : V 511 212 [7, 56, 73, 146] 6 := prove_submatASV (Q:=212) (M:=511) (A:=[7, 56, 73, 146]) (K:=6) (target:=212) (ngoal:=299) (m60:=1048575) (guard:=2080) (binit:=2210) (lanes:=[(325, 4), (390, 4)]) (by decide +kernel) (bc u465 (bc u466 ball_nil)) (by decide +kernel)
lemma u468 : V 3822 1608 [15, 240, 273, 546, 1092] 6 := vtr 0x2c92472880c30410c2286284245 (M' :=511) (T' :=212) (A' :=[7, 56, 73, 146]) (by decide +kernel) u467
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u469 : V 4095 1865 [15, 240, 273, 546, 1092] 8 := prove_submatASV (Q:=1865) (M:=4095) (A:=[15, 240, 273, 546, 1092]) (K:=8) (target:=1865) (ngoal:=2230) (m60:=68719476735) (guard:=133152) (binit:=137507) (lanes:=[(2827, 5), (3084, 4), (3822, 7)]) (by decide +kernel) (bc u463 (bc u464 (bc u468 ball_nil))) (by decide +kernel)
lemma u470 : V 41876090919 7516209185 (inpA 2015) 8 := vtr 0x8cc7ca78980b448346305387344 (M' :=4095) (T' :=1865) (A' :=[15, 240, 273, 546, 1092]) (by decide +kernel) u469
lemma sol2015 : root 2015 := killP (Ms:=41876090919) (Ks:=8) (by decide +kernel) u470
lemma u471 : V 59993190455 7790477361 (inpA 2031) 11 := vtr 0x74a44f5d48d91458c630b49079564734c5d17d668844d7928177095ce8138988c4 (M' :=33554431) (T' :=7811353) (A' :=[31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208]) (by decide +kernel) u378
lemma sol2031 : root 2031 := killP (Ms:=59993190455) (Ks:=11) (by decide +kernel) u471
lemma u472 : V 59070447095 7522042929 (inpA 2045) 11 := vtr 0x2ca44f5d48d914518630b4907951c734c5d17d620844d7928177895ce813898784 (M' :=33554431) (T' :=7811353) (A' :=[31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208]) (by decide +kernel) u378
lemma sol2045 : root 2045 := killP (Ms:=59070447095) (Ks:=11) (by decide +kernel) u472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u473 : V 511 84 [7, 56, 73, 146] 7 := prove_submatASV (Q:=84) (M:=511) (A:=[7, 56, 73, 146]) (K:=7) (target:=84) (ngoal:=427) (m60:=262143) (guard:=32) (binit:=35) (lanes:=[(325, 4)]) (by decide +kernel) (bc u465 ball_nil) (by decide +kernel)
lemma u474 : V 11182122 557088 (inpA 2039) 7 := vtr 0x5c95484c71430c20c14463c5344 (M' :=511) (T' :=84) (A' :=[7, 56, 73, 146]) (by decide +kernel) u473
lemma sol2039 : root 2039 := killP (Ms:=11182122) (Ks:=7) (by decide +kernel) u474
lemma u475 : V 11182122 557088 (inpA 2043) 7 := vtr 0x4493483c71430c15c64c5544 (M' :=511) (T' :=84) (A' :=[7, 56, 73, 146]) (by decide +kernel) u473
lemma sol2043 : root 2043 := killP (Ms:=11182122) (Ks:=7) (by decide +kernel) u475
lemma u476 : V 40802344998 6442467360 (inpA 2046) 7 := vtr 0x450844493483878c37c2801 (M' :=511) (T' :=99) (A' :=[7, 448, 73, 146]) (by decide +kernel) u79
lemma sol2046 : root 2046 := killP (Ms:=40802344998) (Ks:=7) (by decide +kernel) u476
lemma u477 : V 12247086 1622048 (inpA 2047) 8 := vtr 0x1414453463c83875c94ca54c50b (M' :=4095) (T' :=1729) (A' :=[15, 240, 3840, 546, 1092, 2184]) (by decide +kernel) u267
lemma sol2047 : root 2047 := killP (Ms:=12247086) (Ks:=8) (by decide +kernel) u477
lemma u478 : V 360 96 [7, 56, 73, 146] 3 := vtr 0x202181144143 (M' :=15) (T' :=9) (A' :=[12, 5]) (by decide +kernel) u116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u479 : V 511 244 [7, 56, 73, 146] 7 := prove_submatASV (Q:=244) (M:=511) (A:=[7, 56, 73, 146]) (K:=7) (target:=244) (ngoal:=267) (m60:=1048575) (guard:=133152) (binit:=145635) (lanes:=[(325, 4), (360, 4), (390, 4)]) (by decide +kernel) (bc u465 (bc u478 (bc u466 ball_nil))) (by decide +kernel)
lemma u480 : V 23622410262 6442532880 (inpA 3039) 7 := vtr 0x8897c7808103041102406344385 (M' :=511) (T' :=244) (A' :=[7, 56, 73, 146]) (by decide +kernel) u479
lemma sol3039 : root 3039 := killP (Ms:=23622410262) (Ks:=7) (by decide +kernel) u480
lemma u481 : V 766139 237705 [15, 3840, 61440, 983040, 69905, 139810, 279620] 8 := vtr 0x1c64cc3c90c310440a3071c544b348 (M' :=4095) (T' :=1957) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u114
lemma u482 : V 855517 330889 [15, 3840, 61440, 983040, 69905, 139810, 279620] 8 := vtr 0x1c64cc4c90c310440a4c74c548b4884c2 (M' :=4095) (T' :=1957) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u114
lemma u483 : V 978656 437376 [15, 3840, 61440, 983040, 69905, 139810, 279620] 8 := vtr 0x1c64cc4c93c31c444a44734144548b488382 (M' :=4095) (T' :=1957) (A' :=[7, 448, 3584, 585, 1170]) (by decide +kernel) u114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u484 : V 1048575 502921 [15, 3840, 61440, 983040, 69905, 139810, 279620] 11 := prove_submatASV (Q:=502921) (M:=1048575) (A:=[15, 3840, 61440, 983040, 69905, 139810, 279620]) (K:=11) (target:=502921) (ngoal:=545654) (m60:=1267650600228229401496703205375) (guard:=133152) (binit:=141474) (lanes:=[(766139, 9), (855517, 9), (978656, 9)]) (by decide +kernel) (bc u481 (bc u482 (bc u483 ball_nil))) (by decide +kernel)
lemma u485 : V 28998219483 11815978001 (inpA 3053) 11 := vtr 0x28889440c59010418579130948d2867d234a88e88785358b54f883 (M' :=1048575) (T' :=502921) (A' :=[15, 3840, 61440, 983040, 69905, 139810, 279620]) (by decide +kernel) u484
lemma sol3053 : root 3053 := killP (Ms:=28998219483) (Ks:=11) (by decide +kernel) u485
lemma u486 : V 27 10 [56, 9, 36] 3 := vtr 0x44003102101 (M' :=15) (T' :=9) (A' :=[3, 5]) (by decide +kernel) u75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u487 : V 63 10 [56, 9, 36] 4 := prove_submatASV (Q:=10) (M:=63) (A:=[56, 9, 36]) (K:=4) (target:=10) (ngoal:=53) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(27, 4)]) (by decide +kernel) (bc u486 ball_nil) (by decide +kernel)
lemma u488 : V 3536 320 [15, 3840, 273, 546, 2184] 4 := vtr 0x1821c31012852c6204 (M' :=63) (T' :=10) (A' :=[56, 9, 36]) (by decide +kernel) u487
lemma u489 : V 1632 576 [15, 3840, 273, 546, 2184] 3 := vtr 0x184143282241 (M' :=15) (T' :=9) (A' :=[3, 5]) (by decide +kernel) u75
lemma u490 : V 1911 837 [15, 3840, 273, 546, 2184] 6 := vtr 0x186289185248184287 (M' :=511) (T' :=229) (A' :=[7, 448, 73, 146]) (by decide +kernel) u111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u491 : V 4095 845 [15, 3840, 273, 546, 2184] 8 := prove_submatASV (Q:=845) (M:=4095) (A:=[15, 3840, 273, 546, 2184]) (K:=8) (target:=845) (ngoal:=3250) (m60:=68719476735) (guard:=133152) (binit:=137507) (lanes:=[(3536, 5), (1632, 4), (1911, 7)]) (by decide +kernel) (bc u488 (bc u489 (bc u490 ball_nil))) (by decide +kernel)
lemma u492 : V 55616471091 3489660977 (inpA 3055) 8 := vtr 0x70774864660588b8cc7ca789603644 (M' :=4095) (T' :=845) (A' :=[15, 3840, 273, 546, 2184]) (by decide +kernel) u491
lemma sol3055 : root 3055 := killP (Ms:=55616471091) (Ks:=8) (by decide +kernel) u492
lemma u493 : V 54760836339 3221226545 (inpA 3069) 8 := vtr 0x2872c82c628588b8cc7ca7898838c4 (M' :=4095) (T' :=845) (A' :=[15, 3840, 273, 546, 2184]) (by decide +kernel) u491
lemma sol3069 : root 3069 := killP (Ms:=54760836339) (Ks:=8) (by decide +kernel) u493
lemma u494 : V 22554083349 5373952017 (inpA 3063) 7 := vtr 0x583481502109487588886784805 (M' :=511) (T' :=350) (A' :=[56, 448, 73, 146]) (by decide +kernel) u163
lemma sol3063 : root 3063 := killP (Ms:=22554083349) (Ks:=7) (by decide +kernel) u494
lemma u495 : V 22548664341 5368791057 (inpA 3067) 7 := vtr 0x403301382109307408886784805 (M' :=511) (T' :=350) (A' :=[56, 448, 73, 146]) (by decide +kernel) u163
lemma sol3067 : root 3067 := killP (Ms:=22548664341) (Ks:=7) (by decide +kernel) u495
lemma u496 : V 22554083349 5373952017 (inpA 3070) 7 := vtr 0x103101102589507488886804785 (M' :=511) (T' :=350) (A' :=[56, 448, 73, 146]) (by decide +kernel) u163
lemma sol3070 : root 3070 := killP (Ms:=22554083349) (Ks:=7) (by decide +kernel) u496
lemma u497 : V 2448 384 [15, 240, 3840, 273, 546, 1092] 3 := vtr 0x2c41c2203101 (M' :=15) (T' :=6) (A' :=[3, 12, 5]) (by decide +kernel) u58
lemma u498 : V 2570 520 [15, 240, 3840, 273, 546, 1092] 3 := vtr 0x2c42c22432c1 (M' :=15) (T' :=6) (A' :=[3, 12, 5]) (by decide +kernel) u58
lemma u499 : V 2720 640 [15, 240, 3840, 273, 546, 1092] 3 := vtr 0x2c41c2243141 (M' :=15) (T' :=6) (A' :=[3, 12, 5]) (by decide +kernel) u58
lemma u500 : V 3084 1032 [15, 240, 3840, 273, 546, 1092] 3 := vtr 0x2c42c2283281 (M' :=15) (T' :=6) (A' :=[3, 12, 5]) (by decide +kernel) u58
lemma u501 : V 432 160 [7, 56, 448, 73, 146] 3 := vtr 0x2041421c3101 (M' :=15) (T' :=6) (A' :=[3, 12, 5]) (by decide +kernel) u58
lemma u502 : V 365 101 [7, 56, 448, 73, 146] 4 := vtr 0x201143142184186205 (M' :=63) (T' :=30) (A' :=[56, 9, 18, 36]) (by decide +kernel) u241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u503 : V 511 229 [7, 56, 448, 73, 146] 6 := prove_submatASV (Q:=229) (M:=511) (A:=[7, 56, 448, 73, 146]) (K:=6) (target:=229) (ngoal:=282) (m60:=1048575) (guard:=133152) (binit:=137378) (lanes:=[(390, 4), (432, 4), (365, 5)]) (by decide +kernel) (bc u61 (bc u501 (bc u502 ball_nil))) (by decide +kernel)
lemma u504 : V 3003 905 [15, 240, 3840, 273, 546, 1092] 6 := vtr 0x2c91c60c32482452c7244 (M' :=511) (T' :=229) (A' :=[7, 56, 448, 73, 146]) (by decide +kernel) u503
lemma u505 : V 3822 1736 [15, 240, 3840, 273, 546, 1092] 6 := vtr 0x2c90c61c32480450c2287244281 (M' :=511) (T' :=229) (A' :=[7, 56, 448, 73, 146]) (by decide +kernel) u503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u506 : V 4095 1993 [15, 240, 3840, 273, 546, 1092] 8 := prove_submatASV (Q:=1993) (M:=4095) (A:=[15, 240, 3840, 273, 546, 1092]) (K:=8) (target:=1993) (ngoal:=2102) (m60:=34359738367) (guard:=34905131040) (binit:=35996715300) (lanes:=[(2448, 4), (2570, 4), (2720, 4), (3084, 4), (3003, 7), (3822, 7)]) (by decide +kernel) (bc u497 (bc u498 (bc u499 (bc u500 (bc u504 (bc u505 ball_nil)))))) (by decide +kernel)
lemma u507 : V 24696156183 7516274705 (inpA 3071) 8 := vtr 0x10440834638730588c7ca80b789 (M' :=4095) (T' :=1993) (A' :=[15, 240, 3840, 273, 546, 1092]) (by decide +kernel) u506
lemma sol3071 : root 3071 := killP (Ms:=24696156183) (Ks:=8) (by decide +kernel) u507
lemma u508 : V 61069066296 8858370096 (inpA 3551) 7 := vtr 0x8468c58846c97487078838428c1 (M' :=511) (T' :=99) (A' :=[7, 448, 73, 146]) (by decide +kernel) u79
lemma sol3551 : root 3551 := killP (Ms:=61069066296) (Ks:=7) (by decide +kernel) u508
lemma u509 : V 54525952050 2415919152 (inpA 3935) 7 := vtr 0x7c68c58846497487070437c28c1 (M' :=511) (T' :=99) (A' :=[7, 448, 73, 146]) (by decide +kernel) u79
lemma sol3935 : root 3935 := killP (Ms:=54525952050) (Ks:=7) (by decide +kernel) u509
lemma u510 : V 62159818809 9932210225 (inpA 3567) 9 := vtr 0x6c83cc85074714344b8cf60530978d70660240a88e (M' :=65535) (T' :=39463) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u170
lemma sol3567 : root 3567 := killP (Ms:=62159818809) (Ks:=9) (by decide +kernel) u510
lemma u511 : V 61203521145 9663775793 (inpA 3581) 9 := vtr 0x2483cc85084714344b8cf84530978d44684240a88e (M' :=65535) (T' :=39463) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u170
lemma sol3581 : root 3581 := killP (Ms:=61203521145) (Ks:=9) (by decide +kernel) u511
lemma u512 : V 55629840435 3494379569 (inpA 3951) 9 := vtr 0x6480444cc7d07471435cb8cf60548978d70660258a88e (M' :=65535) (T' :=39463) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u170
lemma sol3951 : root 3951 := killP (Ms:=55629840435) (Ks:=9) (by decide +kernel) u512
lemma u513 : V 54774205683 3225945137 (inpA 3965) 9 := vtr 0x444cc7d04c71435cb8cf4c548978d5c64c258a88e (M' :=65535) (T' :=39463) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u170
lemma sol3965 : root 3965 := killP (Ms:=54774205683) (Ks:=9) (by decide +kernel) u513
lemma u514 : V 11182122 557088 (inpA 3575) 7 := vtr 0x5495c84c73c34423410c60c5444 (M' :=511) (T' :=84) (A' :=[7, 56, 73, 146]) (by decide +kernel) u473
lemma sol3575 : root 3575 := killP (Ms:=11182122) (Ks:=7) (by decide +kernel) u514
lemma u515 : V 11182122 557088 (inpA 3963) 7 := vtr 0x3494483c74c35c25415c65c5 (M' :=511) (T' :=84) (A' :=[7, 56, 73, 146]) (by decide +kernel) u473
lemma sol3963 : root 3963 := killP (Ms:=11182122) (Ks:=7) (by decide +kernel) u515
lemma u516 : V 26843648025 9663774737 (inpA 3579) 7 := vtr 0x3c33014028497878880c6304 (M' :=511) (T' :=350) (A' :=[56, 448, 73, 146]) (by decide +kernel) u163
lemma sol3579 : root 3579 := killP (Ms:=26843648025) (Ks:=7) (by decide +kernel) u516
lemma u517 : V 20406075411 3225944081 (inpA 3959) 7 := vtr 0x4c34815827c9787888586484 (M' :=511) (T' :=350) (A' :=[56, 448, 73, 146]) (by decide +kernel) u163
lemma sol3959 : root 3959 := killP (Ms:=20406075411) (Ks:=7) (by decide +kernel) u517
lemma u518 : V 44023582761 9663709217 (inpA 3582) 7 := vtr 0xc91470083c34413028468c4785 (M' :=511) (T' :=244) (A' :=[7, 56, 73, 146]) (by decide +kernel) u479
lemma sol3582 : root 3582 := killP (Ms:=44023582761) (Ks:=7) (by decide +kernel) u518
lemma u519 : V 37590138915 3221749793 (inpA 3966) 7 := vtr 0x491470084c35c14827c68c4785 (M' :=511) (T' :=244) (A' :=[7, 56, 73, 146]) (by decide +kernel) u479
lemma sol3966 : root 3966 := killP (Ms:=37590138915) (Ks:=7) (by decide +kernel) u519
lemma u520 : V 61203517497 9663774769 (inpA 3583) 8 := vtr 0x3c44423034018488c67878853cc8ca40b889 (M' :=4095) (T' :=1993) (A' :=[15, 240, 3840, 273, 546, 1092]) (by decide +kernel) u506
lemma sol3583 : root 3583 := killP (Ms:=61203517497) (Ks:=8) (by decide +kernel) u520
lemma u521 : V 54774202419 3225944113 (inpA 3967) 8 := vtr 0x4c45c24835817c88c67878855cc8ca58b889 (M' :=4095) (T' :=1993) (A' :=[15, 240, 3840, 273, 546, 1092]) (by decide +kernel) u506
lemma sol3967 : root 3967 := killP (Ms:=54774202419) (Ks:=8) (by decide +kernel) u521
lemma u522 : V 55834578228 4294968368 (inpA 3807) 7 := vtr 0x8068c58842c82878028c1 (M' :=511) (T' :=99) (A' :=[7, 448, 73, 146]) (by decide +kernel) u79
lemma sol3807 : root 3807 := killP (Ms:=55834578228) (Ks:=7) (by decide +kernel) u522
lemma u523 : V 57811402805 5642387505 (inpA 3823) 9 := vtr 0x68808450c8107471435cb8cf60548978d70660258a88e (M' :=65535) (T' :=39463) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u170
lemma sol3823 : root 3823 := killP (Ms:=57811402805) (Ks:=9) (by decide +kernel) u523
lemma u524 : V 56922213749 5373953073 (inpA 3837) 9 := vtr 0x20808450c8105071435cb8cf50548978d5c650258a88e (M' :=65535) (T' :=39463) (A' :=[15, 3840, 61440, 4369, 8738, 17476]) (by decide +kernel) u170
lemma sol3837 : root 3837 := killP (Ms:=56922213749) (Ks:=9) (by decide +kernel) u524
lemma u525 : V 22554083349 5373952017 (inpA 3831) 7 := vtr 0x503481582809787888506484 (M' :=511) (T' :=350) (A' :=[56, 448, 73, 146]) (by decide +kernel) u163
lemma sol3831 : root 3831 := killP (Ms:=22554083349) (Ks:=7) (by decide +kernel) u525
lemma u526 : V 22548664341 5368791057 (inpA 3835) 7 := vtr 0x383301402809787888386304 (M' :=511) (T' :=350) (A' :=[56, 448, 73, 146]) (by decide +kernel) u163
lemma sol3835 : root 3835 := killP (Ms:=22548664341) (Ks:=7) (by decide +kernel) u526
lemma u527 : V 39738146853 5369757729 (inpA 3838) 7 := vtr 0x891470085035c14828068c4785 (M' :=511) (T' :=244) (A' :=[7, 56, 73, 146]) (by decide +kernel) u479
lemma sol3838 : root 3838 := killP (Ms:=39738146853) (Ks:=7) (by decide +kernel) u527
lemma u528 : V 56922210357 5373952049 (inpA 3839) 8 := vtr 0x5045c24835818088c678788548c8ca58b889 (M' :=4095) (T' :=1993) (A' :=[15, 240, 3840, 273, 546, 1092]) (by decide +kernel) u506
lemma sol3839 : root 3839 := killP (Ms:=56922210357) (Ks:=8) (by decide +kernel) u528
lemma u529 : V 22554083349 5373952017 (inpA 3999) 7 := vtr 0x783881802889107788486584505 (M' :=511) (T' :=350) (A' :=[56, 448, 73, 146]) (by decide +kernel) u163
lemma sol3999 : root 3999 := killP (Ms:=22554083349) (Ks:=7) (by decide +kernel) u529
lemma u530 : V 33814343711 16380444689 (inpA 4015) 11 := vtr 0x60a30f49400579964634b4900417d56c848d5520c385768748c7d10c28167097ce853898 (M' :=33554431) (T' :=24492312) (A' :=[31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208]) (by decide +kernel) u158
lemma sol4015 : root 4015 := killP (Ms:=33814343711) (Ks:=11) (by decide +kernel) u530
lemma u531 : V 33294251999 16112010257 (inpA 4029) 11 := vtr 0x18a30f4940057991c634b4900417d518848d5520c385720748c7d10c28163497ce853898 (M' :=33554431) (T' :=24492312) (A' :=[31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208]) (by decide +kernel) u158
lemma sol4029 : root 4029 := killP (Ms:=33294251999) (Ks:=11) (by decide +kernel) u531
lemma u532 : V 2928651 557057 (inpA 4023) 7 := vtr 0x4895484c70030c20c13063c5344 (M' :=511) (T' :=84) (A' :=[7, 56, 73, 146]) (by decide +kernel) u473
lemma sol4023 : root 4023 := killP (Ms:=2928651) (Ks:=7) (by decide +kernel) u532
lemma u533 : V 2928651 557057 (inpA 4027) 7 := vtr 0x3093483c70030c14864c5544 (M' :=511) (T' :=84) (A' :=[7, 56, 73, 146]) (by decide +kernel) u473
lemma sol4027 : root 4027 := killP (Ms:=2928651) (Ks:=7) (by decide +kernel) u533
lemma u534 : V 1863687 1589249 (inpA 4030) 7 := vtr 0x60450843093483874834c2501 (M' :=511) (T' :=99) (A' :=[7, 448, 73, 146]) (by decide +kernel) u79
lemma sol4030 : root 4030 := killP (Ms:=1863687) (Ks:=7) (by decide +kernel) u534
lemma u535 : V 3993615 1622017 (inpA 4031) 8 := vtr 0x3053463c83874894ca54c50b (M' :=4095) (T' :=1729) (A' :=[15, 240, 3840, 546, 1092, 2184]) (by decide +kernel) u267
lemma sol4031 : root 4031 := killP (Ms:=3993615) (Ks:=8) (by decide +kernel) u535
lemma u536 : V 20406153235 3226009617 (inpA 4063) 8 := vtr 0x7843024837c83464c730588c40a58b309 (M' :=4095) (T' :=1993) (A' :=[15, 240, 3840, 273, 546, 1092]) (by decide +kernel) u506
lemma sol4063 : root 4063 := killP (Ms:=20406153235) (Ks:=8) (by decide +kernel) u536
lemma u537 : V 45108338730 10737975328 (inpA 4094) 8 := vtr 0x1414425c48c34453464c87c75c93ca54c84b (M' :=4095) (T' :=1729) (A' :=[15, 240, 3840, 546, 1092, 2184]) (by decide +kernel) u267
lemma sol4094 : root 4094 := killP (Ms:=45108338730) (Ks:=8) (by decide +kernel) u537
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4077:root 4077:= extension 4077 5 [68719476799, 274878164992, 549772328960, 1167157362688, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040] (fun w:Nat=>if w=63 then 68719476799 else if w=258048 then 274878164992 else if w=16515072 then 549772328960 else if w=67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc cut0 (bc cut1 (bc cut2 (bc cut3 (bc cut4 (bc cut5 (bc cut6 (bc cut7 (bc cut8 (bc cut9 (bc cut10 (bc cut11 (bc cut12 (bc cut13 (bc cut14 (bc cut15 (bc cut16 (bc cut17 (bc cut18 (bc cut19 (bc cut20 (bc cut21 (bc cut22 (bc cut23 (bc cut24 (bc cut25 (bc cut26 (bc cut27 (bc cut28 (bc cut29 (bc cut30 (bc cut31 ball_nil))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4079:bank CELL_FULL 4079 13 := dupB (coverDup (masks:=[2029, 3053, 3565, 3821, 3949, 4013, 4077]) (by decide +kernel) (bc sol2029 (bc sol3053 (bc sol3565 (bc sol3821 (bc sol3949 (bc sol4013 (bc sol4077 ball_nil))))))))
lemma sol4079:root 4079:=rootFree_of_subRefuteFrom _ h4079
lemma sol4093:root 4093:=iso4093 h4079
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma all13:SubRefute CELL_FULL 13:=finish (bc sol2015 (bc sol2029 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3039 (bc sol3053 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3551 (bc sol3565 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3807 (bc sol3821 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3935 (bc sol3949 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3999 (bc sol4013 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4063 (bc sol4077 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 ball_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end PEqualNP.Outside.V_meta_124935__k14_aux
namespace PEqualNP.Outside.V_meta_124935__k14_aux
namespace Wit
open PEqualNP.CircuitLowerBounds
def wit:Circuit:=⟨[⟨GateOp.or,[11,10]⟩,⟨GateOp.and,[5,12]⟩,⟨GateOp.or,[11,6]⟩,⟨GateOp.or,[14,3]⟩,⟨GateOp.or,[0,7]⟩,⟨GateOp.or,[8,16]⟩,⟨GateOp.or,[10,5]⟩,⟨GateOp.and,[15,17]⟩,⟨GateOp.not,[13]⟩,⟨GateOp.or,[9,8]⟩,⟨GateOp.and,[21,2]⟩,⟨GateOp.and,[18,20]⟩,⟨GateOp.or,[19,23]⟩,⟨GateOp.or,[22,24]⟩],25⟩
lemma legal:PEqualNP.MetaComplexity.FanInTwo wit:=by
 simp[PEqualNP.MetaComplexity.FanInTwo,wit]
lemma earlier:PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit:=by decide
lemma oneNot:PEqualNP.NotBracket.notCount wit≤1:=by decide
end Wit
section
open Wit in
lemma upper14:(∃ C:PEqualNP.CircuitLowerBounds.Circuit,
 PEqualNP.MetaComplexity.FanInTwo C ∧
 PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
 PEqualNP.NotBracket.notCount C≤1 ∧
 C.size≤14 ∧
 PEqualNP.Represents.Represents (fun (i j:Fin 6) => Nat.testBit 16380445745 (6 * i.val+j.val)) C):=by
 exact ⟨wit,legal,earlier,oneNot,by decide,by decide +kernel⟩
end
lemma free14 : (∃ C:PEqualNP.CircuitLowerBounds.Circuit,
 PEqualNP.MetaComplexity.FanInTwo C ∧
 PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧ C.size≤14 ∧
 PEqualNP.Represents.Represents (fun (i j:Fin 6) => Nat.testBit 16380445745 (6*i.val+j.val)) C):=by
 obtain ⟨c,h,l,_,k,t⟩:=upper14
 exact ⟨c,h,l,k,t⟩
end PEqualNP.Outside.V_meta_124935__k14_aux
theorem PEqualNP.Outside.V_meta_124935__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 16380445745 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 16380445745 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_124935__k14_aux.upper14, ?_⟩
  intro C hf rb _ hr
  exact PEqualNP.Outside.V_meta_124935__k14_aux.lower PEqualNP.Outside.V_meta_124935__k14_aux.all13 C hf rb hr
