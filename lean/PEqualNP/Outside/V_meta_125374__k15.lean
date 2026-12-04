import PEqualNP.Defs
/-
Generic search engine and soundness proofs: adapted from bose317, merged proof of L-meta-125431
(open-goat/pequalnp-proofs PR 172469, V_meta_125431__k14.lean: off-promise extension, any-table claims V,
transports trC, kill by one sub-table, veto banks; expandV and the tree join follow bose317, PR 175126), which builds on davidmacro, L-meta-125261 (PR 163375, live-trace
search, lanes, trace reordering) with pieces credited there to Golubian (PR 167767) and to the lineage
PRs 141645, 142044, 142075 (odinfree and others).
The data for this table (root sets, kill sub-tables, extension covers, claim chain, transports) was
generated independently by our own planner.
The witness circuit is taken from odinfree, merged proof of L-meta-124977 (V_meta_124977__k15.lean).
-/
namespace PEqualNP.Outside.V_meta_125374__k15_aux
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
def TARGET_FULL : ℕ := 10112563026
lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]
def allCells : List (Fin 6 × Fin 6) := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (0, 3), (1, 3), (2, 3), (3, 3), (4, 3), (5, 3), (0, 4), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (0, 5), (1, 5), (2, 5), (3, 5), (4, 5), (5, 5)]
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
lemma hGOAL_eq : enc (allCells.map (fun p => (9123161446 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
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
def RootFree (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : RootFree M A K []) :
    SubRefuteFrom M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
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
theorem andL {a b : Bool} (h : (a && b) = true) : a = true := (Bool.and_eq_true a b).mp h |>.1
theorem andR {a b : Bool} (h : (a && b) = true) : b = true := (Bool.and_eq_true a b).mp h |>.2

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
abbrev root (a:Nat):=RootFree CELL_FULL (inpA a) 14 (inpA a)
def cases935:List Nat:=[2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈cases935,root a):SubRefute CELL_FULL 14 :=
 subRefute_of_all (coverTop (masks:=cases935) (by decide +kernel) ha)
theorem refute_core (main_refute:SubRefute CELL_FULL 14) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (9123161446 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
theorem lower (main_refute:SubRefute CELL_FULL 14) (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (9123161446 : ℕ).testBit (6 * u.val + v.val)) C) : 15 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125374__k15_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125374__k15_aux
namespace PEqualNP.Outside.V_meta_125374__k15_aux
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
def Y (j:Nat):Nat:=10112563026+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& CELL_FULL=TARGET_FULL) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [hCELL_def,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=10112563026 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=10112563026+68719476736*j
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
theorem filter_reqIn_nilV (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => reqIn M [] l && p l) = L.filter p := by
  have h : (fun l => reqIn M [] l && p l) = p := by
    funext l; simp [reqIn]
  rw [h]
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
end
end PEqualNP.Outside.V_meta_125374__k15_aux
namespace PEqualNP.Outside.V_meta_125374__k15_aux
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
 ∀ y zs,y &&& Ext d=Y j → zs.length≤14 →
 ¬liveTrace (bopM (Ext d)) (uopM (Ext d)) y zs U.toFinset
def vkill (d j m k:Nat) (U:List Nat):Bool:=
 (m &&& Ext d == m) && (Y j &&& m != 0) && (Y j &&& m != m) &&
 decide (14≤k+(U.toFinset.filter (fun w=>isFlatOn m w=true)).card)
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
end PEqualNP.Outside.V_meta_125374__k15_aux
namespace PEqualNP.Outside.V_meta_125374__k15_aux
def Safe (M T:Nat) (f:Nat → List W → Bool):Prop:=
 ∀ k ws zs,(ws.map W.tt).Nodup → liveTrace (bopM M) (uopM M) T zs (ws.map W.tt).toFinset →
 zs.length≤k → f k ws=false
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
   (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))).all (fun (s:St)=> !vetoF (fun _ _ => false) m t (m ^^^ t) q 0 k s.ls s.pz s.ws)
lemma verifiedB {M T} {b:Entry} (h:verifyB M T b=true):validB M T b:=by
 simp only [verifyB,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
 obtain ⟨⟨⟨⟨hs,h0⟩,h1⟩,hk⟩,hv⟩:=h
 exact ⟨hs,h0,h1,prove_submatASVX (f:=fun _ _ => false) (fun _ _ _ _ _ _ => rfl) hk ball_nil hv⟩
def evB (b:Entry) (k:Nat) (ws:List W):Bool:=
 let words:=ws.map W.tt
 (Nat.ble k (b.2.1+(words.filter (isFlatOn b.1)).length)) &&
 words.all (fun x=>isFlatOn b.1 x || b.2.2.contains (x &&& b.1))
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
end PEqualNP.Outside.V_meta_125374__k15_aux
namespace PEqualNP.Outside.V_meta_125374__k15_aux
abbrev CellC:= Nat × Nat × Nat
def chkC (d:Nat) (U:List Nat) (b:CellC):Bool:=
 (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
 decide (14≤b.2.2+(U.toFinset.filter (fun w=>isFlatOn b.1 w=true)).card)
def cvC (d:Nat) (U:List Nat) (L:List CellC):Bool :=
 L.all (chkC d U) && (List.range (2^d)).all (fun j=>L.any (fun b=>Y j &&& b.1 == b.2.1))
lemma coverC {d:Nat} {U:List Nat} {L:List CellC}
 (h:cvC d U L=true) (hs:∀b∈L,V b.1 b.2.1 U b.2.2):
 ∀j∈List.range (2^d),Cut d j U:=by
 simp only [cvC,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at h
 intro j hj
 obtain ⟨b,hb,eq⟩:=h.2 j hj
 have ok:=h.1 b hb
 apply vcut (m:=b.1) (k:=b.2.2)
 · unfold vkill;rw [eq];exact ok
 · rw [eq];exact hs b hb
lemma vlow {m t k n:Nat} {A:List Nat} (h:V m t A n) (le:k≤n):V m t A k:=
 fun x=>h (build_mono x le)
lemma trC (i:Nat) {M T M' T' k} {A A'} (h:V M' T' A' k) (e:vt i M M' T T' A A'=true):
 V M T A k:=vtr i e h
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
theorem pz {M K:Nat} {A:List Nat} (T ng m60 g b:Nat) (lanes:List (Nat × Nat))
    (h1:checkNodeSV T M T ng m60 g b K lanes = true)
    (hL:∀ p ∈ lanes, SubRefuteFromV T p.1 A (p.2 - 1))
    (h3:(((mkInpwA M T lanes A).sublists.filter (okRoot m60 g b K)).map
      (fun l => (⟨0, Nat.sub b (sumC l), l⟩ : St))).all
      (fun (s : St) => !vetoF (fun _ _ => false) M T ng m60 g K s.ls s.pz s.ws) = true) : SubRefuteFromV T M A K :=
  prove_submatASVX (f:=fun _ _ => false) (fun _ _ _ _ _ _ => rfl) h1 hL h3
theorem expandV (f:Nat → List W → Bool) (cell target ngoal mQ guard k:ℕ) (L:List St)
    (h1:L.all (fun s => !isGoalW target s.ws) = true)
    (h2:(L.flatMap (kidsL cell mQ guard (k + 2))).all
      (fun (s:St) => !vetoF f cell target ngoal mQ guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s:St) => !vetoF f cell target ngoal mQ guard (k + 3) s.ls s.pz s.ws) = true:=by
  rw [List.all_eq_true]; intro s hs
  change !(Bool.rec (motive:=fun _=> Bool) (stepF cell target mQ guard (k + 2) (vetoF f cell target ngoal mQ guard (k + 2)) s.ls s.pz s.ws) false (f (k+3) s.ws)) = true
  cases f (k+3) s.ws
  swap; rfl
  change !stepF cell target mQ guard (k+2) (vetoF f cell target ngoal mQ guard (k+2)) s.ls s.pz s.ws=true
  rw [stepF_eq]
  have hng:isGoalW target s.ws = false:=by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h:(kidsL cell mQ guard (k + 2) s).any (fun c => vetoF f cell target ngoal mQ guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩:=List.any_eq_true.mp h
    have hm:c ∈ L.flatMap (kidsL cell mQ guard (k + 2)):=List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have:=List.all_eq_true.mp h2 c hm
    simp [hnc] at this
theorem jt {M T:Nat} {t u:TreeB} (a:Nat) (x:treeOK M T t=true) (y:treeOK M T u=true):
    treeOK M T (.branch a t u)=true:=by rw [treeOK,x,y];rfl
lemma z0 : V 3 2 [] 4 := pz 2 1 1 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z1 : V 3 2 [3] 4 := pz 2 1 1 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z2 : V 3 2 [] 4 := pz 2 1 1 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z3 : V 3 2 [3] 4 := pz 2 1 1 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z4 : V 255 96 [3,12,48,170] 5 := pz 96 159 4095 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z5 : V 255 104 [3,12,48,170] 5 := pz 104 151 32767 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z6 : V 255 104 [3,12,48,85,170] 5 := pz 104 151 32767 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z7 : V 255 232 [3,12,48,170] 4 := pz 232 23 65535 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z8 : V 255 216 [3,48,192,170] 5 := pz 216 39 65535 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z9 : V 255 216 [3,12,48,170] 5 := pz 216 39 65535 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z10 : V 255 28 [15,34,68,136] 5 := pz 28 227 32767 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z11 : V 255 28 [15,240,34,68,136] 5 := pz 28 227 32767 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z12 : V 255 218 [3,12,192,85,170] 5 := pz 218 37 32767 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z13 : V 255 218 [3,12,48,170] 5 := pz 218 37 32767 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z14 : V 255 214 [12,48,192,170] 5 := pz 214 41 32767 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z15 : V 255 214 [3,12,48,170] 5 := pz 214 41 32767 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z16 : V 255 246 [3,12,192,170] 4 := pz 246 9 4095 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z17 : V 255 246 [3,12,48,192,170] 4 := pz 246 9 4095 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z18 : V 255 158 [15,240,34,68,136] 5 := pz 158 97 32767 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z19 : V 255 89 [240,34,68,136] 5 := pz 89 166 65535 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z20 : V 255 121 [240,34,68,136] 5 := pz 121 134 32767 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z21 : V 255 121 [15,34,68,136] 5 := pz 121 134 32767 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z22 : V 255 189 [240,34,68,136] 4 := pz 189 66 4095 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z23 : V 511 368 [7,448,73,146,292] 5 := pz 368 143 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z24 : V 511 84 [56,448,146,292] 7 := pz 84 427 262143 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z25 : V 511 84 [56,448,73,146,292] 5 := pz 84 427 262143 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z26 : V 511 84 [7,56,448,146,292] 5 := pz 84 427 262143 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z27 : V 511 340 [56,448,146,292] 5 := pz 340 171 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z28 : V 511 340 [56,448,73,146,292] 5 := pz 340 171 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z29 : V 511 340 [7,448,146,292] 6 := pz 340 171 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z30 : V 511 340 [7,448,73,146,292] 6 := pz 340 171 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z31 : V 511 340 [7,56,146,292] 5 := pz 340 171 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z32 : V 511 340 [7,56,448,146,292] 5 := pz 340 171 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z33 : V 511 116 [7,448,146,292] 6 := pz 116 395 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z34 : V 511 116 [7,56,146,292] 7 := pz 116 395 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z35 : V 511 116 [7,56,448,146,292] 6 := pz 116 395 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z36 : V 511 372 [7,56,146,292] 5 := pz 372 139 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z37 : V 511 244 [7,448,73,146,292] 5 := pz 244 267 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z38 : V 511 244 [7,56,146,292] 6 := pz 244 267 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z39 : V 511 244 [7,56,73,146,292] 6 := pz 244 267 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z40 : V 511 244 [7,56,448,146,292] 5 := pz 244 267 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z41 : V 511 500 [7,56,146,292] 4 := pz 500 11 262143 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z42 : V 511 332 [7,56,146,292] 5 := pz 332 179 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z43 : V 511 204 [56,448,146,292] 6 := pz 204 307 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z44 : V 511 204 [7,448,146,292] 5 := pz 204 307 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z45 : V 511 204 [7,56,448,146,292] 5 := pz 204 307 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z46 : V 511 460 [7,448,146,292] 5 := pz 460 51 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z47 : V 511 460 [7,56,146,292] 5 := pz 460 51 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z48 : V 511 236 [56,448,146,292] 5 := pz 236 275 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z49 : V 511 236 [7,448,146,292] 6 := pz 236 275 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z50 : V 511 236 [7,56,146,292] 6 := pz 236 275 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z51 : V 511 236 [7,56,448,146,292] 5 := pz 236 275 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z52 : V 511 476 [7,56,73,146,292] 4 := pz 476 35 262143 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z53 : V 511 334 [56,448,146,292] 7 := pz 334 177 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z54 : V 511 334 [7,448,146,292] 6 := pz 334 177 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z55 : V 511 334 [7,56,146,292] 6 := pz 334 177 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z56 : V 511 334 [7,56,448,146,292] 6 := pz 334 177 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z57 : V 511 462 [7,56,146,292] 5 := pz 462 49 262143 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z58 : V 511 238 [56,448,73,146,292] 5 := pz 238 273 262143 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z59 : V 511 238 [7,448,146,292] 7 := pz 238 273 262143 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z60 : V 511 238 [7,56,448,146,292] 5 := pz 238 273 262143 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z61 : V 511 233 [7,448,146,292] 5 := pz 233 278 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z62 : V 511 489 [56,448,146,292] 4 := pz 489 22 262143 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z63 : V 511 237 [56,448,146,292] 4 := pz 237 274 262143 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z64 : V 511 237 [7,56,146,292] 5 := pz 237 274 262143 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z65 : V 511 477 [56,448,146,292] 5 := pz 477 34 16383 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z66 : V 1023 872 [3,12,48,768,682] 6 := pz 872 151 33554431 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z67 : V 1023 982 [3,12,48,682] 5 := pz 982 41 2097151 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z68 : V 1023 1014 [3,12,768,682] 4 := pz 1014 9 65535 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z69 : V 4095 3328 [56,448,3584,1170,2340] 3 := pz 3328 767 134217727 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z70 : V 4095 3360 [56,448,3584,1170,2340] 4 := pz 3360 735 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z71 : V 4095 3232 [56,448,3584,1170,2340] 4 := pz 3232 863 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z72 : V 4095 672 [56,448,3584,1170,2340] 6 := pz 672 3423 134217727 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a0:List Nat:=[7,448,3584,1170,2340]
lemma z73 : V 4095 672 a0 8 := pz 672 3423 134217727 32 32 [(4088,8)] (by decide +kernel) (bc (trC 0xc11021431841c52062472882c9 z24 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z74 : V 4095 2720 [7,56,3584,1170,2340] 7 := pz 2720 1375 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z75 : V 4095 928 [56,448,3584,1170,2340] 6 := pz 928 3167 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z76 : V 4095 928 [7,56,3584,1170,2340] 7 := pz 928 3167 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a1:List Nat:=[7,56,448,1170,2340]
lemma z77 : V 4095 928 a1 8 := pz 928 3167 4294967295 32 32 [(4088,8)] (by decide +kernel) (bc (trC 0xc11021431841c52062472882c9 z34 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z78 : V 4095 2976 [56,448,3584,1170,2340] 6 := pz 2976 1119 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z79 : V 4095 2976 a1 7 := pz 2976 1119 34359738367 2080 2146 [(2925,5),(1755,6)] (by decide +kernel) (bc (trC 0x820c31441852062472c8 z7 (by decide +kernel)) (bc (trC 0xc31041851c6247288 z4 (by decide +kernel)) ball_nil)) (by decide +kernel)
lemma z80 : V 4095 1952 a1 7 := pz 1952 2143 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z81 : V 4095 2656 [56,448,3584,1170,2340] 6 := pz 2656 1439 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z82 : V 4095 1632 [56,448,3584,1170,2340] 6 := pz 1632 2463 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z83 : V 4095 1888 a1 7 := pz 1888 2207 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z84 : V 4095 2672 [56,448,3584,1170,2340] 7 := pz 2672 1423 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z85 : V 4095 2672 a0 8 := pz 2672 1423 34359738367 32 32 [(4088,8)] (by decide +kernel) (bc (trC 0xc11021431841c52062472882c9 z53 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z86 : V 4095 1904 [56,448,3584,1170,2340] 7 := pz 1904 2191 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z87 : V 4095 1904 [7,448,3584,585,1170,2340] 6 := pz 1904 2191 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a2:List Nat:=[7,56,3584,1170,2340]
lemma z88 : V 4095 1904 a2 8 := pz 1904 2191 68719476735 32 32 [(4088,8)] (by decide +kernel) (bc (trC 0xc11021431841c52062472882c9 z59 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z89 : V 4095 3952 [7,448,3584,585,1170,2340] 6 := pz 3952 143 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z90 : V 4095 1864 [56,448,3584,1170,2340] 6 := pz 1864 2231 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z91 : V 4095 3200 [240,3840,546,1092,2184] 3 := pz 3200 895 134217727 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z92 : V 4095 2752 [240,3840,546,1092,2184] 4 := pz 2752 1343 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z93 : V 4095 2752 [15,3840,546,1092,2184] 6 := pz 2752 1343 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z94 : V 4095 1424 [240,3840,546,1092,2184] 6 := pz 1424 2671 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z95 : V 4095 584 [240,3840,546,1092,2184] 6 := pz 584 3511 134217727 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z96 : V 4095 2632 [15,3840,546,1092,2184] 6 := pz 2632 1463 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z97 : V 4095 2632 [15,240,546,1092,2184] 6 := pz 2632 1463 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z98 : V 4095 3656 [240,3840,546,1092,2184] 6 := pz 3656 439 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z99 : V 4095 3656 [15,240,546,1092,2184] 6 := pz 3656 439 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a3:List Nat:=[240,3840,546,1092,2184]
lemma z100 : V 4095 328 a3 8 := pz 328 3767 134217727 32 32 [(3549,8)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c9 z24 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z101 : V 4095 2888 [15,3840,546,1092,2184] 6 := pz 2888 1207 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z102 : V 4095 1736 a3 6 := pz 1736 2359 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z103 : V 4095 1736 [15,3840,546,1092,2184] 6 := pz 1736 2359 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z104 : V 4095 1736 [15,240,546,1092,2184] 7 := pz 1736 2359 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a4:List Nat:=[15,240,546,1092,2184]
lemma z105 : V 4095 456 a4 8 := pz 456 3639 4294967295 32 32 [(3549,8)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c9 z34 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z106 : V 4095 360 a3 8 := pz 360 3735 4294967295 32 32 [(3003,8)] (by decide +kernel) (bc (trC 0xc31041451c62072482c9 z24 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a5:List Nat:=[15,3840,546,1092,2184]
lemma z107 : V 4095 360 a5 8 := pz 360 3735 4294967295 32 32 [(3003,8)] (by decide +kernel) (bc (trC 0x1011c21431041c62072c8249 z24 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z108 : V 4095 1384 a3 8 := pz 1384 2711 34359738367 32 32 [(3003,8)] (by decide +kernel) (bc (trC 0xc31041451c62072482c9 z24 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a6:List Nat:=[240,3840,273,546,1092,2184]
lemma z109 : V 4095 1384 a6 8 := pz 1384 2711 34359738367 133152 141409 [(3822,7),(3549,7),(3003,6)] (by decide +kernel) (bc (trC 0x2412c22832c42c5286287289 z30 (by decide +kernel)) (bc (trC 0x1011c21831041862072c8289 z30 (by decide +kernel)) (bc (trC 0xc31041451c62072482c9 z25 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z110 : V 4095 1384 a5 8 := pz 1384 2711 34359738367 32 32 [(3003,8)] (by decide +kernel) (bc (trC 0x1011c21431041c62072c8249 z24 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z111 : V 4095 3432 a3 6 := pz 3432 663 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z112 : V 4095 3432 a5 7 := pz 3432 663 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z113 : V 4095 3432 [15,240,273,546,1092,2184] 6 := pz 3432 663 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z114 : V 4095 1896 a3 7 := pz 1896 2199 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z115 : V 4095 1896 a5 6 := pz 1896 2199 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z116 : V 4095 488 a4 8 := pz 488 3607 34359738367 32 32 [(3003,8)] (by decide +kernel) (bc (trC 0xc31041451c62072482c9 z34 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z117 : V 4095 1512 a4 8 := pz 1512 2583 68719476735 32 32 [(3003,8)] (by decide +kernel) (bc (trC 0xc31041451c62072482c9 z34 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a7:List Nat:=[15,3840,273,546,1092,2184]
lemma z118 : V 4095 3560 a7 6 := pz 3560 535 34359738367 32 32 [(1911,6)] (by decide +kernel) (bc (trC 0x104145186207248289 z23 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z119 : V 4095 2024 a7 6 := pz 2024 2071 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z120 : V 4095 2024 a4 7 := pz 2024 2071 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z121 : V 4095 1944 a4 7 := pz 1944 2151 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z122 : V 4095 856 a3 8 := pz 856 3239 34359738367 2080 2145 [(3549,7),(3003,7)] (by decide +kernel) (bc (trC 0x820c32042852c6287288289 z43 (by decide +kernel)) (bc (trC 0xc31041451c62072482c9 z43 (by decide +kernel)) ball_nil)) (by decide +kernel)
abbrev a8:List Nat:=[15,240,3840,546,1092,2184]
lemma z123 : V 4095 856 a8 7 := pz 856 3239 34359738367 2080 2145 [(3549,6),(3003,6)] (by decide +kernel) (bc (trC 0x820c32042852c6287288289 z45 (by decide +kernel)) (bc (trC 0xc31041451c62072482c9 z45 (by decide +kernel)) ball_nil)) (by decide +kernel)
lemma z124 : V 4095 2904 a8 6 := pz 2904 1191 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z125 : V 4095 676 a2 8 := pz 676 3419 4294967295 32 32 [(4039,8)] (by decide +kernel) (bc (trC 0x1812021c31841c52062472c8289 z24 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z126 : V 4095 2724 a2 7 := pz 2724 1371 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z127 : V 4095 2724 a1 6 := pz 2724 1371 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z128 : V 4095 1700 a2 6 := pz 1700 2395 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z129 : V 4095 932 a1 8 := pz 932 3163 34359738367 32 32 [(4039,8)] (by decide +kernel) (bc (trC 0x1841c52062472882c9 z34 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a9:List Nat:=[56,448,3584,1170,2340]
lemma z130 : V 4095 916 a9 8 := pz 916 3179 34359738367 32 32 [(3647,8)] (by decide +kernel) (bc (trC 0x2472882c9 z24 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z131 : V 4095 916 a2 8 := pz 916 3179 34359738367 2080 2145 [(4088,7),(4039,7)] (by decide +kernel) (bc (trC 0xc11421031842051c62472c8289 z33 (by decide +kernel)) (bc (trC 0x1841c52062472882c9 z33 (by decide +kernel)) ball_nil)) (by decide +kernel)
abbrev a10:List Nat:=[7,56,448,585,1170,2340]
lemma z132 : V 4095 916 a10 8 := pz 916 3179 34359738367 8521760 9054305 [(4088,7),(4039,7),(3647,6),(2925,6)] (by decide +kernel) (bc (trC 0x1410c21032c4245286207208 z30 (by decide +kernel)) (bc (trC 0x412842452c61c7 z30 (by decide +kernel)) (bc (trC 0x2812c22432c42452862472882c9 z25 (by decide +kernel)) (bc (trC 0xc11420c31852062472c8 z6 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z133 : V 4095 2964 a9 6 := pz 2964 1131 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z134 : V 4095 2964 a0 7 := pz 2964 1131 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z135 : V 4095 2964 a1 8 := pz 2964 1131 68719476735 8521760 9054369 [(4088,7),(4039,6),(3647,6),(1755,6)] (by decide +kernel) (bc (trC 0xc11421031842051c62472c8289 z38 (by decide +kernel)) (bc (trC 0x1841c52062472882c9 z36 (by decide +kernel)) (bc (trC 0x2472882c9 z31 (by decide +kernel)) (bc (trC 0xc31041851c6247288 z5 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z136 : V 4095 3988 a2 5 := pz 3988 107 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z137 : V 4095 3988 a1 7 := pz 3988 107 34359738367 8521760 9054370 [(4088,5),(4039,5),(2925,5),(1755,5)] (by decide +kernel) (bc (trC 0xc11421031842051c62472c8289 z41 (by decide +kernel)) (bc (trC 0x1841c52062472882c9 z41 (by decide +kernel)) (bc (trC 0xc11420c31852062472c8 z7 (by decide +kernel)) (bc (trC 0xc31041851c6247288 z7 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z138 : V 4095 3988 a10 6 := pz 3988 107 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z139 : V 4095 596 a9 8 := pz 596 3499 4294967295 32 32 [(511,8)] (by decide +kernel) (bc (trC 0x0 z24 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z140 : V 4095 2644 a9 8 := pz 2644 1451 34359738367 32 32 [(511,8)] (by decide +kernel) (bc (trC 0x0 z24 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z141 : V 4095 2644 a0 8 := pz 2644 1451 34359738367 32 32 [(511,8)] (by decide +kernel) (bc (trC 0xc1142103208 z24 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z142 : V 4095 2644 a1 7 := pz 2644 1451 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z143 : V 4095 3668 a1 8 := pz 3668 427 68719476735 8521760 9054370 [(4088,6),(4039,6),(2925,6),(1755,6)] (by decide +kernel) (bc (trC 0xc11421031842051c62472c8289 z47 (by decide +kernel)) (bc (trC 0x1841c52062472882c9 z47 (by decide +kernel)) (bc (trC 0xc11420c31852062472c8 z9 (by decide +kernel)) (bc (trC 0xc31041851c6247288 z9 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z144 : V 4095 3668 a10 7 := pz 3668 427 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z145 : V 4095 1876 a9 8 := pz 1876 2219 68719476735 8521760 9054306 [(4039,6),(3647,7),(511,6),(2925,6)] (by decide +kernel) (bc (trC 0x1841c52062472882c9 z48 (by decide +kernel)) (bc (trC 0xc11421032472c8289 z29 (by decide +kernel)) (bc (trC 0x0 z27 (by decide +kernel)) (bc (trC 0xc11420c32452c6208 z8 (by decide +kernel)) ball_nil)))) (by decide +kernel)
abbrev a11:List Nat:=[56,448,3584,585,1170,2340]
lemma z146 : V 4095 1876 a11 7 := pz 1876 2219 68719476735 32 32 [(3647,7)] (by decide +kernel) (bc (trC 0xc11421032472c8289 z30 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z147 : V 4095 1876 a2 8 := pz 1876 2219 68719476735 133152 141409 [(4088,7),(4039,7),(511,6)] (by decide +kernel) (bc (trC 0xc11421032442c5286208 z50 (by decide +kernel)) (bc (trC 0x1841c52062472882c9 z49 (by decide +kernel)) (bc (trC 0x0 z31 (by decide +kernel)) ball_nil))) (by decide +kernel)
abbrev a12:List Nat:=[7,56,3584,585,1170,2340]
lemma z148 : V 4095 1876 a12 7 := pz 1876 2219 68719476735 32 32 [(4088,7)] (by decide +kernel) (bc (trC 0x1410c21032c4245286207208 z39 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a13:List Nat:=[7,56,448,3584,1170,2340]
lemma z149 : V 4095 1876 a13 7 := pz 1876 2219 68719476735 8521760 8788065 [(4088,6),(4039,6),(3647,6),(511,6)] (by decide +kernel) (bc (trC 0xc11421032442c5286208 z51 (by decide +kernel)) (bc (trC 0x1841c52062472882c9 z51 (by decide +kernel)) (bc (trC 0xc11421032472c8289 z32 (by decide +kernel)) (bc (trC 0x0 z32 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z150 : V 4095 3924 a11 6 := pz 3924 171 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z151 : V 4095 3924 a12 6 := pz 3924 171 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z152 : V 4095 3924 a10 6 := pz 3924 171 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z153 : V 4095 948 a1 8 := pz 948 3147 68719476735 32 32 [(3647,8)] (by decide +kernel) (bc (trC 0x2472882c9 z34 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z154 : V 4095 2676 a9 7 := pz 2676 1419 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z155 : V 4095 2676 a0 8 := pz 2676 1419 68719476735 32 32 [(4088,8)] (by decide +kernel) (bc (trC 0xc11021431841c52062472882c9 z53 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z156 : V 4095 1652 a2 8 := pz 1652 2443 68719476735 32 32 [(511,8)] (by decide +kernel) (bc (trC 0x0 z34 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z157 : V 4095 1652 a1 7 := pz 1652 2443 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z158 : V 4095 1652 a13 7 := pz 1652 2443 68719476735 32 32 [(4088,7)] (by decide +kernel) (bc (trC 0xc11421031842051c62472c8289 z56 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z159 : V 4095 3700 a2 8 := pz 3700 395 34359738367 32 32 [(511,8)] (by decide +kernel) (bc (trC 0x0 z34 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z160 : V 4095 3700 a1 8 := pz 3700 395 34359738367 8521760 9054370 [(4088,6),(4039,6),(2925,6),(1755,6)] (by decide +kernel) (bc (trC 0xc11021431841c52062472882c9 z57 (by decide +kernel)) (bc (trC 0x1841c52062472882c9 z47 (by decide +kernel)) (bc (trC 0x820c31441852062472c8 z13 (by decide +kernel)) (bc (trC 0xc31041851c6247288 z9 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z161 : V 4095 3700 a13 7 := pz 3700 395 34359738367 32 32 [(511,7)] (by decide +kernel) (bc (trC 0x0 z35 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z162 : V 4095 1908 [7,448,3584,585,1170,2340] 6 := pz 1908 2187 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z163 : V 4095 1908 a2 8 := pz 1908 2187 34359738367 32 32 [(4088,8)] (by decide +kernel) (bc (trC 0xc11021431841c52062472882c9 z59 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z164 : V 4095 1908 a1 8 := pz 1908 2187 34359738367 32 32 [(4088,8)] (by decide +kernel) (bc (trC 0xc11421032442c5286208 z59 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z165 : V 4095 1908 a10 8 := pz 1908 2187 34359738367 545392672 579475554 [(4088,6),(4039,7),(3647,7),(3510,6),(2925,6)] (by decide +kernel) (bc (trC 0x2c1242283144145207208 z58 (by decide +kernel)) (bc (trC 0x411c41852062872482c9 z39 (by decide +kernel)) (bc (trC 0x2472882c9 z39 (by decide +kernel)) (bc (trC 0x410821c32042852c62872c8 z12 (by decide +kernel)) (bc (trC 0x820c31442452c6208 z12 (by decide +kernel)) ball_nil))))) (by decide +kernel)
lemma z166 : V 4095 1908 a13 6 := pz 1908 2187 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z167 : V 4095 1780 [7,448,3584,585,1170,2340] 6 := pz 1780 2315 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z168 : V 4095 1780 a2 6 := pz 1780 2315 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z169 : V 4095 3828 [7,448,3584,585,1170,2340] 6 := pz 3828 267 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z170 : V 4095 3828 a12 7 := pz 3828 267 4294967295 32 32 [(511,7)] (by decide +kernel) (bc (trC 0x0 z39 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z171 : V 4095 3828 a10 6 := pz 3828 267 4294967295 32 33 [(4039,5)] (by decide +kernel) (bc (trC 0x1841c52062472882c9 z52 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z172 : V 4095 1612 a9 7 := pz 1612 2483 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z173 : V 4095 1868 a9 8 := pz 1868 2227 68719476735 133152 141410 [(4039,6),(3647,7),(2925,6)] (by decide +kernel) (bc (trC 0x1841c52062472882c9 z48 (by decide +kernel)) (bc (trC 0x2472882c9 z43 (by decide +kernel)) (bc (trC 0x820c31442452c6208 z14 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z174 : V 4095 1868 a0 6 := pz 1868 2227 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z175 : V 4095 1868 a2 7 := pz 1868 2227 68719476735 32 33 [(511,6)] (by decide +kernel) (bc (trC 0x0 z42 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z176 : V 4095 1868 a1 7 := pz 1868 2227 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z177 : V 4095 3788 a13 6 := pz 3788 307 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z178 : V 4095 1772 a2 6 := pz 1772 2323 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z179 : V 4095 3820 a2 7 := pz 3820 275 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z180 : V 4095 3820 a13 6 := pz 3820 275 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z181 : V 4095 1708 a3 7 := pz 1708 2387 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z182 : V 4095 428 a3 8 := pz 428 3667 34359738367 32 32 [(1911,8)] (by decide +kernel) (bc (trC 0x104145186207248289 z24 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z183 : V 4095 428 a8 8 := pz 428 3667 34359738367 545392672 579213474 [(4080,6),(3855,6),(3549,7),(3003,7),(1911,6)] (by decide +kernel) (bc (trC 0x1011821431c42052862472c8 z11 (by decide +kernel)) (bc (trC 0x2052462872c8 z11 (by decide +kernel)) (bc (trC 0x1011821c31041c51c62072882c9 z35 (by decide +kernel)) (bc (trC 0xc31041451c62072482c9 z35 (by decide +kernel)) (bc (trC 0x104145186207248289 z26 (by decide +kernel)) ball_nil))))) (by decide +kernel)
lemma z184 : V 4095 2476 a3 8 := pz 2476 1619 68719476735 32 32 [(1911,8)] (by decide +kernel) (bc (trC 0x104145186207248289 z24 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z185 : V 4095 1452 a6 7 := pz 1452 2643 68719476735 8521760 8788065 [(3822,6),(3549,6),(3003,6),(1911,6)] (by decide +kernel) (bc (trC 0x2412c22832c42c5286287289 z37 (by decide +kernel)) (bc (trC 0x1011821c31041c51c62072882c9 z37 (by decide +kernel)) (bc (trC 0x410c32442052c62c7208 z28 (by decide +kernel)) (bc (trC 0x104145186207248289 z28 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z186 : V 4095 1452 a8 7 := pz 1452 2643 68719476735 32 32 [(3003,7)] (by decide +kernel) (bc (trC 0xc31041451c62072482c9 z35 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z187 : V 4095 3500 a3 6 := pz 3500 595 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z188 : V 4095 3500 a7 7 := pz 3500 595 34359738367 32 32 [(1911,7)] (by decide +kernel) (bc (trC 0x104145186207248289 z30 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z189 : V 4095 1964 a3 7 := pz 1964 2131 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z190 : V 4095 1964 a6 6 := pz 1964 2131 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a14:List Nat:=[15,240,273,546,1092,2184]
lemma z191 : V 4095 1964 a14 8 := pz 1964 2131 34359738367 133152 137314 [(3822,6),(3549,7),(3003,7)] (by decide +kernel) (bc (trC 0x2c12422832452861c7288289 z58 (by decide +kernel)) (bc (trC 0x1011821c31041c51c62072882c9 z39 (by decide +kernel)) (bc (trC 0xc31041451c62072482c9 z39 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z192 : V 4095 1964 a8 7 := pz 1964 2131 34359738367 2080 2145 [(3549,6),(3003,6)] (by decide +kernel) (bc (trC 0x1011821c31041c51c62072882c9 z40 (by decide +kernel)) (bc (trC 0xc31041451c62072482c9 z40 (by decide +kernel)) ball_nil)) (by decide +kernel)
lemma z193 : V 4095 492 a4 8 := pz 492 3603 68719476735 32 32 [(1911,8)] (by decide +kernel) (bc (trC 0x104145186207248289 z34 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z194 : V 4095 492 a8 7 := pz 492 3603 68719476735 32 32 [(1911,7)] (by decide +kernel) (bc (trC 0x104145186207248289 z35 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z195 : V 4095 2540 a4 8 := pz 2540 1555 34359738367 32 32 [(1911,8)] (by decide +kernel) (bc (trC 0x104145186207248289 z34 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z196 : V 4095 3052 a4 7 := pz 3052 1043 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z197 : V 4095 3052 a8 6 := pz 3052 1043 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z198 : V 4095 2332 a3 8 := pz 2332 1763 34359738367 32 32 [(3549,8)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c9 z53 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z199 : V 4095 796 a3 7 := pz 796 3299 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z200 : V 4095 2844 a5 8 := pz 2844 1251 68719476735 133152 141410 [(255,6),(3549,7),(3003,6)] (by decide +kernel) (bc (trC 0x0 z10 (by decide +kernel)) (bc (trC 0x820c31041851c62072882c9 z54 (by decide +kernel)) (bc (trC 0xc31041451c62072482c9 z46 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z201 : V 4095 2844 a8 7 := pz 2844 1251 68719476735 32 32 [(3549,7)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c9 z56 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z202 : V 4095 1436 a5 8 := pz 1436 2659 68719476735 32 32 [(3549,8)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c9 z59 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z203 : V 4095 924 a3 8 := pz 924 3171 68719476735 32 32 [(3549,8)] (by decide +kernel) (bc (trC 0x820c32042852c6287288289 z53 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z204 : V 4095 924 a5 8 := pz 924 3171 68719476735 133152 141409 [(3549,7),(3003,7),(1911,6)] (by decide +kernel) (bc (trC 0x820c32042852c6287288289 z55 (by decide +kernel)) (bc (trC 0xc31041451c62072482c9 z49 (by decide +kernel)) (bc (trC 0x104145186207248289 z44 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z205 : V 4095 924 a8 7 := pz 924 3171 68719476735 32 32 [(3549,7)] (by decide +kernel) (bc (trC 0x820c32042852c6287288289 z56 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z206 : V 4095 2972 a8 6 := pz 2972 1123 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z207 : V 4095 1948 a5 8 := pz 1948 2147 34359738367 32 32 [(3549,8)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c9 z59 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z208 : V 4095 1948 a4 8 := pz 1948 2147 34359738367 32 32 [(3549,8)] (by decide +kernel) (bc (trC 0xc22042c52862c72c9 z59 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z209 : V 4095 1948 a8 6 := pz 1948 2147 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z210 : V 4095 988 a4 7 := pz 988 3107 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z211 : V 4095 988 a8 6 := pz 988 3107 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z212 : V 4095 3036 a8 6 := pz 3036 1059 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z213 : V 4095 2876 a5 6 := pz 2876 1219 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z214 : V 4095 1980 a7 6 := pz 1980 2115 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z215 : V 4095 2678 a2 7 := pz 2678 1417 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z216 : V 4095 2678 a13 7 := pz 2678 1417 34359738367 32 32 [(4039,7)] (by decide +kernel) (bc (trC 0x1841c52062472882c9 z56 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z217 : V 4095 1910 a2 8 := pz 1910 2185 4294967295 32 32 [(4039,8)] (by decide +kernel) (bc (trC 0x1841c52062472882c9 z59 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z218 : V 4095 2638 a9 8 := pz 2638 1457 68719476735 32 32 [(3647,8)] (by decide +kernel) (bc (trC 0x2472882c9 z53 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z219 : V 4095 1870 a2 8 := pz 1870 2225 34359738367 32 32 [(4039,8)] (by decide +kernel) (bc (trC 0x1841c52062472882c9 z59 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z220 : V 4095 1870 a13 8 := pz 1870 2225 34359738367 133152 137314 [(4039,6),(3647,7),(511,7)] (by decide +kernel) (bc (trC 0x1841c52062472882c9 z60 (by decide +kernel)) (bc (trC 0x821452472c8289 z56 (by decide +kernel)) (bc (trC 0x0 z56 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z221 : V 4095 3918 a0 7 := pz 3918 177 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z222 : V 4095 3918 a1 7 := pz 3918 177 4294967295 2080 2146 [(2925,5),(1755,6)] (by decide +kernel) (bc (trC 0x820c31442452c6208 z16 (by decide +kernel)) (bc (trC 0xc31041851c6247288 z15 (by decide +kernel)) ball_nil)) (by decide +kernel)
lemma z223 : V 4095 3918 a13 7 := pz 3918 177 4294967295 2080 2208 [(511,7),(2925,5)] (by decide +kernel) (bc (trC 0x0 z56 (by decide +kernel)) (bc (trC 0x820c31441852062472c8 z17 (by decide +kernel)) ball_nil)) (by decide +kernel)
lemma z224 : V 4095 1902 a1 8 := pz 1902 2193 4294967295 32 32 [(3647,8)] (by decide +kernel) (bc (trC 0x822442c52862472882c9 z59 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z225 : V 4095 1902 a13 6 := pz 1902 2193 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z226 : V 4095 3822 a0 8 := pz 3822 273 134217727 32 32 [(511,8)] (by decide +kernel) (bc (trC 0x0 z59 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z227 : V 4095 3822 a1 7 := pz 3822 273 134217727 32 34 [(1755,5)] (by decide +kernel) (bc (trC 0xc3104245286 z16 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z228 : V 4095 3358 a5 7 := pz 3358 737 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z229 : V 4095 3358 a8 7 := pz 3358 737 34359738367 32 32 [(1911,7)] (by decide +kernel) (bc (trC 0x104145186207248289 z56 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z230 : V 4095 1438 a5 8 := pz 1438 2657 34359738367 32 32 [(3549,8)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c9 z59 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z231 : V 4095 1438 a8 8 := pz 1438 2657 34359738367 8521760 8788130 [(3855,6),(3549,6),(3003,7),(1911,7)] (by decide +kernel) (bc (trC 0xc32052462c7288 z18 (by decide +kernel)) (bc (trC 0x820c31041851c62072882c9 z60 (by decide +kernel)) (bc (trC 0xc32042452c62472c82c9 z56 (by decide +kernel)) (bc (trC 0x104145186207248289 z56 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z232 : V 4095 3486 a4 7 := pz 3486 609 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z233 : V 4095 1950 a5 8 := pz 1950 2145 4294967295 32 32 [(3003,8)] (by decide +kernel) (bc (trC 0xc31041451c62072482c9 z59 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z234 : V 4095 1950 a4 8 := pz 1950 2145 4294967295 32 32 [(3003,8)] (by decide +kernel) (bc (trC 0xc20c32042c52462c7249 z59 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z235 : V 4095 3038 a6 6 := pz 3038 1057 134217727 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z236 : V 4095 3038 a5 8 := pz 3038 1057 134217727 32 32 [(1911,8)] (by decide +kernel) (bc (trC 0x104145186207248289 z59 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z237 : V 4095 1897 a1 6 := pz 1897 2198 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z238 : V 4095 3817 a0 6 := pz 3817 278 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z239 : V 4095 1937 a4 6 := pz 1937 2158 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z240 : V 4095 3025 a5 7 := pz 3025 1070 34359738367 32 33 [(1911,6)] (by decide +kernel) (bc (trC 0x104145186207248289 z61 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z241 : V 4095 3025 a8 6 := pz 3025 1070 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z242 : V 4095 857 a3 8 := pz 857 3238 68719476735 8521760 9054370 [(3855,6),(255,6),(3549,6),(3003,6)] (by decide +kernel) (bc (trC 0x822052862472c8 z19 (by decide +kernel)) (bc (trC 0x0 z19 (by decide +kernel)) (bc (trC 0x2012822c32042c52062c72c82c9 z61 (by decide +kernel)) (bc (trC 0x1011421c31041452072482c9 z61 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z243 : V 4095 857 a8 7 := pz 857 3238 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z244 : V 4095 2905 a5 8 := pz 2905 1190 34359738367 8521760 9054370 [(4080,6),(255,6),(3549,6),(1911,6)] (by decide +kernel) (bc (trC 0x1011421c31842052462c7288 z20 (by decide +kernel)) (bc (trC 0x1011421c3184 z19 (by decide +kernel)) (bc (trC 0x820c32042852c6287288289 z64 (by decide +kernel)) (bc (trC 0x104145186207248289 z61 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z245 : V 4095 2905 a4 7 := pz 2905 1190 34359738367 2080 2146 [(3549,5),(1911,6)] (by decide +kernel) (bc (trC 0x2012822c32042c52062c72c82c9 z63 (by decide +kernel)) (bc (trC 0x82204285246287288249 z61 (by decide +kernel)) ball_nil)) (by decide +kernel)
lemma z246 : V 4095 2905 a8 6 := pz 2905 1190 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z247 : V 4095 2009 a3 7 := pz 2009 2086 4294967295 133152 141409 [(3855,6),(3549,6),(1911,5)] (by decide +kernel) (bc (trC 0x2052462872c8 z20 (by decide +kernel)) (bc (trC 0x820c32042852c6287288289 z65 (by decide +kernel)) (bc (trC 0x104145186207248289 z62 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z248 : V 4095 2009 a4 7 := pz 2009 2086 4294967295 2080 2146 [(4080,5),(3855,6)] (by decide +kernel) (bc (trC 0x2012c22432841c61c7 z22 (by decide +kernel)) (bc (trC 0x2052462872c8 z21 (by decide +kernel)) ball_nil)) (by decide +kernel)
lemma z249 : V 4095 3821 a2 6 := pz 3821 274 134217727 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z250 : V 4095 1981 a3 7 := pz 1981 2114 134217727 32 34 [(255,5)] (by decide +kernel) (bc (trC 0x0 z22 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a15:List Nat:=[56,448,3584,28672,9362,18724]
lemma z251 : V 32767 15232 a15 7 := pz 15232 17535 18014398509481983 32 31 [(32711,8)] (by decide +kernel) (bc (trC 0x1841c52062472882c930a34b38c z86 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z252 : V 32767 27936 a15 5 := pz 27936 4831 18014398509481983 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z253 : V 32767 7328 a15 8 := pz 7328 25439 1125899906842623 133152 137313 [(32711,7),(32319,7),(29183,7)] (by decide +kernel) (bc (trC 0x821842051c62472c828930a38b34c z75 (by decide +kernel)) (bc (trC 0x2472882c930a34b38c z75 (by decide +kernel)) (bc (trC 0x30a34b38c z72 (by decide +kernel)) ball_nil))) (by decide +kernel)
abbrev a16:List Nat:=[7,56,448,3584,4681,9362,18724]
lemma z254 : V 32767 7328 a16 9 := pz 7328 25439 1125899906842623 32 32 [(32760,9)] (by decide +kernel) (bc (trC 0xc11021431841c52062472882c930a34b38c z132 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z255 : V 32767 21152 a15 8 := pz 21152 11615 1125899906842623 133152 137313 [(32711,7),(32319,7),(4095,7)] (by decide +kernel) (bc (trC 0x821842051c62472c828930a38b34c z82 (by decide +kernel)) (bc (trC 0x2472882c930a34b38c z81 (by decide +kernel)) (bc (trC 0x0 z72 (by decide +kernel)) ball_nil))) (by decide +kernel)
abbrev a17:List Nat:=[7,56,448,3584,9362,18724]
lemma z256 : V 32767 21152 a17 8 := pz 21152 11615 1125899906842623 32 32 [(32760,8)] (by decide +kernel) (bc (trC 0xc11021431841c52062472882c930a34b38c z142 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z257 : V 32767 15264 a17 9 := pz 15264 17503 72057594037927935 32 32 [(32711,9)] (by decide +kernel) (bc (trC 0x821842051c63073883492cb z88 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z258 : V 32767 15264 a16 9 := pz 15264 17503 72057594037927935 32 32 [(32760,9)] (by decide +kernel) (bc (trC 0xc11021431841c52062472882c930a34b38c z165 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z259 : V 32767 14960 a15 9 := pz 14960 17807 72057594037927935 8521760 8788066 [(32711,7),(32319,8),(29183,8),(4095,8)] (by decide +kernel) (bc (trC 0x1841c52062472882c930a34b38c z90 (by decide +kernel)) (bc (trC 0x2472882c930a34b38c z86 (by decide +kernel)) (bc (trC 0x8214520830a38b34c z84 (by decide +kernel)) (bc (trC 0x0 z84 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z260 : V 32767 30576 [7,448,3584,28672,4681,9362,18724] 7 := pz 30576 2191 18014398509481983 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z261 : V 32767 23296 [992,31744,2114,4228,8456,16912] 5 := pz 23296 9471 1125899906842623 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z262 : V 32767 27520 [992,31744,2114,4228,8456,16912] 5 := pz 27520 5247 18014398509481983 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z263 : V 32767 6928 [31,992,2114,4228,8456,16912] 7 := pz 6928 25839 1125899906842623 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a18:List Nat:=[31,31744,2114,4228,8456,16912]
lemma z264 : V 32767 10640 a18 8 := pz 10640 22127 1125899906842623 133152 137313 [(30653,7),(24311,7),(15855,7)] (by decide +kernel) (bc (trC 0x28130238334428538628734838934a34b38c z97 (by decide +kernel)) (bc (trC 0x1411822431c41451862482892ca38b30c z95 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c z93 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z265 : V 32767 27024 [992,31744,2114,4228,8456,16912] 7 := pz 27024 5743 18014398509481983 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z266 : V 32767 27024 a18 8 := pz 27024 5743 18014398509481983 32 32 [(30653,8)] (by decide +kernel) (bc (trC 0x820c310428530634738830938a30b38c z104 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a19:List Nat:=[31,992,2114,4228,8456,16912]
lemma z267 : V 32767 27024 a19 8 := pz 27024 5743 18014398509481983 8521760 8788065 [(30653,7),(28539,7),(24311,7),(15855,7)] (by decide +kernel) (bc (trC 0x820c310428530634738830938a30b38c z103 (by decide +kernel)) (bc (trC 0xc31041451862072482892ca34b38c z99 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c z97 (by decide +kernel)) (bc (trC 0x822853062c734830934a2cb30c z93 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z268 : V 32767 31120 [992,31744,2114,4228,8456,16912] 7 := pz 31120 1647 72057594037927935 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z269 : V 32767 31632 [992,31744,2114,4228,8456,16912] 5 := pz 31632 1135 72057594037927935 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z270 : V 32767 27288 a18 7 := pz 27288 5479 72057594037927935 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a20:List Nat:=[992,31744,2114,4228,8456,16912]
lemma z271 : V 32767 15000 a20 8 := pz 15000 17767 72057594037927935 32 32 [(30653,8)] (by decide +kernel) (bc (trC 0x820c31041451c620724828930a34b38c z181 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a21:List Nat:=[31,992,31744,2114,4228,8456,16912]
lemma z272 : V 32767 1688 a21 9 := pz 1688 31079 1125899906842623 32 32 [(30653,9)] (by decide +kernel) (bc (trC 0x820c31041451c620724828930a34b38c z183 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z273 : V 32767 7064 a20 7 := pz 7064 25703 72057594037927935 32 32 [(15855,7)] (by decide +kernel) (bc (trC 0x1451861c72082892ca30b34c z102 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z274 : V 32767 7064 a19 8 := pz 7064 25703 72057594037927935 32 32 [(15855,8)] (by decide +kernel) (bc (trC 0x1451861c72082892ca30b34c z104 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z275 : V 32767 23448 a20 7 := pz 23448 9319 72057594037927935 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z276 : V 32767 15064 a20 8 := pz 15064 17703 72057594037927935 32 32 [(28539,8)] (by decide +kernel) (bc (trC 0xc31041451862072482892ca34b38c z181 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z277 : V 32767 1752 a21 9 := pz 1752 31015 18014398509481983 32 32 [(28539,9)] (by decide +kernel) (bc (trC 0xc31041451862072482892ca34b38c z183 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z278 : V 32767 5848 a21 9 := pz 5848 26919 72057594037927935 32 32 [(28539,9)] (by decide +kernel) (bc (trC 0xc31041451862072482892ca34b38c z183 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z279 : V 32767 22232 a18 9 := pz 22232 10535 72057594037927935 32 32 [(15855,9)] (by decide +kernel) (bc (trC 0x1451861c72082892ca30b34c z110 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z280 : V 32767 21560 a18 9 := pz 21560 11207 18014398509481983 32 32 [(30653,9)] (by decide +kernel) (bc (trC 0x820c31041451c620724828930a34b38c z200 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev c281q:ℕ:=72057594037927935
abbrev c281f (k : ℕ) (s : St) : Bool := !vetoF (fun _ _ => false) 32767 19640 13127 c281q 8521760 k s.ls s.pz s.ws
abbrev c281L : List St := (((mkInpwA 32767 19640 [(30653,8),(28539,8),(24311,7),(15855,8)] a21).sublists.filter (okRoot c281q 8521760 8792161 9)).map (fun l => (⟨0, Nat.sub 8792161 (sumC l), l⟩ : St)))
lemma c281h1 : ((c281L.take 3)).all (c281f 9) = true := by decide +kernel
lemma c281h2 : ((c281L.drop 3)).all (c281f 9) = true := by decide +kernel
lemma c281h3 : (c281L).all (c281f 9) = true := (all_first c281L (c281f 9) 3 c281h1 c281h2)
lemma z281 : V 32767 19640 a21 9 := pz 19640 13127 72057594037927935 8521760 8792161 [(30653,8),(28539,8),(24311,7),(15855,8)] (by decide +kernel) (bc (trC 0x820c310428530634738830938a30b38c z205 (by decide +kernel)) (bc (trC 0xc31041451862072482892ca34b38c z201 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c z124 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c z123 (by decide +kernel)) ball_nil)))) c281h3
lemma z282 : V 32767 7332 a16 9 := pz 7332 25435 18014398509481983 32 32 [(32711,9)] (by decide +kernel) (bc (trC 0x1841c52062472882c930a34b38c z132 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a22:List Nat:=[7,448,3584,28672,4681,9362,18724]
lemma z283 : V 32767 21396 a22 9 := pz 21396 11371 72057594037927935 32 32 [(32319,9)] (by decide +kernel) (bc (trC 0x412842452c6347308389 z132 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z284 : V 32767 29588 a17 9 := pz 29588 3179 72057594037927935 32 32 [(32319,9)] (by decide +kernel) (bc (trC 0x2472882c930a34b38c z143 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z285 : V 32767 29588 a16 8 := pz 29588 3179 72057594037927935 32 32 [(32319,8)] (by decide +kernel) (bc (trC 0x2472882c930a34b38c z144 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z286 : V 32767 15252 a15 9 := pz 15252 17515 72057594037927935 32 32 [(32319,9)] (by decide +kernel) (bc (trC 0x2472882c930a34b38c z145 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a23:List Nat:=[7,56,448,28672,9362,18724]
lemma z287 : V 32767 15252 a23 10 := pz 15252 17515 72057594037927935 545392672 595990625 [(32760,9),(32711,9),(32319,9),(4095,9),(14043,7)] (by decide +kernel) (bc (trC 0xc11421031842051c63073883492cb z164 (by decide +kernel)) (bc (trC 0x1841c52062472882c930a34b38c z163 (by decide +kernel)) (bc (trC 0x2472882c930a34b38c z147 (by decide +kernel)) (bc (trC 0x0 z135 (by decide +kernel)) (bc (trC 0xc31041851c624728830934a z66 (by decide +kernel)) ball_nil))))) (by decide +kernel)
abbrev a24:List Nat:=[7,56,448,28672,4681,9362,18724]
lemma z288 : V 32767 15252 a24 9 := pz 15252 17515 72057594037927935 32 32 [(32760,9)] (by decide +kernel) (bc (trC 0xc11421031842051c63073883492cb z165 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a25:List Nat:=[7,56,3584,28672,4681,9362,18724]
lemma z289 : V 32767 30548 a25 8 := pz 30548 2219 18014398509481983 32 32 [(4095,8)] (by decide +kernel) (bc (trC 0x0 z148 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z290 : V 32767 30548 a16 8 := pz 30548 2219 18014398509481983 8521760 8788065 [(32760,7),(32711,7),(32319,7),(29183,7)] (by decide +kernel) (bc (trC 0x1410c21032c424528620720838a30b34c z171 (by decide +kernel)) (bc (trC 0x411c41852062872482c934a30b38c z171 (by decide +kernel)) (bc (trC 0xc11421032472c828930a38b34c z152 (by decide +kernel)) (bc (trC 0x30a34b38c z152 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z291 : V 32767 14964 a17 9 := pz 14964 17803 72057594037927935 32 32 [(32319,9)] (by decide +kernel) (bc (trC 0x2472882c930a34b38c z164 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z292 : V 32767 31348 a17 9 := pz 31348 1419 18014398509481983 32 32 [(29183,9)] (by decide +kernel) (bc (trC 0x30a34b38c z160 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a26:List Nat:=[7,56,448,3584,28672,9362,18724]
lemma z293 : V 32767 30324 a26 8 := pz 30324 2443 18014398509481983 32 32 [(29183,8)] (by decide +kernel) (bc (trC 0x30a34b38c z161 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z294 : V 32767 14196 a22 7 := pz 14196 18571 18014398509481983 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a27:List Nat:=[7,56,448,9362,18724]
lemma z295 : V 32767 14196 a27 8 := pz 14196 18571 18014398509481983 32 31 [(4095,9)] (by decide +kernel) (bc (trC 0x0 z164 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z296 : V 32767 14196 a26 7 := pz 14196 18571 18014398509481983 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z297 : V 32767 30580 a24 9 := pz 30580 2187 1125899906842623 32 32 [(4095,9)] (by decide +kernel) (bc (trC 0x0 z165 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z298 : V 32767 11836 a21 9 := pz 11836 20931 72057594037927935 32 32 [(30653,9)] (by decide +kernel) (bc (trC 0x820c31041451c620724828930a34b38c z231 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a28:List Nat:=[7,56,28672,9362,18724]
lemma z299 : V 32767 15182 a28 8 := pz 15182 17585 18014398509481983 32 31 [(29183,9)] (by decide +kernel) (bc (trC 0x30a34b38c z219 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z300 : V 32767 30542 a17 9 := pz 30542 2225 1125899906842623 133152 137313 [(32711,8),(32319,8),(29183,8)] (by decide +kernel) (bc (trC 0x1841c52062472882c930a34b38c z227 (by decide +kernel)) (bc (trC 0x821452472c828930a38b34c z222 (by decide +kernel)) (bc (trC 0x30a34b38c z222 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z301 : V 32767 32590 a27 7 := pz 32590 177 17592186044415 2080 2146 [(23405,5),(14043,6)] (by decide +kernel) (bc (trC 0x820c31442452c630738830930a z68 (by decide +kernel)) (bc (trC 0xc31041851c624728830934a z67 (by decide +kernel)) ball_nil)) (by decide +kernel)
lemma z302 : V 32767 9790 a21 9 := pz 9790 22977 72057594037927935 32 32 [(28539,9)] (by decide +kernel) (bc (trC 0xc31041451862072482892ca34b38c z231 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z303 : V 32767 7473 a19 9 := pz 7473 25294 72057594037927935 32 32 [(28539,9)] (by decide +kernel) (bc (trC 0x2813423832c42852c62873482c92ca2cb z242 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z304 : V 32767 14129 a19 8 := pz 14129 18638 72057594037927935 32 32 [(30653,8)] (by decide +kernel) (bc (trC 0x820c31041451c620724828930a34b38c z248 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z305 : V 32767 11697 a18 9 := pz 11697 21070 72057594037927935 32 32 [(24311,9)] (by decide +kernel) (bc (trC 0x1411822431c41451862482892ca38b30c z242 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z306 : V 32767 11697 a21 8 := pz 11697 21070 72057594037927935 32 32 [(24311,8)] (by decide +kernel) (bc (trC 0x1041451861c72482892ca30b38c z243 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a29:List Nat:=[240,3840,61440,8738,17476,34952]
lemma z307 : V 65535 44160 a29 6 := pz 44160 21375 36028797018963967 133152 137313 [(65295,5),(56797,5),(48059,5)] (by decide +kernel) (bc (trC 0x2052462872c830934a38b3cc z92 (by decide +kernel)) (bc (trC 0x820c31041851c63073883c93ca z70 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z70 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z308 : V 65535 27776 a29 6 := pz 27776 37759 36028797018963967 2080 2145 [(65295,5),(56797,5)] (by decide +kernel) (bc (trC 0xc32052462c728830934a3cb38c z92 (by decide +kernel)) (bc (trC 0x820c31041851c63073883c93ca z71 (by decide +kernel)) ball_nil)) (by decide +kernel)
abbrev a30:List Nat:=[15,240,3840,8738,17476,34952]
lemma z309 : V 65535 27776 a30 8 := pz 27776 37759 36028797018963967 32 32 [(65520,8)] (by decide +kernel) (bc (trC 0x1011421831c42052462872c830934a38b3cc z104 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z310 : V 65535 60544 a29 6 := pz 60544 4991 1152921504606846975 2080 2210 [(4095,4),(30583,4)] (by decide +kernel) (bc (trC 0x0 z91 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z69 (by decide +kernel)) ball_nil)) (by decide +kernel)
lemma z311 : V 65535 22144 a29 7 := pz 22144 43391 36028797018963967 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z312 : V 65535 13696 a29 8 := pz 13696 51839 36028797018963967 133152 137313 [(65295,7),(56797,7),(48059,7)] (by decide +kernel) (bc (trC 0xc20c32052c62472883093ca34b38c z94 (by decide +kernel)) (bc (trC 0x820c31041851c63073883c93ca z82 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z82 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z313 : V 65535 44224 a29 5 := pz 44224 21311 1152921504606846975 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z314 : V 65535 44224 a30 7 := pz 44224 21311 1152921504606846975 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z315 : V 65535 27328 a29 6 := pz 27328 38207 1152921504606846975 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z316 : V 65535 60096 a29 6 := pz 60096 5439 9223372036854775807 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z317 : V 65535 6848 a29 8 := pz 6848 58687 36028797018963967 133152 137313 [(56797,7),(48059,7),(30583,7)] (by decide +kernel) (bc (trC 0x820c32042852c628728828930a38b3cc z75 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z75 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z72 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z318 : V 65535 39616 a29 8 := pz 39616 25919 1152921504606846975 2080 2145 [(56797,7),(48059,7)] (by decide +kernel) (bc (trC 0x820c32042852c628728828930a38b3cc z78 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z78 (by decide +kernel)) ball_nil)) (by decide +kernel)
abbrev a31:List Nat:=[15,3840,61440,8738,17476,34952]
lemma z319 : V 65535 39616 a31 9 := pz 39616 25919 1152921504606846975 32 32 [(30583,9)] (by decide +kernel) (bc (trC 0x10414518620724828930a34b38c z73 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z320 : V 65535 22976 a29 8 := pz 22976 42559 1152921504606846975 32 32 [(56797,8)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c930a38b3cc z86 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z321 : V 65535 13712 a31 9 := pz 13712 51823 1152921504606846975 32 32 [(65520,9)] (by decide +kernel) (bc (trC 0x1011421831c42052462872c830934a38b3cc z242 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z322 : V 65535 27784 a30 8 := pz 27784 37751 1152921504606846975 32 32 [(65295,8)] (by decide +kernel) (bc (trC 0x2052462872c830934a38b3cc z104 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z323 : V 65535 11336 a30 8 := pz 11336 54199 36028797018963967 133152 137313 [(65520,7),(65295,7),(61695,7)] (by decide +kernel) (bc (trC 0x1011c21431843053c63473882ca2cb z96 (by decide +kernel)) (bc (trC 0x823053863473c828a z96 (by decide +kernel)) (bc (trC 0x3013823c33443053c634738830934a38b3cc z95 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z324 : V 65535 44104 a30 8 := pz 44104 21431 1152921504606846975 32 32 [(65520,8)] (by decide +kernel) (bc (trC 0x1011421c31842052462c728830934a3cb38c z104 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z325 : V 65535 43592 a31 7 := pz 43592 21943 1152921504606846975 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z326 : V 65535 59976 a29 7 := pz 59976 5559 9223372036854775807 32 32 [(61695,7)] (by decide +kernel) (bc (trC 0x30934a38b3cc z98 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z327 : V 65535 59976 a31 8 := pz 59976 5559 9223372036854775807 32 33 [(61695,7)] (by decide +kernel) (bc (trC 0x1011421c318430934a3cb38c z98 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z328 : V 65535 6728 a31 10 := pz 6728 58807 36028797018963967 34905131040 36029479009 [(65520,9),(61695,9),(4095,7),(56797,9),(48059,7),(30583,9)] (by decide +kernel) (bc (trC 0x1011421c31842052462c728830934a3cb38c z106 (by decide +kernel)) (bc (trC 0x1011421c318430934a3cb38c z100 (by decide +kernel)) (bc (trC 0x0 z96 (by decide +kernel)) (bc (trC 0x820c32042852c628728828930a38b3cc z125 (by decide +kernel)) (bc (trC 0x1011421c31041452072482c930a34b3cc z75 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z73 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
abbrev a32:List Nat:=[15,240,61440,8738,17476,34952]
lemma z329 : V 65535 39496 a32 9 := pz 39496 26039 1152921504606846975 32 32 [(30583,9)] (by decide +kernel) (bc (trC 0x8220428524628728824930a38b34c z73 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z330 : V 65535 14920 a30 8 := pz 14920 50615 1152921504606846975 32 32 [(48059,8)] (by decide +kernel) (bc (trC 0x1011421c31041452072482c930a34b3cc z80 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z331 : V 65535 47688 a31 9 := pz 47688 17847 9223372036854775807 545392672 562440353 [(65520,8),(61695,7),(4095,7),(56797,8),(30583,8)] (by decide +kernel) (bc (trC 0x1011421c31842052462c728830934a3cb38c z114 (by decide +kernel)) (bc (trC 0x30934a38b3cc z101 (by decide +kernel)) (bc (trC 0x0 z96 (by decide +kernel)) (bc (trC 0x820c32042852c628728828930a38b3cc z126 (by decide +kernel)) (bc (trC 0x8220428524628728824930a38b34c z74 (by decide +kernel)) ball_nil))))) (by decide +kernel)
lemma z332 : V 65535 61000 a29 7 := pz 61000 4535 18446744073709551615 32 32 [(4095,7)] (by decide +kernel) (bc (trC 0x0 z98 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z333 : V 65535 56904 a29 8 := pz 56904 8631 18446744073709551615 2080 2145 [(4095,7),(30583,7)] (by decide +kernel) (bc (trC 0x0 z98 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z78 (by decide +kernel)) ball_nil)) (by decide +kernel)
lemma z334 : V 65535 56904 a32 8 := pz 56904 8631 18446744073709551615 32 33 [(4095,7)] (by decide +kernel) (bc (trC 0x0 z99 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z335 : V 65535 14664 a30 8 := pz 14664 50871 1152921504606846975 32 32 [(48059,8)] (by decide +kernel) (bc (trC 0x1011421c31041452072482c930a34b3cc z83 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z336 : V 65535 27336 a31 8 := pz 27336 38199 9223372036854775807 32 32 [(65520,8)] (by decide +kernel) (bc (trC 0x1011421831c42052462872c830934a38b3cc z181 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z337 : V 65535 27336 a30 9 := pz 27336 38199 9223372036854775807 133152 137313 [(65520,8),(65295,8),(61695,8)] (by decide +kernel) (bc (trC 0x3013c23433841c61c72ca2cb z181 (by decide +kernel)) (bc (trC 0x822052862472c830938a34b3cc z104 (by decide +kernel)) (bc (trC 0x30934a38b3cc z104 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z338 : V 65535 26312 a29 7 := pz 26312 39223 9223372036854775807 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z339 : V 65535 59080 a29 7 := pz 59080 6455 18446744073709551615 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z340 : V 65535 5832 a32 10 := pz 5832 59703 1152921504606846975 34905131040 37069662305 [(65520,9),(65295,9),(4095,8),(56797,9),(48059,9),(30583,8)] (by decide +kernel) (bc (trC 0x2012c22432841c61c73093ca34b38c z182 (by decide +kernel)) (bc (trC 0x2052462872c830934a38b3cc z107 (by decide +kernel)) (bc (trC 0x0 z104 (by decide +kernel)) (bc (trC 0x2012c228320420528620730a3cb38c z130 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z125 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z76 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
abbrev a33:List Nat:=[240,3840,61440,4369,8738,17476,34952]
lemma z341 : V 65535 22216 a33 9 := pz 22216 43319 9223372036854775807 32 32 [(65295,9)] (by decide +kernel) (bc (trC 0x2052462872c830934a38b3cc z109 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z342 : V 65535 54984 a31 8 := pz 54984 10551 18446744073709551615 133152 141409 [(65520,7),(4095,7),(56797,6)] (by decide +kernel) (bc (trC 0x1011421c31842052462c728830934a3cb38c z187 (by decide +kernel)) (bc (trC 0x0 z103 (by decide +kernel)) (bc (trC 0x820c32042852c628728828930a38b3cc z136 (by decide +kernel)) ball_nil))) (by decide +kernel)
abbrev c343q:ℕ:=18446744073709551615
abbrev c343f (k : ℕ) (s : St) : Bool := !vetoF (fun _ _ => false) 65535 54984 10551 c343q 133152 k s.ls s.pz s.ws
abbrev c343L : List St := (((mkInpwA 65535 54984 [(56797,8),(48059,7),(30583,8)] a30).sublists.filter (okRoot c343q 133152 137377 9)).map (fun l => (⟨0, Nat.sub 137377 (sumC l), l⟩ : St)))
abbrev c343Y1 : List St := (c343L).flatMap (kidsL 65535 c343q 133152 8)
lemma c343h2 : ((c343Y1.take 14)).all (c343f 8) = true := by decide +kernel
lemma c343h3 : ((c343Y1.drop 14)).all (c343f 8) = true := by decide +kernel
lemma c343h4 : (c343Y1).all (c343f 8) = true := (all_first c343Y1 (c343f 8) 14 c343h2 c343h3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c343h5 : (c343L).all (c343f 9) = true :=
  expandV (fun _ _ => false) 65535 54984 10551 c343q 133152 6 (c343L) (by decide +kernel) c343h4
lemma z343 : V 65535 54984 a30 9 := pz 54984 10551 18446744073709551615 133152 137377 [(56797,8),(48059,7),(30583,8)] (by decide +kernel) (bc (trC 0x820c32042852c628728828930a38b3cc z137 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z127 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z79 (by decide +kernel)) ball_nil))) c343h5
lemma z344 : V 65535 46792 a29 8 := pz 46792 18743 18446744073709551615 2080 2145 [(65295,7),(56797,7)] (by decide +kernel) (bc (trC 0x822052862472c830938a34b3cc z111 (by decide +kernel)) (bc (trC 0x820c32042852c628728828930a38b3cc z133 (by decide +kernel)) ball_nil)) (by decide +kernel)
lemma z345 : V 65535 46792 a32 9 := pz 46792 18743 18446744073709551615 8521760 8788065 [(65520,8),(65295,8),(4095,8),(56797,8)] (by decide +kernel) (bc (trC 0x2012c22432841c61c73093ca34b38c z189 (by decide +kernel)) (bc (trC 0x822052862472c830938a34b3cc z112 (by decide +kernel)) (bc (trC 0x0 z104 (by decide +kernel)) (bc (trC 0x820c32042852c628728828930a38b3cc z134 (by decide +kernel)) ball_nil)))) (by decide +kernel)
abbrev a34:List Nat:=[15,240,3840,4369,8738,17476,34952]
lemma z346 : V 65535 46792 a34 9 := pz 46792 18743 18446744073709551615 32 32 [(65520,9)] (by decide +kernel) (bc (trC 0x1011421c31842052462c728830934a3cb38c z191 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z347 : V 65535 30408 a29 9 := pz 30408 35127 18446744073709551615 133152 137377 [(65295,8),(4095,7),(56797,8)] (by decide +kernel) (bc (trC 0x2052462872c830934a38b3cc z114 (by decide +kernel)) (bc (trC 0x0 z102 (by decide +kernel)) (bc (trC 0x2012c228320420528620730a3cb38c z134 (by decide +kernel)) ball_nil))) (by decide +kernel)
abbrev c348q:ℕ:=18446744073709551615
abbrev c348f (k : ℕ) (s : St) : Bool := !vetoF (fun _ _ => false) 65535 30408 35127 c348q 8521760 k s.ls s.pz s.ws
abbrev c348L : List St := (((mkInpwA 65535 30408 [(65520,7),(65295,7),(4095,8),(48059,7)] a32).sublists.filter (okRoot c348q 8521760 9050274 9)).map (fun l => (⟨0, Nat.sub 9050274 (sumC l), l⟩ : St)))
abbrev c348Y1 : List St := (c348L).flatMap (kidsL 65535 c348q 8521760 8)
lemma c348h2 : ((c348Y1.take 19)).all (c348f 8) = true := by decide +kernel
lemma c348h3 : ((c348Y1.drop 19)).all (c348f 8) = true := by decide +kernel
lemma c348h4 : (c348Y1).all (c348f 8) = true := (all_first c348Y1 (c348f 8) 19 c348h2 c348h3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c348h5 : (c348L).all (c348f 9) = true :=
  expandV (fun _ _ => false) 65535 30408 35127 c348q 8521760 6 (c348L) (by decide +kernel) c348h4
lemma z348 : V 65535 30408 a32 9 := pz 30408 35127 18446744073709551615 8521760 9050274 [(65520,7),(65295,7),(4095,8),(48059,7)] (by decide +kernel) (bc (trC 0x2012c22432841c61c73093ca34b38c z187 (by decide +kernel)) (bc (trC 0x2052462872c830934a38b3cc z115 (by decide +kernel)) (bc (trC 0x0 z104 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z128 (by decide +kernel)) ball_nil)))) c348h5
lemma z349 : V 65535 7880 a30 10 := pz 7880 57655 9223372036854775807 34905131040 35995916385 [(65520,9),(65295,9),(61695,9),(56797,9),(48059,9),(30583,9)] (by decide +kernel) (bc (trC 0x1011421831c42052462872c830934a38b3cc z193 (by decide +kernel)) (bc (trC 0x2052462872c830934a38b3cc z116 (by decide +kernel)) (bc (trC 0x30934a38b3cc z105 (by decide +kernel)) (bc (trC 0x820c31041851c62072882c930a38b3cc z153 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z129 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z77 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
lemma z350 : V 65535 22984 a30 9 := pz 22984 42551 9223372036854775807 32 32 [(56797,9)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c930a38b3cc z164 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z351 : V 65535 20840 a31 10 := pz 20840 44695 1152921504606846975 34905131040 35995916385 [(65520,9),(61695,9),(4095,9),(56797,9),(48059,9),(30583,9)] (by decide +kernel) (bc (trC 0x1011c21431842052c62472883093ca34b38c z198 (by decide +kernel)) (bc (trC 0x30934a38b3cc z110 (by decide +kernel)) (bc (trC 0x0 z107 (by decide +kernel)) (bc (trC 0x1011c21831041862072c828930a3cb38c z140 (by decide +kernel)) (bc (trC 0x1011c21431041c62072c824930a3cb34c z139 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z85 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
lemma z352 : V 65535 13672 a29 10 := pz 13672 51863 9223372036854775807 34905131040 37069658209 [(65295,9),(61695,9),(4095,9),(56797,9),(48059,9),(30583,8)] (by decide +kernel) (bc (trC 0x2052462872c830934a38b3cc z122 (by decide +kernel)) (bc (trC 0x8218630938a34b3cc z108 (by decide +kernel)) (bc (trC 0x0 z108 (by decide +kernel)) (bc (trC 0x1011c21831041863073c838938a2cb z141 (by decide +kernel)) (bc (trC 0x1011c21431041c62072c824930a3cb34c z141 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z86 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
lemma z353 : V 65535 13672 a32 9 := pz 13672 51863 9223372036854775807 32 32 [(30583,9)] (by decide +kernel) (bc (trC 0x10414518620724828930a34b38c z88 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z354 : V 65535 62824 a34 8 := pz 62824 2711 9223372036854775807 133152 133217 [(61166,7),(56797,7),(48059,8)] (by decide +kernel) (bc (trC 0x2412c22832c42c528628728934a3cb38c z152 (by decide +kernel)) (bc (trC 0x1011c21831041862072c828930a3cb38c z152 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z144 (by decide +kernel)) ball_nil))) (by decide +kernel)
abbrev a35:List Nat:=[15,240,61440,4369,8738,17476,34952]
lemma z355 : V 65535 48488 a35 8 := pz 48488 17047 9223372036854775807 34905131040 35995916385 [(65520,7),(65295,7),(4095,7),(61166,7),(48059,7),(30583,7)] (by decide +kernel) (bc (trC 0x1011c21431842052c62472883093ca34b38c z214 (by decide +kernel)) (bc (trC 0x410822452862072c834938a30b3cc z118 (by decide +kernel)) (bc (trC 0x0 z113 (by decide +kernel)) (bc (trC 0x410820c32442852c63473883c92ca34b38c z162 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z151 (by decide +kernel)) (bc (trC 0x4124420528628720828934a30b38c z87 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
lemma z356 : V 65535 32104 a29 9 := pz 32104 33431 9223372036854775807 32 32 [(48059,9)] (by decide +kernel) (bc (trC 0xc31041451c62072482c930a34b3cc z145 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z357 : V 65535 32104 a35 8 := pz 32104 33431 9223372036854775807 133152 133217 [(4095,7),(61166,7),(48059,8)] (by decide +kernel) (bc (trC 0x0 z113 (by decide +kernel)) (bc (trC 0x410820c32442852c62c72c82c934a38b3cc z167 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z148 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z358 : V 65535 46568 a32 10 := pz 46568 18967 9223372036854775807 545392672 562436193 [(65520,9),(4095,9),(56797,9),(48059,9),(30583,9)] (by decide +kernel) (bc (trC 0x1011421c31842052462c728830934a3cb38c z233 (by decide +kernel)) (bc (trC 0x0 z117 (by decide +kernel)) (bc (trC 0x820c31041851c63073883c93ca z164 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z159 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z88 (by decide +kernel)) ball_nil))))) (by decide +kernel)
lemma z359 : V 65535 30184 a30 9 := pz 30184 35351 9223372036854775807 8521760 8792161 [(65520,8),(61695,8),(56797,7),(48059,8)] (by decide +kernel) (bc (trC 0x1011c21431842052c62472883093ca34b38c z232 (by decide +kernel)) (bc (trC 0x30934a38b3cc z120 (by decide +kernel)) (bc (trC 0x820c31041851c63073883c93ca z168 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z157 (by decide +kernel)) ball_nil)))) (by decide +kernel)
abbrev a36:List Nat:=[15,3840,61440,4369,8738,17476,34952]
lemma z360 : V 65535 32232 a36 8 := pz 32232 33303 1152921504606846975 34905131040 35995916385 [(65520,7),(61695,7),(4095,7),(56797,7),(48059,7),(30583,7)] (by decide +kernel) (bc (trC 0x1011421c31842052462c728830934a3cb38c z235 (by decide +kernel)) (bc (trC 0x30934a38b3cc z119 (by decide +kernel)) (bc (trC 0x0 z118 (by decide +kernel)) (bc (trC 0x820c31041851c63073883c93ca z169 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z162 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z89 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
lemma z361 : V 65535 30104 a30 9 := pz 30104 35431 18446744073709551615 8521760 8792161 [(65520,8),(61695,8),(56797,7),(48059,8)] (by decide +kernel) (bc (trC 0x2012422c32841c730934a3cb38c z245 (by decide +kernel)) (bc (trC 0x30934a38b3cc z121 (by decide +kernel)) (bc (trC 0x820c31041851c63073883c93ca z178 (by decide +kernel)) (bc (trC 0xc32042452c62472c82c930a34b3cc z176 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z362 : V 65535 27340 a32 8 := pz 27340 38195 18446744073709551615 32 32 [(65295,8)] (by decide +kernel) (bc (trC 0x2012822432c42052462872c830938a34b3cc z181 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z363 : V 65535 5804 a29 10 := pz 5804 59731 9223372036854775807 34905131040 35995920481 [(65295,9),(61695,9),(4095,8),(56797,9),(48059,9),(30583,9)] (by decide +kernel) (bc (trC 0xc32052462c728830934a3cb38c z182 (by decide +kernel)) (bc (trC 0x30934a38b3cc z182 (by decide +kernel)) (bc (trC 0x0 z181 (by decide +kernel)) (bc (trC 0x1011821c32042852c628730a38b3cc z131 (by decide +kernel)) (bc (trC 0xc32042452c62472c82c930a34b3cc z130 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z130 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
lemma z364 : V 65535 63148 a34 8 := pz 63148 2387 1152921504606846975 133152 137313 [(56797,7),(48059,7),(30583,7)] (by decide +kernel) (bc (trC 0x1011821c32042852c628730a38b3cc z138 (by decide +kernel)) (bc (trC 0xc32042452c62472c82c930a34b3cc z138 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z138 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z365 : V 65535 37292 a29 10 := pz 37292 28243 9223372036854775807 34905131040 36012693601 [(65295,9),(61695,9),(4095,9),(56797,9),(48059,8),(30583,9)] (by decide +kernel) (bc (trC 0x2052462872c830934a38b3cc z198 (by decide +kernel)) (bc (trC 0x30934a38b3cc z184 (by decide +kernel)) (bc (trC 0x0 z182 (by decide +kernel)) (bc (trC 0x1011821c31041c51c62072882c930a38b3cc z155 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z154 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z139 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
def t366_1:TreeB:=(.branch 40 (.leaf (56589,7,[3328,4353,17412,53248])) (.branch 80 (.leaf (28791,7,[112,4113,8226,28672])) (.leaf (4095,7,[240,546,2184,3908]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o366_1:treeOK 65535 46508 t366_1=true:=by decide +kernel
def t366:TreeB:=t366_1
lemma o366:treeOK 65535 46508 t366=true:=o366_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z366 : V 65535 46508 a33 9 := prove_submatASVX (Q:=46508) (M:=65535) (A:=a33) (K:=9) (target:=46508) (ngoal:=19027) (m60:=9223372036854775807) (guard:=2233928386592) (binit:=2304829429858) (lanes:=[(65295,7),(61695,8),(4095,8),(61166,7),(56797,7),(48059,7),(30583,8)]) (speedPick (marker5 t366) o366) (by decide +kernel) (bc (trC 0x410c32452062c728834930a3cb38c z190 (by decide +kernel)) (bc (trC 0x1011821431c430938a34b3cc z188 (by decide +kernel)) (bc (trC 0x0 z185 (by decide +kernel)) (bc (trC 0x2412c22832c42c528628728934a3cb38c z167 (by decide +kernel)) (bc (trC 0x1011821c31041c51c63073883c93ca z162 (by decide +kernel)) (bc (trC 0x410c32442052c62c720834a30b3cc z150 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z146 (by decide +kernel)) ball_nil))))))) (by decide +kernel)
abbrev a37:List Nat:=[15,240,3840,61440,8738,17476,34952]
def t367_1:TreeB:=(.branch 80 (.branch 40 (.leaf (39177,5,[2304,2313,34824])) (.leaf (56589,7,[13,3328,17412,34824]))) (.branch 120 (.leaf (3003,7,[11,176,546,2184])) (.leaf (4095,7,[240,546,2184,3908]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o367_1:treeOK 65535 46508 t367_1=true:=by decide +kernel
def t367:TreeB:=t367_1
lemma o367:treeOK 65535 46508 t367=true:=o367_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z367 : V 65535 46508 a37 9 := prove_submatASVX (Q:=46508) (M:=65535) (A:=a37) (K:=9) (target:=46508) (ngoal:=19027) (m60:=9223372036854775807) (guard:=34905131040) (binit:=35996178594) (lanes:=[(65520,7),(65295,7),(4095,8),(56797,7),(48059,8),(30583,8)]) (speedPick (marker5 t367) o367) (by decide +kernel) (bc (trC 0x1011821431c43053863473c828a z211 (by decide +kernel)) (bc (trC 0xc32052462c728830934a3cb38c z209 (by decide +kernel)) (bc (trC 0x0 z186 (by decide +kernel)) (bc (trC 0x1011821c31041c51c63073883c93ca z166 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z161 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z149 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
lemma z368 : V 65535 30124 a37 8 := pz 30124 35411 9223372036854775807 32 32 [(4095,8)] (by decide +kernel) (bc (trC 0x0 z186 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z369 : V 65535 32172 a37 8 := pz 32172 33363 1152921504606846975 133152 137249 [(65295,7),(61695,8),(48059,7)] (by decide +kernel) (bc (trC 0xc32052462c728830934a3cb38c z212 (by decide +kernel)) (bc (trC 0x30934a38b3cc z192 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z166 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z370 : V 65535 45548 a32 10 := pz 45548 19987 9223372036854775807 34905131040 35996178530 [(65520,8),(65295,9),(4095,9),(56797,8),(48059,9),(30583,9)] (by decide +kernel) (bc (trC 0x1011821431c42052862472c830938a34b3cc z228 (by decide +kernel)) (bc (trC 0x2052462872c830934a38b3cc z200 (by decide +kernel)) (bc (trC 0x0 z193 (by decide +kernel)) (bc (trC 0x820c31041851c62072882c930a38b3cc z215 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z159 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z156 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
lemma z371 : V 65535 45548 a37 9 := pz 45548 19987 9223372036854775807 2233928386592 2303738652769 [(65520,8),(65295,8),(61695,7),(4095,8),(56797,8),(48059,8),(30583,8)] (by decide +kernel) (bc (trC 0x1011821431c42052862472c830938a34b3cc z229 (by decide +kernel)) (bc (trC 0x2052462872c830934a38b3cc z201 (by decide +kernel)) (bc (trC 0x30934a38b3cc z197 (by decide +kernel)) (bc (trC 0x0 z194 (by decide +kernel)) (bc (trC 0x820c31041851c62072882c930a38b3cc z216 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z161 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z158 (by decide +kernel)) ball_nil))))))) (by decide +kernel)
lemma z372 : V 65535 31212 a32 10 := pz 31212 34323 1152921504606846975 34905131040 35995916385 [(65520,9),(65295,9),(4095,9),(56797,9),(48059,9),(30583,9)] (by decide +kernel) (bc (trC 0x1011421831c42052462872c830934a38b3cc z233 (by decide +kernel)) (bc (trC 0x2052462872c830934a38b3cc z207 (by decide +kernel)) (bc (trC 0x0 z195 (by decide +kernel)) (bc (trC 0x820c31041851c62072882c930a38b3cc z217 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z163 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z159 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
lemma z373 : V 65535 31212 a30 10 := pz 31212 34323 1152921504606846975 545392672 562440289 [(65520,9),(65295,9),(61695,8),(56797,9),(48059,9)] (by decide +kernel) (bc (trC 0x1011421831c42052462872c830934a38b3cc z234 (by decide +kernel)) (bc (trC 0x2052462872c830934a38b3cc z208 (by decide +kernel)) (bc (trC 0xc31c730934a3cb38c z196 (by decide +kernel)) (bc (trC 0xc21041c51863073c838938a2cb z217 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z164 (by decide +kernel)) ball_nil))))) (by decide +kernel)
lemma z374 : V 65535 31724 a35 8 := pz 31724 33811 36028797018963967 32 32 [(30583,8)] (by decide +kernel) (bc (trC 0x10414518620724828930a34b38c z170 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z375 : V 65535 14620 a29 10 := pz 14620 50915 9223372036854775807 34905131040 37069658273 [(65295,9),(61695,8),(4095,9),(56797,9),(48059,9),(30583,8)] (by decide +kernel) (bc (trC 0x2052462872c830934a38b3cc z203 (by decide +kernel)) (bc (trC 0x30934a38b3cc z199 (by decide +kernel)) (bc (trC 0x0 z198 (by decide +kernel)) (bc (trC 0x820c31041851c63073883c93ca z218 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z173 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z172 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
lemma z376 : V 65535 31004 a37 9 := pz 31004 34531 18446744073709551615 32 32 [(56797,9)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c930a38b3cc z220 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z377 : V 65535 31516 a37 9 := pz 31516 34019 9223372036854775807 32 32 [(56797,9)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c930a38b3cc z220 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z378 : V 65535 64284 a31 9 := pz 64284 1251 1152921504606846975 32 32 [(4095,9)] (by decide +kernel) (bc (trC 0x0 z200 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z379 : V 65535 13724 a31 10 := pz 13724 51811 18446744073709551615 34905131040 38160177249 [(65520,9),(61695,9),(4095,9),(56797,9),(48059,8),(30583,7)] (by decide +kernel) (bc (trC 0x1011421831c42052462872c830934a38b3cc z242 (by decide +kernel)) (bc (trC 0x30934a38b3cc z204 (by decide +kernel)) (bc (trC 0x0 z202 (by decide +kernel)) (bc (trC 0x820c33043853c638738838938a z219 (by decide +kernel)) (bc (trC 0xc32042452c62472c82c930a34b3cc z175 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z174 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
lemma z380 : V 65535 31644 a37 8 := pz 31644 33891 1152921504606846975 545392672 562436193 [(61695,7),(4095,7),(56797,7),(48059,7),(30583,7)] (by decide +kernel) (bc (trC 0x30934a38b3cc z209 (by decide +kernel)) (bc (trC 0x0 z206 (by decide +kernel)) (bc (trC 0x820c31041851c62072882c930a38b3cc z225 (by decide +kernel)) (bc (trC 0xc31041451c63073483c93ca3cb z180 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z177 (by decide +kernel)) ball_nil))))) (by decide +kernel)
lemma z381 : V 65535 46044 a32 9 := pz 46044 19491 1152921504606846975 545392672 562436257 [(65520,8),(65295,7),(4095,8),(56797,8),(48059,8)] (by decide +kernel) (bc (trC 0x2012822c32443053863c73483093ca34b38c z247 (by decide +kernel)) (bc (trC 0x2052462872c830934a38b3cc z213 (by decide +kernel)) (bc (trC 0x0 z210 (by decide +kernel)) (bc (trC 0x820c32042852c63073883c928a30b38c z221 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z179 (by decide +kernel)) ball_nil))))) (by decide +kernel)
lemma z382 : V 65535 46044 a37 8 := pz 46044 19491 1152921504606846975 32 32 [(56797,8)] (by decide +kernel) (bc (trC 0x820c32042852c63073883c928a30b38c z223 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z383 : V 65535 46494 a32 10 := pz 46494 19041 1152921504606846975 545392672 562698337 [(65295,9),(4095,9),(56797,9),(48059,8),(30583,9)] (by decide +kernel) (bc (trC 0xc32052462c728830934a3cb38c z233 (by decide +kernel)) (bc (trC 0xc32052462c7288 z230 (by decide +kernel)) (bc (trC 0x820c31041851c63073883c93ca z224 (by decide +kernel)) (bc (trC 0xc32042452c62472c82c930a34b3cc z221 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z219 (by decide +kernel)) ball_nil))))) (by decide +kernel)
lemma z384 : V 65535 32158 a30 10 := pz 32158 33377 36028797018963967 34905131040 37069658210 [(65520,8),(65295,9),(61695,9),(56797,9),(48059,9),(30583,8)] (by decide +kernel) (bc (trC 0x1011421831c42052462872c830934a38b3cc z248 (by decide +kernel)) (bc (trC 0xc20c33053c63473882ca2cb z236 (by decide +kernel)) (bc (trC 0x30934a38b3cc z234 (by decide +kernel)) (bc (trC 0xc23043c53863c73c93ca2cb z226 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z224 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z222 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
lemma z385 : V 65535 46481 a30 8 := pz 46481 19054 18446744073709551615 32 32 [(65520,8)] (by decide +kernel) (bc (trC 0x1011421831c42052462872c830934a38b3cc z245 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z386 : V 65535 32145 a30 9 := pz 32145 33390 9223372036854775807 545392672 579479649 [(65520,8),(65295,8),(61695,7),(56797,7),(48059,7)] (by decide +kernel) (bc (trC 0x1011421831c42052462872c830934a38b3cc z248 (by decide +kernel)) (bc (trC 0xc20c33053c63473882ca2cb z240 (by decide +kernel)) (bc (trC 0x30934a38b3cc z239 (by decide +kernel)) (bc (trC 0xc23043c53863c73c93ca2cb z238 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z237 (by decide +kernel)) ball_nil))))) (by decide +kernel)
lemma z387 : V 65535 31697 a37 8 := pz 31697 33838 1152921504606846975 133152 137313 [(65295,7),(61695,7),(4095,7)] (by decide +kernel) (bc (trC 0x820c32052862c724830938a3cb34c z241 (by decide +kernel)) (bc (trC 0xc31c730934a3cb38c z241 (by decide +kernel)) (bc (trC 0x0 z241 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z388 : V 65535 13721 a32 9 := pz 13721 51814 18446744073709551615 32 32 [(65295,9)] (by decide +kernel) (bc (trC 0x2012422c32842052462872c830934a3cb38c z242 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z389 : V 65535 15705 a29 9 := pz 15705 49830 9223372036854775807 32 32 [(61695,9)] (by decide +kernel) (bc (trC 0x30934a38b3cc z242 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z390 : V 65535 15705 a30 10 := pz 15705 49830 9223372036854775807 133152 137313 [(65520,9),(65295,9),(61695,9)] (by decide +kernel) (bc (trC 0x1011c21431843053c63473882ca2cb z244 (by decide +kernel)) (bc (trC 0x823053863473c828a z244 (by decide +kernel)) (bc (trC 0x3013823c33443053c634738830934a38b3cc z242 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z391 : V 65535 15705 a37 8 := pz 15705 49830 9223372036854775807 133152 133217 [(65520,7),(65295,7),(61695,8)] (by decide +kernel) (bc (trC 0x1011c21431843053c63473882ca2cb z246 (by decide +kernel)) (bc (trC 0x823053863473c828a z246 (by decide +kernel)) (bc (trC 0x30934a38b3cc z243 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z392 : V 65535 31705 a30 9 := pz 31705 33830 36028797018963967 545392672 579475553 [(65520,8),(65295,8),(61695,8),(56797,7),(48059,7)] (by decide +kernel) (bc (trC 0x3013c23433841c61c72ca2cb z250 (by decide +kernel)) (bc (trC 0x822052862472c830938a34b3cc z248 (by decide +kernel)) (bc (trC 0x30934a38b3cc z248 (by decide +kernel)) (bc (trC 0x820c32042852c63073883c928a30b38c z249 (by decide +kernel)) (bc (trC 0xc31041451c63073483c93ca3cb z249 (by decide +kernel)) ball_nil))))) (by decide +kernel)
abbrev a38:List Nat:=[56,448,3584,28672,229376,74898,149796]
lemma z393 : V 262143 244336 a38 10 := pz 244336 17807 1208925819614629174706175 32 32 [(32767,10)] (by decide +kernel) (bc (trC 0x0 z259 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a39:List Nat:=[7,56,448,3584,74898,149796]
lemma z394 : V 262143 260720 a39 8 := pz 260720 1423 151115727451828646838271 32 32 [(262136,8)] (by decide +kernel) (bc (trC 0xc11021431841c52062472882c930a34b38c3cd40e44f z301 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a40:List Nat:=[4032,258048,8322,16644,33288,66576,133152]
lemma z395 : V 262143 238384 a40 8 := pz 238384 23759 1208925819614629174706175 32 32 [(128991,8)] (by decide +kernel) (bc (trC 0x1861c720824928a30b34c38d3ce40f z265 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a41:List Nat:=[63,258048,8322,16644,33288,66576,133152]
lemma z396 : V 262143 238384 a41 9 := pz 238384 23759 1208925819614629174706175 32 32 [(128991,9)] (by decide +kernel) (bc (trC 0x1861c720824928a30b34c38d3ce40f z266 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z397 : V 262143 192304 a40 8 := pz 192304 69839 1208925819614629174706175 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a42:List Nat:=[63,4032,258048,8322,16644,33288,66576,133152]
lemma z398 : V 262143 152176 a42 10 := pz 152176 109967 151115727451828646838271 32 32 [(253821,10)] (by decide +kernel) (bc (trC 0x820c31041451862072482892ca30b38c3cd40e44f z281 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z399 : V 262143 113268 a39 9 := pz 113268 148875 1208925819614629174706175 32 31 [(32767,10)] (by decide +kernel) (bc (trC 0x0 z291 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a43:List Nat:=[7,56,448,229376,74898,149796]
lemma z400 : V 262143 112500 a43 8 := pz 112500 149643 151115727451828646838271 32 31 [(32767,9)] (by decide +kernel) (bc (trC 0x0 z295 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a44:List Nat:=[7,56,448,3584,28672,74898,149796]
lemma z401 : V 262143 244302 a44 10 := pz 244302 17841 151115727451828646838271 32 32 [(261695,10)] (by decide +kernel) (bc (trC 0x2472882c930a34b38c3cd40e44f z300 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a45:List Nat:=[240,3840,61440,983040,139810,279620,559240]
lemma z402 : V 1048575 437376 a45 7 := pz 437376 611199 2475880078570760549798248447 32 32 [(1048335,7)] (by decide +kernel) (bc (trC 0x2052462872c830934a38b3cc40d44e48f4d0 z315 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z403 : V 1048575 961664 a45 8 := pz 961664 86911 79228162514264337593543950335 34905131040 37086435425 [(1048335,7),(1044735,7),(987135,7),(65535,7),(908765,6),(768955,6)] (by decide +kernel) (bc (trC 0x2052462872c830934a38b3cc40d44e48f4d0 z316 (by decide +kernel)) (bc (trC 0x8218630938a34b3cc40d48e44f4d0 z310 (by decide +kernel)) (bc (trC 0x40d44e48f4d0 z310 (by decide +kernel)) (bc (trC 0x0 z307 (by decide +kernel)) (bc (trC 0x820c31041851c63073883c93ca40d48e4cf z252 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc40d44e4cf z252 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
abbrev a46:List Nat:=[15,240,3840,983040,139810,279620,559240]
lemma z404 : V 1048575 748672 a46 10 := pz 748672 299903 79228162514264337593543950335 32 32 [(1048560,10)] (by decide +kernel) (bc (trC 0x1011421831c42052462872c830934a38b3cc40d44e48f4d0 z345 (by decide +kernel)) ball_nil) (by decide +kernel)
def t405_1:TreeB:=(.branch 200 (.branch 80 (.branch 40 (.leaf (48059,7,[2816,8738,34952,45056,45232])) (.leaf (766139,7,[45056,139298,557192,720896,721072]))) (.branch 120 (.leaf (489216,7,[1792,139776,160256,279552,458752])) (.branch 160 (.leaf (489223,7,[1792,28672,139778,419334,458752])) (.leaf (489223,7,[1792,28672,139778,279556,458752]))))) (.branch 320 (.branch 240 (.leaf (489223,7,[1792,28672,139778,291844,458752])) (.branch 280 (.leaf (489223,7,[1792,28672,279556,419334,458752])) (.leaf (48048,6,[8880,34944,45056,47872])))) (.branch 360 (.leaf (48059,7,[176,8738,34952,45056,47872])) (.branch 400 (.leaf (489223,7,[28672,139778,279556,458752,460544])) (.leaf (489223,7,[1792,28672,30471,139778,279556]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o405_1:treeOK 1048575 218752 t405_1=true:=by decide +kernel
def t405:TreeB:=t405_1
lemma o405:treeOK 1048575 218752 t405=true:=o405_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z405 : V 1048575 218752 a45 10 := prove_submatASVX (Q:=218752) (M:=1048575) (A:=a45) (K:=10) (target:=218752) (ngoal:=829823) (m60:=2475880078570760549798248447) (guard:=2233928386592) (binit:=2372458391649) (lanes:=[(1048335,9),(1044735,9),(987135,8),(65535,8),(908765,9),(768955,9),(489335,8)]) (speedPick (marker5 t405) o405) (by decide +kernel) (bc (trC 0xc20c32052c62472883093ca34b38c40d4ce44f490 z320 (by decide +kernel)) (bc (trC 0x30934a38b3cc40d44e48f4d0 z312 (by decide +kernel)) (bc (trC 0x8218628a40d48e44f4d0 z311 (by decide +kernel)) (bc (trC 0x0 z311 (by decide +kernel)) (bc (trC 0xc22042c52862c72c940a4cb48c3ce z255 (by decide +kernel)) (bc (trC 0xc20c32042c52462c724930a3cb34c40d4ce44f z255 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c40d44e48f z251 (by decide +kernel)) ball_nil))))))) (by decide +kernel)
lemma z406 : V 1048575 961728 a45 7 := pz 961728 86847 633825300114114700748351602687 32 32 [(1044735,7)] (by decide +kernel) (bc (trC 0x30934a38b3cc40d44e48f4d0 z316 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z407 : V 1048575 92864 a45 10 := pz 92864 955711 2475880078570760549798248447 34905131040 35995916385 [(1048335,9),(1044735,9),(987135,9),(908765,9),(768955,9),(489335,9)] (by decide +kernel) (bc (trC 0x820c32052862c724830938a3cb34c40d48e4cf450 z317 (by decide +kernel)) (bc (trC 0xc31c730934a3cb38c40d44e4cf490 z317 (by decide +kernel)) (bc (trC 0x40d44e48f4d0 z317 (by decide +kernel)) (bc (trC 0x820c32042852c63073883c928a30b38c40d48e4cf z253 (by decide +kernel)) (bc (trC 0xc31041451c63073483c93ca3cb40d44e4cf z253 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c40d44e48f z253 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
abbrev a47:List Nat:=[15,3840,61440,983040,139810,279620,559240]
lemma z408 : V 1048575 251280 a47 10 := pz 251280 797295 633825300114114700748351602687 32 32 [(987135,10)] (by decide +kernel) (bc (trC 0x40d44e48f4d0 z321 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a48:List Nat:=[992,31744,1015808,67650,135300,270600,541200]
lemma z409 : V 1048575 881408 a48 7 := pz 881408 167167 79228162514264337593543950335 32 32 [(507375,7)] (by decide +kernel) (bc (trC 0x1451861c72082892ca30b34c3cd40e44f490 z307 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z410 : V 1048575 750336 a48 8 := pz 750336 298239 79228162514264337593543950335 34905131040 35996178594 [(1047583,6),(1016831,6),(980925,7),(913275,6),(777975,7),(507375,7)] (by decide +kernel) (bc (trC 0xc32862c734830938a3cb40c48d44e4cf z262 (by decide +kernel)) (bc (trC 0x3cb40c44d48e4cf z261 (by decide +kernel)) (bc (trC 0x820c31041451c62072483c944a48b4cc48d48e48f490 z316 (by decide +kernel)) (bc (trC 0xc31041451862072482892ca34b38c3cd40e48f4d0 z313 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c3cd40e44f4d0 z310 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c3cd40e44f490 z308 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
lemma z411 : V 1048575 748416 a48 8 := pz 748416 300159 633825300114114700748351602687 2233928386592 2303738652834 [(1047583,6),(1016831,6),(32767,6),(980925,7),(913275,7),(777975,7),(507375,7)] (by decide +kernel) (bc (trC 0x820c32863073482c938a3cb44c48d40e4cf z262 (by decide +kernel)) (bc (trC 0xc32083cb40c48d44e4cf z262 (by decide +kernel)) (bc (trC 0x0 z262 (by decide +kernel)) (bc (trC 0x820c31042853063473883c944a48b4cc38e3cf450 z316 (by decide +kernel)) (bc (trC 0xc31041451862072483c940a48b4cc48d4ce4cf4d0 z316 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c3cd40e44f4d0 z316 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c3cd40e44f490 z315 (by decide +kernel)) ball_nil))))))) (by decide +kernel)
abbrev a49:List Nat:=[31,992,31744,67650,135300,270600,541200]
lemma z412 : V 1048575 226064 a49 10 := pz 226064 822511 79228162514264337593543950335 2233928386592 2303755429985 [(1048544,9),(1047583,9),(1016831,8),(980925,9),(913275,8),(777975,9),(507375,9)] (by decide +kernel) (bc (trC 0x1411821c32042452862c730834938a3cb40c44d48e4cf z274 (by decide +kernel)) (bc (trC 0xc20c33c64874084494ca34c34d z266 (by decide +kernel)) (bc (trC 0x3cb40c44d48e4cf z263 (by decide +kernel)) (bc (trC 0xc21043c54864474c848948a4cb48c4cd4cf4d0 z327 (by decide +kernel)) (bc (trC 0xc20c31043c54864074c848948a40b48c40d48f490 z325 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c3cd40e44f4d0 z322 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c3cd40e44f490 z309 (by decide +kernel)) ball_nil))))))) (by decide +kernel)
abbrev a50:List Nat:=[31,992,1015808,67650,135300,270600,541200]
lemma z413 : V 1048575 957200 a50 10 := pz 957200 91375 633825300114114700748351602687 32 32 [(913275,10)] (by decide +kernel) (bc (trC 0xc20c31042853462c738834934a2cb34c3cd48e40f4d0 z331 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z414 : V 1048575 356752 a49 10 := pz 356752 691823 79228162514264337593543950335 2233928386592 2372458387554 [(1048544,8),(1047583,9),(1016831,9),(980925,8),(913275,9),(777975,9),(507375,8)] (by decide +kernel) (bc (trC 0x1412421831c42053c64c740844948a38c38d38e z270 (by decide +kernel)) (bc (trC 0x823c64474084894ca30c z266 (by decide +kernel)) (bc (trC 0x823c64474084894ca3cb40c44d48e4cf z264 (by decide +kernel)) (bc (trC 0x3c14424c34843c54c63c74884c948a48b4cc48d48e490 z326 (by decide +kernel)) (bc (trC 0x1411822432041451862082892ca38b34c3cd40e4cf490 z324 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c3cd40e44f4d0 z323 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c3cd40e44f490 z314 (by decide +kernel)) ball_nil))))))) (by decide +kernel)
lemma z415 : V 1048575 485776 a48 9 := pz 485776 562799 633825300114114700748351602687 32 32 [(913275,9)] (by decide +kernel) (bc (trC 0x1411822432041451862083c940a4cb48c4cd48e490 z327 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a51:List Nat:=[31,31744,1015808,67650,135300,270600,541200]
lemma z416 : V 1048575 485776 a51 9 := pz 485776 562799 633825300114114700748351602687 32 32 [(32767,9)] (by decide +kernel) (bc (trC 0x0 z266 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z417 : V 1048575 1010064 a48 9 := pz 1010064 38511 1267650600228229401496703205375 2233928386592 2372458125411 [(1047583,6),(1016831,8),(32767,8),(980925,8),(913275,8),(777975,8),(507375,7)] (by decide +kernel) (bc (trC 0x822863072c834938a3cb44c40d48e4cf z269 (by decide +kernel)) (bc (trC 0x3cb40c44d48e4cf z268 (by decide +kernel)) (bc (trC 0x0 z265 (by decide +kernel)) (bc (trC 0x820c310428530634738830938a30b38c3cd44e48f4d0 z339 (by decide +kernel)) (bc (trC 0xc31041451862072482892ca34b38c3cd40e48f4d0 z332 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c3cd40e44f4d0 z326 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c3cd40e44f490 z316 (by decide +kernel)) ball_nil))))))) (by decide +kernel)
lemma z418 : V 1048575 1010064 a51 9 := pz 1010064 38511 1267650600228229401496703205375 32 32 [(777975,9)] (by decide +kernel) (bc (trC 0x1041451861c72482892ca30b38c3cd40e44f4d0 z327 (by decide +kernel)) ball_nil) (by decide +kernel)
def t419_1:TreeB:=(.branch 80 (.branch 40 (.leaf (28539,7,[864,891,2114,8456,16912])) (.leaf (236768,6,[67808,135296,135392,229376]))) (.branch 120 (.leaf (236775,7,[231,67810,135300,229376])) (.leaf (236775,7,[224,231,67810,135300,229376]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o419_1:treeOK 1048575 846224 t419_1=true:=by decide +kernel
def t419_2:TreeB:=(.branch 240 (.branch 200 (.leaf (30653,7,[928,957,4228,8456,16912])) (.leaf (236768,6,[224,135296,202976,229376]))) (.branch 280 (.leaf (372075,7,[352,363,67650,270603,360448])) (.branch 320 (.leaf (642675,7,[19,627,67650,541296,622592])) (.leaf (28539,7,[864,2139,8475,16912])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o419_2:treeOK 1048575 846224 t419_2=true:=by decide +kernel
def t419_3:TreeB:=(.branch 440 (.branch 400 (.leaf (710304,7,[135296,541184,688128,688800])) (.leaf (30653,6,[928,4253,8456,16912]))) (.branch 480 (.leaf (236768,7,[224,7392,67648,135296])) (.branch 520 (.leaf (236775,7,[224,67650,101472,229376])) (.leaf (642675,7,[19,608,67667,541200,622592])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o419_3:treeOK 1048575 846224 t419_3=true:=by decide +kernel
def t419_4:TreeB:=(.branch 600 (.leaf (236775,7,[224,67650,135303,135396,229376])) (.leaf (236775,7,[224,67650,135303,233604])))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o419_4:treeOK 1048575 846224 t419_4=true:=by decide +kernel
def t419_5:TreeB:=(.branch 680 (.leaf (236775,7,[224,135303,202950,229376])) (.branch 720 (.leaf (236775,7,[224,67650,135303,202950,229376])) (.leaf (913248,7,[864,67648,338240,541184,884736]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o419_5:treeOK 1048575 846224 t419_5=true:=by decide +kernel
def t419_6:TreeB:=(.branch 840 (.branch 800 (.leaf (912411,7,[27,67586,270344,608274,884736])) (.leaf (101379,5,[3,3075,67586]))) (.branch 880 (.leaf (236768,6,[224,67808,135296,202976,229376])) (.branch 920 (.leaf (28539,7,[27,2914,8456,17264])) (.leaf (236775,7,[224,67810,135303,229376])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o419_6:treeOK 1048575 846224 t419_6=true:=by decide +kernel
def t419_7:TreeB:=(.branch 1040 (.branch 1000 (.leaf (236775,7,[224,67810,135300,135303,229376])) (.leaf (372075,7,[11,352,67938,270600,360448]))) (.branch 1080 (.leaf (236768,6,[67648,67808,135296,135392,229376])) (.branch 1120 (.leaf (236768,6,[224,67808,135296,202944,229376])) (.leaf (236775,7,[224,67650,67810,135303,229376])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o419_7:treeOK 1048575 846224 t419_7=true:=by decide +kernel
def t419_8:TreeB:=(.branch 1240 (.branch 1200 (.leaf (777952,7,[67648,135296,135904,541408,753664])) (.leaf (507360,7,[480,67648,135648,405888,491520]))) (.branch 1280 (.leaf (236768,6,[224,67648,135296,229376])) (.branch 1320 (.leaf (236768,7,[224,7392,67648,135296,229376])) (.leaf (777952,8,[736,67648,202944,541184,753664])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o419_8:treeOK 1048575 846224 t419_8=true:=by decide +kernel
def t419_9:TreeB:=(.branch 1440 (.branch 1400 (.leaf (777952,7,[736,202944,541184,757888])) (.leaf (15855,7,[15,480,4228,6342,8456]))) (.branch 1480 (.leaf (24288,6,[736,6336,21120])) (.branch 1520 (.leaf (1047552,7,[67584,405504,675840,1015808])) (.leaf (236768,7,[224,135296,169120,229376])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o419_9:treeOK 1048575 846224 t419_9=true:=by decide +kernel
def t419:TreeB:=(.branch 760 (.branch 360 (.branch 160 t419_1 t419_2) (.branch 560 t419_3 (.branch 640 t419_4 t419_5))) (.branch 1160 (.branch 960 t419_6 t419_7) (.branch 1360 t419_8 t419_9)))
lemma o419:treeOK 1048575 846224 t419=true:=(jt 760 (jt 360 (jt 160 o419_1 o419_2) (jt 560 o419_3 (jt 640 o419_4 o419_5))) (jt 1160 (jt 960 o419_6 o419_7) (jt 1360 o419_8 o419_9)))
abbrev c419q:ℕ:=633825300114114700748351602687
abbrev c419f (k : ℕ) (s : St) : Bool := !vetoF (speedB t419 (marker5 t419)) 1048575 846224 202351 c419q 34905131040 k s.ls s.pz s.ws
abbrev c419L : List St := (((mkInpwA 1048575 846224 [(1048544,10),(32767,9),(980925,9),(913275,9),(777975,10),(507375,10)] a50).sublists.filter (okRoot c419q 34905131040 35996182689 11)).map (fun l => (⟨0, Nat.sub 35996182689 (sumC l), l⟩ : St)))
abbrev c419Y1 : List St := (c419L).flatMap (kidsL 1048575 c419q 34905131040 10)
lemma c419h2 : ((c419Y1.take 2)).all (c419f 10) = true := by decide +kernel
abbrev c419Y3 : List St := (((c419Y1.drop 2).take 1)).flatMap (kidsL 1048575 c419q 34905131040 9)
lemma c419h4 : ((c419Y3.take 7)).all (c419f 9) = true := by decide +kernel
lemma c419h5 : ((c419Y3.drop 7)).all (c419f 9) = true := by decide +kernel
lemma c419h6 : (c419Y3).all (c419f 9) = true := (all_first c419Y3 (c419f 9) 7 c419h4 c419h5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c419h7 : (((c419Y1.drop 2).take 1)).all (c419f 10) = true :=
  expandV (speedB t419 (marker5 t419)) 1048575 846224 202351 c419q 34905131040 7 (((c419Y1.drop 2).take 1)) (by decide +kernel) c419h6
lemma c419h8 : (((c419Y1.drop 3).take 3)).all (c419f 10) = true := by decide +kernel
lemma c419h9 : (((c419Y1.drop 6).take 2)).all (c419f 10) = true := by decide +kernel
lemma c419h10 : (((c419Y1.drop 8).take 2)).all (c419f 10) = true := by decide +kernel
lemma c419h11 : (((c419Y1.drop 10).take 5)).all (c419f 10) = true := by decide +kernel
lemma c419h12 : (((c419Y1.drop 15).take 5)).all (c419f 10) = true := by decide +kernel
lemma c419h13 : (((c419Y1.drop 20).take 2)).all (c419f 10) = true := by decide +kernel
lemma c419h14 : ((c419Y1.drop 22)).all (c419f 10) = true := by decide +kernel
lemma c419h15 : (c419Y1).all (c419f 10) = true := (all_first c419Y1 (c419f 10) 2 c419h2 (all_next c419Y1 (c419f 10) 2 1 c419h7 (all_next c419Y1 (c419f 10) 3 3 c419h8 (all_next c419Y1 (c419f 10) 6 2 c419h9 (all_next c419Y1 (c419f 10) 8 2 c419h10 (all_next c419Y1 (c419f 10) 10 5 c419h11 (all_next c419Y1 (c419f 10) 15 5 c419h12 (all_next c419Y1 (c419f 10) 20 2 c419h13 c419h14))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c419h16 : (c419L).all (c419f 11) = true :=
  expandV (speedB t419 (marker5 t419)) 1048575 846224 202351 c419q 34905131040 8 (c419L) (by decide +kernel) c419h15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z419 : V 1048575 846224 a50 11 := prove_submatASVX (Q:=846224) (M:=1048575) (A:=a50) (K:=11) (target:=846224) (ngoal:=202351) (m60:=633825300114114700748351602687) (guard:=34905131040) (binit:=35996182689) (lanes:=[(1048544,10),(32767,9),(980925,9),(913275,9),(777975,10),(507375,10)]) (speedPick (marker5 t419) o419) (by decide +kernel) (bc (trC 0x1411822431c42052862c738830934a3cb40c4cd44e48f z279 (by decide +kernel)) (bc (trC 0x0 z267 (by decide +kernel)) (bc (trC 0x820c310428530634738830938a30b38c3cd44e48f4d0 z342 (by decide +kernel)) (bc (trC 0xc31041451862072482892ca34b38c3cd40e48f4d0 z334 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c3cd40e44f4d0 z329 (by decide +kernel)) (bc (trC 0x822853062c734830934a2cb30c3cd44e40f490 z319 (by decide +kernel)) ball_nil)))))) c419h16
lemma z420 : V 1048575 780688 a51 10 := pz 780688 267887 1267650600228229401496703205375 32 32 [(980925,10)] (by decide +kernel) (bc (trC 0x820c310428530634738830938a30b38c3cd44e48f4d0 z345 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z421 : V 1048575 628016 a51 10 := pz 628016 420559 79228162514264337593543950335 32 32 [(507375,10)] (by decide +kernel) (bc (trC 0x1451861c72082892ca30b34c3cd40e44f490 z321 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z422 : V 1048575 748680 a46 10 := pz 748680 299895 633825300114114700748351602687 32 32 [(1048335,10)] (by decide +kernel) (bc (trC 0x2052462872c830934a38b3cc40d44e48f4d0 z345 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a52:List Nat:=[15,240,3840,61440,139810,279620,559240]
lemma z423 : V 1048575 896072 a52 10 := pz 896072 152503 633825300114114700748351602687 32 32 [(1048560,10)] (by decide +kernel) (bc (trC 0x1011421c31842052462c728830934a3cb38c40d44e4cf490 z343 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z424 : V 1048575 765000 a46 10 := pz 765000 283575 633825300114114700748351602687 32 32 [(1048560,10)] (by decide +kernel) (bc (trC 0x1011421c31842052462c728830934a3cb38c40d44e4cf490 z348 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z425 : V 1048575 1026632 a47 8 := pz 1026632 21943 1267650600228229401496703205375 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z426 : V 1048575 125512 a47 11 := pz 125512 923063 79228162514264337593543950335 32 32 [(987135,11)] (by decide +kernel) (bc (trC 0x40d44e48f4d0 z328 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z427 : V 1048575 911944 a45 9 := pz 911944 136631 1267650600228229401496703205375 32 32 [(1044735,9)] (by decide +kernel) (bc (trC 0x30934a38b3cc40d44e48f4d0 z333 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z428 : V 1048575 780872 a47 10 := pz 780872 267703 1267650600228229401496703205375 32 32 [(987135,10)] (by decide +kernel) (bc (trC 0x40d44e48f4d0 z331 (by decide +kernel)) ball_nil) (by decide +kernel)
def t429_1:TreeB:=(.branch 120 (.branch 40 (.leaf (327765,5,[5,85,262212])) (.branch 80 (.leaf (348245,6,[80,20480,20485,278596])) (.leaf (768779,8,[2816,2827,45056,139778,559112])))) (.branch 160 (.leaf (348240,5,[20480,20560,278592])) (.branch 200 (.leaf (698890,6,[2570,8704,43520,559112])) (.leaf (768779,7,[2827,47872,139778,559112])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o429_1:treeOK 1048575 236104 t429_1=true:=by decide +kernel
def t429_2:TreeB:=(.branch 360 (.branch 280 (.leaf (768779,7,[2827,45056,47872,139778,559112])) (.branch 320 (.leaf (723723,6,[11,2827,131586,526344])) (.leaf (348245,6,[20485,20560,278596])))) (.branch 440 (.branch 400 (.leaf (629001,6,[36873,39168,559112])) (.leaf (768779,7,[2816,45067,139778,571400]))) (.branch 480 (.leaf (905437,7,[53248,53261,278596,557272])) (.leaf (908557,7,[53248,53261,281860,559112])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o429_2:treeOK 1048575 236104 t429_2=true:=by decide +kernel
def t429_3:TreeB:=(.branch 800 (.branch 640 (.branch 560 (.leaf (13059,5,[3,771,8706])) (.branch 600 (.leaf (723723,6,[11,131586,133899,526344])) (.leaf (768768,7,[2816,45056,139776,559104])))) (.branch 720 (.branch 680 (.leaf (723723,6,[11,2816,526344,657930])) (.leaf (48048,6,[2816,8736,34992,40960]))) (.branch 760 (.leaf (768768,7,[2816,45056,139776,209664])) (.leaf (768768,7,[2816,45056,139776,209664,559104]))))) (.branch 920 (.branch 840 (.leaf (1044495,7,[61440,278543,557064,905229])) (.branch 880 (.leaf (48048,6,[2304,8736,34992,45056])) (.leaf (720907,5,[11,131074,655370])))) (.branch 1000 (.branch 960 (.leaf (723723,7,[11,2816,131586,657930])) (.leaf (723723,6,[11,2816,131586,526344]))) (.branch 1040 (.leaf (765963,6,[11,45056,139266,557064])) (.leaf (329040,5,[1280,1360,263232]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o429_3:treeOK 1048575 236104 t429_3=true:=by decide +kernel
def t429_4:TreeB:=(.branch 1200 (.branch 1120 (.leaf (460656,7,[1792,1904,131616,263232])) (.branch 1160 (.leaf (349520,6,[20560,21760,279616])) (.leaf (489328,7,[28672,28784,139808,280384])))) (.branch 1240 (.leaf (30576,7,[112,1280,17472,21840,28672])) (.branch 1280 (.leaf (1044720,7,[61440,278592,557296,905424])) (.leaf (768768,6,[2816,8704,47872,559104])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o429_4:treeOK 1048575 236104 t429_4=true:=by decide +kernel
def t429_5:TreeB:=(.branch 1440 (.branch 1360 (.leaf (978656,7,[224,60928,282176,559232,699040])) (.branch 1400 (.leaf (768768,6,[2816,47872,139776,559104])) (.leaf (65520,6,[3840,17472,35056,43520])))) (.branch 1520 (.branch 1480 (.leaf (65520,7,[240,3840,17472,34944,43520])) (.leaf (209664,5,[12288,139776,144128]))) (.branch 1560 (.leaf (489328,8,[112,28672,30464,139808,279616])) (.leaf (458864,5,[112,131104,393312])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o429_5:treeOK 1048575 236104 t429_5=true:=by decide +kernel
def t429_6:TreeB:=(.branch 1720 (.branch 1640 (.leaf (30464,5,[17408,21760,28672])) (.branch 1680 (.leaf (768768,6,[2816,8704,45056,559104])) (.leaf (768944,7,[45056,139808,142112,559280])))) (.branch 1800 (.branch 1760 (.leaf (460656,6,[112,131616,132896,263232])) (.leaf (460656,6,[112,131616,132896,394848]))) (.branch 1840 (.leaf (723723,6,[11,133890,657930])) (.leaf (723888,6,[176,131616,133920,526464])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o429_6:treeOK 1048575 236104 t429_6=true:=by decide +kernel
def t429_7:TreeB:=(.branch 2000 (.branch 1920 (.leaf (1048320,7,[61440,139776,143104,282368,559104])) (.branch 1960 (.leaf (209667,6,[768,13056,13059,139778])) (.leaf (1048320,7,[61440,139776,282368,587776])))) (.branch 2080 (.branch 2040 (.leaf (1048320,7,[61440,139776,282368,559104,560896])) (.leaf (768768,7,[2816,45056,139776,176640,559104]))) (.branch 2120 (.leaf (1044720,7,[61440,139296,417888,557296])) (.leaf (852189,7,[13,208,524424,786636])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o429_7:treeOK 1048575 236104 t429_7=true:=by decide +kernel
def t429:TreeB:=(.branch 1080 (.branch 520 (.branch 240 t429_1 t429_2) t429_3) (.branch 1600 (.branch 1320 t429_4 t429_5) (.branch 1880 t429_6 t429_7)))
lemma o429:treeOK 1048575 236104 t429=true:=(jt 1080 (jt 520 (jt 240 o429_1 o429_2) o429_3) (jt 1600 (jt 1320 o429_4 o429_5) (jt 1880 o429_6 o429_7)))
abbrev c429q:ℕ:=79228162514264337593543950335
abbrev c429f (k : ℕ) (s : St) : Bool := !vetoF (speedB t429 (marker5 t429)) 1048575 236104 812471 c429q 34905131040 k s.ls s.pz s.ws
abbrev c429L : List St := (((mkInpwA 1048575 236104 [(1048560,10),(1048335,10),(1044735,9),(987135,9),(768955,10),(489335,9)] a52).sublists.filter (okRoot c429q 34905131040 37069924449 11)).map (fun l => (⟨0, Nat.sub 37069924449 (sumC l), l⟩ : St)))
abbrev c429Y1 : List St := (c429L).flatMap (kidsL 1048575 c429q 34905131040 10)
lemma c429h2 : ((c429Y1.take 7)).all (c429f 10) = true := by decide +kernel
lemma c429h3 : (((c429Y1.drop 7).take 5)).all (c429f 10) = true := by decide +kernel
lemma c429h4 : ((c429Y1.drop 12)).all (c429f 10) = true := by decide +kernel
lemma c429h5 : (c429Y1).all (c429f 10) = true := (all_first c429Y1 (c429f 10) 7 c429h2 (all_next c429Y1 (c429f 10) 7 5 c429h3 c429h4))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c429h6 : (c429L).all (c429f 11) = true :=
  expandV (speedB t429 (marker5 t429)) 1048575 236104 812471 c429q 34905131040 8 (c429L) (by decide +kernel) c429h5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z429 : V 1048575 236104 a52 11 := prove_submatASVX (Q:=236104) (M:=1048575) (A:=a52) (K:=11) (target:=236104) (ngoal:=812471) (m60:=79228162514264337593543950335) (guard:=34905131040) (binit:=37069924449) (lanes:=[(1048560,10),(1048335,10),(1044735,9),(987135,9),(768955,10),(489335,9)]) (speedPick (marker5 t429) o429) (by decide +kernel) (bc (trC 0x1011c21431842052c62472884094ca44b48c3ce3cf z353 (by decide +kernel)) (bc (trC 0x822052862472c830938a34b3cc40d48e44f4d0 z350 (by decide +kernel)) (bc (trC 0x30934a38b3cc40d44e48f4d0 z335 (by decide +kernel)) (bc (trC 0x40d44e48f4d0 z330 (by decide +kernel)) (bc (trC 0x1011421c31041452072482c930a34b3cc40d44e4cf z257 (by decide +kernel)) (bc (trC 0x8220428524628728824930a38b34c40d48e44f z256 (by decide +kernel)) ball_nil)))))) c429h6
def t430_1:TreeB:=(.branch 200 (.branch 80 (.branch 40 (.leaf (626841,6,[144,37008,557192,589824])) (.leaf (723888,6,[2816,131616,526464,720896]))) (.branch 120 (.leaf (905437,6,[278596,557272,577672,851968])) (.branch 160 (.leaf (905437,7,[53248,278596,557192,557272,851968])) (.leaf (56784,6,[3536,17472,34944,56576]))))) (.branch 320 (.branch 240 (.leaf (629145,6,[2448,39168,559240,589824])) (.branch 280 (.leaf (65280,6,[3840,17408,34816,43520])) (.leaf (905437,7,[208,53248,278596,557192,851968])))) (.branch 360 (.leaf (723888,6,[176,2992,131616,526464])) (.branch 400 (.leaf (723888,6,[544,2816,526464,720896])) (.leaf (905229,6,[278532,315396,557064,851968]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o430_1:treeOK 1048575 505544 t430_1=true:=by decide +kernel
def t430_2:TreeB:=(.branch 640 (.branch 520 (.branch 480 (.leaf (905437,6,[208,278596,577672,851968])) (.leaf (851981,5,[262148,786444,851968]))) (.branch 560 (.leaf (723723,7,[2816,2827,131586,526344])) (.branch 600 (.leaf (592281,6,[526472,589824,589968,592272])) (.leaf (905424,7,[278592,557184,852176,905216]))))) (.branch 760 (.branch 680 (.leaf (986895,7,[3840,526344,983554,984068])) (.branch 720 (.leaf (3822,6,[1092,2184,3084,3584])) (.leaf (56589,5,[3328,17412,34824,53248])))) (.branch 800 (.leaf (349520,5,[20480,279616,327760,328960])) (.branch 840 (.leaf (855517,7,[263236,526472,852176,855296])) (.leaf (349520,6,[20480,20560,279616,327760]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o430_2:treeOK 1048575 505544 t430_2=true:=by decide +kernel
def t430_3:TreeB:=(.branch 960 (.branch 920 (.leaf (855517,7,[3328,263236,526472,852176,855296])) (.leaf (4095,7,[240,546,2184,3003,3840]))) (.branch 1000 (.leaf (4095,7,[546,1092,2184,3840,3855])) (.branch 1040 (.leaf (855517,7,[208,3536,263236,527752,851968])) (.leaf (908557,7,[3328,279556,579592,851968])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o430_3:treeOK 1048575 505544 t430_3=true:=by decide +kernel
def t430_4:TreeB:=(.branch 1200 (.branch 1120 (.leaf (723723,6,[2816,131586,526344,720896])) (.branch 1160 (.leaf (3855,6,[2570,3084,3840])) (.leaf (4095,7,[1092,2184,2810,3840])))) (.branch 1240 (.leaf (349445,5,[1280,20480,279556,328960])) (.branch 1280 (.leaf (905229,6,[53248,53261,278532,557064])) (.leaf (3822,5,[738,1092,2184,3140,3584])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o430_4:treeOK 1048575 505544 t430_4=true:=by decide +kernel
def t430_5:TreeB:=(.branch 1560 (.branch 1440 (.branch 1360 (.leaf (30576,5,[1792,8816,17472,28672])) (.branch 1400 (.leaf (30576,6,[8816,17472,28672,28784])) (.leaf (855309,6,[3328,263172,526344,851968])))) (.branch 1480 (.leaf (329045,4,[80,263236,263492,328960])) (.branch 1520 (.leaf (855517,7,[208,263236,265540,526472,855296])) (.leaf (349525,7,[80,21760,279620,328960]))))) (.branch 1680 (.branch 1600 (.leaf (908557,7,[3328,279556,560392,579592,851968])) (.branch 1640 (.leaf (56589,6,[3328,3341,17412,34824])) (.leaf (855309,7,[3328,263172,789516,851968])))) (.branch 1720 (.leaf (908557,7,[3328,279556,559112,842764,851968])) (.branch 1760 (.leaf (905229,6,[315396,557064,835596,851968])) (.leaf (908557,7,[279556,316420,559112,851968,855296]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o430_5:treeOK 1048575 505544 t430_5=true:=by decide +kernel
def t430_6:TreeB:=(.branch 1880 (.branch 1840 (.leaf (905229,5,[53261,278532,577544])) (.leaf (908557,7,[3328,279556,328965,851968]))) (.branch 1920 (.leaf (908557,7,[3328,279556,328965,579592,851968])) (.branch 1960 (.leaf (61166,7,[3584,8930,43690,59528])) (.leaf (908557,7,[3328,279556,559112,579592,851968])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o430_6:treeOK 1048575 505544 t430_6=true:=by decide +kernel
def t430_7:TreeB:=(.branch 2120 (.branch 2040 (.leaf (30583,6,[1792,8818,17476,28672])) (.branch 2080 (.leaf (30583,6,[1792,1911,8818,17476])) (.leaf (3822,6,[738,2184,2730,3584])))) (.branch 2160 (.leaf (3822,6,[546,738,2184,3584])) (.branch 2200 (.leaf (56589,7,[3328,34824,52236,53248])) (.leaf (855517,8,[3328,263236,526472,851968,855309])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o430_7:treeOK 1048575 505544 t430_7=true:=by decide +kernel
def t430_8:TreeB:=(.branch 2320 (.branch 2280 (.leaf (855517,8,[208,3328,526472,592281,851968])) (.leaf (908557,8,[3328,53248,279556,349445,851968]))) (.branch 2360 (.leaf (30583,7,[112,1792,8738,17476,28784])) (.branch 2400 (.leaf (4095,7,[1092,2184,2296,2730,3840])) (.leaf (855517,7,[3328,263236,329045,526552,851968])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o430_8:treeOK 1048575 505544 t430_8=true:=by decide +kernel
def t430_9:TreeB:=(.branch 2560 (.branch 2480 (.leaf (56589,6,[3328,34824,52236,55304])) (.branch 2520 (.leaf (905437,7,[53248,278596,557272,851968,884872])) (.leaf (905437,7,[53248,278596,557272,835788,851968])))) (.branch 2600 (.leaf (56797,7,[3328,17476,21765,34952,53248])) (.branch 2640 (.leaf (21840,5,[1280,17472,21760])) (.leaf (855517,7,[3328,263236,527752,851968,852176])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o430_9:treeOK 1048575 505544 t430_9=true:=by decide +kernel
def t430_10:TreeB:=(.branch 2880 (.branch 2760 (.branch 2720 (.leaf (908557,7,[3328,56576,279556,559112,851968])) (.leaf (768779,7,[2816,47872,559112,720896,729602]))) (.branch 2800 (.leaf (30583,6,[112,1792,8738,17476,28672])) (.branch 2840 (.leaf (908557,7,[53248,279556,559112,851968,855296])) (.leaf (30583,7,[112,1792,17476,21845,28672]))))) (.branch 3000 (.branch 2920 (.leaf (30583,7,[112,8738,17476,28672,28791])) (.branch 2960 (.leaf (855517,7,[208,263236,265540,527752,851968])) (.leaf (852189,5,[208,262212,524424,786500,851968])))) (.branch 3040 (.leaf (908557,6,[53248,279556,527616,560392,855296])) (.branch 3080 (.leaf (657930,6,[2560,526856,655360,655874])) (.leaf (905229,6,[53248,278532,348165,851968]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o430_10:treeOK 1048575 505544 t430_10=true:=by decide +kernel
def t430_11:TreeB:=(.branch 3360 (.branch 3240 (.branch 3160 (.leaf (905424,6,[278592,557184,851968,905216])) (.branch 3200 (.leaf (905437,7,[278596,315460,557192,851968,852176])) (.leaf (905437,7,[278596,315460,557192,557272,851968])))) (.branch 3280 (.leaf (65295,7,[3840,17412,34824,43530,62468])) (.branch 3320 (.leaf (723723,6,[2816,131586,197379,720896])) (.leaf (30583,7,[1792,8738,17476,28672,28784]))))) (.branch 3480 (.branch 3400 (.leaf (4095,7,[240,1092,2184,2730,3840])) (.branch 3440 (.leaf (4095,6,[240,546,1092,2184,3840])) (.leaf (908557,7,[3328,279556,579592,851968,886792])))) (.branch 3520 (.leaf (908557,7,[3328,279556,328965,559112,851968])) (.branch 3560 (.leaf (908557,7,[3328,53248,559112,869380,886792])) (.leaf (723723,6,[2816,526344,592137,720896]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o430_11:treeOK 1048575 505544 t430_11=true:=by decide +kernel
def t430:TreeB:=(.branch 1800 (.branch 880 (.branch 440 t430_1 t430_2) (.branch 1320 (.branch 1080 t430_3 t430_4) t430_5)) (.branch 2680 (.branch 2240 (.branch 2000 t430_6 t430_7) (.branch 2440 t430_8 t430_9)) (.branch 3120 t430_10 t430_11)))
lemma o430:treeOK 1048575 505544 t430=true:=(jt 1800 (jt 880 (jt 440 o430_1 o430_2) (jt 1320 (jt 1080 o430_3 o430_4) o430_5)) (jt 2680 (jt 2240 (jt 2000 o430_6 o430_7) (jt 2440 o430_8 o430_9)) (jt 3120 o430_10 o430_11)))
abbrev c430q:ℕ:=633825300114114700748351602687
abbrev c430f (k : ℕ) (s : St) : Bool := !vetoF (speedB t430 (marker5 t430)) 1048575 505544 543031 c430q 8521760 k s.ls s.pz s.ws
abbrev c430L : List St := (((mkInpwA 1048575 505544 [(1048335,10),(987135,10),(65535,9),(908765,10)] a45).sublists.filter (okRoot c430q 8521760 8792161 11)).map (fun l => (⟨0, Nat.sub 8792161 (sumC l), l⟩ : St)))
abbrev c430Y1 : List St := (c430L).flatMap (kidsL 1048575 c430q 8521760 10)
lemma c430h2 : ((c430Y1.take 2)).all (c430f 10) = true := by decide +kernel
abbrev c430Y3 : List St := (((c430Y1.drop 2).take 1)).flatMap (kidsL 1048575 c430q 8521760 9)
lemma c430h4 : ((c430Y3.take 17)).all (c430f 9) = true := by decide +kernel
lemma c430h5 : ((c430Y3.drop 17)).all (c430f 9) = true := by decide +kernel
lemma c430h6 : (c430Y3).all (c430f 9) = true := (all_first c430Y3 (c430f 9) 17 c430h4 c430h5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c430h7 : (((c430Y1.drop 2).take 1)).all (c430f 10) = true :=
  expandV (speedB t430 (marker5 t430)) 1048575 505544 543031 c430q 8521760 7 (((c430Y1.drop 2).take 1)) (by decide +kernel) c430h6
lemma c430h8 : (((c430Y1.drop 3).take 3)).all (c430f 10) = true := by decide +kernel
lemma c430h9 : (((c430Y1.drop 6).take 6)).all (c430f 10) = true := by decide +kernel
lemma c430h10 : (((c430Y1.drop 12).take 3)).all (c430f 10) = true := by decide +kernel
lemma c430h11 : (((c430Y1.drop 15).take 1)).all (c430f 10) = true := by decide +kernel
lemma c430h12 : (((c430Y1.drop 16).take 5)).all (c430f 10) = true := by decide +kernel
lemma c430h13 : ((c430Y1.drop 21)).all (c430f 10) = true := by decide +kernel
lemma c430h14 : (c430Y1).all (c430f 10) = true := (all_first c430Y1 (c430f 10) 2 c430h2 (all_next c430Y1 (c430f 10) 2 1 c430h7 (all_next c430Y1 (c430f 10) 3 3 c430h8 (all_next c430Y1 (c430f 10) 6 6 c430h9 (all_next c430Y1 (c430f 10) 12 3 c430h10 (all_next c430Y1 (c430f 10) 15 1 c430h11 (all_next c430Y1 (c430f 10) 16 5 c430h12 c430h13)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c430h15 : (c430L).all (c430f 11) = true :=
  expandV (speedB t430 (marker5 t430)) 1048575 505544 543031 c430q 8521760 8 (c430L) (by decide +kernel) c430h14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z430 : V 1048575 505544 a45 11 := prove_submatASVX (Q:=505544) (M:=1048575) (A:=a45) (K:=11) (target:=505544) (ngoal:=543031) (m60:=633825300114114700748351602687) (guard:=8521760) (binit:=8792161) (lanes:=[(1048335,10),(987135,10),(65535,9),(908765,10)]) (speedPick (marker5 t430) o430) (by decide +kernel) (bc (trC 0x822052862472c830938a34b3cc40d48e44f4d0 z356 (by decide +kernel)) (bc (trC 0x40d44e48f4d0 z347 (by decide +kernel)) (bc (trC 0x0 z344 (by decide +kernel)) (bc (trC 0x820c32042852c628728828930a38b3cc40d48e4cf z286 (by decide +kernel)) ball_nil)))) c430h15
lemma z431 : V 1048575 505544 a46 11 := pz 505544 543031 633825300114114700748351602687 32 32 [(908765,11)] (by decide +kernel) (bc (trC 0x820c32042852c628728828930a38b3cc40d48e4cf z287 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a53:List Nat:=[15,240,3840,61440,69905,139810,279620,559240]
abbrev c432q:ℕ:=633825300114114700748351602687
abbrev c432f (k : ℕ) (s : St) : Bool := !vetoF (fun _ _ => false) 1048575 996712 51863 c432q 2233928386592 k s.ls s.pz s.ws
abbrev c432L : List St := (((mkInpwA 1048575 996712 [(1048560,9),(1048335,9),(1044735,9),(987135,9),(978670,9),(908765,9),(768955,9)] a53).sublists.filter (okRoot c432q 2233928386592 2303738648673 10)).map (fun l => (⟨0, Nat.sub 2303738648673 (sumC l), l⟩ : St)))
lemma c432h1 : ((c432L.take 4)).all (c432f 10) = true := by decide +kernel
lemma c432h2 : ((c432L.drop 4)).all (c432f 10) = true := by decide +kernel
lemma c432h3 : (c432L).all (c432f 10) = true := (all_first c432L (c432f 10) 4 c432h1 c432h2)
lemma z432 : V 1048575 996712 a53 10 := pz 996712 51863 633825300114114700748351602687 2233928386592 2303738648673 [(1048560,9),(1048335,9),(1044735,9),(987135,9),(978670,9),(908765,9),(768955,9)] (by decide +kernel) (bc (trC 0x1c11021431842c52062472883c930a34b38c4cd40e44f490 z364 (by decide +kernel)) (bc (trC 0x410822452862072c834938a30b3cc44d48e40f4d0 z354 (by decide +kernel)) (bc (trC 0x8218630938a34b3cc40d48e44f4d0 z354 (by decide +kernel)) (bc (trC 0x40d44e48f4d0 z354 (by decide +kernel)) (bc (trC 0x2c12422833c43453861c73883893ca3cb3cc4cd44e48f z285 (by decide +kernel)) (bc (trC 0x1c11021833c43053862c72082893ca4cd40e48f z285 (by decide +kernel)) (bc (trC 0x1c11021432c42052463c73083492ca30b34c4cd40e44f z285 (by decide +kernel)) ball_nil))))))) c432h3
abbrev a54:List Nat:=[15,240,61440,983040,69905,139810,279620,559240]
def t433_1:TreeB:=(.branch 40 (.leaf (30576,7,[112,4368,8736,28672])) (.branch 80 (.leaf (723888,7,[176,65808,526464,720896])) (.leaf (30576,7,[112,8736,17472,28672]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o433_1:treeOK 1048575 507240 t433_1=true:=by decide +kernel
def t433:TreeB:=t433_1
lemma o433:treeOK 1048575 507240 t433=true:=o433_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z433 : V 1048575 507240 a54 10 := prove_submatASVX (Q:=507240) (M:=1048575) (A:=a54) (K:=10) (target:=507240) (ngoal:=541335) (m60:=79228162514264337593543950335) (guard:=142971416741920) (binit:=151837336803425) (lanes:=[(1048560,9),(1048335,9),(987135,9),(65535,9),(978670,8),(908765,9),(768955,9),(489335,8)]) (speedPick (marker5 t433) o433) (by decide +kernel) (bc (trC 0x1c11021431844c54064474882c92ca2cb3cd3ce3cf z374 (by decide +kernel)) (bc (trC 0x410822452862072c834938a30b3cc44d48e40f4d0 z360 (by decide +kernel)) (bc (trC 0x40d44e48f4d0 z357 (by decide +kernel)) (bc (trC 0x0 z355 (by decide +kernel)) (bc (trC 0x410820c32442852c63473883c92ca34b38c44d48e4cf z294 (by decide +kernel)) (bc (trC 0x820c31041851c63073883c940a48b4cc3cd48e4cf z290 (by decide +kernel)) (bc (trC 0xc31041451c62072482c940a44b4cc3cf z289 (by decide +kernel)) (bc (trC 0x4124420528628720828934a30b38c44d40e48f z260 (by decide +kernel)) ball_nil)))))))) (by decide +kernel)
abbrev a55:List Nat:=[15,240,3840,139810,279620,559240]
lemma z434 : V 1048575 489960 a55 9 := pz 489960 558615 79228162514264337593543950335 32 32 [(768955,9)] (by decide +kernel) (bc (trC 0xc31041451c62072482c930a34b3cc40d44e4cf z295 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z435 : V 1048575 488936 a55 9 := pz 488936 559639 79228162514264337593543950335 32 31 [(65535,10)] (by decide +kernel) (bc (trC 0x0 z359 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z436 : V 1048575 488856 a55 9 := pz 488856 559719 633825300114114700748351602687 32 31 [(65535,10)] (by decide +kernel) (bc (trC 0x0 z361 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z437 : V 1048575 486040 a51 10 := pz 486040 562535 1267650600228229401496703205375 2233928386592 2303755429985 [(1048544,9),(1016831,9),(32767,8),(980925,9),(913275,8),(777975,9),(507375,9)] (by decide +kernel) (bc (trC 0x1411822031c42452862c734830938a3cb40c48d44e4cf z276 (by decide +kernel)) (bc (trC 0x1411822031c42453cb40c48d44e4cf z271 (by decide +kernel)) (bc (trC 0x0 z270 (by decide +kernel)) (bc (trC 0x820c310428530634738830938a30b38c3cd44e48f4d0 z362 (by decide +kernel)) (bc (trC 0x1411822032441451862472483c940a48b4cc48d4ce4cf4d0 z339 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c3cd40e44f4d0 z336 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c3cd40e44f490 z327 (by decide +kernel)) ball_nil))))))) (by decide +kernel)
lemma z438 : V 1048575 727960 a48 9 := pz 727960 320615 1267650600228229401496703205375 133152 137313 [(1016831,8),(32767,8),(507375,8)] (by decide +kernel) (bc (trC 0x3cb40c44d48e4cf z275 (by decide +kernel)) (bc (trC 0x0 z273 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c3cd40e44f490 z338 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z439 : V 1048575 891800 a50 10 := pz 891800 156775 633825300114114700748351602687 32 32 [(507375,10)] (by decide +kernel) (bc (trC 0x1451861c72082892ca30b34c3cd40e44f490 z345 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z440 : V 1048575 627768 a51 10 := pz 627768 420807 79228162514264337593543950335 32 32 [(1016831,10)] (by decide +kernel) (bc (trC 0x821c73cb44c40d48e4cf z280 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z441 : V 1048575 971832 a51 10 := pz 971832 76743 1267650600228229401496703205375 32 32 [(980925,10)] (by decide +kernel) (bc (trC 0x820c31041451c620724828930a34b38c3cd44e48f4d0 z378 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z442 : V 1048575 781496 a51 10 := pz 781496 267079 79228162514264337593543950335 32 32 [(913275,10)] (by decide +kernel) (bc (trC 0xc31041451862072483c940a48b4cc48d4ce4cf4d0 z378 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a56:List Nat:=[240,3840,61440,983040,69905,139810,279620,559240]
lemma z443 : V 1048575 482988 a56 10 := pz 482988 565587 79228162514264337593543950335 32 32 [(1044735,10)] (by decide +kernel) (bc (trC 0x410c33453063c738830934a38b3cc44d40e4cf490 z366 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a57:List Nat:=[15,240,3840,61440,983040,139810,279620,559240]
lemma z444 : V 1048575 505260 a57 10 := pz 505260 543315 79228162514264337593543950335 2233928386592 2304795613281 [(1048560,9),(1048335,9),(1044735,9),(987135,9),(65535,10),(908765,8),(768955,9)] (by decide +kernel) (bc (trC 0x1011821c31443053863c734828a2cb40d48e4cf450 z382 (by decide +kernel)) (bc (trC 0xc32052462c728840944a4cb48c3cf z380 (by decide +kernel)) (bc (trC 0x1011821431c430938a34b3cc40d48e44f4d0 z369 (by decide +kernel)) (bc (trC 0x40d44e48f4d0 z368 (by decide +kernel)) (bc (trC 0x0 z367 (by decide +kernel)) (bc (trC 0x1011821c31041c51c63073883c93ca40d48e4cf z296 (by decide +kernel)) (bc (trC 0xc31041451c62072482c940a44b4cc3cf z293 (by decide +kernel)) ball_nil))))))) (by decide +kernel)
abbrev a58:List Nat:=[15,240,61440,983040,139810,279620,559240]
lemma z445 : V 1048575 736748 a58 11 := pz 736748 311827 2475880078570760549798248447 32 32 [(1048560,11)] (by decide +kernel) (bc (trC 0x1011821c31443053863c734840948a4cb44c40d4ce44f490 z384 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z446 : V 1048575 219420 a58 11 := pz 219420 829155 633825300114114700748351602687 32 32 [(1048335,11)] (by decide +kernel) (bc (trC 0x2052462872c830934a38b3cc40d44e48f4d0 z379 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z447 : V 1048575 736540 a46 10 := pz 736540 312035 633825300114114700748351602687 32 32 [(1048335,10)] (by decide +kernel) (bc (trC 0x2052462872c830934a38b3cc40d44e48f4d0 z381 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z448 : V 1048575 767390 a55 9 := pz 767390 281185 2475880078570760549798248447 32 32 [(489335,9)] (by decide +kernel) (bc (trC 0x8210418530738834940a48b44c34d48e40f z299 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z449 : V 1048575 251185 a48 10 := pz 251185 797390 1267650600228229401496703205375 32 32 [(980925,10)] (by decide +kernel) (bc (trC 0xc21043c54864474c828934a30b38c48d48e4cf490 z389 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z450 : V 1048575 251185 a49 11 := pz 251185 797390 1267650600228229401496703205375 2233928386592 2372458125473 [(1048544,10),(1047583,9),(1016831,10),(980925,10),(913275,10),(777975,10),(507375,9)] (by decide +kernel) (bc (trC 0x1412421831c42053c64c740844948a38c38d38e z305 (by decide +kernel)) (bc (trC 0xc20c32863472c830938a3cb48c40d44e4cf z304 (by decide +kernel)) (bc (trC 0x3cb40c44d48e4cf z303 (by decide +kernel)) (bc (trC 0x3c14824c34443c54463c74c828934a38b30c44d38e4d0 z389 (by decide +kernel)) (bc (trC 0xc20c31042853462c73883c948a40b4cc34d3ce4cf490 z388 (by decide +kernel)) (bc (trC 0x1411821c32441451861c72892ca30b38c3cd40e44f4d0 z386 (by decide +kernel)) (bc (trC 0xc32852c63473082c934a2cb30c3cd40e48f450 z385 (by decide +kernel)) ball_nil))))))) (by decide +kernel)
lemma z451 : V 1048575 761137 a51 11 := pz 761137 287438 633825300114114700748351602687 32 32 [(913275,11)] (by decide +kernel) (bc (trC 0xc20c31042853462c73883c948a40b4cc34d3ce4cf490 z390 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a59:List Nat:=[31,992,31744,1015808,67650,135300,270600,541200]
abbrev c452q:ℕ:=633825300114114700748351602687
abbrev c452f (k : ℕ) (s : St) : Bool := !vetoF (fun _ _ => false) 1048575 241073 807502 c452q 2233928386592 k s.ls s.pz s.ws
abbrev c452L : List St := (((mkInpwA 1048575 241073 [(1047583,9),(1016831,9),(32767,9),(980925,9),(913275,9),(777975,9),(507375,9)] a59).sublists.filter (okRoot c452q 2233928386592 2303738648673 10)).map (fun l => (⟨0, Nat.sub 2303738648673 (sumC l), l⟩ : St)))
lemma c452h1 : ((c452L.take 4)).all (c452f 10) = true := by decide +kernel
lemma c452h2 : ((c452L.drop 4)).all (c452f 10) = true := by decide +kernel
lemma c452h3 : (c452L).all (c452f 10) = true := (all_first c452L (c452f 10) 4 c452h1 c452h2)
lemma z452 : V 1048575 241073 a59 10 := pz 241073 807502 633825300114114700748351602687 2233928386592 2303738648673 [(1047583,9),(1016831,9),(32767,9),(980925,9),(913275,9),(777975,9),(507375,9)] (by decide +kernel) (bc (trC 0x820c32863073482c938a3cb44c48d40e4cf z306 (by decide +kernel)) (bc (trC 0xc32083cb40c48d44e4cf z306 (by decide +kernel)) (bc (trC 0x0 z306 (by decide +kernel)) (bc (trC 0x2813823033443c54c64474884c948b4cc48d3ce48f z391 (by decide +kernel)) (bc (trC 0x1412421832043c54c640748828938a2cb34c4cd3ce z391 (by decide +kernel)) (bc (trC 0x1412421831c42853862c73083c94ca40b44c38d40e4cf450 z391 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c3cd40e44f490 z387 (by decide +kernel)) ball_nil))))))) c452h3
abbrev a60:List Nat:=[240,3840,61440,983040,15728640,2236962,4473924,8947848]
lemma z453 : V 16777215 3777664 a60 11 := pz 3777664 12999551 340282366920938463463374607431768211455 32 32 [(16776975,11)] (by decide +kernel) (bc (trC 0xc32052462c728830934a3cb38c40d44e4cf4905115525d3594 z405 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z454 : V 16777215 1485952 a60 11 := pz 1485952 15291263 340282366920938463463374607431768211455 32 32 [(16776975,11)] (by decide +kernel) (bc (trC 0x2052462872c830934a38b3cc40d44e48f4d05115525935d4 z407 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a61:List Nat:=[15,240,3840,983040,15728640,1118481,2236962,4473924,8947848]
lemma z455 : V 16777215 8115840 a61 11 := pz 8115840 8661375 22300745198530623141535718272648361505980415 32 32 [(16777200,11)] (by decide +kernel) (bc (trC 0x1011421831c42052462872c830934a38b3cc40d44e48f4d05115525935d4 z433 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a62:List Nat:=[63,4032,16515072,532610,1065220,2130440,4260880,8521760]
lemma z456 : V 16777215 15287840 a62 11 := pz 15287840 1489375 43556142965880123323311949751266331066367 32 32 [(16244605,11)] (by decide +kernel) (bc (trC 0x820c31041451862072482892ca48b50c54d58e5cf5505d15525d3554 z414 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a63:List Nat:=[4032,258048,16515072,532610,1065220,2130440,4260880,8521760]
def t457_1:TreeB:=(.branch 40 (.leaf (6123543,6,[532482,1142788,4259856,6029312])) (.leaf (13897077,7,[3392,1048836,4195344,8392032,13893632])))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o457_1:treeOK 16777215 12297008 t457_1=true:=by decide +kernel
def t457:TreeB:=t457_1
lemma o457:treeOK 16777215 12297008 t457=true:=o457_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z457 : V 16777215 12297008 a63 11 := prove_submatASVX (Q:=12297008) (M:=16777215) (A:=a63) (K:=11) (target:=12297008) (ngoal:=4480207) (m60:=22300745198530623141535718272648361505980415) (guard:=142971416741920) (binit:=147439273519202) (lanes:=[(16773183,9),(16519167,10),(262143,9),(16244605,10),(15711995,10),(14646775,10),(12516335,10),(8255455,10)]) (speedPick (marker5 t457) o457) (by decide +kernel) (bc (trC 0x823073883493ca40b44c48d50e4cf5505915d2 z397 (by decide +kernel)) (bc (trC 0x1811c22832c420524648d4ce58f5d0511552 z396 (by decide +kernel)) (bc (trC 0x0 z395 (by decide +kernel)) (bc (trC 0x820c31041453063873c840944a38b40c44d38e40f4905115525935d4 z438 (by decide +kernel)) (bc (trC 0x1811c22832c42451861c72482492ca48b4cc58d5ce54f5905d15d25d3594 z418 (by decide +kernel)) (bc (trC 0x1811c22832c42051861c720828a48b4cc58d5ce50f5905d15d25d3514 z416 (by decide +kernel)) (bc (trC 0x1451861c72082492ca30b34c38d3ce44f4904d15125535d4 z417 (by decide +kernel)) (bc (trC 0x1861c720824928a30b34c38d3ce40f4904d1512553594 z415 (by decide +kernel)) ball_nil)))))))) (by decide +kernel)
abbrev a64:List Nat:=[63,258048,16515072,532610,1065220,2130440,4260880,8521760]
lemma z458 : V 16777215 13390448 a64 11 := pz 13390448 3386767 1393796574908163946345982392040522594123775 32 32 [(8255455,11)] (by decide +kernel) (bc (trC 0x1861c720824928a30b34c38d3ce40f4904d1512553594 z421 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z459 : V 16777215 11293296 a64 11 := pz 11293296 5483919 1393796574908163946345982392040522594123775 32 32 [(14646775,11)] (by decide +kernel) (bc (trC 0x1041451861c72082892ca30b34c38d40e44f4904d15125935d4 z440 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z460 : V 16777215 12014192 a64 11 := pz 12014192 4763023 22300745198530623141535718272648361505980415 32 32 [(14646775,11)] (by decide +kernel) (bc (trC 0x1041451861c72082892ca48b4cc50d58e5cf5105915d25935d4 z441 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a65:List Nat:=[15,240,3840,61440,983040,1118481,2236962,4473924,8947848]
lemma z461 : V 16777215 15964744 a65 11 := pz 15964744 812471 22300745198530623141535718272648361505980415 32 32 [(16777200,11)] (by decide +kernel) (bc (trC 0x1011421c31842052462c728830934a3cb38c40d44e4cf4905115525d3594 z432 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a66:List Nat:=[15,240,3840,61440,2236962,4473924,8947848]
lemma z462 : V 16777215 7821800 a66 11 := pz 7821800 8955415 1393796574908163946345982392040522594123775 2233928386592 2372474902625 [(16777200,10),(16776975,10),(16773375,10),(16715775,10),(14540253,9),(12303291,10),(7829367,9)] (by decide +kernel) (bc (trC 0x1011421c31843053463c73882cb40d44e4cf4905115525d3594 z448 (by decide +kernel)) (bc (trC 0x2052462872c830934a38b3cc40d44e48f4d05115525935d4 z436 (by decide +kernel)) (bc (trC 0x30934a38b3cc40d44e48f4d05115525935d4 z435 (by decide +kernel)) (bc (trC 0x40d44e48f4d05115525935d4 z434 (by decide +kernel)) (bc (trC 0x820c31041851c62072882c940a48b4cc50d58e5cf5105d1512 z400 (by decide +kernel)) (bc (trC 0xc31041451c63073483c93ca3cb40d44e4cf5105515d2 z399 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c40d44e48f510551592 z394 (by decide +kernel)) ball_nil))))))) (by decide +kernel)
lemma z463 : V 16777215 4117601 a63 11 := pz 4117601 12659614 22300745198530623141535718272648361505980415 32 32 [(14646775,11)] (by decide +kernel) (bc (trC 0x1041451861c72082892ca30b34c38d40e44f4904d15125935d4 z449 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a67:List Nat:=[63,4032,258048,532610,1065220,2130440,4260880,8521760]
lemma z464 : V 16777215 4117601 a67 12 := pz 4117601 12659614 22300745198530623141535718272648361505980415 32 32 [(14646775,12)] (by decide +kernel) (bc (trC 0x1041451861c72082892ca30b34c38d40e44f4904d15125935d4 z450 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a68:List Nat:=[63,4032,258048,16515072,532610,1065220,2130440,4260880,8521760]
lemma z465 : V 16777215 4028001 a68 11 := pz 4028001 12749214 11150372599265311570767859136324180752990207 32 32 [(15711995,11)] (by decide +kernel) (bc (trC 0xc31041451861c72482892ca30b34c3cd40e44f4904d15525935d4 z452 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a69:List Nat:=[992,31744,1015808,32505856,2164802,4329604,8659208,17318416]
def t466_1:TreeB:=(.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (7347431,4,[2104546,4198532,5248005,7340032])) (.branch 80 (.leaf (473550,6,[14336,68034,135300,270600,458752])) (.leaf (492015,5,[66018,131204,262408,491652])))) (.branch 160 (.leaf (623219,3,[66146,524816,622592])) (.branch 200 (.leaf (439725,5,[416,13728,135300,270600,425984])) (.leaf (22708245,3,[4882436,17301520,22020096]))))) (.branch 360 (.branch 280 (.leaf (372075,4,[67938,76866,270600,360448])) (.branch 320 (.leaf (439309,3,[13312,270344,430084])) (.leaf (22197,3,[672,4228,16912,21504])))) (.branch 400 (.leaf (371723,3,[11264,67586,270344,360448])) (.branch 440 (.leaf (13644813,3,[13312,4198404,13639688])) (.leaf (473550,6,[14336,67650,135620,270600,458752])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (22197,3,[4772,16912,21504])) (.branch 560 (.leaf (19923571,2,[2097762,16777744,19922944])) (.leaf (19923571,3,[608,2097218,16777744,19922944])))) (.branch 640 (.leaf (371723,3,[76802,270344,360448])) (.branch 680 (.leaf (642067,3,[84994,540688,622592])) (.leaf (371723,4,[76802,101379,360448]))))) (.branch 840 (.branch 760 (.leaf (360811,3,[352,65602,262408,360448])) (.branch 800 (.leaf (15855,5,[2114,4580,8456,15426])) (.leaf (709653,3,[21504,540688,692228])))) (.branch 880 (.leaf (13741,3,[416,4228,8456,13312])) (.branch 920 (.leaf (439309,3,[13312,135172,270344,430084])) (.leaf (11894795,4,[98307,360448,2162690])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o466_1:treeOK 33554431 23950080 t466_1=true:=by decide +kernel
def t466:TreeB:=t466_1
lemma o466:treeOK 33554431 23950080 t466=true:=o466_1
abbrev c466q:ℕ:=22835963083295358096932575511191922182123945983
abbrev c466f (k : ℕ) (s : St) : Bool := !vetoF (speedB t466 (marker5 t466)) 33554431 23950080 9604351 c466q 142971416741920 k s.ls s.pz s.ws
abbrev c466L : List St := (((mkInpwA 33554431 23950080 [(33553439,9),(33522687,9),(32538623,9),(1048575,8),(31389629,8),(29224827,8),(24895223,9),(16236015,8)] a69).sublists.filter (okRoot c466q 142971416741920 151838410807393 10)).map (fun l => (⟨0, Nat.sub 151838410807393 (sumC l), l⟩ : St)))
abbrev c466Y1 : List St := (c466L).flatMap (kidsL 33554431 c466q 142971416741920 9)
lemma c466h2 : ((c466Y1.take 6)).all (c466f 9) = true := by decide +kernel
abbrev c466Y3 : List St := (((c466Y1.drop 6).take 1)).flatMap (kidsL 33554431 c466q 142971416741920 8)
lemma c466h4 : ((c466Y3.take 8)).all (c466f 8) = true := by decide +kernel
lemma c466h5 : ((c466Y3.drop 8)).all (c466f 8) = true := by decide +kernel
lemma c466h6 : (c466Y3).all (c466f 8) = true := (all_first c466Y3 (c466f 8) 8 c466h4 c466h5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c466h7 : (((c466Y1.drop 6).take 1)).all (c466f 9) = true :=
  expandV (speedB t466 (marker5 t466)) 33554431 23950080 9604351 c466q 142971416741920 6 (((c466Y1.drop 6).take 1)) (by decide +kernel) c466h6
lemma c466h8 : (((c466Y1.drop 7).take 6)).all (c466f 9) = true := by decide +kernel
lemma c466h9 : ((c466Y1.drop 13)).all (c466f 9) = true := by decide +kernel
lemma c466h10 : (c466Y1).all (c466f 9) = true := (all_first c466Y1 (c466f 9) 6 c466h2 (all_next c466Y1 (c466f 9) 6 1 c466h7 (all_next c466Y1 (c466f 9) 7 6 c466h8 c466h9)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c466h11 : (c466L).all (c466f 10) = true :=
  expandV (speedB t466 (marker5 t466)) 33554431 23950080 9604351 c466q 142971416741920 7 (c466L) (by decide +kernel) c466h10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z466 : V 33554431 23950080 a69 10 := prove_submatASVX (Q:=23950080) (M:=33554431) (A:=a69) (K:=10) (target:=23950080) (ngoal:=9604351) (m60:=22835963083295358096932575511191922182123945983) (guard:=142971416741920) (binit:=151838410807393) (lanes:=[(33553439,9),(33522687,9),(32538623,9),(1048575,8),(31389629,8),(29224827,8),(24895223,9),(16236015,8)]) (speedPick (marker5 t466) o466) (by decide +kernel) (bc (trC 0x2862c730834938a3cb40c44d48e4cf5105515925d3614 z411 (by decide +kernel)) (bc (trC 0x821c73cb44c40d48e4cf5105915525d3614 z410 (by decide +kernel)) (bc (trC 0x5105515925d3614 z410 (by decide +kernel)) (bc (trC 0x0 z409 (by decide +kernel)) (bc (trC 0x820c31041451c62072483c944a48b4cc50d58e5cf6104915125935d4 z406 (by decide +kernel)) (bc (trC 0xc31041451862072482892ca34b38c50d54e5cf610611612 z406 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c3cd40e44f4d0511552593614 z403 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c3cd40e44f4905115525935d4 z402 (by decide +kernel)) ball_nil)))))))) c466h11
abbrev a70:List Nat:=[31,992,31744,32505856,2164802,4329604,8659208,17318416]
abbrev c467q:ℕ:=91343852333181432387730302044767688728495783935
abbrev c467f (k : ℕ) (s : St) : Bool := !vetoF (fun _ _ => false) 33554431 28537616 5016815 c467q 142971416741920 k s.ls s.pz s.ws
abbrev c467L : List St := (((mkInpwA 33554431 28537616 [(33554400,11),(33553439,11),(33522687,11),(1048575,11),(31389629,11),(29224827,9),(24895223,11),(16236015,11)] a70).sublists.filter (okRoot c467q 142971416741920 147441420998753 12)).map (fun l => (⟨0, Nat.sub 147441420998753 (sumC l), l⟩ : St)))
abbrev c467Y1 : List St := (c467L).flatMap (kidsL 33554431 c467q 142971416741920 11)
lemma c467h2 : ((c467Y1.take 3)).all (c467f 11) = true := by decide +kernel
lemma c467h3 : ((c467Y1.drop 3)).all (c467f 11) = true := by decide +kernel
lemma c467h4 : (c467Y1).all (c467f 11) = true := (all_first c467Y1 (c467f 11) 3 c467h2 c467h3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c467h5 : (c467L).all (c467f 12) = true :=
  expandV (fun _ _ => false) 33554431 28537616 5016815 c467q 142971416741920 9 (c467L) (by decide +kernel) c467h4
lemma z467 : V 33554431 28537616 a70 12 := pz 28537616 5016815 91343852333181432387730302044767688728495783935 142971416741920 147441420998753 [(33554400,11),(33553439,11),(33522687,11),(1048575,11),(31389629,11),(29224827,9),(24895223,11),(16236015,11)] (by decide +kernel) (bc (trC 0x1411821c32042452862c730834938a3cb40c44d48e4cf5105515925d3614 z439 (by decide +kernel)) (bc (trC 0xc20c33c64874084494ca34c34d5105d1552593614 z420 (by decide +kernel)) (bc (trC 0x821c73cb44c40d48e4cf5105915525d3614 z413 (by decide +kernel)) (bc (trC 0x0 z412 (by decide +kernel)) (bc (trC 0xc21043c54864474c848948a4cb48c4cd4cf4d05115d2593614 z428 (by decide +kernel)) (bc (trC 0xc20c31043c54864074c848948a40b48c40d48f4905115d2553614 z425 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c3cd40e44f4d0511552593614 z422 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c3cd40e44f4905115525935d4 z404 (by decide +kernel)) ball_nil)))))))) c467h5
abbrev a71:List Nat:=[31,31744,1015808,32505856,2164802,4329604,8659208,17318416]
lemma z468 : V 33554431 12162352 a71 11 := pz 12162352 21392079 22835963083295358096932575511191922182123945983 32 32 [(16236015,11)] (by decide +kernel) (bc (trC 0x821451c62083c944a40b48c50d58e54f5d0512594 z408 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z469 : V 33554431 28939568 a71 11 := pz 28939568 4614863 91343852333181432387730302044767688728495783935 32 32 [(16236015,11)] (by decide +kernel) (bc (trC 0x821451c62083c944a40b48c50d58e54f5d0512594 z408 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z470 : V 33554431 28939320 a71 11 := pz 28939320 4615111 91343852333181432387730302044767688728495783935 32 32 [(1048575,11)] (by decide +kernel) (bc (trC 0x0 z440 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a72:List Nat:=[31,992,1015808,32505856,2164802,4329604,8659208,17318416]
lemma z471 : V 33554431 25007160 a72 11 := pz 25007160 8547271 91343852333181432387730302044767688728495783935 32 32 [(33553439,11)] (by decide +kernel) (bc (trC 0x2862c730834938a3cb40c44d48e4cf5105515925d3614 z442 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z472 : V 33554431 3839800 a72 11 := pz 3839800 29714631 91343852333181432387730302044767688728495783935 32 32 [(31389629,11)] (by decide +kernel) (bc (trC 0x820c31045055865c760858960a58b60c58d58e58f590591 z447 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a73:List Nat:=[63,258048,16515072,1056964608,34087042,68174084,136348168,272696336,545392672]
lemma z473 : V 1073741823 787008544 a73 12 := pz 787008544 286733279 3369993333393829974333376885877453834204643052817571560137951281151 32 32 [(1073741760,12)] (by decide +kernel) (bc (trC 0x1811c22032442852c63073483893ca40b44c48d4ce50f5505915d26136546956d6717758 z457 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a74:List Nat:=[31,992,31744,32505856,1040187392,69273666,138547332,277094664,554189328]
lemma z474 : V 1073741823 800289552 a74 13 := pz 800289552 273452271 26959946667150639794667015087019630673637144422540572481103610249215 32 32 [(33554431,13)] (by decide +kernel) (bc (trC 0x0 z467 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev c475q:ℕ:=26959946667150639794667015087019630673637144422540572481103610249215
abbrev c475f (k : ℕ) (s : St) : Bool := !vetoF (fun _ _ => false) 1073741823 734810736 338931087 c475q 9150170671482912 k s.ls s.pz s.ws
abbrev c475L : List St := (((mkInpwA 1073741823 734810736 [(1073741760,12),(1073483775,12),(1057226751,12),(16777215,12),(1039654781,12),(1005567739,12),(937393655,12),(801045487,12),(528349151,12)] a73).sublists.filter (okRoot c475q 9150170671482912 9436113504966753 13)).map (fun l => (⟨0, Nat.sub 9436113504966753 (sumC l), l⟩ : St)))
abbrev c475Y1 : List St := (c475L).flatMap (kidsL 1073741823 c475q 9150170671482912 12)
lemma c475h2 : ((c475Y1.take 2)).all (c475f 12) = true := by decide +kernel
lemma c475h3 : ((c475Y1.drop 2)).all (c475f 12) = true := by decide +kernel
lemma c475h4 : (c475Y1).all (c475f 12) = true := (all_first c475Y1 (c475f 12) 2 c475h2 c475h3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c475h5 : (c475L).all (c475f 13) = true :=
  expandV (fun _ _ => false) 1073741823 734810736 338931087 c475q 9150170671482912 10 (c475L) (by decide +kernel) c475h4
lemma z475 : V 1073741823 734810736 a73 13 := pz 734810736 338931087 26959946667150639794667015087019630673637144422540572481103610249215 9150170671482912 9436113504966753 [(1073741760,12),(1073483775,12),(1057226751,12),(16777215,12),(1039654781,12),(1005567739,12),(937393655,12),(801045487,12),(528349151,12)] (by decide +kernel) (bc (trC 0x1812821c32c420524630740834944a38b3cc60d70e64f7506916d25945955d6 z463 (by decide +kernel)) (bc (trC 0x8220848d50e4cf5505915d26136946556d6717758 z460 (by decide +kernel)) (bc (trC 0x6136546956d6717758 z459 (by decide +kernel)) (bc (trC 0x0 z458 (by decide +kernel)) (bc (trC 0x820c31041454865075485895ca50b58c5cd50e58f6106916d27137545d55966176986d9 z472 (by decide +kernel)) (bc (trC 0xc31041453063473c840944a34b3cc44d3cf4904d15525935d46156566d7718759 z471 (by decide +kernel)) (bc (trC 0x1041451861c72082892ca30b34c38d40e44f610651692713754715756717718719 z470 (by decide +kernel)) (bc (trC 0x1451861c72082492ca30b34c38d3ce44f4904d15125535d46156566976d8759 z469 (by decide +kernel)) (bc (trC 0x1861c720824928a30b34c38d3ce40f4904d15125535946156566976d8719 z468 (by decide +kernel)) ball_nil))))))))) c475h5
lemma zk2015 : V 46182346795 9672077314 (inpA 2015) 10 := trC 0x1410c21434453c63073488c984a78b7cc5cd54e48f4d0 z340 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2015 : root 2015 := killP (Ms:=46182346795) (Ks:=10) (by decide +kernel) zk2015
lemma zk2031 : V 732871360 176173632 (inpA 2031) 10 := trC 0x7416026436c42c51861c724844930a34b3cc5cd48e4cf550 z363 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2031 : root 2031 := killP (Ms:=732871360) (Ks:=10) (by decide +kernel) zk2031
lemma zk2039 : V 41886316992 1082159424 (inpA 2039) 10 := trC 0x8c17c28037842c51c620720844934a38b30c5cd4ce50f490 z349 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2039 : root 2039 := killP (Ms:=41886316992) (Ks:=10) (by decide +kernel) zk2039
lemma zk2043 : V 732871360 176173632 (inpA 2043) 10 := trC 0x4413c23433042c52461c77496ca64b60c5cd54e4cf490 z363 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2043 : root 2043 := killP (Ms:=732871360) (Ks:=10) (by decide +kernel) zk2043
lemma zk2045 : V 11451115 8401474 (inpA 2045) 10 := trC 0x1410c21434453c63073482c930b34c5cd54e48f4d0 z340 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2045 : root 2045 := killP (Ms:=11451115) (Ks:=10) (by decide +kernel) zk2045
lemma zk2046 : V 41886317031 1082159426 (inpA 2046) 11 := trC 0x8c18027c37841457c68078c82c92ca8cb80c44d38e4505d15124d3 z426 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2046 : root 2046 := killP (Ms:=41886317031) (Ks:=11) (by decide +kernel) zk2046
abbrev us2047:List Nat:=[63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,558482096648,1116964193296]
lemma ze2047_0 : V 2405181829155 2199023267842 us2047 7 := trC 0x141142143444305346a47908949 z34 (by decide +kernel)
lemma ze2047_1 : V 2405190860835 68727865346 us2047 7 := trC 0xa41942903144945a465c74c8489 z24 (by decide +kernel)
lemma ze2047_2 : V 2886229033002 549764202498 us2047 7 := trC 0xa419429c31449455c74c8549 z24 (by decide +kernel)
lemma ze2047_3 : V 2405190863040 137447342144 us2047 7 := trC 0xa419029432c41851c65c74884c9 z24 (by decide +kernel)
lemma ze2047_4 : V 2405181831395 2267742744642 us2047 8 := trC 0x2c11c21831441c52c6447348309a4a94b90c z135 (by decide +kernel)
lemma ze2047_5 : V 2405181831395 2336462221378 us2047 8 := trC 0x1411421432c41851c6447308349a4a90b94c z135 (by decide +kernel)
lemma ze2047_6 : V 2405190863075 206166818882 us2047 8 := trC 0x1411421432c41851c6a479089495ca48b4cc z131 (by decide +kernel)
lemma ze2047_7 : V 2405191006435 2405190086722 us2047 9 := trC 0x1411421432c41851c64473083495ca48b4cca4d90e94f z284 (by decide +kernel)
lemma ze2047_8 : V 2955670371051 176173634 us2047 11 := trC 0xa419c2903944145946a479c84493ca30b34c74d6ce60f6506d1652a539d45d5a579d8 z454 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2047 : root 2047 := extension 2047 6 us2047 (fun w:Nat=>if w=1090785345 then 69810262081 else if w=2181570690 then 139620524162 else if w=4363141380 then 279241048324 else if w=8726282760 then 558482096648 else if w=17452565520 then 1116964193296 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2405181829155,2199023267842,7),(2405190860835,68727865346,7),(2886229033002,549764202498,7),(2405190863040,137447342144,7),(2405181831395,2267742744642,8),(2405181831395,2336462221378,8),(2405190863075,206166818882,8),(2405191006435,2405190086722,9),(2955670371051,176173634,11)]) (by decide +kernel) (bc ze2047_0 (bc ze2047_1 (bc ze2047_2 (bc ze2047_3 (bc ze2047_4 (bc ze2047_5 (bc ze2047_6 (bc ze2047_7 (bc ze2047_8 ball_nil))))))))))
lemma zk3039 : V 61218459705 9676328976 (inpA 3039) 10 := trC 0x8818c284378478788840944a3cb30c58d5ce54f490 z375 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3039 : root 3039 := killP (Ms:=61218459705) (Ks:=10) (by decide +kernel) zk3039
lemma zk3055 : V 62174761017 10078982160 (inpA 3055) 11 := trC 0x8818c278384488784870974a60b6cc40d44e40f5915d2554 z446 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3055 : root 3055 := killP (Ms:=62174761017) (Ks:=11) (by decide +kernel) zk3055
lemma zk3063 : V 14646775 12678482 (inpA 3063) 11 := trC 0x1011021445864875085c94ca48c5cd48e50f4105d1512513514 z451 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3063 : root 3063 := killP (Ms:=14646775) (Ks:=11) (by decide +kernel) zk3063
lemma zk3067 : V 62174760960 10078982144 (inpA 3067) 10 := trC 0x8818c28437844054463c730870974a6cb60c58d5ce54f490 z379 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3067 : root 3067 := killP (Ms:=62174760960) (Ks:=10) (by decide +kernel) zk3067
abbrev us3069:List Nat:=[68719476799,137439211520,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,34905131040]
lemma ze3069_0 : V 68719476752 16 us3069 4 := trC 0x901102 z3 (by decide +kernel)
lemma ze3069_1 : V 2199023256576 1024 us3069 4 := trC 0xa41282 z2 (by decide +kernel)
lemma ze3069_2 : V 137439019008 65536 us3069 4 := trC 0x941402 z3 (by decide +kernel)
lemma ze3069_3 : V 274882101248 4194304 us3069 4 := trC 0x981582 z3 (by decide +kernel)
lemma ze3069_4 : V 2680072109039 2680068010818 us3069 12 := trC 0x9010c290390414590698754848950a5cb4cc94d3ce94f950451952a53514995a56997a58 z464 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3069 : root 3069 := extension 3069 6 us3069 (fun w:Nat=>if w=63 then 68719476799 else if w=258048 then 137439211520 else if w=16515072 then 274894422016 else if w=1056964608 then 550812778496 else if w=67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(68719476752,16,4),(2199023256576,1024,4),(137439019008,65536,4),(274882101248,4194304,4),(2680072109039,2680068010818,12)]) (by decide +kernel) (bc ze3069_0 (bc ze3069_1 (bc ze3069_2 (bc ze3069_3 (bc ze3069_4 ball_nil))))))
abbrev us3070:List Nat:=[68719480768,137439211520,274894422016,550812778496,1167157362688,2200114040897,4400228081794,8800456163588,17600912327176,35219277219872]
lemma ze3070_0 : V 68719477760 1024 us3070 4 := trC 0x901282 z3 (by decide +kernel)
lemma ze3070_1 : V 137439019008 65536 us3070 4 := trC 0x941402 z3 (by decide +kernel)
lemma ze3070_2 : V 274882101248 4194304 us3070 4 := trC 0x981582 z3 (by decide +kernel)
lemma ze3070_3 : V 1116691496960 1099511627776 us3070 4 := trC 0x881a02 z3 (by decide +kernel)
lemma ze3070_4 : V 131942402215680 105553519003392 us3070 10 := trC 0x4014423c33847057466c76882892ca2cbb8db4eb0fad0 z390 (by decide +kernel)
lemma ze3070_5 : V 2199023255553 2199023255552 us3070 4 := trC 0xa42 z1 (by decide +kernel)
lemma ze3070_6 : V 4398046511106 2 us3070 4 := trC 0xa81 z1 (by decide +kernel)
lemma ze3070_7 : V 8796093022212 8796093022208 us3070 4 := trC 0x81ac2 z1 (by decide +kernel)
lemma ze3070_8 : V 17592186044424 17592186044416 us3070 4 := trC 0xc1b02 z1 (by decide +kernel)
lemma ze3070_9 : V 70368744177680 16 us3070 4 := trC 0xb81102 z0 (by decide +kernel)
lemma ze3070_10 : V 140169491446720 75257499120448 us3070 13 := trC 0xa018028c37c4845786b87ac8b49a8ab0ba4c98d50e5cf4d0551492913b54a55ad6a97b98959b9a91ba5cb5d99e z475 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3070 : root 3070 := extension 3070 11 us3070 (fun w:Nat=>if w=4032 then 68719480768 else if w=258048 then 137439211520 else if w=16515072 then 274894422016 else if w=1056964608 then 550812778496 else if w=67645734912 then 1167157362688 else if w=1090785345 then 2200114040897 else if w=2181570690 then 4400228081794 else if w=4363141380 then 8800456163588 else if w=8726282760 then 17600912327176 else if w=34905131040 then 35219277219872 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(68719477760,1024,4),(137439019008,65536,4),(274882101248,4194304,4),(1116691496960,1099511627776,4),(131942402215680,105553519003392,10),(2199023255553,2199023255552,4),(4398046511106,2,4),(8796093022212,8796093022208,4),(17592186044424,17592186044416,4),(70368744177680,16,4),(140169491446720,75257499120448,13)]) (by decide +kernel) (bc ze3070_0 (bc ze3070_1 (bc ze3070_2 (bc ze3070_3 (bc ze3070_4 (bc ze3070_5 (bc ze3070_6 (bc ze3070_7 (bc ze3070_8 (bc ze3070_9 (bc ze3070_10 ball_nil))))))))))))
abbrev us3071:List Nat:=[63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,558482096648,1134416758816]
lemma ze3071_0 : V 2405186666515 206162624530 us3071 7 := trC 0xa419029435844854c6487a48909 z53 (by decide +kernel)
lemma ze3071_1 : V 2886224838682 687198961682 us3071 7 := trC 0xa419c29435845454c65475889c9 z53 (by decide +kernel)
lemma ze3071_2 : V 2844342194176 2758442815488 us3071 7 := trC 0x881782843a449059c64073083c9 z59 (by decide +kernel)
lemma ze3071_3 : V 2844761522176 2277809061888 us3071 7 := trC 0x881842783a449c59067076c8609 z59 (by decide +kernel)
lemma ze3071_4 : V 2405186667731 68723672146 us3071 8 := trC 0xa419429035844c54862872894ca94ba4c z173 (by decide +kernel)
lemma ze3071_5 : V 2886224840346 549760009746 us3071 8 := trC 0xa419429c35844c55462872494ca94b58c z173 (by decide +kernel)
lemma ze3071_6 : V 3917010411072 3298534954560 us3071 8 := trC 0x4013c2443304a459c6a079082892cba0c z244 (by decide +kernel)
lemma ze3071_7 : V 3504706686144 2336474793024 us3071 8 := trC 0xa41a029039442852c65895ca48b4cc z242 (by decide +kernel)
lemma ze3071_8 : V 2983928639488 2208687009792 us3071 8 := trC 0x8817c2843784a459469c790840934a3cb30c z200 (by decide +kernel)
lemma ze3071_9 : V 2844761626201 10066400848 us3071 10 := trC 0xa419c2903884845786847888a4940a3cb30c70d6ce60f852 z393 (by decide +kernel)
lemma ze3071_10 : V 2844768178201 2827569139728 us3071 10 := trC 0x88184278310488658754848940a3cb30c70d6ce60fa509d1912 z401 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3071 : root 3071 := extension 3071 6 us3071 (fun w:Nat=>if w=1090785345 then 69810262081 else if w=2181570690 then 139620524162 else if w=4363141380 then 279241048324 else if w=8726282760 then 558482096648 else if w=34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2405186666515,206162624530,7),(2886224838682,687198961682,7),(2844342194176,2758442815488,7),(2844761522176,2277809061888,7),(2405186667731,68723672146,8),(2886224840346,549760009746,8),(3917010411072,3298534954560,8),(3504706686144,2336474793024,8),(2983928639488,2208687009792,8),(2844761626201,10066400848,10),(2844768178201,2827569139728,10)]) (by decide +kernel) (bc ze3071_0 (bc ze3071_1 (bc ze3071_2 (bc ze3071_3 (bc ze3071_4 (bc ze3071_5 (bc ze3071_6 (bc ze3071_7 (bc ze3071_8 (bc ze3071_9 (bc ze3071_10 ball_nil))))))))))))
lemma zk3551 : V 32220241950 8594219026 (inpA 3551) 10 := trC 0x5415024c35845854c65075883c938a34b40c84d80e7cf890 z349 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3551 : root 3551 := killP (Ms:=32220241950) (Ks:=10) (by decide +kernel) zk3551
lemma zk3567 : V 16357848000 9831478080 (inpA 3567) 10 := trC 0x3c13823433048458067c77886c968a64b60c68d6ce78f7d0 z383 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3567 : root 3567 := killP (Ms:=16357848000) (Ks:=10) (by decide +kernel) zk3567
lemma zk3575 : V 49404370990 8598347778 (inpA 3575) 10 := trC 0xc10821431445455065c74c83c938a44b34c84d80e8cf7d0 z328 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3575 : root 3575 := killP (Ms:=49404370990) (Ks:=10) (by decide +kernel) zk3575
lemma zk3579 : V 49404373888 8598348544 (inpA 3579) 10 := trC 0x5414c25035c43c53463874488497ca80b8cc7cd44e84f8d0 z351 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3579 : root 3579 := killP (Ms:=49404373888) (Ks:=10) (by decide +kernel) zk3579
abbrev us3581:List Nat:=[63,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,567208379408,1134416758816]
lemma ze3581_0 : V 68719476800 64 us3581 4 := trC 0x901182 z1 (by decide +kernel)
lemma ze3581_1 : V 137438953600 137438953472 us3581 4 := trC 0x1c1942 z1 (by decide +kernel)
lemma ze3581_2 : V 274877907200 256 us3581 4 := trC 0x981202 z1 (by decide +kernel)
lemma ze3581_3 : V 2199023256064 512 us3581 4 := trC 0xa41242 z0 (by decide +kernel)
lemma ze3581_4 : V 2696417440719 2552452117314 us3581 11 := trC 0xc10820c33c53863073486c968a60b64c84d80e78f7d06916d2853814a55996917958 z462 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3581 : root 3581 := extension 3581 6 us3581 (fun w:Nat=>if w=1090785345 then 69810262081 else if w=2181570690 then 139620524162 else if w=4363141380 then 279241048324 else if w=17452565520 then 567208379408 else if w=34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(68719476800,64,4),(137438953600,137438953472,4),(274877907200,256,4),(2199023256064,512,4),(2696417440719,2552452117314,11)]) (by decide +kernel) (bc ze3581_0 (bc ze3581_1 (bc ze3581_2 (bc ze3581_3 (bc ze3581_4 ball_nil))))))
lemma zk3582 : V 62292233914 8602519058 (inpA 3582) 10 := trC 0xc11421431045455c64c75888498ca7cb88c8cd88e58f7d0 z365 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3582 : root 3582 := killP (Ms:=62292233914) (Ks:=10) (by decide +kernel) zk3582
abbrev us3583:List Nat:=[63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,567208379408,1134416758816]
lemma ze3583_0 : V 2405181730827 2199023267842 us3583 7 := trC 0xc10c20c33c4305346a47908949 z34 (by decide +kernel)
lemma ze3583_1 : V 2626372501518 283467841538 us3583 7 := trC 0xa419429839459868477c8809 z24 (by decide +kernel)
lemma ze3583_2 : V 2611340174208 2336462234368 us3583 7 := trC 0x3c1382343a44985946247208 z59 (by decide +kernel)
lemma ze3583_3 : V 3435984849536 137447342592 us3583 7 := trC 0xa41a029435445c54c62472c82c9 z24 (by decide +kernel)
lemma ze3583_4 : V 3436678482560 1237118353920 us3583 7 := trC 0xa41a029432442c51c66c7748649 z53 (by decide +kernel)
lemma ze3583_5 : V 2405366280192 2267910516736 us3583 7 := trC 0x3c1342303a449459066c7648609 z59 (by decide +kernel)
lemma ze3583_6 : V 2626607440768 8757732096 us3583 9 := trC 0xa419429833c43453868477c88097cb80c6cd64e68f z259 (by decide +kernel)
lemma ze3583_7 : V 2626607440768 2620097848064 us3583 9 := trC 0x3c13423838447c58062476ca64b68ca4d94e98f z300 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3583 : root 3583 := extension 3583 6 us3583 (fun w:Nat=>if w=1090785345 then 69810262081 else if w=2181570690 then 139620524162 else if w=4363141380 then 279241048324 else if w=17452565520 then 567208379408 else if w=34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2405181730827,2199023267842,7),(2626372501518,283467841538,7),(2611340174208,2336462234368,7),(3435984849536,137447342592,7),(3436678482560,1237118353920,7),(2405366280192,2267910516736,7),(2626607440768,8757732096,9),(2626607440768,2620097848064,9)]) (by decide +kernel) (bc ze3583_0 (bc ze3583_1 (bc ze3583_2 (bc ze3583_3 (bc ze3583_4 (bc ze3583_5 (bc ze3583_6 (bc ze3583_7 ball_nil)))))))))
abbrev us3807:List Nat:=[68719476799,137438957504,274878164992,549772328960,1100568592384,2200114040897,4400228081794,8804819304968,17609638609936,35219277219872]
lemma ze3807_0 : V 68719476740 68719476736 us3807 4 := trC 0x81902 z3 (by decide +kernel)
lemma ze3807_1 : V 137438953728 256 us3807 4 := trC 0x941202 z3 (by decide +kernel)
lemma ze3807_2 : V 274877923328 16384 us3807 4 := trC 0x981382 z3 (by decide +kernel)
lemma ze3807_3 : V 549756862464 549755813888 us3807 4 := trC 0x5019c2 z3 (by decide +kernel)
lemma ze3807_4 : V 1099578736640 1099511627776 us3807 4 := trC 0x681a02 z3 (by decide +kernel)
lemma ze3807_5 : V 2200096997376 1073741824 us3807 4 := trC 0xa41782 z1 (by decide +kernel)
lemma ze3807_6 : V 4400193994752 4398046511104 us3807 4 := trC 0x7c1a82 z1 (by decide +kernel)
lemma ze3807_7 : V 70373039144960 70368744177664 us3807 4 := trC 0x801b82 z0 (by decide +kernel)
lemma ze3807_8 : V 8804682956800 8589934592 us3807 4 := trC 0xac1842 z1 (by decide +kernel)
lemma ze3807_9 : V 17609365913600 17592186044416 us3807 4 := trC 0x881b02 z1 (by decide +kernel)
lemma ze3807_10 : V 105484856964827 11407873619538 us3807 13 := trC 0x9c14825434c45859069c74c848958aa0b60c6cd64e70fb90a51ad2a93b149956d6b97658a5995a9dbb9cb1da1e z474 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3807 : root 3807 := extension 3807 11 us3807 (fun w:Nat=>if w=63 then 68719476799 else if w=4032 then 137438957504 else if w=258048 then 274878164992 else if w=16515072 then 549772328960 else if w=1056964608 then 1100568592384 else if w=1090785345 then 2200114040897 else if w=2181570690 then 4400228081794 else if w=8726282760 then 8804819304968 else if w=17452565520 then 17609638609936 else if w=34905131040 then 35219277219872 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(68719476740,68719476736,4),(137438953728,256,4),(274877923328,16384,4),(549756862464,549755813888,4),(1099578736640,1099511627776,4),(2200096997376,1073741824,4),(4400193994752,4398046511104,4),(70373039144960,70368744177664,4),(8804682956800,8589934592,4),(17609365913600,17592186044416,4),(105484856964827,11407873619538,13)]) (by decide +kernel) (bc ze3807_0 (bc ze3807_1 (bc ze3807_2 (bc ze3807_3 (bc ze3807_4 (bc ze3807_5 (bc ze3807_6 (bc ze3807_7 (bc ze3807_8 (bc ze3807_9 (bc ze3807_10 ball_nil))))))))))))
lemma zk3823 : V 67628437376 9038726912 (inpA 3823) 11 := trC 0x8017c28c38848455064c75c858954a68b64c74d70e6cf5905d1652693554 z419 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3823 : root 3823 := killP (Ms:=67628437376) (Ks:=11) (by decide +kernel) zk3823
lemma zk3831 : V 784001920 176186112 (inpA 3831) 10 := trC 0x5014c25435c46856466c774874a74b38d3cf450 z352 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3831 : root 3831 := killP (Ms:=784001920) (Ks:=10) (by decide +kernel) zk3831
lemma zk3835 : V 16357848015 9831478082 (inpA 3835) 11 := trC 0x810820c36856066c764880978a84b7cc38d38e3cf8116d2793654 z431 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3835 : root 3835 := killP (Ms:=16357848015) (Ks:=11) (by decide +kernel) zk3835
lemma zk3837 : V 15267324814 8757732098 (inpA 3837) 10 := trC 0x8017c28438447c58466876486c96ca64b6cc38d3cf z287 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3837 : root 3837 := killP (Ms:=15267324814) (Ks:=10) (by decide +kernel) zk3837
lemma zk3838 : V 16357848015 9831478082 (inpA 3838) 11 := trC 0x810820c36856066c764880978a84b7cc38d38e3cf8116d2793654 z430 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3838 : root 3838 := killP (Ms:=16357848015) (Ks:=11) (by decide +kernel) zk3838
abbrev us3839:List Nat:=[63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,283604189704,567208379408,1134416758816]
lemma ze3839_0 : V 2886218024342 2336462210322 us3839 7 := trC 0x81102103a449c5946207288289 z59 (by decide +kernel)
lemma ze3839_1 : V 3435973839270 1099511628034 us3839 7 := trC 0xa41942a03a049452072c9 z24 (by decide +kernel)
lemma ze3839_2 : V 2611574997006 2199191027714 us3839 7 := trC 0x810c20c36846c5646a47988949 z34 (by decide +kernel)
lemma ze3839_3 : V 3435973994880 1236950606080 us3839 7 := trC 0xa41a029432042c51c6387448349 z53 (by decide +kernel)
lemma ze3839_4 : V 3435983800704 137447342336 us3839 7 := trC 0xa41a029435045c54c62072c82c9 z24 (by decide +kernel)
lemma ze3839_5 : V 2611574997888 2336629981952 us3839 7 := trC 0x6816c2643a44985946207248249 z59 (by decide +kernel)
lemma ze3839_6 : V 3573424504832 274886311936 us3839 7 := trC 0xa41a029835045c55463874483c9 z24 (by decide +kernel)
lemma ze3839_7 : V 2611575054336 2474068959232 us3839 7 := trC 0x6816426c3a449459863873483c9 z59 (by decide +kernel)
lemma ze3839_8 : V 3435983800742 3435982225666 us3839 8 := trC 0x811421435045c54c62072c82c9a4aa0b94c z143 (by decide +kernel)
lemma ze3839_9 : V 4188615475260 3032662147088 us3839 10 := trC 0x811420c31048058c684788868974a6cb70c50d5ce54f590a51a129939d4 z423 (by decide +kernel)
lemma ze3839_10 : V 3711635745710 176186114 us3839 11 := trC 0xa41982a03944a0594694798850954a5cb4cc68d6ce74f6507516526536d46d7998 z453 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3839 : root 3839 := extension 3839 6 us3839 (fun w:Nat=>if w=1090785345 then 69810262081 else if w=2181570690 then 139620524162 else if w=8726282760 then 283604189704 else if w=17452565520 then 567208379408 else if w=34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2886218024342,2336462210322,7),(3435973839270,1099511628034,7),(2611574997006,2199191027714,7),(3435973994880,1236950606080,7),(3435983800704,137447342336,7),(2611574997888,2336629981952,7),(3573424504832,274886311936,7),(2611575054336,2474068959232,7),(3435983800742,3435982225666,8),(4188615475260,3032662147088,10),(3711635745710,176186114,11)]) (by decide +kernel) (bc ze3839_0 (bc ze3839_1 (bc ze3839_2 (bc ze3839_3 (bc ze3839_4 (bc ze3839_5 (bc ze3839_6 (bc ze3839_7 (bc ze3839_8 (bc ze3839_9 (bc ze3839_10 ball_nil))))))))))))
lemma zk3935 : V 46182346795 9672077314 (inpA 3935) 10 := trC 0x4c15424835c47c58467878c85495ca4cb84c34d3ce3cf450 z351 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3935 : root 3935 := killP (Ms:=46182346795) (Ks:=10) (by decide +kernel) zk3935
lemma zk3951 : V 16357848000 9831478080 (inpA 3951) 10 := trC 0x7c18027838441c520624864968a60b6cc34d38e z372 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3951 : root 3951 := killP (Ms:=16357848000) (Ks:=10) (by decide +kernel) zk3951
lemma zk3959 : V 41886157287 1082130754 (inpA 3959) 10 := trC 0x7c18028c37844c55065c748848948a2cb5cc80d8ce50f7d0 z328 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3959 : root 3959 := killP (Ms:=41886157287) (Ks:=10) (by decide +kernel) zk3959
lemma zk3963 : V 16357848000 9831478080 (inpA 3963) 10 := trC 0x7c18027838441c520624864968a60b6cc34d38e z373 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3963 : root 3963 := killP (Ms:=16357848000) (Ks:=10) (by decide +kernel) zk3963
lemma zk3965 : V 11451115 8401474 (inpA 3965) 10 := trC 0x4c15424835c41c52462c85495ca4cb5cc34d3ce3cf450 z351 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3965 : root 3965 := killP (Ms:=11451115) (Ks:=10) (by decide +kernel) zk3965
lemma zk3966 : V 16106189775 9663705922 (inpA 3966) 10 := trC 0x7c18028437841c520624724880984a78b7cc34d38e3cf z370 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3966 : root 3966 := killP (Ms:=16106189775) (Ks:=10) (by decide +kernel) zk3966
abbrev us3967:List Nat:=[63,4032,258048,16515072,1056964608,67645734912,69810262081,141802094852,283604189704,567208379408,1134416758816]
lemma ze3967_0 : V 3435973839270 1099511628034 us3967 7 := trC 0xa41942a031c42052c6947a082c9 z24 (by decide +kernel)
lemma ze3967_1 : V 3573412793002 1099511628290 us3967 7 := trC 0xa41982a031c42452c69872c9 z24 (by decide +kernel)
lemma ze3967_2 : V 2611340173326 412316884994 us3967 7 := trC 0xa419829439849859463473c8389 z53 (by decide +kernel)
lemma ze3967_3 : V 3367263535139 68727865346 us3967 7 := trC 0xa41a029034c45c5486a07488a49 z24 (by decide +kernel)
lemma ze3967_4 : V 3573423800362 274886295554 us3967 7 := trC 0xa41a029834c45c5546a075484c9 z24 (by decide +kernel)
lemma ze3967_5 : V 2542620684992 2473901175360 us3967 7 := trC 0x1c1182243a449059863473083c9 z59 (by decide +kernel)
lemma ze3967_6 : V 2542805189312 2267910505024 us3967 7 := trC 0x1c1242183a449859066476c8609 z59 (by decide +kernel)
lemma ze3967_7 : V 2611574997888 2336629981952 us3967 7 := trC 0x1c1242203a449859466476c8689 z59 (by decide +kernel)
lemma ze3967_8 : V 2412697878976 2200096997696 us3967 7 := trC 0x7c18027831c4205186a47948909 z34 (by decide +kernel)
lemma ze3967_9 : V 2542805234379 167785026 us3967 9 := trC 0xa419829031c4245186987a4934a3cb30c64d6ce60f z259 (by decide +kernel)
lemma ze3967_10 : V 2542805234379 2542788424258 us3967 9 := trC 0x1c12421832442451c63473c830964a6cb60ca4d98e90f z300 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3967 : root 3967 := extension 3967 6 us3967 (fun w:Nat=>if w=1090785345 then 69810262081 else if w=4363141380 then 141802094852 else if w=8726282760 then 283604189704 else if w=17452565520 then 567208379408 else if w=34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(3435973839270,1099511628034,7),(3573412793002,1099511628290,7),(2611340173326,412316884994,7),(3367263535139,68727865346,7),(3573423800362,274886295554,7),(2542620684992,2473901175360,7),(2542805189312,2267910505024,7),(2611574997888,2336629981952,7),(2412697878976,2200096997696,7),(2542805234379,167785026,9),(2542805234379,2542788424258,9)]) (by decide +kernel) (bc ze3967_0 (bc ze3967_1 (bc ze3967_2 (bc ze3967_3 (bc ze3967_4 (bc ze3967_5 (bc ze3967_6 (bc ze3967_7 (bc ze3967_8 (bc ze3967_9 (bc ze3967_10 ball_nil))))))))))))
lemma zk3999 : V 29451202560 10104156160 (inpA 3999) 10 := trC 0x4814c25435846056466c77087897ca84b88c3cf410 z358 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3999 : root 3999 := killP (Ms:=29451202560) (Ks:=10) (by decide +kernel) zk3999
lemma zk4015 : V 55629843648 1388315712 (inpA 4015) 10 := trC 0x6017426437044855c64c75887898ca7cb88c4cd88e58f7d0 z365 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4015 : root 4015 := killP (Ms:=55629843648) (Ks:=10) (by decide +kernel) zk4015
lemma zk4023 : V 54774205683 1086325842 (inpA 4023) 10 := trC 0x4814c25c35844854c64c74887897ca8cb88c4cd48e88f8d0 z365 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4023 : root 4023 := killP (Ms:=54774205683) (Ks:=10) (by decide +kernel) zk4023
lemma zk4027 : V 29444126427 10099963474 (inpA 4027) 11 := trC 0xc20c31046056c66477083093ca34b40c78d84e7cf890651892713854 z445 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4027 : root 4027 := killP (Ms:=29444126427) (Ks:=11) (by decide +kernel) zk4027
lemma zk4029 : V 732871403 176173634 (inpA 4029) 11 := trC 0xc21434855465c74c86096ca74b64c3ce44f5d16d2653 z429 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4029 : root 4029 := killP (Ms:=732871403) (Ks:=11) (by decide +kernel) zk4029
lemma zk4030 : V 54774205683 1086325842 (inpA 4030) 10 := trC 0x1421431044855c64c75887898ca7cb88c4cd88e58f7d0 z365 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4030 : root 4030 := killP (Ms:=54774205683) (Ks:=10) (by decide +kernel) zk4030
abbrev us4031:List Nat:=[63,4032,258048,16515072,1056964608,67645734912,70901047426,141802094852,283604189704,567208379408,1134416758816]
lemma ze4031_0 : V 2817498547411 2267742733394 us4031 7 := trC 0x102103a449c5906288289 z59 (by decide +kernel)
lemma ze4031_1 : V 3367254362339 1099511627842 us4031 7 := trC 0xa41902a03a449052c9 z24 (by decide +kernel)
lemma ze4031_2 : V 2542805188619 2199191027714 us4031 7 := trC 0xc20c36046c5646a47988909 z34 (by decide +kernel)
lemma ze4031_3 : V 3367254505664 1168231116864 us4031 7 := trC 0xa41a029031842c51c6307448349 z53 (by decide +kernel)
lemma ze4031_4 : V 3367263537344 68727865408 us4031 7 := trC 0xa41a029034845c54c62c82c9 z24 (by decide +kernel)
lemma ze4031_5 : V 3573423706112 274886299648 us4031 7 := trC 0xa41a029834845c55463074483c9 z24 (by decide +kernel)
lemma ze4031_6 : V 2542805233664 2474068946944 us4031 7 := trC 0x6016426c3a449059863073483c9 z59 (by decide +kernel)
lemma ze4031_7 : V 3642865138368 176173632 us4031 10 := trC 0xa41902983a044854c65475c860964a6cb74c54d5ce64f7505515d27535d4 z405 (by decide +kernel)
lemma ze4031_8 : V 2837904622803 2818576483410 us4031 9 := trC 0x4814c25834844c54c67877c888978a7cb7cca4d90e9cf z292 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4031 : root 4031 := extension 4031 6 us4031 (fun w:Nat=>if w=2181570690 then 70901047426 else if w=4363141380 then 141802094852 else if w=8726282760 then 283604189704 else if w=17452565520 then 567208379408 else if w=34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2817498547411,2267742733394,7),(3367254362339,1099511627842,7),(2542805188619,2199191027714,7),(3367254505664,1168231116864,7),(3367263537344,68727865408,7),(3573423706112,274886299648,7),(2542805233664,2474068946944,7),(3642865138368,176173632,10),(2837904622803,2818576483410,9)]) (by decide +kernel) (bc ze4031_0 (bc ze4031_1 (bc ze4031_2 (bc ze4031_3 (bc ze4031_4 (bc ze4031_5 (bc ze4031_6 (bc ze4031_7 (bc ze4031_8 ball_nil))))))))))
abbrev us4063:List Nat:=[68719476799,137438957504,274878164992,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
lemma ze4063_0 : V 2424509039762 2199023256594 us4063 7 := trC 0x9411c22839041c51c6a477c8889 z34 (by decide +kernel)
lemma ze4063_1 : V 2545841876995 2268816486402 us4063 7 := trC 0x981342303a447c5786907348989 z59 (by decide +kernel)
lemma ze4063_2 : V 2552284352521 353261064192 us4063 7 := trC 0xa41842783904905a469873c8309 z53 (by decide +kernel)
lemma ze4063_3 : V 2555505590284 77309427712 us4063 7 := trC 0xa418028439843853c6907848989 z24 (by decide +kernel)
lemma ze4063_4 : V 2820720558083 550829555714 us4063 7 := trC 0xa417c27839047c5a469c74c8489 z24 (by decide +kernel)
lemma ze4063_5 : V 3066617298944 283476230144 us4063 7 := trC 0xa418c28439c45c55469874483c9 z24 (by decide +kernel)
lemma ze4063_6 : V 2428804007318 2336462210322 us4063 8 := trC 0x901082104a458067c788894994a88b88c z200 (by decide +kernel)
lemma ze4063_7 : V 2557653082126 2551210598402 us4063 8 := trC 0x9010820c3a458068477c898938a3cb34c z244 (by decide +kernel)
lemma ze4063_8 : V 3121374670875 9667948562 us4063 10 := trC 0x9c15424834c45859064c79c854958a98b3cc40fa508517927d3894 z412 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4063 : root 4063 := extension 4063 6 us4063 (fun w:Nat=>if w=63 then 68719476799 else if w=4032 then 137438957504 else if w=258048 then 274878164992 else if w=16515072 then 549772328960 else if w=1056964608 then 1100568592384 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2424509039762,2199023256594,7),(2545841876995,2268816486402,7),(2552284352521,353261064192,7),(2555505590284,77309427712,7),(2820720558083,550829555714,7),(3066617298944,283476230144,7),(2428804007318,2336462210322,8),(2557653082126,2551210598402,8),(3121374670875,9667948562,10)]) (by decide +kernel) (bc ze4063_0 (bc ze4063_1 (bc ze4063_2 (bc ze4063_3 (bc ze4063_4 (bc ze4063_5 (bc ze4063_6 (bc ze4063_7 (bc ze4063_8 ball_nil))))))))))
abbrev us4079:List Nat:=[68719476799,137438957504,274878164992,549772328960,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
lemma ze4079_0 : V 2611390460096 2336495775808 us4079 7 := trC 0x981302343a44605646947948949 z59 (by decide +kernel)
lemma ze4079_1 : V 2886269141184 549789368384 us4079 7 := trC 0xa416026439441851c69c74884c9 z24 (by decide +kernel)
lemma ze4079_2 : V 2886388417152 687362540032 us4079 7 := trC 0xa416426c39c44c5546947249 z53 (by decide +kernel)
lemma ze4079_3 : V 2886797363328 137480896512 us4079 7 := trC 0xa417426439c45c54c69472c82c9 z24 (by decide +kernel)
lemma ze4079_4 : V 3441426432320 2200096997696 us4079 7 := trC 0xa01802783944205186a47688609 z34 (by decide +kernel)
lemma ze4079_5 : V 3454512661568 3299877061696 us4079 7 := trC 0x941182283a44605706a07788889 z59 (by decide +kernel)
lemma ze4079_6 : V 3442516951424 1099545182464 us4079 7 := trC 0xa416826439442051c6a078087c9 z24 (by decide +kernel)
lemma ze4079_7 : V 3024338714624 275020513280 us4079 7 := trC 0xa417426c39c45c55469874483c9 z24 (by decide +kernel)
lemma ze4079_8 : V 3583227498496 2483699060736 us4079 7 := trC 0xa01782843a446056c69873083c9 z59 (by decide +kernel)
lemma ze4079_9 : V 3443607470528 3437081133376 us4079 8 := trC 0xa018027c3784a4568664760894994a60b64c z244 (by decide +kernel)
lemma ze4079_10 : V 3727209591744 9831478080 us4079 10 := trC 0xa018027c3784845a466876486096ca94b60c64d68e6cf9906d1692653994 z437 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4079 : root 4079 := extension 4079 6 us4079 (fun w:Nat=>if w=63 then 68719476799 else if w=4032 then 137438957504 else if w=258048 then 274878164992 else if w=16515072 then 549772328960 else if w=67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2611390460096,2336495775808,7),(2886269141184,549789368384,7),(2886388417152,687362540032,7),(2886797363328,137480896512,7),(3441426432320,2200096997696,7),(3454512661568,3299877061696,7),(3442516951424,1099545182464,7),(3024338714624,275020513280,7),(3583227498496,2483699060736,7),(3443607470528,3437081133376,8),(3727209591744,9831478080,10)]) (by decide +kernel) (bc ze4079_0 (bc ze4079_1 (bc ze4079_2 (bc ze4079_3 (bc ze4079_4 (bc ze4079_5 (bc ze4079_6 (bc ze4079_7 (bc ze4079_8 (bc ze4079_9 (bc ze4079_10 ball_nil))))))))))))
abbrev us4087:List Nat:=[68719476799,137438957504,274878164992,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
lemma ze4087_0 : V 2405190600866 137447342082 us4087 7 := trC 0xa414c25c39044c59472c9 z24 (by decide +kernel)
lemma ze4087_1 : V 3402696491041 69801607168 us4087 7 := trC 0xa414825c3a047858c6907a488c9 z24 (by decide +kernel)
lemma ze4087_2 : V 3403770495010 1099520016386 us4087 7 := trC 0xa414c25c39044c5a077c88c9 z24 (by decide +kernel)
lemma ze4087_3 : V 3418806550576 1168243687440 us4087 7 := trC 0xa415c2583a048c58869078888c9 z53 (by decide +kernel)
lemma ze4087_4 : V 2611350768128 274886296064 us4087 7 := trC 0xa415425c39442452c69873c8449 z24 (by decide +kernel)
lemma ze4087_5 : V 3441343856960 2200096997696 us4087 7 := trC 0xa01802783944205186a47508489 z34 (by decide +kernel)
lemma ze4087_6 : V 3454231905344 3299612820544 us4087 7 := trC 0x941182283a44485586a07788889 z59 (by decide +kernel)
lemma ze4087_7 : V 3576634814464 2200097009664 us4087 7 := trC 0xa017c2783984345306a474c8489 z34 (by decide +kernel)
lemma ze4087_8 : V 3591670927360 3299612889088 us4087 7 := trC 0x981302403a44485586a07788889 z59 (by decide +kernel)
lemma ze4087_9 : V 2611349436608 2611348516928 us4087 8 := trC 0x9411c22c3184a454c65c748898934a44b30c z244 (by decide +kernel)
lemma ze4087_10 : V 3701202710583 1086418962 us4087 11 := trC 0xa018028c37c48857869078c878980a88ba0ca4d50e5cf4d05914929935d4995996a58 z456 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4087 : root 4087 := extension 4087 6 us4087 (fun w:Nat=>if w=63 then 68719476799 else if w=4032 then 137438957504 else if w=258048 then 274878164992 else if w=1056964608 then 550812778496 else if w=67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2405190600866,137447342082,7),(3402696491041,69801607168,7),(3403770495010,1099520016386,7),(3418806550576,1168243687440,7),(2611350768128,274886296064,7),(3441343856960,2200096997696,7),(3454231905344,3299612820544,7),(3576634814464,2200097009664,7),(3591670927360,3299612889088,7),(2611349436608,2611348516928,8),(3701202710583,1086418962,11)]) (by decide +kernel) (bc ze4087_0 (bc ze4087_1 (bc ze4087_2 (bc ze4087_3 (bc ze4087_4 (bc ze4087_5 (bc ze4087_6 (bc ze4087_7 (bc ze4087_8 (bc ze4087_9 (bc ze4087_10 ball_nil))))))))))))
abbrev us4091:List Nat:=[68719476799,137438957504,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
lemma ze4091_0 : V 2611340914880 412316872768 us4091 7 := trC 0xa413423039844c5486947949 z53 (by decide +kernel)
lemma ze4091_1 : V 2611342779008 274877915648 us4091 7 := trC 0xa413c23439442451c69875484c9 z24 (by decide +kernel)
lemma ze4091_2 : V 2611349170304 137447350272 us4091 7 := trC 0xa414423439845c54c69472c82c9 z24 (by decide +kernel)
lemma ze4091_3 : V 2886385836672 2336629989888 us4091 7 := trC 0x9c16c2643a443c5346947248249 z59 (by decide +kernel)
lemma ze4091_4 : V 3448858788608 3307124835072 us4091 7 := trC 0x941242203a443c5386a07848809 z59 (by decide +kernel)
lemma ze4091_5 : V 3024219410432 549764206592 us4091 7 := trC 0xa414423039845c54869c7748609 z24 (by decide +kernel)
lemma ze4091_6 : V 3609929064448 1099520024576 us4091 7 := trC 0xa414423439845c54c6a078c87c9 z24 (by decide +kernel)
lemma ze4091_7 : V 3858105405440 2758576967680 us4091 7 := trC 0xa01842783a443c53069c76c8609 z59 (by decide +kernel)
lemma ze4091_8 : V 2955105313418 2199191036418 us4091 8 := trC 0x9010c20c39442451c69c76c8649a4a3cb34c z135 (by decide +kernel)
lemma ze4091_9 : V 3510062043461 2268816494912 us4091 8 := trC 0xa01802783944205186907788a09a4a38b30c z160 (by decide +kernel)
lemma ze4091_10 : V 2611351300736 2611348513280 us4091 8 := trC 0xa414423c33449452c62479895ca54b4cc z242 (by decide +kernel)
lemma ze4091_11 : V 3633557241856 3307137466368 us4091 8 := trC 0x9815425c3584a453c6447408a0984a8cb88c z204 (by decide +kernel)
lemma ze4091_12 : V 4000996975488 8757732096 us4091 9 := trC 0xa017c28038449451c62072489c964a68b6cca4d z337 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4091 : root 4091 := extension 4091 6 us4091 (fun w:Nat=>if w=63 then 68719476799 else if w=4032 then 137438957504 else if w=16515072 then 274894422016 else if w=1056964608 then 550812778496 else if w=67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2611340914880,412316872768,7),(2611342779008,274877915648,7),(2611349170304,137447350272,7),(2886385836672,2336629989888,7),(3448858788608,3307124835072,7),(3024219410432,549764206592,7),(3609929064448,1099520024576,7),(3858105405440,2758576967680,7),(2955105313418,2199191036418,8),(3510062043461,2268816494912,8),(2611351300736,2611348513280,8),(3633557241856,3307137466368,8),(4000996975488,8757732096,9)]) (by decide +kernel) (bc ze4091_0 (bc ze4091_1 (bc ze4091_2 (bc ze4091_3 (bc ze4091_4 (bc ze4091_5 (bc ze4091_6 (bc ze4091_7 (bc ze4091_8 (bc ze4091_9 (bc ze4091_10 (bc ze4091_11 (bc ze4091_12 ball_nil))))))))))))))
abbrev us4093:List Nat:=[68719476799,137439211520,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
lemma ze4093_0 : V 2405181723209 206158434880 us4093 7 := trC 0xa41242183904905a469473c8309 z53 (by decide +kernel)
lemma ze4093_1 : V 2542621425859 274877907010 us4093 7 := trC 0xa411c21839041c5a469874c8489 z24 (by decide +kernel)
lemma ze4093_2 : V 2542629292129 68727865408 us4093 7 := trC 0xa412c21839845c5486907488a49 z24 (by decide +kernel)
lemma ze4093_3 : V 2817666318986 2267910504962 us4093 7 := trC 0x9c16426c3a441c5246907648a49 z59 (by decide +kernel)
lemma ze4093_4 : V 2611342779008 274877915648 us4093 7 := trC 0xa411c22439443453c69874c8549 z24 (by decide +kernel)
lemma ze4093_5 : V 2611350768128 137447342592 us4093 7 := trC 0xa412c22439845c55469474483c9 z24 (by decide +kernel)
lemma ze4093_6 : V 2886268367040 2748812636224 us4093 7 := trC 0x941342303a441c51869c7648609 z59 (by decide +kernel)
lemma ze4093_7 : V 2886385836672 2336629989888 us4093 7 := trC 0x9c16426c3a441c52469473483c9 z59 (by decide +kernel)
lemma ze4093_8 : V 3024219277376 549764202560 us4093 7 := trC 0xa412c21839845c54869c7748609 z24 (by decide +kernel)
lemma ze4093_9 : V 3507914551491 2200097009730 us4093 8 := trC 0xa017c27839047c5a06947348309a4a34b94c z135 (by decide +kernel)
lemma ze4093_10 : V 3515430773386 2345052152322 us4093 8 := trC 0xa017c28439047c5906a4724994a34b3cc z147 (by decide +kernel)
lemma ze4093_11 : V 3526168233236 3298534966544 us4093 8 := trC 0x901082103944385406a07808889a4a88b88c z160 (by decide +kernel)
lemma ze4093_12 : V 2955122094795 167785026 us4093 9 := trC 0x9010c29039453c63073489c96ca60b64ca4d6cea4f6d0 z337 (by decide +kernel)
lemma ze4093_13 : V 3924643807687 3849397993794 us4093 9 := trC 0x9010829039049c5686607648a0980a78b7cca4da0e60f650 z361 (by decide +kernel)
lemma ze4093_14 : V 2955122094795 2955105284674 us4093 9 := trC 0x9010c29039453c63073489c96ca60b64ca4d6cea4f6d0 z392 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4093 : root 4093 := extension 4093 6 us4093 (fun w:Nat=>if w=63 then 68719476799 else if w=258048 then 137439211520 else if w=16515072 then 274894422016 else if w=1056964608 then 550812778496 else if w=67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2405181723209,206158434880,7),(2542621425859,274877907010,7),(2542629292129,68727865408,7),(2817666318986,2267910504962,7),(2611342779008,274877915648,7),(2611350768128,137447342592,7),(2886268367040,2748812636224,7),(2886385836672,2336629989888,7),(3024219277376,549764202560,7),(3507914551491,2200097009730,8),(3515430773386,2345052152322,8),(3526168233236,3298534966544,8),(2955122094795,167785026,9),(3924643807687,3849397993794,9),(2955122094795,2955105284674,9)]) (by decide +kernel) (bc ze4093_0 (bc ze4093_1 (bc ze4093_2 (bc ze4093_3 (bc ze4093_4 (bc ze4093_5 (bc ze4093_6 (bc ze4093_7 (bc ze4093_8 (bc ze4093_9 (bc ze4093_10 (bc ze4093_11 (bc ze4093_12 (bc ze4093_13 (bc ze4093_14 ball_nil))))))))))))))))
abbrev us4094:List Nat:=[68719480768,137439211520,274894422016,550812778496,1167157362688,2200114040897,4400228081794,8800456163588,17600912327176,35201824654352,70403649308704]
lemma ze4094_0 : V 140943646798019 140806207844418 us4094 7 := trC 0x941302343bc4945306907908909 z59 (by decide +kernel)
lemma ze4094_1 : V 141081094654114 68727865346 us4094 7 := trC 0xbc11421439845c54c69072c82c9 z24 (by decide +kernel)
lemma ze4094_2 : V 141911088169285 140738562097472 us4094 7 := trC 0xa01802783904205186bc7788a09 z34 (by decide +kernel)
lemma ze4094_3 : V 141923973071953 141838073726032 us4094 7 := trC 0x901182283bc4905906a07788889 z59 (by decide +kernel)
lemma ze4094_4 : V 141912161911174 1099511628034 us4094 7 := trC 0xbc10829042051c6a078087c9 z24 (by decide +kernel)
lemma ze4094_5 : V 141925046813842 1168231105554 us4094 7 := trC 0xbc1103a047c5886907289 z53 (by decide +kernel)
lemma ze4094_6 : V 142115099901955 275951648770 us4094 7 := trC 0xbc1bc2bc3a047857c69874884c9 z24 (by decide +kernel)
lemma ze4094_7 : V 141913235653063 141906793201986 us4094 8 := trC 0xa018027c3784bc57c6807a0890990aa0b80c z244 (by decide +kernel)
lemma ze4094_8 : V 141988397633549 140884591005696 us4094 8 := trC 0xa01802843784bc5846787a0894938a3cb30c z200 (by decide +kernel)
lemma ze4094_9 : V 142345960531610 146033157650 us4094 10 := trC 0x9814c2543584a057c684788890988a88b88cbcd4ce58fa109514d2a13954 z424 (by decide +kernel)
lemma ze4094_10 : V 2199023255553 2199023255552 us4094 3 := trC 0xa42 (vlow z1 (by decide)) (by decide +kernel)
lemma ze4094_11 : V 4398046511106 2 us4094 3 := trC 0xa81 (vlow z1 (by decide)) (by decide +kernel)
lemma ze4094_12 : V 8796093022212 8796093022208 us4094 3 := trC 0x81ac2 (vlow z1 (by decide)) (by decide +kernel)
lemma ze4094_13 : V 17592186044424 17592186044416 us4094 3 := trC 0xc1b02 (vlow z1 (by decide)) (by decide +kernel)
lemma ze4094_14 : V 35184372088848 16 us4094 3 := trC 0xb41102 (vlow z1 (by decide)) (by decide +kernel)
lemma ze4094_15 : V 210521051494336 39592086566720 us4094 12 := trC 0x9815025434844c5586bc7ac8b09a4aa8bb4ca0d80e84f7907d1892953854795a168177d8919b1aa5bbdcadda9e z473 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4094 : root 4094 := extension 4094 12 us4094 (fun w:Nat=>if w=4032 then 68719480768 else if w=258048 then 137439211520 else if w=16515072 then 274894422016 else if w=1056964608 then 550812778496 else if w=67645734912 then 1167157362688 else if w=1090785345 then 2200114040897 else if w=2181570690 then 4400228081794 else if w=4363141380 then 8800456163588 else if w=8726282760 then 17600912327176 else if w=17452565520 then 35201824654352 else if w=34905131040 then 70403649308704 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(140943646798019,140806207844418,7),(141081094654114,68727865346,7),(141911088169285,140738562097472,7),(141923973071953,141838073726032,7),(141912161911174,1099511628034,7),(141925046813842,1168231105554,7),(142115099901955,275951648770,7),(141913235653063,141906793201986,8),(141988397633549,140884591005696,8),(142345960531610,146033157650,10),(2199023255553,2199023255552,3),(4398046511106,2,3),(8796093022212,8796093022208,3),(17592186044424,17592186044416,3),(35184372088848,16,3),(210521051494336,39592086566720,12)]) (by decide +kernel) (bc ze4094_0 (bc ze4094_1 (bc ze4094_2 (bc ze4094_3 (bc ze4094_4 (bc ze4094_5 (bc ze4094_6 (bc ze4094_7 (bc ze4094_8 (bc ze4094_9 (bc ze4094_10 (bc ze4094_11 (bc ze4094_12 (bc ze4094_13 (bc ze4094_14 (bc ze4094_15 ball_nil)))))))))))))))))
abbrev us4095:List Nat:=[68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368]
lemma ze4095_0 : V 2558726828047 78383181826 us4095 9 := trC 0xa418027c38447859863873483c930a90b7cc80d84ea4f z278 (by decide +kernel)
lemma ze4095_1 : V 2875494760502 2199035838482 us4095 9 := trC 0x9010821431449c65075c84c958aa4b80c8cd7ce88f z272 (by decide +kernel)
lemma ze4095_2 : V 3039767097344 559419518976 us4095 9 := trC 0xa417c28038447859863473883c930a9cb4cc50d54e48f z277 (by decide +kernel)
lemma ze4095_3 : V 3048359161856 2749857099776 us4095 9 := trC 0x9813423833044059c64c750848958aa4b7cc80d78e88f z302 (by decide +kernel)
lemma ze4095_4 : V 3864652414976 559587262464 us4095 9 := trC 0xa016826036446c5a468077887c984a9cb50c48d4ce54f z272 (by decide +kernel)
lemma ze4095_5 : V 3877741789184 2758883147776 us4095 9 := trC 0xa016026436c47059c64874c854958aa4b78c7cd84e88f z298 (by decide +kernel)
lemma ze4095_6 : V 2694018290509 353261081408 us4095 9 := trC 0xa4180284378494520624724890984a78ba4c98d38e3cf990 z371 (by decide +kernel)
lemma ze4095_7 : V 3656309067789 1452906926080 us4095 9 := trC 0xa41802783844905786a47848a0968a60b6cc98d38e98f z376 (by decide +kernel)
lemma ze4095_8 : V 2061771780800 1924313133632 us4095 9 := trC 0x9411c22431849c54c654748898934a3cb30ca0d64e6cf610 z377 (by decide +kernel)
lemma ze4095_9 : V 2876568764471 2268829057042 us4095 10 := trC 0x9c15024c34845c5586a478087c978a8cb88c90d4ce50f9d05915d2 z398 (by decide +kernel)
lemma ze4095_10 : V 3791566975691 490867798594 us4095 10 := trC 0xa016026436c4a457867c7848909a0a60b6cc94d7ce84fa109919527d3a14 z444 (by decide +kernel)
lemma ze4095_11 : V 2062385347520 2061760492352 us4095 11 := trC 0x9c14825034c45455c6a0760868964a6cb74c94da0e68f610651752993954695a16617758 z465 (by decide +kernel)
lemma ze4095_12 : V 83562888770771 13194143806546 us4095 9 := trC 0x4814c25834844c54c6289a8aacbb8c40f z297 (by decide +kernel)
lemma ze4095_13 : V 167126405114278 140737521934594 us4095 9 := trC 0x1410827446856462c720844a38b34cbcdb0eacf z282 (by decide +kernel)
lemma ze4095_14 : V 193514784869164 140737622590208 us4095 9 := trC 0x1410c24443c53867476c86892ca2cb68cbcdb4eb0f z254 (by decide +kernel)
lemma ze4095_15 : V 83583289787603 8797170959442 us4095 9 := trC 0x4814c2583a84ac5b864874c8ac978a7cb88c48d4ce7cf z283 (by decide +kernel)
lemma ze4095_16 : V 61587918422926 17600943751938 us4095 9 := trC 0x7c1802843ac4b05b461c720824980a84bacc64d68e6cf z283 (by decide +kernel)
lemma ze4095_17 : V 61587918422926 26397036774146 us4095 9 := trC 0x810c20c38048457c66876c8649b0ab4bacc64db0e6cf z288 (by decide +kernel)
lemma ze4095_18 : V 48378699100171 39582586384386 us4095 9 := trC 0x5414824c35454863c73083496ca60b64cb4da8eacf z258 (by decide +kernel)
lemma ze4095_19 : V 61572889763854 52776725929986 us4095 9 := trC 0x5415024c34c55063c73883496ca68b64cb4db0eacf z258 (by decide +kernel)
lemma ze4095_20 : V 202310139702190 184717953491714 us4095 9 := trC 0x1410c24453c63873482c92cb34cbcdb4eb0fad0 z346 (by decide +kernel)
lemma ze4095_21 : V 224300385438963 4398059095122 us4095 9 := trC 0xbc1ac2b83a842c51c6287288289aca2cbbcc5cd4ce58f490 z341 (by decide +kernel)
lemma ze4095_22 : V 255086712852154 35184384673298 us4095 9 := trC 0xbc1ac2b83b442c51c6287248249aca2cbb4c5cd4ce58f550 z341 (by decide +kernel)
lemma ze4095_23 : V 118776246941403 105562780022354 us4095 10 := trC 0xac1a82b83b447c578688784884988a88ca8dace7cfb50ad1a92ad3b54 z443 (by decide +kernel)
lemma ze4095_24 : V 118776699815643 74776890574418 us4095 10 := trC 0xac1b42b83a847c584688778878988cb4da8e7cfad06516d2713614 z443 (by decide +kernel)
lemma ze4095_25 : V 189116732848875 189116176151106 us4095 11 := trC 0xc10c21435454865c74c83c930a44b34c6cd60e74f6506d15d2613b55a96bd7ad8 z461 (by decide +kernel)
lemma ze4095_26 : V 65986807788495 61582314861378 us4095 11 := trC 0x5014825434c45455064c748880978a84b7ccb0da8eb4fad0b51b12ad3a94815a96797ad8 z455 (by decide +kernel)
lemma ze4095_27 : V 295012713639939 281474976722946 us4095 6 := trC 0x901902903984305346c07a88ac9 (vlow z34 (by decide)) (by decide +kernel)
lemma ze4095_28 : V 308275572662656 290271069757696 us4095 6 := trC 0x9411c2203984345386c07ac8b09 z38 (by decide +kernel)
lemma ze4095_29 : V 334663851754240 316934226723584 us4095 6 := trC 0x941202243c04b05b469873883c9 (vlow z59 (by decide)) (by decide +kernel)
lemma ze4095_30 : V 431695761770624 8933540364288 us4095 6 := trC 0xc01bc2ac39c45c54c69472c82c9 (vlow z24 (by decide)) (by decide +kernel)
lemma ze4095_31 : V 458221481525248 35459258384384 us4095 6 := trC 0xc01bc2b439c45c55469874483c9 (vlow z24 (by decide)) (by decide +kernel)
lemma ze4095_32 : V 323540960186368 281759518298112 us4095 6 := trC 0xa41842783c04b45a869873c8309 z54 (by decide +kernel)
lemma ze4095_33 : V 431764481247394 290408517074946 us4095 7 := trC 0x9011421439c45c54c69472c82c9c0abcbacc z142 (by decide +kernel)
lemma ze4095_34 : V 358665202697297 356242841142352 us4095 7 := trC 0x901902103a44785886947948289c0aa8bb8c z137 (by decide +kernel)
lemma ze4095_35 : V 343459944784768 43980465136384 us4095 7 := trC 0xc01b02ac3b449452061c724898938a34b3cc z181 (by decide +kernel)
lemma ze4095_36 : V 324640622809088 1384187432960 us4095 7 := trC 0xc01b42a83a448457869873c8309a0a6cb60c z86 (by decide +kernel)
lemma ze4095_37 : V 508578902048768 83563970035712 us4095 8 := trC 0xa417c28c38847859c64c75c858948ac0baccbcdb8ea8f z267 (by decide +kernel)
lemma ze4095_38 : V 395026815356928 70653688483840 us4095 8 := trC 0xc01a82b43b84a056066c7708a4978a84b88c98d98e3cf410 z344 (by decide +kernel)
lemma ze4095_39 : V 411660804282176 70378407941952 us4095 9 := trC 0xc01b02b43a84b85a4680784878988a98b38c3cd3ce40f950791892813994 z417 (by decide +kernel)
lemma ze4095_40 : V 502133229620402 137451537426 us4095 8 := trC 0xc01bc2ac3b84905bc79089c95ca4cb58c94d58e90f4d0 z318 (by decide +kernel)
lemma ze4095_41 : V 528727668919808 274890556928 us4095 8 := trC 0xc01bc2b43b849452c62472889c95ca54b58c98d44e3cf410 z318 (by decide +kernel)
lemma ze4095_42 : V 498766797081664 1099792647232 us4095 8 := trC 0xc01bc2a83b849452c62889c95ca48b58ca0d74e60f710 z318 (by decide +kernel)
lemma ze4095_43 : V 367738321188051 70507256951890 us4095 9 := trC 0xc01ac2a83b84a457c6787888909acac0ba4c98d98f410951892793c14 z427 (by decide +kernel)
lemma ze4095_44 : V 401803233572571 436287058 us4095 10 := trC 0xc01b42a83ac4b85906ac7c08b49b8a98b3cc40fa106d1612653714955b96ad7c18999 z466 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4095 : root 4095 := extension 4095 13 us4095 (fun w:Nat=>if w=63 then 68719476799 else if w=4032 then 137438957504 else if w=258048 then 274878164992 else if w=16515072 then 549772328960 else if w=1056964608 then 1100568592384 else if w=67645734912 then 2266668990464 else if w=1090785345 then 4399137296449 else if w=2181570690 then 8798274592898 else if w=4363141380 then 17596549185796 else if w=8726282760 then 35193098371592 else if w=17452565520 then 70386196743184 else if w=34905131040 then 140772393486368 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2558726828047,78383181826,9),(2875494760502,2199035838482,9),(3039767097344,559419518976,9),(3048359161856,2749857099776,9),(3864652414976,559587262464,9),(3877741789184,2758883147776,9),(2694018290509,353261081408,9),(3656309067789,1452906926080,9),(2061771780800,1924313133632,9),(2876568764471,2268829057042,10),(3791566975691,490867798594,10),(2062385347520,2061760492352,11),(83562888770771,13194143806546,9),(167126405114278,140737521934594,9),(193514784869164,140737622590208,9),(83583289787603,8797170959442,9),(61587918422926,17600943751938,9),(61587918422926,26397036774146,9),(48378699100171,39582586384386,9),(61572889763854,52776725929986,9),(202310139702190,184717953491714,9),(224300385438963,4398059095122,9),(255086712852154,35184384673298,9),(118776246941403,105562780022354,10),(118776699815643,74776890574418,10),(189116732848875,189116176151106,11),(65986807788495,61582314861378,11),(295012713639939,281474976722946,6),(308275572662656,290271069757696,6),(334663851754240,316934226723584,6),(431695761770624,8933540364288,6),(458221481525248,35459258384384,6),(323540960186368,281759518298112,6),(431764481247394,290408517074946,7),(358665202697297,356242841142352,7),(343459944784768,43980465136384,7),(324640622809088,1384187432960,7),(508578902048768,83563970035712,8),(395026815356928,70653688483840,8),(411660804282176,70378407941952,9),(502133229620402,137451537426,8),(528727668919808,274890556928,8),(498766797081664,1099792647232,8),(367738321188051,70507256951890,9),(401803233572571,436287058,10)]) (by decide +kernel) (bc ze4095_0 (bc ze4095_1 (bc ze4095_2 (bc ze4095_3 (bc ze4095_4 (bc ze4095_5 (bc ze4095_6 (bc ze4095_7 (bc ze4095_8 (bc ze4095_9 (bc ze4095_10 (bc ze4095_11 (bc ze4095_12 (bc ze4095_13 (bc ze4095_14 (bc ze4095_15 (bc ze4095_16 (bc ze4095_17 (bc ze4095_18 (bc ze4095_19 (bc ze4095_20 (bc ze4095_21 (bc ze4095_22 (bc ze4095_23 (bc ze4095_24 (bc ze4095_25 (bc ze4095_26 (bc ze4095_27 (bc ze4095_28 (bc ze4095_29 (bc ze4095_30 (bc ze4095_31 (bc ze4095_32 (bc ze4095_33 (bc ze4095_34 (bc ze4095_35 (bc ze4095_36 (bc ze4095_37 (bc ze4095_38 (bc ze4095_39 (bc ze4095_40 (bc ze4095_41 (bc ze4095_42 (bc ze4095_43 (bc ze4095_44 ball_nil))))))))))))))))))))))))))))))))))))))))))))))
lemma all13 : SubRefute CELL_FULL 14 := finish (bc sol2015 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3039 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3551 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3807 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3935 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3999 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4063 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))
end PEqualNP.Outside.V_meta_125374__k15_aux
namespace PEqualNP.Outside.V_meta_125374__k15_aux
namespace Wit
open PEqualNP.CircuitLowerBounds
def wit:Circuit:=⟨[⟨.or,[4,7]⟩,⟨.or,[3,9]⟩,⟨.or,[7,13]⟩,⟨.or,[1,8]⟩,⟨.and,[3,10]⟩,⟨.or,[12,16]⟩,⟨.or,[15,17]⟩,⟨.and,[14,15]⟩,⟨.or,[5,11]⟩,⟨.or,[19,20]⟩,⟨.not,[21]⟩,⟨.or,[0,13]⟩,⟨.and,[18,22]⟩,⟨.and,[20,23]⟩,⟨.or,[24,25]⟩],26⟩
lemma legal:PEqualNP.MetaComplexity.FanInTwo wit:=by
 simp[PEqualNP.MetaComplexity.FanInTwo,wit]
lemma earlier:PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit:=by decide
end Wit
section
open Wit in
lemma upperV:(∃ C:PEqualNP.CircuitLowerBounds.Circuit,
 PEqualNP.MetaComplexity.FanInTwo C ∧
 PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
 C.size≤15 ∧
 PEqualNP.Represents.Represents (fun (i j:Fin 6) => Nat.testBit 9123161446 (6 * i.val+j.val)) C):=by
 exact ⟨wit,legal,earlier,by decide,by decide +kernel⟩
end
end PEqualNP.Outside.V_meta_125374__k15_aux
theorem PEqualNP.Outside.V_meta_125374__k15 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9123161446 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9123161446 (6 * i.val + j.val)) C →
  15 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_125374__k15_aux.upperV, ?_⟩
  intro C hf rb hr
  exact PEqualNP.Outside.V_meta_125374__k15_aux.lower PEqualNP.Outside.V_meta_125374__k15_aux.all13 C hf rb hr
