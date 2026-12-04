import PEqualNP.Defs
/-
Generic search engine and soundness proofs: adapted from bose317, merged proof of L-meta-125431
(open-goat/pequalnp-proofs PR 172469, V_meta_125431__k14.lean: off-promise extension, any-table claims V,
transports trC, kill by one sub-table, veto banks; expandV and the tree join follow bose317, PR 175126), which builds on davidmacro, L-meta-125261 (PR 163375, live-trace
search, lanes, trace reordering) with pieces credited there to Golubian (PR 167767) and to the lineage
PRs 141645, 142044, 142075 (odinfree and others).
The data for this table (root sets, kill sub-tables, extension covers, claim chain, transports) was
generated independently by our own planner.
-/
namespace PEqualNP.Outside.V_meta_125287__k15_aux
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
def TARGET_FULL : ℕ := 9935048625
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
lemma hGOAL_eq : enc (allCells.map (fun p => (3552076457 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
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
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (3552076457 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
      (3552076457 : ℕ).testBit (6 * u.val + v.val)) C) : 15 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125287__k15_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125287__k15_aux
namespace PEqualNP.Outside.V_meta_125287__k15_aux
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
def Y (j:Nat):Nat:=9935048625+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& CELL_FULL=TARGET_FULL) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [hCELL_def,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=9935048625 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=9935048625+68719476736*j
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
end PEqualNP.Outside.V_meta_125287__k15_aux
namespace PEqualNP.Outside.V_meta_125287__k15_aux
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
end PEqualNP.Outside.V_meta_125287__k15_aux
namespace PEqualNP.Outside.V_meta_125287__k15_aux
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
end PEqualNP.Outside.V_meta_125287__k15_aux
namespace PEqualNP.Outside.V_meta_125287__k15_aux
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
lemma z4 : V 255 104 [3,12,48,85,170] 5 := pz 104 151 32767 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z5 : V 255 232 [3,12,48,170] 4 := pz 232 23 65535 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z6 : V 255 216 [3,48,192,170] 5 := pz 216 39 65535 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z7 : V 255 216 [3,12,48,170] 5 := pz 216 39 65535 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z8 : V 255 248 [3,12,192,170] 3 := pz 248 7 32767 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z9 : V 255 28 [15,34,68,136] 5 := pz 28 227 32767 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z10 : V 255 28 [15,240,34,68,136] 5 := pz 28 227 32767 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z11 : V 255 218 [3,12,192,85,170] 5 := pz 218 37 32767 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z12 : V 255 218 [3,12,48,170] 5 := pz 218 37 32767 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z13 : V 255 158 [240,34,68,136] 5 := pz 158 97 32767 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z14 : V 255 158 [15,240,34,68,136] 5 := pz 158 97 32767 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z15 : V 255 209 [240,34,68,136] 4 := pz 209 46 65535 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z16 : V 255 89 [240,34,68,136] 5 := pz 89 166 65535 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z17 : V 255 121 [240,34,68,136] 5 := pz 121 134 32767 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z18 : V 255 121 [15,34,68,136] 5 := pz 121 134 32767 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z19 : V 255 189 [240,34,68,136] 4 := pz 189 66 4095 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z20 : V 511 368 [7,448,73,146,292] 5 := pz 368 143 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z21 : V 511 232 [7,448,146,292] 5 := pz 232 279 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z22 : V 511 84 [56,448,146,292] 7 := pz 84 427 262143 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z23 : V 511 84 [56,448,73,146,292] 5 := pz 84 427 262143 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z24 : V 511 84 [7,56,448,146,292] 5 := pz 84 427 262143 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z25 : V 511 340 [56,448,146,292] 5 := pz 340 171 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z26 : V 511 340 [56,448,73,146,292] 5 := pz 340 171 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z27 : V 511 340 [7,448,146,292] 6 := pz 340 171 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z28 : V 511 340 [7,448,73,146,292] 6 := pz 340 171 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z29 : V 511 340 [7,56,73,146,292] 5 := pz 340 171 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z30 : V 511 116 [56,448,146,292] 6 := pz 116 395 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z31 : V 511 116 [7,448,146,292] 6 := pz 116 395 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z32 : V 511 116 [7,56,146,292] 7 := pz 116 395 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z33 : V 511 116 [7,56,448,146,292] 6 := pz 116 395 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z34 : V 511 244 [7,448,146,292] 5 := pz 244 267 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z35 : V 511 244 [7,448,73,146,292] 5 := pz 244 267 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z36 : V 511 244 [7,56,146,292] 6 := pz 244 267 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z37 : V 511 244 [7,56,73,146,292] 6 := pz 244 267 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z38 : V 511 500 [7,56,146,292] 4 := pz 500 11 262143 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z39 : V 511 204 [56,448,146,292] 6 := pz 204 307 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z40 : V 511 204 [7,56,448,146,292] 5 := pz 204 307 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z41 : V 511 460 [7,448,146,292] 5 := pz 460 51 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z42 : V 511 460 [7,56,146,292] 5 := pz 460 51 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z43 : V 511 236 [56,448,146,292] 5 := pz 236 275 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z44 : V 511 236 [7,56,146,292] 6 := pz 236 275 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z45 : V 511 334 [56,448,146,292] 7 := pz 334 177 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z46 : V 511 334 [7,448,146,292] 6 := pz 334 177 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z47 : V 511 334 [7,56,448,146,292] 6 := pz 334 177 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z48 : V 511 462 [7,56,146,292] 5 := pz 462 49 262143 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z49 : V 511 238 [56,448,73,146,292] 5 := pz 238 273 262143 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z50 : V 511 238 [7,448,146,292] 7 := pz 238 273 262143 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z51 : V 511 238 [7,56,448,146,292] 5 := pz 238 273 262143 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z52 : V 511 494 [7,56,146,292] 5 := pz 494 17 16383 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z53 : V 511 233 [7,448,146,292] 5 := pz 233 278 1048575 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z54 : V 511 489 [56,448,146,292] 4 := pz 489 22 262143 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z55 : V 511 237 [7,56,146,292] 5 := pz 237 274 262143 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z56 : V 1023 572 [992,66,132,264,528] 6 := pz 572 451 33554431 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z57 : V 4095 3328 [56,448,3584,1170,2340] 3 := pz 3328 767 134217727 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z58 : V 4095 3232 [56,448,3584,1170,2340] 4 := pz 3232 863 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z59 : V 4095 3232 [7,56,448,1170,2340] 6 := pz 3232 863 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z60 : V 4095 3232 [7,56,448,585,1170,2340] 5 := pz 3232 863 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z61 : V 4095 672 [56,448,3584,1170,2340] 6 := pz 672 3423 134217727 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a0:List Nat:=[7,448,3584,1170,2340]
lemma z62 : V 4095 672 a0 8 := pz 672 3423 134217727 32 32 [(4088,8)] (by decide +kernel) (bc (trC 0xc11021431841c52062472882c9 z22 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z63 : V 4095 2720 a0 6 := pz 2720 1375 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z64 : V 4095 2720 [7,56,3584,1170,2340] 7 := pz 2720 1375 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z65 : V 4095 2720 [7,56,448,585,1170,2340] 6 := pz 2720 1375 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z66 : V 4095 928 [56,448,3584,1170,2340] 6 := pz 928 3167 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z67 : V 4095 2976 [56,448,3584,1170,2340] 6 := pz 2976 1119 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z68 : V 4095 2976 [7,56,3584,585,1170,2340] 6 := pz 2976 1119 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z69 : V 4095 1952 [7,56,3584,585,1170,2340] 6 := pz 1952 2143 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z70 : V 4095 2672 [56,448,3584,1170,2340] 7 := pz 2672 1423 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z71 : V 4095 2672 a0 8 := pz 2672 1423 34359738367 32 32 [(4088,8)] (by decide +kernel) (bc (trC 0xc11021431841c52062472882c9 z45 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a1:List Nat:=[7,56,3584,1170,2340]
lemma z72 : V 4095 2672 a1 7 := pz 2672 1423 34359738367 32 32 [(4088,7)] (by decide +kernel) (bc (trC 0xc11021431841c52062472882c9 z46 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z73 : V 4095 1904 [56,448,3584,1170,2340] 7 := pz 1904 2191 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z74 : V 4095 1904 [7,448,3584,585,1170,2340] 6 := pz 1904 2191 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z75 : V 4095 1904 a1 8 := pz 1904 2191 68719476735 32 32 [(4088,8)] (by decide +kernel) (bc (trC 0xc11021431841c52062472882c9 z50 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z76 : V 4095 1864 [56,448,3584,1170,2340] 6 := pz 1864 2231 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z77 : V 4095 1864 [7,56,448,3584,1170,2340] 5 := pz 1864 2231 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z78 : V 4095 3912 [56,448,3584,1170,2340] 5 := pz 3912 183 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z79 : V 4095 1896 [56,448,3584,1170,2340] 5 := pz 1896 2199 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z80 : V 4095 3200 [240,3840,546,1092,2184] 3 := pz 3200 895 134217727 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z81 : V 4095 3712 [240,3840,546,1092,2184] 4 := pz 3712 383 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z82 : V 4095 2752 [240,3840,546,1092,2184] 4 := pz 2752 1343 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z83 : V 4095 2752 [15,3840,546,1092,2184] 6 := pz 2752 1343 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z84 : V 4095 1424 [240,3840,546,1092,2184] 6 := pz 1424 2671 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z85 : V 4095 1424 [15,240,3840,546,1092,2184] 5 := pz 1424 2671 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z86 : V 4095 1936 [240,3840,546,1092,2184] 5 := pz 1936 2159 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z87 : V 4095 584 [240,3840,546,1092,2184] 6 := pz 584 3511 134217727 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z88 : V 4095 2632 [15,3840,546,1092,2184] 6 := pz 2632 1463 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z89 : V 4095 2632 [15,240,546,1092,2184] 6 := pz 2632 1463 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z90 : V 4095 3656 [240,3840,546,1092,2184] 6 := pz 3656 439 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z91 : V 4095 3656 [15,240,546,1092,2184] 6 := pz 3656 439 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z92 : V 4095 3656 [15,240,273,546,1092,2184] 5 := pz 3656 439 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a2:List Nat:=[240,3840,546,1092,2184]
lemma z93 : V 4095 328 a2 8 := pz 328 3767 134217727 32 32 [(3549,8)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c9 z22 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z94 : V 4095 2376 a2 6 := pz 2376 1719 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a3:List Nat:=[15,3840,546,1092,2184]
lemma z95 : V 4095 2376 a3 7 := pz 2376 1719 4294967295 32 32 [(3549,7)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c9 z27 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z96 : V 4095 2888 a2 5 := pz 2888 1207 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z97 : V 4095 2888 a3 6 := pz 2888 1207 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z98 : V 4095 1736 [15,240,546,1092,2184] 7 := pz 1736 2359 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a4:List Nat:=[15,240,273,546,1092,2184]
lemma z99 : V 4095 1736 a4 7 := pz 1736 2359 34359738367 32 32 [(3822,7)] (by decide +kernel) (bc (trC 0x410820c31441851c62472882c9 z37 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z100 : V 4095 3784 [15,240,546,1092,2184] 5 := pz 3784 311 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z101 : V 4095 3688 [15,240,546,1092,2184] 5 := pz 3688 407 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z102 : V 4095 360 a2 8 := pz 360 3735 4294967295 32 32 [(3003,8)] (by decide +kernel) (bc (trC 0xc31041451c62072482c9 z22 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z103 : V 4095 2408 a2 6 := pz 2408 1687 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z104 : V 4095 1384 a2 8 := pz 1384 2711 34359738367 32 32 [(3003,8)] (by decide +kernel) (bc (trC 0xc31041451c62072482c9 z22 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a5:List Nat:=[240,3840,273,546,1092,2184]
lemma z105 : V 4095 1384 a5 8 := pz 1384 2711 34359738367 133152 141409 [(3822,7),(3549,7),(3003,6)] (by decide +kernel) (bc (trC 0x2412c22832c42c5286287289 z28 (by decide +kernel)) (bc (trC 0x1011c21831041862072c8289 z28 (by decide +kernel)) (bc (trC 0xc31041451c62072482c9 z23 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z106 : V 4095 1384 a3 8 := pz 1384 2711 34359738367 32 32 [(3003,8)] (by decide +kernel) (bc (trC 0x1011c21431041c62072c8249 z22 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z107 : V 4095 1384 [15,3840,273,546,1092,2184] 6 := pz 1384 2711 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z108 : V 4095 3432 a2 6 := pz 3432 663 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z109 : V 4095 3432 a3 7 := pz 3432 663 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z110 : V 4095 3432 a4 6 := pz 3432 663 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z111 : V 4095 488 a2 7 := pz 488 3607 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z112 : V 4095 488 a3 7 := pz 488 3607 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a6:List Nat:=[15,240,546,1092,2184]
lemma z113 : V 4095 488 a6 8 := pz 488 3607 34359738367 32 32 [(3003,8)] (by decide +kernel) (bc (trC 0xc31041451c62072482c9 z32 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z114 : V 4095 1512 a2 7 := pz 1512 2583 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z115 : V 4095 1512 a3 8 := pz 1512 2583 68719476735 2080 2146 [(4080,6),(3003,7)] (by decide +kernel) (bc (trC 0x1011421c31842052462c7288 z13 (by decide +kernel)) (bc (trC 0xc31041451c62072482c9 z31 (by decide +kernel)) ball_nil)) (by decide +kernel)
lemma z116 : V 4095 1512 a6 8 := pz 1512 2583 68719476735 32 32 [(3003,8)] (by decide +kernel) (bc (trC 0xc31041451c62072482c9 z32 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z117 : V 4095 3560 a3 6 := pz 3560 535 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a7:List Nat:=[15,3840,273,546,1092,2184]
lemma z118 : V 4095 3560 a7 6 := pz 3560 535 34359738367 32 32 [(1911,6)] (by decide +kernel) (bc (trC 0x104145186207248289 z20 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z119 : V 4095 3560 a6 6 := pz 3560 535 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z120 : V 4095 1304 a2 7 := pz 1304 2791 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z121 : V 4095 1304 [15,240,3840,546,1092,2184] 6 := pz 1304 2791 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z122 : V 4095 3352 a2 6 := pz 3352 743 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z123 : V 4095 3352 a3 7 := pz 3352 743 34359738367 2080 2146 [(4080,5),(3549,6)] (by decide +kernel) (bc (trC 0x1011421831c42052462872c8 z15 (by decide +kernel)) (bc (trC 0x820c31041851c62072882c9 z41 (by decide +kernel)) ball_nil)) (by decide +kernel)
lemma z124 : V 4095 3352 [15,240,3840,546,1092,2184] 6 := pz 3352 743 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z125 : V 4095 1432 [15,240,3840,546,1092,2184] 6 := pz 1432 2663 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z126 : V 4095 856 a2 8 := pz 856 3239 34359738367 2080 2145 [(3549,7),(3003,7)] (by decide +kernel) (bc (trC 0x820c32042852c6287288289 z39 (by decide +kernel)) (bc (trC 0xc31041451c62072482c9 z39 (by decide +kernel)) ball_nil)) (by decide +kernel)
abbrev a8:List Nat:=[15,240,3840,546,1092,2184]
lemma z127 : V 4095 856 a8 7 := pz 856 3239 34359738367 2080 2145 [(3549,6),(3003,6)] (by decide +kernel) (bc (trC 0x820c32042852c6287288289 z40 (by decide +kernel)) (bc (trC 0xc31041451c62072482c9 z40 (by decide +kernel)) ball_nil)) (by decide +kernel)
lemma z128 : V 4095 2904 a2 6 := pz 2904 1191 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z129 : V 4095 2904 a3 8 := pz 2904 1191 68719476735 8521760 9054306 [(4080,6),(3549,7),(3003,6),(1911,6)] (by decide +kernel) (bc (trC 0x1011421c31842052462c7288 z17 (by decide +kernel)) (bc (trC 0x820c32042852c6287288289 z44 (by decide +kernel)) (bc (trC 0xc31041451c62072482c9 z41 (by decide +kernel)) (bc (trC 0x104145186207248289 z21 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z130 : V 4095 2904 a6 7 := pz 2904 1191 68719476735 32 33 [(1911,6)] (by decide +kernel) (bc (trC 0x82204285246287288249 z21 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z131 : V 4095 2904 a8 6 := pz 2904 1191 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z132 : V 4095 1848 [240,3840,1092,2184] 6 := pz 1848 2247 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z133 : V 4095 3236 [7,56,448,1170,2340] 5 := pz 3236 859 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z134 : V 4095 2724 a1 7 := pz 2724 1371 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z135 : V 4095 1700 a1 6 := pz 1700 2395 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z136 : V 4095 1700 [7,56,3584,585,1170,2340] 6 := pz 1700 2395 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a9:List Nat:=[56,448,3584,1170,2340]
lemma z137 : V 4095 916 a9 8 := pz 916 3179 34359738367 32 32 [(3647,8)] (by decide +kernel) (bc (trC 0x2472882c9 z22 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a10:List Nat:=[7,56,3584,585,1170,2340]
lemma z138 : V 4095 916 a10 7 := pz 916 3179 34359738367 2080 2145 [(4088,6),(4039,6)] (by decide +kernel) (bc (trC 0x1410c21032c4245286207208 z29 (by decide +kernel)) (bc (trC 0x412842452c61c7 z29 (by decide +kernel)) ball_nil)) (by decide +kernel)
abbrev a11:List Nat:=[7,56,448,585,1170,2340]
lemma z139 : V 4095 916 a11 8 := pz 916 3179 34359738367 8521760 9054305 [(4088,7),(4039,7),(3647,6),(2925,6)] (by decide +kernel) (bc (trC 0x1410c21032c4245286207208 z28 (by decide +kernel)) (bc (trC 0x412842452c61c7 z28 (by decide +kernel)) (bc (trC 0x2812c22432c42452862472882c9 z23 (by decide +kernel)) (bc (trC 0xc11420c31852062472c8 z4 (by decide +kernel)) ball_nil)))) (by decide +kernel)
abbrev a12:List Nat:=[7,56,448,3584,1170,2340]
lemma z140 : V 4095 916 a12 8 := pz 916 3179 34359738367 133152 141409 [(4088,7),(4039,7),(3647,6)] (by decide +kernel) (bc (trC 0xc11421031842051c62472c8289 z33 (by decide +kernel)) (bc (trC 0x1841c52062472882c9 z33 (by decide +kernel)) (bc (trC 0x2472882c9 z24 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z141 : V 4095 2964 a0 7 := pz 2964 1131 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z142 : V 4095 2964 a10 6 := pz 2964 1131 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z143 : V 4095 2964 a11 7 := pz 2964 1131 68719476735 32 32 [(4088,7)] (by decide +kernel) (bc (trC 0xc11421031842051c62472c8289 z37 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a13:List Nat:=[7,56,448,1170,2340]
lemma z144 : V 4095 3988 a13 7 := pz 3988 107 34359738367 8521760 9054370 [(4088,5),(4039,5),(2925,5),(1755,5)] (by decide +kernel) (bc (trC 0xc11421031842051c62472c8289 z38 (by decide +kernel)) (bc (trC 0x1841c52062472882c9 z38 (by decide +kernel)) (bc (trC 0xc11420c31852062472c8 z5 (by decide +kernel)) (bc (trC 0xc31041851c6247288 z5 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z145 : V 4095 3988 a11 6 := pz 3988 107 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z146 : V 4095 596 a9 8 := pz 596 3499 4294967295 32 32 [(511,8)] (by decide +kernel) (bc (trC 0x0 z22 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z147 : V 4095 2644 a9 8 := pz 2644 1451 34359738367 32 32 [(511,8)] (by decide +kernel) (bc (trC 0x0 z22 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z148 : V 4095 3668 a9 8 := pz 3668 427 68719476735 32 32 [(511,8)] (by decide +kernel) (bc (trC 0x0 z22 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z149 : V 4095 3668 a13 8 := pz 3668 427 68719476735 8521760 9054370 [(4088,6),(4039,6),(2925,6),(1755,6)] (by decide +kernel) (bc (trC 0xc11421031842051c62472c8289 z42 (by decide +kernel)) (bc (trC 0x1841c52062472882c9 z42 (by decide +kernel)) (bc (trC 0xc11420c31852062472c8 z7 (by decide +kernel)) (bc (trC 0xc31041851c6247288 z7 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z150 : V 4095 3668 a11 7 := pz 3668 427 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z151 : V 4095 1876 a9 8 := pz 1876 2219 68719476735 8521760 9054306 [(4039,6),(3647,7),(511,6),(2925,6)] (by decide +kernel) (bc (trC 0x1841c52062472882c9 z43 (by decide +kernel)) (bc (trC 0xc11421032472c8289 z27 (by decide +kernel)) (bc (trC 0x0 z25 (by decide +kernel)) (bc (trC 0xc11420c32452c6208 z6 (by decide +kernel)) ball_nil)))) (by decide +kernel)
abbrev a14:List Nat:=[56,448,3584,585,1170,2340]
lemma z152 : V 4095 1876 a14 7 := pz 1876 2219 68719476735 32 32 [(3647,7)] (by decide +kernel) (bc (trC 0xc11421032472c8289 z28 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z153 : V 4095 1876 a10 7 := pz 1876 2219 68719476735 32 32 [(4088,7)] (by decide +kernel) (bc (trC 0x1410c21032c4245286207208 z37 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z154 : V 4095 3924 a9 6 := pz 3924 171 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z155 : V 4095 3924 a0 7 := pz 3924 171 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z156 : V 4095 3924 a10 6 := pz 3924 171 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z157 : V 4095 628 a9 7 := pz 628 3467 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z158 : V 4095 628 a0 7 := pz 628 3467 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z159 : V 4095 2676 a1 8 := pz 2676 1419 68719476735 32 32 [(511,8)] (by decide +kernel) (bc (trC 0x0 z32 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z160 : V 4095 1652 a9 7 := pz 1652 2443 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z161 : V 4095 1652 a0 8 := pz 1652 2443 68719476735 32 32 [(4088,8)] (by decide +kernel) (bc (trC 0xc11421031842051c62472c8289 z45 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z162 : V 4095 1652 a1 8 := pz 1652 2443 68719476735 32 32 [(511,8)] (by decide +kernel) (bc (trC 0x0 z32 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z163 : V 4095 3700 a9 7 := pz 3700 395 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z164 : V 4095 3700 a1 8 := pz 3700 395 34359738367 32 32 [(511,8)] (by decide +kernel) (bc (trC 0x0 z32 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z165 : V 4095 3700 a13 8 := pz 3700 395 34359738367 8521760 9054370 [(4088,6),(4039,6),(2925,6),(1755,6)] (by decide +kernel) (bc (trC 0xc11021431841c52062472882c9 z48 (by decide +kernel)) (bc (trC 0x1841c52062472882c9 z42 (by decide +kernel)) (bc (trC 0x820c31441852062472c8 z12 (by decide +kernel)) (bc (trC 0xc31041851c6247288 z7 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z166 : V 4095 1908 a9 7 := pz 1908 2187 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z167 : V 4095 1908 [7,448,3584,585,1170,2340] 6 := pz 1908 2187 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z168 : V 4095 1908 a1 8 := pz 1908 2187 34359738367 32 32 [(4088,8)] (by decide +kernel) (bc (trC 0xc11021431841c52062472882c9 z50 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z169 : V 4095 1908 a13 8 := pz 1908 2187 34359738367 32 32 [(4088,8)] (by decide +kernel) (bc (trC 0xc11421032442c5286208 z50 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z170 : V 4095 1908 a11 8 := pz 1908 2187 34359738367 545392672 579475554 [(4088,6),(4039,7),(3647,7),(3510,6),(2925,6)] (by decide +kernel) (bc (trC 0x2c1242283144145207208 z49 (by decide +kernel)) (bc (trC 0x411c41852062872482c9 z37 (by decide +kernel)) (bc (trC 0x2472882c9 z37 (by decide +kernel)) (bc (trC 0x410821c32042852c62872c8 z11 (by decide +kernel)) (bc (trC 0x820c31442452c6208 z11 (by decide +kernel)) ball_nil))))) (by decide +kernel)
lemma z171 : V 4095 3828 a0 6 := pz 3828 267 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z172 : V 4095 3828 a13 7 := pz 3828 267 4294967295 133152 145505 [(4088,6),(2925,6),(1755,4)] (by decide +kernel) (bc (trC 0xc11421031842051c62472c8289 z52 (by decide +kernel)) (bc (trC 0x820c31441852062472c8 z12 (by decide +kernel)) (bc (trC 0xc3104245286 z8 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z173 : V 4095 1868 a12 6 := pz 1868 2227 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z174 : V 4095 1708 a2 7 := pz 1708 2387 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z175 : V 4095 428 a2 8 := pz 428 3667 34359738367 32 32 [(1911,8)] (by decide +kernel) (bc (trC 0x104145186207248289 z22 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z176 : V 4095 428 a8 8 := pz 428 3667 34359738367 545392672 579213474 [(4080,6),(3855,6),(3549,7),(3003,7),(1911,6)] (by decide +kernel) (bc (trC 0x1011821431c42052862472c8 z10 (by decide +kernel)) (bc (trC 0x2052462872c8 z10 (by decide +kernel)) (bc (trC 0x1011821c31041c51c62072882c9 z33 (by decide +kernel)) (bc (trC 0xc31041451c62072482c9 z33 (by decide +kernel)) (bc (trC 0x104145186207248289 z24 (by decide +kernel)) ball_nil))))) (by decide +kernel)
lemma z177 : V 4095 1452 a2 8 := pz 1452 2643 68719476735 133152 141410 [(3549,6),(3003,7),(1911,6)] (by decide +kernel) (bc (trC 0x1011821c31041c51c62072882c9 z34 (by decide +kernel)) (bc (trC 0xc31041451c62072482c9 z30 (by decide +kernel)) (bc (trC 0x104145186207248289 z25 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z178 : V 4095 1452 a5 7 := pz 1452 2643 68719476735 8521760 8788065 [(3822,6),(3549,6),(3003,6),(1911,6)] (by decide +kernel) (bc (trC 0x2412c22832c42c5286287289 z35 (by decide +kernel)) (bc (trC 0x1011821c31041c51c62072882c9 z35 (by decide +kernel)) (bc (trC 0x410c32442052c62c7208 z26 (by decide +kernel)) (bc (trC 0x104145186207248289 z26 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z179 : V 4095 1452 a3 7 := pz 1452 2643 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z180 : V 4095 1452 a7 7 := pz 1452 2643 68719476735 32 32 [(1911,7)] (by decide +kernel) (bc (trC 0x104145186207248289 z28 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z181 : V 4095 3500 a2 6 := pz 3500 595 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z182 : V 4095 1964 a2 7 := pz 1964 2131 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z183 : V 4095 1964 a6 8 := pz 1964 2131 34359738367 2080 2145 [(3549,7),(3003,7)] (by decide +kernel) (bc (trC 0x1011821c31041c51c62072882c9 z36 (by decide +kernel)) (bc (trC 0xc31041451c62072482c9 z36 (by decide +kernel)) ball_nil)) (by decide +kernel)
lemma z184 : V 4095 1964 a4 8 := pz 1964 2131 34359738367 133152 137314 [(3822,6),(3549,7),(3003,7)] (by decide +kernel) (bc (trC 0x2c12422832452861c7288289 z49 (by decide +kernel)) (bc (trC 0x1011821c31041c51c62072882c9 z37 (by decide +kernel)) (bc (trC 0xc31041451c62072482c9 z37 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z185 : V 4095 492 a6 8 := pz 492 3603 68719476735 32 32 [(1911,8)] (by decide +kernel) (bc (trC 0x104145186207248289 z32 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z186 : V 4095 3052 a6 7 := pz 3052 1043 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z187 : V 4095 2332 a2 8 := pz 2332 1763 34359738367 32 32 [(3549,8)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c9 z45 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z188 : V 4095 2844 a3 8 := pz 2844 1251 68719476735 133152 141410 [(255,6),(3549,7),(3003,6)] (by decide +kernel) (bc (trC 0x0 z9 (by decide +kernel)) (bc (trC 0x820c31041851c62072882c9 z46 (by decide +kernel)) (bc (trC 0xc31041451c62072482c9 z41 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z189 : V 4095 2844 a8 7 := pz 2844 1251 68719476735 32 32 [(3549,7)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c9 z47 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z190 : V 4095 924 a8 7 := pz 924 3171 68719476735 32 32 [(3549,7)] (by decide +kernel) (bc (trC 0x820c32042852c6287288289 z47 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z191 : V 4095 1948 a6 8 := pz 1948 2147 34359738367 32 32 [(3549,8)] (by decide +kernel) (bc (trC 0xc22042c52862c72c9 z50 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z192 : V 4095 3036 a2 6 := pz 3036 1059 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z193 : V 4095 1980 a7 6 := pz 1980 2115 4294967295 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z194 : V 4095 2678 a1 7 := pz 2678 1417 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z195 : V 4095 1910 a1 8 := pz 1910 2185 4294967295 32 32 [(4039,8)] (by decide +kernel) (bc (trC 0x1841c52062472882c9 z50 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z196 : V 4095 1870 a12 8 := pz 1870 2225 34359738367 133152 137314 [(4039,6),(3647,7),(511,7)] (by decide +kernel) (bc (trC 0x1841c52062472882c9 z51 (by decide +kernel)) (bc (trC 0x821452472c8289 z47 (by decide +kernel)) (bc (trC 0x0 z47 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z197 : V 4095 2334 a2 8 := pz 2334 1761 68719476735 32 32 [(3003,8)] (by decide +kernel) (bc (trC 0xc31041451c62072482c9 z45 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z198 : V 4095 3358 a3 7 := pz 3358 737 34359738367 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z199 : V 4095 1438 a8 8 := pz 1438 2657 34359738367 8521760 8788130 [(3855,6),(3549,6),(3003,7),(1911,7)] (by decide +kernel) (bc (trC 0xc32052462c7288 z14 (by decide +kernel)) (bc (trC 0x820c31041851c62072882c9 z51 (by decide +kernel)) (bc (trC 0xc32042452c62472c82c9 z47 (by decide +kernel)) (bc (trC 0x104145186207248289 z47 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z200 : V 4095 1950 a3 8 := pz 1950 2145 4294967295 32 32 [(3003,8)] (by decide +kernel) (bc (trC 0xc31041451c62072482c9 z50 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z201 : V 4095 1950 a6 8 := pz 1950 2145 4294967295 32 32 [(3003,8)] (by decide +kernel) (bc (trC 0xc20c32042c52462c7249 z50 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z202 : V 4095 3025 a2 7 := pz 3025 1070 34359738367 8521760 9054370 [(3855,5),(255,5),(3549,5),(3003,5)] (by decide +kernel) (bc (trC 0x822052862472c8 z15 (by decide +kernel)) (bc (trC 0x0 z15 (by decide +kernel)) (bc (trC 0x820c32042852c6287288289 z54 (by decide +kernel)) (bc (trC 0xc31041451c62072482c9 z54 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z203 : V 4095 857 a8 7 := pz 857 3238 68719476735 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z204 : V 4095 2905 a3 8 := pz 2905 1190 34359738367 8521760 9054370 [(4080,6),(255,6),(3549,6),(1911,6)] (by decide +kernel) (bc (trC 0x1011421c31842052462c7288 z17 (by decide +kernel)) (bc (trC 0x1011421c3184 z16 (by decide +kernel)) (bc (trC 0x820c32042852c6287288289 z55 (by decide +kernel)) (bc (trC 0x104145186207248289 z53 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z205 : V 4095 2009 a6 7 := pz 2009 2086 4294967295 2080 2146 [(4080,5),(3855,6)] (by decide +kernel) (bc (trC 0x2012c22432841c61c7 z19 (by decide +kernel)) (bc (trC 0x2052462872c8 z18 (by decide +kernel)) ball_nil)) (by decide +kernel)
lemma z206 : V 4095 3821 a1 6 := pz 3821 274 134217727 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z207 : V 4095 1981 a2 7 := pz 1981 2114 134217727 32 34 [(255,5)] (by decide +kernel) (bc (trC 0x0 z19 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a15:List Nat:=[56,448,3584,28672,9362,18724]
lemma z208 : V 32767 15232 a15 7 := pz 15232 17535 18014398509481983 32 31 [(32711,8)] (by decide +kernel) (bc (trC 0x1841c52062472882c930a34b38c z73 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z209 : V 32767 32032 a15 5 := pz 32032 735 72057594037927935 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a16:List Nat:=[7,56,448,28672,4681,9362,18724]
lemma z210 : V 32767 7328 a16 8 := pz 7328 25439 1125899906842623 32 32 [(32760,8)] (by decide +kernel) (bc (trC 0xc11021431841c52062472882c930a34b38c z138 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z211 : V 32767 23712 a16 7 := pz 23712 9055 18014398509481983 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z212 : V 32767 29344 a15 7 := pz 29344 3423 18014398509481983 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a17:List Nat:=[7,56,448,3584,9362,18724]
lemma z213 : V 32767 29344 a17 9 := pz 29344 3423 18014398509481983 32 32 [(32760,9)] (by decide +kernel) (bc (trC 0xc11021431841c52062472882c930a34b38c z149 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a18:List Nat:=[7,448,3584,28672,9362,18724]
lemma z214 : V 32767 15008 a18 9 := pz 15008 17759 18014398509481983 32 32 [(32760,9)] (by decide +kernel) (bc (trC 0xc11021431841c52062472882c930a34b38c z151 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a19:List Nat:=[7,56,3584,28672,9362,18724]
lemma z215 : V 32767 31392 a19 8 := pz 31392 1375 72057594037927935 32 32 [(32760,8)] (by decide +kernel) (bc (trC 0xc11021431841c52062472882c930a34b38c z155 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z216 : V 32767 23968 a15 7 := pz 23968 8799 72057594037927935 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z217 : V 32767 13216 a15 8 := pz 13216 19551 18014398509481983 32 32 [(32711,8)] (by decide +kernel) (bc (trC 0x821842051c62472c828930a38b34c z70 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z218 : V 32767 13216 a18 8 := pz 13216 19551 18014398509481983 32 32 [(32760,8)] (by decide +kernel) (bc (trC 0xc11021431841c52062472882c930a34b38c z160 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z219 : V 32767 29600 a15 7 := pz 29600 3167 72057594037927935 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z220 : V 32767 29600 a18 8 := pz 29600 3167 72057594037927935 32 32 [(32760,8)] (by decide +kernel) (bc (trC 0xc11021431841c52062472882c930a34b38c z163 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z221 : V 32767 29600 a17 9 := pz 29600 3167 72057594037927935 32 32 [(32760,9)] (by decide +kernel) (bc (trC 0xc11021431841c52062472882c930a34b38c z165 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z222 : V 32767 15264 a15 8 := pz 15264 17503 72057594037927935 32 32 [(32711,8)] (by decide +kernel) (bc (trC 0x1841c52062472882c930a34b38c z73 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z223 : V 32767 15264 [7,56,3584,28672,4681,9362,18724] 7 := pz 15264 17503 72057594037927935 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a20:List Nat:=[7,56,448,3584,4681,9362,18724]
lemma z224 : V 32767 15264 a20 9 := pz 15264 17503 72057594037927935 32 32 [(32760,9)] (by decide +kernel) (bc (trC 0xc11021431841c52062472882c930a34b38c z170 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z225 : V 32767 15280 a15 8 := pz 15280 17487 72057594037927935 32 32 [(32319,8)] (by decide +kernel) (bc (trC 0x2472882c930a34b38c z73 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z226 : V 32767 14960 a15 9 := pz 14960 17807 72057594037927935 8521760 8788066 [(32711,7),(32319,8),(29183,8),(4095,8)] (by decide +kernel) (bc (trC 0x1841c52062472882c930a34b38c z76 (by decide +kernel)) (bc (trC 0x2472882c930a34b38c z73 (by decide +kernel)) (bc (trC 0x8214520830a38b34c z70 (by decide +kernel)) (bc (trC 0x0 z70 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z227 : V 32767 23296 [992,31744,2114,4228,8456,16912] 5 := pz 23296 9471 1125899906842623 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z228 : V 32767 31488 [992,31744,2114,4228,8456,16912] 5 := pz 31488 1279 18014398509481983 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z229 : V 32767 27520 [992,31744,2114,4228,8456,16912] 5 := pz 27520 5247 18014398509481983 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z230 : V 32767 22800 [31,31744,2114,4228,8456,16912] 7 := pz 22800 9967 1125899906842623 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z231 : V 32767 6928 [31,992,2114,4228,8456,16912] 7 := pz 6928 25839 1125899906842623 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a21:List Nat:=[992,31744,2114,4228,8456,16912]
lemma z232 : V 32767 10640 a21 8 := pz 10640 22127 1125899906842623 133152 137313 [(30653,7),(28539,7),(24311,7)] (by decide +kernel) (bc (trC 0x28130238334428538628734838934a34b38c z88 (by decide +kernel)) (bc (trC 0x1411822432041451862082892ca38b34c z88 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c z87 (by decide +kernel)) ball_nil))) (by decide +kernel)
abbrev a22:List Nat:=[31,31744,2114,4228,8456,16912]
lemma z233 : V 32767 10640 a22 8 := pz 10640 22127 1125899906842623 133152 137313 [(30653,7),(24311,7),(15855,7)] (by decide +kernel) (bc (trC 0x28130238334428538628734838934a34b38c z89 (by decide +kernel)) (bc (trC 0x1411822431c41451862482892ca38b30c z87 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c z83 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z234 : V 32767 27024 a22 8 := pz 27024 5743 18014398509481983 32 32 [(30653,8)] (by decide +kernel) (bc (trC 0x820c310428530634738830938a30b38c z98 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z235 : V 32767 14736 a21 7 := pz 14736 18031 18014398509481983 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z236 : V 32767 31120 a21 7 := pz 31120 1647 72057594037927935 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z237 : V 32767 9616 a22 9 := pz 9616 23151 1125899906842623 32 32 [(24311,9)] (by decide +kernel) (bc (trC 0x1411822431c41451862482892ca38b30c z93 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z238 : V 32767 30160 a21 7 := pz 30160 2607 72057594037927935 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a23:List Nat:=[31,992,31744,2114,4228,8456,16912]
lemma z239 : V 32767 5424 a23 8 := pz 5424 27343 1125899906842623 32 32 [(30653,8)] (by decide +kernel) (bc (trC 0x820c31041451c620724828930a34b38c z127 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z240 : V 32767 21808 a22 9 := pz 21808 10959 18014398509481983 32 32 [(30653,9)] (by decide +kernel) (bc (trC 0x820c31041451c620724828930a34b38c z129 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z241 : V 32767 21808 a23 7 := pz 21808 10959 18014398509481983 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z242 : V 32767 11376 [992,31744,4228,8456,16912] 7 := pz 11376 21391 18014398509481983 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a24:List Nat:=[992,31744,4228,8456,16912]
lemma z243 : V 32767 15472 a24 7 := pz 15472 17295 72057594037927935 32 32 [(24311,7)] (by decide +kernel) (bc (trC 0x1041451861c72482892ca30b38c z132 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z244 : V 32767 7536 a24 8 := pz 7536 25231 72057594037927935 32 31 [(30653,9)] (by decide +kernel) (bc (trC 0x820c31041451c620724828930a34b38c z126 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z245 : V 32767 10904 a22 8 := pz 10904 21863 18014398509481983 32 32 [(30653,8)] (by decide +kernel) (bc (trC 0x28130238334428538628734838934a34b38c z98 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z246 : V 32767 1688 a23 9 := pz 1688 31079 1125899906842623 32 32 [(30653,9)] (by decide +kernel) (bc (trC 0x820c31041451c620724828930a34b38c z176 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z247 : V 32767 9944 a21 9 := pz 9944 22823 72057594037927935 32 32 [(28539,9)] (by decide +kernel) (bc (trC 0xc31041451862072482892ca34b38c z177 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev c248q:ℕ:=72057594037927935
abbrev c248f (k : ℕ) (s : St) : Bool := !vetoF (fun _ _ => false) 32767 5848 26919 c248q 8521760 k s.ls s.pz s.ws
abbrev c248L : List St := (((mkInpwA 32767 5848 [(30653,8),(28539,9),(24311,8),(15855,9)] a21).sublists.filter (okRoot c248q 8521760 8792162 10)).map (fun l => (⟨0, Nat.sub 8792162 (sumC l), l⟩ : St)))
abbrev c248Y1 : List St := (c248L).flatMap (kidsL 32767 c248q 8521760 9)
lemma c248h2 : ((c248Y1.take 10)).all (c248f 9) = true := by decide +kernel
lemma c248h3 : (((c248Y1.drop 10).take 3)).all (c248f 9) = true := by decide +kernel
lemma c248h4 : (((c248Y1.drop 13).take 5)).all (c248f 9) = true := by decide +kernel
lemma c248h5 : ((c248Y1.drop 18)).all (c248f 9) = true := by decide +kernel
lemma c248h6 : (c248Y1).all (c248f 9) = true := (all_first c248Y1 (c248f 9) 10 c248h2 (all_next c248Y1 (c248f 9) 10 3 c248h3 (all_next c248Y1 (c248f 9) 13 5 c248h4 c248h5)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c248h7 : (c248L).all (c248f 10) = true :=
  expandV (fun _ _ => false) 32767 5848 26919 c248q 8521760 7 (c248L) (by decide +kernel) c248h6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z248 : V 32767 5848 a21 10 := pz 5848 26919 72057594037927935 8521760 8792162 [(30653,8),(28539,9),(24311,8),(15855,9)] (by decide +kernel) (bc (trC 0x1412021c32441452461c724828934a30b38c z179 (by decide +kernel)) (bc (trC 0xc31041451862072482892ca34b38c z175 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c z114 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c z104 (by decide +kernel)) ball_nil)))) c248h7
lemma z249 : V 32767 5848 a22 10 := pz 5848 26919 72057594037927935 545392672 562436195 [(32736,7),(30653,9),(28539,9),(24311,9),(15855,9)] (by decide +kernel) (bc (trC 0x1412021832441c52863472c838930a z56 (by decide +kernel)) (bc (trC 0x1412021c32441452461c724828934a30b38c z177 (by decide +kernel)) (bc (trC 0x14120218324414524620724828934a2cb38c z175 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c z115 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c z106 (by decide +kernel)) ball_nil))))) (by decide +kernel)
lemma z250 : V 32767 5848 a23 9 := pz 5848 26919 72057594037927935 32 32 [(28539,9)] (by decide +kernel) (bc (trC 0xc31041451862072482892ca34b38c z176 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev c251q:ℕ:=72057594037927935
abbrev c251f (k : ℕ) (s : St) : Bool := !vetoF (fun _ _ => false) 32767 19640 13127 c251q 8521760 k s.ls s.pz s.ws
abbrev c251L : List St := (((mkInpwA 32767 19640 [(30653,8),(28539,8),(24311,7),(15855,8)] a23).sublists.filter (okRoot c251q 8521760 8792161 9)).map (fun l => (⟨0, Nat.sub 8792161 (sumC l), l⟩ : St)))
lemma c251h1 : ((c251L.take 3)).all (c251f 9) = true := by decide +kernel
lemma c251h2 : ((c251L.drop 3)).all (c251f 9) = true := by decide +kernel
lemma c251h3 : (c251L).all (c251f 9) = true := (all_first c251L (c251f 9) 3 c251h1 c251h2)
lemma z251 : V 32767 19640 a23 9 := pz 19640 13127 72057594037927935 8521760 8792161 [(30653,8),(28539,8),(24311,7),(15855,8)] (by decide +kernel) (bc (trC 0x820c310428530634738830938a30b38c z190 (by decide +kernel)) (bc (trC 0xc31041451862072482892ca34b38c z189 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c z131 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c z127 (by decide +kernel)) ball_nil)))) c251h3
lemma z252 : V 32767 29348 a17 9 := pz 29348 3419 72057594037927935 32 32 [(32711,9)] (by decide +kernel) (bc (trC 0x1841c52062472882c930a34b38c z149 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z253 : V 32767 29348 a20 8 := pz 29348 3419 72057594037927935 32 32 [(32711,8)] (by decide +kernel) (bc (trC 0x1841c52062472882c930a34b38c z150 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z254 : V 32767 5012 a15 9 := pz 5012 27755 18014398509481983 32 32 [(4095,9)] (by decide +kernel) (bc (trC 0x0 z137 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a25:List Nat:=[7,448,3584,28672,4681,9362,18724]
lemma z255 : V 32767 21396 a25 9 := pz 21396 11371 72057594037927935 32 32 [(32319,9)] (by decide +kernel) (bc (trC 0x412842452c6347308389 z139 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a26:List Nat:=[7,56,3584,28672,4681,9362,18724]
abbrev c256q:ℕ:=72057594037927935
abbrev c256f (k : ℕ) (s : St) : Bool := !vetoF (fun _ _ => false) 32767 21396 11371 c256q 8521760 k s.ls s.pz s.ws
abbrev c256L : List St := (((mkInpwA 32767 21396 [(32760,8),(32711,8),(29183,7),(4095,8)] a26).sublists.filter (okRoot c256q 8521760 8792161 9)).map (fun l => (⟨0, Nat.sub 8792161 (sumC l), l⟩ : St)))
lemma c256h1 : ((c256L.take 3)).all (c256f 9) = true := by decide +kernel
lemma c256h2 : ((c256L.drop 3)).all (c256f 9) = true := by decide +kernel
lemma c256h3 : (c256L).all (c256f 9) = true := (all_first c256L (c256f 9) 3 c256h1 c256h2)
lemma z256 : V 32767 21396 a26 9 := pz 21396 11371 72057594037927935 8521760 8792161 [(32760,8),(32711,8),(29183,7),(4095,8)] (by decide +kernel) (bc (trC 0x1410c21032c424528620720838a30b34c z153 (by decide +kernel)) (bc (trC 0x412842452c634730838930a34b38c z143 (by decide +kernel)) (bc (trC 0x30a34b38c z142 (by decide +kernel)) (bc (trC 0x0 z138 (by decide +kernel)) ball_nil)))) c256h3
lemma z257 : V 32767 29588 a26 8 := pz 29588 3179 72057594037927935 32 32 [(4095,8)] (by decide +kernel) (bc (trC 0x0 z138 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z258 : V 32767 29588 a20 8 := pz 29588 3179 72057594037927935 32 32 [(32319,8)] (by decide +kernel) (bc (trC 0x2472882c930a34b38c z150 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z259 : V 32767 15252 a15 9 := pz 15252 17515 72057594037927935 32 32 [(32319,9)] (by decide +kernel) (bc (trC 0x2472882c930a34b38c z151 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z260 : V 32767 15252 a16 9 := pz 15252 17515 72057594037927935 32 32 [(32760,9)] (by decide +kernel) (bc (trC 0xc11421031842051c63073883492cb z170 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z261 : V 32767 11836 a23 9 := pz 11836 20931 72057594037927935 32 32 [(30653,9)] (by decide +kernel) (bc (trC 0x820c31041451c620724828930a34b38c z199 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z262 : V 32767 13886 a23 9 := pz 13886 18881 18014398509481983 32 32 [(24311,9)] (by decide +kernel) (bc (trC 0x1041451861c72482892ca30b38c z199 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z263 : V 32767 30537 a17 6 := pz 30537 2230 18014398509481983 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z264 : V 32767 7473 a23 8 := pz 7473 25294 72057594037927935 32 32 [(28539,8)] (by decide +kernel) (bc (trC 0xc31041451862072482892ca34b38c z203 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z265 : V 32767 28081 a22 9 := pz 28081 4686 18014398509481983 32 32 [(24311,9)] (by decide +kernel) (bc (trC 0x1041451861c72482892ca30b38c z204 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z266 : V 65535 42112 [15,240,61440,8738,17476,34952] 7 := pz 42112 23423 281474976710655 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a27:List Nat:=[240,3840,61440,8738,17476,34952]
lemma z267 : V 65535 58496 a27 6 := pz 58496 7039 36028797018963967 133152 137313 [(65295,5),(61695,5),(56797,5)] (by decide +kernel) (bc (trC 0xc32052462c728830934a3cb38c z81 (by decide +kernel)) (bc (trC 0x30934a38b3cc z81 (by decide +kernel)) (bc (trC 0x820c31041851c62072882c930a38b3cc z58 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z268 : V 65535 27776 a27 6 := pz 27776 37759 36028797018963967 2080 2145 [(65295,5),(56797,5)] (by decide +kernel) (bc (trC 0xc32052462c728830934a3cb38c z82 (by decide +kernel)) (bc (trC 0x820c31041851c63073883c93ca z58 (by decide +kernel)) ball_nil)) (by decide +kernel)
abbrev a28:List Nat:=[15,240,3840,8738,17476,34952]
lemma z269 : V 65535 27776 a28 8 := pz 27776 37759 36028797018963967 32 32 [(65520,8)] (by decide +kernel) (bc (trC 0x1011421831c42052462872c830934a38b3cc z98 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z270 : V 65535 60544 a27 6 := pz 60544 4991 1152921504606846975 2080 2210 [(4095,4),(30583,4)] (by decide +kernel) (bc (trC 0x0 z80 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z57 (by decide +kernel)) ball_nil)) (by decide +kernel)
lemma z271 : V 65535 24192 a27 7 := pz 24192 41343 1152921504606846975 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z272 : V 65535 56960 a27 7 := pz 56960 8575 9223372036854775807 32 32 [(48059,7)] (by decide +kernel) (bc (trC 0xc31041451c62072482c930a34b3cc z67 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z273 : V 65535 44224 a27 5 := pz 44224 21311 1152921504606846975 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z274 : V 65535 27328 a27 6 := pz 27328 38207 1152921504606846975 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z275 : V 65535 60096 a27 6 := pz 60096 5439 9223372036854775807 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z276 : V 65535 6848 a27 8 := pz 6848 58687 36028797018963967 133152 137313 [(56797,7),(48059,7),(30583,7)] (by decide +kernel) (bc (trC 0x820c32042852c628728828930a38b3cc z66 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z66 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z61 (by decide +kernel)) ball_nil))) (by decide +kernel)
abbrev a29:List Nat:=[15,3840,61440,8738,17476,34952]
lemma z277 : V 65535 23232 a29 9 := pz 23232 42303 1152921504606846975 32 32 [(65520,9)] (by decide +kernel) (bc (trC 0x1011421831c42052462872c830934a38b3cc z177 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z278 : V 65535 31424 a27 7 := pz 31424 34111 9223372036854775807 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z279 : V 65535 40640 a27 8 := pz 40640 24895 9223372036854775807 32 33 [(48059,7)] (by decide +kernel) (bc (trC 0xc31041451c62072482c930a34b3cc z67 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z280 : V 65535 48832 a27 7 := pz 48832 16703 18446744073709551615 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z281 : V 65535 45504 a27 8 := pz 45504 20031 1152921504606846975 32 32 [(56797,8)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c930a38b3cc z70 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z282 : V 65535 31168 a27 8 := pz 31168 34367 9223372036854775807 32 32 [(56797,8)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c930a38b3cc z73 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z283 : V 65535 31200 a27 8 := pz 31200 34335 18446744073709551615 32 32 [(48059,8)] (by decide +kernel) (bc (trC 0xc31041451c62072482c930a34b3cc z73 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a30:List Nat:=[15,240,3840,61440,8738,17476,34952]
lemma z284 : V 65535 13712 a30 8 := pz 13712 51823 1152921504606846975 2233928386592 2373548910752 [(65520,8),(65295,6),(61695,6),(4095,6),(56797,6),(48059,6),(30583,6)] (by decide +kernel) (bc (trC 0x1011421831c42052462872c830934a38b3cc z203 (by decide +kernel)) (bc (trC 0xc20c32052c62472883093ca34b38c z85 (by decide +kernel)) (bc (trC 0x8218630938a34b3cc z85 (by decide +kernel)) (bc (trC 0x0 z85 (by decide +kernel)) (bc (trC 0x820c33043853c638738838938a z77 (by decide +kernel)) (bc (trC 0xc32042452c62472c82c930a34b3cc z77 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z77 (by decide +kernel)) ball_nil))))))) (by decide +kernel)
lemma z285 : V 65535 46480 a27 8 := pz 46480 19055 9223372036854775807 545392672 562702434 [(65295,6),(4095,7),(56797,6),(48059,6),(30583,7)] (by decide +kernel) (bc (trC 0xc32052462c728830934a3cb38c z86 (by decide +kernel)) (bc (trC 0x0 z84 (by decide +kernel)) (bc (trC 0x820c31041851c63073883c93ca z79 (by decide +kernel)) (bc (trC 0xc32042452c62472c82c930a34b3cc z78 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z76 (by decide +kernel)) ball_nil))))) (by decide +kernel)
lemma z286 : V 65535 42120 [15,240,61440,8738,17476,34952] 7 := pz 42120 23415 36028797018963967 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z287 : V 65535 25736 a28 7 := pz 25736 39799 36028797018963967 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z288 : V 65535 11336 a28 8 := pz 11336 54199 36028797018963967 133152 137313 [(65520,7),(65295,7),(61695,7)] (by decide +kernel) (bc (trC 0x1011c21431843053c63473882ca2cb z88 (by decide +kernel)) (bc (trC 0x823053863473c828a z88 (by decide +kernel)) (bc (trC 0x3013823c33443053c634738830934a38b3cc z87 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z289 : V 65535 57928 a27 8 := pz 57928 7607 1152921504606846975 2080 2145 [(65295,7),(61695,7)] (by decide +kernel) (bc (trC 0x822052862472c830938a34b3cc z90 (by decide +kernel)) (bc (trC 0x30934a38b3cc z90 (by decide +kernel)) ball_nil)) (by decide +kernel)
abbrev a31:List Nat:=[15,240,3840,4369,8738,17476,34952]
lemma z290 : V 65535 57928 a31 8 := pz 57928 7607 1152921504606846975 2233928386592 2373548386466 [(65520,6),(65295,6),(61695,6),(61166,8),(56797,6),(48059,6),(30583,6)] (by decide +kernel) (bc (trC 0x1011c21431842052c62472883093ca34b38c z92 (by decide +kernel)) (bc (trC 0x822052862472c830938a34b3cc z92 (by decide +kernel)) (bc (trC 0x30934a38b3cc z92 (by decide +kernel)) (bc (trC 0x410820c31441851c62472882c934a38b3cc z150 (by decide +kernel)) (bc (trC 0x2012822c32042c52062c72c82c930a38b3cc z60 (by decide +kernel)) (bc (trC 0x1011421c31041452072482c930a34b3cc z60 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z60 (by decide +kernel)) ball_nil))))))) (by decide +kernel)
abbrev a32:List Nat:=[15,240,61440,8738,17476,34952]
lemma z291 : V 65535 53832 a32 9 := pz 53832 11703 1152921504606846975 545392672 562440354 [(65520,7),(65295,7),(4095,7),(48059,8),(30583,8)] (by decide +kernel) (bc (trC 0x1011c21431842052c62472883093ca34b38c z97 (by decide +kernel)) (bc (trC 0x822052862472c830938a34b3cc z97 (by decide +kernel)) (bc (trC 0x2012822c32442052c6247288 z87 (by decide +kernel)) (bc (trC 0x1011421c31041452072482c930a34b3cc z64 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z64 (by decide +kernel)) ball_nil))))) (by decide +kernel)
lemma z292 : V 65535 43592 a29 7 := pz 43592 21943 1152921504606846975 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z293 : V 65535 27208 a27 7 := pz 27208 38327 1152921504606846975 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z294 : V 65535 59976 a29 8 := pz 59976 5559 9223372036854775807 32 33 [(61695,7)] (by decide +kernel) (bc (trC 0x1011421c318430934a3cb38c z90 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z295 : V 65535 59976 a28 8 := pz 59976 5559 9223372036854775807 545392672 562698402 [(65520,6),(65295,6),(61695,7),(56797,6),(30583,7)] (by decide +kernel) (bc (trC 0x1011421c31842052462c728830934a3cb38c z101 (by decide +kernel)) (bc (trC 0x822052862472c830938a34b3cc z100 (by decide +kernel)) (bc (trC 0x30934a38b3cc z91 (by decide +kernel)) (bc (trC 0x820c32042852c628728828930a38b3cc z133 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z59 (by decide +kernel)) ball_nil))))) (by decide +kernel)
def t296_1:TreeB:=(.branch 80 (.branch 40 (.leaf (30583,7,[1799,8738,18244,28672])) (.leaf (30583,7,[1792,8743,18244,28672]))) (.branch 120 (.leaf (3822,6,[558,1092,2184,3584])) (.branch 160 (.leaf (30583,7,[1792,8743,26214,28672])) (.leaf (65520,8,[8736,17472,34944,61440,65280])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o296_1:treeOK 65535 39496 t296_1=true:=by decide +kernel
def t296_2:TreeB:=(.branch 280 (.branch 240 (.leaf (53469,6,[13,16452,32904,53248])) (.leaf (65520,8,[3840,17472,26208,34944,61440]))) (.branch 320 (.leaf (65520,8,[3840,8736,17472,52416,61440])) (.branch 360 (.leaf (30576,7,[1792,1904,8736,17472])) (.leaf (30576,7,[1792,8736,13104,28672])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o296_2:treeOK 65535 39496 t296_2=true:=by decide +kernel
def t296:TreeB:=(.branch 200 t296_1 t296_2)
lemma o296:treeOK 65535 39496 t296=true:=(jt 200 o296_1 o296_2)
abbrev c296q:ℕ:=1152921504606846975
abbrev c296f (k : ℕ) (s : St) : Bool := !vetoF (speedB t296 (marker5 t296)) 65535 39496 26039 c296q 545392672 k s.ls s.pz s.ws
abbrev c296L : List St := (((mkInpwA 65535 39496 [(65520,9),(61695,8),(4095,7),(56797,8),(30583,9)] a29).sublists.filter (okRoot c296q 545392672 562706593 10)).map (fun l => (⟨0, Nat.sub 562706593 (sumC l), l⟩ : St)))
abbrev c296Y1 : List St := (c296L).flatMap (kidsL 65535 c296q 545392672 9)
lemma c296h2 : ((c296Y1.take 3)).all (c296f 9) = true := by decide +kernel
lemma c296h3 : (((c296Y1.drop 3).take 12)).all (c296f 9) = true := by decide +kernel
lemma c296h4 : ((c296Y1.drop 15)).all (c296f 9) = true := by decide +kernel
lemma c296h5 : (c296Y1).all (c296f 9) = true := (all_first c296Y1 (c296f 9) 3 c296h2 (all_next c296Y1 (c296f 9) 3 12 c296h3 c296h4))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c296h6 : (c296L).all (c296f 10) = true :=
  expandV (speedB t296 (marker5 t296)) 65535 39496 26039 c296q 545392672 7 (c296L) (by decide +kernel) c296h5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z296 : V 65535 39496 a29 10 := prove_submatASVX (Q:=39496) (M:=65535) (A:=a29) (K:=10) (target:=39496) (ngoal:=26039) (m60:=1152921504606846975) (guard:=545392672) (binit:=562706593) (lanes:=[(65520,9),(61695,8),(4095,7),(56797,8),(30583,9)]) (speedPick (marker5 t296) o296) (by decide +kernel) (bc (trC 0x1011421c31842052462c728830934a3cb38c z104 (by decide +kernel)) (bc (trC 0x30934a38b3cc z95 (by decide +kernel)) (bc (trC 0x0 z88 (by decide +kernel)) (bc (trC 0x820c32042852c628728828930a38b3cc z134 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z62 (by decide +kernel)) ball_nil))))) c296h6
abbrev c297q:ℕ:=1152921504606846975
abbrev c297f (k : ℕ) (s : St) : Bool := !vetoF (fun _ _ => false) 65535 23112 42423 c297q 545392672 k s.ls s.pz s.ws
abbrev c297L : List St := (((mkInpwA 65535 23112 [(65520,7),(61695,7),(56797,7),(48059,7),(30583,7)] a29).sublists.filter (okRoot c297q 545392672 579479714 9)).map (fun l => (⟨0, Nat.sub 579479714 (sumC l), l⟩ : St)))
abbrev c297Y1 : List St := (c297L).flatMap (kidsL 65535 c297q 545392672 8)
lemma c297h2 : ((c297Y1.take 26)).all (c297f 8) = true := by decide +kernel
lemma c297h3 : ((c297Y1.drop 26)).all (c297f 8) = true := by decide +kernel
lemma c297h4 : (c297Y1).all (c297f 8) = true := (all_first c297Y1 (c297f 8) 26 c297h2 c297h3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c297h5 : (c297L).all (c297f 9) = true :=
  expandV (fun _ _ => false) 65535 23112 42423 c297q 545392672 6 (c297L) (by decide +kernel) c297h4
lemma z297 : V 65535 23112 a29 9 := pz 23112 42423 1152921504606846975 545392672 579479714 [(65520,7),(61695,7),(56797,7),(48059,7),(30583,7)] (by decide +kernel) (bc (trC 0x1011421c31842052462c728830934a3cb38c z103 (by decide +kernel)) (bc (trC 0x1011421c318430934a3cb38c z94 (by decide +kernel)) (bc (trC 0x820c32042852c628728828930a38b3cc z135 (by decide +kernel)) (bc (trC 0x1011421c31041452072482c930a34b3cc z66 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z63 (by decide +kernel)) ball_nil))))) c297h5
lemma z298 : V 65535 55880 a29 8 := pz 55880 9655 9223372036854775807 2080 2145 [(65520,7),(4095,7)] (by decide +kernel) (bc (trC 0x1011421c31842052462c728830934a3cb38c z108 (by decide +kernel)) (bc (trC 0x0 z88 (by decide +kernel)) ball_nil)) (by decide +kernel)
lemma z299 : V 65535 55880 a31 8 := pz 55880 9655 9223372036854775807 545392672 562436257 [(65520,7),(61695,6),(61166,7),(48059,7),(30583,7)] (by decide +kernel) (bc (trC 0x1011421c31842052462c728830934a3cb38c z110 (by decide +kernel)) (bc (trC 0x4114534930a38b3cc z92 (by decide +kernel)) (bc (trC 0x410820c31441851c63473883c9 z142 (by decide +kernel)) (bc (trC 0x1411021c31041453473083c93cb z68 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z65 (by decide +kernel)) ball_nil))))) (by decide +kernel)
lemma z300 : V 65535 31304 a29 8 := pz 31304 34231 9223372036854775807 133152 137377 [(65520,7),(61695,6),(4095,7)] (by decide +kernel) (bc (trC 0x1011c21431842052c62472883093ca34b38c z108 (by decide +kernel)) (bc (trC 0x1011421c318430934a3cb38c z96 (by decide +kernel)) (bc (trC 0x0 z88 (by decide +kernel)) ball_nil))) (by decide +kernel)
lemma z301 : V 65535 64072 a29 7 := pz 64072 1463 18446744073709551615 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z302 : V 65535 64072 a28 7 := pz 64072 1463 18446744073709551615 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z303 : V 65535 7752 a27 9 := pz 7752 57783 1152921504606846975 32 32 [(56797,9)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c930a38b3cc z137 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a33:List Nat:=[15,240,61440,4369,8738,17476,34952]
lemma z304 : V 65535 56904 a33 8 := pz 56904 8631 18446744073709551615 34905131040 35995920481 [(65520,7),(65295,7),(4095,6),(61166,7),(48059,7),(30583,7)] (by decide +kernel) (bc (trC 0x1011421c31842052462c728830934a3cb38c z118 (by decide +kernel)) (bc (trC 0x2052462872c830934a38b3cc z118 (by decide +kernel)) (bc (trC 0x0 z92 (by decide +kernel)) (bc (trC 0x410820c31441851c63473883c9 z145 (by decide +kernel)) (bc (trC 0x1011421c31041452072482c930a34b3cc z68 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z68 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
lemma z305 : V 65535 15944 a27 9 := pz 15944 49591 9223372036854775807 32 32 [(56797,9)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c930a38b3cc z137 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z306 : V 65535 15944 a33 8 := pz 15944 49591 9223372036854775807 545392672 562432097 [(65520,7),(65295,7),(56797,8),(48059,7),(30583,7)] (by decide +kernel) (bc (trC 0x1c11021431843c53063473882c92ca2cb z110 (by decide +kernel)) (bc (trC 0x810823853063473c828928a z110 (by decide +kernel)) (bc (trC 0x820c31041851c62072882c930a38b3cc z138 (by decide +kernel)) (bc (trC 0x1011421c31041452072482c930a34b3cc z69 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z69 (by decide +kernel)) ball_nil))))) (by decide +kernel)
lemma z307 : V 65535 48712 a32 8 := pz 48712 16823 18446744073709551615 2080 2145 [(65295,7),(4095,7)] (by decide +kernel) (bc (trC 0x822052862472c830938a34b3cc z117 (by decide +kernel)) (bc (trC 0x0 z91 (by decide +kernel)) ball_nil)) (by decide +kernel)
lemma z308 : V 65535 12616 a27 9 := pz 12616 52919 36028797018963967 32 32 [(56797,9)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c930a38b3cc z146 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z309 : V 65535 61768 a28 9 := pz 61768 3767 9223372036854775807 32 32 [(56797,9)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c930a38b3cc z149 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z310 : V 65535 31048 a27 9 := pz 31048 34487 9223372036854775807 32 32 [(56797,9)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c930a38b3cc z151 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z311 : V 65535 63816 a29 8 := pz 63816 1719 18446744073709551615 32 32 [(56797,8)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c930a38b3cc z155 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z312 : V 65535 27336 a28 9 := pz 27336 38199 9223372036854775807 133152 137313 [(65520,8),(65295,8),(61695,8)] (by decide +kernel) (bc (trC 0x3013c23433841c61c72ca2cb z174 (by decide +kernel)) (bc (trC 0x822052862472c830938a34b3cc z98 (by decide +kernel)) (bc (trC 0x30934a38b3cc z98 (by decide +kernel)) ball_nil))) (by decide +kernel)
abbrev a34:List Nat:=[240,3840,61440,4369,8738,17476,34952]
lemma z313 : V 65535 14024 a34 9 := pz 14024 51511 9223372036854775807 32 32 [(65295,9)] (by decide +kernel) (bc (trC 0x822052862472c830938a34b3cc z105 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z314 : V 65535 14024 a32 9 := pz 14024 51511 9223372036854775807 32 32 [(56797,9)] (by decide +kernel) (bc (trC 0x2012c228320420528620730a3cb38c z137 (by decide +kernel)) ball_nil) (by decide +kernel)
def t315_1:TreeB:=(.branch 40 (.leaf (3822,7,[14,224,546,1092])) (.leaf (56589,7,[13,17412,34824,53248])))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o315_1:treeOK 65535 14024 t315_1=true:=by decide +kernel
def t315:TreeB:=t315_1
lemma o315:treeOK 65535 14024 t315=true:=o315_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z315 : V 65535 14024 a33 9 := prove_submatASVX (Q:=14024) (M:=65535) (A:=a33) (K:=9) (target:=14024) (ngoal:=51511) (m60:=9223372036854775807) (guard:=545392672) (binit:=579213473) (lanes:=[(65520,8),(65295,7),(4095,8),(61166,8),(48059,7)]) (speedPick (marker5 t315) o315) (by decide +kernel) (bc (trC 0x2012c22432841c61c73093ca34b38c z178 (by decide +kernel)) (bc (trC 0x822052862472c830938a34b3cc z107 (by decide +kernel)) (bc (trC 0x0 z99 (by decide +kernel)) (bc (trC 0x3813c23433443453c62872c824928a2cb3cc z153 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z136 (by decide +kernel)) ball_nil))))) (by decide +kernel)
lemma z316 : V 65535 14024 a30 9 := pz 14024 51511 9223372036854775807 32 32 [(56797,9)] (by decide +kernel) (bc (trC 0x820c32042852c628728828930a38b3cc z140 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z317 : V 65535 46792 a32 9 := pz 46792 18743 18446744073709551615 8521760 8788065 [(65520,8),(65295,8),(4095,8),(56797,8)] (by decide +kernel) (bc (trC 0x2012c22432841c61c73093ca34b38c z182 (by decide +kernel)) (bc (trC 0x822052862472c830938a34b3cc z109 (by decide +kernel)) (bc (trC 0x0 z98 (by decide +kernel)) (bc (trC 0x820c32042852c628728828930a38b3cc z141 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z318 : V 65535 61896 a28 9 := pz 61896 3639 18446744073709551615 32 32 [(56797,9)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c930a38b3cc z165 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z319 : V 65535 54888 a27 7 := pz 54888 10647 18446744073709551615 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev c320q:ℕ:=9223372036854775807
abbrev c320f (k : ℕ) (s : St) : Bool := !vetoF (fun _ _ => false) 65535 53608 11927 c320q 545392672 k s.ls s.pz s.ws
abbrev c320L : List St := (((mkInpwA 65535 53608 [(65295,7),(4095,9),(56797,9),(48059,9),(30583,8)] a27).sublists.filter (okRoot c320q 545392672 579213411 10)).map (fun l => (⟨0, Nat.sub 579213411 (sumC l), l⟩ : St)))
abbrev c320Y1 : List St := (c320L).flatMap (kidsL 65535 c320q 545392672 9)
lemma c320h2 : ((c320Y1.take 8)).all (c320f 9) = true := by decide +kernel
lemma c320h3 : ((c320Y1.drop 8)).all (c320f 9) = true := by decide +kernel
lemma c320h4 : (c320Y1).all (c320f 9) = true := (all_first c320Y1 (c320f 9) 8 c320h2 c320h3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c320h5 : (c320L).all (c320f 10) = true :=
  expandV (fun _ _ => false) 65535 53608 11927 c320q 545392672 7 (c320L) (by decide +kernel) c320h4
lemma z320 : V 65535 53608 a27 10 := pz 53608 11927 9223372036854775807 545392672 579213411 [(65295,7),(4095,9),(56797,9),(48059,9),(30583,8)] (by decide +kernel) (bc (trC 0x2052462872c830934a38b3cc z122 (by decide +kernel)) (bc (trC 0x0 z102 (by decide +kernel)) (bc (trC 0x820c31041851c62072882c930a38b3cc z148 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z147 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z70 (by decide +kernel)) ball_nil))))) c320h5
lemma z321 : V 65535 61800 a28 9 := pz 61800 3735 18446744073709551615 32 32 [(48059,9)] (by decide +kernel) (bc (trC 0xc31041451c62072482c930a34b3cc z149 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev c322q:ℕ:=9223372036854775807
abbrev c322f (k : ℕ) (s : St) : Bool := !vetoF (fun _ _ => false) 65535 48488 17047 c322q 545392672 k s.ls s.pz s.ws
abbrev c322L : List St := (((mkInpwA 65535 48488 [(61695,7),(4095,7),(56797,7),(48059,7),(30583,8)] a27).sublists.filter (okRoot c322q 545392672 562702498 9)).map (fun l => (⟨0, Nat.sub 562702498 (sumC l), l⟩ : St)))
abbrev c322Y1 : List St := (c322L).flatMap (kidsL 65535 c322q 545392672 8)
lemma c322h2 : ((c322Y1.take 32)).all (c322f 8) = true := by decide +kernel
lemma c322h3 : ((c322Y1.drop 32)).all (c322f 8) = true := by decide +kernel
lemma c322h4 : (c322Y1).all (c322f 8) = true := (all_first c322Y1 (c322f 8) 32 c322h2 c322h3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c322h5 : (c322L).all (c322f 9) = true :=
  expandV (fun _ _ => false) 65535 48488 17047 c322q 545392672 6 (c322L) (by decide +kernel) c322h4
lemma z322 : V 65535 48488 a27 9 := pz 48488 17047 9223372036854775807 545392672 562702498 [(61695,7),(4095,7),(56797,7),(48059,7),(30583,8)] (by decide +kernel) (bc (trC 0x8218630938a34b3cc z108 (by decide +kernel)) (bc (trC 0x0 z108 (by decide +kernel)) (bc (trC 0x820c31041851c63073883c93ca z154 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z154 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z73 (by decide +kernel)) ball_nil))))) c322h5
lemma z323 : V 65535 48488 a33 8 := pz 48488 17047 9223372036854775807 34905131040 35995916385 [(65520,7),(65295,7),(4095,7),(61166,7),(48059,7),(30583,7)] (by decide +kernel) (bc (trC 0x1011c21431842052c62472883093ca34b38c z193 (by decide +kernel)) (bc (trC 0x410822452862072c834938a30b3cc z118 (by decide +kernel)) (bc (trC 0x0 z110 (by decide +kernel)) (bc (trC 0x410820c32442852c63473883c92ca34b38c z167 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z156 (by decide +kernel)) (bc (trC 0x4124420528628720828934a30b38c z74 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
lemma z324 : V 65535 20968 a27 9 := pz 20968 44567 9223372036854775807 545392672 562436193 [(65295,8),(61695,8),(4095,8),(56797,8),(48059,8)] (by decide +kernel) (bc (trC 0x2052462872c830934a38b3cc z120 (by decide +kernel)) (bc (trC 0x30934a38b3cc z114 (by decide +kernel)) (bc (trC 0x0 z111 (by decide +kernel)) (bc (trC 0x820c31041851c62072882c930a38b3cc z160 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z157 (by decide +kernel)) ball_nil))))) (by decide +kernel)
lemma z325 : V 65535 20968 a29 10 := pz 20968 44567 9223372036854775807 34905131040 36012697697 [(65520,9),(61695,9),(4095,8),(56797,9),(48059,8),(30583,9)] (by decide +kernel) (bc (trC 0x1011421c31842052462c728830934a3cb38c z197 (by decide +kernel)) (bc (trC 0x30934a38b3cc z115 (by decide +kernel)) (bc (trC 0x0 z112 (by decide +kernel)) (bc (trC 0x820c31041851c62072882c930a38b3cc z161 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z158 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z71 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
abbrev c326q:ℕ:=18446744073709551615
abbrev c326f (k : ℕ) (s : St) : Bool := !vetoF (fun _ _ => false) 65535 53736 11799 c326q 34905131040 k s.ls s.pz s.ws
abbrev c326L : List St := (((mkInpwA 65535 53736 [(65520,8),(65295,8),(4095,9),(56797,9),(48059,9),(30583,8)] a32).sublists.filter (okRoot c326q 34905131040 37069658274 10)).map (fun l => (⟨0, Nat.sub 37069658274 (sumC l), l⟩ : St)))
abbrev c326Y1 : List St := (c326L).flatMap (kidsL 65535 c326q 34905131040 9)
lemma c326h2 : ((c326Y1.take 6)).all (c326f 9) = true := by decide +kernel
lemma c326h3 : ((c326Y1.drop 6)).all (c326f 9) = true := by decide +kernel
lemma c326h4 : (c326Y1).all (c326f 9) = true := (all_first c326Y1 (c326f 9) 6 c326h2 c326h3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c326h5 : (c326L).all (c326f 10) = true :=
  expandV (fun _ _ => false) 65535 53736 11799 c326q 34905131040 7 (c326L) (by decide +kernel) c326h4
lemma z326 : V 65535 53736 a32 10 := pz 53736 11799 18446744073709551615 34905131040 37069658274 [(65520,8),(65295,8),(4095,9),(56797,9),(48059,9),(30583,8)] (by decide +kernel) (bc (trC 0x1011421831c42052462872c830934a38b3cc z198 (by decide +kernel)) (bc (trC 0x2052462872c830934a38b3cc z123 (by decide +kernel)) (bc (trC 0x0 z113 (by decide +kernel)) (bc (trC 0x820c31041851c62072882c930a38b3cc z164 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z159 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z72 (by decide +kernel)) ball_nil)))))) c326h5
lemma z327 : V 65535 46568 a27 9 := pz 46568 18967 9223372036854775807 545392672 562436194 [(65295,7),(4095,8),(56797,8),(48059,8),(30583,8)] (by decide +kernel) (bc (trC 0x2052462872c830934a38b3cc z128 (by decide +kernel)) (bc (trC 0x0 z114 (by decide +kernel)) (bc (trC 0x820c31041851c63073883c93ca z166 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z163 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z73 (by decide +kernel)) ball_nil))))) (by decide +kernel)
lemma z328 : V 65535 46568 a32 10 := pz 46568 18967 9223372036854775807 545392672 562436193 [(65520,9),(4095,9),(56797,9),(48059,9),(30583,9)] (by decide +kernel) (bc (trC 0x1011421c31842052462c728830934a3cb38c z200 (by decide +kernel)) (bc (trC 0x0 z116 (by decide +kernel)) (bc (trC 0x820c31041851c63073883c93ca z169 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z164 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z75 (by decide +kernel)) ball_nil))))) (by decide +kernel)
lemma z329 : V 65535 46568 a28 10 := pz 46568 18967 9223372036854775807 34905131040 35995924641 [(65520,9),(65295,8),(61695,7),(56797,9),(48059,9),(30583,9)] (by decide +kernel) (bc (trC 0x1011421c31842052462c728830934a3cb38c z201 (by decide +kernel)) (bc (trC 0x2052462872c830934a38b3cc z130 (by decide +kernel)) (bc (trC 0x8218630938a34b3cc z119 (by decide +kernel)) (bc (trC 0x820c31041851c63073883c93ca z168 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z165 (by decide +kernel)) (bc (trC 0x8210418530738834934a34c z75 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
lemma z330 : V 65535 46360 a30 8 := pz 46360 19175 9223372036854775807 545392672 579213409 [(65295,7),(61695,7),(4095,7),(56797,7),(30583,6)] (by decide +kernel) (bc (trC 0x2052462872c830934a38b3cc z131 (by decide +kernel)) (bc (trC 0x8218630938a34b3cc z124 (by decide +kernel)) (bc (trC 0x0 z121 (by decide +kernel)) (bc (trC 0x820c31041851c63073883c93ca z173 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z77 (by decide +kernel)) ball_nil))))) (by decide +kernel)
lemma z331 : V 65535 13720 a30 8 := pz 13720 51815 9223372036854775807 8521760 8788064 [(65295,8),(61695,7),(56797,7),(48059,7)] (by decide +kernel) (bc (trC 0x2052462872c830934a38b3cc z127 (by decide +kernel)) (bc (trC 0x8218630938a34b3cc z125 (by decide +kernel)) (bc (trC 0x820c33043853c638738838938a z173 (by decide +kernel)) (bc (trC 0xc32042452c62472c82c930a34b3cc z173 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z332 : V 65535 13656 a27 9 := pz 13656 51879 9223372036854775807 32 32 [(61695,9)] (by decide +kernel) (bc (trC 0x30934a38b3cc z126 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z333 : V 65535 29496 [240,3840,61440,17476,34952] 7 := pz 29496 36039 18446744073709551615 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z334 : V 65535 30520 [240,3840,61440,17476,34952] 7 := pz 30520 35015 9223372036854775807 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z335 : V 65535 20908 a27 10 := pz 20908 44627 9223372036854775807 34905131040 36012693601 [(65295,9),(61695,9),(4095,9),(56797,9),(48059,8),(30583,9)] (by decide +kernel) (bc (trC 0xc32052462c728830934a3cb38c z187 (by decide +kernel)) (bc (trC 0x30934a38b3cc z177 (by decide +kernel)) (bc (trC 0x0 z175 (by decide +kernel)) (bc (trC 0x1011821c31041c51c62072882c930a38b3cc z161 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z157 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z147 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
lemma z336 : V 65535 13740 a34 9 := pz 13740 51795 18446744073709551615 2233928386592 2303738648673 [(65295,8),(61695,8),(4095,8),(61166,8),(56797,8),(48059,8),(30583,8)] (by decide +kernel) (bc (trC 0x2412c22032842c52862472083493ca30b38c z180 (by decide +kernel)) (bc (trC 0x1011821431c430938a34b3cc z180 (by decide +kernel)) (bc (trC 0x0 z178 (by decide +kernel)) (bc (trC 0x2c12422833c43453863c724828938b3cc z153 (by decide +kernel)) (bc (trC 0x1811021c33843053c61c738928a38b z153 (by decide +kernel)) (bc (trC 0x410c32442052c62c720834a30b3cc z152 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z152 (by decide +kernel)) ball_nil))))))) (by decide +kernel)
lemma z337 : V 65535 46508 a27 9 := pz 46508 19027 9223372036854775807 32 32 [(4095,9)] (by decide +kernel) (bc (trC 0x0 z177 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z338 : V 65535 46508 a31 9 := pz 46508 19027 9223372036854775807 32 32 [(65295,9)] (by decide +kernel) (bc (trC 0x410c32452062c728834930a3cb38c z184 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z339 : V 65535 32172 a27 9 := pz 32172 33363 1152921504606846975 34905131040 37069924450 [(65295,7),(61695,8),(4095,7),(56797,7),(48059,8),(30583,7)] (by decide +kernel) (bc (trC 0xc32052462c728830934a3cb38c z192 (by decide +kernel)) (bc (trC 0x30934a38b3cc z182 (by decide +kernel)) (bc (trC 0x0 z181 (by decide +kernel)) (bc (trC 0x1011821c31041c51c63073883c93ca z171 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z166 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z154 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
lemma z340 : V 65535 45548 a32 10 := pz 45548 19987 9223372036854775807 34905131040 35996178530 [(65520,8),(65295,9),(4095,9),(56797,8),(48059,9),(30583,9)] (by decide +kernel) (bc (trC 0x1011821431c42052862472c830938a34b3cc z198 (by decide +kernel)) (bc (trC 0x2052462872c830934a38b3cc z188 (by decide +kernel)) (bc (trC 0x0 z185 (by decide +kernel)) (bc (trC 0x820c31041851c62072882c930a38b3cc z194 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z164 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c z162 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
lemma z341 : V 65535 31212 a28 10 := pz 31212 34323 1152921504606846975 545392672 562440289 [(65520,9),(65295,9),(61695,8),(56797,9),(48059,9)] (by decide +kernel) (bc (trC 0x1011421831c42052462872c830934a38b3cc z201 (by decide +kernel)) (bc (trC 0x2052462872c830934a38b3cc z191 (by decide +kernel)) (bc (trC 0xc31c730934a3cb38c z186 (by decide +kernel)) (bc (trC 0xc21041c51863073c838938a2cb z195 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc z169 (by decide +kernel)) ball_nil))))) (by decide +kernel)
lemma z342 : V 65535 31516 a30 9 := pz 31516 34019 9223372036854775807 32 32 [(56797,9)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c930a38b3cc z196 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z343 : V 65535 62865 a28 7 := pz 62865 2670 9223372036854775807 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z344 : V 65535 62297 a28 7 := pz 62297 3238 1152921504606846975 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z345 : V 65535 31705 a28 9 := pz 31705 33830 36028797018963967 545392672 579475553 [(65520,8),(65295,8),(61695,8),(56797,7),(48059,7)] (by decide +kernel) (bc (trC 0x3013c23433841c61c72ca2cb z207 (by decide +kernel)) (bc (trC 0x822052862472c830938a34b3cc z205 (by decide +kernel)) (bc (trC 0x30934a38b3cc z205 (by decide +kernel)) (bc (trC 0x820c32042852c63073883c928a30b38c z206 (by decide +kernel)) (bc (trC 0xc31041451c63073483c93ca3cb z206 (by decide +kernel)) ball_nil))))) (by decide +kernel)
abbrev a35:List Nat:=[56,448,3584,28672,229376,74898,149796]
lemma z346 : V 262143 119712 a35 10 := pz 119712 142431 1208925819614629174706175 32 32 [(262087,10)] (by decide +kernel) (bc (trC 0x1841c52062472882c930a34b38c3cd40e44f z226 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a36:List Nat:=[4032,258048,16644,33288,66576,133152]
lemma z347 : V 262143 46304 a36 9 := pz 46304 215839 151115727451828646838271 32 32 [(245499,9)] (by decide +kernel) (bc (trC 0xc31041451861c72482892ca30b34c3cd40e44f z244 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z348 : V 262143 111840 a36 7 := pz 111840 150303 1208925819614629174706175 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
lemma z349 : V 262143 62688 a36 9 := pz 62688 199455 1208925819614629174706175 32 32 [(228855,9)] (by decide +kernel) (bc (trC 0x1041451861c72082892ca30b34c38d40e44f z244 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a37:List Nat:=[63,4032,258048,8322,16644,33288,66576,133152]
lemma z350 : V 262143 31344 a37 10 := pz 31344 230799 1208925819614629174706175 32 32 [(245499,10)] (by decide +kernel) (bc (trC 0xc20c31041453063c734840944a3cb44c34d3ce44f z251 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a38:List Nat:=[7,56,448,28672,229376,37449,74898,149796]
lemma z351 : V 262143 105636 a38 10 := pz 105636 156507 1208925819614629174706175 32 32 [(262087,10)] (by decide +kernel) (bc (trC 0x1812021c31841c52062472c828930a38b34c3cd44e40f z256 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z352 : V 1048575 437248 [240,3840,61440,983040,139810,279620,559240] 6 := pz 437248 611327 19342813113834066795298815 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a39:List Nat:=[240,3840,61440,983040,139810,279620,559240]
lemma z353 : V 1048575 926848 a39 7 := pz 926848 121727 19342813113834066795298815 32 32 [(987135,7)] (by decide +kernel) (bc (trC 0x40d44e48f4d0 z267 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z354 : V 1048575 435328 a39 7 := pz 435328 613247 19342813113834066795298815 32 32 [(1044735,7)] (by decide +kernel) (bc (trC 0x8218630938a34b3cc40d48e44f4d0 z268 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z355 : V 1048575 959616 a39 7 := pz 959616 88959 2475880078570760549798248447 32 32 [(1044735,7)] (by decide +kernel) (bc (trC 0x8218630938a34b3cc40d48e44f4d0 z270 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a40:List Nat:=[15,240,61440,983040,139810,279620,559240]
lemma z356 : V 1048575 500864 a40 9 := pz 500864 547711 2475880078570760549798248447 32 32 [(1048560,9)] (by decide +kernel) (bc (trC 0x1011421831c42052462872c830934a38b3cc40d44e48f4d0 z300 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z357 : V 1048575 437376 a39 7 := pz 437376 611199 2475880078570760549798248447 32 32 [(1048335,7)] (by decide +kernel) (bc (trC 0x2052462872c830934a38b3cc40d44e48f4d0 z274 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z358 : V 1048575 781440 a39 9 := pz 781440 267135 633825300114114700748351602687 545392672 595994721 [(1048335,8),(1044735,8),(65535,7),(908765,8),(768955,6)] (by decide +kernel) (bc (trC 0x2052462872c830934a38b3cc40d44e48f4d0 z280 (by decide +kernel)) (bc (trC 0x8218630938a34b3cc40d48e44f4d0 z272 (by decide +kernel)) (bc (trC 0x0 z270 (by decide +kernel)) (bc (trC 0x820c31041851c62072882c930a38b3cc40d48e4cf z216 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc40d44e4cf z209 (by decide +kernel)) ball_nil))))) (by decide +kernel)
def t359_1:TreeB:=(.branch 80 (.branch 40 (.leaf (48059,7,[2816,8738,34952,45056,45232])) (.leaf (48059,7,[176,2816,8738,34952,47872]))) (.branch 120 (.leaf (48059,7,[176,8738,34952,45056,47872])) (.leaf (489223,7,[1792,28672,139778,279556,458752]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o359_1:treeOK 1048575 745088 t359_1=true:=by decide +kernel
def t359:TreeB:=t359_1
lemma o359:treeOK 1048575 745088 t359=true:=o359_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z359 : V 1048575 745088 a39 10 := prove_submatASVX (Q:=745088) (M:=1048575) (A:=a39) (K:=10) (target:=745088) (ngoal:=303487) (m60:=633825300114114700748351602687) (guard:=34905131040) (binit:=37086439585) (lanes:=[(1048335,9),(987135,8),(65535,8),(908765,9),(768955,8),(489335,8)]) (speedPick (marker5 t359) o359) (by decide +kernel) (bc (trC 0xc32052462c728830934a3cb38c40d44e4cf490 z283 (by decide +kernel)) (bc (trC 0x8218628a40d48e44f4d0 z272 (by decide +kernel)) (bc (trC 0x0 z271 (by decide +kernel)) (bc (trC 0x820c31041851c62072882c940a48b4cc38e3cf z222 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc40d44e4cf z219 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c40d44e48f z208 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
lemma z360 : V 1048575 465600 a39 10 := pz 465600 582975 79228162514264337593543950335 2233928386592 2372458129505 [(1048335,9),(1044735,9),(987135,8),(65535,9),(908765,9),(768955,9),(489335,8)] (by decide +kernel) (bc (trC 0x820c32052862c724830938a3cb34c40d48e4cf450 z281 (by decide +kernel)) (bc (trC 0xc31c730934a3cb38c40d44e4cf490 z281 (by decide +kernel)) (bc (trC 0x40d44e48f4d0 z278 (by decide +kernel)) (bc (trC 0x0 z276 (by decide +kernel)) (bc (trC 0x820c32042852c628728828930a38b3cc40d48e4cf z217 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc40d44e4cf z217 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c40d44e48f z212 (by decide +kernel)) ball_nil))))))) (by decide +kernel)
abbrev a41:List Nat:=[15,3840,61440,983040,139810,279620,559240]
lemma z361 : V 1048575 744128 a41 10 := pz 744128 304447 633825300114114700748351602687 32 32 [(65535,10)] (by decide +kernel) (bc (trC 0x0 z277 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z362 : V 1048575 514752 a41 10 := pz 514752 533823 1267650600228229401496703205375 32 32 [(1048560,10)] (by decide +kernel) (bc (trC 0x1011421831c42052462872c830934a38b3cc40d44e48f4d0 z339 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z363 : V 1048575 499392 a39 10 := pz 499392 549183 1267650600228229401496703205375 2233928386592 2372458129505 [(1048335,9),(1044735,9),(987135,8),(65535,9),(908765,9),(768955,9),(489335,8)] (by decide +kernel) (bc (trC 0x2052462872c830934a38b3cc40d44e48f4d0 z283 (by decide +kernel)) (bc (trC 0x30934a38b3cc40d44e48f4d0 z282 (by decide +kernel)) (bc (trC 0xc31c72cb40d44e4cf490 z280 (by decide +kernel)) (bc (trC 0x0 z279 (by decide +kernel)) (bc (trC 0x820c31041851c62072882c930a38b3cc40d48e4cf z225 (by decide +kernel)) (bc (trC 0xc31041451c62072482c930a34b3cc40d44e4cf z222 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c40d44e48f z219 (by decide +kernel)) ball_nil))))))) (by decide +kernel)
lemma z364 : V 1048575 340480 [992,31744,1015808,67650,135300,270600,541200] 6 := pz 340480 708095 37778931862957161709567 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a42:List Nat:=[992,31744,1015808,67650,135300,270600,541200]
lemma z365 : V 1048575 864768 a42 7 := pz 864768 183807 19342813113834066795298815 32 32 [(980925,7)] (by decide +kernel) (bc (trC 0x820c31041451c62072483c944a48b4cc48d48e48f490 z268 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z366 : V 1048575 881152 a42 7 := pz 881152 167423 2475880078570760549798248447 32 32 [(913275,7)] (by decide +kernel) (bc (trC 0xc31041451862072482892ca34b38c3cd40e48f4d0 z270 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z367 : V 1048575 480000 a42 7 := pz 480000 568575 2475880078570760549798248447 32 32 [(980925,7)] (by decide +kernel) (bc (trC 0x820c31041451c620724828930a34b38c3cd44e48f4d0 z274 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z368 : V 1048575 1004288 a42 8 := pz 1004288 44287 79228162514264337593543950335 34905131040 35995916450 [(1047583,6),(1016831,6),(980925,7),(913275,7),(777975,7),(507375,7)] (by decide +kernel) (bc (trC 0xc32862c734830938a3cb40c48d44e4cf z228 (by decide +kernel)) (bc (trC 0x3cb40c44d48e4cf z228 (by decide +kernel)) (bc (trC 0x820c31041451c620724828930a34b38c3cd44e48f4d0 z275 (by decide +kernel)) (bc (trC 0xc31042852c63473882c934a2cb34c3cd40e48f4d0 z270 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c3cd40e44f4d0 z270 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c3cd40e44f490 z267 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
lemma z369 : V 1048575 750336 a42 8 := pz 750336 298239 79228162514264337593543950335 34905131040 35996178594 [(1047583,6),(1016831,6),(980925,7),(913275,6),(777975,7),(507375,7)] (by decide +kernel) (bc (trC 0xc32862c734830938a3cb40c48d44e4cf z229 (by decide +kernel)) (bc (trC 0x3cb40c44d48e4cf z227 (by decide +kernel)) (bc (trC 0x820c31041451c62072483c944a48b4cc48d48e48f490 z275 (by decide +kernel)) (bc (trC 0xc31041451862072482892ca34b38c3cd40e48f4d0 z273 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c3cd40e44f4d0 z270 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c3cd40e44f490 z268 (by decide +kernel)) ball_nil)))))) (by decide +kernel)
lemma z370 : V 1048575 482048 a42 7 := pz 482048 566527 79228162514264337593543950335 32 32 [(913275,7)] (by decide +kernel) (bc (trC 0xc31041451862072482892ca34b38c3cd40e48f4d0 z274 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a43:List Nat:=[992,31744,1015808,135300,270600,541200]
lemma z371 : V 1048575 765536 a43 8 := pz 765536 283039 1267650600228229401496703205375 32 31 [(980925,9)] (by decide +kernel) (bc (trC 0x820c31041451c620724828930a34b38c3cd44e48f4d0 z285 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a44:List Nat:=[31,31744,1015808,67650,135300,270600,541200]
lemma z372 : V 1048575 741648 a44 9 := pz 741648 306927 2475880078570760549798248447 545392672 562436193 [(1048544,8),(1016831,8),(980925,8),(913275,8),(507375,8)] (by decide +kernel) (bc (trC 0x1411821c32442052862c730838934a3cb40c44d4ce48f z235 (by decide +kernel)) (bc (trC 0x3cb40c44d48e4cf z230 (by decide +kernel)) (bc (trC 0x820c31041451c620724828930a34b38c3cd44e48f4d0 z292 (by decide +kernel)) (bc (trC 0xc31042852c63473882c934a2cb34c3cd40e48f4d0 z286 (by decide +kernel)) (bc (trC 0xc32852c63473082c934a2cb30c3cd40e48f450 z266 (by decide +kernel)) ball_nil))))) (by decide +kernel)
lemma z373 : V 1048575 905488 a44 8 := pz 905488 143087 79228162514264337593543950335 32 31 [(980925,9)] (by decide +kernel) (bc (trC 0x820c31041451c620724828930a34b38c3cd44e48f4d0 z298 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z374 : V 1048575 973072 a44 9 := pz 973072 75503 633825300114114700748351602687 32 32 [(913275,9)] (by decide +kernel) (bc (trC 0xc31041451862072482892ca34b38c3cd40e48f4d0 z298 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a45:List Nat:=[31,992,31744,67650,135300,270600,541200]
lemma z375 : V 1048575 209680 a45 10 := pz 209680 838895 2475880078570760549798248447 2233928386592 2304812656737 [(1048544,9),(1047583,9),(1016831,8),(980925,8),(913275,9),(777975,8),(507375,9)] (by decide +kernel) (bc (trC 0x2813822c33443053c64c740848944a3cb44c4cd48e40f z245 (by decide +kernel)) (bc (trC 0xc20c33c64874084494ca34c34d z233 (by decide +kernel)) (bc (trC 0x3cb40c44d48e4cf z231 (by decide +kernel)) (bc (trC 0x3c14824c34443c54463c74c828934a38b30c44d38e4d0 z293 (by decide +kernel)) (bc (trC 0xc31042852c63473882c934a2cb34c3cd40e48f4d0 z288 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c3cd40e44f4d0 z287 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c3cd40e44f490 z269 (by decide +kernel)) ball_nil))))))) (by decide +kernel)
def t376_1:TreeB:=(.branch 40 (.leaf (754423,6,[736,66274,131204,524816,753664])) (.leaf (777239,6,[23552,67586,154628,540688,753664])))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o376_1:treeOK 1048575 993680 t376_1=true:=by decide +kernel
def t376:TreeB:=t376_1
lemma o376:treeOK 1048575 993680 t376=true:=o376_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z376 : V 1048575 993680 a42 10 := prove_submatASVX (Q:=993680) (M:=1048575) (A:=a42) (K:=10) (target:=993680) (ngoal:=54895) (m60:=633825300114114700748351602687) (guard:=2233928386592) (binit:=2441177602210) (lanes:=[(1047583,8),(1016831,8),(32767,9),(980925,9),(913275,9),(777975,9),(507375,7)]) (speedPick (marker5 t376) o376) (by decide +kernel) (bc (trC 0x822863072c834938a3cb44c40d48e4cf z236 (by decide +kernel)) (bc (trC 0x3cb40c44d48e4cf z236 (by decide +kernel)) (bc (trC 0x0 z232 (by decide +kernel)) (bc (trC 0x28130238334428538628734838934a34b38c3cd44e4cf490 z294 (by decide +kernel)) (bc (trC 0x1411822432041451862082892ca38b34c3cd40e4cf490 z294 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c3cd40e44f4d0 z289 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c3cd40e44f490 z275 (by decide +kernel)) ball_nil))))))) (by decide +kernel)
lemma z377 : V 1048575 698768 a44 10 := pz 698768 349807 79228162514264337593543950335 32 32 [(507375,10)] (by decide +kernel) (bc (trC 0x1451861c72082892ca30b34c3cd40e44f490 z277 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a46:List Nat:=[31,992,1015808,67650,135300,270600,541200]
lemma z378 : V 1048575 960912 a46 10 := pz 960912 87663 633825300114114700748351602687 32 32 [(777975,10)] (by decide +kernel) (bc (trC 0x1041451861c72482892ca30b38c3cd40e44f4d0 z291 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z379 : V 1048575 190864 a44 11 := pz 190864 857711 79228162514264337593543950335 2233928386592 2303738652769 [(1048544,10),(1016831,10),(32767,9),(980925,10),(913275,10),(777975,10),(507375,10)] (by decide +kernel) (bc (trC 0x1411822431c42052862c738830934a3cb40c4cd44e48f z247 (by decide +kernel)) (bc (trC 0xc32083cb40c48d44e4cf z237 (by decide +kernel)) (bc (trC 0x0 z234 (by decide +kernel)) (bc (trC 0x820c310428530634738830938a30b38c3cd44e48f4d0 z314 (by decide +kernel)) (bc (trC 0x1411822432041451862082892ca38b34c3cd40e4cf490 z303 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c3cd40e44f4d0 z297 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c3cd40e44f490 z277 (by decide +kernel)) ball_nil))))))) (by decide +kernel)
lemma z380 : V 1048575 453008 a44 10 := pz 453008 595567 633825300114114700748351602687 32 32 [(777975,10)] (by decide +kernel) (bc (trC 0x1041451861c72482892ca30b38c3cd40e44f4d0 z297 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z381 : V 1048575 780688 a44 10 := pz 780688 267887 1267650600228229401496703205375 32 32 [(980925,10)] (by decide +kernel) (bc (trC 0x820c310428530634738830938a30b38c3cd44e48f4d0 z317 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z382 : V 1048575 833936 a42 10 := pz 833936 214639 633825300114114700748351602687 32 32 [(777975,10)] (by decide +kernel) (bc (trC 0x1411822431c41451862482892ca38b30c3cd40e4cf450 z297 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z383 : V 1048575 899472 a42 9 := pz 899472 149103 1267650600228229401496703205375 8521760 8788065 [(1047583,8),(32767,8),(980925,8),(913275,8)] (by decide +kernel) (bc (trC 0x822863072c834938a3cb44c40d48e4cf z238 (by decide +kernel)) (bc (trC 0x0 z235 (by decide +kernel)) (bc (trC 0x820c31041451c620724828930a34b38c3cd44e48f4d0 z319 (by decide +kernel)) (bc (trC 0x1411822432041451862082892ca38b34c3cd40e4cf490 z301 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z384 : V 1048575 779664 a42 10 := pz 779664 268911 1267650600228229401496703205375 32 32 [(980925,10)] (by decide +kernel) (bc (trC 0x820c31041451c620724828930a34b38c3cd44e48f4d0 z322 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z385 : V 1048575 779664 a44 9 := pz 779664 268911 1267650600228229401496703205375 32 32 [(777975,9)] (by decide +kernel) (bc (trC 0x1041451861c72482892ca30b38c3cd40e44f4d0 z311 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z386 : V 1048575 898448 a44 10 := pz 898448 150127 1267650600228229401496703205375 32 32 [(777975,10)] (by decide +kernel) (bc (trC 0x1411822431c41451862482892ca38b30c3cd40e4cf450 z310 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z387 : V 1048575 779728 a42 10 := pz 779728 268847 633825300114114700748351602687 32 32 [(913275,10)] (by decide +kernel) (bc (trC 0xc31041451862072482892ca34b38c3cd40e48f4d0 z322 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a47:List Nat:=[31,992,31744,1015808,67650,135300,270600,541200]
abbrev c388q:ℕ:=79228162514264337593543950335
abbrev c388f (k : ℕ) (s : St) : Bool := !vetoF (fun _ _ => false) 1048575 628016 420559 c388q 142971416741920 k s.ls s.pz s.ws
abbrev c388L : List St := (((mkInpwA 1048575 628016 [(1048544,9),(1047583,8),(1016831,8),(32767,9),(980925,9),(913275,9),(777975,9),(507375,9)] a47).sublists.filter (okRoot c388q 142971416741920 147439273519265 10)).map (fun l => (⟨0, Nat.sub 147439273519265 (sumC l), l⟩ : St)))
lemma c388h1 : ((c388L.take 4)).all (c388f 10) = true := by decide +kernel
lemma c388h2 : ((c388L.drop 4)).all (c388f 10) = true := by decide +kernel
lemma c388h3 : (c388L).all (c388f 10) = true := (all_first c388L (c388f 10) 4 c388h1 c388h2)
lemma z388 : V 1048575 628016 a47 10 := pz 628016 420559 79228162514264337593543950335 142971416741920 147439273519265 [(1048544,9),(1047583,8),(1016831,8),(32767,9),(980925,9),(913275,9),(777975,9),(507375,9)] (by decide +kernel) (bc (trC 0x1411822431c42052862c738830934a3cb40c4cd44e48f z264 (by decide +kernel)) (bc (trC 0xc20c32863472c830938a3cb48c40d44e4cf z241 (by decide +kernel)) (bc (trC 0x821c73cb44c40d48e4cf z241 (by decide +kernel)) (bc (trC 0x0 z239 (by decide +kernel)) (bc (trC 0x820c31043c54464874c84494ca44b4cc44d44e44f450 z331 (by decide +kernel)) (bc (trC 0xc31042852c63473882c934a2cb34c3cd40e48f4d0 z330 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c3cd40e44f4d0 z330 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c3cd40e44f490 z284 (by decide +kernel)) ball_nil)))))))) c388h3
lemma z389 : V 1048575 240752 a43 9 := pz 240752 807823 633825300114114700748351602687 8521760 8788065 [(1016831,8),(32767,8),(913275,8),(777975,8)] (by decide +kernel) (bc (trC 0xc32083cb40c48d44e4cf z242 (by decide +kernel)) (bc (trC 0x0 z242 (by decide +kernel)) (bc (trC 0xc31041451862072483c940a48b4cc48d4ce4cf4d0 z333 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c3cd40e44f4d0 z333 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z390 : V 1048575 502896 a43 9 := pz 502896 545679 1267650600228229401496703205375 8521760 8788065 [(1016831,8),(32767,8),(913275,8),(777975,8)] (by decide +kernel) (bc (trC 0x3cb40c44d48e4cf z243 (by decide +kernel)) (bc (trC 0x0 z242 (by decide +kernel)) (bc (trC 0xc31041451862072482892ca34b38c3cd40e48f4d0 z334 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c3cd40e44f4d0 z333 (by decide +kernel)) ball_nil)))) (by decide +kernel)
lemma z391 : V 1048575 241008 a43 9 := pz 241008 807567 1267650600228229401496703205375 32 31 [(980925,10)] (by decide +kernel) (bc (trC 0x820c31041451c620724828930a34b38c3cd44e48f4d0 z332 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z392 : V 1048575 1025160 a40 8 := pz 1025160 23415 633825300114114700748351602687 0 0 [] (by decide +kernel) ball_nil (by decide +kernel)
abbrev a48:List Nat:=[15,240,3840,983040,69905,139810,279620,559240]
abbrev c393q:ℕ:=79228162514264337593543950335
abbrev c393f (k : ℕ) (s : St) : Bool := !vetoF (fun _ _ => false) 1048575 647752 400823 c393q 142971416741920 k s.ls s.pz s.ws
abbrev c393L : List St := (((mkInpwA 1048575 647752 [(1048560,9),(1048335,9),(1044735,9),(65535,9),(978670,9),(908765,8),(768955,8),(489335,9)] a48).sublists.filter (okRoot c393q 142971416741920 147509066733665 10)).map (fun l => (⟨0, Nat.sub 147509066733665 (sumC l), l⟩ : St)))
lemma c393h1 : ((c393L.take 4)).all (c393f 10) = true := by decide +kernel
lemma c393h2 : ((c393L.drop 4)).all (c393f 10) = true := by decide +kernel
lemma c393h3 : (c393L).all (c393f 10) = true := (all_first c393L (c393f 10) 4 c393h1 c393h2)
lemma z393 : V 1048575 647752 a48 10 := pz 647752 400823 79228162514264337593543950335 142971416741920 147509066733665 [(1048560,9),(1048335,9),(1044735,9),(65535,9),(978670,9),(908765,8),(768955,8),(489335,9)] (by decide +kernel) (bc (trC 0x1011c21431842052c62472883093ca34b38c40d4ce44f490 z306 (by decide +kernel)) (bc (trC 0x810822852062472c848940a44b4cc38d38e z299 (by decide +kernel)) (bc (trC 0x4114544940a48b4cc34d z299 (by decide +kernel)) (bc (trC 0x0 z290 (by decide +kernel)) (bc (trC 0x410820c34444854c64c74c84c934d38e3cf z253 (by decide +kernel)) (bc (trC 0x2012822c32042c52062c72c82c930a38b3cc40d48e4cf z211 (by decide +kernel)) (bc (trC 0x1011421c31041452072482c930a34b3cc40d44e4cf z211 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c40d44e48f z210 (by decide +kernel)) ball_nil)))))))) c393h3
lemma z394 : V 1048575 774728 a41 10 := pz 774728 273847 633825300114114700748351602687 32 32 [(489335,10)] (by decide +kernel) (bc (trC 0x10414518620724828930a34b38c40d44e48f z214 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z395 : V 1048575 895560 a41 9 := pz 895560 153015 633825300114114700748351602687 32 32 [(987135,9)] (by decide +kernel) (bc (trC 0x40d44e48f4d0 z298 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a49:List Nat:=[15,240,3840,61440,139810,279620,559240]
lemma z396 : V 1048575 989768 a49 11 := pz 989768 58807 633825300114114700748351602687 2233928386592 2303739172961 [(1048560,10),(1048335,10),(1044735,10),(987135,8),(908765,10),(768955,10),(489335,10)] (by decide +kernel) (bc (trC 0x1011421c31842052462c728830934a3cb38c40d44e4cf490 z321 (by decide +kernel)) (bc (trC 0x822052862472c830938a34b3cc40d48e44f4d0 z318 (by decide +kernel)) (bc (trC 0x30934a38b3cc40d44e48f4d0 z309 (by decide +kernel)) (bc (trC 0x40d44e48f4d0 z302 (by decide +kernel)) (bc (trC 0x820c32042852c628728828930a38b3cc40d48e4cf z252 (by decide +kernel)) (bc (trC 0x1011421c31041452072482c930a34b3cc40d44e4cf z221 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c40d44e48f z213 (by decide +kernel)) ball_nil))))))) (by decide +kernel)
lemma z397 : V 1048575 1006152 a39 9 := pz 1006152 42423 1267650600228229401496703205375 32 32 [(768955,9)] (by decide +kernel) (bc (trC 0x1011421c31041452072482c930a34b3cc40d44e4cf z220 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z398 : V 1048575 1006152 a41 10 := pz 1006152 42423 1267650600228229401496703205375 32 32 [(65535,10)] (by decide +kernel) (bc (trC 0x0 z297 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z399 : V 1048575 514632 a41 10 := pz 514632 533943 1267650600228229401496703205375 32 32 [(1048560,10)] (by decide +kernel) (bc (trC 0x1011421c31842052462c728830934a3cb38c40d44e4cf490 z322 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z400 : V 1048575 514632 a40 9 := pz 514632 533943 1267650600228229401496703205375 32 32 [(489335,9)] (by decide +kernel) (bc (trC 0x10414518620724828930a34b38c40d44e48f z215 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z401 : V 1048575 204360 a39 11 := pz 204360 844215 79228162514264337593543950335 2233928386592 2373531867233 [(1048335,10),(1044735,10),(987135,10),(65535,10),(908765,10),(768955,9),(489335,9)] (by decide +kernel) (bc (trC 0x822052862472c830938a34b3cc40d48e44f4d0 z324 (by decide +kernel)) (bc (trC 0x30934a38b3cc40d44e48f4d0 z308 (by decide +kernel)) (bc (trC 0x40d44e48f4d0 z305 (by decide +kernel)) (bc (trC 0x0 z303 (by decide +kernel)) (bc (trC 0x820c31041851c62072882c930a38b3cc40d48e4cf z254 (by decide +kernel)) (bc (trC 0x1011421c31041452072482c930a34b3cc40d44e4cf z218 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c40d44e48f z217 (by decide +kernel)) ball_nil))))))) (by decide +kernel)
lemma z402 : V 1048575 499272 a39 10 := pz 499272 549303 1267650600228229401496703205375 32 32 [(908765,10)] (by decide +kernel) (bc (trC 0x820c31041851c62072882c930a38b3cc40d48e4cf z259 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a50:List Nat:=[15,240,61440,983040,69905,139810,279620,559240]
abbrev c403q:ℕ:=1267650600228229401496703205375
abbrev c403f (k : ℕ) (s : St) : Bool := !vetoF (fun _ _ => false) 1048575 253512 795063 c403q 142971416741920 k s.ls s.pz s.ws
abbrev c403L : List St := (((mkInpwA 1048575 253512 [(1048560,9),(1048335,9),(987135,9),(65535,9),(978670,9),(908765,9),(768955,8),(489335,8)] a50).sublists.filter (okRoot c403q 142971416741920 151906039502945 10)).map (fun l => (⟨0, Nat.sub 151906039502945 (sumC l), l⟩ : St)))
lemma c403h1 : ((c403L.take 4)).all (c403f 10) = true := by decide +kernel
lemma c403h2 : ((c403L.drop 4)).all (c403f 10) = true := by decide +kernel
lemma c403h3 : (c403L).all (c403f 10) = true := (all_first c403L (c403f 10) 4 c403h1 c403h2)
lemma z403 : V 1048575 253512 a50 10 := pz 253512 795063 1267650600228229401496703205375 142971416741920 151906039502945 [(1048560,9),(1048335,9),(987135,9),(65535,9),(978670,9),(908765,9),(768955,8),(489335,8)] (by decide +kernel) (bc (trC 0x1c11021431844c54064474882c92ca2cb3cd3ce3cf z323 (by decide +kernel)) (bc (trC 0x810824854064474c828928a38d38e z323 (by decide +kernel)) (bc (trC 0x40d44e48f4d0 z306 (by decide +kernel)) (bc (trC 0x0 z304 (by decide +kernel)) (bc (trC 0x410820c31441851c63473883c944a48b4cc44d48e4cf z258 (by decide +kernel)) (bc (trC 0x820c31041851c62072882c940a48b4cc38e3cf z257 (by decide +kernel)) (bc (trC 0x1011421c31041452072482c930a34b3cc40d44e4cf z223 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c40d44e48f z223 (by decide +kernel)) ball_nil)))))))) c403h3
lemma z404 : V 1048575 726728 a39 11 := pz 726728 321847 633825300114114700748351602687 32 32 [(1048335,11)] (by decide +kernel) (bc (trC 0x822052862472c830938a34b3cc40d48e44f4d0 z320 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z405 : V 1048575 997064 a50 10 := pz 997064 51511 633825300114114700748351602687 32 32 [(65535,10)] (by decide +kernel) (bc (trC 0x0 z315 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z406 : V 1048575 505544 a40 10 := pz 505544 543031 633825300114114700748351602687 32 32 [(65535,10)] (by decide +kernel) (bc (trC 0x0 z317 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z407 : V 1048575 775784 a39 10 := pz 775784 272791 633825300114114700748351602687 32 32 [(1044735,10)] (by decide +kernel) (bc (trC 0x30934a38b3cc40d44e48f4d0 z322 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z408 : V 1048575 741864 a40 11 := pz 741864 306711 1267650600228229401496703205375 32 32 [(987135,11)] (by decide +kernel) (bc (trC 0x8218628a40d48e44f4d0 z326 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z409 : V 1048575 741864 a49 11 := pz 741864 306711 1267650600228229401496703205375 32 32 [(1044735,11)] (by decide +kernel) (bc (trC 0x30934a38b3cc40d44e48f4d0 z329 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z410 : V 1048575 765592 a42 9 := pz 765592 282983 633825300114114700748351602687 32 31 [(980925,10)] (by decide +kernel) (bc (trC 0x820c31041451c620724828930a34b38c3cd44e48f4d0 z337 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z411 : V 1048575 517848 a42 10 := pz 517848 530727 79228162514264337593543950335 32 32 [(913275,10)] (by decide +kernel) (bc (trC 0xc31041451862072482892ca34b38c3cd40e48f4d0 z339 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z412 : V 1048575 890584 a44 11 := pz 890584 157991 633825300114114700748351602687 32 32 [(32767,11)] (by decide +kernel) (bc (trC 0x0 z249 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z413 : V 1048575 996753 a49 9 := pz 996753 51822 633825300114114700748351602687 2233928386592 2373548644449 [(1048560,8),(1048335,8),(1044735,8),(987135,8),(908765,7),(768955,7),(489335,7)] (by decide +kernel) (bc (trC 0x1011421831c42052462872c830934a38b3cc40d44e48f4d0 z344 (by decide +kernel)) (bc (trC 0xc20c32052c62472883093ca34b38c40d4ce44f490 z343 (by decide +kernel)) (bc (trC 0x8218630938a34b3cc40d48e44f4d0 z343 (by decide +kernel)) (bc (trC 0x40d44e48f4d0 z343 (by decide +kernel)) (bc (trC 0x820c33043853c638738838938a40d48e4cf z263 (by decide +kernel)) (bc (trC 0xc32042452c62472c82c930a34b3cc40d44e4cf z263 (by decide +kernel)) (bc (trC 0x10414518620724828930a34b38c40d44e48f z263 (by decide +kernel)) ball_nil))))))) (by decide +kernel)
abbrev a51:List Nat:=[240,3840,61440,983040,15728640,2236962,4473924,8947848]
lemma z414 : V 16777215 7988352 a51 11 := pz 7988352 8788863 1393796574908163946345982392040522594123775 32 32 [(16776975,11)] (by decide +kernel) (bc (trC 0xc32052462c728830934a3cb38c40d44e4cf4905115525d3594 z359 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z415 : V 16777215 11627648 a51 11 := pz 11627648 5149567 43556142965880123323311949751266331066367 32 32 [(16776975,11)] (by decide +kernel) (bc (trC 0xc32052462c728830934a3cb38c40d44e4cf4905115525d3594 z360 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a52:List Nat:=[4032,258048,16515072,532610,1065220,2130440,4260880,8521760]
lemma z416 : V 16777215 11062272 a52 8 := pz 11062272 5714943 664613997892457936451903530140172287 32 32 [(12516335,8)] (by decide +kernel) (bc (trC 0x1451861c72082492ca30b34c38d3ce44f4904d15125535d4 z365 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z417 : V 16777215 15256576 a52 8 := pz 15256576 1520639 340282366920938463463374607431768211455 32 32 [(8255455,8)] (by decide +kernel) (bc (trC 0x1861c720824928a30b34c38d3ce40f4904d1512553594 z365 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z418 : V 16777215 15387648 a52 9 := pz 15387648 1389567 43556142965880123323311949751266331066367 32 32 [(15711995,9)] (by decide +kernel) (bc (trC 0xc31041451861c72482892ca30b34c3cd40e44f4904d15525935d4 z368 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z419 : V 16777215 8047616 a52 8 := pz 8047616 8729599 43556142965880123323311949751266331066367 32 32 [(14646775,8)] (by decide +kernel) (bc (trC 0x1041451861c72082892ca30b34c38d40e44f4904d15125935d4 z367 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a53:List Nat:=[63,4032,16515072,532610,1065220,2130440,4260880,8521760]
lemma z420 : V 16777215 6868000 a53 11 := pz 6868000 9909215 340282366920938463463374607431768211455 32 32 [(16244605,11)] (by decide +kernel) (bc (trC 0x820c31041451862072482892ca48b50c54d58e5cf5505d15525d3554 z375 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a54:List Nat:=[63,258048,16515072,532610,1065220,2130440,4260880,8521760]
lemma z421 : V 16777215 2573856 a54 12 := pz 2573856 14203359 340282366920938463463374607431768211455 32 32 [(16244605,12)] (by decide +kernel) (bc (trC 0x820c31041451862072482892ca30b38c3cd40e44f4905115525935d4 z379 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z422 : V 16777215 6014496 a52 11 := pz 6014496 10762719 1393796574908163946345982392040522594123775 32 32 [(16244605,11)] (by decide +kernel) (bc (trC 0x820c31041451862072482892ca48b50c54d58e5cf5505d15525d3554 z376 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a55:List Nat:=[63,4032,258048,16515072,532610,1065220,2130440,4260880,8521760]
lemma z423 : V 16777215 11326560 a55 11 := pz 11326560 5450655 1393796574908163946345982392040522594123775 32 32 [(14646775,11)] (by decide +kernel) (bc (trC 0x1041451861c72082892ca30b34c38d40e44f4904d15125935d4 z388 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a56:List Nat:=[4032,258048,16515072,1065220,2130440,4260880,8521760]
lemma z424 : V 16777215 6075616 a56 11 := pz 6075616 10701599 11150372599265311570767859136324180752990207 2233928386592 2372458125537 [(16773183,10),(16519167,8),(262143,10),(15711995,10),(14646775,10),(12516335,10),(8255455,9)] (by decide +kernel) (bc (trC 0x10430734838940a3cb44c48d4ce50f5905515d2 z349 (by decide +kernel)) (bc (trC 0xc324948d4ce54f5105915d2 z348 (by decide +kernel)) (bc (trC 0x0 z347 (by decide +kernel)) (bc (trC 0xc31041451861c72482892ca48b4cc54d58e5cf550591552593554 z391 (by decide +kernel)) (bc (trC 0x10414530634738840944a34b38c40d4904d15125935d4 z390 (by decide +kernel)) (bc (trC 0x1451861c72082492ca30b34c38d3ce44f4904d15125535d4 z389 (by decide +kernel)) (bc (trC 0x1861c720824928a30b34c38d3ce40f4904d1512553594 z371 (by decide +kernel)) ball_nil))))))) (by decide +kernel)
abbrev a57:List Nat:=[15,240,3840,983040,15728640,1118481,2236962,4473924,8947848]
lemma z425 : V 16777215 16376392 a57 11 := pz 16376392 400823 22300745198530623141535718272648361505980415 32 32 [(1048575,11)] (by decide +kernel) (bc (trC 0x0 z393 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z426 : V 16777215 4057672 a57 11 := pz 4057672 12719543 22300745198530623141535718272648361505980415 32 32 [(16773375,11)] (by decide +kernel) (bc (trC 0x30934a38b3cc40d44e48f4d05115525935d4 z403 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z427 : V 16777215 3743304 a51 12 := pz 3743304 13033911 1393796574908163946345982392040522594123775 32 32 [(15794175,12)] (by decide +kernel) (bc (trC 0x5115525935d4 z401 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a58:List Nat:=[992,31744,1015808,32505856,2164802,4329604,8659208,17318416]
lemma z428 : V 33554431 23409152 a58 9 := pz 23409152 10145279 87112285931760246646623899502532662132735 142971416741920 151837320288353 [(33553439,8),(33522687,8),(32538623,8),(1048575,7),(31389629,8),(29224827,8),(24895223,8),(16236015,7)] (by decide +kernel) (bc (trC 0x1021031042863872c830934a3cb4cc40d44e48f5106115525935d4 z367 (by decide +kernel)) (bc (trC 0x820c31c72083cb44c48d40e4cf5105915d2553614 z365 (by decide +kernel)) (bc (trC 0xc320834d5105515d2593614 z365 (by decide +kernel)) (bc (trC 0x0 z364 (by decide +kernel)) (bc (trC 0x820c31041451c62072483c944a48b4cc50d58e5cf6104915125935d4 z354 (by decide +kernel)) (bc (trC 0xc31041451862072482892ca34b38c50d54e5cf610611612 z354 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c3cd40e44f4d0511552593614 z353 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c3cd40e44f4905115525935d4 z352 (by decide +kernel)) ball_nil)))))))) (by decide +kernel)
lemma z429 : V 33554431 31797760 a58 9 := pz 31797760 1756671 22300745198530623141535718272648361505980415 32 32 [(33553439,9)] (by decide +kernel) (bc (trC 0x1021031042863872c830934a3cb4cc40d44e48f5106115525935d4 z368 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z430 : V 33554431 23933440 a58 9 := pz 23933440 9620991 22300745198530623141535718272648361505980415 142971416741920 151837320026209 [(33553439,8),(33522687,8),(32538623,8),(1048575,8),(31389629,8),(29224827,8),(24895223,8),(16236015,7)] (by decide +kernel) (bc (trC 0x1031042862c738830934a3cb40c4cd44e48f5105516125935d4 z370 (by decide +kernel)) (bc (trC 0x820c31c72083cb44c48d40e4cf5105915d2553614 z366 (by decide +kernel)) (bc (trC 0xc320834d5105515d2593614 z365 (by decide +kernel)) (bc (trC 0x0 z365 (by decide +kernel)) (bc (trC 0x820c31041451c62072483c944a48b4cc50d58e5cf6104915125935d4 z357 (by decide +kernel)) (bc (trC 0xc31041451862072482892ca34b38c50d54e5cf610611612 z355 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c3cd40e44f4d0511552593614 z355 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c3cd40e44f4905115525935d4 z352 (by decide +kernel)) ball_nil)))))))) (by decide +kernel)
lemma z431 : V 33554431 15544832 a58 9 := pz 15544832 18009599 22300745198530623141535718272648361505980415 32 32 [(33553439,9)] (by decide +kernel) (bc (trC 0x1021031042863872c830934a50b60c54d58e5cf4d14d24d3 z369 (by decide +kernel)) ball_nil) (by decide +kernel)
lemma z432 : V 33554431 23417600 a58 8 := pz 23417600 10136831 22300745198530623141535718272648361505980415 32 32 [(29224827,8)] (by decide +kernel) (bc (trC 0xc31042852c63473882c934a2cb34c50d54e5cf610611612 z357 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a59:List Nat:=[31,31744,1015808,32505856,2164802,4329604,8659208,17318416]
abbrev c433q:ℕ:=22835963083295358096932575511191922182123945983
abbrev c433f (k : ℕ) (s : St) : Bool := !vetoF (fun _ _ => false) 33554431 29053200 4501231 c433q 142971416741920 k s.ls s.pz s.ws
abbrev c433L : List St := (((mkInpwA 33554431 29053200 [(33554400,10),(33522687,10),(32538623,9),(1048575,10),(31389629,10),(29224827,9),(24895223,10),(16236015,10)] a59).sublists.filter (okRoot c433q 142971416741920 147440347261025 11)).map (fun l => (⟨0, Nat.sub 147440347261025 (sumC l), l⟩ : St)))
abbrev c433Y1 : List St := (c433L).flatMap (kidsL 33554431 c433q 142971416741920 10)
lemma c433h2 : ((c433Y1.take 7)).all (c433f 10) = true := by decide +kernel
lemma c433h3 : ((c433Y1.drop 7)).all (c433f 10) = true := by decide +kernel
lemma c433h4 : (c433Y1).all (c433f 10) = true := (all_first c433Y1 (c433f 10) 7 c433h2 c433h3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c433h5 : (c433L).all (c433f 11) = true :=
  expandV (fun _ _ => false) 33554431 29053200 4501231 c433q 142971416741920 8 (c433L) (by decide +kernel) c433h4
lemma z433 : V 33554431 29053200 a59 11 := pz 29053200 4501231 22835963083295358096932575511191922182123945983 142971416741920 147440347261025 [(33554400,10),(33522687,10),(32538623,9),(1048575,10),(31389629,10),(29224827,9),(24895223,10),(16236015,10)] (by decide +kernel) (bc (trC 0x1411821c32442052862c730838934a3cb40c44d4ce48f5105515926135d4 z383 (by decide +kernel)) (bc (trC 0x821c73cb44c40d48e4cf5105915525d3614 z374 (by decide +kernel)) (bc (trC 0x5105515925d3614 z373 (by decide +kernel)) (bc (trC 0x0 z372 (by decide +kernel)) (bc (trC 0x820c31041451c620724828930a34b38c3cd44e48f4d05115925d3614 z395 (by decide +kernel)) (bc (trC 0xc31042852c63473882c934a2cb34c3cd40e48f4d05115525d3614 z392 (by decide +kernel)) (bc (trC 0x1411821c32441451861c72892ca30b38c3cd40e44f4d0511552593614 z358 (by decide +kernel)) (bc (trC 0xc32852c63473082c934a2cb30c3cd40e48f4505115525d3594 z356 (by decide +kernel)) ball_nil)))))))) c433h5
def t434_1:TreeB:=(.branch 80 (.branch 40 (.leaf (507360,8,[15360,67648,135296,270592,491520])) (.leaf (7569632,6,[2162752,2326592,4325504,7340032]))) (.branch 120 (.leaf (507360,7,[15360,67648,270592,495744])) (.branch 160 (.leaf (372064,6,[11264,67648,270592,360448])) (.leaf (820025,6,[25,262408,524816,819200])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o434_1:treeOK 33554431 29010320 t434_1=true:=by decide +kernel
def t434_2:TreeB:=(.branch 240 (.leaf (845625,8,[25600,25625,270600,541200,819200])) (.leaf (7340256,5,[2097216,6291648,7340032])))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o434_2:treeOK 33554431 29010320 t434_2=true:=by decide +kernel
def t434_3:TreeB:=(.leaf (7347424,7,[7168,2099264,6297792,7340032]))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o434_3:treeOK 33554431 29010320 t434_3=true:=by decide +kernel
def t434_4:TreeB:=(.leaf (7576800,8,[7168,2164800,2328640,4329600,7340032]))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o434_4:treeOK 33554431 29010320 t434_4=true:=by decide +kernel
def t434_5:TreeB:=(.leaf (15744480,8,[15360,2099264,4198528,10496320,15728640]))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o434_5:treeOK 33554431 29010320 t434_5=true:=by decide +kernel
def t434_6:TreeB:=(.branch 440 (.leaf (372064,7,[11264,67648,270592,371712])) (.leaf (507360,8,[15360,67648,146560,270592,491520])))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o434_6:treeOK 33554431 29010320 t434_6=true:=by decide +kernel
def t434_7:TreeB:=(.branch 520 (.leaf (980896,6,[135296,270592,554496,950272])) (.branch 560 (.leaf (15729135,6,[2097231,4194436,8388872,15728640])) (.leaf (885627,7,[65627,262408,884736,885264]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o434_7:treeOK 33554431 29010320 t434_7=true:=by decide +kernel
def t434_8:TreeB:=(.branch 720 (.branch 640 (.leaf (439712,7,[13312,135296,405888,425984])) (.branch 680 (.leaf (372064,7,[11264,270592,304416,360448])) (.leaf (5243045,5,[5,165,4194436])))) (.branch 760 (.leaf (22042293,7,[21,4198532,16799248,22020096])) (.branch 800 (.leaf (30653,7,[29,4228,8456,30488])) (.leaf (372064,7,[11264,67648,101472,360448])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o434_8:treeOK 33554431 29010320 t434_8=true:=by decide +kernel
def t434_9:TreeB:=(.branch 920 (.branch 880 (.leaf (777952,6,[67648,135296,548352,753664])) (.leaf (372064,6,[67648,270592,360448,360800]))) (.branch 960 (.leaf (7347424,7,[2099264,4198528,7340032,7340256])) (.branch 1000 (.leaf (15729120,6,[4194432,6291648,10486080,15728640])) (.leaf (951229,7,[29,262408,950404,950932])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o434_9:treeOK 33554431 29010320 t434_9=true:=by decide +kernel
def t434_10:TreeB:=(.branch 1120 (.branch 1080 (.leaf (295209,5,[9,297,262408])) (.leaf (507360,7,[15360,67648,262144,270592,495744]))) (.branch 1160 (.leaf (951229,7,[29,262408,787224,950404])) (.branch 1200 (.leaf (507360,6,[15360,169120,270592,495744])) (.leaf (507360,7,[15360,67648,236768,270592,495744])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o434_10:treeOK 33554431 29010320 t434_10=true:=by decide +kernel
def t434_11:TreeB:=(.branch 1280 (.leaf (24311,8,[23,2114,4228,19026,23552])) (.leaf (820025,7,[25,825,262408,524816])))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o434_11:treeOK 33554431 29010320 t434_11=true:=by decide +kernel
def t434_12:TreeB:=(.branch 1360 (.leaf (507360,7,[11616,15360,67648,270592,495744])) (.branch 1400 (.leaf (951229,7,[29,262408,656020,950404])) (.leaf (507360,7,[15360,67648,270592,405888,495744]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o434_12:treeOK 33554431 29010320 t434_12=true:=by decide +kernel
def t434_13:TreeB:=(.branch 1480 (.leaf (507360,7,[67648,135296,229600,270592,491520])) (.branch 1520 (.leaf (951229,8,[29,131204,262408,787224,950272])) (.leaf (507360,7,[15360,135296,169120,270592,491520]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o434_13:treeOK 33554431 29010320 t434_13=true:=by decide +kernel
def t434_14:TreeB:=(.branch 1600 (.leaf (236768,7,[7168,135296,202944,229376])) (.branch 1640 (.leaf (951229,8,[29,131204,262408,656020,950272])) (.leaf (507360,8,[15360,67648,270592,372064,491520]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o434_14:treeOK 33554431 29010320 t434_14=true:=by decide +kernel
def t434:TreeB:=(.branch 840 (.branch 400 (.branch 200 t434_1 (.branch 280 t434_2 (.branch 320 t434_3 (.branch 360 t434_4 t434_5)))) (.branch 600 (.branch 480 t434_6 t434_7) t434_8)) (.branch 1240 (.branch 1040 t434_9 t434_10) (.branch 1440 (.branch 1320 t434_11 t434_12) (.branch 1560 t434_13 t434_14))))
lemma o434:treeOK 33554431 29010320 t434=true:=(jt 840 (jt 400 (jt 200 o434_1 (jt 280 o434_2 (jt 320 o434_3 (jt 360 o434_4 o434_5)))) (jt 600 (jt 480 o434_6 o434_7) o434_8)) (jt 1240 (jt 1040 o434_9 o434_10) (jt 1440 (jt 1320 o434_11 o434_12) (jt 1560 o434_13 o434_14))))
abbrev c434q:ℕ:=91343852333181432387730302044767688728495783935
abbrev c434f (k : ℕ) (s : St) : Bool := !vetoF (speedB t434 (marker5 t434)) 33554431 29010320 4544111 c434q 142971416741920 k s.ls s.pz s.ws
abbrev c434L : List St := (((mkInpwA 33554431 29010320 [(33554400,10),(33522687,10),(32538623,11),(1048575,11),(31389629,10),(29224827,10),(24895223,11),(16236015,11)] a59).sublists.filter (okRoot c434q 142971416741920 147440364034210 12)).map (fun l => (⟨0, Nat.sub 147440364034210 (sumC l), l⟩ : St)))
abbrev c434Y1 : List St := (c434L).flatMap (kidsL 33554431 c434q 142971416741920 11)
lemma c434h2 : ((c434Y1.take 20)).all (c434f 11) = true := by decide +kernel
lemma c434h3 : ((c434Y1.drop 20)).all (c434f 11) = true := by decide +kernel
lemma c434h4 : (c434Y1).all (c434f 11) = true := (all_first c434Y1 (c434f 11) 20 c434h2 c434h3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c434h5 : (c434L).all (c434f 12) = true :=
  expandV (speedB t434 (marker5 t434)) 33554431 29010320 4544111 c434q 142971416741920 9 (c434L) (by decide +kernel) c434h4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z434 : V 33554431 29010320 a59 12 := prove_submatASVX (Q:=29010320) (M:=33554431) (A:=a59) (K:=12) (target:=29010320) (ngoal:=4544111) (m60:=91343852333181432387730302044767688728495783935) (guard:=142971416741920) (binit:=147440364034210) (lanes:=[(33554400,10),(33522687,10),(32538623,11),(1048575,11),(31389629,10),(29224827,10),(24895223,11),(16236015,11)]) (speedPick (marker5 t434) o434) (by decide +kernel) (bc (trC 0x1412421831c42052863872c830934a3cb4cc40d44e48f5106115525935d4 z410 (by decide +kernel)) (bc (trC 0xc32083cb40c48d44e4cf5105515d2593614 z385 (by decide +kernel)) (bc (trC 0x822863072c834938a5105915525d3614 z378 (by decide +kernel)) (bc (trC 0x0 z377 (by decide +kernel)) (bc (trC 0x28130238334428538628734838934a34b38c50d58e60f5d05d14d3 z400 (by decide +kernel)) (bc (trC 0x1411822432041451862082892ca38b34c3cd40e4cf4905115526135d4 z397 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c3cd40e44f4d0511552593614 z394 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c3cd40e44f4905115525935d4 z361 (by decide +kernel)) ball_nil)))))))) c434h5
lemma z435 : V 33554431 24570256 a59 12 := pz 24570256 8984175 91343852333181432387730302044767688728495783935 142971416741920 147439273515105 [(33554400,11),(33522687,11),(32538623,11),(1048575,11),(31389629,11),(29224827,11),(24895223,11),(16236015,11)] (by decide +kernel) (bc (trC 0x1411822431c42052862c738830934a3cb40c4cd44e48f5105516125935d4 z411 (by decide +kernel)) (bc (trC 0xc32083cb40c48d44e4cf5105515d2593614 z386 (by decide +kernel)) (bc (trC 0x5105515925d3614 z381 (by decide +kernel)) (bc (trC 0x0 z380 (by decide +kernel)) (bc (trC 0x820c310428530634738830938a30b38c50d58e5cf610611 z406 (by decide +kernel)) (bc (trC 0x1411822432041451862082892ca38b34c3cd40e4cf4905115526135d4 z402 (by decide +kernel)) (bc (trC 0x1041451861c72482892ca30b38c3cd40e44f4d0511552593614 z398 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c3cd40e44f4905115525935d4 z362 (by decide +kernel)) ball_nil)))))))) (by decide +kernel)
def t436_1:TreeB:=(.branch 40 (.leaf (688821,7,[131204,524816,688128,688800])) (.leaf (642067,7,[67586,540688,622592,642048])))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o436_1:treeOK 33554431 24951184 t436_1=true:=by decide +kernel
def t436:TreeB:=t436_1
lemma o436:treeOK 33554431 24951184 t436=true:=o436_1
abbrev c436q:ℕ:=91343852333181432387730302044767688728495783935
abbrev c436f (k : ℕ) (s : St) : Bool := !vetoF (speedB t436 (marker5 t436)) 33554431 24951184 8603247 c436q 142971416741920 k s.ls s.pz s.ws
abbrev c436L : List St := (((mkInpwA 33554431 24951184 [(33553439,11),(33522687,11),(32538623,10),(1048575,11),(31389629,11),(29224827,11),(24895223,11),(16236015,11)] a58).sublists.filter (okRoot c436q 142971416741920 147439273519201 12)).map (fun l => (⟨0, Nat.sub 147439273519201 (sumC l), l⟩ : St)))
abbrev c436Y1 : List St := (c436L).flatMap (kidsL 33554431 c436q 142971416741920 11)
lemma c436h2 : ((c436Y1.take 7)).all (c436f 11) = true := by decide +kernel
lemma c436h3 : ((c436Y1.drop 7)).all (c436f 11) = true := by decide +kernel
lemma c436h4 : (c436Y1).all (c436f 11) = true := (all_first c436Y1 (c436f 11) 7 c436h2 c436h3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c436h5 : (c436L).all (c436f 12) = true :=
  expandV (speedB t436 (marker5 t436)) 33554431 24951184 8603247 c436q 142971416741920 9 (c436L) (by decide +kernel) c436h4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z436 : V 33554431 24951184 a58 12 := prove_submatASVX (Q:=24951184) (M:=33554431) (A:=a58) (K:=12) (target:=24951184) (ngoal:=8603247) (m60:=91343852333181432387730302044767688728495783935) (guard:=142971416741920) (binit:=147439273519201) (lanes:=[(33553439,11),(33522687,11),(32538623,10),(1048575,11),(31389629,11),(29224827,11),(24895223,11),(16236015,11)]) (speedPick (marker5 t436) o436) (by decide +kernel) (bc (trC 0x2862c730834938a3cb40c44d48e4cf5105515925d3614 z387 (by decide +kernel)) (bc (trC 0x3cb40c44d48e4cf5105515925d3614 z384 (by decide +kernel)) (bc (trC 0xc320834d5105515d2593614 z383 (by decide +kernel)) (bc (trC 0x0 z382 (by decide +kernel)) (bc (trC 0x820c31041451c620724828930a34b38c3cd44e48f4d05115925d3614 z407 (by decide +kernel)) (bc (trC 0x1411822432041451862082892ca38b34c3cd40e4cf4905115526135d4 z399 (by decide +kernel)) (bc (trC 0x1411822431c41451862482892ca38b30c3cd40e4cf450511552613594 z398 (by decide +kernel)) (bc (trC 0x1451861c72082892ca30b34c3cd40e44f4905115525935d4 z363 (by decide +kernel)) ball_nil)))))))) c436h5
abbrev a60:List Nat:=[4032,258048,16515072,1056964608,34087042,68174084,136348168,272696336,545392672]
def t437_1:TreeB:=(.branch 160 (.branch 80 (.branch 40 (.leaf (10918505,6,[2624,170560,2130440,8521760,10747904])) (.leaf (323749075,6,[1216,4981952,34078850,272630800,318767104]))) (.branch 120 (.leaf (323749075,6,[4980736,4981952,34078850,272630800,318767104])) (.leaf (3461133,3,[53248,1064964,2129928,3407872])))) (.branch 240 (.branch 200 (.leaf (323749056,4,[1216,4980736,34078848,272630784,318767104])) (.leaf (218157069,3,[53248,67125252,134250504,218103808]))) (.branch 280 (.leaf (469878528,5,[114688,67127040,134252288,268502016,469762048])) (.leaf (620908581,3,[67125252,537022496,620756992])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o437_1:treeOK 1073741823 917031936 t437_1=true:=by decide +kernel
def t437_2:TreeB:=(.branch 400 (.branch 360 (.leaf (117469191,3,[33583106,67125252,117440512])) (.leaf (352407573,3,[67125252,268521488,352321536]))) (.branch 440 (.leaf (221565760,5,[53248,3407872,68174080,220234560,221511680])) (.leaf (630458725,4,[9699328,68157700,545261600,620759360,630456320]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o437_2:treeOK 1073741823 917031936 t437_2=true:=by decide +kernel
def t437_3:TreeB:=(.branch 520 (.leaf (9177315,4,[524418,8390688,9175040,9175075])) (.leaf (385971648,6,[94208,33564096,67125504,268502016,385875968])))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o437_3:treeOK 1073741823 917031936 t437_3=true:=by decide +kernel
def t437_4:TreeB:=(.branch 600 (.leaf (477216768,5,[114688,68173824,136347648,275841024,469762048])) (.branch 640 (.leaf (11451072,6,[176128,535232,2130432,8521728,11272192])) (.leaf (391999488,6,[6029312,34086912,68173824,272723968,385875968]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o437_4:treeOK 1073741823 917031936 t437_4=true:=by decide +kernel
def t437_5:TreeB:=(.branch 720 (.leaf (391999488,6,[94208,34086912,68173824,274530304,385875968])) (.leaf (12249984,6,[535424,712832,2130432,8521728,12075264])))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o437_5:treeOK 1073741823 917031936 t437_5=true:=by decide +kernel
def t437_6:TreeB:=(.branch 800 (.leaf (15445632,6,[536192,761984,2130432,8521728,15270912])) (.leaf (9177315,3,[524418,526530,8390688,9175040])))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o437_6:treeOK 1073741823 917031936 t437_6=true:=by decide +kernel
def t437_7:TreeB:=(.branch 920 (.branch 880 (.leaf (503441280,6,[33564544,33677440,67125504,268502016,503349760])) (.leaf (903303168,6,[217088,68173824,282394624,545390592,889192448]))) (.branch 960 (.leaf (3461133,3,[53248,2129928,3424260])) (.branch 1000 (.leaf (3993615,6,[61440,1064964,1597446,2129928,3932160])) (.leaf (10915881,3,[2129928,8556576,10747904])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o437_7:treeOK 1073741823 917031936 t437_7=true:=by decide +kernel
def t437_8:TreeB:=(.branch 1120 (.branch 1080 (.leaf (749734700,6,[11534336,68160260,136315400,545261600,738197504])) (.leaf (443129856,5,[6815744,34086912,136347648,272736256,436207616]))) (.branch 1160 (.leaf (352322901,3,[67110212,268436496,352321536])) (.leaf (391906752,6,[6029312,34078848,68158912,272630784,385875968]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o437_8:treeOK 1073741823 917031936 t437_8=true:=by decide +kernel
def t437_9:TreeB:=(.branch 1280 (.branch 1240 (.leaf (352322901,4,[268436496,285212689,352321536])) (.leaf (749914880,6,[11534336,68176640,136350464,545441792,738197504]))) (.branch 1320 (.leaf (10750569,3,[2099784,8390688,10747904])) (.branch 1360 (.leaf (11274987,5,[524418,2099912,8915106,11272192])) (.leaf (10750569,4,[8390688,8650785,10747904])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o437_9:treeOK 1073741823 917031936 t437_9=true:=by decide +kernel
def t437_10:TreeB:=(.branch 1480 (.branch 1440 (.leaf (6923904,6,[630912,632448,2130432,4260864,6815744])) (.leaf (630456357,3,[76808196,545259552,620756992]))) (.branch 1520 (.leaf (385971648,6,[1472,33648768,67125504,268502016,385875968])) (.leaf (11451072,6,[2752,700544,2130432,8521728,11272192]))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o437_10:treeOK 1073741823 917031936 t437_10=true:=by decide +kernel
def t437_11:TreeB:=(.branch 1640 (.branch 1600 (.leaf (2928651,4,[45067,569346,2129928])) (.leaf (698613801,3,[10747904,545259552,689963016]))) (.branch 1680 (.leaf (2928651,4,[569346,798723,2883584])) (.branch 1720 (.leaf (2928651,4,[2129928,2359305,2883584])) (.leaf (11451072,6,[2752,532608,2130432,9091200,11272192])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o437_11:treeOK 1073741823 917031936 t437_11=true:=by decide +kernel
def t437_12:TreeB:=(.branch 1920 (.branch 1840 (.branch 1800 (.leaf (903303168,6,[13893632,68173824,272846848,545390592,889192448])) (.leaf (9177315,3,[2240,524418,8390688,9175040]))) (.branch 1880 (.leaf (352407573,4,[67125252,83886085,352321536])) (.leaf (15175737,4,[2129928,10747945,12816432,14942208])))) (.branch 2000 (.branch 1960 (.leaf (385970199,4,[33648642,67125252,268529680,385875968])) (.leaf (443025024,5,[6815744,34078848,136316416,272630784,436207616]))) (.branch 2040 (.leaf (119275527,3,[34078722,68943876,117440512])) (.branch 2080 (.leaf (187432971,3,[2883584,34078722,186646536])) (.leaf (10915881,4,[8556576,8785953,10747904]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o437_12:treeOK 1073741823 917031936 t437_12=true:=by decide +kernel
def t437_13:TreeB:=(.branch 2480 (.branch 2280 (.branch 2200 (.branch 2160 (.leaf (10915881,4,[2129928,2359305,10747904])) (.leaf (469878528,5,[114688,67125504,134252288,268502016,469762048]))) (.branch 2240 (.leaf (3461965,5,[832,53248,2130760,3424516])) (.leaf (391906752,6,[1472,34078848,73138432,272630784,385875968])))) (.branch 2360 (.branch 2320 (.leaf (3461133,4,[36873,53248,2129928])) (.leaf (3461133,4,[53248,1331205,3424260]))) (.branch 2400 (.leaf (3461133,3,[53248,2129928,3407872,3424260])) (.branch 2440 (.leaf (391905303,4,[34078722,73138180,274464784,385875968])) (.leaf (119275527,3,[1835008,34078722,68943876,117440512])))))) (.branch 2640 (.branch 2560 (.branch 2520 (.leaf (357912597,5,[5505024,72630276,272715792,352321536])) (.leaf (318768339,3,[1216,33554562,268436496,318767104]))) (.branch 2600 (.leaf (12848241,3,[3136,8390688,12846096])) (.leaf (12848241,3,[3136,8390688,12845056,12846096])))) (.branch 2720 (.branch 2680 (.leaf (218157069,3,[53248,67125252,218136584])) (.leaf (187432971,4,[786435,2883584,34078722]))) (.branch 2760 (.leaf (218157069,3,[53248,67125252,218103808,218136584])) (.branch 2800 (.leaf (352322901,4,[1365,67110212,268436496])) (.leaf (460064448,6,[7077888,7079616,34078848,136316608,272630784])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o437_13:treeOK 1073741823 917031936 t437_13=true:=by decide +kernel
def t437:TreeB:=(.branch 1400 (.branch 680 (.branch 320 t437_1 (.branch 480 t437_2 (.branch 560 t437_3 t437_4))) (.branch 1040 (.branch 840 (.branch 760 t437_5 t437_6) t437_7) (.branch 1200 t437_8 t437_9))) (.branch 2120 (.branch 1760 (.branch 1560 t437_10 t437_11) t437_12) t437_13))
lemma o437:treeOK 1073741823 917031936 t437=true:=(jt 1400 (jt 680 (jt 320 o437_1 (jt 480 o437_2 (jt 560 o437_3 o437_4))) (jt 1040 (jt 840 (jt 760 o437_5 o437_6) o437_7) (jt 1200 o437_8 o437_9))) (jt 2120 (jt 1760 (jt 1560 o437_10 o437_11) o437_12) o437_13))
abbrev c437q:ℕ:=822752278660603021077484591278675252491367932816789931674304511
abbrev c437f (k : ℕ) (s : St) : Bool := !vetoF (speedB t437 (marker5 t437)) 1073741823 917031936 156709887 c437q 9150170671482912 k s.ls s.pz s.ws
abbrev c437L : List St := (((mkInpwA 1073741823 917031936 [(1073737791,9),(1073483775,10),(1057226751,9),(16777215,9),(1039654781,9),(1005567739,10),(937393655,10),(801045487,10),(528349151,10)] a60).sublists.filter (okRoot c437q 9150170671482912 9436113522010210 11)).map (fun l => (⟨0, Nat.sub 9436113522010210 (sumC l), l⟩ : St)))
abbrev c437Y1 : List St := (c437L).flatMap (kidsL 1073741823 c437q 9150170671482912 10)
lemma c437h2 : ((c437Y1.take 11)).all (c437f 10) = true := by decide +kernel
lemma c437h3 : (((c437Y1.drop 11).take 2)).all (c437f 10) = true := by decide +kernel
lemma c437h4 : (((c437Y1.drop 13).take 4)).all (c437f 10) = true := by decide +kernel
lemma c437h5 : (((c437Y1.drop 17).take 2)).all (c437f 10) = true := by decide +kernel
lemma c437h6 : (((c437Y1.drop 19).take 1)).all (c437f 10) = true := by decide +kernel
lemma c437h7 : (((c437Y1.drop 20).take 3)).all (c437f 10) = true := by decide +kernel
lemma c437h8 : (((c437Y1.drop 23).take 3)).all (c437f 10) = true := by decide +kernel
lemma c437h9 : (((c437Y1.drop 26).take 2)).all (c437f 10) = true := by decide +kernel
lemma c437h10 : ((c437Y1.drop 28)).all (c437f 10) = true := by decide +kernel
lemma c437h11 : (c437Y1).all (c437f 10) = true := (all_first c437Y1 (c437f 10) 11 c437h2 (all_next c437Y1 (c437f 10) 11 2 c437h3 (all_next c437Y1 (c437f 10) 13 4 c437h4 (all_next c437Y1 (c437f 10) 17 2 c437h5 (all_next c437Y1 (c437f 10) 19 1 c437h6 (all_next c437Y1 (c437f 10) 20 3 c437h7 (all_next c437Y1 (c437f 10) 23 3 c437h8 (all_next c437Y1 (c437f 10) 26 2 c437h9 c437h10))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c437h12 : (c437L).all (c437f 11) = true :=
  expandV (speedB t437 (marker5 t437)) 1073741823 917031936 156709887 c437q 9150170671482912 8 (c437L) (by decide +kernel) c437h11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z437 : V 1073741823 917031936 a60 11 := prove_submatASVX (Q:=917031936) (M:=1073741823) (A:=a60) (K:=11) (target:=917031936) (ngoal:=156709887) (m60:=822752278660603021077484591278675252491367932816789931674304511) (guard:=9150170671482912) (binit:=9436113522010210) (lanes:=[(1073737791,9),(1073483775,10),(1057226751,9),(16777215,9),(1039654781,9),(1005567739,10),(937393655,10),(801045487,10),(528349151,10)]) (speedPick (marker5 t437) o437) (by decide +kernel) (bc (trC 0x10210314430740834944a38b3cc48d58e4cf5d05115526137146557566976d8 z419 (by decide +kernel)) (bc (trC 0x820c320824948d50e54f4d05915d26136946d5656717758 z418 (by decide +kernel)) (bc (trC 0xc32493cf6136546d5696717758 z417 (by decide +kernel)) (bc (trC 0x0 z416 (by decide +kernel)) (bc (trC 0x821031454865075885495ca50b54c50d5ce54f5105515525135546156967176d8759 z432 (by decide +kernel)) (bc (trC 0x1031441453063474084493ca34b40c34d40e3cf4904d15925d35546156567177586d9 z431 (by decide +kernel)) (bc (trC 0x10314430634740844938a34b40c34d40e44f4904d15925d3514615656717758699 z429 (by decide +kernel)) (bc (trC 0x1451861c72082492ca30b34c38d3ce44f4904d15125535d46156566976d8759 z430 (by decide +kernel)) (bc (trC 0x1861c720824928a30b34c38d3ce40f4904d15125535946156566976d8719 z428 (by decide +kernel)) ball_nil))))))))) c437h12
abbrev a61:List Nat:=[31,31744,1015808,32505856,1040187392,69273666,138547332,277094664,554189328]
lemma z438 : V 1073741823 929452304 a61 12 := pz 929452304 144289519 3369993333393829974333376885877453834204643052817571560137951281151 32 32 [(1072726015,12)] (by decide +kernel) (bc (trC 0x5105515925d36146556966d7718759 z433 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev a62:List Nat:=[31,992,1015808,32505856,1040187392,69273666,138547332,277094664,554189328]
lemma z439 : V 1073741823 928469264 a62 13 := pz 928469264 145272559 26959946667150639794667015087019630673637144422540572481103610249215 32 32 [(1073741792,13)] (by decide +kernel) (bc (trC 0x1411822431c42052862c738830934a3cb40c4cd44e48f5105516125935d46556967576d8719 z435 (by decide +kernel)) ball_nil) (by decide +kernel)
abbrev us2015:List Nat:=[68719476799,137438957504,274878164992,549772328960,1100568592384,2200114040897,4400228081794,8800456163588,17600912327176,35201824654352]
lemma ze2015_0 : V 68719476768 32 us2015 4 := trC 0x901142 z3 (by decide +kernel)
lemma ze2015_1 : V 137438955520 2048 us2015 4 := trC 0x9412c2 z3 (by decide +kernel)
lemma ze2015_2 : V 274878038016 274877906944 us2015 4 := trC 0x441982 z3 (by decide +kernel)
lemma ze2015_3 : V 1100048498688 1099511627776 us2015 4 := trC 0x741a02 z3 (by decide +kernel)
lemma ze2015_4 : V 2200096997376 1073741824 us2015 4 := trC 0xa41782 z1 (by decide +kernel)
lemma ze2015_5 : V 8800387989504 8796093022208 us2015 4 := trC 0x801ac2 z1 (by decide +kernel)
lemma ze2015_6 : V 17600775979008 8589934592 us2015 4 := trC 0xb01842 z1 (by decide +kernel)
lemma ze2015_7 : V 35201551958016 35184372088832 us2015 4 := trC 0x881b42 z1 (by decide +kernel)
lemma ze2015_8 : V 70403103916032 70368744177664 us2015 4 := trC 0x8c1b82 z0 (by decide +kernel)
lemma ze2015_9 : V 135721453213533 19997636216593 us2015 12 := trC 0xa016826036c4705b86ac7a48b09b4a98b38c3ce40f910611a126d3714955b16ad7b58999 z434 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2015 : root 2015 := extension 2015 11 us2015 (fun w:Nat=>if w=63 then 68719476799 else if w=4032 then 137438957504 else if w=258048 then 274878164992 else if w=16515072 then 549772328960 else if w=1056964608 then 1100568592384 else if w=1090785345 then 2200114040897 else if w=2181570690 then 4400228081794 else if w=4363141380 then 8800456163588 else if w=8726282760 then 17600912327176 else if w=17452565520 then 35201824654352 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(68719476768,32,4),(137438955520,2048,4),(274878038016,274877906944,4),(1100048498688,1099511627776,4),(2200096997376,1073741824,4),(8800387989504,8796093022208,4),(17600775979008,8589934592,4),(35201551958016,35184372088832,4),(70403103916032,70368744177664,4),(135721453213533,19997636216593,12)]) (by decide +kernel) (bc ze2015_0 (bc ze2015_1 (bc ze2015_2 (bc ze2015_3 (bc ze2015_4 (bc ze2015_5 (bc ze2015_6 (bc ze2015_7 (bc ze2015_8 (bc ze2015_9 ball_nil)))))))))))
abbrev us2031:List Nat:=[68719476799,137438957504,274878164992,549772328960,1167157362688,2200114040897,4400228081794,8800456163588,17600912327176,35201824654352]
lemma ze2031_0 : V 68719476768 32 us2031 4 := trC 0x901142 z3 (by decide +kernel)
lemma ze2031_1 : V 137438955520 2048 us2031 4 := trC 0x9412c2 z3 (by decide +kernel)
lemma ze2031_2 : V 549764202496 549755813888 us2031 4 := trC 0x5c19c2 z3 (by decide +kernel)
lemma ze2031_3 : V 1133871366144 1099511627776 us2031 4 := trC 0x8c1a02 z3 (by decide +kernel)
lemma ze2031_4 : V 2199040032768 2199023255552 us2031 4 := trC 0x601a42 z1 (by decide +kernel)
lemma ze2031_5 : V 4398080065536 4398046511104 us2031 4 := trC 0x641a82 z1 (by decide +kernel)
lemma ze2031_6 : V 17592320262144 17592186044416 us2031 4 := trC 0x6c1b02 z1 (by decide +kernel)
lemma ze2031_7 : V 35184640524288 268435456 us2031 4 := trC 0xb41702 z1 (by decide +kernel)
lemma ze2031_8 : V 70369281048576 70368744177664 us2031 4 := trC 0x741b82 z0 (by decide +kernel)
lemma ze2031_9 : V 131626796058331 35400197080721 us2031 12 := trC 0xb81a82b03a44b45a067c784878988a9cb4cc54d48e58f910a91a52b93b549558568977d89d9 z436 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2031 : root 2031 := extension 2031 11 us2031 (fun w:Nat=>if w=63 then 68719476799 else if w=4032 then 137438957504 else if w=258048 then 274878164992 else if w=16515072 then 549772328960 else if w=67645734912 then 1167157362688 else if w=1090785345 then 2200114040897 else if w=2181570690 then 4400228081794 else if w=4363141380 then 8800456163588 else if w=8726282760 then 17600912327176 else if w=17452565520 then 35201824654352 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(68719476768,32,4),(137438955520,2048,4),(549764202496,549755813888,4),(1133871366144,1099511627776,4),(2199040032768,2199023255552,4),(4398080065536,4398046511104,4),(17592320262144,17592186044416,4),(35184640524288,268435456,4),(70369281048576,70368744177664,4),(131626796058331,35400197080721,12)]) (by decide +kernel) (bc ze2031_0 (bc ze2031_1 (bc ze2031_2 (bc ze2031_3 (bc ze2031_4 (bc ze2031_5 (bc ze2031_6 (bc ze2031_7 (bc ze2031_8 (bc ze2031_9 ball_nil)))))))))))
lemma zk2039 : V 12516335 2935713 (inpA 2039) 11 := trC 0x4413423033843c55c64c748850954a5cb34c44d44e4504914d2513554 z412 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2039 : root 2039 := killP (Ms:=12516335) (Ks:=11) (by decide +kernel) zk2039
lemma zk2043 : V 12513327 2932769 (inpA 2043) 10 := trC 0x4413423033843c55c64c748850954a5cb34c44d44e z248 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2043 : root 2043 := killP (Ms:=12513327) (Ks:=10) (by decide +kernel) zk2043
lemma zk2045 : V 46182173419 9666562721 (inpA 2045) 10 := trC 0x8c17c28437845c54c65474884c97ca78b8cc8cd48e7cf550 z341 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2045 : root 2045 := killP (Ms:=46182173419) (Ks:=10) (by decide +kernel) zk2045
lemma zk2046 : V 11451115 2919073 (inpA 2046) 10 := trC 0x4413423033c45c54c64875484c934a44b3cc3cd54e48f550 z328 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2046 : root 2046 := killP (Ms:=11451115) (Ks:=10) (by decide +kernel) zk2046
abbrev us2047:List Nat:=[63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,558482096648,1116964193296]
lemma ze2047_0 : V 2611340271654 137438969888 us2047 7 := trC 0xa41982943444385346347948989 z22 (by decide +kernel)
lemma ze2047_1 : V 2817509294121 2748781428769 us2047 7 := trC 0x5c1482543a449059c69c75c8a49 z50 (by decide +kernel)
lemma ze2047_2 : V 2611350077478 274878431264 us2047 7 := trC 0xa419429835c44c5506507948989 z22 (by decide +kernel)
lemma ze2047_3 : V 2405190863040 2267743520896 us2047 7 := trC 0x5c14c2483a449459062c72c9 z50 (by decide +kernel)
lemma ze2047_4 : V 2817509296704 2267745094144 us2047 7 := trC 0x5c1542483a449c59062c72482c9 z50 (by decide +kernel)
lemma ze2047_5 : V 2817509462016 2199025647616 us2047 7 := trC 0x4413023c35c4485546a479089c9 z32 (by decide +kernel)
lemma ze2047_6 : V 2542620793189 68719495457 us2047 8 := trC 0xa41982903444385306307908a492caa4b30c z151 (by decide +kernel)
lemma ze2047_7 : V 2542630340965 274878171425 us2047 8 := trC 0xa419029835c44855062c72c850aa4b98c z151 (by decide +kernel)
lemma ze2047_8 : V 2680059752487 481036353569 us2047 8 := trC 0x441342303384a4594690798894934a44b30c z115 (by decide +kernel)
lemma ze2047_9 : V 2886229205034 2886220677152 us2047 8 := trC 0x4413423c35c44c55465473485c9a4a94b9cc z165 (by decide +kernel)
lemma ze2047_10 : V 3001119673067 9666562721 us2047 10 := trC 0xa419429c39048c57c68477885c94ca54b48c7cd94e90fa504917924d3854 z363 (by decide +kernel)
lemma ze2047_11 : V 2954948774635 549758700193 us2047 9 := trC 0xa419429039c45c54c64875484c994aa4b9cc9cd54e48f950 z327 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2047 : root 2047 := extension 2047 6 us2047 (fun w:Nat=>if w=1090785345 then 69810262081 else if w=2181570690 then 139620524162 else if w=4363141380 then 279241048324 else if w=8726282760 then 558482096648 else if w=17452565520 then 1116964193296 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2611340271654,137438969888,7),(2817509294121,2748781428769,7),(2611350077478,274878431264,7),(2405190863040,2267743520896,7),(2817509296704,2267745094144,7),(2817509462016,2199025647616,7),(2542620793189,68719495457,8),(2542630340965,274878171425,8),(2680059752487,481036353569,8),(2886229205034,2886220677152,8),(3001119673067,9666562721,10),(2954948774635,549758700193,9)]) (by decide +kernel) (bc ze2047_0 (bc ze2047_1 (bc ze2047_2 (bc ze2047_3 (bc ze2047_4 (bc ze2047_5 (bc ze2047_6 (bc ze2047_7 (bc ze2047_8 (bc ze2047_9 (bc ze2047_10 (bc ze2047_11 ball_nil)))))))))))))
lemma zk3039 : V 31625170973 9932161041 (inpA 3039) 10 := trC 0x8818027838444053863073c870968a60b6cc40d78e88f850 z335 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3039 : root 3039 := killP (Ms:=31625170973) (Ks:=10) (by decide +kernel) zk3039
lemma zk3055 : V 29451093696 9934997120 (inpA 3055) 10 := trC 0x8817c27838445854c648754870964a60b6cc60d54e48f650 z340 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3055 : root 3055 := killP (Ms:=29451093696) (Ks:=10) (by decide +kernel) zk3055
lemma zk3063 : V 8253471 2932753 (inpA 3063) 10 := trC 0x4013423033843c55864c748850954a3cb34c40d40e z249 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3063 : root 3063 := killP (Ms:=8253471) (Ks:=10) (by decide +kernel) zk3063
lemma zk3067 : V 8253471 2932753 (inpA 3067) 10 := trC 0x4013423033843c55864c748850954a3cb34c40d40e z248 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3067 : root 3067 := killP (Ms:=8253471) (Ks:=10) (by decide +kernel) zk3067
lemma zk3069 : V 28998108891 9666561681 (inpA 3069) 10 := trC 0x8817c28437845854c65474885897ca78b88c78d48e7cf550 z341 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3069 : root 3069 := killP (Ms:=28998108891) (Ks:=10) (by decide +kernel) zk3069
lemma zk3070 : V 7190235 2918033 (inpA 3070) 10 := trC 0x4013423033c45854c648754858934a40b3cc40d54e48f550 z328 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3070 : root 3070 := killP (Ms:=7190235) (Ks:=10) (by decide +kernel) zk3070
abbrev us3071:List Nat:=[63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,558482096648,1134416758816]
lemma ze3071_0 : V 2611340206102 137438969872 us3071 7 := trC 0xa41982943404385346387948989 z22 (by decide +kernel)
lemma ze3071_1 : V 2817505099801 2748781428753 us3071 7 := trC 0x581482543a449059c6907588a49 z50 (by decide +kernel)
lemma ze3071_2 : V 2611345883158 274878431248 us3071 7 := trC 0xa419429835844c55064c7948989 z22 (by decide +kernel)
lemma ze3071_3 : V 2405500452883 206426865681 us3071 7 := trC 0xa41942903704645606647948a49 z45 (by decide +kernel)
lemma ze3071_4 : V 2405186667712 2267743519872 us3071 7 := trC 0x5814c2483a44945906287289 z50 (by decide +kernel)
lemma ze3071_5 : V 2817505101376 2267745093120 us3071 7 := trC 0x581542483a449c5906287248289 z50 (by decide +kernel)
lemma ze3071_6 : V 2817505202176 2199025647616 us3071 7 := trC 0x4013023c3584485546a479089c9 z32 (by decide +kernel)
lemma ze3071_7 : V 2542973046784 68987928576 us3071 7 := trC 0xa41982903404385306707688609 z22 (by decide +kernel)
lemma ze3071_8 : V 2542978465792 275146604544 us3071 7 := trC 0xa41902983584485506707608689 z22 (by decide +kernel)
lemma ze3071_9 : V 2886224945178 2886220677136 us3071 8 := trC 0x4013423c35844c55464c7348589a4a94b9cc z165 (by decide +kernel)
lemma ze3071_10 : V 2954944579291 549758699153 us3071 9 := trC 0xa419429039c45854c648754858994aa4b9cca4d54e48f950 z327 (by decide +kernel)
lemma ze3071_11 : V 2983935608539 9666561681 us3071 10 := trC 0xa419429c39048857c68477885894ca54b48c88d94e90fa505517924d3854 z363 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3071 : root 3071 := extension 3071 6 us3071 (fun w:Nat=>if w=1090785345 then 69810262081 else if w=2181570690 then 139620524162 else if w=4363141380 then 279241048324 else if w=8726282760 then 558482096648 else if w=34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2611340206102,137438969872,7),(2817505099801,2748781428753,7),(2611345883158,274878431248,7),(2405500452883,206426865681,7),(2405186667712,2267743519872,7),(2817505101376,2267745093120,7),(2817505202176,2199025647616,7),(2542973046784,68987928576,7),(2542978465792,275146604544,7),(2886224945178,2886220677136,8),(2954944579291,549758699153,9),(2983935608539,9666561681,10)]) (by decide +kernel) (bc ze3071_0 (bc ze3071_1 (bc ze3071_2 (bc ze3071_3 (bc ze3071_4 (bc ze3071_5 (bc ze3071_6 (bc ze3071_7 (bc ze3071_8 (bc ze3071_9 (bc ze3071_10 (bc ze3071_11 ball_nil)))))))))))))
lemma zk3551 : V 62159588985 9932115505 (inpA 3551) 10 := trC 0x6c17426037047056c77088498ca78b88c8cd88e6cf790 z328 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3551 : root 3551 := killP (Ms:=62159588985) (Ks:=10) (by decide +kernel) zk3551
abbrev us3567:List Nat:=[68719476799,137438957504,274878164992,549772328960,1167157362688,1090785345,2181570690,4363141380,17452565520,34905131040]
lemma ze3567_0 : V 274877939712 32768 us3567 4 := trC 0x9813c2 z3 (by decide +kernel)
lemma ze3567_1 : V 549757911040 2097152 us3567 4 := trC 0x9c1542 z3 (by decide +kernel)
lemma ze3567_2 : V 1108101562368 8589934592 us3567 4 := trC 0xa01842 z3 (by decide +kernel)
lemma ze3567_3 : V 2199157473280 2199023255552 us3567 4 := trC 0x6c1a42 z2 (by decide +kernel)
lemma ze3567_4 : V 4156982947840 1934080393216 us3567 11 := trC 0x6c1a42643684605706847a087c980a78b88c3cd98e98f9909919925539d49d59d69d79d8 z424 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3567 : root 3567 := extension 3567 6 us3567 (fun w:Nat=>if w=63 then 68719476799 else if w=4032 then 137438957504 else if w=258048 then 274878164992 else if w=16515072 then 549772328960 else if w=67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(274877939712,32768,4),(549757911040,2097152,4),(1108101562368,8589934592,4),(2199157473280,2199023255552,4),(4156982947840,1934080393216,11)]) (by decide +kernel) (bc ze3567_0 (bc ze3567_1 (bc ze3567_2 (bc ze3567_3 (bc ze3567_4 ball_nil))))))
lemma zk3575 : V 971247225 270798385 (inpA 3575) 10 := trC 0x6c17426037047056c77085495ca48b58c5cd58e6cf490 z328 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3575 : root 3575 := killP (Ms:=971247225) (Ks:=10) (by decide +kernel) zk3575
lemma zk3579 : V 971480697 270831153 (inpA 3579) 11 := trC 0x6c17426037047056c77083c944a30b40c54d5ce48f5904516d3554 z408 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3579 : root 3579 := killP (Ms:=971480697) (Ks:=11) (by decide +kernel) zk3579
lemma zk3581 : V 971480697 270831153 (inpA 3581) 11 := trC 0x6c17426037047056c77083c944a30b40c54d5ce48f5904516d3554 z409 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3581 : root 3581 := killP (Ms:=971480697) (Ks:=11) (by decide +kernel) zk3581
lemma zk3582 : V 971477049 270827569 (inpA 3582) 10 := trC 0x6c17426037047056c77083c944a30b40c54d5ce48f590 z325 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3582 : root 3582 := killP (Ms:=971477049) (Ks:=10) (by decide +kernel) zk3582
abbrev us3583:List Nat:=[63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,567208379408,1134416758816]
lemma ze3583_0 : V 2817498547801 2267742733841 us3583 7 := trC 0xc11020c3a449c5906247288249 z50 (by decide +kernel)
lemma ze3583_1 : V 2817505099801 2748781428753 us3583 7 := trC 0xc10c2103a449059c6547488589 z50 (by decide +kernel)
lemma ze3583_2 : V 2817917976601 2199291691025 us3583 7 := trC 0x6c16027036c56c6a479089c9 z32 (by decide +kernel)
lemma ze3583_3 : V 2817498650176 618475324928 us3583 7 := trC 0xa419029c33c4305406247248289 z45 (by decide +kernel)
lemma ze3583_4 : V 3023664431104 824635867136 us3583 7 := trC 0xa419c29835445855063c7408389 z45 (by decide +kernel)
lemma ze3583_5 : V 2817918078976 68987944960 us3583 7 := trC 0xa419c29036c47056063c7408309 z22 (by decide +kernel)
lemma ze3583_6 : V 2817918079001 2817767014417 us3583 8 := trC 0x6c16027036c56c63c7308409a4a90b9cc z165 (by decide +kernel)
lemma ze3583_7 : V 3092384174080 549758222336 us3583 8 := trC 0xa419029839c43c530638740854948a50b58c z126 (by decide +kernel)
lemma ze3583_8 : V 2817924634201 270829073 us3583 10 := trC 0xa419029c36c46057066c7a486093ca30b40c3cd6ce3cf550491592 z346 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3583 : root 3583 := extension 3583 6 us3583 (fun w:Nat=>if w=1090785345 then 69810262081 else if w=2181570690 then 139620524162 else if w=4363141380 then 279241048324 else if w=17452565520 then 567208379408 else if w=34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2817498547801,2267742733841,7),(2817505099801,2748781428753,7),(2817917976601,2199291691025,7),(2817498650176,618475324928,7),(3023664431104,824635867136,7),(2817918078976,68987944960,7),(2817918079001,2817767014417,8),(3092384174080,549758222336,8),(2817924634201,270829073,10)]) (by decide +kernel) (bc ze3583_0 (bc ze3583_1 (bc ze3583_2 (bc ze3583_3 (bc ze3583_4 (bc ze3583_5 (bc ze3583_6 (bc ze3583_7 (bc ze3583_8 ball_nil))))))))))
abbrev us3807:List Nat:=[68719476799,137438957504,274878164992,549772328960,1100568592384,1090785345,2181570690,8726282760,17452565520,34905131040]
lemma ze3807_0 : V 68719476740 68719476736 us3807 4 := trC 0x81902 z3 (by decide +kernel)
lemma ze3807_1 : V 274877923328 16384 us3807 4 := trC 0x981382 z3 (by decide +kernel)
lemma ze3807_2 : V 1099578736640 1099511627776 us3807 4 := trC 0x681a02 z3 (by decide +kernel)
lemma ze3807_3 : V 2203318222848 2199023255552 us3807 4 := trC 0x801a42 z2 (by decide +kernel)
lemma ze3807_4 : V 3706473132091 284810051633 us3807 12 := trC 0xa016427436c4605706a477c88c984a78b88c90d64e70f6d0a116129936546156d6917a18 z421 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3807 : root 3807 := extension 3807 6 us3807 (fun w:Nat=>if w=63 then 68719476799 else if w=4032 then 137438957504 else if w=258048 then 274878164992 else if w=16515072 then 549772328960 else if w=1056964608 then 1100568592384 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(68719476740,68719476736,4),(274877923328,16384,4),(1099578736640,1099511627776,4),(2203318222848,2199023255552,4),(3706473132091,284810051633,12)]) (by decide +kernel) (bc ze3807_0 (bc ze3807_1 (bc ze3807_2 (bc ze3807_3 (bc ze3807_4 ball_nil))))))
lemma zk3823 : V 392000983 269239697 (inpA 3823) 11 := trC 0x6816426037046056466876085094ca48b58c38d410511612693694 z404 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3823 : root 3823 := killP (Ms:=392000983) (Ks:=11) (by decide +kernel) zk3823
lemma zk3831 : V 8253471 2932753 (inpA 3831) 10 := trC 0x810c31045064c754858948a38b34c3cd40e3cf z249 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3831 : root 3831 := killP (Ms:=8253471) (Ks:=10) (by decide +kernel) zk3831
lemma zk3835 : V 889412981 268455217 (inpA 3835) 10 := trC 0x68160274370474568668774838930a44b40c38d68e40f450 z326 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3835 : root 3835 := killP (Ms:=889412981) (Ks:=10) (by decide +kernel) zk3835
lemma zk3837 : V 920350134 268979632 (inpA 3837) 11 := trC 0x6817426437045055c64c75886495ca74b50c38d44e44f410651512593754 z396 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3837 : root 3837 := killP (Ms:=920350134) (Ks:=11) (by decide +kernel) zk3837
lemma zk3838 : V 8253471 2932753 (inpA 3838) 10 := trC 0x810c31045064c754858948a38b34c3cd40e3cf z248 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3838 : root 3838 := killP (Ms:=8253471) (Ks:=10) (by decide +kernel) zk3838
abbrev us3839:List Nat:=[63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,283604189704,567208379408,1134416758816]
lemma ze3839_0 : V 2817498547541 2267742733585 us3839 7 := trC 0x81102a449c5906207288 z50 (by decide +kernel)
lemma ze3839_1 : V 3435973992486 137438969888 us3839 7 := trC 0xa41a02943944145a06387448349 z22 (by decide +kernel)
lemma ze3839_2 : V 2405183520775 2199024041985 us3839 7 := trC 0x815044c5486a47948909 z32 (by decide +kernel)
lemma ze3839_3 : V 2817504051221 2199023517713 us3839 7 := trC 0x501582483484506a479c8909 z32 (by decide +kernel)
lemma ze3839_4 : V 2817498633536 618475308288 us3839 7 := trC 0xa419029c3384305406207208289 z45 (by decide +kernel)
lemma ze3839_5 : V 2405183521216 2267743519104 us3839 7 := trC 0x5014c2483a44945906207 z50 (by decide +kernel)
lemma ze3839_6 : V 2817504137216 549756092416 us3839 7 := trC 0xa419029c3504485586387308409 z22 (by decide +kernel)
lemma ze3839_7 : V 3367264210944 1099511906304 us3839 7 := trC 0xa41902a035044855c6387308449 z22 (by decide +kernel)
lemma ze3839_8 : V 2817850953728 68987928576 us3839 7 := trC 0xa419c2903684705606387408309 z22 (by decide +kernel)
lemma ze3839_9 : V 2886223880214 2886218563600 us3839 8 := trC 0x811035044c5586387348409a4a94b9cc z149 (by decide +kernel)
lemma ze3839_10 : V 2955329500631 269239697 us3839 11 := trC 0xa419429039c468564660770890994aa4b68c50d4ce48f5904914d2513514915716617a58 z415 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3839 : root 3839 := extension 3839 6 us3839 (fun w:Nat=>if w=1090785345 then 69810262081 else if w=2181570690 then 139620524162 else if w=8726282760 then 283604189704 else if w=17452565520 then 567208379408 else if w=34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2817498547541,2267742733585,7),(3435973992486,137438969888,7),(2405183520775,2199024041985,7),(2817504051221,2199023517713,7),(2817498633536,618475308288,7),(2405183521216,2267743519104,7),(2817504137216,549756092416,7),(3367264210944,1099511906304,7),(2817850953728,68987928576,7),(2886223880214,2886218563600,8),(2955329500631,269239697,11)]) (by decide +kernel) (bc ze3839_0 (bc ze3839_1 (bc ze3839_2 (bc ze3839_3 (bc ze3839_4 (bc ze3839_5 (bc ze3839_6 (bc ze3839_7 (bc ze3839_8 (bc ze3839_9 (bc ze3839_10 ball_nil))))))))))))
abbrev us3935:List Nat:=[68719476799,137438957504,274878164992,549772328960,1100568592384,2200114040897,4402409652484,8804819304968,17609638609936,35219277219872]
lemma ze3935_0 : V 68719476738 68719476736 us3935 4 := trC 0x41902 z3 (by decide +kernel)
lemma ze3935_1 : V 137438953600 128 us3935 4 := trC 0x9411c2 z3 (by decide +kernel)
lemma ze3935_2 : V 274877915136 274877906944 us3935 4 := trC 0x341982 z3 (by decide +kernel)
lemma ze3935_3 : V 549756338176 524288 us3935 4 := trC 0x9c14c2 z3 (by decide +kernel)
lemma ze3935_4 : V 1099545182208 1099511627776 us3935 4 := trC 0x641a02 z3 (by decide +kernel)
lemma ze3935_5 : V 2200096997376 1073741824 us3935 4 := trC 0xa41782 z1 (by decide +kernel)
lemma ze3935_6 : V 70370891661312 70368744177664 us3935 4 := trC 0x7c1b82 z0 (by decide +kernel)
lemma ze3935_7 : V 8804682956800 8589934592 us3935 4 := trC 0xac1842 z1 (by decide +kernel)
lemma ze3935_8 : V 17609365913600 17592186044416 us3935 4 := trC 0x881b02 z1 (by decide +kernel)
lemma ze3935_9 : V 35218731827200 35184372088832 us3935 4 := trC 0x8c1b42 z1 (by decide +kernel)
lemma ze3935_10 : V 136271693848185 11682581876273 us3935 13 := trC 0x9814423034043c5a067476087096cab8bb4ca4db0eacf910a11992913a149d55d691791891995ab5b75cb9d z439 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3935 : root 3935 := extension 3935 11 us3935 (fun w:Nat=>if w=63 then 68719476799 else if w=4032 then 137438957504 else if w=258048 then 274878164992 else if w=16515072 then 549772328960 else if w=1056964608 then 1100568592384 else if w=1090785345 then 2200114040897 else if w=4363141380 then 4402409652484 else if w=8726282760 then 8804819304968 else if w=17452565520 then 17609638609936 else if w=34905131040 then 35219277219872 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(68719476738,68719476736,4),(137438953600,128,4),(274877915136,274877906944,4),(549756338176,524288,4),(1099545182208,1099511627776,4),(2200096997376,1073741824,4),(70370891661312,70368744177664,4),(8804682956800,8589934592,4),(17609365913600,17592186044416,4),(35218731827200,35184372088832,4),(136271693848185,11682581876273,13)]) (by decide +kernel) (bc ze3935_0 (bc ze3935_1 (bc ze3935_2 (bc ze3935_3 (bc ze3935_4 (bc ze3935_5 (bc ze3935_6 (bc ze3935_7 (bc ze3935_8 (bc ze3935_9 (bc ze3935_10 ball_nil))))))))))))
lemma zk3951 : V 32723558400 8861040640 (inpA 3951) 10 := trC 0x7c18028838446456867076c834938a40b3cc4cd50e58f550 z296 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3951 : root 3951 := killP (Ms:=32723558400) (Ks:=10) (by decide +kernel) zk3951
lemma zk3959 : V 869010675 269225137 (inpA 3959) 10 := trC 0x6417426037047456477484c95ca48b58c74d58e64f490 z328 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3959 : root 3959 := killP (Ms:=869010675) (Ks:=10) (by decide +kernel) zk3959
lemma zk3963 : V 24702185495 1074544657 (inpA 3963) 10 := trC 0x7c188280378434540638730888934a80b7cc4cd58e50f490 z296 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3963 : root 3963 := killP (Ms:=24702185495) (Ks:=10) (by decide +kernel) zk3963
lemma zk3965 : V 869010675 269225137 (inpA 3965) 10 := trC 0x6417426037047456477484c95ca48b58c74d58e64f490 z329 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3965 : root 3965 := killP (Ms:=869010675) (Ks:=10) (by decide +kernel) zk3965
lemma zk3966 : V 32220241950 8592605200 (inpA 3966) 10 := trC 0x7c180288384480588680784834938a40b3cc4cd50e58f550 z296 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3966 : root 3966 := killP (Ms:=32220241950) (Ks:=10) (by decide +kernel) zk3966
abbrev us3967:List Nat:=[63,4032,258048,16515072,1056964608,67645734912,69810262081,141802094852,283604189704,567208379408,1134416758816]
lemma ze3967_0 : V 2817498547411 2267742733457 us3967 7 := trC 0x41102103a449c59061c7288289 z50 (by decide +kernel)
lemma ze3967_1 : V 3367254362339 2267742734497 us3967 7 := trC 0x41142143a44a059061c72c82c9 z50 (by decide +kernel)
lemma ze3967_2 : V 2817503526931 2748779855889 us3967 7 := trC 0x41103a449059c64c7488589 z50 (by decide +kernel)
lemma ze3967_3 : V 2886223790102 137439477776 us3967 7 := trC 0xa419c29439c49464c7588509 z22 (by decide +kernel)
lemma ze3967_4 : V 2817817313299 2199291691025 us3967 7 := trC 0x641602703604645646a479089c9 z32 (by decide +kernel)
lemma ze3967_5 : V 2886223880192 549756354560 us3967 7 := trC 0xa419429c33443854064c7508589 z22 (by decide +kernel)
lemma ze3967_6 : V 3435983953920 1099512168448 us3967 7 := trC 0xa41942a033443854464c75085c9 z22 (by decide +kernel)
lemma ze3967_7 : V 2405183521223 137439740289 us3967 8 := trC 0xa41902943904a459461c74ca48b50c z151 (by decide +kernel)
lemma ze3967_8 : V 3849142665266 3848559657008 us3967 8 := trC 0x6417427037441454c75c8589a4aa0b9cc z165 (by decide +kernel)
lemma ze3967_9 : V 2405183549888 68720279936 us3967 8 := trC 0xa419429033443853064c750848950a48b4cc z151 (by decide +kernel)
lemma ze3967_10 : V 2954943623168 755915046912 us3967 8 := trC 0x341402303384a459c69079484c958a48b50c z115 (by decide +kernel)
lemma ze3967_11 : V 3972640017651 1342966961 us3967 11 := trC 0xa41a029c39047c58c688778864974a70b60ca0d8ce7cfa504d15d2593594795616717898 z414 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3967 : root 3967 := extension 3967 6 us3967 (fun w:Nat=>if w=1090785345 then 69810262081 else if w=4363141380 then 141802094852 else if w=8726282760 then 283604189704 else if w=17452565520 then 567208379408 else if w=34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2817498547411,2267742733457,7),(3367254362339,2267742734497,7),(2817503526931,2748779855889,7),(2886223790102,137439477776,7),(2817817313299,2199291691025,7),(2886223880192,549756354560,7),(3435983953920,1099512168448,7),(2405183521223,137439740289,8),(3849142665266,3848559657008,8),(2405183549888,68720279936,8),(2954943623168,755915046912,8),(3972640017651,1342966961,11)]) (by decide +kernel) (bc ze3967_0 (bc ze3967_1 (bc ze3967_2 (bc ze3967_3 (bc ze3967_4 (bc ze3967_5 (bc ze3967_6 (bc ze3967_7 (bc ze3967_8 (bc ze3967_9 (bc ze3967_10 (bc ze3967_11 ball_nil)))))))))))))
lemma zk3999 : V 55616474355 1342180529 (inpA 3999) 10 := trC 0x6016427437041851c62c72887897ca8cb88c60d64e8cf890 z326 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3999 : root 3999 := killP (Ms:=55616474355) (Ks:=10) (by decide +kernel) zk3999
abbrev us4015:List Nat:=[63,4032,258048,16515072,67645734912,70901047426,141802094852,283604189704,567208379408,1134416758816]
lemma ze4015_0 : V 2199040032768 2199023255552 us4015 4 := trC 0x601a42 z0 (by decide +kernel)
lemma ze4015_1 : V 68753031168 68719476736 us4015 4 := trC 0x641902 z1 (by decide +kernel)
lemma ze4015_2 : V 137506062336 137438953472 us4015 4 := trC 0x681942 z1 (by decide +kernel)
lemma ze4015_3 : V 550024249344 268435456 us4015 4 := trC 0x9c1702 z1 (by decide +kernel)
lemma ze4015_4 : V 2979639686615 550830359953 us4015 12 := trC 0xa419029439c430534638740838940a38b38c78d7ce80f890a51912953794955796957958 z427 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4015 : root 4015 := extension 4015 6 us4015 (fun w:Nat=>if w=2181570690 then 70901047426 else if w=4363141380 then 141802094852 else if w=8726282760 then 283604189704 else if w=17452565520 then 567208379408 else if w=34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2199040032768,2199023255552,4),(68753031168,68719476736,4),(137506062336,137438953472,4),(550024249344,268435456,4),(2979639686615,550830359953,12)]) (by decide +kernel) (bc ze4015_0 (bc ze4015_1 (bc ze4015_2 (bc ze4015_3 (bc ze4015_4 ball_nil))))))
lemma zk4023 : V 7190235 2918033 (inpA 4023) 10 := trC 0x3013424033c41851c628724830934a3cc48d4ce58f550 z329 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4023 : root 4023 := killP (Ms:=7190235) (Ks:=10) (by decide +kernel) zk4023
lemma zk4027 : V 25088062912 1342981504 (inpA 4027) 11 := trC 0x30134240338460564670768870968a70c78d7ce88f8104914d2593514 z401 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4027 : root 4027 := killP (Ms:=25088062912) (Ks:=11) (by decide +kernel) zk4027
lemma zk4029 : V 24696157655 1073759633 (inpA 4029) 10 := trC 0x3013424033841851c62872087897ca88b80c88f410 z325 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4029 : root 4029 := killP (Ms:=24696157655) (Ks:=10) (by decide +kernel) zk4029
lemma zk4030 : V 3994575 2933633 (inpA 4030) 10 := trC 0x3013423833c41851c620724830934a38b3cc48d4ce50f550 z340 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4030 : root 4030 := killP (Ms:=3994575) (Ks:=10) (by decide +kernel) zk4030
abbrev us4031:List Nat:=[63,4032,258048,16515072,1056964608,67645734912,70901047426,141802094852,283604189704,567208379408,1134416758816]
lemma ze4031_0 : V 2817498547411 2267742733457 us4031 7 := trC 0x1812821c3a449c59069c8289 z50 (by decide +kernel)
lemma ze4031_1 : V 2405181714439 68719493121 us4031 7 := trC 0xa41942903304385346a47908949 z22 (by decide +kernel)
lemma ze4031_2 : V 2405183520775 206159216641 us4031 7 := trC 0xa41942903a449059464875084c9 z45 (by decide +kernel)
lemma ze4031_3 : V 2886223527957 687195029521 us4031 7 := trC 0xa419429c3484505586a479c8509 z45 (by decide +kernel)
lemma ze4031_4 : V 2405181714880 2199023272320 us4031 7 := trC 0x3013423831841c5206a47908949 z32 (by decide +kernel)
lemma ze4031_5 : V 2405183521216 2336462995840 us4031 7 := trC 0x1811c2203a449059464874c8509 z50 (by decide +kernel)
lemma ze4031_6 : V 3023663531584 2748781430272 us4031 7 := trC 0x181242283a449859c6487548589 z50 (by decide +kernel)
lemma ze4031_7 : V 2886223613952 549756092416 us4031 7 := trC 0xa419429c3304385406487508589 z22 (by decide +kernel)
lemma ze4031_8 : V 2542620685003 2542620672641 us4031 8 := trC 0x3013423c31841c5246307348309a4a90b98c z165 (by decide +kernel)
lemma ze4031_9 : V 2837904622803 1074529425 us4031 9 := trC 0xa419029c31841c52867877c8889a4a90b7cc48d4ce58f z226 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4031 : root 4031 := extension 4031 6 us4031 (fun w:Nat=>if w=2181570690 then 70901047426 else if w=4363141380 then 141802094852 else if w=8726282760 then 283604189704 else if w=17452565520 then 567208379408 else if w=34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2817498547411,2267742733457,7),(2405181714439,68719493121,7),(2405183520775,206159216641,7),(2886223527957,687195029521,7),(2405181714880,2199023272320,7),(2405183521216,2336462995840,7),(3023663531584,2748781430272,7),(2886223613952,549756092416,7),(2542620685003,2542620672641,8),(2837904622803,1074529425,9)]) (by decide +kernel) (bc ze4031_0 (bc ze4031_1 (bc ze4031_2 (bc ze4031_3 (bc ze4031_4 (bc ze4031_5 (bc ze4031_6 (bc ze4031_7 (bc ze4031_8 (bc ze4031_9 ball_nil)))))))))))
abbrev us4063:List Nat:=[68719476799,137438957504,274878164992,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
lemma ze4063_0 : V 2423435297873 2337535951889 us4063 7 := trC 0x901102903a44885786947288949 z50 (by decide +kernel)
lemma ze4063_1 : V 2424509039762 2199023256720 us4063 7 := trC 0x9011039441c5286a477c8889 z32 (by decide +kernel)
lemma ze4063_2 : V 3377069031433 1177894780929 us4063 7 := trC 0xa41842783a046c5606907a08a49 z45 (by decide +kernel)
lemma ze4063_3 : V 3410875121704 1108101562400 us4063 7 := trC 0xa418c2843904145906a077486c9 z22 (by decide +kernel)
lemma ze4063_4 : V 3591951683584 276220084224 us4063 7 := trC 0xa41882783a04705606987408309 z22 (by decide +kernel)
lemma ze4063_5 : V 2685428322629 207232188673 us4063 8 := trC 0xa41802783984385306907788a4994aa4b90c z151 (by decide +kernel)
lemma ze4063_6 : V 2416992846539 78383153793 us4063 8 := trC 0xa417c27838449451c62489097caa4b84c z177 (by decide +kernel)
lemma ze4063_7 : V 3531956291161 147371066897 us4063 9 := trC 0xa016c2603704905706a07908a4984a78b88c94d84ea0f790 z317 (by decide +kernel)
lemma ze4063_8 : V 3429413945401 3377186471985 us4063 9 := trC 0xa017426c3604705a468c784878988a90ba4c60da0e70f z265 (by decide +kernel)
lemma ze4063_9 : V 3430504464442 2276601102384 us4063 9 := trC 0xa016427436c4705a467c78c884988a90b64ca4d6ce70f z240 (by decide +kernel)
lemma ze4063_10 : V 3531956291161 9932113425 us4063 9 := trC 0xa016c2603704905706a07908949a0ba0ca4d84e78f890 z312 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4063 : root 4063 := extension 4063 6 us4063 (fun w:Nat=>if w=63 then 68719476799 else if w=4032 then 137438957504 else if w=258048 then 274878164992 else if w=16515072 then 549772328960 else if w=1056964608 then 1100568592384 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2423435297873,2337535951889,7),(2424509039762,2199023256720,7),(3377069031433,1177894780929,7),(3410875121704,1108101562400,7),(3591951683584,276220084224,7),(2685428322629,207232188673,8),(2416992846539,78383153793,8),(3531956291161,147371066897,9),(3429413945401,3377186471985,9),(3430504464442,2276601102384,9),(3531956291161,9932113425,9)]) (by decide +kernel) (bc ze4063_0 (bc ze4063_1 (bc ze4063_2 (bc ze4063_3 (bc ze4063_4 (bc ze4063_5 (bc ze4063_6 (bc ze4063_7 (bc ze4063_8 (bc ze4063_9 (bc ze4063_10 ball_nil))))))))))))
abbrev us4079:List Nat:=[68719476799,137438957504,274878164992,549772328960,1167157362688,2200114040897,4400228081794,8800456163588,17600912327176,35201824654352,70403649308704]
lemma ze4079_0 : V 141356014764035 140737489141761 us4079 7 := trC 0x9019039c44c5486bc7648609 z32 (by decide +kernel)
lemma ze4079_1 : V 141562411814912 275146604544 us4079 7 := trC 0xbc16027039c4485586987308409 z22 (by decide +kernel)
lemma ze4079_2 : V 141562462945280 550024265728 us4079 7 := trC 0xbc16827039843854069c7508589 z22 (by decide +kernel)
lemma ze4079_3 : V 142133688352768 1099780079616 us4079 7 := trC 0xbc1682703984385406a07808889 z22 (by decide +kernel)
lemma ze4079_4 : V 141356560023587 140806208618529 us4079 8 := trC 0x9c15c24c3484bc574664760890974a5cb9cc z188 (by decide +kernel)
lemma ze4079_5 : V 141562343641088 141287246577664 us4079 8 := trC 0x9813023833c4bc56066876c89c948a50b54c z188 (by decide +kernel)
lemma ze4079_6 : V 141562479988736 824902434816 us4079 8 := trC 0xbc16026837049853063874089c948a50b58c z126 (by decide +kernel)
lemma ze4079_7 : V 141562548162560 141562392903680 us4079 8 := trC 0x9813024033c4bc56067076c89c948a58b54c z204 (by decide +kernel)
lemma ze4079_8 : V 141493726348499 206427653265 us4079 9 := trC 0xbc16426037049c54c648758890964abcb9cc94d58e48fbd0 z322 (by decide +kernel)
lemma ze4079_9 : V 141700089378752 271370112 us4079 11 := trC 0xbc16026436846c570698730834938a3cb40c94d98e94f9909519929d39d49d59d69d79d8 z422 (by decide +kernel)
lemma ze4079_10 : V 2199040032768 2199023255552 us4079 3 := trC 0x601a42 (vlow z1 (by decide)) (by decide +kernel)
lemma ze4079_11 : V 4398080065536 4398046511104 us4079 3 := trC 0x641a82 (vlow z1 (by decide)) (by decide +kernel)
lemma ze4079_12 : V 17592320262144 17592186044416 us4079 3 := trC 0x6c1b02 (vlow z1 (by decide)) (by decide +kernel)
lemma ze4079_13 : V 35184640524288 268435456 us4079 3 := trC 0xb41702 (vlow z1 (by decide)) (by decide +kernel)
lemma ze4079_14 : V 202270418253531 35331477636753 us4079 12 := trC 0x9813423034043c5bc6a87a48b49b0aa0b7cc78d88e84f9108919929138949d589691791889995aa5ba9ca1db1e z438 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4079 : root 4079 := extension 4079 12 us4079 (fun w:Nat=>if w=63 then 68719476799 else if w=4032 then 137438957504 else if w=258048 then 274878164992 else if w=16515072 then 549772328960 else if w=67645734912 then 1167157362688 else if w=1090785345 then 2200114040897 else if w=2181570690 then 4400228081794 else if w=4363141380 then 8800456163588 else if w=8726282760 then 17600912327176 else if w=17452565520 then 35201824654352 else if w=34905131040 then 70403649308704 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(141356014764035,140737489141761,7),(141562411814912,275146604544,7),(141562462945280,550024265728,7),(142133688352768,1099780079616,7),(141356560023587,140806208618529,8),(141562343641088,141287246577664,8),(141562479988736,824902434816,8),(141562548162560,141562392903680,8),(141493726348499,206427653265,9),(141700089378752,271370112,11),(2199040032768,2199023255552,3),(4398080065536,4398046511104,3),(17592320262144,17592186044416,3),(35184640524288,268435456,3),(202270418253531,35331477636753,12)]) (by decide +kernel) (bc ze4079_0 (bc ze4079_1 (bc ze4079_2 (bc ze4079_3 (bc ze4079_4 (bc ze4079_5 (bc ze4079_6 (bc ze4079_7 (bc ze4079_8 (bc ze4079_9 (bc ze4079_10 (bc ze4079_11 (bc ze4079_12 (bc ze4079_13 (bc ze4079_14 ball_nil))))))))))))))))
abbrev us4087:List Nat:=[68719476799,137438957504,274878164992,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
lemma ze4087_0 : V 2405186143313 2336462472209 us4087 7 := trC 0x901102903a44585486947288949 z50 (by decide +kernel)
lemma ze4087_1 : V 2405186929940 2199023256848 us4087 7 := trC 0x901082103944205286a47508589 z32 (by decide +kernel)
lemma ze4087_2 : V 2542621437955 343598170113 us4087 7 := trC 0xa414c24839843453069074c8a49 z45 (by decide +kernel)
lemma ze4087_3 : V 2542622236678 68720017408 us4087 7 := trC 0xa415024c39843853469074c8509 z22 (by decide +kernel)
lemma ze4087_4 : V 2818077884450 549756338208 us4087 7 := trC 0xa415c24c39041455c69c7748649 z22 (by decide +kernel)
lemma ze4087_5 : V 2818350514226 2268011692080 us4087 8 := trC 0x9c1742643704a455c64c75889095ca74ba4c z129 (by decide +kernel)
lemma ze4087_6 : V 2818350514226 2817767505968 us4087 8 := trC 0x9c1742643704a455c64c75889095ca74ba4c z204 (by decide +kernel)
lemma ze4087_7 : V 2955261248723 269223057 us4087 9 := trC 0x9c16426037049056469c790894990a9cb9cca4d4ce48f590 z312 (by decide +kernel)
lemma ze4087_8 : V 2955261248723 137708176529 us4087 9 := trC 0x9c16426037049056469c7908a494ca48b58c94d90e9cf490 z317 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4087 : root 4087 := extension 4087 6 us4087 (fun w:Nat=>if w=63 then 68719476799 else if w=4032 then 137438957504 else if w=258048 then 274878164992 else if w=1056964608 then 550812778496 else if w=67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2405186143313,2336462472209,7),(2405186929940,2199023256848,7),(2542621437955,343598170113,7),(2542622236678,68720017408,7),(2818077884450,549756338208,7),(2818350514226,2268011692080,8),(2818350514226,2817767505968,8),(2955261248723,269223057,9),(2955261248723,137708176529,9)]) (by decide +kernel) (bc ze4087_0 (bc ze4087_1 (bc ze4087_2 (bc ze4087_3 (bc ze4087_4 (bc ze4087_5 (bc ze4087_6 (bc ze4087_7 (bc ze4087_8 ball_nil))))))))))
abbrev us4091:List Nat:=[68719476799,137438957504,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
lemma ze4091_0 : V 2405181756497 2199023256593 us4091 7 := trC 0x941182283904945946a47308409 z32 (by decide +kernel)
lemma ze4091_1 : V 2542623035401 2267745124353 us4091 7 := trC 0x981482543a443053c6907988a49 z50 (by decide +kernel)
lemma ze4091_2 : V 2542622236678 68720017408 us4091 7 := trC 0xa413423839844c5506907348389 z22 (by decide +kernel)
lemma ze4091_3 : V 2542623834124 343599529984 us4091 7 := trC 0xa413823c39043c5906987508549 z45 (by decide +kernel)
lemma ze4091_4 : V 2542625964052 274877923344 us4091 7 := trC 0xa41402383904386987588509 z22 (by decide +kernel)
lemma ze4091_5 : V 2817582452741 549755830273 us4091 7 := trC 0xa41302383904a453869c7608689 z22 (by decide +kernel)
lemma ze4091_6 : V 2405181764819 2336462210193 us4091 8 := trC 0x901903104a4534630740894940a30b30c z188 (by decide +kernel)
lemma ze4091_7 : V 2542622502919 2542621442049 us4091 8 := trC 0x901904a453463873089894ca50b48c z204 (by decide +kernel)
lemma ze4091_8 : V 3092904800287 271368209 us4091 11 := trC 0x9c16426836c46057069076486896ca9cb60ca4da51a52993997998 z420 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4091 : root 4091 := extension 4091 6 us4091 (fun w:Nat=>if w=63 then 68719476799 else if w=4032 then 137438957504 else if w=16515072 then 274894422016 else if w=1056964608 then 550812778496 else if w=67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2405181756497,2199023256593,7),(2542623035401,2267745124353,7),(2542622236678,68720017408,7),(2542623834124,343599529984,7),(2542625964052,274877923344,7),(2817582452741,549755830273,7),(2405181764819,2336462210193,8),(2542622502919,2542621442049,8),(3092904800287,271368209,11)]) (by decide +kernel) (bc ze4091_0 (bc ze4091_1 (bc ze4091_2 (bc ze4091_3 (bc ze4091_4 (bc ze4091_5 (bc ze4091_6 (bc ze4091_7 (bc ze4091_8 ball_nil))))))))))
abbrev us4093:List Nat:=[68719476799,137439211520,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
lemma ze4093_0 : V 2405181710726 206158446976 us4093 7 := trC 0xa411c22039041c5206947348389 z45 (by decide +kernel)
lemma ze4093_1 : V 2542621425859 2267743518849 us4093 7 := trC 0x9814824c3a441851c6907988489 z50 (by decide +kernel)
lemma ze4093_2 : V 2542625096785 2473901425681 us4093 7 := trC 0x901902103a44185286987488589 z50 (by decide +kernel)
lemma ze4093_3 : V 3376918037065 2277406409217 us4093 7 := trC 0xa01782843a44185246907a08a49 z50 (by decide +kernel)
lemma ze4093_4 : V 2405181777302 68719494544 us4093 8 := trC 0x941342403384a451c628720890934aa4b40c z115 (by decide +kernel)
lemma ze4093_5 : V 2542626407830 274878432656 us4093 8 := trC 0x901082104a452061c728898950a4cb58c z115 (by decide +kernel)
lemma ze4093_6 : V 3395171649178 1108101564048 us4093 8 := trC 0x9010c3104a451c6247288a097ca84b88c z115 (by decide +kernel)
lemma ze4093_7 : V 3662538343635 1074529425 us4093 9 := trC 0xa017c28837849057c6907a089894ca58b48ca4da0e58f910 z312 (by decide +kernel)
lemma ze4093_8 : V 2542625621203 2199024043153 us4093 8 := trC 0x9011039049854c6587488a4948a58c z183 (by decide +kernel)
lemma ze4093_9 : V 3662538343635 3643206796433 us4093 9 := trC 0xa017c28837849057c6907a089894ca58b48ca4da0e58f910 z345 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4093 : root 4093 := extension 4093 6 us4093 (fun w:Nat=>if w=63 then 68719476799 else if w=258048 then 137439211520 else if w=16515072 then 274894422016 else if w=1056964608 then 550812778496 else if w=67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2405181710726,206158446976,7),(2542621425859,2267743518849,7),(2542625096785,2473901425681,7),(3376918037065,2277406409217,7),(2405181777302,68719494544,8),(2542626407830,274878432656,8),(3395171649178,1108101564048,8),(3662538343635,1074529425,9),(2542625621203,2199024043153,8),(3662538343635,3643206796433,9)]) (by decide +kernel) (bc ze4093_0 (bc ze4093_1 (bc ze4093_2 (bc ze4093_3 (bc ze4093_4 (bc ze4093_5 (bc ze4093_6 (bc ze4093_7 (bc ze4093_8 (bc ze4093_9 ball_nil)))))))))))
abbrev us4094:List Nat:=[68719480768,137439211520,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
lemma ze4094_0 : V 2405181698243 137438953601 us4094 7 := trC 0xa41a439041c5186947348309 z22 (by decide +kernel)
lemma ze4094_1 : V 2405181756497 206158431249 us4094 7 := trC 0xa41a42103944305406907908289 z45 (by decide +kernel)
lemma ze4094_2 : V 2405181710726 2199023272320 us4094 7 := trC 0x9413423839041c5206a47348389 z32 (by decide +kernel)
lemma ze4094_3 : V 2405181768980 2336462226704 us4094 7 := trC 0x901202283a44285286947388409 z50 (by decide +kernel)
lemma ze4094_4 : V 2611345440788 274877923344 us4094 7 := trC 0xa41082103944385406987508589 z22 (by decide +kernel)
lemma ze4094_5 : V 2405181714887 2267742749057 us4094 8 := trC 0x941342303384a4534694730890930a94b90c z129 (by decide +kernel)
lemma ze4094_6 : V 2405181714887 2405181702529 us4094 8 := trC 0x941342303384a4534694730890930a94b90c z204 (by decide +kernel)
lemma ze4094_7 : V 2680066250329 2393617 us4094 9 := trC 0x9413024033c490518628724898948a58b54ca4d94e90f z312 (by decide +kernel)
lemma ze4094_8 : V 2680066250329 68721870353 us4094 9 := trC 0x9414023033c4985586487548a4998a94b3cc90d94e48f990 z317 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4094 : root 4094 := extension 4094 6 us4094 (fun w:Nat=>if w=4032 then 68719480768 else if w=258048 then 137439211520 else if w=16515072 then 274894422016 else if w=1056964608 then 550812778496 else if w=67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2405181698243,137438953601,7),(2405181756497,206158431249,7),(2405181710726,2199023272320,7),(2405181768980,2336462226704,7),(2611345440788,274877923344,7),(2405181714887,2267742749057,8),(2405181714887,2405181702529,8),(2680066250329,2393617,9),(2680066250329,68721870353,9)]) (by decide +kernel) (bc ze4094_0 (bc ze4094_1 (bc ze4094_2 (bc ze4094_3 (bc ze4094_4 (bc ze4094_5 (bc ze4094_6 (bc ze4094_7 (bc ze4094_8 ball_nil))))))))))
abbrev us4095:List Nat:=[68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368]
lemma ze4095_0 : V 481036432855 274877924753 us4095 9 := trC 0x9019049461c720828a98b34c38d38e40f z250 (by decide +kernel)
lemma ze4095_1 : V 755922110366 618477914000 us4095 9 := trC 0x9412021c32442859061c720824928a9cb50c4cd54e58f z262 (by decide +kernel)
lemma ze4095_2 : V 893357191183 68722409473 us4095 9 := trC 0x9813423033843c59c64c748850954a90b34c98d98e z250 (by decide +kernel)
lemma ze4095_3 : V 893357191183 343600316417 us4095 9 := trC 0x9c15024c35444859064c75085499ca98b38c34d3ce3cf z261 (by decide +kernel)
lemma ze4095_4 : V 893360386075 274880823313 us4095 9 := trC 0x9010c31049059c64c754858948a98b34c3cd40e3cf z250 (by decide +kernel)
lemma ze4095_5 : V 3589770637312 1109175353344 us4095 9 := trC 0x9813423033843c5a467c778880984aa0b64c60d68e6cf z246 (by decide +kernel)
lemma ze4095_6 : V 1030797210835 962073461905 us4095 9 := trC 0x90190310498534630740894940a30b30c9cd4ce48f590 z342 (by decide +kernel)
lemma ze4095_7 : V 1030797743445 549756093713 us4095 9 := trC 0x98130240338494518628720890998a94b40c9cd48e58f510 z316 (by decide +kernel)
lemma ze4095_8 : V 2702608258389 2200097015057 us4095 9 := trC 0x98130240338494518628720890998a94b40ca4d78e88f810 z316 (by decide +kernel)
lemma ze4095_9 : V 893369704510 618477961264 us4095 10 := trC 0x9814024433443853c69c75885c94ca50b54c90d38e3cf410451 z350 (by decide +kernel)
lemma ze4095_10 : V 1993802215479 893622435889 us4095 11 := trC 0xa0174264360468570698744834930a38b40c9cd5ce4cf490511592913714755a16657698 z423 (by decide +kernel)
lemma ze4095_11 : V 92359329142101 4398314964241 us4095 9 := trC 0x681602703b04a85b86707688a8938a30b40ca8d70ea8f z255 (by decide +kernel)
lemma ze4095_12 : V 92359329142101 21990501008657 us4095 9 := trC 0x301402383604705686288a8ab8bb0c70e z260 (by decide +kernel)
lemma ze4095_13 : V 92359334561109 17592454743313 us4095 9 := trC 0x601682703a84b05b8620828948a50b58c60d70eb0f z255 (by decide +kernel)
lemma ze4095_14 : V 83583603573971 8797435200657 us4095 9 := trC 0x601642703a84ac5b8628978a7cb88c60d64eacf z255 (by decide +kernel)
lemma ze4095_15 : V 83583289864211 79165911728145 us4095 9 := trC 0x3414023037c48857864078883494ca58b48cacdb8ea8f z224 (by decide +kernel)
lemma ze4095_16 : V 127543356543005 70368746586129 us4095 9 := trC 0xb01b42a83b84a85b86b07a8850954a48b58c38d3ce410 z313 (by decide +kernel)
lemma ze4095_17 : V 127543356543005 87960932630545 us4095 9 := trC 0xb41a82b03b84b85b46b07b883c930a38b40c54d48e50f590 z336 (by decide +kernel)
lemma ze4095_18 : V 127543356543005 123145304719377 us4095 9 := trC 0x5815024835444053863073c840948a58b54cb8db0ea8fb50 z338 (by decide +kernel)
lemma ze4095_19 : V 197912104980525 140737490763809 us4095 9 := trC 0xb01b42a83bc4a85bc6b07bc850954a48b5cc38d3ce450 z313 (by decide +kernel)
lemma ze4095_20 : V 92381883225408 74768133145856 us4095 10 := trC 0x501582483804885786687708609b0ab8ba8c38d40e610b91692 z351 (by decide +kernel)
lemma ze4095_21 : V 263883797548860 175922128932656 us4095 10 := trC 0x6816c2743704745706707748b09b4abcbb8c38d3ce44f410b11b52b93bd4 z405 (by decide +kernel)
lemma ze4095_22 : V 101155461756375 92359245972881 us4095 11 := trC 0x64160268370434530638740860964a68b34cacda8eb0fb90b12613694695616697698 z426 (by decide +kernel)
lemma ze4095_23 : V 237495431949750 96757292223920 us4095 11 := trC 0x7416426837044453463874085c94ca50b58cbcdaceb0fb90ad1652693654595ad65d7 z425 (by decide +kernel)
lemma ze4095_24 : V 426816670009441 281612415666209 us4095 6 := trC 0x901902143c04a85bc69479482c9 z46 (by decide +kernel)
lemma ze4095_25 : V 295012713639939 13537736916993 us4095 6 := trC 0xc01ac2a83984345306907ac8c09 (vlow z45 (by decide)) (by decide +kernel)
lemma ze4095_26 : V 295287592321027 281474977497089 us4095 6 := trC 0x9019039c44c5486c07ac8a89 (vlow z32 (by decide)) (by decide +kernel)
lemma ze4095_27 : V 356860247146513 352393476964369 us4095 6 := trC 0x901902103c04a85b869c7488589 (vlow z50 (by decide)) (by decide +kernel)
lemma ze4095_28 : V 370260545978368 70918500007936 us4095 6 := trC 0xc01b02b839843854069c7508589 (vlow z22 (by decide)) (by decide +kernel)
lemma ze4095_29 : V 356997686101073 687195030545 us4095 7 := trC 0xc01a82b83904c05c069479482899ca48b58c z73 (by decide +kernel)
lemma ze4095_30 : V 358665202697297 2337535951889 us4095 7 := trC 0xc01a82b83904c05c06947948289a4a78b88c z73 (by decide +kernel)
lemma ze4095_31 : V 370329265455124 369985662763024 us4095 7 := trC 0x9010821039843854069c7508589c0ab0bb8c (vlow z149 (by decide)) (by decide +kernel)
lemma ze4095_32 : V 392044621332505 105553118625809 us4095 7 := trC 0xc01a82b43b84905c06b879089c948a54b58c z174 (by decide +kernel)
lemma ze4095_33 : V 392044621332505 387646570627089 us4095 7 := trC 0xc01a82b43b84905c06b879089c948a54b58c z207 (by decide +kernel)
lemma ze4095_34 : V 312742338654663 481036353921 us4095 8 := trC 0xc01ac2a83b04985346307388909acac0ba8c94d38e94f910 z285 (by decide +kernel)
lemma ze4095_35 : V 392732228978265 35322079479313 us4095 8 := trC 0xa016026c3704c05a86b47b88909a0a70bc0c94db4ea0f710 z298 (by decide +kernel)
lemma ze4095_36 : V 529072190918200 35184640527920 us4095 8 := trC 0xa017426c3704c05bc6b47b88909bca70bc0c94dc0ebcf710 z294 (by decide +kernel)
lemma ze4095_37 : V 333026398352064 147105546880 us4095 9 := trC 0xc01ac2a83b449853463073c8a497ca78b84c9cd4ce48f5509515529d37d4 z358 (by decide +kernel)
lemma ze4095_38 : V 365244018853075 281681135142033 us4095 7 := trC 0xc01ac2a83b84905ac6c0790894990ac0bc0c z202 (by decide +kernel)
lemma ze4095_39 : V 369916943353108 369435906950416 us4095 7 := trC 0x901082103984385406947208289c0ab0bb8c z144 (by decide +kernel)
lemma ze4095_40 : V 295425031274691 294806555984001 us4095 7 := trC 0x9019039c44c5486947949c0aacba8c z172 (by decide +kernel)
lemma ze4095_41 : V 312742338654663 30923764547969 us4095 8 := trC 0x981342303384905346987308c09acaa8bb0c94d94e98fc10 z307 (by decide +kernel)
lemma ze4095_42 : V 312742338654663 30786325594497 us4095 8 := trC 0x98134230338490534698730894930a98b94cc0dacea8fb10 z295 (by decide +kernel)
lemma ze4095_43 : V 450594256609318 450593609498656 us4095 9 := trC 0xa0164268374490564668764898934a38b44c9cd4ce50f5d0c11ad2b13bd4 z413 (by decide +kernel)
lemma ze4095_44 : V 418845218961375 2934673 us4095 11 := trC 0xc01ac2b83a84b05b4698734840930a38b3cc90daceb0fc10b91a929d35959d69d8959adab1b99cb9d91e z437 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4095 : root 4095 := extension 4095 13 us4095 (fun w:Nat=>if w=63 then 68719476799 else if w=4032 then 137438957504 else if w=258048 then 274878164992 else if w=16515072 then 549772328960 else if w=1056964608 then 1100568592384 else if w=67645734912 then 2266668990464 else if w=1090785345 then 4399137296449 else if w=2181570690 then 8798274592898 else if w=4363141380 then 17596549185796 else if w=8726282760 then 35193098371592 else if w=17452565520 then 70386196743184 else if w=34905131040 then 140772393486368 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(481036432855,274877924753,9),(755922110366,618477914000,9),(893357191183,68722409473,9),(893357191183,343600316417,9),(893360386075,274880823313,9),(3589770637312,1109175353344,9),(1030797210835,962073461905,9),(1030797743445,549756093713,9),(2702608258389,2200097015057,9),(893369704510,618477961264,10),(1993802215479,893622435889,11),(92359329142101,4398314964241,9),(92359329142101,21990501008657,9),(92359334561109,17592454743313,9),(83583603573971,8797435200657,9),(83583289864211,79165911728145,9),(127543356543005,70368746586129,9),(127543356543005,87960932630545,9),(127543356543005,123145304719377,9),(197912104980525,140737490763809,9),(92381883225408,74768133145856,10),(263883797548860,175922128932656,10),(101155461756375,92359245972881,11),(237495431949750,96757292223920,11),(426816670009441,281612415666209,6),(295012713639939,13537736916993,6),(295287592321027,281474977497089,6),(356860247146513,352393476964369,6),(370260545978368,70918500007936,6),(356997686101073,687195030545,7),(358665202697297,2337535951889,7),(370329265455124,369985662763024,7),(392044621332505,105553118625809,7),(392044621332505,387646570627089,7),(312742338654663,481036353921,8),(392732228978265,35322079479313,8),(529072190918200,35184640527920,8),(333026398352064,147105546880,9),(365244018853075,281681135142033,7),(369916943353108,369435906950416,7),(295425031274691,294806555984001,7),(312742338654663,30923764547969,8),(312742338654663,30786325594497,8),(450594256609318,450593609498656,9),(418845218961375,2934673,11)]) (by decide +kernel) (bc ze4095_0 (bc ze4095_1 (bc ze4095_2 (bc ze4095_3 (bc ze4095_4 (bc ze4095_5 (bc ze4095_6 (bc ze4095_7 (bc ze4095_8 (bc ze4095_9 (bc ze4095_10 (bc ze4095_11 (bc ze4095_12 (bc ze4095_13 (bc ze4095_14 (bc ze4095_15 (bc ze4095_16 (bc ze4095_17 (bc ze4095_18 (bc ze4095_19 (bc ze4095_20 (bc ze4095_21 (bc ze4095_22 (bc ze4095_23 (bc ze4095_24 (bc ze4095_25 (bc ze4095_26 (bc ze4095_27 (bc ze4095_28 (bc ze4095_29 (bc ze4095_30 (bc ze4095_31 (bc ze4095_32 (bc ze4095_33 (bc ze4095_34 (bc ze4095_35 (bc ze4095_36 (bc ze4095_37 (bc ze4095_38 (bc ze4095_39 (bc ze4095_40 (bc ze4095_41 (bc ze4095_42 (bc ze4095_43 (bc ze4095_44 ball_nil))))))))))))))))))))))))))))))))))))))))))))))
lemma all13 : SubRefute CELL_FULL 14 := finish (bc sol2015 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3039 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3551 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3807 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3935 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3999 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4063 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))
end PEqualNP.Outside.V_meta_125287__k15_aux
namespace PEqualNP.Outside.V_meta_125287__k15_aux
namespace Wit
open PEqualNP.CircuitLowerBounds
def wit:Circuit:=⟨[⟨.or,[0,6]⟩,⟨.or,[12,2]⟩,⟨.or,[1,8]⟩,⟨.or,[13,9]⟩,⟨.and,[15,14]⟩,⟨.or,[16,3]⟩,⟨.or,[17,7]⟩,⟨.or,[18,2]⟩,⟨.and,[19,12]⟩,⟨.or,[20,10]⟩,⟨.or,[21,12]⟩,⟨.or,[22,18]⟩,⟨.not,[21]⟩,⟨.or,[24,4]⟩,⟨.and,[23,25]⟩],26⟩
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
 PEqualNP.Represents.Represents (fun (i j:Fin 6) => Nat.testBit 3552076457 (6 * i.val+j.val)) C):=by
 exact ⟨wit,legal,earlier,by decide,by decide +kernel⟩
end
end PEqualNP.Outside.V_meta_125287__k15_aux
theorem PEqualNP.Outside.V_meta_125287__k15 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3552076457 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3552076457 (6 * i.val + j.val)) C →
  15 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_125287__k15_aux.upperV, ?_⟩
  intro C hf rb hr
  exact PEqualNP.Outside.V_meta_125287__k15_aux.lower PEqualNP.Outside.V_meta_125287__k15_aux.all13 C hf rb hr
