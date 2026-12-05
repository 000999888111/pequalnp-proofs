import PEqualNP.Defs

-- Apache-2.0. Checker adapted from bose317's L-meta-125282, building on
-- Golubian's L-meta-125395 and odinfree's gate-trace framework.
-- Gate evaluation tails are from L-meta-125416.
namespace PEqualNP.Outside.V_meta_125308__k15_aux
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
def bTail (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb baseZ pz0 tt : ℕ) (w : W) (r : List W) : Bool :=
  orB
    (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (w :: r))
        (Nat.beq baseZ m60))
      (Nat.ble (Nat.sub sz 1) maxNext))
  (orB
    (Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub pz0 a.c) fun pza =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (w :: a :: r))
            (Nat.beq (Nat.lor baseZ sa) m60))
          (Nat.beq (Nat.land pza guard) guard))
      (Nat.ble sz maxNext))
  (orB
    (Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub pz0 b.c) fun pzb =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (w :: b :: r))
            (Nat.beq (Nat.lor baseZ sb) m60))
          (Nat.beq (Nat.land pzb guard) guard))
      (Nat.ble sz maxNext))
    (Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
        Bool.rec (motive := fun _ => Bool) false
          (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (w :: a :: b :: r))
          (Nat.beq (Nat.land pzab guard) guard))
      (Nat.ble (Nat.succ sz) maxNext))))

def bOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      bTail m60 guard d maxNext sz next a b sa sb baseZ pz0 tt (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩) r)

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
def uTail (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (baseZ pz0 tt : ℕ) (w : W) (r : List W) : Bool :=
  orB
    (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (w :: r))
        (Nat.beq baseZ m60))
      (Nat.ble sz maxNext))
    (Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub pz0 a.c) fun pza =>
        Bool.rec (motive := fun _ => Bool) false
          (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (w :: a :: r))
          (Nat.beq (Nat.land pza guard) guard))
      (Nat.ble (Nat.succ sz) maxNext))

def uOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      uTail m60 guard d maxNext sz next a baseZ pz0 tt (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩) r)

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
  unfold bOne bOneL bOneG bTail kidsBOne rOfW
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
  unfold uOne uOneL uOneG uTail kidsUOne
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
def CHECK_WIDTH : ℕ := 52
lemma testBit_CHECK (r : ℕ) :
    (2 ^ CHECK_WIDTH - 1 : ℕ).testBit r = decide (r < CHECK_WIDTH) := by
  rw [Nat.testBit_two_pow_sub_one]
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 4943502855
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
  let pairs := mkPairs M target (List.range CHECK_WIDTH)
  let raw := (INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)
def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range CHECK_WIDTH)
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
lemma hGOAL_eq : enc (allCells.map (fun p => (4943502855 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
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
  let pairs := mkPairs M target (List.range CHECK_WIDTH)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)
def checkNodeA (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := mkPairs M target (List.range CHECK_WIDTH)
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
  let pairs := mkPairs M target (List.range CHECK_WIDTH)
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
      inpw.all (checkW M (mkPairs M target (List.range CHECK_WIDTH)) lanes) &&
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
    ∃ x ∈ A, w = mkW (mkPairs M target (List.range CHECK_WIDTH)) lanes (Nat.land x M) ∧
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
  let pairs := mkPairs M target (List.range CHECK_WIDTH)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range CHECK_WIDTH)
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
          exact ⟨p, ⟨Nat.lt_trans hp1 (by decide : NM < CHECK_WIDTH), hp2, hp3⟩, q, ⟨Nat.lt_trans hq1 (by decide : NM < CHECK_WIDTH), hq2, hq3⟩, rfl⟩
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
def m60F : ℕ := 2 ^ (mkPairs CELL_FULL TARGET_FULL (List.range CHECK_WIDTH)).length - 1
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
def cases935 : List Nat := [2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈cases935,root a):SubRefute CELL_FULL 14 :=
 subRefute_of_all (coverTop (masks:=cases935) (by decide +kernel) ha)
def rot1:List (Nat × Nat):=[(6, 24), (7, 25), (8, 26), (9, 27), (10, 28), (11, 29)]
theorem refute_core (main_refute:SubRefute CELL_FULL 14) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (4943502855 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
      (4943502855 : ℕ).testBit (6 * u.val + v.val)) C) : 15 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125308__k15_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125308__k15_aux
namespace PEqualNP.Outside.V_meta_125308__k15_aux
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
def Y (j:Nat):Nat:=4943502855+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& CELL_FULL=TARGET_FULL) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [hCELL_def,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=4943502855 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=4943502855+68719476736*j
  have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
  have hb:=Nat.mod_lt y (show 0<68719476736*2^d by positivity)
  refine ⟨y%(68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
def cu2 (ws : List W) : ℕ := Nat.lor (ncuts false ws) (ncuts true ws)

def annW (rv : List W) : List (W × ℕ) :=
  List.rec (motive := fun _ => List (W × ℕ)) [] (fun a t ih => (a, cu2 (a :: t)) :: ih) rv

def rTest (M m60 guard binit k : ℕ) (q : List ℕ) (acc : List W) (len sum c0 c1 : ℕ) : Bool :=
  (!Nat.beq len 0 && Nat.ble len (k + 1) &&
   Nat.beq (Nat.land (Nat.sub binit sum) guard) guard &&
   Nat.beq (Bool.rec (motive := fun _ => ℕ) c0 c1 (!Nat.beq len (k + 1))) m60 &&
   (if Nat.beq len k then disjPair m60 acc else true)) && reqIn M q acc

def rGo (M m60 guard binit k : ℕ) (q : List ℕ) (xs : List (W × ℕ)) :
    List W → ℕ → ℕ → ℕ → ℕ → List St → List St :=
  List.rec (motive := fun _ => List W → ℕ → ℕ → ℕ → ℕ → List St → List St)
    (fun acc len sum c0 c1 out =>
      Bool.rec (motive := fun _ => List St) out (⟨0, Nat.sub binit sum, acc⟩ :: out)
        (rTest M m60 guard binit k q acc len sum c0 c1))
    (fun ac _ ih acc len sum c0 c1 out =>
      Bool.rec (motive := fun _ => List St) out
        (ih acc len sum c0 c1
          (Bool.rec (motive := fun _ => List St) out
            (ih (ac.1 :: acc) (Nat.succ len) (Nat.add ac.1.c sum) (Nat.lor ac.1.s0 c0) (Nat.lor ac.1.s1 c1) out)
            (Nat.ble (Nat.succ len) (k + 1))))
        (Nat.beq (Nat.land (Nat.lor (Nat.lor c0 c1) ac.2) m60) m60))
    xs

def rootsF (M : ℕ) (q : List ℕ) (m60 guard binit k : ℕ) (inpw : List W) : List St :=
  rGo M m60 guard binit k q (annW inpw.reverse) [] 0 0 0 0 []

lemma okRoot_len {m60 guard binit k : ℕ} {l : List W} (h : okRoot m60 guard binit k l = true) :
    l.length ≤ k + 1 := by
  unfold okRoot at h
  simp only [Bool.and_eq_true] at h
  exact Nat.le_of_ble_eq_true h.1.1.1.2

lemma okRoot_cuts {m60 guard binit k : ℕ} {l : List W} (h : okRoot m60 guard binit k l = true) :
    ncuts (!Nat.beq l.length (k + 1)) l = m60 := by
  unfold okRoot at h
  simp only [Bool.and_eq_true] at h
  exact Nat.eq_of_beq_eq_true h.1.2

lemma cuts_bound {dd : Bool} {x acc rv : List W} (hx : ∀ w ∈ x, w ∈ rv) (r : ℕ)
    (h : (ncuts dd (x ++ acc)).testBit r = true) :
    (Nat.lor (Nat.lor (ncuts false acc) (ncuts true acc)) (cu2 rv)).testBit r = true := by
  unfold cu2
  rw [testBit_ncuts, List.any_append, Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at h
  simp only [lor_eq, Nat.testBit_lor, testBit_ncuts, Bool.or_eq_true, List.any_eq_true]
  rcases h with ⟨w, hw, hb⟩ | ⟨w, hw, hb⟩
  · right; cases dd
    · left; exact ⟨w, hx w hw, hb⟩
    · right; exact ⟨w, hx w hw, hb⟩
  · left; cases dd
    · left; exact ⟨w, hw, hb⟩
    · right; exact ⟨w, hw, hb⟩

lemma rGo_eq (M m60 guard binit k : ℕ) (q : List ℕ) :
    ∀ (rv acc : List W) (len sum c0 c1 : ℕ) (out : List St),
      len = acc.length → sum = sumC acc → c0 = ncuts false acc → c1 = ncuts true acc →
      rGo M m60 guard binit k q (annW rv) acc len sum c0 c1 out =
        ((rv.reverse.sublists.filter (fun x => reqIn M q (x ++ acc) && okRoot m60 guard binit k (x ++ acc))).map
          (fun x => (⟨0, Nat.sub binit (sumC (x ++ acc)), x ++ acc⟩ : St))) ++ out := by
  intro rv
  induction rv with
  | nil =>
    intro acc len sum c0 c1 out hl hs h0 h1
    subst hl hs h0 h1
    have ht : rTest M m60 guard binit k q acc acc.length (sumC acc) (ncuts false acc) (ncuts true acc) =
        (reqIn M q acc && okRoot m60 guard binit k acc) := by
      unfold rTest okRoot
      have he : (!acc.isEmpty) = !Nat.beq acc.length 0 := by cases acc <;> rfl
      have hc : Bool.rec (motive := fun _ => ℕ) (ncuts false acc) (ncuts true acc) (!Nat.beq acc.length (k + 1)) =
          ncuts (!Nat.beq acc.length (k + 1)) acc := by cases (!Nat.beq acc.length (k + 1)) <;> rfl
      rw [he, hc]
      exact Bool.and_comm _ _
    show Bool.rec (motive := fun _ => List St) out (⟨0, Nat.sub binit (sumC acc), acc⟩ :: out)
        (rTest M m60 guard binit k q acc acc.length (sumC acc) (ncuts false acc) (ncuts true acc)) = _
    rw [ht]
    cases hp : (reqIn M q acc && okRoot m60 guard binit k acc) <;>
      simp only [List.reverse_nil, List.sublists_nil, List.filter_cons, List.filter_nil, List.nil_append, hp,
        Bool.false_eq_true, ↓reduceIte, List.map_nil, List.map_cons] <;> rfl
  | cons a rv ih =>
    intro acc len sum c0 c1 out hl hs h0 h1
    subst hl hs h0 h1
    show Bool.rec (motive := fun _ => List St) out
        (rGo M m60 guard binit k q (annW rv) acc acc.length (sumC acc) (ncuts false acc) (ncuts true acc)
          (Bool.rec (motive := fun _ => List St) out
            (rGo M m60 guard binit k q (annW rv) (a :: acc) (Nat.succ acc.length) (Nat.add a.c (sumC acc))
              (Nat.lor a.s0 (ncuts false acc)) (Nat.lor a.s1 (ncuts true acc)) out)
            (Nat.ble (Nat.succ acc.length) (k + 1))))
        (Nat.beq (Nat.land (Nat.lor (Nat.lor (ncuts false acc) (ncuts true acc)) (cu2 (a :: rv))) m60) m60) = _
    cases hc : Nat.beq (Nat.land (Nat.lor (Nat.lor (ncuts false acc) (ncuts true acc)) (cu2 (a :: rv))) m60) m60
    · have hnil : (a :: rv).reverse.sublists.filter
          (fun x => reqIn M q (x ++ acc) && okRoot m60 guard binit k (x ++ acc)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx hp
        simp only [Bool.and_eq_true] at hp
        have hcut := okRoot_cuts hp.2
        have hxs : ∀ w ∈ x, w ∈ a :: rv := fun w hw =>
          List.mem_reverse.mp ((List.mem_sublists.mp hx).subset hw)
        have he : Nat.land (Nat.lor (Nat.lor (ncuts false acc) (ncuts true acc)) (cu2 (a :: rv))) m60 = m60 := by
          apply Nat.eq_of_testBit_eq; intro r
          rw [land_eq, Nat.testBit_land]
          cases hm : m60.testBit r
          · simp
          · rw [cuts_bound hxs r (by rw [hcut]; exact hm)]; rfl
        rw [he] at hc
        simp [Nat.beq_refl] at hc
      rw [hnil]; rfl
    · dsimp only
      have e : ∀ x : List W, (x ++ [a]) ++ acc = x ++ a :: acc := fun x => by rw [List.append_assoc]; rfl
      rw [List.reverse_cons, List.sublists_concat, List.filter_append, List.map_append, List.append_assoc,
        ih acc acc.length (sumC acc) (ncuts false acc) (ncuts true acc) _ rfl rfl rfl rfl,
        List.filter_map, List.map_map]
      congr 1
      cases hb : Nat.ble (Nat.succ acc.length) (k + 1)
      · dsimp only
        have hnil : rv.reverse.sublists.filter
            ((fun x => reqIn M q (x ++ acc) && okRoot m60 guard binit k (x ++ acc)) ∘ fun x => x ++ [a]) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x _ hp
          simp only [Function.comp, e, Bool.and_eq_true] at hp
          have hlen := okRoot_len hp.2
          simp only [List.length_append, List.length_cons] at hlen
          rw [Nat.ble_eq_true_of_le (by omega : Nat.succ acc.length ≤ k + 1)] at hb
          exact Bool.noConfusion hb
        rw [hnil]; rfl
      · dsimp only
        rw [ih (a :: acc) (Nat.succ acc.length) (Nat.add a.c (sumC acc)) (Nat.lor a.s0 (ncuts false acc))
          (Nat.lor a.s1 (ncuts true acc)) out rfl rfl rfl rfl]
        simp only [Function.comp_def, e]

lemma rootsF_eq (M : ℕ) (q : List ℕ) (m60 guard binit k : ℕ) (inpw : List W) :
    rootsF M q m60 guard binit k inpw =
      (inpw.sublists.filter (fun l => reqIn M q l && okRoot m60 guard binit k l)).map
        (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St)) := by
  unfold rootsF
  rw [rGo_eq M m60 guard binit k q inpw.reverse [] 0 0 0 0 [] rfl rfl rfl rfl]
  simp only [List.reverse_reverse, List.append_nil]

def loF (w pw : ℕ) (P : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun p _ ih => Nat.add (Bool.rec (motive := fun _ => ℕ) 0 (Nat.sub pw 1) (w.testBit p)) (Nat.mul pw ih)) P

def hiF (h pw : ℕ) (P : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.add h (Nat.mul pw ih)) P

def encF (w : ℕ) (Q : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun q _ ih => Nat.add (w.testBit q).toNat (Nat.mul 2 ih)) Q

def mkWF (P Q : List ℕ) (pw : ℕ) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loF w pw P
  let hi := hiF (encF w Q) pw P
  let s1 := Nat.xor lo hi
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨⟨⟨w, lo⟩, ⟨hi, Nat.land lo s1⟩⟩, ⟨⟨s1, a⟩, ⟨b, Nat.lor a b⟩⟩⟩

def mkInpwF (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let P := (List.range CHECK_WIDTH).filter fun b => M.testBit b && target.testBit b
  let Q := (List.range CHECK_WIDTH).filter fun b => M.testBit b && !target.testBit b
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkWF P Q (2 ^ Q.length) lanes)

lemma enc_append (l1 l2 : List Bool) : enc (l1 ++ l2) = enc l1 + 2 ^ l1.length * enc l2 := by
  induction l1 with
  | nil => simp [enc]
  | cons b l ih => simp only [List.cons_append, enc, ih, List.length_cons, pow_succ]; ring

lemma enc_replicate (n : ℕ) (b : Bool) : enc (List.replicate n b) = (Bool.rec 0 (2 ^ n - 1) b : ℕ) := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    rw [List.replicate_succ, enc, ih, pow_succ]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    cases b <;> simp <;> omega

lemma encF_eq (w : ℕ) (Q : List ℕ) : encF w Q = enc (Q.map w.testBit) := by
  induction Q with
  | nil => rfl
  | cons q Q ih => simp only [List.map_cons, enc]; rw [← ih]; rfl

lemma loF_eq (w : ℕ) (P Q : List ℕ) :
    loF w (2 ^ Q.length) P = loOf (P.flatMap fun p => Q.map fun q => (p, q)) w := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    have e : ((p :: P).flatMap fun p => Q.map fun q => (p, q)).map (fun pq => w.testBit pq.1) =
        List.replicate Q.length (w.testBit p) ++
          (P.flatMap fun p => Q.map fun q => (p, q)).map (fun pq => w.testBit pq.1) := by
      simp [List.flatMap_cons, List.map_append, List.map_map, Function.comp_def, List.map_const']
    unfold loOf; rw [e, enc_append, List.length_replicate, enc_replicate]
    unfold loOf at ih; rw [← ih]; rfl

lemma hiF_eq (w : ℕ) (P Q : List ℕ) :
    hiF (encF w Q) (2 ^ Q.length) P = hiOf (P.flatMap fun p => Q.map fun q => (p, q)) w := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    have e : ((p :: P).flatMap fun p => Q.map fun q => (p, q)).map (fun pq => w.testBit pq.2) =
        Q.map w.testBit ++ (P.flatMap fun p => Q.map fun q => (p, q)).map (fun pq => w.testBit pq.2) := by
      simp [List.flatMap_cons, List.map_append, List.map_map, Function.comp_def]
    unfold hiOf; rw [e, enc_append, List.length_map, ← encF_eq]
    unfold hiOf at ih; rw [← ih]; rfl

lemma mkInpwF_eq (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    mkInpwF M target lanes A = mkInpwA M target lanes A := by
  unfold mkInpwF mkInpwA
  simp only
  congr 1
  funext y
  unfold mkWF mkW mkPairs
  rw [loF_eq, hiF_eq]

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
  let pairs := mkPairs M target (List.range CHECK_WIDTH)
  Nat.beq (Nat.land M (2 ^ CHECK_WIDTH - 1)) M &&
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
lemma prove_rootFreeBy {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (evaluate : Nat → Nat → Nat → Nat → Nat → Nat → List W → Bool)
    (complete : ∀ {pairs : List (Nat × Nat)}, target ≠ 0 → target ≠ M →
      (∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) →
      (∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
        1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A)) →
      ∀ (k ls pz : Nat) (zs : List Nat) (ws : List W),
        (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
        LaneInv (fun m => avMA m A) lanes k pz ws →
        livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset → zs.length ≤ k →
        evaluate (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls pz ws = true)
    (hchk : checkNodeAV Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFromV Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !evaluate ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFreeV Q M A K req := by
  unfold checkNodeAV at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range CHECK_WIDTH)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range CHECK_WIDTH)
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
        have hpos : ∃ b < CHECK_WIDTH, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < CHECK_WIDTH
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CHECK] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < CHECK_WIDTH, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < CHECK_WIDTH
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
              rw [Nat.testBit_land, testBit_CHECK] at this; simp [hb'] at this; exact this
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
  have h1 := complete ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !evaluate ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_rootFreeV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeAV Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFromV Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFreeV Q M A K req :=
  prove_rootFreeBy (noptF M target)
    (fun {pairs} => @noptF_complete M target (fun m => avMA m A) pairs lanes) hchk hL hRoots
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
  let pairs := mkPairs M target (List.range CHECK_WIDTH)
  Nat.beq (Nat.land M (2 ^ CHECK_WIDTH - 1)) M &&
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
      inpw.all (checkW M (mkPairs M target (List.range CHECK_WIDTH)) lanes) &&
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
    (hRoots : (rootsF M [] m60 guard binit K (mkInpwF M target lanes A)).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFromV Q M A K :=
  prove_submatAV (checkNodeA_mkV hchk) hL (by rw [rootsF_eq, mkInpwF_eq] at hRoots; rw [filter_reqIn_nilV] at hRoots; exact hRoots)
end
end PEqualNP.Outside.V_meta_125308__k15_aux
namespace PEqualNP.Outside.V_meta_125308__k15_aux
abbrev V (M T : Nat) (A:List Nat) (k:Nat) :=
 ¬build (bopM M) (uopM M) T k (avMA M A)
def vt (code M M' T T':Nat) (A A':List Nat):Bool :=
 let f:=permGateWord (unpackSw code)
 f M == M' && f T == T' && decide ((avMA M A).image f ⊆ avMA M' A')
lemma vtr (code:Nat) {M M' T T' k:Nat} {A A':List Nat} (h:vt code M M' T T' A A'=true)
   (l:V M' T' A' k):V M T A k:=by
 simp only [vt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
 intro hb
 have t:=permGateWord_build (unpackSw code) M T k (avMA M A) hb
 rw [h.1.1,h.1.2] at t
 exact l (build_subset t h.2)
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
end PEqualNP.Outside.V_meta_125308__k15_aux
namespace PEqualNP.Outside.V_meta_125308__k15_aux
abbrev Entry:=Nat × Nat × List Nat
def validB (M T:Nat) (b:Entry):Prop:=
 b.1 &&& M=b.1 ∧ T &&& b.1≠0 ∧ T &&& b.1≠b.1 ∧ SubRefuteFromV T b.1 b.2.2 b.2.1
def verifyB (M T:Nat) (b:Entry):Bool:=
 let m:=b.1
 let t:=T &&& m
 let k:=b.2.1
 let q:=2^(mkPairs m t (List.range CHECK_WIDTH)).length-1
 (m &&& M == m) && (t != 0) && (t != m) && checkNodeSV T m t (m ^^^ t) q 0 0 k [] &&
 (rootsF m [] q 0 0 k (mkInpwF m t [] b.2.2)).all (fun (s:St)=> !noptF m t (m ^^^ t) q 0 k s.ls s.pz s.ws)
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
    RootFreeV Q M A K req :=
  prove_rootFreeBy (vetoF f M target)
    (fun {pairs} => @vetoF_complete M target (fun m => avMA m A) pairs lanes f safe) hchk hL hRoots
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
    (hRoots : (rootsF M [] m60 guard binit K (mkInpwF M target lanes A)).all
      (fun (s : St) => !vetoF f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFromV Q M A K :=
  prove_submatAVX safe (checkNodeA_mkV hchk) hL (by rw [rootsF_eq, mkInpwF_eq] at hRoots; rw [filter_reqIn_nilV] at hRoots; exact hRoots)
end
end PEqualNP.Outside.V_meta_125308__k15_aux
namespace PEqualNP.Outside.V_meta_125308__k15_aux
abbrev CellC:= Nat × Nat × Nat
def chkC (d:Nat) (U:List Nat) (b:CellC):Bool:=
 (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
 decide (14≤b.2.2+(U.toFinset.filter (fun w=>isFlatOn b.1 w=true)).card)
def cubeHalf (b : Bool) (cs : List (Nat × Nat)) : List (Nat × Nat) :=
  cs.filterMap fun (m,t) =>
    if (b && m.testBit 0) == t.testBit 0 then some (m >>> 1, t >>> 1) else none

def cubeCover : Nat → List (Nat × Nat) → Bool
  | 0, cs => cs.contains (0,0)
  | d+1, cs =>
    if cs.contains (0,0) then true
    else cubeCover d (cubeHalf false cs) && cubeCover d (cubeHalf true cs)

lemma cubeCover_sound {d : Nat} {cs : List (Nat × Nat)} (h : cubeCover d cs = true)
    {j : Nat} (hj : j < 2^d) : ∃ p ∈ cs, j &&& p.1 = p.2 := by
  induction d generalizing cs j with
  | zero =>
    exact ⟨(0,0), List.contains_iff_mem.mp h, Nat.and_zero _⟩
  | succ d ih =>
    by_cases hz : cs.contains (0,0) = true
    · exact ⟨(0,0), List.contains_iff_mem.mp hz, Nat.and_zero _⟩
    · have hz' : cs.contains (0,0) = false := Bool.eq_false_of_not_eq_true hz
      have h' : cubeCover d (cubeHalf false cs) = true ∧ cubeCover d (cubeHalf true cs) = true := by
        simpa only [cubeCover, hz', Bool.false_eq_true, if_false, Bool.and_eq_true] using h
      have hh : cubeCover d (cubeHalf (j.testBit 0) cs) = true := by
        cases hbit : j.testBit 0
        · exact h'.1
        · exact h'.2
      have hj' : j >>> 1 < 2^d := by
        rw [Nat.pow_succ] at hj
        simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one]
        omega
      obtain ⟨p, hp, he⟩ := ih hh hj'
      simp only [cubeHalf] at hp
      obtain ⟨⟨m,t⟩, hc, hf⟩ := List.mem_filterMap.mp hp
      change (if (j.testBit 0 && m.testBit 0) == t.testBit 0 then some (m >>> 1, t >>> 1) else none) =
        some p at hf
      split at hf
      · rename_i hb
        cases Option.some.inj hf
        refine ⟨(m,t),hc,Nat.eq_of_testBit_eq ?_⟩
        intro i
        cases i with
        | zero => simpa only [Nat.testBit_and, beq_iff_eq] using hb
        | succ i =>
          have eq := congrArg (fun x => x.testBit i) he
          simpa only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm 1 i, Nat.succ_eq_add_one] using eq
      · contradiction

def cubeData (L : List CellC) : List (Nat × Nat) :=
  L.filterMap fun b =>
    if TARGET_FULL &&& (b.1 % 2^36) == b.2.1 % 2^36
    then some (b.1 >>> 36, b.2.1 >>> 36) else none

lemma cubeData_sound {d j : Nat} {L : List CellC}
    (h : cubeCover d (cubeData L) = true) (hj : j < 2^d) :
    ∃ b ∈ L, Y j &&& b.1 = b.2.1 := by
  obtain ⟨p, hp, he⟩ := cubeCover_sound h hj
  simp only [cubeData] at hp
  obtain ⟨b, hb, hf⟩ := List.mem_filterMap.mp hp
  change (if TARGET_FULL &&& (b.1 % 2^36) == b.2.1 % 2^36
    then some (b.1 >>> 36, b.2.1 >>> 36) else none) = some p at hf
  split at hf
  · rename_i hlow
    cases Option.some.inj hf
    refine ⟨b,hb,?_⟩
    have ht : Y j % 2^36 = TARGET_FULL := by unfold Y TARGET_FULL; omega
    have hd : Y j >>> 36 = j := by rw [Nat.shiftRight_eq_div_pow]; unfold Y; omega
    have lo : (Y j &&& b.1) % 2^36 = b.2.1 % 2^36 := by
      rw [Nat.and_mod_two_pow, ht]
      exact beq_iff_eq.mp hlow
    have hi : (Y j &&& b.1) / 2^36 = b.2.1 / 2^36 := by
      have hs : (Y j &&& b.1) >>> 36 = b.2.1 >>> 36 := by
        rw [Nat.shiftRight_and_distrib, hd]
        exact he
      simpa only [Nat.shiftRight_eq_div_pow] using hs
    have h1 := Nat.mod_add_div (Y j &&& b.1) (2^36)
    have h2 := Nat.mod_add_div b.2.1 (2^36)
    omega
  · contradiction

def cvC (d : Nat) (U : List Nat) (L : List CellC) : Bool :=
  L.all (chkC d U) && cubeCover d (cubeData L)

lemma coverC {d : Nat} {U : List Nat} {L : List CellC}
    (h : cvC d U L = true) (hs : ∀ b ∈ L, V b.1 b.2.1 U b.2.2) :
    ∀ j ∈ List.range (2^d), Cut d j U := by
  simp only [cvC, Bool.and_eq_true, List.all_eq_true] at h
  intro j hj
  obtain ⟨b,hb,eq⟩ := cubeData_sound h.2 (List.mem_range.mp hj)
  have ok := h.1 b hb
  apply vcut (m:=b.1) (k:=b.2.2)
  · unfold vkill; rw [eq]; exact ok
  · rw [eq]; exact hs b hb
lemma subroot {a z:Nat} (hh:(inpA a).all (fun x=>(inpA z).contains x)=true)
 (hb:bank CELL_FULL z 14):root a:=rootFree_of_subRefuteFrom _ (subRefuteFrom_mono hh hb)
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
def gwordWide (rep mask p q r s t hi w:Nat):Nat:=
 stT (Nat.land mask (Nat.mul w rep)) fun v=>
 stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
 stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun a=>
 Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 55))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat a)))) 50)
def packedWide (rep mask p q r s t lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (sumgrade (gwordWide rep mask p q r s t (Nat.shiftLeft rep 55)) ws))
def laneMarks (width len : Nat) : Nat :=
  (2 ^ (width * len) - 1) / (2 ^ width - 1)
def unpackTree (width len mask fuel a b c d e : Nat) : TreeB :=
  let word := fun col index => (col >>> (width * index)) &&& (2 ^ width - 1)
  let leaf := fun i => TreeB.leaf
    (word mask i, word fuel i, ([a,b,c,d,e].map (fun col => word col i)).filter (· != 0))
  let go := fun self lo n =>
    if n <= 1 then leaf lo
    else
      let left := n / 2
      TreeB.branch (width * (lo + left)) (self lo left) (self (lo + left) (n - left))
  let build := Nat.rec (motive := fun _ => Nat → Nat → TreeB)
    (fun i _ => leaf i) (fun _ prev => go prev)
  build len 0 len
def marker5 (t:TreeB):Nat → List W → Nat:=
 let a:=listB t
 let col:=fun (i:Nat)=>packB (fun b=>b.2.2.getD i 0) a
 stT (packB (fun _=>1) a) fun rep=>
 stT (packB Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (packB (fun b=>b.2.1) a) fun k=>packed5 rep m p q r s t k
theorem expandV (f:Nat → List W → Bool) (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun (s : St) => !vetoF f cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !vetoF f cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !(Bool.rec (motive:=fun _=> Bool) (stepF cell target m60 guard (k + 2) (vetoF f cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) false (f (k+3) s.ws)) = true
  cases f (k+3) s.ws
  swap; rfl
  change !stepF cell target m60 guard (k+2) (vetoF f cell target ngoal m60 guard (k+2)) s.ls s.pz s.ws=true
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL cell m60 guard (k + 2) s).any (fun c => vetoF f cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (kidsL cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
lemma glueSlice {α:Type} {xs:List α} {p:α → Bool} {n d:Nat}
 (x:((xs.drop d).take n).all p=true) (y:(xs.drop (d+n)).all p=true):
 (xs.drop d).all p=true:=by
 rw [←List.take_append_drop n (xs.drop d),List.all_append,x,List.drop_drop,y];rfl
end PEqualNP.Outside.V_meta_125308__k15_aux

namespace PEqualNP.Outside.V_meta_125308__k15_aux
def extendInputs (pool : Nat) (values : List Nat) (w : Nat) : Nat :=
  ((inpA pool).zip values).foldr (fun p next => if w = p.1 then p.2 else next) w
def packProjection (m : Nat) : Nat :=
  (((List.range CHECK_WIDTH).filter m.testBit).zipIdx).foldl
    (fun code (source, dest) =>
      if dest == source then code else (code <<< 12) + (64 * dest + source + 1)) 0
lemma packProof {m t m' t' k : Nat} {a a' : List Nat} (p : V m' t' a' k)
    (h : vt (packProjection m) m m' t t' a a' = true) : V m t a k :=
  trC (packProjection m) p h
lemma vProject {m t sub k : Nat} {a : List Nat}
    (ok : sub &&& m = sub ∧ t &&& sub ≠ 0 ∧ t &&& sub ≠ sub)
    (h : V sub (t &&& sub) a k) : V m t a k := by
  intro buildFull
  obtain ⟨zs, hz, S, hS, trace⟩ := compress_trace buildFull
  have hmap : ∀ w ∈ S, inAvailM sub (avMA sub a) (w &&& sub) := by
    intro w hw
    have avail := hS hw
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at avail
    obtain ⟨⟨input, hi, rfl⟩, _, _⟩ := avail
    rw [Nat.and_assoc, Nat.and_comm m sub, ok.1]
    by_cases z : input &&& sub = 0
    · exact Or.inl z
    by_cases f : input &&& sub = sub
    · exact Or.inr (Or.inl f)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨input, hi, rfl⟩), z, f⟩))
  obtain ⟨n, hn, refuted⟩ := liveTrace_proj_submat ok.1 ok.2.1 ok.2.2 zs S _ trace hmap
  exact h (build_mono refuted (by omega))
lemma quickRoot {Q M target ngoal m60 guard binit K : Nat} {lanes : List (Nat × Nat)}
    {A req : List Nat}
    (hchk : checkNodeSV Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFromV Q p.1 A (p.2 - 1))
    (hRoots : (rootsF M req m60 guard binit K (mkInpwF M target lanes A)).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) : RootFreeV Q M A K req :=
  prove_rootFreeV (checkNodeA_mkV hchk) hL (by rwa [rootsF_eq, mkInpwF_eq] at hRoots)
lemma undemandInput {Q M k x : Nat} {a a' req : List Nat}
    (ok : avMA M a ⊆ insert (x &&& M) (avMA M a'))
    (absent : SubRefuteFromV Q M a' k)
    (present : RootFreeV Q M a k (x :: req)) : RootFreeV Q M a k req := by
  intro zs S hz hS hreq trace
  by_cases h : x &&& M ∈ S
  · exact present zs S hz hS (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h
      · exact hreq y hy) trace
  · have sub : S ⊆ avMA M a' := fun _ hw => (Finset.mem_insert.mp (ok (hS hw))).resolve_left
      (fun hwx => h (hwx ▸ hw))
    exact absent (build_mono (build_subset (liveTrace_to_build (livePor_to_trace trace)) sub) hz)
abbrev bare (m t k p : Nat) (a : List Nat) : Bool :=
  checkNodeSV t m t (m ^^^ t) p 0 0 k [] &&
  (rootsF m [] p 0 0 k (mkInpwF m t [] a)).all
      (fun (s : St) => !noptF m t (m ^^^ t) p 0 k s.ls s.pz s.ws)
lemma checkBare {m t k p : Nat} {a : List Nat} (sub : t &&& m = t)
    (h : bare m t k p a = true) :
    V m t a k := by
  simp only [bare, Bool.and_eq_true] at h
  have hv := prove_submatASV (Q:=t) (M:=m) (target:=t) (ngoal:=m ^^^ t) (K:=k)
    (m60:=p) (guard:=0) (binit:=0) (lanes:=[]) h.1 (by simp) h.2
  change V m (t &&& m) a k at hv
  simpa only [sub] using hv
abbrev n0 : Nat := 4943502855
abbrev n1 : Nat := 0x7fffffffffffffff
abbrev n2 : Nat := 0x7ffffffff
abbrev n3 : Nat := 0x7ffffffffffffffffffffffff
abbrev n4 : Nat := 0xfffffffff
abbrev n5 : Nat := 0x20820820
abbrev n6 : Nat := 0xffffffffffffffff
abbrev n7 : Nat := 460064448
abbrev n8 : Nat := 1005567739
abbrev n9 : Nat := 581410307
abbrev n10 : Nat := 0xffffffffffffff
abbrev n11 : Nat := 0xfffffffffffffff
abbrev n12 : Nat := 16515072
abbrev n13 : Nat := 17452565520
abbrev n14 : Nat := 34905131040
abbrev n15 : Nat := 10117158
abbrev n16 : Nat := 35915267
abbrev n17 : Nat := 0xffffffffffffffffffffffff
abbrev n18 : Nat := 988286650
abbrev n19 : Nat := 1056964608
abbrev n20 : Nat := 2181570690
abbrev n21 : Nat := 4363141380
abbrev n22 : Nat := 8726282760
abbrev n23 : Nat := 0xfffffffffffffffffffffffff
abbrev n24 : Nat := 35915264
abbrev n25 : Nat := 570595843
abbrev n26 : Nat := 721596459
abbrev n27 : Nat := 1090785345
abbrev n28 : Nat := 570562563
abbrev n29 : Nat := 0xffffffff
abbrev n30 : Nat := 0x7fffffffffffff
abbrev n31 : Nat := 255652800
abbrev n32 : Nat := 0x20820820820820
abbrev n33 : Nat := 855846963
abbrev n34 : Nat := 34359738367
abbrev n35 : Nat := 4398046511103
abbrev n36 : Nat := 134217727
abbrev n37 : Nat := 15036055566
abbrev n38 : Nat := 0x820820820
abbrev n39 : Nat := 0x3fffffffffffff
abbrev n40 : Nat := 323749056
abbrev n41 : Nat := 4297380359
abbrev n42 : Nat := 33887232
abbrev n43 : Nat := 221512512
abbrev n44 : Nat := 788724719
abbrev n45 : Nat := 13110450
abbrev n46 : Nat := 443129856
abbrev n47 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev n48 : Nat := 2224725880
abbrev n49 : Nat := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev n50 : Nat := 4453103367
abbrev n51 : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffff
abbrev n52 : Nat := 0x820820820820820820820820
abbrev n53 : Nat := 100690391
abbrev n54 : Nat := 570560515
abbrev n55 : Nat := 4297064454
abbrev n56 : Nat := 42530245095
abbrev n57 : Nat := 40812150822
abbrev n58 : Nat := 42540466215
abbrev n59 : Nat := 357913920
abbrev n60 : Nat := 392000983
abbrev n61 : Nat := 101012487
abbrev n62 : Nat := 318768339
abbrev n63 : Nat := 2199023517699
abbrev n64 : Nat := 16110121935
abbrev n65 : Nat := 218157901
abbrev n66 : Nat := 26850100825
abbrev n67 : Nat := 103076352
abbrev n68 : Nat := 16361717775
abbrev n69 : Nat := 4397989895
abbrev n70 : Nat := 749731884
abbrev n71 : Nat := 251720655
abbrev n72 : Nat := 119304192
abbrev n73 : Nat := 100945920
abbrev n74 : Nat := 0x20820820820
abbrev n75 : Nat := 721599211
abbrev n76 : Nat := 570593283
abbrev n77 : Nat := 424157432
abbrev n78 : Nat := 0x3ffffffffffffffffffffffffffffffffffffff
abbrev n79 : Nat := 67645734912
abbrev n80 : Nat := 1167157362688
abbrev n81 : Nat := 0x48d4ce5d25d3
abbrev n82 : Nat := 4941152263
abbrev n83 : Nat := 38664142848
abbrev n84 : Nat := 42530404839
abbrev n85 : Nat := 4932655111
abbrev n86 : Nat := 0x3ffffffffffff
abbrev n87 : Nat := 274878164992
abbrev n88 : Nat := 550812778496
abbrev n89 : Nat := 137439216640
abbrev n90 : Nat := 2405186667731
abbrev n91 : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev n92 : Nat := 137472512000
abbrev n93 : Nat := 2886269141184
abbrev n94 : Nat := 137472770048
abbrev n95 : Nat := 2611524711104
abbrev n96 : Nat := 549756077056
abbrev n97 : Nat := 0xffffffffffffffffff
abbrev n98 : Nat := 0xfffffffffffffffffffffffffff
abbrev n99 : Nat := 2542622999113
abbrev n100 : Nat := 2267745092097
abbrev n101 : Nat := 2542625358994
abbrev n102 : Nat := 2817548878019
abbrev n103 : Nat := 281956013060291
abbrev n104 : Nat := 282230897247768
abbrev n105 : Nat := 282780697100483
abbrev n106 : Nat := 365037865402387
abbrev n107 : Nat := 282781217196194
abbrev n108 : Nat := 4393593407736
abbrev n109 : Nat := 0x1fffffffffffffffffff
abbrev n110 : Nat := 0x3ffffffffffffffff
abbrev n111 : Nat := 0x7416c364678778860974a30c80d60e3cf6d06d28d981a81c81e8df
abbrev n112 : Nat := 0x3c140248434548734840b40e410491553594
abbrev n113 : Nat := 0x74164344460760834974a30c68d68f6506926d975a6db
abbrev n114 : Nat := 0x3c13823433047c784878980a38d38e3cf6536d46156966d969a81f820861
abbrev n115 : Nat := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev av0 : List Nat := [1125968626319423,563087392378816,n87,2252349586014208,2252900382277632,565216622411776,2256198950981697,1134698181435522,580546502607108,1161093005214216,70386196743184,140772393486368]
abbrev av1 : List Nat := [33619983,131312,67374848,67694592,68161809,35660322,4211780,41977992]
abbrev av2 : List Nat := [63,4032,258048,n12,n19,n79,69810262081,139620524162,279241048324,1116964193296,2233928386592]
abbrev av3 : List Nat := [4466765987903,4535485468608,274894422016,n88,n80,4399137296449,n20,n21,n22,n13,n14]
abbrev av4 : List Nat := [68719476799,137438957504,n87,549772328960,n80,n27,n20,n21,n22,n13,n14]
abbrev av5 : List Nat := [68719480768,137439211520,274894422016,n88,n80,n27,n20,n21,n22,n13,n14]
abbrev av6 : List Nat := [63,4032,258048,n12,n19,n79,69810262081,139620524162,279241048324,558482096648,1116964193296]
abbrev av7 : List Nat := [68719476799,137438957504,n87,n88,n80,n27,n20,n21,n22,n13,n14]
abbrev av8 : List Nat := [68719476799,137439211520,274894422016,n88,n80,n27,n20,n21,n22,n13,n14]
abbrev av9 : List Nat := [63,4032,258048,n12,n19,n79,69810262081,139620524162,279241048324,558482096648,1134416758816]
abbrev av10 : List Nat := [63,4032,258048,n12,n19,n79,70901047426,141802094852,283604189704,567208379408,1134416758816]
abbrev av11 : List Nat := [68719476799,137438957504,n87,549772328960,1100568592384,n27,n20,n21,n22,n13,n14]
abbrev av12 : List Nat := [65551,131312,265984,4369,8738,17476,34952]
abbrev av13 : List Nat := [65551,134912,323584,4369,8738,17476,34952]
abbrev av14 : List Nat := [4103,8248,16832,36352,585,1170,2340]
abbrev av15 : List Nat := [1073741855,2147484640,4294999040,8590950400,17212375040,35399925760,68754113569,137508227138,275016454276,550032908552,1100065817104]
abbrev av16 : List Nat := [15,240,3840,61440,69905,139810,279620]
abbrev av17 : List Nat := [983048,61444,3842,559232,279616,139808,69904]
abbrev av18 : List Nat := [1073741887,2147487680,4295225344,8606449664,17043521,34087042,68174084,136348168,272696336,545392672]
abbrev av19 : List Nat := [4111,12032,273,546,1092,2184]
abbrev av20 : List Nat := [519,1472,73,146,292]
abbrev av21 : List Nat := [7,56,448,3584,4681,9362]
abbrev av22 : List Nat := [15,240,3840,4369,8738,17476]
abbrev av23 : List Nat := [4103,8248,16832,585,1170,2340]
abbrev av24 : List Nat := [1114127,1179888,323584,1052945,8738,17476,34952]
abbrev av25 : List Nat := [1052679,8248,16832,1084928,66121,132242,1313060]
abbrev av26 : List Nat := [519,1080,2496,4169,8338,16676]
abbrev av27 : List Nat := [519,1080,73,146,292]
abbrev av28 : List Nat := [15,240,3840,61440,74274,148548,297096]
abbrev av29 : List Nat := [4103,8640,19968,585,1170,2340]
abbrev av30 : List Nat := [7,56,73,146,292]
abbrev av31 : List Nat := [1048591,2097392,4198144,8450048,17760256,33624337,67248674,134497348,268994696]
abbrev av32 : List Nat := [4111,8432,273,546,1092,2184]
abbrev av33 : List Nat := [63,4032,258048,n12,n19,n79,n27,n20,n22,n13,n14]
abbrev av34 : List Nat := [32775,65592,131520,265728,552960,1053257,2106514,4213028]
abbrev av35 : List Nat := [1052687,8432,20224,33041,1114658,132164,1312904]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma za : V 460062747 35913731 (inpA 4087) 7 :=
  prove_submatASV (Q:=n0) (target:=35913731) (ngoal:=424149016) (m60:=n2) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma zb : V 37581109475 137219 (inpA 2047) 7 := trC 0x3013021847857066c764860c58d54e4d24d37146168d78da8dc7dd7df za (by decide +kernel)
lemma zc : V 37581109475 137219 (inpA 2015) 7 :=
  fun h => zb (build_subset h (by decide +kernel))
lemma zd : V 38168168675 570427395 (inpA 2047) 7 := trC 0x6411c47c57066c758854c7537148d779d79e za (by decide +kernel)
lemma ze : V 38168168675 570427395 (inpA 2015) 7 :=
  fun h => zd (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zf : V 38168309795 n54 (inpA 2015) 7 :=
  prove_submatASV (Q:=n0) (target:=n54) (ngoal:=37597749280) (m60:=n4) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zg : V 38168312035 n28 (inpA 2015) 9 :=
  prove_submatASV (Q:=n0) (target:=n28) (ngoal:=37597749472) (m60:=n10) (guard:=0x20820) (binit:=0x21861) (lanes:=[(37581109475,8),(38168168675,8),(38168309795,8)]) (by decide +kernel) (bc zc (bc ze (bc zf ball_nil))) (by decide +kernel)
lemma zh : V 38177343715 579078147 (inpA 2015) 9 := trC n81 zg (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zi : V 6555225 2360833 (inpA 4093) 6 :=
  prove_submatASV (Q:=n0) (target:=2360833) (ngoal:=4194392) (m60:=0xfffff) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma zj : V 2884299 2359811 (inpA 3583) 6 := trC 0x415824c41c54c728854a54b593554596 zi (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zk : V 4981971 263171 (inpA 4093) 6 :=
  prove_submatASV (Q:=n0) (target:=263171) (ngoal:=4718800) (m60:=0xfffff) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma zl : V 13958644557 4294967813 (inpA 3583) 6 := trC 0x818025834c42054c784848928a59379479785f861 zk (by decide +kernel)
lemma zm : V n37 n55 (inpA 3583) 6 := trC 0x8180258348450548784854b8137d45558567d7820861 zk (by decide +kernel)
lemma zn : V 3408717 2359813 (inpA 3583) 6 := trC 0x8158350420550728954a54b593555596 zi (by decide +kernel)
lemma zo : V 15032386446 4294967814 (inpA 3583) 6 := trC 0x818025834c42054c784848928a8137d4857 zk (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zp : V 16110060495 4297327111 (inpA 3583) 9 :=
  prove_submatASV (Q:=n0) (target:=4297327111) (ngoal:=11812733384) (m60:=n1) (guard:=n5) (binit:=0x228a28a2) (lanes:=[(2884299,7),(13958644557,7),(n37,7),(3408717,7),(15032386446,7)]) (by decide +kernel) (bc zj (bc zl (bc zm (bc zn (bc zo ball_nil))))) (by decide +kernel)
lemma zq : V 41886157287 4303620103 (inpA 2047) 9 := trC 0x1448462ca54c5d68e2 zp (by decide +kernel)
lemma zr : V 41886157287 4303620103 (inpA 2015) 9 :=
  fun h => zq (build_subset h (by decide +kernel))
lemma zs : V 158118 149510 (inpA 2047) 6 := trC 0x415825433441c548648728824944a2cb48c48e48f592553 zi (by decide +kernel)
lemma zt : V 40802191782 4294969350 (inpA 2047) 6 := trC 0x818025832054c64c78c84892cb8137d48d7 zk (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zu : V 721599168 570595840 (inpA 4079) 7 :=
  prove_submatASV (Q:=n0) (target:=570595840) (ngoal:=151003328) (m60:=n2) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma zv : V 39728601445 4295120901 (inpA 2047) 7 := trC n111 zu (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zw : V 41876093415 4295120903 (inpA 2047) 9 :=
  prove_submatASV (Q:=n0) (target:=4295120903) (ngoal:=37580972512) (m60:=n6) (guard:=0x820820) (binit:=0x8618a2) (lanes:=[(158118,7),(40802191782,7),(37581109475,8),(39728601445,8)]) (by decide +kernel) (bc zs (bc zt (bc zb (bc zv ball_nil)))) (by decide +kernel)
lemma zx : V n56 4932503559 (inpA 2047) 9 := trC 0x411c764d60e68f75275969a75b7df zw (by decide +kernel)
lemma zy : V n56 4932503559 (inpA 2015) 9 :=
  fun h => zx (build_subset h (by decide +kernel))
lemma zz : V n57 4303355910 (inpA 2047) 6 := trC 0x818025835054864878c85cb8137d45d57d78d88208e1 zk (by decide +kernel)
lemma zA : V n57 4303355910 (inpA 2015) 6 :=
  fun h => zz (build_subset h (by decide +kernel))
lemma zB : V 38177341475 579076099 (inpA 2015) 7 := trC n81 zf (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zC : V 587348195 n28 (inpA 4093) 7 :=
  prove_submatASV (Q:=n0) (target:=n28) (ngoal:=16785632) (m60:=n2) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma zD : V 40358903845 4907597829 (inpA 4063) 7 := trC 0x4815c26435067878c880c48d50e65265365875a81b81e8df8e1 zC (by decide +kernel)
lemma zE : V 40358903845 4907597829 (inpA 2015) 7 :=
  fun h => zD (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zF : V n58 n82 (inpA 2015) 9 :=
  prove_submatASV (Q:=n0) (target:=n82) (ngoal:=37599313952) (m60:=n1) (guard:=0x20820) (binit:=0x21862) (lanes:=[(n57,7),(38177341475,8),(40358903845,8)]) (by decide +kernel) (bc zA (bc zB (bc zE ball_nil))) (by decide +kernel)
lemma zG : V 39728449893 4294969349 (inpA 2047) 6 := trC 0x818025832054c64c78c84892cb5937947978df8e1 zk (by decide +kernel)
lemma zH : V 39728449893 4294969349 (inpA 2015) 6 :=
  fun h => zG (build_subset h (by decide +kernel))
lemma zI : V 39738149184 4303620096 (inpA 4063) 6 := trC 0x5c14825058c778858980b4cc4d38d481579881f8e1 zk (by decide +kernel)
lemma zJ : V 39738149184 4303620096 (inpA 2015) 6 :=
  fun h => zI (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zK : V 40358906213 4907599877 (inpA 2015) 9 :=
  prove_submatASV (Q:=n0) (target:=4907599877) (ngoal:=35451306336) (m60:=n10) (guard:=0x20820) (binit:=0x22862) (lanes:=[(39728449893,7),(40358903845,8),(39738149184,7)]) (by decide +kernel) (bc zH (bc zE (bc zJ ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zL : V 585 513 (inpA 4093) 3 :=
  prove_submatASV (Q:=n0) (target:=513) (ngoal:=72) (m60:=0xf) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma zM : V 38654707968 4294969344 (inpA 2047) 3 := trC 0x8012048c72492ca8cc8e1 zL (by decide +kernel)
lemma zN : V 38654707968 4294969344 (inpA 2015) 3 :=
  fun h => zM (build_subset h (by decide +kernel))
lemma zO : V n83 4303355904 (inpA 2047) 3 := trC 0x8015048c75ca5d58d88e1 zL (by decide +kernel)
lemma zP : V n83 4303355904 (inpA 2015) 3 :=
  fun h => zO (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zQ : V 40358906176 4907599872 (inpA 2015) 8 :=
  prove_submatASV (Q:=n0) (target:=4907599872) (ngoal:=35451306304) (m60:=n4) (guard:=0x820) (binit:=0x924) (lanes:=[(38654707968,4),(n83,4)]) (by decide +kernel) (bc zN (bc zP ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zR : V 42540468672 4941154304 (inpA 2015) 9 :=
  prove_submatASV (Q:=n0) (target:=4941154304) (ngoal:=37599314368) (m60:=n1) (guard:=0x20) (binit:=0x20) (lanes:=[(40358906176,9)]) (by decide +kernel) (bc zQ ball_nil) (by decide +kernel)
lemma zS : V 37590141155 8652803 (inpA 2047) 7 := trC 0x4814821847857066c764860c5d37146168d78d87198da8dc7dd7df za (by decide +kernel)
lemma zT : V 37590141155 8652803 (inpA 2015) 7 :=
  fun h => zS (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zU : V 42540468711 4941154311 (inpA 2015) 11 :=
  prove_submatASV (Q:=n0) (target:=4941154311) (ngoal:=37599314400) (m60:=n23) (guard:=0x820820820820) (binit:=0x8e4861861861) (lanes:=[(38177343715,10),(41886157287,10),(n56,10),(n58,10),(40358906213,10),(42540468672,10),(n57,7),(37590141155,8)]) (by decide +kernel) (bc zh (bc zr (bc zy (bc zF (bc zK (bc zR (bc zA (bc zT ball_nil)))))))) (by decide +kernel)
lemma zV : root 2015 :=
  killP (Ms:=42540468711) (Ks:=11) (by decide +kernel) zU
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zW : V 587345955 n54 (inpA 2031) 7 :=
  prove_submatASV (Q:=n0) (target:=n54) (ngoal:=16785440) (m60:=0x3ffff) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma zX : V 630456357 612630533 (inpA 2031) 7 := trC 0x8264348d50e5d25d369a zW (by decide +kernel)
lemma zY : V 596377635 579076099 (inpA 2031) 7 := trC n81 zW (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zZ : V 630607909 612782085 (inpA 2031) 8 :=
  prove_submatASV (Q:=n0) (target:=612782085) (ngoal:=17825824) (m60:=0x7ffffff) (guard:=0x20) (binit:=0x20) (lanes:=[(630456357,8)]) (by decide +kernel) (bc zX ball_nil) (by decide +kernel)
lemma z0 : V 654471207 637685767 (inpA 2031) 8 := trC 0x5c230360650e6925d3658 zZ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1 : V 6657625 2463233 (inpA 4031) 7 :=
  prove_submatASV (Q:=n0) (target:=2463233) (ngoal:=4194392) (m60:=n29) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z2 : V 647651366 646070278 (inpA 2047) 7 := trC 0x5c15825435044c548648754a58b74d40e3cf690651752753594555696657758 z1 (by decide +kernel)
lemma z3 : V 647651366 646070278 (inpA 2031) 7 :=
  fun h => z2 (build_subset h (by decide +kernel))
lemma z4 : V 664694784 646336512 (inpA 4079) 7 := trC 0x6413444c560730a48b74d58e54f4505d15d26935d469569775875a z1 (by decide +kernel)
lemma z5 : V 664694784 646336512 (inpA 2031) 7 :=
  fun h => z4 (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z6 : V 664694823 646336519 (inpA 2031) 10 :=
  prove_submatASV (Q:=n0) (target:=646336519) (ngoal:=18358304) (m60:=n30) (guard:=n5) (binit:=0x228a18a2) (lanes:=[(630456357,8),(596377635,8),(654471207,9),(647651366,8),(664694784,8)]) (by decide +kernel) (bc zX (bc zY (bc z0 (bc z3 (bc z5 ball_nil))))) (by decide +kernel)
lemma z7 : root 2031 :=
  killP (Ms:=664694823) (Ks:=10) (by decide +kernel) z6
lemma z8 : V 596377635 579076099 (inpA 2039) 7 := trC 0x4164d60e75275361465875a zW (by decide +kernel)
lemma z9 : V 630456357 612630533 (inpA 2039) 7 := trC 0x8108264368d60e75275361569875a75b zW (by decide +kernel)
lemma zaa : V 553648161 536870913 (inpA 4079) 3 := trC 0x14424660774a zL (by decide +kernel)
lemma zab : V 553648161 536870913 (inpA 2031) 3 :=
  fun h => zaa (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zac : V 6555200 2360832 (inpA 4093) 4 :=
  prove_submatASV (Q:=n0) (target:=2360832) (ngoal:=4194368) (m60:=0xff) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma zad : V 39258687744 4898949120 (inpA 2047) 4 := trC 0x8c758974a2cb54c81369681b81e zac (by decide +kernel)
lemma zae : V 39258687744 4898949120 (inpA 2031) 4 :=
  fun h => zad (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zaf : V 40349206885 4898949125 (inpA 2031) 8 :=
  prove_submatASV (Q:=n0) (target:=4898949125) (ngoal:=35450257760) (m60:=n4) (guard:=0x820) (binit:=0x8e4) (lanes:=[(553648161,4),(39258687744,5)]) (by decide +kernel) (bc zab (bc zae ball_nil)) (by decide +kernel)
lemma zag : V 42540466176 4941152256 (inpA 2039) 8 := trC 0x80168350678760948c6147957988d969a75b79e7df820 zaf (by decide +kernel)
lemma zah : V n15 8536070 (inpA 2047) 6 := trC 0x415825433444c548648744a5cb5ce44f4925535d55d7 zi (by decide +kernel)
lemma zai : V n15 8536070 (inpA 2039) 6 :=
  fun h => zah (build_subset h (by decide +kernel))
lemma zaj : V n83 4303355904 (inpA 2039) 3 :=
  fun h => zO (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zak : V 40812306470 4303503366 (inpA 2039) 8 :=
  prove_submatASV (Q:=n0) (target:=4303503366) (ngoal:=36508803104) (m60:=n4) (guard:=0x820) (binit:=0x921) (lanes:=[(n15,7),(n83,4)]) (by decide +kernel) (bc zai (bc zaj ball_nil)) (by decide +kernel)
lemma zal : V 41886154791 4303618055 (inpA 2039) 8 := trC 0x44180250678e44f4928d4 zak (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zam : V n58 n82 (inpA 2039) 10 :=
  prove_submatASV (Q:=n0) (target:=n82) (ngoal:=37599313952) (m60:=n1) (guard:=0x820820) (binit:=0x8618a2) (lanes:=[(596377635,8),(630456357,8),(42540466176,9),(41886154791,9)]) (by decide +kernel) (bc z8 (bc z9 (bc zag (bc zal ball_nil)))) (by decide +kernel)
lemma zan : root 2039 :=
  killP (Ms:=n58) (Ks:=10) (by decide +kernel) zam
lemma zao : V 587345955 n54 (inpA 2043) 7 := trC 0x4164d60e752 zW (by decide +kernel)
lemma zap : V 587345920 570560512 (inpA 4079) 4 := trC 0x60774a64b58d54e49259359665975a zac (by decide +kernel)
lemma zaq : V 587345920 570560512 (inpA 2031) 4 :=
  fun h => zap (build_subset h (by decide +kernel))
lemma zar : V 704645760 570427904 (inpA 4079) 4 := trC 0x6c758874a64b54c75375a75c zac (by decide +kernel)
lemma zas : V 704645760 570427904 (inpA 2031) 4 :=
  fun h => zar (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zat : V 721599168 570595840 (inpA 2031) 8 :=
  prove_submatASV (Q:=n0) (target:=570595840) (ngoal:=151003328) (m60:=n2) (guard:=0x820) (binit:=0x8e3) (lanes:=[(587345920,5),(704645760,5)]) (by decide +kernel) (bc zaq (bc zas ball_nil)) (by decide +kernel)
lemma zau : V 39728601445 4295120901 (inpA 2043) 8 := trC n111 zat (by decide +kernel)
lemma zav : V 40802347430 4295116806 (inpA 2043) 8 := trC 0x417821c774868e60f7526997df zaf (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zaw : V 654473664 637687808 (inpA 2031) 7 :=
  prove_submatASV (Q:=n0) (target:=637687808) (ngoal:=16785856) (m60:=n2) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma zax : V 40349358400 4899100672 (inpA 2043) 7 := trC 0x78778860930c80d60e68f6928d981a75b81f8e1 zaw (by decide +kernel)
lemma zay : V 145635 137219 (inpA 2047) 6 := trC 0x415823441c554654748844a2cb44d48e492593596 zi (by decide +kernel)
lemma zaz : V 145635 137219 (inpA 2043) 6 :=
  fun h => zay (build_subset h (by decide +kernel))
lemma zaA : V 620910949 604133381 (inpA 2047) 7 := trC 0x2c158320418554654748958a2cb40c44d3cf451753696617 z1 (by decide +kernel)
lemma zaB : V 620910949 604133381 (inpA 2043) 7 :=
  fun h => zaA (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zaC : V n84 n85 (inpA 2043) 11 :=
  prove_submatASV (Q:=n0) (target:=n85) (ngoal:=37597749728) (m60:=n3) (guard:=n38) (binit:=0x8e48e28a3) (lanes:=[(587345955,8),(39728601445,9),(40802347430,9),(40349358400,8),(145635,7),(620910949,8)]) (by decide +kernel) (bc zao (bc zau (bc zav (bc zax (bc zaz (bc zaB ball_nil)))))) (by decide +kernel)
lemma zaD : root 2043 :=
  killP (Ms:=n84) (Ks:=11) (by decide +kernel) zaC
lemma zaE : V 145635 137219 (inpA 2045) 6 :=
  fun h => zay (build_subset h (by decide +kernel))
lemma zaF : V 587204835 570427395 (inpA 2047) 6 := trC 0x58260418554654748874a2cb593656759 zi (by decide +kernel)
lemma zaG : V 587204835 570427395 (inpA 2045) 6 :=
  fun h => zaF (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zaH : V 587348195 n28 (inpA 2045) 8 :=
  prove_submatASV (Q:=n0) (target:=n28) (ngoal:=16785632) (m60:=n2) (guard:=0x820) (binit:=0x861) (lanes:=[(145635,7),(587204835,7)]) (by decide +kernel) (bc zaE (bc zaG ball_nil)) (by decide +kernel)
lemma zaI : V 596379875 579078147 (inpA 2045) 8 := trC n81 zaH (by decide +kernel)
lemma zaJ : V 596377600 579076096 (inpA 4079) 4 := trC 0x60774a64b5945d665975a zac (by decide +kernel)
lemma zaK : V 596377600 579076096 (inpA 2031) 4 :=
  fun h => zaJ (build_subset h (by decide +kernel))
lemma zaL : V 838864000 570428416 (inpA 4079) 4 := trC 0x70758874a64b54c65375d zac (by decide +kernel)
lemma zaM : V 838864000 570428416 (inpA 2031) 4 :=
  fun h => zaL (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zaN : V 869010624 579079168 (inpA 2031) 8 :=
  prove_submatASV (Q:=n0) (target:=579079168) (ngoal:=289931456) (m60:=n4) (guard:=0x820) (binit:=0x8e3) (lanes:=[(596377600,5),(838864000,5)]) (by decide +kernel) (bc zaK (bc zaM ball_nil)) (by decide +kernel)
lemma zaO : V 869010624 579079168 (inpA 2045) 8 := trC 0x4c758848b5cc653714617758 zaN (by decide +kernel)
lemma zaP : V 12848241 8653825 (inpA 4093) 6 := trC 0x1445462ca5d6 zi (by decide +kernel)
lemma zaQ : V 12848241 8653825 (inpA 2045) 6 :=
  fun h => zaP (build_subset h (by decide +kernel))
lemma zaR : V 838864050 570428418 (inpA 4093) 6 := trC 0x415821445461c74882ca65375671775d zi (by decide +kernel)
lemma zaS : V 838864050 570428418 (inpA 2045) 6 :=
  fun h => zaR (build_subset h (by decide +kernel))
lemma zaT : V 2210 2050 (inpA 4093) 3 := trC 0x412421441861c72ca zL (by decide +kernel)
lemma zaU : V 2210 2050 (inpA 2045) 3 :=
  fun h => zaT (build_subset h (by decide +kernel))
lemma zaV : V 2145 2049 (inpA 4093) 3 := trC 0x1442462ca zL (by decide +kernel)
lemma zaW : V 2145 2049 (inpA 2045) 3 :=
  fun h => zaV (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zaX : V 869010675 579079171 (inpA 2045) 10 :=
  prove_submatASV (Q:=n0) (target:=579079171) (ngoal:=289931504) (m60:=n6) (guard:=n38) (binit:=0x9a68e3861) (lanes:=[(596379875,9),(869010624,9),(12848241,7),(838864050,7),(2210,4),(2145,4)]) (by decide +kernel) (bc zaI (bc zaO (bc zaQ (bc zaS (bc zaU (bc zaW ball_nil)))))) (by decide +kernel)
lemma zaY : root 2045 :=
  killP (Ms:=869010675) (Ks:=10) (by decide +kernel) zaX
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zaZ : V 145635 137219 (inpA 2046) 7 :=
  prove_submatASV (Q:=n0) (target:=137219) (ngoal:=8416) (m60:=0xfffff) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma za0 : V 9701733 8652805 (inpA 2046) 7 := trC 0x8244320834948d50e5d2 zaZ (by decide +kernel)
lemma za1 : V n15 8536070 (inpA 2046) 7 := trC 0x813035074c85cc38d5cf zaZ (by decide +kernel)
lemma za2 : V 158118 149510 (inpA 2046) 7 := trC 0x8130320738d zaZ (by decide +kernel)
lemma za3 : V 9177315 8652803 (inpA 2046) 7 := trC n81 zaZ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma za4 : V 10385895 8804359 (inpA 2046) 10 :=
  prove_submatASV (Q:=n0) (target:=8804359) (ngoal:=1581536) (m60:=n1) (guard:=0x820820) (binit:=0x8a28a2) (lanes:=[(9701733,8),(n15,8),(158118,8),(9177315,8)]) (by decide +kernel) (bc za0 (bc za1 (bc za2 (bc za3 ball_nil)))) (by decide +kernel)
lemma za5 : root 2046 :=
  killP (Ms:=10385895) (Ks:=10) (by decide +kernel) za4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma za6 : V 511 427 [7,56,73,146] 7 :=
  checkBare (p:=0x3ffff) (by decide) (by decide +kernel)
lemma za7 : V 2611340271654 2336462356486 av6 7 := trC 0x8108e0850920863849879a6988a49 za6 (by decide +kernel)
lemma za8 : V 2542630338597 2473909813253 av6 7 := packProof za6 (by decide +kernel)
lemma za9 : V 2405768888355 2268313157635 av6 7 := trC 0x4114315914515e644947965948a49 za6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zba : V 511 84 [7,56,73,146] 7 :=
  checkBare (p:=0x3ffff) (by decide) (by decide +kernel)
lemma zbb : V 2582349089088 73014446080 av6 7 := packProof zba (by decide +kernel)
lemma zbc : V 2652142307712 141733922816 av6 7 := packProof zba (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zbd : V 511 236 [7,56,73,146] 7 :=
  checkBare (p:=0xfffff) (by decide) (by decide +kernel)
lemma zbe : V 2542630340928 343606036480 av6 7 := packProof zbd (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zbf : V 511 169 [7,56,73,292] 7 :=
  checkBare (p:=0xfffff) (by decide) (by decide +kernel)
lemma zbg : V 2582349086757 2203318222853 av6 7 := trC 0x80180680582480281f8038049879a59899aa988 zbf (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zbh : V 4095 1452 [7,56,448,585,1170] 8 :=
  checkBare (p:=n4) (by decide) (by decide +kernel)
lemma zbi : V 2543251097920 275490539520 av6 8 := packProof zbh (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zbj : V 4095 3756 av27 8 :=
  checkBare (p:=n2) (by decide) (by decide +kernel)
lemma zbk : V 2582349089125 2546915608581 av6 8 := trC 0x7817837867897857a47877828042c82e52ca2e72cb2ea zbj (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zbl : V 32767 2915 av21 8 :=
  checkBare (p:=n10) (by decide) (by decide +kernel)
lemma zbm : V 768955 39299 av16 8 := packProof zbl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zbn : V 32767 3043 av21 8 :=
  checkBare (p:=n10) (by decide) (by decide +kernel)
lemma zbo : V 908765 40325 av16 8 := packProof zbn (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zbp : V 32767 2467 av21 8 :=
  checkBare (p:=n39) (by decide) (by decide +kernel)
lemma zbq : V 978670 35974 av16 8 := packProof zbp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zbr : V 1048575 40327 av16 10 :=
  prove_submatASV (Q:=40327) (target:=40327) (ngoal:=1008248) (m60:=n3)
    (guard:=0x20820) (binit:=0x21861) (lanes:=[(768955,9),(908765,9),(978670,9)])
    (by decide +kernel) (bc zbm (bc zbo (bc zbq ball_nil))) (by decide +kernel)
lemma zbs : V 2680069978599 8804359 av6 10 := packProof zbr (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zbt : root 2047 :=
  extension 2047 6 av6 (extendInputs 2047 av6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2611340271654,2336462356486,7),(2542630338597,2473909813253,7),(2405768888355,2268313157635,7),(2582349089088,73014446080,7),(2652142307712,141733922816,7),(2542630340928,343606036480,7),(2582349086757,2203318222853,7),(2543251097920,275490539520,8),(2582349089125,2546915608581,8),(2680069978599,8804359,10)]) (by decide +kernel) (bc za7 (bc za8 (bc za9 (bc zbb (bc zbc (bc zbe (bc zbg (bc zbi (bc zbk (bc zbs ball_nil)))))))))))
lemma zbu : V 56784 16768 av22 7 := trC 0x18118b18418f10210c1061101091c31cd zba (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zbv : V 511 163 [7,56,73,146] 6 :=
  checkBare (p:=0xfffff) (by decide) (by decide +kernel)
lemma zbw : V 57582 16518 av22 6 := packProof zbv (by decide +kernel)
abbrev pz8064 : Nat × Nat × Nat × Nat × Nat × Nat × Nat := (0xf0f0000000e0ee0000004ff0000000dd00000000aaaa00000000aa0000000099000000dd900000000bbb000000bbb00000000990000000c0c00000000990000000ff0f000000fff0000000d0dd000000d0dd000000d0dd000000e0ee0000005500,0x50000000005000000000500000000040000000005000000000300000000030000000005000000000600000000040000000003000000000300000000030000000005000000000700000000060000000006000000000600000000060000000003,0xf0000000000e00000000f00000000d0000000000a000000000220000000011000000009000000000b000000000b0000000011000000000c00000000090000000000f0000000ff0000000000d000000000d0000001011000000000e0000000500,0x505000000000e0000000011000000011000000000a0000000000a000000000900000000d0000000001110000001110000000090000000040400000000110000000110100000011100000001011000000101100000010d100000000e00000004400,0x606000000040440000000f0000000055000000000a0a0000000000000000000000000011100000000b220000002b200000000000000000000000000000000000002f020000002f2000000090990000004044000000404400000020220000000000,0x90900000008088000000466000000000000000002222000000000000000000000000004d000000000bb000000000000000000000000000000000000000000000006f060000004440000000d00d000000d00d000000404d00000040440000000000,0xa0aa0000000000)
def zbx : TreeB := unpackTree 40 20 (pz8064.1) (pz8064.2.1) (pz8064.2.2.1) (pz8064.2.2.2.1) (pz8064.2.2.2.2.1) (pz8064.2.2.2.2.2.1) (pz8064.2.2.2.2.2.2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zby : V 65535 16775 av22 10 :=
  prove_submatASVX (f:=speedB zbx (packed5 (laneMarks 40 20) (pz8064.1) (pz8064.2.2.1) (pz8064.2.2.2.1) (pz8064.2.2.2.2.1) (pz8064.2.2.2.2.2.1) (pz8064.2.2.2.2.2.2) (pz8064.2.1))) (speedPick _ (by decide +kernel)) (Q:=16775) (target:=16775) (ngoal:=48760) (m60:=n11)
    (guard:=0x820) (binit:=0x8e2) (lanes:=[(56784,8),(57582,7)])
    (by decide +kernel) (bc zbu (bc zbw ball_nil)) (by decide +kernel)
lemma zbz : V 24702092759 4295230471 (inpA 3039) 10 := packProof zby (by decide +kernel)
lemma zbA : root 3039 := killP (Ms:=24702092759) (Ks:=10) (by decide +kernel) zbz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zbB : V 22554084672 4295230464 (inpA 3039) 7 :=
  prove_submatASV (Q:=n0) (target:=4295230464) (ngoal:=18258854208) (m60:=0x3ffff) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma zbC : V n40 33817600 (inpA 3055) 7 := trC 0x88888981481579981a89d zbB (by decide +kernel)
lemma zbD : V 369190272 100746240 (inpA 3055) 7 := trC 0x68164270620744930b30c38d45171a71b zaZ (by decide +kernel)
lemma zbE : V 357827904 67372032 (inpA 3055) 7 := trC 0x89981b79d89f zbB (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zbF : V 392000960 101012480 (inpA 3055) 10 :=
  prove_submatASV (Q:=n0) (target:=101012480) (ngoal:=290988480) (m60:=n1) (guard:=0x20820) (binit:=0x228a2) (lanes:=[(n40,8),(369190272,8),(357827904,8)]) (by decide +kernel) (bc zbC (bc zbD (bc zbE ball_nil))) (by decide +kernel)
lemma zbG : root 3055 :=
  killP (Ms:=392000960) (Ks:=10) (by decide +kernel) zbF
lemma zbH : V n40 33817600 (inpA 3063) 7 := trC 0x1c788888965381461571779979a89d81f zbB (by decide +kernel)
lemma zbI : V 301991040 33555456 (inpA 3071) 3 := trC 0x6411c470724828a70b71a zL (by decide +kernel)
lemma zbJ : V 301991040 33555456 (inpA 3055) 3 :=
  fun h => zbI (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zbK : V 855641331 570428419 (inpA 3055) 8 :=
  prove_submatASV (Q:=n0) (target:=570428419) (ngoal:=285212912) (m60:=n4) (guard:=0x20) (binit:=0x24) (lanes:=[(301991040,4)]) (by decide +kernel) (bc zbJ ball_nil) (by decide +kernel)
lemma zbL : V 7604061 2360837 (inpA 3063) 8 := trC 0x8108274370470620720864960a60c61365571675765975d zbK (by decide +kernel)
lemma zbM : V 494141469 69468165 (inpA 4087) 7 := trC 0x8264351469a za (by decide +kernel)
lemma zbN : V 494141469 69468165 (inpA 3063) 7 :=
  fun h => zbM (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zbO : V 4981971 263171 (inpA 4095) 5 :=
  prove_submatASV (Q:=n0) (target:=263171) (ngoal:=4718800) (m60:=0xfffff) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma zbP : V 6922266 2195458 (inpA 4095) 5 := trC n112 zbO (by decide +kernel)
lemma zbQ : V 6922266 2195458 (inpA 3063) 5 :=
  fun h => zbP (build_subset h (by decide +kernel))
lemma zbR : V 323825664 33886208 (inpA 4095) 5 := trC 0x30140234560770864b64d70e61159471971a zbO (by decide +kernel)
lemma zbS : V 323825664 33886208 (inpA 3063) 5 :=
  fun h => zbR (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zbT : V 528347167 103141383 (inpA 3063) 10 :=
  prove_submatASV (Q:=n0) (target:=103141383) (ngoal:=425205784) (m60:=n3) (guard:=0x20820) (binit:=0x24922) (lanes:=[(494141469,8),(6922266,6),(323825664,6)]) (by decide +kernel) (bc zbN (bc zbQ (bc zbS ball_nil))) (by decide +kernel)
lemma zbU : V 374957440 100746240 (inpA 3071) 7 := trC 0x3816822045056c860954b48e50f611613714695 za (by decide +kernel)
lemma zbV : V 374957440 100746240 (inpA 3063) 7 :=
  fun h => zbU (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zbW : V 528349151 103142919 (inpA 3063) 12 :=
  prove_submatASV (Q:=n0) (target:=103142919) (ngoal:=425206232) (m60:=0xfffffffffffffffffffffffffffffffffffffff) (guard:=0x820820) (binit:=0x9218e4) (lanes:=[(n40,8),(7604061,9),(528347167,11),(374957440,8)]) (by decide +kernel) (bc zbH (bc zbL (bc zbT (bc zbV ball_nil)))) (by decide +kernel)
lemma zbX : root 3063 :=
  killP (Ms:=528349151) (Ks:=12) (by decide +kernel) zbW
lemma zbY : V 5059795 332803 (inpA 3067) 8 := trC 0x418c28c38058061c778878974b74c68d60e7517938148d781f zaf (by decide +kernel)
lemma zbZ : V 352408917 67195909 (inpA 3067) 8 := trC 0x7416c364560760844974a3cb30c68d44e44f6d06917196da75b zat (by decide +kernel)
lemma zb0 : V 8912930 8388610 (inpA 4087) 3 := trC 0x412421441864c75ca zL (by decide +kernel)
lemma zb1 : V 8912930 8388610 (inpA 2039) 3 :=
  fun h => zb0 (build_subset h (by decide +kernel))
lemma zb2 : V 9437220 8388612 (inpA 4087) 3 := trC 0x812431441865075ca zL (by decide +kernel)
lemma zb3 : V 9437220 8388612 (inpA 2039) 3 :=
  fun h => zb2 (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zb4 : V 14377014 8601606 (inpA 2039) 8 :=
  prove_submatASV (Q:=n0) (target:=8601606) (ngoal:=5775408) (m60:=n4) (guard:=0x820) (binit:=0x924) (lanes:=[(8912930,4),(9437220,4)]) (by decide +kernel) (bc zb1 (bc zb3 ball_nil)) (by decide +kernel)
lemma zb5 : V 323825683 33886211 (inpA 3067) 8 := trC 0x5c16426434c534650d60e5cf49151251371471571871971a zb4 (by decide +kernel)
lemma zb6 : V n59 67458048 (inpA 3067) 8 := trC 0x50720874968b38c64d5cf4d15145d561765869a75b zaN (by decide +kernel)
lemma zb7 : V 369190272 100746240 (inpA 3071) 6 := trC 0x6413441c570758854940a48e40f71169371671771a zi (by decide +kernel)
lemma zb8 : V 369190272 100746240 (inpA 3067) 6 :=
  fun h => zb7 (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zb9 : V n60 n61 (inpA 3067) 11 :=
  prove_submatASV (Q:=n0) (target:=n61) (ngoal:=290988496) (m60:=n23) (guard:=n5) (binit:=0x248a28a2) (lanes:=[(5059795,9),(352408917,9),(323825683,9),(n59,9),(369190272,7)]) (by decide +kernel) (bc zbY (bc zbZ (bc zb5 (bc zb6 (bc zb8 ball_nil))))) (by decide +kernel)
lemma zca : root 3067 :=
  killP (Ms:=n60) (Ks:=11) (by decide +kernel) zb9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zcb : V n57 4303355910 (inpA 2039) 7 :=
  prove_submatASV (Q:=n0) (target:=4303355910) (ngoal:=36508794912) (m60:=0xfffff) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma zcc : V n62 33555459 (inpA 3069) 7 := trC 0x8c18c28c38058067c75c850b7d45d57d981a8dd zcb (by decide +kernel)
lemma zcd : V 352322901 67109893 (inpA 3069) 7 := trC 0x8c18c28058067c75c950b7d45d57d981b8dd zcb (by decide +kernel)
lemma zce : V 385971648 100750336 (inpA 3069) 8 := trC 0x6426836057065c75885094cb44d4515945d771971a zb4 (by decide +kernel)
lemma zcf : V 91542 82950 (inpA 3071) 6 := trC 0x415825433441c51c748824940a48e48f591553 zi (by decide +kernel)
lemma zcg : V 91542 82950 (inpA 3069) 6 :=
  fun h => zcf (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zch : V 385971671 100750343 (inpA 3069) 10 :=
  prove_submatASV (Q:=n0) (target:=100750343) (ngoal:=285221328) (m60:=n1) (guard:=0x820820) (binit:=0x8e18a2) (lanes:=[(n62,8),(352322901,8),(385971648,9),(91542,7)]) (by decide +kernel) (bc zcc (bc zcd (bc zce (bc zcg ball_nil)))) (by decide +kernel)
lemma zci : root 3069 :=
  killP (Ms:=385971671) (Ks:=10) (by decide +kernel) zch
lemma zcj : V 55848209664 4303358976 (inpA 4063) 6 := trC 0x2c12822058c78884c980b48c5d35948958978d88a1 zk (by decide +kernel)
lemma zck : V 55848209664 4303358976 (inpA 2015) 6 :=
  fun h => zcj (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zcl : V 56922213696 4303621120 (inpA 2015) 8 :=
  prove_submatASV (Q:=n0) (target:=4303621120) (ngoal:=52618592576) (m60:=n2) (guard:=0x820) (binit:=0x861) (lanes:=[(39738149184,7),(55848209664,7)]) (by decide +kernel) (bc zJ (bc zck ball_nil)) (by decide +kernel)
lemma zcm : V 357827925 67372037 (inpA 3070) 8 := trC 0x8c188380550768b88c6178d87998db89d8e1 zcl (by decide +kernel)
lemma zcn : V 91542 82950 (inpA 3070) 7 := trC 0x814433053062072c92cb38d451 zaZ (by decide +kernel)
lemma zco : V 323749075 33817603 (inpA 3070) 8 := trC 0x8c18828054c778878964b88c5d45d56178d88d989a79d8df8a18e3 zcl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zcp : V 42540625920 4941303808 (inpA 2015) 8 :=
  prove_submatASV (Q:=n0) (target:=4941303808) (ngoal:=37599322112) (m60:=n1) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma zcq : V 391999511 101011463 (inpA 3070) 8 := trC 0x8c18027c378568d50e7517d26535d78187dd8de7df8208e1 zcp (by decide +kernel)
lemma zcr : V 73746 65538 (inpA 3071) 3 := trC 0x4124234418540a zL (by decide +kernel)
lemma zcs : V 73746 65538 (inpA 3070) 3 :=
  fun h => zcr (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zct : V n60 n61 (inpA 3070) 11 :=
  prove_submatASV (Q:=n0) (target:=n61) (ngoal:=290988496) (m60:=n23) (guard:=n5) (binit:=0x278a28e2) (lanes:=[(357827925,9),(91542,8),(323749075,9),(391999511,9),(73746,4)]) (by decide +kernel) (bc zcm (bc zcn (bc zco (bc zcq (bc zcs ball_nil))))) (by decide +kernel)
lemma zcu : root 3070 :=
  killP (Ms:=n60) (Ks:=11) (by decide +kernel) zct
lemma zcv : V 2405181763603 2336462278659 av9 7 := packProof za6 (by decide +kernel)
lemma zcw : V 2405186667712 n89 av9 7 := trC 0x1c11cb1c31d41c41d71c61e61c71c21d31c51e5a49 zba (by decide +kernel)
lemma zcx : V 2542626145600 274878170112 av9 7 := trC 0x20120b20321520421720622720720221320522520822a zba (by decide +kernel)
lemma zcy : V 2405500454080 68753032192 av9 7 := packProof zba (by decide +kernel)
lemma zcz : V 2405181764800 206158500864 av9 7 := packProof zbd (by decide +kernel)
lemma zcA : V 2405186666515 n63 av9 7 := trC 0x481484494483582586907a48a66a49 zbf (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zcB : V 4095 2659 [7,56,448,585,1170] 8 :=
  checkBare (p:=n4) (by decide) (by decide +kernel)
lemma zcC : V n90 2267742995459 av9 8 := packProof zcB (by decide +kernel)
lemma zcD : V n90 2405181948931 av9 8 := trC 0x4c14c64d74c74c54c94e54cb4c84c24c34d34c494aa4c zbj (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zcE : V 65535 3463 av22 8 :=
  checkBare (p:=n1) (by decide) (by decide +kernel)
lemma zcF : V 987135 3463 av16 8 := packProof zcE (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zcG : V 65535 1752 av22 8 :=
  checkBare (p:=n11) (by decide) (by decide +kernel)
lemma zcH : V 1048560 28032 av16 8 := packProof zcG (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zcI : V 32767 1379 av21 8 :=
  checkBare (p:=n39) (by decide) (by decide +kernel)
lemma zcJ : V 768955 10627 av16 8 := packProof zcI (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zcK : V 32767 1955 av21 8 :=
  checkBare (p:=n10) (by decide) (by decide +kernel)
lemma zcL : V 978670 27782 av16 8 := packProof zcK (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zcM : V 4095 163 [7,56,448,585,1170] 6 :=
  checkBare (p:=n29) (by decide) (by decide +kernel)
lemma zcN : V 766139 8323 av16 6 := packProof zcM (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zcO : V 1048575 28039 av16 10 :=
  prove_submatASV (Q:=28039) (target:=28039) (ngoal:=1020536) (m60:=n3)
    (guard:=n5) (binit:=0x23861861) (lanes:=[(987135,9),(1048560,9),(768955,9),(978670,9),(766139,7)])
    (by decide +kernel) (bc zcF (bc zcH (bc zcJ (bc zcL (bc zcN ball_nil))))) (by decide +kernel)
lemma zcP : V 2680445564375 100750343 av9 10 := packProof zcO (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zcQ : root 3071 :=
  extension 3071 6 av9 (extendInputs 3071 av9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2405181763603,2336462278659,7),(2405186667712,n89,7),(2542626145600,274878170112,7),(2405500454080,68753032192,7),(2405181764800,206158500864,7),(2405186666515,n63,7),(n90,2267742995459,8),(n90,2405181948931,8),(2680445564375,100750343,10)]) (by decide +kernel) (bc zcv (bc zcw (bc zcx (bc zcy (bc zcz (bc zcA (bc zcC (bc zcD (bc zcP ball_nil))))))))))
lemma zcR : V 45771 37379 (inpA 3583) 6 := trC 0x415823441c53475483ca3cb48d3ce550593596 zi (by decide +kernel)
lemma zcS : V 3727374 2146310 (inpA 3583) 6 := trC 0x415824833444c53473ca54b54e3cf550595 zi (by decide +kernel)
lemma zcT : V 3461965 2413061 (inpA 3583) 7 := trC 0x24158318420540958b3cd58f591553595 z1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zcU : V n64 n41 (inpA 3583) 10 :=
  prove_submatASV (Q:=n0) (target:=n41) (ngoal:=11812741576) (m60:=n23) (guard:=0x820820) (binit:=0x8a38e0) (lanes:=[(16110060495,10),(45771,7),(3727374,7),(3461965,8)]) (by decide +kernel) (bc zp (bc zcR (bc zcS (bc zcT ball_nil)))) (by decide +kernel)
lemma zcV : V n64 n41 (inpA 3551) 10 :=
  fun h => zcU (build_subset h (by decide +kernel))
lemma zcW : V 45771 37379 (inpA 4094) 6 := trC 0x2415821841c554858b48d58e550553 zi (by decide +kernel)
lemma zcX : V 6817434 2098690 (inpA 4094) 6 := trC 0x2412824841c548748a553594 zk (by decide +kernel)
lemma zcY : V 79059 70659 (inpA 4094) 6 := trC 0x2815821841c51c754828a58b48d58e551553 zi (by decide +kernel)
lemma zcZ : V 6922266 2195458 (inpA 4094) 6 := trC n112 zk (by decide +kernel)
lemma zc0 : V 2884299 2359811 (inpA 4094) 6 := trC 0x2415821841c528858b553594 zi (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc1 : V 7190235 2463235 (inpA 4094) 9 :=
  prove_submatASV (Q:=n0) (target:=2463235) (ngoal:=4727000) (m60:=n1) (guard:=n5) (binit:=0x228a28a2) (lanes:=[(45771,7),(6817434,7),(79059,7),(6922266,7),(2884299,7)]) (by decide +kernel) (bc zcW (bc zcX (bc zcY (bc zcZ (bc zc0 ball_nil))))) (by decide +kernel)
lemma zc2 : V 385971671 100750343 (inpA 3071) 9 := trC 0x40128258310470534754928a64b38d54e4cf5906914d355469661769969a zc1 (by decide +kernel)
lemma zc3 : V 24696157655 4295054343 (inpA 3071) 9 := trC 0x8c58c644b44c4518e3 zw (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc4 : V 25082033623 4395717639 (inpA 3071) 10 :=
  prove_submatASV (Q:=n0) (target:=4395717639) (ngoal:=20686315984) (m60:=n23) (guard:=0x820) (binit:=0x820) (lanes:=[(385971671,10),(24696157655,10)]) (by decide +kernel) (bc zc2 (bc zc3 ball_nil)) (by decide +kernel)
lemma zc5 : V 16357848015 4395684359 (inpA 3583) 10 := trC 0x88488570a70b41071c8a2 zc4 (by decide +kernel)
lemma zc6 : V 16357848015 4395684359 (inpA 3551) 10 :=
  fun h => zc5 (build_subset h (by decide +kernel))
lemma zc7 : V n62 33555459 (inpA 3071) 6 := trC 0x416421c51c770865361471771971a zk (by decide +kernel)
lemma zc8 : V 22548579669 4294968325 (inpA 3071) 6 := trC 0x818025832052078884c95937947978a1 zk (by decide +kernel)
lemma zc9 : V 23991420288 4395631616 (inpA 3071) 6 := trC 0x6818022057078885896537d48977da7db8a0 zk (by decide +kernel)
lemma zda : V 352322901 67109893 (inpA 3071) 6 := trC 0x816825832052077084c959361461771b zk (by decide +kernel)
lemma zdb : V 23622321558 4294968326 (inpA 3071) 6 := trC 0x818025832052078884c98137d4897820 zk (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zdc : V 25081939415 4395631623 (inpA 3071) 9 :=
  prove_submatASV (Q:=n0) (target:=4395631623) (ngoal:=20686307792) (m60:=n1) (guard:=n5) (binit:=0x228a28a2) (lanes:=[(n62,7),(22548579669,7),(23991420288,7),(352322901,7),(23622321558,7)]) (by decide +kernel) (bc zc7 (bc zc8 (bc zc9 (bc zda (bc zdb ball_nil))))) (by decide +kernel)
lemma zdd : V 16357786575 4395631111 (inpA 3583) 9 := trC 0x88488570a70b71c8a2 zdc (by decide +kernel)
lemma zde : V 15270936576 4397727744 (inpA 3583) 6 := trC 0x6818025056c784854b6537d45956567d785b zk (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zdf : V 16361718735 4397990407 (inpA 3583) 10 :=
  prove_submatASV (Q:=n0) (target:=4397990407) (ngoal:=11963728328) (m60:=n3) (guard:=0x20820) (binit:=0x238e0) (lanes:=[(16357786575,10),(15270936576,7),(2884299,7)]) (by decide +kernel) (bc zdd (bc zde (bc zj ball_nil))) (by decide +kernel)
lemma zdg : V 16361718735 4397990407 (inpA 3551) 10 :=
  fun h => zdf (build_subset h (by decide +kernel))
lemma zdh : V 23622321558 4294968326 (inpA 3039) 6 :=
  fun h => zdb (build_subset h (by decide +kernel))
lemma zdi : V 23991420288 4395631616 (inpA 3039) 6 :=
  fun h => zc9 (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zdj : V 5858710 82950 (inpA 4095) 6 :=
  prove_submatASV (Q:=n0) (target:=82950) (ngoal:=5775760) (m60:=n2) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma zdk : V 54525955250 570428418 (inpA 4095) 6 := trC 0x2822c31c558658950c70e74f6518948d57d789a89d8a0 zdj (by decide +kernel)
lemma zdl : V 54525955250 570428418 (inpA 3039) 6 :=
  fun h => zdk (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zdm : V 58888031670 4932504582 (inpA 3039) 9 :=
  prove_submatASV (Q:=n0) (target:=4932504582) (ngoal:=53955527088) (m60:=n6) (guard:=0x20820) (binit:=0x228a2) (lanes:=[(23622321558,7),(23991420288,7),(54525955250,7)]) (by decide +kernel) (bc zdh (bc zdi (bc zdl ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zdn : V 58888252854 4932717574 (inpA 3039) 10 :=
  prove_submatASV (Q:=n0) (target:=4932717574) (ngoal:=53955535280) (m60:=n3) (guard:=0x20) (binit:=0x20) (lanes:=[(58888031670,10)]) (by decide +kernel) (bc zdm ball_nil) (by decide +kernel)
lemma zdo : V 16361779215 4398043143 (inpA 3551) 10 := trC 0x8c16426838846c56064c850954b48c74d71071175275371475575971c89d8de8df8a2 zdn (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zdp : V 57996217782 4303358982 (inpA 2015) 9 :=
  prove_submatASV (Q:=n0) (target:=4303358982) (ngoal:=53692858800) (m60:=n11) (guard:=0x820) (binit:=0x8a2) (lanes:=[(55848209664,7),(n57,7)]) (by decide +kernel) (bc zck (bc zA ball_nil)) (by decide +kernel)
lemma zdq : V 16361718720 4397990400 (inpA 3551) 9 := trC 0x6426836056c68c74c850988a48b54c5d35968d78988d989a6db8dc8df8a28e3 zdp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zdr : V 16361780160 4398043648 (inpA 3551) 10 :=
  prove_submatASV (Q:=n0) (target:=4398043648) (ngoal:=11963736512) (m60:=n3) (guard:=0x20) (binit:=0x20) (lanes:=[(16361718720,10)]) (by decide +kernel) (bc zdq ball_nil) (by decide +kernel)
lemma zds : V 184550091 33554947 (inpA 3583) 6 := trC 0x416425841c55876c84ca4cb653614659 zk (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zdt : V 323826880 n42 (inpA 4091) 7 :=
  prove_submatASV (Q:=n0) (target:=n42) (ngoal:=289939648) (m60:=n2) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma zdu : V n7 n24 (inpA 3583) 7 := trC 0x60840a48b40d6ce5517146d6 zdt (by decide +kernel)
lemma zdv : V 170393600 35651584 (inpA 3583) 3 := trC 0x6414c46c754a5546d66da zL (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zdw : V 460064475 n16 (inpA 3583) 9 :=
  prove_submatASV (Q:=n0) (target:=n16) (ngoal:=424149208) (m60:=n1) (guard:=0x820820) (binit:=0x9618a2) (lanes:=[(2884299,7),(184550091,7),(n7,8),(170393600,4)]) (by decide +kernel) (bc zj (bc zds (bc zdu (bc zdv ball_nil)))) (by decide +kernel)
lemma zdx : V 494143325 69469701 (inpA 3583) 9 := trC 0x826432084c951469a zdw (by decide +kernel)
lemma zdy : V n65 67162629 (inpA 3583) 7 := trC n113 zu (by decide +kernel)
lemma zdz : V 302063616 33619968 (inpA 4091) 3 := trC 0x64170434740a40e71a zL (by decide +kernel)
lemma zdA : V 587345920 570560512 (inpA 4091) 4 := trC 0x34744a30b58d54e492653756617 zac (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zdB : V 869219520 579279872 (inpA 4091) 8 :=
  prove_submatASV (Q:=n0) (target:=579279872) (ngoal:=289939648) (m60:=n1) (guard:=0x820) (binit:=0x8e4) (lanes:=[(302063616,4),(587345920,5)]) (by decide +kernel) (bc zdz (bc zdA ball_nil)) (by decide +kernel)
lemma zdC : V 494262080 69588480 (inpA 3583) 8 := trC 0x60874964a48b30c64d6ce5cf4d05514d27147156d66d875969a75c zdB (by decide +kernel)
lemma zdD : V 37449 37377 (inpA 3583) 4 := trC 0x5815445473ca3cb48d593596 zac (by decide +kernel)
lemma zdE : V 204521472 69255168 (inpA 3583) 4 := trC 0x6c73ca54b58f490693555596 zac (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zdF : V 494262109 69588485 (inpA 3583) 10 :=
  prove_submatASV (Q:=n0) (target:=69588485) (ngoal:=424673624) (m60:=n3) (guard:=n38) (binit:=0x9658628a0) (lanes:=[(494143325,10),(3461965,8),(n65,8),(494262080,9),(37449,5),(204521472,5)]) (by decide +kernel) (bc zdx (bc zcT (bc zdy (bc zdC (bc zdD (bc zdE ball_nil)))))) (by decide +kernel)
lemma zdG : V 31146235741 4297446917 (inpA 3583) 10 := trC 0x79981b85c89d89f861 zdF (by decide +kernel)
lemma zdH : V 31146235741 4297446917 (inpA 3551) 10 :=
  fun h => zdG (build_subset h (by decide +kernel))
lemma zdI : V 32220243870 4297180678 (inpA 3551) 10 := trC 0x7826c36846455874c850954a60b40d49161361765979a6db89f zdr (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zdJ : V 32220119070 n55 (inpA 4094) 6 :=
  prove_submatASV (Q:=n0) (target:=n55) (ngoal:=27923054616) (m60:=n29) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma zdK : V 28360312448 35653120 (inpA 3583) 6 := trC 0x5422436c484580850a84b8156567d76da81c81d861 zdJ (by decide +kernel)
lemma zdL : V 28360312448 35653120 (inpA 3551) 6 :=
  fun h => zdK (build_subset h (by decide +kernel))
lemma zdM : V n66 2360833 (inpA 4095) 6 := trC 0x5012822434c41854074084c938a50b58e54f4915938948558967978a2 zdj (by decide +kernel)
lemma zdN : V n66 2360833 (inpA 3551) 6 :=
  fun h => zdM (build_subset h (by decide +kernel))
lemma zdO : V 11998593728 35914240 (inpA 3583) 6 := trC 0x2425436c484588780858a5138148156567d78596da7df8a0 zdJ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zdP : V 29451093696 n24 (inpA 3583) 8 :=
  prove_submatASV (Q:=n0) (target:=n24) (ngoal:=29415178432) (m60:=n30) (guard:=0x20820) (binit:=0x21860) (lanes:=[(n7,8),(11998593728,7),(28360312448,7)]) (by decide +kernel) (bc zdu (bc zdO (bc zdK ball_nil))) (by decide +kernel)
lemma zdQ : V 29451093696 n24 (inpA 3551) 8 :=
  fun h => zdP (build_subset h (by decide +kernel))
lemma zdR : V 11814044363 2359811 (inpA 3583) 7 := trC 0x4814821847857076c864a5537146568577197dd7df860 za (by decide +kernel)
lemma zdS : V 11814044363 2359811 (inpA 3551) 7 :=
  fun h => zdR (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zdT : RootFreeV TARGET_FULL 68719476735 (inpA 3551) 14 [63,4032,258048,n12,n19,n27,n20,n21,n13,n14] :=
  quickRoot (Q:=n0) (target:=n0) (ngoal:=63775973880) (m60:=n91) (guard:=0x20820820820820820) (binit:=0x269679e38e38e38e3) (lanes:=[(n64,11),(16357848015,11),(16361718735,11),(16361779215,11),(16361780160,11),(31146235741,11),(32220243870,11),(28360312448,7),(n66,7),(29451093696,9),(11814044363,8)]) (by decide +kernel) (bc zcV (bc zc6 (bc zdg (bc zdo (bc zdr (bc zdH (bc zdI (bc zdL (bc zdN (bc zdQ (bc zdS ball_nil))))))))))) (by decide +kernel)
lemma zdU : V 234939264 100712960 (inpA 3567) 7 := trC 0x6816426c620744930a30c38d4506da6db zaZ (by decide +kernel)
lemma zdV : V 238608384 102809600 (inpA 3567) 7 := trC 0x6816426c65074c854c38d44f4505545556da6db zaZ (by decide +kernel)
lemma zdW : V 187433664 35914240 (inpA 4079) 6 := trC 0x5414824c56c760858a64b5936d46566176d96da zk (by decide +kernel)
lemma zdX : V 187433664 35914240 (inpA 3567) 6 :=
  fun h => zdW (build_subset h (by decide +kernel))
lemma zdY : V n43 69468672 (inpA 4079) 6 := trC 0x5414825056c76085894ca68b4d36d46956166996db zk (by decide +kernel)
lemma zdZ : V n43 69468672 (inpA 3567) 6 :=
  fun h => zdY (build_subset h (by decide +kernel))
lemma zd0 : V 201327360 67109376 (inpA 4079) 3 := trC 0x2412046c76c968a6db zL (by decide +kernel)
lemma zd1 : V 201327360 67109376 (inpA 3567) 3 :=
  fun h => zd0 (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zd2 : V n31 n67 (inpA 3567) 10 :=
  prove_submatASV (Q:=n0) (target:=n67) (ngoal:=152576448) (m60:=n6) (guard:=n5) (binit:=0x268e38a2) (lanes:=[(234939264,8),(238608384,8),(187433664,7),(n43,7),(201327360,4)]) (by decide +kernel) (bc zdU (bc zdV (bc zdX (bc zdZ (bc zd1 ball_nil))))) (by decide +kernel)
lemma zd3 : root 3567 :=
  killP (Ms:=n31) (Ks:=10) (by decide +kernel) zd2
lemma zd4 : V n37 n55 (inpA 3575) 7 := trC 0x8c48c65d68e2 zcb (by decide +kernel)
lemma zd5 : V 15270936576 4397727744 (inpA 3575) 7 := trC 0x6426836c68d68d88da6db8e2 zcb (by decide +kernel)
lemma zd6 : V 187432971 35913731 (inpA 4087) 6 := trC 0x6415826046c54c748a54b593554656617 zi (by decide +kernel)
lemma zd7 : V 187432971 35913731 (inpA 3575) 6 :=
  fun h => zd6 (build_subset h (by decide +kernel))
lemma zd8 : V 221511693 69468165 (inpA 4087) 6 := trC 0x6815836046c550748a54b593555696617 zi (by decide +kernel)
lemma zd9 : V 221511693 69468165 (inpA 3575) 6 :=
  fun h => zd8 (build_subset h (by decide +kernel))
lemma zea : V 2621450 2097154 (inpA 4087) 3 := trC 0x412424c754a zL (by decide +kernel)
lemma zeb : V 2621450 2097154 (inpA 3575) 3 :=
  fun h => zea (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zec : V n68 n69 (inpA 3575) 10 :=
  prove_submatASV (Q:=n0) (target:=n69) (ngoal:=11963727880) (m60:=n6) (guard:=n5) (binit:=0x268e38a2) (lanes:=[(n37,8),(15270936576,8),(187432971,7),(221511693,7),(2621450,4)]) (by decide +kernel) (bc zd4 (bc zd5 (bc zd7 (bc zd9 (bc zeb ball_nil))))) (by decide +kernel)
lemma zed : root 3575 :=
  killP (Ms:=n68) (Ks:=10) (by decide +kernel) zec
lemma zee : V n65 67162629 (inpA 3579) 8 := trC n113 zat (by decide +kernel)
lemma zef : V 9177315 8652803 (inpA 2047) 6 := trC 0x415824c41c55465472885ca2cb5cc5935d4596 zi (by decide +kernel)
lemma zeg : V 9853285 8804357 (inpA 2047) 7 := trC 0x2c15831842055465474092ca58b3cc44d58f4505915d35955d6 z1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zeh : V 10385895 8804359 (inpA 2047) 9 :=
  prove_submatASV (Q:=n0) (target:=8804359) (ngoal:=1581536) (m60:=n1) (guard:=0x820820) (binit:=0x8628a2) (lanes:=[(145635,7),(n15,7),(9177315,7),(9853285,8)]) (by decide +kernel) (bc zay (bc zah (bc zef (bc zeg ball_nil)))) (by decide +kernel)
lemma zei : V 3994575 2413063 (inpA 3583) 9 := trC 0x5c45c644a44c4505d6 zeh (by decide +kernel)
lemma zej : V 3994575 2413063 (inpA 3579) 9 :=
  fun h => zei (build_subset h (by decide +kernel))
lemma zek : V n70 614465540 (inpA 4087) 6 := trC 0x815831441454865075ca54b6935557566d775b75c zi (by decide +kernel)
lemma zel : V n70 614465540 (inpA 2039) 6 :=
  fun h => zek (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zem : V 783999022 648200198 (inpA 2039) 9 :=
  prove_submatASV (Q:=n0) (target:=648200198) (ngoal:=135798824) (m60:=n11) (guard:=0x820) (binit:=0x8a2) (lanes:=[(n15,7),(n70,7)]) (by decide +kernel) (bc zai (bc zel ball_nil)) (by decide +kernel)
lemma zen : V 255651855 103075847 (inpA 3579) 9 := trC 0x7416426434c43465cd60e74f4905d25d36d46d569a zem (by decide +kernel)
lemma zeo : V 158118 149510 (inpA 2043) 6 :=
  fun h => zs (build_subset h (by decide +kernel))
lemma zep : V n15 8536070 (inpA 2043) 6 :=
  fun h => zah (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zeq : V 698616425 547621377 (inpA 2039) 7 :=
  prove_submatASV (Q:=n0) (target:=547621377) (ngoal:=150995048) (m60:=n2) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma zer : V 13847860 8604676 (inpA 2043) 7 := trC 0x817431046c520760928a54b48f5516126d57576186d975c zeq (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zes : V 14380470 8604678 (inpA 2043) 9 :=
  prove_submatASV (Q:=n0) (target:=8604678) (ngoal:=5775792) (m60:=n6) (guard:=0x20820) (binit:=0x218a2) (lanes:=[(158118,7),(n15,7),(13847860,8)]) (by decide +kernel) (bc zeo (bc zep (bc zer ball_nil))) (by decide +kernel)
lemma zet : V n31 n67 (inpA 3579) 9 := trC 0x6426836056c65c74c850958a48b54c44d4104515535d76d96da zes (by decide +kernel)
lemma zeu : V 45771 37379 (inpA 3579) 6 :=
  fun h => zcR (build_subset h (by decide +kernel))
lemma zev : V 234939264 100712960 (inpA 3583) 6 := trC 0x6413441c56c75885493ca3cb48e3cf6d06936d66d76da zi (by decide +kernel)
lemma zew : V 234939264 100712960 (inpA 3579) 6 :=
  fun h => zev (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zex : V 255652815 103076359 (inpA 3579) 11 :=
  prove_submatASV (Q:=n0) (target:=103076359) (ngoal:=152576456) (m60:=n3) (guard:=n38) (binit:=0x924861862) (lanes:=[(n65,9),(3994575,10),(255651855,10),(n31,10),(45771,7),(234939264,7)]) (by decide +kernel) (bc zee (bc zej (bc zen (bc zet (bc zeu (bc zew ball_nil)))))) (by decide +kernel)
lemma zey : root 3579 :=
  killP (Ms:=255652815) (Ks:=11) (by decide +kernel) zex
lemma zez : V n71 100717063 (inpA 3581) 10 := trC 0x70470540a40b41071c zch (by decide +kernel)
lemma zeA : root 3581 :=
  killP (Ms:=n71) (Ks:=10) (by decide +kernel) zez
lemma zeB : V 3994575 2413063 (inpA 3582) 10 := trC 0x5c45c644a44c4505d6 za4 (by decide +kernel)
lemma zeC : root 3582 :=
  killP (Ms:=3994575) (Ks:=10) (by decide +kernel) zeB
lemma zeD : V 755914289163 687194804227 av2 7 := packProof za6 (by decide +kernel)
lemma zeE : V 755914289856 206158467584 av2 7 := packProof zbd (by decide +kernel)
lemma zeF : V 756098793483 549789368323 av2 7 := trC 0x64164665c642644645603947965949968948 zbf (by decide +kernel)
lemma zeG : V 756098794176 68753031680 av2 7 := packProof zba (by decide +kernel)
lemma zeH : V 962072731662 687194816518 av2 7 := trC 0x8108e08508f0843c69879a69889c9 za6 (by decide +kernel)
lemma zeI : V 962072732544 412316910080 av2 7 := trC 0x20120a20320f2042102062272072281c21ce1c51e6 zbd (by decide +kernel)
lemma zeJ : V 977105059854 554050781190 av2 7 := trC 0x8018208038048058428469879a69899a8988 zbf (by decide +kernel)
lemma zeK : V 977105060736 141733921280 av2 7 := packProof zba (by decide +kernel)
lemma zeL : V 1786713210906 1099513724930 av2 7 := trC 0x581594582585584586543a07a26a08a28a09 zba (by decide +kernel)
lemma zeM : V 2886922666026 550326239234 av2 7 := packProof zbf (by decide +kernel)
lemma zeN : V 2886922668672 687765195264 av2 7 := trC 0x74174a74676674874564264c64465c643a47a68a49 za6 (by decide +kernel)
lemma zeO : V 756098794187 755947799043 av2 8 := trC 0x60160318218619c64464966564a64864594b9cc zbj (by decide +kernel)
lemma zeP : V 893571302221 893420306949 av2 8 := trC 0x60160360661c60760268468968524826598b9cc zbj (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zeQ : V 4095 1187 [15,240,273,546,1092,2184] 8 :=
  checkBare (p:=n2) (by decide) (by decide +kernel)
lemma zeR : V 4095 604 [15,240,273,546,1092,2184] 8 := trC 0x28a0051c4047143 zeQ (by decide +kernel)
lemma zeS : V 4095 604 [15,240,273,546,2184] 8 := by
  intro h
  exact zeR (build_mono (build_subset h (by decide +kernel)) (by decide +kernel))
lemma zeT : V 1992872429376 274880267776 av2 8 := packProof zeS (by decide +kernel)
lemma zeU : V 1030796145615 2413063 av2 10 := packProof zbr (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zeV : root 3583 :=
  extension 3583 6 av2 (extendInputs 3583 av2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(755914289163,687194804227,7),(755914289856,206158467584,7),(756098793483,549789368323,7),(756098794176,68753031680,7),(962072731662,687194816518,7),(962072732544,412316910080,7),(977105059854,554050781190,7),(977105060736,141733921280,7),(1786713210906,1099513724930,7),(2886922666026,550326239234,7),(2886922668672,687765195264,7),(756098794187,755947799043,8),(893571302221,893420306949,8),(1992872429376,274880267776,8),(1030796145615,2413063,10)]) (by decide +kernel) (bc zeD (bc zeE (bc zeF (bc zeG (bc zeH (bc zeI (bc zeJ (bc zeK (bc zeL (bc zeM (bc zeN (bc zeO (bc zeP (bc zeT (bc zeU ball_nil))))))))))))))))
lemma zeW : V 49085156160 4909697536 (inpA 3807) 10 := trC 0x7412c25c38c47c76494ca8cc6936548166d981b85c8de85f zec (by decide +kernel)
lemma zeX : root 3807 :=
  killP (Ms:=49085156160) (Ks:=10) (by decide +kernel) zeW
lemma zeY : V n43 69468672 (inpA 3823) 7 := trC 0x4825435068c78097ca5d36146d56166986d96db8e08e1 zcb (by decide +kernel)
lemma zeZ : V 251720640 100717056 (inpA 3823) 8 := trC 0x2413c36c61c78c834980a64c78d74e64f6d07596da6db81c81e8df8e1 zaf (by decide +kernel)
lemma ze0 : V n72 n73 (inpA 4079) 6 := trC 0x4815044c560768a64b58d54e64f59369461565665769969a zi (by decide +kernel)
lemma ze1 : V n72 n73 (inpA 3823) 6 :=
  fun h => ze0 (build_subset h (by decide +kernel))
lemma ze2 : V 238608384 102809600 (inpA 4079) 6 := trC 0x5415044c56c768a64b58e48f6506536946d565669a6db zi (by decide +kernel)
lemma ze3 : V 238608384 102809600 (inpA 3823) 6 :=
  fun h => ze2 (build_subset h (by decide +kernel))
lemma ze4 : V 85196800 67371008 (inpA 3839) 3 := trC 0x48160450768a693 zL (by decide +kernel)
lemma ze5 : V 85196800 67371008 (inpA 3823) 3 :=
  fun h => ze4 (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ze6 : V n31 n67 (inpA 3823) 10 :=
  prove_submatASV (Q:=n0) (target:=n67) (ngoal:=152576448) (m60:=n6) (guard:=n5) (binit:=0x268e3862) (lanes:=[(n43,8),(251720640,9),(n72,7),(238608384,7),(85196800,4)]) (by decide +kernel) (bc zeY (bc zeZ (bc ze1 (bc ze3 (bc ze5 ball_nil))))) (by decide +kernel)
lemma ze7 : root 3823 :=
  killP (Ms:=n31) (Ks:=10) (by decide +kernel) ze6
lemma ze8 : V n68 n69 (inpA 3831) 10 := trC n114 zd2 (by decide +kernel)
lemma ze9 : root 3831 :=
  killP (Ms:=n68) (Ks:=10) (by decide +kernel) ze8
lemma zfa : V 7456540 2213380 (inpA 3835) 8 := trC 0x7436c464558764860928a44b40c54d6ce6cf45055155565665975a75c zat (by decide +kernel)
lemma zfb : V 221565760 69521920 (inpA 3835) 8 := trC 0x60874948a30c48d6ce64f5505525536d575969a75b zat (by decide +kernel)
lemma zfc : V n59 67458048 (inpA 3835) 8 := trC 0x60874948b30c64d5cf4d171465571875969a75b75d zaN (by decide +kernel)
lemma zfd : V 221564941 69521413 (inpA 3839) 7 := trC 0x6815836046c550748a54b38d40f410593555696617 z1 (by decide +kernel)
lemma zfe : V 221564941 69521413 (inpA 3835) 7 :=
  fun h => zfd (build_subset h (by decide +kernel))
lemma zff : V 357912597 67457029 (inpA 3835) 7 := trC 0x74164344558770844940c48d60e74f61149261361571769a zaw (by decide +kernel)
lemma zfg : V 3194892 2146308 (inpA 3839) 4 := trC 0x58348450738a58b58f590553596 zac (by decide +kernel)
lemma zfh : V 3194892 2146308 (inpA 3835) 4 :=
  fun h => zfg (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zfi : V 494260253 69586949 (inpA 3835) 9 :=
  prove_submatASV (Q:=n0) (target:=69586949) (ngoal:=424673304) (m60:=n1) (guard:=0x20820) (binit:=0x24861) (lanes:=[(221564941,8),(357912597,8),(3194892,5)]) (by decide +kernel) (bc zfe (bc zff (bc zfh ball_nil))) (by decide +kernel)
lemma zfj : V 477218560 69322240 (inpA 3835) 8 := trC 0x58770874928a64b40c54d6ce60f6504516526d56576d969a71b75c zat (by decide +kernel)
lemma zfk : V n65 67162629 (inpA 3835) 7 := trC 0x2417431842065c974c54d48f7507537586d975b zeq (by decide +kernel)
lemma zfl : V 83220 82948 (inpA 3839) 4 := trC 0x58354520748938a58b491593596 zac (by decide +kernel)
lemma zfm : V 83220 82948 (inpA 3835) 4 :=
  fun h => zfl (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zfn : V 494262109 69588485 (inpA 3835) 11 :=
  prove_submatASV (Q:=n0) (target:=69588485) (ngoal:=424673624) (m60:=n3) (guard:=n74) (binit:=0x268e28628a2) (lanes:=[(7456540,9),(221565760,9),(n59,9),(494260253,10),(477218560,9),(n65,8),(83220,5)]) (by decide +kernel) (bc zfa (bc zfb (bc zfc (bc zfi (bc zfj (bc zfk (bc zfm ball_nil))))))) (by decide +kernel)
lemma zfo : root 3835 :=
  killP (Ms:=494262109) (Ks:=11) (by decide +kernel) zfn
lemma zfp : V 1022365500 614469124 (inpA 3837) 10 := trC 0x6436044c54865874c870928a3cb38c5cd48e74f7505536146d57567576d971c zd2 (by decide +kernel)
lemma zfq : root 3837 :=
  killP (Ms:=1022365500) (Ks:=10) (by decide +kernel) zfp
lemma zfr : V 7989150 2213382 (inpA 3838) 10 := trC 0x6c26836446055874c850954a48b40d6da ze6 (by decide +kernel)
lemma zfs : root 3838 :=
  killP (Ms:=7989150) (Ks:=10) (by decide +kernel) zfr
lemma zft : V 738200364 603982340 (inpA 3839) 6 := trC 0x2415836c46c554620748968a58b58c59375675775b zi (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zfu : V 45771 37379 (inpA 4095) 5 :=
  prove_submatASV (Q:=n0) (target:=37379) (ngoal:=8392) (m60:=0xfffff) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma zfv : V 2884299 2359811 (inpA 4095) 5 := trC 0x48d4ce550553 zfu (by decide +kernel)
lemma zfw : V 6555225 2360833 (inpA 4095) 5 := trC 0x2412821843c53c834b54d58e490553 zfu (by decide +kernel)
lemma zfx : V 6817434 2098690 (inpA 4095) 5 := trC 0x2412824841c548748a553594 zbO (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zfy : V 7079643 2360835 (inpA 4095) 7 :=
  prove_submatASV (Q:=n0) (target:=2360835) (ngoal:=4718808) (m60:=n4) (guard:=0x820820) (binit:=0x861861) (lanes:=[(2884299,6),(4981971,6),(6555225,6),(6817434,6)]) (by decide +kernel) (bc zfv (bc zbO (bc zfw (bc zfx ball_nil)))) (by decide +kernel)
lemma zfz : V 79059 70659 (inpA 4095) 5 := trC 0x1043c528a410 zfu (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zfA : V 3461965 2413061 (inpA 4095) 6 :=
  prove_submatASV (Q:=n0) (target:=2413061) (ngoal:=1048904) (m60:=n29) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma zfB : V 6657625 2463233 (inpA 4095) 6 := trC 0x24128318450550938b3cd40f511553595 zfA (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zfC : V 7190235 2463235 (inpA 4095) 8 :=
  prove_submatASV (Q:=n0) (target:=2463235) (ngoal:=4727000) (m60:=n1) (guard:=0x820820) (binit:=0x8628a0) (lanes:=[(7079643,8),(6922266,6),(79059,6),(6657625,7)]) (by decide +kernel) (bc zfy (bc zbP (bc zfz (bc zfB ball_nil)))) (by decide +kernel)
lemma zfD : V n71 100717063 (inpA 4095) 8 := trC 0x3c12425836c534754964b38d54e4cf5906914d355459661769a zfC (by decide +kernel)
lemma zfE : V n71 100717063 (inpA 3839) 8 :=
  fun h => zfD (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zfF : V 654473703 637687815 (inpA 4095) 8 :=
  prove_submatASV (Q:=n0) (target:=637687815) (ngoal:=16785888) (m60:=n11) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma zfG : V 654473703 637687815 (inpA 3839) 8 :=
  fun h => zfF (build_subset h (by decide +kernel))
lemma zfH : V 738380588 604162564 (inpA 3839) 7 := trC 0x815831441455462074892ca2cb40c38d4504516937566d775c z1 (by decide +kernel)
abbrev zfI : List St :=
  rootsF n44 [] n17 0x820820 0x8a1863 10 (mkInpwF n44 637721095 [(738200364,7),(n71,9),(654473703,9),(738380588,8)] av33)
abbrev zfJ (fuel : Nat) (s : St) : Bool :=
  !noptF n44 637721095 151003624 n17 0x820820 fuel s.ls s.pz s.ws
abbrev zfK : List St := zfI.flatMap (kidsL n44 n17 0x820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zfL : (zfK.drop 96).all (zfJ 9) = true := (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zfM : ((zfK.drop 44).take 52).all (zfJ 9) = true := (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zfN : ((zfK.drop 0).take 44).all (zfJ 9) = true := (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zfO : zfI.all (zfJ 10) = true :=
  expandR n44 637721095 151003624 n17 0x820820 7 zfI (by decide +kernel) (glueSlice (xs:=zfK) (d:=0) (n:=44) zfN (glueSlice (xs:=zfK) (d:=44) (n:=52) zfM zfL))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zfP : V n44 637721095 (inpA 3839) 10 :=
  prove_submatASV (Q:=n0) (target:=637721095) (ngoal:=151003624) (m60:=n17) (guard:=0x820820) (binit:=0x8a1863) (lanes:=[(738200364,7),(n71,9),(654473703,9),(738380588,8)]) (by decide +kernel) (bc zft (bc zfE (bc zfG (bc zfH ball_nil)))) zfO
lemma zfQ : V 221511693 69468165 (inpA 3839) 6 := trC 0x5415836c550758a68b695617 zi (by decide +kernel)
lemma zfR : V n70 614465540 (inpA 3839) 6 := trC 0x5415836c46c548650768a58b5d35957565d7698 zi (by decide +kernel)
lemma zfS : V 9437220 8388612 (inpA 3839) 3 := trC 0x5c1243144186507 zL (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zfT : V 766771245 614727685 (inpA 3839) 8 :=
  prove_submatASV (Q:=n0) (target:=614727685) (ngoal:=152043560) (m60:=n2) (guard:=0x820820) (binit:=0x924861) (lanes:=[(221511693,7),(n70,7),(9437220,4),(85196800,4)]) (by decide +kernel) (bc zfQ (bc zfR (bc zfS (bc ze4 ball_nil)))) (by decide +kernel)
lemma zfU : V 749912108 614645764 (inpA 3839) 7 := trC 0x815831441454865075ca54b38d40f4504516935557566d775b75c z1 (by decide +kernel)
lemma zfV : V 9584676 8536068 (inpA 3839) 4 := trC 0x58354650738a58b48f5925d35d5596 zac (by decide +kernel)
lemma zfW : V 85217280 67391488 (inpA 3839) 4 := trC 0x50738a68b58d54f695596617 zac (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zfX : V 766955565 614912005 (inpA 3839) 9 :=
  prove_submatASV (Q:=n0) (target:=614912005) (ngoal:=152043560) (m60:=n30) (guard:=n5) (binit:=0x24921860) (lanes:=[(766771245,9),(221564941,8),(749912108,8),(9584676,5),(85217280,5)]) (by decide +kernel) (bc zfT (bc zfd (bc zfU (bc zfV (bc zfW ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zfY : V 1039650877 614977541 (inpA 3839) 10 :=
  prove_submatASV (Q:=n0) (target:=614977541) (ngoal:=424673336) (m60:=n17) (guard:=0x20) (binit:=0x20) (lanes:=[(766955565,10)]) (by decide +kernel) (bc zfX ball_nil) (by decide +kernel)
lemma zfZ : V 184550091 33554947 (inpA 4093) 6 := trC 0x415845851c74ca4cb6536146d7659 zk (by decide +kernel)
lemma zf0 : V n62 33555459 (inpA 4093) 6 := trC 0x411c765361471771971a zk (by decide +kernel)
lemma zf1 : V 167772800 33554944 (inpA 4093) 3 := trC 0x6416c41c76da zL (by decide +kernel)
lemma zf2 : V 301991040 33555456 (inpA 4093) 3 := trC 0x6417041c724828a71a zL (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zf3 : V 460064475 n16 (inpA 4093) 9 :=
  prove_submatASV (Q:=n0) (target:=n16) (ngoal:=424149208) (m60:=n1) (guard:=n5) (binit:=0x259628a2) (lanes:=[(184550091,7),(6555225,7),(n62,7),(167772800,4),(301991040,4)]) (by decide +kernel) (bc zfZ (bc zi (bc zf0 (bc zf1 (bc zf2 ball_nil))))) (by decide +kernel)
lemma zf4 : V 31146116957 4297328133 (inpA 3839) 9 := trC 0x5412427038455072086c970a80b51465579779981a85c89d zf3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zf5 : V 33294125023 4297328135 (inpA 3839) 10 :=
  prove_submatASV (Q:=n0) (target:=4297328135) (ngoal:=28996796888) (m60:=n17) (guard:=0x20) (binit:=0x20) (lanes:=[(31146116957,10)]) (by decide +kernel) (bc zf4 ball_nil) (by decide +kernel)
lemma zf6 : V 587204835 570427395 (inpA 4094) 6 := trC 0x2c15821c418554654748858a2cb753656617 zi (by decide +kernel)
lemma zf7 : V 687868521 536873473 (inpA 4094) 6 := trC 0x2c12425841854c64c758848a2cb7536d4617 zk (by decide +kernel)
lemma zf8 : V 40970 32770 (inpA 4094) 3 := trC 0x3c1242344347 zL (by decide +kernel)
lemma zf9 : V 139298 131074 (inpA 4094) 3 := trC 0x441242344186 zL (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zga : V n75 n25 (inpA 4094) 9 :=
  prove_submatASV (Q:=n0) (target:=n25) (ngoal:=151003368) (m60:=n1) (guard:=n5) (binit:=0x259628a2) (lanes:=[(45771,7),(587204835,7),(687868521,7),(40970,4),(139298,4)]) (by decide +kernel) (bc zcW (bc zf6 (bc zf7 (bc zf8 (bc zf9 ball_nil))))) (by decide +kernel)
lemma zgb : V 766774125 614730245 (inpA 3839) 9 := trC 0x6810826432045066c720844954c74d50e5505d255375669a zga (by decide +kernel)
lemma zgc : V 91542 82950 (inpA 4094) 6 := trC 0x2815825432041c51c748824954a58b48e54f591593 zi (by decide +kernel)
lemma zgd : V 3727374 2146310 (inpA 4094) 6 := trC 0x5415824835044c550748a58b58e48f510513555 zi (by decide +kernel)
lemma zge : V 7341852 2098692 (inpA 4094) 6 := trC 0x2412824c348420548720848a4cb553594595 zk (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zgf : V 7989150 2213382 (inpA 4094) 9 :=
  prove_submatASV (Q:=n0) (target:=2213382) (ngoal:=5775768) (m60:=n6) (guard:=0x820820) (binit:=0x8a28a2) (lanes:=[(6817434,7),(91542,7),(3727374,7),(7341852,7)]) (by decide +kernel) (bc zcX (bc zgc (bc zgd (bc zge ball_nil)))) (by decide +kernel)
lemma zgg : V 49085156160 4909697536 (inpA 3839) 9 := trC 0x8026835042055878486c954a54b4cc8ce74f5d04d14d37946157967598db79c85e8618e2 zgf (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zgh : V 49085156205 4909697541 (inpA 3839) 10 :=
  prove_submatASV (Q:=n0) (target:=4909697541) (ngoal:=44175458664) (m60:=n23) (guard:=0x820) (binit:=0x820) (lanes:=[(766774125,10),(49085156160,10)]) (by decide +kernel) (bc zgb (bc zgg ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zgi : V 8128479 2360839 (inpA 3583) 8 :=
  prove_submatASV (Q:=n0) (target:=2360839) (ngoal:=5767640) (m60:=n10) (guard:=0x20) (binit:=0x21) (lanes:=[(3408717,7)]) (by decide +kernel) (bc zn ball_nil) (by decide +kernel)
lemma zgj : V 1023414141 603983365 (inpA 3839) 8 := trC 0x2c124228320418558658720858928a2cb54c7536d47156966177196db75c zgi (by decide +kernel)
lemma zgk : V n43 69468672 (inpA 3839) 6 := trC 0x5412426c55072085894ca68b5146955966176d9 zk (by decide +kernel)
lemma zgl : V 477103872 69207552 (inpA 3839) 6 := trC 0x2415426c52075084c948a68b6935945967176db71c zk (by decide +kernel)
lemma zgm : V 335545600 67109888 (inpA 3839) 3 := trC 0x28170420724968a68b71b zL (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zgn : V 494143296 69469696 (inpA 3839) 8 :=
  prove_submatASV (Q:=n0) (target:=69469696) (ngoal:=424673600) (m60:=n2) (guard:=0x820820) (binit:=0x924861) (lanes:=[(n43,7),(477103872,7),(85196800,4),(335545600,4)]) (by decide +kernel) (bc zgk (bc zgl (bc ze4 (bc zgm ball_nil)))) (by decide +kernel)
lemma zgo : V 56922213696 4303621120 (inpA 3839) 8 := trC 0x2ca70c5d66d879981b8dc89d81f8e3 zgn (by decide +kernel)
lemma zgp : V 65446874880 4909436416 (inpA 3839) 9 := trC 0x8026832045058486c954b4cc8ce74f4d05d189471589b75c8dd85e8e1 zgf (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zgq : V 42540468672 4941154304 (inpA 2047) 8 :=
  prove_submatASV (Q:=n0) (target:=4941154304) (ngoal:=37599314368) (m60:=n1) (guard:=0x20) (binit:=0x24) (lanes:=[(38654707968,4)]) (by decide +kernel) (bc zM ball_nil) (by decide +kernel)
lemma zgr : V 32220241950 4297179142 (inpA 3839) 8 := trC 0x8c27837446857c788884980c64e60f5d04918d36947558168577986598da79b8de8608a2 zgq (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zgs : RootFreeV TARGET_FULL 68719476735 (inpA 3839) 14 av33 :=
  quickRoot (Q:=n0) (target:=n0) (ngoal:=63775973880) (m60:=n91) (guard:=n32) (binit:=0x259e49658e38e3) (lanes:=[(n44,11),(1039650877,11),(33294125023,11),(49085156205,11),(1023414141,9),(56922213696,9),(65446874880,10),(n70,7),(32220241950,9)]) (by decide +kernel) (bc zfP (bc zfY (bc zf5 (bc zgh (bc zgj (bc zgo (bc zgp (bc zfR (bc zgr ball_nil))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zgt : V 688036457 537041409 (inpA 4094) 7 :=
  prove_submatASV (Q:=n0) (target:=537041409) (ngoal:=150995048) (m60:=n2) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma zgu : V 13962105664 4297380352 (inpA 4063) 7 := trC 0x80178484650774948a54c38d6cf6d06d26136d575985f861 zgt (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zgv : V 16110121920 4297380352 (inpA 4063) 8 :=
  prove_submatASV (Q:=n0) (target:=4297380352) (ngoal:=11812741568) (m60:=n1) (guard:=0x20) (binit:=0x20) (lanes:=[(13962105664,8)]) (by decide +kernel) (bc zgu ball_nil) (by decide +kernel)
lemma zgw : V 58902183990 4940890118 (inpA 4087) 8 := trC 0x8427835454867c78888c980a64d70e74f69085355485579669775871a71b81d8de8208e1 zgv (by decide +kernel)
lemma zgx : V 58902183990 4940890118 (inpA 3063) 8 :=
  fun h => zgw (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zgy : V 5059795 332803 (inpA 4093) 7 :=
  prove_submatASV (Q:=n0) (target:=332803) (ngoal:=4726992) (m60:=n4) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma zgz : V 58888031616 4932504576 (inpA 3071) 7 := trC 0x6818022057078885894cc74d8ce4d16537d48977db8dd8e08a1 zgy (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zgA : V 58902187392 4940893184 (inpA 3071) 8 :=
  prove_submatASV (Q:=n0) (target:=4940893184) (ngoal:=53961294208) (m60:=n1) (guard:=0x20) (binit:=0x20) (lanes:=[(58888031616,8)]) (by decide +kernel) (bc zgz ball_nil) (by decide +kernel)
lemma zgB : V 58902187392 4940893184 (inpA 3063) 8 :=
  fun h => zgA (build_subset h (by decide +kernel))
lemma zgC : V n45 8391682 (inpA 4095) 5 := trC 0x2c12821c548648748c5d3594 zbO (by decide +kernel)
lemma zgD : V n45 8391682 (inpA 3063) 5 :=
  fun h => zgC (build_subset h (by decide +kernel))
lemma zgE : V 13634868 8391684 (inpA 4095) 5 := trC 0x2c12824c32054864872084cb48c5d3594595 zbO (by decide +kernel)
lemma zgF : V 13634868 8391684 (inpA 3063) 5 :=
  fun h => zgE (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zgG : V 58902187446 4940893190 (inpA 3063) 10 :=
  prove_submatASV (Q:=n0) (target:=4940893190) (ngoal:=53961294256) (m60:=n3) (guard:=0x820820) (binit:=0x924861) (lanes:=[(58902183990,9),(58902187392,9),(n45,6),(13634868,6)]) (by decide +kernel) (bc zgx (bc zgB (bc zgD (bc zgF ball_nil)))) (by decide +kernel)
lemma zgH : V 16361780160 4398043648 (inpA 3935) 10 := trC 0x4825434c55068c76086c988a64b68c74d70e5cf5906937948556567d781885975a7db79c81e81f8e08a18e28e3 zgG (by decide +kernel)
lemma zgI : V 4457536 263168 (inpA 3071) 3 := trC 0x48118458728a593 zL (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zgJ : V 971243577 547618817 (inpA 3071) 6 :=
  prove_submatASV (Q:=n0) (target:=547618817) (ngoal:=423624760) (m60:=n2) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zgK : V 971247225 547622401 (inpA 3071) 8 :=
  prove_submatASV (Q:=n0) (target:=547622401) (ngoal:=423624824) (m60:=n6) (guard:=0x820) (binit:=0x864) (lanes:=[(4457536,4),(971243577,7)]) (by decide +kernel) (bc zgI (bc zgJ ball_nil)) (by decide +kernel)
lemma zgL : V 16106189775 4295021063 (inpA 3967) 8 := trC 0x2417427031841c52066c860974b70c5cd58e54f4905d685979c7dd81e7df820861 zgK (by decide +kernel)
lemma zgM : V 16106189775 4295021063 (inpA 3935) 8 :=
  fun h => zgL (build_subset h (by decide +kernel))
lemma zgN : V 16110121920 4297380352 (inpA 3935) 8 :=
  fun h => zgv (build_subset h (by decide +kernel))
lemma zgO : V n37 n55 (inpA 4095) 5 := trC 0x815834844855074c854b8137d45557d6857 zbO (by decide +kernel)
lemma zgP : V n37 n55 (inpA 3935) 5 :=
  fun h => zgO (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zgQ : V n64 n41 (inpA 3935) 10 :=
  prove_submatASV (Q:=n0) (target:=n41) (ngoal:=11812741576) (m60:=n23) (guard:=0x20820) (binit:=0x24861) (lanes:=[(16106189775,9),(16110121920,9),(n37,6)]) (by decide +kernel) (bc zgM (bc zgN (bc zgP ball_nil))) (by decide +kernel)
lemma zgR : V 41886317031 4303771655 (inpA 3935) 10 := trC 0x1448462ca54c4505d68e2 zgQ (by decide +kernel)
lemma zgS : V n75 n25 (inpA 3967) 9 := trC 0x6411c43466c73cc74d zga (by decide +kernel)
lemma zgT : V n26 n76 (inpA 3967) 8 := trC 0x6826835cd54e5104925d355569a zfT (by decide +kernel)
lemma zgU : V 11995754507 33591299 (inpA 3967) 7 := trC 0x30260478570d58e5507135946567d785d7df860 za (by decide +kernel)
lemma zgV : V 45801971754 570589186 (inpA 3967) 7 := trC 0x7414421448c570660e5905526536147d76d97da71c85d85e8e2 za (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zgW : V 46892494891 n76 (inpA 3967) 9 :=
  prove_submatASV (Q:=n0) (target:=n76) (ngoal:=46321901608) (m60:=n1) (guard:=0x20820) (binit:=0x21860) (lanes:=[(n26,9),(11995754507,8),(45801971754,8)]) (by decide +kernel) (bc zgT (bc zgU (bc zgV ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zgX : V 46892497643 n25 (inpA 3967) 10 :=
  prove_submatASV (Q:=n0) (target:=n25) (ngoal:=46321901800) (m60:=n3) (guard:=0x820) (binit:=0x820) (lanes:=[(n75,10),(46892494891,10)]) (by decide +kernel) (bc zgS (bc zgW ball_nil)) (by decide +kernel)
lemma zgY : V 46892497643 n25 (inpA 3935) 10 :=
  fun h => zgX (build_subset h (by decide +kernel))
lemma zgZ : V 46903593707 581175811 (inpA 3967) 10 := trC 0x48d4ce5505d25d3554 zgX (by decide +kernel)
lemma zg0 : V 46903593707 581175811 (inpA 3935) 10 :=
  fun h => zgZ (build_subset h (by decide +kernel))
lemma zg1 : V 50176122926 4943167494 (inpA 3935) 10 := trC 0x7415c24431448c570668d50e4508116126535d67d77d86d97da6db71c85d7de8208618e2 zbT (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zg2 : V 1039404864 614731264 (inpA 3839) 9 :=
  prove_submatASV (Q:=n0) (target:=614731264) (ngoal:=424673600) (m60:=n10) (guard:=0x20) (binit:=0x20) (lanes:=[(494143296,9)]) (by decide +kernel) (bc zgn ball_nil) (by decide +kernel)
lemma zg3 : V 1005326016 581176832 (inpA 3967) 9 := trC 0x68868951469a zg2 (by decide +kernel)
lemma zg4 : V 1005326016 581176832 (inpA 3935) 9 :=
  fun h => zg3 (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zg5 : RootFreeV TARGET_FULL 68719476735 (inpA 3935) 14 [63,4032,258048,n12,n19,n27,n21,n22,n13,n14] :=
  quickRoot (Q:=n0) (target:=n0) (ngoal:=63775973880) (m60:=n91) (guard:=n38) (binit:=0x9238e38e3) (lanes:=[(16361780160,11),(41886317031,11),(46892497643,11),(46903593707,11),(50176122926,11),(1005326016,10)]) (by decide +kernel) (bc zgH (bc zgR (bc zgY (bc zg0 (bc zg1 (bc zg4 ball_nil)))))) (by decide +kernel)
lemma zg6 : V n31 n67 (inpA 3951) 10 := trC 0x3813023c33448478087c978a34d3ce3cf6936146d56566d969a7df860861 zec (by decide +kernel)
lemma zg7 : root 3951 :=
  killP (Ms:=n31) (Ks:=10) (by decide +kernel) zg6
lemma zg8 : V n7 n24 (inpA 3967) 8 := trC 0x68868951469a zgn (by decide +kernel)
lemma zg9 : V n7 n24 (inpA 3959) 8 :=
  fun h => zg8 (build_subset h (by decide +kernel))
lemma zha : V 732692523 581173251 (inpA 3967) 8 := trC 0x68268351469a zfT (by decide +kernel)
lemma zhb : V 732692523 581173251 (inpA 3959) 8 :=
  fun h => zha (build_subset h (by decide +kernel))
lemma zhc : V 988520506 581140482 (inpA 3967) 9 := trC 0x6433444c55063486c93ca54b50e74f4505d17527155d675a zgf (by decide +kernel)
lemma zhd : V 988520506 581140482 (inpA 3959) 9 :=
  fun h => zhc (build_subset h (by decide +kernel))
lemma zhe : V 855850227 570629123 (inpA 3967) 9 := trC 0x6411c46c53467076c828a3cb40c74d41071c zga (by decide +kernel)
lemma zhf : V n45 8391682 (inpA 3967) 6 := trC 0x2c15c21454861c74c85cb4cc5d35945d7 zk (by decide +kernel)
lemma zhg : V 838864050 570428418 (inpA 3967) 6 := trC 0x2815827045461c748864a58b64c653756757 zi (by decide +kernel)
lemma zhh : V 51118080 33816576 (inpA 3967) 3 := trC 0x4816044c764a653 zL (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zhi : V 869010675 579079171 (inpA 3967) 9 :=
  prove_submatASV (Q:=n0) (target:=579079171) (ngoal:=289931504) (m60:=n6) (guard:=0x20820) (binit:=0x258a2) (lanes:=[(n45,7),(838864050,7),(51118080,4)]) (by decide +kernel) (bc zhf (bc zhg (bc zhh ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zhj : V 869219571 579279875 (inpA 3967) 10 :=
  prove_submatASV (Q:=n0) (target:=579279875) (ngoal:=289939696) (m60:=n3) (guard:=0x820) (binit:=0x820) (lanes:=[(855850227,10),(869010675,10)]) (by decide +kernel) (bc zhe (bc zhi ball_nil)) (by decide +kernel)
lemma zhk : V 869219571 579279875 (inpA 3959) 10 :=
  fun h => zhj (build_subset h (by decide +kernel))
lemma zhl : V 6922266 2195458 (inpA 3967) 6 := trC 0x3c15424844853474c854b54e4d0551553594596 zk (by decide +kernel)
lemma zhm : V 6922266 2195458 (inpA 3959) 6 :=
  fun h => zhl (build_subset h (by decide +kernel))
lemma zhn : V 6817434 2098690 (inpA 3967) 6 := trC 0x2415424844851c74c84ca54b553594596 zk (by decide +kernel)
lemma zho : V 6817434 2098690 (inpA 3959) 6 :=
  fun h => zhn (build_subset h (by decide +kernel))
lemma zhp : V n46 35749888 (inpA 3967) 6 := trC 0x3c15426c53474c864b48e6504d14d35945967176da71c zk (by decide +kernel)
lemma zhq : V n46 35749888 (inpA 3959) 6 :=
  fun h => zhp (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zhr : V n8 n9 (inpA 3959) 12 :=
  prove_submatASV (Q:=n0) (target:=n9) (ngoal:=n77) (m60:=n78) (guard:=n74) (binit:=0x259658628e3) (lanes:=[(n7,9),(732692523,9),(988520506,10),(869219571,11),(6922266,7),(6817434,7),(n46,7)]) (by decide +kernel) (bc zg9 (bc zhb (bc zhd (bc zhk (bc zhm (bc zho (bc zhq ball_nil))))))) (by decide +kernel)
lemma zhs : root 3959 :=
  killP (Ms:=n8) (Ks:=12) (by decide +kernel) zhr
lemma zht : V 460173339 36016131 (inpA 3963) 10 := trC 0x68150238424558770824940a48d60e68f4905536d46957176d9 zd2 (by decide +kernel)
lemma zhu : root 3963 :=
  killP (Ms:=460173339) (Ks:=10) (by decide +kernel) zht
lemma zhv : V n18 580914690 (inpA 3965) 10 := trC 0x68260450548658750870928a3cb38c5cd48e74f7505536146d575675769a zd2 (by decide +kernel)
lemma zhw : root 3965 :=
  killP (Ms:=n18) (Ks:=10) (by decide +kernel) zhv
lemma zhx : V 7190235 2463235 (inpA 3966) 10 := trC 0x5412423c37047054c734968a68b48d4ce48f65055161361461665765969a zch (by decide +kernel)
lemma zhy : root 3966 :=
  killP (Ms:=7190235) (Ks:=10) (by decide +kernel) zhx
lemma zhz : V n26 n76 (inpA 3966) 8 :=
  fun h => zgT (build_subset h (by decide +kernel))
lemma zhA : V n18 580914690 (inpA 3967) 9 := trC 0x6431c44c55066c954b40c50e74f4105d171575a71c zgf (by decide +kernel)
lemma zhB : V n18 580914690 (inpA 3966) 9 :=
  fun h => zhA (build_subset h (by decide +kernel))
lemma zhC : V n33 570626051 (inpA 3967) 8 := trC 0x6c26c31046855cd54e5114925d355569a71c zfT (by decide +kernel)
lemma zhD : V n33 570626051 (inpA 3966) 8 :=
  fun h => zhC (build_subset h (by decide +kernel))
lemma zhE : V 460064475 n16 (inpA 3967) 9 := trC 0x5412426c54c764b617 zf3 (by decide +kernel)
lemma zhF : V 460064475 n16 (inpA 3966) 9 :=
  fun h => zhE (build_subset h (by decide +kernel))
lemma zhG : V n45 8391682 (inpA 3966) 6 :=
  fun h => zhf (build_subset h (by decide +kernel))
lemma zhH : V 45771 37379 (inpA 3966) 6 :=
  fun h => zcW (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zhI : V n8 n9 (inpA 3966) 12 :=
  prove_submatASV (Q:=n0) (target:=n9) (ngoal:=n77) (m60:=n78) (guard:=n38) (binit:=0x9658a38a3) (lanes:=[(n26,9),(n18,10),(n33,9),(460064475,10),(n45,7),(45771,7)]) (by decide +kernel) (bc zhz (bc zhB (bc zhD (bc zhF (bc zhG (bc zhH ball_nil)))))) (by decide +kernel)
lemma zhJ : V n7 n24 (inpA 3965) 8 :=
  fun h => zg8 (build_subset h (by decide +kernel))
lemma zhK : V 704645802 570427906 (inpA 4093) 6 := trC 0x415821441455461c74882ca2cb6537566d775c zi (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zhL : V n75 n25 (inpA 4093) 9 :=
  prove_submatASV (Q:=n0) (target:=n25) (ngoal:=151003368) (m60:=n1) (guard:=0x820820) (binit:=0x9618a2) (lanes:=[(184550091,7),(704645802,7),(587348195,8),(2145,4)]) (by decide +kernel) (bc zfZ (bc zhK (bc zC (bc zaV ball_nil)))) (by decide +kernel)
lemma zhM : V n75 n25 (inpA 3965) 9 :=
  fun h => zhL (build_subset h (by decide +kernel))
lemma zhN : V 855850227 570629123 (inpA 3965) 9 :=
  fun h => zhe (build_subset h (by decide +kernel))
lemma zhO : V n18 580914690 (inpA 3965) 9 :=
  fun h => zhA (build_subset h (by decide +kernel))
lemma zhP : V 6817434 2098690 (inpA 3965) 6 :=
  fun h => zhn (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zhQ : V n8 n9 (inpA 3965) 12 :=
  prove_submatASV (Q:=n0) (target:=n9) (ngoal:=n77) (m60:=n78) (guard:=n5) (binit:=0x258a28a3) (lanes:=[(n7,9),(n75,10),(855850227,10),(n18,10),(6817434,7)]) (by decide +kernel) (bc zhJ (bc zhM (bc zhN (bc zhO (bc zhP ball_nil))))) (by decide +kernel)
lemma zhR : V n26 n76 (inpA 3963) 8 :=
  fun h => zgT (build_subset h (by decide +kernel))
lemma zhS : V n33 570626051 (inpA 3963) 8 :=
  fun h => zhC (build_subset h (by decide +kernel))
lemma zhT : V 988520506 581140482 (inpA 3963) 9 :=
  fun h => zhc (build_subset h (by decide +kernel))
lemma zhU : V 460173339 36016131 (inpA 3967) 9 := trC 0x5016426433444c56c83493ca54b38d60e50f51049155371471571971a zgf (by decide +kernel)
lemma zhV : V 460173339 36016131 (inpA 3963) 9 :=
  fun h => zhU (build_subset h (by decide +kernel))
lemma zhW : V 184595136 33591808 (inpA 3967) 6 := trC 0x3c12426c534758a64b4cd48e6504d36176d96da zk (by decide +kernel)
lemma zhX : V 323825664 33886208 (inpA 3967) 6 := trC 0x3014826053474c864b64d4ce4d14d359471771a zk (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zhY : V 1005567680 581410304 (inpA 3967) 10 :=
  prove_submatASV (Q:=n0) (target:=581410304) (ngoal:=424157376) (m60:=n17) (guard:=0x820820) (binit:=0x8e38e1) (lanes:=[(n7,9),(184595136,7),(323825664,7),(n46,7)]) (by decide +kernel) (bc zg8 (bc zhW (bc zhX (bc zhp ball_nil)))) (by decide +kernel)
lemma zhZ : V 1005567680 581410304 (inpA 3963) 10 :=
  fun h => zhY (build_subset h (by decide +kernel))
lemma zh0 : V 6922266 2195458 (inpA 3963) 6 :=
  fun h => zhl (build_subset h (by decide +kernel))
lemma zh1 : V n46 35749888 (inpA 3963) 6 :=
  fun h => zhp (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zh2 : V n8 n9 (inpA 3963) 12 :=
  prove_submatASV (Q:=n0) (target:=n9) (ngoal:=n77) (m60:=n78) (guard:=n74) (binit:=0x259618a28e3) (lanes:=[(n26,9),(n33,9),(988520506,10),(460173339,10),(1005567680,11),(6922266,7),(n46,7)]) (by decide +kernel) (bc zhR (bc zhS (bc zhT (bc zhV (bc zhZ (bc zh0 (bc zh1 ball_nil))))))) (by decide +kernel)
lemma zh3 : V n7 n24 (inpA 3951) 8 :=
  fun h => zg8 (build_subset h (by decide +kernel))
lemma zh4 : V n26 n76 (inpA 3951) 8 :=
  fun h => zgT (build_subset h (by decide +kernel))
lemma zh5 : V n33 570626051 (inpA 3951) 8 :=
  fun h => zhC (build_subset h (by decide +kernel))
lemma zh6 : V n18 580914690 (inpA 3951) 9 :=
  fun h => zhA (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zh7 : V n8 n9 (inpA 3951) 12 :=
  prove_submatASV (Q:=n0) (target:=n9) (ngoal:=n77) (m60:=n78) (guard:=0x820820) (binit:=0x8a38e3) (lanes:=[(n7,9),(n26,9),(n33,9),(n18,10)]) (by decide +kernel) (bc zh3 (bc zh4 (bc zh5 (bc zh6 ball_nil)))) (by decide +kernel)
lemma zh8 : V 13312050 8585218 (inpA 3967) 6 := trC 0x4415c21454863474c85cb5ce4d15d24d3594 zk (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zh9 : RootFreeV TARGET_FULL n8 (inpA 3967) 12 [n19,n12,258048,4032,63] :=
  quickRoot (Q:=n0) (target:=n9) (ngoal:=n77) (m60:=n78) (guard:=n74) (binit:=0x259658a38e3) (lanes:=[(n7,9),(n26,9),(n33,9),(n18,10),(13312050,7),(6817434,7),(n46,7)]) (by decide +kernel) (bc zg8 (bc zgT (bc zhC (bc zhA (bc zh8 (bc zhn (bc zhp ball_nil))))))) (by decide +kernel)
lemma zia : RootFreeV TARGET_FULL n8 (inpA 3967) 12 [n12,258048,4032,63] :=
  undemandInput (by decide +kernel) zh7 zh9
lemma zib : RootFreeV TARGET_FULL n8 (inpA 3967) 12 [258048,4032,63] :=
  undemandInput (by decide +kernel) zhr zia
lemma zic : RootFreeV TARGET_FULL n8 (inpA 3967) 12 [4032,63] :=
  undemandInput (by decide +kernel) zh2 zib
lemma zid : RootFreeV TARGET_FULL n8 (inpA 3967) 12 [63] :=
  undemandInput (by decide +kernel) zhQ zic
lemma zie : RootFreeV TARGET_FULL n8 (inpA 3967) 12 [] :=
  undemandInput (by decide +kernel) zhI zid
lemma zif : V n8 n9 (inpA 3967) 12 :=
  subRefuteFrom_of_rootFreeV zie
lemma zig : root 3967 :=
  killP (Ms:=n8) (Ks:=12) (by decide +kernel) zif
lemma zih : V 13962052429 4297327109 (inpA 3999) 8 := trC 0x24154274370484570620750864960a80b74c75381581665975a79d861 zbK (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zii : V 13962105677 4297380357 (inpA 3999) 9 :=
  prove_submatASV (Q:=n0) (target:=4297380357) (ngoal:=9664725320) (m60:=n39) (guard:=0x20) (binit:=0x20) (lanes:=[(13962052429,9)]) (by decide +kernel) (bc zih ball_nil) (by decide +kernel)
lemma zij : V 39738300773 4303771653 (inpA 3999) 9 := trC 0x1448462ca54c4505d68e2 zii (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zik : V 40359057765 4907751429 (inpA 3999) 10 :=
  prove_submatASV (Q:=n0) (target:=4907751429) (ngoal:=35451306336) (m60:=n109) (guard:=0x20) (binit:=0x20) (lanes:=[(39738300773,10)]) (by decide +kernel) (bc zij ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zil : V 24702092736 4295230464 (inpA 3039) 8 :=
  prove_submatASV (Q:=n0) (target:=4295230464) (ngoal:=20406862272) (m60:=0x7ffffff) (guard:=0x20) (binit:=0x20) (lanes:=[(22554084672,8)]) (by decide +kernel) (bc zbB ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zim : V 33294124992 4297328128 (inpA 3039) 9 :=
  prove_submatASV (Q:=n0) (target:=4297328128) (ngoal:=28996796864) (m60:=n86) (guard:=0x20) (binit:=0x20) (lanes:=[(24702092736,9)]) (by decide +kernel) (bc zil ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zin : V 67662254016 4305718784 (inpA 3039) 10 :=
  prove_submatASV (Q:=n0) (target:=4305718784) (ngoal:=63356535232) (m60:=n109) (guard:=0x20) (binit:=0x20) (lanes:=[(33294124992,10)]) (by decide +kernel) (bc zim ball_nil) (by decide +kernel)
lemma zio : V 67662254016 4305718784 (inpA 3999) 10 := trC 0x5874c850954a48b5cc89f zin (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zip : V n64 n41 (inpA 3999) 10 :=
  prove_submatASV (Q:=n0) (target:=n41) (ngoal:=11812741576) (m60:=n23) (guard:=0x20) (binit:=0x20) (lanes:=[(13962105677,10)]) (by decide +kernel) (bc zii ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ziq : V 323826880 n42 (inpA 3063) 8 :=
  prove_submatASV (Q:=n0) (target:=n42) (ngoal:=289939648) (m60:=n2) (guard:=0x20) (binit:=0x20) (lanes:=[(n40,8)]) (by decide +kernel) (bc zbH ball_nil) (by decide +kernel)
lemma zir : V n7 n24 (inpA 3063) 8 := trC 0x60840a48b40d6ce5517146d6 ziq (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zis : V 1005326016 581176832 (inpA 3063) 9 :=
  prove_submatASV (Q:=n0) (target:=581176832) (ngoal:=424149184) (m60:=n10) (guard:=0x20) (binit:=0x20) (lanes:=[(n7,9)]) (by decide +kernel) (bc zir ball_nil) (by decide +kernel)
lemma zit : V 22554170709 4295316485 (inpA 3999) 9 := trC 0x7417036c550720864970a80b38c60d5cf55151475679761879981a89d8a1 zis (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ziu : V 24702186967 4295316487 (inpA 3999) 10 :=
  prove_submatASV (Q:=n0) (target:=4295316487) (ngoal:=20406870480) (m60:=n3) (guard:=0x20) (binit:=0x20) (lanes:=[(22554170709,10)]) (by decide +kernel) (bc zit ball_nil) (by decide +kernel)
lemma ziv : V n66 2360833 (inpA 4031) 7 := trC 0x5412428457076ca64b71479779985c89d8a2 za (by decide +kernel)
lemma ziw : V n66 2360833 (inpA 3999) 7 :=
  fun h => ziv (build_subset h (by decide +kernel))
lemma zix : V 184595147 33591811 (inpA 4095) 7 := trC 0x416423441c53476c83ca3cb58d54e4d0653614596659 zfy (by decide +kernel)
lemma ziy : V 184595147 33591811 (inpA 4031) 7 :=
  fun h => zix (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ziz : V 11995755211 33591811 (inpA 4031) 8 :=
  prove_submatASV (Q:=n0) (target:=33591811) (ngoal:=11962163400) (m60:=n39) (guard:=0x20) (binit:=0x20) (lanes:=[(184595147,8)]) (by decide +kernel) (bc ziy ball_nil) (by decide +kernel)
lemma ziA : V 11998593739 35914243 (inpA 4031) 8 := trC 0x48d4ce550553 ziz (by decide +kernel)
lemma ziB : V 11998593739 35914243 (inpA 3999) 8 :=
  fun h => ziA (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ziC : V 20724921536 n42 (inpA 3039) 8 :=
  prove_submatASV (Q:=n0) (target:=n42) (ngoal:=20691034304) (m60:=n86) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma ziD : V 20724843731 33817603 (inpA 3999) 8 := trC 0x4013423054c758848b34d6537146177df8a0 ziC (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ziE : V 53448278065 545521665 (inpA 2047) 6 :=
  prove_submatASV (Q:=n0) (target:=545521665) (ngoal:=52902756400) (m60:=n29) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma ziF : V 54539059250 578813954 (inpA 2047) 6 := trC 0x417826536147177587df ziE (by decide +kernel)
lemma ziG : V 54539059250 578813954 (inpA 2015) 6 :=
  fun h => ziF (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ziH : V 46892321472 570427904 (inpA 2015) 6 :=
  prove_submatASV (Q:=n0) (target:=570427904) (ngoal:=46321893568) (m60:=n29) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma ziI : V 63265308672 580911104 (inpA 2015) 6 := trC 0x5874c854a5cc7946165d761871979d89f ziH (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ziJ : V 63265308730 580911106 (inpA 2015) 8 :=
  prove_submatASV (Q:=n0) (target:=580911106) (ngoal:=62684397624) (m60:=n30) (guard:=0x820) (binit:=0x861) (lanes:=[(54539059250,7),(63265308672,7)]) (by decide +kernel) (bc ziG (bc ziI ball_nil)) (by decide +kernel)
lemma ziK : V 29451091995 35913731 (inpA 3999) 8 := trC 0x8c16426c47056067537587598de8df ziJ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ziL : V 29451093723 n16 (inpA 3999) 10 :=
  prove_submatASV (Q:=n0) (target:=n16) (ngoal:=29415178456) (m60:=0x7ffffffffffffffffffffff) (guard:=0x820820) (binit:=0x861862) (lanes:=[(n66,8),(11998593739,9),(20724843731,9),(29451091995,9)]) (by decide +kernel) (bc ziw (bc ziB (bc ziD (bc ziK ball_nil)))) (by decide +kernel)
lemma ziM : V 38168309795 n54 (inpA 3935) 7 := trC 0x30144234675a8e0 zf (by decide +kernel)
lemma ziN : V 41876093415 4295120903 (inpA 3967) 8 := trC 0x2c17427031841c52062076c86092ca74b70c5cd58e54f4925d68d979c7dd81e81f zgK (by decide +kernel)
lemma ziO : V 41876093415 4295120903 (inpA 3935) 8 :=
  fun h => ziN (build_subset h (by decide +kernel))
lemma ziP : V 1300 1028 (inpA 3839) 3 := trC 0x281243104185207 zL (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ziQ : V 6125015 349191 (inpA 3839) 8 :=
  prove_submatASV (Q:=n0) (target:=349191) (ngoal:=5775824) (m60:=n6) (guard:=0x20) (binit:=0x24) (lanes:=[(1300,4)]) (by decide +kernel) (bc ziP ball_nil) (by decide +kernel)
lemma ziR : V n56 4932503559 (inpA 3967) 8 := trC 0x810821455862072082cb50c68d60e64f7518137947d58d779981a75b81e820 ziQ (by decide +kernel)
lemma ziS : V n56 4932503559 (inpA 3935) 8 :=
  fun h => ziR (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ziT : V 24702185495 4295315463 (inpA 4087) 8 :=
  prove_submatASV (Q:=n0) (target:=4295315463) (ngoal:=20406870032) (m60:=n6) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma ziU : V 42530404800 4932655104 (inpA 3967) 8 := trC 0x7412c24438c58875885094cc68d50e8114926535947d78198da8db7de81f8a08e18e3 ziT (by decide +kernel)
lemma ziV : V 42530404800 4932655104 (inpA 3935) 8 :=
  fun h => ziU (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ziW : V n84 n85 (inpA 3935) 10 :=
  prove_submatASV (Q:=n0) (target:=n85) (ngoal:=37597749728) (m60:=n3) (guard:=0x820820) (binit:=0x861862) (lanes:=[(38168309795,8),(41876093415,9),(n56,9),(42530404800,9)]) (by decide +kernel) (bc ziM (bc ziO (bc ziS (bc ziV ball_nil)))) (by decide +kernel)
lemma ziX : V n84 n85 (inpA 3999) 10 := trC 0x411c764d60e68f7527df ziW (by decide +kernel)
lemma ziY : V n58 n82 (inpA 3999) 9 := trC 0x7416426836065d38df zF (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ziZ : V 42540625959 4941303815 (inpA 3999) 10 :=
  prove_submatASV (Q:=n0) (target:=4941303815) (ngoal:=37599322144) (m60:=n17) (guard:=0x20) (binit:=0x20) (lanes:=[(n58,10)]) (by decide +kernel) (bc ziY ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zi0 : RootFreeV TARGET_FULL 68719476735 (inpA 3999) 14 [63,4032,258048,n12,n19,n20,n21,n22,n13,n14] :=
  quickRoot (Q:=n0) (target:=n0) (ngoal:=63775973880) (m60:=n91) (guard:=n74) (binit:=0x238e38e38e3) (lanes:=[(40359057765,11),(67662254016,11),(n64,11),(24702186967,11),(29451093723,11),(n84,11),(42540625959,11)]) (by decide +kernel) (bc zik (bc zio (bc zip (bc ziu (bc ziL (bc ziX (bc ziZ ball_nil))))))) (by decide +kernel)
lemma zi1 : V 392000960 101012480 (inpA 4015) 10 := trC 0x5874c850948b40d719 zbF (by decide +kernel)
lemma zi2 : root 4015 :=
  killP (Ms:=392000960) (Ks:=10) (by decide +kernel) zi1
lemma zi3 : V n68 n69 (inpA 4023) 10 := trC n114 ze6 (by decide +kernel)
lemma zi4 : root 4023 :=
  killP (Ms:=n68) (Ks:=10) (by decide +kernel) zi3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zi5 : V 721423083 570427907 (inpA 2031) 8 :=
  prove_submatASV (Q:=n0) (target:=570427907) (ngoal:=150995176) (m60:=n4) (guard:=0x20) (binit:=0x24) (lanes:=[(553648161,4)]) (by decide +kernel) (bc zab ball_nil) (by decide +kernel)
lemma zi6 : V 318846163 33625091 (inpA 4027) 8 := trC 0x6411c474534670774828a6cb40c40d6ce6d171c75d zi5 (by decide +kernel)
lemma zi7 : V n59 67458048 (inpA 4027) 8 := trC 0x20750874968b38c64d5cf4d16935945d571771875969a71b75d zaN (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zi8 : V 704645802 570427906 (inpA 2031) 6 :=
  prove_submatASV (Q:=n0) (target:=570427906) (ngoal:=134217896) (m60:=0xfffff) (guard:=0x0) (binit:=0x0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma zi9 : V 12848241 8653825 (inpA 2039) 6 := trC 0x7417421046c564764828a6536d7758 zi8 (by decide +kernel)
lemma zja : V 971247168 547622400 (inpA 2039) 7 := trC 0x7076086c968a64b74c64d70e68f75275369671765871975a zaw (by decide +kernel)
lemma zjb : V 562298913 545521665 (inpA 2047) 4 := trC 0x5815465475ca74b593596617758759 zac (by decide +kernel)
lemma zjc : V 562298913 545521665 (inpA 2039) 4 :=
  fun h => zjb (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zjd : V 971247225 547622401 (inpA 2039) 9 :=
  prove_submatASV (Q:=n0) (target:=547622401) (ngoal:=423624824) (m60:=n6) (guard:=0x20820) (binit:=0x24862) (lanes:=[(12848241,7),(971247168,8),(562298913,5)]) (by decide +kernel) (bc zi9 (bc zja (bc zjc ball_nil))) (by decide +kernel)
lemma zje : V 6125015 349191 (inpA 4027) 9 := trC 0x2817427032041c51861c76c860970a74b74c5cd54e74f7117136d461575675775975c75d zjd (by decide +kernel)
lemma zjf : V 839065650 570621954 (inpA 4091) 6 := trC 0x4158214454634744a40b48e65375671775d zi (by decide +kernel)
lemma zjg : V 839065650 570621954 (inpA 2043) 6 :=
  fun h => zjf (build_subset h (by decide +kernel))
lemma zjh : V 886259764 612581380 (inpA 2043) 7 := trC 0x64360534660758870940c64d50e68f65169265571771865971a75b zaw (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zji : V 920346678 646135814 (inpA 2043) 9 :=
  prove_submatASV (Q:=n0) (target:=646135814) (ngoal:=274210864) (m60:=n1) (guard:=0x20820) (binit:=0x218a2) (lanes:=[(n15,7),(839065650,7),(886259764,8)]) (by decide +kernel) (bc zep (bc zjg (bc zjh ball_nil))) (by decide +kernel)
lemma zjj : V 391999511 101011463 (inpA 4027) 9 := trC 0x7416426837056065cd5d25d3 zji (by decide +kernel)
lemma zjk : V n72 n73 (inpA 4031) 6 := trC 0x6413444c560730a48b58d54e48f69359461569661769a zi (by decide +kernel)
lemma zjl : V n72 n73 (inpA 4027) 6 :=
  fun h => zjk (build_subset h (by decide +kernel))
lemma zjm : V 323826880 n42 (inpA 4027) 7 :=
  fun h => zdt (build_subset h (by decide +kernel))
lemma zjn : V 85217280 67391488 (inpA 4031) 4 := trC 0x60730a48b58d54f693695697699 zac (by decide +kernel)
lemma zjo : V 85217280 67391488 (inpA 4027) 4 :=
  fun h => zjn (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zjp : V n60 n61 (inpA 4027) 11 :=
  prove_submatASV (Q:=n0) (target:=n61) (ngoal:=290988496) (m60:=n23) (guard:=n74) (binit:=0x268e48618a2) (lanes:=[(318846163,9),(n59,9),(6125015,10),(391999511,10),(n72,7),(323826880,8),(85217280,5)]) (by decide +kernel) (bc zi6 (bc zi7 (bc zje (bc zjj (bc zjl (bc zjm (bc zjo ball_nil))))))) (by decide +kernel)
lemma zjq : root 4027 :=
  killP (Ms:=n60) (Ks:=11) (by decide +kernel) zjp
lemma zjr : V n40 33817600 (inpA 4029) 7 := trC 0x4c788858948b65381471561779971a79d89f8a1 zbB (by decide +kernel)
lemma zjs : V 5059795 332803 (inpA 4029) 8 := trC 0x8c18027854c774858968b48c60d5ce5118138147958d88d979b8de8df8e1 zQ (by decide +kernel)
lemma zjt : V 318846163 33625091 (inpA 4029) 8 := trC 0x6411c534670740c74d40e zbK (by decide +kernel)
lemma zju : V 1105 1025 (inpA 4093) 3 := trC 0x10424528a zL (by decide +kernel)
lemma zjv : V 1105 1025 (inpA 4029) 3 :=
  fun h => zju (build_subset h (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zjw : V 323826899 33887235 (inpA 4029) 10 :=
  prove_submatASV (Q:=n0) (target:=33887235) (ngoal:=289939664) (m60:=n10) (guard:=0x820820) (binit:=0x9a1862) (lanes:=[(n40,8),(5059795,9),(318846163,9),(1105,4)]) (by decide +kernel) (bc zjr (bc zjs (bc zjt (bc zjv ball_nil)))) (by decide +kernel)
lemma zjx : root 4029 :=
  killP (Ms:=323826899) (Ks:=10) (by decide +kernel) zjw
lemma zjy : V 664694823 646336519 (inpA 4030) 10 := trC 0x74164268360644d5d3 z6 (by decide +kernel)
lemma zjz : root 4030 :=
  killP (Ms:=664694823) (Ks:=10) (by decide +kernel) zjy
lemma zjA : V 2817503528128 68719739904 av10 7 := trC 0x4c14cb4c54e54c74c64e84c84c44d74c24d34c3a49 zba (by decide +kernel)
lemma zjB : V 2886223529280 n89 av10 7 := trC 0x50150b50552650750652850852a509504517502513503 zba (by decide +kernel)
lemma zjC : V 2817822294016 549789630464 av10 7 := trC 0x5815935834c27047197066459c79e59c8a49 zba (by decide +kernel)
lemma zjD : V 3367841562659 3299105308675 av10 7 := trC 0x64164664565e642644603907a08a49 za6 (by decide +kernel)
lemma zjE : V 3367841564864 2199593682944 av10 7 := trC 0x2c11821991851a51891aa18818319a1861a9744 zbf (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zjF : V 4095 2732 [7,56,448,658,1316] 8 :=
  checkBare (p:=n4) (by decide) (by decide +kernel)
lemma zjG : V 2817817392320 2267776357376 av10 8 := packProof zjF (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zjH : V 4095 881 av27 8 :=
  checkBare (p:=n4) (by decide) (by decide +kernel)
lemma zjI : V 3475711983653 1103815245829 av10 8 := trC 0x5c15c95e45c25d35c75df5c85e15c5143504a0aa26a0ba4c zjH (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zjJ : V 2047 403 [268,560,1216,85,170] 8 :=
  checkBare (p:=0x3fffffff) (by decide) (by decide +kernel)
lemma zjK : V 618799039680 618509108224 av10 8 := trC 0x9c19d39c99e59c29d49c49d99cb9c59da9c89c69dd9c79ca583 zjJ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zjL : V 65535 3735 [15,240,3840,4642,9284,18568] 8 :=
  checkBare (p:=n6) (by decide) (by decide +kernel)
lemma zjM : V 1048335 59655 av28 8 := packProof zjL (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zjN : V 65535 3741 [15,240,3840,4642,9284,18568] 8 :=
  checkBare (p:=n6) (by decide) (by decide +kernel)
lemma zjO : V 1048560 59856 av28 8 := packProof zjN (by decide +kernel)
lemma zjP : V 751479 24919 av28 8 := trC 0x38138938638b38439138e38238839238d38338738a38538c394 zbn (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zjQ : V 1048575 59863 av28 10 :=
  prove_submatASV (Q:=59863) (target:=59863) (ngoal:=988712) (m60:=n3)
    (guard:=0x20820) (binit:=0x21861) (lanes:=[(1048335,9),(1048560,9),(751479,9)])
    (by decide +kernel) (bc zjM (bc zjO (bc zjP ball_nil))) (by decide +kernel)
lemma zjR : V 3505358008359 646336519 av10 10 := packProof zjQ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zjS : root 4031 :=
  extension 4031 6 av10 (extendInputs 4031 av10)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2817503528128,68719739904,7),(2886223529280,n89,7),(2817822294016,549789630464,7),(3367841562659,3299105308675,7),(3367841564864,2199593682944,7),(2817817392320,2267776357376,8),(3475711983653,1103815245829,8),(618799039680,618509108224,8),(3505358008359,646336519,10)]) (by decide +kernel) (bc zjA (bc zjB (bc zjC (bc zjD (bc zjE (bc zjG (bc zjI (bc zjK (bc zjR ball_nil))))))))))
lemma zjT : V 2891588043072 141734182912 av11 7 := trC 0x20121320522620720422120321f20622820822a502 zba (by decide +kernel)
lemma zjU : V 2907698103552 554050782208 av11 7 := trC 0x50150b50552350652650852a5095028038178049c7 zba (by decide +kernel)
lemma zjV : V 2820720558083 n63 av11 7 := trC 0x41044054043053046060785907a48a68a49 zbf (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zjW : V 4095 2603 av27 8 :=
  checkBare (p:=n4) (by decide) (by decide +kernel)
lemma zjX : V 2829312589835 2267745091587 av11 8 := packProof zjW (by decide +kernel)
lemma zjY : V 709748852032 691489997824 av11 8 := trC 0x9c19d39c59e19c99c49df9ca94295594395794794696394b948 zjJ (by decide +kernel)
lemma zjZ : V 2900180075328 2753076396544 av11 8 := trC 0x54155354754856654b56854a54255554455f549545561546562543a4c zcB (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zj0 : V 65535 17580 av23 8 :=
  checkBare (p:=n11) (by decide) (by decide +kernel)
lemma zj1 : V 1013623 270932 av12 8 := packProof zj0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zj2 : V 65535 17836 av23 8 :=
  checkBare (p:=n1) (by decide) (by decide +kernel)
lemma zj3 : V 1031099 273048 av12 8 := packProof zj2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zj4 : V 65535 16702 av23 8 :=
  checkBare (p:=n1) (by decide) (by decide +kernel)
lemma zj5 : V 1039837 264412 av12 8 := packProof zj4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zj6 : V 511 150 [67,140,21,42] 5 :=
  checkBare (p:=0xfffff) (by decide) (by decide +kernel)
lemma zj7 : V 878086 270852 av12 5 := packProof zj6 (by decide +kernel)
lemma zj8 : V 943712 270912 av12 5 := packProof zj6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zj9 : V 1048575 273116 av12 10 :=
  prove_submatASV (Q:=273116) (target:=273116) (ngoal:=775459) (m60:=n3)
    (guard:=n5) (binit:=0x24921861) (lanes:=[(1013623,9),(1031099,9),(1039837,9),(878086,6),(943712,6)])
    (by decide +kernel) (bc zj1 (bc zj3 (bc zj5 (bc zj7 (bc zj8 ball_nil))))) (by decide +kernel)
lemma zka : V 4034814806848 1104421325312 av11 10 := packProof zj9 (by decide +kernel)
lemma zkb : V 489343 225856 av17 8 := trC 0x20121021320821120220a20420b20720f30330c312305346 zj4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zkc : V 65535 15904 [57352,7172,898,37440,18720,9360] 8 :=
  checkBare (p:=n11) (by decide) (by decide +kernel)
lemma zkd : V 908767 120896 av17 8 := packProof zkc (by decide +kernel)
lemma zke : V 978671 191040 av17 8 := trC 0x4c14d04c34cc4c24cb4c84cd44444a44534648748f489 zj4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zkf : V 32767 604 av32 8 :=
  checkBare (p:=n86) (by decide) (by decide +kernel)
lemma zkg : V 987131 199232 av17 8 := trC 0x20120f21420820c20420e21320620b20220d21220720a203211205 zkf (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zkh : V 4095 976 [3588,450,2336,1168,584] 6 :=
  checkBare (p:=n2) (by decide) (by decide +kernel)
lemma zki : V 975085 188480 av17 6 := packProof zkh (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zkj : V 32767 32032 [30724,1922,17472,8736,4368,2184] 7 :=
  checkBare (p:=n10) (by decide) (by decide +kernel)
lemma zkk : V 65527 64064 av17 7 := packProof zkj (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zkl : V 1048575 260672 av17 10 :=
  prove_submatASV (Q:=260672) (target:=260672) (ngoal:=787903) (m60:=n3)
    (guard:=n38) (binit:=0x8a3861861) (lanes:=[(489343,9),(908767,9),(978671,9),(987131,9),(975085,7),(65527,8)])
    (by decide +kernel) (bc zkb (bc zkd (bc zke (bc zkg (bc zki (bc zkk ball_nil)))))) (by decide +kernel)
lemma zkm : V 3192242165568 4297446912 av11 10 := trC 0xa41a55a4ba51a4da50a4ea67a43a57a49a53a4ca66a44a5fa48a63a45a61a47a549c29d69ca9d2846 zkl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zkn : V 65535 9716 av23 8 :=
  checkBare (p:=n6) (by decide) (by decide +kernel)
lemma zko : V 29638527398 2224556320 av18 8 := packProof zkn (by decide +kernel)
lemma zkp : V 32859908480 2224687360 av18 8 := trC 0x34135234335534834435834934535a34a36038239438739e38c38639b38b3a138d3a2890 zkn (by decide +kernel)
lemma zkq : V 23035236381 67145752 av18 8 := packProof zkf (by decide +kernel)
lemma zkr : V 23437987893 67244080 av18 8 := trC 0x8209108809b08a09e08b09f08d08508409208709908909d08c0a108e0a308f086 zkf (by decide +kernel)
abbrev zks : List St :=
  rootsF n34 [] n47 0x820820 0x924924 13 (mkInpwF n34 n48 [(29638527398,9),(32859908480,9),(23035236381,9),(23437987893,9)] av18)
abbrev zkt (fuel : Nat) (s : St) : Bool :=
  !noptF n34 n48 32135012487 n47 0x820820 fuel s.ls s.pz s.ws
abbrev zku : List St := zks.flatMap (kidsL n34 n47 0x820820 12)
abbrev zkv : List St := zku.flatMap (kidsL n34 n47 0x820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zkw : (zkv.drop 180).all (zkt 11) = true := (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zkx : ((zkv.drop 149).take 31).all (zkt 11) = true := (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zky : ((zkv.drop 111).take 38).all (zkt 11) = true := (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zkz : ((zkv.drop 54).take 57).all (zkt 11) = true := (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zkA : ((zkv.drop 26).take 28).all (zkt 11) = true := (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zkB : ((zkv.drop 13).take 13).all (zkt 11) = true := (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zkC : ((zkv.drop 0).take 13).all (zkt 11) = true := (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zkD : zku.all (zkt 12) = true :=
  expandR n34 n48 32135012487 n47 0x820820 9 zku (by decide +kernel) (glueSlice (xs:=zkv) (d:=0) (n:=13) zkC (glueSlice (xs:=zkv) (d:=13) (n:=13) zkB (glueSlice (xs:=zkv) (d:=26) (n:=28) zkA (glueSlice (xs:=zkv) (d:=54) (n:=57) zkz (glueSlice (xs:=zkv) (d:=111) (n:=38) zky (glueSlice (xs:=zkv) (d:=149) (n:=31) zkx zkw))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zkE : zks.all (zkt 13) = true :=
  expandR n34 n48 32135012487 n47 0x820820 10 zks (by decide +kernel) zkD
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zkF : V n34 n48 av18 13 :=
  prove_submatASV (Q:=n48) (target:=n48) (ngoal:=32135012487) (m60:=n47)
    (guard:=0x820820) (binit:=0x924924) (lanes:=[(29638527398,9),(32859908480,9),(23035236381,9),(23437987893,9)])
    (by decide +kernel) (bc zko (bc zkp (bc zkq (bc zkr ball_nil)))) zkE
lemma zkG : V 4329327034304 279821409792 av11 13 := packProof zkF (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zkH : root 4063 :=
  extension 4063 6 av11 (extendInputs 4063 av11)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2891588043072,141734182912,7),(2907698103552,554050782208,7),(2820720558083,n63,7),(2829312589835,2267745091587,8),(709748852032,691489997824,8),(2900180075328,2753076396544,8),(4034814806848,1104421325312,10),(3192242165568,4297446912,10),(4329327034304,279821409792,13)]) (by decide +kernel) (bc zjT (bc zjU (bc zjV (bc zjX (bc zjY (bc zjZ (bc zka (bc zkm (bc zkG ball_nil))))))))))
lemma zkI : V 2611390460096 n92 av4 7 := trC 0x1c11cd1c51e61c71c41da1c31d91c61e7342a49 zba (by decide +kernel)
lemma zkJ : V n93 n94 av4 7 := trC 0x1c11d31c51e61c71c41da1c31d91c61e84c2a49 zba (by decide +kernel)
lemma zkK : V 3023742193664 2748846460928 av4 7 := trC 0x30148248f4844954854994836869879c8a49 za6 (by decide +kernel)
lemma zkL : V 2886524732544 549789369344 av4 7 := trC 0x4c14cb4c54dd4c64e64c84c26436576449c7a49 zba (by decide +kernel)
lemma zkM : V 2818060845089 2268288253953 av4 7 := trC 0x48148260361860414515e9c79e59c8a49 za6 (by decide +kernel)
lemma zkN : V 3023759237120 824734400512 av4 7 := trC 0x3414c24cf4c44d54c54da4c36869879c8a49 zbd (by decide +kernel)
lemma zkO : V 2542771671049 2199023292417 av4 7 := trC 0x3c13c63dc3c23cd3c43c36059879a59899aa988 zbf (by decide +kernel)
lemma zkP : V 2405886331562 69289904642 av4 8 := packProof zjH (by decide +kernel)
lemma zkQ : V n95 2473934754304 av4 8 := trC 0x3c13cd3c73c83c53da3c63dc3c324224e24425924926624b267a4c zcB (by decide +kernel)
lemma zkR : V n95 2611373707776 av4 8 := packProof zbj (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zkS : V 65535 3427 av23 8 :=
  checkBare (p:=n1) (by decide) (by decide +kernel)
lemma zkT : V 1031099 43395 av12 8 := packProof zkS (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zkU : V 32767 2755 av32 8 :=
  checkBare (p:=n39) (by decide) (by decide +kernel)
lemma zkV : V 782591 41155 av12 8 := packProof zkU (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zkW : V 32767 2771 av32 8 :=
  checkBare (p:=n10) (by decide) (by decide +kernel)
lemma zkX : V 917263 44291 av12 8 := packProof zkW (by decide +kernel)
lemma zkY : V 948080 9536 av12 6 := trC 0x18118d18918819318b18218e18618419218a1853834cc zcM (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zkZ : V 1048575 44483 av12 10 :=
  prove_submatASV (Q:=44483) (target:=44483) (ngoal:=1004092) (m60:=n3)
    (guard:=0x820820) (binit:=0x8e1861) (lanes:=[(1031099,9),(782591,9),(917263,9),(948080,7)])
    (by decide +kernel) (bc zkT (bc zkV (bc zkX (bc zkY ball_nil)))) (by decide +kernel)
lemma zk0 : V 2955670194923 581175811 av4 10 := packProof zkZ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zk1 : root 4079 :=
  extension 4079 6 av4 (extendInputs 4079 av4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2611390460096,n92,7),(n93,n94,7),(3023742193664,2748846460928,7),(2886524732544,549789369344,7),(2818060845089,2268288253953,7),(3023759237120,824734400512,7),(2542771671049,2199023292417,7),(2405886331562,69289904642,8),(n95,2473934754304,8),(n95,2611373707776,8),(2955670194923,581175811,10)]) (by decide +kernel) (bc zkI (bc zkJ (bc zkK (bc zkL (bc zkM (bc zkN (bc zkO (bc zkP (bc zkQ (bc zkR (bc zk0 ball_nil))))))))))))
lemma zk2 : V n93 n94 av7 7 := trC 0x1811931831991821941861a818818419a1851a6a49 zba (by decide +kernel)
lemma zk3 : V 2886507693120 n96 av7 7 := trC 0x60160b60561d6041821931831971861a61881a8a49 zba (by decide +kernel)
lemma zk4 : V 2818077884450 2268321546242 av7 7 := trC 0x64165464365864664565e6449c79e59c8a49 za6 (by decide +kernel)
lemma zk5 : V 3851563040768 1099545444352 av7 7 := trC 0x7817937837997827947867a078479a785a07a28a08a49 zba (by decide +kernel)
lemma zk6 : V 3372624379909 3302830112773 av7 7 := trC 0x81084095802813806785907a08a49 za6 (by decide +kernel)
lemma zk7 : V 3373698383878 2203318222854 av7 7 := trC 0x410547c37c47d57c5806907a48a69a49 zbf (by decide +kernel)
lemma zk8 : V 2405188240985 68721837569 av7 8 := trC 0x10211310710410311610912610b246257248265a4c zjH (by decide +kernel)
lemma zk9 : V 2405188503194 2267744830978 av7 8 := trC 0x5815945875a558a58610210810912610b103116104a4c zjF (by decide +kernel)
lemma zla : V 687518516416 687228584960 av7 8 := trC 0x9c19d39c99e69c29d49ca60361760b60860661d607604645 zjJ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zlb : V 65535 171 av29 8 :=
  checkBare (p:=n30) (by decide) (by decide +kernel)
lemma zlc : V 1031099 659 av13 8 := packProof zlb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zld : V 65535 1195 av29 8 :=
  checkBare (p:=n11) (by decide) (by decide +kernel)
lemma zle : V 1039837 17557 av13 8 := packProof zld (by decide +kernel)
lemma zlf : V 724991 1687 av13 8 := trC 0x24124824624324b2c42c52c92c744d45144e4cf zcK (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zlg : V 32767 1175 av19 8 :=
  checkBare (p:=n39) (by decide) (by decide +kernel)
lemma zlh : V 913663 16535 av13 8 := packProof zlg (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zli : V 1048575 18071 av13 10 :=
  prove_submatASV (Q:=18071) (target:=18071) (ngoal:=1030504) (m60:=n17)
    (guard:=0x820820) (binit:=0x861861) (lanes:=[(1031099,9),(1039837,9),(724991,9),(913663,9)])
    (by decide +kernel) (bc zlc (bc zle (bc zlf (bc zlh ball_nil)))) (by decide +kernel)
lemma zlj : V 3933371891727 n69 av7 10 := packProof zli (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zlk : root 4087 :=
  extension 4087 6 av7 (extendInputs 4087 av7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(n93,n94,7),(2886507693120,n96,7),(2818077884450,2268321546242,7),(3851563040768,1099545444352,7),(3372624379909,3302830112773,7),(3373698383878,2203318222854,7),(2405188240985,68721837569,8),(2405188503194,2267744830978,8),(687518516416,687228584960,8),(3933371891727,n69,10)]) (by decide +kernel) (bc zk2 (bc zk3 (bc zk4 (bc zk5 (bc zk6 (bc zk7 (bc zk8 (bc zk9 (bc zla (bc zlj ball_nil)))))))))))
lemma zll : V 2542625431570 274877972482 av3 7 := trC 0x58158e5861024034c49879a5988a49 zba (by decide +kernel)
lemma zlm : V 2817548890115 2748812627971 av3 7 := trC 0x4104404e04304d04605a6059079c8a49 za6 (by decide +kernel)
lemma zln : V 2886268367040 n92 av3 7 := trC 0x18118d18319918218e1861a818818419a1851a6a49 zba (by decide +kernel)
lemma zlo : V 2818069110818 2268313288706 av3 7 := trC 0x64164e64365264664565e6449c79e59c8a49 za6 (by decide +kernel)
lemma zlp : V 2542625964052 343597465604 av3 7 := trC 0x10110f106117102111103104115907988a49 zbd (by decide +kernel)
lemma zlq : V 2886301929792 687261896704 av3 7 := trC 0x20120d20822a18218f9439599456849c6 zbd (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zlr : V 4095 2475 av20 8 :=
  checkBare (p:=n2) (by decide) (by decide +kernel)
lemma zls : V 2818085892131 2199593816067 av3 8 := packProof zlr (by decide +kernel)
lemma zlt : V 2886436180800 549822976512 av3 8 := trC 0x18118d18319018619c18519b1881a618a18419918218f1899cba4c zbh (by decide +kernel)
lemma zlu : V 2542628093980 68721688580 av3 8 := trC 0x58158f58910211010611110310811610450798a9a598ba4c zbh (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zlv : V 131071 66531 [69639,73784,19968,66121,1170,2340] 9 :=
  checkBare (p:=n97) (by decide) (by decide +kernel)
lemma zlw : V 7078111696213 4398046860293 av3 9 := packProof zlv (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zlx : V 131071 1379 [69639,73784,19968,66121,1170,2340] 8 :=
  checkBare (p:=n110) (by decide) (by decide +kernel)
lemma zly : V 2079675 10627 av24 8 := packProof zlx (by decide +kernel)
lemma zlz : V 917263 27911 av24 8 := trC 0x4104a04304705304e3c52c62d12cd2cb2c9388394 zbn (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zlA : V 32767 1752 av19 8 :=
  checkBare (p:=n39) (by decide) (by decide +kernel)
lemma zlB : V 983024 28032 av24 8 := packProof zlA (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zlC : V 4095 419 av27 6 :=
  checkBare (p:=n2) (by decide) (by decide +kernel)
lemma zlD : V 724718 3206 av24 6 := packProof zlC (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zlE : V 2097151 28039 av24 10 :=
  prove_submatASV (Q:=28039) (target:=28039) (ngoal:=2069112) (m60:=n98)
    (guard:=0x820820) (binit:=0x8e1861) (lanes:=[(2079675,9),(917263,9),(983024,9),(724718,7)])
    (by decide +kernel) (bc zly (bc zlz (bc zlB (bc zlD ball_nil)))) (by decide +kernel)
lemma zlF : V 7353235731407 100717063 av3 10 := packProof zlE (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zlG : V 4095 3755 av20 7 :=
  checkBare (p:=n29) (by decide) (by decide +kernel)
lemma zlH : V 30583 29267 av19 7 := packProof zlG (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zlI : V 4095 4011 av20 7 :=
  checkBare (p:=0x7ffffff) (by decide) (by decide +kernel)
lemma zlJ : V 31675 31379 av19 7 := packProof zlI (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zlK : V 63 57 [19,5,10] 4 :=
  checkBare (p:=0xff) (by decide) (by decide +kernel)
lemma zlL : V 20582 20546 av19 4 := packProof zlK (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zlM : V 32767 31443 av19 9 :=
  prove_submatASV (Q:=31443) (target:=31443) (ngoal:=1324) (m60:=n86)
    (guard:=0x20820) (binit:=0x24861) (lanes:=[(30583,8),(31675,8),(20582,5)])
    (by decide +kernel) (bc zlH (bc zlJ (bc zlL ball_nil))) (by decide +kernel)
lemma zlN : V 2818220142635 2818069139459 av3 9 := packProof zlM (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zlO : root 4091 :=
  extension 4091 7 av3 (extendInputs 4091 av3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2542625431570,274877972482,7),(2817548890115,2748812627971,7),(2886268367040,n92,7),(2818069110818,2268313288706,7),(2542625964052,343597465604,7),(2886301929792,687261896704,7),(2818085892131,2199593816067,8),(2886436180800,549822976512,8),(2542628093980,68721688580,8),(7078111696213,4398046860293,9),(7353235731407,100717063,10),(2818220142635,2818069139459,9)]) (by decide +kernel) (bc zll (bc zlm (bc zln (bc zlo (bc zlp (bc zlq (bc zls (bc zlt (bc zlu (bc zlw (bc zlF (bc zlN ball_nil)))))))))))))
lemma zlP : V n99 n100 av8 7 := trC 0x48148248a4864a54884a7487483544545a49 za6 (by decide +kernel)
lemma zlQ : V n101 274877907970 av8 7 := trC 0x58158b5835945841021c61e5987a49 zba (by decide +kernel)
lemma zlR : V 3023946646592 n96 av8 7 := trC 0x70170b7037177027137056041861a71881a8a49 zba (by decide +kernel)
lemma zlS : V 2818068973730 2268313159682 av8 7 := trC 0x64164c6466456656486437449c7a49 za6 (by decide +kernel)
lemma zlT : V 3859195888256 1099545182720 av8 7 := trC 0x84184a84385c84285a8457c41c61e8a07a49 zba (by decide +kernel)
lemma zlU : V 2542621425859 n63 av8 7 := trC 0x4104405404305304606704906a0481851a5 zbf (by decide +kernel)
lemma zlV : V n102 2199056809987 av8 7 := trC 0x18218419a1861a81891aa1881851a5603 zbf (by decide +kernel)
lemma zlW : V 824957469888 824667538432 av8 8 := trC 0x98199398599a98898b9899c29d49c79ca583704719706 zjJ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zlX : V 65535 4977 av29 9 :=
  checkBare (p:=n1) (by decide) (by decide +kernel)
lemma zlY : V 3964993014572 73618426372 av8 9 := packProof zlX (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zlZ : V 4095 241 av20 7 :=
  checkBare (p:=n2) (by decide) (by decide +kernel)
lemma zl0 : V 724445 1473 av13 7 := packProof zlZ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zl1 : V 65535 1123 av29 8 :=
  checkBare (p:=n30) (by decide) (by decide +kernel)
lemma zl2 : V 1031099 8579 av13 8 := packProof zl1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zl3 : V 32767 604 [4336,12032,273,546,1092,2184] 8 :=
  checkBare (p:=n86) (by decide) (by decide +kernel)
lemma zl4 : V 983024 9664 av13 8 := packProof zl3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zl5 : V 4095 355 av20 6 :=
  checkBare (p:=n2) (by decide) (by decide +kernel)
lemma zl6 : V 722807 1347 av13 6 := packProof zl5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zl7 : V 4095 177 av20 6 :=
  checkBare (p:=n29) (by decide) (by decide +kernel)
lemma zl8 : V 724718 1218 av13 6 := packProof zl7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zl9 : V 1048575 9667 av13 10 :=
  prove_submatASV (Q:=9667) (target:=9667) (ngoal:=1038908) (m60:=0x7ffffffffffffffffffffff)
    (guard:=n5) (binit:=0x238e1862) (lanes:=[(724445,8),(1031099,9),(983024,9),(722807,7),(724718,7)])
    (by decide +kernel) (bc zl0 (bc zl2 (bc zl4 (bc zl6 (bc zl8 ball_nil))))) (by decide +kernel)
lemma zma : V 3092836517595 n16 av8 10 := packProof zl9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zmb : root 4093 :=
  extension 4093 6 av8 (extendInputs 4093 av8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(n99,n100,7),(n101,274877907970,7),(3023946646592,n96,7),(2818068973730,2268313159682,7),(3859195888256,1099545182720,7),(2542621425859,n63,7),(n102,2199056809987,7),(824957469888,824667538432,8),(3964993014572,73618426372,9),(3092836517595,n16,10)]) (by decide +kernel) (bc zlP (bc zlQ (bc zlR (bc zlS (bc zlT (bc zlU (bc zlV (bc zlW (bc zlY (bc zma ball_nil)))))))))))
lemma zmc : V n99 n100 av5 7 := trC 0x5415465655485675475452420c30d3a49 za6 (by decide +kernel)
lemma zmd : V 2611343310860 2473903308804 av5 7 := trC 0x3c13cf3c43c33c63d63c2505947988a49 za6 (by decide +kernel)
lemma zme : V n101 274877907970 av5 7 := trC 0x4c14cb4c54c64e54c84c24c3584987a49 zba (by decide +kernel)
lemma zmf : V 2817649541705 549755814401 av5 7 := trC 0x60160318218a18519c1841861a51881a8a49 zba (by decide +kernel)
lemma zmg : V 2405181698243 206158434307 av5 7 := trC 0x1811c290390d90490e905946a49 zbd (by decide +kernel)
lemma zmh : V n102 618508845059 av5 7 := trC 0x1c11829039199056449c6a49 zbd (by decide +kernel)
lemma zmi : V 2542626932248 2199025354240 av5 7 := trC 0x28128a284285282583596586907a48a67a49 zbf (by decide +kernel)
lemma zmj : V 755964588227 68753035267 av5 8 := packProof zjJ (by decide +kernel)
lemma zmk : V 2611347038234 2611342311426 av5 8 := trC 0x58158e58558759458258859658359058659158458998a9a698ba4c zbj (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zml : V 65535 3427 [4152,8640,19968,585,1170,2340] 9 :=
  checkBare (p:=n1) (by decide) (by decide +kernel)
lemma zmm : V 3092972832995 579078147 av5 9 := packProof zml (by decide +kernel)
lemma zmn : V 2955524847843 n28 av5 9 := packProof zml (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zmo : root 4094 :=
  extension 4094 6 av5 (extendInputs 4094 av5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(n99,n100,7),(2611343310860,2473903308804,7),(n101,274877907970,7),(2817649541705,549755814401,7),(2405181698243,206158434307,7),(n102,618508845059,7),(2542626932248,2199025354240,7),(755964588227,68753035267,8),(2611347038234,2611342311426,8),(3092972832995,579078147,9),(2955524847843,n28,9)]) (by decide +kernel) (bc zmc (bc zmd (bc zme (bc zmf (bc zmg (bc zmh (bc zmi (bc zmj (bc zmk (bc zmm (bc zmn ball_nil))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zmp : V 8191 8164 [4163,140,4400,533,5162] 7 :=
  checkBare (p:=n4) (by decide) (by decide +kernel)
lemma zmq : V 869306750730560 869305675939840 av0 7 := packProof zmp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zmr : V 1023 628 av30 7 :=
  checkBare (p:=0x1ffffff) (by decide) (by decide +kernel)
lemma zms : V 343047627924352 290271069782528 av0 7 := packProof zmr (by decide +kernel)
lemma zmt : V 510173408922880 299067171146752 av0 7 := trC 0x50150b50551850358258c5865ad5875af5885b0589584c0a zmr (by decide +kernel)
lemma zmu : V n103 281612415668227 av0 7 := trC 0x1c11c61e61c71c41ce1c21c31cd1c51e51c91e7c0a zmr (by decide +kernel)
lemma zmv : V n104 281543698286080 av0 7 := trC 0x10110b1031171021162462652472662492719c8 zmr (by decide +kernel)
lemma zmw : V n105 281612449218563 av0 7 := trC 0x1811831991821861a61c41da1c51e51c91e9c0a zmr (by decide +kernel)
lemma zmx : V 329853488378560 290271069770240 av0 7 := trC 0x1c11cd1c51ec1c71c21ce1c41eb24325024626e249271 zmr (by decide +kernel)
lemma zmy : V n106 351843721150467 av0 7 := trC 0x5815864c24c54c4483b87babb89ac8c0a zmr (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zmz : V 1023 395 av30 7 :=
  checkBare (p:=0x1ffffff) (by decide) (by decide +kernel)
lemma zmA : V 282368331505670 824633737222 av0 7 := trC 0x8108e0850940860953823849079889c9c0a zmz (by decide +kernel)
lemma zmB : V n106 79164837462019 av0 7 := packProof zmz (by decide +kernel)
lemma zmC : V 373833958948885 87960930484229 av0 7 := packProof zmz (by decide +kernel)
lemma zmD : V 284020818587651 2473901166595 av0 7 := trC 0x30230430e30531f3037c6907988a49c0a zmz (by decide +kernel)
lemma zmE : V n103 412316864515 av0 7 := trC 0x30230430e3053253073031c61e61c91e7c0a zmz (by decide +kernel)
lemma zmF : V n104 618477389312 av0 7 := trC 0x24124b2442432572452462652492715429479c8 zmz (by decide +kernel)
lemma zmG : V n105 1236984135683 av0 7 := trC 0x4104405a1c31d91c51e51c71c61e61c91e9c0a zmz (by decide +kernel)
lemma zmH : V 466193634820138 175922430869506 av0 7 := trC 0x6417427447467456c3ac7bc8beebc9c0a zmz (by decide +kernel)
lemma zmI : V 365037860500672 13194139603968 av0 7 := trC 0x40140b4043023431851ab1881861ac1891afc0a zmz (by decide +kernel)
lemma zmJ : V 338649584763712 21990234915328 av0 7 := trC 0x54155354255554324426b2482711851ad1891861ae zmz (by decide +kernel)
lemma zmK : V 444202707323200 21990241208320 av0 7 := trC 0x5c15cc5c44825031851ab1881b020622dc0a zmz (by decide +kernel)
lemma zmL : V 283193116983305 1168233463809 av0 7 := trC 0x4814826036166046056c69c79e59c8a09c0a zmz (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zmM : V 1023 939 av30 7 :=
  checkBare (p:=0x1fffff) (by decide) (by decide +kernel)
lemma zmN : V 343047627923470 325455441870854 av0 7 := trC 0x8108e08508f0843c6b07b2cb08b49c0a zmM (by decide +kernel)
lemma zmO : V 282230893314633 281681137500673 av0 7 := trC 0x54154656654856854754556554957154a542553544543 zmM (by decide +kernel)
lemma zmP : V 282368333103116 282093454147588 av0 7 := trC 0x3c13cf3c43c33c63d63c25059879a59899a8988c0a zmM (by decide +kernel)
lemma zmQ : V 338649584762893 334251537203205 av0 7 := packProof zmM (by decide +kernel)
lemma zmR : V 496979268602944 356241776053248 av0 7 := trC 0x2c12cb2c21831931861ab1891b05c45d75c5b88c0a zmM (by decide +kernel)
lemma zmS : V 282918136066051 282849399803907 av0 7 := trC 0x4104404e04304d04605a605907a08a27a09c0a zmM (by decide +kernel)
lemma zmT : V n107 281681705568258 av0 7 := trC 0x74174c74274674375a7441c51e51c91e91c71e6c0a zmM (by decide +kernel)
lemma zmU : V 435407191801891 426611082002435 av0 7 := trC 0x4114315914515e644ac7aebac8bc9c0a zmM (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zmV : V 1023 563 av30 7 :=
  checkBare (p:=0x1ffffff) (by decide) (by decide +kernel)
lemma zmW : V 378232000045078 281474976792582 av0 7 := packProof zmV (by decide +kernel)
lemma zmX : V 281956013085257 281474976748033 av0 7 := trC 0x3021831901851a5246266249271988 zmV (by decide +kernel)
lemma zmY : V n107 281475547138050 av0 7 := trC 0x4104c04604405e04506504706604906904804305ac0a zmV (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zmZ : V 4095 2235 [7,568,448,73,1170,2340] 8 :=
  checkBare (p:=n2) (by decide) (by decide +kernel)
lemma zm0 : V 159470625751078 140742420856838 av0 8 := packProof zmZ (by decide +kernel)
lemma zm1 : V 4741650550809 68721938433 av0 8 := trC 0x5415465515483c23cd3c53c93d73c73d33c43c3a8aaa5a8c98b zmZ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zm2 : V 8191 692 [7,56,448,585,1170,2340] 8 :=
  checkBare (p:=0xffffffffff) (by decide) (by decide +kernel)
lemma zm3 : V 365037865481408 8796093355008 av0 8 := trC 0x1c11ce1c41d41c71c21d11c61eb1cb1c31d330531730932c30a32f30c331 zm2 (by decide +kernel)
lemma zm4 : V 444243046828352 4402945460224 av0 8 := packProof zm2 (by decide +kernel)
lemma zm5 : V 282986922668480 137539637248 av0 8 := trC 0x1c11ce1c21cf1c51db1c61e61ca1e71cb1e91cc1f11cd643659649644 zm2 (by decide +kernel)
lemma zm6 : V 282368335765526 549755895814 av0 8 := trC 0x58158e58910210811510410f1061111034c79ca9e59cb9e79ccc0d zm2 (by decide +kernel)
lemma zm7 : V 283262109091392 1099513988608 av0 8 := trC 0x60161360361760962860c62960a60561c60418219618619d2882a6c0d zm2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zm8 : V 131071 355 [66055,1080,2496,4169,73874,82212] 8 :=
  checkBare (p:=n11) (by decide) (by decide +kernel)
lemma zm9 : V 1456234431558347 37379 av0 8 := packProof zm8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zna : V 8191 3683 [7,56,448,585,1170,2340] 8 :=
  checkBare (p:=0x3ffffffffff) (by decide) (by decide +kernel)
lemma znb : V 365037865403603 83562883974147 av0 8 := packProof zna (by decide +kernel)
lemma znc : V 282230895936723 755914507267 av0 8 := trC 0x48248748310411410810912510a12610c12810b106117c0d zna (by decide +kernel)
lemma znd : V 2565985380626432 n73 av0 8 := trC 0x30131330231430531a30631b30932930f30732760361560862860e604a8aacbb0cc10cd1 zm8 (by decide +kernel)
lemma zne : V 189116721397803 35184942514179 av0 8 := packProof zeQ (by decide +kernel)
lemma znf : V 127543356426048 17592188405248 av0 8 := trC 0x4815425555435841851ab18924626d24b24826eb8c zeQ (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zng : V 1023 873 [67,140,304,21,42] 6 :=
  checkBare (p:=0xffffff) (by decide) (by decide +kernel)
lemma znh : V 122246 87172 av14 6 := trC 0x8108b08408c20520d20721020820620f40a zng (by decide +kernel)
lemma zni : V 124632 91272 av14 6 := trC 0xc10cb10210e10724324f2492511c61d0 zng (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma znj : V 8191 7820 [519,1080,2496,73,146,292] 7 :=
  checkBare (p:=0x3ffffffffff) (by decide) (by decide +kernel)
lemma znk : V 94719 94348 av14 7 := packProof znj (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma znl : V 8191 5772 [519,1080,2496,73,146,292] 7 :=
  checkBare (p:=0x3ffffffffff) (by decide) (by decide +kernel)
lemma znm : V 114239 78860 av14 7 := packProof znl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma znn : V 131071 95372 av14 9 :=
  prove_submatASV (Q:=95372) (target:=95372) (ngoal:=35699) (m60:=n97)
    (guard:=0x820820) (binit:=0x8618a2) (lanes:=[(122246,7),(124632,7),(94719,8),(114239,8)])
    (by decide +kernel) (bc znh (bc zni (bc znk (bc znm ball_nil)))) (by decide +kernel)
lemma zno : V 285483612767552 283266045445120 av0 9 := packProof znn (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma znp : V 131071 65320 [66055,1080,68032,4169,8338,82212] 7 :=
  checkBare (p:=0x3fffffffffffffffff) (by decide) (by decide +kernel)
lemma znq : V 2080319 1030184 av25 7 := packProof znp (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma znr : V 131071 65288 [66055,1080,68032,4169,8338,82212] 7 :=
  checkBare (p:=n97) (by decide) (by decide +kernel)
lemma zns : V 2088903 1038400 av25 7 := packProof znr (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma znt : V 65535 65128 av26 7 :=
  checkBare (p:=n11) (by decide) (by decide +kernel)
lemma znu : V 1012223 1011816 av25 7 := packProof znt (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma znv : V 65535 65293 av26 7 :=
  checkBare (p:=n30) (by decide) (by decide +kernel)
lemma znw : V 1044472 1042536 av25 7 := packProof znv (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma znx : V 2097151 1046632 av25 9 :=
  prove_submatASV (Q:=1046632) (target:=1046632) (ngoal:=1050519) (m60:=n98)
    (guard:=0x820820) (binit:=0x861861) (lanes:=[(2080319,8),(2088903,8),(1012223,8),(1044472,8)])
    (by decide +kernel) (bc znq (bc zns (bc znu (bc znw ball_nil)))) (by decide +kernel)
lemma zny : V 878379869696448 315426693468160 av0 9 := packProof znx (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma znz : V 131071 13675 av14 9 :=
  checkBare (p:=n97) (by decide) (by decide +kernel)
lemma znA : V 283468029014027 343633334275 av0 9 := packProof znz (by decide +kernel)
lemma znB : V 94427 86161 av14 6 := packProof zng (by decide +kernel)
lemma znC : V 94573 86305 av14 6 := packProof zng (by decide +kernel)
lemma znD : V 112155 103441 av14 6 := packProof zng (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma znE : V 8191 7548 [259,524,1072,2240,85,170] 7 :=
  checkBare (p:=n4) (by decide) (by decide +kernel)
lemma znF : V 130486 120240 av14 7 := packProof znE (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma znG : V 131071 120241 av14 9 :=
  prove_submatASV (Q:=120241) (target:=120241) (ngoal:=10830) (m60:=0x3fffffffffffffffff)
    (guard:=0x820820) (binit:=0x8628a2) (lanes:=[(94427,7),(94573,7),(112155,7),(130486,8)])
    (by decide +kernel) (bc znB (bc znC (bc znD (bc znF ball_nil)))) (by decide +kernel)
lemma znH : V 282505775785626 282368332105218 av0 9 := packProof znG (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma znI : V 16777215 77620 av34 9 :=
  checkBare (p:=0x7fffffffffffffffffffffffffffffffff) (by decide) (by decide +kernel)
lemma znJ : V 3778185747136 4452798976 av15 9 := packProof znI (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma znK : V 16777215 155057 av34 9 :=
  checkBare (p:=0xfffffffffffffffffffffffffffffffffff) (by decide) (by decide +kernel)
lemma znL : V 4019043789658 4314653442 av15 9 := packProof znK (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma znM : V 16777215 92071 [32799,66528,162816,263201,526402,1052804,2105608,4211216] 9 :=
  checkBare (p:=0x7fffffffffffffffffffffffffffffffffff) (by decide) (by decide +kernel)
lemma znN : V 4343286725663 4295816199 av15 9 := packProof znM (by decide +kernel)
lemma znO : V 4359425358848 4318884864 av15 9 := trC 0x60154256155154c54756755554456355054e54a56a5585455655835a259258d5885a83863a639438b3893a9393 znM (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma znP : V 1073741823 4496775 av31 10 :=
  checkBare (p:=n115) (by decide) (by decide +kernel)
lemma znQ : V 3280785096175 4429493511 av15 10 := packProof znP (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma znR : V 1073741823 4484487 av31 10 :=
  checkBare (p:=n115) (by decide) (by decide +kernel)
lemma znS : V 3289390267887 4435490055 av15 10 := packProof znR (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma znT : V 1073741823 2386391 av31 10 :=
  checkBare (p:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff) (by decide) (by decide +kernel)
lemma znU : V 3295833209871 4435784711 av15 10 := packProof znT (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma znV : V 1073741823 2386392 av31 10 :=
  checkBare (p:=0xffffffffffffffffffffffffffffffffffffffffffffffffff) (by decide) (by decide +kernel)
lemma znW : V 3296906952160 4435784960 av15 10 := packProof znV (by decide +kernel)
lemma znX : V 3830809616119 4429764103 av15 10 := packProof znP (by decide +kernel)
abbrev pz3448 : Nat × Nat × Nat × Nat × Nat × Nat × Nat := (0x32501204800000305810042000002684c00000600026c0c6008000000050020080000031240088011000345014050000003848180030000032481200240000324812102400000020009800000010100004a000000420007800000008500a0290000001500308c00000386018c00000002514000140500002380018c6000002300018c400002684c000006000254405000050002584a000005000312800882200003138008c62000023240018003000252400280050002324001880300032481200a40000001400008020000814000390e0000814004290a0000050060180000034c2940000000034481400280000344414000140002594a00140500029240048009,0x3000000000000030000000000000300000000000003000000000000030000000000000300000000000003000000000000030000000000000300000000000003000000000000030000000000000300000000000003000000000000030000000000000300000000000003000000000000030000000000000300000000000003000000000000040000000000000300000000000003000000000000030000000000000300000000000003000000000000030000000000000300000000000003000000000000030000000000000300000000000003000000000000030000000000000300000000000003000000000000030000000000000300000000000003,0x4012000000000018000420000000040000006000004006000000000000020080000000200088000000004014000000000008000030000000401200000000004012000000000000001800000000000000a00000000000180000000000020080000000000208800000002000c0000000000400000050000000000842000000000008440000000400000060000004000000500000040000005000002000880000000020008800000000040000003000000400000050000004000000300000401200000000000000008020000000000080200000000040802000000002008000000040140000000000401400000000004014000000000004000000500000200048000,0x2100204800000005010040000000280c0000020000280c2008000000010000080000001000008001000041004050000000840180010000002080200240000020802102400000000009000000000100004800000000000500000000010000290000000100000c000000840184000000001100001401000020800108600000200001084000004008000004000014005000010000180a000001000010800082200000118000c62000001000008001000010000080010000100000800100002080200a40000001000008000000010000390400000100002900000001004018000000400840000000004080400280000040004000040000190a00140100001000008001,0x10101004000000100010042000000400800000400004008400000000000000000000001004008001100010101005000000100010002000001000100020000010001000200000000000000000000000000000000000000000000000000000000000000000000000000010001080000000041000014040000228001886000002200018840000240400000040000400040000400004008000004000100000802000001010008460000002200018002000042000280040000220001880200010001000200000000000000000000000000000000000000000000000000000000000001082900000000010001000200000100410000140000410800140400008040040009,0x0,0x0)
def znY : TreeB := unpackTree 56 37 (pz3448.1) (pz3448.2.1) (pz3448.2.2.1) (pz3448.2.2.2.1) (pz3448.2.2.2.2.1) (pz3448.2.2.2.2.2.1) (pz3448.2.2.2.2.2.2)
abbrev znZ : List St :=
  rootsF n35 [] n49 n32 0x228a28a28e38e3 13 (mkInpwF n35 n50 [(3778185747136,10),(4019043789658,10),(4343286725663,10),(4359425358848,10),(3280785096175,11),(3289390267887,11),(3295833209871,11),(3296906952160,11),(3830809616119,11)] av15)
abbrev zn0 (fuel : Nat) (s : St) : Bool :=
  !vetoF (speedB znY (packedWide (laneMarks 56 37) (pz3448.1) (pz3448.2.2.1) (pz3448.2.2.2.1) (pz3448.2.2.2.2.1) (pz3448.2.2.2.2.2.1) (pz3448.2.2.2.2.2.2) (pz3448.2.1))) n35 n50 n108 n49 n32 fuel s.ls s.pz s.ws
abbrev zn1 : List St := znZ.flatMap (kidsL n35 n49 n32 12)
abbrev zn2 : List St := zn1.flatMap (kidsL n35 n49 n32 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zn3 : (zn2.drop 412).all (zn0 11) = true := (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zn4 : ((zn2.drop 344).take 68).all (zn0 11) = true := (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zn5 : ((zn2.drop 262).take 82).all (zn0 11) = true := (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zn6 : ((zn2.drop 167).take 95).all (zn0 11) = true := (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zn7 : ((zn2.drop 101).take 66).all (zn0 11) = true := (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zn8 : ((zn2.drop 0).take 101).all (zn0 11) = true := (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zn9 : zn1.all (zn0 12) = true :=
  expandV (speedB znY (packedWide (laneMarks 56 37) (pz3448.1) (pz3448.2.2.1) (pz3448.2.2.2.1) (pz3448.2.2.2.2.1) (pz3448.2.2.2.2.2.1) (pz3448.2.2.2.2.2.2) (pz3448.2.1))) n35 n50 n108 n49 n32 9 zn1 (by decide +kernel) (glueSlice (xs:=zn2) (d:=0) (n:=101) zn8 (glueSlice (xs:=zn2) (d:=101) (n:=66) zn7 (glueSlice (xs:=zn2) (d:=167) (n:=95) zn6 (glueSlice (xs:=zn2) (d:=262) (n:=82) zn5 (glueSlice (xs:=zn2) (d:=344) (n:=68) zn4 zn3)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zoa : znZ.all (zn0 13) = true :=
  expandV (speedB znY (packedWide (laneMarks 56 37) (pz3448.1) (pz3448.2.2.1) (pz3448.2.2.2.1) (pz3448.2.2.2.2.1) (pz3448.2.2.2.2.2.1) (pz3448.2.2.2.2.2.2) (pz3448.2.1))) n35 n50 n108 n49 n32 10 znZ (by decide +kernel) zn9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zob : V n35 n50 av15 13 :=
  prove_submatASVX (f:=speedB znY (packedWide (laneMarks 56 37) (pz3448.1) (pz3448.2.2.1) (pz3448.2.2.2.1) (pz3448.2.2.2.2.1) (pz3448.2.2.2.2.2.1) (pz3448.2.2.2.2.2.2) (pz3448.2.1))) (speedPick _ (by decide +kernel)) (Q:=n50) (target:=n50) (ngoal:=n108) (m60:=n49)
    (guard:=n32) (binit:=0x228a28a28e38e3) (lanes:=[(3778185747136,10),(4019043789658,10),(4343286725663,10),(4359425358848,10),(3280785096175,11),(3289390267887,11),(3295833209871,11),(3296906952160,11),(3830809616119,11)])
    (by decide +kernel) (bc znJ (bc znL (bc znN (bc znO (bc znQ (bc znS (bc znU (bc znW (bc znX ball_nil))))))))) zoa
lemma zoc : V 492563756678127 279821343239 av0 13 := packProof zob (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zod : V 262143 196779 [66055,132152,133568,135241,73874,82212] 6 :=
  checkBare (p:=n109) (by decide) (by decide +kernel)
lemma zoe : V 129874699 100673795 av1 6 := packProof zod (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zof : V 131071 65707 [66055,1080,2496,4169,73874,82212] 6 :=
  checkBare (p:=n110) (by decide) (by decide +kernel)
lemma zog : V 62632123 33562771 av1 6 := packProof zof (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zoh : V 131071 65933 [519,66616,68032,69705,8338,16676] 6 :=
  checkBare (p:=n110) (by decide) (by decide +kernel)
lemma zoi : V 65474286 33556678 av1 6 := trC 0x8109208f09909009a09108d09708a08509308e09808c08808909608b082084087 zoh (by decide +kernel)
lemma zoj : V 92174192 67133776 av1 6 := packProof zoh (by decide +kernel)
lemma zok : V 98426125 67127557 av1 6 := trC 0x20221320e21b21120d20320420721720b20521420f20621520a2192102c82d8 zof (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zol : V 65535 111 av26 6 :=
  checkBare (p:=n11) (by decide) (by decide +kernel)
lemma zom : V 24577911 343 av1 6 := packProof zol (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zon : V 65535 431 av26 6 :=
  checkBare (p:=n1) (by decide) (by decide +kernel)
lemma zoo : V 24866935 24663 av1 6 := packProof zon (by decide +kernel)
lemma zop : V 30871005 2517 av1 6 := trC 0x18118619218a19318c18818219118b10310458d59558f59858e610 zon (by decide +kernel)
lemma zoq : V 31183069 16597 av1 6 := trC 0x18118619218a19518f1c21d11cb1d71cd1c91d41cc1d81ce1d91d0103104 zol (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zor : V 65535 230 av26 6 :=
  checkBare (p:=n30) (by decide) (by decide +kernel)
lemma zos : V 32435936 26816 av1 6 := packProof zor (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zot : V 4194303 3147115 [1052679,8248,2113984,2133504,2163273,1180818,1313060] 7 :=
  checkBare (p:=0x1fffffffffffffffffffffffffffff) (by decide) (by decide +kernel)
lemma zou : V 130005947 100673939 av1 7 := packProof zot (by decide +kernel)
lemma zov : V 134086415 100690183 av1 7 := trC 0x20220721921421321221b21520d20320420a20821a21620f20621821020c20b20521720e zot (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zow : V 2097151 1050419 [1052679,8248,16832,36352,1114697,132242,1313060] 7 :=
  checkBare (p:=0xffffffffffffffffffffffffff) (by decide) (by decide +kernel)
lemma zox : V 66055918 33581254 av1 7 := packProof zow (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zoy : V 2097151 1051095 av35 7 :=
  checkBare (p:=n98) (by decide) (by decide +kernel)
lemma zoz : V 66523135 33556951 av1 7 := packProof zoy (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zoA : V 2097151 1050327 av35 7 :=
  checkBare (p:=n98) (by decide) (by decide +kernel)
lemma zoB : V 66842879 33579223 av1 7 := packProof zoA (by decide +kernel)
lemma zoC : V 92239735 67133783 av1 7 := trC 0x20210330431630f30831730e30c31931431331131031b315286 zoy (by decide +kernel)
abbrev pz5379 : Nat × Nat × Nat × Nat × Nat × Nat × Nat := (0x3b9b00b00001605500000e0e0e000016a6060000195090900000b303300013300330003e7066e00017607700001d50d0d0003b50b0b0001cac0c00001350303000156055000015505050001350303000093009900013930030001c300cc0000101011,0x30000000003000000000300000000030000000003000000000300000000030000000003000000000300000000030000000004000000000400000000040000000003000000000400000000030000000003000000000300000000030000000003,0x101001000002005000002020e0000008600000000409000000010003000001000300000606600000040700000001080d0002240b0200000200c000001001010000020050000001000500000100030000020090000001000300000200c00000001001,0x201000b000004054000004040400000222060000010010100000220320000100011000040044400001001100000100101000281080b000088c08000002403020000100110000010010100001001010000100011000018300100004000440000001010,0x22020020000100110000080e0800000404040000081080900000830110000220032000201000e00002202700000440d040003a50a0a00018a8080000134030000004405400001110001000024030200008100890000202002000081008c0000000000,0x298b0090000000000000000000000000000000000000000000000000000000000000002220262000040044000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0)
def zoD : TreeB := unpackTree 40 20 (pz5379.1) (pz5379.2.1) (pz5379.2.2.1) (pz5379.2.2.2.1) (pz5379.2.2.2.2.1) (pz5379.2.2.2.2.2.1) (pz5379.2.2.2.2.2.2)
abbrev zoE : List St :=
  rootsF n36 [] n51 n52 0x8a28a28a28e38e38e38e38e3 10 (mkInpwF n36 n53 [(129874699,7),(62632123,7),(65474286,7),(92174192,7),(98426125,7),(24577911,7),(24866935,7),(30871005,7),(31183069,7),(32435936,7),(130005947,8),(134086415,8),(66055918,8),(66523135,8),(66842879,8),(92239735,8)] av1)
abbrev zoF (fuel : Nat) (s : St) : Bool :=
  !vetoF (speedB zoD (packed5 (laneMarks 40 20) (pz5379.1) (pz5379.2.2.1) (pz5379.2.2.2.1) (pz5379.2.2.2.2.1) (pz5379.2.2.2.2.2.1) (pz5379.2.2.2.2.2.2) (pz5379.2.1))) n36 n53 33527336 n51 n52 fuel s.ls s.pz s.ws
abbrev zoG : List St := zoE.flatMap (kidsL n36 n51 n52 9)
abbrev zoH : List St := zoG.flatMap (kidsL n36 n51 n52 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zoI : (zoH.drop 696).all (zoF 8) = true := (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zoJ : ((zoH.drop 561).take 135).all (zoF 8) = true := (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zoK : ((zoH.drop 470).take 91).all (zoF 8) = true := (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zoL : ((zoH.drop 366).take 104).all (zoF 8) = true := (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zoM : ((zoH.drop 301).take 65).all (zoF 8) = true := (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zoN : ((zoH.drop 194).take 107).all (zoF 8) = true := (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zoO : ((zoH.drop 99).take 95).all (zoF 8) = true := (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zoP : ((zoH.drop 0).take 99).all (zoF 8) = true := (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zoQ : zoG.all (zoF 9) = true :=
  expandV (speedB zoD (packed5 (laneMarks 40 20) (pz5379.1) (pz5379.2.2.1) (pz5379.2.2.2.1) (pz5379.2.2.2.2.1) (pz5379.2.2.2.2.2.1) (pz5379.2.2.2.2.2.2) (pz5379.2.1))) n36 n53 33527336 n51 n52 6 zoG (by decide +kernel) (glueSlice (xs:=zoH) (d:=0) (n:=99) zoP (glueSlice (xs:=zoH) (d:=99) (n:=95) zoO (glueSlice (xs:=zoH) (d:=194) (n:=107) zoN (glueSlice (xs:=zoH) (d:=301) (n:=65) zoM (glueSlice (xs:=zoH) (d:=366) (n:=104) zoL (glueSlice (xs:=zoH) (d:=470) (n:=91) zoK (glueSlice (xs:=zoH) (d:=561) (n:=135) zoJ zoI)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zoR : zoE.all (zoF 10) = true :=
  expandV (speedB zoD (packed5 (laneMarks 40 20) (pz5379.1) (pz5379.2.2.1) (pz5379.2.2.2.1) (pz5379.2.2.2.2.1) (pz5379.2.2.2.2.2.1) (pz5379.2.2.2.2.2.2) (pz5379.2.1))) n36 n53 33527336 n51 n52 7 zoE (by decide +kernel) zoQ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zoS : V n36 n53 av1 10 :=
  prove_submatASVX (f:=speedB zoD (packed5 (laneMarks 40 20) (pz5379.1) (pz5379.2.2.1) (pz5379.2.2.2.1) (pz5379.2.2.2.2.1) (pz5379.2.2.2.2.2.1) (pz5379.2.2.2.2.2.2) (pz5379.2.1))) (speedPick _ (by decide +kernel)) (Q:=n53) (target:=n53) (ngoal:=33527336) (m60:=n51)
    (guard:=n52) (binit:=0x8a28a28a28e38e38e38e38e3) (lanes:=[(129874699,7),(62632123,7),(65474286,7),(92174192,7),(98426125,7),(24577911,7),(24866935,7),(30871005,7),(31183069,7),(32435936,7),(130005947,8),(134086415,8),(66055918,8),(66523135,8),(66842879,8),(92239735,8)])
    (by decide +kernel) (bc zoe (bc zog (bc zoi (bc zoj (bc zok (bc zom (bc zoo (bc zop (bc zoq (bc zos (bc zou (bc zov (bc zox (bc zoz (bc zoB (bc zoC ball_nil)))))))))))))))) zoR
lemma zoT : V 3727138515382287 3377699823603719 av0 10 := packProof zoS (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zoU : root 4095 :=
  extension 4095 16 av0 (extendInputs 4095 av0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(869306750730560,869305675939840,7),(343047627924352,290271069782528,7),(510173408922880,299067171146752,7),(n103,281612415668227,7),(n104,281543698286080,7),(n105,281612449218563,7),(329853488378560,290271069770240,7),(n106,351843721150467,7),(282368331505670,824633737222,7),(n106,79164837462019,7),(373833958948885,87960930484229,7),(284020818587651,2473901166595,7),(n103,412316864515,7),(n104,618477389312,7),(n105,1236984135683,7),(466193634820138,175922430869506,7),(365037860500672,13194139603968,7),(338649584763712,21990234915328,7),(444202707323200,21990241208320,7),(283193116983305,1168233463809,7),(343047627923470,325455441870854,7),(282230893314633,281681137500673,7),(282368333103116,282093454147588,7),(338649584762893,334251537203205,7),(496979268602944,356241776053248,7),(282918136066051,282849399803907,7),(n107,281681705568258,7),(435407191801891,426611082002435,7),(378232000045078,281474976792582,7),(281956013085257,281474976748033,7),(n107,281475547138050,7),(159470625751078,140742420856838,8),(4741650550809,68721938433,8),(365037865481408,8796093355008,8),(444243046828352,4402945460224,8),(282986922668480,137539637248,8),(282368335765526,549755895814,8),(283262109091392,1099513988608,8),(1456234431558347,37379,8),(365037865403603,83562883974147,8),(282230895936723,755914507267,8),(2565985380626432,n73,8),(189116721397803,35184942514179,8),(127543356426048,17592188405248,8),(285483612767552,283266045445120,9),(878379869696448,315426693468160,9),(283468029014027,343633334275,9),(282505775785626,282368332105218,9),(492563756678127,279821343239,13),(3727138515382287,3377699823603719,10)]) (by decide +kernel) (bc zmq (bc zms (bc zmt (bc zmu (bc zmv (bc zmw (bc zmx (bc zmy (bc zmA (bc zmB (bc zmC (bc zmD (bc zmE (bc zmF (bc zmG (bc zmH (bc zmI (bc zmJ (bc zmK (bc zmL (bc zmN (bc zmO (bc zmP (bc zmQ (bc zmR (bc zmS (bc zmT (bc zmU (bc zmW (bc zmX (bc zmY (bc zm0 (bc zm1 (bc zm3 (bc zm4 (bc zm5 (bc zm6 (bc zm7 (bc zm9 (bc znb (bc znc (bc znd (bc zne (bc znf (bc zno (bc zny (bc znA (bc znH (bc zoc (bc zoT ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bound : SubRefute CELL_FULL 14 := finish (bc zV (bc z7 (bc zan (bc zaD (bc zaY (bc za5 (bc zbt (bc zbA (bc zbG (bc zbX (bc zca (bc zci (bc zcu (bc zcQ (bc zdT (bc zd3 (bc zed (bc zey (bc zeA (bc zeC (bc zeV (bc zeX (bc ze7 (bc ze9 (bc zfo (bc zfq (bc zfs (bc zgs (bc zg5 (bc zg7 (bc zhs (bc zhu (bc zhw (bc zhy (bc zig (bc zi0 (bc zi2 (bc zi4 (bc zjq (bc zjx (bc zjz (bc zjS (bc zkH (bc zk1 (bc zlk (bc zlO (bc zmb (bc zmo (bc zoU ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))
-- Upper-bound circuit from V_meta_124761__k15.
open PEqualNP.CircuitLowerBounds in
def witness : Circuit := ⟨[⟨.or,[0,11]⟩,⟨.or,[2,8]⟩,⟨.or,[4,6]⟩,⟨.and,[1,10]⟩,⟨.or,[12,15]⟩,⟨.or,[9,16]⟩,⟨.or,[3,7]⟩,⟨.or,[1,18]⟩,⟨.not,[19]⟩,⟨.and,[13,20]⟩,⟨.and,[17,19]⟩,⟨.or,[12,18]⟩,⟨.and,[14,23]⟩,⟨.or,[21,24]⟩,⟨.or,[22,25]⟩],26⟩
end PEqualNP.Outside.V_meta_125308__k15_aux

theorem PEqualNP.Outside.V_meta_125308__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4943502855 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4943502855 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_125308__k15_aux.witness, ?_, by decide, by decide, by decide +kernel⟩, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.V_meta_125308__k15_aux.witness]
  · intro C hf rb hr
    exact PEqualNP.Outside.V_meta_125308__k15_aux.lower PEqualNP.Outside.V_meta_125308__k15_aux.bound C hf rb hr
