import PEqualNP.Defs

/- The upper witness and the submatrix search build on @foudress's PR 137032.
   Transporting certificates along row and column permutations removes repeated searches. -/
/- Reuse the two enumerations across the search blocks. The kernel checks each list against the evaluator. -/
namespace PEqualNP.Outside.V_meta_123805__k12_aux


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
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 20 + K) :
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
           (Nat.beq (Nat.land pz0 guard) guard))
      (Bool.rec (motive := fun _ => Bool) false (isFreshW cell tt ws) (porOk ls a.tt b.tt tt))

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
          (Nat.beq (Nat.land pz0 guard) guard))
      (Bool.rec (motive := fun _ => Bool) false (isFreshW cell tt ws) (porOk1 ls a.tt tt))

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
def TARGET_FULL : ℕ := 15117537

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 5 × Fin 5) := [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4),(3,0),(3,1),(3,2),(3,3),(3,4),(4,0),(4,1),(4,2),(4,3),(4,4)]
def oneRow (p : Fin 5 × Fin 5) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM M)

section CellPermutation

def permIndex (xs : List ℕ) (i : Fin 25) : Fin 25 :=
  Fin.ofNat 25 (xs.getD i.val 0)

def permBits (p : Fin 25 → Fin 25) (n : ℕ) : ℕ :=
  enc (List.ofFn fun i : Fin 25 => n.testBit (p i).val)

lemma permBits_get (p : Fin 25 → Fin 25) (n i : ℕ) :
    (permBits p n).testBit i = if h : i < 25 then n.testBit (p ⟨i, h⟩).val else false := by
  rw [permBits, testBit_enc, List.getD_eq_getElem?_getD]
  by_cases h : i < 25
  · rw [dite_eq_left h, List.getElem?_eq_getElem (by simpa using h)]
    simp only [Option.getD_some, List.getElem_ofFn]
  · rw [dite_eq_right h, List.getElem?_eq_none (by simpa using Nat.le_of_not_lt h)]
    rfl

lemma permBits_zero (p : Fin 25 → Fin 25) : permBits p 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [permBits_get]
  split <;> simp

lemma permBits_and (p : Fin 25 → Fin 25) (x y : ℕ) :
    permBits p (x &&& y) = permBits p x &&& permBits p y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [permBits_get, Nat.testBit_land, permBits_get, permBits_get]
  by_cases h : i < 25 <;> simp [h]

lemma permBits_or (p : Fin 25 → Fin 25) (x y : ℕ) :
    permBits p (x ||| y) = permBits p x ||| permBits p y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [permBits_get, Nat.testBit_lor, permBits_get, permBits_get]
  by_cases h : i < 25 <;> simp [h]

lemma permBits_xor (p : Fin 25 → Fin 25) (x y : ℕ) :
    permBits p (x ^^^ y) = permBits p x ^^^ permBits p y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [permBits_get, Nat.testBit_xor, permBits_get, permBits_get]
  by_cases h : i < 25 <;> simp [h, Nat.testBit_xor]

def InCells (x : ℕ) : Prop := ∀ i, 25 ≤ i → x.testBit i = false

lemma permBits_back {p q : Fin 25 → Fin 25} (h : ∀ i, p (q i) = i) {x : ℕ}
    (hx : InCells x) : permBits q (permBits p x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [permBits_get]
  by_cases hi : i < 25
  · rw [dite_eq_left hi, permBits_get, dite_eq_left (q ⟨i, hi⟩).isLt]
    change x.testBit (p (q ⟨i, hi⟩)).val = x.testBit i
    rw [h]
  · rw [dite_eq_right hi, hx i (Nat.le_of_not_lt hi)]

lemma permBits_ne {p q : Fin 25 → Fin 25} (h : ∀ i, p (q i) = i) {x y : ℕ}
    (hx : InCells x) (hy : InCells y) (hne : x ≠ y) : permBits p x ≠ permBits p y := by
  intro he
  have he' := congrArg (permBits q) he
  rw [permBits_back h hx, permBits_back h hy] at he'
  exact hne he'

lemma inCells_zero : InCells 0 := by intro i _; simp

lemma inCells_and {x y : ℕ} (hx : InCells x) : InCells (x &&& y) := by
  intro i hi
  simp [hx i hi]

lemma inCells_or {x y : ℕ} (hx : InCells x) (hy : InCells y) : InCells (x ||| y) := by
  intro i hi
  simp [hx i hi, hy i hi]

lemma inCells_xor {x y : ℕ} (hx : InCells x) (hy : InCells y) : InCells (x ^^^ y) := by
  intro i hi
  simp [Nat.testBit_xor, hx i hi, hy i hi]

lemma permuteBuild (p q : Fin 25 → Fin 25) (hinv : ∀ i, p (q i) = i)
    {M goal k : ℕ} (hM : InCells M) {s : Finset ℕ}
    (hs : ∀ x ∈ s, InCells x)
    (h : build (bopM M) (uopM M) goal k s) :
    build (bopM (permBits p M)) (uopM (permBits p M)) (permBits p goal) k (s.image (permBits p)) := by
  induction k generalizing s with
  | zero =>
    exact Finset.mem_image_of_mem _ h
  | succ k ih =>
    rcases h with h | ⟨a, ha, b, hb, hab, z, hz, h⟩ | ⟨a, ha, z, hz, h⟩
    · exact Or.inl (ih hs h)
    · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
      have hzs : InCells z := hz.1.elim
        (fun e => e.symm ▸ inCells_and (hs a ha))
        (fun e => e.symm ▸ inCells_or (hs a ha) (hs b hb))
      have hgate : permBits p z ∈ bopM (permBits p M) (permBits p a) (permBits p b) := by
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨?_, ?_, permBits_ne hinv hzs hM hz.2.2⟩
        · rcases hz.1 with e | e
          · left; rw [e, permBits_and]
          · right; rw [e, permBits_or]
        · rw [← permBits_zero p]
          exact permBits_ne hinv hzs inCells_zero hz.2.1
      have hsmall : ∀ x ∈ insert z s, InCells x := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hzs
        · exact hs x hx
      have hh := ih hsmall h
      rw [Finset.image_insert] at hh
      exact Or.inr (Or.inl ⟨permBits p a, Finset.mem_image_of_mem _ ha,
        permBits p b, Finset.mem_image_of_mem _ hb, permBits_ne hinv (hs a ha) (hs b hb) hab,
        permBits p z, hgate, hh⟩)
    · simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hzs : InCells z := hz.1.symm ▸ inCells_xor hM (hs a ha)
      have hgate : permBits p z ∈ uopM (permBits p M) (permBits p a) := by
        simp only [uopM, Finset.mem_filter, Finset.mem_singleton]
        refine ⟨?_, ?_, permBits_ne hinv hzs hM hz.2.2⟩
        · rw [hz.1, permBits_xor]
        · rw [← permBits_zero p]
          exact permBits_ne hinv hzs inCells_zero hz.2.1
      have hsmall : ∀ x ∈ insert z s, InCells x := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hzs
        · exact hs x hx
      have hh := ih hsmall h
      rw [Finset.image_insert] at hh
      exact Or.inr (Or.inr ⟨permBits p a, Finset.mem_image_of_mem _ ha, permBits p z, hgate, hh⟩)

lemma subRefute_perm {M M' k k' : ℕ} (p q : Fin 25 → Fin 25)
    (hinv : ∀ i, p (q i) = i) (hM : M &&& CELL_FULL = M)
    (hmask : permBits p M = M')
    (hgoal : permBits p (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hav : (avM M).image (permBits p) = avM M') (hk : k ≤ k')
    (h : SubRefute M' k') : SubRefute M k := by
  have hMs : InCells M := by
    intro i hi
    have hc : CELL_FULL.testBit i = false := by
      rw [testBit_CELL]
      have hn : ¬ i < NM := by simpa [NM] using Nat.not_lt_of_le hi
      simp [hn]
    have he := congrArg (fun x : ℕ => x.testBit i) hM
    simpa [Nat.testBit_land, hc] using he.symm
  have hs : ∀ x ∈ avM M, InCells x := by
    intro x hx
    simp only [avM, Finset.mem_filter, List.mem_toFinset] at hx
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx.1
    rw [Nat.and_comm]
    exact inCells_and hMs
  intro hc
  have hp := permuteBuild p q hinv hMs hs hc
  rw [hmask, hgoal, hav] at hp
  exact h (build_mono hp hk)

end CellPermutation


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
  Nat.ble K 11 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (20 + K)) &&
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
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 20 + K := by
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

theorem prove_submat_on {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    {av0 : Finset ℕ} (hA : av0 ⊆ avM M)
    (hRoots : ∀ l ∈ inpw.sublists.filter (okRoot m60 guard binit K),
      (l.map W.tt).toFinset ⊆ av0 →
      (!noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true) ∨
      ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) K (l.map W.tt).toFinset) :
    ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) K av0 := by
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
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 20 + K := by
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
      have hx_av := hA (hS_sub hxS)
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
  have hs : (l.map W.tt).toFinset ⊆ av0 := by simpa only [hl_fs] using hS_sub
  rcases hRoots l hl_root hs with h2 | hskip
  · have h1 := noptF_complete ht0 ht1 hpairs hL_props K 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
    rw [← hngoal, ← hm60, ← hguard] at h1
    rw [h1] at h2
    exact Bool.noConfusion h2
  · apply hskip
    rw [← ht_eq]
    exact build_mono (liveTrace_to_build htr') hzs_le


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
lemma hGOAL_eq : enc (allCells.map (fun p => (15117537 : ℕ).testBit (5 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

def inpw_0 : List W := [⟨3,0x7,0x1249,0x6,0x124e,0,0,0⟩,⟨96,0x1f8,0x0,0x1f8,0x1f8,0,0,0⟩,⟨98304,0xe00,0x2492,0xa00,0x2a92,0,0,0⟩,⟨3145728,0x7000,0x4924,0x3000,0x3924,0,0,0⟩,⟨1081377,0xe3f,0x4924,0x61b,0x471b,0,0,0⟩,⟨2162754,0x71c0,0x36db,0x4100,0x471b,0,0,0⟩]
abbrev fn_0 (k : ℕ) (s : St) : Bool := !noptF 3244131 2130017 1114114 0x7fff 0 k s.ls s.pz s.ws
abbrev rs_0 : List St := (inpw_0.sublists.filter (okRoot 0x7fff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_0 : checkNode 3244131 2130017 1114114 0x7fff 0 0 4 [] inpw_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_0 : (rs_0).all (fn_0 4) = true := by decide +kernel
lemma sub_0 : SubRefute 3244131 4 :=
  prove_submat chk_0 (ball_nil) ok_0
lemma sub_1 : SubRefute 3247107 4 :=
  subRefute_perm (M := 3247107) (M' := 3244131) (k := 4) (k' := 4)
    (permIndex [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24])
    (permIndex [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_0
lemma sub_2 : SubRefute 5248165 4 :=
  subRefute_perm (M := 5248165) (M' := 3244131) (k := 4) (k' := 4)
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_0
lemma sub_3 : SubRefute 5411845 4 :=
  subRefute_perm (M := 5411845) (M' := 3244131) (k := 4) (k' := 4)
    (permIndex [0, 2, 1, 3, 4, 15, 17, 16, 18, 19, 5, 7, 6, 8, 9, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (permIndex [0, 2, 1, 3, 4, 10, 12, 11, 13, 14, 15, 17, 16, 18, 19, 5, 7, 6, 8, 9, 20, 22, 21, 23, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_0
lemma sub_4 : SubRefute 9446697 4 :=
  subRefute_perm (M := 9446697) (M' := 3244131) (k := 4) (k' := 4)
    (permIndex [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24])
    (permIndex [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_0
lemma sub_5 : SubRefute 9732393 4 :=
  subRefute_perm (M := 9732393) (M' := 3244131) (k := 4) (k' := 4)
    (permIndex [0, 3, 1, 2, 4, 15, 18, 16, 17, 19, 10, 13, 11, 12, 14, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24])
    (permIndex [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 10, 12, 13, 11, 14, 5, 7, 8, 6, 9, 20, 22, 23, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_0
def inpw_6 : List W := [⟨14,0x0,0x39ce7,0x0,0x39ce7,0,0,0⟩,⟨448,0x3ff,0x42108,0x2f7,0x422f7,0,0,0⟩,⟨14336,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨2114,0x7c1f,0x8421,0x781e,0xf83e,0,0,0⟩,⟨4228,0x3e0,0x94a52,0x1a0,0x949b2,0,0,0⟩,⟨8456,0xf8000,0x6318c,0x98000,0x9b18c,0,0,0⟩]
abbrev fn_6 (k : ℕ) (s : St) : Bool := !noptF 14798 10432 4366 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_6 : List St := (inpw_6.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_6 : checkNode 14798 10432 4366 0xfffff 0 0 4 [] inpw_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_6 : (rs_6).all (fn_6 4) = true := by decide +kernel
lemma sub_6 : SubRefute 14798 4 :=
  prove_submat chk_6 (ball_nil) ok_6
lemma sub_7 : SubRefute 459214 4 :=
  subRefute_perm (M := 459214) (M' := 14798) (k := 4) (k' := 4)
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_6
lemma sub_8 : SubRefute 473102 4 :=
  subRefute_perm (M := 473102) (M' := 14798) (k := 4) (k' := 4)
    (permIndex [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24])
    (permIndex [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_6
def inpw_9 : List W := [⟨448,0x3f,0x9249,0x36,0x9276,0,0,0⟩,⟨14336,0xfc0,0x12492,0xb40,0x12b52,0,0,0⟩,⟨458752,0x3f000,0x24924,0x1b000,0x1b924,0,0,0⟩,⟨67648,0x1c7,0x24924,0xc3,0x248e3,0,0,0⟩,⟨135296,0x7038,0x12492,0x5028,0x154aa,0,0,0⟩,⟨270592,0x38e00,0x9249,0x30c00,0x31c49,0,0,0⟩]
abbrev fn_9 (k : ℕ) (s : St) : Bool := !noptF 473536 403648 69888 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_9 : List St := (inpw_9.sublists.filter (okRoot 0x3ffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_9 : checkNode 473536 403648 69888 0x3ffff 0 0 5 [] inpw_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_9 : (rs_9).all (fn_9 5) = true := by decide +kernel
lemma sub_9 : SubRefute 473536 5 :=
  prove_submat chk_9 (ball_nil) ok_9
lemma sub_10 : SubRefute 744128 4 :=
  subRefute_perm (M := 744128) (M' := 14798) (k := 4) (k' := 4)
    (permIndex [4, 9, 14, 19, 24, 1, 6, 11, 16, 21, 2, 7, 12, 17, 22, 0, 5, 10, 15, 20, 3, 8, 13, 18, 23])
    (permIndex [15, 5, 10, 20, 0, 16, 6, 11, 21, 1, 17, 7, 12, 22, 2, 18, 8, 13, 23, 3, 19, 9, 14, 24, 4])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_6
lemma sub_11 : SubRefute 879424 4 :=
  subRefute_perm (M := 879424) (M' := 14798) (k := 4) (k' := 4)
    (permIndex [4, 14, 9, 19, 24, 1, 11, 6, 16, 21, 3, 13, 8, 18, 23, 0, 10, 5, 15, 20, 2, 12, 7, 17, 22])
    (permIndex [15, 5, 20, 10, 0, 17, 7, 22, 12, 2, 16, 6, 21, 11, 1, 18, 8, 23, 13, 3, 19, 9, 24, 14, 4])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_6
lemma sub_12 : SubRefute 947072 4 :=
  subRefute_perm (M := 947072) (M' := 14798) (k := 4) (k' := 4)
    (permIndex [4, 19, 9, 14, 24, 2, 17, 7, 12, 22, 3, 18, 8, 13, 23, 0, 15, 5, 10, 20, 1, 16, 6, 11, 21])
    (permIndex [15, 20, 5, 10, 0, 17, 22, 7, 12, 2, 18, 23, 8, 13, 3, 16, 21, 6, 11, 1, 19, 24, 9, 14, 4])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_6
def inpw_13 : List W := [⟨7,0x7,0x1b6db,0x4,0x1b6dc,0,0,0⟩,⟨224,0xff8,0x0,0xff8,0xff8,0,0,0⟩,⟨7340032,0x3f000,0x24924,0x1b000,0x1b924,0,0,0⟩,⟨1048609,0x3f,0x24924,0x1b,0x2491b,0,0,0⟩,⟨2097218,0x71c0,0x9249,0x6180,0xe389,0,0,0⟩,⟨4194436,0x38e00,0x12492,0x28a00,0x2aa92,0,0,0⟩]
abbrev fn_13 (k : ℕ) (s : St) : Bool := !noptF 7340263 6291681 1048582 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_13 : List St := (inpw_13.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_13 : checkNode 7340263 6291681 1048582 0x3ffff 0 0 4 [] inpw_13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_13 : (rs_13).all (fn_13 4) = true := by decide +kernel
lemma sub_13 : SubRefute 7340263 4 :=
  prove_submat chk_13 (ball_nil) ok_13
def inpw_14 : List W := [⟨7,0xf,0x33333,0xc,0x3333c,0,0,0⟩,⟨7168,0xff0,0x44444,0xbb0,0x44bb4,0,0,0⟩,⟨7340032,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨1049601,0xff,0x88888,0x77,0x88877,0,0,0⟩,⟨2099202,0xff00,0x11111,0xee00,0x1ee11,0,0,0⟩,⟨4198404,0xf0000,0x66666,0x90000,0x96666,0,0,0⟩]
abbrev fn_14 (k : ℕ) (s : St) : Bool := !noptF 7347207 6294529 1052678 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_14 : List St := (inpw_14.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_14 : checkNode 7347207 6294529 1052678 0xfffff 0 0 5 [] inpw_14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_14 : (rs_14).all (fn_14 5) = true := by decide +kernel
lemma sub_14 : SubRefute 7347207 5 :=
  prove_submat chk_14 (ball_nil) ok_14
lemma sub_15 : SubRefute 7569415 5 :=
  subRefute_perm (M := 7569415) (M' := 7347207) (k := 5) (k' := 5)
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_14
lemma sub_16 : SubRefute 7576576 5 :=
  subRefute_perm (M := 7576576) (M' := 473536) (k := 5) (k' := 5)
    (permIndex [3, 0, 1, 2, 4, 13, 10, 11, 12, 14, 18, 15, 16, 17, 19, 23, 20, 21, 22, 24, 8, 5, 6, 7, 9])
    (permIndex [1, 2, 3, 0, 4, 21, 22, 23, 20, 24, 6, 7, 8, 5, 9, 11, 12, 13, 10, 14, 16, 17, 18, 15, 19])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_9
lemma sub_17 : SubRefute 11534699 5 :=
  subRefute_perm (M := 11534699) (M' := 7347207) (k := 5) (k' := 5)
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_14
lemma sub_18 : SubRefute 11545611 4 :=
  subRefute_perm (M := 11545611) (M' := 7340263) (k := 4) (k' := 4)
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_13
lemma sub_19 : SubRefute 11894795 5 :=
  subRefute_perm (M := 11894795) (M' := 7347207) (k := 5) (k' := 5)
    (permIndex [0, 3, 1, 2, 4, 5, 8, 6, 7, 9, 15, 18, 16, 17, 19, 10, 13, 11, 12, 14, 20, 23, 21, 22, 24])
    (permIndex [0, 2, 3, 1, 4, 5, 7, 8, 6, 9, 15, 17, 18, 16, 19, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_14
lemma sub_20 : SubRefute 11895136 5 :=
  subRefute_perm (M := 11895136) (M' := 473536) (k := 5) (k' := 5)
    (permIndex [2, 0, 1, 3, 4, 7, 5, 6, 8, 9, 17, 15, 16, 18, 19, 22, 20, 21, 23, 24, 12, 10, 11, 13, 14])
    (permIndex [1, 2, 0, 3, 4, 6, 7, 5, 8, 9, 21, 22, 20, 23, 24, 11, 12, 10, 13, 14, 16, 17, 15, 18, 19])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_9
lemma sub_21 : SubRefute 13631917 5 :=
  subRefute_perm (M := 13631917) (M' := 7347207) (k := 5) (k' := 5)
    (permIndex [0, 2, 3, 1, 4, 10, 12, 13, 11, 14, 5, 7, 8, 6, 9, 15, 17, 18, 16, 19, 20, 22, 23, 21, 24])
    (permIndex [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 5, 8, 6, 7, 9, 15, 18, 16, 17, 19, 20, 23, 21, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_14
lemma sub_22 : SubRefute 13644813 5 :=
  subRefute_perm (M := 13644813) (M' := 7347207) (k := 5) (k' := 5)
    (permIndex [0, 3, 2, 1, 4, 5, 8, 7, 6, 9, 10, 13, 12, 11, 14, 15, 18, 17, 16, 19, 20, 23, 22, 21, 24])
    (permIndex [0, 3, 2, 1, 4, 5, 8, 7, 6, 9, 10, 13, 12, 11, 14, 15, 18, 17, 16, 19, 20, 23, 22, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_14
lemma sub_23 : SubRefute 13645216 5 :=
  subRefute_perm (M := 13645216) (M' := 473536) (k := 5) (k' := 5)
    (permIndex [1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10, 12, 13, 14, 21, 20, 22, 23, 24, 16, 15, 17, 18, 19])
    (permIndex [1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10, 12, 13, 14, 21, 20, 22, 23, 24, 16, 15, 17, 18, 19])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_9
lemma sub_24 : SubRefute 14057485 4 :=
  subRefute_perm (M := 14057485) (M' := 7340263) (k := 4) (k' := 4)
    (permIndex [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24])
    (permIndex [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_13
lemma sub_25 : SubRefute 19923571 4 :=
  subRefute_perm (M := 19923571) (M' := 14798) (k := 4) (k' := 4)
    (permIndex [14, 9, 4, 24, 19, 10, 5, 0, 20, 15, 11, 6, 1, 21, 16, 12, 7, 2, 22, 17, 13, 8, 3, 23, 18])
    (permIndex [7, 12, 17, 22, 2, 6, 11, 16, 21, 1, 5, 10, 15, 20, 0, 9, 14, 19, 24, 4, 8, 13, 18, 23, 3])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_6
lemma sub_26 : SubRefute 19942419 4 :=
  subRefute_perm (M := 19942419) (M' := 14798) (k := 4) (k' := 4)
    (permIndex [9, 14, 4, 24, 19, 5, 10, 0, 20, 15, 6, 11, 1, 21, 16, 7, 12, 2, 22, 17, 8, 13, 3, 23, 18])
    (permIndex [7, 12, 17, 22, 2, 5, 10, 15, 20, 0, 6, 11, 16, 21, 1, 9, 14, 19, 24, 4, 8, 13, 18, 23, 3])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_6
lemma sub_27 : SubRefute 20546144 4 :=
  subRefute_perm (M := 20546144) (M' := 14798) (k := 4) (k' := 4)
    (permIndex [4, 9, 19, 24, 14, 0, 5, 15, 20, 10, 1, 6, 16, 21, 11, 2, 7, 17, 22, 12, 3, 8, 18, 23, 13])
    (permIndex [5, 10, 15, 20, 0, 6, 11, 16, 21, 1, 9, 14, 19, 24, 4, 7, 12, 17, 22, 2, 8, 13, 18, 23, 3])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_6
lemma sub_28 : SubRefute 20564992 4 :=
  subRefute_perm (M := 20564992) (M' := 14798) (k := 4) (k' := 4)
    (permIndex [4, 14, 19, 24, 9, 0, 10, 15, 20, 5, 1, 11, 16, 21, 6, 2, 12, 17, 22, 7, 3, 13, 18, 23, 8])
    (permIndex [5, 10, 15, 20, 0, 9, 14, 19, 24, 4, 6, 11, 16, 21, 1, 7, 12, 17, 22, 2, 8, 13, 18, 23, 3])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_6
lemma sub_29 : SubRefute 22020789 4 :=
  subRefute_perm (M := 22020789) (M' := 14798) (k := 4) (k' := 4)
    (permIndex [14, 9, 4, 24, 19, 10, 5, 0, 20, 15, 12, 7, 2, 22, 17, 11, 6, 1, 21, 16, 13, 8, 3, 23, 18])
    (permIndex [7, 17, 12, 22, 2, 6, 16, 11, 21, 1, 5, 15, 10, 20, 0, 9, 19, 14, 24, 4, 8, 18, 13, 23, 3])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_6
lemma sub_30 : SubRefute 22042272 4 :=
  subRefute_perm (M := 22042272) (M' := 14798) (k := 4) (k' := 4)
    (permIndex [4, 9, 14, 24, 19, 0, 5, 10, 20, 15, 2, 7, 12, 22, 17, 1, 6, 11, 21, 16, 3, 8, 13, 23, 18])
    (permIndex [5, 15, 10, 20, 0, 6, 16, 11, 21, 1, 7, 17, 12, 22, 2, 9, 19, 14, 24, 4, 8, 18, 13, 23, 3])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_6
lemma sub_31 : SubRefute 22708245 4 :=
  subRefute_perm (M := 22708245) (M' := 14798) (k := 4) (k' := 4)
    (permIndex [9, 19, 4, 24, 14, 5, 15, 0, 20, 10, 7, 17, 2, 22, 12, 6, 16, 1, 21, 11, 8, 18, 3, 23, 13])
    (permIndex [7, 17, 12, 22, 2, 5, 15, 10, 20, 0, 9, 19, 14, 24, 4, 6, 16, 11, 21, 1, 8, 18, 13, 23, 3])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_6
lemma sub_32 : SubRefute 22729728 4 :=
  subRefute_perm (M := 22729728) (M' := 14798) (k := 4) (k' := 4)
    (permIndex [4, 19, 14, 24, 9, 0, 15, 10, 20, 5, 2, 17, 12, 22, 7, 1, 16, 11, 21, 6, 3, 18, 13, 23, 8])
    (permIndex [5, 15, 10, 20, 0, 9, 19, 14, 24, 4, 7, 17, 12, 22, 2, 6, 16, 11, 21, 1, 8, 18, 13, 23, 3])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_6
lemma sub_33 : SubRefute 23812096 4 :=
  subRefute_perm (M := 23812096) (M' := 14798) (k := 4) (k' := 4)
    (permIndex [4, 24, 14, 19, 9, 1, 21, 11, 16, 6, 2, 22, 12, 17, 7, 0, 20, 10, 15, 5, 3, 23, 13, 18, 8])
    (permIndex [15, 5, 10, 20, 0, 19, 9, 14, 24, 4, 17, 7, 12, 22, 2, 18, 8, 13, 23, 3, 16, 6, 11, 21, 1])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_6
lemma sub_34 : SubRefute 26240025 4 :=
  subRefute_perm (M := 26240025) (M' := 14798) (k := 4) (k' := 4)
    (permIndex [9, 14, 4, 24, 19, 5, 10, 0, 20, 15, 8, 13, 3, 23, 18, 6, 11, 1, 21, 16, 7, 12, 2, 22, 17])
    (permIndex [7, 17, 22, 12, 2, 5, 15, 20, 10, 0, 6, 16, 21, 11, 1, 9, 19, 24, 14, 4, 8, 18, 23, 13, 3])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_6
lemma sub_35 : SubRefute 26240800 4 :=
  subRefute_perm (M := 26240800) (M' := 14798) (k := 4) (k' := 4)
    (permIndex [4, 14, 9, 24, 19, 0, 10, 5, 20, 15, 3, 13, 8, 23, 18, 1, 11, 6, 21, 16, 2, 12, 7, 22, 17])
    (permIndex [5, 15, 20, 10, 0, 7, 17, 22, 12, 2, 6, 16, 21, 11, 1, 9, 19, 24, 14, 4, 8, 18, 23, 13, 3])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_6
lemma sub_36 : SubRefute 27033625 4 :=
  subRefute_perm (M := 27033625) (M' := 14798) (k := 4) (k' := 4)
    (permIndex [9, 19, 4, 24, 14, 5, 15, 0, 20, 10, 8, 18, 3, 23, 13, 6, 16, 1, 21, 11, 7, 17, 2, 22, 12])
    (permIndex [7, 17, 22, 12, 2, 5, 15, 20, 10, 0, 9, 19, 24, 14, 4, 6, 16, 21, 11, 1, 8, 18, 23, 13, 3])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_6
lemma sub_37 : SubRefute 27034400 4 :=
  subRefute_perm (M := 27034400) (M' := 14798) (k := 4) (k' := 4)
    (permIndex [4, 19, 9, 24, 14, 0, 15, 5, 20, 10, 3, 18, 8, 23, 13, 1, 16, 6, 21, 11, 2, 17, 7, 22, 12])
    (permIndex [5, 15, 20, 10, 0, 7, 17, 22, 12, 2, 9, 19, 24, 14, 4, 6, 16, 21, 11, 1, 8, 18, 23, 13, 3])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_6
lemma sub_38 : SubRefute 28115776 4 :=
  subRefute_perm (M := 28115776) (M' := 14798) (k := 4) (k' := 4)
    (permIndex [4, 24, 9, 19, 14, 1, 21, 6, 16, 11, 3, 23, 8, 18, 13, 0, 20, 5, 15, 10, 2, 22, 7, 17, 12])
    (permIndex [15, 5, 20, 10, 0, 17, 7, 22, 12, 2, 19, 9, 24, 14, 4, 18, 8, 23, 13, 3, 16, 6, 21, 11, 1])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_6
lemma sub_39 : SubRefute 29389696 4 :=
  subRefute_perm (M := 29389696) (M' := 14798) (k := 4) (k' := 4)
    (permIndex [4, 24, 9, 14, 19, 2, 22, 7, 12, 17, 3, 23, 8, 13, 18, 0, 20, 5, 10, 15, 1, 21, 6, 11, 16])
    (permIndex [15, 20, 5, 10, 0, 17, 22, 7, 12, 2, 18, 23, 8, 13, 3, 19, 24, 9, 14, 4, 16, 21, 6, 11, 1])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_6
def inpw_40 : List W := [⟨992,0xfff,0x333333,0xccc,0x333ccc,0,0,0⟩,⟨31744,0xfff000,0xcccccc,0x333000,0x333ccc,0,0,0⟩,⟨1056,0xf00f,0x0,0xf00f,0xf00f,0,0,0⟩,⟨2112,0xf00f0,0x0,0xf00f0,0xf00f0,0,0,0⟩,⟨4224,0xf00,0x444444,0xb00,0x444b44,0,0,0⟩,⟨8448,0xf00000,0x111111,0xe00000,0xe11111,0,0,0⟩,⟨16896,0x0,0xaaaaaa,0x0,0xaaaaaa,0,0,0⟩]
abbrev fn_40 (k : ℕ) (s : St) : Bool := !noptF 32736 11488 21248 0xffffff 0 k s.ls s.pz s.ws
abbrev rs_40 : List St := (inpw_40.sublists.filter (okRoot 0xffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_40 : checkNode 32736 11488 21248 0xffffff 0 0 4 [] inpw_40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_40 : (rs_40).all (fn_40 4) = true := by decide +kernel
lemma sub_40 : SubRefute 32736 4 :=
  prove_submat chk_40 (ball_nil) ok_40
lemma sub_41 : SubRefute 1016800 4 :=
  subRefute_perm (M := 1016800) (M' := 32736) (k := 4) (k' := 4)
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_40
lemma sub_42 : SubRefute 1047552 4 :=
  subRefute_perm (M := 1047552) (M' := 32736) (k := 4) (k' := 4)
    (permIndex [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24])
    (permIndex [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_40
lemma sub_43 : SubRefute 6494406 4 :=
  subRefute_perm (M := 6494406) (M' := 32736) (k := 4) (k' := 4)
    (permIndex [5, 20, 10, 15, 0, 6, 21, 11, 16, 1, 7, 22, 12, 17, 2, 8, 23, 13, 18, 3, 9, 24, 14, 19, 4])
    (permIndex [4, 9, 14, 19, 24, 0, 5, 10, 15, 20, 2, 7, 12, 17, 22, 3, 8, 13, 18, 23, 1, 6, 11, 16, 21])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_40
lemma sub_44 : SubRefute 10824010 4 :=
  subRefute_perm (M := 10824010) (M' := 32736) (k := 4) (k' := 4)
    (permIndex [10, 20, 5, 15, 0, 11, 21, 6, 16, 1, 13, 23, 8, 18, 3, 12, 22, 7, 17, 2, 14, 24, 9, 19, 4])
    (permIndex [4, 9, 19, 14, 24, 2, 7, 17, 12, 22, 0, 5, 15, 10, 20, 3, 8, 18, 13, 23, 1, 6, 16, 11, 21])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_40
lemma sub_45 : SubRefute 12988812 4 :=
  subRefute_perm (M := 12988812) (M' := 32736) (k := 4) (k' := 4)
    (permIndex [15, 20, 5, 10, 0, 17, 22, 7, 12, 2, 18, 23, 8, 13, 3, 16, 21, 6, 11, 1, 19, 24, 9, 14, 4])
    (permIndex [4, 19, 9, 14, 24, 2, 17, 7, 12, 22, 3, 18, 8, 13, 23, 0, 15, 5, 10, 20, 1, 16, 6, 11, 21])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_40
lemma sub_46 : SubRefute 32506848 4 :=
  subRefute_perm (M := 32506848) (M' := 32736) (k := 4) (k' := 4)
    (permIndex [1, 2, 0, 3, 4, 6, 7, 5, 8, 9, 21, 22, 20, 23, 24, 11, 12, 10, 13, 14, 16, 17, 15, 18, 19])
    (permIndex [2, 0, 1, 3, 4, 7, 5, 6, 8, 9, 17, 15, 16, 18, 19, 22, 20, 21, 23, 24, 12, 10, 11, 13, 14])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_40
lemma sub_47 : SubRefute 32537600 4 :=
  subRefute_perm (M := 32537600) (M' := 32736) (k := 4) (k' := 4)
    (permIndex [1, 3, 0, 2, 4, 11, 13, 10, 12, 14, 21, 23, 20, 22, 24, 6, 8, 5, 7, 9, 16, 18, 15, 17, 19])
    (permIndex [2, 0, 3, 1, 4, 17, 15, 18, 16, 19, 7, 5, 8, 6, 9, 22, 20, 23, 21, 24, 12, 10, 13, 11, 14])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_40
lemma sub_48 : SubRefute 33521664 4 :=
  subRefute_perm (M := 33521664) (M' := 32736) (k := 4) (k' := 4)
    (permIndex [2, 3, 0, 1, 4, 17, 18, 15, 16, 19, 22, 23, 20, 21, 24, 7, 8, 5, 6, 9, 12, 13, 10, 11, 14])
    (permIndex [2, 3, 0, 1, 4, 17, 18, 15, 16, 19, 22, 23, 20, 21, 24, 7, 8, 5, 6, 9, 12, 13, 10, 11, 14])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_40
def inpw_49 : List W := [⟨15,0x1f,0x1ce739ce7,0x18,0x1ce739cf8,0,0,0⟩,⟨480,0xfffe0,0x210842108,0xbdee0,0x2108bdee8,0,0,0⟩,⟨15360,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0,0,0⟩,⟨1057,0x1f003ff,0x0,0x1f003ff,0x1f003ff,1,0,1⟩,⟨2114,0x3e007c00,0x42108421,0x3c007800,0x7c10f821,0,0,0⟩,⟨4228,0xf8000,0x4a5294a52,0x68000,0x4a526ca52,0,0,0⟩,⟨8456,0x7c0000000,0x318c6318c,0x4c0000000,0x4d8c6318c,0,0,0⟩]
abbrev fn_49 (k : ℕ) (s : St) : Bool := !noptF 15855 11489 4366 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_49 : List St := (inpw_49.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_49 : checkNode 15855 11489 4366 0x7ffffffff 32 32 5 [(14798,5)] inpw_49 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_49 : (rs_49).all (fn_49 5) = true := by decide +kernel
lemma sub_49 : SubRefute 15855 5 :=
  prove_submat chk_49 (ball_cons sub_6 (ball_nil)) ok_49
def inpw_50 : List W := [⟨23,0x3f,0x1c71c71c7,0x38,0x1c71c71f8,0,0,0⟩,⟨736,0xffffc0,0x208208208,0xdf7dc0,0x208df7dc8,0,0,0⟩,⟨23552,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨1057,0x3f000fff,0x0,0x3f000fff,0x3f000fff,0,0,0⟩,⟨2114,0xfc003f000,0x41041041,0xf8003e000,0xf8107e041,0,0,0⟩,⟨4228,0xfc0000,0x492492492,0xb40000,0x492b52492,0,0,0⟩,⟨16912,0x0,0xb2cb2cb2c,0x0,0xb2cb2cb2c,0,0,0⟩]
abbrev fn_50 (k : ℕ) (s : St) : Bool := !noptF 24311 3297 21014 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_50 : List St := (inpw_50.sublists.filter (okRoot 0xfffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_50 : checkNode 24311 3297 21014 0xfffffffff 0 0 4 [] inpw_50 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_50 : (rs_50).all (fn_50 4) = true := by decide +kernel
lemma sub_50 : SubRefute 24311 4 :=
  prove_submat chk_50 (ball_nil) ok_50
lemma sub_51 : SubRefute 28539 4 :=
  subRefute_perm (M := 28539) (M' := 24311) (k := 4) (k' := 4)
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_50
def inpw_52 : List W := [⟨7,0xf,0x33333333,0xc,0x3333333c,0,0,0⟩,⟨224,0xfff0,0x0,0xfff0,0xfff0,0,0,0⟩,⟨7168,0xff0000,0x44444444,0xbb0000,0x44bb4444,0,0,0⟩,⟨229376,0xff000000,0x88888888,0x77000000,0x77888888,0,0,0⟩,⟨33825,0xf0f00ff,0x0,0xf0f00ff,0xf0f00ff,0,0,0⟩,⟨67650,0xf00f00,0x99999999,0x600600,0x99699699,0,0,0⟩,⟨135300,0xf000f000,0x66666666,0x90009000,0x96669666,0,0,0⟩]
abbrev fn_52 (k : ℕ) (s : St) : Bool := !noptF 236775 167137 69638 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_52 : List St := (inpw_52.sublists.filter (okRoot 0xffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_52 : checkNode 236775 167137 69638 0xffffffff 0 0 4 [] inpw_52 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_52 : (rs_52).all (fn_52 4) = true := by decide +kernel
lemma sub_52 : SubRefute 236775 4 :=
  prove_submat chk_52 (ball_nil) ok_52
lemma sub_53 : SubRefute 372075 4 :=
  subRefute_perm (M := 372075) (M' := 236775) (k := 4) (k' := 4)
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_52
lemma sub_54 : SubRefute 439725 4 :=
  subRefute_perm (M := 439725) (M' := 236775) (k := 4) (k' := 4)
    (permIndex [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24])
    (permIndex [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_52
def inpw_55 : List W := [⟨14,0x0,0x1c71c71c7,0x0,0x1c71c71c7,1,0,1⟩,⟨448,0xfff,0x208208208,0xdf7,0x208208df7,262144,0,262144⟩,⟨14336,0xfff000,0x410410410,0xbef000,0x410bef410,4096,0,4096⟩,⟨458752,0xfff000000,0x820820820,0x7df000000,0x7df820820,64,0,64⟩,⟨67650,0x3f03f,0x861861861,0x1e01e,0x86185e85e,0,0,0⟩,⟨135300,0x3f000fc0,0x492492492,0x2d000b40,0x4ad492b52,0,0,0⟩,⟨270600,0xfc0fc0000,0x30c30c30c,0xcc0cc0000,0xcccccc30c,0,0,0⟩]
abbrev fn_55 (k : ℕ) (s : St) : Bool := !noptF 473550 403648 69902 0xfffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_55 : List St := (inpw_55.sublists.filter (okRoot 0xfffffffff 8521760 8788064 6)).map (fun l => ⟨0, Nat.sub 8788064 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_55 : checkNode 473550 403648 69902 0xfffffffff 8521760 8788064 6 [(473536,6),(14798,5),(459214,5),(473102,5)] inpw_55 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_55 : (rs_55).all (fn_55 6) = true := by decide +kernel
lemma sub_55 : SubRefute 473550 6 :=
  prove_submat chk_55 (ball_cons sub_9 (ball_cons sub_6 (ball_cons sub_7 (ball_cons sub_8 (ball_nil))))) ok_55
lemma sub_56 : SubRefute 492015 5 :=
  subRefute_perm (M := 492015) (M' := 15855) (k := 5) (k' := 5)
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_49
lemma sub_57 : SubRefute 506895 5 :=
  subRefute_perm (M := 506895) (M' := 15855) (k := 5) (k' := 5)
    (permIndex [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24])
    (permIndex [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_49
lemma sub_58 : SubRefute 754423 4 :=
  subRefute_perm (M := 754423) (M' := 24311) (k := 4) (k' := 4)
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_50
lemma sub_59 : SubRefute 912411 4 :=
  subRefute_perm (M := 912411) (M' := 24311) (k := 4) (k' := 4)
    (permIndex [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24])
    (permIndex [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_50
lemma sub_60 : SubRefute 951229 4 :=
  subRefute_perm (M := 951229) (M' := 24311) (k := 4) (k' := 4)
    (permIndex [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24])
    (permIndex [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_50
lemma sub_61 : SubRefute 979997 4 :=
  subRefute_perm (M := 979997) (M' := 24311) (k := 4) (k' := 4)
    (permIndex [0, 3, 2, 1, 4, 15, 18, 17, 16, 19, 10, 13, 12, 11, 14, 5, 8, 7, 6, 9, 20, 23, 22, 21, 24])
    (permIndex [0, 3, 2, 1, 4, 15, 18, 17, 16, 19, 10, 13, 12, 11, 14, 5, 8, 7, 6, 9, 20, 23, 22, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_50
lemma sub_62 : SubRefute 1014720 6 :=
  subRefute_perm (M := 1014720) (M' := 473550) (k := 6) (k' := 6)
    (permIndex [4, 9, 14, 19, 24, 1, 6, 11, 16, 21, 2, 7, 12, 17, 22, 3, 8, 13, 18, 23, 0, 5, 10, 15, 20])
    (permIndex [20, 5, 10, 15, 0, 21, 6, 11, 16, 1, 22, 7, 12, 17, 2, 23, 8, 13, 18, 3, 24, 9, 14, 19, 4])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_55
def inpw_63 : List W := [⟨7,0xf,0x33333333,0xc,0x3333333c,0,0,0⟩,⟨224,0xfff0,0x0,0xfff0,0xfff0,1,0,1⟩,⟨7168,0xff0000,0x44444444,0xbb0000,0x44bb4444,4096,0,4096⟩,⟨7340032,0xff000000,0x88888888,0x77000000,0x77888888,0,0,0⟩,⟨1049633,0xf00ff,0x88888888,0x70077,0x88878877,0,0,0⟩,⟨2099266,0xff00f00,0x11111111,0xee00e00,0x1ee11e11,64,0,64⟩,⟨4198532,0xf000f000,0x66666666,0x90009000,0x96669666,0,0,0⟩]
abbrev fn_63 (k : ℕ) (s : St) : Bool := !noptF 7347431 6294753 1052678 0xffffffff 133152 k s.ls s.pz s.ws
abbrev rs_63 : List St := (inpw_63.sublists.filter (okRoot 0xffffffff 133152 137312 6)).map (fun l => ⟨0, Nat.sub 137312 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_63 : checkNode 7347431 6294753 1052678 0xffffffff 133152 137312 6 [(7347207,6),(5248165,5),(7340263,5)] inpw_63 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_63 : (rs_63).all (fn_63 6) = true := by decide +kernel
lemma sub_63 : SubRefute 7347431 6 :=
  prove_submat chk_63 (ball_cons sub_14 (ball_cons sub_2 (ball_cons sub_13 (ball_nil)))) ok_63
lemma sub_64 : SubRefute 7569639 6 :=
  subRefute_perm (M := 7569639) (M' := 7347431) (k := 6) (k' := 6)
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_63
def inpw_65 : List W := [⟨7,0x1f,0xc6318c63,0x1c,0xc6318c7c,4096,0,4096⟩,⟨7168,0x7fe0,0x108421084,0x6f60,0x108426f64,64,0,64⟩,⟨229376,0x1ff8000,0x210842108,0x17b8000,0x2117ba108,1,0,1⟩,⟨7340032,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0,0,0⟩,⟨1082369,0xf83ff,0x421084210,0x781ef,0x42107c1ef,0,0,0⟩,⟨2164738,0x3e007c00,0x25294a529,0x2c005800,0x26c94d929,16777216,0,16777216⟩,⟨4329476,0x7c1f00000,0x18c6318c6,0x641900000,0x64d9318c6,262144,0,262144⟩]
abbrev fn_65 (k : ℕ) (s : St) : Bool := !noptF 7576583 6458369 1118214 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev rs_65 : List St := (inpw_65.sublists.filter (okRoot 0x7ffffffff 545392672 562432032 6)).map (fun l => ⟨0, Nat.sub 562432032 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_65 : checkNode 7576583 6458369 1118214 0x7ffffffff 545392672 562432032 6 [(7347207,6),(7569415,6),(7576576,6),(3247107,5),(5411845,5)] inpw_65 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_65 : (rs_65).all (fn_65 6) = true := by decide +kernel
lemma sub_65 : SubRefute 7576583 6 :=
  prove_submat chk_65 (ball_cons sub_14 (ball_cons sub_15 (ball_cons sub_16 (ball_cons sub_1 (ball_cons sub_3 (ball_nil)))))) ok_65
lemma sub_66 : SubRefute 11545963 6 :=
  subRefute_perm (M := 11545963) (M' := 7347431) (k := 6) (k' := 6)
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_63
lemma sub_67 : SubRefute 11895147 6 :=
  subRefute_perm (M := 11895147) (M' := 7576583) (k := 6) (k' := 6)
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_65
lemma sub_68 : SubRefute 11906059 6 :=
  subRefute_perm (M := 11906059) (M' := 7347431) (k := 6) (k' := 6)
    (permIndex [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24])
    (permIndex [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_63
lemma sub_69 : SubRefute 13645229 6 :=
  subRefute_perm (M := 13645229) (M' := 7576583) (k := 6) (k' := 6)
    (permIndex [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24])
    (permIndex [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_65
lemma sub_70 : SubRefute 14057901 6 :=
  subRefute_perm (M := 14057901) (M' := 7347431) (k := 6) (k' := 6)
    (permIndex [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24])
    (permIndex [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_63
lemma sub_71 : SubRefute 14070797 6 :=
  subRefute_perm (M := 14070797) (M' := 7347431) (k := 6) (k' := 6)
    (permIndex [0, 3, 2, 1, 4, 15, 18, 17, 16, 19, 10, 13, 12, 11, 14, 5, 8, 7, 6, 9, 20, 23, 22, 21, 24])
    (permIndex [0, 3, 2, 1, 4, 15, 18, 17, 16, 19, 10, 13, 12, 11, 14, 5, 8, 7, 6, 9, 20, 23, 22, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_63
def inpw_72 : List W := [⟨23,0x3f,0x1c71c71c7,0x38,0x1c71c71f8,0,0,0⟩,⟨736,0xffffc0,0x208208208,0xdf7dc0,0x208df7dc8,0,0,0⟩,⟨24117248,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨1048609,0xfff,0x410410410,0xbef,0x410410bef,0,0,0⟩,⟨2097218,0x3f03f000,0x41041041,0x3e03e000,0x7e07e041,4096,0,4096⟩,⟨4194436,0xfc0fc0000,0x82082082,0xf40f40000,0xf42f42082,64,0,64⟩,⟨16777744,0x0,0xb2cb2cb2c,0x0,0xb2cb2cb2c,1,0,1⟩]
abbrev fn_72 (k : ℕ) (s : St) : Bool := !noptF 24118007 6291681 17826326 0xfffffffff 133152 k s.ls s.pz s.ws
abbrev rs_72 : List St := (inpw_72.sublists.filter (okRoot 0xfffffffff 133152 133152 5)).map (fun l => ⟨0, Nat.sub 133152 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_72 : checkNode 24118007 6291681 17826326 0xfffffffff 133152 133152 5 [(7340263,5),(19923571,5),(22020789,5)] inpw_72 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_72 : (rs_72).all (fn_72 5) = true := by decide +kernel
lemma sub_72 : SubRefute 24118007 5 :=
  prove_submat chk_72 (ball_cons sub_13 (ball_cons sub_25 (ball_cons sub_29 (ball_nil)))) ok_72
def inpw_73 : List W := [⟨23,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨23552,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨24117248,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨1049601,0x3fff,0x204081020,0x2fdf,0x204082fdf,0,0,0⟩,⟨2099202,0xfffc000,0x10204081,0xfdf8000,0x1fdf8081,0,0,0⟩,⟨4198404,0x7f0000000,0xa142850a,0x750000000,0x75142850a,64,0,64⟩,⟨16793616,0x0,0x54a952a54,0x0,0x54a952a54,1,0,1⟩]
abbrev fn_73 (k : ℕ) (s : St) : Bool := !noptF 24140823 6294529 17846294 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev rs_73 : List St := (inpw_73.sublists.filter (okRoot 0x7ffffffff 2080 2144 6)).map (fun l => ⟨0, Nat.sub 2144 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_73 : checkNode 24140823 6294529 17846294 0x7ffffffff 2080 2144 6 [(7347207,6),(19942419,5)] inpw_73 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_73 : (rs_73).all (fn_73 6) = true := by decide +kernel
lemma sub_73 : SubRefute 24140823 6 :=
  prove_submat chk_73 (ball_cons sub_14 (ball_cons sub_26 (ball_nil))) ok_73
lemma sub_74 : SubRefute 24870935 6 :=
  subRefute_perm (M := 24870935) (M' := 24140823) (k := 6) (k' := 6)
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_73
lemma sub_75 : SubRefute 24894464 6 :=
  subRefute_perm (M := 24894464) (M' := 473550) (k := 6) (k' := 6)
    (permIndex [4, 14, 19, 24, 9, 0, 10, 15, 20, 5, 1, 11, 16, 21, 6, 2, 12, 17, 22, 7, 3, 13, 18, 23, 8])
    (permIndex [5, 10, 15, 20, 0, 9, 14, 19, 24, 4, 6, 11, 16, 21, 1, 7, 12, 17, 22, 2, 8, 13, 18, 23, 3])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_55
lemma sub_76 : SubRefute 28312443 6 :=
  subRefute_perm (M := 28312443) (M' := 24140823) (k := 6) (k' := 6)
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_73
lemma sub_77 : SubRefute 28339227 5 :=
  subRefute_perm (M := 28339227) (M' := 24118007) (k := 5) (k' := 5)
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_72
lemma sub_78 : SubRefute 29196315 6 :=
  subRefute_perm (M := 29196315) (M' := 24140823) (k := 6) (k' := 6)
    (permIndex [0, 3, 1, 2, 4, 5, 8, 6, 7, 9, 15, 18, 16, 17, 19, 10, 13, 11, 12, 14, 20, 23, 21, 22, 24])
    (permIndex [0, 2, 3, 1, 4, 5, 7, 8, 6, 9, 15, 17, 18, 16, 19, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_73
lemma sub_79 : SubRefute 29197152 6 :=
  subRefute_perm (M := 29197152) (M' := 473550) (k := 6) (k' := 6)
    (permIndex [4, 9, 19, 24, 14, 0, 5, 15, 20, 10, 1, 6, 16, 21, 11, 3, 8, 18, 23, 13, 2, 7, 17, 22, 12])
    (permIndex [5, 10, 20, 15, 0, 6, 11, 21, 16, 1, 9, 14, 24, 19, 4, 7, 12, 22, 17, 2, 8, 13, 23, 18, 3])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_55
lemma sub_80 : SubRefute 30409661 6 :=
  subRefute_perm (M := 30409661) (M' := 24140823) (k := 6) (k' := 6)
    (permIndex [0, 2, 3, 1, 4, 10, 12, 13, 11, 14, 5, 7, 8, 6, 9, 15, 17, 18, 16, 19, 20, 22, 23, 21, 24])
    (permIndex [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 5, 8, 6, 7, 9, 15, 18, 16, 17, 19, 20, 23, 21, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_73
lemma sub_81 : SubRefute 30438429 6 :=
  subRefute_perm (M := 30438429) (M' := 24140823) (k := 6) (k' := 6)
    (permIndex [0, 3, 2, 1, 4, 5, 8, 7, 6, 9, 10, 13, 12, 11, 14, 15, 18, 17, 16, 19, 20, 23, 22, 21, 24])
    (permIndex [0, 3, 2, 1, 4, 5, 8, 7, 6, 9, 10, 13, 12, 11, 14, 15, 18, 17, 16, 19, 20, 23, 22, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_73
lemma sub_82 : SubRefute 30439328 6 :=
  subRefute_perm (M := 30439328) (M' := 473550) (k := 6) (k' := 6)
    (permIndex [4, 9, 14, 24, 19, 0, 5, 10, 20, 15, 2, 7, 12, 22, 17, 3, 8, 13, 23, 18, 1, 6, 11, 21, 16])
    (permIndex [5, 20, 10, 15, 0, 6, 21, 11, 16, 1, 7, 22, 12, 17, 2, 9, 24, 14, 19, 4, 8, 23, 13, 18, 3])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_55
lemma sub_83 : SubRefute 31359005 5 :=
  subRefute_perm (M := 31359005) (M' := 24118007) (k := 5) (k' := 5)
    (permIndex [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24])
    (permIndex [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_72
def inpw_84 : List W := [⟨7,0x1f,0x6318c6318c63,0x1c,0x6318c6318c7c,1073741824,0,1073741824⟩,⟨224,0xfffe0,0x0,0xfffe0,0xfffe0,18018797646778368,0,18018797646778368⟩,⟨7168,0x3ff00000,0x842108421084,0x37b00000,0x842137b21084,1152921573343100992,0,1152921573343100992⟩,⟨229376,0xffc0000000,0x1084210842108,0xbdc0000000,0x108bdd0842108,1153202979583819777,0,1153202979583819777⟩,⟨7340032,0x3ff0000000000,0x2108421084210,0x1ef0000000000,0x1ef8421084210,4722366482869645213696,0,4722366482869645213696⟩,⟨1082401,0x7c1f003ff,0x2108421084210,0x3c0f001ef,0x21083e0f841ef,73786976294838206464,0,73786976294838206464⟩,⟨2164802,0x1f003e007c00,0x1294a5294a529,0x16002c005800,0x1364a6c94d929,18295873486192640,0,18295873486192640⟩,⟨4329604,0x3e0f8000f8000,0xc6318c6318c6,0x320c8000c8000,0x326c98c6c98c6,4466765987840,0,4466765987840⟩]
abbrev fn_84 (k : ℕ) (s : St) : Bool := !noptF 7576807 6458593 1118214 0x3ffffffffffff 153514389792333863454752 k s.ls s.pz s.ws
abbrev rs_84 : List St := (inpw_84.sublists.filter (okRoot 0x3ffffffffffff 153514389792333863454752 163109039154353639131168 7)).map (fun l => ⟨0, Nat.sub 163109039154353639131168 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_84 : checkNode 7576807 6458593 1118214 0x3ffffffffffff 153514389792333863454752 163109039154353639131168 7 [(7347431,7),(7569639,7),(7576583,7),(7347207,6),(7569415,6),(7576576,6),(3244131,5),(3247107,5),(5248165,5),(5411845,5),(7340263,5),(6494406,5),(236775,5)] inpw_84 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_84 : (rs_84).all (fn_84 7) = true := by decide +kernel
lemma sub_84 : SubRefute 7576807 7 :=
  prove_submat chk_84 (ball_cons sub_63 (ball_cons sub_64 (ball_cons sub_65 (ball_cons sub_14 (ball_cons sub_15 (ball_cons sub_16 (ball_cons sub_0 (ball_cons sub_1 (ball_cons sub_2 (ball_cons sub_3 (ball_cons sub_13 (ball_cons sub_43 (ball_cons sub_52 (ball_nil)))))))))))))) ok_84
lemma sub_85 : SubRefute 11906411 7 :=
  subRefute_perm (M := 11906411) (M' := 7576807) (k := 7) (k' := 7)
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_84
lemma sub_86 : SubRefute 14071213 7 :=
  subRefute_perm (M := 14071213) (M' := 7576807) (k := 7) (k' := 7)
    (permIndex [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24])
    (permIndex [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_84
def inpw_87 : List W := [⟨19,0xff,0x3030303030303,0xfc,0x30303030303fc,1090519040,0,1090519040⟩,⟨608,0xffff00,0x4040404040404,0xfbfb00,0x4040404fbfb04,1074004032,0,1074004032⟩,⟨19456,0xffff000000,0x8080808080808,0xf7f7000000,0x808f7f7080808,16781313,0,16781313⟩,⟨622592,0xff0000000000,0x30303030303030,0xcf0000000000,0x30cf3030303030,266240,0,266240⟩,⟨19922944,0xff000000000000,0xc0c0c0c0c0c0c0,0x3f000000000000,0x3fc0c0c0c0c0c0,0,0,0⟩,⟨1082401,0xff00ff00ffff,0x40404040404040,0xbf00bf00bfbf,0x40bf40bf40bfbf,0,0,0⟩,⟨2164802,0xff00ff00ff0000,0x11111111111111,0xee00ee00ee0000,0xee11ee11ee1111,0,0,0⟩,⟨17318416,0x0,0xaeaeaeaeaeaeae,0x0,0xaeaeaeaeaeaeae,65,0,65⟩]
abbrev fn_87 (k : ℕ) (s : St) : Bool := !noptF 20565619 2133089 18432530 0xffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev rs_87 : List St := (inpw_87.sublists.filter (okRoot 0xffffffffffffff 34905131040 34905131040 5)).map (fun l => ⟨0, Nat.sub 34905131040 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_87 : checkNode 20565619 2133089 18432530 0xffffffffffffff 34905131040 34905131040 5 [(3244131,5),(3247107,5),(19923571,5),(19942419,5),(20546144,5),(20564992,5)] inpw_87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_87 : (rs_87).all (fn_87 5) = true := by decide +kernel
lemma sub_87 : SubRefute 20565619 5 :=
  prove_submat chk_87 (ball_cons sub_0 (ball_cons sub_1 (ball_cons sub_25 (ball_cons sub_26 (ball_cons sub_27 (ball_cons sub_28 (ball_nil))))))) ok_87
lemma sub_88 : SubRefute 22730421 5 :=
  subRefute_perm (M := 22730421) (M' := 20565619) (k := 5) (k' := 5)
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_87
def inpw_89 : List W := [⟨22,0x0,0xe070381c0e07,0x0,0xe070381c0e07,65,0,65⟩,⟨704,0x3ffff,0x1008040201008,0x3eff7,0x100804023eff7,64,0,64⟩,⟨22528,0x7fc0000,0x6030180c06030,0x73c0000,0x60301873c6030,0,0,0⟩,⟨720896,0xff8000000,0x180c06030180c0,0x9f8000000,0x180c09fb0180c0,0,0,0⟩,⟨23068672,0x3ffff000000000,0x20100804020100,0x1feff000000000,0x1feff804020100,1,0,1⟩,⟨2164802,0x1ff007fc01ff,0x8241209048241,0x1be006f801be,0x83be20ef883be,0,0,0⟩,⟨4329604,0x3fe00ff803fe00,0x2412090482412,0x3da00f6803da00,0x3da12f684bda12,0,0,0⟩,⟨17318416,0x0,0x359acd66b359ac,0x0,0x359acd66b359ac,4096,0,4096⟩]
abbrev fn_89 (k : ℕ) (s : St) : Bool := !noptF 23812822 6424768 17388054 0x3fffffffffffff 133152 k s.ls s.pz s.ws
abbrev rs_89 : List St := (inpw_89.sublists.filter (okRoot 0x3fffffffffffff 133152 133152 5)).map (fun l => ⟨0, Nat.sub 133152 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_89 : checkNode 23812822 6424768 17388054 0x3fffffffffffff 133152 133152 5 [(744128,5),(23812096,5),(6494406,5)] inpw_89 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_89 : (rs_89).all (fn_89 5) = true := by decide +kernel
lemma sub_89 : SubRefute 23812822 5 :=
  prove_submat chk_89 (ball_cons sub_10 (ball_cons sub_33 (ball_cons sub_43 (ball_nil)))) ok_89
lemma sub_90 : SubRefute 27060025 5 :=
  subRefute_perm (M := 27060025) (M' := 20565619) (k := 5) (k' := 5)
    (permIndex [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24])
    (permIndex [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_87
lemma sub_91 : SubRefute 28142426 5 :=
  subRefute_perm (M := 28142426) (M' := 23812822) (k := 5) (k' := 5)
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_89
lemma sub_92 : SubRefute 30307228 5 :=
  subRefute_perm (M := 30307228) (M' := 23812822) (k := 5) (k' := 5)
    (permIndex [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24])
    (permIndex [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_89
def inpw_93 : List W := [⟨15,0x3f,0x1c71c71c71c71c7,0x38,0x1c71c71c71c71f8,64,0,64⟩,⟨480,0xffffc0,0x208208208208208,0xdf7dc0,0x208208208df7dc8,4398063288320,0,4398063288320⟩,⟨15360,0x3ffff000000,0x410410410410410,0x2fbef000000,0x41042fbef410410,68719738880,0,68719738880⟩,⟨491520,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,1073745920,0,1073745920⟩,⟨33825,0xfc003f000fff,0x0,0xfc003f000fff,0xfc003f000fff,4467839729729,0,4467839729729⟩,⟨67650,0xfc003f000,0x861861861861861,0x78001e000,0x8618617a185e861,1152921504606846976,0,1152921504606846976⟩,⟨135300,0x3f000000fc0000,0x492492492492492,0x2d000000b40000,0x4ad492492b52492,18014398509481984,0,18014398509481984⟩,⟨270600,0xfc003f000000000,0x30c30c30c30c30c,0xcc0033000000000,0xccc33330c30c30c,281474976710656,0,281474976710656⟩]
abbrev fn_93 (k : ℕ) (s : St) : Bool := !noptF 507375 437473 69902 0xfffffffffffffff 37479099070394009632 k s.ls s.pz s.ws
abbrev rs_93 : List St := (inpw_93.sublists.filter (okRoot 0xfffffffffffffff 37479099070394009632 39821542762276591712 7)).map (fun l => ⟨0, Nat.sub 39821542762276591712 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_93 : checkNode 507375 437473 69902 0xfffffffffffffff 37479099070394009632 39821542762276591712 7 [(473550,7),(473536,6),(15855,6),(492015,6),(506895,6),(14798,5),(459214,5),(473102,5),(236775,5),(372075,5),(439725,5)] inpw_93 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_93 : (rs_93).all (fn_93 7) = true := by decide +kernel
lemma sub_93 : SubRefute 507375 7 :=
  prove_submat chk_93 (ball_cons sub_55 (ball_cons sub_9 (ball_cons sub_49 (ball_cons sub_56 (ball_cons sub_57 (ball_cons sub_6 (ball_cons sub_7 (ball_cons sub_8 (ball_cons sub_52 (ball_cons sub_53 (ball_cons sub_54 (ball_nil)))))))))))) ok_93
def inpw_94 : List W := [⟨23,0xff,0x707070707070707,0xf8,0x7070707070707f8,1,0,1⟩,⟨736,0xffffff00,0x808080808080808,0xf7f7f700,0x8080808f7f7f708,0,0,0⟩,⟨23552,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,262144,0,262144⟩,⟨753664,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,64,0,64⟩,⟨33825,0xff00ff0000ffff,0x0,0xff00ff0000ffff,0xff00ff0000ffff,1,0,1⟩,⟨67650,0xff0000ff0000,0x4141414141414141,0xbe0000be0000,0x4141be4141be4141,0,0,0⟩,⟨135300,0xff000000ff000000,0x1212121212121212,0xed000000ed000000,0xed121212ed121212,0,0,0⟩,⟨541200,0x0,0xacacacacacacacac,0x0,0xacacacacacacacac,4096,0,4096⟩]
abbrev fn_94 (k : ℕ) (s : St) : Bool := !noptF 777975 167137 610838 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_94 : List St := (inpw_94.sublists.filter (okRoot 0xffffffffffffffff 8521760 8521760 5)).map (fun l => ⟨0, Nat.sub 8521760 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_94 : checkNode 777975 167137 610838 0xffffffffffffffff 8521760 8521760 5 [(744128,5),(24311,5),(236775,5),(754423,5)] inpw_94 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_94 : (rs_94).all (fn_94 5) = true := by decide +kernel
lemma sub_94 : SubRefute 777975 5 :=
  prove_submat chk_94 (ball_cons sub_10 (ball_cons sub_50 (ball_cons sub_52 (ball_cons sub_58 (ball_nil))))) ok_94
lemma sub_95 : SubRefute 913275 5 :=
  subRefute_perm (M := 913275) (M' := 777975) (k := 5) (k' := 5)
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_94
lemma sub_96 : SubRefute 980925 5 :=
  subRefute_perm (M := 980925) (M' := 777975) (k := 5) (k' := 5)
    (permIndex [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24])
    (permIndex [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_94
def inpw_97 : List W := [⟨15,0x3f,0x1c71c71c71c71c7,0x38,0x1c71c71c71c71f8,4398046511104,0,4398046511104⟩,⟨480,0xffffc0,0x208208208208208,0xdf7dc0,0x208208208df7dc8,302231454903726013415424,0,302231454903726013415424⟩,⟨15360,0x3ffff000000,0x410410410410410,0x2fbef000000,0x41042fbef410410,4722366482870735732736,0,4722366482870735732736⟩,⟨15728640,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,73787257769814917120,0,73787257769814917120⟩,⟨1049633,0x3f000fff,0x820820820820820,0x1f0007df,0x82082081f8207df,73786976294838206464,0,73786976294838206464⟩,⟨2099266,0xfc0fc003f000,0x41041041041041,0xf80f8003e000,0x41f81f8107e041,1170940370956062720,0,1170940370956062720⟩,⟨4198532,0x3f000000fc0000,0x492492492492492,0x2d000000b40000,0x4ad492492b52492,302232607825161917300800,0,302232607825161917300800⟩,⟨8397064,0xfc003f000000000,0x30c30c30c30c30c,0xcc0033000000000,0xccc33330c30c30c,4722384497268154957825,0,4722384497268154957825⟩]
abbrev fn_97 (k : ℕ) (s : St) : Bool := !noptF 15744495 14691553 1052942 0xfffffffffffffff 9824920946709367261104160 k s.ls s.pz s.ws
abbrev rs_97 : List St := (inpw_97.sublists.filter (okRoot 0xfffffffffffffff 9824920946709367261104160 10746007285177427608344673 8)).map (fun l => ⟨0, Nat.sub 10746007285177427608344673 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_97 : checkNode 15744495 14691553 1052942 0xfffffffffffffff 9824920946709367261104160 10746007285177427608344673 8 [(7347431,7),(11545963,7),(13645229,7),(7347207,6),(11534699,6),(13631917,6),(13644813,6),(13645216,6),(15855,6),(5248165,5),(9446697,5),(14798,5),(7340263,5),(11545611,5)] inpw_97 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_97 : (rs_97).all (fn_97 8) = true := by decide +kernel
lemma sub_97 : SubRefute 15744495 8 :=
  prove_submat chk_97 (ball_cons sub_63 (ball_cons sub_66 (ball_cons sub_69 (ball_cons sub_14 (ball_cons sub_17 (ball_cons sub_21 (ball_cons sub_22 (ball_cons sub_23 (ball_cons sub_49 (ball_cons sub_2 (ball_cons sub_4 (ball_cons sub_6 (ball_cons sub_13 (ball_cons sub_18 (ball_nil))))))))))))))) ok_97
lemma sub_98 : SubRefute 16220655 8 :=
  subRefute_perm (M := 16220655) (M' := 15744495) (k := 8) (k' := 8)
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_97
lemma sub_99 : SubRefute 16235535 8 :=
  subRefute_perm (M := 16235535) (M' := 15744495) (k := 8) (k' := 8)
    (permIndex [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24])
    (permIndex [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_97
def inpw_100 : List W := [⟨480,0xfff,0x111111111111,0xeee,0x111111111eee,64,0,64⟩,⟨15360,0xfff000,0x222222222222,0xddd000,0x222222ddd222,4096,0,4096⟩,⟨491520,0xfff000000,0x444444444444,0xbbb000000,0x444bbb444444,262144,0,262144⟩,⟨15728640,0xfff000000000,0x888888888888,0x777000000000,0x777888888888,1,0,1⟩,⟨1082400,0xf00f00f,0x888888888888,0x7007007,0x888887887887,1,0,1⟩,⟨2164800,0xf0000f00f0,0x444444444444,0xb0000b00b0,0x44b4444b44b4,262144,0,262144⟩,⟨4329600,0xf00f0000f00,0x222222222222,0xd00d0000d00,0x2d22d2222d22,4096,0,4096⟩,⟨8659200,0xf00f00f00000,0x111111111111,0xe00e00e00000,0xe11e11e11111,64,0,64⟩]
abbrev fn_100 (k : ℕ) (s : St) : Bool := !noptF 16236000 15117536 1118464 0xffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_100 : List St := (inpw_100.sublists.filter (okRoot 0xffffffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_100 : checkNode 16236000 15117536 1118464 0xffffffffffff 8521760 8788065 7 [(473536,6),(7576576,6),(11895136,6),(13645216,6)] inpw_100 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_100 : (rs_100).all (fn_100 7) = true := by decide +kernel
lemma sub_100 : SubRefute 16236000 7 :=
  prove_submat chk_100 (ball_cons sub_9 (ball_cons sub_16 (ball_cons sub_20 (ball_cons sub_23 (ball_nil))))) ok_100
def inpw_101 : List W := [⟨23,0xff,0x707070707070707,0xf8,0x7070707070707f8,18014398509481984,0,18014398509481984⟩,⟨736,0xffffff00,0x808080808080808,0xf7f7f700,0x8080808f7f7f708,4398046515264,0,4398046515264⟩,⟨23552,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,281544770191360,0,281544770191360⟩,⟨24117248,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,1152921504606846976,0,1152921504606846976⟩,⟨1049633,0xff0000ffff,0x4040404040404040,0xbf0000bfbf,0x404040bf4040bfbf,0,0,0⟩,⟨2099266,0xffff0000ff0000,0x101010101010101,0xfefe0000fe0000,0x1fefe0101fe0101,18295873502969856,0,18295873502969856⟩,⟨4198532,0xff000000ff000000,0x1212121212121212,0xed000000ed000000,0xed121212ed121212,4466765987840,0,4466765987840⟩,⟨16794128,0x0,0xacacacacacacacac,0x0,0xacacacacacacacac,1090523137,0,1090523137⟩]
abbrev fn_101 (k : ℕ) (s : St) : Bool := !noptF 24141559 6294753 17846806 0xffffffffffffffff 37479099070394009632 k s.ls s.pz s.ws
abbrev rs_101 : List St := (inpw_101.sublists.filter (okRoot 0xffffffffffffffff 37479099070394009632 39821542762293368864 7)).map (fun l => ⟨0, Nat.sub 39821542762293368864 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_101 : checkNode 24141559 6294753 17846806 0xffffffffffffffff 37479099070394009632 39821542762293368864 7 [(7347431,7),(24140823,7),(7347207,6),(24118007,6),(5248165,5),(7340263,5),(19923571,5),(19942419,5),(22020789,5),(22042272,5),(24311,5)] inpw_101 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_101 : (rs_101).all (fn_101 7) = true := by decide +kernel
lemma sub_101 : SubRefute 24141559 7 :=
  prove_submat chk_101 (ball_cons sub_63 (ball_cons sub_73 (ball_cons sub_14 (ball_cons sub_72 (ball_cons sub_2 (ball_cons sub_13 (ball_cons sub_25 (ball_cons sub_26 (ball_cons sub_29 (ball_cons sub_30 (ball_cons sub_50 (ball_nil)))))))))))) ok_101
lemma sub_102 : SubRefute 24871671 7 :=
  subRefute_perm (M := 24871671) (M' := 24141559) (k := 7) (k' := 7)
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_101
def inpw_103 : List W := [⟨23,0x1ff,0x1c0e070381c0e07,0x1f8,0x1c0e070381c0ff8,306954974308100265476096,0,306954974308100265476096⟩,⟨23552,0x7fffe00,0x6030180c0603018,0x79fce00,0x6030180c79fce18,73786976295911952384,0,73786976295911952384⟩,⟨753664,0x1ffff8000000,0x180c06030180c060,0x19fcf8000000,0x180c19fcf980c060,18014398526259264,0,18014398526259264⟩,⟨24117248,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0,0,0⟩,⟨1082369,0xff803ffff,0x2010080402010080,0xbf802ff7f,0x2010080bfa02ff7f,302231454903657293676544,0,302231454903657293676544⟩,⟨2164738,0x3fe00007fc0000,0x844221108844221,0x3bc00007780000,0x87bc2110f784221,4796153740639460130816,0,4796153740639460130816⟩,⟨4329476,0x7fc01ff000000000,0x28140a05028140a,0x7d401f5000000000,0x7d415f505028140a,1170940301162840064,0,1170940301162840064⟩,⟨17317904,0x0,0x552a954aa552a954,0x0,0x552a954aa552a954,285942833217537,0,285942833217537⟩]
abbrev fn_103 (k : ℕ) (s : St) : Bool := !noptF 24894487 6458369 18436118 0x7fffffffffffffff 9824920946709367261104160 k s.ls s.pz s.ws
abbrev rs_103 : List St := (inpw_103.sublists.filter (okRoot 0x7fffffffffffffff 9824920946709367261104160 10438978505878632904394784 7)).map (fun l => ⟨0, Nat.sub 10438978505878632904394784 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_103 : checkNode 24894487 6458369 18436118 0x7fffffffffffffff 9824920946709367261104160 10438978505878632904394784 7 [(7576583,7),(24140823,7),(24870935,7),(24894464,7),(7347207,6),(7569415,6),(7576576,6),(3247107,5),(5411845,5),(19942419,5),(20564992,5),(22708245,5),(22729728,5),(23812096,5)] inpw_103 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_103 : (rs_103).all (fn_103 7) = true := by decide +kernel
lemma sub_103 : SubRefute 24894487 7 :=
  prove_submat chk_103 (ball_cons sub_65 (ball_cons sub_73 (ball_cons sub_74 (ball_cons sub_75 (ball_cons sub_14 (ball_cons sub_15 (ball_cons sub_16 (ball_cons sub_1 (ball_cons sub_3 (ball_cons sub_26 (ball_cons sub_28 (ball_cons sub_31 (ball_cons sub_32 (ball_cons sub_33 (ball_nil))))))))))))))) ok_103
lemma sub_104 : SubRefute 28340091 7 :=
  subRefute_perm (M := 28340091) (M' := 24141559) (k := 7) (k' := 7)
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_101
lemma sub_105 : SubRefute 29197179 7 :=
  subRefute_perm (M := 29197179) (M' := 24894487) (k := 7) (k' := 7)
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_103
lemma sub_106 : SubRefute 29223963 7 :=
  subRefute_perm (M := 29223963) (M' := 24141559) (k := 7) (k' := 7)
    (permIndex [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24])
    (permIndex [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_101
lemma sub_107 : SubRefute 30439357 7 :=
  subRefute_perm (M := 30439357) (M' := 24894487) (k := 7) (k' := 7)
    (permIndex [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24])
    (permIndex [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_103
lemma sub_108 : SubRefute 31359933 7 :=
  subRefute_perm (M := 31359933) (M' := 24141559) (k := 7) (k' := 7)
    (permIndex [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24])
    (permIndex [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_101
lemma sub_109 : SubRefute 31388701 7 :=
  subRefute_perm (M := 31388701) (M' := 24141559) (k := 7) (k' := 7)
    (permIndex [0, 3, 2, 1, 4, 15, 18, 17, 16, 19, 10, 13, 12, 11, 14, 5, 8, 7, 6, 9, 20, 23, 22, 21, 24])
    (permIndex [0, 3, 2, 1, 4, 15, 18, 17, 16, 19, 10, 13, 12, 11, 14, 5, 8, 7, 6, 9, 20, 23, 22, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_101
def inpw_110 : List W := [⟨30,0x0,0x3c1e0f0783c1e0f,0x0,0x3c1e0f0783c1e0f,64,0,64⟩,⟨960,0x3ffff,0xc06030180c06030,0x39fcf,0xc06030180c39fcf,0,0,0⟩,⟨30720,0xffffc0000,0x30180c06030180c0,0x9fcfc0000,0x30180c09fcfd80c0,0,0,0⟩,⟨31457280,0x7ffffff000000000,0x4020100804020100,0x3fdfeff000000000,0x3fdfeff804020100,1,0,1⟩,⟨2099266,0x1ff007fc01ff,0x40201008040201,0x1fe007f801fe,0x403fe00ff803fe,64,0,64⟩,⟨4198532,0x3fe0000003fe00,0x1088442211088442,0x37a00000037a00,0x10b7a422110b7a42,0,0,0⟩,⟨8397064,0x7fc0000ff8000000,0x5028140a0502814,0x7ac0000f58000000,0x7ac2814f58502814,0,0,0⟩,⟨16794128,0x0,0x6a351a8d46a351a8,0x0,0x6a351a8d46a351a8,1,0,1⟩]
abbrev fn_110 (k : ℕ) (s : St) : Bool := !noptF 31488990 14690496 16798494 0x7fffffffffffffff 2080 k s.ls s.pz s.ws
abbrev rs_110 : List St := (inpw_110.sublists.filter (okRoot 0x7fffffffffffffff 2080 2080 5)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_110 : checkNode 31488990 14690496 16798494 0x7fffffffffffffff 2080 2080 5 [(14798,5),(29389696,5)] inpw_110 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_110 : (rs_110).all (fn_110 5) = true := by decide +kernel
lemma sub_110 : SubRefute 31488990 5 :=
  prove_submat chk_110 (ball_cons sub_6 (ball_cons sub_39 (ball_nil))) ok_110
lemma sub_111 : SubRefute 32441310 5 :=
  subRefute_perm (M := 32441310) (M' := 31488990) (k := 5) (k' := 5)
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_110
lemma sub_112 : SubRefute 32471070 5 :=
  subRefute_perm (M := 32471070) (M' := 31488990) (k := 5) (k' := 5)
    (permIndex [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24])
    (permIndex [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_110
def inpw_113 : List W := [⟨15,0x7f,0x70e1c3870e1c3870e1c387,0x78,0x70e1c3870e1c3870e1c3f8,5846028850153881119686669140875975166397245292544,0,5846028850153881119686669140875975166397245292544⟩,⟨480,0xfffff80,0x8102040810204081020408,0xefdfb80,0x810204081020408efdfb88,1532495632210089727104100439942612573064435233313525760,0,1532495632210089727104100439942612573064435233313525760⟩,⟨15360,0x1fffff0000000,0x10204081020408102040810,0x1bf7ef0000000,0x10204081021bf7ef2040810,23945244275931846307165527514427798083885151337578560,0,23945244275931846307165527514427798083885151337578560⟩,⟨491520,0x3ffffe000000000000,0x20408102040810204081020,0x2fdfbe000000000000,0x204082fdfbe810204081020,380083196811505184765150532593733980012844001787905,0,380083196811505184765150532593733980012844001787905⟩,⟨15728640,0x7ffffc00000000000000000,0x40810204081020408102040,0x3f7efc00000000000000000,0x3f7efe04081020408102040,1556814928111075082917580861320366559792878539415486464,0,1556814928111075082917580861320366559792878539415486464⟩,⟨1082401,0xfe0007f0003fff,0x40810204081020408102040,0x7e0003f0001fbf,0x4081020407f0203f8101fbf,324518553658426727064630997286912,0,324518553658426727064630997286912⟩,⟨2164802,0x1fc0000003f8001fc000,0x2142850a142850a142850a1,0x1780000002f000178000,0x2143790a14286f2143790a1,5938777649349499070234596422345816586344938340352,0,5938777649349499070234596422345816586344938340352⟩,⟨4329604,0xfe0007f0000000fe00000,0x12244891224489122448912,0xda0006d0000000da00000,0x12da4896d2448912da48912,22654638860128399163187394799597994196860928,0,22654638860128399163187394799597994196860928⟩,⟨8659208,0x7f0003f8001fc0000000000,0xc183060c183060c183060c,0x73000398001cc0000000000,0x73183398c19cc60c183060c,86420588913453671124219493101494075392,0,86420588913453671124219493101494075392⟩]
abbrev fn_113 (k : ℕ) (s : St) : Bool := !noptF 16236015 15117537 1118478 0x7ffffffffffffffffffffff 49818267741164133046315789073076717588113932098920908832 k s.ls s.pz s.ws

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_113 : checkNode 16236015 15117537 1118478 0x7ffffffffffffffffffffff 49818267741164133046315789073076717588113932098920908832 56045551208809649677105257556123153978267426553651140705 10 [(15744495,9),(16220655,9),(16235535,9),(7576807,8),(11906411,8),(14071213,8),(507375,8),(16236000,8),(473550,7),(7347431,7),(7569639,7),(7576583,7),(11545963,7),(11895147,7),(11906059,7),(13645229,7),(14057901,7),(14070797,7),(473536,6),(7347207,6),(7569415,6),(7576576,6),(11534699,6),(11894795,6),(11895136,6),(13631917,6),(13644813,6),(13645216,6),(15855,6),(492015,6),(506895,6)] inpw_113 = true := by decide +kernel


abbrev InputSymmetry113 := Finset ℕ × Finset ℕ × List ℕ × List ℕ

def inputCertificates113 : List InputSymmetry113 := [
  ({15, 480, 15360, 491520, 1082401, 2164802, 4329604}, {15, 480, 15360, 491520, 1082401, 2164802, 4329604}, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]),
  ({15, 480, 15360, 491520, 1082401, 2164802, 4329604, 8659208}, {15, 480, 15360, 491520, 1082401, 2164802, 4329604, 8659208}, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]),
  ({15, 480, 15360, 491520, 1082401, 2164802, 4329604, 8659208, 15728640}, {15, 480, 15360, 491520, 1082401, 2164802, 4329604, 8659208, 15728640}, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]),
  ({15, 480, 15360, 491520, 1082401, 2164802, 4329604, 15728640}, {15, 480, 15360, 491520, 1082401, 2164802, 4329604, 15728640}, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]),
  ({15, 480, 15360, 491520, 2164802, 4329604, 8659208}, {15, 480, 15360, 491520, 2164802, 4329604, 8659208}, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]),
  ({15, 480, 15360, 491520, 2164802, 4329604, 8659208, 15728640}, {15, 480, 15360, 491520, 2164802, 4329604, 8659208, 15728640}, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]),
  ({15, 480, 15360, 1082401, 2164802, 4329604, 8659208, 15728640}, {15, 480, 15360, 1082401, 2164802, 4329604, 8659208, 15728640}, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]),
  ({15, 480, 15360, 1082401, 2164802, 4329604, 15728640}, {15, 480, 15360, 1082401, 2164802, 4329604, 15728640}, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]),
  ({15, 480, 15360, 1082401, 4329604, 8659208, 15728640}, {15, 480, 15360, 1082401, 4329604, 8659208, 15728640}, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]),
  ({15, 480, 15360, 2164802, 4329604, 8659208, 15728640}, {15, 480, 15360, 2164802, 4329604, 8659208, 15728640}, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]),
  ({480, 15360, 491520, 1082401, 2164802, 4329604, 8659208, 15728640}, {480, 15360, 491520, 1082401, 2164802, 4329604, 8659208, 15728640}, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]),
  ({480, 15360, 491520, 1082401, 2164802, 4329604, 15728640}, {480, 15360, 491520, 1082401, 2164802, 4329604, 15728640}, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]),
  ({480, 15360, 491520, 2164802, 4329604, 8659208, 15728640}, {480, 15360, 491520, 2164802, 4329604, 8659208, 15728640}, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]),
  ({15, 480, 15360, 491520, 1082401, 2164802, 8659208}, {15, 480, 15360, 491520, 1082401, 2164802, 4329604}, [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24], [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24]),
  ({15, 480, 15360, 491520, 1082401, 2164802, 8659208, 15728640}, {15, 480, 15360, 491520, 1082401, 2164802, 4329604, 15728640}, [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24], [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24]),
  ({15, 480, 15360, 491520, 1082401, 4329604, 8659208}, {15, 480, 15360, 491520, 1082401, 2164802, 4329604}, [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24], [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24]),
  ({15, 480, 15360, 491520, 1082401, 4329604, 8659208, 15728640}, {15, 480, 15360, 491520, 1082401, 2164802, 4329604, 15728640}, [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24], [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24]),
  ({15, 480, 15360, 1082401, 2164802, 8659208, 15728640}, {15, 480, 15360, 1082401, 2164802, 4329604, 15728640}, [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24], [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24]),
  ({15, 480, 491520, 1082401, 2164802, 4329604, 8659208, 15728640}, {15, 480, 15360, 1082401, 2164802, 4329604, 8659208, 15728640}, [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24], [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24]),
  ({15, 480, 491520, 1082401, 2164802, 4329604, 15728640}, {15, 480, 15360, 1082401, 2164802, 4329604, 15728640}, [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24], [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24]),
  ({15, 480, 491520, 1082401, 2164802, 8659208, 15728640}, {15, 480, 15360, 1082401, 4329604, 8659208, 15728640}, [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24], [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24]),
  ({15, 480, 491520, 1082401, 4329604, 8659208, 15728640}, {15, 480, 15360, 1082401, 2164802, 4329604, 15728640}, [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24], [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24]),
  ({15, 480, 491520, 2164802, 4329604, 8659208, 15728640}, {15, 480, 15360, 2164802, 4329604, 8659208, 15728640}, [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24], [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24]),
  ({15, 15360, 491520, 1082401, 2164802, 4329604, 8659208, 15728640}, {15, 480, 15360, 1082401, 2164802, 4329604, 8659208, 15728640}, [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24], [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24]),
  ({15, 15360, 491520, 1082401, 2164802, 4329604, 15728640}, {15, 480, 15360, 1082401, 4329604, 8659208, 15728640}, [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24], [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24]),
  ({15, 15360, 491520, 1082401, 2164802, 8659208, 15728640}, {15, 480, 15360, 1082401, 2164802, 4329604, 15728640}, [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24], [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24]),
  ({15, 15360, 491520, 1082401, 4329604, 8659208, 15728640}, {15, 480, 15360, 1082401, 2164802, 4329604, 15728640}, [0, 3, 2, 1, 4, 15, 18, 17, 16, 19, 10, 13, 12, 11, 14, 5, 8, 7, 6, 9, 20, 23, 22, 21, 24], [0, 3, 2, 1, 4, 15, 18, 17, 16, 19, 10, 13, 12, 11, 14, 5, 8, 7, 6, 9, 20, 23, 22, 21, 24]),
  ({15, 15360, 491520, 2164802, 4329604, 8659208, 15728640}, {15, 480, 15360, 2164802, 4329604, 8659208, 15728640}, [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24], [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24]),
  ({480, 15360, 491520, 1082401, 2164802, 8659208, 15728640}, {480, 15360, 491520, 1082401, 2164802, 4329604, 15728640}, [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24], [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24]),
  ({480, 15360, 491520, 1082401, 4329604, 8659208, 15728640}, {480, 15360, 491520, 1082401, 2164802, 4329604, 15728640}, [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24], [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24])]

def keptInputs113 : List (Finset ℕ) := [{15, 480, 15360, 491520, 1082401, 2164802, 4329604}, {15, 480, 15360, 491520, 1082401, 2164802, 4329604, 8659208}, {15, 480, 15360, 491520, 1082401, 2164802, 4329604, 8659208, 15728640}, {15, 480, 15360, 491520, 1082401, 2164802, 4329604, 15728640}, {15, 480, 15360, 491520, 2164802, 4329604, 8659208}, {15, 480, 15360, 491520, 2164802, 4329604, 8659208, 15728640}, {15, 480, 15360, 1082401, 2164802, 4329604, 8659208, 15728640}, {15, 480, 15360, 1082401, 2164802, 4329604, 15728640}, {15, 480, 15360, 1082401, 4329604, 8659208, 15728640}, {15, 480, 15360, 2164802, 4329604, 8659208, 15728640}, {480, 15360, 491520, 1082401, 2164802, 4329604, 8659208, 15728640}, {480, 15360, 491520, 1082401, 2164802, 4329604, 15728640}, {480, 15360, 491520, 2164802, 4329604, 8659208, 15728640}]

def rootLists113 : List (List W) := inpw_113.sublists.filter (okRoot 0x7ffffffffffffffffffffff 49818267741164133046315789073076717588113932098920908832 56045551208809649677105257556123153978267426553651140705 10)

def keptRoots113 : List (List W) :=
  rootLists113.filter (fun l => decide ((l.map W.tt).toFinset ∈ keptInputs113))

abbrev rs_113 : List St := keptRoots113.map (fun l => ⟨0, 56045551208809649677105257556123153978267426553651140705 - sumC l, l⟩)

abbrev SymmetryCheck113 (d : InputSymmetry113) : Prop :=
  let p := permIndex d.2.2.1
  let q := permIndex d.2.2.2
  (∀ i, p (q i) = i) ∧ permBits p 16236015 = 16236015 ∧
  permBits p (TARGET_FULL &&& 16236015) = TARGET_FULL &&& 16236015 ∧
  d.1.image (permBits p) = d.2.1 ∧ d.1 ⊆ avM 16236015 ∧ d.2.1 ⊆ avM 16236015 ∧
  d.2.1.card = d.1.card ∧ d.2.1 ∈ keptInputs113

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma verifiedInputCertificates113 :
    inputCertificates113.all (fun d => decide (SymmetryCheck113 d)) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma verifiedRootCoverage113 :
    rootLists113.all (fun l => decide ((l.map W.tt).toFinset ∈ inputCertificates113.map Prod.fst)) = true := by decide +kernel

lemma restrictSymmetricRoot113 (d : InputSymmetry113) (h : SymmetryCheck113 d)
    (hr : ¬ build (bopM 16236015) (uopM 16236015) (TARGET_FULL &&& 16236015) 10 d.2.1) :
    ¬ build (bopM 16236015) (uopM 16236015) (TARGET_FULL &&& 16236015) 10 d.1 := by
  obtain ⟨hInv, hM, hTarget, hImage, hSub, _, _, _⟩ := h
  have hc : InCells 16236015 := by
    intro i hi
    have hh : (16236015 : ℕ) &&& CELL_FULL = 16236015 := by decide +kernel
    have hzero : CELL_FULL.testBit i = false := by
      rw [testBit_CELL]
      have hlt : ¬ i < NM := by simpa [NM] using Nat.not_lt_of_le hi
      simp [hlt]
    have he := congrArg (fun x : ℕ => x.testBit i) hh
    simpa [Nat.testBit_land, hzero] using he.symm
  have hs : ∀ x ∈ d.1, InCells x := by
    intro x hx
    have hh := hSub hx
    simp only [avM, Finset.mem_filter, List.mem_toFinset] at hh
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hh.1
    rw [Nat.and_comm]
    exact inCells_and hc
  intro hb
  have hp := permuteBuild (permIndex d.2.2.1) (permIndex d.2.2.2) hInv hc hs hb
  rw [hM, hTarget, hImage] at hp
  exact hr hp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma combine113 (hL : ∀ p ∈ ([(15744495,9),(16220655,9),(16235535,9),(7576807,8),(11906411,8),(14071213,8),(507375,8),(16236000,8),(473550,7),(7347431,7),(7569639,7),(7576583,7),(11545963,7),(11895147,7),(11906059,7),(13645229,7),(14057901,7),(14070797,7),(473536,6),(7347207,6),(7569415,6),(7576576,6),(11534699,6),(11894795,6),(11895136,6),(13631917,6),(13644813,6),(13645216,6),(15855,6),(492015,6),(506895,6)] : List (ℕ × ℕ)), SubRefute p.1 (p.2 - 1))
    (hAll : rs_113.all (fn_113 10) = true) : SubRefute 16236015 10 := by
  have cover (l : List W) (hm : l ∈ rootLists113) :
      (l.map W.tt).toFinset ∈ inputCertificates113.map Prod.fst :=
    of_decide_eq_true (List.all_eq_true.mp verifiedRootCoverage113 l hm)
  have check (l : List W) (hm : l ∈ rootLists113) (hkeep : (l.map W.tt).toFinset ∈ keptInputs113) :
      !noptF 16236015 15117537 1118478 0x7ffffffffffffffffffffff 49818267741164133046315789073076717588113932098920908832 10 0 (56045551208809649677105257556123153978267426553651140705 - sumC l) l = true := by
    have hl : l ∈ keptRoots113 := List.mem_filter.mpr ⟨hm, decide_eq_true hkeep⟩
    exact List.all_eq_true.mp hAll _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
  have solve : ∀ n : ℕ, ∀ A : Finset ℕ, A.card = n → A ∈ inputCertificates113.map Prod.fst →
      ¬ build (bopM 16236015) (uopM 16236015) (TARGET_FULL &&& 16236015) 10 A := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A hcard hA
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hA
      have hv : SymmetryCheck113 d := of_decide_eq_true (List.all_eq_true.mp verifiedInputCertificates113 d hd)
      have hParts := hv
      obtain ⟨_, _, _, _, _, hs, hc, hk⟩ := hParts
      apply restrictSymmetricRoot113 d hv
      apply prove_submat_on chk_113 hL hs
      intro l hl hsub
      by_cases he : (l.map W.tt).toFinset = d.2.1
      · exact Or.inl (check l hl (he.symm ▸ hk))
      · right
        have hle := Finset.card_le_card hsub
        have hne : (l.map W.tt).toFinset.card ≠ d.2.1.card := by
          intro hEq
          exact he (Finset.eq_of_subset_of_card_le hsub (by omega))
        have hlt : (l.map W.tt).toFinset.card < n := by omega
        exact ih (l.map W.tt).toFinset.card hlt (l.map W.tt).toFinset rfl (cover l hl)
  refine prove_submat_on chk_113 hL (Finset.Subset.refl _) ?_
  intro l hl _
  exact Or.inr (solve _ _ rfl (cover l hl))

def subChildren113Computed : List St := rs_113.flatMap (kidsL 16236015 0x7ffffffffffffffffffffff 49818267741164133046315789073076717588113932098920908832 9)
private def budget113v0 : ℕ := 0x238e38218608618628a18618618618a28a28228618a0820
private def budget113v1 : ℕ := 0x238e38208218618a28a28208218618a28a28628218a0820
private def budget113v2 : ℕ := 0x238e38618608208a28a28618608208a28a28628608a0820
private def budget113v3 : ℕ := 0x238e38618618618a28a18618618618a28a18628618a0820
private def budget113v4 : ℕ := 0x228a38628a08628628e08618a18628a28e18218618a0821
private def budget113v5 : ℕ := 0x218628a28a18628a28e08618a18628a28e08608618a0821
private def budget113v6 : ℕ := 0x228a38a28a18628a28e08618a18628a28e08618618a0821
private def budget113v7 : ℕ := 0x228a38a28a18628a28e18618a18628a28e18618618a0821
private def budget113v8 : ℕ := 0x228a38618618628a28e18208618628a28e18618218a0821
private def budget113v9 : ℕ := 0x228a38a28a08218a28e18618a08218a28e18618608a0821
private def budget113v10 : ℕ := 0x218618a18628618e28a18618618618a28a08a08618a0820
private def budget113v11 : ℕ := 0x228a28a18628618e28a18618618618a28a08a18618a0820
private def budget113v12 : ℕ := 0x228a28a18618208e28a28618608208a28a18a18608a0820
private def budget113v13 : ℕ := 0x228a28608228618e28a28208218618a28a18a18218a0820
private def budget113v14 : ℕ := 0x228a28218608618628a08618618618a28a18218618a0820
private def budget113v15 : ℕ := 0x218618618618618a28a08618618618a28a08608618a0820
private def budget113v16 : ℕ := 0x228a28618618618a28a08618618618a28a08618618a0820
private def budget113v17 : ℕ := 0x228a28618618618a28a18618618618a28a18618618a0820
private def budget113v18 : ℕ := 0x228a28208218618a28a18208218618a28a18618218a0820
private def budget113v19 : ℕ := 0x228a28618608208a28a18618608208a28a18618608a0820
private def budget113v20 : ℕ := 0x228a38a38e08628218a08a28e18628618a18218a1860821
private def budget113v21 : ℕ := 0x218628e38e18628618a08a28e18628618a08608a1860821
private def budget113v22 : ℕ := 0x228a38e38e18628618a08a28e18628618a08618a1860821
private def budget113v23 : ℕ := 0x228a38e38e18628618a18a28e18628618a18618a1860821
private def budget113v24 : ℕ := 0x228a38e38e08218618a18a28e08218618a18618a0860821
private def budget113v25 : ℕ := 0x228a38e38e18628208618a28e18628208618618a1820821
private def budget113v26 : ℕ := 0x238e3821860861821862861861861861863822861860820
private def budget113v27 : ℕ := 0x238e3861861861861863861861861861863862861860820
private def budget113v28 : ℕ := 0x238e3820821861861863820821861861863862821860820
private def budget113v29 : ℕ := 0x238e3861860820861863861860820861863862860860820
private def budget113v30 : ℕ := 0x238e3861861861820823861861861820823862861820820
private def budget113v31 : ℕ := 0x228a38628a08628218a18618a18628618a2821861860821
private def budget113v32 : ℕ := 0x218628a28a18628618a18618a18628618a1860861860821
private def budget113v33 : ℕ := 0x228a38618618628618a28208618628618a2861821860821
private def budget113v34 : ℕ := 0x228a38a28a08218618a28618a08218618a2861860860821
private def budget113v35 : ℕ := 0x228a38a28a18628208628618a1862820862861861820821
private def budget113v36 : ℕ := 0x218618a18628618a18628618618618618618a0861860820
private def budget113v37 : ℕ := 0x228a28a18628618608238618618618208228a1861820820
private def budget113v38 : ℕ := 0x228a28a18618208a18638618608208618628a1860860820
private def budget113v39 : ℕ := 0x228a28608228618a18638208218618618628a1821860820
private def budget113v40 : ℕ := 0x228a2821860861821861861861861861862821861860820
private def budget113v41 : ℕ := 0x21861861861861861861861861861861861860861860820
private def budget113v42 : ℕ := 0x228a2820821861861862820821861861862861821860820
private def budget113v43 : ℕ := 0x228a2861860820861862861860820861862861860860820
private def budget113v44 : ℕ := 0x228a2861861861820822861861861820822861861820820
private def budget113v45 : ℕ := 0x228a2861861861861862861861861861862861861860820
private def budget113v46 : ℕ := 0x238e3821860861821861861861861861862822861860820
private def budget113v47 : ℕ := 0x238e3861861861861862861861861861862862861860820
private def budget113v48 : ℕ := 0x238e3820821861861862820821861861862862821860820
private def budget113v49 : ℕ := 0x238e3861860820861862861860820861862862860860820
private def budget113v50 : ℕ := 0x238e3861861861820822861861861820822862861820820
private def budget113v51 : ℕ := 0x238e3861861861861861861861861861861862861860820
private def budget113v52 : ℕ := 0x228a38628a08628218a08618a18628618a1821861860821
private def budget113v53 : ℕ := 0x218628a28a18628618a08618a18628618a0860861860821
private def budget113v54 : ℕ := 0x228a38a28a18628618a18618a18628618a1861861860821
private def budget113v55 : ℕ := 0x228a38a28a18628618a08618a18628618a0861861860821
private def budget113v56 : ℕ := 0x228a38618618628618a18208618628618a1861821860821
private def budget113v57 : ℕ := 0x228a38a28a08218618a18618a08218618a1861860860821
private def budget113v58 : ℕ := 0x228a38a28a18628208618618a1862820861861861820821
private def budget113v59 : ℕ := 0x218618a18628618a18618618618618618608a0861860820
private def budget113v60 : ℕ := 0x228a28a18628618a18628618618618618618a1861860820
private def budget113v61 : ℕ := 0x228a28a18628618a18618618618618618608a1861860820
private def budget113v62 : ℕ := 0x228a28a18628618608228618618618208218a1861820820
private def budget113v63 : ℕ := 0x228a28a18618208a18628618608208618618a1860860820
private def budget113v64 : ℕ := 0x228a28608228618a18628208218618618618a1821860820
private def budget113v65 : ℕ := 0x228a2821860861821860861861861861861821861860820
private def budget113v66 : ℕ := 0x228a2861861861861861861861861861861861861860820
private def budget113v67 : ℕ := 0x228a2861861861861860861861861861860861861860820
private def budget113v68 : ℕ := 0x228a2820821861861861820821861861861861821860820
private def budget113v69 : ℕ := 0x228a2861860820861861861860820861861861860860820
private def budget113v70 : ℕ := 0x228a2861861861820821861861861820821861861820820
private def budget113v71 : ℕ := 0x21861861861861861860861861861861860860861860820
private def w113c0 : W := ⟨495,268435455,0xf1e3c78f1e3c78f1e3c78f,236730480,0xf1e3c78f1e3c78fe1c3870,0x40000000000000000000000000000000,0,0x40000000000000000000000000000000⟩
private def w113c1 : W := inpw_113[0]'(by decide)
private def w113c2 : W := inpw_113[2]'(by decide)
private def w113c3 : W := inpw_113[3]'(by decide)
private def w113c4 : W := inpw_113[5]'(by decide)
private def w113c5 : W := inpw_113[6]'(by decide)
private def w113c6 : W := inpw_113[7]'(by decide)
private def w113c7 : W := ⟨15375,562949684985983,0x172e5cb972e5cb972e5cb97,460998167232616,0x172e5cb972fa34682e5cbe8,0x1000000000000000000000000000000000000,0,0x1000000000000000000000000000000000000⟩
private def w113c8 : W := inpw_113[1]'(by decide)
private def w113c9 : W := ⟨491535,0x3ffffe00000000007f,0x274e9d3a74e9d3a74e9d3a7,0x2c58b0000000000058,0x274e9ec58b09d3a74e9d3d8,0x40000000000000000000000000000000000000000,0,0x40000000000000000000000000000000000000000⟩
private def w113c10 : W := ⟨1082415,0xfe0007f0003fff,0x478f1e3c78f1e3c78f1e3c7,0x70000380001c38,0x478f1e3c7711e3b88f1dc38,0x1000000000000000000000000000,0,0x1000000000000000000000000000⟩
private def w113c11 : W := ⟨2164815,0x1fc0000003f8001fc07f,0x274e9d3a74e9d3a74e9d3a7,0x1600000002c000160058,0x274f613a74e9ec274f613d8,0x40000000000000000000000000000000000000000,0,0x40000000000000000000000000000000000000000⟩
private def w113c12 : W := ⟨4329615,0xfe0007f0000000fe0007f,0x172e5cb972e5cb972e5cb97,0xd0000680000000d000068,0x17d05cbe82e5cb97d05cbe8,0x1000000000000000000000000000000000000,0,0x1000000000000000000000000000000000000⟩
private def w113c13 : W := ⟨2165218,0x1fc0000003f80fffff80,0x2952a54a952a54a952a54a9,0x1580000002b00ad5ab00,0x2953594a952a6b29ad5ab29,0x1000000000000040000000000000000000000000,0,0x1000000000000040000000000000000000000000⟩
private def w113c14 : W := ⟨4329956,0xfe0007f0000000fffff80,0x1a3468d1a3468d1a3468d1a,0xca000650000000cb97280,0x1aca68d653468d1acb9729a,0x40000000000001000000000000000000000,0,0x40000000000001000000000000000000000⟩
private def w113c15 : W := ⟨2178114,0x1fc00001fffff01fc000,0x3162c58b162c58b162c58b1,0x138000013a74e0138000,0x3163398b1633a74e63398b1,0x40000000000001000000000000000000000000,0,0x40000000000001000000000000000000000000⟩
private def w113c16 : W := ⟨4690052,0xfe03ffffe00000fe00000,0x3264c993264c993264c9932,0x9a026cd9a000009a00000,0x329aca6cd9ac99329ac9932,0x1000000000000001000000000000000000,0,0x1000000000000001000000000000000000⟩
private def w113c17 : W := ⟨3247203,0x1fc000fe03fff01fffff,0x61c3870e1c3870e1c3870e1,0x780003c00f1e0078f1e,0x61c27b0e13d84f1ec278f1e,0,0,0⟩
private def w113c18 : W := ⟨5412005,0xfe0007ffe0007ffe03fff,0x52a54a952a54a952a54a952,0x5a0002d5a0002d5a016ad,0x525b4a92d5b4a92d5b496ad,0,0,0⟩
private def w113c19 : W := ⟨6494406,0xfffc07f0003f80fffc000,0x3366cd9b366cd9b366cd9b3,0x993004c00026009930000,0x3399319cc66ce63399319b3,0,0,0⟩
private def w113c20 : W := ⟨16236000,0x7ffffffffffffffffffff80,0x78f1e3c78f1e3c78f1e3c78,0x70e1c3870e1c3870e1c380,0x70e1c3870e1c3870e1c3f8,0,0x40001000040001000000000000000040000000000,0x40001000040001000000000000000040000000000⟩
private def w113c21 : W := ⟨15153614,0x7ffffffff01fff80fffc000,0x3f7efdfbf7efdfbf7efdfbf,0x40810204001020008100000,0x4081020407f0203f8101fbf,0,0x1000000000000001000000000000,0x1000000000000001000000000000⟩
private def w113c22 : W := ⟨14071213,0x7ffe03ffffffc07ffe03fff,0x5ebd7af5ebd7af5ebd7af5e,0x2142010a1428402142010a1,0x2143790a14286f2143790a1,0,0x41040000000000041040000000000000040000000,0x41040000000000041040000000000000040000000⟩
private def w113c23 : W := ⟨11906411,0x7f01fff80fffffff01fffff,0x6ddbb76eddbb76eddbb76ed,0x12004890024489120048912,0x12da4896d2448912da48912,0,0x1041000000000001041000000000001000000,0x1041000000000001041000000000001000000⟩
private def w113c24 : W := inpw_113[4]'(by decide)
private def w113c25 : W := ⟨15728655,0x7ffffc0000000000000007f,0x478f1e3c78f1e3c78f1e3c7,0x3870e000000000000000038,0x3870e23c78f1e3c78f1e3b8,0x1000000000000000000000000000,0,0x1000000000000000000000000000⟩
private def w113c26 : W := ⟨15729120,0x7ffffc0000000000fffff80,0x48912244891224489122448,0x376edc00000000006eddb80,0x376ede44891224486eddbc8,0x1000000000000000000000000000000000000000000000,0,0x1000000000000000000000000000000000000000000000⟩
private def w113c27 : W := ⟨1082849,0xfe0007ffffffff,0x48912244891224489122448,0x6e000376eddbb7,0x4891224486f224376eddbb7,0,0,0⟩
private def w113c28 : W := ⟨15744000,0x7ffffc00001fffff0000000,0x50a142850a142850a142850,0x2f5ebc00000bd7af0000000,0x2f5ebe850a0bd7afa142850,0x40000000000000000000000000000000000000000000,0,0x40000000000000000000000000000000000000000000⟩
private def w113c29 : W := ⟨1096737,0xfffffff0003fff,0x50a142850a142850a142850,0x5ebd7af00017af,0x50a1428505ebd7afa1417af,0,0,0⟩
private def w113c30 : W := ⟨15796290,0x7ffffc0000003f8001fc000,0x61c3870e1c3870e1c3870e1,0x1e3c780000000f000078000,0x1e3c7b0e1c384f61c27b0e1,0,0,0⟩
private def w113c31 : W := ⟨15863940,0x7ffffc07f0000000fe00000,0x52a54a952a54a952a54a952,0x2d5ab402d00000005a00000,0x2d5ab692da54a9525b4a952,0,0,0⟩
private def w113c32 : W := ⟨507375,0x3fffffffffffffffff,0x3f7efdfbf7efdfbf7efdfbf,0x204081020408102040,0x3f7efe04081020408102040,0,0x1041000000000000001000000000000001001000000000,0x1041000000000000001000000000000001001000000000⟩
private def w113c33 : W := ⟨4340868,0xfe0007f01ffffffe00000,0x12244891224489122448912,0xda0006d01b76edda00000,0x12da4896d25b76edda48912,0x1041000000000000040000000000000000000,0,0x1041000000000000040000000000000000000⟩
private def w113c34 : W := ⟨16220160,0x7fffffffffe000000000000,0x60c183060c183060c183060,0x1f3e7cf9f3e000000000000,0x1f3e7cf9f3f83060c183060,0x1000000000000000000000000000000000000000000,0,0x1000000000000000000000000000000000000000000⟩
private def w113c35 : W := ⟨1541153,0x3ffffe0007f0003fff,0x60c183060c183060c183060,0xf9f3e0001f0000f9f,0x60c180f9f3f8301fc180f9f,0,0,0⟩
private def w113c36 : W := ⟨2590786,0x1ffffffe03f8001fc000,0x2142850a142850a142850a1,0x17af5ebc02f000178000,0x21437af5ebc86f2143790a1,0x41040000000000000040000000000000000000000,0,0x41040000000000000040000000000000000000000⟩
private def w113c37 : W := ⟨1048576,0,0x40810204081020408102040,0,0x40810204081020408102040,0x1041000000000000001000000000000001001000000000,0,0x1041000000000000001000000000000001001000000000⟩
private def w113c38 : W := ⟨15762465,0x7ffffc000fe0007f0003fff,0x40810204081020408102040,0x3f7efc0007e0003f0001fbf,0x3f7efe0407f0203f8101fbf,0x1000000000000001000000000000,0,0x1000000000000001000000000000⟩
private def w113c39 : W := inpw_113[8]'(by decide)
private def w113c40 : W := ⟨8659215,0x7f0003f8001fc000000007f,0xf1e3c78f1e3c78f1e3c78f,0x70000380001c00000000070,0x701e3f80f1fc078f1e3c7f0,0x40000000000000000000000000000000,0,0x40000000000000000000000000000000⟩
private def w113c41 : W := ⟨8666376,0x7f0003f8001fffff0000000,0x1c3870e1c3870e1c3870e1c,0x630003180018f1e30000000,0x63387319c398f1e33870e1c,0x1000000000000001000000000000000,0,0x1000000000000001000000000000000⟩
private def w113c42 : W := ⟨15999240,0x7ffffff8001fc0000000000,0x4c993264c993264c993264c,0x3366cd98000cc0000000000,0x3366cd9cc98ce64c993264c,0,0,0⟩
private def w113c43 : W := ⟨9741609,0x7f0003f80fffc07f0003fff,0x4c993264c993264c993264c,0x33000198066cc03300019b3,0x3399319cc66ce63399319b3,0,0,0⟩
private def w113c44 : W := ⟨12988812,0x7ffe03fff01fc000fe00000,0x1e3c78f1e3c78f1e3c78f1e,0x61c2030e10184000c200000,0x61c27b0e13d84f1ec278f1e,0,0,0⟩
private def w113c45 : W := ⟨7576807,0xfffc07ffe03ffffffffff,0x73e7cf9f3e7cf9f3e7cf9f3,0x183000c180060c183060c,0x73183398c19cc60c183060c,0,0x41040000000000041040000000040000,0x41040000000000041040000000040000⟩
private def w113c46 : W := ⟨8888584,0x7f0003ffffffc0000000000,0x2c58b162c58b162c58b162c,0x5300029d3a74c0000000000,0x5358b29d3a74d62c58b162c,0x40000000000000040000000000000,0,0x40000000000000040000000000000⟩
private def w113c47 : W := ⟨10824010,0x7f01fff8001fff8001fc000,0x2d5ab56ad5ab56ad5ab56ad,0x52014a900014a9000148000,0x525b4a92d5b4a92d5b496ad,0,0,0⟩
private def w113c48 : W := ⟨8659432,0x7f0003f8001fc000fffff80,0xc183060c183060c183060c,0x73000398001cc000e7cf980,0x73183398c19cc60ce7cf98c,0x41040000000000040000000000000000,0,0x41040000000000040000000000000000⟩
private def w113c49 : W := ⟨1,127,0,127,127,0x40001000040001000000000000001040000000000,0,0x40001000040001000000000000001040000000000⟩
private def w113c50 : W := ⟨2,0,0x1020408102040810204081,0,0x1020408102040810204081,0x41041000040001041040000000000040040000000,0,0x41041000040001041040000000000040040000000⟩
private def w113c51 : W := ⟨4,0,0x2040810204081020408102,0,0x2040810204081020408102,0x40001041040001000001041000000040001000000,0,0x40001041040001000001041000000040001000000⟩
private def w113c52 : W := ⟨8,0,0x4081020408102040810204,0,0x4081020408102040810204,0x40001000041041000000000041040040000040000,0,0x40001000041041000000000041040040000040000⟩
private def w113c53 : W := ⟨2097152,0x1fc00000000000000000,0,0x1fc00000000000000000,0x1fc00000000000000000,0x1041041040000000001041040000000001001040000000,0,0x1041041040000000001041040000000001001040000000⟩
private def w113c54 : W := ⟨4194304,0xfe0000000000000000000,0,0xfe0000000000000000000,0xfe0000000000000000000,0x1041000001041000001000001041000001001001000000,0,0x1041000001041000001000001041000001001001000000⟩
private def w113c55 : W := ⟨8388608,0x7f000000000000000000000,0,0x7f000000000000000000000,0x7f000000000000000000000,0x1041000000000041041000000000041041001000040000,0,0x1041000000000041041000000000041041001000040000⟩
private def wires113Tail0 : List W := [w113c1,w113c8,w113c2,w113c4,w113c5,w113c6]
private def wires113Tail1 : List W := [w113c1,w113c8,w113c2,w113c3,w113c4,w113c6]
private def wires113Tail2 : List W := [w113c1,w113c8,w113c2,w113c3,w113c4,w113c5]
private def wires113Tail3 : List W := [w113c4,w113c1,w113c8,w113c2,w113c3,w113c5,w113c6]
private def wires113Tail4 : List W := [w113c1,w113c8,w113c2,w113c24,w113c4,w113c6]
private def wires113Tail5 : List W := [w113c1,w113c8,w113c2,w113c24,w113c4,w113c5]
private def wires113Tail6 : List W := [w113c1,w113c8,w113c2,w113c24,w113c5,w113c6]
private def wires113Tail7 : List W := [w113c1,w113c8,w113c2,w113c24,w113c4,w113c5,w113c6]
private def wires113Tail8 : List W := [w113c1,w113c8,w113c2,w113c3,w113c4,w113c5,w113c6]
private def wires113Tail9 : List W := [w113c8,w113c2,w113c3,w113c24,w113c4,w113c5,w113c6]
private def wires113Tail10 : List W := [w113c8,w113c2,w113c24,w113c4,w113c6,w113c39]
private def wires113Tail11 : List W := [w113c1,w113c8,w113c2,w113c5,w113c6,w113c39]
private def wires113Tail12 : List W := [w113c8,w113c2,w113c24,w113c5,w113c6,w113c39]
private def wires113Tail13 : List W := [w113c1,w113c8,w113c2,w113c24,w113c5,w113c6,w113c39]
private def wires113Tail14 : List W := [w113c1,w113c8,w113c2,w113c3,w113c5,w113c6,w113c39]
private def wires113Tail15 : List W := [w113c8,w113c2,w113c3,w113c24,w113c5,w113c6,w113c39]
private def wires113Tail16 : List W := [w113c1,w113c8,w113c2,w113c4,w113c5,w113c6,w113c39]
private def wires113Tail17 : List W := [w113c1,w113c8,w113c2,w113c3,w113c4,w113c6,w113c39]
private def wires113Tail18 : List W := [w113c1,w113c8,w113c2,w113c3,w113c4,w113c5,w113c39]
private def wires113Tail19 : List W := [w113c1,w113c8,w113c2,w113c24,w113c4,w113c6,w113c39]
private def wires113Tail20 : List W := [w113c1,w113c8,w113c2,w113c24,w113c4,w113c5,w113c39]
private def wires113Tail21 : List W := [w113c8,w113c2,w113c3,w113c24,w113c4,w113c6,w113c39]
private def wires113Tail22 : List W := [w113c8,w113c2,w113c3,w113c24,w113c4,w113c5,w113c39]
def subChildren113 : List St := [
  ⟨495, budget113v0, [w113c0,w113c1,w113c2,w113c3,w113c4,w113c5,w113c6]⟩,
  ⟨15375, budget113v0, [w113c7,w113c1,w113c8,w113c3,w113c4,w113c5,w113c6]⟩,
  ⟨491535, budget113v0, w113c9 :: wires113Tail0⟩,
  ⟨1082415, 0x238e38218608618628a08618618618a28a18228618a0820, [w113c10,w113c1,w113c4,w113c8,w113c2,w113c3,w113c5,w113c6]⟩,
  ⟨2164815, budget113v0, w113c11 :: wires113Tail1⟩,
  ⟨4329615, budget113v0, w113c12 :: wires113Tail2⟩,
  ⟨2165218, budget113v1, [w113c13,w113c5,w113c1,w113c2,w113c3,w113c4,w113c6]⟩,
  ⟨4329956, budget113v2, [w113c14,w113c6,w113c1,w113c2,w113c3,w113c4,w113c5]⟩,
  ⟨2178114, 0x238e38618618618a28a28618618618a28a28628618a0820, [w113c15,w113c1,w113c8,w113c3,w113c4,w113c6]⟩,
  ⟨2178114, budget113v1, [w113c15,w113c5,w113c1,w113c8,w113c3,w113c4,w113c6]⟩,
  ⟨4690052, 0x238e38618618618a28a28618618618a28a28628618a0820, [w113c16,w113c1,w113c8,w113c2,w113c4,w113c5]⟩,
  ⟨4690052, budget113v2, [w113c16,w113c6,w113c1,w113c8,w113c2,w113c4,w113c5]⟩,
  ⟨3247203, budget113v3, [w113c17,w113c4,w113c1,w113c8,w113c2,w113c3,w113c6]⟩,
  ⟨3247203, budget113v1, [w113c17,w113c5,w113c1,w113c8,w113c2,w113c3,w113c6]⟩,
  ⟨3247203, 0x238e38208218618a28a18208218618a28a18628218a0820, [w113c17,w113c4,w113c5,w113c1,w113c8,w113c2,w113c3,w113c6]⟩,
  ⟨5412005, budget113v3, [w113c18,w113c4,w113c1,w113c8,w113c2,w113c3,w113c5]⟩,
  ⟨5412005, budget113v2, [w113c18,w113c6,w113c1,w113c8,w113c2,w113c3,w113c5]⟩,
  ⟨5412005, 0x238e38618608208a28a18618608208a28a18628608a0820, [w113c18,w113c4,w113c6,w113c1,w113c8,w113c2,w113c3,w113c5]⟩,
  ⟨6494406, budget113v1, [w113c19,w113c5,w113c1,w113c8,w113c2,w113c3,w113c4]⟩,
  ⟨6494406, budget113v2, [w113c19,w113c6,w113c1,w113c8,w113c2,w113c3,w113c4]⟩,
  ⟨6494406, 0x238e38208208208a28a28208208208a28a28628208a0820, [w113c19,w113c5,w113c6,w113c1,w113c8,w113c2,w113c3,w113c4]⟩,
  ⟨16236000, budget113v0, [w113c20,w113c8,w113c2,w113c3,w113c4,w113c5,w113c6]⟩,
  ⟨15153614, budget113v3, [w113c21,w113c1,w113c8,w113c2,w113c3,w113c5,w113c6]⟩,
  ⟨15153614, 0x238e38618618618a28a08618618618a28a08628618a0820, w113c21 :: wires113Tail3⟩,
  ⟨14071213, budget113v1, w113c22 :: wires113Tail1⟩,
  ⟨11906411, budget113v2, w113c23 :: wires113Tail2⟩,
  ⟨495, budget113v4, [w113c0,w113c1,w113c2,w113c24,w113c4,w113c5,w113c6]⟩,
  ⟨15375, budget113v4, [w113c7,w113c1,w113c8,w113c24,w113c4,w113c5,w113c6]⟩,
  ⟨15728655, budget113v4, w113c25 :: wires113Tail0⟩,
  ⟨15728655, budget113v5, [w113c25,w113c24,w113c8,w113c2,w113c4,w113c5,w113c6]⟩,
  ⟨1082415, budget113v6, [w113c10,w113c4,w113c8,w113c2,w113c24,w113c5,w113c6]⟩,
  ⟨2164815, budget113v7, [w113c11,w113c8,w113c2,w113c24,w113c4,w113c6]⟩,
  ⟨2164815, budget113v4, w113c11 :: wires113Tail4⟩,
  ⟨2164815, budget113v8, [w113c11,w113c5,w113c8,w113c2,w113c24,w113c4,w113c6]⟩,
  ⟨2164815, 0x228a38218608628628e08208618628a28e18218218a0821, [w113c11,w113c1,w113c5,w113c8,w113c2,w113c24,w113c4,w113c6]⟩,
  ⟨4329615, budget113v4, w113c12 :: wires113Tail5⟩,
  ⟨15729120, budget113v5, [w113c26,w113c24,w113c1,w113c2,w113c4,w113c5,w113c6]⟩,
  ⟨1082849, budget113v6, [w113c27,w113c4,w113c1,w113c2,w113c24,w113c5,w113c6]⟩,
  ⟨4329956, budget113v9, [w113c14,w113c6,w113c1,w113c2,w113c24,w113c4,w113c5]⟩,
  ⟨15744000, budget113v5, [w113c28,w113c24,w113c1,w113c8,w113c4,w113c5,w113c6]⟩,
  ⟨1096737, budget113v7, [w113c29,w113c1,w113c8,w113c24,w113c5,w113c6]⟩,
  ⟨1096737, budget113v6, [w113c29,w113c4,w113c1,w113c8,w113c24,w113c5,w113c6]⟩,
  ⟨15796290, budget113v5, [w113c30,w113c24,w113c1,w113c8,w113c2,w113c4,w113c6]⟩,
  ⟨15796290, 0x218628618618628a28e08208618628a28e08608218a0821, [w113c30,w113c24,w113c5,w113c1,w113c8,w113c2,w113c4,w113c6]⟩,
  ⟨15863940, budget113v7, [w113c31,w113c1,w113c8,w113c2,w113c4,w113c5]⟩,
  ⟨15863940, budget113v5, [w113c31,w113c24,w113c1,w113c8,w113c2,w113c4,w113c5]⟩,
  ⟨15863940, budget113v9, [w113c31,w113c6,w113c1,w113c8,w113c2,w113c4,w113c5]⟩,
  ⟨15863940, 0x218628a28a08218a28e08618a08218a28e08608608a0821, [w113c31,w113c24,w113c6,w113c1,w113c8,w113c2,w113c4,w113c5]⟩,
  ⟨3247203, budget113v6, [w113c17,w113c4,w113c1,w113c8,w113c2,w113c24,w113c6]⟩,
  ⟨3247203, budget113v8, [w113c17,w113c5,w113c1,w113c8,w113c2,w113c24,w113c6]⟩,
  ⟨3247203, 0x228a38618618628a28e08208618628a28e08618218a0821, [w113c17,w113c4,w113c5,w113c1,w113c8,w113c2,w113c24,w113c6]⟩,
  ⟨5412005, budget113v6, [w113c18,w113c4,w113c1,w113c8,w113c2,w113c24,w113c5]⟩,
  ⟨5412005, budget113v9, [w113c18,w113c6,w113c1,w113c8,w113c2,w113c24,w113c5]⟩,
  ⟨5412005, 0x228a38a28a08218a28e08618a08218a28e08618608a0821, [w113c18,w113c4,w113c6,w113c1,w113c8,w113c2,w113c24,w113c5]⟩,
  ⟨6494406, budget113v8, [w113c19,w113c5,w113c1,w113c8,w113c2,w113c24,w113c4]⟩,
  ⟨6494406, budget113v9, [w113c19,w113c6,w113c1,w113c8,w113c2,w113c24,w113c4]⟩,
  ⟨6494406, 0x228a38618608218a28e18208608218a28e18618208a0821, [w113c19,w113c5,w113c6,w113c1,w113c8,w113c2,w113c24,w113c4]⟩,
  ⟨16236000, budget113v4, [w113c20,w113c8,w113c2,w113c24,w113c4,w113c5,w113c6]⟩,
  ⟨507375, budget113v5, w113c32 :: wires113Tail0⟩,
  ⟨15153614, budget113v6, w113c21 :: wires113Tail6⟩,
  ⟨14071213, budget113v8, w113c22 :: wires113Tail4⟩,
  ⟨11906411, budget113v9, w113c23 :: wires113Tail5⟩,
  ⟨15729120, budget113v10, [w113c26,w113c24,w113c2,w113c3,w113c4,w113c5,w113c6]⟩,
  ⟨1082849, budget113v11, [w113c27,w113c4,w113c2,w113c3,w113c24,w113c5,w113c6]⟩,
  ⟨15744000, budget113v10, [w113c28,w113c24,w113c8,w113c3,w113c4,w113c5,w113c6]⟩,
  ⟨1096737, 0x228a28a18628618e28a28618618618a28a18a18618a0820, [w113c29,w113c8,w113c3,w113c24,w113c5,w113c6]⟩,
  ⟨1096737, budget113v11, [w113c29,w113c4,w113c8,w113c3,w113c24,w113c5,w113c6]⟩,
  ⟨4340868, budget113v12, [w113c33,w113c6,w113c8,w113c3,w113c24,w113c4,w113c5]⟩,
  ⟨16220160, budget113v10, [w113c34,w113c24,w113c8,w113c2,w113c4,w113c5,w113c6]⟩,
  ⟨1541153, 0x228a28a18628618e28a28618618618a28a18a18618a0820, [w113c35,w113c8,w113c2,w113c24,w113c5,w113c6]⟩,
  ⟨1541153, budget113v11, [w113c35,w113c4,w113c8,w113c2,w113c24,w113c5,w113c6]⟩,
  ⟨2590786, budget113v13, [w113c36,w113c5,w113c8,w113c2,w113c24,w113c4,w113c6]⟩,
  ⟨15796290, budget113v10, [w113c30,w113c24,w113c8,w113c2,w113c3,w113c4,w113c6]⟩,
  ⟨15796290, 0x218618608228618e28a18208218618a28a08a08218a0820, [w113c30,w113c24,w113c5,w113c8,w113c2,w113c3,w113c4,w113c6]⟩,
  ⟨15863940, budget113v10, [w113c31,w113c24,w113c8,w113c2,w113c3,w113c4,w113c5]⟩,
  ⟨15863940, 0x218618a18618208e28a18618608208a28a08a08608a0820, [w113c31,w113c24,w113c6,w113c8,w113c2,w113c3,w113c4,w113c5]⟩,
  ⟨3247203, budget113v11, [w113c17,w113c4,w113c8,w113c2,w113c3,w113c24,w113c6]⟩,
  ⟨3247203, budget113v13, [w113c17,w113c5,w113c8,w113c2,w113c3,w113c24,w113c6]⟩,
  ⟨3247203, 0x228a28608228618e28a18208218618a28a08a18218a0820, [w113c17,w113c4,w113c5,w113c8,w113c2,w113c3,w113c24,w113c6]⟩,
  ⟨5412005, budget113v11, [w113c18,w113c4,w113c8,w113c2,w113c3,w113c24,w113c5]⟩,
  ⟨5412005, budget113v12, [w113c18,w113c6,w113c8,w113c2,w113c3,w113c24,w113c5]⟩,
  ⟨5412005, 0x228a28a18618208e28a18618608208a28a08a18608a0820, [w113c18,w113c4,w113c6,w113c8,w113c2,w113c3,w113c24,w113c5]⟩,
  ⟨6494406, budget113v13, [w113c19,w113c5,w113c8,w113c2,w113c3,w113c24,w113c4]⟩,
  ⟨6494406, budget113v12, [w113c19,w113c6,w113c8,w113c2,w113c3,w113c24,w113c4]⟩,
  ⟨6494406, 0x228a28608218208e28a28208208208a28a18a18208a0820, [w113c19,w113c5,w113c6,w113c8,w113c2,w113c3,w113c24,w113c4]⟩,
  ⟨507375, budget113v10, [w113c32,w113c8,w113c2,w113c3,w113c4,w113c5,w113c6]⟩,
  ⟨15153614, budget113v11, [w113c21,w113c8,w113c2,w113c3,w113c24,w113c5,w113c6]⟩,
  ⟨14071213, budget113v13, [w113c22,w113c8,w113c2,w113c3,w113c24,w113c4,w113c6]⟩,
  ⟨11906411, budget113v12, [w113c23,w113c8,w113c2,w113c3,w113c24,w113c4,w113c5]⟩,
  ⟨495, budget113v14, [w113c0,w113c1,w113c2,w113c3,w113c24,w113c4,w113c5,w113c6]⟩,
  ⟨15375, budget113v14, [w113c7,w113c1,w113c8,w113c3,w113c24,w113c4,w113c5,w113c6]⟩,
  ⟨491535, budget113v14, w113c9 :: wires113Tail7⟩,
  ⟨15728655, budget113v14, w113c25 :: wires113Tail8⟩,
  ⟨15728655, budget113v15, [w113c25,w113c24,w113c8,w113c2,w113c3,w113c4,w113c5,w113c6]⟩,
  ⟨1082415, budget113v16, [w113c10,w113c4,w113c8,w113c2,w113c3,w113c24,w113c5,w113c6]⟩,
  ⟨2164815, budget113v17, [w113c11,w113c8,w113c2,w113c3,w113c24,w113c4,w113c6]⟩,
  ⟨2164815, budget113v14, [w113c11,w113c1,w113c8,w113c2,w113c3,w113c24,w113c4,w113c6]⟩,
  ⟨2164815, budget113v18, [w113c11,w113c5,w113c8,w113c2,w113c3,w113c24,w113c4,w113c6]⟩,
  ⟨4329615, budget113v17, [w113c12,w113c8,w113c2,w113c3,w113c24,w113c4,w113c5]⟩,
  ⟨4329615, budget113v14, [w113c12,w113c1,w113c8,w113c2,w113c3,w113c24,w113c4,w113c5]⟩,
  ⟨4329615, budget113v19, [w113c12,w113c6,w113c8,w113c2,w113c3,w113c24,w113c4,w113c5]⟩,
  ⟨15729120, budget113v15, [w113c26,w113c24,w113c1,w113c2,w113c3,w113c4,w113c5,w113c6]⟩,
  ⟨1082849, budget113v16, [w113c27,w113c4,w113c1,w113c2,w113c3,w113c24,w113c5,w113c6]⟩,
  ⟨2165218, budget113v18, [w113c13,w113c5,w113c1,w113c2,w113c3,w113c24,w113c4,w113c6]⟩,
  ⟨4329956, budget113v19, [w113c14,w113c6,w113c1,w113c2,w113c3,w113c24,w113c4,w113c5]⟩,
  ⟨15744000, budget113v15, [w113c28,w113c24,w113c1,w113c8,w113c3,w113c4,w113c5,w113c6]⟩,
  ⟨1096737, budget113v17, [w113c29,w113c1,w113c8,w113c3,w113c24,w113c5,w113c6]⟩,
  ⟨1096737, budget113v16, [w113c29,w113c4,w113c1,w113c8,w113c3,w113c24,w113c5,w113c6]⟩,
  ⟨2178114, budget113v17, [w113c15,w113c1,w113c8,w113c3,w113c24,w113c4,w113c6]⟩,
  ⟨2178114, budget113v18, [w113c15,w113c5,w113c1,w113c8,w113c3,w113c24,w113c4,w113c6]⟩,
  ⟨4340868, budget113v19, [w113c33,w113c6,w113c1,w113c8,w113c3,w113c24,w113c4,w113c5]⟩,
  ⟨16220160, budget113v15, [w113c34,w113c24,w113c1,w113c8,w113c2,w113c4,w113c5,w113c6]⟩,
  ⟨1541153, budget113v17, w113c35 :: wires113Tail6⟩,
  ⟨1541153, budget113v16, [w113c35,w113c4,w113c1,w113c8,w113c2,w113c24,w113c5,w113c6]⟩,
  ⟨2590786, budget113v18, [w113c36,w113c5,w113c1,w113c8,w113c2,w113c24,w113c4,w113c6]⟩,
  ⟨4690052, budget113v17, w113c16 :: wires113Tail5⟩,
  ⟨4690052, budget113v19, [w113c16,w113c6,w113c1,w113c8,w113c2,w113c24,w113c4,w113c5]⟩,
  ⟨1048576, budget113v15, w113c37 :: wires113Tail3⟩,
  ⟨15762465, budget113v16, w113c38 :: wires113Tail3⟩,
  ⟨15796290, budget113v17, w113c30 :: wires113Tail1⟩,
  ⟨15796290, budget113v15, [w113c30,w113c24,w113c1,w113c8,w113c2,w113c3,w113c4,w113c6]⟩,
  ⟨15796290, budget113v18, [w113c30,w113c5,w113c1,w113c8,w113c2,w113c3,w113c4,w113c6]⟩,
  ⟨15863940, budget113v17, w113c31 :: wires113Tail2⟩,
  ⟨15863940, budget113v15, [w113c31,w113c24,w113c1,w113c8,w113c2,w113c3,w113c4,w113c5]⟩,
  ⟨15863940, budget113v19, [w113c31,w113c6,w113c1,w113c8,w113c2,w113c3,w113c4,w113c5]⟩,
  ⟨3247203, budget113v16, [w113c17,w113c4,w113c1,w113c8,w113c2,w113c3,w113c24,w113c6]⟩,
  ⟨3247203, budget113v18, [w113c17,w113c5,w113c1,w113c8,w113c2,w113c3,w113c24,w113c6]⟩,
  ⟨5412005, budget113v16, [w113c18,w113c4,w113c1,w113c8,w113c2,w113c3,w113c24,w113c5]⟩,
  ⟨5412005, budget113v19, [w113c18,w113c6,w113c1,w113c8,w113c2,w113c3,w113c24,w113c5]⟩,
  ⟨6494406, budget113v18, [w113c19,w113c5,w113c1,w113c8,w113c2,w113c3,w113c24,w113c4]⟩,
  ⟨6494406, budget113v19, [w113c19,w113c6,w113c1,w113c8,w113c2,w113c3,w113c24,w113c4]⟩,
  ⟨16236000, budget113v14, w113c20 :: wires113Tail9⟩,
  ⟨507375, budget113v15, w113c32 :: wires113Tail8⟩,
  ⟨15153614, budget113v16, [w113c21,w113c1,w113c8,w113c2,w113c3,w113c24,w113c5,w113c6]⟩,
  ⟨14071213, budget113v18, [w113c22,w113c1,w113c8,w113c2,w113c3,w113c24,w113c4,w113c6]⟩,
  ⟨11906411, budget113v19, [w113c23,w113c1,w113c8,w113c2,w113c3,w113c24,w113c4,w113c5]⟩,
  ⟨495, budget113v20, [w113c0,w113c1,w113c2,w113c24,w113c4,w113c6,w113c39]⟩,
  ⟨15375, budget113v20, [w113c7,w113c1,w113c8,w113c24,w113c4,w113c6,w113c39]⟩,
  ⟨15728655, budget113v20, [w113c25,w113c1,w113c8,w113c2,w113c4,w113c6,w113c39]⟩,
  ⟨15728655, budget113v21, [w113c25,w113c24,w113c8,w113c2,w113c4,w113c6,w113c39]⟩,
  ⟨1082415, budget113v22, [w113c10,w113c4,w113c8,w113c2,w113c24,w113c6,w113c39]⟩,
  ⟨4329615, budget113v20, [w113c12,w113c1,w113c8,w113c2,w113c24,w113c4,w113c39]⟩,
  ⟨8659215, budget113v20, w113c40 :: wires113Tail4⟩,
  ⟨15729120, budget113v21, [w113c26,w113c24,w113c1,w113c2,w113c4,w113c6,w113c39]⟩,
  ⟨1082849, budget113v23, [w113c27,w113c1,w113c2,w113c24,w113c6,w113c39]⟩,
  ⟨1082849, budget113v22, [w113c27,w113c4,w113c1,w113c2,w113c24,w113c6,w113c39]⟩,
  ⟨4329956, budget113v23, [w113c14,w113c1,w113c2,w113c24,w113c4,w113c39]⟩,
  ⟨4329956, budget113v24, [w113c14,w113c6,w113c1,w113c2,w113c24,w113c4,w113c39]⟩,
  ⟨15744000, budget113v21, [w113c28,w113c24,w113c1,w113c8,w113c4,w113c6,w113c39]⟩,
  ⟨1096737, budget113v23, [w113c29,w113c1,w113c8,w113c24,w113c6,w113c39]⟩,
  ⟨1096737, budget113v22, [w113c29,w113c4,w113c1,w113c8,w113c24,w113c6,w113c39]⟩,
  ⟨8666376, budget113v23, [w113c41,w113c1,w113c8,w113c24,w113c4,w113c6]⟩,
  ⟨8666376, budget113v25, [w113c41,w113c39,w113c1,w113c8,w113c24,w113c4,w113c6]⟩,
  ⟨15863940, budget113v23, [w113c31,w113c1,w113c8,w113c2,w113c4,w113c39]⟩,
  ⟨15863940, budget113v21, [w113c31,w113c24,w113c1,w113c8,w113c2,w113c4,w113c39]⟩,
  ⟨15863940, budget113v24, [w113c31,w113c6,w113c1,w113c8,w113c2,w113c4,w113c39]⟩,
  ⟨15863940, 0x218628e38e08218618a08a28e08218618a08608a0860821, [w113c31,w113c24,w113c6,w113c1,w113c8,w113c2,w113c4,w113c39]⟩,
  ⟨15999240, budget113v23, [w113c42,w113c1,w113c8,w113c2,w113c4,w113c6]⟩,
  ⟨15999240, budget113v21, [w113c42,w113c24,w113c1,w113c8,w113c2,w113c4,w113c6]⟩,
  ⟨15999240, budget113v25, [w113c42,w113c39,w113c1,w113c8,w113c2,w113c4,w113c6]⟩,
  ⟨15999240, 0x218628e38e18628208608a28e18628208608608a1820821, [w113c42,w113c24,w113c39,w113c1,w113c8,w113c2,w113c4,w113c6]⟩,
  ⟨5412005, budget113v22, [w113c18,w113c4,w113c1,w113c8,w113c2,w113c24,w113c39]⟩,
  ⟨5412005, budget113v24, [w113c18,w113c6,w113c1,w113c8,w113c2,w113c24,w113c39]⟩,
  ⟨5412005, 0x228a38e38e08218618a08a28e08218618a08618a0860821, [w113c18,w113c4,w113c6,w113c1,w113c8,w113c2,w113c24,w113c39]⟩,
  ⟨9741609, budget113v22, [w113c43,w113c4,w113c1,w113c8,w113c2,w113c24,w113c6]⟩,
  ⟨9741609, budget113v25, [w113c43,w113c39,w113c1,w113c8,w113c2,w113c24,w113c6]⟩,
  ⟨9741609, 0x228a38e38e18628208608a28e18628208608618a1820821, [w113c43,w113c4,w113c39,w113c1,w113c8,w113c2,w113c24,w113c6]⟩,
  ⟨12988812, budget113v24, [w113c44,w113c6,w113c1,w113c8,w113c2,w113c24,w113c4]⟩,
  ⟨12988812, budget113v25, [w113c44,w113c39,w113c1,w113c8,w113c2,w113c24,w113c4]⟩,
  ⟨12988812, 0x228a38e38e08218208618a28e08218208618618a0820821, [w113c44,w113c6,w113c39,w113c1,w113c8,w113c2,w113c24,w113c4]⟩,
  ⟨16236000, budget113v20, w113c20 :: wires113Tail10⟩,
  ⟨507375, budget113v21, [w113c32,w113c1,w113c8,w113c2,w113c4,w113c6,w113c39]⟩,
  ⟨15153614, budget113v22, [w113c21,w113c1,w113c8,w113c2,w113c24,w113c6,w113c39]⟩,
  ⟨11906411, budget113v24, [w113c23,w113c1,w113c8,w113c2,w113c24,w113c4,w113c39]⟩,
  ⟨7576807, budget113v25, w113c45 :: wires113Tail4⟩,
  ⟨495, budget113v26, [w113c0,w113c1,w113c2,w113c3,w113c5,w113c6,w113c39]⟩,
  ⟨15375, budget113v26, [w113c7,w113c1,w113c8,w113c3,w113c5,w113c6,w113c39]⟩,
  ⟨491535, budget113v26, w113c9 :: wires113Tail11⟩,
  ⟨2165218, budget113v27, [w113c13,w113c1,w113c2,w113c3,w113c6,w113c39]⟩,
  ⟨2165218, budget113v28, [w113c13,w113c5,w113c1,w113c2,w113c3,w113c6,w113c39]⟩,
  ⟨4329956, budget113v27, [w113c14,w113c1,w113c2,w113c3,w113c5,w113c39]⟩,
  ⟨4329956, budget113v29, [w113c14,w113c6,w113c1,w113c2,w113c3,w113c5,w113c39]⟩,
  ⟨2178114, budget113v27, [w113c15,w113c1,w113c8,w113c3,w113c6,w113c39]⟩,
  ⟨2178114, budget113v28, [w113c15,w113c5,w113c1,w113c8,w113c3,w113c6,w113c39]⟩,
  ⟨8666376, budget113v27, [w113c41,w113c1,w113c8,w113c3,w113c5,w113c6]⟩,
  ⟨8666376, budget113v30, [w113c41,w113c39,w113c1,w113c8,w113c3,w113c5,w113c6]⟩,
  ⟨4690052, budget113v27, [w113c16,w113c1,w113c8,w113c2,w113c5,w113c39]⟩,
  ⟨4690052, budget113v29, [w113c16,w113c6,w113c1,w113c8,w113c2,w113c5,w113c39]⟩,
  ⟨8888584, budget113v27, [w113c46,w113c1,w113c8,w113c2,w113c5,w113c6]⟩,
  ⟨8888584, budget113v30, [w113c46,w113c39,w113c1,w113c8,w113c2,w113c5,w113c6]⟩,
  ⟨6494406, budget113v28, [w113c19,w113c5,w113c1,w113c8,w113c2,w113c3,w113c39]⟩,
  ⟨6494406, budget113v29, [w113c19,w113c6,w113c1,w113c8,w113c2,w113c3,w113c39]⟩,
  ⟨6494406, 0x238e3820820820861863820820820861863862820860820, [w113c19,w113c5,w113c6,w113c1,w113c8,w113c2,w113c3,w113c39]⟩,
  ⟨10824010, budget113v28, [w113c47,w113c5,w113c1,w113c8,w113c2,w113c3,w113c6]⟩,
  ⟨10824010, budget113v30, [w113c47,w113c39,w113c1,w113c8,w113c2,w113c3,w113c6]⟩,
  ⟨10824010, 0x238e3820821861820823820821861820823862821820820, [w113c47,w113c5,w113c39,w113c1,w113c8,w113c2,w113c3,w113c6]⟩,
  ⟨12988812, budget113v29, [w113c44,w113c6,w113c1,w113c8,w113c2,w113c3,w113c5]⟩,
  ⟨12988812, budget113v30, [w113c44,w113c39,w113c1,w113c8,w113c2,w113c3,w113c5]⟩,
  ⟨12988812, 0x238e3861860820820823861860820820823862860820820, [w113c44,w113c6,w113c39,w113c1,w113c8,w113c2,w113c3,w113c5]⟩,
  ⟨16236000, budget113v26, [w113c20,w113c8,w113c2,w113c3,w113c5,w113c6,w113c39]⟩,
  ⟨14071213, budget113v28, [w113c22,w113c1,w113c8,w113c2,w113c3,w113c6,w113c39]⟩,
  ⟨11906411, budget113v29, [w113c23,w113c1,w113c8,w113c2,w113c3,w113c5,w113c39]⟩,
  ⟨7576807, budget113v30, [w113c45,w113c1,w113c8,w113c2,w113c3,w113c5,w113c6]⟩,
  ⟨495, budget113v31, [w113c0,w113c1,w113c2,w113c24,w113c5,w113c6,w113c39]⟩,
  ⟨15375, budget113v31, [w113c7,w113c1,w113c8,w113c24,w113c5,w113c6,w113c39]⟩,
  ⟨15728655, budget113v31, w113c25 :: wires113Tail11⟩,
  ⟨15728655, budget113v32, [w113c25,w113c24,w113c8,w113c2,w113c5,w113c6,w113c39]⟩,
  ⟨15728655, 0x218628628a08628218a08618a18628618a1820861860821, [w113c25,w113c1,w113c24,w113c8,w113c2,w113c5,w113c6,w113c39]⟩,
  ⟨2164815, budget113v33, [w113c11,w113c5,w113c8,w113c2,w113c24,w113c6,w113c39]⟩,
  ⟨2164815, 0x228a38218608628218a18208618628618a2821821860821, [w113c11,w113c1,w113c5,w113c8,w113c2,w113c24,w113c6,w113c39]⟩,
  ⟨15729120, budget113v32, [w113c26,w113c24,w113c1,w113c2,w113c5,w113c6,w113c39]⟩,
  ⟨4329956, 0x228a38a28a18628618a28618a18628618a2861861860821, [w113c14,w113c1,w113c2,w113c24,w113c5,w113c39]⟩,
  ⟨4329956, budget113v34, [w113c14,w113c6,w113c1,w113c2,w113c24,w113c5,w113c39]⟩,
  ⟨15744000, budget113v32, [w113c28,w113c24,w113c1,w113c8,w113c5,w113c6,w113c39]⟩,
  ⟨8666376, 0x228a38a28a18628618a28618a18628618a2861861860821, [w113c41,w113c1,w113c8,w113c24,w113c5,w113c6]⟩,
  ⟨8666376, budget113v35, [w113c41,w113c39,w113c1,w113c8,w113c24,w113c5,w113c6]⟩,
  ⟨15796290, 0x218628618618628618a18208618628618a1860821860821, [w113c30,w113c24,w113c5,w113c1,w113c8,w113c2,w113c6,w113c39]⟩,
  ⟨15863940, budget113v34, [w113c31,w113c6,w113c1,w113c8,w113c2,w113c5,w113c39]⟩,
  ⟨15863940, 0x218628a28a08218618a18618a08218618a1860860860821, [w113c31,w113c24,w113c6,w113c1,w113c8,w113c2,w113c5,w113c39]⟩,
  ⟨15999240, budget113v35, [w113c42,w113c39,w113c1,w113c8,w113c2,w113c5,w113c6]⟩,
  ⟨15999240, 0x218628a28a18628208618618a1862820861860861820821, [w113c42,w113c24,w113c39,w113c1,w113c8,w113c2,w113c5,w113c6]⟩,
  ⟨6494406, budget113v33, [w113c19,w113c5,w113c1,w113c8,w113c2,w113c24,w113c39]⟩,
  ⟨6494406, budget113v34, [w113c19,w113c6,w113c1,w113c8,w113c2,w113c24,w113c39]⟩,
  ⟨6494406, 0x228a38618608218618a28208608218618a2861820860821, [w113c19,w113c5,w113c6,w113c1,w113c8,w113c2,w113c24,w113c39]⟩,
  ⟨10824010, budget113v33, [w113c47,w113c5,w113c1,w113c8,w113c2,w113c24,w113c6]⟩,
  ⟨10824010, budget113v35, [w113c47,w113c39,w113c1,w113c8,w113c2,w113c24,w113c6]⟩,
  ⟨10824010, 0x228a3861861862820862820861862820862861821820821, [w113c47,w113c5,w113c39,w113c1,w113c8,w113c2,w113c24,w113c6]⟩,
  ⟨12988812, budget113v34, [w113c44,w113c6,w113c1,w113c8,w113c2,w113c24,w113c5]⟩,
  ⟨12988812, budget113v35, [w113c44,w113c39,w113c1,w113c8,w113c2,w113c24,w113c5]⟩,
  ⟨12988812, 0x228a38a28a08218208628618a0821820862861860820821, [w113c44,w113c6,w113c39,w113c1,w113c8,w113c2,w113c24,w113c5]⟩,
  ⟨16236000, budget113v31, w113c20 :: wires113Tail12⟩,
  ⟨507375, budget113v32, w113c32 :: wires113Tail11⟩,
  ⟨14071213, budget113v33, [w113c22,w113c1,w113c8,w113c2,w113c24,w113c6,w113c39]⟩,
  ⟨11906411, budget113v34, [w113c23,w113c1,w113c8,w113c2,w113c24,w113c5,w113c39]⟩,
  ⟨7576807, budget113v35, w113c45 :: wires113Tail6⟩,
  ⟨15729120, budget113v36, [w113c26,w113c24,w113c2,w113c3,w113c5,w113c6,w113c39]⟩,
  ⟨8659432, budget113v37, [w113c48,w113c39,w113c2,w113c3,w113c24,w113c5,w113c6]⟩,
  ⟨15744000, budget113v36, [w113c28,w113c24,w113c8,w113c3,w113c5,w113c6,w113c39]⟩,
  ⟨4340868, budget113v38, [w113c33,w113c6,w113c8,w113c3,w113c24,w113c5,w113c39]⟩,
  ⟨16220160, budget113v36, [w113c34,w113c24,w113c8,w113c2,w113c5,w113c6,w113c39]⟩,
  ⟨2590786, budget113v39, [w113c36,w113c5,w113c8,w113c2,w113c24,w113c6,w113c39]⟩,
  ⟨15796290, 0x218618608228618a18628208218618618618a0821860820, [w113c30,w113c24,w113c5,w113c8,w113c2,w113c3,w113c6,w113c39]⟩,
  ⟨15863940, 0x218618a18618208a18628618608208618618a0860860820, [w113c31,w113c24,w113c6,w113c8,w113c2,w113c3,w113c5,w113c39]⟩,
  ⟨15999240, 0x218618a18628618608228618618618208218a0861820820, [w113c42,w113c24,w113c39,w113c8,w113c2,w113c3,w113c5,w113c6]⟩,
  ⟨6494406, budget113v39, [w113c19,w113c5,w113c8,w113c2,w113c3,w113c24,w113c39]⟩,
  ⟨6494406, budget113v38, [w113c19,w113c6,w113c8,w113c2,w113c3,w113c24,w113c39]⟩,
  ⟨6494406, 0x228a28608218208a18638208208208618628a1820860820, [w113c19,w113c5,w113c6,w113c8,w113c2,w113c3,w113c24,w113c39]⟩,
  ⟨10824010, budget113v39, [w113c47,w113c5,w113c8,w113c2,w113c3,w113c24,w113c6]⟩,
  ⟨10824010, budget113v37, [w113c47,w113c39,w113c8,w113c2,w113c3,w113c24,w113c6]⟩,
  ⟨10824010, 0x228a28608228618608238208218618208228a1821820820, [w113c47,w113c5,w113c39,w113c8,w113c2,w113c3,w113c24,w113c6]⟩,
  ⟨12988812, budget113v38, [w113c44,w113c6,w113c8,w113c2,w113c3,w113c24,w113c5]⟩,
  ⟨12988812, budget113v37, [w113c44,w113c39,w113c8,w113c2,w113c3,w113c24,w113c5]⟩,
  ⟨12988812, 0x228a28a18618208608238618608208208228a1860820820, [w113c44,w113c6,w113c39,w113c8,w113c2,w113c3,w113c24,w113c5]⟩,
  ⟨507375, budget113v36, [w113c32,w113c8,w113c2,w113c3,w113c5,w113c6,w113c39]⟩,
  ⟨14071213, budget113v39, [w113c22,w113c8,w113c2,w113c3,w113c24,w113c6,w113c39]⟩,
  ⟨11906411, budget113v38, [w113c23,w113c8,w113c2,w113c3,w113c24,w113c5,w113c39]⟩,
  ⟨7576807, budget113v37, [w113c45,w113c8,w113c2,w113c3,w113c24,w113c5,w113c6]⟩,
  ⟨495, budget113v40, [w113c0,w113c1,w113c2,w113c3,w113c24,w113c5,w113c6,w113c39]⟩,
  ⟨15375, budget113v40, [w113c7,w113c1,w113c8,w113c3,w113c24,w113c5,w113c6,w113c39]⟩,
  ⟨491535, budget113v40, w113c9 :: wires113Tail13⟩,
  ⟨15728655, budget113v40, w113c25 :: wires113Tail14⟩,
  ⟨15728655, budget113v41, [w113c25,w113c24,w113c8,w113c2,w113c3,w113c5,w113c6,w113c39]⟩,
  ⟨2164815, budget113v42, [w113c11,w113c5,w113c8,w113c2,w113c3,w113c24,w113c6,w113c39]⟩,
  ⟨4329615, budget113v43, [w113c12,w113c6,w113c8,w113c2,w113c3,w113c24,w113c5,w113c39]⟩,
  ⟨8659215, budget113v44, [w113c40,w113c39,w113c8,w113c2,w113c3,w113c24,w113c5,w113c6]⟩,
  ⟨15729120, budget113v41, [w113c26,w113c24,w113c1,w113c2,w113c3,w113c5,w113c6,w113c39]⟩,
  ⟨2165218, budget113v45, [w113c13,w113c1,w113c2,w113c3,w113c24,w113c6,w113c39]⟩,
  ⟨2165218, budget113v42, [w113c13,w113c5,w113c1,w113c2,w113c3,w113c24,w113c6,w113c39]⟩,
  ⟨4329956, budget113v45, [w113c14,w113c1,w113c2,w113c3,w113c24,w113c5,w113c39]⟩,
  ⟨4329956, budget113v43, [w113c14,w113c6,w113c1,w113c2,w113c3,w113c24,w113c5,w113c39]⟩,
  ⟨8659432, budget113v44, [w113c48,w113c39,w113c1,w113c2,w113c3,w113c24,w113c5,w113c6]⟩,
  ⟨15744000, budget113v41, [w113c28,w113c24,w113c1,w113c8,w113c3,w113c5,w113c6,w113c39]⟩,
  ⟨2178114, budget113v45, [w113c15,w113c1,w113c8,w113c3,w113c24,w113c6,w113c39]⟩,
  ⟨2178114, budget113v42, [w113c15,w113c5,w113c1,w113c8,w113c3,w113c24,w113c6,w113c39]⟩,
  ⟨4340868, budget113v43, [w113c33,w113c6,w113c1,w113c8,w113c3,w113c24,w113c5,w113c39]⟩,
  ⟨8666376, budget113v45, [w113c41,w113c1,w113c8,w113c3,w113c24,w113c5,w113c6]⟩,
  ⟨8666376, budget113v44, [w113c41,w113c39,w113c1,w113c8,w113c3,w113c24,w113c5,w113c6]⟩,
  ⟨16220160, budget113v41, [w113c34,w113c24,w113c1,w113c8,w113c2,w113c5,w113c6,w113c39]⟩,
  ⟨2590786, budget113v42, [w113c36,w113c5,w113c1,w113c8,w113c2,w113c24,w113c6,w113c39]⟩,
  ⟨4690052, budget113v45, [w113c16,w113c1,w113c8,w113c2,w113c24,w113c5,w113c39]⟩,
  ⟨4690052, budget113v43, [w113c16,w113c6,w113c1,w113c8,w113c2,w113c24,w113c5,w113c39]⟩,
  ⟨8888584, budget113v45, w113c46 :: wires113Tail6⟩,
  ⟨8888584, budget113v44, [w113c46,w113c39,w113c1,w113c8,w113c2,w113c24,w113c5,w113c6]⟩,
  ⟨15796290, budget113v42, [w113c30,w113c5,w113c1,w113c8,w113c2,w113c3,w113c6,w113c39]⟩,
  ⟨15863940, budget113v43, [w113c31,w113c6,w113c1,w113c8,w113c2,w113c3,w113c5,w113c39]⟩,
  ⟨15999240, budget113v44, [w113c42,w113c39,w113c1,w113c8,w113c2,w113c3,w113c5,w113c6]⟩,
  ⟨6494406, budget113v42, [w113c19,w113c5,w113c1,w113c8,w113c2,w113c3,w113c24,w113c39]⟩,
  ⟨6494406, budget113v43, [w113c19,w113c6,w113c1,w113c8,w113c2,w113c3,w113c24,w113c39]⟩,
  ⟨10824010, budget113v42, [w113c47,w113c5,w113c1,w113c8,w113c2,w113c3,w113c24,w113c6]⟩,
  ⟨10824010, budget113v44, [w113c47,w113c39,w113c1,w113c8,w113c2,w113c3,w113c24,w113c6]⟩,
  ⟨12988812, budget113v43, [w113c44,w113c6,w113c1,w113c8,w113c2,w113c3,w113c24,w113c5]⟩,
  ⟨12988812, budget113v44, [w113c44,w113c39,w113c1,w113c8,w113c2,w113c3,w113c24,w113c5]⟩,
  ⟨16236000, budget113v40, w113c20 :: wires113Tail15⟩,
  ⟨507375, budget113v41, w113c32 :: wires113Tail14⟩,
  ⟨14071213, budget113v42, [w113c22,w113c1,w113c8,w113c2,w113c3,w113c24,w113c6,w113c39]⟩,
  ⟨11906411, budget113v43, [w113c23,w113c1,w113c8,w113c2,w113c3,w113c24,w113c5,w113c39]⟩,
  ⟨7576807, budget113v44, [w113c45,w113c1,w113c8,w113c2,w113c3,w113c24,w113c5,w113c6]⟩,
  ⟨495, budget113v46, [w113c0,w113c1,w113c2,w113c3,w113c4,w113c5,w113c6,w113c39]⟩,
  ⟨15375, budget113v46, [w113c7,w113c1,w113c8,w113c3,w113c4,w113c5,w113c6,w113c39]⟩,
  ⟨491535, budget113v46, w113c9 :: wires113Tail16⟩,
  ⟨1082415, budget113v46, w113c10 :: wires113Tail14⟩,
  ⟨2164815, budget113v46, w113c11 :: wires113Tail17⟩,
  ⟨4329615, budget113v46, w113c12 :: wires113Tail18⟩,
  ⟨8659215, budget113v46, w113c40 :: wires113Tail8⟩,
  ⟨2165218, budget113v47, [w113c13,w113c1,w113c2,w113c3,w113c4,w113c6,w113c39]⟩,
  ⟨2165218, budget113v48, [w113c13,w113c5,w113c1,w113c2,w113c3,w113c4,w113c6,w113c39]⟩,
  ⟨4329956, budget113v47, [w113c14,w113c1,w113c2,w113c3,w113c4,w113c5,w113c39]⟩,
  ⟨4329956, budget113v49, [w113c14,w113c6,w113c1,w113c2,w113c3,w113c4,w113c5,w113c39]⟩,
  ⟨2178114, budget113v47, [w113c15,w113c1,w113c8,w113c3,w113c4,w113c6,w113c39]⟩,
  ⟨2178114, budget113v48, [w113c15,w113c5,w113c1,w113c8,w113c3,w113c4,w113c6,w113c39]⟩,
  ⟨8666376, budget113v47, [w113c41,w113c1,w113c8,w113c3,w113c4,w113c5,w113c6]⟩,
  ⟨8666376, budget113v50, [w113c41,w113c39,w113c1,w113c8,w113c3,w113c4,w113c5,w113c6]⟩,
  ⟨4690052, budget113v47, [w113c16,w113c1,w113c8,w113c2,w113c4,w113c5,w113c39]⟩,
  ⟨4690052, budget113v49, [w113c16,w113c6,w113c1,w113c8,w113c2,w113c4,w113c5,w113c39]⟩,
  ⟨8888584, budget113v47, w113c46 :: wires113Tail0⟩,
  ⟨8888584, budget113v50, [w113c46,w113c39,w113c1,w113c8,w113c2,w113c4,w113c5,w113c6]⟩,
  ⟨3247203, budget113v51, [w113c17,w113c4,w113c1,w113c8,w113c2,w113c3,w113c6,w113c39]⟩,
  ⟨3247203, budget113v48, [w113c17,w113c5,w113c1,w113c8,w113c2,w113c3,w113c6,w113c39]⟩,
  ⟨5412005, budget113v51, [w113c18,w113c4,w113c1,w113c8,w113c2,w113c3,w113c5,w113c39]⟩,
  ⟨5412005, budget113v49, [w113c18,w113c6,w113c1,w113c8,w113c2,w113c3,w113c5,w113c39]⟩,
  ⟨9741609, budget113v51, w113c43 :: wires113Tail3⟩,
  ⟨9741609, budget113v50, [w113c43,w113c39,w113c1,w113c8,w113c2,w113c3,w113c5,w113c6]⟩,
  ⟨6494406, budget113v48, [w113c19,w113c5,w113c1,w113c8,w113c2,w113c3,w113c4,w113c39]⟩,
  ⟨6494406, budget113v49, [w113c19,w113c6,w113c1,w113c8,w113c2,w113c3,w113c4,w113c39]⟩,
  ⟨10824010, budget113v48, [w113c47,w113c5,w113c1,w113c8,w113c2,w113c3,w113c4,w113c6]⟩,
  ⟨10824010, budget113v50, [w113c47,w113c39,w113c1,w113c8,w113c2,w113c3,w113c4,w113c6]⟩,
  ⟨12988812, budget113v49, [w113c44,w113c6,w113c1,w113c8,w113c2,w113c3,w113c4,w113c5]⟩,
  ⟨12988812, budget113v50, [w113c44,w113c39,w113c1,w113c8,w113c2,w113c3,w113c4,w113c5]⟩,
  ⟨16236000, budget113v46, [w113c20,w113c8,w113c2,w113c3,w113c4,w113c5,w113c6,w113c39]⟩,
  ⟨15153614, budget113v51, w113c21 :: wires113Tail14⟩,
  ⟨14071213, budget113v48, w113c22 :: wires113Tail17⟩,
  ⟨11906411, budget113v49, w113c23 :: wires113Tail18⟩,
  ⟨7576807, budget113v50, w113c45 :: wires113Tail8⟩,
  ⟨495, budget113v52, [w113c0,w113c1,w113c2,w113c24,w113c4,w113c5,w113c6,w113c39]⟩,
  ⟨15375, budget113v52, [w113c7,w113c1,w113c8,w113c24,w113c4,w113c5,w113c6,w113c39]⟩,
  ⟨15728655, budget113v52, w113c25 :: wires113Tail16⟩,
  ⟨15728655, budget113v53, [w113c25,w113c24,w113c8,w113c2,w113c4,w113c5,w113c6,w113c39]⟩,
  ⟨1082415, budget113v54, w113c10 :: wires113Tail12⟩,
  ⟨1082415, budget113v52, w113c10 :: wires113Tail13⟩,
  ⟨1082415, budget113v55, [w113c10,w113c4,w113c8,w113c2,w113c24,w113c5,w113c6,w113c39]⟩,
  ⟨2164815, budget113v54, w113c11 :: wires113Tail10⟩,
  ⟨2164815, budget113v52, w113c11 :: wires113Tail19⟩,
  ⟨2164815, budget113v56, [w113c11,w113c5,w113c8,w113c2,w113c24,w113c4,w113c6,w113c39]⟩,
  ⟨4329615, budget113v52, w113c12 :: wires113Tail20⟩,
  ⟨8659215, budget113v52, w113c40 :: wires113Tail7⟩,
  ⟨15729120, budget113v53, [w113c26,w113c24,w113c1,w113c2,w113c4,w113c5,w113c6,w113c39]⟩,
  ⟨1082849, budget113v54, [w113c27,w113c1,w113c2,w113c24,w113c5,w113c6,w113c39]⟩,
  ⟨1082849, budget113v55, [w113c27,w113c4,w113c1,w113c2,w113c24,w113c5,w113c6,w113c39]⟩,
  ⟨4329956, budget113v54, [w113c14,w113c1,w113c2,w113c24,w113c4,w113c5,w113c39]⟩,
  ⟨4329956, budget113v57, [w113c14,w113c6,w113c1,w113c2,w113c24,w113c4,w113c5,w113c39]⟩,
  ⟨15744000, budget113v53, [w113c28,w113c24,w113c1,w113c8,w113c4,w113c5,w113c6,w113c39]⟩,
  ⟨1096737, budget113v54, [w113c29,w113c1,w113c8,w113c24,w113c5,w113c6,w113c39]⟩,
  ⟨1096737, budget113v55, [w113c29,w113c4,w113c1,w113c8,w113c24,w113c5,w113c6,w113c39]⟩,
  ⟨8666376, budget113v54, [w113c41,w113c1,w113c8,w113c24,w113c4,w113c5,w113c6]⟩,
  ⟨8666376, budget113v58, [w113c41,w113c39,w113c1,w113c8,w113c24,w113c4,w113c5,w113c6]⟩,
  ⟨15762465, budget113v53, [w113c38,w113c24,w113c1,w113c8,w113c2,w113c5,w113c6,w113c39]⟩,
  ⟨15796290, budget113v53, [w113c30,w113c24,w113c1,w113c8,w113c2,w113c4,w113c6,w113c39]⟩,
  ⟨15863940, budget113v54, [w113c31,w113c1,w113c8,w113c2,w113c4,w113c5,w113c39]⟩,
  ⟨15863940, budget113v53, [w113c31,w113c24,w113c1,w113c8,w113c2,w113c4,w113c5,w113c39]⟩,
  ⟨15863940, budget113v57, [w113c31,w113c6,w113c1,w113c8,w113c2,w113c4,w113c5,w113c39]⟩,
  ⟨15999240, budget113v54, w113c42 :: wires113Tail0⟩,
  ⟨15999240, budget113v53, [w113c42,w113c24,w113c1,w113c8,w113c2,w113c4,w113c5,w113c6]⟩,
  ⟨15999240, budget113v58, [w113c42,w113c39,w113c1,w113c8,w113c2,w113c4,w113c5,w113c6]⟩,
  ⟨3247203, budget113v55, [w113c17,w113c4,w113c1,w113c8,w113c2,w113c24,w113c6,w113c39]⟩,
  ⟨3247203, budget113v56, [w113c17,w113c5,w113c1,w113c8,w113c2,w113c24,w113c6,w113c39]⟩,
  ⟨5412005, budget113v55, [w113c18,w113c4,w113c1,w113c8,w113c2,w113c24,w113c5,w113c39]⟩,
  ⟨5412005, budget113v57, [w113c18,w113c6,w113c1,w113c8,w113c2,w113c24,w113c5,w113c39]⟩,
  ⟨9741609, budget113v55, [w113c43,w113c4,w113c1,w113c8,w113c2,w113c24,w113c5,w113c6]⟩,
  ⟨9741609, budget113v58, [w113c43,w113c39,w113c1,w113c8,w113c2,w113c24,w113c5,w113c6]⟩,
  ⟨6494406, budget113v56, [w113c19,w113c5,w113c1,w113c8,w113c2,w113c24,w113c4,w113c39]⟩,
  ⟨6494406, budget113v57, [w113c19,w113c6,w113c1,w113c8,w113c2,w113c24,w113c4,w113c39]⟩,
  ⟨10824010, budget113v56, [w113c47,w113c5,w113c1,w113c8,w113c2,w113c24,w113c4,w113c6]⟩,
  ⟨10824010, budget113v58, [w113c47,w113c39,w113c1,w113c8,w113c2,w113c24,w113c4,w113c6]⟩,
  ⟨12988812, budget113v57, [w113c44,w113c6,w113c1,w113c8,w113c2,w113c24,w113c4,w113c5]⟩,
  ⟨12988812, budget113v58, [w113c44,w113c39,w113c1,w113c8,w113c2,w113c24,w113c4,w113c5]⟩,
  ⟨16236000, budget113v52, [w113c20,w113c8,w113c2,w113c24,w113c4,w113c5,w113c6,w113c39]⟩,
  ⟨507375, budget113v53, w113c32 :: wires113Tail16⟩,
  ⟨15153614, budget113v55, w113c21 :: wires113Tail13⟩,
  ⟨14071213, budget113v56, w113c22 :: wires113Tail19⟩,
  ⟨11906411, budget113v57, w113c23 :: wires113Tail20⟩,
  ⟨7576807, budget113v58, w113c45 :: wires113Tail7⟩,
  ⟨15729120, budget113v59, [w113c26,w113c24,w113c2,w113c3,w113c4,w113c5,w113c6,w113c39]⟩,
  ⟨1082849, budget113v60, [w113c27,w113c2,w113c3,w113c24,w113c5,w113c6,w113c39]⟩,
  ⟨1082849, budget113v61, [w113c27,w113c4,w113c2,w113c3,w113c24,w113c5,w113c6,w113c39]⟩,
  ⟨8659432, budget113v60, [w113c48,w113c2,w113c3,w113c24,w113c4,w113c5,w113c6]⟩,
  ⟨8659432, budget113v62, [w113c48,w113c39,w113c2,w113c3,w113c24,w113c4,w113c5,w113c6]⟩,
  ⟨15744000, budget113v59, [w113c28,w113c24,w113c8,w113c3,w113c4,w113c5,w113c6,w113c39]⟩,
  ⟨1096737, budget113v60, [w113c29,w113c8,w113c3,w113c24,w113c5,w113c6,w113c39]⟩,
  ⟨1096737, budget113v61, [w113c29,w113c4,w113c8,w113c3,w113c24,w113c5,w113c6,w113c39]⟩,
  ⟨4340868, budget113v60, [w113c33,w113c8,w113c3,w113c24,w113c4,w113c5,w113c39]⟩,
  ⟨4340868, budget113v63, [w113c33,w113c6,w113c8,w113c3,w113c24,w113c4,w113c5,w113c39]⟩,
  ⟨16220160, budget113v59, [w113c34,w113c24,w113c8,w113c2,w113c4,w113c5,w113c6,w113c39]⟩,
  ⟨1541153, budget113v60, w113c35 :: wires113Tail12⟩,
  ⟨1541153, budget113v61, [w113c35,w113c4,w113c8,w113c2,w113c24,w113c5,w113c6,w113c39]⟩,
  ⟨2590786, budget113v60, w113c36 :: wires113Tail10⟩,
  ⟨2590786, budget113v64, [w113c36,w113c5,w113c8,w113c2,w113c24,w113c4,w113c6,w113c39]⟩,
  ⟨15762465, budget113v59, [w113c38,w113c24,w113c8,w113c2,w113c3,w113c5,w113c6,w113c39]⟩,
  ⟨15796290, budget113v59, [w113c30,w113c24,w113c8,w113c2,w113c3,w113c4,w113c6,w113c39]⟩,
  ⟨15796290, 0x218618608228618a18618208218618618608a0821860820, [w113c30,w113c24,w113c5,w113c8,w113c2,w113c3,w113c4,w113c6,w113c39]⟩,
  ⟨15863940, budget113v59, [w113c31,w113c24,w113c8,w113c2,w113c3,w113c4,w113c5,w113c39]⟩,
  ⟨15863940, 0x218618a18618208a18618618608208618608a0860860820, [w113c31,w113c24,w113c6,w113c8,w113c2,w113c3,w113c4,w113c5,w113c39]⟩,
  ⟨15999240, budget113v59, [w113c42,w113c24,w113c8,w113c2,w113c3,w113c4,w113c5,w113c6]⟩,
  ⟨15999240, 0x218618a18628618608218618618618208208a0861820820, [w113c42,w113c24,w113c39,w113c8,w113c2,w113c3,w113c4,w113c5,w113c6]⟩,
  ⟨3247203, budget113v61, [w113c17,w113c4,w113c8,w113c2,w113c3,w113c24,w113c6,w113c39]⟩,
  ⟨3247203, budget113v64, [w113c17,w113c5,w113c8,w113c2,w113c3,w113c24,w113c6,w113c39]⟩,
  ⟨5412005, budget113v61, [w113c18,w113c4,w113c8,w113c2,w113c3,w113c24,w113c5,w113c39]⟩,
  ⟨5412005, budget113v63, [w113c18,w113c6,w113c8,w113c2,w113c3,w113c24,w113c5,w113c39]⟩,
  ⟨9741609, budget113v61, [w113c43,w113c4,w113c8,w113c2,w113c3,w113c24,w113c5,w113c6]⟩,
  ⟨9741609, budget113v62, [w113c43,w113c39,w113c8,w113c2,w113c3,w113c24,w113c5,w113c6]⟩,
  ⟨6494406, budget113v64, [w113c19,w113c5,w113c8,w113c2,w113c3,w113c24,w113c4,w113c39]⟩,
  ⟨6494406, budget113v63, [w113c19,w113c6,w113c8,w113c2,w113c3,w113c24,w113c4,w113c39]⟩,
  ⟨10824010, budget113v64, [w113c47,w113c5,w113c8,w113c2,w113c3,w113c24,w113c4,w113c6]⟩,
  ⟨10824010, budget113v62, [w113c47,w113c39,w113c8,w113c2,w113c3,w113c24,w113c4,w113c6]⟩,
  ⟨12988812, budget113v63, [w113c44,w113c6,w113c8,w113c2,w113c3,w113c24,w113c4,w113c5]⟩,
  ⟨12988812, budget113v62, [w113c44,w113c39,w113c8,w113c2,w113c3,w113c24,w113c4,w113c5]⟩,
  ⟨507375, budget113v59, [w113c32,w113c8,w113c2,w113c3,w113c4,w113c5,w113c6,w113c39]⟩,
  ⟨15153614, budget113v61, w113c21 :: wires113Tail15⟩,
  ⟨14071213, budget113v64, w113c22 :: wires113Tail21⟩,
  ⟨11906411, budget113v63, w113c23 :: wires113Tail22⟩,
  ⟨7576807, budget113v62, w113c45 :: wires113Tail9⟩,
  ⟨495, budget113v65, [w113c0,w113c1,w113c2,w113c3,w113c24,w113c4,w113c5,w113c6,w113c39]⟩,
  ⟨15375, budget113v65, [w113c7,w113c1,w113c8,w113c3,w113c24,w113c4,w113c5,w113c6,w113c39]⟩,
  ⟨491535, budget113v65, [w113c9,w113c1,w113c8,w113c2,w113c24,w113c4,w113c5,w113c6,w113c39]⟩,
  ⟨1, 0x228a2821860861821861861861861861860821861860820, w113c49 :: wires113Tail15⟩,
  ⟨1082415, budget113v66, w113c10 :: wires113Tail15⟩,
  ⟨1082415, budget113v65, [w113c10,w113c1,w113c8,w113c2,w113c3,w113c24,w113c5,w113c6,w113c39]⟩,
  ⟨1082415, budget113v67, [w113c10,w113c4,w113c8,w113c2,w113c3,w113c24,w113c5,w113c6,w113c39]⟩,
  ⟨2, 0x228a2860820861821860820821861861861821821860820, w113c50 :: wires113Tail21⟩,
  ⟨2164815, budget113v66, w113c11 :: wires113Tail21⟩,
  ⟨2164815, budget113v65, [w113c11,w113c1,w113c8,w113c2,w113c3,w113c24,w113c4,w113c6,w113c39]⟩,
  ⟨2164815, budget113v68, [w113c11,w113c5,w113c8,w113c2,w113c3,w113c24,w113c4,w113c6,w113c39]⟩,
  ⟨4, 0x228a2821861820821860861860820861861821860860820, w113c51 :: wires113Tail22⟩,
  ⟨4329615, budget113v66, w113c12 :: wires113Tail22⟩,
  ⟨4329615, budget113v65, [w113c12,w113c1,w113c8,w113c2,w113c3,w113c24,w113c4,w113c5,w113c39]⟩,
  ⟨4329615, budget113v69, [w113c12,w113c6,w113c8,w113c2,w113c3,w113c24,w113c4,w113c5,w113c39]⟩,
  ⟨8, 0x228a2821860861860820861861861820821821861820820, w113c52 :: wires113Tail9⟩,
  ⟨8659215, budget113v66, w113c40 :: wires113Tail9⟩,
  ⟨8659215, budget113v65, [w113c40,w113c1,w113c8,w113c2,w113c3,w113c24,w113c4,w113c5,w113c6]⟩,
  ⟨8659215, budget113v70, [w113c40,w113c39,w113c8,w113c2,w113c3,w113c24,w113c4,w113c5,w113c6]⟩,
  ⟨1082849, budget113v66, [w113c27,w113c1,w113c2,w113c3,w113c24,w113c5,w113c6,w113c39]⟩,
  ⟨1082849, budget113v67, [w113c27,w113c4,w113c1,w113c2,w113c3,w113c24,w113c5,w113c6,w113c39]⟩,
  ⟨2165218, budget113v66, [w113c13,w113c1,w113c2,w113c3,w113c24,w113c4,w113c6,w113c39]⟩,
  ⟨2165218, budget113v68, [w113c13,w113c5,w113c1,w113c2,w113c3,w113c24,w113c4,w113c6,w113c39]⟩,
  ⟨4329956, budget113v66, [w113c14,w113c1,w113c2,w113c3,w113c24,w113c4,w113c5,w113c39]⟩,
  ⟨4329956, budget113v69, [w113c14,w113c6,w113c1,w113c2,w113c3,w113c24,w113c4,w113c5,w113c39]⟩,
  ⟨8659432, budget113v66, [w113c48,w113c1,w113c2,w113c3,w113c24,w113c4,w113c5,w113c6]⟩,
  ⟨8659432, budget113v70, [w113c48,w113c39,w113c1,w113c2,w113c3,w113c24,w113c4,w113c5,w113c6]⟩,
  ⟨1096737, budget113v66, [w113c29,w113c1,w113c8,w113c3,w113c24,w113c5,w113c6,w113c39]⟩,
  ⟨1096737, budget113v67, [w113c29,w113c4,w113c1,w113c8,w113c3,w113c24,w113c5,w113c6,w113c39]⟩,
  ⟨2178114, budget113v66, [w113c15,w113c1,w113c8,w113c3,w113c24,w113c4,w113c6,w113c39]⟩,
  ⟨2178114, budget113v68, [w113c15,w113c5,w113c1,w113c8,w113c3,w113c24,w113c4,w113c6,w113c39]⟩,
  ⟨4340868, budget113v66, [w113c33,w113c1,w113c8,w113c3,w113c24,w113c4,w113c5,w113c39]⟩,
  ⟨4340868, budget113v69, [w113c33,w113c6,w113c1,w113c8,w113c3,w113c24,w113c4,w113c5,w113c39]⟩,
  ⟨8666376, budget113v66, [w113c41,w113c1,w113c8,w113c3,w113c24,w113c4,w113c5,w113c6]⟩,
  ⟨8666376, budget113v70, [w113c41,w113c39,w113c1,w113c8,w113c3,w113c24,w113c4,w113c5,w113c6]⟩,
  ⟨1541153, budget113v66, w113c35 :: wires113Tail13⟩,
  ⟨1541153, budget113v67, [w113c35,w113c4,w113c1,w113c8,w113c2,w113c24,w113c5,w113c6,w113c39]⟩,
  ⟨2590786, budget113v66, w113c36 :: wires113Tail19⟩,
  ⟨2590786, budget113v68, [w113c36,w113c5,w113c1,w113c8,w113c2,w113c24,w113c4,w113c6,w113c39]⟩,
  ⟨4690052, budget113v66, w113c16 :: wires113Tail20⟩,
  ⟨4690052, budget113v69, [w113c16,w113c6,w113c1,w113c8,w113c2,w113c24,w113c4,w113c5,w113c39]⟩,
  ⟨8888584, budget113v66, w113c46 :: wires113Tail7⟩,
  ⟨8888584, budget113v70, [w113c46,w113c39,w113c1,w113c8,w113c2,w113c24,w113c4,w113c5,w113c6]⟩,
  ⟨1048576, budget113v41, w113c37 :: wires113Tail14⟩,
  ⟨1048576, budget113v71, [w113c37,w113c4,w113c1,w113c8,w113c2,w113c3,w113c5,w113c6,w113c39]⟩,
  ⟨15762465, budget113v66, w113c38 :: wires113Tail14⟩,
  ⟨15762465, budget113v71, [w113c38,w113c24,w113c1,w113c8,w113c2,w113c3,w113c5,w113c6,w113c39]⟩,
  ⟨15762465, budget113v67, [w113c38,w113c4,w113c1,w113c8,w113c2,w113c3,w113c5,w113c6,w113c39]⟩,
  ⟨2097152, 0x21861820821861861860820821861861860860821860820, w113c53 :: wires113Tail17⟩,
  ⟨15796290, budget113v66, w113c30 :: wires113Tail17⟩,
  ⟨15796290, budget113v71, [w113c30,w113c24,w113c1,w113c8,w113c2,w113c3,w113c4,w113c6,w113c39]⟩,
  ⟨15796290, budget113v68, [w113c30,w113c5,w113c1,w113c8,w113c2,w113c3,w113c4,w113c6,w113c39]⟩,
  ⟨15796290, 0x21861820821861861860820821861861860860821860820, [w113c30,w113c24,w113c5,w113c1,w113c8,w113c2,w113c3,w113c4,w113c6,w113c39]⟩,
  ⟨4194304, 0x21861861860820861860861860820861860860860860820, w113c54 :: wires113Tail18⟩,
  ⟨15863940, budget113v66, w113c31 :: wires113Tail18⟩,
  ⟨15863940, budget113v71, [w113c31,w113c24,w113c1,w113c8,w113c2,w113c3,w113c4,w113c5,w113c39]⟩,
  ⟨15863940, budget113v69, [w113c31,w113c6,w113c1,w113c8,w113c2,w113c3,w113c4,w113c5,w113c39]⟩,
  ⟨15863940, 0x21861861860820861860861860820861860860860860820, [w113c31,w113c24,w113c6,w113c1,w113c8,w113c2,w113c3,w113c4,w113c5,w113c39]⟩,
  ⟨8388608, 0x21861861861861820820861861861820820860861820820, w113c55 :: wires113Tail8⟩,
  ⟨15999240, budget113v66, w113c42 :: wires113Tail8⟩,
  ⟨15999240, budget113v71, [w113c42,w113c24,w113c1,w113c8,w113c2,w113c3,w113c4,w113c5,w113c6]⟩,
  ⟨15999240, budget113v70, [w113c42,w113c39,w113c1,w113c8,w113c2,w113c3,w113c4,w113c5,w113c6]⟩,
  ⟨15999240, 0x21861861861861820820861861861820820860861820820, [w113c42,w113c24,w113c39,w113c1,w113c8,w113c2,w113c3,w113c4,w113c5,w113c6]⟩,
  ⟨3247203, 0x228a2820821861861860820821861861860861821860820, [w113c17,w113c4,w113c5,w113c1,w113c8,w113c2,w113c3,w113c24,w113c6,w113c39]⟩,
  ⟨5412005, 0x228a2861860820861860861860820861860861860860820, [w113c18,w113c4,w113c6,w113c1,w113c8,w113c2,w113c3,w113c24,w113c5,w113c39]⟩,
  ⟨9741609, 0x228a2861861861820820861861861820820861861820820, [w113c43,w113c4,w113c39,w113c1,w113c8,w113c2,w113c3,w113c24,w113c5,w113c6]⟩,
  ⟨6494406, 0x228a2820820820861861820820820861861861820860820, [w113c19,w113c5,w113c6,w113c1,w113c8,w113c2,w113c3,w113c24,w113c4,w113c39]⟩,
  ⟨10824010, 0x228a2820821861820821820821861820821861821820820, [w113c47,w113c5,w113c39,w113c1,w113c8,w113c2,w113c3,w113c24,w113c4,w113c6]⟩,
  ⟨12988812, 0x228a2861860820820821861860820820821861860820820, [w113c44,w113c6,w113c39,w113c1,w113c8,w113c2,w113c3,w113c24,w113c4,w113c5]⟩,
  ⟨16236000, budget113v65, [w113c20,w113c8,w113c2,w113c3,w113c24,w113c4,w113c5,w113c6,w113c39]⟩,
  ⟨507375, budget113v71, [w113c32,w113c1,w113c8,w113c2,w113c3,w113c4,w113c5,w113c6,w113c39]⟩,
  ⟨15153614, budget113v67, [w113c21,w113c1,w113c8,w113c2,w113c3,w113c24,w113c5,w113c6,w113c39]⟩,
  ⟨14071213, budget113v68, [w113c22,w113c1,w113c8,w113c2,w113c3,w113c24,w113c4,w113c6,w113c39]⟩,
  ⟨11906411, budget113v69, [w113c23,w113c1,w113c8,w113c2,w113c3,w113c24,w113c4,w113c5,w113c39]⟩,
  ⟨7576807, budget113v70, [w113c45,w113c1,w113c8,w113c2,w113c3,w113c24,w113c4,w113c5,w113c6]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verifiedStateEnumeration113 : subChildren113Computed = subChildren113 := by rfl

lemma subNongoal113 : rs_113.all (fun s => !isGoalW 15117537 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_0 : (subChildren113.take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_1 : ((subChildren113.drop 5).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_2 : ((subChildren113.drop 10).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_3 : ((subChildren113.drop 15).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_4 : ((subChildren113.drop 20).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_5 : ((subChildren113.drop 25).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_6 : ((subChildren113.drop 30).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_7 : ((subChildren113.drop 35).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_8 : ((subChildren113.drop 40).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_9 : ((subChildren113.drop 45).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_10 : ((subChildren113.drop 50).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_11 : ((subChildren113.drop 55).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_12 : ((subChildren113.drop 60).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_13 : ((subChildren113.drop 65).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_14 : ((subChildren113.drop 70).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_15 : ((subChildren113.drop 75).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_16 : ((subChildren113.drop 80).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_17 : ((subChildren113.drop 85).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_18 : ((subChildren113.drop 90).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_19 : ((subChildren113.drop 95).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_20 : ((subChildren113.drop 100).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_21 : ((subChildren113.drop 105).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_22 : ((subChildren113.drop 110).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_23 : ((subChildren113.drop 115).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_24 : ((subChildren113.drop 120).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_25 : ((subChildren113.drop 125).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_26 : ((subChildren113.drop 130).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_27 : ((subChildren113.drop 135).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_28 : ((subChildren113.drop 140).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_29 : ((subChildren113.drop 145).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_30 : ((subChildren113.drop 150).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_31 : ((subChildren113.drop 155).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_32 : ((subChildren113.drop 160).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_33 : ((subChildren113.drop 165).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_34 : ((subChildren113.drop 170).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_35 : ((subChildren113.drop 175).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_36 : ((subChildren113.drop 180).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_37 : ((subChildren113.drop 185).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_38 : ((subChildren113.drop 190).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_39 : ((subChildren113.drop 195).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_40 : ((subChildren113.drop 200).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_41 : ((subChildren113.drop 205).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_42 : ((subChildren113.drop 210).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_43 : ((subChildren113.drop 215).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_44 : ((subChildren113.drop 220).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_45 : ((subChildren113.drop 225).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_46 : ((subChildren113.drop 230).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_47 : ((subChildren113.drop 235).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_48 : ((subChildren113.drop 240).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_49 : ((subChildren113.drop 245).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_50 : ((subChildren113.drop 250).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_51 : ((subChildren113.drop 255).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_52 : ((subChildren113.drop 260).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_53 : ((subChildren113.drop 265).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_54 : ((subChildren113.drop 270).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_55 : ((subChildren113.drop 275).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_56 : ((subChildren113.drop 280).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_57 : ((subChildren113.drop 285).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_58 : ((subChildren113.drop 290).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_59 : ((subChildren113.drop 295).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_60 : ((subChildren113.drop 300).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_61 : ((subChildren113.drop 305).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_62 : ((subChildren113.drop 310).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_63 : ((subChildren113.drop 315).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_64 : ((subChildren113.drop 320).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_65 : ((subChildren113.drop 325).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_66 : ((subChildren113.drop 330).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_67 : ((subChildren113.drop 335).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_68 : ((subChildren113.drop 340).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_69 : ((subChildren113.drop 345).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_70 : ((subChildren113.drop 350).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_71 : ((subChildren113.drop 355).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_72 : ((subChildren113.drop 360).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_73 : ((subChildren113.drop 365).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_74 : ((subChildren113.drop 370).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_75 : ((subChildren113.drop 375).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_76 : ((subChildren113.drop 380).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_77 : ((subChildren113.drop 385).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_78 : ((subChildren113.drop 390).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_79 : ((subChildren113.drop 395).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_80 : ((subChildren113.drop 400).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_81 : ((subChildren113.drop 405).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_82 : ((subChildren113.drop 410).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_83 : ((subChildren113.drop 415).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_84 : ((subChildren113.drop 420).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_85 : ((subChildren113.drop 425).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_86 : ((subChildren113.drop 430).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_87 : ((subChildren113.drop 435).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_88 : ((subChildren113.drop 440).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_89 : ((subChildren113.drop 445).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_90 : ((subChildren113.drop 450).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_91 : ((subChildren113.drop 455).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_92 : ((subChildren113.drop 460).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_93 : ((subChildren113.drop 465).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_94 : ((subChildren113.drop 470).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_95 : ((subChildren113.drop 475).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_96 : ((subChildren113.drop 480).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_97 : ((subChildren113.drop 485).take 5).all (fn_113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check113_98 : (subChildren113.drop 490).all (fn_113 9) = true := by decide +kernel
lemma tail113_97 : (subChildren113.drop 485).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 485 5 check113_97 check113_98
lemma tail113_96 : (subChildren113.drop 480).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 480 5 check113_96 tail113_97
lemma tail113_95 : (subChildren113.drop 475).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 475 5 check113_95 tail113_96
lemma tail113_94 : (subChildren113.drop 470).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 470 5 check113_94 tail113_95
lemma tail113_93 : (subChildren113.drop 465).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 465 5 check113_93 tail113_94
lemma tail113_92 : (subChildren113.drop 460).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 460 5 check113_92 tail113_93
lemma tail113_91 : (subChildren113.drop 455).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 455 5 check113_91 tail113_92
lemma tail113_90 : (subChildren113.drop 450).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 450 5 check113_90 tail113_91
lemma tail113_89 : (subChildren113.drop 445).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 445 5 check113_89 tail113_90
lemma tail113_88 : (subChildren113.drop 440).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 440 5 check113_88 tail113_89
lemma tail113_87 : (subChildren113.drop 435).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 435 5 check113_87 tail113_88
lemma tail113_86 : (subChildren113.drop 430).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 430 5 check113_86 tail113_87
lemma tail113_85 : (subChildren113.drop 425).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 425 5 check113_85 tail113_86
lemma tail113_84 : (subChildren113.drop 420).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 420 5 check113_84 tail113_85
lemma tail113_83 : (subChildren113.drop 415).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 415 5 check113_83 tail113_84
lemma tail113_82 : (subChildren113.drop 410).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 410 5 check113_82 tail113_83
lemma tail113_81 : (subChildren113.drop 405).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 405 5 check113_81 tail113_82
lemma tail113_80 : (subChildren113.drop 400).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 400 5 check113_80 tail113_81
lemma tail113_79 : (subChildren113.drop 395).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 395 5 check113_79 tail113_80
lemma tail113_78 : (subChildren113.drop 390).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 390 5 check113_78 tail113_79
lemma tail113_77 : (subChildren113.drop 385).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 385 5 check113_77 tail113_78
lemma tail113_76 : (subChildren113.drop 380).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 380 5 check113_76 tail113_77
lemma tail113_75 : (subChildren113.drop 375).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 375 5 check113_75 tail113_76
lemma tail113_74 : (subChildren113.drop 370).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 370 5 check113_74 tail113_75
lemma tail113_73 : (subChildren113.drop 365).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 365 5 check113_73 tail113_74
lemma tail113_72 : (subChildren113.drop 360).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 360 5 check113_72 tail113_73
lemma tail113_71 : (subChildren113.drop 355).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 355 5 check113_71 tail113_72
lemma tail113_70 : (subChildren113.drop 350).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 350 5 check113_70 tail113_71
lemma tail113_69 : (subChildren113.drop 345).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 345 5 check113_69 tail113_70
lemma tail113_68 : (subChildren113.drop 340).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 340 5 check113_68 tail113_69
lemma tail113_67 : (subChildren113.drop 335).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 335 5 check113_67 tail113_68
lemma tail113_66 : (subChildren113.drop 330).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 330 5 check113_66 tail113_67
lemma tail113_65 : (subChildren113.drop 325).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 325 5 check113_65 tail113_66
lemma tail113_64 : (subChildren113.drop 320).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 320 5 check113_64 tail113_65
lemma tail113_63 : (subChildren113.drop 315).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 315 5 check113_63 tail113_64
lemma tail113_62 : (subChildren113.drop 310).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 310 5 check113_62 tail113_63
lemma tail113_61 : (subChildren113.drop 305).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 305 5 check113_61 tail113_62
lemma tail113_60 : (subChildren113.drop 300).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 300 5 check113_60 tail113_61
lemma tail113_59 : (subChildren113.drop 295).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 295 5 check113_59 tail113_60
lemma tail113_58 : (subChildren113.drop 290).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 290 5 check113_58 tail113_59
lemma tail113_57 : (subChildren113.drop 285).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 285 5 check113_57 tail113_58
lemma tail113_56 : (subChildren113.drop 280).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 280 5 check113_56 tail113_57
lemma tail113_55 : (subChildren113.drop 275).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 275 5 check113_55 tail113_56
lemma tail113_54 : (subChildren113.drop 270).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 270 5 check113_54 tail113_55
lemma tail113_53 : (subChildren113.drop 265).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 265 5 check113_53 tail113_54
lemma tail113_52 : (subChildren113.drop 260).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 260 5 check113_52 tail113_53
lemma tail113_51 : (subChildren113.drop 255).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 255 5 check113_51 tail113_52
lemma tail113_50 : (subChildren113.drop 250).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 250 5 check113_50 tail113_51
lemma tail113_49 : (subChildren113.drop 245).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 245 5 check113_49 tail113_50
lemma tail113_48 : (subChildren113.drop 240).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 240 5 check113_48 tail113_49
lemma tail113_47 : (subChildren113.drop 235).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 235 5 check113_47 tail113_48
lemma tail113_46 : (subChildren113.drop 230).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 230 5 check113_46 tail113_47
lemma tail113_45 : (subChildren113.drop 225).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 225 5 check113_45 tail113_46
lemma tail113_44 : (subChildren113.drop 220).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 220 5 check113_44 tail113_45
lemma tail113_43 : (subChildren113.drop 215).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 215 5 check113_43 tail113_44
lemma tail113_42 : (subChildren113.drop 210).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 210 5 check113_42 tail113_43
lemma tail113_41 : (subChildren113.drop 205).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 205 5 check113_41 tail113_42
lemma tail113_40 : (subChildren113.drop 200).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 200 5 check113_40 tail113_41
lemma tail113_39 : (subChildren113.drop 195).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 195 5 check113_39 tail113_40
lemma tail113_38 : (subChildren113.drop 190).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 190 5 check113_38 tail113_39
lemma tail113_37 : (subChildren113.drop 185).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 185 5 check113_37 tail113_38
lemma tail113_36 : (subChildren113.drop 180).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 180 5 check113_36 tail113_37
lemma tail113_35 : (subChildren113.drop 175).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 175 5 check113_35 tail113_36
lemma tail113_34 : (subChildren113.drop 170).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 170 5 check113_34 tail113_35
lemma tail113_33 : (subChildren113.drop 165).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 165 5 check113_33 tail113_34
lemma tail113_32 : (subChildren113.drop 160).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 160 5 check113_32 tail113_33
lemma tail113_31 : (subChildren113.drop 155).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 155 5 check113_31 tail113_32
lemma tail113_30 : (subChildren113.drop 150).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 150 5 check113_30 tail113_31
lemma tail113_29 : (subChildren113.drop 145).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 145 5 check113_29 tail113_30
lemma tail113_28 : (subChildren113.drop 140).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 140 5 check113_28 tail113_29
lemma tail113_27 : (subChildren113.drop 135).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 135 5 check113_27 tail113_28
lemma tail113_26 : (subChildren113.drop 130).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 130 5 check113_26 tail113_27
lemma tail113_25 : (subChildren113.drop 125).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 125 5 check113_25 tail113_26
lemma tail113_24 : (subChildren113.drop 120).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 120 5 check113_24 tail113_25
lemma tail113_23 : (subChildren113.drop 115).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 115 5 check113_23 tail113_24
lemma tail113_22 : (subChildren113.drop 110).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 110 5 check113_22 tail113_23
lemma tail113_21 : (subChildren113.drop 105).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 105 5 check113_21 tail113_22
lemma tail113_20 : (subChildren113.drop 100).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 100 5 check113_20 tail113_21
lemma tail113_19 : (subChildren113.drop 95).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 95 5 check113_19 tail113_20
lemma tail113_18 : (subChildren113.drop 90).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 90 5 check113_18 tail113_19
lemma tail113_17 : (subChildren113.drop 85).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 85 5 check113_17 tail113_18
lemma tail113_16 : (subChildren113.drop 80).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 80 5 check113_16 tail113_17
lemma tail113_15 : (subChildren113.drop 75).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 75 5 check113_15 tail113_16
lemma tail113_14 : (subChildren113.drop 70).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 70 5 check113_14 tail113_15
lemma tail113_13 : (subChildren113.drop 65).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 65 5 check113_13 tail113_14
lemma tail113_12 : (subChildren113.drop 60).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 60 5 check113_12 tail113_13
lemma tail113_11 : (subChildren113.drop 55).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 55 5 check113_11 tail113_12
lemma tail113_10 : (subChildren113.drop 50).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 50 5 check113_10 tail113_11
lemma tail113_9 : (subChildren113.drop 45).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 45 5 check113_9 tail113_10
lemma tail113_8 : (subChildren113.drop 40).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 40 5 check113_8 tail113_9
lemma tail113_7 : (subChildren113.drop 35).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 35 5 check113_7 tail113_8
lemma tail113_6 : (subChildren113.drop 30).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 30 5 check113_6 tail113_7
lemma tail113_5 : (subChildren113.drop 25).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 25 5 check113_5 tail113_6
lemma tail113_4 : (subChildren113.drop 20).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 20 5 check113_4 tail113_5
lemma tail113_3 : (subChildren113.drop 15).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 15 5 check113_3 tail113_4
lemma tail113_2 : (subChildren113.drop 10).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 10 5 check113_2 tail113_3
lemma tail113_1 : (subChildren113.drop 5).all (fn_113 9) = true :=
  all_next subChildren113 (fn_113 9) 5 5 check113_1 tail113_2
lemma childrenRefute113 : subChildren113.all (fn_113 9) = true :=
  all_first subChildren113 (fn_113 9) 5 check113_0 tail113_1
lemma ok_113 : rs_113.all (fn_113 10) = true :=
  expand_refute 16236015 15117537 1118478 0x7ffffffffffffffffffffff 49818267741164133046315789073076717588113932098920908832 7 rs_113 subNongoal113 (Eq.mpr (congrArg (fun l : List St => l.all (fn_113 9) = true) verifiedStateEnumeration113) childrenRefute113)
lemma sub_113 : SubRefute 16236015 10 :=
  combine113 (ball_cons sub_97 (ball_cons sub_98 (ball_cons sub_99 (ball_cons sub_84 (ball_cons sub_85 (ball_cons sub_86 (ball_cons sub_93 (ball_cons sub_100 (ball_cons sub_55 (ball_cons sub_63 (ball_cons sub_64 (ball_cons sub_65 (ball_cons sub_66 (ball_cons sub_67 (ball_cons sub_68 (ball_cons sub_69 (ball_cons sub_70 (ball_cons sub_71 (ball_cons sub_9 (ball_cons sub_14 (ball_cons sub_15 (ball_cons sub_16 (ball_cons sub_17 (ball_cons sub_19 (ball_cons sub_20 (ball_cons sub_21 (ball_cons sub_22 (ball_cons sub_23 (ball_cons sub_49 (ball_cons sub_56 (ball_cons sub_57 (ball_nil)))))))))))))))))))))))))))))))) ok_113
def inpw_114 : List W := [⟨23,0x3ff,0x1c0701c0701c0701c0701c07,0x3f8,0x1c0701c0701c0701c0701ff8,98103665795593323549657034847404064378871330147206692864,0,98103665795593323549657034847404064378871330147206692864⟩,⟨736,0xfffffffc00,0x200802008020080200802008,0xfdff7fdc00,0x20080200802008fdff7fdc08,99612216003716572894701550378236473743482071554648702976,0,99612216003716572894701550378236473743482071554648702976⟩,⟨23552,0xfffff0000000000,0xc0300c0300c0300c0300c030,0xf3fcf0000000000,0xc0300c030f3fcf0c0300c030,1532869776651547097029421740879869542679062845767815168,0,1532869776651547097029421740879869542679062845767815168⟩,⟨753664,0xfffff000000000000000,0x300c0300c0300c0300c0300c0,0xcff3f000000000000000,0x300c0cff3f300c0300c0300c0,24319388695083112936354856588025238278864966296535104,0,24319388695083112936354856588025238278864966296535104⟩,⟨24117248,0xfffff00000000000000000000,0xc0300c0300c0300c0300c0300,0x3fcff00000000000000000000,0x3fcffc0300c0300c0300c0300,5444517875805617816326911324895104204800,0,5444517875805617816326911324895104204800⟩,⟨1082401,0x3ff003ff00000fffff,0x4010040100401004010040100,0x2ff002ff00000bfeff,0x40100402ff402ff40100bfeff,5444517870814243577928258056501835333632,0,5444517870814243577928258056501835333632⟩,⟨2164802,0x3ff00000ffc00003ff00000,0x1044110441104411044110441,0x3be00000ef800003be00000,0x107be10441ef841107be10441,99636529543527962104251285807643967662697956852570783744,0,99636529543527962104251285807643967662697956852570783744⟩,⟨4329604,0xffc00ffc0000000ffc0000000,0x481204812048120481204812,0xfb400fb40000000fb40000000,0xfb412fb41204812fb41204812,5938799950094718689412676595147976650058247438336,0,5938799950094718689412676595147976650058247438336⟩,⟨17318416,0x0,0xab2acab2acab2acab2acab2ac,0x0,0xab2acab2acab2acab2acab2ac,348535564640472993920768892754929108647937,0,348535564640472993920768892754929108647937⟩]
abbrev fn_114 (k : ℕ) (s : St) : Bool := !noptF 24895223 6458593 18436630 0xfffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 k s.ls s.pz s.ws
abbrev rs_114 : List St := (inpw_114.sublists.filter (okRoot 0xfffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881489313242105229964282077859596203993342281760 8)).map (fun l => ⟨0, Nat.sub 3487278741881489313242105229964282077859596203993342281760 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_114 : checkNode 24895223 6458593 18436630 0xfffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881489313242105229964282077859596203993342281760 8 [(7576807,8),(24141559,8),(24871671,8),(24894487,8),(7347431,7),(7569639,7),(7576583,7),(24140823,7),(24870935,7),(24894464,7),(7347207,6),(7569415,6),(7576576,6),(24118007,6),(20565619,6),(22730421,6),(23812822,6),(777975,6),(3244131,5),(3247107,5),(5248165,5),(5411845,5),(744128,5),(7340263,5),(19923571,5),(19942419,5),(20546144,5),(20564992,5),(22020789,5),(22042272,5),(22708245,5),(22729728,5)] inpw_114 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_114 : (rs_114).all (fn_114 8) = true := by decide +kernel
lemma sub_114 : SubRefute 24895223 8 :=
  prove_submat chk_114 (ball_cons sub_84 (ball_cons sub_101 (ball_cons sub_102 (ball_cons sub_103 (ball_cons sub_63 (ball_cons sub_64 (ball_cons sub_65 (ball_cons sub_73 (ball_cons sub_74 (ball_cons sub_75 (ball_cons sub_14 (ball_cons sub_15 (ball_cons sub_16 (ball_cons sub_72 (ball_cons sub_87 (ball_cons sub_88 (ball_cons sub_89 (ball_cons sub_94 (ball_cons sub_0 (ball_cons sub_1 (ball_cons sub_2 (ball_cons sub_3 (ball_cons sub_10 (ball_cons sub_13 (ball_cons sub_25 (ball_cons sub_26 (ball_cons sub_27 (ball_cons sub_28 (ball_cons sub_29 (ball_cons sub_30 (ball_cons sub_31 (ball_cons sub_32 (ball_nil))))))))))))))))))))))))))))))))) ok_114
lemma sub_115 : SubRefute 29224827 8 :=
  subRefute_perm (M := 29224827) (M' := 24895223) (k := 8) (k' := 8)
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (permIndex [0, 1, 3, 2, 4, 10, 11, 13, 12, 14, 5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_114
lemma sub_116 : SubRefute 31389629 8 :=
  subRefute_perm (M := 31389629) (M' := 24895223) (k := 8) (k' := 8)
    (permIndex [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24])
    (permIndex [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_114
def inpw_117 : List W := [⟨30,0x0,0xf01e03c0780f01e03c0780f,0x0,0xf01e03c0780f01e03c0780f,5151088153233402544448990089280,0,5151088153233402544448990089280⟩,⟨960,0x3fffff,0x300600c0180300600c018030,0x3e7fcf,0x300600c0180300600c3e7fcf,1237940113072638044714041344,0,1237940113072638044714041344⟩,⟨30720,0xfffffc00000,0xc0180300600c0180300600c0,0xe7fcfc00000,0xc0180300600c0e7fcfc600c0,79228162515417263496197308416,0,79228162515417263496197308416⟩,⟨983040,0x3fffff00000000000,0x300600c0180300600c0180300,0x27fcff00000000000,0x300600c027fcff600c0180300,5070602400912935620454041780224,0,5070602400912935620454041780224⟩,⟨31457280,0x7fffffffc0000000000000000,0x4008010020040080100200400,0x3ff7feffc0000000000000000,0x3ff7feffe0040080100200400,19649841893132791688728641,0,19649841893132791688728641⟩,⟨2164802,0x1ffc00000001ffc007ff,0x1012024048090120240480901,0x1bf800000001bf8006fe,0x101203bf880901203bf880efe,1329233066406659598935247114962206720,0,1329233066406659598935247114962206720⟩,⟨4329604,0xffe000007ff000003ff800,0x420841082104208410821042,0xf7a000007bd000003de800,0x42f7a108217bd08410bde842,20769266662604056233363236171284480,0,20769266662604056233363236171284480⟩,⟨8659208,0x7ff000003ff800ffe00000000,0x140280500a0140280500a014,0x7eb000003f5800fd600000000,0x7eb028053f5814fd60500a014,324519791603188378646300565176320,0,324519791603188378646300565176320⟩,⟨17318416,0x0,0x6a8d51aa3546a8d51aa3546a8,0x0,0x6a8d51aa3546a8d51aa3546a8,1350321701772713685102624399572340737,0,1350321701772713685102624399572340737⟩]
abbrev fn_117 (k : ℕ) (s : St) : Bool := !noptF 32472030 15083712 17388318 0x7ffffffffffffffffffffffff 43210459291547741392174553324668979232 k s.ls s.pz s.ws
abbrev rs_117 : List St := (inpw_117.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 43210459291547741392174553324668979232 45911112997269475229185176964627306528 7)).map (fun l => ⟨0, Nat.sub 45911112997269475229185176964627306528 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_117 : checkNode 32472030 15083712 17388318 0x7ffffffffffffffffffffffff 43210459291547741392174553324668979232 45911112997269475229185176964627306528 7 [(473550,7),(1014720,7),(473536,6),(23812822,6),(28142426,6),(30307228,6),(31488990,6),(32441310,6),(32471070,6),(14798,5),(459214,5),(473102,5),(744128,5),(879424,5),(947072,5),(23812096,5),(28115776,5),(29389696,5),(6494406,5),(10824010,5),(12988812,5)] inpw_117 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117 : (rs_117).all (fn_117 7) = true := by decide +kernel
lemma sub_117 : SubRefute 32472030 7 :=
  prove_submat chk_117 (ball_cons sub_55 (ball_cons sub_62 (ball_cons sub_9 (ball_cons sub_89 (ball_cons sub_91 (ball_cons sub_92 (ball_cons sub_110 (ball_cons sub_111 (ball_cons sub_112 (ball_cons sub_6 (ball_cons sub_7 (ball_cons sub_8 (ball_cons sub_10 (ball_cons sub_11 (ball_cons sub_12 (ball_cons sub_33 (ball_cons sub_38 (ball_cons sub_39 (ball_cons sub_43 (ball_cons sub_44 (ball_cons sub_45 (ball_nil)))))))))))))))))))))) ok_117
def inpw_118 : List W := [⟨31,0x3ff,0x3c0f03c0f03c0f03c0f03c0f,0x3f0,0x3c0f03c0f03c0f03c0f03ff0,98103659858242916448346058989147173920644660506916814848,0,98103659858242916448346058989147173920644660506916814848⟩,⟨992,0xfffffffc00,0xc0300c0300c0300c0300c030,0xf3fcff3c00,0xc0300c0300c030f3fcff3c30,1532501388299685874696748911620010091519223914811097088,0,1532501388299685874696748911620010091519223914811097088⟩,⟨31744,0x3fffffff0000000000,0x300c0300c0300c0300c0300c0,0x33fcff3f0000000000,0x300c03033fcff3f300c0300c0,374235785309789527347672762316602807185762328510464,0,374235785309789527347672762316602807185762328510464⟩,⟨32505856,0xfffffffc00000000000000000,0xc0300c0300c0300c0300c0300,0x3fcff3fc00000000000000000,0x3fcff3ff00c0300c0300c0300,348449143732111588987408515616117461352448,0,348449143732111588987408515616117461352448⟩,⟨1049633,0x3ff00000fffff,0x4010040100401004010040100,0x2ff00000bfeff,0x4010040100402ff40100bfeff,348450472955036771502368501817190928875520,0,348450472955036771502368501817190928875520⟩,⟨2099266,0xffc00ffc00003ff00000,0x40100401004010040100401,0xff800ff800003fe00000,0x401ff801ff801007fe00401,99636529543527967547439928626121972606123952627595345920,0,99636529543527967547439928626121972606123952627595345920⟩,⟨4198532,0x3ff0000000000ffc0000000,0x1084210842108421084210842,0x3bd0000000000ef40000000,0x10bbd1084210842ef44210842,99612216095060430587330261770747872770530331457495240704,0,99612216095060430587330261770747872770530331457495240704⟩,⟨8397064,0xffc00003ff000000000000000,0x501405014050140501405014,0xfac00003eb000000000000000,0xfac14053eb050140501405014,24325324617888711621461390015846592556412712918188096,0,24325324617888711621461390015846592556412712918188096⟩,⟨16794128,0x0,0xaa2a8aa2a8aa2a8aa2a8aa2a8,0x0,0xaa2a8aa2a8aa2a8aa2a8aa2a8,1449902416636685161524592696560068913570775041,0,1449902416636685161524592696560068913570775041⟩]
abbrev fn_118 (k : ℕ) (s : St) : Bool := !noptF 32538623 14691553 17847070 0xfffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 k s.ls s.pz s.ws
abbrev rs_118 : List St := (inpw_118.sublists.filter (okRoot 0xfffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3586915277363817579333386486408662799350739458190121244768 9)).map (fun l => ⟨0, Nat.sub 3586915277363817579333386486408662799350739458190121244768 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_118 : checkNode 32538623 14691553 17847070 0xfffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3586915277363817579333386486408662799350739458190121244768 9 [(15744495,9),(24141559,8),(28340091,8),(30439357,8),(7347431,7),(11545963,7),(13645229,7),(24140823,7),(28312443,7),(30409661,7),(30438429,7),(30439328,7),(7347207,6),(11534699,6),(13631917,6),(13644813,6),(13645216,6),(15855,6),(24118007,6),(28339227,6),(31488990,6),(5248165,5),(9446697,5),(14798,5),(7340263,5),(11545611,5),(19923571,5),(19942419,5),(22020789,5),(22042272,5),(26240025,5),(26240800,5)] inpw_118 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_118 : (rs_118).all (fn_118 9) = true := by decide +kernel
lemma sub_118 : SubRefute 32538623 9 :=
  prove_submat chk_118 (ball_cons sub_97 (ball_cons sub_101 (ball_cons sub_104 (ball_cons sub_107 (ball_cons sub_63 (ball_cons sub_66 (ball_cons sub_69 (ball_cons sub_73 (ball_cons sub_76 (ball_cons sub_80 (ball_cons sub_81 (ball_cons sub_82 (ball_cons sub_14 (ball_cons sub_17 (ball_cons sub_21 (ball_cons sub_22 (ball_cons sub_23 (ball_cons sub_49 (ball_cons sub_72 (ball_cons sub_77 (ball_cons sub_110 (ball_cons sub_2 (ball_cons sub_4 (ball_cons sub_6 (ball_cons sub_13 (ball_cons sub_18 (ball_cons sub_25 (ball_cons sub_26 (ball_cons sub_29 (ball_cons sub_30 (ball_cons sub_34 (ball_cons sub_35 (ball_nil))))))))))))))))))))))))))))))))) ok_118
lemma sub_119 : SubRefute 33522687 9 :=
  subRefute_perm (M := 33522687) (M' := 32538623) (k := 9) (k' := 9)
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_118
lemma sub_120 : SubRefute 33553439 9 :=
  subRefute_perm (M := 33553439) (M' := 32538623) (k := 9) (k' := 9)
    (permIndex [0, 3, 1, 2, 4, 10, 13, 11, 12, 14, 15, 18, 16, 17, 19, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24])
    (permIndex [0, 2, 3, 1, 4, 15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 10, 12, 13, 11, 14, 20, 22, 23, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_118
def inpw_121 : List W := [⟨992,0xffffff,0x30303030303030303030303,0xfcfcfc,0x30303030303030303fcfcfc,92771448475031119390241579294819815589983293440,0,92771448475031119390241579294819815589983293440⟩,⟨31744,0xffffff000000,0xc0c0c0c0c0c0c0c0c0c0c0c,0xf3f3f3000000,0xc0c0c0c0c0cf3f3f30c0c0c,91366158522918927451875055636641448407322591232,0,91366158522918927451875055636641448407322591232⟩,⟨1015808,0xffffff000000000000,0x303030303030303030303030,0xcfcfcf000000000000,0x303030cfcfcf303030303030,1449548524304315300841097152501323944712732672,0,1449548524304315300841097152501323944712732672⟩,⟨32505856,0xffffff000000000000000000,0xc0c0c0c0c0c0c0c0c0c0c0c0,0x3f3f3f000000000000000000,0x3f3f3fc0c0c0c0c0c0c0c0c0,353978732189506236617850393293095910244416,0,353978732189506236617850393293095910244416⟩,⟨1082400,0xff0000ff0000ff,0x404040404040404040404040,0xbf0000bf0000bf,0x4040404040bf4040bf4040bf,1349997262447217772640178838169452608,0,1349997262447217772640178838169452608⟩,⟨2164800,0xff00000000ff0000ff00,0x101010101010101010101010,0xef00000000ef0000ef00,0x1010ef10101010ef1010ef10,1329557586198258138734668314639859712,0,1329557586198258138734668314639859712⟩,⟨4329600,0xff0000ff00000000ff0000,0x40404040404040404040404,0xfb0000fb00000000fb0000,0x4fb0404fb04040404fb0404,21098776590505605132823557742788608,0,21098776590505605132823557742788608⟩,⟨8659200,0xff0000ff0000ff0000000000,0x10101010101010101010101,0xfe0000fe0000fe0000000000,0xfe0101fe0101fe0101010101,80485752320502952929406226432,0,80485752320502952929406226432⟩,⟨17318400,0x0,0xaaaaaaaaaaaaaaaaaaaaaaaa,0x0,0xaaaaaaaaaaaaaaaaaaaaaaaa,285942816440321,0,285942816440321⟩]
abbrev fn_121 (k : ℕ) (s : St) : Bool := !noptF 33554400 15117536 18436864 0xffffffffffffffffffffffff 2969400152037390056032883469645781373269196277792 k s.ls s.pz s.ws
abbrev rs_121 : List St := (inpw_121.sublists.filter (okRoot 0xffffffffffffffffffffffff 2969400152037390056032883469645781373269196277792 3247781416290895373785966294925073091070332901472 8)).map (fun l => ⟨0, Nat.sub 3247781416290895373785966294925073091070332901472 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_121 : checkNode 33554400 15117536 18436864 0xffffffffffffffffffffffff 2969400152037390056032883469645781373269196277792 3247781416290895373785966294925073091070332901472 8 [(16236000,8),(1014720,7),(24894464,7),(29197152,7),(30439328,7),(473536,6),(7576576,6),(11895136,6),(13645216,6),(744128,5),(879424,5),(947072,5),(20546144,5),(20564992,5),(22042272,5),(22729728,5),(23812096,5),(26240800,5),(27034400,5),(28115776,5),(29389696,5),(32736,5),(1016800,5),(1047552,5),(32506848,5),(32537600,5),(33521664,5)] inpw_121 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_121 : (rs_121).all (fn_121 8) = true := by decide +kernel
lemma sub_121 : SubRefute 33554400 8 :=
  prove_submat chk_121 (ball_cons sub_100 (ball_cons sub_62 (ball_cons sub_75 (ball_cons sub_79 (ball_cons sub_82 (ball_cons sub_9 (ball_cons sub_16 (ball_cons sub_20 (ball_cons sub_23 (ball_cons sub_10 (ball_cons sub_11 (ball_cons sub_12 (ball_cons sub_27 (ball_cons sub_28 (ball_cons sub_30 (ball_cons sub_32 (ball_cons sub_33 (ball_cons sub_35 (ball_cons sub_37 (ball_cons sub_38 (ball_cons sub_39 (ball_cons sub_40 (ball_cons sub_41 (ball_cons sub_42 (ball_cons sub_46 (ball_cons sub_47 (ball_cons sub_48 (ball_nil)))))))))))))))))))))))))))) ok_121
def inpw_122 : List W := [⟨31,4095,334592865689309276145532241922225966038446095,4080,334592865689309276145532241922225966038450160,470520235630999143308379286680270097496518536831241004694477620389630175084544,0,470520235630999143308379286680270097496518536831241004694477620389630175084544⟩,⟨992,281474976706560,1070697170205789683665703174151123091323027504,278175636320256,1070697170205789683665703174151397967618961456,114845059210620692433154976933586564610891705797635706720266750335757058048,0,114845059210620692433154976933586564610891705797635706720266750335757058048⟩,⟨31744,19342813113552591818588160,4282788680823158734662812696604492365292110016,18435897333869539894493184,4282788680823158734680341678158678853262508224,7237033184317649777962871312056838612385591740608747691425481562267274186752,0,7237033184317649777962871312056838612385591740608747691425481562267274186752⟩,⟨1015808,1329227995765573059789972993485045760,17131154723292634938651250786417969461168440064,1079936884471809907184674029139132416,17131154724123280711829297540997344525961659136,463168357380623928375069358573570389618320438773846848014940675687999967592512,0,463168357380623928375069358573570389618320438773846848014940675687999967592512⟩,⟨32505856,91343852331852204391945386171863881668215439360,68524618893170539754605003145671877844673760256,22819233439678829082529946289088339669495578624,22819233440675993527719509551984675515449478144,6846944463013538347344177170277928556435652912624339412812583403520,0,6846944463013538347344177170277928556435652912624339412812583403520⟩,⟨1082401,79208819702303143556395565055,22841539631056846584868334381890625948224586752,59401779073448828781853670399,22841539631056846624463072826485139955536362495,470518440745589804968363995985187776856892906189881522879396892902911987679232,0,470518440745589804968363995985187776856892906189881522879396892902911987679232⟩,⟨2164802,5443188642739230504262303473281752104960,5732691098810165597960119078267471551458709761,5101577047822507124629724232101432131584,5732695858775618503743864075412462472570867969,463170124227690352263858182988353474111567063826765235529264943655295207342080,0,463170124227690352263858182988353474111567063826765235529264943655295207342080⟩,⟨4329604,22295300680984327451616216741656421948456960,1472208609032960815040341864457794250569162818,21935962501510587375472951709922765330972672,1493785233354997662339671551135983359282651202,7237033615782108744139720982799588541440822940493353884136004554269661331456,0,7237033615782108744139720982799588541440822940493353884136004554269661331456⟩,⟨8659208,91321551589311805241839361863419415468399656960,446123820919079034860709655896301288051261460,90875536685334702407935384516101127724964249600,90875645602276678608892116824679141269580103700,114872672935994521475988984011012329861898970754881304767930219411143655424,0,114872672935994521475988984011012329861898970754881304767930219411143655424⟩,⟨17318416,0,60851289173362380355000797064255495690192063144,0,60851289173362380355000797064255495690192063144,99636529634871814351032898469374387809440383621226561537,0,99636529634871814351032898469374387809440383621226561537⟩]
abbrev fn_122 (k : ℕ) (s : St) : Bool := !noptF 33554431 15117537 18436894 0xfffffffffffffffffffffffffffffffffffffff 15056647540191972585871325542717005414825201815570277787479944891949592984291360 k s.ls s.pz s.ws
def keepInputs : Finset ℕ := {31, 992, 31744, 32505856, 1082401, 2164802, 4329604, 8659208}
def skipInputs1 : Finset ℕ := {31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208}
def skipInputs2 : Finset ℕ := {31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208}
def swapInputs1 : Fin 25 → Fin 25 := permIndex [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24]
def swapInputs2 : Fin 25 → Fin 25 := permIndex [0, 3, 2, 1, 4, 15, 18, 17, 16, 19, 10, 13, 12, 11, 14, 5, 8, 7, 6, 9, 20, 23, 22, 21, 24]

def keepRoot122 (l : List W) : Bool :=
  decide ((l.map W.tt).toFinset ≠ skipInputs1 ∧ (l.map W.tt).toFinset ≠ skipInputs2)

abbrev rootLists122 : List (List W) := inpw_122.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 15056647540191972585871325542717005414825201815570277787479944891949592984291360 17879768953977967393483959167017520507028884325892349353651897260431018652211296 11)
abbrev goodRoots122 : List (List W) := rootLists122.filter keepRoot122
abbrev rs_122 : List St := goodRoots122.map (fun l => ⟨0, 17879768953977967393483959167017520507028884325892349353651897260431018652211296 - sumC l, l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_122 : checkNode 33554431 15117537 18436894 0xfffffffffffffffffffffffffffffffffffffff 15056647540191972585871325542717005414825201815570277787479944891949592984291360 17879768953977967393483959167017520507028884325892349353651897260431018652211296 11 [(16236015,11),(32538623,10),(33522687,10),(33553439,10),(15744495,9),(16220655,9),(16235535,9),(24895223,9),(29224827,9),(31389629,9),(33554400,9),(7576807,8),(11906411,8),(14071213,8),(507375,8),(16236000,8),(24141559,8),(24871671,8),(24894487,8),(28340091,8),(29197179,8),(29223963,8),(30439357,8),(31359933,8),(31388701,8),(32472030,8),(473550,7),(1014720,7),(7347431,7),(7569639,7),(7576583,7),(11545963,7),(30439328,7),(29197152,7),(24894464,7),(947072,5),(879424,5),(744128,5),(26240800,5),(20546144,5),(22729728,5),(23812096,5),(28115776,5),(29389696,5)] inpw_122 = true := by decide +kernel
lemma retain_perm {A A' : Finset ℕ} (p : Fin 25 → Fin 25)
    (hInv : ∀ i, p (p i) = i)
    (hM : permBits p CELL_FULL = CELL_FULL)
    (hTarget : permBits p (TARGET_FULL &&& CELL_FULL) = TARGET_FULL &&& CELL_FULL)
    (hAvail : A.image (permBits p) = A') (hSub : A ⊆ avM CELL_FULL)
    (h : ¬ build (bopM CELL_FULL) (uopM CELL_FULL) (TARGET_FULL &&& CELL_FULL) 11 A') :
    ¬ build (bopM CELL_FULL) (uopM CELL_FULL) (TARGET_FULL &&& CELL_FULL) 11 A := by
  have hc : InCells CELL_FULL := by
    intro i hi
    rw [testBit_CELL]
    have hn : ¬ i < NM := by simpa [NM] using Nat.not_lt_of_le hi
    simp [hn]
  have hs : ∀ x ∈ A, InCells x := by
    intro x hx
    have hh := hSub hx
    simp only [avM, Finset.mem_filter, List.mem_toFinset] at hh
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hh.1
    rw [Nat.and_comm]
    exact inCells_and hc
  intro hb
  have hp := permuteBuild p p hInv hc hs hb
  rw [hM, hTarget, hAvail] at hp
  exact h hp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma combine122 (hL : ∀ p ∈ ([(16236015,11),(32538623,10),(33522687,10),(33553439,10),(15744495,9),(16220655,9),(16235535,9),(24895223,9),(29224827,9),(31389629,9),(33554400,9),(7576807,8),(11906411,8),(14071213,8),(507375,8),(16236000,8),(24141559,8),(24871671,8),(24894487,8),(28340091,8),(29197179,8),(29223963,8),(30439357,8),(31359933,8),(31388701,8),(32472030,8),(473550,7),(1014720,7),(7347431,7),(7569639,7),(7576583,7),(11545963,7),(30439328,7),(29197152,7),(24894464,7),(947072,5),(879424,5),(744128,5),(26240800,5),(20546144,5),(22729728,5),(23812096,5),(28115776,5),(29389696,5)] : List (ℕ × ℕ)), SubRefute p.1 (p.2 - 1))
    (hAll : rs_122.all (fn_122 11) = true) : SubRefute CELL_FULL 11 := by
  have check (l : List W) (hm : l ∈ rootLists122)
      (hkept : (l.map W.tt).toFinset ≠ skipInputs1 ∧ (l.map W.tt).toFinset ≠ skipInputs2) :
      !noptF 33554431 15117537 18436894 0xfffffffffffffffffffffffffffffffffffffff 15056647540191972585871325542717005414825201815570277787479944891949592984291360 11 0 (17879768953977967393483959167017520507028884325892349353651897260431018652211296 - sumC l) l = true := by
    have hl : l ∈ goodRoots122 := List.mem_filter.mpr ⟨hm, decide_eq_true hkept⟩
    exact List.all_eq_true.mp hAll _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
  have hk : ¬ build (bopM CELL_FULL) (uopM CELL_FULL) (TARGET_FULL &&& CELL_FULL) 11 keepInputs := by
    refine prove_submat_on chk_122 hL (by decide +kernel) ?_
    intro l hl hs
    left
    refine check l hl ⟨?_, ?_⟩
    · intro he
      exact (by decide +kernel : ¬ skipInputs1 ⊆ keepInputs) (he ▸ hs)
    · intro he
      exact (by decide +kernel : ¬ skipInputs2 ⊆ keepInputs) (he ▸ hs)
  have h1 : ¬ build (bopM CELL_FULL) (uopM CELL_FULL) (TARGET_FULL &&& CELL_FULL) 11 skipInputs1 :=
    retain_perm swapInputs1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hk
  have h2 : ¬ build (bopM CELL_FULL) (uopM CELL_FULL) (TARGET_FULL &&& CELL_FULL) 11 skipInputs2 :=
    retain_perm swapInputs2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hk
  refine prove_submat_on chk_122 hL (Finset.Subset.refl _) ?_
  intro l hl _
  by_cases e1 : (l.map W.tt).toFinset = skipInputs1
  · exact Or.inr (e1.symm ▸ h1)
  by_cases e2 : (l.map W.tt).toFinset = skipInputs2
  · exact Or.inr (e2.symm ▸ h2)
  exact Or.inl (check l hl ⟨e1,e2⟩)

def children122Computed : List St := rs_122.flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 15056647540191972585871325542717005414825201815570277787479944891949592984291360 10)
private def budget122v0 : ℕ := 0x8618618618a28a08208a28a28638a18618618618618638a28a0861861861820820
private def budget122v1 : ℕ := 0x8628a18a18e38a18608a28a28a38a08208618618618a38628a1821861861820820
private def budget122v2 : ℕ := 0x8a18a28618e28e18218628a28a38a18618208218618a38a18a1860861861820820
private def budget122v3 : ℕ := 0x8a28618628a38e08618a18618a38a18618618608208a38a2861861821861820820
private def budget122v4 : ℕ := 0x8618628a28a28a18618a28a28628618618618618618a38a28a1861861861820820
private def budget122v5 : ℕ := 0x8a18618628618608218e28a38228a18628618a18628628a28a0861861862820860
private def budget122v6 : ℕ := 0x8e28a28a38618618628e28a38218a18628618a18628a18a28a1861861862820860
private def budget122v7 : ℕ := 0x8a18628a38618618628e28a38218618628618a18628a28a28a1861861862820860
private def budget122v8 : ℕ := 0x8a28a18a28a28618618e28a38628a08218618a18628a28628a1821861862820860
private def budget122v9 : ℕ := 0x8e18a28628a18a18228a28a38628a18628208618628a28a18a1860861862820860
private def budget122v10 : ℕ := 0x8e28618638628a08628e18628628a18628618a08218a28a2861861821862820860
private def budget122v11 : ℕ := 0x8e38e38e38a28a28a28a28a28618a18618618618618e18a28a2861861861820820
private def budget122v12 : ℕ := 0x8a28a38e38a28a28a28a28a28618618618618618618e28a28a2861861861820820
private def budget122v13 : ℕ := 0x8e38e38e38e38e28a28a28a28a28a18618618618618e28a28a2861861861820820
private def budget122v14 : ℕ := 0x8e38a28a38a38e18a28a18618a28a18618618608208e28a2862861821861820820
private def budget122v15 : ℕ := 0x8e28e38a28e28e28628628a28a28a18618208218618e28a18a2860861861820820
private def budget122v16 : ℕ := 0x8a38e28e28e38a28a18a28a28a28a08208618618618e28628a2821861861820820
private def budget122v17 : ℕ := 0x8618618618618608208a28a28228a18618618618618628a28a0861861861820820
private def budget122v18 : ℕ := 0x8a28a28a28618618618a28a28218a18618618618618a18a28a1861861861820820
private def budget122v19 : ℕ := 0x8618628a28618618618a28a28218618618618618618a28a28a1861861861820820
private def budget122v20 : ℕ := 0x8a28a28a28a28a18618a28a28628a18618618618618a28a28a1861861861820820
private def budget122v21 : ℕ := 0x8628a18a18a28618608a28a28628a08208618618618a28628a1821861861820820
private def budget122v22 : ℕ := 0x8a18a28618a18a18218628a28628a18618208218618a28a18a1860861861820820
private def budget122v23 : ℕ := 0x8a28618628628a08618a18618628a18618618608208a28a2861861821861820820
private def w122c0 : W := ⟨1023,0xffffffffffff,0x3f03f03f03f03f03f03f03f03f03f03f03f03f,0xfc0fc0fc0fc0,0x3f03f03f03f03f03f03f03f03ffc0fc0fc0fc0,0x41000000001000000000000000000000000000000000000000000000000000,0,0x41000000001000000000000000000000000000000000000000000000000000⟩
private def w122c1 : W := inpw_122[0]'(by decide)
private def w122c2 : W := inpw_122[2]'(by decide)
private def w122c3 : W := inpw_122[3]'(by decide)
private def w122c4 : W := inpw_122[5]'(by decide)
private def w122c5 : W := inpw_122[6]'(by decide)
private def w122c6 : W := inpw_122[7]'(by decide)
private def w122c7 : W := inpw_122[8]'(by decide)
private def w122c8 : W := ⟨31775,0xfffffffff000000000fff,0xcf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf0cf,0xf30f30f30000000000f30,0xcf0cf0cf0cf0cf0cff30f30f300cf0cf0cff30,0x1000040000000040000000000000000000000000000000000000000000000000,0,0x1000040000000040000000000000000000000000000000000000000000000000⟩
private def w122c9 : W := inpw_122[1]'(by decide)
private def w122c10 : W := ⟨1015839,0xfffffffff000000000000000000fff,0x30f30f30f30f30f30f30f30f30f30f30f30f30f,0xcf0cf0cf0000000000000000000cf0,0x30f30f30fcf0cf0cf030f30f30f30f30f30fcf0,0x40000001000000001000000000000000000000000000000000000000000000000,0,0x40000001000000001000000000000000000000000000000000000000000000000⟩
private def w122c11 : W := ⟨1082431,0xfff000000fff000000ffffff,0x40f40f40f40f40f40f40f40f40f40f40f40f40f,0xbf0000000bf0000000bf0bf0,0x40f40f40f40f40fbf040f40fbf040f40fbf0bf0,0x41040000041040000000000040000000000000000000000000000000000000000,0,0x41040000041040000000000040000000000000000000000000000000000000000⟩
private def w122c12 : W := ⟨2164831,0xfff000000000000fff000000fff000fff,0x10f10f10f10f10f10f10f10f10f10f10f10f10f,0xef0000000000000ef0000000ef0000ef0,0x10f10fef010f10f10f10fef010f10fef010fef0,0x40001001000040001000000000000000000000000000000000000000000000000,0,0x40001001000040001000000000000000000000000000000000000000000000000⟩
private def w122c13 : W := ⟨4329631,0xfff000000fff000000000000fff000000fff,0x4f04f04f04f04f04f04f04f04f04f04f04f04f,0xfb0000000fb0000000000000fb0000000fb0,0x4ffb004f04ffb004f04f04f04ffb004f04ffb0,0x1000041001000040000000000000000000000000000000000000000000000000,0,0x1000041001000040000000000000000000000000000000000000000000000000⟩
private def w122c14 : W := ⟨8659231,0xfff000000fff000000fff000000000000000fff,0x1f01f01f01f01f01f01f01f01f01f01f01f01f,0xfe0000000fe0000000fe0000000000000000fe0,0xfe001f01ffe001f01ffe001f01f01f01f01ffe0,0x41040040001000000000000000000000000000000000000000000000000000,0,0x41040040001000000000000000000000000000000000000000000000000000⟩
private def w122c15 : W := ⟨2165730,0xfff000000000000fff000fffffffff000,0x131131131131131131131131131131131131131,0xece000000000000ece000eceeceece000,0x131131ece131131131131ece131eceeceece131,0x1000000000000000000000001000000000000000000000000000000000000,0,0x1000000000000000000000001000000000000000000000000000000000000⟩
private def w122c16 : W := ⟨4330468,0xfff000000fff000000000000fffffffff000,0x72072072072072072072072072072072072072,0xf8d000000f8d000000000000f8df8df8d000,0x72f8d072072f8d072072072072f8df8df8d072,0x40000000000000000000000000000000,0,0x40000000000000000000000000000000⟩
private def w122c17 : W := ⟨2194498,0xfff000000000fffffffff000fff000000,0x1c11c11c11c11c11c11c11c11c11c11c11c11c1,0xe3e000000000e3ee3ee3e000e3e000000,0x1c11c1e3e1c11c11c1e3ee3ee3e1c1e3e1c11c1,0x40000000000000000000000000000000000,0,0x40000000000000000000000000000000000⟩
private def w122c18 : W := ⟨8682760,0xfff000000fff000000fffffffff000000000000,0xd40d40d40d40d40d40d40d40d40d40d40d40d4,0xf2b000000f2b000000f2bf2bf2b000000000000,0xf2b0d40d4f2b0d40d4f2bf2bf2b0d40d40d40d4,0x40000000000000040000000000000000040000000000000000000000000,0,0x40000000000000040000000000000000040000000000000000000000000⟩
private def w122c19 : W := ⟨5214340,0xfff000fffffffff000000000fff000000000,0x342342342342342342342342342342342342342,0xcbd000cbdcbdcbd000000000cbd000000000,0x342cbd342cbdcbdcbd342342342cbd342342342,0x1000000000040000000000000000040000000000000000000000000000,0,0x1000000000040000000000000000040000000000000000000000000000⟩
private def w122c20 : W := ⟨9412872,0xfff000000ffffffffffff000000000000000000,0x314314314314314314314314314314314314314,0xceb000000cebcebcebceb000000000000000000,0xceb314314cebcebcebceb314314314314314314,0x1000000000000000001000000000000000000000000,0,0x1000000000000000001000000000000000000000000⟩
private def w122c21 : W := ⟨3247203,0xfff000000fff000ffffff000fffffffff,0x501501501501501501501501501501501501501,0xafe000000afe000afeafe000afeafeafe,0x501501afe501501afe501afeafe501afeafeafe,0x40000000000040000000000000000000000000000000000000000000000000000,0,0x40000000000040000000000000000000000000000000000000000000000000000⟩
private def w122c22 : W := ⟨5412005,0xfff000000ffffff000000ffffff000ffffff,0x442442442442442442442442442442442442442,0xbbd000000bbdbbd000000bbdbbd000bbdbbd,0x442bbd442442bbdbbd442442bbdbbd442bbdbbd,0x1000000001000000000000000000000000000000000000000000000000000000,0,0x1000000001000000000000000000000000000000000000000000000000000000⟩
private def w122c23 : W := ⟨9741609,0xfff000000fff000ffffff000fff000000ffffff,0x414414414414414414414414414414414414414,0xbeb000000beb000bebbeb000beb000000bebbeb,0xbeb414414beb414bebbeb414beb414414bebbeb,0x40000040000000000000000000000000000000000000000000000000000000,0,0x40000040000000000000000000000000000000000000000000000000000000⟩
private def w122c24 : W := ⟨6494406,0xffffff000fff000000fff000ffffff000000,0x143143143143143143143143143143143143143,0xebcebc000ebc000000ebc000ebcebc000000,0x143ebcebc143ebc143143ebc143ebcebc143143,0x1000000000000000000000000000000000000000000000000000000000,0,0x1000000000000000000000000000000000000000000000000000000000⟩
private def w122c25 : W := ⟨10824010,0xfff000ffffff000000ffffff000000fff000000,0x115115115115115115115115115115115115115,0xeea000eeaeea000000eeaeea000000eea000000,0xeea115eeaeea115115eeaeea115115eea115115,0x1000000000000000000000000000000000000000000000000000000000000,0,0x1000000000000000000000000000000000000000000000000000000000000⟩
private def w122c26 : W := ⟨12988812,0xffffff000ffffff000fff000000fff000000000,0x56056056056056056056056056056056056056,0xfa9fa9000fa9fa9000fa9000000fa9000000000,0xfa9fa9056fa9fa9056fa9056056fa9056056056,0x40000000000000000000000000000000000000000000000000000000000,0,0x40000000000000000000000000000000000000000000000000000000000⟩
private def w122c27 : W := ⟨33554400,0xffffffffffffffffffffffffffffffffffff000,0xff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0,0xf00f00f00f00f00f00f00f00f00f00f00f000,0xf00f00f00f00f00f00f00f00f00f00f00fff0,0,0x41041041041041041000000040000000000000000040000001000000000000000,0x41041041041041041000000040000000000000000040000001000000000000000⟩
private def w122c28 : W := ⟨32472030,0xfffffffffffffff000ffffff000ffffff000000,0xbffbffbffbffbffbffbffbffbffbffbffbffbff,0x400400400400400000400400000400400000000,0x400400400400400bff400400bff400400bffbff,0,0x41040000041040000000000041040000000000000000000000000000000000000,0x41040000041040000000000041040000000000000000000000000000000000000⟩
private def w122c29 : W := ⟨31389629,0xffffff000ffffffffffff000ffffff000ffffff,0xefeefeefeefeefeefeefeefeefeefeefeefeefe,0x101101000101101101101000101101000101101,0x101101efe101101101101efe101101efe101101,0,0x40001001000040001000000000001041000000000000040000040000000000000,0x40001001000040001000000000001041000000000000040000040000000000000⟩
private def w122c30 : W := ⟨29224827,0xfff000ffffff000ffffffffffff000fffffffff,0xfbdfbdfbdfbdfbdfbdfbdfbdfbdfbdfbdfbdfbd,0x42000042042000042042042042000042042042,0x42fbd042042fbd042042042042fbd042042042,0,0x1000041001000040040000000000000041040000000001000001000000000000,0x1000041001000040040000000000000041040000000001000001000000000000⟩
private def w122c31 : W := ⟨24895223,0xffffff000ffffff000ffffffffffffffffff,0xfebfebfebfebfebfebfebfebfebfebfebfebfeb,0x14014000014014000014014014014014014,0xfeb014014feb014014feb014014014014014014,0,0x41040040001000001041000000000000001041000000040000040000000000,0x41040040001000001041000000000000001041000000040000040000000000⟩
private def w122c32 : W := inpw_122[4]'(by decide)
private def w122c33 : W := ⟨32505887,0xfffffffff000000000000000000000000000fff,0xc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0fc0f,0x3f03f03f00000000000000000000000000003f0,0x3f03f03f0c0fc0fc0fc0fc0fc0fc0fc0fc0f3f0,0x41040000000000040000000000000000000000000000000000000000,0,0x41040000000000040000000000000000000000000000000000000000⟩
private def w122c34 : W := ⟨32506848,0xfffffffff000000000000000000fffffffff000,0xc30c30c30c30c30c30c30c30c30c30c30c30c30,0x3cf3cf3cf0000000000000000003cf3cf3cf000,0x3cf3cf3cfc30c30c30c30c30c303cf3cf3cfc30,0,0,0⟩
private def w122c35 : W := ⟨1083361,0xfff000000fffffffffffffff,0x430430430430430430430430430430430430430,0xbcf000000bcfbcfbcfbcfbcf,0x430430430430430bcf430430bcfbcfbcfbcfbcf,0x40000000000000000000000000000000000000000000000000000000000000,0,0x40000000000000000000000000000000000000000000000000000000000000⟩
private def w122c36 : W := ⟨32537600,0xfffffffff000000000fffffffff000000000000,0xcc0cc0cc0cc0cc0cc0cc0cc0cc0cc0cc0cc0cc0,0x33f33f33f00000000033f33f33f000000000000,0x33f33f33fcc0cc0cc033f33f33fcc0cc0cc0cc0,0,0,0⟩
private def w122c37 : W := ⟨1113121,0xffffffffffff000000ffffff,0x4c04c04c04c04c04c04c04c04c04c04c04c04c0,0xb3fb3fb3fb3f000000b3fb3f,0x4c04c04c04c04c0b3fb3fb3fb3f4c04c0b3fb3f,0x1000000000000000000000000000000000000000000000000000000000000000,0,0x1000000000000000000000000000000000000000000000000000000000000000⟩
private def w122c38 : W := ⟨32539681,0xfffffffff000000fff000000fff000000ffffff,0xc00c00c00c00c00c00c00c00c00c00c00c00c00,0x3ff3ff3ff0000003ff0000003ff0000003ff3ff,0x3ff3ff3ffc00c003ffc00c003ffc00c003ff3ff,0x41040000000000041000000000000000000000000000000000000000,0,0x41040000000000041000000000000000000000000000000000000000⟩
private def w122c39 : W := ⟨32573506,0xfffffffff000000000000fff000000fff000000,0xd01d01d01d01d01d01d01d01d01d01d01d01d01,0x2fe2fe2fe0000000000002fe0000002fe000000,0x2fe2fe2fed01d01d01d012fed01d012fed01d01,0x40000000000000000000000000000000000000000000000000000,0,0x40000000000000000000000000000000000000000000000000000⟩
private def w122c40 : W := ⟨32641156,0xfffffffff000fff000000000000fff000000000,0xc42c42c42c42c42c42c42c42c42c42c42c42c42,0x3bd3bd3bd0003bd0000000000003bd000000000,0x3bd3bd3bdc423bdc42c42c42c423bdc42c42c42,0x1000000000000000000000000000000000000000000000000000000,0,0x1000000000000000000000000000000000000000000000000000000⟩
private def w122c41 : W := ⟨32776456,0xffffffffffff000000fff000000000000000000,0xc14c14c14c14c14c14c14c14c14c14c14c14c14,0x3eb3eb3eb3eb0000003eb000000000000000000,0x3eb3eb3eb3ebc14c143ebc14c14c14c14c14c14,0x40000000000000000000000000000000000000000000000000000000,0,0x40000000000000000000000000000000000000000000000000000000⟩
private def w122c42 : W := ⟨1048575,0xffffffffffffffffffffffffffffff,0x3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff,0xc00c00c00c00c00c00c00c00c00c00,0x3ff3ff3ffc00c00c00c00c00c00c00c00c00c00,0,0x41040000000000041000000000000000001000000000000000000000,0x41040000000000041000000000000000001000000000000000000000⟩
private def w122c43 : W := ⟨8659944,0xfff000000fff000000fff000000fffffffff000,0x34034034034034034034034034034034034034,0xfcb000000fcb000000fcb000000fcbfcbfcb000,0xfcb034034fcb034034fcb034034fcbfcbfcb034,0x41000000001000001000000000000000001000000000000000000000000000,0,0x41000000001000001000000000000000001000000000000000000000000000⟩
private def w122c44 : W := ⟨4357252,0xfff000000fff000ffffffffffff000000000,0xc20c20c20c20c20c20c20c20c20c20c20c20c2,0xf3d000000f3d000f3df3df3df3d000000000,0xc2f3d0c20c2f3d0c2f3df3df3df3d0c20c20c2,0x1000040000000040000000000000000001000000000000000000000000000000,0,0x1000040000000040000000000000000001000000000000000000000000000000⟩
private def w122c45 : W := ⟨33521664,0xffffffffffffffffff000000000000000000000,0xf00f00f00f00f00f00f00f00f00f00f00f00f00,0xff0ff0ff0ff0ff0ff000000000000000000000,0xff0ff0ff0ff0ff0fff00f00f00f00f00f00f00,0,0,0⟩
private def w122c46 : W := ⟨2065441,0xfffffffff000000fff000000ffffff,0x700700700700700700700700700700700700700,0x8ff8ff8ff0000008ff0000008ff8ff,0x7007007008ff8ff8ff7007008ff7007008ff8ff,0x40000000000000000000000000000000000000000000000000000000000000000,0,0x40000000000000000000000000000000000000000000000000000000000000000⟩
private def w122c47 : W := ⟨3115074,0xffffffffffff000fff000000fff000000,0x301301301301301301301301301301301301301,0xcfecfecfecfe000cfe000000cfe000000,0x301301cfecfecfecfe301cfe301301cfe301301,0x40000001000000001000000000000001000000000000000000000000000000000,0,0x40000001000000001000000000000001000000000000000000000000000000000⟩
private def w122c48 : W := ⟨1048576,0,0x400400400400400400400400400400400400400,0,0x400400400400400400400400400400400400400,0x41040000041040000000000041040000000000000001000000000000000000000,0,0x41040000041040000000000041040000000000000001000000000000000000000⟩
private def w122c49 : W := ⟨1,4095,0,4095,4095,0x41041041041041041000000041040000000000000040000001000000000000000,0,0x41041041041041041000000041040000000000000040000001000000000000000⟩
private def wires122Tail0 : List W := [w122c1,w122c9,w122c2,w122c4,w122c5,w122c6,w122c7]
private def wires122Tail1 : List W := [w122c4,w122c1,w122c9,w122c2,w122c3,w122c5,w122c6,w122c7]
private def wires122Tail2 : List W := [w122c1,w122c9,w122c2,w122c32,w122c4,w122c6,w122c7]
private def wires122Tail3 : List W := [w122c4,w122c9,w122c2,w122c3,w122c32,w122c5,w122c6,w122c7]
def children122 : List St := [
  ⟨1023, budget122v0, [w122c0,w122c1,w122c2,w122c3,w122c4,w122c5,w122c6,w122c7]⟩,
  ⟨31775, budget122v0, [w122c8,w122c1,w122c9,w122c3,w122c4,w122c5,w122c6,w122c7]⟩,
  ⟨1015839, budget122v0, w122c10 :: wires122Tail0⟩,
  ⟨1082431, 0x8208218618618608208a28a28228618618618618618638a28a0861861861820820, [w122c11,w122c1,w122c4,w122c9,w122c2,w122c3,w122c5,w122c6,w122c7]⟩,
  ⟨2164831, budget122v0, [w122c12,w122c1,w122c9,w122c2,w122c3,w122c4,w122c6,w122c7]⟩,
  ⟨4329631, budget122v0, [w122c13,w122c1,w122c9,w122c2,w122c3,w122c4,w122c5,w122c7]⟩,
  ⟨8659231, budget122v0, [w122c14,w122c1,w122c9,w122c2,w122c3,w122c4,w122c5,w122c6]⟩,
  ⟨2165730, budget122v1, [w122c15,w122c5,w122c1,w122c2,w122c3,w122c4,w122c6,w122c7]⟩,
  ⟨4330468, budget122v2, [w122c16,w122c6,w122c1,w122c2,w122c3,w122c4,w122c5,w122c7]⟩,
  ⟨2194498, budget122v1, [w122c17,w122c5,w122c1,w122c9,w122c3,w122c4,w122c6,w122c7]⟩,
  ⟨8682760, budget122v3, [w122c18,w122c7,w122c1,w122c9,w122c3,w122c4,w122c5,w122c6]⟩,
  ⟨5214340, budget122v2, [w122c19,w122c6,w122c1,w122c9,w122c2,w122c4,w122c5,w122c7]⟩,
  ⟨9412872, budget122v3, [w122c20,w122c7,w122c1,w122c9,w122c2,w122c4,w122c5,w122c6]⟩,
  ⟨3247203, budget122v4, [w122c21,w122c4,w122c1,w122c9,w122c2,w122c3,w122c6,w122c7]⟩,
  ⟨3247203, budget122v1, [w122c21,w122c5,w122c1,w122c9,w122c2,w122c3,w122c6,w122c7]⟩,
  ⟨3247203, 0x8218618a18a28618608a28a28628608208618618618a38628a1821861861820820, [w122c21,w122c4,w122c5,w122c1,w122c9,w122c2,w122c3,w122c6,w122c7]⟩,
  ⟨5412005, budget122v4, [w122c22,w122c4,w122c1,w122c9,w122c2,w122c3,w122c5,w122c7]⟩,
  ⟨5412005, budget122v2, [w122c22,w122c6,w122c1,w122c9,w122c2,w122c3,w122c5,w122c7]⟩,
  ⟨5412005, 0x8608628618a18a18218628a28628618618208218618a38a18a1860861861820820, [w122c22,w122c4,w122c6,w122c1,w122c9,w122c2,w122c3,w122c5,w122c7]⟩,
  ⟨9741609, budget122v4, [w122c23,w122c4,w122c1,w122c9,w122c2,w122c3,w122c5,w122c6]⟩,
  ⟨9741609, budget122v3, [w122c23,w122c7,w122c1,w122c9,w122c2,w122c3,w122c5,w122c6]⟩,
  ⟨9741609, 0x8618218628628a08618a18618628618618618608208a38a2861861821861820820, [w122c23,w122c4,w122c7,w122c1,w122c9,w122c2,w122c3,w122c5,w122c6]⟩,
  ⟨6494406, budget122v1, [w122c24,w122c5,w122c1,w122c9,w122c2,w122c3,w122c4,w122c7]⟩,
  ⟨6494406, budget122v2, [w122c24,w122c6,w122c1,w122c9,w122c2,w122c3,w122c4,w122c7]⟩,
  ⟨6494406, 0x8618a18608e28a18208628a28a38a08208208218618a38618a1820861861820820, [w122c24,w122c5,w122c6,w122c1,w122c9,w122c2,w122c3,w122c4,w122c7]⟩,
  ⟨10824010, budget122v1, [w122c25,w122c5,w122c1,w122c9,w122c2,w122c3,w122c4,w122c6]⟩,
  ⟨10824010, budget122v3, [w122c25,w122c7,w122c1,w122c9,w122c2,w122c3,w122c4,w122c6]⟩,
  ⟨10824010, 0x8628608618a38a08608a18618a38a08208618608208a3862861821821861820820, [w122c25,w122c5,w122c7,w122c1,w122c9,w122c2,w122c3,w122c4,w122c6]⟩,
  ⟨12988812, budget122v2, [w122c26,w122c6,w122c1,w122c9,w122c2,w122c3,w122c4,w122c5]⟩,
  ⟨12988812, budget122v3, [w122c26,w122c7,w122c1,w122c9,w122c2,w122c3,w122c4,w122c5]⟩,
  ⟨12988812, 0x8a18618218a28e08218618618a38a18618208208208a38a1861860821861820820, [w122c26,w122c6,w122c7,w122c1,w122c9,w122c2,w122c3,w122c4,w122c5]⟩,
  ⟨33554400, budget122v0, [w122c27,w122c9,w122c2,w122c3,w122c4,w122c5,w122c6,w122c7]⟩,
  ⟨32472030, budget122v4, [w122c28,w122c1,w122c9,w122c2,w122c3,w122c5,w122c6,w122c7]⟩,
  ⟨32472030, 0x8208228a28618618618a28a28218218618618618618a38a28a1861861861820820, w122c28 :: wires122Tail1⟩,
  ⟨31389629, budget122v1, [w122c29,w122c1,w122c9,w122c2,w122c3,w122c4,w122c6,w122c7]⟩,
  ⟨29224827, budget122v2, [w122c30,w122c1,w122c9,w122c2,w122c3,w122c4,w122c5,w122c7]⟩,
  ⟨24895223, budget122v3, [w122c31,w122c1,w122c9,w122c2,w122c3,w122c4,w122c5,w122c6]⟩,
  ⟨1023, budget122v5, [w122c0,w122c1,w122c2,w122c32,w122c4,w122c5,w122c6,w122c7]⟩,
  ⟨31775, budget122v5, [w122c8,w122c1,w122c9,w122c32,w122c4,w122c5,w122c6,w122c7]⟩,
  ⟨32505887, budget122v5, w122c33 :: wires122Tail0⟩,
  ⟨32505887, budget122v6, [w122c33,w122c32,w122c9,w122c2,w122c4,w122c5,w122c6,w122c7]⟩,
  ⟨1082431, budget122v7, [w122c11,w122c4,w122c9,w122c2,w122c32,w122c5,w122c6,w122c7]⟩,
  ⟨2164831, 0x8e28a28a38a28a18628e28a38628a18628618a18628a28a28a1861861862820860, [w122c12,w122c9,w122c2,w122c32,w122c4,w122c6,w122c7]⟩,
  ⟨2164831, budget122v5, w122c12 :: wires122Tail2⟩,
  ⟨2164831, budget122v8, [w122c12,w122c5,w122c9,w122c2,w122c32,w122c4,w122c6,w122c7]⟩,
  ⟨2164831, 0x8618608618618208208e28a38228a08218618a18628628628a0821861862820860, [w122c12,w122c1,w122c5,w122c9,w122c2,w122c32,w122c4,w122c6,w122c7]⟩,
  ⟨4329631, budget122v5, [w122c13,w122c1,w122c9,w122c2,w122c32,w122c4,w122c5,w122c7]⟩,
  ⟨8659231, budget122v5, [w122c14,w122c1,w122c9,w122c2,w122c32,w122c4,w122c5,w122c6]⟩,
  ⟨32506848, budget122v6, [w122c34,w122c32,w122c1,w122c2,w122c4,w122c5,w122c6,w122c7]⟩,
  ⟨1083361, budget122v7, [w122c35,w122c4,w122c1,w122c2,w122c32,w122c5,w122c6,w122c7]⟩,
  ⟨4330468, budget122v9, [w122c16,w122c6,w122c1,w122c2,w122c32,w122c4,w122c5,w122c7]⟩,
  ⟨32537600, budget122v6, [w122c36,w122c32,w122c1,w122c9,w122c4,w122c5,w122c6,w122c7]⟩,
  ⟨1113121, budget122v7, [w122c37,w122c4,w122c1,w122c9,w122c32,w122c5,w122c6,w122c7]⟩,
  ⟨8682760, budget122v10, [w122c18,w122c7,w122c1,w122c9,w122c32,w122c4,w122c5,w122c6]⟩,
  ⟨32539681, budget122v6, [w122c38,w122c32,w122c1,w122c9,w122c2,w122c5,w122c6,w122c7]⟩,
  ⟨32573506, 0x8a28a18a28618218618e28a38218a08218618a18628a18628a1821861862820860, [w122c39,w122c32,w122c5,w122c1,w122c9,w122c2,w122c4,w122c6,w122c7]⟩,
  ⟨32641156, budget122v9, [w122c40,w122c6,w122c1,w122c9,w122c2,w122c4,w122c5,w122c7]⟩,
  ⟨32641156, 0x8e18a28628608618228a28a38218a18628208618628a18a18a1860861862820860, [w122c40,w122c32,w122c6,w122c1,w122c9,w122c2,w122c4,w122c5,w122c7]⟩,
  ⟨32776456, budget122v10, [w122c41,w122c7,w122c1,w122c9,w122c2,w122c4,w122c5,w122c6]⟩,
  ⟨32776456, 0x8e28618638218608628e18628218a18628618a08218a18a2861861821862820860, [w122c41,w122c32,w122c7,w122c1,w122c9,w122c2,w122c4,w122c5,w122c6]⟩,
  ⟨3247203, budget122v7, [w122c21,w122c4,w122c1,w122c9,w122c2,w122c32,w122c6,w122c7]⟩,
  ⟨3247203, budget122v8, [w122c21,w122c5,w122c1,w122c9,w122c2,w122c32,w122c6,w122c7]⟩,
  ⟨3247203, 0x8618618a28618218618e28a38218608218618a18628a28628a1821861862820860, [w122c21,w122c4,w122c5,w122c1,w122c9,w122c2,w122c32,w122c6,w122c7]⟩,
  ⟨5412005, budget122v7, [w122c22,w122c4,w122c1,w122c9,w122c2,w122c32,w122c5,w122c7]⟩,
  ⟨5412005, budget122v9, [w122c22,w122c6,w122c1,w122c9,w122c2,w122c32,w122c5,w122c7]⟩,
  ⟨5412005, 0x8a08628628608618228a28a38218618628208618628a28a18a1860861862820860, [w122c22,w122c4,w122c6,w122c1,w122c9,w122c2,w122c32,w122c5,w122c7]⟩,
  ⟨9741609, budget122v7, [w122c23,w122c4,w122c1,w122c9,w122c2,w122c32,w122c5,w122c6]⟩,
  ⟨9741609, budget122v10, [w122c23,w122c7,w122c1,w122c9,w122c2,w122c32,w122c5,w122c6]⟩,
  ⟨9741609, 0x8a18218638218608628e18628218618628618a08218a28a2861861821862820860, [w122c23,w122c4,w122c7,w122c1,w122c9,w122c2,w122c32,w122c5,w122c6]⟩,
  ⟨6494406, budget122v8, [w122c24,w122c5,w122c1,w122c9,w122c2,w122c32,w122c4,w122c7]⟩,
  ⟨6494406, budget122v9, [w122c24,w122c6,w122c1,w122c9,w122c2,w122c32,w122c4,w122c7]⟩,
  ⟨6494406, 0x8a18a18618a18618218a28a38628a08218208618628a28618a1820861862820860, [w122c24,w122c5,w122c6,w122c1,w122c9,w122c2,w122c32,w122c4,w122c7]⟩,
  ⟨10824010, budget122v8, [w122c25,w122c5,w122c1,w122c9,w122c2,w122c32,w122c4,w122c6]⟩,
  ⟨10824010, budget122v10, [w122c25,w122c7,w122c1,w122c9,w122c2,w122c32,w122c4,w122c6]⟩,
  ⟨10824010, 0x8a28608628628608618e18628628a08218618a08218a2862861821821862820860, [w122c25,w122c5,w122c7,w122c1,w122c9,w122c2,w122c32,w122c4,w122c6]⟩,
  ⟨12988812, budget122v9, [w122c26,w122c6,w122c1,w122c9,w122c2,w122c32,w122c4,w122c5]⟩,
  ⟨12988812, budget122v10, [w122c26,w122c7,w122c1,w122c9,w122c2,w122c32,w122c4,w122c5]⟩,
  ⟨12988812, 0x8e18618228618a08228a18628628a18628208608218a28a1861860821862820860, [w122c26,w122c6,w122c7,w122c1,w122c9,w122c2,w122c32,w122c4,w122c5]⟩,
  ⟨33554400, budget122v5, [w122c27,w122c9,w122c2,w122c32,w122c4,w122c5,w122c6,w122c7]⟩,
  ⟨1048575, budget122v6, w122c42 :: wires122Tail0⟩,
  ⟨32472030, budget122v7, [w122c28,w122c1,w122c9,w122c2,w122c32,w122c5,w122c6,w122c7]⟩,
  ⟨31389629, budget122v8, w122c29 :: wires122Tail2⟩,
  ⟨29224827, budget122v9, [w122c30,w122c1,w122c9,w122c2,w122c32,w122c4,w122c5,w122c7]⟩,
  ⟨24895223, budget122v10, [w122c31,w122c1,w122c9,w122c2,w122c32,w122c4,w122c5,w122c6]⟩,
  ⟨32506848, budget122v11, [w122c34,w122c32,w122c2,w122c3,w122c4,w122c5,w122c6,w122c7]⟩,
  ⟨1083361, budget122v12, [w122c35,w122c4,w122c2,w122c3,w122c32,w122c5,w122c6,w122c7]⟩,
  ⟨8659944, budget122v13, [w122c43,w122c2,w122c3,w122c32,w122c4,w122c5,w122c6]⟩,
  ⟨8659944, budget122v14, [w122c43,w122c7,w122c2,w122c3,w122c32,w122c4,w122c5,w122c6]⟩,
  ⟨32537600, budget122v11, [w122c36,w122c32,w122c9,w122c3,w122c4,w122c5,w122c6,w122c7]⟩,
  ⟨1113121, budget122v12, [w122c37,w122c4,w122c9,w122c3,w122c32,w122c5,w122c6,w122c7]⟩,
  ⟨4357252, budget122v13, [w122c44,w122c9,w122c3,w122c32,w122c4,w122c5,w122c7]⟩,
  ⟨4357252, budget122v15, [w122c44,w122c6,w122c9,w122c3,w122c32,w122c4,w122c5,w122c7]⟩,
  ⟨33521664, budget122v11, [w122c45,w122c32,w122c9,w122c2,w122c4,w122c5,w122c6,w122c7]⟩,
  ⟨2065441, budget122v12, [w122c46,w122c4,w122c9,w122c2,w122c32,w122c5,w122c6,w122c7]⟩,
  ⟨3115074, budget122v13, [w122c47,w122c9,w122c2,w122c32,w122c4,w122c6,w122c7]⟩,
  ⟨3115074, budget122v16, [w122c47,w122c5,w122c9,w122c2,w122c32,w122c4,w122c6,w122c7]⟩,
  ⟨1048576, 0x8618638e38618628a28a28a28208218618618618618e08a28a2861861861820820, [w122c48,w122c32,w122c4,w122c9,w122c2,w122c3,w122c5,w122c6,w122c7]⟩,
  ⟨32539681, budget122v11, [w122c38,w122c32,w122c9,w122c2,w122c3,w122c5,w122c6,w122c7]⟩,
  ⟨32539681, 0x8a28a38e38618628a28a28a28208618618618618618e18a28a2861861861820820, [w122c38,w122c32,w122c4,w122c9,w122c2,w122c3,w122c5,w122c6,w122c7]⟩,
  ⟨32573506, 0x8a38e28e28a28628a18a28a28618a08208618618618e18628a2821861861820820, [w122c39,w122c32,w122c5,w122c9,w122c2,w122c3,w122c4,w122c6,w122c7]⟩,
  ⟨32641156, 0x8e28e38a28a18a28628628a28618a18618208218618e18a18a2860861861820820, [w122c40,w122c32,w122c6,w122c9,w122c2,w122c3,w122c4,w122c5,w122c7]⟩,
  ⟨32776456, 0x8e38a28a38628a18a28a18618618a18618618608208e18a2862861821861820820, [w122c41,w122c32,w122c7,w122c9,w122c2,w122c3,w122c4,w122c5,w122c6]⟩,
  ⟨3247203, budget122v12, [w122c21,w122c4,w122c9,w122c2,w122c3,w122c32,w122c6,w122c7]⟩,
  ⟨3247203, budget122v16, [w122c21,w122c5,w122c9,w122c2,w122c3,w122c32,w122c6,w122c7]⟩,
  ⟨3247203, 0x8628a28e28a28628a18a28a28618608208618618618e28628a2821861861820820, [w122c21,w122c4,w122c5,w122c9,w122c2,w122c3,w122c32,w122c6,w122c7]⟩,
  ⟨5412005, budget122v12, [w122c22,w122c4,w122c9,w122c2,w122c3,w122c32,w122c5,w122c7]⟩,
  ⟨5412005, budget122v15, [w122c22,w122c6,w122c9,w122c2,w122c3,w122c32,w122c5,w122c7]⟩,
  ⟨5412005, 0x8a18a38a28a18a28628628a28618618618208218618e28a18a2860861861820820, [w122c22,w122c4,w122c6,w122c9,w122c2,w122c3,w122c32,w122c5,w122c7]⟩,
  ⟨9741609, budget122v12, [w122c23,w122c4,w122c9,w122c2,w122c3,w122c32,w122c5,w122c6]⟩,
  ⟨9741609, budget122v14, [w122c23,w122c7,w122c9,w122c2,w122c3,w122c32,w122c5,w122c6]⟩,
  ⟨9741609, 0x8a28628a38628a18a28a18618618618618618608208e28a2862861821861820820, [w122c23,w122c4,w122c7,w122c9,w122c2,w122c3,w122c32,w122c5,w122c6]⟩,
  ⟨6494406, budget122v16, [w122c24,w122c5,w122c9,w122c2,w122c3,w122c32,w122c4,w122c7]⟩,
  ⟨6494406, budget122v15, [w122c24,w122c6,w122c9,w122c2,w122c3,w122c32,w122c4,w122c7]⟩,
  ⟨6494406, 0x8a28e28a18e28a28618628a28a28a08208208218618e28618a2820861861820820, [w122c24,w122c5,w122c6,w122c9,w122c2,w122c3,w122c32,w122c4,w122c7]⟩,
  ⟨10824010, budget122v16, [w122c25,w122c5,w122c9,w122c2,w122c3,w122c32,w122c4,w122c6]⟩,
  ⟨10824010, budget122v14, [w122c25,w122c7,w122c9,w122c2,w122c3,w122c32,w122c4,w122c6]⟩,
  ⟨10824010, 0x8a38a18a28a38a18a18a18618a28a08208618608208e2862862821821861820820, [w122c25,w122c5,w122c7,w122c9,w122c2,w122c3,w122c32,w122c4,w122c6]⟩,
  ⟨12988812, budget122v15, [w122c26,w122c6,w122c9,w122c2,w122c3,w122c32,w122c4,w122c5]⟩,
  ⟨12988812, budget122v14, [w122c26,w122c7,w122c9,w122c2,w122c3,w122c32,w122c4,w122c5]⟩,
  ⟨12988812, 0x8e28a28628a28e18628618618a28a18618208208208e28a1862860821861820820, [w122c26,w122c6,w122c7,w122c9,w122c2,w122c3,w122c32,w122c4,w122c5]⟩,
  ⟨1048575, budget122v11, [w122c42,w122c9,w122c2,w122c3,w122c4,w122c5,w122c6,w122c7]⟩,
  ⟨1048575, 0x8e38e38e38618628a28a28a28208a18618618618618e08a28a2861861861820820, [w122c42,w122c32,w122c9,w122c2,w122c3,w122c4,w122c5,w122c6,w122c7]⟩,
  ⟨32472030, budget122v12, [w122c28,w122c9,w122c2,w122c3,w122c32,w122c5,w122c6,w122c7]⟩,
  ⟨32472030, 0x8618638e38618628a28a28a28208218618618618618e28a28a2861861861820820, w122c28 :: wires122Tail3⟩,
  ⟨31389629, budget122v16, [w122c29,w122c9,w122c2,w122c3,w122c32,w122c4,w122c6,w122c7]⟩,
  ⟨29224827, budget122v15, [w122c30,w122c9,w122c2,w122c3,w122c32,w122c4,w122c5,w122c7]⟩,
  ⟨24895223, budget122v14, [w122c31,w122c9,w122c2,w122c3,w122c32,w122c4,w122c5,w122c6]⟩,
  ⟨1023, budget122v17, [w122c0,w122c1,w122c2,w122c3,w122c32,w122c4,w122c5,w122c6,w122c7]⟩,
  ⟨31775, budget122v17, [w122c8,w122c1,w122c9,w122c3,w122c32,w122c4,w122c5,w122c6,w122c7]⟩,
  ⟨1015839, budget122v17, [w122c10,w122c1,w122c9,w122c2,w122c32,w122c4,w122c5,w122c6,w122c7]⟩,
  ⟨32505887, budget122v17, [w122c33,w122c1,w122c9,w122c2,w122c3,w122c4,w122c5,w122c6,w122c7]⟩,
  ⟨32505887, budget122v18, [w122c33,w122c32,w122c9,w122c2,w122c3,w122c4,w122c5,w122c6,w122c7]⟩,
  ⟨1, 0x8618618618618608208a28a28208218618618618618628a28a0861861861820820, w122c49 :: wires122Tail3⟩,
  ⟨1082431, budget122v19, w122c11 :: wires122Tail3⟩,
  ⟨2164831, budget122v20, [w122c12,w122c9,w122c2,w122c3,w122c32,w122c4,w122c6,w122c7]⟩,
  ⟨2164831, budget122v17, [w122c12,w122c1,w122c9,w122c2,w122c3,w122c32,w122c4,w122c6,w122c7]⟩,
  ⟨2164831, budget122v21, [w122c12,w122c5,w122c9,w122c2,w122c3,w122c32,w122c4,w122c6,w122c7]⟩,
  ⟨4329631, budget122v20, [w122c13,w122c9,w122c2,w122c3,w122c32,w122c4,w122c5,w122c7]⟩,
  ⟨4329631, budget122v17, [w122c13,w122c1,w122c9,w122c2,w122c3,w122c32,w122c4,w122c5,w122c7]⟩,
  ⟨4329631, budget122v22, [w122c13,w122c6,w122c9,w122c2,w122c3,w122c32,w122c4,w122c5,w122c7]⟩,
  ⟨8659231, budget122v20, [w122c14,w122c9,w122c2,w122c3,w122c32,w122c4,w122c5,w122c6]⟩,
  ⟨8659231, budget122v17, [w122c14,w122c1,w122c9,w122c2,w122c3,w122c32,w122c4,w122c5,w122c6]⟩,
  ⟨8659231, budget122v23, [w122c14,w122c7,w122c9,w122c2,w122c3,w122c32,w122c4,w122c5,w122c6]⟩,
  ⟨32506848, budget122v18, [w122c34,w122c32,w122c1,w122c2,w122c3,w122c4,w122c5,w122c6,w122c7]⟩,
  ⟨1083361, budget122v19, [w122c35,w122c4,w122c1,w122c2,w122c3,w122c32,w122c5,w122c6,w122c7]⟩,
  ⟨2165730, budget122v21, [w122c15,w122c5,w122c1,w122c2,w122c3,w122c32,w122c4,w122c6,w122c7]⟩,
  ⟨4330468, budget122v22, [w122c16,w122c6,w122c1,w122c2,w122c3,w122c32,w122c4,w122c5,w122c7]⟩,
  ⟨8659944, budget122v20, [w122c43,w122c1,w122c2,w122c3,w122c32,w122c4,w122c5,w122c6]⟩,
  ⟨8659944, budget122v23, [w122c43,w122c7,w122c1,w122c2,w122c3,w122c32,w122c4,w122c5,w122c6]⟩,
  ⟨32537600, budget122v18, [w122c36,w122c32,w122c1,w122c9,w122c3,w122c4,w122c5,w122c6,w122c7]⟩,
  ⟨1113121, budget122v19, [w122c37,w122c4,w122c1,w122c9,w122c3,w122c32,w122c5,w122c6,w122c7]⟩,
  ⟨2194498, budget122v21, [w122c17,w122c5,w122c1,w122c9,w122c3,w122c32,w122c4,w122c6,w122c7]⟩,
  ⟨4357252, budget122v20, [w122c44,w122c1,w122c9,w122c3,w122c32,w122c4,w122c5,w122c7]⟩,
  ⟨4357252, budget122v22, [w122c44,w122c6,w122c1,w122c9,w122c3,w122c32,w122c4,w122c5,w122c7]⟩,
  ⟨8682760, budget122v23, [w122c18,w122c7,w122c1,w122c9,w122c3,w122c32,w122c4,w122c5,w122c6]⟩,
  ⟨33521664, budget122v18, [w122c45,w122c32,w122c1,w122c9,w122c2,w122c4,w122c5,w122c6,w122c7]⟩,
  ⟨2065441, budget122v19, [w122c46,w122c4,w122c1,w122c9,w122c2,w122c32,w122c5,w122c6,w122c7]⟩,
  ⟨3115074, budget122v20, w122c47 :: wires122Tail2⟩,
  ⟨3115074, budget122v21, [w122c47,w122c5,w122c1,w122c9,w122c2,w122c32,w122c4,w122c6,w122c7]⟩,
  ⟨5214340, budget122v22, [w122c19,w122c6,w122c1,w122c9,w122c2,w122c32,w122c4,w122c5,w122c7]⟩,
  ⟨9412872, budget122v23, [w122c20,w122c7,w122c1,w122c9,w122c2,w122c32,w122c4,w122c5,w122c6]⟩,
  ⟨1048576, 0x8208228a28618618618a28a28218218618618618618a18a28a1861861861820820, w122c48 :: wires122Tail1⟩,
  ⟨32539681, budget122v20, [w122c38,w122c1,w122c9,w122c2,w122c3,w122c5,w122c6,w122c7]⟩,
  ⟨32539681, budget122v18, [w122c38,w122c32,w122c1,w122c9,w122c2,w122c3,w122c5,w122c6,w122c7]⟩,
  ⟨32539681, budget122v19, w122c38 :: wires122Tail1⟩,
  ⟨32573506, budget122v21, [w122c39,w122c5,w122c1,w122c9,w122c2,w122c3,w122c4,w122c6,w122c7]⟩,
  ⟨32573506, 0x8628a18a18618218608a28a28218a08208618618618a18628a1821861861820820, [w122c39,w122c32,w122c5,w122c1,w122c9,w122c2,w122c3,w122c4,w122c6,w122c7]⟩,
  ⟨32641156, budget122v22, [w122c40,w122c6,w122c1,w122c9,w122c2,w122c3,w122c4,w122c5,w122c7]⟩,
  ⟨32641156, 0x8a18a28618608618218628a28218a18618208218618a18a18a1860861861820820, [w122c40,w122c32,w122c6,w122c1,w122c9,w122c2,w122c3,w122c4,w122c5,w122c7]⟩,
  ⟨32776456, budget122v23, [w122c41,w122c7,w122c1,w122c9,w122c2,w122c3,w122c4,w122c5,w122c6]⟩,
  ⟨32776456, 0x8a28618628218608618a18618218a18618618608208a18a2861861821861820820, [w122c41,w122c32,w122c7,w122c1,w122c9,w122c2,w122c3,w122c4,w122c5,w122c6]⟩,
  ⟨3247203, budget122v19, [w122c21,w122c4,w122c1,w122c9,w122c2,w122c3,w122c32,w122c6,w122c7]⟩,
  ⟨3247203, budget122v21, [w122c21,w122c5,w122c1,w122c9,w122c2,w122c3,w122c32,w122c6,w122c7]⟩,
  ⟨3247203, 0x8218618a18618218608a28a28218608208618618618a28628a1821861861820820, [w122c21,w122c4,w122c5,w122c1,w122c9,w122c2,w122c3,w122c32,w122c6,w122c7]⟩,
  ⟨5412005, budget122v19, [w122c22,w122c4,w122c1,w122c9,w122c2,w122c3,w122c32,w122c5,w122c7]⟩,
  ⟨5412005, budget122v22, [w122c22,w122c6,w122c1,w122c9,w122c2,w122c3,w122c32,w122c5,w122c7]⟩,
  ⟨5412005, 0x8608628618608618218628a28218618618208218618a28a18a1860861861820820, [w122c22,w122c4,w122c6,w122c1,w122c9,w122c2,w122c3,w122c32,w122c5,w122c7]⟩,
  ⟨9741609, budget122v19, [w122c23,w122c4,w122c1,w122c9,w122c2,w122c3,w122c32,w122c5,w122c6]⟩,
  ⟨9741609, budget122v23, [w122c23,w122c7,w122c1,w122c9,w122c2,w122c3,w122c32,w122c5,w122c6]⟩,
  ⟨9741609, 0x8618218628218608618a18618218618618618608208a28a2861861821861820820, [w122c23,w122c4,w122c7,w122c1,w122c9,w122c2,w122c3,w122c32,w122c5,w122c6]⟩,
  ⟨6494406, budget122v21, [w122c24,w122c5,w122c1,w122c9,w122c2,w122c3,w122c32,w122c4,w122c7]⟩,
  ⟨6494406, budget122v22, [w122c24,w122c6,w122c1,w122c9,w122c2,w122c3,w122c32,w122c4,w122c7]⟩,
  ⟨6494406, 0x8618a18608a18618208628a28628a08208208218618a28618a1820861861820820, [w122c24,w122c5,w122c6,w122c1,w122c9,w122c2,w122c3,w122c32,w122c4,w122c7]⟩,
  ⟨10824010, budget122v21, [w122c25,w122c5,w122c1,w122c9,w122c2,w122c3,w122c32,w122c4,w122c6]⟩,
  ⟨10824010, budget122v23, [w122c25,w122c7,w122c1,w122c9,w122c2,w122c3,w122c32,w122c4,w122c6]⟩,
  ⟨10824010, 0x8628608618628608608a18618628a08208618608208a2862861821821861820820, [w122c25,w122c5,w122c7,w122c1,w122c9,w122c2,w122c3,w122c32,w122c4,w122c6]⟩,
  ⟨12988812, budget122v22, [w122c26,w122c6,w122c1,w122c9,w122c2,w122c3,w122c32,w122c4,w122c5]⟩,
  ⟨12988812, budget122v23, [w122c26,w122c7,w122c1,w122c9,w122c2,w122c3,w122c32,w122c4,w122c5]⟩,
  ⟨12988812, 0x8a18618218618a08218618618628a18618208208208a28a1861860821861820820, [w122c26,w122c6,w122c7,w122c1,w122c9,w122c2,w122c3,w122c32,w122c4,w122c5]⟩,
  ⟨33554400, budget122v17, [w122c27,w122c9,w122c2,w122c3,w122c32,w122c4,w122c5,w122c6,w122c7]⟩,
  ⟨1048575, budget122v18, [w122c42,w122c1,w122c9,w122c2,w122c3,w122c4,w122c5,w122c6,w122c7]⟩,
  ⟨32472030, budget122v19, [w122c28,w122c1,w122c9,w122c2,w122c3,w122c32,w122c5,w122c6,w122c7]⟩,
  ⟨31389629, budget122v21, [w122c29,w122c1,w122c9,w122c2,w122c3,w122c32,w122c4,w122c6,w122c7]⟩,
  ⟨29224827, budget122v22, [w122c30,w122c1,w122c9,w122c2,w122c3,w122c32,w122c4,w122c5,w122c7]⟩,
  ⟨24895223, budget122v23, [w122c31,w122c1,w122c9,w122c2,w122c3,w122c32,w122c4,w122c5,w122c6]⟩
]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma verifiedStateEnumeration122 : children122Computed = children122 := by rfl

lemma rootNongoal122 : rs_122.all (fun s => !isGoalW 15117537 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At0 : (children122.take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At4 : ((children122.drop 4).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At8 : ((children122.drop 8).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At12 : ((children122.drop 12).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At16 : ((children122.drop 16).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At20 : ((children122.drop 20).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At24 : ((children122.drop 24).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At28 : ((children122.drop 28).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At32 : ((children122.drop 32).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At36 : ((children122.drop 36).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At40 : ((children122.drop 40).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At44 : ((children122.drop 44).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At48 : ((children122.drop 48).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At52 : ((children122.drop 52).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At56 : ((children122.drop 56).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At60 : ((children122.drop 60).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At64 : ((children122.drop 64).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At68 : ((children122.drop 68).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At72 : ((children122.drop 72).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At76 : ((children122.drop 76).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At80 : ((children122.drop 80).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At84 : ((children122.drop 84).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At88 : ((children122.drop 88).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At92 : ((children122.drop 92).take 1).all (fn_122 10) = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At93 : ((children122.drop 93).take 1).all (fn_122 10) = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At94 : ((children122.drop 94).take 1).all (fn_122 10) = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At95 : ((children122.drop 95).take 1).all (fn_122 10) = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At96 : ((children122.drop 96).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At100 : ((children122.drop 100).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At104 : ((children122.drop 104).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At108 : ((children122.drop 108).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At112 : ((children122.drop 112).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At116 : ((children122.drop 116).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At120 : ((children122.drop 120).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At124 : ((children122.drop 124).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At128 : ((children122.drop 128).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At132 : ((children122.drop 132).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At136 : ((children122.drop 136).take 1).all (fn_122 10) = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At137 : ((children122.drop 137).take 1).all (fn_122 10) = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At138 : ((children122.drop 138).take 1).all (fn_122 10) = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At139 : ((children122.drop 139).take 1).all (fn_122 10) = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At140 : ((children122.drop 140).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At144 : ((children122.drop 144).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At148 : ((children122.drop 148).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At152 : ((children122.drop 152).take 1).all (fn_122 10) = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At153 : ((children122.drop 153).take 1).all (fn_122 10) = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At154 : ((children122.drop 154).take 1).all (fn_122 10) = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At155 : ((children122.drop 155).take 1).all (fn_122 10) = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At156 : ((children122.drop 156).take 1).all (fn_122 10) = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At157 : ((children122.drop 157).take 1).all (fn_122 10) = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At158 : ((children122.drop 158).take 1).all (fn_122 10) = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At159 : ((children122.drop 159).take 1).all (fn_122 10) = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At160 : ((children122.drop 160).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At164 : ((children122.drop 164).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At168 : ((children122.drop 168).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At172 : ((children122.drop 172).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At176 : ((children122.drop 176).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At180 : ((children122.drop 180).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At184 : ((children122.drop 184).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At188 : ((children122.drop 188).take 4).all (fn_122 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check122At192 : (children122.drop 192).all (fn_122 10) = true := by decide +kernel
lemma tail122At188 : (children122.drop 188).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 188 4 check122At188 check122At192
lemma tail122At184 : (children122.drop 184).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 184 4 check122At184 tail122At188
lemma tail122At180 : (children122.drop 180).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 180 4 check122At180 tail122At184
lemma tail122At176 : (children122.drop 176).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 176 4 check122At176 tail122At180
lemma tail122At172 : (children122.drop 172).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 172 4 check122At172 tail122At176
lemma tail122At168 : (children122.drop 168).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 168 4 check122At168 tail122At172
lemma tail122At164 : (children122.drop 164).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 164 4 check122At164 tail122At168
lemma tail122At160 : (children122.drop 160).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 160 4 check122At160 tail122At164
lemma tail122At159 : (children122.drop 159).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 159 1 check122At159 tail122At160
lemma tail122At158 : (children122.drop 158).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 158 1 check122At158 tail122At159
lemma tail122At157 : (children122.drop 157).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 157 1 check122At157 tail122At158
lemma tail122At156 : (children122.drop 156).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 156 1 check122At156 tail122At157
lemma tail122At155 : (children122.drop 155).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 155 1 check122At155 tail122At156
lemma tail122At154 : (children122.drop 154).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 154 1 check122At154 tail122At155
lemma tail122At153 : (children122.drop 153).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 153 1 check122At153 tail122At154
lemma tail122At152 : (children122.drop 152).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 152 1 check122At152 tail122At153
lemma tail122At148 : (children122.drop 148).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 148 4 check122At148 tail122At152
lemma tail122At144 : (children122.drop 144).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 144 4 check122At144 tail122At148
lemma tail122At140 : (children122.drop 140).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 140 4 check122At140 tail122At144
lemma tail122At139 : (children122.drop 139).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 139 1 check122At139 tail122At140
lemma tail122At138 : (children122.drop 138).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 138 1 check122At138 tail122At139
lemma tail122At137 : (children122.drop 137).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 137 1 check122At137 tail122At138
lemma tail122At136 : (children122.drop 136).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 136 1 check122At136 tail122At137
lemma tail122At132 : (children122.drop 132).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 132 4 check122At132 tail122At136
lemma tail122At128 : (children122.drop 128).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 128 4 check122At128 tail122At132
lemma tail122At124 : (children122.drop 124).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 124 4 check122At124 tail122At128
lemma tail122At120 : (children122.drop 120).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 120 4 check122At120 tail122At124
lemma tail122At116 : (children122.drop 116).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 116 4 check122At116 tail122At120
lemma tail122At112 : (children122.drop 112).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 112 4 check122At112 tail122At116
lemma tail122At108 : (children122.drop 108).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 108 4 check122At108 tail122At112
lemma tail122At104 : (children122.drop 104).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 104 4 check122At104 tail122At108
lemma tail122At100 : (children122.drop 100).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 100 4 check122At100 tail122At104
lemma tail122At96 : (children122.drop 96).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 96 4 check122At96 tail122At100
lemma tail122At95 : (children122.drop 95).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 95 1 check122At95 tail122At96
lemma tail122At94 : (children122.drop 94).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 94 1 check122At94 tail122At95
lemma tail122At93 : (children122.drop 93).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 93 1 check122At93 tail122At94
lemma tail122At92 : (children122.drop 92).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 92 1 check122At92 tail122At93
lemma tail122At88 : (children122.drop 88).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 88 4 check122At88 tail122At92
lemma tail122At84 : (children122.drop 84).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 84 4 check122At84 tail122At88
lemma tail122At80 : (children122.drop 80).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 80 4 check122At80 tail122At84
lemma tail122At76 : (children122.drop 76).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 76 4 check122At76 tail122At80
lemma tail122At72 : (children122.drop 72).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 72 4 check122At72 tail122At76
lemma tail122At68 : (children122.drop 68).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 68 4 check122At68 tail122At72
lemma tail122At64 : (children122.drop 64).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 64 4 check122At64 tail122At68
lemma tail122At60 : (children122.drop 60).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 60 4 check122At60 tail122At64
lemma tail122At56 : (children122.drop 56).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 56 4 check122At56 tail122At60
lemma tail122At52 : (children122.drop 52).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 52 4 check122At52 tail122At56
lemma tail122At48 : (children122.drop 48).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 48 4 check122At48 tail122At52
lemma tail122At44 : (children122.drop 44).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 44 4 check122At44 tail122At48
lemma tail122At40 : (children122.drop 40).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 40 4 check122At40 tail122At44
lemma tail122At36 : (children122.drop 36).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 36 4 check122At36 tail122At40
lemma tail122At32 : (children122.drop 32).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 32 4 check122At32 tail122At36
lemma tail122At28 : (children122.drop 28).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 28 4 check122At28 tail122At32
lemma tail122At24 : (children122.drop 24).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 24 4 check122At24 tail122At28
lemma tail122At20 : (children122.drop 20).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 20 4 check122At20 tail122At24
lemma tail122At16 : (children122.drop 16).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 16 4 check122At16 tail122At20
lemma tail122At12 : (children122.drop 12).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 12 4 check122At12 tail122At16
lemma tail122At8 : (children122.drop 8).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 8 4 check122At8 tail122At12
lemma tail122At4 : (children122.drop 4).all (fn_122 10) = true :=
  all_next children122 (fn_122 10) 4 4 check122At4 tail122At8
lemma childRefute122 : children122.all (fn_122 10) = true :=
  all_first children122 (fn_122 10) 4 check122At0 tail122At4

lemma ok_122 : rs_122.all (fn_122 11) = true :=
  expand_refute 33554431 15117537 18436894 0xfffffffffffffffffffffffffffffffffffffff 15056647540191972585871325542717005414825201815570277787479944891949592984291360 8 rs_122 rootNongoal122 (Eq.mpr (congrArg (fun l : List St => l.all (fn_122 10) = true) verifiedStateEnumeration122) childRefute122)
lemma main_refute : SubRefute CELL_FULL 11 :=
  combine122 (ball_cons sub_113 (ball_cons sub_118 (ball_cons sub_119 (ball_cons sub_120 (ball_cons sub_97 (ball_cons sub_98 (ball_cons sub_99 (ball_cons sub_114 (ball_cons sub_115 (ball_cons sub_116 (ball_cons sub_121 (ball_cons sub_84 (ball_cons sub_85 (ball_cons sub_86 (ball_cons sub_93 (ball_cons sub_100 (ball_cons sub_101 (ball_cons sub_102 (ball_cons sub_103 (ball_cons sub_104 (ball_cons sub_105 (ball_cons sub_106 (ball_cons sub_107 (ball_cons sub_108 (ball_cons sub_109 (ball_cons sub_117 (ball_cons sub_55 (ball_cons sub_62 (ball_cons sub_63 (ball_cons sub_64 (ball_cons sub_65 (ball_cons sub_66 (ball_cons sub_82 (ball_cons sub_79 (ball_cons sub_75 (ball_cons sub_12 (ball_cons sub_11 (ball_cons sub_10 (ball_cons sub_35 (ball_cons sub_27 (ball_cons sub_32 (ball_cons sub_33 (ball_cons sub_38 (ball_cons sub_39 (ball_nil))))))))))))))))))))))))))))))))))))))))))))) ok_122

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 5) (v : Fin 5) => (15117537 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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

end CircP
end PEqualNP.Outside.V_meta_123805__k12_aux

namespace PEqualNP.Outside.V_meta_123805__k12.Wit
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.and, [4, 5]⟩,
      ⟨GateOp.or, [3, 0]⟩,
      ⟨GateOp.and, [11, 6]⟩,
      ⟨GateOp.or, [2, 0]⟩,
      ⟨GateOp.and, [13, 7]⟩,
      ⟨GateOp.or, [1, 0]⟩,
      ⟨GateOp.and, [15, 8]⟩,
      ⟨GateOp.or, [10, 12]⟩,
      ⟨GateOp.or, [17, 14]⟩,
      ⟨GateOp.or, [18, 16]⟩,
      ⟨GateOp.or, [19, 9]⟩,
      ⟨GateOp.not, [20]⟩], 21⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by decide

end PEqualNP.Outside.V_meta_123805__k12.Wit

open PEqualNP.Outside.V_meta_123805__k12.Wit in
theorem PEqualNP.Outside.V_meta_123805__k12 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15117537 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15117537 (5 * i.val + j.val)) C →
  12 ≤ C.size) := by
  refine ⟨⟨wit, legal, earlier, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_123805__k12_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    (by omega) hr
