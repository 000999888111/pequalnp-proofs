import PEqualNP.Defs

/- The upper witness and the submatrix search build on @foudress's PR 138277.
   Transporting certificates along row and column permutations removes repeated searches. -/
namespace PEqualNP.Outside.V_meta_123750__k12_aux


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
def TARGET_FULL : ℕ := 11836613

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
lemma hGOAL_eq : enc (allCells.map (fun p => (11836613 : ℕ).testBit (5 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

def inpw_0 : List W := [⟨3,0x7,0x1249,0x6,0x124e,0,0,0⟩,⟨96,0x38,0x2492,0x28,0x24aa,0,0,0⟩,⟨3072,0xfc0,0x0,0xfc0,0xfc0,0,0,0⟩,⟨98304,0x7000,0x4924,0x3000,0x3924,0,0,0⟩,⟨33825,0x71c7,0x2492,0x5145,0x5555,0,0,0⟩,⟨67650,0xe38,0x5b6d,0x410,0x5555,0,0,0⟩]
abbrev fn_0 (k : ℕ) (s : St) : Bool := !noptF 101475 35905 65570 0x7fff 0 k s.ls s.pz s.ws
abbrev rs_0 : List St := (inpw_0.sublists.filter (okRoot 0x7fff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_0 : checkNode 101475 35905 65570 0x7fff 0 0 4 [] inpw_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_0 : (rs_0).all (fn_0 4) = true := by decide +kernel
lemma sub_0 : SubRefute 101475 4 :=
  prove_submat chk_0 (ball_nil) ok_0
def inpw_1 : List W := [⟨480,0xff,0x3333,0xcc,0x33cc,0,0,0⟩,⟨491520,0xff00,0xcccc,0x3300,0x33cc,0,0,0⟩,⟨32800,0xf00,0x1111,0xe00,0x1e11,0,0,0⟩,⟨65600,0xf,0x4444,0xb,0x444b,0,0,0⟩,⟨131200,0xf0,0x8888,0x70,0x8878,0,0,0⟩,⟨262400,0xf000,0x2222,0xd000,0xd222,0,0,0⟩]
abbrev fn_1 (k : ℕ) (s : St) : Bool := !noptF 492000 295104 196896 0xffff 0 k s.ls s.pz s.ws
abbrev rs_1 : List St := (inpw_1.sublists.filter (okRoot 0xffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_1 : checkNode 492000 295104 196896 0xffff 0 0 4 [] inpw_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_1 : (rs_1).all (fn_1 4) = true := by decide +kernel
lemma sub_1 : SubRefute 492000 4 :=
  prove_submat chk_1 (ball_nil) ok_1
lemma sub_2 : SubRefute 506880 4 :=
  subRefute_perm (M := 506880) (M' := 101475) (k := 4) (k' := 4)
    (permIndex [11, 16, 1, 6, 21, 13, 18, 3, 8, 23, 10, 15, 0, 5, 20, 12, 17, 2, 7, 22, 14, 19, 4, 9, 24])
    (permIndex [12, 2, 17, 7, 22, 13, 3, 18, 8, 23, 10, 0, 15, 5, 20, 11, 1, 16, 6, 21, 14, 4, 19, 9, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_0
lemma sub_3 : SubRefute 3244131 4 :=
  subRefute_perm (M := 3244131) (M' := 101475) (k := 4) (k' := 4)
    (permIndex [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 20, 21, 22, 23, 24, 15, 16, 17, 18, 19, 10, 11, 12, 13, 14])
    (permIndex [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 20, 21, 22, 23, 24, 15, 16, 17, 18, 19, 10, 11, 12, 13, 14])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_0
lemma sub_4 : SubRefute 5406885 4 :=
  subRefute_perm (M := 5406885) (M' := 101475) (k := 4) (k' := 4)
    (permIndex [15, 17, 16, 18, 19, 5, 7, 6, 8, 9, 0, 2, 1, 3, 4, 20, 22, 21, 23, 24, 10, 12, 11, 13, 14])
    (permIndex [10, 12, 11, 13, 14, 5, 7, 6, 8, 9, 20, 22, 21, 23, 24, 0, 2, 1, 3, 4, 15, 17, 16, 18, 19])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_0
lemma sub_5 : SubRefute 5412000 4 :=
  subRefute_perm (M := 5412000) (M' := 101475) (k := 4) (k' := 4)
    (permIndex [15, 17, 16, 18, 19, 5, 7, 6, 8, 9, 10, 12, 11, 13, 14, 20, 22, 21, 23, 24, 0, 2, 1, 3, 4])
    (permIndex [20, 22, 21, 23, 24, 5, 7, 6, 8, 9, 10, 12, 11, 13, 14, 0, 2, 1, 3, 4, 15, 17, 16, 18, 19])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_0
lemma sub_6 : SubRefute 10824000 4 :=
  subRefute_perm (M := 10824000) (M' := 101475) (k := 4) (k' := 4)
    (permIndex [6, 8, 5, 7, 9, 16, 18, 15, 17, 19, 21, 23, 20, 22, 24, 11, 13, 10, 12, 14, 1, 3, 0, 2, 4])
    (permIndex [22, 20, 23, 21, 24, 2, 0, 3, 1, 4, 17, 15, 18, 16, 19, 7, 5, 8, 6, 9, 12, 10, 13, 11, 14])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_0
lemma sub_7 : SubRefute 12976524 4 :=
  subRefute_perm (M := 12976524) (M' := 492000) (k := 4) (k' := 4)
    (permIndex [0, 15, 20, 5, 10, 3, 18, 23, 8, 13, 1, 16, 21, 6, 11, 2, 17, 22, 7, 12, 4, 19, 24, 9, 14])
    (permIndex [0, 10, 15, 5, 20, 3, 13, 18, 8, 23, 4, 14, 19, 9, 24, 1, 11, 16, 6, 21, 2, 12, 17, 7, 22])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_1
lemma sub_8 : SubRefute 12988428 4 :=
  subRefute_perm (M := 12988428) (M' := 492000) (k := 4) (k' := 4)
    (permIndex [0, 15, 20, 10, 5, 3, 18, 23, 13, 8, 1, 16, 21, 11, 6, 2, 17, 22, 12, 7, 4, 19, 24, 14, 9])
    (permIndex [0, 10, 15, 5, 20, 4, 14, 19, 9, 24, 3, 13, 18, 8, 23, 1, 11, 16, 6, 21, 2, 12, 17, 7, 22])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_1
lemma sub_9 : SubRefute 12988800 4 :=
  subRefute_perm (M := 12988800) (M' := 492000) (k := 4) (k' := 4)
    (permIndex [5, 15, 20, 10, 0, 8, 18, 23, 13, 3, 6, 16, 21, 11, 1, 7, 17, 22, 12, 2, 9, 19, 24, 14, 4])
    (permIndex [4, 14, 19, 9, 24, 0, 10, 15, 5, 20, 3, 13, 18, 8, 23, 1, 11, 16, 6, 21, 2, 12, 17, 7, 22])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_1
lemma sub_10 : SubRefute 15728655 4 :=
  subRefute_perm (M := 15728655) (M' := 101475) (k := 4) (k' := 4)
    (permIndex [21, 1, 6, 11, 16, 22, 2, 7, 12, 17, 20, 0, 5, 10, 15, 23, 3, 8, 13, 18, 24, 4, 9, 14, 19])
    (permIndex [11, 1, 6, 16, 21, 12, 2, 7, 17, 22, 13, 3, 8, 18, 23, 14, 4, 9, 19, 24, 10, 0, 5, 15, 20])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_0
lemma sub_11 : SubRefute 15729120 4 :=
  subRefute_perm (M := 15729120) (M' := 101475) (k := 4) (k' := 4)
    (permIndex [20, 5, 0, 10, 15, 22, 7, 2, 12, 17, 21, 6, 1, 11, 16, 23, 8, 3, 13, 18, 24, 9, 4, 14, 19])
    (permIndex [2, 12, 7, 17, 22, 1, 11, 6, 16, 21, 3, 13, 8, 18, 23, 4, 14, 9, 19, 24, 0, 10, 5, 15, 20])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_0
def inpw_12 : List W := [⟨11,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨352,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨11264,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨1057,0x7c1f,0x21084,0x6c1b,0x26c9b,0,0,0⟩,⟨2114,0xf83e0,0x8421,0xf03c0,0xf07c1,0,0,0⟩,⟨8456,0x0,0xd6b5a,0x0,0xd6b5a,0,0,0⟩]
abbrev fn_12 (k : ℕ) (s : St) : Bool := !noptF 11627 3137 8490 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_12 : List St := (inpw_12.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_12 : checkNode 11627 3137 8490 0xfffff 0 0 4 [] inpw_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_12 : (rs_12).all (fn_12 4) = true := by decide +kernel
lemma sub_12 : SubRefute 11627 4 :=
  prove_submat chk_12 (ball_nil) ok_12
lemma sub_13 : SubRefute 20083 4 :=
  subRefute_perm (M := 20083) (M' := 11627) (k := 4) (k' := 4)
    (permIndex [0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 10, 11, 12, 14, 13, 15, 16, 17, 19, 18, 20, 21, 22, 24, 23])
    (permIndex [0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 10, 11, 12, 14, 13, 15, 16, 17, 19, 18, 20, 21, 22, 24, 23])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_12
def inpw_14 : List W := [⟨7,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨224,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨229376,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨32801,0xf000f,0x22222,0xd000d,0xd222d,0,0,0⟩,⟨65602,0xf00,0x55555,0xa00,0x55a55,0,0,0⟩,⟨131204,0xf0f0,0x88888,0x7070,0x87878,0,0,0⟩]
abbrev fn_14 (k : ℕ) (s : St) : Bool := !noptF 229607 32965 196642 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_14 : List St := (inpw_14.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_14 : checkNode 229607 32965 196642 0xfffff 0 0 5 [] inpw_14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_14 : (rs_14).all (fn_14 5) = true := by decide +kernel
lemma sub_14 : SubRefute 229607 5 :=
  prove_submat chk_14 (ball_nil) ok_14
def inpw_15 : List W := [⟨224,0x3f,0x9249,0x36,0x9276,0,0,0⟩,⟨7168,0x7fc0,0x0,0x7fc0,0x7fc0,0,0,0⟩,⟨229376,0x38000,0x36db6,0x8000,0xedb6,0,0,0⟩,⟨33824,0x381c0,0x9249,0x30180,0x31389,0,0,0⟩,⟨67648,0xe07,0x12492,0xa05,0x12a95,0,0,0⟩,⟨135296,0x7038,0x24924,0x3018,0x2391c,0,0,0⟩]
abbrev fn_15 (k : ℕ) (s : St) : Bool := !noptF 236768 40128 196640 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_15 : List St := (inpw_15.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_15 : checkNode 236768 40128 196640 0x3ffff 0 0 4 [] inpw_15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_15 : (rs_15).all (fn_15 4) = true := by decide +kernel
lemma sub_15 : SubRefute 236768 4 :=
  prove_submat chk_15 (ball_nil) ok_15
def inpw_16 : List W := [⟨11,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨352,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨360448,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨32801,0x7c1f,0x21084,0x6c1b,0x26c9b,0,0,0⟩,⟨65602,0x3e0,0x8c631,0x1c0,0x8c5d1,0,0,0⟩,⟨262408,0xf8000,0x5294a,0xa8000,0xaa94a,0,0,0⟩]
abbrev fn_16 (k : ℕ) (s : St) : Bool := !noptF 360811 294977 65834 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_16 : List St := (inpw_16.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_16 : checkNode 360811 294977 65834 0xfffff 0 0 5 [] inpw_16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_16 : (rs_16).all (fn_16 5) = true := by decide +kernel
lemma sub_16 : SubRefute 360811 5 :=
  prove_submat chk_16 (ball_nil) ok_16
lemma sub_17 : SubRefute 372064 5 :=
  subRefute_perm (M := 372064) (M' := 229607) (k := 5) (k' := 5)
    (permIndex [11, 13, 10, 12, 14, 16, 18, 15, 17, 19, 1, 3, 0, 2, 4, 6, 8, 5, 7, 9, 21, 23, 20, 22, 24])
    (permIndex [12, 10, 13, 11, 14, 17, 15, 18, 16, 19, 2, 0, 3, 1, 4, 7, 5, 8, 6, 9, 22, 20, 23, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_14
lemma sub_18 : SubRefute 426413 5 :=
  subRefute_perm (M := 426413) (M' := 229607) (k := 5) (k' := 5)
    (permIndex [2, 3, 0, 1, 4, 17, 18, 15, 16, 19, 12, 13, 10, 11, 14, 7, 8, 5, 6, 9, 22, 23, 20, 21, 24])
    (permIndex [2, 3, 0, 1, 4, 17, 18, 15, 16, 19, 12, 13, 10, 11, 14, 7, 8, 5, 6, 9, 22, 23, 20, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_14
lemma sub_19 : SubRefute 439309 4 :=
  subRefute_perm (M := 439309) (M' := 236768) (k := 4) (k' := 4)
    (permIndex [16, 1, 11, 6, 21, 17, 2, 12, 7, 22, 15, 0, 10, 5, 20, 18, 3, 13, 8, 23, 19, 4, 14, 9, 24])
    (permIndex [11, 1, 6, 16, 21, 13, 3, 8, 18, 23, 12, 2, 7, 17, 22, 10, 0, 5, 15, 20, 14, 4, 9, 19, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_15
lemma sub_20 : SubRefute 439712 5 :=
  subRefute_perm (M := 439712) (M' := 229607) (k := 5) (k' := 5)
    (permIndex [12, 13, 10, 11, 14, 17, 18, 15, 16, 19, 2, 3, 0, 1, 4, 7, 8, 5, 6, 9, 22, 23, 20, 21, 24])
    (permIndex [12, 13, 10, 11, 14, 17, 18, 15, 16, 19, 2, 3, 0, 1, 4, 7, 8, 5, 6, 9, 22, 23, 20, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_14
lemma sub_21 : SubRefute 459214 5 :=
  subRefute_perm (M := 459214) (M' := 360811) (k := 5) (k' := 5)
    (permIndex [2, 3, 0, 1, 4, 17, 18, 15, 16, 19, 12, 13, 10, 11, 14, 7, 8, 5, 6, 9, 22, 23, 20, 21, 24])
    (permIndex [2, 3, 0, 1, 4, 17, 18, 15, 16, 19, 12, 13, 10, 11, 14, 7, 8, 5, 6, 9, 22, 23, 20, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_16
lemma sub_22 : SubRefute 473102 5 :=
  subRefute_perm (M := 473102) (M' := 360811) (k := 5) (k' := 5)
    (permIndex [2, 3, 0, 1, 4, 17, 18, 15, 16, 19, 7, 8, 5, 6, 9, 12, 13, 10, 11, 14, 22, 23, 20, 21, 24])
    (permIndex [2, 3, 0, 1, 4, 12, 13, 10, 11, 14, 17, 18, 15, 16, 19, 7, 8, 5, 6, 9, 22, 23, 20, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_16
lemma sub_23 : SubRefute 642656 4 :=
  subRefute_perm (M := 642656) (M' := 11627) (k := 4) (k' := 4)
    (permIndex [15, 16, 17, 19, 18, 5, 6, 7, 9, 8, 10, 11, 12, 14, 13, 0, 1, 2, 4, 3, 20, 21, 22, 24, 23])
    (permIndex [15, 16, 17, 19, 18, 5, 6, 7, 9, 8, 10, 11, 12, 14, 13, 0, 1, 2, 4, 3, 20, 21, 22, 24, 23])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_12
lemma sub_24 : SubRefute 688821 4 :=
  subRefute_perm (M := 688821) (M' := 11627) (k := 4) (k' := 4)
    (permIndex [15, 17, 16, 19, 18, 5, 7, 6, 9, 8, 0, 2, 1, 4, 3, 10, 12, 11, 14, 13, 20, 22, 21, 24, 23])
    (permIndex [10, 12, 11, 14, 13, 5, 7, 6, 9, 8, 15, 17, 16, 19, 18, 0, 2, 1, 4, 3, 20, 22, 21, 24, 23])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_12
lemma sub_25 : SubRefute 710304 4 :=
  subRefute_perm (M := 710304) (M' := 11627) (k := 4) (k' := 4)
    (permIndex [15, 17, 16, 19, 18, 5, 7, 6, 9, 8, 10, 12, 11, 14, 13, 0, 2, 1, 4, 3, 20, 22, 21, 24, 23])
    (permIndex [15, 17, 16, 19, 18, 5, 7, 6, 9, 8, 10, 12, 11, 14, 13, 0, 2, 1, 4, 3, 20, 22, 21, 24, 23])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_12
def inpw_26 : List W := [⟨7,0x3f,0x9249,0x36,0x9276,0,0,0⟩,⟨224,0xfc0,0x12492,0xb40,0x12b52,0,0,0⟩,⟨7340032,0x3f000,0x24924,0x1b000,0x1b924,0,0,0⟩,⟨1048609,0x7007,0x12492,0x5005,0x15495,0,0,0⟩,⟨2097218,0x381c0,0x9249,0x30180,0x31389,0,0,0⟩,⟨4194436,0xe38,0x24924,0x618,0x2471c,0,0,0⟩]
abbrev fn_26 (k : ℕ) (s : St) : Bool := !noptF 7340263 3145925 4194338 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_26 : List St := (inpw_26.sublists.filter (okRoot 0x3ffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_26 : checkNode 7340263 3145925 4194338 0x3ffff 0 0 5 [] inpw_26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_26 : (rs_26).all (fn_26 5) = true := by decide +kernel
lemma sub_26 : SubRefute 7340263 5 :=
  prove_submat chk_26 (ball_nil) ok_26
lemma sub_27 : SubRefute 7569632 5 :=
  subRefute_perm (M := 7569632) (M' := 229607) (k := 5) (k' := 5)
    (permIndex [20, 22, 21, 23, 24, 5, 7, 6, 8, 9, 0, 2, 1, 3, 4, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14])
    (permIndex [10, 12, 11, 13, 14, 5, 7, 6, 8, 9, 20, 22, 21, 23, 24, 15, 17, 16, 18, 19, 0, 2, 1, 3, 4])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_14
lemma sub_28 : SubRefute 11895136 4 :=
  subRefute_perm (M := 11895136) (M' := 236768) (k := 4) (k' := 4)
    (permIndex [1, 0, 3, 2, 4, 16, 15, 18, 17, 19, 21, 20, 23, 22, 24, 6, 5, 8, 7, 9, 11, 10, 13, 12, 14])
    (permIndex [1, 0, 3, 2, 4, 16, 15, 18, 17, 19, 21, 20, 23, 22, 24, 6, 5, 8, 7, 9, 11, 10, 13, 12, 14])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_15
lemma sub_29 : SubRefute 13631917 5 :=
  subRefute_perm (M := 13631917) (M' := 229607) (k := 5) (k' := 5)
    (permIndex [2, 3, 0, 1, 4, 22, 23, 20, 21, 24, 12, 13, 10, 11, 14, 7, 8, 5, 6, 9, 17, 18, 15, 16, 19])
    (permIndex [2, 3, 0, 1, 4, 17, 18, 15, 16, 19, 12, 13, 10, 11, 14, 22, 23, 20, 21, 24, 7, 8, 5, 6, 9])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_14
lemma sub_30 : SubRefute 13644813 4 :=
  subRefute_perm (M := 13644813) (M' := 236768) (k := 4) (k' := 4)
    (permIndex [21, 1, 11, 6, 16, 22, 2, 12, 7, 17, 20, 0, 10, 5, 15, 23, 3, 13, 8, 18, 24, 4, 14, 9, 19])
    (permIndex [11, 1, 6, 16, 21, 13, 3, 8, 18, 23, 12, 2, 7, 17, 22, 14, 4, 9, 19, 24, 10, 0, 5, 15, 20])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_15
lemma sub_31 : SubRefute 13645216 5 :=
  subRefute_perm (M := 13645216) (M' := 229607) (k := 5) (k' := 5)
    (permIndex [12, 13, 10, 11, 14, 22, 23, 20, 21, 24, 2, 3, 0, 1, 4, 7, 8, 5, 6, 9, 17, 18, 15, 16, 19])
    (permIndex [12, 13, 10, 11, 14, 17, 18, 15, 16, 19, 2, 3, 0, 1, 4, 22, 23, 20, 21, 24, 7, 8, 5, 6, 9])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_14
lemma sub_32 : SubRefute 14057485 4 :=
  subRefute_perm (M := 14057485) (M' := 236768) (k := 4) (k' := 4)
    (permIndex [1, 16, 21, 6, 11, 3, 18, 23, 8, 13, 0, 15, 20, 5, 10, 2, 17, 22, 7, 12, 4, 19, 24, 9, 14])
    (permIndex [10, 0, 15, 5, 20, 13, 3, 18, 8, 23, 14, 4, 19, 9, 24, 11, 1, 16, 6, 21, 12, 2, 17, 7, 22])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_15
lemma sub_33 : SubRefute 14070784 4 :=
  subRefute_perm (M := 14070784) (M' := 236768) (k := 4) (k' := 4)
    (permIndex [11, 16, 21, 1, 6, 13, 18, 23, 3, 8, 10, 15, 20, 0, 5, 12, 17, 22, 2, 7, 14, 19, 24, 4, 9])
    (permIndex [13, 3, 18, 8, 23, 14, 4, 19, 9, 24, 10, 0, 15, 5, 20, 11, 1, 16, 6, 21, 12, 2, 17, 7, 22])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_15
lemma sub_34 : SubRefute 14680526 5 :=
  subRefute_perm (M := 14680526) (M' := 229607) (k := 5) (k' := 5)
    (permIndex [7, 8, 6, 5, 9, 22, 23, 21, 20, 24, 12, 13, 11, 10, 14, 2, 3, 1, 0, 4, 17, 18, 16, 15, 19])
    (permIndex [18, 17, 15, 16, 19, 3, 2, 0, 1, 4, 13, 12, 10, 11, 14, 23, 22, 20, 21, 24, 8, 7, 5, 6, 9])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_14
lemma sub_35 : SubRefute 14694414 5 :=
  subRefute_perm (M := 14694414) (M' := 229607) (k := 5) (k' := 5)
    (permIndex [12, 13, 11, 10, 14, 22, 23, 21, 20, 24, 7, 8, 6, 5, 9, 2, 3, 1, 0, 4, 17, 18, 16, 15, 19])
    (permIndex [18, 17, 15, 16, 19, 13, 12, 10, 11, 14, 3, 2, 0, 1, 4, 23, 22, 20, 21, 24, 8, 7, 5, 6, 9])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_14
lemma sub_36 : SubRefute 14694848 4 :=
  subRefute_perm (M := 14694848) (M' := 236768) (k := 4) (k' := 4)
    (permIndex [20, 5, 10, 0, 15, 22, 7, 12, 2, 17, 21, 6, 11, 1, 16, 23, 8, 13, 3, 18, 24, 9, 14, 4, 19])
    (permIndex [3, 13, 8, 18, 23, 1, 11, 6, 16, 21, 2, 12, 7, 17, 22, 4, 14, 9, 19, 24, 0, 10, 5, 15, 20])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_15
lemma sub_37 : SubRefute 15138830 5 :=
  subRefute_perm (M := 15138830) (M' := 360811) (k := 5) (k' := 5)
    (permIndex [18, 17, 15, 16, 19, 3, 2, 0, 1, 4, 8, 7, 5, 6, 9, 23, 22, 20, 21, 24, 13, 12, 10, 11, 14])
    (permIndex [7, 8, 6, 5, 9, 12, 13, 11, 10, 14, 22, 23, 21, 20, 24, 2, 3, 1, 0, 4, 17, 18, 16, 15, 19])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_16
lemma sub_38 : SubRefute 15139264 5 :=
  subRefute_perm (M := 15139264) (M' := 229607) (k := 5) (k' := 5)
    (permIndex [23, 22, 21, 20, 24, 8, 7, 6, 5, 9, 3, 2, 1, 0, 4, 18, 17, 16, 15, 19, 13, 12, 11, 10, 14])
    (permIndex [13, 12, 11, 10, 14, 8, 7, 6, 5, 9, 23, 22, 21, 20, 24, 18, 17, 16, 15, 19, 3, 2, 1, 0, 4])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_14
lemma sub_39 : SubRefute 15153152 5 :=
  subRefute_perm (M := 15153152) (M' := 229607) (k := 5) (k' := 5)
    (permIndex [23, 22, 21, 20, 24, 13, 12, 11, 10, 14, 3, 2, 1, 0, 4, 18, 17, 16, 15, 19, 8, 7, 6, 5, 9])
    (permIndex [13, 12, 11, 10, 14, 23, 22, 21, 20, 24, 8, 7, 6, 5, 9, 18, 17, 16, 15, 19, 3, 2, 1, 0, 4])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_14
lemma sub_40 : SubRefute 19923571 4 :=
  subRefute_perm (M := 19923571) (M' := 11627) (k := 4) (k' := 4)
    (permIndex [0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 20, 21, 22, 24, 23, 10, 11, 12, 14, 13, 15, 16, 17, 19, 18])
    (permIndex [0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 15, 16, 17, 19, 18, 20, 21, 22, 24, 23, 10, 11, 12, 14, 13])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_12
lemma sub_41 : SubRefute 20546144 4 :=
  subRefute_perm (M := 20546144) (M' := 11627) (k := 4) (k' := 4)
    (permIndex [15, 16, 17, 19, 18, 5, 6, 7, 9, 8, 20, 21, 22, 24, 23, 0, 1, 2, 4, 3, 10, 11, 12, 14, 13])
    (permIndex [15, 16, 17, 19, 18, 5, 6, 7, 9, 8, 20, 21, 22, 24, 23, 0, 1, 2, 4, 3, 10, 11, 12, 14, 13])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_12
lemma sub_42 : SubRefute 22020789 4 :=
  subRefute_perm (M := 22020789) (M' := 11627) (k := 4) (k' := 4)
    (permIndex [20, 22, 21, 24, 23, 5, 7, 6, 9, 8, 0, 2, 1, 4, 3, 10, 12, 11, 14, 13, 15, 17, 16, 19, 18])
    (permIndex [10, 12, 11, 14, 13, 5, 7, 6, 9, 8, 15, 17, 16, 19, 18, 20, 22, 21, 24, 23, 0, 2, 1, 4, 3])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_12
lemma sub_43 : SubRefute 22042272 4 :=
  subRefute_perm (M := 22042272) (M' := 11627) (k := 4) (k' := 4)
    (permIndex [20, 22, 21, 24, 23, 5, 7, 6, 9, 8, 10, 12, 11, 14, 13, 0, 2, 1, 4, 3, 15, 17, 16, 19, 18])
    (permIndex [15, 17, 16, 19, 18, 5, 7, 6, 9, 8, 10, 12, 11, 14, 13, 20, 22, 21, 24, 23, 0, 2, 1, 4, 3])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_12
lemma sub_44 : SubRefute 23069398 4 :=
  subRefute_perm (M := 23069398) (M' := 11627) (k := 4) (k' := 4)
    (permIndex [21, 22, 20, 24, 23, 1, 2, 0, 4, 3, 6, 7, 5, 9, 8, 11, 12, 10, 14, 13, 16, 17, 15, 19, 18])
    (permIndex [7, 5, 6, 9, 8, 12, 10, 11, 14, 13, 17, 15, 16, 19, 18, 22, 20, 21, 24, 23, 2, 0, 1, 4, 3])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_12
lemma sub_45 : SubRefute 23091222 4 :=
  subRefute_perm (M := 23091222) (M' := 11627) (k := 4) (k' := 4)
    (permIndex [21, 22, 20, 24, 23, 1, 2, 0, 4, 3, 11, 12, 10, 14, 13, 6, 7, 5, 9, 8, 16, 17, 15, 19, 18])
    (permIndex [7, 5, 6, 9, 8, 17, 15, 16, 19, 18, 12, 10, 11, 14, 13, 22, 20, 21, 24, 23, 2, 0, 1, 4, 3])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_12
lemma sub_46 : SubRefute 28115776 4 :=
  subRefute_perm (M := 28115776) (M' := 11627) (k := 4) (k' := 4)
    (permIndex [6, 8, 5, 9, 7, 16, 18, 15, 19, 17, 21, 23, 20, 24, 22, 1, 3, 0, 4, 2, 11, 13, 10, 14, 12])
    (permIndex [17, 15, 19, 16, 18, 2, 0, 4, 1, 3, 22, 20, 24, 21, 23, 7, 5, 9, 6, 8, 12, 10, 14, 11, 13])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_12
lemma sub_47 : SubRefute 28141568 4 :=
  subRefute_perm (M := 28141568) (M' := 11627) (k := 4) (k' := 4)
    (permIndex [11, 13, 10, 14, 12, 16, 18, 15, 19, 17, 21, 23, 20, 24, 22, 1, 3, 0, 4, 2, 6, 8, 5, 9, 7])
    (permIndex [17, 15, 19, 16, 18, 22, 20, 24, 21, 23, 2, 0, 4, 1, 3, 7, 5, 9, 6, 8, 12, 10, 14, 11, 13])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_12
def inpw_48 : List W := [⟨6,0xf,0x111111,0xe,0x11111e,0,0,0⟩,⟨192,0xff0,0x0,0xff0,0xff0,0,0,0⟩,⟨6144,0xff000,0x0,0xff000,0xff000,0,0,0⟩,⟨196608,0x0,0x666666,0x0,0x666666,0,0,0⟩,⟨6291456,0xf00000,0x888888,0x700000,0x788888,0,0,0⟩,⟨2164802,0xf0f0f0,0x333333,0xc0c0c0,0xc3c3c3,0,0,0⟩,⟨4329604,0xf0f0f,0xcccccc,0x30303,0xc3c3c3,0,0,0⟩]
abbrev fn_48 (k : ℕ) (s : St) : Bool := !noptF 6494406 2103492 4390914 0xffffff 0 k s.ls s.pz s.ws
abbrev rs_48 : List St := (inpw_48.sublists.filter (okRoot 0xffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_48 : checkNode 6494406 2103492 4390914 0xffffff 0 0 4 [] inpw_48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_48 : (rs_48).all (fn_48 4) = true := by decide +kernel
lemma sub_48 : SubRefute 6494406 4 :=
  prove_submat chk_48 (ball_nil) ok_48
lemma sub_49 : SubRefute 32537600 4 :=
  subRefute_perm (M := 32537600) (M' := 6494406) (k := 4) (k' := 4)
    (permIndex [3, 13, 23, 8, 18, 0, 10, 20, 5, 15, 1, 11, 21, 6, 16, 4, 14, 24, 9, 19, 2, 12, 22, 7, 17])
    (permIndex [5, 10, 20, 0, 15, 8, 13, 23, 3, 18, 6, 11, 21, 1, 16, 9, 14, 24, 4, 19, 7, 12, 22, 2, 17])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_48
def inpw_50 : List W := [⟨7,0xff,0x11111111,0xee,0x111111ee,4096,0,4096⟩,⟨224,0xff00,0x22222222,0xdd00,0x2222dd22,0,0,0⟩,⟨7168,0xfff0000,0x0,0xfff0000,0xfff0000,1,0,1⟩,⟨229376,0xf0000000,0xcccccccc,0x30000000,0x3ccccccc,0,0,0⟩,⟨33825,0xf00f000f,0x22222222,0xd00d000d,0xd22d222d,0,0,0⟩,⟨67650,0xf00f00,0x55555555,0xa00a00,0x55a55a55,0,0,0⟩,⟨135300,0xf00f0f0,0x88888888,0x7007070,0x87887878,64,0,64⟩]
abbrev fn_50 (k : ℕ) (s : St) : Bool := !noptF 236775 40133 196642 0xffffffff 133152 k s.ls s.pz s.ws
abbrev rs_50 : List St := (inpw_50.sublists.filter (okRoot 0xffffffff 133152 137312 6)).map (fun l => ⟨0, Nat.sub 137312 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_50 : checkNode 236775 40133 196642 0xffffffff 133152 137312 6 [(229607,6),(101475,5),(236768,5)] inpw_50 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_50 : (rs_50).all (fn_50 6) = true := by decide +kernel
lemma sub_50 : SubRefute 236775 6 :=
  prove_submat chk_50 (ball_cons sub_14 (ball_cons sub_0 (ball_cons sub_15 (ball_nil)))) ok_50
def inpw_51 : List W := [⟨11,0x3f,0xc30c30c3,0x3c,0xc30c30fc,64,0,64⟩,⟨352,0xfc0,0x30c30c30c,0xcc0,0x30c30cccc,0,0,0⟩,⟨11264,0xfff000,0x410410410,0xbef000,0x410bef410,1,0,1⟩,⟨360448,0xfff000000,0x820820820,0x7df000000,0x7df820820,262144,0,262144⟩,⟨33825,0x3f03f03f,0x104104104,0x3b03b03b,0x13b13b13b,0,0,0⟩,⟨67650,0xfc0fc0,0x861861861,0x780780,0x8617a17a1,0,0,0⟩,⟨270600,0xfc0000000,0x69a69a69a,0x940000000,0x95a69a69a,4096,0,4096⟩]
abbrev fn_51 (k : ℕ) (s : St) : Bool := !noptF 372075 298049 74026 0xfffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_51 : List St := (inpw_51.sublists.filter (okRoot 0xfffffffff 8521760 8788000 6)).map (fun l => ⟨0, Nat.sub 8788000 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_51 : checkNode 372075 298049 74026 0xfffffffff 8521760 8788000 6 [(360811,6),(372064,6),(101475,5),(11627,5)] inpw_51 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_51 : (rs_51).all (fn_51 6) = true := by decide +kernel
lemma sub_51 : SubRefute 372075 6 :=
  prove_submat chk_51 (ball_cons sub_16 (ball_cons sub_17 (ball_cons sub_0 (ball_cons sub_12 (ball_nil))))) ok_51
def inpw_52 : List W := [⟨15,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,16777216,0,16777216⟩,⟨480,0xfff000,0x30c30c30c,0xcf3000,0x30ccf330c,0,0,0⟩,⟨491520,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨32801,0x3f00003f,0x104104104,0x3b00003b,0x13b10413b,262144,0,262144⟩,⟨65602,0x3f000,0x451451451,0x2e000,0x45146e451,4096,0,4096⟩,⟨131204,0xfc0fc0,0x820820820,0x7c07c0,0x8207e07e0,64,0,64⟩,⟨262408,0xfc0000000,0x28a28a28a,0xd40000000,0xd4a28a28a,1,0,1⟩]
abbrev fn_52 (k : ℕ) (s : St) : Bool := !noptF 492015 295109 196906 0xfffffffff 545392672 k s.ls s.pz s.ws
abbrev rs_52 : List St := (inpw_52.sublists.filter (okRoot 0xfffffffff 545392672 579213409 7)).map (fun l => ⟨0, Nat.sub 579213409 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_52 : checkNode 492015 295109 196906 0xfffffffff 545392672 579213409 7 [(229607,6),(360811,6),(426413,6),(459214,6),(492000,5)] inpw_52 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_52 : (rs_52).all (fn_52 7) = true := by decide +kernel
lemma sub_52 : SubRefute 492015 7 :=
  prove_submat chk_52 (ball_cons sub_14 (ball_cons sub_16 (ball_cons sub_18 (ball_cons sub_21 (ball_cons sub_1 (ball_nil)))))) ok_52
def inpw_53 : List W := [⟨15,0x3ff,0xc6318c63,0x39c,0xc6318f9c,64,0,64⟩,⟨15360,0x1fffc00,0x108421084,0x1bdec00,0x109bdec84,0,0,0⟩,⟨491520,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨33793,0x3e007c1f,0x0,0x3e007c1f,0x3e007c1f,1,0,1⟩,⟨67586,0xf8000,0x25294a529,0xb0000,0x2529b2529,4096,0,4096⟩,⟨135172,0x1f003e0,0x421084210,0xf001e0,0x420f841f0,0,0,0⟩,⟨270344,0x7c0000000,0x18c6318c6,0x640000000,0x64c6318c6,0,0,0⟩]
abbrev fn_53 (k : ℕ) (s : St) : Bool := !noptF 506895 302085 204810 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev rs_53 : List St := (inpw_53.sublists.filter (okRoot 0x7ffffffff 133152 137312 6)).map (fun l => ⟨0, Nat.sub 137312 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_53 : checkNode 506895 302085 204810 0x7ffffffff 133152 137312 6 [(473102,6),(506880,5),(439309,5)] inpw_53 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_53 : (rs_53).all (fn_53 6) = true := by decide +kernel
lemma sub_53 : SubRefute 506895 6 :=
  prove_submat chk_53 (ball_cons sub_22 (ball_cons sub_2 (ball_cons sub_19 (ball_nil)))) ok_53
def inpw_54 : List W := [⟨480,0x3ff,0xc6318c63,0x39c,0xc6318f9c,262144,0,262144⟩,⟨15360,0x1fffc00,0x108421084,0x1bdec00,0x109bdec84,4096,0,4096⟩,⟨491520,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨33824,0x3e007c00,0x42108421,0x3c007800,0x7c10f821,0,0,0⟩,⟨67648,0xf801f,0x210842108,0xb8017,0x2108ba117,64,0,64⟩,⟨135296,0x1f003e0,0x421084210,0xf001e0,0x420f841f0,1,0,1⟩,⟨270592,0x7c0000000,0x18c6318c6,0x640000000,0x64c6318c6,16777216,0,16777216⟩]
abbrev fn_54 (k : ℕ) (s : St) : Bool := !noptF 507360 302272 205088 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev rs_54 : List St := (inpw_54.sublists.filter (okRoot 0x7ffffffff 545392672 562436128 6)).map (fun l => ⟨0, Nat.sub 562436128 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_54 : checkNode 507360 302272 205088 0x7ffffffff 545392672 562436128 6 [(372064,6),(439712,6),(492000,5),(506880,5),(236768,5)] inpw_54 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_54 : (rs_54).all (fn_54 6) = true := by decide +kernel
lemma sub_54 : SubRefute 507360 6 :=
  prove_submat chk_54 (ball_cons sub_17 (ball_cons sub_20 (ball_cons sub_1 (ball_cons sub_2 (ball_cons sub_15 (ball_nil)))))) ok_54
def inpw_55 : List W := [⟨23,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0,0,0⟩,⟨736,0xfffc000,0xc183060c,0xe7cc000,0xce7cc60c,0,0,0⟩,⟨753664,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0,0,0⟩,⟨32801,0x7f000007f,0x40810204,0x7b000007b,0x7b081027b,0,0,0⟩,⟨65602,0x1fc000,0x112244891,0x1b8000,0x1123b8891,64,0,64⟩,⟨131204,0xfe03f80,0x204081020,0xbe02f80,0x20be82fa0,0,0,0⟩,⟨524816,0x0,0x4a952a54a,0x0,0x4a952a54a,1,0,1⟩]
abbrev fn_55 (k : ℕ) (s : St) : Bool := !noptF 754423 32965 721458 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev rs_55 : List St := (inpw_55.sublists.filter (okRoot 0x7ffffffff 2080 2144 6)).map (fun l => ⟨0, Nat.sub 2144 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_55 : checkNode 754423 32965 721458 0x7ffffffff 2080 2144 6 [(229607,6),(688821,5)] inpw_55 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_55 : (rs_55).all (fn_55 6) = true := by decide +kernel
lemma sub_55 : SubRefute 754423 6 :=
  prove_submat chk_55 (ball_cons sub_14 (ball_cons sub_24 (ball_nil))) ok_55
def inpw_56 : List W := [⟨23,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,⟨23552,0x3ffff000,0x104104104,0x3befb000,0x13befb104,0,0,0⟩,⟨753664,0xfc0000000,0xe38e38e38,0x1c0000000,0x1f8e38e38,0,0,0⟩,⟨33793,0xfc003f03f,0x0,0xfc003f03f,0xfc003f03f,0,0,0⟩,⟨67586,0xfc0000,0x249249249,0xd80000,0x249d89249,0,0,0⟩,⟨135172,0x3f000fc0,0x410410410,0x2f000bc0,0x42f410bd0,0,0,0⟩,⟨540688,0x0,0x9a69a69a6,0x0,0x9a69a69a6,0,0,0⟩]
abbrev fn_56 (k : ℕ) (s : St) : Bool := !noptF 777239 39941 737298 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_56 : List St := (inpw_56.sublists.filter (okRoot 0xfffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_56 : checkNode 777239 39941 737298 0xfffffffff 0 0 4 [] inpw_56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_56 : (rs_56).all (fn_56 4) = true := by decide +kernel
lemma sub_56 : SubRefute 777239 4 :=
  prove_submat chk_56 (ball_nil) ok_56
def inpw_57 : List W := [⟨736,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,⟨23552,0x3ffff000,0x104104104,0x3befb000,0x13befb104,0,0,0⟩,⟨753664,0xfc0000000,0xe38e38e38,0x1c0000000,0x1f8e38e38,0,0,0⟩,⟨33824,0xfc003f000,0x41041041,0xf8003e000,0xf8107e041,0,0,0⟩,⟨67648,0xfc003f,0x208208208,0xdc0037,0x208dc8237,4096,0,4096⟩,⟨135296,0x3f000fc0,0x410410410,0x2f000bc0,0x42f410bd0,64,0,64⟩,⟨541184,0x0,0x9a69a69a6,0x0,0x9a69a69a6,1,0,1⟩]
abbrev fn_57 (k : ℕ) (s : St) : Bool := !noptF 777952 40128 737824 0xfffffffff 133152 k s.ls s.pz s.ws
abbrev rs_57 : List St := (inpw_57.sublists.filter (okRoot 0xfffffffff 133152 133152 5)).map (fun l => ⟨0, Nat.sub 133152 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_57 : checkNode 777952 40128 737824 0xfffffffff 133152 133152 5 [(236768,5),(642656,5),(710304,5)] inpw_57 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_57 : (rs_57).all (fn_57 5) = true := by decide +kernel
lemma sub_57 : SubRefute 777952 5 :=
  prove_submat chk_57 (ball_cons sub_15 (ball_cons sub_23 (ball_cons sub_25 (ball_nil)))) ok_57
lemma sub_58 : SubRefute 913248 6 :=
  subRefute_perm (M := 913248) (M' := 754423) (k := 6) (k' := 6)
    (permIndex [11, 13, 10, 12, 14, 16, 18, 15, 17, 19, 1, 3, 0, 2, 4, 6, 8, 5, 7, 9, 21, 23, 20, 22, 24])
    (permIndex [12, 10, 13, 11, 14, 17, 15, 18, 16, 19, 2, 0, 3, 1, 4, 7, 5, 8, 6, 9, 22, 20, 23, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_55
lemma sub_59 : SubRefute 951229 6 :=
  subRefute_perm (M := 951229) (M' := 754423) (k := 6) (k' := 6)
    (permIndex [2, 3, 0, 1, 4, 17, 18, 15, 16, 19, 12, 13, 10, 11, 14, 7, 8, 5, 6, 9, 22, 23, 20, 21, 24])
    (permIndex [2, 3, 0, 1, 4, 17, 18, 15, 16, 19, 12, 13, 10, 11, 14, 7, 8, 5, 6, 9, 22, 23, 20, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_55
lemma sub_60 : SubRefute 980896 6 :=
  subRefute_perm (M := 980896) (M' := 754423) (k := 6) (k' := 6)
    (permIndex [12, 13, 10, 11, 14, 17, 18, 15, 16, 19, 2, 3, 0, 1, 4, 7, 8, 5, 6, 9, 22, 23, 20, 21, 24])
    (permIndex [12, 13, 10, 11, 14, 17, 18, 15, 16, 19, 2, 3, 0, 1, 4, 7, 8, 5, 6, 9, 22, 23, 20, 21, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_55
def inpw_61 : List W := [⟨960,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0,0,0⟩,⟨30720,0xfffc000,0xc183060c,0xe7cc000,0xce7cc60c,0,0,0⟩,⟨983040,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0,0,0⟩,⟨67648,0x1fc07f,0x102040810,0x1bc06f,0x1021bc86f,0,0,0⟩,⟨135296,0xfe03f80,0x204081020,0xbe02f80,0x20be82fa0,0,0,0⟩,⟨270592,0x7f0000000,0x50a14285,0x7a0000000,0x7a0a14285,0,0,0⟩,⟨541184,0x0,0x4a952a54a,0x0,0x4a952a54a,0,0,0⟩]
abbrev fn_61 (k : ℕ) (s : St) : Bool := !noptF 1014720 268480 746240 0x7ffffffff 0 k s.ls s.pz s.ws
abbrev rs_61 : List St := (inpw_61.sublists.filter (okRoot 0x7ffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_61 : checkNode 1014720 268480 746240 0x7ffffffff 0 0 4 [] inpw_61 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_61 : (rs_61).all (fn_61 4) = true := by decide +kernel
lemma sub_61 : SubRefute 1014720 4 :=
  prove_submat chk_61 (ball_nil) ok_61
def inpw_62 : List W := [⟨7,0x3ff,0x42108421,0x3de,0x421087de,4096,0,4096⟩,⟨224,0xffc00,0x84210842,0xef400,0x842ef442,0,0,0⟩,⟨229376,0x1f00000,0x318c6318c,0x1300000,0x31936318c,64,0,64⟩,⟨7340032,0x7fe000000,0x421084210,0x3de000000,0x3df084210,1,0,1⟩,⟨1081377,0x3ff0001f,0x84210842,0x3bd0001d,0xbbd1085d,0,0,0⟩,⟨2162754,0x7c0007c00,0x14a5294a5,0x680006800,0x68a52e8a5,16777216,0,16777216⟩,⟨4325508,0xf83e0,0x6318c6318,0x380e0,0x63183e0f8,262144,0,262144⟩]
abbrev fn_62 (k : ℕ) (s : St) : Bool := !noptF 7569639 3178693 4390946 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev rs_62 : List St := (inpw_62.sublists.filter (okRoot 0x7ffffffff 545392672 562432032 6)).map (fun l => ⟨0, Nat.sub 562432032 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_62 : checkNode 7569639 3178693 4390946 0x7ffffffff 545392672 562432032 6 [(229607,6),(7340263,6),(7569632,6),(3244131,5),(5406885,5)] inpw_62 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_62 : (rs_62).all (fn_62 6) = true := by decide +kernel
lemma sub_62 : SubRefute 7569639 6 :=
  prove_submat chk_62 (ball_cons sub_14 (ball_cons sub_26 (ball_cons sub_27 (ball_cons sub_3 (ball_cons sub_4 (ball_nil)))))) ok_62
def inpw_63 : List W := [⟨7,0xff,0x11111111,0xee,0x111111ee,0,0,0⟩,⟨7168,0xfff00,0x0,0xfff00,0xfff00,0,0,0⟩,⟨229376,0xf00000,0x66666666,0x900000,0x66966666,0,0,0⟩,⟨7340032,0xff000000,0x88888888,0x77000000,0x77888888,0,0,0⟩,⟨1082369,0xff00f0f,0x0,0xff00f0f,0xff00f0f,0,0,0⟩,⟨2164738,0xf000f000,0x33333333,0xc000c000,0xc333c333,0,0,0⟩,⟨4329476,0xf00f0,0xcccccccc,0x30030,0xccc3cc3c,0,0,0⟩]
abbrev fn_63 (k : ℕ) (s : St) : Bool := !noptF 7576583 3185669 4390914 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_63 : List St := (inpw_63.sublists.filter (okRoot 0xffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_63 : checkNode 7576583 3185669 4390914 0xffffffff 0 0 4 [] inpw_63 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_63 : (rs_63).all (fn_63 4) = true := by decide +kernel
lemma sub_63 : SubRefute 7576583 4 :=
  prove_submat chk_63 (ball_nil) ok_63
lemma sub_64 : SubRefute 7576800 6 :=
  subRefute_perm (M := 7576800) (M' := 236775) (k := 6) (k' := 6)
    (permIndex [20, 22, 21, 23, 24, 5, 7, 6, 8, 9, 10, 12, 11, 13, 14, 15, 17, 16, 18, 19, 0, 2, 1, 3, 4])
    (permIndex [20, 22, 21, 23, 24, 5, 7, 6, 8, 9, 10, 12, 11, 13, 14, 15, 17, 16, 18, 19, 0, 2, 1, 3, 4])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_50
def inpw_65 : List W := [⟨11,0x1f,0xc6318c63,0x1c,0xc6318c7c,0,0,0⟩,⟨352,0x3e0,0x318c6318c,0x260,0x318c6326c,0,0,0⟩,⟨11264,0xffc00,0x421084210,0x7bc00,0x42107be10,0,0,0⟩,⟨11534336,0x7fff00000,0x0,0x7fff00000,0x7fff00000,1,0,1⟩,⟨1049633,0x1f07c1f,0x108421084,0x1b06c1b,0x109b26c9b,0,0,0⟩,⟨2099266,0x3e0f83e0,0x42108421,0x3c0f03c0,0x7c1f07c1,0,0,0⟩,⟨8397064,0x7c0000000,0x6b5ad6b5a,0x140000000,0x175ad6b5a,0,0,0⟩]
abbrev fn_65 (k : ℕ) (s : St) : Bool := !noptF 11545963 11537473 8490 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_65 : List St := (inpw_65.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_65 : checkNode 11545963 11537473 8490 0x7ffffffff 32 32 5 [(11627,5)] inpw_65 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_65 : (rs_65).all (fn_65 5) = true := by decide +kernel
lemma sub_65 : SubRefute 11545963 5 :=
  prove_submat chk_65 (ball_cons sub_12 (ball_nil)) ok_65
lemma sub_66 : SubRefute 11895147 6 :=
  subRefute_perm (M := 11895147) (M' := 506895) (k := 6) (k' := 6)
    (permIndex [23, 3, 18, 8, 13, 22, 2, 17, 7, 12, 20, 0, 15, 5, 10, 21, 1, 16, 6, 11, 24, 4, 19, 9, 14])
    (permIndex [11, 16, 6, 1, 21, 13, 18, 8, 3, 23, 14, 19, 9, 4, 24, 12, 17, 7, 2, 22, 10, 15, 5, 0, 20])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_53
lemma sub_67 : SubRefute 11906059 4 :=
  subRefute_perm (M := 11906059) (M' := 7576583) (k := 4) (k' := 4)
    (permIndex [15, 16, 18, 17, 19, 5, 6, 8, 7, 9, 20, 21, 23, 22, 24, 0, 1, 3, 2, 4, 10, 11, 13, 12, 14])
    (permIndex [15, 16, 18, 17, 19, 5, 6, 8, 7, 9, 20, 21, 23, 22, 24, 0, 1, 3, 2, 4, 10, 11, 13, 12, 14])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_63
lemma sub_68 : SubRefute 11906400 6 :=
  subRefute_perm (M := 11906400) (M' := 236775) (k := 6) (k' := 6)
    (permIndex [11, 13, 10, 12, 14, 16, 18, 15, 17, 19, 21, 23, 20, 22, 24, 6, 8, 5, 7, 9, 1, 3, 0, 2, 4])
    (permIndex [22, 20, 23, 21, 24, 17, 15, 18, 16, 19, 2, 0, 3, 1, 4, 7, 5, 8, 6, 9, 12, 10, 13, 11, 14])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_50
lemma sub_69 : SubRefute 14057901 6 :=
  subRefute_perm (M := 14057901) (M' := 507360) (k := 6) (k' := 6)
    (permIndex [1, 16, 21, 6, 11, 3, 18, 23, 8, 13, 0, 15, 20, 5, 10, 2, 17, 22, 7, 12, 4, 19, 24, 9, 14])
    (permIndex [10, 0, 15, 5, 20, 13, 3, 18, 8, 23, 14, 4, 19, 9, 24, 11, 1, 16, 6, 21, 12, 2, 17, 7, 22])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_54
def inpw_70 : List W := [⟨13,0xff,0x11111111,0xee,0x111111ee,16777216,0,16777216⟩,⟨13312,0xff00,0x22222222,0xdd00,0x2222dd22,262144,0,262144⟩,⟨425984,0xff0000,0x44444444,0xbb0000,0x44bb4444,4096,0,4096⟩,⟨13631488,0xff000000,0x88888888,0x77000000,0x77888888,64,0,64⟩,⟨1082369,0xf0f0f0f,0x0,0xf0f0f0f,0xf0f0f0f,1,0,1⟩,⟨4329476,0xf0f0,0xcccccccc,0x3030,0xcccc3c3c,0,0,0⟩,⟨8658952,0xf0f00000,0x33333333,0xc0c00000,0xc3c33333,0,0,0⟩]
abbrev fn_70 (k : ℕ) (s : St) : Bool := !noptF 14070797 9737221 4333576 0xffffffff 545392672 k s.ls s.pz s.ws
abbrev rs_70 : List St := (inpw_70.sublists.filter (okRoot 0xffffffff 545392672 545392672 5)).map (fun l => ⟨0, Nat.sub 545392672 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_70 : checkNode 14070797 9737221 4333576 0xffffffff 545392672 545392672 5 [(12988428,5),(439309,5),(13644813,5),(14057485,5),(14070784,5)] inpw_70 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_70 : (rs_70).all (fn_70 5) = true := by decide +kernel
lemma sub_70 : SubRefute 14070797 5 :=
  prove_submat chk_70 (ball_cons sub_8 (ball_cons sub_19 (ball_cons sub_30 (ball_cons sub_32 (ball_cons sub_33 (ball_nil)))))) ok_70
lemma sub_71 : SubRefute 14071200 6 :=
  subRefute_perm (M := 14071200) (M' := 507360) (k := 6) (k' := 6)
    (permIndex [11, 16, 21, 6, 1, 13, 18, 23, 8, 3, 10, 15, 20, 5, 0, 12, 17, 22, 7, 2, 14, 19, 24, 9, 4])
    (permIndex [14, 4, 19, 9, 24, 13, 3, 18, 8, 23, 10, 0, 15, 5, 20, 11, 1, 16, 6, 21, 12, 2, 17, 7, 22])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_54
lemma sub_72 : SubRefute 15139278 7 :=
  subRefute_perm (M := 15139278) (M' := 492015) (k := 7) (k' := 7)
    (permIndex [21, 1, 6, 16, 11, 22, 2, 7, 17, 12, 20, 0, 5, 15, 10, 23, 3, 8, 18, 13, 24, 4, 9, 19, 14])
    (permIndex [11, 1, 6, 16, 21, 12, 2, 7, 17, 22, 14, 4, 9, 19, 24, 13, 3, 8, 18, 23, 10, 0, 5, 15, 20])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_52
lemma sub_73 : SubRefute 15153166 7 :=
  subRefute_perm (M := 15153166) (M' := 492015) (k := 7) (k' := 7)
    (permIndex [21, 1, 11, 16, 6, 22, 2, 12, 17, 7, 20, 0, 10, 15, 5, 23, 3, 13, 18, 8, 24, 4, 14, 19, 9])
    (permIndex [11, 1, 6, 16, 21, 14, 4, 9, 19, 24, 12, 2, 7, 17, 22, 13, 3, 8, 18, 23, 10, 0, 5, 15, 20])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_52
lemma sub_74 : SubRefute 15153600 6 :=
  subRefute_perm (M := 15153600) (M' := 507360) (k := 6) (k' := 6)
    (permIndex [20, 5, 10, 15, 0, 22, 7, 12, 17, 2, 21, 6, 11, 16, 1, 23, 8, 13, 18, 3, 24, 9, 14, 19, 4])
    (permIndex [4, 14, 9, 19, 24, 1, 11, 6, 16, 21, 2, 12, 7, 17, 22, 3, 13, 8, 18, 23, 0, 10, 5, 15, 20])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_54
lemma sub_75 : SubRefute 15729135 6 :=
  subRefute_perm (M := 15729135) (M' := 7569639) (k := 6) (k' := 6)
    (permIndex [21, 1, 6, 11, 16, 22, 2, 7, 12, 17, 24, 4, 9, 14, 19, 23, 3, 8, 13, 18, 20, 0, 5, 10, 15])
    (permIndex [21, 1, 6, 16, 11, 22, 2, 7, 17, 12, 23, 3, 8, 18, 13, 24, 4, 9, 19, 14, 20, 0, 5, 15, 10])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_62
lemma sub_76 : SubRefute 15744015 6 :=
  subRefute_perm (M := 15744015) (M' := 236775) (k := 6) (k' := 6)
    (permIndex [21, 1, 11, 6, 16, 22, 2, 12, 7, 17, 20, 0, 10, 5, 15, 23, 3, 13, 8, 18, 24, 4, 14, 9, 19])
    (permIndex [11, 1, 6, 16, 21, 13, 3, 8, 18, 23, 12, 2, 7, 17, 22, 14, 4, 9, 19, 24, 10, 0, 5, 15, 20])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_50
lemma sub_77 : SubRefute 15744480 6 :=
  subRefute_perm (M := 15744480) (M' := 236775) (k := 6) (k' := 6)
    (permIndex [20, 5, 10, 0, 15, 22, 7, 12, 2, 17, 21, 6, 11, 1, 16, 23, 8, 13, 3, 18, 24, 9, 14, 4, 19])
    (permIndex [3, 13, 8, 18, 23, 1, 11, 6, 16, 21, 2, 12, 7, 17, 22, 4, 14, 9, 19, 24, 0, 10, 5, 15, 20])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_50
lemma sub_78 : SubRefute 16220175 6 :=
  subRefute_perm (M := 16220175) (M' := 506895) (k := 6) (k' := 6)
    (permIndex [15, 16, 18, 17, 19, 5, 6, 8, 7, 9, 20, 21, 23, 22, 24, 0, 1, 3, 2, 4, 10, 11, 13, 12, 14])
    (permIndex [15, 16, 18, 17, 19, 5, 6, 8, 7, 9, 20, 21, 23, 22, 24, 0, 1, 3, 2, 4, 10, 11, 13, 12, 14])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_53
lemma sub_79 : SubRefute 16220640 6 :=
  subRefute_perm (M := 16220640) (M' := 507360) (k := 6) (k' := 6)
    (permIndex [1, 0, 3, 2, 4, 16, 15, 18, 17, 19, 21, 20, 23, 22, 24, 6, 5, 8, 7, 9, 11, 10, 13, 12, 14])
    (permIndex [1, 0, 3, 2, 4, 16, 15, 18, 17, 19, 21, 20, 23, 22, 24, 6, 5, 8, 7, 9, 11, 10, 13, 12, 14])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_54
lemma sub_80 : SubRefute 16235520 6 :=
  subRefute_perm (M := 16235520) (M' := 236775) (k := 6) (k' := 6)
    (permIndex [11, 16, 21, 1, 6, 13, 18, 23, 3, 8, 10, 15, 20, 0, 5, 12, 17, 22, 2, 7, 14, 19, 24, 4, 9])
    (permIndex [13, 3, 18, 8, 23, 14, 4, 19, 9, 24, 10, 0, 15, 5, 20, 11, 1, 16, 6, 21, 12, 2, 17, 7, 22])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_50
def inpw_81 : List W := [⟨23,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,⟨736,0xfff000,0x30c30c30c,0xcf3000,0x30ccf330c,0,0,0⟩,⟨24117248,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨1048609,0x3f00003f,0x104104104,0x3b00003b,0x13b10413b,262144,0,262144⟩,⟨2097218,0xfc003f000,0x41041041,0xf8003e000,0xf8107e041,4096,0,4096⟩,⟨4194436,0xfc0fc0,0x410410410,0xbc0bc0,0x410bd0bd0,64,0,64⟩,⟨16777744,0x0,0xaaaaaaaaa,0x0,0xaaaaaaaaa,1,0,1⟩]
abbrev fn_81 (k : ℕ) (s : St) : Bool := !noptF 24118007 3145925 20972082 0xfffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_81 : List St := (inpw_81.sublists.filter (okRoot 0xfffffffff 8521760 8788064 6)).map (fun l => ⟨0, Nat.sub 8788064 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_81 : checkNode 24118007 3145925 20972082 0xfffffffff 8521760 8788064 6 [(7340263,6),(19923571,5),(22020789,5),(23069398,5)] inpw_81 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_81 : (rs_81).all (fn_81 6) = true := by decide +kernel
lemma sub_81 : SubRefute 24118007 6 :=
  prove_submat chk_81 (ball_cons sub_26 (ball_cons sub_40 (ball_cons sub_42 (ball_cons sub_44 (ball_nil))))) ok_81
lemma sub_82 : SubRefute 24871648 6 :=
  subRefute_perm (M := 24871648) (M' := 754423) (k := 6) (k' := 6)
    (permIndex [20, 22, 21, 23, 24, 5, 7, 6, 8, 9, 0, 2, 1, 3, 4, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14])
    (permIndex [10, 12, 11, 13, 14, 5, 7, 6, 8, 9, 20, 22, 21, 23, 24, 15, 17, 16, 18, 19, 0, 2, 1, 3, 4])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_55
lemma sub_83 : SubRefute 24894464 4 :=
  subRefute_perm (M := 24894464) (M' := 777239) (k := 4) (k' := 4)
    (permIndex [20, 22, 21, 23, 24, 0, 2, 1, 3, 4, 10, 12, 11, 13, 14, 15, 17, 16, 18, 19, 5, 7, 6, 8, 9])
    (permIndex [5, 7, 6, 8, 9, 20, 22, 21, 23, 24, 10, 12, 11, 13, 14, 15, 17, 16, 18, 19, 0, 2, 1, 3, 4])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_56
def inpw_84 : List W := [⟨27,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨864,0x3f80,0x3870e1c38,0x2380,0x3870e23b8,0,0,0⟩,⟨28311552,0x7ffffc000,0x408102040,0x3f7efc000,0x3f7efe040,0,0,0⟩,⟨1048609,0x1fc07f,0x81020408,0x1dc077,0x811dc477,0,0,0⟩,⟨2097218,0xfe03f80,0x10204081,0xfc03f00,0x1fc07f01,0,0,0⟩,⟨8388872,0x7f0000000,0x122448912,0x6d0000000,0x6d2448912,1,0,1⟩,⟨16777744,0x0,0x64c993264,0x0,0x64c993264,0,0,0⟩]
abbrev fn_84 (k : ℕ) (s : St) : Bool := !noptF 28312443 11534401 16778042 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_84 : List St := (inpw_84.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_84 : checkNode 28312443 11534401 16778042 0x7ffffffff 32 32 5 [(19923571,5)] inpw_84 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_84 : (rs_84).all (fn_84 5) = true := by decide +kernel
lemma sub_84 : SubRefute 28312443 5 :=
  prove_submat chk_84 (ball_cons sub_40 (ball_nil)) ok_84
lemma sub_85 : SubRefute 28339227 4 :=
  subRefute_perm (M := 28339227) (M' := 777239) (k := 4) (k' := 4)
    (permIndex [10, 13, 11, 12, 14, 5, 8, 6, 7, 9, 20, 23, 21, 22, 24, 0, 3, 1, 2, 4, 15, 18, 16, 17, 19])
    (permIndex [15, 17, 18, 16, 19, 5, 7, 8, 6, 9, 0, 2, 3, 1, 4, 20, 22, 23, 21, 24, 10, 12, 13, 11, 14])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_56
lemma sub_86 : SubRefute 28340064 4 :=
  subRefute_perm (M := 28340064) (M' := 777239) (k := 4) (k' := 4)
    (permIndex [11, 13, 10, 12, 14, 1, 3, 0, 2, 4, 21, 23, 20, 22, 24, 6, 8, 5, 7, 9, 16, 18, 15, 17, 19])
    (permIndex [7, 5, 8, 6, 9, 17, 15, 18, 16, 19, 2, 0, 3, 1, 4, 22, 20, 23, 21, 24, 12, 10, 13, 11, 14])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_56
lemma sub_87 : SubRefute 29196315 4 :=
  subRefute_perm (M := 29196315) (M' := 777239) (k := 4) (k' := 4)
    (permIndex [15, 16, 18, 17, 19, 5, 6, 8, 7, 9, 20, 21, 23, 22, 24, 0, 1, 3, 2, 4, 10, 11, 13, 12, 14])
    (permIndex [15, 16, 18, 17, 19, 5, 6, 8, 7, 9, 20, 21, 23, 22, 24, 0, 1, 3, 2, 4, 10, 11, 13, 12, 14])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_56
lemma sub_88 : SubRefute 29197152 5 :=
  subRefute_perm (M := 29197152) (M' := 777952) (k := 5) (k' := 5)
    (permIndex [1, 0, 3, 2, 4, 16, 15, 18, 17, 19, 21, 20, 23, 22, 24, 6, 5, 8, 7, 9, 11, 10, 13, 12, 14])
    (permIndex [1, 0, 3, 2, 4, 16, 15, 18, 17, 19, 21, 20, 23, 22, 24, 6, 5, 8, 7, 9, 11, 10, 13, 12, 14])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_57
lemma sub_89 : SubRefute 30409661 6 :=
  subRefute_perm (M := 30409661) (M' := 754423) (k := 6) (k' := 6)
    (permIndex [2, 3, 0, 1, 4, 22, 23, 20, 21, 24, 12, 13, 10, 11, 14, 7, 8, 5, 6, 9, 17, 18, 15, 16, 19])
    (permIndex [2, 3, 0, 1, 4, 17, 18, 15, 16, 19, 12, 13, 10, 11, 14, 22, 23, 20, 21, 24, 7, 8, 5, 6, 9])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_55
lemma sub_90 : SubRefute 30439328 6 :=
  subRefute_perm (M := 30439328) (M' := 754423) (k := 6) (k' := 6)
    (permIndex [12, 13, 10, 11, 14, 22, 23, 20, 21, 24, 2, 3, 0, 1, 4, 7, 8, 5, 6, 9, 17, 18, 15, 16, 19])
    (permIndex [12, 13, 10, 11, 14, 17, 18, 15, 16, 19, 2, 3, 0, 1, 4, 22, 23, 20, 21, 24, 7, 8, 5, 6, 9])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_55
lemma sub_91 : SubRefute 31359904 4 :=
  subRefute_perm (M := 31359904) (M' := 1014720) (k := 4) (k' := 4)
    (permIndex [1, 0, 3, 2, 4, 16, 15, 18, 17, 19, 21, 20, 23, 22, 24, 6, 5, 8, 7, 9, 11, 10, 13, 12, 14])
    (permIndex [1, 0, 3, 2, 4, 16, 15, 18, 17, 19, 21, 20, 23, 22, 24, 6, 5, 8, 7, 9, 11, 10, 13, 12, 14])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_61
lemma sub_92 : SubRefute 31458270 6 :=
  subRefute_perm (M := 31458270) (M' := 754423) (k := 6) (k' := 6)
    (permIndex [7, 8, 6, 5, 9, 22, 23, 21, 20, 24, 12, 13, 11, 10, 14, 2, 3, 1, 0, 4, 17, 18, 16, 15, 19])
    (permIndex [18, 17, 15, 16, 19, 3, 2, 0, 1, 4, 13, 12, 10, 11, 14, 23, 22, 20, 21, 24, 8, 7, 5, 6, 9])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_55
lemma sub_93 : SubRefute 31488030 6 :=
  subRefute_perm (M := 31488030) (M' := 754423) (k := 6) (k' := 6)
    (permIndex [12, 13, 11, 10, 14, 22, 23, 21, 20, 24, 7, 8, 6, 5, 9, 2, 3, 1, 0, 4, 17, 18, 16, 15, 19])
    (permIndex [18, 17, 15, 16, 19, 13, 12, 10, 11, 14, 3, 2, 0, 1, 4, 23, 22, 20, 21, 24, 8, 7, 5, 6, 9])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_55
lemma sub_94 : SubRefute 32441280 6 :=
  subRefute_perm (M := 32441280) (M' := 754423) (k := 6) (k' := 6)
    (permIndex [23, 22, 21, 20, 24, 8, 7, 6, 5, 9, 3, 2, 1, 0, 4, 18, 17, 16, 15, 19, 13, 12, 11, 10, 14])
    (permIndex [13, 12, 11, 10, 14, 8, 7, 6, 5, 9, 23, 22, 21, 20, 24, 18, 17, 16, 15, 19, 3, 2, 1, 0, 4])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_55
lemma sub_95 : SubRefute 32471040 6 :=
  subRefute_perm (M := 32471040) (M' := 754423) (k := 6) (k' := 6)
    (permIndex [23, 22, 21, 20, 24, 13, 12, 11, 10, 14, 3, 2, 1, 0, 4, 18, 17, 16, 15, 19, 8, 7, 6, 5, 9])
    (permIndex [13, 12, 11, 10, 14, 23, 22, 21, 20, 24, 8, 7, 6, 5, 9, 18, 17, 16, 15, 19, 3, 2, 1, 0, 4])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_55
def inpw_96 : List W := [⟨31,0xffff,0x7070707070707,0xf8f8,0x707070707f8f8,0,0,0⟩,⟨992,0xffff0000,0x38383838383838,0xc7c70000,0x383838c7c73838,0,0,0⟩,⟨31744,0xffffff00000000,0xc0c0c0c0c0c0c0,0x3f3f3f00000000,0x3f3f3fc0c0c0c0,0,0,0⟩,⟨1057,0xff000000ff,0x8080808080808,0xf7000000f7,0x808f7080808f7,0,0,0⟩,⟨2114,0xff0000ff0000,0x1010101010101,0xfe0000fe0000,0x1fe0101fe0101,0,0,0⟩,⟨4228,0xff0000ff00ff00,0x0,0xff0000ff00ff00,0xff0000ff00ff00,65,0,65⟩,⟨8456,0x0,0x52525252525252,0x0,0x52525252525252,64,0,64⟩,⟨16912,0x0,0xa4a4a4a4a4a4a4,0x0,0xa4a4a4a4a4a4a4,1,0,1⟩]
abbrev fn_96 (k : ℕ) (s : St) : Bool := !noptF 32767 7365 25402 0xffffffffffffff 2080 k s.ls s.pz s.ws
abbrev rs_96 : List St := (inpw_96.sublists.filter (okRoot 0xffffffffffffff 2080 2080 5)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_96 : checkNode 32767 7365 25402 0xffffffffffffff 2080 2080 5 [(11627,5),(20083,5)] inpw_96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_96 : (rs_96).all (fn_96 5) = true := by decide +kernel
lemma sub_96 : SubRefute 32767 5 :=
  prove_submat chk_96 (ball_cons sub_12 (ball_cons sub_13 (ball_nil))) ok_96
def inpw_97 : List W := [⟨992,0xffff,0x7070707070707,0xf8f8,0x707070707f8f8,4398046511104,0,4398046511104⟩,⟨31744,0xffffff0000,0x18181818181818,0xe7e7e70000,0x1818e7e7e71818,68719476736,0,68719476736⟩,⟨1015808,0xffff0000000000,0xe0e0e0e0e0e0e0,0x1f1f0000000000,0x1f1fe0e0e0e0e0,0,0,0⟩,⟨33824,0xff0000ff0000,0x1010101010101,0xfe0000fe0000,0x1fe0101fe0101,73786976294838206464,0,73786976294838206464⟩,⟨67648,0xff0000ff,0x20202020202020,0xdf0000df,0x202020df2020df,1152921504623628288,0,1152921504623628288⟩,⟨135296,0xff0000ff00,0x40404040404040,0xbf0000bf00,0x4040bf4040bf40,18014398509744192,0,18014398509744192⟩,⟨270592,0xff000000000000,0xa0a0a0a0a0a0a,0xf5000000000000,0xf50a0a0a0a0a0a,1171217379166781440,0,1171217379166781440⟩,⟨541184,0x0,0x94949494949494,0x0,0x94949494949494,285941759737857,0,285941759737857⟩]
abbrev fn_97 (k : ℕ) (s : St) : Bool := !noptF 1048544 302272 746272 0xffffffffffffff 2398662340505216616480 k s.ls s.pz s.ws
abbrev rs_97 : List St := (inpw_97.sublists.filter (okRoot 0xffffffffffffff 2398662340505216616480 2548578736785701865504 7)).map (fun l => ⟨0, Nat.sub 2548578736785701865504 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_97 : checkNode 1048544 302272 746272 0xffffffffffffff 2398662340505216616480 2548578736785701865504 7 [(507360,7),(913248,7),(980896,7),(372064,6),(439712,6),(777952,6),(492000,5),(506880,5),(236768,5),(642656,5),(710304,5),(1014720,5)] inpw_97 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_97 : (rs_97).all (fn_97 7) = true := by decide +kernel
lemma sub_97 : SubRefute 1048544 7 :=
  prove_submat chk_97 (ball_cons sub_54 (ball_cons sub_58 (ball_cons sub_60 (ball_cons sub_17 (ball_cons sub_20 (ball_cons sub_57 (ball_cons sub_1 (ball_cons sub_2 (ball_cons sub_15 (ball_cons sub_23 (ball_cons sub_25 (ball_cons sub_61 (ball_nil))))))))))))) ok_97
def inpw_98 : List W := [⟨7,0x3ff,0x210842108421,0x3de,0x2108421087de,1170935904190074880,0,1170935904190074880⟩,⟨224,0xffc00,0x421084210842,0xef400,0x4210842ef442,4722366482869645213696,0,4722366482869645213696⟩,⟨7168,0x7fff00000,0x0,0x7fff00000,0x7fff00000,285874114003008,0,285874114003008⟩,⟨229376,0xf800000000,0x18c6318c6318c,0x9800000000,0x18c9b18c6318c,16777216,0,16777216⟩,⟨7340032,0x3ff0000000000,0x2108421084210,0x1ef0000000000,0x1ef8421084210,1152921573326585857,0,1152921573326585857⟩,⟨1082401,0x1ff801f0001f,0x421084210842,0x1de801d0001d,0x5de885d1085d,73786976294838206464,0,73786976294838206464⟩,⟨2164802,0x3e0003e007c00,0xa5294a5294a5,0x3400034006800,0x345297452e8a5,18295873486192640,0,18295873486192640⟩,⟨4329604,0x7c00f83e0,0x318c6318c6318,0x1c00380e0,0x318c1f183e0f8,4466765987840,0,4466765987840⟩]
abbrev fn_98 (k : ℕ) (s : St) : Bool := !noptF 7576807 3185861 4390946 0x3ffffffffffff 153514389792333863454752 k s.ls s.pz s.ws
abbrev rs_98 : List St := (inpw_98.sublists.filter (okRoot 0x3ffffffffffff 153514389792333863454752 163109039154353639131168 7)).map (fun l => ⟨0, Nat.sub 163109039154353639131168 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_98 : checkNode 7576807 3185861 4390946 0x3ffffffffffff 153514389792333863454752 163109039154353639131168 7 [(236775,7),(7569639,7),(7576800,7),(229607,6),(7340263,6),(7569632,6),(101475,5),(3244131,5),(5406885,5),(5412000,5),(236768,5),(6494406,5),(7576583,5)] inpw_98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_98 : (rs_98).all (fn_98 7) = true := by decide +kernel
lemma sub_98 : SubRefute 7576807 7 :=
  prove_submat chk_98 (ball_cons sub_50 (ball_cons sub_62 (ball_cons sub_64 (ball_cons sub_14 (ball_cons sub_26 (ball_cons sub_27 (ball_cons sub_0 (ball_cons sub_3 (ball_cons sub_4 (ball_cons sub_5 (ball_cons sub_15 (ball_cons sub_48 (ball_cons sub_63 (ball_nil)))))))))))))) ok_98
def inpw_99 : List W := [⟨11,0x3f,0x30c30c30c30c3,0x3c,0x30c30c30c30fc,1153202979600338944,0,1153202979600338944⟩,⟨352,0xfc0,0xc30c30c30c30c,0xcc0,0xc30c30c30cccc,73786976294838206464,0,73786976294838206464⟩,⟨11264,0xfff000,0x10410410410410,0xbef000,0x10410410bef410,1152925902653620288,0,1152925902653620288⟩,⟨360448,0xfff000000,0x20820820820820,0x7df000000,0x208207df820820,18014399583223808,0,18014399583223808⟩,⟨11534336,0x3ffff000000000,0x0,0x3ffff000000000,0x3ffff000000000,18014467245998081,0,18014467245998081⟩,⟨1082401,0x3f03f03f03f,0x4104104104104,0x3b03b03b03b,0x413b13b13b13b,281474976710656,0,281474976710656⟩,⟨2164802,0xfc0000fc0fc0,0x21861861861861,0x780000780780,0x217a18617a17a1,0,0,0⟩,⟨8659208,0x3f000fc0000000,0x1a69a69a69a69a,0x25000940000000,0x2569a95a69a69a,4466765987840,0,4466765987840⟩]
abbrev fn_99 (k : ℕ) (s : St) : Bool := !noptF 11906411 11832385 74026 0x3fffffffffffff 2398662340505216616480 k s.ls s.pz s.ws
abbrev rs_99 : List St := (inpw_99.sublists.filter (okRoot 0x3fffffffffffff 2398662340505216616480 2548578736785701865504 7)).map (fun l => ⟨0, Nat.sub 2548578736785701865504 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_99 : checkNode 11906411 11832385 74026 0x3fffffffffffff 2398662340505216616480 2548578736785701865504 7 [(372075,7),(11895147,7),(11906400,7),(360811,6),(372064,6),(11545963,6),(101475,5),(3244131,5),(10824000,5),(11627,5),(11895136,5),(11906059,5)] inpw_99 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_99 : (rs_99).all (fn_99 7) = true := by decide +kernel
lemma sub_99 : SubRefute 11906411 7 :=
  prove_submat chk_99 (ball_cons sub_51 (ball_cons sub_66 (ball_cons sub_68 (ball_cons sub_16 (ball_cons sub_17 (ball_cons sub_65 (ball_cons sub_0 (ball_cons sub_3 (ball_cons sub_6 (ball_cons sub_12 (ball_cons sub_28 (ball_cons sub_67 (ball_nil))))))))))))) ok_99
def inpw_100 : List W := [⟨19,0xff,0x3030303030303,0xfc,0x30303030303fc,1074003968,0,1074003968⟩,⟨608,0xff00,0xc0c0c0c0c0c0c,0xf300,0xc0c0c0c0cf30c,0,0,0⟩,⟨19456,0xffff0000,0x10101010101010,0xefef0000,0x101010efef1010,1090519104,0,1090519104⟩,⟨622592,0xff00000000,0x60606060606060,0x9f00000000,0x60609f60606060,16781312,0,16781312⟩,⟨19922944,0xffff0000000000,0x80808080808080,0x7f7f0000000000,0x7f7f8080808080,266241,0,266241⟩,⟨1082401,0xffff00ff00ff,0x4040404040404,0xfbfb00fb00fb,0x4fbfb04fb04fb,0,0,0⟩,⟨2164802,0xff0000ff00ff00,0x21212121212121,0xde0000de00de00,0xde2121de21de21,0,0,0⟩,⟨17318416,0x0,0xdadadadadadada,0x0,0xdadadadadadada,65,0,65⟩]
abbrev fn_100 (k : ℕ) (s : St) : Bool := !noptF 20565619 3181633 17383986 0xffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev rs_100 : List St := (inpw_100.sublists.filter (okRoot 0xffffffffffffff 34905131040 34905131040 5)).map (fun l => ⟨0, Nat.sub 34905131040 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_100 : checkNode 20565619 3181633 17383986 0xffffffffffffff 34905131040 34905131040 5 [(101475,5),(3244131,5),(20083,5),(642656,5),(19923571,5),(20546144,5)] inpw_100 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_100 : (rs_100).all (fn_100 5) = true := by decide +kernel
lemma sub_100 : SubRefute 20565619 5 :=
  prove_submat chk_100 (ball_cons sub_0 (ball_cons sub_3 (ball_cons sub_13 (ball_cons sub_23 (ball_cons sub_40 (ball_cons sub_41 (ball_nil))))))) ok_100
lemma sub_101 : SubRefute 22730421 5 :=
  subRefute_perm (M := 22730421) (M' := 20565619) (k := 5) (k' := 5)
    (permIndex [15, 17, 16, 18, 19, 5, 7, 6, 8, 9, 0, 2, 1, 3, 4, 20, 22, 21, 23, 24, 10, 12, 11, 13, 14])
    (permIndex [10, 12, 11, 13, 14, 5, 7, 6, 8, 9, 20, 22, 21, 23, 24, 0, 2, 1, 3, 4, 15, 17, 16, 18, 19])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_100
def inpw_102 : List W := [⟨22,0x1ff,0x6030180c0603,0x1fc,0x6030180c07fc,0,0,0⟩,⟨704,0x7fffe00,0x804020100804,0x7eff600,0x804027eff604,64,0,64⟩,⟨22528,0x1ffff8000000,0x1008040201008,0x1f7fb8000000,0x11f7fb8201008,1,0,1⟩,⟨720896,0x0,0xe070381c0e070,0x0,0xe070381c0e070,65,0,65⟩,⟨23068672,0x3fe00000000000,0x30180c06030180,0xfe00000000000,0xff80c06030180,0,0,0⟩,⟨2164802,0x3fe00ff803fe00,0x2211088442211,0x3dc00f7003dc00,0x3dc11f7047dc11,0,0,0⟩,⟨4329604,0x1ff007fc01ff,0x140a05028140a0,0x15f0057c015f,0x1415f5057d415f,0,0,0⟩,⟨17318416,0x0,0x29d4ea753a9d4e,0x0,0x29d4ea753a9d4e,4096,0,4096⟩]
abbrev fn_102 (k : ℕ) (s : St) : Bool := !noptF 23812822 2103492 21709330 0x3fffffffffffff 133152 k s.ls s.pz s.ws
abbrev rs_102 : List St := (inpw_102.sublists.filter (okRoot 0x3fffffffffffff 133152 133152 5)).map (fun l => ⟨0, Nat.sub 133152 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_102 : checkNode 23812822 2103492 21709330 0x3fffffffffffff 133152 133152 5 [(23069398,5),(23091222,5),(6494406,5)] inpw_102 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_102 : (rs_102).all (fn_102 5) = true := by decide +kernel
lemma sub_102 : SubRefute 23812822 5 :=
  prove_submat chk_102 (ball_cons sub_44 (ball_cons sub_45 (ball_cons sub_48 (ball_nil)))) ok_102
def inpw_103 : List W := [⟨25,0x1ff,0x6030180c0603,0x1fc,0x6030180c07fc,0,0,0⟩,⟨800,0x0,0x381c0e070381c,0x0,0x381c0e070381c,0,0,0⟩,⟨25600,0x3fe00,0xc06030180c060,0x33e00,0xc060301833e60,0,0,0⟩,⟨819200,0xffffc0000,0x10080402010080,0xbfdfc0000,0x10080bfdfd0080,0,0,0⟩,⟨26214400,0x3ffff000000000,0x20100804020100,0x1feff000000000,0x1feff804020100,0,0,0⟩,⟨1082401,0x1ff007ffffff,0x804020100804,0x1fb007eff7fb,0x9fb027eff7fb,0,0,0⟩,⟨8659208,0x3fe00ff8000000,0x5229148a45229,0x3ac00eb0000000,0x3ac29eb0a45229,0,0,0⟩,⟨17318416,0x0,0x3a5d2e974ba5d2,0x0,0x3a5d2e974ba5d2,0,0,0⟩]
abbrev fn_103 (k : ℕ) (s : St) : Bool := !noptF 27060025 9733121 17326904 0x3fffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_103 : List St := (inpw_103.sublists.filter (okRoot 0x3fffffffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_103 : checkNode 27060025 9733121 17326904 0x3fffffffffffff 0 0 4 [] inpw_103 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_103 : (rs_103).all (fn_103 4) = true := by decide +kernel
lemma sub_103 : SubRefute 27060025 4 :=
  prove_submat chk_103 (ball_nil) ok_103
def inpw_104 : List W := [⟨26,0x0,0x701c0701c07,0x0,0x701c0701c07,4161,0,4161⟩,⟨832,0x3ff,0x180601806018,0x3e7,0x1806018063e7,4096,0,4096⟩,⟨26624,0xffc00,0x601806018060,0xe7c00,0x6018060e7c60,64,0,64⟩,⟨851968,0x3ff00000,0x1806018060180,0x27f00000,0x1806027f60180,0,0,0⟩,⟨27262976,0x3ffffc0000000,0x2008020080200,0x1ff7fc0000000,0x1ff7fe0080200,0,0,0⟩,⟨2164802,0xffc00fffff,0x812048120481,0xdf800dfb7e,0x81df881dfb7e,0,0,0⟩,⟨8659208,0x3ff003ff00000,0x2a0a82a0a82a,0x3d5003d500000,0x3d50abd50a82a,0,0,0⟩,⟨17318416,0x0,0x354d5354d5354,0x0,0x354d5354d5354,1,0,1⟩]
abbrev fn_104 (k : ℕ) (s : St) : Bool := !noptF 28142426 10750016 17392410 0x3ffffffffffff 133152 k s.ls s.pz s.ws
abbrev rs_104 : List St := (inpw_104.sublists.filter (okRoot 0x3ffffffffffff 133152 133152 5)).map (fun l => ⟨0, Nat.sub 133152 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_104 : checkNode 28142426 10750016 17392410 0x3ffffffffffff 133152 133152 5 [(10824000,5),(28115776,5),(28141568,5)] inpw_104 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_104 : (rs_104).all (fn_104 5) = true := by decide +kernel
lemma sub_104 : SubRefute 28142426 5 :=
  prove_submat chk_104 (ball_cons sub_6 (ball_cons sub_46 (ball_cons sub_47 (ball_nil)))) ok_104
def inpw_105 : List W := [⟨31,0xffff,0x7070707070707,0xf8f8,0x707070707f8f8,18014398509481984,0,18014398509481984⟩,⟨992,0xffff0000,0x38383838383838,0xc7c70000,0x383838c7c73838,281474976710656,0,281474976710656⟩,⟨32505856,0xffffff00000000,0xc0c0c0c0c0c0c0,0x3f3f3f00000000,0x3f3f3fc0c0c0c0,0,0,0⟩,⟨1048609,0xff000000ff,0x8080808080808,0xf7000000f7,0x808f7080808f7,4722366482938364952576,0,4722366482938364952576⟩,⟨2097218,0xff0000ff0000,0x1010101010101,0xfe0000fe0000,0x1fe0101fe0101,73786976295911952384,0,73786976295911952384⟩,⟨4194436,0xff00ff00,0x40404040404040,0xbf00bf00,0x404040bf40bf40,1152925902653358080,0,1152925902653358080⟩,⟨8388872,0xff000000000000,0x12121212121212,0xed000000000000,0xed121212121212,4797306380669107044416,0,4797306380669107044416⟩,⟨16777744,0x0,0xa4a4a4a4a4a4a4,0x0,0xa4a4a4a4a4a4a4,18295943296188417,0,18295943296188417⟩]
abbrev fn_105 (k : ℕ) (s : St) : Bool := !noptF 32506879 11534533 20972346 0xffffffffffffff 153514389792333863454752 k s.ls s.pz s.ws
abbrev rs_105 : List St := (inpw_105.sublists.filter (okRoot 0xffffffffffffff 153514389792333863454752 163109039149886872881184 7)).map (fun l => ⟨0, Nat.sub 163109039149886872881184 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_105 : checkNode 32506879 11534533 20972346 0xffffffffffffff 153514389792333863454752 163109039149886872881184 7 [(15729135,7),(24118007,7),(30409661,7),(31458270,7),(7340263,6),(13631917,6),(14680526,6),(28312443,6),(15728655,5),(15729120,5),(19923571,5),(22020789,5),(23069398,5)] inpw_105 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_105 : (rs_105).all (fn_105 7) = true := by decide +kernel
lemma sub_105 : SubRefute 32506879 7 :=
  prove_submat chk_105 (ball_cons sub_75 (ball_cons sub_81 (ball_cons sub_89 (ball_cons sub_92 (ball_cons sub_26 (ball_cons sub_29 (ball_cons sub_34 (ball_cons sub_84 (ball_cons sub_10 (ball_cons sub_11 (ball_cons sub_40 (ball_cons sub_42 (ball_cons sub_44 (ball_nil)))))))))))))) ok_105
def inpw_106 : List W := [⟨31,0x3fff,0xe1c3870e1c387,0x3c78,0xe1c3870e1fc78,68719476736,0,68719476736⟩,⟨31744,0x7ffffc000,0x3060c183060c18,0x67cf9c000,0x3060c67cf9cc18,262144,0,262144⟩,⟨32505856,0xfffff800000000,0xc183060c183060,0x3e7cf800000000,0x3e7cfe0c183060,0,0,0⟩,⟨1049601,0x3f8001fc07f,0x0,0x3f8001fc07f,0x3f8001fc07f,1073745984,0,1073745984⟩,⟨2099202,0x1fc000fe00000,0x2040810204081,0x1f8000fc00000,0x3f8081fc04081,16777216,0,16777216⟩,⟨4198404,0x7f0003f80,0x40810204081020,0x5f0002f80,0x408105f4082fa0,4398046511104,0,4398046511104⟩,⟨8396808,0xfe000000000000,0x142850a142850a,0xea000000000000,0xea2850a142850a,1073741824,0,1073741824⟩,⟨16793616,0x0,0xa952a54a952a54,0x0,0xa952a54a952a54,17043457,0,17043457⟩]
abbrev fn_106 (k : ℕ) (s : St) : Bool := !noptF 32537631 11541509 20996122 0xffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev rs_106 : List St := (inpw_106.sublists.filter (okRoot 0xffffffffffffff 142971416741920 151907130284064 7)).map (fun l => ⟨0, Nat.sub 151907130284064 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_106 : checkNode 32537631 11541509 20996122 0xffffffffffffff 142971416741920 151907130284064 7 [(15744015,7),(31488030,7),(14694414,6),(15728655,5),(13644813,5),(23091222,5),(32537600,5),(28339227,5)] inpw_106 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_106 : (rs_106).all (fn_106 7) = true := by decide +kernel
lemma sub_106 : SubRefute 32537631 7 :=
  prove_submat chk_106 (ball_cons sub_76 (ball_cons sub_93 (ball_cons sub_35 (ball_cons sub_10 (ball_cons sub_30 (ball_cons sub_45 (ball_cons sub_49 (ball_cons sub_85 (ball_nil))))))))) ok_106
lemma sub_107 : SubRefute 32538592 7 :=
  subRefute_perm (M := 32538592) (M' := 32537631) (k := 7) (k' := 7)
    (permIndex [6, 5, 7, 8, 9, 1, 0, 2, 3, 4, 11, 10, 12, 13, 14, 16, 15, 17, 18, 19, 21, 20, 22, 23, 24])
    (permIndex [6, 5, 7, 8, 9, 1, 0, 2, 3, 4, 11, 10, 12, 13, 14, 16, 15, 17, 18, 19, 21, 20, 22, 23, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_106
lemma sub_108 : SubRefute 33522656 7 :=
  subRefute_perm (M := 33522656) (M' := 1048544) (k := 7) (k' := 7)
    (permIndex [1, 0, 3, 2, 4, 16, 15, 18, 17, 19, 21, 20, 23, 22, 24, 6, 5, 8, 7, 9, 11, 10, 13, 12, 14])
    (permIndex [1, 0, 3, 2, 4, 16, 15, 18, 17, 19, 21, 20, 23, 22, 24, 6, 5, 8, 7, 9, 11, 10, 13, 12, 14])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_97
lemma sub_109 : SubRefute 33553408 7 :=
  subRefute_perm (M := 33553408) (M' := 32537631) (k := 7) (k' := 7)
    (permIndex [15, 16, 18, 17, 19, 0, 1, 3, 2, 4, 20, 21, 23, 22, 24, 5, 6, 8, 7, 9, 10, 11, 13, 12, 14])
    (permIndex [5, 6, 8, 7, 9, 15, 16, 18, 17, 19, 20, 21, 23, 22, 24, 0, 1, 3, 2, 4, 10, 11, 13, 12, 14])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_106
def inpw_110 : List W := [⟨15,0x3fff,0x3060c183060c183,0x3e7c,0x3060c183060fe7c,79247807558851094114205696000,0,79247807558851094114205696000⟩,⟨480,0xfffc000,0xc183060c183060c,0xe7cc000,0xc183060ce7cc60c,5070621743799818416348446588928,0,5070621743799818416348446588928⟩,⟨15360,0x1fffff0000000,0x1020408102040810,0x1bf7ef0000000,0x1021bf7ef2040810,302232608106706670452737,0,302232608106706670452737⟩,⟨491520,0x7ffe000000000000,0x60c183060c183060,0x1f3e000000000000,0x1f3f83060c183060,1237940039285380274899124224,0,1237940039285380274899124224⟩,⟨33825,0xfe0007f000007f,0x408102040810204,0xf60007b000007b,0x4f61027b081027b,74939897799445053440,0,74939897799445053440⟩,⟨67650,0x3f8001fc000,0x2142850a142850a1,0x2f000178000,0x214286f2143790a1,5070602400912935901860299014144,0,5070602400912935901860299014144⟩,⟨135300,0x1fc000fe03f80,0x4081020408102040,0xfc0007e01f80,0x4080fe0407f01fc0,1237944761651867611310329856,0,1237944761651867611310329856⟩,⟨270600,0x7f00000000000000,0x1a3468d1a3468d1a,0x6500000000000000,0x653468d1a3468d1a,79228167236630820464262905920,0,79228167236630820464262905920⟩]
abbrev fn_110 (k : ℕ) (s : St) : Bool := !noptF 507375 302277 205098 0x7fffffffffffffff 164834820905867543762872899340320 k s.ls s.pz s.ws
abbrev rs_110 : List St := (inpw_110.sublists.filter (okRoot 0x7fffffffffffffff 164834820905867543762872899340320 180288085365717667792501428590688 8)).map (fun l => ⟨0, Nat.sub 180288085365717667792501428590688 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_110 : checkNode 507375 302277 205098 0x7fffffffffffffff 164834820905867543762872899340320 180288085365717667792501428590688 8 [(492015,8),(236775,7),(372075,7),(506895,7),(507360,7),(229607,6),(360811,6),(372064,6),(426413,6),(439712,6),(459214,6),(473102,6),(101475,5),(492000,5),(506880,5),(11627,5),(236768,5),(439309,5)] inpw_110 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_110 : (rs_110).all (fn_110 8) = true := by decide +kernel
lemma sub_110 : SubRefute 507375 8 :=
  prove_submat chk_110 (ball_cons sub_52 (ball_cons sub_50 (ball_cons sub_51 (ball_cons sub_53 (ball_cons sub_54 (ball_cons sub_14 (ball_cons sub_16 (ball_cons sub_17 (ball_cons sub_18 (ball_cons sub_20 (ball_cons sub_21 (ball_cons sub_22 (ball_cons sub_0 (ball_cons sub_1 (ball_cons sub_2 (ball_cons sub_12 (ball_cons sub_15 (ball_cons sub_19 (ball_nil))))))))))))))))))) ok_110
def inpw_111 : List W := [⟨23,0xffff,0x303030303030303,0xfcfc,0x30303030303fcfc,18018865275731968,0,18018865275731968⟩,⟨736,0xffff0000,0xc0c0c0c0c0c0c0c,0xf3f30000,0xc0c0c0cf3f30c0c,1152921504606846976,0,1152921504606846976⟩,⟨23552,0xffffff00000000,0x1010101010101010,0xefefef00000000,0x10efefef10101010,281474976714816,0,281474976714816⟩,⟨753664,0xff00000000000000,0xe0e0e0e0e0e0e0e0,0x1f00000000000000,0x1fe0e0e0e0e0e0e0,1073741824,0,1073741824⟩,⟨33825,0xff0000ff000000ff,0x404040404040404,0xfb0000fb000000fb,0xfb0404fb040404fb,0,0,0⟩,⟨67650,0xff0000ff0000,0x2121212121212121,0xde0000de0000,0x2121de2121de2121,18295873486192640,0,18295873486192640⟩,⟨135300,0xff0000ff00ff00,0x4040404040404040,0xbf0000bf00bf00,0x40bf4040bf40bf40,4399137030144,0,4399137030144⟩,⟨541200,0x0,0x9a9a9a9a9a9a9a9a,0x0,0x9a9a9a9a9a9a9a9a,68736258049,0,68736258049⟩]
abbrev fn_111 (k : ℕ) (s : St) : Bool := !noptF 777975 40133 737842 0xffffffffffffffff 37479099070394009632 k s.ls s.pz s.ws
abbrev rs_111 : List St := (inpw_111.sublists.filter (okRoot 0xffffffffffffffff 37479099070394009632 39821542762293368864 7)).map (fun l => ⟨0, Nat.sub 39821542762293368864 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_111 : checkNode 777975 40133 737842 0xffffffffffffffff 37479099070394009632 39821542762293368864 7 [(236775,7),(754423,7),(229607,6),(777952,6),(101475,5),(20083,5),(236768,5),(642656,5),(688821,5),(710304,5),(777239,5)] inpw_111 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_111 : (rs_111).all (fn_111 7) = true := by decide +kernel
lemma sub_111 : SubRefute 777975 7 :=
  prove_submat chk_111 (ball_cons sub_50 (ball_cons sub_55 (ball_cons sub_14 (ball_cons sub_57 (ball_cons sub_0 (ball_cons sub_13 (ball_cons sub_15 (ball_cons sub_23 (ball_cons sub_24 (ball_cons sub_25 (ball_cons sub_56 (ball_nil)))))))))))) ok_111
def inpw_112 : List W := [⟨30,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,4096,0,4096⟩,⟨960,0x3ffffc00,0x60180601806018,0x3e7f9c00,0x6018063e7f9c18,64,0,64⟩,⟨30720,0x3ffffc0000000,0x180601806018060,0x39fe7c0000000,0x1839fe7c6018060,1,0,1⟩,⟨983040,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0,0,0⟩,⟨67650,0xffc00ffc00,0x204812048120481,0xdf800df800,0x20481df881df881,0,0,0⟩,⟨135300,0x3ff003ff003ff,0x401004010040100,0x2ff002ff002ff,0x402ff402ff402ff,0,0,0⟩,⟨270600,0xffc000000000000,0xa82a0a82a0a82a,0xf54000000000000,0xf542a0a82a0a82a,0,0,0⟩,⟨541200,0x0,0x952549525495254,0x0,0x952549525495254,65,0,65⟩]
abbrev fn_112 (k : ℕ) (s : St) : Bool := !noptF 1014750 268484 746266 0xfffffffffffffff 133152 k s.ls s.pz s.ws
abbrev rs_112 : List St := (inpw_112.sublists.filter (okRoot 0xfffffffffffffff 133152 137248 6)).map (fun l => ⟨0, Nat.sub 137248 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_112 : checkNode 1014750 268484 746266 0xfffffffffffffff 133152 137248 6 [(459214,6),(473102,6),(1014720,5)] inpw_112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_112 : (rs_112).all (fn_112 6) = true := by decide +kernel
lemma sub_112 : SubRefute 1014750 6 :=
  prove_submat chk_112 (ball_cons sub_21 (ball_cons sub_22 (ball_cons sub_61 (ball_nil)))) ok_112
def inpw_113 : List W := [⟨15,0xfff,0xc30c30c30c30c3,0xf3c,0xc30c30c30c3f3c,302232607825162974269440,0,302232607825162974269440⟩,⟨480,0xfff000,0x30c30c30c30c30c,0xcf3000,0x30c30c30ccf330c,4722384501666201206848,0,4722384501666201206848⟩,⟨15360,0x3ffff000000,0x410410410410410,0x2fbef000000,0x41042fbef410410,1170935971852845057,0,1170935971852845057⟩,⟨15728640,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,73786976294838206464,0,73786976294838206464⟩,⟨1049633,0xfc003f00003f,0x104104104104104,0xec003b00003b,0x104ec413b10413b,302231454908124059664384,0,302231454908124059664384⟩,⟨2099266,0x3f000fc003f000,0x41041041041041,0x3e000f8003e000,0x7e041f8107e041,4722366482870735732736,0,4722366482870735732736⟩,⟨4198532,0x3f000fc0fc0,0x820820820820820,0x1f0007c07c0,0x82081f8207e07e0,73787257769814917120,0,73787257769814917120⟩,⟨8397064,0xfc0000000000000,0x69a69a69a69a69a,0x940000000000000,0x95a69a69a69a69a,262144,0,262144⟩]
abbrev fn_113 (k : ℕ) (s : St) : Bool := !noptF 15744495 11541701 4202794 0xfffffffffffffff 9824920946709367261104160 k s.ls s.pz s.ws
abbrev rs_113 : List St := (inpw_113.sublists.filter (okRoot 0xfffffffffffffff 9824920946709367261104160 10746007285177427608344673 8)).map (fun l => ⟨0, Nat.sub 10746007285177427608344673 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_113 : checkNode 15744495 11541701 4202794 0xfffffffffffffff 9824920946709367261104160 10746007285177427608344673 8 [(15729135,7),(15744015,7),(15744480,7),(7340263,6),(13631917,6),(13645216,6),(14680526,6),(14694414,6),(11545963,6),(15728655,5),(15729120,5),(11627,5),(13644813,5),(14694848,5)] inpw_113 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_113 : (rs_113).all (fn_113 8) = true := by decide +kernel
lemma sub_113 : SubRefute 15744495 8 :=
  prove_submat chk_113 (ball_cons sub_75 (ball_cons sub_76 (ball_cons sub_77 (ball_cons sub_26 (ball_cons sub_29 (ball_cons sub_31 (ball_cons sub_34 (ball_cons sub_35 (ball_cons sub_65 (ball_cons sub_10 (ball_cons sub_11 (ball_cons sub_12 (ball_cons sub_30 (ball_cons sub_36 (ball_nil))))))))))))))) ok_113
def inpw_114 : List W := [⟨15,0x3fff,0x3060c183060c183,0x3e7c,0x3060c183060fe7c,22649194342587253284483784969955690328096768,0,22649194342587253284483784969955690328096768⟩,⟨480,0xfffc000,0xc183060c183060c,0xe7cc000,0xc183060ce7cc60c,1427253137223830695301863897707551706937556992,0,1427253137223830695301863897707551706937556992⟩,⟨491520,0x3fff0000000,0x3060c183060c1830,0x27cf0000000,0x3060c27cf60c1830,353893661597777259289484357426251353292800,0,353893661597777259289484357426251353292800⟩,⟨15728640,0x7ffffc0000000000,0x4081020408102040,0x3f7efc0000000000,0x3f7efe0408102040,324518553658501684976828951822337,0,324518553658501684976828951822337⟩,⟨1081377,0x1fc07f000007f,0x408102040810204,0x1ec07b000007b,0x409ec27b081027b,85070596881303119406097952008036155456,0,85070596881303119406097952008036155456⟩,⟨2162754,0xfe0000001fc000,0x1122448912244891,0xdc0000001b8000,0x11dc4489123b8891,1427247779105779607097160522463709626024067072,0,1427247779105779607097160522463709626024067072⟩,⟨4325508,0xfe03f80,0x60c183060c183060,0x3e00f80,0x60c1830603f80fe0,22300745219299810575675028804784745332604928,0,22300745219299810575675028804784745332604928⟩,⟨8651016,0x7f0003f800000000,0xa142850a142850a,0x750003a800000000,0x75142ba8a142850a,1349997183219362137239597047512829952,0,1349997183219362137239597047512829952⟩]
abbrev fn_114 (k : ℕ) (s : St) : Bool := !noptF 16220655 11829445 4391210 0x7fffffffffffffff 46396877375584219625513804213215333957331191840 k s.ls s.pz s.ws
abbrev rs_114 : List St := (inpw_114.sublists.filter (okRoot 0x7fffffffffffffff 46396877375584219625513804213215333957331191840 50746584629545235064317570049843524458196113440 8)).map (fun l => ⟨0, Nat.sub 50746584629545235064317570049843524458196113440 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_114 : checkNode 16220655 11829445 4391210 0x7fffffffffffffff 46396877375584219625513804213215333957331191840 50746584629545235064317570049843524458196113440 8 [(492015,8),(15139278,8),(7569639,7),(11895147,7),(14057901,7),(15729135,7),(16220175,7),(16220640,7),(229607,6),(360811,6),(426413,6),(459214,6),(7340263,6),(7569632,6),(13631917,6),(14680526,6),(15138830,6),(15139264,6),(492000,5),(3244131,5),(5406885,5),(12976524,5),(15728655,5),(15729120,5),(11895136,5),(14057485,5)] inpw_114 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_114 : (rs_114).all (fn_114 8) = true := by decide +kernel
lemma sub_114 : SubRefute 16220655 8 :=
  prove_submat chk_114 (ball_cons sub_52 (ball_cons sub_72 (ball_cons sub_62 (ball_cons sub_66 (ball_cons sub_69 (ball_cons sub_75 (ball_cons sub_78 (ball_cons sub_79 (ball_cons sub_14 (ball_cons sub_16 (ball_cons sub_18 (ball_cons sub_21 (ball_cons sub_26 (ball_cons sub_27 (ball_cons sub_29 (ball_cons sub_34 (ball_cons sub_37 (ball_cons sub_38 (ball_cons sub_1 (ball_cons sub_3 (ball_cons sub_4 (ball_cons sub_7 (ball_cons sub_10 (ball_cons sub_11 (ball_cons sub_28 (ball_cons sub_32 (ball_nil))))))))))))))))))))))))))) ok_114
def inpw_115 : List W := [⟨15,0xfff,0xc30c30c30c30c3,0xf3c,0xc30c30c30c3f3c,79228162515417540573144285184,0,79228162515417540573144285184⟩,⟨15360,0x3ffff000,0x104104104104104,0x3befb000,0x10410413befb104,1237944761651867542591111168,0,1237944761651867542591111168⟩,⟨491520,0x3ffc0000000,0x618618618618618,0x279c0000000,0x6186279d8618618,19347535480317005159993344,0,19347535480317005159993344⟩,⟨15728640,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,302232607825162974265408,0,302232607825162974265408⟩,⟨1082369,0xfc0fc003f03f,0x0,0xfc0fc003f03f,0xfc0fc003f03f,73787262237654646785,0,73787262237654646785⟩,⟨2164738,0x3f000000fc0000,0x249249249249249,0x36000000d80000,0x276249249d89249,80485747671923446285879738368,0,80485747671923446285879738368⟩,⟨4329476,0x3f000fc0,0xc30c30c30c30c30,0xf0003c0,0xc30c30c0fc303f0,324518553658426726783156020576256,0,324518553658426726783156020576256⟩,⟨8658952,0xfc003f000000000,0x186186186186186,0xe40039000000000,0xe461b9186186186,5070602400912917605986812821504,0,5070602400912917605986812821504⟩]
abbrev fn_115 (k : ℕ) (s : St) : Bool := !noptF 16235535 11836421 4399114 0xfffffffffffffff 10549428537975522800823865557780512 k s.ls s.pz s.ws
abbrev rs_115 : List St := (inpw_115.sublists.filter (okRoot 0xfffffffffffffff 10549428537975522800823865557780512 11538437463410728045100761593813088 8)).map (fun l => ⟨0, Nat.sub 11538437463410728045100761593813088 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_115 : checkNode 16235535 11836421 4399114 0xfffffffffffffff 10549428537975522800823865557780512 11538437463410728045100761593813088 8 [(15153166,8),(506895,7),(15744015,7),(16220175,7),(16235520,7),(473102,6),(14694414,6),(15138830,6),(15153152,6),(14070797,6),(506880,5),(12988428,5),(15728655,5),(439309,5),(13644813,5),(14057485,5),(14070784,5),(7576583,5),(11906059,5)] inpw_115 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_115 : (rs_115).all (fn_115 8) = true := by decide +kernel
lemma sub_115 : SubRefute 16235535 8 :=
  prove_submat chk_115 (ball_cons sub_73 (ball_cons sub_53 (ball_cons sub_76 (ball_cons sub_78 (ball_cons sub_80 (ball_cons sub_22 (ball_cons sub_35 (ball_cons sub_37 (ball_cons sub_39 (ball_cons sub_70 (ball_cons sub_2 (ball_cons sub_8 (ball_cons sub_10 (ball_cons sub_19 (ball_cons sub_30 (ball_cons sub_32 (ball_cons sub_33 (ball_cons sub_63 (ball_cons sub_67 (ball_nil)))))))))))))))))))) ok_115
def inpw_116 : List W := [⟨480,0xfff,0xc30c30c30c30c3,0xf3c,0xc30c30c30c3f3c,5444517870736253657684734007238530695168,0,5444517870736253657684734007238530695168⟩,⟨15360,0x3ffff000,0x104104104104104,0x3befb000,0x10410413befb104,85091360917688102712991012353025769472,0,85091360917688102712991012353025769472⟩,⟨491520,0x3ffc0000000,0x618618618618618,0x279c0000000,0x6186279d8618618,348449164496228420725879899108411877359616,0,348449164496228420725879899108411877359616⟩,⟨15728640,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,1329227997042198725321317275460960257,0,1329227997042198725321317275460960257⟩,⟨1082400,0xfc0fc003f000,0x41041041041041,0xf80f8003e000,0x41f81f8107e041,348449144056630142952789063785800437596160,0,348449144056630142952789063785800437596160⟩,⟨2164800,0x3f000000fc003f,0x208208208208208,0x37000000dc0037,0x237208208dc8237,5444518195332797236428789830351203860480,0,5444518195332797236428789830351203860480⟩,⟨4329600,0x3f000fc0,0xc30c30c30c30c30,0xf0003c0,0xc30c30c0fc303f0,85070596800837016778761539319731589120,0,85070596800837016778761539319731589120⟩,⟨8659200,0xfc003f000000000,0x186186186186186,0xe40039000000000,0xe461b9186186186,1329228075013078388321066158431141952,0,1329228075013078388321066158431141952⟩]
abbrev fn_116 (k : ℕ) (s : St) : Bool := !noptF 16236000 11836608 4399392 0xfffffffffffffff 11327362640523491119510206106742024891926560 k s.ls s.pz s.ws
abbrev rs_116 : List St := (inpw_116.sublists.filter (okRoot 0xfffffffffffffff 11327362640523491119510206106742024891926560 12389302888072568411657259149659954141861985 8)).map (fun l => ⟨0, Nat.sub 12389302888072568411657259149659954141861985 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_116 : checkNode 16236000 11836608 4399392 0xfffffffffffffff 11327362640523491119510206106742024891926560 12389302888072568411657259149659954141861985 8 [(507360,7),(7576800,7),(11906400,7),(14071200,7),(15153600,7),(15744480,7),(16220640,7),(16235520,7),(372064,6),(439712,6),(7569632,6),(13645216,6),(15139264,6),(15153152,6),(492000,5),(506880,5),(5412000,5),(10824000,5),(12988800,5),(15729120,5),(236768,5),(11895136,5),(14070784,5),(14694848,5)] inpw_116 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_116 : (rs_116).all (fn_116 8) = true := by decide +kernel
lemma sub_116 : SubRefute 16236000 8 :=
  prove_submat chk_116 (ball_cons sub_54 (ball_cons sub_64 (ball_cons sub_68 (ball_cons sub_71 (ball_cons sub_74 (ball_cons sub_77 (ball_cons sub_79 (ball_cons sub_80 (ball_cons sub_17 (ball_cons sub_20 (ball_cons sub_27 (ball_cons sub_31 (ball_cons sub_38 (ball_cons sub_39 (ball_cons sub_1 (ball_cons sub_2 (ball_cons sub_5 (ball_cons sub_6 (ball_cons sub_9 (ball_cons sub_11 (ball_cons sub_15 (ball_cons sub_28 (ball_cons sub_33 (ball_cons sub_36 (ball_nil))))))))))))))))))))))))) ok_116
def inpw_117 : List W := [⟨23,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,73786976363557945344,0,73786976363557945344⟩,⟨736,0xffffc0000,0x30180c06030180c,0xf9fcc0000,0x30180cf9fcc180c,0,0,0⟩,⟨753664,0x1ff000000000,0x1c0e070381c0e070,0x18f000000000,0x1c0e18f381c0e070,306954974308032619483136,0,306954974308032619483136⟩,⟨24117248,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,18014398526259201,0,18014398526259201⟩,⟨1081377,0x3ffff0000001ff,0x100804020100804,0x3f7fb0000001fb,0x13f7fb0201009fb,302231454903657293676544,0,302231454903657293676544⟩,⟨2162754,0x7fc0000007fc0000,0x442211088442211,0x7b80000007b80000,0x7b8221108fb82211,4722384778743131406336,0,4722384778743131406336⟩,⟨4325508,0xff803fe00,0x28140a05028140a0,0xaf802be00,0x28140a0afa82bea0,74939902197491564544,0,74939902197491564544⟩,⟨17302032,0x0,0x52a954aa552a954a,0x0,0x52a954aa552a954a,285942833217600,0,285942833217600⟩]
abbrev fn_117 (k : ℕ) (s : St) : Bool := !noptF 24871671 3178693 21692978 0x7fffffffffffffff 9824920946709367261104160 k s.ls s.pz s.ws
abbrev rs_117 : List St := (inpw_117.sublists.filter (okRoot 0x7fffffffffffffff 9824920946709367261104160 10438978505878632904394784 7)).map (fun l => ⟨0, Nat.sub 10438978505878632904394784 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_117 : checkNode 24871671 3178693 21692978 0x7fffffffffffffff 9824920946709367261104160 10438978505878632904394784 7 [(754423,7),(7569639,7),(24118007,7),(24871648,7),(229607,6),(7340263,6),(7569632,6),(3244131,5),(5406885,5),(688821,5),(19923571,5),(20546144,5),(22020789,5),(23069398,5)] inpw_117 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117 : (rs_117).all (fn_117 7) = true := by decide +kernel
lemma sub_117 : SubRefute 24871671 7 :=
  prove_submat chk_117 (ball_cons sub_55 (ball_cons sub_62 (ball_cons sub_81 (ball_cons sub_82 (ball_cons sub_14 (ball_cons sub_26 (ball_cons sub_27 (ball_cons sub_3 (ball_cons sub_4 (ball_cons sub_24 (ball_cons sub_40 (ball_cons sub_41 (ball_cons sub_42 (ball_cons sub_44 (ball_nil))))))))))))))) ok_117
def inpw_118 : List W := [⟨23,0xffff,0x303030303030303,0xfcfc,0x30303030303fcfc,262144,0,262144⟩,⟨23552,0xffffff0000,0x404040404040404,0xfbfbfb0000,0x40404fbfbfb0404,0,0,0⟩,⟨753664,0xff0000000000,0x3838383838383838,0xc70000000000,0x3838c73838383838,1,0,1⟩,⟨24117248,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,64,0,64⟩,⟨1082369,0xffff0000ff00ff,0x0,0xffff0000ff00ff,0xffff0000ff00ff,1,0,1⟩,⟨2164738,0xff000000ff000000,0x909090909090909,0xf6000000f6000000,0xf6090909f6090909,0,0,0⟩,⟨4329476,0xff0000ff00,0x5050505050505050,0xaf0000af00,0x505050af5050af50,0,0,0⟩,⟨17317904,0x0,0xa6a6a6a6a6a6a6a6,0x0,0xa6a6a6a6a6a6a6a6,4096,0,4096⟩]
abbrev fn_118 (k : ℕ) (s : St) : Bool := !noptF 24894487 3185669 21708818 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_118 : List St := (inpw_118.sublists.filter (okRoot 0xffffffffffffffff 8521760 8521760 5)).map (fun l => ⟨0, Nat.sub 8521760 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_118 : checkNode 24894487 3185669 21708818 0xffffffffffffffff 8521760 8521760 5 [(23091222,5),(777239,5),(7576583,5),(24894464,5)] inpw_118 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_118 : (rs_118).all (fn_118 5) = true := by decide +kernel
lemma sub_118 : SubRefute 24894487 5 :=
  prove_submat chk_118 (ball_cons sub_45 (ball_cons sub_56 (ball_cons sub_63 (ball_cons sub_83 (ball_nil))))) ok_118
lemma sub_119 : SubRefute 24895200 7 :=
  subRefute_perm (M := 24895200) (M' := 777975) (k := 7) (k' := 7)
    (permIndex [20, 22, 21, 23, 24, 5, 7, 6, 8, 9, 10, 12, 11, 13, 14, 15, 17, 16, 18, 19, 0, 2, 1, 3, 4])
    (permIndex [20, 22, 21, 23, 24, 5, 7, 6, 8, 9, 10, 12, 11, 13, 14, 15, 17, 16, 18, 19, 0, 2, 1, 3, 4])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_111
def inpw_120 : List W := [⟨27,0x1ff,0x1c0e070381c0e07,0x1f8,0x1c0e070381c0ff8,68719476736,0,68719476736⟩,⟨864,0x3fe00,0xe070381c0e07038,0x38e00,0xe070381c0e38e38,1073741824,0,1073741824⟩,⟨27648,0xffffc0000,0x30180c06030180c0,0x9fcfc0000,0x30180c09fcfd80c0,16777280,0,16777280⟩,⟨28311552,0x7ffffff000000000,0x4020100804020100,0x3fdfeff000000000,0x3fdfeff804020100,266240,0,266240⟩,⟨1049633,0x1ff007fc01ff,0x201008040201008,0x1f7007dc01f7,0x2011f7047dc11f7,0,0,0⟩,⟨2099266,0x3fe00ff803fe00,0x40201008040201,0x3fc00ff003fc00,0x7fc01ff007fc01,0,0,0⟩,⟨8397064,0x7fc0000000000000,0x148a45229148a452,0x6b40000000000000,0x6b4a45229148a452,17039360,0,17039360⟩,⟨16794128,0x0,0x69349a4d269349a4,0x0,0x69349a4d269349a4,4097,0,4097⟩]
abbrev fn_120 (k : ℕ) (s : St) : Bool := !noptF 28340091 11537473 16802618 0x7fffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev rs_120 : List St := (inpw_120.sublists.filter (okRoot 0x7fffffffffffffff 2233928386592 2303738648608 6)).map (fun l => ⟨0, Nat.sub 2303738648608 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_120 : checkNode 28340091 11537473 16802618 0x7fffffffffffffff 2233928386592 2303738648608 6 [(11545963,6),(28312443,6),(11627,5),(20083,5),(19923571,5),(28339227,5),(28340064,5)] inpw_120 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_120 : (rs_120).all (fn_120 6) = true := by decide +kernel
lemma sub_120 : SubRefute 28340091 6 :=
  prove_submat chk_120 (ball_cons sub_65 (ball_cons sub_84 (ball_cons sub_12 (ball_cons sub_13 (ball_cons sub_40 (ball_cons sub_85 (ball_cons sub_86 (ball_nil)))))))) ok_120
def inpw_121 : List W := [⟨27,0x1ff,0x1c0e070381c0e07,0x1f8,0x1c0e070381c0ff8,285874097225728,0,285874097225728⟩,⟨864,0x3fe00,0xe070381c0e07038,0x38e00,0xe070381c0e38e38,18014398509481984,0,18014398509481984⟩,⟨884736,0xffffc0000,0x30180c06030180c0,0x9fcfc0000,0x30180c09fcfd80c0,68719480832,0,68719480832⟩,⟨28311552,0x7ffffff000000000,0x4020100804020100,0x3fdfeff000000000,0x3fdfeff804020100,64,0,64⟩,⟨1081377,0x1ff007fc01ff,0x201008040201008,0x1f7007dc01f7,0x2011f7047dc11f7,281474976710656,0,281474976710656⟩,⟨2162754,0x3fe0000003fe00,0x1048241209048241,0x37c00000037c00,0x1077c41209077c41,0,0,0⟩,⟨8651016,0x7fc0000ff8000000,0x482412090482412,0x7b40000f68000000,0x7b42412f68482412,4466782765056,0,4466782765056⟩,⟨17302032,0x0,0x69349a4d269349a4,0x0,0x69349a4d269349a4,1090519105,0,1090519105⟩]
abbrev fn_121 (k : ℕ) (s : St) : Bool := !noptF 29197179 11829313 17367866 0x7fffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev rs_121 : List St := (inpw_121.sublists.filter (okRoot 0x7fffffffffffffff 585610922974906400 622211605660571744 7)).map (fun l => ⟨0, Nat.sub 622211605660571744 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_121 : checkNode 29197179 11829313 17367866 0x7fffffffffffffff 585610922974906400 622211605660571744 7 [(11895147,7),(360811,6),(28312443,6),(29197152,6),(3244131,5),(11895136,5),(19923571,5),(20546144,5),(28115776,5),(29196315,5)] inpw_121 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_121 : (rs_121).all (fn_121 7) = true := by decide +kernel
lemma sub_121 : SubRefute 29197179 7 :=
  prove_submat chk_121 (ball_cons sub_66 (ball_cons sub_16 (ball_cons sub_84 (ball_cons sub_88 (ball_cons sub_3 (ball_cons sub_28 (ball_cons sub_40 (ball_cons sub_41 (ball_cons sub_46 (ball_cons sub_87 (ball_nil))))))))))) ok_121
lemma sub_122 : SubRefute 29223963 5 :=
  subRefute_perm (M := 29223963) (M' := 24894487) (k := 5) (k' := 5)
    (permIndex [15, 16, 18, 17, 19, 5, 6, 8, 7, 9, 20, 21, 23, 22, 24, 0, 1, 3, 2, 4, 10, 11, 13, 12, 14])
    (permIndex [15, 16, 18, 17, 19, 5, 6, 8, 7, 9, 20, 21, 23, 22, 24, 0, 1, 3, 2, 4, 10, 11, 13, 12, 14])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_118
lemma sub_123 : SubRefute 29224800 7 :=
  subRefute_perm (M := 29224800) (M' := 777975) (k := 7) (k' := 7)
    (permIndex [11, 13, 10, 12, 14, 16, 18, 15, 17, 19, 21, 23, 20, 22, 24, 6, 8, 5, 7, 9, 1, 3, 0, 2, 4])
    (permIndex [22, 20, 23, 21, 24, 17, 15, 18, 16, 19, 2, 0, 3, 1, 4, 7, 5, 8, 6, 9, 12, 10, 13, 11, 14])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_111
def inpw_124 : List W := [⟨29,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,1152921504606846976,0,1152921504606846976⟩,⟨928,0x7fc0000,0x70381c0e070381c,0x78c0000,0x70381c0e78c381c,281474976710656,0,281474976710656⟩,⟨950272,0x1ffff8000000,0x180c06030180c060,0x19fcf8000000,0x180c19fcf980c060,18014398526263296,0,18014398526263296⟩,⟨30408704,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,4398046773249,0,4398046773249⟩,⟨1081377,0x3fe00ff80001ff,0x100804020100804,0x3f600fd80001fb,0x13f604fd81009fb,68719476736,0,68719476736⟩,⟨4325508,0x7fffe00,0x28140a05028140a0,0x57ebe00,0x28140a05057ebea0,0,0,0⟩,⟨8651016,0x7fc01ff000000000,0x241209048241209,0x7d801f6000000000,0x7d813f6048241209,18018797629734912,0,18018797629734912⟩,⟨17302032,0x0,0x54aa552a954aa552,0x0,0x54aa552a954aa552,281544786968640,0,281544786968640⟩]
abbrev fn_124 (k : ℕ) (s : St) : Bool := !noptF 31359933 9732229 21627704 0x7fffffffffffffff 37479099070394009632 k s.ls s.pz s.ws
abbrev rs_124 : List St := (inpw_124.sublists.filter (okRoot 0x7fffffffffffffff 37479099070394009632 39821542762276587552 7)).map (fun l => ⟨0, Nat.sub 39821542762276587552 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_124 : checkNode 31359933 9732229 21627704 0x7fffffffffffffff 37479099070394009632 39821542762276587552 7 [(951229,7),(14057901,7),(30409661,7),(426413,6),(13631917,6),(5406885,5),(12976524,5),(688821,5),(14057485,5),(22020789,5),(31359904,5)] inpw_124 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_124 : (rs_124).all (fn_124 7) = true := by decide +kernel
lemma sub_124 : SubRefute 31359933 7 :=
  prove_submat chk_124 (ball_cons sub_59 (ball_cons sub_69 (ball_cons sub_89 (ball_cons sub_18 (ball_cons sub_29 (ball_cons sub_4 (ball_cons sub_7 (ball_cons sub_24 (ball_cons sub_32 (ball_cons sub_42 (ball_cons sub_91 (ball_nil)))))))))))) ok_124
lemma sub_125 : SubRefute 31389600 7 :=
  subRefute_perm (M := 31389600) (M' := 31359933) (k := 7) (k' := 7)
    (permIndex [10, 11, 12, 13, 14, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24])
    (permIndex [10, 11, 12, 13, 14, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_124
lemma sub_126 : SubRefute 32472000 7 :=
  subRefute_perm (M := 32472000) (M' := 31359933) (k := 7) (k' := 7)
    (permIndex [21, 20, 23, 22, 24, 16, 15, 18, 17, 19, 1, 0, 3, 2, 4, 6, 5, 8, 7, 9, 11, 10, 13, 12, 14])
    (permIndex [11, 10, 13, 12, 14, 16, 15, 18, 17, 19, 21, 20, 23, 22, 24, 6, 5, 8, 7, 9, 1, 0, 3, 2, 4])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) sub_124
def inpw_127 : List W := [⟨31,0x3fffff,0x700e01c0380700e01c03807,0x3fc7f8,0x700e01c0380700e01ffc7f8,1329233067625256898911788413386493952,0,1329233067625256898911788413386493952⟩,⟨992,0xfffffc00000,0x380700e01c0380700e01c038,0xf8ff1c00000,0x380700e01c038f8ff1c1c038,20769187434139310514122054036357120,0,20769187434139310514122054036357120⟩,⟨31744,0x1ffffffff00000000000,0xc0180300600c0180300600c0,0x1cff9ff3f00000000000,0xc0181cff9ff3f180300600c0,324597801465986713061453237059648,0,324597801465986713061453237059648⟩,⟨1015808,0x7ffffe0000000000000000000,0x700e01c0380700e01c0380700,0xff1fe0000000000000000000,0xff1ffc0380700e01c0380700,85070591730234615865843651857942052864,0,85070591730234615865843651857942052864⟩,⟨33825,0xffe000007ff000000007ff,0x80100200400801002004008,0xfee000007f7000000007f7,0x8fee020047f7010020047f7,21093705987802459607388010982670336,0,21093705987802459607388010982670336⟩,⟨67650,0x3ff800001ffc00000,0x1012024048090120240480901,0x37f000001bf800000,0x1012024077f101203bf880901,5149830563502121841379801825280,0,5149830563502121841379801825280⟩,⟨135300,0x1ffc00000ffe003ff800,0x2004008010020040080100200,0x17fc00000bfe002ff800,0x2004017fd00200bfe802ffa00,1257282852417228741277646848,0,1257282852417228741277646848⟩,⟨270600,0x7ff0000000000000000000000,0x520a4148290520a414829052,0x7ad0000000000000000000000,0x7ad0a4148290520a414829052,1329227995785218104358992192567771136,0,1329227995785218104358992192567771136⟩,⟨541200,0x0,0x4a4949292524a4949292524a4,0x0,0x4a4949292524a4949292524a4,21098857075946248276971188538835009,0,21098857075946248276971188538835009⟩]
abbrev fn_127 (k : ℕ) (s : St) : Bool := !noptF 1048575 302277 746298 0x7ffffffffffffffffffffffff 2765469394659055449099171412778814670880 k s.ls s.pz s.ws
abbrev rs_127 : List St := (inpw_127.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 2765469394659055449099171412778814670880 3024732150408341892654894051716395047008 9)).map (fun l => ⟨0, Nat.sub 3024732150408341892654894051716395047008 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_127 : checkNode 1048575 302277 746298 0x7ffffffffffffffffffffffff 2765469394659055449099171412778814670880 3024732150408341892654894051716395047008 9 [(507375,9),(492015,8),(1048544,8),(777975,8),(236775,7),(372075,7),(506895,7),(507360,7),(754423,7),(913248,7),(951229,7),(980896,7),(1014750,7),(229607,6),(360811,6),(372064,6),(426413,6),(439712,6),(459214,6),(473102,6),(777952,6),(32767,6)] inpw_127 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_127 : (rs_127).all (fn_127 9) = true := by decide +kernel
lemma sub_127 : SubRefute 1048575 9 :=
  prove_submat chk_127 (ball_cons sub_110 (ball_cons sub_52 (ball_cons sub_97 (ball_cons sub_111 (ball_cons sub_50 (ball_cons sub_51 (ball_cons sub_53 (ball_cons sub_54 (ball_cons sub_55 (ball_cons sub_58 (ball_cons sub_59 (ball_cons sub_60 (ball_cons sub_112 (ball_cons sub_14 (ball_cons sub_16 (ball_cons sub_17 (ball_cons sub_18 (ball_cons sub_20 (ball_cons sub_21 (ball_cons sub_22 (ball_cons sub_57 (ball_cons sub_96 (ball_nil))))))))))))))))))))))) ok_127
def inpw_128 : List W := [⟨15,0xffff,0x30303030303030303030303,0xfcfc,0x3030303030303030303fcfc,92771448476381121564834872876891012960146685952,0,92771448476381121564834872876891012960146685952⟩,⟨480,0xffff0000,0xc0c0c0c0c0c0c0c0c0c0c0c,0xf3f30000,0xc0c0c0c0c0c0c0cf3f30c0c,91366158522897833745887257899400543265985134592,0,91366158522897833745887257899400543265985134592⟩,⟨15360,0xffffff00000000,0x101010101010101010101010,0xefefef00000000,0x1010101010efefef10101010,1449548522975406832235601307670750241983827968,0,1449548522975406832235601307670750241983827968⟩,⟨491520,0xffff00000000000000,0x606060606060606060606060,0x9f9f00000000000000,0x6060609f9f60606060606060,353978732189506236617775435380896881967168,0,353978732189506236617775435380896881967168⟩,⟨15728640,0xffffff000000000000000000,0x808080808080808080808080,0x7f7f7f000000000000000000,0x7f7f7f808080808080808080,307028761284327457685505,0,307028761284327457685505⟩,⟨1082401,0xff00ff0000ff000000ff,0x40404040404040404040404,0xfb00fb0000fb000000fb,0x404fb04fb0404fb040404fb,1329227995784915872903811527046332416,0,1329227995784915872903811527046332416⟩,⟨2164802,0xff00000000ff0000ff0000,0x212121212121212121212121,0xde00000000de0000de0000,0x21de21212121de2121de2121,21093705987797737240905141337456640,0,21093705987797737240905141337456640⟩,⟨4329604,0xff0000ff00ff00,0xc0c0c0c0c0c0c0c0c0c0c0c0,0x3f00003f003f00,0xc0c0c0c0c03fc0c03fc03fc0,5149830563500986934273704460288,0,5149830563500986934273704460288⟩,⟨8659208,0xff0000ff0000000000000000,0x1a1a1a1a1a1a1a1a1a1a1a1a,0xe50000e50000000000000000,0xe51a1ae51a1a1a1a1a1a1a1a,1257282853552417321277980672,0,1257282853552417321277980672⟩]
abbrev fn_128 (k : ℕ) (s : St) : Bool := !noptF 16236015 11836613 4399402 0xffffffffffffffffffffffff 2969400152037390056032883469645781373269196277792 k s.ls s.pz s.ws
abbrev rs_128 : List St := (inpw_128.sublists.filter (okRoot 0xffffffffffffffffffffffff 2969400152037390056032883469645781373269196277792 3247781416290895373785966294925055076671823419489 10)).map (fun l => ⟨0, Nat.sub 3247781416290895373785966294925055076671823419489 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_128 : checkNode 16236015 11836613 4399402 0xffffffffffffffffffffffff 2969400152037390056032883469645781373269196277792 3247781416290895373785966294925055076671823419489 10 [(507375,9),(15744495,9),(16220655,9),(16235535,9),(16236000,9),(492015,8),(15139278,8),(15153166,8),(7576807,8),(11906411,8),(236775,7),(372075,7),(506895,7),(507360,7),(7569639,7),(7576800,7),(11895147,7),(11906400,7),(14057901,7),(14071200,7),(15153600,7),(15729135,7),(15744015,7),(15744480,7),(16220175,7),(16220640,7),(16235520,7)] inpw_128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_128_p0 : ((rs_128).take 20).all (fn_128 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_128_p1 : ((rs_128).drop 20).all (fn_128 10) = true := by decide +kernel
lemma ok_128 : (rs_128).all (fn_128 10) = true :=
  all_first rs_128 (fn_128 10) 20 ok_128_p0 (ok_128_p1)
lemma sub_128 : SubRefute 16236015 10 :=
  prove_submat chk_128 (ball_cons sub_110 (ball_cons sub_113 (ball_cons sub_114 (ball_cons sub_115 (ball_cons sub_116 (ball_cons sub_52 (ball_cons sub_72 (ball_cons sub_73 (ball_cons sub_98 (ball_cons sub_99 (ball_cons sub_50 (ball_cons sub_51 (ball_cons sub_53 (ball_cons sub_54 (ball_cons sub_62 (ball_cons sub_64 (ball_cons sub_66 (ball_cons sub_68 (ball_cons sub_69 (ball_cons sub_71 (ball_cons sub_74 (ball_cons sub_75 (ball_cons sub_76 (ball_cons sub_77 (ball_cons sub_78 (ball_cons sub_79 (ball_cons sub_80 (ball_nil)))))))))))))))))))))))))))) ok_128
def inpw_129 : List W := [⟨23,0xfffff,0xc0300c0300c0300c0300c03,0xff3fc,0xc0300c0300c0300c03ff3fc,1532869776651547182099688952560831630393175443002097664,0,1532869776651547182099688952560831630393175443002097664⟩,⟨736,0xfffff00000,0x300c0300c0300c0300c0300c,0xfcff300000,0x300c0300c0300cfcff30300c,5070602400912917605986812821504,0,5070602400912917605986812821504⟩,⟨23552,0x3fffffff0000000000,0x401004010040100401004010,0x3effbfef0000000000,0x4010043effbfef0401004010,98104039850095870177160748932252863516370557955345485824,0,98104039850095870177160748932252863516370557955345485824⟩,⟨753664,0xffc00000000000000000,0x380e0380e0380e0380e0380e0,0xc7c00000000000000000,0x380e0c7ce0380e0380e0380e0,99636161245115360074833949486824066869125141042554732544,0,99636161245115360074833949486824066869125141042554732544⟩,⟨24117248,0xfffff00000000000000000000,0xc0300c0300c0300c0300c0300,0x3fcff00000000000000000000,0x3fcffc0300c0300c0300c0300,92793754664747845186486086301416169584336044096,0,92793754664747845186486086301416169584336044096⟩,⟨1082401,0x3ffffc00003ff00000003ff,0x100401004010040100401004,0x3fbfec00003fb00000003fb,0x13fbfec04013fb01004013fb,98079714615416886934934209816847950265863641413294489600,0,98079714615416886934934209816847950265863641413294489600⟩,⟨2164802,0xffc0000000ffc00003ff00000,0x842108421084210842108421,0xf780000000f7800003de00000,0xf782108421f7821087de08421,1556440876463018484057408195495592556862804978967773184,0,1556440876463018484057408195495592556862804978967773184⟩,⟨4329604,0x3ff00000ffc00ffc00,0x5014050140501405014050140,0x2bf00000afc00afc00,0x50140502bf50140afd40afd40,379990448012224496228022220597916206217020391292928,0,379990448012224496228022220597916206217020391292928⟩,⟨17318416,0x0,0xa6a9aa6a9aa6a9aa6a9aa6a9a,0x0,0xa6a9aa6a9aa6a9aa6a9aa6a9a,348535564640472993920768892759326081417217,0,348535564640472993920768892759326081417217⟩]
abbrev fn_129 (k : ℕ) (s : St) : Bool := !noptF 24895223 3185861 21709362 0xfffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 k s.ls s.pz s.ws
abbrev rs_129 : List St := (inpw_129.sublists.filter (okRoot 0xfffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881489313242105229964282077859596203993342281760 8)).map (fun l => ⟨0, Nat.sub 3487278741881489313242105229964282077859596203993342281760 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_129 : checkNode 24895223 3185861 21709362 0xfffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881489313242105229964282077859596203993342281760 8 [(7576807,8),(777975,8),(24871671,8),(24895200,8),(236775,7),(754423,7),(7569639,7),(7576800,7),(24118007,7),(24871648,7),(229607,6),(7340263,6),(7569632,6),(777952,6),(20565619,6),(22730421,6),(23812822,6),(24894487,6),(101475,5),(3244131,5),(5406885,5),(5412000,5),(20083,5),(236768,5),(642656,5),(688821,5),(710304,5),(19923571,5),(20546144,5),(22020789,5),(22042272,5),(23069398,5)] inpw_129 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_129 : (rs_129).all (fn_129 8) = true := by decide +kernel
lemma sub_129 : SubRefute 24895223 8 :=
  prove_submat chk_129 (ball_cons sub_98 (ball_cons sub_111 (ball_cons sub_117 (ball_cons sub_119 (ball_cons sub_50 (ball_cons sub_55 (ball_cons sub_62 (ball_cons sub_64 (ball_cons sub_81 (ball_cons sub_82 (ball_cons sub_14 (ball_cons sub_26 (ball_cons sub_27 (ball_cons sub_57 (ball_cons sub_100 (ball_cons sub_101 (ball_cons sub_102 (ball_cons sub_118 (ball_cons sub_0 (ball_cons sub_3 (ball_cons sub_4 (ball_cons sub_5 (ball_cons sub_13 (ball_cons sub_15 (ball_cons sub_23 (ball_cons sub_24 (ball_cons sub_25 (ball_cons sub_40 (ball_cons sub_41 (ball_cons sub_42 (ball_cons sub_43 (ball_cons sub_44 (ball_nil))))))))))))))))))))))))))))))))) ok_129
def inpw_130 : List W := [⟨27,0x7ff,0x700e01c0380700e01c03807,0x7f8,0x700e01c0380700e01c03ff8,23945335619435814086559048033041742432526284313595904,0,23945335619435814086559048033041742432526284313595904⟩,⟨864,0x3ff800,0x380700e01c0380700e01c038,0x3e3800,0x380700e01c0380700e3e3838,1532875622635447226298512374175057501256918668039684096,0,1532875622635447226298512374175057501256918668039684096⟩,⟨27648,0xfffffc00000,0xc0180300600c0180300600c0,0xe7fcfc00000,0xc0180300600c0e7fcfc600c0,1532495542315791189924440377954538490003958286358937664,0,1532495542315791189924440377954538490003958286358937664⟩,⟨884736,0x3fffff00000000000,0x300600c0180300600c0180300,0x27fcff00000000000,0x300600c027fcff600c0180300,24319387245534675052633539822040703402916091252441088,0,24319387245534675052633539822040703402916091252441088⟩,⟨28311552,0x7fffffffc0000000000000000,0x4008010020040080100200400,0x3ff7feffc0000000000000000,0x3ff7feffe0040080100200400,86420588992681833563544214370586460160,0,86420588992681833563544214370586460160⟩,⟨1082401,0x1ffc007ff001ffc007ff,0x80100200400801002004008,0x1fdc007f7001fdc007f7,0x8011fdc047f7011fdc047f7,92771100025887716787361589254057801087694405632,0,92771100025887716787361589254057801087694405632⟩,⟨2164802,0xffe00000000ffe003ff800,0x1012024048090120240480901,0xdfc00000000dfc0037f000,0x101dfc40480901dfc4077f101,98079714615416886934934209737619787751599303819750539264,0,98079714615416886934934209737619787751599303819750539264⟩,⟨8659208,0x7ff000003ff80000000000000,0x520a4148290520a414829052,0x7ad000003d680000000000000,0x7ad0a414bd68520a414829052,22649280742082539978519611254964648027357184,0,22649280742082539978519611254964648027357184⟩,⟨17318416,0x0,0x6a4d49a93526a4d49a93526a4,0x0,0x6a4d49a93526a4d49a93526a4,5846006554768150642405573107444719863701602304001,0,5846006554768150642405573107444719863701602304001⟩]
abbrev fn_130 (k : ℕ) (s : St) : Bool := !noptF 29224827 11832385 17392442 0x7ffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 k s.ls s.pz s.ws
abbrev rs_130 : List St := (inpw_130.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881489313242105235114112641286796443447185508384 8)).map (fun l => ⟨0, Nat.sub 3487278741881489313242105235114112641286796443447185508384 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_130 : checkNode 29224827 11832385 17392442 0x7ffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881489313242105235114112641286796443447185508384 8 [(11906411,8),(29197179,8),(29224800,8),(372075,7),(913248,7),(11895147,7),(11906400,7),(28340091,7),(360811,6),(372064,6),(11545963,6),(28312443,6),(29197152,6),(20565619,6),(28142426,6),(29223963,6),(101475,5),(3244131,5),(10824000,5),(11627,5),(20083,5),(642656,5),(11895136,5),(19923571,5),(20546144,5),(28115776,5),(28141568,5),(11906059,5),(28339227,5),(28340064,5),(29196315,5),(27060025,5)] inpw_130 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_130 : (rs_130).all (fn_130 8) = true := by decide +kernel
lemma sub_130 : SubRefute 29224827 8 :=
  prove_submat chk_130 (ball_cons sub_99 (ball_cons sub_121 (ball_cons sub_123 (ball_cons sub_51 (ball_cons sub_58 (ball_cons sub_66 (ball_cons sub_68 (ball_cons sub_120 (ball_cons sub_16 (ball_cons sub_17 (ball_cons sub_65 (ball_cons sub_84 (ball_cons sub_88 (ball_cons sub_100 (ball_cons sub_104 (ball_cons sub_122 (ball_cons sub_0 (ball_cons sub_3 (ball_cons sub_6 (ball_cons sub_12 (ball_cons sub_13 (ball_cons sub_23 (ball_cons sub_28 (ball_cons sub_40 (ball_cons sub_41 (ball_cons sub_46 (ball_cons sub_47 (ball_cons sub_67 (ball_cons sub_85 (ball_cons sub_86 (ball_cons sub_87 (ball_cons sub_103 (ball_nil))))))))))))))))))))))))))))))))) ok_130
def inpw_131 : List W := [⟨30,0xfff,0x7007007007007007007007,0xff8,0x7007007007007007007ff8,374237190262266623239397166735941633588514324221952,0,374237190262266623239397166735941633588514324221952⟩,⟨960,0xffffff000,0x18018018018018018018018,0xfe7fe7000,0x18018018018018fe7fe7018,91366153079709191007895000630203836855847223360,0,91366153079709191007895000630203836855847223360⟩,⟨30720,0xffffff000000000,0x60060060060060060060060,0xf9ff9f000000000,0x60060060f9ff9f060060060,1427596141870456109498656893935355738521075713,0,1427596141870456109498656893935355738521075713⟩,⟨983040,0xfff000000000000000,0x380380380380380380380380,0xc7f000000000000000,0x380380c7f380380380380380,22654638860128399143542424017836566019833856,0,22654638860128399143542424017836566019833856⟩,⟨31457280,0xffffff000000000000000000,0xc00c00c00c00c00c00c00c00,0x3ff3ff000000000000000000,0x3ff3ffc00c00c00c00c00c00,374144419156711147060143317175369624249296824041472,0,374144419156711147060143317175369624249296824041472⟩,⟨2164802,0xfff000000fff000fff000,0x81081081081081081081081,0xf7e000000f7e000f7e000,0x81f7e081081f7e081f7e081,86420588913453671049261580903539277824,0,86420588913453671049261580903539277824⟩,⟨4329604,0xfff000fff000fff,0x500500500500500500500500,0xaff000aff000aff,0x500500500aff500aff500aff,92771100025887721857944647353861573007711928320,0,92771100025887721857944647353861573007711928320⟩,⟨8659208,0xfff000fff000000000000000,0x2a02a02a02a02a02a02a02a,0xfd5000fd5000000000000000,0xfd502afd502a02a02a02a02a,5846029198517953930558095615593267074709428633600,0,5846029198517953930558095615593267074709428633600⟩,⟨17318416,0x0,0xa54a54a54a54a54a54a54a54,0x0,0xa54a54a54a54a54a54a54a54,5846006554854550456983019665636292674658169520193,0,5846006554854550456983019665636292674658169520193⟩]
abbrev fn_131 (k : ℕ) (s : St) : Bool := !noptF 32472030 10754244 21717786 0xffffffffffffffffffffffff 12162663022745149669510690691669120504910627953838112 k s.ls s.pz s.ws
abbrev rs_131 : List St := (inpw_131.sublists.filter (okRoot 0xffffffffffffffffffffffff 12162663022745149669510690691669120504910627953838112 13302912681127507451022166855859792191217466712918048 8)).map (fun l => ⟨0, Nat.sub 13302912681127507451022166855859792191217466712918048 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_131 : checkNode 32472030 10754244 21717786 0xffffffffffffffffffffffff 12162663022745149669510690691669120504910627953838112 13302912681127507451022166855859792191217466712918048 8 [(15139278,8),(15153166,8),(32472000,8),(15153600,7),(31458270,7),(31488030,7),(32441280,7),(32471040,7),(1014750,7),(459214,6),(473102,6),(14680526,6),(14694414,6),(15138830,6),(15139264,6),(15153152,6),(23812822,6),(28142426,6),(10824000,5),(12976524,5),(12988428,5),(12988800,5),(14694848,5),(23069398,5),(23091222,5),(28115776,5),(28141568,5),(6494406,5),(1014720,5)] inpw_131 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_131 : (rs_131).all (fn_131 8) = true := by decide +kernel
lemma sub_131 : SubRefute 32472030 8 :=
  prove_submat chk_131 (ball_cons sub_72 (ball_cons sub_73 (ball_cons sub_126 (ball_cons sub_74 (ball_cons sub_92 (ball_cons sub_93 (ball_cons sub_94 (ball_cons sub_95 (ball_cons sub_112 (ball_cons sub_21 (ball_cons sub_22 (ball_cons sub_34 (ball_cons sub_35 (ball_cons sub_37 (ball_cons sub_38 (ball_cons sub_39 (ball_cons sub_102 (ball_cons sub_104 (ball_cons sub_6 (ball_cons sub_7 (ball_cons sub_8 (ball_cons sub_9 (ball_cons sub_36 (ball_cons sub_44 (ball_cons sub_45 (ball_cons sub_46 (ball_cons sub_47 (ball_cons sub_48 (ball_cons sub_61 (ball_nil)))))))))))))))))))))))))))))) ok_131
def inpw_132 : List W := [⟨31,0xfffff,0x1c0701c0701c0701c0701c07,0xfe3f8,0x1c0701c0701c0701c07fe3f8,1237940039303394742128345088,0,1237940039303394742128345088⟩,⟨992,0xfffff00000,0xe0380e0380e0380e0380e038,0xf1fc700000,0xe0380e0380e038f1fc70e038,5070602400986704582282724773888,0,5070602400986704582282724773888⟩,⟨31744,0x3fffffff0000000000,0x300c0300c0300c0300c0300c0,0x33fcff3f0000000000,0x300c03033fcff3f300c0300c0,20769266681946870500404680596652096,0,20769266681946870500404680596652096⟩,⟨32505856,0xfffffffc00000000000000000,0xc0300c0300c0300c0300c0300,0x3fcff3fc00000000000000000,0x3fcff3ff00c0300c0300c0300,1329227995784915872903807060280344576,0,1329227995784915872903807060280344576⟩,⟨1049633,0xffc00003ff00000003ff,0x200802008020080200802008,0xfdc00003f700000003f7,0x2008fdc08023f702008023f7,5149830563502121841379801825280,0,5149830563502121841379801825280⟩,⟨2099266,0x3ff00000ffc00003ff00000,0x40100401004010040100401,0x3fe00000ff800003fe00000,0x7fe00401ff801007fe00401,1257282852417510215180615680,0,1257282852417510215180615680⟩,⟨4198532,0x3ff00000ffc00ffc00,0x4010040100401004010040100,0x2ff00000bfc00bfc00,0x40100402ff40100bfd00bfd00,21093705987802459607388010982670336,0,21093705987802459607388010982670336⟩,⟨8397064,0xffc0000000000000000000000,0x1485214852148521485214852,0xeb40000000000000000000000,0xeb45214852148521485214852,302231454908055340187648,0,302231454908055340187648⟩,⟨16794128,0x0,0xa92a4a92a4a92a4a92a4a92a4,0x0,0xa92a4a92a4a92a4a92a4a92a4,329669641806937762844805175443457,0,329669641806937762844805175443457⟩]
abbrev fn_132 (k : ℕ) (s : St) : Bool := !noptF 32538623 11541701 20996922 0xfffffffffffffffffffffffff 43210459291547741392174553324668979232 k s.ls s.pz s.ws
abbrev rs_132 : List St := (inpw_132.sublists.filter (okRoot 0xfffffffffffffffffffffffff 43210459291547741392174553324668979232 47261439850130337350366236688423196768 9)).map (fun l => ⟨0, Nat.sub 47261439850130337350366236688423196768 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_132 : checkNode 32538623 11541701 20996922 0xfffffffffffffffffffffffff 43210459291547741392174553324668979232 47261439850130337350366236688423196768 9 [(15744495,9),(32506879,8),(32537631,8),(32538592,8),(15729135,7),(15744015,7),(15744480,7),(24118007,7),(30409661,7),(30439328,7),(31458270,7),(31488030,7),(28340091,7),(7340263,6),(13631917,6),(13645216,6),(14680526,6),(14694414,6),(11545963,6),(28312443,6),(32767,6)] inpw_132 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_132 : (rs_132).all (fn_132 9) = true := by decide +kernel
lemma sub_132 : SubRefute 32538623 9 :=
  prove_submat chk_132 (ball_cons sub_113 (ball_cons sub_105 (ball_cons sub_106 (ball_cons sub_107 (ball_cons sub_75 (ball_cons sub_76 (ball_cons sub_77 (ball_cons sub_81 (ball_cons sub_89 (ball_cons sub_90 (ball_cons sub_92 (ball_cons sub_93 (ball_cons sub_120 (ball_cons sub_26 (ball_cons sub_29 (ball_cons sub_31 (ball_cons sub_34 (ball_cons sub_35 (ball_cons sub_65 (ball_cons sub_84 (ball_cons sub_96 (ball_nil)))))))))))))))))))))) ok_132
def inpw_133 : List W := [⟨992,0xfffff,0x1c0701c0701c0701c0701c07,0xfe3f8,0x1c0701c0701c0701c07fe3f8,374144419162155665255396886249209173533983059738624,0,374144419162155665255396886249209173533983059738624⟩,⟨31744,0x3fffffff00000,0x601806018060180601806018,0x3e7f9fe700000,0x601806018063e7f9fe706018,1532501388299685959767345711219082107475692712368537600,0,1532501388299685959767345711219082107475692712368537600⟩,⟨1015808,0x3ffffc000000000000,0x380e0380e0380e0380e0380e0,0x31fc7c000000000000,0x380e03831fc7ce0380e0380e0,91343852334510660462743380431935833382320082944,0,91343852334510660462743380431935833382320082944⟩,⟨32505856,0xfffffffc00000000000000000,0xc0300c0300c0300c0300c0300,0x3fcff3fc00000000000000000,0x3fcff3ff00c0300c0300c0300,23945242848678707754106836427345869822613488893165632,0,23945242848678707754106836427345869822613488893165632⟩,⟨1082400,0xffc00ffc00003ff00000,0x40100401004010040100401,0xff800ff800003fe00000,0x401ff801ff801007fe00401,379990425711564347195424544477552708143058570444800,0,379990425711564347195424544477552708143058570444800⟩,⟨2164800,0x3ff0000000000ffc00003ff,0x802008020080200802008020,0x3df0000000000f7c00003df,0x83df0802008020f7c20083df,91366153079709191006676096522844958909962125312,0,91366153079709191006676096522844958909962125312⟩,⟨4329600,0x3ff00000ffc00,0x5014050140501405014050140,0x2bf00000afc00,0x5014050140502bf50140afd40,1532495540866237307502074068137197911824574483452133376,0,1532495540866237307502074068137197911824574483452133376⟩,⟨8659200,0xffc00003ff000000000000000,0x280a0280a0280a0280a0280a,0xfd400003f5000000000000000,0xfd40a02bf50280a0280a0280a,23945244253277206138578240791653583324142791202701312,0,23945244253277206138578240791653583324142791202701312⟩,⟨17318400,0x0,0xa5294a5294a5294a5294a5294,0x0,0xa5294a5294a5294a5294a5294,380083219455254988712560615028121820294903014359041,0,380083219455254988712560615028121820294903014359041⟩]
abbrev fn_133 (k : ℕ) (s : St) : Bool := !noptF 33554400 11836608 21717792 0xfffffffffffffffffffffffff 49818267741164133046315789073076717588113932098920908832 k s.ls s.pz s.ws
abbrev rs_133 : List St := (inpw_133.sublists.filter (okRoot 0xfffffffffffffffffffffffff 49818267741164133046315789073076717588113932098920908832 54488730341898264988469104980566761663656501732731918432 9)).map (fun l => ⟨0, Nat.sub 54488730341898264988469104980566761663656501732731918432 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_133 : checkNode 33554400 11836608 21717792 0xfffffffffffffffffffffffff 49818267741164133046315789073076717588113932098920908832 54488730341898264988469104980566761663656501732731918432 9 [(16236000,9),(1048544,8),(32538592,8),(33522656,8),(33553408,8),(24895200,8),(29224800,8),(31389600,8),(32472000,8),(507360,7),(913248,7),(980896,7),(7576800,7),(11906400,7),(14071200,7),(15153600,7),(15744480,7),(16220640,7),(16235520,7),(24871648,7),(30439328,7),(32441280,7),(32471040,7),(372064,6),(439712,6),(7569632,6),(13645216,6),(15139264,6),(15153152,6),(777952,6),(29197152,6)] inpw_133 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_133 : (rs_133).all (fn_133 9) = true := by decide +kernel
lemma sub_133 : SubRefute 33554400 9 :=
  prove_submat chk_133 (ball_cons sub_116 (ball_cons sub_97 (ball_cons sub_107 (ball_cons sub_108 (ball_cons sub_109 (ball_cons sub_119 (ball_cons sub_123 (ball_cons sub_125 (ball_cons sub_126 (ball_cons sub_54 (ball_cons sub_58 (ball_cons sub_60 (ball_cons sub_64 (ball_cons sub_68 (ball_cons sub_71 (ball_cons sub_74 (ball_cons sub_77 (ball_cons sub_79 (ball_cons sub_80 (ball_cons sub_82 (ball_cons sub_90 (ball_cons sub_94 (ball_cons sub_95 (ball_cons sub_17 (ball_cons sub_20 (ball_cons sub_27 (ball_cons sub_31 (ball_cons sub_38 (ball_cons sub_39 (ball_cons sub_57 (ball_cons sub_88 (ball_nil)))))))))))))))))))))))))))))))) ok_133
def inpw_134 : List W := [⟨31,67108863,78062137264347457784655367392671691014463495,67051512,78062137264347457784655367392671691081457656,27613727019333699767054978900456893214552445297347589817849313367425024,0,27613727019333699767054978900456893214552445297347589817849313367425024⟩,⟨992,4503599560261632,624497098114779662277242939141373528115707960,4472809476587520,624497098114779662277242939145815547508621368,438204445639143555585423593961032996942052627275324829053010462113792,0,438204445639143555585423593961032996942052627275324829053010462113792⟩,⟨31744,2475880078566256950170877952,2141132907822101699236261505627566382110998720,2417844554810339316862025728,2141132907822101701596070536681988065664172224,7238772855757858890013547364085896387600448137493972948115548045218903228416,0,7238772855757858890013547364085896387600448137493972948115548045218903228416⟩,⟨1015808,166153496997234405542215332736794624,19983907139672949192871774052523952899702654720,129802982210389813339596619971035136,19983907139766401660295319273660930806907930368,7351850636648195606084979031267860292762971216020075695655701641883201572864,0,7351850636648195606084979031267860292762971216020075695655701641883201572864⟩,⟨32505856,91343852333015278888257187560654712845960740864,68516253050307254375560368180082124227551959040,22827599282832654850965994742602880868719525888,22827599282957285189235170104633173119030269952,113105819131203759446560493686413128498846710615772613874852624074583048256,0,113105819131203759446560493686413128498846710615772613874852624074583048256⟩,⟨1082401,1360963334464214462979374101789782581247,89213871159254237468177562734481932587958280,1359634106448622506477868181534097285111,89215229464132670498727539096743210999947255,7237006015536707853118274644007454085276190690759863584555280827287693426688,0,7237006015536707853118274644007454085276190690759863584555280827287693426688⟩,⟨2164802,11149011469797627817216200199310513243422720,2865995610991042378665204202845232084388159745,10799201196602903076766369476416751565537280,2876445001914450557001520741598755074275811585,1794454050165948319268420659006098332719282939031330004537776713911762944,0,1794454050165948319268420659006098332719282939031330004537776713911762944⟩,⟨4329604,2475577847120359942443229184,28548438770961355989816820075034218428146649600,1701865322565589895726751744,28548438770961355990744972873045038277156923904,113078218885828974987778853111476516753071416421657895778396040507391213568,0,113078218885828974987778853111476516753071416421657895778396040507391213568⟩,⟨8659208,91332701960748300293223045018073916483026550784,914442179382355934048820018028439809026572370,90418371407606881586832581131920569986675900416,90418483033847818814490937263795663299351822418,7351850636544528417239231985865978245657032944838154562657495458211929522176,0,7351850636544528417239231985865978245657032944838154562657495458211929522176⟩,⟨17318416,0,58925761900687423847731280186125316474346443940,0,58925761900687423847731280186125316474346443940,431359146674410236714672241392314090783344160973843277147774688165889,0,431359146674410236714672241392314090783344160973843277147774688165889⟩]
abbrev fn_134 (k : ℕ) (s : St) : Bool := !noptF 33554431 11836613 21717818 0xfffffffffffffffffffffffffffffffffffffff 235260117815499571654239461604953209606643778368285590429374138936712390379552 k s.ls s.pz s.ws
abbrev rs_134 : List St := (inpw_134.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 235260117815499571654239461604953209606643778368285590429374138936712390379552 279371334260361903944367215656355945123315314164343153069654284228948109170784 11)).map (fun l => ⟨0, Nat.sub 279371334260361903944367215656355945123315314164343153069654284228948109170784 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_134 : checkNode 33554431 11836613 21717818 0xfffffffffffffffffffffffffffffffffffffff 235260117815499571654239461604953209606643778368285590429374138936712390379552 279371334260361903944367215656355945123315314164343153069654284228948109170784 11 [(16236015,11),(1048575,10),(32538623,10),(33554400,10),(507375,9),(15744495,9),(16220655,9),(16235535,9),(16236000,9),(24895223,9),(29224827,9),(32472030,9),(492015,8),(15139278,8),(15153166,8),(1048544,8),(7576807,8),(11906411,8),(32506879,8),(32537631,8),(32538592,8),(33522656,8),(33553408,8),(777975,8),(24871671,8),(24895200,8),(29197179,8),(29224800,8),(31359933,8),(31389600,8),(32472000,8),(913248,7),(23091222,5),(30409661,7),(19923571,5),(24871648,7),(31488030,7),(28141568,5),(15138830,6),(980896,7),(22020789,5),(20083,5),(23069398,5)] inpw_134 = true := by decide +kernel
def children134 : List St := rs_134.flatMap (kidsL 33554431 0xfffffffffffffffffffffffffffffffffffffff 235260117815499571654239461604953209606643778368285590429374138936712390379552 10)
lemma rootNongoal134 : rs_134.all (fun s => !isGoalW 11836613 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_0 : (children134.take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_1 : ((children134.drop 4).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_2 : ((children134.drop 8).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_3 : ((children134.drop 12).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_4 : ((children134.drop 16).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_5 : ((children134.drop 20).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_6 : ((children134.drop 24).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_7 : ((children134.drop 28).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_8 : ((children134.drop 32).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_9 : ((children134.drop 36).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_10 : ((children134.drop 40).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_11 : ((children134.drop 44).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_12 : ((children134.drop 48).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_13 : ((children134.drop 52).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_14 : ((children134.drop 56).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_15 : ((children134.drop 60).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_16 : ((children134.drop 64).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_17 : ((children134.drop 68).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_18 : ((children134.drop 72).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_19 : ((children134.drop 76).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_20 : ((children134.drop 80).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_21 : ((children134.drop 84).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_22 : ((children134.drop 88).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_23 : ((children134.drop 92).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_24 : ((children134.drop 96).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_25 : ((children134.drop 100).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_26 : ((children134.drop 104).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_27 : ((children134.drop 108).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_28 : ((children134.drop 112).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_29 : ((children134.drop 116).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_30 : ((children134.drop 120).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_31 : ((children134.drop 124).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_32 : ((children134.drop 128).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_33 : ((children134.drop 132).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_34 : ((children134.drop 136).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_35 : ((children134.drop 140).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_36 : ((children134.drop 144).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_37 : ((children134.drop 148).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_38 : ((children134.drop 152).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_39 : ((children134.drop 156).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_40 : ((children134.drop 160).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_41 : ((children134.drop 164).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_42 : ((children134.drop 168).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_43 : ((children134.drop 172).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_44 : ((children134.drop 176).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_45 : ((children134.drop 180).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_46 : ((children134.drop 184).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_47 : ((children134.drop 188).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_48 : ((children134.drop 192).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_49 : ((children134.drop 196).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_50 : ((children134.drop 200).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_51 : ((children134.drop 204).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_52 : ((children134.drop 208).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_53 : ((children134.drop 212).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_54 : ((children134.drop 216).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_55 : ((children134.drop 220).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_56 : ((children134.drop 224).take 4).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_57 : ((children134.drop 228).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_58 : ((children134.drop 229).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_59 : ((children134.drop 230).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_60 : ((children134.drop 231).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_61 : ((children134.drop 232).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_62 : ((children134.drop 233).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_63 : ((children134.drop 234).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_64 : ((children134.drop 235).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_65 : ((children134.drop 236).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_66 : ((children134.drop 237).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_67 : ((children134.drop 238).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_68 : ((children134.drop 239).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_69 : ((children134.drop 240).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_70 : ((children134.drop 241).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_71 : ((children134.drop 242).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_72 : ((children134.drop 243).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_73 : ((children134.drop 244).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_74 : ((children134.drop 245).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_75 : ((children134.drop 246).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_76 : ((children134.drop 247).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_77 : ((children134.drop 248).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_78 : ((children134.drop 249).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_79 : ((children134.drop 250).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_80 : ((children134.drop 251).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_81 : ((children134.drop 252).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_82 : ((children134.drop 253).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_83 : ((children134.drop 254).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_84 : ((children134.drop 255).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_85 : ((children134.drop 256).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_86 : ((children134.drop 257).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_87 : ((children134.drop 258).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_88 : ((children134.drop 259).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_89 : ((children134.drop 260).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_90 : ((children134.drop 261).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_91 : ((children134.drop 262).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_92 : ((children134.drop 263).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_93 : ((children134.drop 264).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_94 : ((children134.drop 265).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_95 : ((children134.drop 266).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_96 : ((children134.drop 267).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_97 : ((children134.drop 268).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_98 : ((children134.drop 269).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_99 : ((children134.drop 270).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_100 : ((children134.drop 271).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_101 : ((children134.drop 272).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_102 : ((children134.drop 273).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_103 : ((children134.drop 274).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_104 : ((children134.drop 275).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_105 : ((children134.drop 276).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_106 : ((children134.drop 277).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_107 : ((children134.drop 278).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_108 : ((children134.drop 279).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_109 : ((children134.drop 280).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_110 : ((children134.drop 281).take 1).all (fn_134 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma check134_111 : (children134.drop 282).all (fn_134 10) = true := by decide +kernel
lemma tail134_110 : (children134.drop 281).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 281 1 check134_110 check134_111
lemma tail134_109 : (children134.drop 280).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 280 1 check134_109 tail134_110
lemma tail134_108 : (children134.drop 279).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 279 1 check134_108 tail134_109
lemma tail134_107 : (children134.drop 278).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 278 1 check134_107 tail134_108
lemma tail134_106 : (children134.drop 277).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 277 1 check134_106 tail134_107
lemma tail134_105 : (children134.drop 276).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 276 1 check134_105 tail134_106
lemma tail134_104 : (children134.drop 275).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 275 1 check134_104 tail134_105
lemma tail134_103 : (children134.drop 274).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 274 1 check134_103 tail134_104
lemma tail134_102 : (children134.drop 273).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 273 1 check134_102 tail134_103
lemma tail134_101 : (children134.drop 272).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 272 1 check134_101 tail134_102
lemma tail134_100 : (children134.drop 271).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 271 1 check134_100 tail134_101
lemma tail134_99 : (children134.drop 270).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 270 1 check134_99 tail134_100
lemma tail134_98 : (children134.drop 269).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 269 1 check134_98 tail134_99
lemma tail134_97 : (children134.drop 268).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 268 1 check134_97 tail134_98
lemma tail134_96 : (children134.drop 267).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 267 1 check134_96 tail134_97
lemma tail134_95 : (children134.drop 266).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 266 1 check134_95 tail134_96
lemma tail134_94 : (children134.drop 265).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 265 1 check134_94 tail134_95
lemma tail134_93 : (children134.drop 264).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 264 1 check134_93 tail134_94
lemma tail134_92 : (children134.drop 263).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 263 1 check134_92 tail134_93
lemma tail134_91 : (children134.drop 262).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 262 1 check134_91 tail134_92
lemma tail134_90 : (children134.drop 261).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 261 1 check134_90 tail134_91
lemma tail134_89 : (children134.drop 260).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 260 1 check134_89 tail134_90
lemma tail134_88 : (children134.drop 259).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 259 1 check134_88 tail134_89
lemma tail134_87 : (children134.drop 258).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 258 1 check134_87 tail134_88
lemma tail134_86 : (children134.drop 257).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 257 1 check134_86 tail134_87
lemma tail134_85 : (children134.drop 256).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 256 1 check134_85 tail134_86
lemma tail134_84 : (children134.drop 255).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 255 1 check134_84 tail134_85
lemma tail134_83 : (children134.drop 254).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 254 1 check134_83 tail134_84
lemma tail134_82 : (children134.drop 253).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 253 1 check134_82 tail134_83
lemma tail134_81 : (children134.drop 252).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 252 1 check134_81 tail134_82
lemma tail134_80 : (children134.drop 251).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 251 1 check134_80 tail134_81
lemma tail134_79 : (children134.drop 250).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 250 1 check134_79 tail134_80
lemma tail134_78 : (children134.drop 249).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 249 1 check134_78 tail134_79
lemma tail134_77 : (children134.drop 248).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 248 1 check134_77 tail134_78
lemma tail134_76 : (children134.drop 247).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 247 1 check134_76 tail134_77
lemma tail134_75 : (children134.drop 246).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 246 1 check134_75 tail134_76
lemma tail134_74 : (children134.drop 245).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 245 1 check134_74 tail134_75
lemma tail134_73 : (children134.drop 244).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 244 1 check134_73 tail134_74
lemma tail134_72 : (children134.drop 243).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 243 1 check134_72 tail134_73
lemma tail134_71 : (children134.drop 242).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 242 1 check134_71 tail134_72
lemma tail134_70 : (children134.drop 241).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 241 1 check134_70 tail134_71
lemma tail134_69 : (children134.drop 240).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 240 1 check134_69 tail134_70
lemma tail134_68 : (children134.drop 239).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 239 1 check134_68 tail134_69
lemma tail134_67 : (children134.drop 238).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 238 1 check134_67 tail134_68
lemma tail134_66 : (children134.drop 237).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 237 1 check134_66 tail134_67
lemma tail134_65 : (children134.drop 236).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 236 1 check134_65 tail134_66
lemma tail134_64 : (children134.drop 235).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 235 1 check134_64 tail134_65
lemma tail134_63 : (children134.drop 234).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 234 1 check134_63 tail134_64
lemma tail134_62 : (children134.drop 233).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 233 1 check134_62 tail134_63
lemma tail134_61 : (children134.drop 232).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 232 1 check134_61 tail134_62
lemma tail134_60 : (children134.drop 231).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 231 1 check134_60 tail134_61
lemma tail134_59 : (children134.drop 230).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 230 1 check134_59 tail134_60
lemma tail134_58 : (children134.drop 229).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 229 1 check134_58 tail134_59
lemma tail134_57 : (children134.drop 228).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 228 1 check134_57 tail134_58
lemma tail134_56 : (children134.drop 224).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 224 4 check134_56 tail134_57
lemma tail134_55 : (children134.drop 220).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 220 4 check134_55 tail134_56
lemma tail134_54 : (children134.drop 216).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 216 4 check134_54 tail134_55
lemma tail134_53 : (children134.drop 212).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 212 4 check134_53 tail134_54
lemma tail134_52 : (children134.drop 208).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 208 4 check134_52 tail134_53
lemma tail134_51 : (children134.drop 204).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 204 4 check134_51 tail134_52
lemma tail134_50 : (children134.drop 200).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 200 4 check134_50 tail134_51
lemma tail134_49 : (children134.drop 196).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 196 4 check134_49 tail134_50
lemma tail134_48 : (children134.drop 192).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 192 4 check134_48 tail134_49
lemma tail134_47 : (children134.drop 188).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 188 4 check134_47 tail134_48
lemma tail134_46 : (children134.drop 184).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 184 4 check134_46 tail134_47
lemma tail134_45 : (children134.drop 180).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 180 4 check134_45 tail134_46
lemma tail134_44 : (children134.drop 176).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 176 4 check134_44 tail134_45
lemma tail134_43 : (children134.drop 172).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 172 4 check134_43 tail134_44
lemma tail134_42 : (children134.drop 168).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 168 4 check134_42 tail134_43
lemma tail134_41 : (children134.drop 164).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 164 4 check134_41 tail134_42
lemma tail134_40 : (children134.drop 160).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 160 4 check134_40 tail134_41
lemma tail134_39 : (children134.drop 156).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 156 4 check134_39 tail134_40
lemma tail134_38 : (children134.drop 152).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 152 4 check134_38 tail134_39
lemma tail134_37 : (children134.drop 148).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 148 4 check134_37 tail134_38
lemma tail134_36 : (children134.drop 144).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 144 4 check134_36 tail134_37
lemma tail134_35 : (children134.drop 140).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 140 4 check134_35 tail134_36
lemma tail134_34 : (children134.drop 136).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 136 4 check134_34 tail134_35
lemma tail134_33 : (children134.drop 132).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 132 4 check134_33 tail134_34
lemma tail134_32 : (children134.drop 128).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 128 4 check134_32 tail134_33
lemma tail134_31 : (children134.drop 124).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 124 4 check134_31 tail134_32
lemma tail134_30 : (children134.drop 120).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 120 4 check134_30 tail134_31
lemma tail134_29 : (children134.drop 116).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 116 4 check134_29 tail134_30
lemma tail134_28 : (children134.drop 112).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 112 4 check134_28 tail134_29
lemma tail134_27 : (children134.drop 108).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 108 4 check134_27 tail134_28
lemma tail134_26 : (children134.drop 104).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 104 4 check134_26 tail134_27
lemma tail134_25 : (children134.drop 100).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 100 4 check134_25 tail134_26
lemma tail134_24 : (children134.drop 96).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 96 4 check134_24 tail134_25
lemma tail134_23 : (children134.drop 92).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 92 4 check134_23 tail134_24
lemma tail134_22 : (children134.drop 88).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 88 4 check134_22 tail134_23
lemma tail134_21 : (children134.drop 84).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 84 4 check134_21 tail134_22
lemma tail134_20 : (children134.drop 80).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 80 4 check134_20 tail134_21
lemma tail134_19 : (children134.drop 76).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 76 4 check134_19 tail134_20
lemma tail134_18 : (children134.drop 72).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 72 4 check134_18 tail134_19
lemma tail134_17 : (children134.drop 68).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 68 4 check134_17 tail134_18
lemma tail134_16 : (children134.drop 64).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 64 4 check134_16 tail134_17
lemma tail134_15 : (children134.drop 60).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 60 4 check134_15 tail134_16
lemma tail134_14 : (children134.drop 56).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 56 4 check134_14 tail134_15
lemma tail134_13 : (children134.drop 52).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 52 4 check134_13 tail134_14
lemma tail134_12 : (children134.drop 48).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 48 4 check134_12 tail134_13
lemma tail134_11 : (children134.drop 44).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 44 4 check134_11 tail134_12
lemma tail134_10 : (children134.drop 40).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 40 4 check134_10 tail134_11
lemma tail134_9 : (children134.drop 36).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 36 4 check134_9 tail134_10
lemma tail134_8 : (children134.drop 32).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 32 4 check134_8 tail134_9
lemma tail134_7 : (children134.drop 28).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 28 4 check134_7 tail134_8
lemma tail134_6 : (children134.drop 24).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 24 4 check134_6 tail134_7
lemma tail134_5 : (children134.drop 20).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 20 4 check134_5 tail134_6
lemma tail134_4 : (children134.drop 16).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 16 4 check134_4 tail134_5
lemma tail134_3 : (children134.drop 12).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 12 4 check134_3 tail134_4
lemma tail134_2 : (children134.drop 8).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 8 4 check134_2 tail134_3
lemma tail134_1 : (children134.drop 4).all (fn_134 10) = true :=
  all_next children134 (fn_134 10) 4 4 check134_1 tail134_2
lemma childrenRefute134 : children134.all (fn_134 10) = true :=
  all_first children134 (fn_134 10) 4 check134_0 tail134_1
lemma ok_134 : rs_134.all (fn_134 11) = true :=
  expand_refute 33554431 11836613 21717818 0xfffffffffffffffffffffffffffffffffffffff 235260117815499571654239461604953209606643778368285590429374138936712390379552 8 rs_134 rootNongoal134 childrenRefute134
lemma main_refute : SubRefute CELL_FULL 11 :=
  prove_submat chk_134 (ball_cons sub_128 (ball_cons sub_127 (ball_cons sub_132 (ball_cons sub_133 (ball_cons sub_110 (ball_cons sub_113 (ball_cons sub_114 (ball_cons sub_115 (ball_cons sub_116 (ball_cons sub_129 (ball_cons sub_130 (ball_cons sub_131 (ball_cons sub_52 (ball_cons sub_72 (ball_cons sub_73 (ball_cons sub_97 (ball_cons sub_98 (ball_cons sub_99 (ball_cons sub_105 (ball_cons sub_106 (ball_cons sub_107 (ball_cons sub_108 (ball_cons sub_109 (ball_cons sub_111 (ball_cons sub_117 (ball_cons sub_119 (ball_cons sub_121 (ball_cons sub_123 (ball_cons sub_124 (ball_cons sub_125 (ball_cons sub_126 (ball_cons sub_58 (ball_cons sub_45 (ball_cons sub_89 (ball_cons sub_40 (ball_cons sub_82 (ball_cons sub_93 (ball_cons sub_47 (ball_cons sub_37 (ball_cons sub_60 (ball_cons sub_42 (ball_cons sub_13 (ball_cons sub_44 (ball_nil)))))))))))))))))))))))))))))))))))))))))))) ok_134

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 5) (v : Fin 5) => (11836613 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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
end PEqualNP.Outside.V_meta_123750__k12_aux

namespace PEqualNP.Outside.V_meta_123750__k12.Wit
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩,
      ⟨GateOp.and, [10, 8]⟩,
      ⟨GateOp.or, [3, 0]⟩,
      ⟨GateOp.and, [10, 7]⟩,
      ⟨GateOp.and, [12, 6]⟩,
      ⟨GateOp.or, [9, 8]⟩,
      ⟨GateOp.and, [5, 1]⟩,
      ⟨GateOp.or, [15, 16]⟩,
      ⟨GateOp.or, [14, 13]⟩,
      ⟨GateOp.or, [17, 18]⟩,
      ⟨GateOp.not, [19]⟩,
      ⟨GateOp.or, [11, 20]⟩], 21⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by decide

end PEqualNP.Outside.V_meta_123750__k12.Wit

open PEqualNP.Outside.V_meta_123750__k12.Wit in
theorem PEqualNP.Outside.V_meta_123750__k12 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11836613 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11836613 (5 * i.val + j.val)) C →
  12 ≤ C.size) := by
  refine ⟨⟨wit, legal, earlier, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_123750__k12_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    (by omega) hr
