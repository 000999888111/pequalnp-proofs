import PEqualNP.Defs


namespace PEqualNP.Outside.V_meta_127671__k13.Minor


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

def originalPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

lemma valid_originalPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ originalPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [originalPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩

def sampleMask : List ℕ := [256, 0, 67649728, 8913024, 272650688, 8320, 0, 0, 0, 16785664, 83902720, 565248, 0, 0, 0, 0, 83886336, 25690112, 71827520, 0, 1346371648, 281542656, 0, 0, 0, 285212672, 0, 84410368, 0, 1358962688, 0, 1149280384]

def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  let all := originalPairs M target cells
  if M = 4294967295 then
    (all.filter fun pq => (sampleMask.getD pq.1 0).testBit pq.2) ++ all.take 1
  else all

lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hp
  apply valid_originalPairs M target cells pq
  unfold mkPairs at hp
  split at hp
  · rcases List.mem_append.mp hp with hf | ht
    · exact (List.mem_filter.mp hf).1
    · exact (List.take_sublist _ _).subset ht
  · exact hp

lemma positive_mkPairs {M target : ℕ} {cells : List ℕ}
    (h : 0 < (originalPairs M target cells).length) : 0 < (mkPairs M target cells).length := by
  unfold mkPairs
  split
  · simp only [List.length_append, List.length_take]
    omega
  · exact h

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

def splitTest (m : ℕ) (w : W) (ws : List W) : Bool :=
  st (ncuts true ws) fun suf =>
    orB (Nat.beq (w.s0 ||| suf) m) (Nat.beq ((w.hi &&& w.s1) ||| suf) m)

def directedOne (m : Nat) : List W → Nat → Bool
  | [], _ => true
  | w :: rest, pre =>
    st (pre ||| ncuts true rest) fun suf =>
    Bool.rec (motive := fun _ => Bool) false
      (st (pre ||| w.s1) (directedOne m rest))
      (orB (Nat.beq (suf ||| w.s0) m) (Nat.beq (suf ||| (w.hi &&& w.s1)) m))
def disjPair (m : Nat) (ws : List W) : Bool := Bool.rec (motive := fun _ => Bool) (orB (Nat.beq 0 m) (directedOne m ws 0)) true (Nat.beq (ncuts false ws) m)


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

def lazyNat (v : ℕ) (f : ℕ → Bool) : Bool := f v

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  lazyNat (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (lazyNat (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
       lazyNat (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
       lazyNat (Nat.lor x y) fun zc =>
       lazyNat (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
         Bool.rec (motive := fun _ => Bool) false
           (Bool.rec (motive := fun _ => Bool) false
             (lazyNat (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
              lazyNat (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
              lazyNat (Nat.xor zlo zhi) fun zs1 =>
              lazyNat (Nat.land zlo zs1) fun zs0 =>
              lazyNat (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
               revK mid post fun m => revK pre m fun r =>
                 orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (Bool.rec (motive := fun _ => Bool) false
                       (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
                       (Nat.beq baseZ m60))
                     (Nat.ble (Nat.sub sz 1) maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (lazyNat (Nat.sub pz0 a.c) fun pza =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                           (Nat.beq (Nat.lor baseZ sa) m60))
                         (Nat.beq (Nat.land pza guard) guard))
                     (Nat.ble sz maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (lazyNat (Nat.sub pz0 b.c) fun pzb =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                           (Nat.beq (Nat.lor baseZ sb) m60))
                         (Nat.beq (Nat.land pzb guard) guard))
                     (Nat.ble sz maxNext))
                   (Bool.rec (motive := fun _ => Bool) false
                     (lazyNat (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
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
      lazyNat (wsep d b) fun sb =>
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
      lazyNat (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  lazyNat (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (lazyNat (Nat.sub pz a.c) fun pz0 =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (lazyNat (Nat.xor m60 a.lo) fun zlo =>
             lazyNat (Nat.xor m60 a.hi) fun zhi =>
             lazyNat (Nat.land a.hi a.s1) fun zs0 =>
             lazyNat (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
              revK pre post fun r =>
                orB
                  (Bool.rec (motive := fun _ => Bool) false
                    (Bool.rec (motive := fun _ => Bool) false
                      (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
                      (Nat.beq baseZ m60))
                    (Nat.ble sz maxNext))
                  (Bool.rec (motive := fun _ => Bool) false
                    (lazyNat (Nat.sub pz0 a.c) fun pza =>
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
  lazyNat (lenW ws) fun sz =>
    lazyNat (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

structure FourRows where
  p : ℕ
  q : ℕ
  r : ℕ
  s : ℕ

def goodWire (c : FourRows) (w : W) : Bool :=
  ((!w.tt.testBit c.p || w.tt.testBit c.q) &&
  (!w.tt.testBit c.q || w.tt.testBit c.r)) &&
  (!w.tt.testBit c.r || w.tt.testBit c.s)

def chains : List FourRows := [⟨0,8,10,14⟩,⟨0,8,9,13⟩,⟨0,8,10,26⟩,
  ⟨0,8,9,15⟩,⟨0,8,10,15⟩,⟨0,8,10,30⟩,⟨0,8,11,15⟩]

/-- With two gates beyond the connection minimum, a decreasing chain forces both gates
to be negations. A consistent polarity for the live wires is then necessary. -/
def chainCheck (cell target m k : ℕ) (ws : List W) : Bool :=
  if (lenW ws)+1 = k ∧ cell = 4294967295 ∧ target = 2855734847 then
    if chains.any (fun c => ws.all (goodWire c)) then disjPairGo m ws 0 0 else true
  else true

def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ ls pz ws => Bool.rec (motive := fun _ => Bool) false (stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws) (chainCheck cell target m60 (k2+3) ws))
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
  simp only [lazyNat, brec, revK_eq, orB_eq, callChk_eq]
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
    change lazyNat (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [lazyNat, brec, brec, ih, bOne_eq, bOne_eq]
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
    change lazyNat (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [lazyNat, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne kidsUOne
  simp only [lazyNat, brec, revK_eq, orB_eq, callChk_eq]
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
  simp only [lazyNat, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem guarded_refute (b value : Bool) (h : !value = true) :
    !(Bool.rec (motive := fun _ => Bool) false value b) = true := by cases b <;> simp_all

theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  apply guarded_refute (chainCheck cell target m60 (k+3) s.ws)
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

theorem splitTest_of_go {m : ℕ} {w : W} {rest : List W}
    (h : disjPairGo m (w :: rest) 0 0 = true) :
    orB (Nat.beq 0 m) (splitTest m w rest) = true := by
  simp only [disjPairGo, stT_eq, st_eq, brec, orB_eq] at h
  simp only [orB_eq, splitTest, st_eq, lor_eq, land_eq, Nat.zero_or, Nat.or_zero] at *
  cases hm : Nat.beq 0 m <;>
    cases ha : Nat.beq (w.s0 ||| ncuts true rest) m <;>
    cases hb : Nat.beq ((w.hi &&& w.s1) ||| ncuts true rest) m <;>
    simp only [hm, ha, hb, Bool.false_or, Bool.true_or, Bool.or_false, Bool.false_eq_true,
      ite_false, ite_true] at * <;>
    split_ifs at h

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
      by_cases hm : Nat.beq 0 (2 ^ pairs.length - 1) = true
      · simp [orB_eq,hm]
      · simp only [orB_eq,hm,Bool.false_or]
        suffices hd : ∀ (pre rest : List W), ws.Perm (pre ++ rest) →
            directedOne (2 ^ pairs.length - 1) rest (ncuts true pre) = true by
          exact hd [] ws (by simp)
        intro pre rest; induction rest generalizing pre with
        | nil => intro _; rfl
        | cons a rest ih =>
          intro hperm
          have hp' := hperm.trans List.perm_middle
          have he : (ws.map W.tt).toFinset = ((a :: (pre ++ rest)).map W.tt).toFinset := by
            ext x; simp only [List.mem_toFinset]; exact (hp'.map W.tt).mem_iff
          have hg := disjPairGo_of_split (a :: (pre ++ rest)) ((hp'.map W.tt).nodup_iff.mp hnd)
            (fun w hw => hwf w (hp'.mem_iff.mpr hw)) R S 0 0 (he ▸ hR) (he ▸ hS) hdisj
            (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
          have hh := splitTest_of_go hg
          simp only [orB_eq, hm, Bool.false_or, splitTest, st_eq, ncuts_append] at hh
          unfold directedOne
          simp only [st_eq, brec]
          rw [show (orB _ _) = true by simpa only [orB_eq,Nat.or_comm] using hh]
          simp only [↓reduceIte]
          have hpnext : ws.Perm ((a :: pre) ++ rest) := hp'
          have hnext := ih (a :: pre) hpnext
          simpa only [ncuts_cons, wsep, Nat.or_comm] using hnext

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

inductive GateCount (M target : ℕ) : List ℕ → Finset ℕ → ℕ → Prop where
  | done : GateCount M target [] {target} 0
  | bin {a b z n : ℕ} {r : Finset ℕ} {zs : List ℕ}
      (hab : a ≠ b) (hz : z ∈ bopM M a b) (hnew : z ∉ r)
      (tail : GateCount M target zs (insert z r) n) :
      GateCount M target (z :: zs) (insert a (insert b r)) n
  | neg {a z n : ℕ} {r : Finset ℕ} {zs : List ℕ}
      (hz : z ∈ uopM M a) (hnew : z ∉ r)
      (tail : GateCount M target zs (insert z r) n) :
      GateCount M target (z :: zs) (insert a r) (n+1)

theorem countTrace {M target : ℕ} {zs : List ℕ} {s : Finset ℕ}
    (h : liveTrace (bopM M) (uopM M) target zs s) : ∃ n, GateCount M target zs s n := by
  induction zs generalizing s with
  | nil => change s = {target} at h; exact ⟨0, h ▸ GateCount.done⟩
  | cons z zs ih =>
    rcases h with ⟨_,⟨A,r,hok,hout,rfl,rfl⟩,ht⟩
    obtain ⟨n,tail⟩ := ih ht
    have hz : z ∉ r := fun h => hout (Finset.mem_union_right _ h)
    rcases hok with ⟨a,b,hab,rfl,hz'⟩ | ⟨a,rfl,hz'⟩
    · exact ⟨_,by simpa using GateCount.bin hab hz' hz tail⟩
    · exact ⟨_,by simpa using GateCount.neg hz' hz tail⟩

/-- Joining all live wires into one output needs at least one fewer binary gate than wires. -/
theorem countBound {M t n : ℕ} {zs : List ℕ} {s : Finset ℕ}
    (h : GateCount M t zs s n) : s.card+n ≤ zs.length+1 := by
  induction h with
  | done => simp
  | @bin a b z n r zs hab hz hnew tail ih =>
    rw [Finset.card_insert_of_notMem hnew] at ih
    have := Finset.card_insert_le a (insert b r); have := Finset.card_insert_le b r
    simp only [List.length_cons]; omega
  | @neg a z n r zs hz hnew tail ih =>
    rw [Finset.card_insert_of_notMem hnew] at ih
    have := Finset.card_insert_le a r
    simp only [List.length_cons]; omega

def Up (p q w : ℕ) := w.testBit p = true → w.testBit q = true

theorem monGate {M p q a b z : ℕ} (h : z ∈ bopM M a b) (ha : Up p q a) (hb : Up p q b) : Up p q z := by
  intro hp; cases hq : z.testBit q
  · have := bopM_mon M p q a b z h ⟨hp,hq⟩
    rcases this with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · simp [ha h1] at h2
    · simp [hb h1] at h2
  · rfl

theorem monoCount {M t n p q : ℕ} {zs : List ℕ} {s : Finset ℕ}
    (h : GateCount M t zs s n) (hn : n=0) (hu : ∀ w∈s, Up p q w) : Up p q t := by
  induction h with
  | done => exact hu _ (by simp)
  | @bin a b z n r zs hab hz hnew tail ih =>
    apply ih hn; intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hr
    · exact monGate hz (hu _ (by simp)) (hu _ (by simp))
    · exact hu _ (by simp [hr])
  | neg => omega

/-- A truth pattern of 1,0,1,0 along a chain of the current wire values requires two negations.
A single negated monotone wire can fall on at most one of the two decreasing intervals. -/
theorem twoNeg {M t n p q r s : ℕ} {zs : List ℕ} {bank : Finset ℕ}
    (h : GateCount M t zs bank n)
    (hm : M.testBit p=true ∧ M.testBit q=true ∧ M.testBit r=true ∧ M.testBit s=true)
    (ht : t.testBit p=true ∧ t.testBit q=false ∧ t.testBit r=true ∧ t.testBit s=false)
    (hu : ∀ w∈bank, Up p q w ∧ Up q r w ∧ Up r s w) : 2 ≤ n := by
  induction h with
  | done => have h1 := (hu _ (by simp)).1 ht.1; simp [ht.2.1] at h1
  | @bin a b z n bank zs hab hz hnew tail ih =>
    apply ih; intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hr
    · have ha := hu a (by simp); have hb := hu b (by simp)
      exact ⟨monGate hz ha.1 hb.1,monGate hz ha.2.1 hb.2.1, monGate hz ha.2.2 hb.2.2⟩
    · exact hu _ (by simp [hr])
  | @neg a z n bank zs hz hnew tail ih =>
    by_contra! hsmall
    have hn : n=0 := by omega
    have ha := hu a (by simp)
    have hneg : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
    have hzpw : Up p q z ∨ Up r s z := by
      subst z; unfold Up
      simp only [Nat.testBit_xor,hm.1,hm.2.1,hm.2.2.1,hm.2.2.2,Bool.true_xor]
      unfold Up at ha
      cases h1 : a.testBit p <;> cases h2 : a.testBit q <;> cases h3 : a.testBit r <;> cases h4 : a.testBit s <;> simp_all
    rcases hzpw with h1 | h2
    · have hgoal : Up p q t := monoCount tail hn (fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | hr
        · exact h1
        · exact (hu _ (by simp [hr])).1)
      simpa [ht.2.1] using hgoal ht.1
    · have hgoal : Up r s t := monoCount tail hn (fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | hr
        · exact h2
        · exact (hu _ (by simp [hr])).2.2)
      simpa [ht.2.2.2] using hgoal ht.2.2.1

/-- Equality in the connection bound forces every operand to be consumed at its gate.
Each current wire therefore has a consistent polarity in the output formula. -/
theorem countTightSplit {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {s : Finset ℕ} {n : ℕ} (h : GateCount M target zs s n)
    (htight : s.card+n=zs.length+1) :
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  induction h with
  | done =>
    refine ⟨{target},∅,Finset.Subset.refl _, Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr => ?_⟩
    have hpr := hp _ (List.getElem_mem hr)
    exact Or.inl ⟨target, by simp,hpr.2.1,hpr.2.2.2⟩
  | @bin a b z n rest zs hab hz hzr tail ih =>
    have hc := countBound tail
    rw [Finset.card_insert_of_notMem hzr] at hc
    simp only [List.length_cons] at htight
    have h2 := Finset.card_insert_le a (insert b rest)
    have h1 := Finset.card_insert_le b rest
    have ha_nr : a ∉ rest := by
      intro ha
      rw [Finset.insert_comm,Finset.insert_eq_of_mem ha] at htight; omega
    have hb_nr : b ∉ rest := by
      intro hb
      rw [Finset.insert_eq_of_mem hb] at htight
      have := Finset.card_insert_le a rest
      omega
    have heq : (insert z rest).card + n = zs.length+1 := by rw [Finset.card_insert_of_notMem hzr]; omega
    obtain ⟨R',S',hR',hS',hdisj,hcov⟩ := ih heq
    have hsubR : R'.erase z ⊆ rest := fun u hu =>
      (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
    have hsubS : S'.erase z ⊆ rest := fun u hu =>
      (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
    by_cases hzR : z ∈ R'
    · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
      have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
      refine ⟨insert a (insert b (R'.erase z)), S',
        Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
        hSrest.trans (fun u hu => by simp [hu]), ?_, fun r hr => ?_⟩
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
          hRrest.trans (fun u hu => by simp [hu]),
          Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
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
        exact ⟨R', S', hRrest.trans (fun u hu => by simp [hu]), hSrest.trans (fun u hu => by simp [hu]), hdisj, hcov⟩
  | @neg a z n rest zs hz hzr tail ih =>
    have hc := countBound tail
    rw [Finset.card_insert_of_notMem hzr] at hc
    simp only [List.length_cons] at htight
    have hi := Finset.card_insert_le a rest
    have ha_nr : a ∉ rest := by
      intro ha; rw [Finset.insert_eq_of_mem ha] at htight; omega
    have heq : (insert z rest).card+n=zs.length+1 := by rw [Finset.card_insert_of_notMem hzr]; omega
    obtain ⟨R',S',hR',hS',hdisj,hcov⟩ := ih heq
    have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
    have crop : ∀ V : Finset ℕ, V ⊆ insert z rest → V.erase z ⊆ rest := fun V hV u hu =>
      (Finset.mem_insert.mp (hV (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
    let R := (if z ∈ S' then insert a (R'.erase z) else R'.erase z)
    let S := (if z ∈ R' then insert a (S'.erase z) else S'.erase z)
    have desc : ∀ (u : ℕ), (u ∈ R ↔ (u=a ∧ z∈S') ∨ (u≠z ∧ u∈R')) ∧
        (u ∈ S ↔ (u=a ∧ z∈R') ∨ (u≠z ∧ u∈S')) := by
      intro u; by_cases hR : z∈R' <;> by_cases hS : z∈S' <;> simp only [R,S,hR,hS,ite_true,ite_false,Finset.mem_insert,Finset.mem_erase,and_true,and_false,false_or]
    refine ⟨R,S,?_,?_,?_,fun i hi => ?_⟩
    · intro u hu; rcases (desc u).1.mp hu with ⟨rfl,_⟩ | ⟨hn,hm⟩
      · simp
      · exact Finset.mem_insert_of_mem (crop R' hR' (Finset.mem_erase.mpr ⟨hn,hm⟩))
    · intro u hu; rcases (desc u).2.mp hu with ⟨rfl,_⟩ | ⟨hn,hm⟩
      · simp
      · exact Finset.mem_insert_of_mem (crop S' hS' (Finset.mem_erase.mpr ⟨hn,hm⟩))
    · rw [Finset.disjoint_left]; intro u hu hv
      rcases (desc u).1.mp hu with ⟨rfl,hs⟩ | ⟨hn,hr⟩
      · rcases (desc u).2.mp hv with ⟨_,hr⟩ | ⟨hn,hs'⟩
        · exact Finset.disjoint_left.mp hdisj hr hs
        · exact ha_nr (crop S' hS' (Finset.mem_erase.mpr ⟨hn,hs'⟩))
      · rcases (desc u).2.mp hv with ⟨rfl,_⟩ | ⟨_,hs⟩
        · exact ha_nr (crop R' hR' (Finset.mem_erase.mpr ⟨hn,hr⟩))
        · exact Finset.disjoint_left.mp hdisj hr hs
    · have hpq := hp _ (List.getElem_mem hi)
      rcases hcov i hi with ⟨u,hu,huv⟩ | ⟨u,hu,huv⟩
      · by_cases h : u=z
        · subst u; right; refine ⟨a,(desc _).2.mpr (Or.inl ⟨rfl,hu⟩),?_⟩
          rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpq.1,hpq.2.2.1] at huv
          simpa using huv
        · exact Or.inl ⟨u,(desc _).1.mpr (Or.inr ⟨h,hu⟩),huv⟩
      · by_cases h : u=z
        · subst u; left; refine ⟨a,(desc _).1.mpr (Or.inl ⟨rfl,hu⟩),?_⟩
          rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpq.1,hpq.2.2.1] at huv
          simpa using huv
        · exact Or.inr ⟨u,(desc _).2.mpr (Or.inr ⟨h,hu⟩),huv⟩

theorem goodWire_up (c : FourRows) (w : W) (h : goodWire c w = true) :
    Up c.p c.q w.tt ∧ Up c.q c.r w.tt ∧ Up c.r c.s w.tt := by
  unfold goodWire at h; unfold Up
  cases h1 : w.tt.testBit c.p <;> cases h2 : w.tt.testBit c.q <;>
    cases h3 : w.tt.testBit c.r <;> cases h4 : w.tt.testBit c.s <;> simp_all

theorem chain_rows : ∀ c ∈ chains,
    ((4294967295 : ℕ).testBit c.p=true ∧ (4294967295 : ℕ).testBit c.q=true ∧
     (4294967295 : ℕ).testBit c.r=true ∧ (4294967295 : ℕ).testBit c.s=true) ∧
    ((2855734847 : ℕ).testBit c.p=true ∧ (2855734847 : ℕ).testBit c.q=false ∧
     (2855734847 : ℕ).testBit c.r=true ∧ (2855734847 : ℕ).testBit c.s=false) := by
  intro c hc; unfold chains at hc; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem chainCheck_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) : chainCheck M target (2^pairs.length-1) k ws=true := by
  unfold chainCheck; split
  next hg =>
    obtain ⟨hs,rfl,rfl⟩ := hg
    split
    next hc =>
      obtain ⟨c,hc,hw⟩ := List.any_eq_true.mp hc
      obtain ⟨n,ht⟩ := countTrace h
      obtain ⟨hm,hgoal⟩ := chain_rows c hc
      have hn := twoNeg ht hm hgoal (fun u hu => by
        obtain ⟨w,hw',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
        exact goodWire_up c w (List.all_eq_true.mp hw w hw'))
      have hb := countBound ht
      rw [lenW_eq] at hs
      have he : (ws.map W.tt).toFinset.card=ws.length := by rw [List.toFinset_card_of_nodup hnd,List.length_map]
      have htight : (ws.map W.tt).toFinset.card+n=zs.length+1 := by omega
      obtain ⟨R,S,hR,hS,hd,hcov⟩ := countTightSplit hp ht htight
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hd
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp,by simp⟩)
    next => rfl
  next => rfl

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
        have hg := chainCheck_live hp hnd hwf (livePor_to_trace hpor) hle
        change Bool.rec (motive := fun _ => Bool) false (_ : Bool)
          (chainCheck M target (2 ^ pairs.length - 1) (k+3) ws) = true
        rw [hg]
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

def NM : ℕ := 32
def CELL_FULL : ℕ := 4294967295
def TARGET_FULL : ℕ := 2855734847

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def f (x : Fin 5 → Bool) : Bool := (2855734847 : ℕ).testBit (tableIndex x)

def allCells : List (Fin 5 → Bool) := (List.range 32).map (fun r i => r.testBit i.val)
def oneRow (p : Fin 5 → Bool) : List Bool := List.ofFn p
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [2863311530, 3435973836, 4042322160, 4278255360, 4294901760]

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
        have hmem : (p, q) ∈ originalPairs M target (List.range NM) := by
          simp only [originalPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact positive_mkPairs (List.length_pos_of_mem hmem)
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
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 5 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 5).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map f) = TARGET_FULL := by decide +kernel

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


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub202116108 : SubRefute 202116108 4 :=
  prove_node (M:=202116108) (target:=134482956) (ngoal:=67633152) (m60:=0xfff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub252641280 : SubRefute 252641280 4 :=
  prove_node (M:=252641280) (target:=168230912) (ngoal:=84410368) (m60:=0x7fff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub84215045 : SubRefute 84215045 3 :=
  prove_node (M:=84215045) (target:=328709) (ngoal:=83886336) (m60:=0x7fff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub252645135 : SubRefute 252645135 7 :=
  prove_node (M:=252645135) (target:=168234511) (ngoal:=84410624) (m60:=0xffffffffffff) (guard:=133152) (binit:=145570) (K:=7) (lanes:=[(202116108, 5), (252641280, 5), (84215045, 4)]) (ball_cons sub202116108 (ball_cons sub252641280 (ball_cons sub84215045 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub3435921408 : SubRefute 3435921408 4 :=
  prove_node (M:=3435921408) (target:=2281963520) (ngoal:=1153957888) (m60:=0x7fff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub3435973836 : SubRefute 3435973836 6 :=
  prove_node (M:=3435973836) (target:=2281966604) (ngoal:=1154007232) (m60:=0x7fffffffffffffff) (guard:=2080) (binit:=2145) (K:=6) (lanes:=[(3435921408, 5), (202116108, 5)]) (ball_cons sub3435921408 (ball_cons sub202116108 ball_nil)) (by decide +kernel)

def ra4294967295 : List St := ((mkInpw 4294967295 2855734847 [(252645135, 8), (3435973836, 7)]).sublists.filter (okRoot 0x3fffffffffffffff 2080 2339 11)).map (fun l => (⟨0, Nat.sub 2339 (sumC l), l⟩ : St))
def literalWord (tt lo hi a b : Nat) : W := ⟨tt, lo, hi, lo &&& (lo ^^^ hi), lo ^^^ hi, a, b, a ||| b⟩
def x0 := literalWord 255 2305843009213956095 2341872098290501190 0 0
def x1 := literalWord 3855 2305843009481867775 270796801 0 0
def x2 := literalWord 13107 2305843009215790593 74309394156623873 64 0
def x3 := literalWord 21845 2305843009245216319 2305843301546473995 0 0
def x4 := literalWord 43690 236913088 254453379047818308 0 0
def x5 := literalWord 52428 266338814 2485987286437668430 0 0
def x6 := literalWord 61680 261632 2560296680323495502 1 0
def x7 := literalWord 65280 268173312 218424582303791113 0 0
def x8 := literalWord 65535 2305843009482129407 2560296680594292303 0 0
def x9 := literalWord 983055 2305843283823165951 285909664661648 0 0
def x10 := literalWord 3342387 2305913119991660033 0 64 0
def x11 := literalWord 5570645 2305847391959449151 2305852715839799810 0 0
def x12 := literalWord 11141290 65985730249152 324562679316415956 0 0
def x13 := literalWord 13369548 257698038270 2630415395156215766 0 0
def x14 := literalWord 15728880 70093866532352 2630129485491554118 1 0
def x15 := literalWord 16711680 70368475742208 288543296865714576 0 0
def x16 := literalWord 16711935 2305913377689698303 2630415395156215766 0 0
def x17 := literalWord 16777215 2305913377957871615 2848839977460006879 0 0
def x18 := literalWord 50529027 2306054132359495681 5136927732008961 64 0
def x19 := literalWord 84215045 2305843268822237247 582723718471747617 0 0
def x20 := literalWord 168430090 2181446338609600 285909664661648 0 0
def x21 := literalWord 202116108 1970582801351166 577872700404400304 0 0
def x22 := literalWord 251662080 2181431337680896 582723718471747617 0 0
def x23 := literalWord 252641280 2181705678979072 583009627865612464 0 0
def x24 := literalWord 252645135 2308024715160846847 583009628136409265 0 1
def x25 := literalWord 286331153 2305847134261411329 14321148358858753 64 0
def x26 := literalWord 572662306 34054089169895424 74309393885822976 64 0
def x27 := literalWord 808464432 33847091071811072 83493614512672768 65 0
def x28 := literalWord 855651072 33988103439646720 88630542244681729 64 0
def x29 := literalWord 858980352 34058214215516160 14321148088057856 64 0
def x30 := literalWord 858993459 2339901223431306753 88630542244681729 64 0
def x31 := literalWord 859045887 2339901223697645567 2574617828682350159 0 0
def x32 := literalWord 872363007 2339901481129345023 2719045937400897495 0 0
def x33 := literalWord 1145324612 257729495102 4054377608723325482 0 0
def x34 := literalWord 1347440720 4123168669184 3485975038610436618 1 0
def x35 := literalWord 1426085120 31457280 1762846041242384425 0 0
def x36 := literalWord 1431633920 4382745690112 1762855455535710240 0 0
def x37 := literalWord 1431655765 2305847391990906431 4068698757082184235 0 0
def x38 := literalWord 1431699455 2305847392227819519 4323152136130002543 0 0
def x39 := literalWord 1442797055 2305913377721155583 4393261436398600191 0 0
def x40 := literalWord 2004318071 2339901481160801855 4143008150968007211 0 0
def x41 := literalWord 2155905152 2269814212194729984 468391957794719044 1 0
def x42 := literalWord 2281736192 2271784537266585600 144115188142964736 0 0
def x43 := literalWord 2290614272 2271784537031704576 288533882297385360 0 0
def x44 := literalWord 2290649224 2271784537266586048 468677867459380692 0 0
def x45 := literalWord 2684395520 2303591209400008704 218424582028787712 1 0
def x46 := literalWord 2694840320 2303657180097675264 288247972632723712 1 0
def x47 := literalWord 2694881440 2303657180097871872 542701351680542020 1 0
def x48 := literalWord 2829625512 2305627505169727936 542987261345203668 0 0
def x49 := literalWord 2852126720 2305772640469516288 0 0 0
def x50 := literalWord 2852170240 2305772640706232320 218424582028787712 0 0
def x51 := literalWord 2861083272 2305772640706232768 542987261345203668 0 0
def x52 := literalWord 2862656160 2305838611404095488 542701351680542020 0 0
def x53 := literalWord 2863267840 2305838626199568384 288533882297385360 0 0
def x54 := literalWord 2863302792 2305838626434449856 468677867459380692 0 0
def x55 := literalWord 2863308960 2305838626199764992 542987261345203668 0 0
def x56 := literalWord 2863311360 2305838626436284416 506958464326173072 0 0
def x57 := literalWord 2863311530 2305838626436481472 542987261345203668 0 0
def x58 := literalWord 2863333375 4611681635681697791 2848830562891677663 0 0
def x59 := literalWord 2868882175 4611686018395930623 2848839977185003478 0 0
def x60 := literalWord 3149642683 4611685760697892801 557308409704062421 0 0
def x61 := literalWord 3221274624 2269814212194729984 1315053290286751752 1 0
def x62 := literalWord 3233808384 2269814212194729984 1459195489340637440 1 0
def x63 := literalWord 3233857728 2269814212194729984 3945182775778305870 1 0
def x64 := literalWord 3368601800 2271784537266586048 3945468685442967518 0 0
def x65 := literalWord 3422552064 2271784537031704576 1748524892879323168 0 0
def x66 := literalWord 3422604288 2271784537298042880 1892640081026490408 0 0
def x67 := literalWord 3431517320 2271784537298043328 2217202760342906364 0 0
def x68 := literalWord 3435187392 2271784537298042880 4522769566518044526 0 0
def x69 := literalWord 3435921408 2271784794729742336 2037068189745037744 0 0
def x70 := literalWord 3435956360 2271784794964623808 2217212174907033076 0 0
def x71 := literalWord 3435970752 2271784794729742336 4523055476182706174 0 0
def x72 := literalWord 3435973632 2271784794996080640 2181183377892204984 0 0
def x73 := literalWord 3435973836 2271784794996081150 4523055476182706174 0 64
def x74 := literalWord 3435986943 4577627804211871743 4597364870339330047 0 64
def x75 := literalWord 3439316223 4577697914987741183 4523055476182706174 0 64
def x76 := literalWord 3722304989 4577631929257492479 4537376624541564927 0 64
def x77 := literalWord 3772834016 2303657180097871872 4019492169664128846 1 0
def x78 := literalWord 3941264106 2305838626436481472 4019778079328790494 0 0
def x79 := literalWord 3974950124 2305627762899223038 4597364870068529150 0 64
def x80 := literalWord 3993038336 2305772640737689600 1966949474912313384 0 0
def x81 := literalWord 4004179626 2305838626467938752 2291512154228729340 0 0
def x82 := literalWord 4006407884 2305772898435727870 4597364870068529150 0 64
def x83 := literalWord 4008574976 2305838883897606144 2037068189745037744 0 0
def x84 := literalWord 4008618666 2305838884134519232 2291521568792856052 0 0
def x85 := literalWord 4008627404 2305838884163944958 4523055476182706174 0 64
def x86 := literalWord 4008636142 2305838884165976574 4597364870068529150 0 64
def x87 := literalWord 4026531840 2303591209400008704 1180122322766430208 1 0
def x88 := literalWord 4026593280 2303591209400008704 1398546904799424520 1 0
def x89 := literalWord 4037079200 2303657180097871872 1722823674451178828 1 0
def x90 := literalWord 4039176384 2303591209400008704 4028676390290978638 1 0
def x91 := literalWord 4042260480 2303661303266279424 1468379709967483136 1 0
def x92 := literalWord 4042301600 2303661303266476032 1722833089015301444 1 0
def x93 := literalWord 4042309824 2303661303266279424 3954366996405151566 1 0
def x94 := literalWord 4042321920 2303661303266279424 1686804292000477448 1 0
def x95 := literalWord 4042322160 2303661303266541056 4028676390290978638 1 0
def x96 := literalWord 4042326015 4609504312748408831 4028676390561775439 0 0
def x97 := literalWord 4043305215 4609504587089707007 4028962299955640286 0 0
def x98 := literalWord 4092851187 4609715435626036737 4033813318022987599 0 0
def x99 := literalWord 4126537205 4609504572088778303 4611400108762726255 0 0
def x100 := literalWord 4177066232 2305631628338397120 4028962299955640286 0 0
def x101 := literalWord 4194368000 2305772640706232320 1398546904799424520 0 0
def x102 := literalWord 4205509290 2305838626436481472 1723109584115840476 0 0
def x103 := literalWord 4210096880 2305842734572764672 4028676390290978638 0 0
def x104 := literalWord 4210688000 2305842749368172544 1468665619632144784 0 0
def x105 := literalWord 4210731690 2305842749605085632 1723118998679963092 0 0
def x106 := literalWord 4210749680 2305842749368434176 4028962299955640286 0 0
def x107 := literalWord 4210752250 2305842749605150656 4028962299955640286 0 0
def x108 := literalWord 4227922944 2305561534503321600 1976133695539163176 0 0
def x109 := literalWord 4241292492 2305561792201359870 4606549090695378942 0 64
def x110 := literalWord 4243651824 2305631628369853952 4606263181030717294 0 0
def x111 := literalWord 4244373504 2305631885801291776 2046252410371883440 0 0
def x112 := literalWord 4244425932 2305631886067630590 4532239696809551870 0 64
def x113 := literalWord 4244435184 2305631885801553408 4606549090695378942 0 0
def x114 := literalWord 4244438268 2305631886067892222 4606549090695378942 0 64
def x115 := literalWord 4278124286 2305843007334645758 4606549090695378942 0 64
def x116 := literalWord 4278190080 2305772640469516288 1762846040967381024 0 0
def x117 := literalWord 4278233600 2305772640706232320 1981270622996168736 0 0
def x118 := literalWord 4278242304 2305772640735854592 1906961229114548264 0 0
def x119 := literalWord 4278251520 2305772640469516288 1981270623000375336 0 0
def x120 := literalWord 4278255360 2305772640737689600 1981270623271172137 0 0
def x121 := literalWord 4278255615 4611615649951645695 4323142721561673327 0 0
def x122 := literalWord 4281597747 4611685760729349633 1981270623271172137 0 0
def x123 := literalWord 4283826005 4611620032697138751 4287123339110971947 0 0
def x124 := literalWord 4287168392 2305772640737690048 2305833302587588093 0 0
def x125 := literalWord 4288741280 2305838611435552768 2305547392922926445 0 0
def x126 := literalWord 4289331200 2305838626199568384 2051379923264766384 0 0
def x127 := literalWord 4289374890 2305838626436481472 2305833302312584692 0 0
def x128 := literalWord 4289396480 2305838626467741696 2269804505568557497 0 0
def x129 := literalWord 4289396650 2305838626467938752 2305833302587588093 0 0
def x130 := literalWord 4290838464 2305772640737689600 4611400108762726255 0 0
def x131 := literalWord 4291559424 2305772898167554048 2051389337833095600 0 0
def x132 := literalWord 4291611852 2305772898433892862 4537376624270764030 0 64
def x133 := literalWord 4291624704 2305772898435727360 2269813920136886713 0 0
def x134 := literalWord 4291624908 2305772898435727870 4611686018427387903 0 64
def x135 := literalWord 4293853166 2305838884165976574 4611686018427387903 0 64
def x136 := literalWord 4293918720 2305842734335787008 2051103428168433952 0 0
def x137 := literalWord 4293980400 2305842734336048640 4611400108491929454 0 0
def x138 := literalWord 4293984000 2305842734603960320 2269528010472225065 0 0
def x139 := literalWord 4293984240 2305842734604221952 4611400108762726255 0 0
def x140 := literalWord 4294639610 2305842749636607936 4611686018427387903 0 0
def x141 := literalWord 4294770684 2305842992302260222 4611686018427387903 0 64
def x142 := literalWord 4294901760 2305843008945258496 2051389337833095600 0 0
def x143 := literalWord 4294902015 4611686018159214591 4393261436123596790 0 0
def x144 := literalWord 4294914867 4611686018161049089 2125698731989719473 0 0
def x145 := literalWord 4294923605 4611686018190474815 4357232639379569595 0 0
def x146 := literalWord 4294936712 2305843009180139968 2231533322995090932 0 0
def x147 := literalWord 4294942880 2305843008945455104 2305842716880913908 0 0
def x148 := literalWord 4294945280 2305843009181974528 2269813919861883312 0 0
def x149 := literalWord 4294945450 2305843009182171584 2305842716880913908 0 0
def x150 := literalWord 4294951104 2305843008945258496 4537376624270764030 0 0
def x151 := literalWord 4294953984 2305843009211596800 2195504525980262840 0 0
def x152 := literalWord 4294954188 2305843009211597310 4537376624270764030 0 64
def x153 := literalWord 4294962926 2305843009213628926 4611686018156587006 0 64
def x154 := literalWord 4294963200 2305843008945258496 2269813919866089912 0 0
def x155 := literalWord 4294963440 2305843008945520128 4611686018156591102 0 0
def x156 := literalWord 4294966010 2305843009182236608 4611686018156591102 0 0
def x157 := literalWord 4294966524 2305843009211858942 4611686018156591102 0 64
def x158 := literalWord 4294967040 2305843009213431808 2269813920136886713 0 0
def x159 := literalWord 4294967210 2305843009213628864 2305842717155917309 0 0
def x160 := literalWord 4294967244 2305843009213432318 4611686018427387903 0 64
def x161 := literalWord 4294967280 2305843009213693440 4611686018427387903 0 0
def rb4294967295 : List St := [⟨2290649224, 2210, [x44, x57, x73, x95, x120, x142]⟩, ⟨4008636142, 2146, [x86, x57, x73, x95, x120, x142]⟩, ⟨2694881440, 2272, [x47, x57, x95, x73, x120, x142]⟩, ⟨4210752250, 2273, [x107, x57, x95, x73, x120, x142]⟩, ⟨2852170240, 2274, [x50, x57, x120, x73, x95, x142]⟩, ⟨4289396650, 2274, [x129, x57, x120, x73, x95, x142]⟩, ⟨2863267840, 2274, [x53, x57, x142, x73, x95, x120]⟩, ⟨4294945450, 2274, [x149, x57, x142, x73, x95, x120]⟩, ⟨3233857728, 2208, [x63, x73, x95, x57, x120, x142]⟩, ⟨4244438268, 2145, [x114, x73, x95, x57, x120, x142]⟩, ⟨3422604288, 2210, [x66, x73, x120, x57, x95, x142]⟩, ⟨4291624908, 2146, [x134, x73, x120, x57, x95, x142]⟩, ⟨3435921408, 2210, [x69, x73, x142, x57, x95, x120]⟩, ⟨4294954188, 2146, [x152, x73, x142, x57, x95, x120]⟩, ⟨4026593280, 2272, [x88, x95, x120, x57, x73, x142]⟩, ⟨4293984240, 2273, [x139, x95, x120, x57, x73, x142]⟩, ⟨4042260480, 2272, [x91, x95, x142, x57, x73, x120]⟩, ⟨4294963440, 2273, [x155, x95, x142, x57, x73, x120]⟩, ⟨4278190080, 2274, [x116, x120, x142, x57, x73, x95]⟩, ⟨4294967040, 2274, [x158, x120, x142, x57, x73, x95]⟩, ⟨1431655765, 2274, [x37, x73, x95, x120, x142]⟩, ⟨1431655765, 2274, [x37, x57, x73, x95, x120, x142]⟩, ⟨858993459, 2210, [x30, x57, x95, x120, x142]⟩, ⟨858993459, 2146, [x30, x73, x57, x95, x120, x142]⟩, ⟨252645135, 2273, [x24, x57, x73, x120, x142]⟩, ⟨252645135, 2272, [x24, x95, x57, x73, x120, x142]⟩, ⟨16711935, 2274, [x16, x57, x73, x95, x142]⟩, ⟨16711935, 2274, [x16, x120, x57, x73, x95, x142]⟩, ⟨65535, 2274, [x8, x57, x73, x95, x120]⟩, ⟨65535, 2274, [x8, x142, x57, x73, x95, x120]⟩]
lemma rb4294967295Data : ra4294967295.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 10) = rb4294967295 := by rfl
def fb4294967295 (s : St) : Bool := !noptF 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 10 s.ls s.pz s.ws
def b4294967295p0 := (rb4294967295.drop 0).take 1
def c4294967295p0 : List St := [⟨2155905152, 2208, [x41, x95, x57, x73, x120, x142]⟩, ⟨2155905152, 2208, [x41, x44, x95, x57, x73, x120, x142]⟩, ⟨4177066232, 2209, [x100, x95, x57, x73, x120, x142]⟩, ⟨4177066232, 2209, [x100, x44, x95, x57, x73, x120, x142]⟩, ⟨2281736192, 2210, [x42, x120, x57, x73, x95, x142]⟩, ⟨2281736192, 2210, [x42, x44, x120, x57, x73, x95, x142]⟩, ⟨4287168392, 2210, [x124, x120, x57, x73, x95, x142]⟩, ⟨4287168392, 2210, [x124, x44, x120, x57, x73, x95, x142]⟩, ⟨2290614272, 2210, [x43, x142, x57, x73, x95, x120]⟩, ⟨2290614272, 2210, [x43, x44, x142, x57, x73, x95, x120]⟩, ⟨4294936712, 2210, [x146, x142, x57, x73, x95, x120]⟩, ⟨4294936712, 2210, [x146, x44, x142, x57, x73, x95, x120]⟩, ⟨4008636142, 2146, [x86, x57, x44, x95, x120, x142]⟩, ⟨4008636142, 2082, [x86, x73, x44, x95, x120, x142]⟩, ⟨4008636142, 2082, [x86, x57, x73, x44, x95, x120, x142]⟩, ⟨2694881440, 2208, [x47, x57, x95, x44, x73, x120, x142]⟩, ⟨4210752250, 2209, [x107, x57, x95, x44, x73, x120, x142]⟩, ⟨2852170240, 2210, [x50, x120, x44, x73, x95, x142]⟩, ⟨2852170240, 2210, [x50, x57, x120, x44, x73, x95, x142]⟩, ⟨4289396650, 2210, [x129, x57, x120, x44, x73, x95, x142]⟩, ⟨2863267840, 2210, [x53, x57, x142, x44, x73, x95, x120]⟩, ⟨4294945450, 2210, [x149, x57, x142, x44, x73, x95, x120]⟩, ⟨3233857728, 2144, [x63, x73, x95, x44, x57, x120, x142]⟩, ⟨4244438268, 2081, [x114, x73, x95, x44, x57, x120, x142]⟩, ⟨3422604288, 2146, [x66, x73, x120, x44, x57, x95, x142]⟩, ⟨4291624908, 2082, [x134, x73, x120, x44, x57, x95, x142]⟩, ⟨3435921408, 2146, [x69, x73, x142, x44, x57, x95, x120]⟩, ⟨4294954188, 2082, [x152, x73, x142, x44, x57, x95, x120]⟩, ⟨4026593280, 2208, [x88, x95, x120, x44, x57, x73, x142]⟩, ⟨4293984240, 2209, [x139, x95, x120, x44, x57, x73, x142]⟩, ⟨4042260480, 2208, [x91, x95, x142, x44, x57, x73, x120]⟩, ⟨4294963440, 2209, [x155, x95, x142, x44, x57, x73, x120]⟩, ⟨4278190080, 2210, [x116, x120, x142, x44, x57, x73, x95]⟩, ⟨4294967040, 2210, [x158, x120, x142, x44, x57, x73, x95]⟩, ⟨2004318071, 2210, [x40, x57, x73, x95, x120, x142]⟩, ⟨2004318071, 2210, [x40, x44, x57, x73, x95, x120, x142]⟩]
lemma c4294967295p0Data : b4294967295p0.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p0 := by rfl
def fc4294967295 (s : St) : Bool := !noptF 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 9 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p0p0 : ((c4294967295p0.drop 0).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p0p1 : ((c4294967295p0.drop 3).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p0p2 : ((c4294967295p0.drop 6).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p0p3 : ((c4294967295p0.drop 7).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p0p4 : ((c4294967295p0.drop 9).take 5).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p0p5 : ((c4294967295p0.drop 14).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p0p6 : ((c4294967295p0.drop 17).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p0p7 : ((c4294967295p0.drop 18).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p0p8 : ((c4294967295p0.drop 20).take 4).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p0p9 : ((c4294967295p0.drop 24).take 5).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p0p10 : ((c4294967295p0.drop 29).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p0p11 : ((c4294967295p0.drop 32).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p0p12 : ((c4294967295p0.drop 34).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p0p13 : ((c4294967295p0.drop 35).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p0tail : (c4294967295p0.drop 36).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p0 : c4294967295p0.all fc4294967295 = true := by
  apply all_first _ _ 3 sh4294967295p0p0
  apply all_next _ _ 3 3 sh4294967295p0p1
  apply all_next _ _ 6 1 sh4294967295p0p2
  apply all_next _ _ 7 2 sh4294967295p0p3
  apply all_next _ _ 9 5 sh4294967295p0p4
  apply all_next _ _ 14 3 sh4294967295p0p5
  apply all_next _ _ 17 1 sh4294967295p0p6
  apply all_next _ _ 18 2 sh4294967295p0p7
  apply all_next _ _ 20 4 sh4294967295p0p8
  apply all_next _ _ 24 5 sh4294967295p0p9
  apply all_next _ _ 29 3 sh4294967295p0p10
  apply all_next _ _ 32 2 sh4294967295p0p11
  apply all_next _ _ 34 1 sh4294967295p0p12
  apply all_next _ _ 35 1 sh4294967295p0p13
  exact sh4294967295p0tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p0 : b4294967295p0.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p0 (by decide +kernel) (by rw [c4294967295p0Data]; exact sh4294967295p0)
def b4294967295p1 := (rb4294967295.drop 1).take 1
def c4294967295p1 : List St := [⟨3772834016, 2145, [x77, x57, x73, x120, x142]⟩, ⟨3772834016, 2081, [x77, x86, x57, x73, x120, x142]⟩, ⟨3772834016, 2144, [x77, x95, x57, x73, x120, x142]⟩, ⟨3772834016, 2080, [x77, x86, x95, x57, x73, x120, x142]⟩, ⟨4278124286, 2081, [x115, x95, x57, x73, x120, x142]⟩, ⟨3993038336, 2146, [x80, x120, x57, x73, x95, x142]⟩, ⟨3993038336, 2082, [x80, x86, x120, x57, x73, x95, x142]⟩, ⟨4293853166, 2082, [x135, x120, x57, x73, x95, x142]⟩, ⟨4008574976, 2146, [x83, x57, x73, x95, x120]⟩, ⟨4008574976, 2082, [x83, x86, x57, x73, x95, x120]⟩, ⟨4008574976, 2146, [x83, x142, x57, x73, x95, x120]⟩, ⟨4008574976, 2082, [x83, x86, x142, x57, x73, x95, x120]⟩, ⟨4294962926, 2082, [x153, x142, x57, x73, x95, x120]⟩, ⟨4210752250, 2145, [x107, x57, x95, x86, x73, x120, x142]⟩, ⟨4289396650, 2146, [x129, x57, x120, x86, x73, x95, x142]⟩, ⟨4294945450, 2146, [x149, x57, x142, x86, x73, x95, x120]⟩, ⟨4291624908, 2082, [x134, x120, x86, x57, x95, x142]⟩, ⟨4026593280, 2144, [x88, x95, x120, x86, x57, x73, x142]⟩, ⟨4293984240, 2145, [x139, x95, x120, x86, x57, x73, x142]⟩, ⟨4042260480, 2144, [x91, x95, x142, x86, x57, x73, x120]⟩, ⟨4294963440, 2145, [x155, x95, x142, x86, x57, x73, x120]⟩, ⟨4278190080, 2146, [x116, x120, x142, x86, x57, x73, x95]⟩, ⟨4294967040, 2146, [x158, x120, x142, x86, x57, x73, x95]⟩, ⟨286331153, 2082, [x25, x57, x73, x95, x120, x142]⟩]
lemma c4294967295p1Data : b4294967295p1.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p1 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p1p0 : ((c4294967295p1.drop 0).take 4).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p1p1 : ((c4294967295p1.drop 4).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p1p2 : ((c4294967295p1.drop 6).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p1p3 : ((c4294967295p1.drop 9).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p1p4 : ((c4294967295p1.drop 10).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p1p5 : ((c4294967295p1.drop 11).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p1p6 : ((c4294967295p1.drop 14).take 4).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p1p7 : ((c4294967295p1.drop 18).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p1p8 : ((c4294967295p1.drop 21).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p1p9 : ((c4294967295p1.drop 23).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p1tail : (c4294967295p1.drop 24).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p1 : c4294967295p1.all fc4294967295 = true := by
  apply all_first _ _ 4 sh4294967295p1p0
  apply all_next _ _ 4 2 sh4294967295p1p1
  apply all_next _ _ 6 3 sh4294967295p1p2
  apply all_next _ _ 9 1 sh4294967295p1p3
  apply all_next _ _ 10 1 sh4294967295p1p4
  apply all_next _ _ 11 3 sh4294967295p1p5
  apply all_next _ _ 14 4 sh4294967295p1p6
  apply all_next _ _ 18 3 sh4294967295p1p7
  apply all_next _ _ 21 2 sh4294967295p1p8
  apply all_next _ _ 23 1 sh4294967295p1p9
  exact sh4294967295p1tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p1 : b4294967295p1.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p1 (by decide +kernel) (by rw [c4294967295p1Data]; exact sh4294967295p1)
def b4294967295p2 := (rb4294967295.drop 2).take 1
def c4294967295p2 : List St := [⟨3974950124, 2144, [x79, x73, x57, x95, x120, x142]⟩, ⟨4288741280, 2272, [x125, x120, x57, x95, x73, x142]⟩, ⟨4294942880, 2272, [x147, x142, x57, x95, x73, x120]⟩, ⟨4210752250, 2272, [x107, x57, x47, x73, x120, x142]⟩, ⟨4008636142, 2144, [x86, x57, x73, x47, x95, x120, x142]⟩, ⟨2852170240, 2272, [x50, x57, x120, x47, x95, x73, x142]⟩, ⟨4289396650, 2272, [x129, x57, x120, x47, x95, x73, x142]⟩, ⟨2863267840, 2272, [x53, x57, x142, x47, x95, x73, x120]⟩, ⟨4294945450, 2272, [x149, x57, x142, x47, x95, x73, x120]⟩, ⟨3422604288, 2208, [x66, x73, x120, x47, x57, x95, x142]⟩, ⟨4291624908, 2144, [x134, x73, x120, x47, x57, x95, x142]⟩, ⟨3435921408, 2208, [x69, x73, x142, x47, x57, x95, x120]⟩, ⟨4294954188, 2144, [x152, x73, x142, x47, x57, x95, x120]⟩, ⟨4278190080, 2272, [x116, x120, x142, x47, x57, x95, x73]⟩, ⟨4294967040, 2272, [x158, x120, x142, x47, x57, x95, x73]⟩]
lemma c4294967295p2Data : b4294967295p2.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p2 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p2p0 : ((c4294967295p2.drop 0).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p2p1 : ((c4294967295p2.drop 2).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p2p2 : ((c4294967295p2.drop 5).take 4).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p2p3 : ((c4294967295p2.drop 9).take 6).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p2tail : (c4294967295p2.drop 15).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p2 : c4294967295p2.all fc4294967295 = true := by
  apply all_first _ _ 2 sh4294967295p2p0
  apply all_next _ _ 2 3 sh4294967295p2p1
  apply all_next _ _ 5 4 sh4294967295p2p2
  apply all_next _ _ 9 6 sh4294967295p2p3
  exact sh4294967295p2tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p2 : b4294967295p2.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p2 (by decide +kernel) (by rw [c4294967295p2Data]; exact sh4294967295p2)
def b4294967295p3 := (rb4294967295.drop 3).take 1
def c4294967295p3 : List St := [⟨3368601800, 2209, [x64, x73, x57, x95, x120, x142]⟩, ⟨3368601800, 2209, [x64, x107, x73, x57, x95, x120, x142]⟩, ⟨4278124286, 2145, [x115, x73, x57, x95, x120, x142]⟩, ⟨4278124286, 2145, [x115, x107, x73, x57, x95, x120, x142]⟩, ⟨4194368000, 2273, [x101, x120, x57, x95, x73, x142]⟩, ⟨4194368000, 2273, [x101, x107, x120, x57, x95, x73, x142]⟩, ⟨4294639610, 2273, [x140, x120, x57, x95, x73, x142]⟩, ⟨4294639610, 2273, [x140, x107, x120, x57, x95, x73, x142]⟩, ⟨4210688000, 2273, [x104, x142, x57, x95, x73, x120]⟩, ⟨4210688000, 2273, [x104, x107, x142, x57, x95, x73, x120]⟩, ⟨4294966010, 2273, [x156, x142, x57, x95, x73, x120]⟩, ⟨4294966010, 2273, [x156, x107, x142, x57, x95, x73, x120]⟩, ⟨4289396650, 2273, [x129, x57, x120, x107, x95, x73, x142]⟩, ⟨4294945450, 2273, [x149, x57, x142, x107, x95, x73, x120]⟩, ⟨4244438268, 2144, [x114, x95, x73, x107, x57, x120, x142]⟩, ⟨4293984240, 2272, [x139, x95, x120, x107, x57, x73, x142]⟩, ⟨4294963440, 2273, [x155, x142, x107, x57, x73, x120]⟩, ⟨4294963440, 2272, [x155, x95, x142, x107, x57, x73, x120]⟩, ⟨4291624908, 2145, [x134, x73, x120, x107, x57, x95, x142]⟩, ⟨4294954188, 2145, [x152, x73, x142, x107, x57, x95, x120]⟩, ⟨4278190080, 2273, [x116, x120, x142, x107, x57, x95, x73]⟩, ⟨4294967040, 2273, [x158, x120, x142, x107, x57, x95, x73]⟩, ⟨84215045, 2273, [x19, x57, x95, x73, x120, x142]⟩, ⟨84215045, 2273, [x19, x107, x57, x95, x73, x120, x142]⟩]
lemma c4294967295p3Data : b4294967295p3.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p3 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p3p0 : ((c4294967295p3.drop 0).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p3p1 : ((c4294967295p3.drop 1).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p3p2 : ((c4294967295p3.drop 4).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p3p3 : ((c4294967295p3.drop 5).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p3p4 : ((c4294967295p3.drop 6).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p3p5 : ((c4294967295p3.drop 8).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p3p6 : ((c4294967295p3.drop 9).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p3p7 : ((c4294967295p3.drop 12).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p3p8 : ((c4294967295p3.drop 15).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p3p9 : ((c4294967295p3.drop 16).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p3p10 : ((c4294967295p3.drop 17).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p3p11 : ((c4294967295p3.drop 19).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p3p12 : ((c4294967295p3.drop 20).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p3p13 : ((c4294967295p3.drop 21).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p3p14 : ((c4294967295p3.drop 22).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p3p15 : ((c4294967295p3.drop 23).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p3tail : (c4294967295p3.drop 24).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p3 : c4294967295p3.all fc4294967295 = true := by
  apply all_first _ _ 1 sh4294967295p3p0
  apply all_next _ _ 1 3 sh4294967295p3p1
  apply all_next _ _ 4 1 sh4294967295p3p2
  apply all_next _ _ 5 1 sh4294967295p3p3
  apply all_next _ _ 6 2 sh4294967295p3p4
  apply all_next _ _ 8 1 sh4294967295p3p5
  apply all_next _ _ 9 3 sh4294967295p3p6
  apply all_next _ _ 12 3 sh4294967295p3p7
  apply all_next _ _ 15 1 sh4294967295p3p8
  apply all_next _ _ 16 1 sh4294967295p3p9
  apply all_next _ _ 17 2 sh4294967295p3p10
  apply all_next _ _ 19 1 sh4294967295p3p11
  apply all_next _ _ 20 1 sh4294967295p3p12
  apply all_next _ _ 21 1 sh4294967295p3p13
  apply all_next _ _ 22 1 sh4294967295p3p14
  apply all_next _ _ 23 1 sh4294967295p3p15
  exact sh4294967295p3tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p3 : b4294967295p3.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p3 (by decide +kernel) (by rw [c4294967295p3Data]; exact sh4294967295p3)
def b4294967295p4 := (rb4294967295.drop 4).take 1
def c4294967295p4 : List St := [⟨2281736192, 2210, [x42, x73, x57, x120, x95, x142]⟩, ⟨2281736192, 2210, [x42, x50, x73, x57, x120, x95, x142]⟩, ⟨4006407884, 2210, [x82, x57, x120, x95, x142]⟩, ⟨4006407884, 2210, [x82, x50, x57, x120, x95, x142]⟩, ⟨4006407884, 2146, [x82, x73, x57, x120, x95, x142]⟩, ⟨4006407884, 2146, [x82, x50, x73, x57, x120, x95, x142]⟩, ⟨2684395520, 2272, [x45, x95, x57, x120, x73, x142]⟩, ⟨2684395520, 2272, [x45, x50, x95, x57, x120, x73, x142]⟩, ⟨4210096880, 2273, [x103, x95, x57, x120, x73, x142]⟩, ⟨4210096880, 2273, [x103, x50, x95, x57, x120, x73, x142]⟩, ⟨2852126720, 2274, [x49, x142, x57, x120, x73, x95]⟩, ⟨2852126720, 2274, [x49, x50, x142, x57, x120, x73, x95]⟩, ⟨4294945280, 2274, [x148, x142, x57, x120, x73, x95]⟩, ⟨4294945280, 2274, [x148, x50, x142, x57, x120, x73, x95]⟩, ⟨4289396650, 2274, [x129, x57, x50, x73, x95, x142]⟩, ⟨4289396650, 2274, [x129, x120, x50, x73, x95, x142]⟩, ⟨4289396650, 2274, [x129, x57, x120, x50, x73, x95, x142]⟩, ⟨4008636142, 2146, [x86, x57, x73, x50, x120, x95, x142]⟩, ⟨4210752250, 2273, [x107, x95, x50, x120, x73, x142]⟩, ⟨4210752250, 2273, [x107, x57, x95, x50, x120, x73, x142]⟩, ⟨2863267840, 2274, [x53, x142, x50, x120, x73, x95]⟩, ⟨2863267840, 2274, [x53, x57, x142, x50, x120, x73, x95]⟩, ⟨4294945450, 2274, [x149, x57, x142, x50, x120, x73, x95]⟩, ⟨3422604288, 2210, [x66, x120, x73, x50, x57, x95, x142]⟩, ⟨4291624908, 2146, [x134, x120, x73, x50, x57, x95, x142]⟩, ⟨4026593280, 2272, [x88, x120, x95, x50, x57, x73, x142]⟩, ⟨4293984240, 2273, [x139, x120, x95, x50, x57, x73, x142]⟩, ⟨4278190080, 2274, [x116, x120, x142, x50, x57, x73, x95]⟩, ⟨4294967040, 2274, [x158, x120, x142, x50, x57, x73, x95]⟩, ⟨3233857728, 2208, [x63, x73, x95, x50, x57, x120, x142]⟩, ⟨4244438268, 2145, [x114, x73, x95, x50, x57, x120, x142]⟩, ⟨3435921408, 2210, [x69, x73, x142, x50, x57, x120, x95]⟩, ⟨4294954188, 2146, [x152, x73, x142, x50, x57, x120, x95]⟩, ⟨4042260480, 2272, [x91, x95, x142, x50, x57, x120, x73]⟩, ⟨4294963440, 2273, [x155, x95, x142, x50, x57, x120, x73]⟩, ⟨1442797055, 2274, [x39, x57, x120, x73, x95, x142]⟩, ⟨1442797055, 2274, [x39, x50, x57, x120, x73, x95, x142]⟩]
lemma c4294967295p4Data : b4294967295p4.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p4 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4p0 : ((c4294967295p4.drop 0).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4p1 : ((c4294967295p4.drop 2).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4p2 : ((c4294967295p4.drop 3).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4p3 : ((c4294967295p4.drop 4).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4p4 : ((c4294967295p4.drop 5).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4p5 : ((c4294967295p4.drop 7).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4p6 : ((c4294967295p4.drop 9).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4p7 : ((c4294967295p4.drop 10).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4p8 : ((c4294967295p4.drop 11).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4p9 : ((c4294967295p4.drop 12).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4p10 : ((c4294967295p4.drop 14).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4p11 : ((c4294967295p4.drop 15).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4p12 : ((c4294967295p4.drop 16).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4p13 : ((c4294967295p4.drop 18).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4p14 : ((c4294967295p4.drop 20).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4p15 : ((c4294967295p4.drop 21).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4p16 : ((c4294967295p4.drop 22).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4p17 : ((c4294967295p4.drop 24).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4p18 : ((c4294967295p4.drop 27).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4p19 : ((c4294967295p4.drop 29).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4p20 : ((c4294967295p4.drop 31).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4p21 : ((c4294967295p4.drop 33).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4p22 : ((c4294967295p4.drop 35).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4p23 : ((c4294967295p4.drop 36).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4tail : (c4294967295p4.drop 37).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p4 : c4294967295p4.all fc4294967295 = true := by
  apply all_first _ _ 2 sh4294967295p4p0
  apply all_next _ _ 2 1 sh4294967295p4p1
  apply all_next _ _ 3 1 sh4294967295p4p2
  apply all_next _ _ 4 1 sh4294967295p4p3
  apply all_next _ _ 5 2 sh4294967295p4p4
  apply all_next _ _ 7 2 sh4294967295p4p5
  apply all_next _ _ 9 1 sh4294967295p4p6
  apply all_next _ _ 10 1 sh4294967295p4p7
  apply all_next _ _ 11 1 sh4294967295p4p8
  apply all_next _ _ 12 2 sh4294967295p4p9
  apply all_next _ _ 14 1 sh4294967295p4p10
  apply all_next _ _ 15 1 sh4294967295p4p11
  apply all_next _ _ 16 2 sh4294967295p4p12
  apply all_next _ _ 18 2 sh4294967295p4p13
  apply all_next _ _ 20 1 sh4294967295p4p14
  apply all_next _ _ 21 1 sh4294967295p4p15
  apply all_next _ _ 22 2 sh4294967295p4p16
  apply all_next _ _ 24 3 sh4294967295p4p17
  apply all_next _ _ 27 2 sh4294967295p4p18
  apply all_next _ _ 29 2 sh4294967295p4p19
  apply all_next _ _ 31 2 sh4294967295p4p20
  apply all_next _ _ 33 2 sh4294967295p4p21
  apply all_next _ _ 35 1 sh4294967295p4p22
  apply all_next _ _ 36 1 sh4294967295p4p23
  exact sh4294967295p4tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p4 : b4294967295p4.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p4 (by decide +kernel) (by rw [c4294967295p4Data]; exact sh4294967295p4)
def b4294967295p5 := (rb4294967295.drop 5).take 1
def c4294967295p5 : List St := [⟨3431517320, 2210, [x67, x73, x57, x120, x95, x142]⟩, ⟨3431517320, 2210, [x67, x129, x73, x57, x120, x95, x142]⟩, ⟨4293853166, 2146, [x135, x73, x57, x120, x95, x142]⟩, ⟨4293853166, 2146, [x135, x129, x73, x57, x120, x95, x142]⟩, ⟨4037079200, 2272, [x89, x95, x57, x120, x73, x142]⟩, ⟨4037079200, 2272, [x89, x129, x95, x57, x120, x73, x142]⟩, ⟨4294639610, 2273, [x140, x95, x57, x120, x73, x142]⟩, ⟨4294639610, 2273, [x140, x129, x95, x57, x120, x73, x142]⟩, ⟨4289331200, 2274, [x126, x57, x120, x73, x95]⟩, ⟨4289331200, 2274, [x126, x129, x57, x120, x73, x95]⟩, ⟨4289331200, 2274, [x126, x142, x57, x120, x73, x95]⟩, ⟨4289331200, 2274, [x126, x129, x142, x57, x120, x73, x95]⟩, ⟨4294967210, 2274, [x159, x142, x57, x120, x73, x95]⟩, ⟨4294967210, 2274, [x159, x129, x142, x57, x120, x73, x95]⟩, ⟨4294945450, 2274, [x149, x57, x142, x129, x120, x73, x95]⟩, ⟨4291624908, 2146, [x134, x120, x73, x129, x57, x95, x142]⟩, ⟨4293984240, 2273, [x139, x120, x95, x129, x57, x73, x142]⟩, ⟨4294967040, 2274, [x158, x120, x142, x129, x57, x73, x95]⟩, ⟨4294954188, 2146, [x152, x73, x142, x129, x57, x120, x95]⟩, ⟨4294963440, 2273, [x155, x95, x142, x129, x57, x120, x73]⟩, ⟨5570645, 2274, [x11, x57, x120, x73, x95, x142]⟩, ⟨5570645, 2274, [x11, x129, x57, x120, x73, x95, x142]⟩]
lemma c4294967295p5Data : b4294967295p5.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p5 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p5p0 : ((c4294967295p5.drop 0).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p5p1 : ((c4294967295p5.drop 1).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p5p2 : ((c4294967295p5.drop 4).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p5p3 : ((c4294967295p5.drop 6).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p5p4 : ((c4294967295p5.drop 8).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p5p5 : ((c4294967295p5.drop 9).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p5p6 : ((c4294967295p5.drop 10).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p5p7 : ((c4294967295p5.drop 11).take 4).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p5p8 : ((c4294967295p5.drop 15).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p5p9 : ((c4294967295p5.drop 16).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p5p10 : ((c4294967295p5.drop 19).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p5p11 : ((c4294967295p5.drop 20).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p5p12 : ((c4294967295p5.drop 21).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p5tail : (c4294967295p5.drop 22).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p5 : c4294967295p5.all fc4294967295 = true := by
  apply all_first _ _ 1 sh4294967295p5p0
  apply all_next _ _ 1 3 sh4294967295p5p1
  apply all_next _ _ 4 2 sh4294967295p5p2
  apply all_next _ _ 6 2 sh4294967295p5p3
  apply all_next _ _ 8 1 sh4294967295p5p4
  apply all_next _ _ 9 1 sh4294967295p5p5
  apply all_next _ _ 10 1 sh4294967295p5p6
  apply all_next _ _ 11 4 sh4294967295p5p7
  apply all_next _ _ 15 1 sh4294967295p5p8
  apply all_next _ _ 16 3 sh4294967295p5p9
  apply all_next _ _ 19 1 sh4294967295p5p10
  apply all_next _ _ 20 1 sh4294967295p5p11
  apply all_next _ _ 21 1 sh4294967295p5p12
  exact sh4294967295p5tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p5 : b4294967295p5.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p5 (by decide +kernel) (by rw [c4294967295p5Data]; exact sh4294967295p5)
def b4294967295p6 := (rb4294967295.drop 6).take 1
def c4294967295p6 : List St := [⟨2290614272, 2210, [x43, x73, x57, x142, x95, x120]⟩, ⟨2290614272, 2210, [x43, x53, x73, x57, x142, x95, x120]⟩, ⟨4008627404, 2146, [x85, x73, x57, x142, x95, x120]⟩, ⟨4008627404, 2146, [x85, x53, x73, x57, x142, x95, x120]⟩, ⟨2694840320, 2272, [x46, x95, x57, x142, x73, x120]⟩, ⟨2694840320, 2272, [x46, x53, x95, x57, x142, x73, x120]⟩, ⟨4210749680, 2274, [x106, x57, x142, x73, x120]⟩, ⟨4210749680, 2274, [x106, x53, x57, x142, x73, x120]⟩, ⟨4210749680, 2273, [x106, x95, x57, x142, x73, x120]⟩, ⟨4210749680, 2273, [x106, x53, x95, x57, x142, x73, x120]⟩, ⟨2852126720, 2274, [x49, x120, x57, x142, x73, x95]⟩, ⟨2852126720, 2274, [x49, x53, x120, x57, x142, x73, x95]⟩, ⟨4289396480, 2274, [x128, x120, x57, x142, x73, x95]⟩, ⟨4289396480, 2274, [x128, x53, x120, x57, x142, x73, x95]⟩, ⟨4294945450, 2274, [x149, x57, x53, x73, x95, x120]⟩, ⟨4294945450, 2274, [x149, x142, x53, x73, x95, x120]⟩, ⟨4294945450, 2274, [x149, x57, x142, x53, x73, x95, x120]⟩, ⟨4008636142, 2146, [x86, x73, x53, x142, x95, x120]⟩, ⟨4008636142, 2146, [x86, x57, x73, x53, x142, x95, x120]⟩, ⟨4210752250, 2273, [x107, x95, x53, x142, x73, x120]⟩, ⟨4210752250, 2273, [x107, x57, x95, x53, x142, x73, x120]⟩, ⟨4289396650, 2274, [x129, x57, x120, x53, x142, x73, x95]⟩, ⟨3435921408, 2210, [x69, x73, x53, x57, x95, x120]⟩, ⟨3435921408, 2210, [x69, x142, x73, x53, x57, x95, x120]⟩, ⟨4294954188, 2146, [x152, x142, x73, x53, x57, x95, x120]⟩, ⟨4042260480, 2272, [x91, x142, x95, x53, x57, x73, x120]⟩, ⟨4294963440, 2273, [x155, x95, x53, x57, x73, x120]⟩, ⟨4294963440, 2273, [x155, x142, x95, x53, x57, x73, x120]⟩, ⟨4278190080, 2274, [x116, x120, x53, x57, x73, x95]⟩, ⟨4278190080, 2274, [x116, x142, x120, x53, x57, x73, x95]⟩, ⟨4294967040, 2274, [x158, x142, x120, x53, x57, x73, x95]⟩, ⟨3233857728, 2208, [x63, x73, x95, x53, x57, x142, x120]⟩, ⟨4244438268, 2145, [x114, x73, x95, x53, x57, x142, x120]⟩, ⟨3422604288, 2210, [x66, x73, x120, x53, x57, x142, x95]⟩, ⟨4291624908, 2146, [x134, x73, x120, x53, x57, x142, x95]⟩, ⟨4026593280, 2272, [x88, x95, x120, x53, x57, x142, x73]⟩, ⟨4293984240, 2273, [x139, x95, x120, x53, x57, x142, x73]⟩, ⟨1431699455, 2274, [x38, x57, x142, x73, x95, x120]⟩, ⟨1431699455, 2274, [x38, x53, x57, x142, x73, x95, x120]⟩]
lemma c4294967295p6Data : b4294967295p6.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p6 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p0 : ((c4294967295p6.drop 0).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p1 : ((c4294967295p6.drop 1).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p2 : ((c4294967295p6.drop 3).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p3 : ((c4294967295p6.drop 6).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p4 : ((c4294967295p6.drop 7).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p5 : ((c4294967295p6.drop 8).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p6 : ((c4294967295p6.drop 9).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p7 : ((c4294967295p6.drop 10).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p8 : ((c4294967295p6.drop 11).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p9 : ((c4294967295p6.drop 12).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p10 : ((c4294967295p6.drop 13).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p11 : ((c4294967295p6.drop 16).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p12 : ((c4294967295p6.drop 17).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p13 : ((c4294967295p6.drop 18).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p14 : ((c4294967295p6.drop 19).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p15 : ((c4294967295p6.drop 20).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p16 : ((c4294967295p6.drop 22).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p17 : ((c4294967295p6.drop 23).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p18 : ((c4294967295p6.drop 26).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p19 : ((c4294967295p6.drop 28).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p20 : ((c4294967295p6.drop 29).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p21 : ((c4294967295p6.drop 30).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p22 : ((c4294967295p6.drop 32).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p23 : ((c4294967295p6.drop 33).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p24 : ((c4294967295p6.drop 34).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p25 : ((c4294967295p6.drop 35).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p26 : ((c4294967295p6.drop 37).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6p27 : ((c4294967295p6.drop 38).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6tail : (c4294967295p6.drop 39).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p6 : c4294967295p6.all fc4294967295 = true := by
  apply all_first _ _ 1 sh4294967295p6p0
  apply all_next _ _ 1 2 sh4294967295p6p1
  apply all_next _ _ 3 3 sh4294967295p6p2
  apply all_next _ _ 6 1 sh4294967295p6p3
  apply all_next _ _ 7 1 sh4294967295p6p4
  apply all_next _ _ 8 1 sh4294967295p6p5
  apply all_next _ _ 9 1 sh4294967295p6p6
  apply all_next _ _ 10 1 sh4294967295p6p7
  apply all_next _ _ 11 1 sh4294967295p6p8
  apply all_next _ _ 12 1 sh4294967295p6p9
  apply all_next _ _ 13 3 sh4294967295p6p10
  apply all_next _ _ 16 1 sh4294967295p6p11
  apply all_next _ _ 17 1 sh4294967295p6p12
  apply all_next _ _ 18 1 sh4294967295p6p13
  apply all_next _ _ 19 1 sh4294967295p6p14
  apply all_next _ _ 20 2 sh4294967295p6p15
  apply all_next _ _ 22 1 sh4294967295p6p16
  apply all_next _ _ 23 3 sh4294967295p6p17
  apply all_next _ _ 26 2 sh4294967295p6p18
  apply all_next _ _ 28 1 sh4294967295p6p19
  apply all_next _ _ 29 1 sh4294967295p6p20
  apply all_next _ _ 30 2 sh4294967295p6p21
  apply all_next _ _ 32 1 sh4294967295p6p22
  apply all_next _ _ 33 1 sh4294967295p6p23
  apply all_next _ _ 34 1 sh4294967295p6p24
  apply all_next _ _ 35 2 sh4294967295p6p25
  apply all_next _ _ 37 1 sh4294967295p6p26
  apply all_next _ _ 38 1 sh4294967295p6p27
  exact sh4294967295p6tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p6 : b4294967295p6.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p6 (by decide +kernel) (by rw [c4294967295p6Data]; exact sh4294967295p6)
def b4294967295p7 := (rb4294967295.drop 7).take 1
def c4294967295p7 : List St := [⟨3435956360, 2210, [x70, x73, x57, x142, x95, x120]⟩, ⟨3435956360, 2210, [x70, x149, x73, x57, x142, x95, x120]⟩, ⟨4294962926, 2146, [x153, x73, x57, x142, x95, x120]⟩, ⟨4294962926, 2146, [x153, x149, x73, x57, x142, x95, x120]⟩, ⟨4042301600, 2272, [x92, x95, x57, x142, x73, x120]⟩, ⟨4042301600, 2272, [x92, x149, x95, x57, x142, x73, x120]⟩, ⟨4294966010, 2273, [x156, x95, x57, x142, x73, x120]⟩, ⟨4294966010, 2273, [x156, x149, x95, x57, x142, x73, x120]⟩, ⟨4278233600, 2274, [x117, x120, x57, x142, x73, x95]⟩, ⟨4278233600, 2274, [x117, x149, x120, x57, x142, x73, x95]⟩, ⟨4294967210, 2274, [x159, x120, x57, x142, x73, x95]⟩, ⟨4294967210, 2274, [x159, x149, x120, x57, x142, x73, x95]⟩, ⟨4294954188, 2146, [x152, x142, x73, x149, x57, x95, x120]⟩, ⟨4294963440, 2273, [x155, x142, x95, x149, x57, x73, x120]⟩, ⟨4294967040, 2274, [x158, x142, x120, x149, x57, x73, x95]⟩, ⟨21845, 2274, [x3, x57, x142, x73, x95, x120]⟩, ⟨21845, 2274, [x3, x149, x57, x142, x73, x95, x120]⟩]
lemma c4294967295p7Data : b4294967295p7.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p7 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p7p0 : ((c4294967295p7.drop 0).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p7p1 : ((c4294967295p7.drop 2).take 5).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p7p2 : ((c4294967295p7.drop 7).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p7p3 : ((c4294967295p7.drop 8).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p7p4 : ((c4294967295p7.drop 9).take 5).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p7p5 : ((c4294967295p7.drop 14).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p7p6 : ((c4294967295p7.drop 15).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p7p7 : ((c4294967295p7.drop 16).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p7tail : (c4294967295p7.drop 17).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p7 : c4294967295p7.all fc4294967295 = true := by
  apply all_first _ _ 2 sh4294967295p7p0
  apply all_next _ _ 2 5 sh4294967295p7p1
  apply all_next _ _ 7 1 sh4294967295p7p2
  apply all_next _ _ 8 1 sh4294967295p7p3
  apply all_next _ _ 9 5 sh4294967295p7p4
  apply all_next _ _ 14 1 sh4294967295p7p5
  apply all_next _ _ 15 1 sh4294967295p7p6
  apply all_next _ _ 16 1 sh4294967295p7p7
  exact sh4294967295p7tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p7 : b4294967295p7.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p7 (by decide +kernel) (by rw [c4294967295p7Data]; exact sh4294967295p7)
def b4294967295p8 := (rb4294967295.drop 8).take 1
def c4294967295p8 : List St := [⟨3941264106, 2208, [x78, x57, x73, x95, x120, x142]⟩, ⟨4290838464, 2208, [x130, x120, x73, x95, x57, x142]⟩, ⟨4294951104, 2208, [x150, x142, x73, x95, x57, x120]⟩, ⟨4244438268, 2080, [x114, x73, x63, x57, x120, x142]⟩, ⟨4008636142, 2080, [x86, x73, x57, x63, x95, x120, x142]⟩, ⟨3422604288, 2144, [x66, x73, x120, x63, x95, x57, x142]⟩, ⟨4291624908, 2080, [x134, x73, x120, x63, x95, x57, x142]⟩, ⟨3435921408, 2144, [x69, x73, x142, x63, x95, x57, x120]⟩, ⟨4294954188, 2080, [x152, x73, x142, x63, x95, x57, x120]⟩, ⟨4294963440, 2208, [x155, x142, x63, x73, x57, x120]⟩, ⟨4289396650, 2208, [x129, x57, x120, x63, x73, x95, x142]⟩, ⟨4294945450, 2208, [x149, x57, x142, x63, x73, x95, x120]⟩, ⟨4278190080, 2208, [x116, x120, x142, x63, x73, x95, x57]⟩, ⟨4294967040, 2208, [x158, x120, x142, x63, x73, x95, x57]⟩]
lemma c4294967295p8Data : b4294967295p8.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p8 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p8p0 : ((c4294967295p8.drop 0).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p8p1 : ((c4294967295p8.drop 1).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p8p2 : ((c4294967295p8.drop 3).take 7).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p8p3 : ((c4294967295p8.drop 10).take 4).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p8tail : (c4294967295p8.drop 14).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p8 : c4294967295p8.all fc4294967295 = true := by
  apply all_first _ _ 1 sh4294967295p8p0
  apply all_next _ _ 1 2 sh4294967295p8p1
  apply all_next _ _ 3 7 sh4294967295p8p2
  apply all_next _ _ 10 4 sh4294967295p8p3
  exact sh4294967295p8tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p8 : b4294967295p8.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p8 (by decide +kernel) (by rw [c4294967295p8Data]; exact sh4294967295p8)
def b4294967295p9 := (rb4294967295.drop 9).take 1
def c4294967295p9 : List St := [⟨2829625512, 2145, [x48, x57, x73, x95, x120, x142]⟩, ⟨2829625512, 2081, [x48, x114, x57, x73, x95, x120, x142]⟩, ⟨4278124286, 2081, [x115, x57, x73, x95, x120, x142]⟩, ⟨4227922944, 2145, [x108, x120, x73, x95, x57, x142]⟩, ⟨4227922944, 2081, [x108, x114, x120, x73, x95, x57, x142]⟩, ⟨4294770684, 2081, [x141, x120, x73, x95, x57, x142]⟩, ⟨4244373504, 2145, [x111, x73, x95, x57, x120]⟩, ⟨4244373504, 2081, [x111, x114, x73, x95, x57, x120]⟩, ⟨4244373504, 2145, [x111, x142, x73, x95, x57, x120]⟩, ⟨4244373504, 2081, [x111, x114, x142, x73, x95, x57, x120]⟩, ⟨4294966524, 2081, [x157, x142, x73, x95, x57, x120]⟩, ⟨4291624908, 2081, [x134, x120, x114, x95, x57, x142]⟩, ⟨4293984240, 2144, [x139, x95, x120, x114, x73, x57, x142]⟩, ⟨4294963440, 2144, [x155, x95, x142, x114, x73, x57, x120]⟩, ⟨4289396650, 2145, [x129, x57, x120, x114, x73, x95, x142]⟩, ⟨4294945450, 2145, [x149, x57, x142, x114, x73, x95, x120]⟩, ⟨4278190080, 2145, [x116, x120, x142, x114, x73, x95, x57]⟩, ⟨4294967040, 2145, [x158, x120, x142, x114, x73, x95, x57]⟩, ⟨50529027, 2081, [x18, x73, x95, x57, x120, x142]⟩]
lemma c4294967295p9Data : b4294967295p9.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p9 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p9p0 : ((c4294967295p9.drop 0).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p9p1 : ((c4294967295p9.drop 3).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p9p2 : ((c4294967295p9.drop 6).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p9p3 : ((c4294967295p9.drop 8).take 4).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p9p4 : ((c4294967295p9.drop 12).take 4).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p9p5 : ((c4294967295p9.drop 16).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p9p6 : ((c4294967295p9.drop 18).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p9tail : (c4294967295p9.drop 19).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p9 : c4294967295p9.all fc4294967295 = true := by
  apply all_first _ _ 3 sh4294967295p9p0
  apply all_next _ _ 3 3 sh4294967295p9p1
  apply all_next _ _ 6 2 sh4294967295p9p2
  apply all_next _ _ 8 4 sh4294967295p9p3
  apply all_next _ _ 12 4 sh4294967295p9p4
  apply all_next _ _ 16 2 sh4294967295p9p5
  apply all_next _ _ 18 1 sh4294967295p9p6
  exact sh4294967295p9tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p9 : b4294967295p9.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p9 (by decide +kernel) (by rw [c4294967295p9Data]; exact sh4294967295p9)
def b4294967295p10 := (rb4294967295.drop 10).take 1
def c4294967295p10 : List St := [⟨2281736192, 2210, [x42, x57, x73, x120, x95, x142]⟩, ⟨2281736192, 2210, [x42, x66, x57, x73, x120, x95, x142]⟩, ⟨4004179626, 2210, [x81, x57, x73, x120, x95, x142]⟩, ⟨4004179626, 2210, [x81, x66, x57, x73, x120, x95, x142]⟩, ⟨3221274624, 2208, [x61, x95, x73, x120, x57, x142]⟩, ⟨3221274624, 2208, [x61, x66, x95, x73, x120, x57, x142]⟩, ⟨4243651824, 2209, [x110, x95, x73, x120, x57, x142]⟩, ⟨4243651824, 2209, [x110, x66, x95, x73, x120, x57, x142]⟩, ⟨3422552064, 2210, [x65, x142, x73, x120, x57, x95]⟩, ⟨3422552064, 2210, [x65, x66, x142, x73, x120, x57, x95]⟩, ⟨4294953984, 2210, [x151, x142, x73, x120, x57, x95]⟩, ⟨4294953984, 2210, [x151, x66, x142, x73, x120, x57, x95]⟩, ⟨4291624908, 2146, [x134, x66, x57, x95, x142]⟩, ⟨4291624908, 2082, [x134, x73, x66, x57, x95, x142]⟩, ⟨4291624908, 2146, [x134, x120, x66, x57, x95, x142]⟩, ⟨4291624908, 2082, [x134, x73, x120, x66, x57, x95, x142]⟩, ⟨4008636142, 2082, [x86, x73, x57, x66, x120, x95, x142]⟩, ⟨4244438268, 2081, [x114, x73, x95, x66, x120, x57, x142]⟩, ⟨3435921408, 2146, [x69, x73, x142, x66, x120, x57, x95]⟩, ⟨4294954188, 2082, [x152, x73, x142, x66, x120, x57, x95]⟩, ⟨4289396650, 2210, [x129, x120, x57, x66, x73, x95, x142]⟩, ⟨4026593280, 2208, [x88, x120, x95, x66, x73, x57, x142]⟩, ⟨4293984240, 2209, [x139, x120, x95, x66, x73, x57, x142]⟩, ⟨4278190080, 2210, [x116, x120, x142, x66, x73, x57, x95]⟩, ⟨4294967040, 2210, [x158, x120, x142, x66, x73, x57, x95]⟩, ⟨4210752250, 2209, [x107, x57, x95, x66, x73, x120, x142]⟩, ⟨4294945450, 2210, [x149, x57, x142, x66, x73, x120, x95]⟩, ⟨4042260480, 2208, [x91, x95, x142, x66, x73, x120, x57]⟩, ⟨4294963440, 2209, [x155, x95, x142, x66, x73, x120, x57]⟩, ⟨872363007, 2210, [x32, x73, x120, x57, x95, x142]⟩, ⟨872363007, 2210, [x32, x66, x73, x120, x57, x95, x142]⟩]
lemma c4294967295p10Data : b4294967295p10.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p10 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p10p0 : ((c4294967295p10.drop 0).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p10p1 : ((c4294967295p10.drop 2).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p10p2 : ((c4294967295p10.drop 3).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p10p3 : ((c4294967295p10.drop 6).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p10p4 : ((c4294967295p10.drop 8).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p10p5 : ((c4294967295p10.drop 10).take 4).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p10p6 : ((c4294967295p10.drop 14).take 4).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p10p7 : ((c4294967295p10.drop 18).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p10p8 : ((c4294967295p10.drop 20).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p10p9 : ((c4294967295p10.drop 23).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p10p10 : ((c4294967295p10.drop 25).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p10p11 : ((c4294967295p10.drop 28).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p10p12 : ((c4294967295p10.drop 29).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p10p13 : ((c4294967295p10.drop 30).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p10tail : (c4294967295p10.drop 31).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p10 : c4294967295p10.all fc4294967295 = true := by
  apply all_first _ _ 2 sh4294967295p10p0
  apply all_next _ _ 2 1 sh4294967295p10p1
  apply all_next _ _ 3 3 sh4294967295p10p2
  apply all_next _ _ 6 2 sh4294967295p10p3
  apply all_next _ _ 8 2 sh4294967295p10p4
  apply all_next _ _ 10 4 sh4294967295p10p5
  apply all_next _ _ 14 4 sh4294967295p10p6
  apply all_next _ _ 18 2 sh4294967295p10p7
  apply all_next _ _ 20 3 sh4294967295p10p8
  apply all_next _ _ 23 2 sh4294967295p10p9
  apply all_next _ _ 25 3 sh4294967295p10p10
  apply all_next _ _ 28 1 sh4294967295p10p11
  apply all_next _ _ 29 1 sh4294967295p10p12
  apply all_next _ _ 30 1 sh4294967295p10p13
  exact sh4294967295p10tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p10 : b4294967295p10.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p10 (by decide +kernel) (by rw [c4294967295p10Data]; exact sh4294967295p10)
def b4294967295p11 := (rb4294967295.drop 11).take 1
def c4294967295p11 : List St := [⟨2861083272, 2146, [x51, x73, x120, x95, x142]⟩, ⟨2861083272, 2082, [x51, x134, x73, x120, x95, x142]⟩, ⟨2861083272, 2146, [x51, x57, x73, x120, x95, x142]⟩, ⟨2861083272, 2082, [x51, x134, x57, x73, x120, x95, x142]⟩, ⟨4293853166, 2082, [x135, x57, x73, x120, x95, x142]⟩, ⟨4039176384, 2145, [x90, x73, x120, x57, x142]⟩, ⟨4039176384, 2081, [x90, x134, x73, x120, x57, x142]⟩, ⟨4039176384, 2144, [x90, x95, x73, x120, x57, x142]⟩, ⟨4039176384, 2080, [x90, x134, x95, x73, x120, x57, x142]⟩, ⟨4294770684, 2081, [x141, x95, x73, x120, x57, x142]⟩, ⟨4291559424, 2146, [x131, x73, x120, x57, x95]⟩, ⟨4291559424, 2082, [x131, x134, x73, x120, x57, x95]⟩, ⟨4291559424, 2146, [x131, x142, x73, x120, x57, x95]⟩, ⟨4291559424, 2082, [x131, x134, x142, x73, x120, x57, x95]⟩, ⟨4294967244, 2082, [x160, x142, x73, x120, x57, x95]⟩, ⟨4294954188, 2082, [x152, x142, x134, x120, x57, x95]⟩, ⟨4293984240, 2145, [x139, x120, x95, x134, x73, x57, x142]⟩, ⟨4294967040, 2146, [x158, x120, x142, x134, x73, x57, x95]⟩, ⟨4294945450, 2146, [x149, x57, x142, x134, x73, x120, x95]⟩, ⟨4294963440, 2145, [x155, x95, x142, x134, x73, x120, x57]⟩, ⟨3342387, 2082, [x10, x73, x120, x57, x95, x142]⟩]
lemma c4294967295p11Data : b4294967295p11.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p11 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p11p0 : ((c4294967295p11.drop 0).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p11p1 : ((c4294967295p11.drop 1).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p11p2 : ((c4294967295p11.drop 2).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p11p3 : ((c4294967295p11.drop 3).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p11p4 : ((c4294967295p11.drop 5).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p11p5 : ((c4294967295p11.drop 7).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p11p6 : ((c4294967295p11.drop 10).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p11p7 : ((c4294967295p11.drop 12).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p11p8 : ((c4294967295p11.drop 13).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p11p9 : ((c4294967295p11.drop 16).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p11p10 : ((c4294967295p11.drop 17).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p11p11 : ((c4294967295p11.drop 19).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p11p12 : ((c4294967295p11.drop 20).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p11tail : (c4294967295p11.drop 21).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p11 : c4294967295p11.all fc4294967295 = true := by
  apply all_first _ _ 1 sh4294967295p11p0
  apply all_next _ _ 1 1 sh4294967295p11p1
  apply all_next _ _ 2 1 sh4294967295p11p2
  apply all_next _ _ 3 2 sh4294967295p11p3
  apply all_next _ _ 5 2 sh4294967295p11p4
  apply all_next _ _ 7 3 sh4294967295p11p5
  apply all_next _ _ 10 2 sh4294967295p11p6
  apply all_next _ _ 12 1 sh4294967295p11p7
  apply all_next _ _ 13 3 sh4294967295p11p8
  apply all_next _ _ 16 1 sh4294967295p11p9
  apply all_next _ _ 17 2 sh4294967295p11p10
  apply all_next _ _ 19 1 sh4294967295p11p11
  apply all_next _ _ 20 1 sh4294967295p11p12
  exact sh4294967295p11tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p11 : b4294967295p11.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p11 (by decide +kernel) (by rw [c4294967295p11Data]; exact sh4294967295p11)
def b4294967295p12 := (rb4294967295.drop 12).take 1
def c4294967295p12 : List St := [⟨2290614272, 2210, [x43, x57, x73, x142, x95, x120]⟩, ⟨2290614272, 2210, [x43, x69, x57, x73, x142, x95, x120]⟩, ⟨4008618666, 2210, [x84, x57, x73, x142, x95, x120]⟩, ⟨4008618666, 2210, [x84, x69, x57, x73, x142, x95, x120]⟩, ⟨3233808384, 2208, [x62, x95, x73, x142, x57, x120]⟩, ⟨3233808384, 2208, [x62, x69, x95, x73, x142, x57, x120]⟩, ⟨4244435184, 2209, [x113, x95, x73, x142, x57, x120]⟩, ⟨4244435184, 2209, [x113, x69, x95, x73, x142, x57, x120]⟩, ⟨3422552064, 2210, [x65, x120, x73, x142, x57, x95]⟩, ⟨3422552064, 2210, [x65, x69, x120, x73, x142, x57, x95]⟩, ⟨4291624704, 2210, [x133, x120, x73, x142, x57, x95]⟩, ⟨4291624704, 2210, [x133, x69, x120, x73, x142, x57, x95]⟩, ⟨4294954188, 2082, [x152, x73, x69, x57, x95, x120]⟩, ⟨4294954188, 2146, [x152, x142, x69, x57, x95, x120]⟩, ⟨4294954188, 2082, [x152, x73, x142, x69, x57, x95, x120]⟩, ⟨4008636142, 2082, [x86, x73, x57, x69, x142, x95, x120]⟩, ⟨4244438268, 2081, [x114, x73, x95, x69, x142, x57, x120]⟩, ⟨4291624908, 2082, [x134, x73, x120, x69, x142, x57, x95]⟩, ⟨4294945450, 2210, [x149, x142, x57, x69, x73, x95, x120]⟩, ⟨4042260480, 2208, [x91, x95, x69, x73, x57, x120]⟩, ⟨4042260480, 2208, [x91, x142, x95, x69, x73, x57, x120]⟩, ⟨4294963440, 2209, [x155, x142, x95, x69, x73, x57, x120]⟩, ⟨4278190080, 2210, [x116, x120, x69, x73, x57, x95]⟩, ⟨4278190080, 2210, [x116, x142, x120, x69, x73, x57, x95]⟩, ⟨4294967040, 2210, [x158, x142, x120, x69, x73, x57, x95]⟩, ⟨4210752250, 2209, [x107, x57, x95, x69, x73, x142, x120]⟩, ⟨4289396650, 2210, [x129, x57, x120, x69, x73, x142, x95]⟩, ⟨4026593280, 2208, [x88, x95, x120, x69, x73, x142, x57]⟩, ⟨4293984240, 2209, [x139, x95, x120, x69, x73, x142, x57]⟩, ⟨859045887, 2210, [x31, x73, x142, x57, x95, x120]⟩, ⟨859045887, 2210, [x31, x69, x73, x142, x57, x95, x120]⟩]
lemma c4294967295p12Data : b4294967295p12.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p12 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p12p0 : ((c4294967295p12.drop 0).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p12p1 : ((c4294967295p12.drop 1).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p12p2 : ((c4294967295p12.drop 2).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p12p3 : ((c4294967295p12.drop 3).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p12p4 : ((c4294967295p12.drop 6).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p12p5 : ((c4294967295p12.drop 7).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p12p6 : ((c4294967295p12.drop 10).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p12p7 : ((c4294967295p12.drop 11).take 8).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p12p8 : ((c4294967295p12.drop 19).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p12p9 : ((c4294967295p12.drop 22).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p12p10 : ((c4294967295p12.drop 23).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p12p11 : ((c4294967295p12.drop 26).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p12p12 : ((c4294967295p12.drop 29).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p12p13 : ((c4294967295p12.drop 30).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p12tail : (c4294967295p12.drop 31).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p12 : c4294967295p12.all fc4294967295 = true := by
  apply all_first _ _ 1 sh4294967295p12p0
  apply all_next _ _ 1 1 sh4294967295p12p1
  apply all_next _ _ 2 1 sh4294967295p12p2
  apply all_next _ _ 3 3 sh4294967295p12p3
  apply all_next _ _ 6 1 sh4294967295p12p4
  apply all_next _ _ 7 3 sh4294967295p12p5
  apply all_next _ _ 10 1 sh4294967295p12p6
  apply all_next _ _ 11 8 sh4294967295p12p7
  apply all_next _ _ 19 3 sh4294967295p12p8
  apply all_next _ _ 22 1 sh4294967295p12p9
  apply all_next _ _ 23 3 sh4294967295p12p10
  apply all_next _ _ 26 3 sh4294967295p12p11
  apply all_next _ _ 29 1 sh4294967295p12p12
  apply all_next _ _ 30 1 sh4294967295p12p13
  exact sh4294967295p12tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p12 : b4294967295p12.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p12 (by decide +kernel) (by rw [c4294967295p12Data]; exact sh4294967295p12)
def b4294967295p13 := (rb4294967295.drop 13).take 1
def c4294967295p13 : List St := [⟨2863302792, 2146, [x54, x57, x73, x142, x95, x120]⟩, ⟨2863302792, 2082, [x54, x152, x57, x73, x142, x95, x120]⟩, ⟨4294962926, 2082, [x153, x57, x73, x142, x95, x120]⟩, ⟨4042309824, 2144, [x93, x95, x73, x142, x57, x120]⟩, ⟨4042309824, 2080, [x93, x152, x95, x73, x142, x57, x120]⟩, ⟨4294966524, 2081, [x157, x95, x73, x142, x57, x120]⟩, ⟨4278242304, 2146, [x118, x120, x73, x142, x57, x95]⟩, ⟨4278242304, 2082, [x118, x152, x120, x73, x142, x57, x95]⟩, ⟨4294967244, 2082, [x160, x120, x73, x142, x57, x95]⟩, ⟨4294963440, 2145, [x155, x142, x95, x152, x73, x57, x120]⟩, ⟨4294967040, 2146, [x158, x142, x120, x152, x73, x57, x95]⟩, ⟨13107, 2082, [x2, x73, x142, x57, x95, x120]⟩]
lemma c4294967295p13Data : b4294967295p13.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p13 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p13p0 : ((c4294967295p13.drop 0).take 5).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p13p1 : ((c4294967295p13.drop 5).take 4).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p13p2 : ((c4294967295p13.drop 9).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p13tail : (c4294967295p13.drop 12).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p13 : c4294967295p13.all fc4294967295 = true := by
  apply all_first _ _ 5 sh4294967295p13p0
  apply all_next _ _ 5 4 sh4294967295p13p1
  apply all_next _ _ 9 3 sh4294967295p13p2
  exact sh4294967295p13tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p13 : b4294967295p13.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p13 (by decide +kernel) (by rw [c4294967295p13Data]; exact sh4294967295p13)
def b4294967295p14 := (rb4294967295.drop 14).take 1
def c4294967295p14 : List St := [⟨4205509290, 2272, [x102, x57, x95, x120, x73, x142]⟩, ⟨4241292492, 2208, [x109, x95, x120, x57, x142]⟩, ⟨4241292492, 2144, [x109, x73, x95, x120, x57, x142]⟩, ⟨4294963200, 2272, [x154, x142, x95, x120, x57, x73]⟩, ⟨4293984240, 2272, [x139, x120, x88, x57, x73, x142]⟩, ⟨4289396650, 2272, [x129, x120, x57, x88, x95, x73, x142]⟩, ⟨4291624908, 2144, [x134, x120, x73, x88, x95, x57, x142]⟩, ⟨4278190080, 2272, [x116, x120, x142, x88, x95, x57, x73]⟩, ⟨4294967040, 2272, [x158, x120, x142, x88, x95, x57, x73]⟩, ⟨4294945450, 2272, [x149, x57, x142, x88, x95, x120, x73]⟩, ⟨4294954188, 2144, [x152, x73, x142, x88, x95, x120, x57]⟩]
lemma c4294967295p14Data : b4294967295p14.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p14 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p14p0 : ((c4294967295p14.drop 0).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p14p1 : ((c4294967295p14.drop 2).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p14p2 : ((c4294967295p14.drop 4).take 4).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p14p3 : ((c4294967295p14.drop 8).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p14tail : (c4294967295p14.drop 11).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p14 : c4294967295p14.all fc4294967295 = true := by
  apply all_first _ _ 2 sh4294967295p14p0
  apply all_next _ _ 2 2 sh4294967295p14p1
  apply all_next _ _ 4 4 sh4294967295p14p2
  apply all_next _ _ 8 3 sh4294967295p14p3
  exact sh4294967295p14tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p14 : b4294967295p14.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p14 (by decide +kernel) (by rw [c4294967295p14Data]; exact sh4294967295p14)
def b4294967295p15 := (rb4294967295.drop 15).take 1
def c4294967295p15 : List St := [⟨2862656160, 2273, [x52, x57, x95, x120, x73, x142]⟩, ⟨2862656160, 2273, [x52, x139, x57, x95, x120, x73, x142]⟩, ⟨4294639610, 2273, [x140, x57, x95, x120, x73, x142]⟩, ⟨4294639610, 2273, [x140, x139, x57, x95, x120, x73, x142]⟩, ⟨3435187392, 2209, [x68, x73, x95, x120, x57, x142]⟩, ⟨3435187392, 2209, [x68, x139, x73, x95, x120, x57, x142]⟩, ⟨4294770684, 2145, [x141, x73, x95, x120, x57, x142]⟩, ⟨4294770684, 2145, [x141, x139, x73, x95, x120, x57, x142]⟩, ⟨4293918720, 2273, [x136, x142, x95, x120, x57, x73]⟩, ⟨4293918720, 2273, [x136, x139, x142, x95, x120, x57, x73]⟩, ⟨4294967280, 2273, [x161, x142, x95, x120, x57, x73]⟩, ⟨4294967280, 2273, [x161, x139, x142, x95, x120, x57, x73]⟩, ⟨4294963440, 2273, [x155, x142, x139, x120, x57, x73]⟩, ⟨4294963440, 2272, [x155, x95, x142, x139, x120, x57, x73]⟩, ⟨4294967040, 2273, [x158, x120, x142, x139, x95, x57, x73]⟩, ⟨4294945450, 2273, [x149, x57, x142, x139, x95, x120, x73]⟩, ⟨4294954188, 2145, [x152, x73, x142, x139, x95, x120, x57]⟩, ⟨983055, 2273, [x9, x95, x120, x57, x73, x142]⟩, ⟨983055, 2273, [x9, x139, x95, x120, x57, x73, x142]⟩]
lemma c4294967295p15Data : b4294967295p15.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p15 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p15p0 : ((c4294967295p15.drop 0).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p15p1 : ((c4294967295p15.drop 1).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p15p2 : ((c4294967295p15.drop 2).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p15p3 : ((c4294967295p15.drop 4).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p15p4 : ((c4294967295p15.drop 5).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p15p5 : ((c4294967295p15.drop 8).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p15p6 : ((c4294967295p15.drop 10).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p15p7 : ((c4294967295p15.drop 12).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p15p8 : ((c4294967295p15.drop 14).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p15p9 : ((c4294967295p15.drop 17).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p15p10 : ((c4294967295p15.drop 18).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p15tail : (c4294967295p15.drop 19).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p15 : c4294967295p15.all fc4294967295 = true := by
  apply all_first _ _ 1 sh4294967295p15p0
  apply all_next _ _ 1 1 sh4294967295p15p1
  apply all_next _ _ 2 2 sh4294967295p15p2
  apply all_next _ _ 4 1 sh4294967295p15p3
  apply all_next _ _ 5 3 sh4294967295p15p4
  apply all_next _ _ 8 2 sh4294967295p15p5
  apply all_next _ _ 10 2 sh4294967295p15p6
  apply all_next _ _ 12 2 sh4294967295p15p7
  apply all_next _ _ 14 3 sh4294967295p15p8
  apply all_next _ _ 17 1 sh4294967295p15p9
  apply all_next _ _ 18 1 sh4294967295p15p10
  exact sh4294967295p15tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p15 : b4294967295p15.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p15 (by decide +kernel) (by rw [c4294967295p15Data]; exact sh4294967295p15)
def b4294967295p16 := (rb4294967295.drop 16).take 1
def c4294967295p16 : List St := [⟨4210731690, 2272, [x105, x57, x95, x142, x73, x120]⟩, ⟨4244425932, 2144, [x112, x73, x95, x142, x57, x120]⟩, ⟨4293984000, 2272, [x138, x120, x95, x142, x57, x73]⟩, ⟨4294963440, 2272, [x155, x142, x91, x57, x73, x120]⟩, ⟨4294945450, 2272, [x149, x142, x57, x91, x95, x73, x120]⟩, ⟨4294954188, 2144, [x152, x142, x73, x91, x95, x57, x120]⟩, ⟨4278190080, 2272, [x116, x142, x120, x91, x95, x57, x73]⟩, ⟨4294967040, 2272, [x158, x142, x120, x91, x95, x57, x73]⟩, ⟨4289396650, 2272, [x129, x57, x120, x91, x95, x142, x73]⟩, ⟨4291624908, 2144, [x134, x73, x120, x91, x95, x142, x57]⟩]
lemma c4294967295p16Data : b4294967295p16.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p16 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p16p0 : ((c4294967295p16.drop 0).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p16p1 : ((c4294967295p16.drop 2).take 6).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p16p2 : ((c4294967295p16.drop 8).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p16tail : (c4294967295p16.drop 10).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p16 : c4294967295p16.all fc4294967295 = true := by
  apply all_first _ _ 2 sh4294967295p16p0
  apply all_next _ _ 2 6 sh4294967295p16p1
  apply all_next _ _ 8 2 sh4294967295p16p2
  exact sh4294967295p16tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p16 : b4294967295p16.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p16 (by decide +kernel) (by rw [c4294967295p16Data]; exact sh4294967295p16)
def b4294967295p17 := (rb4294967295.drop 17).take 1
def c4294967295p17 : List St := [⟨2863308960, 2273, [x55, x57, x95, x142, x73, x120]⟩, ⟨2863308960, 2273, [x55, x155, x57, x95, x142, x73, x120]⟩, ⟨4294966010, 2273, [x156, x57, x95, x142, x73, x120]⟩, ⟨4294966010, 2273, [x156, x155, x57, x95, x142, x73, x120]⟩, ⟨3435970752, 2209, [x71, x73, x95, x142, x57, x120]⟩, ⟨3435970752, 2209, [x71, x155, x73, x95, x142, x57, x120]⟩, ⟨4294966524, 2145, [x157, x73, x95, x142, x57, x120]⟩, ⟨4294966524, 2145, [x157, x155, x73, x95, x142, x57, x120]⟩, ⟨4278251520, 2273, [x119, x120, x95, x142, x57, x73]⟩, ⟨4278251520, 2273, [x119, x155, x120, x95, x142, x57, x73]⟩, ⟨4294967280, 2273, [x161, x120, x95, x142, x57, x73]⟩, ⟨4294967280, 2273, [x161, x155, x120, x95, x142, x57, x73]⟩, ⟨4294967040, 2273, [x158, x142, x120, x155, x95, x57, x73]⟩, ⟨3855, 2273, [x1, x95, x142, x57, x73, x120]⟩, ⟨3855, 2273, [x1, x155, x95, x142, x57, x73, x120]⟩]
lemma c4294967295p17Data : b4294967295p17.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p17 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p17p0 : ((c4294967295p17.drop 0).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p17p1 : ((c4294967295p17.drop 1).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p17p2 : ((c4294967295p17.drop 4).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p17p3 : ((c4294967295p17.drop 5).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p17p4 : ((c4294967295p17.drop 8).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p17p5 : ((c4294967295p17.drop 9).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p17p6 : ((c4294967295p17.drop 11).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p17p7 : ((c4294967295p17.drop 13).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p17p8 : ((c4294967295p17.drop 14).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p17tail : (c4294967295p17.drop 15).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p17 : c4294967295p17.all fc4294967295 = true := by
  apply all_first _ _ 1 sh4294967295p17p0
  apply all_next _ _ 1 3 sh4294967295p17p1
  apply all_next _ _ 4 1 sh4294967295p17p2
  apply all_next _ _ 5 3 sh4294967295p17p3
  apply all_next _ _ 8 1 sh4294967295p17p4
  apply all_next _ _ 9 2 sh4294967295p17p5
  apply all_next _ _ 11 2 sh4294967295p17p6
  apply all_next _ _ 13 1 sh4294967295p17p7
  apply all_next _ _ 14 1 sh4294967295p17p8
  exact sh4294967295p17tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p17 : b4294967295p17.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p17 (by decide +kernel) (by rw [c4294967295p17Data]; exact sh4294967295p17)
def b4294967295p18 := (rb4294967295.drop 18).take 1
def c4294967295p18 : List St := [⟨2852126720, 2274, [x49, x57, x120, x142, x73, x95]⟩, ⟨2852126720, 2274, [x49, x116, x57, x120, x142, x73, x95]⟩, ⟨4289374890, 2274, [x127, x57, x120, x142, x73, x95]⟩, ⟨4289374890, 2274, [x127, x116, x57, x120, x142, x73, x95]⟩, ⟨3422552064, 2210, [x65, x73, x120, x142, x57, x95]⟩, ⟨3422552064, 2210, [x65, x116, x73, x120, x142, x57, x95]⟩, ⟨4291611852, 2210, [x132, x120, x142, x57, x95]⟩, ⟨4291611852, 2210, [x132, x116, x120, x142, x57, x95]⟩, ⟨4291611852, 2146, [x132, x73, x120, x142, x57, x95]⟩, ⟨4291611852, 2146, [x132, x116, x73, x120, x142, x57, x95]⟩, ⟨4026531840, 2272, [x87, x95, x120, x142, x57, x73]⟩, ⟨4026531840, 2272, [x87, x116, x95, x120, x142, x57, x73]⟩, ⟨4293980400, 2274, [x137, x120, x142, x57, x73]⟩, ⟨4293980400, 2274, [x137, x116, x120, x142, x57, x73]⟩, ⟨4293980400, 2273, [x137, x95, x120, x142, x57, x73]⟩, ⟨4293980400, 2273, [x137, x116, x95, x120, x142, x57, x73]⟩, ⟨4294967040, 2274, [x158, x120, x116, x57, x73, x95]⟩, ⟨4294967040, 2274, [x158, x142, x116, x57, x73, x95]⟩, ⟨4294967040, 2274, [x158, x120, x142, x116, x57, x73, x95]⟩, ⟨4289396650, 2274, [x129, x120, x57, x116, x142, x73, x95]⟩, ⟨4291624908, 2146, [x134, x73, x116, x142, x57, x95]⟩, ⟨4291624908, 2146, [x134, x120, x73, x116, x142, x57, x95]⟩, ⟨4293984240, 2273, [x139, x120, x95, x116, x142, x57, x73]⟩, ⟨4294945450, 2274, [x149, x142, x57, x116, x120, x73, x95]⟩, ⟨4294954188, 2146, [x152, x142, x73, x116, x120, x57, x95]⟩, ⟨4294963440, 2273, [x155, x95, x116, x120, x57, x73]⟩, ⟨4294963440, 2273, [x155, x142, x95, x116, x120, x57, x73]⟩, ⟨16777215, 2274, [x17, x120, x142, x57, x73, x95]⟩, ⟨16777215, 2274, [x17, x116, x120, x142, x57, x73, x95]⟩]
lemma c4294967295p18Data : b4294967295p18.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p18 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p18p0 : ((c4294967295p18.drop 0).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p18p1 : ((c4294967295p18.drop 1).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p18p2 : ((c4294967295p18.drop 2).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p18p3 : ((c4294967295p18.drop 3).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p18p4 : ((c4294967295p18.drop 4).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p18p5 : ((c4294967295p18.drop 6).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p18p6 : ((c4294967295p18.drop 7).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p18p7 : ((c4294967295p18.drop 8).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p18p8 : ((c4294967295p18.drop 10).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p18p9 : ((c4294967295p18.drop 12).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p18p10 : ((c4294967295p18.drop 13).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p18p11 : ((c4294967295p18.drop 14).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p18p12 : ((c4294967295p18.drop 15).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p18p13 : ((c4294967295p18.drop 18).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p18p14 : ((c4294967295p18.drop 20).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p18p15 : ((c4294967295p18.drop 21).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p18p16 : ((c4294967295p18.drop 23).take 4).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p18p17 : ((c4294967295p18.drop 27).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p18p18 : ((c4294967295p18.drop 28).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p18tail : (c4294967295p18.drop 29).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p18 : c4294967295p18.all fc4294967295 = true := by
  apply all_first _ _ 1 sh4294967295p18p0
  apply all_next _ _ 1 1 sh4294967295p18p1
  apply all_next _ _ 2 1 sh4294967295p18p2
  apply all_next _ _ 3 1 sh4294967295p18p3
  apply all_next _ _ 4 2 sh4294967295p18p4
  apply all_next _ _ 6 1 sh4294967295p18p5
  apply all_next _ _ 7 1 sh4294967295p18p6
  apply all_next _ _ 8 2 sh4294967295p18p7
  apply all_next _ _ 10 2 sh4294967295p18p8
  apply all_next _ _ 12 1 sh4294967295p18p9
  apply all_next _ _ 13 1 sh4294967295p18p10
  apply all_next _ _ 14 1 sh4294967295p18p11
  apply all_next _ _ 15 3 sh4294967295p18p12
  apply all_next _ _ 18 2 sh4294967295p18p13
  apply all_next _ _ 20 1 sh4294967295p18p14
  apply all_next _ _ 21 2 sh4294967295p18p15
  apply all_next _ _ 23 4 sh4294967295p18p16
  apply all_next _ _ 27 1 sh4294967295p18p17
  apply all_next _ _ 28 1 sh4294967295p18p18
  exact sh4294967295p18tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p18 : b4294967295p18.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p18 (by decide +kernel) (by rw [c4294967295p18Data]; exact sh4294967295p18)
def b4294967295p19 := (rb4294967295.drop 19).take 1
def c4294967295p19 : List St := [⟨2863311360, 2274, [x56, x120, x142, x73, x95]⟩, ⟨2863311360, 2274, [x56, x158, x120, x142, x73, x95]⟩, ⟨2863311360, 2274, [x56, x57, x120, x142, x73, x95]⟩, ⟨2863311360, 2274, [x56, x158, x57, x120, x142, x73, x95]⟩, ⟨4294967210, 2274, [x159, x57, x120, x142, x73, x95]⟩, ⟨4294967210, 2274, [x159, x158, x57, x120, x142, x73, x95]⟩, ⟨3435973632, 2210, [x72, x73, x120, x142, x57, x95]⟩, ⟨3435973632, 2210, [x72, x158, x73, x120, x142, x57, x95]⟩, ⟨4294967244, 2146, [x160, x73, x120, x142, x57, x95]⟩, ⟨4294967244, 2146, [x160, x158, x73, x120, x142, x57, x95]⟩, ⟨4042321920, 2272, [x94, x95, x120, x142, x57, x73]⟩, ⟨4042321920, 2272, [x94, x158, x95, x120, x142, x57, x73]⟩, ⟨4294967280, 2273, [x161, x95, x120, x142, x57, x73]⟩, ⟨4294967280, 2273, [x161, x158, x95, x120, x142, x57, x73]⟩, ⟨255, 2274, [x0, x120, x142, x57, x73, x95]⟩, ⟨255, 2274, [x0, x158, x120, x142, x57, x73, x95]⟩]
lemma c4294967295p19Data : b4294967295p19.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p19 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p19p0 : ((c4294967295p19.drop 0).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p19p1 : ((c4294967295p19.drop 1).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p19p2 : ((c4294967295p19.drop 2).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p19p3 : ((c4294967295p19.drop 3).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p19p4 : ((c4294967295p19.drop 6).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p19p5 : ((c4294967295p19.drop 8).take 4).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p19p6 : ((c4294967295p19.drop 12).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p19p7 : ((c4294967295p19.drop 14).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p19p8 : ((c4294967295p19.drop 15).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p19tail : (c4294967295p19.drop 16).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p19 : c4294967295p19.all fc4294967295 = true := by
  apply all_first _ _ 1 sh4294967295p19p0
  apply all_next _ _ 1 1 sh4294967295p19p1
  apply all_next _ _ 2 1 sh4294967295p19p2
  apply all_next _ _ 3 3 sh4294967295p19p3
  apply all_next _ _ 6 2 sh4294967295p19p4
  apply all_next _ _ 8 4 sh4294967295p19p5
  apply all_next _ _ 12 2 sh4294967295p19p6
  apply all_next _ _ 14 1 sh4294967295p19p7
  apply all_next _ _ 15 1 sh4294967295p19p8
  exact sh4294967295p19tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p19 : b4294967295p19.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p19 (by decide +kernel) (by rw [c4294967295p19Data]; exact sh4294967295p19)
def b4294967295p20 := (rb4294967295.drop 20).take 1
def c4294967295p20 : List St := [⟨1145324612, 2210, [x33, x37, x73, x95, x120, x142]⟩, ⟨3722304989, 2146, [x76, x37, x73, x95, x120, x142]⟩, ⟨1347440720, 2272, [x34, x37, x95, x73, x120, x142]⟩, ⟨4126537205, 2273, [x99, x37, x95, x73, x120, x142]⟩, ⟨1426085120, 2274, [x35, x37, x120, x73, x95, x142]⟩, ⟨4283826005, 2274, [x123, x37, x120, x73, x95, x142]⟩, ⟨1431633920, 2274, [x36, x37, x142, x73, x95, x120]⟩, ⟨4294923605, 2274, [x145, x37, x142, x73, x95, x120]⟩, ⟨3233857728, 2208, [x63, x73, x95, x37, x120, x142]⟩, ⟨4244438268, 2145, [x114, x73, x95, x37, x120, x142]⟩, ⟨3422604288, 2210, [x66, x73, x120, x37, x95, x142]⟩, ⟨4291624908, 2146, [x134, x73, x120, x37, x95, x142]⟩, ⟨3435921408, 2210, [x69, x73, x142, x37, x95, x120]⟩, ⟨4294954188, 2146, [x152, x73, x142, x37, x95, x120]⟩, ⟨4026593280, 2272, [x88, x95, x120, x37, x73, x142]⟩, ⟨4293984240, 2273, [x139, x95, x120, x37, x73, x142]⟩, ⟨4042260480, 2272, [x91, x95, x142, x37, x73, x120]⟩, ⟨4294963440, 2273, [x155, x95, x142, x37, x73, x120]⟩, ⟨4278190080, 2274, [x116, x120, x142, x37, x73, x95]⟩, ⟨4294967040, 2274, [x158, x120, x142, x37, x73, x95]⟩, ⟨2863311530, 2274, [x57, x73, x95, x120, x142]⟩, ⟨2863311530, 2274, [x57, x37, x73, x95, x120, x142]⟩]
lemma c4294967295p20Data : b4294967295p20.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p20 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p20p0 : ((c4294967295p20.drop 0).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p20p1 : ((c4294967295p20.drop 1).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p20p2 : ((c4294967295p20.drop 3).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p20p3 : ((c4294967295p20.drop 4).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p20p4 : ((c4294967295p20.drop 5).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p20p5 : ((c4294967295p20.drop 6).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p20p6 : ((c4294967295p20.drop 7).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p20p7 : ((c4294967295p20.drop 9).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p20p8 : ((c4294967295p20.drop 11).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p20p9 : ((c4294967295p20.drop 12).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p20p10 : ((c4294967295p20.drop 14).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p20p11 : ((c4294967295p20.drop 17).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p20p12 : ((c4294967295p20.drop 18).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p20p13 : ((c4294967295p20.drop 19).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p20p14 : ((c4294967295p20.drop 20).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p20p15 : ((c4294967295p20.drop 21).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p20tail : (c4294967295p20.drop 22).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p20 : c4294967295p20.all fc4294967295 = true := by
  apply all_first _ _ 1 sh4294967295p20p0
  apply all_next _ _ 1 2 sh4294967295p20p1
  apply all_next _ _ 3 1 sh4294967295p20p2
  apply all_next _ _ 4 1 sh4294967295p20p3
  apply all_next _ _ 5 1 sh4294967295p20p4
  apply all_next _ _ 6 1 sh4294967295p20p5
  apply all_next _ _ 7 2 sh4294967295p20p6
  apply all_next _ _ 9 2 sh4294967295p20p7
  apply all_next _ _ 11 1 sh4294967295p20p8
  apply all_next _ _ 12 2 sh4294967295p20p9
  apply all_next _ _ 14 3 sh4294967295p20p10
  apply all_next _ _ 17 1 sh4294967295p20p11
  apply all_next _ _ 18 1 sh4294967295p20p12
  apply all_next _ _ 19 1 sh4294967295p20p13
  apply all_next _ _ 20 1 sh4294967295p20p14
  apply all_next _ _ 21 1 sh4294967295p20p15
  exact sh4294967295p20tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p20 : b4294967295p20.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p20 (by decide +kernel) (by rw [c4294967295p20Data]; exact sh4294967295p20)
def b4294967295p21 := (rb4294967295.drop 21).take 1
def c4294967295p21 : List St := [⟨1145324612, 2210, [x33, x73, x57, x95, x120, x142]⟩, ⟨1145324612, 2210, [x33, x37, x73, x57, x95, x120, x142]⟩, ⟨3722304989, 2146, [x76, x73, x57, x95, x120, x142]⟩, ⟨3722304989, 2146, [x76, x37, x73, x57, x95, x120, x142]⟩, ⟨1347440720, 2272, [x34, x95, x57, x73, x120, x142]⟩, ⟨1347440720, 2272, [x34, x37, x95, x57, x73, x120, x142]⟩, ⟨4126537205, 2273, [x99, x95, x57, x73, x120, x142]⟩, ⟨4126537205, 2273, [x99, x37, x95, x57, x73, x120, x142]⟩, ⟨1426085120, 2274, [x35, x120, x57, x73, x95, x142]⟩, ⟨1426085120, 2274, [x35, x37, x120, x57, x73, x95, x142]⟩, ⟨4283826005, 2274, [x123, x120, x57, x73, x95, x142]⟩, ⟨4283826005, 2274, [x123, x37, x120, x57, x73, x95, x142]⟩, ⟨1431633920, 2274, [x36, x142, x57, x73, x95, x120]⟩, ⟨1431633920, 2274, [x36, x37, x142, x57, x73, x95, x120]⟩, ⟨4294923605, 2274, [x145, x142, x57, x73, x95, x120]⟩, ⟨4294923605, 2274, [x145, x37, x142, x57, x73, x95, x120]⟩, ⟨2290649224, 2210, [x44, x73, x37, x95, x120, x142]⟩, ⟨2290649224, 2210, [x44, x57, x73, x37, x95, x120, x142]⟩, ⟨4008636142, 2146, [x86, x73, x37, x95, x120, x142]⟩, ⟨4008636142, 2146, [x86, x57, x73, x37, x95, x120, x142]⟩, ⟨2694881440, 2272, [x47, x95, x37, x73, x120, x142]⟩, ⟨2694881440, 2272, [x47, x57, x95, x37, x73, x120, x142]⟩, ⟨4210752250, 2273, [x107, x95, x37, x73, x120, x142]⟩, ⟨4210752250, 2273, [x107, x57, x95, x37, x73, x120, x142]⟩, ⟨2852170240, 2274, [x50, x120, x37, x73, x95, x142]⟩, ⟨2852170240, 2274, [x50, x57, x120, x37, x73, x95, x142]⟩, ⟨4289396650, 2274, [x129, x120, x37, x73, x95, x142]⟩, ⟨4289396650, 2274, [x129, x57, x120, x37, x73, x95, x142]⟩, ⟨2863267840, 2274, [x53, x142, x37, x73, x95, x120]⟩, ⟨2863267840, 2274, [x53, x57, x142, x37, x73, x95, x120]⟩, ⟨4294945450, 2274, [x149, x142, x37, x73, x95, x120]⟩, ⟨4294945450, 2274, [x149, x57, x142, x37, x73, x95, x120]⟩, ⟨3233857728, 2208, [x63, x73, x95, x37, x57, x120, x142]⟩, ⟨4244438268, 2145, [x114, x73, x95, x37, x57, x120, x142]⟩, ⟨3422604288, 2210, [x66, x73, x120, x37, x57, x95, x142]⟩, ⟨4291624908, 2146, [x134, x73, x120, x37, x57, x95, x142]⟩, ⟨3435921408, 2210, [x69, x73, x142, x37, x57, x95, x120]⟩, ⟨4294954188, 2146, [x152, x73, x142, x37, x57, x95, x120]⟩, ⟨4026593280, 2272, [x88, x95, x120, x37, x57, x73, x142]⟩, ⟨4293984240, 2273, [x139, x95, x120, x37, x57, x73, x142]⟩, ⟨4042260480, 2272, [x91, x95, x142, x37, x57, x73, x120]⟩, ⟨4294963440, 2273, [x155, x95, x142, x37, x57, x73, x120]⟩, ⟨4278190080, 2274, [x116, x120, x142, x37, x57, x73, x95]⟩, ⟨4294967040, 2274, [x158, x120, x142, x37, x57, x73, x95]⟩]
lemma c4294967295p21Data : b4294967295p21.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p21 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p0 : ((c4294967295p21.drop 0).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p1 : ((c4294967295p21.drop 1).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p2 : ((c4294967295p21.drop 3).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p3 : ((c4294967295p21.drop 5).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p4 : ((c4294967295p21.drop 7).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p5 : ((c4294967295p21.drop 8).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p6 : ((c4294967295p21.drop 9).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p7 : ((c4294967295p21.drop 10).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p8 : ((c4294967295p21.drop 12).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p9 : ((c4294967295p21.drop 13).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p10 : ((c4294967295p21.drop 14).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p11 : ((c4294967295p21.drop 16).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p12 : ((c4294967295p21.drop 18).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p13 : ((c4294967295p21.drop 20).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p14 : ((c4294967295p21.drop 22).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p15 : ((c4294967295p21.drop 24).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p16 : ((c4294967295p21.drop 25).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p17 : ((c4294967295p21.drop 26).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p18 : ((c4294967295p21.drop 27).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p19 : ((c4294967295p21.drop 28).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p20 : ((c4294967295p21.drop 29).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p21 : ((c4294967295p21.drop 31).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p22 : ((c4294967295p21.drop 34).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p23 : ((c4294967295p21.drop 36).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p24 : ((c4294967295p21.drop 38).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p25 : ((c4294967295p21.drop 41).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p26 : ((c4294967295p21.drop 42).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21p27 : ((c4294967295p21.drop 43).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21tail : (c4294967295p21.drop 44).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p21 : c4294967295p21.all fc4294967295 = true := by
  apply all_first _ _ 1 sh4294967295p21p0
  apply all_next _ _ 1 2 sh4294967295p21p1
  apply all_next _ _ 3 2 sh4294967295p21p2
  apply all_next _ _ 5 2 sh4294967295p21p3
  apply all_next _ _ 7 1 sh4294967295p21p4
  apply all_next _ _ 8 1 sh4294967295p21p5
  apply all_next _ _ 9 1 sh4294967295p21p6
  apply all_next _ _ 10 2 sh4294967295p21p7
  apply all_next _ _ 12 1 sh4294967295p21p8
  apply all_next _ _ 13 1 sh4294967295p21p9
  apply all_next _ _ 14 2 sh4294967295p21p10
  apply all_next _ _ 16 2 sh4294967295p21p11
  apply all_next _ _ 18 2 sh4294967295p21p12
  apply all_next _ _ 20 2 sh4294967295p21p13
  apply all_next _ _ 22 2 sh4294967295p21p14
  apply all_next _ _ 24 1 sh4294967295p21p15
  apply all_next _ _ 25 1 sh4294967295p21p16
  apply all_next _ _ 26 1 sh4294967295p21p17
  apply all_next _ _ 27 1 sh4294967295p21p18
  apply all_next _ _ 28 1 sh4294967295p21p19
  apply all_next _ _ 29 2 sh4294967295p21p20
  apply all_next _ _ 31 3 sh4294967295p21p21
  apply all_next _ _ 34 2 sh4294967295p21p22
  apply all_next _ _ 36 2 sh4294967295p21p23
  apply all_next _ _ 38 3 sh4294967295p21p24
  apply all_next _ _ 41 1 sh4294967295p21p25
  apply all_next _ _ 42 1 sh4294967295p21p26
  apply all_next _ _ 43 1 sh4294967295p21p27
  exact sh4294967295p21tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p21 : b4294967295p21.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p21 (by decide +kernel) (by rw [c4294967295p21Data]; exact sh4294967295p21)
def b4294967295p22 := (rb4294967295.drop 22).take 1
def c4294967295p22 : List St := [⟨572662306, 2082, [x26, x30, x57, x95, x120, x142]⟩, ⟨3149642683, 2146, [x60, x30, x57, x95, x120, x142]⟩, ⟨808464432, 2080, [x27, x30, x95, x57, x120, x142]⟩, ⟨4092851187, 2145, [x98, x30, x95, x57, x120, x142]⟩, ⟨855651072, 2082, [x28, x30, x120, x57, x95, x142]⟩, ⟨4281597747, 2146, [x122, x30, x120, x57, x95, x142]⟩, ⟨858980352, 2082, [x29, x30, x142, x57, x95, x120]⟩, ⟨4294914867, 2146, [x144, x30, x142, x57, x95, x120]⟩, ⟨2694881440, 2208, [x47, x57, x95, x30, x120, x142]⟩, ⟨4210752250, 2209, [x107, x57, x95, x30, x120, x142]⟩, ⟨2852170240, 2210, [x50, x57, x120, x30, x95, x142]⟩, ⟨4289396650, 2210, [x129, x57, x120, x30, x95, x142]⟩, ⟨2863267840, 2210, [x53, x57, x142, x30, x95, x120]⟩, ⟨4294945450, 2210, [x149, x57, x142, x30, x95, x120]⟩, ⟨4026593280, 2208, [x88, x95, x120, x30, x57, x142]⟩, ⟨4293984240, 2209, [x139, x95, x120, x30, x57, x142]⟩, ⟨4042260480, 2208, [x91, x95, x142, x30, x57, x120]⟩, ⟨4294963440, 2209, [x155, x95, x142, x30, x57, x120]⟩, ⟨4278190080, 2210, [x116, x120, x142, x30, x57, x95]⟩, ⟨4294967040, 2210, [x158, x120, x142, x30, x57, x95]⟩, ⟨3435973836, 2146, [x73, x57, x95, x120, x142]⟩, ⟨3435973836, 2082, [x73, x30, x57, x95, x120, x142]⟩, ⟨1431655765, 2210, [x37, x30, x95, x120, x142]⟩, ⟨1431655765, 2210, [x37, x57, x30, x95, x120, x142]⟩]
lemma c4294967295p22Data : b4294967295p22.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p22 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p22p0 : ((c4294967295p22.drop 0).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p22p1 : ((c4294967295p22.drop 2).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p22p2 : ((c4294967295p22.drop 4).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p22p3 : ((c4294967295p22.drop 5).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p22p4 : ((c4294967295p22.drop 7).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p22p5 : ((c4294967295p22.drop 8).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p22p6 : ((c4294967295p22.drop 10).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p22p7 : ((c4294967295p22.drop 11).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p22p8 : ((c4294967295p22.drop 12).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p22p9 : ((c4294967295p22.drop 13).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p22p10 : ((c4294967295p22.drop 15).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p22p11 : ((c4294967295p22.drop 17).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p22p12 : ((c4294967295p22.drop 18).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p22p13 : ((c4294967295p22.drop 19).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p22p14 : ((c4294967295p22.drop 21).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p22p15 : ((c4294967295p22.drop 22).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p22p16 : ((c4294967295p22.drop 23).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p22tail : (c4294967295p22.drop 24).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p22 : c4294967295p22.all fc4294967295 = true := by
  apply all_first _ _ 2 sh4294967295p22p0
  apply all_next _ _ 2 2 sh4294967295p22p1
  apply all_next _ _ 4 1 sh4294967295p22p2
  apply all_next _ _ 5 2 sh4294967295p22p3
  apply all_next _ _ 7 1 sh4294967295p22p4
  apply all_next _ _ 8 2 sh4294967295p22p5
  apply all_next _ _ 10 1 sh4294967295p22p6
  apply all_next _ _ 11 1 sh4294967295p22p7
  apply all_next _ _ 12 1 sh4294967295p22p8
  apply all_next _ _ 13 2 sh4294967295p22p9
  apply all_next _ _ 15 2 sh4294967295p22p10
  apply all_next _ _ 17 1 sh4294967295p22p11
  apply all_next _ _ 18 1 sh4294967295p22p12
  apply all_next _ _ 19 2 sh4294967295p22p13
  apply all_next _ _ 21 1 sh4294967295p22p14
  apply all_next _ _ 22 1 sh4294967295p22p15
  apply all_next _ _ 23 1 sh4294967295p22p16
  exact sh4294967295p22tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p22 : b4294967295p22.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p22 (by decide +kernel) (by rw [c4294967295p22Data]; exact sh4294967295p22)
def b4294967295p23 := (rb4294967295.drop 23).take 1
def c4294967295p23 : List St := [⟨572662306, 2082, [x26, x57, x73, x95, x120, x142]⟩, ⟨3149642683, 2146, [x60, x57, x73, x95, x120, x142]⟩, ⟨3149642683, 2082, [x60, x30, x57, x73, x95, x120, x142]⟩, ⟨808464432, 2080, [x27, x95, x73, x57, x120, x142]⟩, ⟨4092851187, 2145, [x98, x95, x73, x57, x120, x142]⟩, ⟨4092851187, 2081, [x98, x30, x95, x73, x57, x120, x142]⟩, ⟨855651072, 2082, [x28, x120, x73, x57, x95, x142]⟩, ⟨4281597747, 2146, [x122, x120, x73, x57, x95, x142]⟩, ⟨4281597747, 2082, [x122, x30, x120, x73, x57, x95, x142]⟩, ⟨858980352, 2082, [x29, x142, x73, x57, x95, x120]⟩, ⟨4294914867, 2146, [x144, x142, x73, x57, x95, x120]⟩, ⟨4294914867, 2082, [x144, x30, x142, x73, x57, x95, x120]⟩, ⟨2290649224, 2146, [x44, x57, x30, x95, x120, x142]⟩, ⟨2290649224, 2082, [x44, x73, x57, x30, x95, x120, x142]⟩, ⟨4008636142, 2082, [x86, x57, x30, x95, x120, x142]⟩, ⟨3233857728, 2144, [x63, x95, x30, x57, x120, x142]⟩, ⟨3233857728, 2080, [x63, x73, x95, x30, x57, x120, x142]⟩, ⟨4244438268, 2081, [x114, x95, x30, x57, x120, x142]⟩, ⟨3422604288, 2146, [x66, x120, x30, x57, x95, x142]⟩, ⟨3422604288, 2082, [x66, x73, x120, x30, x57, x95, x142]⟩, ⟨4291624908, 2082, [x134, x120, x30, x57, x95, x142]⟩, ⟨3435921408, 2146, [x69, x142, x30, x57, x95, x120]⟩, ⟨3435921408, 2082, [x69, x73, x142, x30, x57, x95, x120]⟩, ⟨4294954188, 2082, [x152, x142, x30, x57, x95, x120]⟩, ⟨2694881440, 2144, [x47, x57, x95, x30, x73, x120, x142]⟩, ⟨4210752250, 2145, [x107, x57, x95, x30, x73, x120, x142]⟩, ⟨2852170240, 2146, [x50, x57, x120, x30, x73, x95, x142]⟩, ⟨4289396650, 2146, [x129, x57, x120, x30, x73, x95, x142]⟩, ⟨2863267840, 2146, [x53, x57, x142, x30, x73, x95, x120]⟩, ⟨4294945450, 2146, [x149, x57, x142, x30, x73, x95, x120]⟩, ⟨4026593280, 2144, [x88, x95, x120, x30, x73, x57, x142]⟩, ⟨4293984240, 2145, [x139, x95, x120, x30, x73, x57, x142]⟩, ⟨4042260480, 2144, [x91, x95, x142, x30, x73, x57, x120]⟩, ⟨4294963440, 2145, [x155, x95, x142, x30, x73, x57, x120]⟩, ⟨4278190080, 2146, [x116, x120, x142, x30, x73, x57, x95]⟩, ⟨4294967040, 2146, [x158, x120, x142, x30, x73, x57, x95]⟩, ⟨1431655765, 2146, [x37, x30, x73, x95, x120, x142]⟩, ⟨1431655765, 2146, [x37, x57, x30, x73, x95, x120, x142]⟩]
lemma c4294967295p23Data : b4294967295p23.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p23 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p23p0 : ((c4294967295p23.drop 0).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p23p1 : ((c4294967295p23.drop 2).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p23p2 : ((c4294967295p23.drop 4).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p23p3 : ((c4294967295p23.drop 6).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p23p4 : ((c4294967295p23.drop 8).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p23p5 : ((c4294967295p23.drop 10).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p23p6 : ((c4294967295p23.drop 11).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p23p7 : ((c4294967295p23.drop 13).take 4).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p23p8 : ((c4294967295p23.drop 17).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p23p9 : ((c4294967295p23.drop 20).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p23p10 : ((c4294967295p23.drop 21).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p23p11 : ((c4294967295p23.drop 22).take 4).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p23p12 : ((c4294967295p23.drop 26).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p23p13 : ((c4294967295p23.drop 27).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p23p14 : ((c4294967295p23.drop 28).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p23p15 : ((c4294967295p23.drop 29).take 4).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p23p16 : ((c4294967295p23.drop 33).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p23p17 : ((c4294967295p23.drop 34).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p23p18 : ((c4294967295p23.drop 35).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p23p19 : ((c4294967295p23.drop 36).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p23p20 : ((c4294967295p23.drop 37).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p23tail : (c4294967295p23.drop 38).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p23 : c4294967295p23.all fc4294967295 = true := by
  apply all_first _ _ 2 sh4294967295p23p0
  apply all_next _ _ 2 2 sh4294967295p23p1
  apply all_next _ _ 4 2 sh4294967295p23p2
  apply all_next _ _ 6 2 sh4294967295p23p3
  apply all_next _ _ 8 2 sh4294967295p23p4
  apply all_next _ _ 10 1 sh4294967295p23p5
  apply all_next _ _ 11 2 sh4294967295p23p6
  apply all_next _ _ 13 4 sh4294967295p23p7
  apply all_next _ _ 17 3 sh4294967295p23p8
  apply all_next _ _ 20 1 sh4294967295p23p9
  apply all_next _ _ 21 1 sh4294967295p23p10
  apply all_next _ _ 22 4 sh4294967295p23p11
  apply all_next _ _ 26 1 sh4294967295p23p12
  apply all_next _ _ 27 1 sh4294967295p23p13
  apply all_next _ _ 28 1 sh4294967295p23p14
  apply all_next _ _ 29 4 sh4294967295p23p15
  apply all_next _ _ 33 1 sh4294967295p23p16
  apply all_next _ _ 34 1 sh4294967295p23p17
  apply all_next _ _ 35 1 sh4294967295p23p18
  apply all_next _ _ 36 1 sh4294967295p23p19
  apply all_next _ _ 37 1 sh4294967295p23p20
  exact sh4294967295p23tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p23 : b4294967295p23.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p23 (by decide +kernel) (by rw [c4294967295p23Data]; exact sh4294967295p23)
def b4294967295p24 := (rb4294967295.drop 24).take 1
def c4294967295p24 : List St := [⟨168430090, 2272, [x20, x24, x57, x73, x120, x142]⟩, ⟨202116108, 2208, [x21, x24, x73, x57, x120, x142]⟩, ⟨251662080, 2272, [x22, x24, x120, x57, x73, x142]⟩, ⟨252641280, 2272, [x23, x24, x142, x57, x73, x120]⟩, ⟨2290649224, 2209, [x44, x57, x73, x24, x120, x142]⟩, ⟨4008636142, 2145, [x86, x57, x73, x24, x120, x142]⟩, ⟨2852170240, 2273, [x50, x57, x120, x24, x73, x142]⟩, ⟨4289396650, 2273, [x129, x57, x120, x24, x73, x142]⟩, ⟨2863267840, 2273, [x53, x57, x142, x24, x73, x120]⟩, ⟨4294945450, 2273, [x149, x57, x142, x24, x73, x120]⟩, ⟨3422604288, 2209, [x66, x73, x120, x24, x57, x142]⟩, ⟨4291624908, 2145, [x134, x73, x120, x24, x57, x142]⟩, ⟨3435921408, 2209, [x69, x73, x142, x24, x57, x120]⟩, ⟨4294954188, 2145, [x152, x73, x142, x24, x57, x120]⟩, ⟨4278190080, 2273, [x116, x120, x142, x24, x57, x73]⟩, ⟨4294967040, 2273, [x158, x120, x142, x24, x57, x73]⟩, ⟨4042322160, 2272, [x95, x57, x73, x120, x142]⟩, ⟨1431655765, 2273, [x37, x24, x73, x120, x142]⟩, ⟨1431655765, 2273, [x37, x57, x24, x73, x120, x142]⟩, ⟨858993459, 2209, [x30, x24, x57, x120, x142]⟩, ⟨858993459, 2145, [x30, x73, x24, x57, x120, x142]⟩]
lemma c4294967295p24Data : b4294967295p24.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p24 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p24p0 : ((c4294967295p24.drop 0).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p24p1 : ((c4294967295p24.drop 1).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p24p2 : ((c4294967295p24.drop 2).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p24p3 : ((c4294967295p24.drop 3).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p24p4 : ((c4294967295p24.drop 4).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p24p5 : ((c4294967295p24.drop 5).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p24p6 : ((c4294967295p24.drop 6).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p24p7 : ((c4294967295p24.drop 7).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p24p8 : ((c4294967295p24.drop 8).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p24p9 : ((c4294967295p24.drop 9).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p24p10 : ((c4294967295p24.drop 11).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p24p11 : ((c4294967295p24.drop 12).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p24p12 : ((c4294967295p24.drop 14).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p24p13 : ((c4294967295p24.drop 15).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p24p14 : ((c4294967295p24.drop 17).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p24p15 : ((c4294967295p24.drop 18).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p24p16 : ((c4294967295p24.drop 19).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p24p17 : ((c4294967295p24.drop 20).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p24tail : (c4294967295p24.drop 21).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p24 : c4294967295p24.all fc4294967295 = true := by
  apply all_first _ _ 1 sh4294967295p24p0
  apply all_next _ _ 1 1 sh4294967295p24p1
  apply all_next _ _ 2 1 sh4294967295p24p2
  apply all_next _ _ 3 1 sh4294967295p24p3
  apply all_next _ _ 4 1 sh4294967295p24p4
  apply all_next _ _ 5 1 sh4294967295p24p5
  apply all_next _ _ 6 1 sh4294967295p24p6
  apply all_next _ _ 7 1 sh4294967295p24p7
  apply all_next _ _ 8 1 sh4294967295p24p8
  apply all_next _ _ 9 2 sh4294967295p24p9
  apply all_next _ _ 11 1 sh4294967295p24p10
  apply all_next _ _ 12 2 sh4294967295p24p11
  apply all_next _ _ 14 1 sh4294967295p24p12
  apply all_next _ _ 15 2 sh4294967295p24p13
  apply all_next _ _ 17 1 sh4294967295p24p14
  apply all_next _ _ 18 1 sh4294967295p24p15
  apply all_next _ _ 19 1 sh4294967295p24p16
  apply all_next _ _ 20 1 sh4294967295p24p17
  exact sh4294967295p24tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p24 : b4294967295p24.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p24 (by decide +kernel) (by rw [c4294967295p24Data]; exact sh4294967295p24)
def b4294967295p25 := (rb4294967295.drop 25).take 1
def c4294967295p25 : List St := [⟨168430090, 2272, [x20, x57, x95, x73, x120, x142]⟩, ⟨202116108, 2208, [x21, x73, x95, x57, x120, x142]⟩, ⟨251662080, 2272, [x22, x120, x95, x57, x73, x142]⟩, ⟨252641280, 2272, [x23, x142, x95, x57, x73, x120]⟩, ⟨4210752250, 2272, [x107, x57, x24, x73, x120, x142]⟩, ⟨4244438268, 2144, [x114, x73, x24, x57, x120, x142]⟩, ⟨4293984240, 2272, [x139, x120, x24, x57, x73, x142]⟩, ⟨4294963440, 2272, [x155, x142, x24, x57, x73, x120]⟩, ⟨2290649224, 2208, [x44, x57, x73, x24, x95, x120, x142]⟩, ⟨4008636142, 2144, [x86, x57, x73, x24, x95, x120, x142]⟩, ⟨2852170240, 2272, [x50, x57, x120, x24, x95, x73, x142]⟩, ⟨4289396650, 2272, [x129, x57, x120, x24, x95, x73, x142]⟩, ⟨2863267840, 2272, [x53, x57, x142, x24, x95, x73, x120]⟩, ⟨4294945450, 2272, [x149, x57, x142, x24, x95, x73, x120]⟩, ⟨3422604288, 2208, [x66, x73, x120, x24, x95, x57, x142]⟩, ⟨4291624908, 2144, [x134, x73, x120, x24, x95, x57, x142]⟩, ⟨3435921408, 2208, [x69, x73, x142, x24, x95, x57, x120]⟩, ⟨4294954188, 2144, [x152, x73, x142, x24, x95, x57, x120]⟩, ⟨4278190080, 2272, [x116, x120, x142, x24, x95, x57, x73]⟩, ⟨4294967040, 2272, [x158, x120, x142, x24, x95, x57, x73]⟩, ⟨1431655765, 2272, [x37, x24, x95, x73, x120, x142]⟩, ⟨1431655765, 2272, [x37, x57, x24, x95, x73, x120, x142]⟩, ⟨858993459, 2208, [x30, x24, x95, x57, x120, x142]⟩, ⟨858993459, 2144, [x30, x73, x24, x95, x57, x120, x142]⟩]
lemma c4294967295p25Data : b4294967295p25.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p25 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p25p0 : ((c4294967295p25.drop 0).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p25p1 : ((c4294967295p25.drop 1).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p25p2 : ((c4294967295p25.drop 2).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p25p3 : ((c4294967295p25.drop 3).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p25p4 : ((c4294967295p25.drop 4).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p25p5 : ((c4294967295p25.drop 6).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p25p6 : ((c4294967295p25.drop 8).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p25p7 : ((c4294967295p25.drop 11).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p25p8 : ((c4294967295p25.drop 14).take 4).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p25p9 : ((c4294967295p25.drop 18).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p25p10 : ((c4294967295p25.drop 21).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p25tail : (c4294967295p25.drop 24).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p25 : c4294967295p25.all fc4294967295 = true := by
  apply all_first _ _ 1 sh4294967295p25p0
  apply all_next _ _ 1 1 sh4294967295p25p1
  apply all_next _ _ 2 1 sh4294967295p25p2
  apply all_next _ _ 3 1 sh4294967295p25p3
  apply all_next _ _ 4 2 sh4294967295p25p4
  apply all_next _ _ 6 2 sh4294967295p25p5
  apply all_next _ _ 8 3 sh4294967295p25p6
  apply all_next _ _ 11 3 sh4294967295p25p7
  apply all_next _ _ 14 4 sh4294967295p25p8
  apply all_next _ _ 18 3 sh4294967295p25p9
  apply all_next _ _ 21 3 sh4294967295p25p10
  exact sh4294967295p25tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p25 : b4294967295p25.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p25 (by decide +kernel) (by rw [c4294967295p25Data]; exact sh4294967295p25)
def b4294967295p26 := (rb4294967295.drop 26).take 1
def c4294967295p26 : List St := [⟨11141290, 2274, [x12, x16, x57, x73, x95, x142]⟩, ⟨2868882175, 2274, [x59, x16, x57, x73, x95, x142]⟩, ⟨13369548, 2210, [x13, x16, x73, x57, x95, x142]⟩, ⟨3439316223, 2146, [x75, x16, x73, x57, x95, x142]⟩, ⟨15728880, 2272, [x14, x16, x95, x57, x73, x142]⟩, ⟨4043305215, 2273, [x97, x16, x95, x57, x73, x142]⟩, ⟨16711680, 2274, [x15, x16, x142, x57, x73, x95]⟩, ⟨4294902015, 2274, [x143, x16, x142, x57, x73, x95]⟩, ⟨2290649224, 2210, [x44, x57, x73, x16, x95, x142]⟩, ⟨4008636142, 2146, [x86, x57, x73, x16, x95, x142]⟩, ⟨2694881440, 2272, [x47, x57, x95, x16, x73, x142]⟩, ⟨4210752250, 2273, [x107, x57, x95, x16, x73, x142]⟩, ⟨2863267840, 2274, [x53, x57, x142, x16, x73, x95]⟩, ⟨4294945450, 2274, [x149, x57, x142, x16, x73, x95]⟩, ⟨3233857728, 2208, [x63, x73, x95, x16, x57, x142]⟩, ⟨4244438268, 2145, [x114, x73, x95, x16, x57, x142]⟩, ⟨3435921408, 2210, [x69, x73, x142, x16, x57, x95]⟩, ⟨4294954188, 2146, [x152, x73, x142, x16, x57, x95]⟩, ⟨4042260480, 2272, [x91, x95, x142, x16, x57, x73]⟩, ⟨4294963440, 2273, [x155, x95, x142, x16, x57, x73]⟩, ⟨4278255360, 2274, [x120, x57, x73, x95, x142]⟩, ⟨4278255360, 2274, [x120, x16, x57, x73, x95, x142]⟩, ⟨1431655765, 2274, [x37, x16, x73, x95, x142]⟩, ⟨1431655765, 2274, [x37, x57, x16, x73, x95, x142]⟩, ⟨858993459, 2210, [x30, x16, x57, x95, x142]⟩, ⟨858993459, 2146, [x30, x73, x16, x57, x95, x142]⟩, ⟨252645135, 2273, [x24, x16, x57, x73, x142]⟩, ⟨252645135, 2272, [x24, x95, x16, x57, x73, x142]⟩]
lemma c4294967295p26Data : b4294967295p26.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p26 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p26p0 : ((c4294967295p26.drop 0).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p26p1 : ((c4294967295p26.drop 1).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p26p2 : ((c4294967295p26.drop 2).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p26p3 : ((c4294967295p26.drop 3).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p26p4 : ((c4294967295p26.drop 5).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p26p5 : ((c4294967295p26.drop 6).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p26p6 : ((c4294967295p26.drop 7).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p26p7 : ((c4294967295p26.drop 9).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p26p8 : ((c4294967295p26.drop 11).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p26p9 : ((c4294967295p26.drop 12).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p26p10 : ((c4294967295p26.drop 13).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p26p11 : ((c4294967295p26.drop 16).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p26p12 : ((c4294967295p26.drop 19).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p26p13 : ((c4294967295p26.drop 20).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p26p14 : ((c4294967295p26.drop 21).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p26p15 : ((c4294967295p26.drop 22).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p26p16 : ((c4294967295p26.drop 23).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p26p17 : ((c4294967295p26.drop 24).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p26p18 : ((c4294967295p26.drop 25).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p26p19 : ((c4294967295p26.drop 26).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p26p20 : ((c4294967295p26.drop 27).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p26tail : (c4294967295p26.drop 28).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p26 : c4294967295p26.all fc4294967295 = true := by
  apply all_first _ _ 1 sh4294967295p26p0
  apply all_next _ _ 1 1 sh4294967295p26p1
  apply all_next _ _ 2 1 sh4294967295p26p2
  apply all_next _ _ 3 2 sh4294967295p26p3
  apply all_next _ _ 5 1 sh4294967295p26p4
  apply all_next _ _ 6 1 sh4294967295p26p5
  apply all_next _ _ 7 2 sh4294967295p26p6
  apply all_next _ _ 9 2 sh4294967295p26p7
  apply all_next _ _ 11 1 sh4294967295p26p8
  apply all_next _ _ 12 1 sh4294967295p26p9
  apply all_next _ _ 13 3 sh4294967295p26p10
  apply all_next _ _ 16 3 sh4294967295p26p11
  apply all_next _ _ 19 1 sh4294967295p26p12
  apply all_next _ _ 20 1 sh4294967295p26p13
  apply all_next _ _ 21 1 sh4294967295p26p14
  apply all_next _ _ 22 1 sh4294967295p26p15
  apply all_next _ _ 23 1 sh4294967295p26p16
  apply all_next _ _ 24 1 sh4294967295p26p17
  apply all_next _ _ 25 1 sh4294967295p26p18
  apply all_next _ _ 26 1 sh4294967295p26p19
  apply all_next _ _ 27 1 sh4294967295p26p20
  exact sh4294967295p26tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p26 : b4294967295p26.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p26 (by decide +kernel) (by rw [c4294967295p26Data]; exact sh4294967295p26)
def b4294967295p27 := (rb4294967295.drop 27).take 1
def c4294967295p27 : List St := [⟨11141290, 2274, [x12, x57, x120, x73, x95, x142]⟩, ⟨11141290, 2274, [x12, x16, x57, x120, x73, x95, x142]⟩, ⟨2868882175, 2274, [x59, x57, x120, x73, x95, x142]⟩, ⟨2868882175, 2274, [x59, x16, x57, x120, x73, x95, x142]⟩, ⟨13369548, 2210, [x13, x73, x120, x57, x95, x142]⟩, ⟨13369548, 2210, [x13, x16, x73, x120, x57, x95, x142]⟩, ⟨3439316223, 2146, [x75, x73, x120, x57, x95, x142]⟩, ⟨3439316223, 2146, [x75, x16, x73, x120, x57, x95, x142]⟩, ⟨15728880, 2272, [x14, x95, x120, x57, x73, x142]⟩, ⟨15728880, 2272, [x14, x16, x95, x120, x57, x73, x142]⟩, ⟨4043305215, 2273, [x97, x95, x120, x57, x73, x142]⟩, ⟨4043305215, 2273, [x97, x16, x95, x120, x57, x73, x142]⟩, ⟨16711680, 2274, [x15, x142, x120, x57, x73, x95]⟩, ⟨16711680, 2274, [x15, x16, x142, x120, x57, x73, x95]⟩, ⟨4294902015, 2274, [x143, x142, x120, x57, x73, x95]⟩, ⟨4294902015, 2274, [x143, x16, x142, x120, x57, x73, x95]⟩, ⟨2852170240, 2274, [x50, x57, x16, x73, x95, x142]⟩, ⟨2852170240, 2274, [x50, x120, x57, x16, x73, x95, x142]⟩, ⟨4289396650, 2274, [x129, x57, x16, x73, x95, x142]⟩, ⟨4289396650, 2274, [x129, x120, x57, x16, x73, x95, x142]⟩, ⟨3422604288, 2210, [x66, x73, x16, x57, x95, x142]⟩, ⟨3422604288, 2210, [x66, x120, x73, x16, x57, x95, x142]⟩, ⟨4291624908, 2146, [x134, x73, x16, x57, x95, x142]⟩, ⟨4291624908, 2146, [x134, x120, x73, x16, x57, x95, x142]⟩, ⟨4026593280, 2272, [x88, x95, x16, x57, x73, x142]⟩, ⟨4026593280, 2272, [x88, x120, x95, x16, x57, x73, x142]⟩, ⟨4293984240, 2273, [x139, x95, x16, x57, x73, x142]⟩, ⟨4293984240, 2273, [x139, x120, x95, x16, x57, x73, x142]⟩, ⟨4278190080, 2274, [x116, x142, x16, x57, x73, x95]⟩, ⟨4278190080, 2274, [x116, x120, x142, x16, x57, x73, x95]⟩, ⟨4294967040, 2274, [x158, x142, x16, x57, x73, x95]⟩, ⟨4294967040, 2274, [x158, x120, x142, x16, x57, x73, x95]⟩, ⟨2290649224, 2210, [x44, x57, x73, x16, x120, x95, x142]⟩, ⟨4008636142, 2146, [x86, x57, x73, x16, x120, x95, x142]⟩, ⟨2694881440, 2272, [x47, x57, x95, x16, x120, x73, x142]⟩, ⟨4210752250, 2273, [x107, x57, x95, x16, x120, x73, x142]⟩, ⟨2863267840, 2274, [x53, x57, x142, x16, x120, x73, x95]⟩, ⟨4294945450, 2274, [x149, x57, x142, x16, x120, x73, x95]⟩, ⟨3233857728, 2208, [x63, x73, x95, x16, x120, x57, x142]⟩, ⟨4244438268, 2145, [x114, x73, x95, x16, x120, x57, x142]⟩, ⟨3435921408, 2210, [x69, x73, x142, x16, x120, x57, x95]⟩, ⟨4294954188, 2146, [x152, x73, x142, x16, x120, x57, x95]⟩, ⟨4042260480, 2272, [x91, x95, x142, x16, x120, x57, x73]⟩, ⟨4294963440, 2273, [x155, x95, x142, x16, x120, x57, x73]⟩, ⟨1431655765, 2274, [x37, x16, x120, x73, x95, x142]⟩, ⟨1431655765, 2274, [x37, x57, x16, x120, x73, x95, x142]⟩, ⟨858993459, 2210, [x30, x16, x120, x57, x95, x142]⟩, ⟨858993459, 2146, [x30, x73, x16, x120, x57, x95, x142]⟩, ⟨252645135, 2273, [x24, x16, x120, x57, x73, x142]⟩, ⟨252645135, 2272, [x24, x95, x16, x120, x57, x73, x142]⟩]
lemma c4294967295p27Data : b4294967295p27.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p27 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p0 : ((c4294967295p27.drop 0).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p1 : ((c4294967295p27.drop 1).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p2 : ((c4294967295p27.drop 2).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p3 : ((c4294967295p27.drop 3).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p4 : ((c4294967295p27.drop 4).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p5 : ((c4294967295p27.drop 5).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p6 : ((c4294967295p27.drop 6).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p7 : ((c4294967295p27.drop 8).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p8 : ((c4294967295p27.drop 9).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p9 : ((c4294967295p27.drop 11).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p10 : ((c4294967295p27.drop 12).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p11 : ((c4294967295p27.drop 13).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p12 : ((c4294967295p27.drop 14).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p13 : ((c4294967295p27.drop 16).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p14 : ((c4294967295p27.drop 17).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p15 : ((c4294967295p27.drop 18).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p16 : ((c4294967295p27.drop 19).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p17 : ((c4294967295p27.drop 21).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p18 : ((c4294967295p27.drop 22).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p19 : ((c4294967295p27.drop 23).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p20 : ((c4294967295p27.drop 26).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p21 : ((c4294967295p27.drop 27).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p22 : ((c4294967295p27.drop 28).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p23 : ((c4294967295p27.drop 29).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p24 : ((c4294967295p27.drop 30).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p25 : ((c4294967295p27.drop 32).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p26 : ((c4294967295p27.drop 33).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p27 : ((c4294967295p27.drop 35).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p28 : ((c4294967295p27.drop 36).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p29 : ((c4294967295p27.drop 37).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p30 : ((c4294967295p27.drop 39).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p31 : ((c4294967295p27.drop 40).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p32 : ((c4294967295p27.drop 42).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p33 : ((c4294967295p27.drop 44).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p34 : ((c4294967295p27.drop 45).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p35 : ((c4294967295p27.drop 46).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p36 : ((c4294967295p27.drop 47).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p37 : ((c4294967295p27.drop 48).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27p38 : ((c4294967295p27.drop 49).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27tail : (c4294967295p27.drop 50).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p27 : c4294967295p27.all fc4294967295 = true := by
  apply all_first _ _ 1 sh4294967295p27p0
  apply all_next _ _ 1 1 sh4294967295p27p1
  apply all_next _ _ 2 1 sh4294967295p27p2
  apply all_next _ _ 3 1 sh4294967295p27p3
  apply all_next _ _ 4 1 sh4294967295p27p4
  apply all_next _ _ 5 1 sh4294967295p27p5
  apply all_next _ _ 6 2 sh4294967295p27p6
  apply all_next _ _ 8 1 sh4294967295p27p7
  apply all_next _ _ 9 2 sh4294967295p27p8
  apply all_next _ _ 11 1 sh4294967295p27p9
  apply all_next _ _ 12 1 sh4294967295p27p10
  apply all_next _ _ 13 1 sh4294967295p27p11
  apply all_next _ _ 14 2 sh4294967295p27p12
  apply all_next _ _ 16 1 sh4294967295p27p13
  apply all_next _ _ 17 1 sh4294967295p27p14
  apply all_next _ _ 18 1 sh4294967295p27p15
  apply all_next _ _ 19 2 sh4294967295p27p16
  apply all_next _ _ 21 1 sh4294967295p27p17
  apply all_next _ _ 22 1 sh4294967295p27p18
  apply all_next _ _ 23 3 sh4294967295p27p19
  apply all_next _ _ 26 1 sh4294967295p27p20
  apply all_next _ _ 27 1 sh4294967295p27p21
  apply all_next _ _ 28 1 sh4294967295p27p22
  apply all_next _ _ 29 1 sh4294967295p27p23
  apply all_next _ _ 30 2 sh4294967295p27p24
  apply all_next _ _ 32 1 sh4294967295p27p25
  apply all_next _ _ 33 2 sh4294967295p27p26
  apply all_next _ _ 35 1 sh4294967295p27p27
  apply all_next _ _ 36 1 sh4294967295p27p28
  apply all_next _ _ 37 2 sh4294967295p27p29
  apply all_next _ _ 39 1 sh4294967295p27p30
  apply all_next _ _ 40 2 sh4294967295p27p31
  apply all_next _ _ 42 2 sh4294967295p27p32
  apply all_next _ _ 44 1 sh4294967295p27p33
  apply all_next _ _ 45 1 sh4294967295p27p34
  apply all_next _ _ 46 1 sh4294967295p27p35
  apply all_next _ _ 47 1 sh4294967295p27p36
  apply all_next _ _ 48 1 sh4294967295p27p37
  apply all_next _ _ 49 1 sh4294967295p27p38
  exact sh4294967295p27tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p27 : b4294967295p27.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p27 (by decide +kernel) (by rw [c4294967295p27Data]; exact sh4294967295p27)
def b4294967295p28 := (rb4294967295.drop 28).take 1
def c4294967295p28 : List St := [⟨43690, 2274, [x4, x8, x57, x73, x95, x120]⟩, ⟨2863333375, 2274, [x58, x8, x57, x73, x95, x120]⟩, ⟨52428, 2210, [x5, x8, x73, x57, x95, x120]⟩, ⟨3435986943, 2146, [x74, x8, x73, x57, x95, x120]⟩, ⟨61680, 2272, [x6, x8, x95, x57, x73, x120]⟩, ⟨4042326015, 2273, [x96, x8, x95, x57, x73, x120]⟩, ⟨65280, 2274, [x7, x8, x120, x57, x73, x95]⟩, ⟨4278255615, 2274, [x121, x8, x120, x57, x73, x95]⟩, ⟨2290649224, 2210, [x44, x57, x73, x8, x95, x120]⟩, ⟨4008636142, 2146, [x86, x57, x73, x8, x95, x120]⟩, ⟨2694881440, 2272, [x47, x57, x95, x8, x73, x120]⟩, ⟨4210752250, 2273, [x107, x57, x95, x8, x73, x120]⟩, ⟨2852170240, 2274, [x50, x57, x120, x8, x73, x95]⟩, ⟨4289396650, 2274, [x129, x57, x120, x8, x73, x95]⟩, ⟨3233857728, 2208, [x63, x73, x95, x8, x57, x120]⟩, ⟨4244438268, 2145, [x114, x73, x95, x8, x57, x120]⟩, ⟨3422604288, 2210, [x66, x73, x120, x8, x57, x95]⟩, ⟨4291624908, 2146, [x134, x73, x120, x8, x57, x95]⟩, ⟨4026593280, 2272, [x88, x95, x120, x8, x57, x73]⟩, ⟨4293984240, 2273, [x139, x95, x120, x8, x57, x73]⟩, ⟨4294901760, 2274, [x142, x57, x73, x95, x120]⟩, ⟨4294901760, 2274, [x142, x8, x57, x73, x95, x120]⟩, ⟨1431655765, 2274, [x37, x8, x73, x95, x120]⟩, ⟨1431655765, 2274, [x37, x57, x8, x73, x95, x120]⟩, ⟨858993459, 2210, [x30, x8, x57, x95, x120]⟩, ⟨858993459, 2146, [x30, x73, x8, x57, x95, x120]⟩, ⟨252645135, 2273, [x24, x8, x57, x73, x120]⟩, ⟨252645135, 2272, [x24, x95, x8, x57, x73, x120]⟩, ⟨16711935, 2274, [x16, x8, x57, x73, x95]⟩, ⟨16711935, 2274, [x16, x120, x8, x57, x73, x95]⟩]
lemma c4294967295p28Data : b4294967295p28.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p28 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p0 : ((c4294967295p28.drop 0).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p1 : ((c4294967295p28.drop 1).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p2 : ((c4294967295p28.drop 2).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p3 : ((c4294967295p28.drop 3).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p4 : ((c4294967295p28.drop 5).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p5 : ((c4294967295p28.drop 6).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p6 : ((c4294967295p28.drop 7).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p7 : ((c4294967295p28.drop 8).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p8 : ((c4294967295p28.drop 9).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p9 : ((c4294967295p28.drop 10).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p10 : ((c4294967295p28.drop 12).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p11 : ((c4294967295p28.drop 13).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p12 : ((c4294967295p28.drop 15).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p13 : ((c4294967295p28.drop 16).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p14 : ((c4294967295p28.drop 17).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p15 : ((c4294967295p28.drop 18).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p16 : ((c4294967295p28.drop 20).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p17 : ((c4294967295p28.drop 21).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p18 : ((c4294967295p28.drop 22).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p19 : ((c4294967295p28.drop 23).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p20 : ((c4294967295p28.drop 24).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p21 : ((c4294967295p28.drop 25).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p22 : ((c4294967295p28.drop 26).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p23 : ((c4294967295p28.drop 27).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p24 : ((c4294967295p28.drop 28).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28p25 : ((c4294967295p28.drop 29).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28tail : (c4294967295p28.drop 30).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p28 : c4294967295p28.all fc4294967295 = true := by
  apply all_first _ _ 1 sh4294967295p28p0
  apply all_next _ _ 1 1 sh4294967295p28p1
  apply all_next _ _ 2 1 sh4294967295p28p2
  apply all_next _ _ 3 2 sh4294967295p28p3
  apply all_next _ _ 5 1 sh4294967295p28p4
  apply all_next _ _ 6 1 sh4294967295p28p5
  apply all_next _ _ 7 1 sh4294967295p28p6
  apply all_next _ _ 8 1 sh4294967295p28p7
  apply all_next _ _ 9 1 sh4294967295p28p8
  apply all_next _ _ 10 2 sh4294967295p28p9
  apply all_next _ _ 12 1 sh4294967295p28p10
  apply all_next _ _ 13 2 sh4294967295p28p11
  apply all_next _ _ 15 1 sh4294967295p28p12
  apply all_next _ _ 16 1 sh4294967295p28p13
  apply all_next _ _ 17 1 sh4294967295p28p14
  apply all_next _ _ 18 2 sh4294967295p28p15
  apply all_next _ _ 20 1 sh4294967295p28p16
  apply all_next _ _ 21 1 sh4294967295p28p17
  apply all_next _ _ 22 1 sh4294967295p28p18
  apply all_next _ _ 23 1 sh4294967295p28p19
  apply all_next _ _ 24 1 sh4294967295p28p20
  apply all_next _ _ 25 1 sh4294967295p28p21
  apply all_next _ _ 26 1 sh4294967295p28p22
  apply all_next _ _ 27 1 sh4294967295p28p23
  apply all_next _ _ 28 1 sh4294967295p28p24
  apply all_next _ _ 29 1 sh4294967295p28p25
  exact sh4294967295p28tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p28 : b4294967295p28.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p28 (by decide +kernel) (by rw [c4294967295p28Data]; exact sh4294967295p28)
def b4294967295p29 := (rb4294967295.drop 29).take 1
def c4294967295p29 : List St := [⟨43690, 2274, [x4, x57, x142, x73, x95, x120]⟩, ⟨43690, 2274, [x4, x8, x57, x142, x73, x95, x120]⟩, ⟨2863333375, 2274, [x58, x57, x142, x73, x95, x120]⟩, ⟨2863333375, 2274, [x58, x8, x57, x142, x73, x95, x120]⟩, ⟨52428, 2210, [x5, x73, x142, x57, x95, x120]⟩, ⟨52428, 2210, [x5, x8, x73, x142, x57, x95, x120]⟩, ⟨3435986943, 2146, [x74, x73, x142, x57, x95, x120]⟩, ⟨3435986943, 2146, [x74, x8, x73, x142, x57, x95, x120]⟩, ⟨61680, 2272, [x6, x95, x142, x57, x73, x120]⟩, ⟨61680, 2272, [x6, x8, x95, x142, x57, x73, x120]⟩, ⟨4042326015, 2273, [x96, x95, x142, x57, x73, x120]⟩, ⟨4042326015, 2273, [x96, x8, x95, x142, x57, x73, x120]⟩, ⟨65280, 2274, [x7, x120, x142, x57, x73, x95]⟩, ⟨65280, 2274, [x7, x8, x120, x142, x57, x73, x95]⟩, ⟨4278255615, 2274, [x121, x120, x142, x57, x73, x95]⟩, ⟨4278255615, 2274, [x121, x8, x120, x142, x57, x73, x95]⟩, ⟨2863267840, 2274, [x53, x57, x8, x73, x95, x120]⟩, ⟨2863267840, 2274, [x53, x142, x57, x8, x73, x95, x120]⟩, ⟨4294945450, 2274, [x149, x57, x8, x73, x95, x120]⟩, ⟨4294945450, 2274, [x149, x142, x57, x8, x73, x95, x120]⟩, ⟨3435921408, 2210, [x69, x73, x8, x57, x95, x120]⟩, ⟨3435921408, 2210, [x69, x142, x73, x8, x57, x95, x120]⟩, ⟨4294954188, 2146, [x152, x73, x8, x57, x95, x120]⟩, ⟨4294954188, 2146, [x152, x142, x73, x8, x57, x95, x120]⟩, ⟨4042260480, 2272, [x91, x95, x8, x57, x73, x120]⟩, ⟨4042260480, 2272, [x91, x142, x95, x8, x57, x73, x120]⟩, ⟨4294963440, 2273, [x155, x95, x8, x57, x73, x120]⟩, ⟨4294963440, 2273, [x155, x142, x95, x8, x57, x73, x120]⟩, ⟨4278190080, 2274, [x116, x120, x8, x57, x73, x95]⟩, ⟨4278190080, 2274, [x116, x142, x120, x8, x57, x73, x95]⟩, ⟨4294967040, 2274, [x158, x120, x8, x57, x73, x95]⟩, ⟨4294967040, 2274, [x158, x142, x120, x8, x57, x73, x95]⟩, ⟨2290649224, 2210, [x44, x57, x73, x8, x142, x95, x120]⟩, ⟨4008636142, 2146, [x86, x57, x73, x8, x142, x95, x120]⟩, ⟨2694881440, 2272, [x47, x57, x95, x8, x142, x73, x120]⟩, ⟨4210752250, 2273, [x107, x57, x95, x8, x142, x73, x120]⟩, ⟨2852170240, 2274, [x50, x57, x120, x8, x142, x73, x95]⟩, ⟨4289396650, 2274, [x129, x57, x120, x8, x142, x73, x95]⟩, ⟨3233857728, 2208, [x63, x73, x95, x8, x142, x57, x120]⟩, ⟨4244438268, 2145, [x114, x73, x95, x8, x142, x57, x120]⟩, ⟨3422604288, 2210, [x66, x73, x120, x8, x142, x57, x95]⟩, ⟨4291624908, 2146, [x134, x73, x120, x8, x142, x57, x95]⟩, ⟨4026593280, 2272, [x88, x95, x120, x8, x142, x57, x73]⟩, ⟨4293984240, 2273, [x139, x95, x120, x8, x142, x57, x73]⟩, ⟨1431655765, 2274, [x37, x8, x142, x73, x95, x120]⟩, ⟨1431655765, 2274, [x37, x57, x8, x142, x73, x95, x120]⟩, ⟨858993459, 2210, [x30, x8, x142, x57, x95, x120]⟩, ⟨858993459, 2146, [x30, x73, x8, x142, x57, x95, x120]⟩, ⟨252645135, 2273, [x24, x8, x142, x57, x73, x120]⟩, ⟨252645135, 2272, [x24, x95, x8, x142, x57, x73, x120]⟩, ⟨16711935, 2274, [x16, x8, x142, x57, x73, x95]⟩, ⟨16711935, 2274, [x16, x120, x8, x142, x57, x73, x95]⟩]
lemma c4294967295p29Data : b4294967295p29.flatMap (kidsL 4294967295 0x3fffffffffffffff 2080 9) = c4294967295p29 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p0 : ((c4294967295p29.drop 0).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p1 : ((c4294967295p29.drop 1).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p2 : ((c4294967295p29.drop 2).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p3 : ((c4294967295p29.drop 3).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p4 : ((c4294967295p29.drop 4).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p5 : ((c4294967295p29.drop 5).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p6 : ((c4294967295p29.drop 6).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p7 : ((c4294967295p29.drop 8).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p8 : ((c4294967295p29.drop 9).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p9 : ((c4294967295p29.drop 10).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p10 : ((c4294967295p29.drop 12).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p11 : ((c4294967295p29.drop 13).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p12 : ((c4294967295p29.drop 14).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p13 : ((c4294967295p29.drop 15).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p14 : ((c4294967295p29.drop 16).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p15 : ((c4294967295p29.drop 17).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p16 : ((c4294967295p29.drop 18).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p17 : ((c4294967295p29.drop 20).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p18 : ((c4294967295p29.drop 22).take 3).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p19 : ((c4294967295p29.drop 25).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p20 : ((c4294967295p29.drop 27).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p21 : ((c4294967295p29.drop 28).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p22 : ((c4294967295p29.drop 29).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p23 : ((c4294967295p29.drop 30).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p24 : ((c4294967295p29.drop 31).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p25 : ((c4294967295p29.drop 33).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p26 : ((c4294967295p29.drop 35).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p27 : ((c4294967295p29.drop 36).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p28 : ((c4294967295p29.drop 37).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p29 : ((c4294967295p29.drop 39).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p30 : ((c4294967295p29.drop 41).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p31 : ((c4294967295p29.drop 42).take 2).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p32 : ((c4294967295p29.drop 44).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p33 : ((c4294967295p29.drop 45).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p34 : ((c4294967295p29.drop 46).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p35 : ((c4294967295p29.drop 47).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p36 : ((c4294967295p29.drop 48).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p37 : ((c4294967295p29.drop 49).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p38 : ((c4294967295p29.drop 50).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29p39 : ((c4294967295p29.drop 51).take 1).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29tail : (c4294967295p29.drop 52).all fc4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh4294967295p29 : c4294967295p29.all fc4294967295 = true := by
  apply all_first _ _ 1 sh4294967295p29p0
  apply all_next _ _ 1 1 sh4294967295p29p1
  apply all_next _ _ 2 1 sh4294967295p29p2
  apply all_next _ _ 3 1 sh4294967295p29p3
  apply all_next _ _ 4 1 sh4294967295p29p4
  apply all_next _ _ 5 1 sh4294967295p29p5
  apply all_next _ _ 6 2 sh4294967295p29p6
  apply all_next _ _ 8 1 sh4294967295p29p7
  apply all_next _ _ 9 1 sh4294967295p29p8
  apply all_next _ _ 10 2 sh4294967295p29p9
  apply all_next _ _ 12 1 sh4294967295p29p10
  apply all_next _ _ 13 1 sh4294967295p29p11
  apply all_next _ _ 14 1 sh4294967295p29p12
  apply all_next _ _ 15 1 sh4294967295p29p13
  apply all_next _ _ 16 1 sh4294967295p29p14
  apply all_next _ _ 17 1 sh4294967295p29p15
  apply all_next _ _ 18 2 sh4294967295p29p16
  apply all_next _ _ 20 2 sh4294967295p29p17
  apply all_next _ _ 22 3 sh4294967295p29p18
  apply all_next _ _ 25 2 sh4294967295p29p19
  apply all_next _ _ 27 1 sh4294967295p29p20
  apply all_next _ _ 28 1 sh4294967295p29p21
  apply all_next _ _ 29 1 sh4294967295p29p22
  apply all_next _ _ 30 1 sh4294967295p29p23
  apply all_next _ _ 31 2 sh4294967295p29p24
  apply all_next _ _ 33 2 sh4294967295p29p25
  apply all_next _ _ 35 1 sh4294967295p29p26
  apply all_next _ _ 36 1 sh4294967295p29p27
  apply all_next _ _ 37 2 sh4294967295p29p28
  apply all_next _ _ 39 2 sh4294967295p29p29
  apply all_next _ _ 41 1 sh4294967295p29p30
  apply all_next _ _ 42 2 sh4294967295p29p31
  apply all_next _ _ 44 1 sh4294967295p29p32
  apply all_next _ _ 45 1 sh4294967295p29p33
  apply all_next _ _ 46 1 sh4294967295p29p34
  apply all_next _ _ 47 1 sh4294967295p29p35
  apply all_next _ _ 48 1 sh4294967295p29p36
  apply all_next _ _ 49 1 sh4294967295p29p37
  apply all_next _ _ 50 1 sh4294967295p29p38
  apply all_next _ _ 51 1 sh4294967295p29p39
  exact sh4294967295p29tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295p29 : b4294967295p29.all fb4294967295 = true := expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 7 b4294967295p29 (by decide +kernel) (by rw [c4294967295p29Data]; exact sh4294967295p29)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4294967295tail : (rb4294967295.drop 30).all fb4294967295 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allR4294967295 : rb4294967295.all fb4294967295 = true := by
  apply all_first _ _ 1 h4294967295p0
  apply all_next _ _ 1 1 h4294967295p1
  apply all_next _ _ 2 1 h4294967295p2
  apply all_next _ _ 3 1 h4294967295p3
  apply all_next _ _ 4 1 h4294967295p4
  apply all_next _ _ 5 1 h4294967295p5
  apply all_next _ _ 6 1 h4294967295p6
  apply all_next _ _ 7 1 h4294967295p7
  apply all_next _ _ 8 1 h4294967295p8
  apply all_next _ _ 9 1 h4294967295p9
  apply all_next _ _ 10 1 h4294967295p10
  apply all_next _ _ 11 1 h4294967295p11
  apply all_next _ _ 12 1 h4294967295p12
  apply all_next _ _ 13 1 h4294967295p13
  apply all_next _ _ 14 1 h4294967295p14
  apply all_next _ _ 15 1 h4294967295p15
  apply all_next _ _ 16 1 h4294967295p16
  apply all_next _ _ 17 1 h4294967295p17
  apply all_next _ _ 18 1 h4294967295p18
  apply all_next _ _ 19 1 h4294967295p19
  apply all_next _ _ 20 1 h4294967295p20
  apply all_next _ _ 21 1 h4294967295p21
  apply all_next _ _ 22 1 h4294967295p22
  apply all_next _ _ 23 1 h4294967295p23
  apply all_next _ _ 24 1 h4294967295p24
  apply all_next _ _ 25 1 h4294967295p25
  apply all_next _ _ 26 1 h4294967295p26
  apply all_next _ _ 27 1 h4294967295p27
  apply all_next _ _ 28 1 h4294967295p28
  apply all_next _ _ 29 1 h4294967295p29
  exact h4294967295tail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma main_refute : SubRefute 4294967295 11 := by
  apply prove_submat (M:=4294967295) (target:=2855734847) (ngoal:=1439232448) (m60:=0x3fffffffffffffff) (guard:=2080) (binit:=2339) (K:=11) (lanes:=[(252645135, 8), (3435973836, 7)]) (inpw:=mkInpw 4294967295 2855734847 [(252645135, 8), (3435973836, 7)]) (by decide +kernel) (ball_cons sub252645135 (ball_cons sub3435973836 ball_nil))
  exact expand_refute 4294967295 2855734847 1439232448 0x3fffffffffffffff 2080 8 ra4294967295 (by decide +kernel) (by rw [rb4294967295Data]; exact allR4294967295)
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11)
    (hrep : ∀ p : Fin 5 → Bool, C.eval (List.ofFn p) = f p) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 5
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
    apply List.map_congr_left; intro p _; exact hrep p
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 5 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

theorem lower : ∀ t : ℕ, HasCircuitSize 5 f t → 12 ≤ t := by
  rintro t ⟨C,hfan,hs,he⟩
  by_contra ht
  exact refute_core C hfan (by omega) he
end CircP
end PEqualNP.Outside.V_meta_127671__k13.Minor

namespace PEqualNP.Outside.V_meta_127671__k13.Wires
open PEqualNP.CircuitLowerBounds

/-- Run gates on a wire list: the fold inside `Circuit.wires`. -/
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

end PEqualNP.Outside.V_meta_127671__k13.Wires

namespace PEqualNP.Outside.V_meta_127671__k13.GateElimination

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.V_meta_127671__k13.Wires

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hdep : ∀ i : Fin n, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : n ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : ∀ i : Fin n, i ∈ S := by
    intro i
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hcard : S.card = n := by
    rw [Finset.eq_univ_of_forall hall]; simp
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS, hcard] at hc
  omega

end PEqualNP.Outside.V_meta_127671__k13.GateElimination

namespace PEqualNP.Outside.V_meta_127671__k13.GateElimination

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.V_meta_127671__k13.Wires

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

inductive Stat : Type
  | const (c : Bool)
  | wire (j : ℕ)

def Stat.val (w : List Bool) : Stat → Bool
  | Stat.const c => c
  | Stat.wire j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Stat.const _ => True
  | Stat.wire j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | Stat.const c :: _ => (none, Stat.const (!c))
  | Stat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c && d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const false)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c || d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Stat.const false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Stat.const c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
        omega
      omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Stat.const _, _ => trivial
  | Stat.wire _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _, _ => rfl
  | Stat.wire _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Stat.wire i) ++ [Stat.const b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => Stat.wire i)).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Stat.const false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    have hlen : acc.2.length ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Stat.const false) = Stat.const b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

end PEqualNP.Outside.V_meta_127671__k13.GateElimination

namespace PEqualNP.Outside.V_meta_127671__k13.GateRelabel

open PEqualNP.Outside.V_meta_127671__k13.GateElimination

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end PEqualNP.Outside.V_meta_127671__k13.GateRelabel

namespace PEqualNP.Outside.V_meta_127671__k13

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def problem (x : Fin 6 → Bool) : Bool := (12265459263370366527 : Nat).testBit (tableIndex x)
def wireOrder : Fin 6 → Fin 6 := ![0, 1, 2, 3, 5, 4]
def reordered (x : Fin 6 → Bool) : Bool := problem (x ∘ wireOrder)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cofactor_correct : ∀ y : Fin 5 → Bool, reordered (Fin.snoc y false) = Minor.f y := by decide +kernel

theorem fixed_input_matters : ∃ x : Fin 6 → Bool, reordered (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ reordered x := by
  exact ⟨![true, true, false, false, false, false], by decide +kernel⟩

theorem cofactor_nonconstant : ∃ y y' : Fin 5 → Bool, reordered (Fin.snoc y false) ≠ reordered (Fin.snoc y' false) := by
  exact ⟨![false, true, true, false, false], ![false, false, false, false, false], by decide +kernel⟩

theorem lower (t : Nat) (h : HasCircuitSize 6 problem t) : 13 ≤ t := by
  by_contra short
  obtain ⟨C, legal, size, correct⟩ := GateRelabel.relabel_size wireOrder problem t h
  have bounded : HasCircuitSize 6 reordered (11 + 1) := ⟨C, legal, by omega, correct⟩
  obtain ⟨D, ok, len, computes⟩ := GateElimination.gate_elim 5 reordered false 11 fixed_input_matters cofactor_nonconstant bounded
  have hsmall : HasCircuitSize 5 Minor.f 11 := ⟨D, ok, len, fun y => (computes y).trans (cofactor_correct y)⟩
  have := Minor.lower 11 hsmall
  omega

def witness : Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [9, 16]⟩, ⟨.not, [17]⟩], 18⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_ok : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = problem x := by decide +kernel

theorem upper : HasCircuitSize 6 problem 13 :=
  ⟨witness, by simp [FanInTwo, witness], by decide, witness_ok⟩

end PEqualNP.Outside.V_meta_127671__k13

theorem PEqualNP.Outside.V_meta_127671__k13 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12265459263370366527 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
    ∀ t : Nat, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12265459263370366527 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127671__k13.upper, PEqualNP.Outside.V_meta_127671__k13.lower⟩
