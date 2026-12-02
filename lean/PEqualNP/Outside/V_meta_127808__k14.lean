import PEqualNP.Defs


namespace PEqualNP.Outside.V_meta_127808__k14.Por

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
end PEqualNP.Outside.V_meta_127808__k14.Por

namespace PEqualNP.Outside.V_meta_127808__k14.Front

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def gateOut (d : Nat) (conj : Bool) (a b : Nat) : Nat :=
  if conj then (a &&& b) &&& d else (a ||| b) &&& d

def inverter (d a : Nat) : Nat := d ^^^ (d &&& a)

def Valid (d a : Nat) : Prop := a &&& d = a

def Nonconstant (d a : Nat) : Prop := a ≠ 0 ∧ a ≠ d

def optional (s : Finset Nat) (keep : Bool) (a : Nat) : Finset Nat :=
  if keep then insert a s else s

inductive Run (d out : Nat) : Nat → Finset Nat → Prop
  | done : Run d out 0 {out}
  | unary {s : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : Run d out s (insert (inverter d a) (optional tail keep a))) :
      Run d out (s+1) (insert a tail)
  | binary {s : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : Run d out s (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      Run d out (s+1) (insert a (insert b tail))

inductive Read (d : Nat) (bank : List Nat) : Nat → Prop
  | zero : Read d bank 0
  | full : Read d bank d
  | mem {a : Nat} : a ∈ bank → Read d bank a

theorem Read.old {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (nc : Nonconstant d v) : v ∈ bank := by
  cases r with
  | zero => exact (nc.1 rfl).elim
  | full => exact (nc.2 rfl).elim
  | mem h => exact h

theorem Read.valid {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (all : ∀ x ∈ bank, Valid d x) : Valid d v := by
  cases r with
  | zero => simp [Valid]
  | full => simp [Valid]
  | mem hv => exact all _ hv

theorem gate_valid (d a b : Nat) (conj : Bool) : Valid d (gateOut d conj a b) := by
  cases conj <;> simp [Valid, gateOut, Nat.and_assoc, Nat.and_self]

theorem not_valid (d a : Nat) : Valid d (inverter d a) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Valid, inverter, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> cases a.testBit i <;> decide

theorem inverter_const {d a : Nat} (nc : Nonconstant d (inverter d a)) : Nonconstant d a := by
  constructor
  · intro e
    apply nc.2
    simp [e, inverter]
  · intro e
    apply nc.1
    simp [e, inverter]

private theorem or_full (d a : Nat) : (d ||| a) &&& d = d := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem gate_simplify {d a b : Nat} (cmp : Bool) (ha : Valid d a) (hb : Valid d b) :
    Nonconstant d (gateOut d cmp a b) →
    a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b →
    gateOut d cmp a b = a ∨ gateOut d cmp a b = b := by
  unfold Valid at ha hb
  intro nc h
  rcases h with h | h | h | h | h
  · subst a
    cases cmp
    · exact Or.inr (by simpa [gateOut] using hb)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst a
    cases cmp
    · exact (nc.2 (by simp [gateOut, or_full])).elim
    · exact Or.inr (by rw [gateOut, if_pos rfl, Nat.and_comm d b, hb, hb])
  · subst b
    cases cmp
    · exact Or.inl (by simpa [gateOut] using ha)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst b
    cases cmp
    · exact (nc.2 (by simp [gateOut, Nat.or_comm a d, or_full])).elim
    · exact Or.inl (by simpa [gateOut] using ha)
  · subst b
    cases cmp <;> exact Or.inl (by simpa [gateOut] using ha)

inductive Step (d : Nat) (old : List Nat) : Nat → Prop
  | existing {a : Nat} : Read d old a → Step d old a
  | unary {a : Nat} : Read d old a → Step d old (inverter d a)
  | binary {a b : Nat} (conj : Bool) : Read d old a → Read d old b → Step d old (gateOut d conj a b)

theorem Step.valid {d z : Nat} {bank : List Nat} (h : Step d bank z)
    (all : ∀ x ∈ bank, Valid d x) : Valid d z := by
  cases h with
  | existing a => exact a.valid all
  | unary a => exact not_valid _ _
  | binary conj a b => exact gate_valid _ _ _ _

private theorem rebuild {S : Finset Nat} {a z : Nat} (hz : z ∈ S) (ha : a ≠ z) :
    optional ((S.erase z).erase a) (decide (a ∈ S)) a = S.erase z := by
  ext x
  by_cases i : a ∈ S
  · by_cases e : x = a
    · subst x
      simp [optional, i, ha]
    · simp [optional, i, e]
  · have no : a ∉ S.erase z := fun hm => i (Finset.mem_of_mem_erase hm)
    simp [optional, i, Finset.erase_eq_of_notMem no]

theorem pull {d target z s : Nat} {bank : List Nat} {S : Finset Nat}
    (all : ∀ a ∈ bank, Valid d a)
    (h : Step d bank z)
    (contains : ∀ x ∈ S, x ∈ z :: bank)
    (nz : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ s+1 ∧ (∀ x ∈ R, x ∈ bank) ∧
      (∀ x ∈ R, Nonconstant d x) ∧ Run d target q R := by
  by_cases old : z ∈ bank
  · exact ⟨s, S, by omega, fun x hx => by
      rcases List.mem_cons.mp (contains x hx) with rfl | hm
      · exact old
      · exact hm, nz, run⟩
  by_cases active : z ∈ S
  · have useful := nz z active
    have prev (w : Nat) (hw : w ∈ S.erase z) : w ∈ bank := by
      rcases List.mem_cons.mp (contains w (Finset.mem_of_mem_erase hw)) with eq | hm
      · exact ((Finset.mem_erase.mp hw).1 eq).elim
      · exact hm
    cases h with
    | existing r => exact (old (r.old useful)).elim
    | unary r =>
      rename_i a
      have nna := inverter_const useful
      have ma := r.old nna
      have az : a ≠ inverter d a := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      let R := (S.erase (inverter d a)).erase a
      refine ⟨s+1, insert a R, le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact ma
        · exact prev x (Finset.mem_of_mem_erase hi)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact nna
        · exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      · refine Run.unary a (decide (a ∈ S)) (by simp [R]) (by simp [R, Ne.symm az]) useful ?_
        rw [show optional R (decide (a ∈ S)) a = S.erase (inverter d a) from rebuild active az,
          Finset.insert_erase active]
        exact run
    | binary cmp ra rb =>
      rename_i a b
      have va := ra.valid all
      have vb := rb.valid all
      have clean : ¬ (a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b) := by
        intro hs
        rcases gate_simplify cmp va vb useful hs with eq | eq
        · have na : Nonconstant d a := eq ▸ useful
          exact old (eq.symm ▸ ra.old na)
        · have nb : Nonconstant d b := eq ▸ useful
          exact old (eq.symm ▸ rb.old nb)
      push Not at clean
      have ma := ra.old ⟨clean.1, clean.2.1⟩
      have mb := rb.old ⟨clean.2.2.1, clean.2.2.2.1⟩
      let r := gateOut d cmp a b
      have an : a ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      have bn : b ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp mb)
      let R := ((S.erase r).erase a).erase b
      refine ⟨s+1, insert a (insert b R), le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ma
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact mb
        exact prev _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ⟨clean.1, clean.2.1⟩
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact ⟨clean.2.2.1, clean.2.2.2.1⟩
        exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
      · refine Run.binary a b cmp (decide (a ∈ S)) (decide (b ∈ S))
          clean.2.2.2.2 (by simp [R]) (by simp [R]) (by simp [R, r, Ne.symm an, Ne.symm bn]) useful ?_
        change Run d target s (insert r (optional (optional R (decide (b ∈ S)) b) (decide (a ∈ S)) a))
        have restoreB : optional R (decide (b ∈ S)) b = (S.erase r).erase a := by
          by_cases hb : b ∈ S
          · have hb' : b ∈ (S.erase r).erase a :=
              Finset.mem_erase.mpr ⟨Ne.symm clean.2.2.2.2, Finset.mem_erase.mpr ⟨bn, hb⟩⟩
            rw [optional, if_pos (by simpa only [decide_eq_true_eq] using hb)]
            exact Finset.insert_erase hb'
          · have absent : b ∉ (S.erase r).erase a := fun hm => hb (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
            simp [optional, hb, R, Finset.erase_eq_of_notMem absent]
        rw [restoreB, rebuild active an, Finset.insert_erase active]
        exact run
  · refine ⟨s, S, by omega, fun x hx => ?_, nz, run⟩
    rcases List.mem_cons.mp (contains x hx) with eq | h
    · exact (active (eq ▸ hx)).elim
    · exact h

end CircuitNormalization

namespace CircuitNormalization


theorem Run.agree {d out s : Nat} {ws : Finset Nat} (run : Run d out s ws)
    (p n : Nat) (pd : d.testBit p = d.testBit n)
    (agree : ∀ w ∈ ws, w.testBit p = w.testBit n) :
    out.testBit p = out.testBit n := by
  induction run with
  | done => exact agree _ (Finset.mem_singleton_self _)
  | unary a keep an fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have h := agree a (Finset.mem_insert_self _ _)
      simp only [inverter, Nat.testBit_xor, Nat.testBit_and, pd, h]
    · apply agree
      cases keep
      · exact Finset.mem_insert_of_mem hz
      · exact hz
  | binary a b conj ka kb ab an bn fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have ha := agree a (Finset.mem_insert_self _ _)
      have hb := agree b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases conj <;> simp [gateOut, Nat.testBit_and, Nat.testBit_or, pd, ha, hb]
    · apply agree
      cases ka <;> cases kb <;> simp only [optional, Bool.false_eq_true, ite_false, ite_true] at hz
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
      · exact Finset.mem_insert_of_mem hz
      · rcases Finset.mem_insert.mp hz with rfl | ht
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
      · exact hz

inductive GateHistory (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | raw : GateHistory d roots 0 roots
  | step {p : Nat} {bank : List Nat} {z : Nat} :
      GateHistory d roots p bank → Step d bank z → GateHistory d roots (p + 1) (z :: bank)

theorem GateHistory.valid {d p : Nat} {roots bank : List Nat} (h : GateHistory d roots p bank)
    (raw : ∀ z ∈ roots, Valid d z) : ∀ x ∈ bank, Valid d x := by
  induction h with
  | raw => exact raw
  | step _ new ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | inBank
    · exact new.valid ih
    · exact ih _ inBank

theorem GateHistory.reduce {d p s target : Nat} {roots bank : List Nat} {S : Finset Nat}
    (h : GateHistory d roots p bank) (raw : ∀ z ∈ roots, Valid d z)
    (active : ∀ x ∈ S, x ∈ bank) (nontrivial : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ p + s ∧ (∀ x ∈ R, x ∈ roots) ∧ Run d target q R := by
  induction h generalizing s S with
  | raw => exact ⟨s, S, by simp, active, run⟩
  | step prev new ih =>
    obtain ⟨q, R, cost, support, nt, short⟩ :=
      pull (prev.valid raw) new active nontrivial run
    obtain ⟨r, T, smaller, atRoot, final⟩ := ih support nt short
    exact ⟨r, T, by omega, atRoot, final⟩

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def maskGate (d : Nat) (w : List Nat) (g : Gate) : Nat :=
  match g.op, g.inputs with
  | .and, [] => d
  | .or, [] => 0
  | .not, l => inverter d (w.getD (l.headD w.length) 0)
  | .and, [i] => w.getD i 0
  | .or, [i] => w.getD i 0
  | .and, i :: j :: _ => gateOut d true (w.getD i 0) (w.getD j 0)
  | .or, i :: j :: _ => gateOut d false (w.getD i 0) (w.getD j 0)
  | _, _ => 0

private theorem read_masked (d : Nat) {w bank : List Nat}
    (inBank : ∀ x ∈ w, x ∈ bank) (i : Nat) : Read d bank (w.getD i 0) := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact .mem (inBank _ (List.getElem_mem _))
  · rw [List.getD_eq_default _ _ (by omega)]
    exact .zero

theorem maskGate_step (d : Nat) {w bank : List Nat} (inBank : ∀ x ∈ w, x ∈ bank) (g : Gate) :
    Step d bank (maskGate d w g) := by
  cases op : g.op
  all_goals try exact .existing .zero
  case and =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.full : Step d bank d)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary true (read_masked d inBank i) (read_masked d inBank j)
  case or =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.zero : Step d bank 0)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary false (read_masked d inBank i) (read_masked d inBank j)
  case not =>
    simpa [maskGate, op] using Step.unary (read_masked d inBank (g.inputs.headD w.length))
  all_goals simpa [maskGate, op] using (Step.existing Read.zero : Step d bank 0)

def maskWires (d : Nat) (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [maskGate d l g]) w

theorem maskWires_process (d : Nat) (raw : List Nat) (gs : List Gate) :
    ∀ {p : Nat} {w bank : List Nat}, GateHistory d raw p bank → (∀ x ∈ w, x ∈ bank) →
    ∃ finished, GateHistory d raw (p + gs.length) finished ∧ (∀ x ∈ maskWires d gs w, x ∈ finished) := by
  induction gs with
  | nil => intro p w bank prev supply; exact ⟨bank, by simpa using prev, supply⟩
  | cons g gs ih =>
    intro p w bank prev supply
    let out := maskGate d w g
    have step : GateHistory d raw (p+1) (out :: bank) := .step prev (maskGate_step d supply g)
    have kept : ∀ x ∈ w ++ [out], x ∈ out :: bank := by
      intro x hx
      rcases List.mem_append.mp hx with hm | h
      · exact List.mem_cons_of_mem _ (supply _ hm)
      · simpa only [List.mem_singleton.mp h] using List.mem_cons_self
    obtain ⟨fin, ready, values⟩ := ih step kept
    refine ⟨fin, ?_, values⟩
    rw [show p + (g :: gs).length = p + 1 + gs.length from by simp; omega]
    exact ready

private theorem readBits (w : Option Nat) (k : Nat) :
    (w.getD 0).testBit k = (w.map (·.testBit k)).getD false := by
  cases w <;> simp

theorem maskGate_bit (d : Nat) (g : Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (len : g.inputs.length ≤ 2) :
    (maskGate d w g).testBit i =
      g.op.eval (g.inputs.map fun j => (w.map (·.testBit i)).getD j false) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with op | op | op
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval, hi]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, hi, readBits]
    · simp [h] at len
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, Nat.testBit_or, hi, readBits]
    · simp [h] at len
  · cases h : g.inputs with
    | nil => simp [maskGate, op, h, GateOp.eval, inverter, List.getD_eq_default, hi]
    | cons a rest => simp [maskGate, op, h, GateOp.eval, inverter, Nat.testBit_xor, Nat.testBit_and, hi, readBits]

theorem maskWires_bits (d : Nat) (gs : List Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (fan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (maskWires d gs w).map (·.testBit i) = (⟨gs, 0⟩ : Circuit).wires (w.map (·.testBit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have good := fan g List.mem_cons_self
    change (maskWires d gs (w ++ [maskGate d w g])).map (·.testBit i) =
      (⟨gs, 0⟩ : Circuit).wires _
    rw [ih _ (fun t ht => fan t (List.mem_cons_of_mem _ ht))]
    simp [maskGate_bit _ _ _ _ hi good.1 good.2]

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem circuit_run
    {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k)
    (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ p S, p ≤ C.size ∧ (∀ x ∈ S, x ∈ raw) ∧ Run d out p S := by
  obtain ⟨bank, arrived, supplies⟩ := maskWires_process d raw C.gates GateHistory.raw (fun _ h => h)
  let root := (maskWires d C.gates raw).getD C.output 0
  have target_eq : root = out := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · have step := maskWires_bits d C.gates raw i ((domain i).mpr hi) fan
      have output := congrArg (fun ws : List Bool => ws.getD C.output false) step
      rw [rawBits ⟨i, hi⟩] at output
      have bits : ((maskWires d C.gates raw).map (·.testBit i)).getD C.output false = root.testBit i := by
        simp [root, readBits]
      rw [bits] at output
      exact output.trans (target ⟨i, hi⟩)
    · have off : d.testBit i = false := by
        cases e : d.testBit i
        · rfl
        · exact (hi ((domain i).mp e)).elim
      have root_masked : Valid d root := by
        by_cases rvalid : C.output < (maskWires d C.gates raw).length
        · apply arrived.valid rawValid
          apply supplies
          dsimp [root]
          rw [List.getD_eq_getElem _ _ rvalid]
          exact List.getElem_mem _
        · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
          simp [Valid, zero]
      have both (a : Nat) (m : Valid d a) : a.testBit i = false := by
        have h := congrArg (fun a => a.testBit i) m
        simpa [Nat.testBit_and, off] using h.symm
      exact (both _ root_masked).trans (both _ masked).symm
  have root_member : root ∈ bank := by
    by_cases rvalid : C.output < (maskWires d C.gates raw).length
    · apply supplies
      dsimp [root]
      rw [List.getD_eq_getElem _ _ rvalid]
      exact List.getElem_mem _
    · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
      exact (nontrivial.1 (target_eq.symm.trans zero)).elim
  have active : ∀ x ∈ ({out} : Finset Nat), x ∈ bank := by
    intro x hx
    rw [Finset.mem_singleton.mp hx, ← target_eq]
    exact root_member
  have nc : ∀ x ∈ ({out} : Finset Nat), Nonconstant d x := by
    intro x hx
    exact (Finset.mem_singleton.mp hx).symm ▸ nontrivial
  obtain ⟨p, S, cost, atRoot, run⟩ := arrived.reduce rawValid active nc Run.done
  exact ⟨p, S, by simpa [Circuit.size] using cost, atRoot, run⟩

end CircuitNormalization
namespace Petersen1887.LiveSensitivity
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def Sense (d out : Nat) (src : Finset Nat) (wire row : Nat) : Prop :=
  d.testBit row = true ∧ ∃ q, d.testBit q = true ∧ out.testBit row ≠ out.testBit q ∧
    ∀ t ∈ src, t ≠ wire → t.testBit row = t.testBit q
def Clash (d out : Nat) (src : Finset Nat) (i j : Nat) : Prop :=
  i ≠ j ∧ ∃ x y, Sense d out src i x ∧ Sense d out src j x ∧
    Sense d out src i y ∧ Sense d out src j y ∧
    (i.testBit x ≠ i.testBit y ∨ j.testBit x ≠ j.testBit y)
def Palette (rel : Nat → Nat → Prop) (src : Finset Nat) (k : Nat) : Prop :=
  ∃ c : Nat → Nat, (∀ t ∈ src, c t < k) ∧ ∀ i ∈ src, ∀ j ∈ src, rel i j → c i ≠ c j
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {S k} (h : Palette R S k) (a : Nat) : Palette R (insert a S) (k+1) := by
  obtain ⟨c,lt,diff⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
private theorem pullPalette {R Q : Nat → Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (h : Palette Q B k) : Palette R A k := by
  obtain ⟨c,lt,diff⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge)⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : Palette (Clash d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    Palette (Clash d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : Palette (Clash d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    Palette (Clash d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
inductive BinRun (d out : Nat) : Nat → Finset Nat → Prop
  | done : BinRun d out 0 {out}
  | unary {b tail} (a : Nat) (keep : Bool) (an : a ∉ tail)
      (fresh : inverter d a ∉ insert a tail) (useful : Nonconstant d (inverter d a))
      (child : BinRun d out b (insert (inverter d a) (optional tail keep a))) :
      BinRun d out b (insert a tail)
  | binary {n tail} (a b : Nat) (c ka kb : Bool) (ab : a ≠ b) (an : a ∉ tail) (bn : b ∉ tail)
      (fresh : gateOut d c a b ∉ insert a (insert b tail)) (useful : Nonconstant d (gateOut d c a b))
      (child : BinRun d out n (insert (gateOut d c a b) (optional (optional tail kb b) ka a))) :
      BinRun d out (n+1) (insert a (insert b tail))
theorem BinRun.oldRun {d out n S} (h : BinRun d out n S) : ∃ s, Run d out s S := by
  induction h with
  | done => exact ⟨0,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.binary a b c ka kb ab an bn fresh u run⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem BinRun.color {d out b S} (h : BinRun d out b S) :
    ∃ k, Palette (Clash d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _ => 0,by simp,?_⟩,by simp⟩
    intro i hi j hj e
    have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
    exact (e.1 eq).elim
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
end Petersen1887.LiveSensitivity
namespace SixInputPrefix
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Petersen1887.LiveSensitivity
inductive TwoRun (d out : Nat) : Nat → Nat → Finset Nat → Prop
  | done : TwoRun d out 0 0 {out}
  | unary {s u : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : TwoRun d out s u (insert (inverter d a) (optional tail keep a))) :
      TwoRun d out s (u+1) (insert a tail)
  | binary {s u : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : TwoRun d out s u (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      TwoRun d out (s+1) u (insert a (insert b tail))
theorem TwoRun.binRun {d out b u : Nat} {S : Finset Nat} (r : TwoRun d out b u S) :
    BinRun d out b S := by
  induction r with
  | done => exact .done
  | unary a k na fresh useful _ ih => exact .unary a k na fresh useful ih
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    exact .binary a b op ka kb ne na nb fresh useful ih
theorem countRun {d out s : Nat} {S : Finset Nat} (r : Run d out s S) :
    ∃ b u, b + u = s ∧ TwoRun d out b u S := by
  induction r with
  | done => exact ⟨0,0,rfl,.done⟩
  | unary a k na fresh useful _ ih =>
    obtain ⟨b,u,count,run⟩ := ih
    exact ⟨b,u+1,by omega,.unary a k na fresh useful run⟩
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    obtain ⟨bb,u,count,run⟩ := ih
    exact ⟨bb+1,u,by omega,.binary a b op ka kb ne na nb fresh useful run⟩
theorem root_live {d out s : Nat} {raw : List Nat} {S : Finset Nat}
    (r : Run d out s S) (sub : ∀ w ∈ S, w ∈ raw)
    (essential : ∀ x ∈ raw, ∃ i j, d.testBit i = d.testBit j ∧ out.testBit i ≠ out.testBit j ∧
      ∀ w ∈ raw, w ≠ x → w.testBit i = w.testBit j) : S = raw.toFinset := by
  ext x
  simp only [List.mem_toFinset]
  refine ⟨sub x, fun xraw => ?_⟩
  by_contra missing
  obtain ⟨i,j,dom,diff,other⟩ := essential x xraw
  exact diff (r.agree i j dom (fun w hw => other w (sub w hw) (fun eq => missing (eq ▸ hw))))
def full : Nat := 4294967295
def target : Nat := 185275230
def roots : List Nat := [2863311530,3435973836,4042322160,4278255360,4294901760]
def sample (r : Fin 32) : List Bool := List.ofFn (fun i : Fin 5 => r.val.testBit i.val)
private theorem dom : ∀ i, full.testBit i = true ↔ i < 32 := by
  intro i
  have mask : full = 2^32 - 1 := by decide
  rw [mask,Nat.testBit_two_pow_sub_one]
  simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem initial {C : Circuit} (fan : FanInTwo C)
    (rep : ∀ i : Fin 32, C.eval (sample i) = target.testBit i.val) :
    ∃ b u, b+u ≤ C.size ∧ TwoRun full target b u roots.toFinset := by
  have rawValid : ∀ x ∈ roots, Valid full x := by unfold Valid; decide
  have rawBits : ∀ i : Fin 32, roots.map (·.testBit i.val) = sample i := by decide
  obtain ⟨p,S,le,sub,run⟩ := circuit_run fan dom rawValid rawBits rep (by unfold Valid; decide) (by unfold Nonconstant; decide)
  have ess : ∀ x ∈ roots, ∃ i j : Fin 32, target.testBit i.val ≠ target.testBit j.val ∧
      ∀ w ∈ roots, w ≠ x → w.testBit i.val = w.testBit j.val := by decide
  have equal : S = roots.toFinset := root_live run sub (fun x hx => by
    obtain ⟨i,j,ne,other⟩ := ess x hx
    exact ⟨i.val,j.val,((dom i.val).2 i.isLt).trans ((dom j.val).2 j.isLt).symm,ne,other⟩)
  obtain ⟨b,u,c,r⟩ := countRun run
  exact ⟨b,u,by omega,equal ▸ r⟩
end SixInputPrefix
namespace SixInputPrefix
open CircuitNormalization
def insertWord (w : Nat) : List Nat → List Nat
  | [] => [w]
  | h :: t => if w ≤ h then w :: h :: t else h :: insertWord w t
private theorem memInsertWord {w x : Nat} (l : List Nat) :
    x ∈ insertWord w l ↔ x = w ∨ x ∈ l := by
  induction l with
  | nil => simp [insertWord]
  | cons h t ih =>
    by_cases le : w ≤ h
    · simp [insertWord, le]
    · simp [insertWord, le, ih, or_comm, or_left_comm]
def child (l : List Nat) (w a b : Nat) (ka kb : Bool) : List Nat :=
  insertWord w (l.filter (fun v => ((v != a) || ka) && ((v != b) || kb)))
theorem memChild {l w a b ka kb x} :
    x ∈ child l w a b ka kb ↔
      x = w ∨ (x ∈ l ∧ (x ≠ a ∨ ka = true) ∧ (x ≠ b ∨ kb = true)) := by
  simp [child,memInsertWord,Bool.and_eq_true, Bool.or_eq_true,and_assoc]
def allowed (d : Nat) (l : List Nat) (z : Nat) := z != 0 && z != d && !l.contains z
def keepFlags := [false,true]
end SixInputPrefix
namespace SixInputPrefix
structure State where
  words : List Nat
  bin : Nat
  inv : Nat
deriving BEq, DecidableEq
def Possible (d out : Nat) (s : State) : Prop :=
  ∃ b u, b ≤ s.bin ∧ u ≤ s.inv ∧ TwoRun d out b u s.words.toFinset
def doneAt (out : Nat) (s : State) : Bool :=
  s.words.contains out && s.words.all (· == out)
end SixInputPrefix
namespace MorningSuffix
open CircuitNormalization
def RowLe (s : Finset Nat) (r q : Nat) : Prop :=
  ∀ w ∈ s, w.testBit r = true → w.testBit q = true
def Ranked (d out : Nat) (s : Finset Nat) (nots : Nat) : Prop :=
  ∃ h : Nat → Nat, (∀ r, h r < 2 ^ nots) ∧
    ∀ r q, d.testBit r = true → d.testBit q = true → RowLe s r q →
      h r ≤ h q ∧ (h r = h q → out.testBit r = true → out.testBit q = true)
theorem rank_done (d out : Nat) : Ranked d out {out} 0 := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  intro r q dr dq sub
  exact ⟨le_rfl,fun _ => sub out (Finset.mem_singleton_self _)⟩
private theorem memOpt {s : Finset Nat} {b : Bool} {a w : Nat} :
    w ∈ optional s b a ↔ w ∈ s ∨ (b = true ∧ w = a) := by
  cases b <;> simp [CircuitNormalization.optional,or_comm]
theorem rank_binary {d out a b k : Nat} {ss : Finset Nat} {op ka kb : Bool}
    (prev : Ranked d out (insert (gateOut d op a b) (optional (optional ss kb b) ka a)) k) :
    Ranked d out (insert a (insert b ss)) k := by
  obtain ⟨h,rng,prior⟩ := prev
  refine ⟨h,rng,?_⟩
  intro r q dr dq sub
  apply prior r q dr dq
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | mem
  · have A := sub a (Finset.mem_insert_self _ _)
    have B := sub b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases op <;> simp [gateOut,Nat.testBit_and,Nat.testBit_or,dr,dq] <;> tauto
  · rcases memOpt.mp mem with mem | ⟨_,rfl⟩
    · rcases memOpt.mp mem with base | ⟨_,rfl⟩
      · exact sub w (by simp [base])
      · exact sub _ (by simp)
    · exact sub _ (by simp)
theorem rank_unary {d out a k : Nat} {ss : Finset Nat} {keep : Bool}
    (prev : Ranked d out (insert (inverter d a) (optional ss keep a)) k) :
    Ranked d out (insert a ss) (k+1) := by
  obtain ⟨h,rng,prior⟩ := prev
  let f (r : Nat) := (if a.testBit r then 2^k else 0) + h r
  refine ⟨f,?_,?_⟩
  · intro r
    have hr := rng r
    simp only [f,pow_succ]; split <;> omega
  · intro r q dr dq sub
    have mono := sub a (Finset.mem_insert_self _ _)
    by_cases same : a.testBit r = a.testBit q
    · have child : RowLe (insert (inverter d a) (optional ss keep a)) r q := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | mem
        · simp [inverter,Nat.testBit_xor,Nat.testBit_and,dr,dq,same]
        · rcases memOpt.mp mem with h | ⟨_,rfl⟩
          · exact sub w (by simp [h])
          · exact mono
      obtain ⟨le,stable⟩ := prior r q dr dq child
      simp only [f,same]
      exact ⟨by omega,fun eq => stable (by omega)⟩
    · have ar : a.testBit r = false := by cases e : a.testBit r <;> simp_all
      have aq : a.testBit q = true := by cases e : a.testBit q <;> simp_all
      have hr := rng r
      simp only [f,ar,aq,Bool.false_eq_true,if_false,if_true,zero_add]
      exact ⟨by omega,fun eq => False.elim (by omega)⟩
def successiveDrops (out r : Nat) : List Nat → Nat
  | [] => 0
  | q :: rest => (if out.testBit r && !out.testBit q then 1 else 0) + successiveDrops out q rest
def orderedChain (d : Nat) (s : Finset Nat) (r : Nat) : List Nat → Prop
  | [] => d.testBit r = true
  | q :: rest => d.testBit r = true ∧ RowLe s r q ∧ orderedChain d s q rest
theorem orderedChain_head {d r : Nat} {s : Finset Nat} {xs : List Nat} (hc : orderedChain d s r xs) :
    d.testBit r = true := by cases xs <;> simp_all [orderedChain]
theorem inversion_bound {d out k r : Nat} {s : Finset Nat} {xs : List Nat} (rank : Ranked d out s k)
    (chain : orderedChain d s r xs) : successiveDrops out r xs < 2^k := by
  obtain ⟨h,rng,stable⟩ := rank
  suffices h r + successiveDrops out r xs < 2^k by omega
  induction xs generalizing r with
  | nil => simpa [successiveDrops] using rng r
  | cons q rest ih =>
    obtain ⟨dr,sub,tail⟩ := chain
    have sum := ih tail
    obtain ⟨le,eq⟩ := stable r q dr (orderedChain_head tail) sub
    by_cases drop : out.testBit r = true ∧ out.testBit q = false
    · have ne : h r ≠ h q := by intro e; have := eq e drop.1; simp_all
      simp only [successiveDrops,drop.1,drop.2,Bool.not_false,Bool.and_self,if_true]
      omega
    · have zero : (out.testBit r && !out.testBit q) = false := by cases a : out.testBit r <;> cases b : out.testBit q <;> simp_all
      simp only [successiveDrops,zero,Bool.false_eq_true,if_false,zero_add]
      omega
end MorningSuffix
namespace MorningSuffix
def rowLeB (ws : List Nat) (r q : Nat) : Bool :=
  ws.all (fun w => !w.testBit r || w.testBit q)
def chainB (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => d.testBit r
  | q :: xs => d.testBit r && rowLeB ws r q && chainB d ws q xs
theorem rowLeB_sound {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    RowLe ws.toFinset r q := by
  intro w hw hr
  have val := List.all_eq_true.mp ok w (List.mem_toFinset.mp hw)
  simpa [hr] using val
theorem chainB_sound {d : Nat} {ws : List Nat} {r : Nat} {xs : List Nat} (ok : chainB d ws r xs = true) :
    orderedChain d ws.toFinset r xs := by
  induction xs generalizing r with
  | nil => exact ok
  | cons q xs ih =>
    simp only [chainB,Bool.and_eq_true_iff] at ok
    exact ⟨ok.1.1,rowLeB_sound ok.1.2,ih ok.2⟩
end MorningSuffix
namespace MorningSuffix
open SixInputPrefix
theorem ranked_of_run {d out b u : Nat} {s : Finset Nat} (run : TwoRun d out b u s) :
    Ranked d out s u := by
  induction run with
  | done => exact rank_done _ _
  | unary _ _ _ _ _ _ ih => exact rank_unary ih
  | binary _ _ _ _ _ _ _ _ _ _ _ ih => exact rank_binary ih
theorem checked_chain_bound {d out b u r : Nat} {ws xs : List Nat}
    (run : TwoRun d out b u ws.toFinset) (h : chainB d ws r xs = true) :
    successiveDrops out r xs < 2^u :=
  inversion_bound (ranked_of_run run) (chainB_sound h)
end MorningSuffix
namespace MorningSuffix
def varies (scope w : Nat) : Bool :=
  let yes := scope &&& w
  yes != 0 && yes != scope
private theorem bit_if_ne_zero {w : Nat} (nz : w ≠ 0) : ∃ r, w.testBit r = true := by
  by_contra! no
  apply nz
  exact Nat.eq_of_testBit_eq (fun i => by simpa using no i)
theorem varies_pair {scope w : Nat} (ok : varies scope w = true) :
    ∃ r q, scope.testBit r = true ∧ scope.testBit q = true ∧ w.testBit r ≠ w.testBit q := by
  obtain ⟨yes,ne⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨r,hr⟩ := bit_if_ne_zero (bne_iff_ne.mp yes)
  rw [Nat.testBit_and,Bool.and_eq_true_iff] at hr
  have neg : ∃ q, scope.testBit q = true ∧ w.testBit q = false := by
    by_contra! no
    apply (bne_iff_ne.mp ne)
    apply Nat.eq_of_testBit_eq
    intro i
    cases e : scope.testBit i <;> simp_all [Nat.testBit_and]
  obtain ⟨q,hq,hv⟩ := neg
  exact ⟨r,q,hr.1,hq,by simp [hr.2,hv]⟩
def sensorEdge (a b : Nat × Nat) : Bool :=
  let shared := a.2 &&& b.2
  varies shared a.1 || varies shared b.1
end MorningSuffix
namespace MorningSuffix
def failureMask (mono : Bool) (pos neg : Nat) := if mono then pos ^^^ (pos &&& neg) else pos ^^^ neg
end MorningSuffix
namespace MorningSuffix.Matrix
open SixInputPrefix
def tile (s : Nat) (f : Nat→Nat) : Nat→Nat
  | 0 => 0
  | n+1 => 2^s * tile s (fun x => f (x+1)) n + f 0
theorem tileBit (s : Nat) (f : Nat→Nat) (bounded : ∀ k, f k < 2^s) (n a p : Nat) (hp : p<s) :
    (tile s f n).testBit (s*a+p) = (decide (a<n) && (f a).testBit p) := by
  induction n generalizing f a with
  | zero => simp [tile]
  | succ n ih =>
    rw [tile,Nat.testBit_two_pow_mul_add _ (bounded 0)]
    cases a with
    | zero => simp [hp]
    | succ a =>
      have eq : s*(a+1)+p = s+(s*a+p) := by simp [Nat.mul_add,Nat.add_comm,Nat.add_left_comm]
      have ge : ¬ s+(s*a+p)<s := by omega
      simp only [eq,ge,ite_false,Nat.add_sub_cancel_left]
      simpa using ih (fun x=>f (x+1)) (fun k=>bounded _) a
theorem tileMul (s : Nat) (f : Nat→Nat) (n w : Nat) :
    tile s f n * w = tile s (fun x => f x * w) n := by
  induction n generalizing f with
  | zero => simp [tile]
  | succ n ih =>
    simp only [tile,Nat.add_mul,Nat.mul_assoc]
    rw [ih]
def forceN {α : Type u} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
theorem forceN_eq {α : Type u} (n : Nat) (f : Nat → α) : forceN n f = f n := by cases n <;> rfl
def grid (s : Nat) := if s = 64 then 0x10000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001 else if s = 63 then 0x200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001000000000000000200000000000000040000000000000008000000000000001 else tile s (fun _ => 1) 32
theorem grid_eq (s : Nat) : grid s = tile s (fun _ => 1) 32 := by
  by_cases a : s = 64
  · subst s
    decide +kernel
  by_cases b : s = 63
  · subst s
    decide +kernel
  simp [grid,a,b]
def clip (w : Nat) := w &&& full
def rows (w : Nat) := grid 64 * clip w
def diagonal (w : Nat) := (grid 63 * clip w) &&& grid 64
def cols (w : Nat) := diagonal w * full
private theorem clipBound (w : Nat) : clip w < 2^32 := Nat.and_lt_two_pow w (by decide)
private theorem clipBit (w r : Nat) (hr : r<32) : (clip w).testBit r = w.testBit r := by
  have f : full.testBit r = true := by rw [show full=2^32-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  simp [clip,Nat.testBit_and,f]
theorem diagonal_eq (w : Nat) : diagonal w = tile 64 (fun q=> if (clip w).testBit q then 1 else 0) 32 := by
  apply Nat.eq_of_testBit_eq
  intro j
  let q:=j/64
  let p:=j % 64
  have hp : p<64 := Nat.mod_lt _ (by decide)
  have pos : 64*q+p=j := by dsimp [q,p];omega
  simp only [diagonal,grid_eq,tileMul,Nat.one_mul,Nat.testBit_and]
  rw [←pos,tileBit 64 (fun _=>1) (by intro; decide) 32 q p hp,
    tileBit 64 (fun t => if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 32 q p hp]
  by_cases hq : q<32
  · by_cases z : p=0
    · rw [z]
      have align : 64*q+0 = 63*q+q := by omega
      rw [align,tileBit 63 (fun _=>clip w) (by intro; exact lt_trans (clipBound w) (by decide)) 32 q q (by omega)]
      cases h : (clip w).testBit q <;> simp [hq,h]
    · have one : (1 : Nat).testBit p = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      cases h : (clip w).testBit q <;> simp [hq,h,one]
  · simp [hq]
theorem rows_eq (w : Nat) : rows w = tile 64 (fun _=>clip w) 32 := by simp [rows,grid_eq,tileMul]
theorem cols_eq (w : Nat) : cols w = tile 64 (fun q=> if (clip w).testBit q then full else 0) 32 := by
  rw [cols,diagonal_eq,tileMul]
  congr 1
  funext q
  split <;> simp
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix
def sparseTarget := rows target &&& cols (full ^^^ target)
def bad (mono : Bool) : List Nat → Nat
  | [] => 0
  | w::ws => failureMask mono (rows w) (cols w) ||| bad mono ws
def cuts (mono : Bool) (ws : List Nat) : Bool := (sparseTarget &&& bad mono ws) != sparseTarget
private theorem rbit (w q p : Nat) (hq : q<32) (hp : p<64) :
    (rows w).testBit (64*q+p) = (clip w).testBit p := by
  rw [rows_eq,tileBit 64 (fun _=>clip w) (by intro;exact lt_trans (clipBound _) (by decide)) 32 q p hp]
  simp [hq]
private theorem cbit (w q p : Nat) (hq : q<32) (hp : p<32) :
    (cols w).testBit (64*q+p) = w.testBit q := by
  rw [cols_eq,tileBit 64 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 32 q p (by omega),clipBit _ _ hq]
  have f : full.testBit p = true := by rw [show full=2^32-1 by decide,Nat.testBit_two_pow_sub_one];simp [hp]
  cases h : w.testBit q <;> simp [hq,h,f]
theorem witness {mono : Bool} {ws : List Nat} (ok : cuts mono ws = true) :
    ∃ p q, full.testBit p = true ∧ full.testBit q = true ∧ target.testBit p = true ∧ target.testBit q = false ∧
      ∀ w∈ws, (if mono then w.testBit p && !(w.testBit q) else xor (w.testBit p) (w.testBit q)) = false := by
  have ne := bne_iff_ne.mp ok
  obtain ⟨j,hj⟩ : ∃ j, (sparseTarget &&& bad mono ws).testBit j ≠ sparseTarget.testBit j := by
    by_contra! no
    exact ne (Nat.eq_of_testBit_eq no)
  rw [Nat.testBit_and] at hj
  have h : sparseTarget.testBit j=true ∧ (bad mono ws).testBit j=false := by
    cases h1 : sparseTarget.testBit j <;> cases h2 : (bad mono ws).testBit j <;> simp_all
  let q:=j/64
  let p:=j % 64
  have hp0 : p<64 := Nat.mod_lt _ (by decide)
  have eq : 64*q+p=j := by dsimp [q,p];omega
  have hit := h.1
  rw [←eq,sparseTarget,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  have raw := hit.1
  rw [rows_eq,tileBit 64 _ (by intro; exact lt_trans (clipBound _) (by decide)) 32 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
  have hq := raw.1
  have hp : p<32 := by
    by_contra! ge
    have no := Nat.testBit_lt_two_pow (x:=clip target) (i:=p) (lt_of_lt_of_le (clipBound target) (Nat.pow_le_pow_right (by decide) ge))
    exact Bool.noConfusion (no.symm.trans raw.2)
  have dom (r : Nat) (hr : r<32) : full.testBit r=true := by
    rw [show full=2^32-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  have neg := hit.2
  rw [cbit _ _ _ hq hp,Nat.testBit_xor,dom _ hq] at neg
  refine ⟨p,q,dom _ hp,dom _ hq,by simpa [clipBit _ _ hp] using raw.2,by simpa using neg,?_⟩
  intro w hw
  have clear {vs : List Nat} (h : (bad mono vs).testBit j=false) (inc : w∈vs) :
      (failureMask mono (rows w) (cols w)).testBit j = false := by
    induction vs with
    | nil => simp at inc
    | cons x xs ih =>
      simp only [bad,Nat.testBit_or,Bool.or_eq_false_iff] at h
      rcases List.mem_cons.mp inc with same|rest
      · exact same ▸ h.1
      · exact ih h.2 rest
  have result := clear h.2 hw
  rw [←eq] at result
  cases mono <;> simp only [failureMask,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_xor,rbit _ _ _ hq hp0,cbit _ _ _ hq hp,clipBit _ _ hp] at result ⊢ <;>
    cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all
theorem cutsSound {s : State} (ok : cuts (s.inv==0) s.words = true) : ¬ Possible full target s := by
  obtain ⟨p,q,dp,dq,op,oq,agree⟩ := witness ok
  rintro ⟨b,u,_,fit,run⟩
  by_cases h : s.inv=0
  · have eu : u=0 := by omega
    subst u
    obtain ⟨rank,bound,stable⟩ := ranked_of_run run
    have le : RowLe s.words.toFinset p q := by
      intro w hw wp
      have f := agree w (List.mem_toFinset.mp hw)
      simpa [h,wp] using f
    have eq : rank p = rank q := by have bp := bound p; have bq := bound q; simp at bp bq; omega
    have cq := (stable p q dp dq le).2 eq op
    simp_all
  · obtain ⟨_,path⟩ := run.binRun.oldRun
    have eo := path.agree p q (dp.trans dq.symm) (by
      intro w hw
      have f := agree w (List.mem_toFinset.mp hw)
      cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all)
    simp_all
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def collapse (stride : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1,x =>
    forceN (collapse stride n x) fun a => a ||| (a >>> (stride*2^n))
theorem collapse_witness {stride n x j : Nat} (hit : (collapse stride n x).testBit j = true) :
    ∃ q < 2^n, x.testBit (stride*q+j)=true := by
  induction n generalizing j with
  | zero => exact ⟨0,by decide,by simpa [collapse] using hit⟩
  | succ n ih =>
    simp only [collapse,forceN_eq,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hit
    rcases hit with h|h
    · obtain ⟨q,hq,yes⟩ := ih h
      exact ⟨q,by rw [Nat.pow_succ];omega,yes⟩
    · obtain ⟨q,hq,yes⟩ := ih h
      refine ⟨q+2^n,by rw [Nat.pow_succ];omega,?_⟩
      simpa [Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using yes
def pairTargets := rows full &&& (rows target ^^^ cols target)
def difTable (ws : List Nat) := ws.map (fun w => (w,rows w ^^^ cols w))
def except (i : Nat) (ds : List (Nat × Nat)) : Nat :=
  ds.foldr (fun p acc => if p.1 = i then acc else p.2 ||| acc) 0
def sensitive (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 64 5 (pairTargets ^^^ (pairTargets &&& except i ds)) &&& full
private theorem inExcept {w i p val : Nat} {ds : List (Nat × Nat)} (mem : (w,val) ∈ ds)
    (ne : w ≠ i) (h : val.testBit p=true) : (except i ds).testBit p=true := by
  induction ds with
  | nil => simp at mem
  | cons cur tail ih =>
    rcases List.mem_cons.mp mem with eq|later
    · subst cur; simp [except,ne,Nat.testBit_or,h]
    · by_cases same : cur.1=i
      · simpa [except,same] using ih later
      · simp only [except,List.foldr_cons,same,ite_false,Nat.testBit_or,Bool.or_eq_true]; exact Or.inr (ih later)
theorem sens_sound {w r : Nat} {ws : List Nat}
    (hit : (sensitive (difTable ws) w).testBit r=true) : Sense full target ws.toFinset w r := by
  simp only [sensitive,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  obtain ⟨q,hq,yes⟩ := collapse_witness hit.1
  have dom (i : Nat) : full.testBit i = true ↔ i<32 := by
    rw [show full=2^32-1 by decide,Nat.testBit_two_pow_sub_one]
    simp
  have hr := (dom r).mp hit.2
  change q<32 at hq
  have atBit (v : Nat) : (rows v).testBit (64*q+r)=v.testBit r ∧ (cols v).testBit (64*q+r)=v.testBit q := by
    have bound (n : Nat) : clip n < 2^32 := Nat.and_lt_two_pow _ (by decide)
    constructor
    · rw [rows_eq,tileBit 64 _ (by intro;exact lt_trans (bound _) (by decide)) 32 q r (by omega)]
      simp [hq,clip,Nat.testBit_and,hit.2]
    · rw [cols_eq,tileBit 64 _ (by intro;split <;> decide) 32 q r (by omega)]
      cases e : v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
  have good : pairTargets.testBit (64*q+r) = true ∧ (except w (difTable ws)).testBit (64*q+r) = false := by
    rw [Nat.testBit_xor,Nat.testBit_and] at yes
    cases a : pairTargets.testBit (64*q+r) <;> cases b : (except w (difTable ws)).testBit (64*q+r) <;> simp_all
  have yesPair := good.1
  simp only [pairTargets,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit target).1,(atBit target).2,hit.2,Bool.true_and] at yesPair
  refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
  · intro eq; simp [eq] at yesPair
  · intro v hv ne
    have inside : (v,rows v ^^^ cols v)∈difTable ws :=
      List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
    by_contra diff
    have d : (rows v ^^^ cols v).testBit (64*q+r) = true := by
      rw [Nat.testBit_xor,(atBit v).1,(atBit v).2]
      cases a : v.testBit r <;> cases b : v.testBit q <;> simp_all
    have falseBit := inExcept inside ne d
    rw [good.2] at falseBit
    contradiction
theorem matrixEdge_sound {i j : Nat} {ws : List Nat} (ne : i ≠ j)
    (pass : sensorEdge (i,sensitive (difTable ws) i) (j,sensitive (difTable ws) j) = true) :
    Clash full target ws.toFinset i j := by
  let shared := sensitive (difTable ws) i &&& sensitive (difTable ws) j
  have both (r : Nat) (h : shared.testBit r = true) : Sense full target ws.toFinset i r ∧ Sense full target ws.toFinset j r := by
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp (by simpa only [shared,Nat.testBit_and] using h)
    exact ⟨sens_sound x,sens_sound y⟩
  change varies shared i || varies shared j = true at pass
  rcases Bool.or_eq_true_iff.mp pass with l | h
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair l
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inl diff⟩
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair h
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inr diff⟩
def matrixClique (ws vs : List Nat) (budget : Nat) : Bool :=
  decide (ws.Nodup ∧ vs.Nodup ∧ budget+2 < ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let diffs := difTable ws
     let sensors := vs.map (fun w => (w,sensitive diffs w))
     sensors.all (fun a => sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
theorem matrixClique_sound {s : State} {vs : List Nat}
    (pass : matrixClique s.words vs s.bin = true) : ¬Possible full target s := by
  simp only [matrixClique,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨nd,nv,high⟩,included⟩,covered⟩ := pass
  rintro ⟨b,u,hb,hu,run⟩
  obtain ⟨m,⟨c,small,proper⟩,fit⟩ := run.binRun.color
  have distinct {i j : Nat} (hi : i ∈ vs) (hj : j ∈ vs) (lt : i < j) : c i ≠ c j := by
    have get (k : Nat) (hk : k ∈ vs) :
        (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
      List.mem_map.mpr ⟨k,hk,rfl⟩
    have clause := covered _ (get i hi) _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (Nat.not_le.mpr lt))
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (i : vs.toFinset) : Fin m := ⟨c i.val,small i.val (List.mem_toFinset.mpr (included _ (List.mem_toFinset.mp i.property)))⟩
  have injection : Function.Injective color := by
    intro i j equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c i.val = c j.val at eq
    rcases lt_trichotomy i.val j.val with lt|e|gt
    · exact False.elim (distinct (List.mem_toFinset.mp i.property) (List.mem_toFinset.mp j.property) lt eq)
    · exact e
    · exact False.elim (distinct (List.mem_toFinset.mp j.property) (List.mem_toFinset.mp i.property) gt eq.symm)
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  omega
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rootState (b u : Nat) : State := ⟨roots,b,u⟩
end MorningSuffix
namespace Petersen1887.LiveSensitivity
def Binate (d out : Nat) (S : Finset Nat) (w : Nat) : Prop :=
  ∃ r q, Sense d out S w r ∧ Sense d out S w q ∧ out.testBit r = out.testBit q ∧ w.testBit r ≠ w.testBit q
namespace MarkedProof
open CircuitNormalization
def MColor (R : Nat → Nat → Prop) (P : Nat → Prop) (S : Finset Nat) (k : Nat) :=
  ∃ c : Nat → Nat, (∀ t∈S, c t<k) ∧ (∀ i∈S, ∀ j∈S, R i j → c i≠c j) ∧ (∀ i∈S, P i → 0<c i) ∧ 0<k
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {P S k} (h : MColor R P S k) (a : Nat) : MColor R P (insert a S) (k+1) := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_, ?_, by omega⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
  · intro i hi mark
    by_cases eq : i=a
    · simpa [eq] using nonzero
    · simpa [eq] using positive _ ((Finset.mem_insert.mp hi).resolve_left eq) mark
private theorem pullPalette {R Q : Nat → Nat → Prop} {P V : Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (forward : ∀ i∈A, P i → V (mu i)) (h : MColor Q V B k) : MColor R P A k := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge),
    fun i hi hp => positive _ (mapMem i hi) (forward i hi hp),nonzero⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : MColor (Clash d out (Ukid d a keep tail)) (Binate d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    MColor (Clash d out (Uold a tail)) (Binate d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    refine ⟨r,q,unarySense an (gone i hi) sp,unarySense an (gone i hi) sq,yo,?_⟩
    by_cases hit : i=a
    · subst i
      simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
    · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : MColor (Clash d out (Bkid d a b c ka kb tail)) (Binate d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    MColor (Clash d out (Bold a b tail)) (Binate d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    have vp := binaryLift ab an bn (dropA i hi) (dropB i hi) child sp
    have vq := binaryLift ab an bn (dropA i hi) (dropB i hi) child sq
    exact ⟨r,q,vp.1,vq.1,yo,by simpa [vp.2.1,vq.2.1] using diff⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem result {d out b S} (h : BinRun d out b S) :
    ∃ k, MColor (Clash d out S) (Binate d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _=>0,by simp,?_,?_,by decide⟩,by simp⟩
    · intro i hi j hj e
      have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
      exact (e.1 eq).elim
    · intro i hi mark
      have eq := Finset.mem_singleton.mp hi
      obtain ⟨r,q,_,_,same,different⟩ := mark
      exact False.elim (different (eq ▸ same))
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
end MarkedProof
theorem BinRun.markedColor {d out b S} (run : BinRun d out b S) :
    ∃ (m : Nat) (c : Nat → Nat), (∀ t∈S,c t<m) ∧
      (∀ i∈S,∀ j∈S,Clash d out S i j → c i≠c j) ∧
      (∀ i∈S, Binate d out S i → 0<c i) ∧ m+S.card≤b+2 := by
  obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩ := MarkedProof.result run
  exact ⟨m,c,fit,apart,pos,cost⟩
end Petersen1887.LiveSensitivity
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def polarityPart (m : Nat) (pos : Bool) :=
  if pos then m &&& target else m ^^^ (m &&& target)
private theorem polarityBit {m i : Nat} {pos : Bool} (high : (polarityPart m pos).testBit i=true) :
    m.testBit i=true ∧ target.testBit i=pos := by
  cases pos <;> cases a : m.testBit i <;> cases b : target.testBit i <;>
    simp_all [polarityPart,Nat.testBit_and,Nat.testBit_xor]
def bothSigns (w m : Nat) :=
  varies (polarityPart m true) w || varies (polarityPart m false) w
theorem bothSigns_sound {ws : List Nat} {w : Nat}
    (hit : bothSigns w (sensitive (difTable ws) w)=true) :
    ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
      target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
  have take (p : Bool) (pass : varies (polarityPart (sensitive (difTable ws) w) p) w = true) :
      ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
        target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
    obtain ⟨r,q,hr,hq,diff⟩ := varies_pair pass
    have a:=polarityBit hr
    have b:=polarityBit hq
    exact ⟨r,q,sens_sound a.1,sens_sound b.1,a.2.trans b.2.symm,diff⟩
  exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def binateClique (ws vs : List Nat) (budget : Nat) : Bool :=
  decide (vs ≠ [] ∧ ws.Nodup ∧ vs.Nodup ∧ budget+1 < ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let ds := difTable ws
     let sensors := vs.map (fun w => (w,sensitive ds w))
     sensors.all (fun a => bothSigns a.1 a.2 &&
       sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
theorem binateClique_false {s : State} {vs : List Nat} {b m : Nat} {c : Nat → Nat}
    (bfit : b≤s.bin)
    (small : ∀ i∈s.words.toFinset, c i < m)
    (proper : ∀ i∈s.words.toFinset, ∀ j∈s.words.toFinset, Clash full target s.words.toFinset i j → c i ≠ c j)
    (marked : ∀ i∈s.words.toFinset, (∃ r q, Sense full target s.words.toFinset i r ∧
       Sense full target s.words.toFinset i q ∧ target.testBit r=target.testBit q ∧ i.testBit r ≠ i.testBit q) → 0<c i)
    (fit : m+s.words.toFinset.card≤b+2) (pass : binateClique s.words vs s.bin=true) : False := by
  simp only [binateClique,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨notEmpty,nd,nv,high⟩,included⟩,covered⟩ := pass
  have get (k : Nat) (hk : k∈vs) :
      (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
    List.mem_map.mpr ⟨k,hk,rfl⟩
  have used (i : Nat) (hi : i∈vs) : 0<c i :=
    marked _ (List.mem_toFinset.mpr (included _ hi)) (bothSigns_sound (covered _ (get _ hi)).1)
  have distinct {i j : Nat} (hi : i∈vs) (hj : j∈vs) (lt : i<j) : c i ≠ c j := by
    have clause := (covered _ (get i hi)).2 _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (Nat.not_le.mpr lt))
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (v : vs.toFinset) : Fin (m-1) := ⟨c v.val - 1,by
    have h:=List.mem_toFinset.mp v.property
    have p:=used _ h
    have q:=small _ (List.mem_toFinset.mpr (included _ h))
    omega⟩
  have injection : Function.Injective color := by
    intro v w equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c v.val - 1 = c w.val - 1 at eq
    have hv := List.mem_toFinset.mp v.property
    have hw := List.mem_toFinset.mp w.property
    have pv:=used _ hv
    have pw:=used _ hw
    rcases lt_trichotomy v.val w.val with l|e|r
    · exact False.elim (distinct hv hw l (by omega))
    · exact e
    · exact False.elim (distinct hw hv r (by omega))
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil vs notEmpty
  have positive := small w (List.mem_toFinset.mpr (included _ hw))
  omega
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
theorem binateClique_sound {s : State} {vs : List Nat} (pass : binateClique s.words vs s.bin=true) : ¬Possible full target s := by
  rintro ⟨b,u,fit,_,run⟩
  obtain ⟨m,c,small,apart,pos,total⟩ := run.binRun.markedColor
  exact binateClique_false fit small apart pos total pass
end MorningSuffix.Matrix
namespace MorningSuffix.Fused
open SixInputPrefix
open CircuitNormalization
def mask (mode : Bool) (w : Nat) := failureMask mode (Matrix.rows w) (Matrix.cols w)
def bank (mode : Bool) (ws : List Nat) := ws.map (fun w => (w,mask mode w))
def rest (ds : List (Nat × Nat)) (a b : Nat) := ds.filter (fun p => p.1 != a && p.1 != b)
def combine (ds : List (Nat × Nat)) := ds.foldr (fun p r => p.2 ||| r) 0
def reserve (pred : Bool) (x : Nat) := if pred then x else 0
def count (n : Nat) (a b : Nat) (ka kb : Bool) := n+1+(ka && (a != b || kb)).toNat+(kb && a != b).toNat
theorem possibleCard {s : State} (pos : Possible full target s) : s.words.toFinset.card ≤ s.bin+1 := by
  obtain ⟨b,u,fit,_,run⟩ := pos
  obtain ⟨m,⟨c,bounds,_⟩,total⟩ := run.binRun.color
  by_cases em : s.words.toFinset = ∅
  · simp [em]
  · obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr em
    have h := bounds w hw
    omega
theorem restWords (mode : Bool) (ws : List Nat) (a b : Nat) :
    (rest (bank mode ws) a b).map Prod.fst = ws.filter (fun w => w != a && w != b) := by
  induction ws with
  | nil => simp [rest,bank]
  | cons w ws ih =>
    by_cases hit : w != a && w != b
    · simpa [bank,rest,hit] using congrArg (List.cons w) ih
    · simpa [bank,rest,hit] using ih
theorem childSize {ws : List Nat} {z a b : Nat} (nd : ws.Nodup)
    (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws) (ka kb : Bool) (mode : Bool) :
    (child ws z a b ka kb).toFinset.card =
      count (rest (bank mode ws) a b).length a b ka kb := by
  let tail := ws.filter (fun v => v != a && v != b)
  let S := tail.toFinset
  have lengthEq : (rest (bank mode ws) a b).length = tail.length := by
    simpa [tail] using congrArg List.length (restWords mode ws a b)
  rw [lengthEq]
  have seteq : (child ws z a b ka kb).toFinset =
      insert z (CircuitNormalization.optional (CircuitNormalization.optional S (kb && a != b) b) (ka && (a != b || kb)) a) := by
    ext i
    by_cases ea : i=a <;> by_cases eb : i=b <;> cases ka <;> cases kb <;>
      by_cases eq : a=b <;> simp_all [List.mem_toFinset,memChild,CircuitNormalization.optional,S,tail]
  rw [seteq]
  have na : a∉S := by simp [S,tail]
  have nb : b∉S := by simp [S,tail]
  have nz : z∉S := by simp [S,tail,fresh]
  have nza : z≠a := by rintro rfl;exact fresh ha
  have nzb : z≠b := by rintro rfl;exact fresh hb
  have card : S.card = tail.length := List.toFinset_card_of_nodup (nd.filter _)
  by_cases eq : a=b
  · subst b
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,count,Finset.card_insert_of_notMem]
  · have neB : (a != b) = true := bne_iff_ne.mpr eq
    simp only [count,neB]
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,Finset.card_insert_of_notMem] <;> omega
private theorem inCombine {x : Nat × Nat} {ds : List (Nat × Nat)} {j : Nat} (mem : x∈ds)
    (high : x.2.testBit j = true) : (combine ds).testBit j = true := by
  induction ds with
  | nil => simp at mem
  | cons q ds ih =>
    rcases List.mem_cons.mp mem with same|tail
    · subst q; simp [combine,Nat.testBit_or,high]
    · simp only [combine,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr (ih tail)
def flagsMask (base zmask amask bmask : Nat) (ka kb : Bool) :=
  base ||| zmask ||| reserve ka amask ||| reserve kb bmask
private theorem ifCovered {ws : List Nat} {z a b j : Nat} {ka kb mode : Bool}
    {v : Nat} (mem : v∈child ws z a b ka kb) (high : (mask mode v).testBit j=true) :
    (flagsMask (combine (rest (bank mode ws) a b)) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j=true := by
  simp only [flagsMask,Nat.testBit_or,Bool.or_eq_true]
  rcases (memChild.mp mem) with hz | ⟨hw,sa,sb⟩
  · exact Or.inl (Or.inl (Or.inr (hz ▸ high)))
  · by_cases ea : v=a
    · have k := sa.resolve_left (not_not.mpr ea)
      exact Or.inl (Or.inr (by simpa [reserve,k,←ea] using high))
    by_cases eb : v=b
    · have k := sb.resolve_left (not_not.mpr eb)
      exact Or.inr (by simpa [reserve,k,←eb] using high)
    have hm : (v,mask mode v) ∈ rest (bank mode ws) a b := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨v,hw,rfl⟩,by simp [ea,eb]⟩
    exact Or.inl (Or.inl (Or.inl (inCombine hm high)))
private theorem maskCut {ws : List Nat} {z a b maskAll : Nat} {ka kb mode : Bool}
    (cover : ∀ (v j : Nat), v∈child ws z a b ka kb → (mask mode v).testBit j=true → maskAll.testBit j=true)
    (cut : (Matrix.sparseTarget &&& maskAll)  !=  Matrix.sparseTarget) :
    Matrix.cuts mode (child ws z a b ka kb)=true := by
  apply bne_iff_ne.mpr
  intro bad
  apply bne_iff_ne.mp cut
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases yes : Matrix.sparseTarget.testBit j=true
  · have eq := congrArg (fun n:Nat=>n.testBit j) bad
    simp only [Nat.testBit_and,yes,Bool.true_and] at eq
    have locate {xs : List Nat} (ok : (Matrix.bad mode xs).testBit j=true) :
        ∃ v∈xs,(mask mode v).testBit j=true := by
      induction xs with
      | nil => simp [Matrix.bad] at ok
      | cons v vs ih =>
        rw [Matrix.bad,Nat.testBit_or,Bool.or_eq_true] at ok
        rcases ok with first|t
        · exact ⟨v,by simp,first⟩
        · obtain ⟨u,hu,ok⟩ := ih t;exact ⟨u,List.mem_cons_of_mem _ hu,ok⟩
    obtain ⟨v,hv,on⟩ := locate eq
    simp [yes,cover v j hv on]
  · cases bx : Matrix.sparseTarget.testBit j <;> simp_all
def bothFlags : List (Bool × Bool) := keepFlags.flatMap (fun a => keepFlags.map (fun b => (a,b)))
def oneFlags : List (Bool × Bool) := keepFlags.map (fun k => (k,k))
end MorningSuffix.Fused
namespace Inherit
open CircuitNormalization SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity
def Dep (a b z : Nat) : Prop :=
  ∀ r q, full.testBit r = true → full.testBit q = true →
    a.testBit r = a.testBit q → b.testBit r = b.testBit q → z.testBit r = z.testBit q
theorem depUnary (a : Nat) : Dep a a (inverter full a) := by
  intro r q hr hq same _
  simp [inverter,Nat.testBit_and,Nat.testBit_xor,hr,hq,same]
theorem depBinary (a b : Nat) (op : Bool) : Dep a b (gateOut full op a b) := by
  intro r q hr hq ea eb
  cases op <;> simp [gateOut,Nat.testBit_and,Nat.testBit_or,hr,hq,ea,eb]
theorem senseLift {ws : List Nat} {z a b w r : Nat} {ka kb : Bool}
    (ha : a∈ws) (hb : b∈ws) (dep : Dep a b z) (aw : w≠a) (bw : w≠b)
    (sen : Sense full target ws.toFinset w r) : Sense full target (child ws z a b ka kb).toFinset w r := by
  obtain ⟨hr,q,hq,out,quiet⟩ := sen
  refine ⟨hr,q,hq,out,?_⟩
  intro h mem ne
  rcases memChild.mp (List.mem_toFinset.mp mem) with eq | ⟨inside,_,_⟩
  · subst h
    exact dep r q hr hq (quiet _ (List.mem_toFinset.mpr ha) aw.symm) (quiet _ (List.mem_toFinset.mpr hb) bw.symm)
  · exact quiet h (List.mem_toFinset.mpr inside) ne
def labels (ws : List Nat) :=
  let ds := Matrix.difTable ws
  (ws.map (fun w => (w,Matrix.sensitive ds w))).filter (fun p => Matrix.bothSigns p.1 p.2)
theorem labelSpec {ws : List Nat} {p : Nat × Nat} (h : p ∈ labels ws) :
    p.1∈ws ∧ Binate full target ws.toFinset p.1 ∧ p.2=Matrix.sensitive (Matrix.difTable ws) p.1 := by
  obtain ⟨source,marked⟩ := List.mem_filter.mp h
  obtain ⟨w,mem,eq⟩ := List.mem_map.mp source
  subst p
  exact ⟨mem,Matrix.bothSigns_sound marked,rfl⟩
def apartFrom (a b w : Nat) := w != a && w != b
def score (ws : List Nat) (a b : Nat) : Nat :=
  let ls := (labels ws).filter (fun p => apartFrom a b p.1)
  if ls.any (fun p => ls.any (fun q => decide (p.1<q.1) && sensorEdge p q)) then 2
  else if ls.isEmpty then 0 else 1
theorem fits {ws : List Nat} {z a b bin inv : Nat} {ka kb : Bool}
    (ha : a∈ws) (hb : b∈ws) (dep : Dep a b z)
    (pos : Possible full target ⟨child ws z a b ka kb,bin,inv⟩) :
    (child ws z a b ka kb).toFinset.card+score ws a b≤bin+1 := by
  let ls := (labels ws).filter (fun p => apartFrom a b p.1)
  let W := (child ws z a b ka kb).toFinset
  have base := Fused.possibleCard pos
  change W.card ≤ bin+1 at base
  obtain ⟨n,u,fit,_,run⟩ := pos
  change n ≤ bin at fit
  obtain ⟨m,c,small,apart,positive,total⟩ := run.binRun.markedColor
  change m+W.card≤n+2 at total
  have fact (p : Nat × Nat) (h : p∈ls) : p.1∈W ∧ Binate full target W p.1 ∧
      (∀ r, Sense full target ws.toFinset p.1 r → Sense full target W p.1 r) ∧
      p.2=Matrix.sensitive (Matrix.difTable ws) p.1 := by
    obtain ⟨label,avoids⟩ := List.mem_filter.mp h
    obtain ⟨used,⟨r,q,sr,sq,eq,diff⟩,value⟩ := labelSpec label
    obtain ⟨wa,wb⟩ : p.1≠a ∧ p.1≠b := by simpa [apartFrom] using avoids
    have lift (r : Nat) := senseLift (ka:=ka) (kb:=kb) (r:=r) ha hb dep wa wb
    exact ⟨List.mem_toFinset.mpr (memChild.mpr (Or.inr ⟨used,Or.inl wa,Or.inl wb⟩)),⟨r,q,lift _ sr,lift _ sq,eq,diff⟩,lift,value⟩
  change W.card+(if ls.any (fun p => ls.any (fun q => decide (p.1<q.1) && sensorEdge p q)) then 2 else if ls.isEmpty then 0 else 1) ≤ bin+1
  split
  next hit =>
    obtain ⟨p,hp,k⟩ := List.any_eq_true.mp hit
    obtain ⟨q,hq,k⟩ := List.any_eq_true.mp k
    obtain ⟨ord,edge⟩ := Bool.and_eq_true_iff.mp k
    have ne := Nat.ne_of_lt (of_decide_eq_true ord)
    obtain ⟨pm,pmark,pLift,pVal⟩ := fact p hp
    obtain ⟨qm,qmark,qLift,qVal⟩ := fact q hq
    have form : sensorEdge (p.1,Matrix.sensitive (Matrix.difTable ws) p.1) (q.1,Matrix.sensitive (Matrix.difTable ws) q.1) = true := by
      simpa only [←pVal,←qVal,Prod.eta] using edge
    obtain ⟨_,r,s,pr,qr,ps,qs,diff⟩ := Matrix.matrixEdge_sound ne form
    have c1 := small _ pm
    have c2 := small _ qm
    have n1 := positive _ pm pmark
    have n2 := positive _ qm qmark
    have distinct := apart _ pm _ qm ⟨ne,r,s,pLift _ pr,qLift _ qr,pLift _ ps,qLift _ qs,diff⟩
    omega
  next =>
    split
    · omega
    next used =>
      have existsMem : ∃ p, p∈ls := by
        cases h : ls with
        | nil => simp [h] at used
        | cons p ps => exact ⟨p,by simp⟩
      obtain ⟨p,h⟩ := existsMem
      obtain ⟨pm,mark,_⟩ := fact p h
      have hi := small _ pm
      have lo := positive _ pm mark
      omega
end Inherit
namespace MorningSuffix.Fused
open CircuitNormalization SixInputPrefix
def flags (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat)
    (pairs : List (Bool × Bool)) : List State :=
  let tail := rest ds a.1 b.1
  let base := combine tail
  let zm := mask (inv==0) z
  let nd := decide ws.Nodup
  let score := Inherit.score ws a.1 b.1
  pairs.filterMap fun k =>
    if nd && decide (bin+1<count tail.length a.1 b.1 k.1 k.2 + score) then none
    else if (Matrix.sparseTarget &&& flagsMask base zm a.2 b.2 k.1 k.2) != Matrix.sparseTarget then none
    else some ⟨child ws z a.1 b.1 k.1 k.2,bin,inv⟩
theorem emit {ws : List Nat} {bin inv a b z : Nat} {ka kb : Bool} {ps : List (Bool × Bool)}
    (mem : (ka,kb)∈ps) (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws)
    (dep : Inherit.Dep a b z) (pos : Possible full target ⟨child ws z a b ka kb,bin,inv⟩) :
    (⟨child ws z a b ka kb,bin,inv⟩ : State) ∈ flags ws bin inv (bank (inv==0) ws)
      (a,mask (inv==0) a) (b,mask (inv==0) b) z ps := by
  apply List.mem_filterMap.mpr
  refine ⟨(ka,kb),mem,?_⟩
  simp only [flags]
  split
  next denied =>
    obtain ⟨nd,large⟩ := Bool.and_eq_true_iff.mp denied
    have card := Inherit.fits ha hb dep pos
    rw [childSize (of_decide_eq_true nd) ha hb fresh ka kb (inv==0)] at card
    have greater := of_decide_eq_true large
    omega
  next good =>
    split
    next cut =>
      apply False.elim
      exact Matrix.cutsSound (s:=⟨child ws z a b ka kb,bin,inv⟩) (maskCut (fun _ _ m h => ifCovered m h) cut) pos
    next => rfl
theorem fresh_allowed {ws : List Nat} {z : Nat} (h : allowed full ws z=true) : z∉ws := by
  have := (Bool.and_eq_true_iff.mp h).2
  simpa [List.contains_iff_mem] using this
theorem bank_mem {ws : List Nat} (mode : Bool) {a : Nat} (ha : a∈ws) : (a,mask mode a)∈bank mode ws :=
  List.mem_map.mpr ⟨a,ha,rfl⟩
end MorningSuffix.Fused
namespace SixInputCompact
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity
def wordsFor (words : List Nat) (mask : Nat) : List Nat :=
  words.zipIdx.filterMap fun p => if mask.testBit p.2 then some p.1 else none
structure Codebook where
  lengths : List Nat
  symbols : Array Nat
def extractRows : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => v % 64 :: extractRows k (v/64)
def packedHint (s : State) (code : Nat) : Bool :=
  if code % 4 == 1 then
    Matrix.matrixClique s.words (wordsFor s.words (code/4)) s.bin
  else if code % 4 == 3 then
    Matrix.binateClique s.words (wordsFor s.words (code/4)) s.bin
  else
    let rs := extractRows (2*(2^s.inv)) (code/4)
    chainB full s.words (rs.headD 0) rs.tail && decide (2^s.inv ≤ successiveDrops target (rs.headD 0) rs.tail)
theorem packedHint_sound {s : State} {code : Nat} (pass : packedHint s code = true) : ¬Possible full target s := by
  unfold packedHint at pass
  split at pass
  · exact Matrix.matrixClique_sound pass
  · split at pass
    · exact Matrix.binateClique_sound pass
    · rintro ⟨b,u,_,ufit,run⟩
      obtain ⟨chain,high⟩ := Bool.and_eq_true_iff.mp pass
      have lo := of_decide_eq_true high
      have hi := checked_chain_bound run chain
      have le : 2^u ≤ 2^s.inv := Nat.pow_le_pow_right (by decide) ufit
      omega
end SixInputCompact
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace Scheduled
open SixInputPrefix CircuitNormalization MorningSuffix
open PEqualNP.Outside.V_meta_127808__k14
def binary (a b : Nat) : Finset Nat :=
  ({gateOut full false a b,gateOut full true a b} : Finset Nat).filter (fun z => z≠0 ∧ z≠full)
def unary (a : Nat) : Finset Nat :=
  ({inverter full a} : Finset Nat).filter (fun z => z≠0 ∧ z≠full)
def ordered (ls a b z : Nat) : Prop := ls=0 ∨ ls=a ∨ ls=b ∨ ls<z
inductive Trace : Nat → Nat → Nat → Finset Nat → Prop
  | done (ls) : Trace ls 0 0 {target}
  | unary {ls b u tail} (a : Nat) (ka : Bool)
      (order : ordered ls a a (inverter full a))
      (na : a ∉ tail) (fresh : inverter full a ∉ insert a tail)
      (useful : Nonconstant full (inverter full a))
      (next : Trace (inverter full a) b u (insert (inverter full a) (CircuitNormalization.optional tail ka a))) :
      Trace ls b (u+1) (insert a tail)
  | binary {ls n u tail} (a b : Nat) (op ka kb : Bool)
      (order : ordered ls a b (gateOut full op a b))
      (ne : a≠b) (na : a∉tail) (nb : b∉tail)
      (fresh : gateOut full op a b ∉ insert a (insert b tail))
      (useful : Nonconstant full (gateOut full op a b))
      (next : Trace (gateOut full op a b) n u (insert (gateOut full op a b) (CircuitNormalization.optional (CircuitNormalization.optional tail kb b) ka a))) :
      Trace ls (n+1) u (insert a (insert b tail))
theorem forget {ls n u S} (tr : Trace ls n u S) : TwoRun full target n u S := by
  induction tr with
  | done => exact .done
  | unary a k _ na fresh useful _ ih => exact .unary a k na fresh useful ih
  | binary a b op ka kb _ ne na nb fresh useful _ ih => exact .binary a b op ka kb ne na nb fresh useful ih
theorem plain {n u S} (tr : TwoRun full target n u S) : Run full target (n+u) S := by
  induction tr with
  | done => exact .done
  | unary a k na fresh useful _ ih => exact .unary a k na fresh useful ih
  | binary a b op ka kb ne na nb fresh useful _ ih => simpa [Nat.succ_add] using Run.binary a b op ka kb ne na nb fresh useful ih
theorem toBuild {n u S} (tr : TwoRun full target n u S) : Por.build binary unary target (n+u) S := by
  induction tr with
  | done => simp [Por.build]
  | unary a k na fresh useful _ ih =>
    apply Or.inr
    apply Or.inr
    refine ⟨a,by simp,inverter full a,by simpa [unary,Nonconstant] using useful,Por.build_subset ih ?_⟩
    apply Finset.insert_subset_insert
    cases k <;> simp [CircuitNormalization.optional]
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    rw [Nat.succ_add]
    apply Or.inr
    apply Or.inl
    refine ⟨a,by simp,b,by simp,ne,gateOut full op a b,?_,Por.build_subset ih ?_⟩
    · cases op <;> simp_all [binary,Nonconstant]
    · apply Finset.insert_subset_insert
      cases ka <;> cases kb <;> simp [CircuitNormalization.optional]
      intro x hx
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
theorem choose {ls zs S} (tr : Por.livePor binary unary target ls zs S) :
    ∃ n u, n+u=zs.length ∧ Trace ls n u S := by
  induction zs generalizing ls S with
  | nil =>
    change S={target} at tr
    exact ⟨0,0,rfl,tr ▸ Trace.done ls⟩
  | cons z zs ih =>
    obtain ⟨S',⟨args,rest,op,ord,fresh,old,new⟩,tail⟩ := tr
    obtain ⟨n,u,len,path⟩ := ih tail
    subst S'
    rcases op with ⟨a,b,ne,rfl,out⟩ | ⟨a,rfl,out⟩
    · obtain ⟨written,useful⟩ := Finset.mem_filter.mp out
      have cases : ∃ op, z = gateOut full op a b := by
        rcases Finset.mem_insert.mp written with eq|eq
        · exact ⟨false,eq⟩
        · exact ⟨true,Finset.mem_singleton.mp eq⟩
      obtain ⟨code,rfl⟩ := cases
      let t := (rest.erase a).erase b
      let ka := decide (a∈rest)
      let kb := decide (b∈rest)
      have before : S = insert a (insert b t) := by
        rw [old]
        ext x
        by_cases x=a <;> by_cases x=b <;> simp_all [t]
      have after : rest=CircuitNormalization.optional (CircuitNormalization.optional t kb b) ka a := by
        ext x
        by_cases x=a <;> by_cases x=b <;> by_cases a∈rest <;> by_cases b∈rest <;> simp_all [t,ka,kb,CircuitNormalization.optional]
      have good : ordered ls a b (gateOut full code a b) := by simpa [ordered,or_assoc] using ord
      refine ⟨n+1,u,by simp only [List.length_cons]; omega,?_⟩
      rw [before]
      exact .binary a b code ka kb good ne (by simp [t]) (by simp [t]) (before ▸ fresh) useful (after ▸ path)
    · obtain ⟨written,useful⟩ := Finset.mem_filter.mp out
      obtain rfl := Finset.mem_singleton.mp written
      let t := rest.erase a
      let ka := decide (a∈rest)
      have before : S=insert a t := by
        rw [old]
        ext x
        by_cases x=a <;> simp_all [t]
      have after : rest=CircuitNormalization.optional t ka a := by
        ext x
        by_cases x=a <;> by_cases a∈rest <;> simp_all [t,ka,CircuitNormalization.optional]
      have good : ordered ls a a (inverter full a) := by simpa [ordered,or_assoc] using ord
      refine ⟨n,u+1,by simp only [List.length_cons]; omega,?_⟩
      rw [before]
      exact .unary a ka good (by simp [t]) (before ▸ fresh) useful (after ▸ path)
theorem schedule {b u : Nat} (tr : TwoRun full target b u roots.toFinset) :
    ∃ n v, n+v≤b+u ∧ Trace 0 n v roots.toFinset := by
  obtain ⟨zs,le,S,sub,h⟩ := Por.exists_min_por (toBuild tr)
  obtain ⟨n,v,len,tr⟩ := choose h
  have essential : ∀ x ∈ roots, ∃ i j : Fin 32, target.testBit i.val ≠ target.testBit j.val ∧
      ∀ w∈roots,w≠x → w.testBit i.val=w.testBit j.val := by decide
  have all : ∀ p : Fin 32, full.testBit p.val=true := by decide
  have eq := root_live (plain (forget tr)) (fun w mem => List.mem_toFinset.mp (sub mem)) (fun w mem => by
    obtain ⟨r,q,out,left⟩ := essential w mem
    exact ⟨r.val,q.val,(all r).trans (all q).symm,out,left⟩)
  exact ⟨n,v,by omega,eq ▸ tr⟩
end Scheduled
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace Scheduled
open SixInputPrefix CircuitNormalization MorningSuffix
structure Node where
  core : State
  last : Nat
  deriving BEq, DecidableEq
def Fits (p : Node) : Prop :=
  ∃ b u, b≤p.core.bin ∧ u≤p.core.inv ∧ Trace p.last b u p.core.words.toFinset
theorem possible {p : Node} (fit : Fits p) : Possible full target p.core := by
  obtain ⟨b,u,hb,hu,r⟩ := fit
  exact ⟨b,u,hb,hu,forget r⟩
def keep (ls a b z : Nat) := ls==0 || ls==a || ls==b || decide (ls<z)
theorem keepEq {ls a b z} (h : ordered ls a b z) : keep ls a b z=true := by
  simpa [keep,ordered,or_assoc] using h
def children (p : Node) : List Node :=
  let s := p.core
  (if s.inv=0 then [] else
    let u:=s.inv-1
    let ds:=Fused.bank (u==0) s.words
    ds.flatMap fun a =>
      let z:=inverter full a.1
      if keep p.last a.1 a.1 z && allowed full s.words z then
        (Fused.flags s.words s.bin u ds a a z Fused.oneFlags).map (fun c => ⟨c,z⟩) else []) ++
  (if s.bin=0 then [] else
    let ds:=Fused.bank (s.inv==0) s.words
    ds.flatMap fun a => ds.flatMap fun b =>
      if b.1<a.1 then keepFlags.flatMap (fun op =>
        let z:=gateOut full op a.1 b.1
        if keep p.last a.1 b.1 z && allowed full s.words z then
          (Fused.flags s.words (s.bin-1) s.inv ds a b z Fused.bothFlags).map (fun c => ⟨c,z⟩) else []) else [])
theorem inUnary {p a k} (live : p.core.inv≠0) (ha : a∈p.core.words)
    (ok : allowed full p.core.words (inverter full a)=true) (ord : ordered p.last a a (inverter full a))
    (pos : Possible full target ⟨child p.core.words (inverter full a) a a k k,p.core.bin,p.core.inv-1⟩) :
    (⟨⟨child p.core.words (inverter full a) a a k k,p.core.bin,p.core.inv-1⟩,inverter full a⟩ : Node)∈children p := by
  apply List.mem_append_left
  simp only [live,ite_false]
  apply List.mem_flatMap.mpr
  refine ⟨(a,Fused.mask ((p.core.inv-1)==0) a), Fused.bank_mem _ ha, ?_⟩
  simp only [keepEq ord,ok,Bool.true_and,ite_true]
  apply List.mem_map.mpr
  have hk : k ∈ keepFlags := by cases k <;> decide
  exact ⟨_, Fused.emit (List.mem_map.mpr ⟨k,hk,rfl⟩) ha ha (Fused.fresh_allowed ok) (Inherit.depUnary a) pos,rfl⟩
theorem inBinaryLt {p a b op ka kb} (live : p.core.bin≠0) (ha : a∈p.core.words) (hb : b∈p.core.words)
    (lt : b<a) (ok : allowed full p.core.words (gateOut full op a b)=true) (ord : ordered p.last a b (gateOut full op a b))
    (pos : Possible full target ⟨child p.core.words (gateOut full op a b) a b ka kb,p.core.bin-1,p.core.inv⟩) :
    (⟨⟨child p.core.words (gateOut full op a b) a b ka kb,p.core.bin-1,p.core.inv⟩,gateOut full op a b⟩ : Node)∈children p := by
  apply List.mem_append_right
  simp only [live,ite_false]
  apply List.mem_flatMap.mpr
  refine ⟨(a,Fused.mask (p.core.inv==0) a),Fused.bank_mem _ ha,List.mem_flatMap.mpr
    ⟨(b,Fused.mask (p.core.inv==0) b),Fused.bank_mem _ hb,?_⟩⟩
  simp only [lt,ite_true]
  apply List.mem_flatMap.mpr
  have flags (k : Bool) : k∈keepFlags := by cases k <;> decide
  refine ⟨op,flags op,?_⟩
  simp only [keepEq ord,ok,Bool.true_and,ite_true]
  apply List.mem_map.mpr
  exact ⟨_,Fused.emit (List.mem_flatMap.mpr ⟨ka,flags ka,List.mem_map.mpr ⟨kb,flags kb,rfl⟩⟩)
    ha hb (Fused.fresh_allowed ok) (Inherit.depBinary a b op) pos,rfl⟩
theorem opSwap (op : Bool) (a b : Nat) : gateOut full op b a=gateOut full op a b := by
  cases op <;> simp [gateOut,Nat.and_comm,Nat.or_comm]
theorem kidsSwap (l : List Nat) (w a b : Nat) (ka kb : Bool) : child l w b a kb ka=child l w a b ka kb := by
  simp only [child,Bool.and_comm]
theorem inBinary {p a b op ka kb} (live : p.core.bin≠0) (ha : a∈p.core.words) (hb : b∈p.core.words)
    (ne : a≠b) (ok : allowed full p.core.words (gateOut full op a b)=true) (ord : ordered p.last a b (gateOut full op a b))
    (pos : Possible full target ⟨child p.core.words (gateOut full op a b) a b ka kb,p.core.bin-1,p.core.inv⟩) :
    (⟨⟨child p.core.words (gateOut full op a b) a b ka kb,p.core.bin-1,p.core.inv⟩,gateOut full op a b⟩ : Node)∈children p := by
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · have order : ordered p.last b a (gateOut full op b a) := by simpa only [opSwap op a b,ordered,or_left_comm,or_comm,or_assoc] using ord
    have member := inBinaryLt (op:=op) (ka:=kb) (kb:=ka) live hb ha lt (by simpa only [opSwap op a b] using ok) order
      (by simpa only [opSwap op a b,kidsSwap _ _ a b ka kb] using pos)
    simpa only [opSwap op a b,kidsSwap _ _ a b ka kb] using member
  · exact inBinaryLt live ha hb lt ok ord pos
theorem unaryWords {S : Finset Nat} {l : List Nat} {a w : Nat} {keep : Bool}
    (eq : l.toFinset = insert a S) (missing : a ∉ S) :
    (child l w a a keep keep).toFinset = insert w (CircuitNormalization.optional S keep a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases keep <;> by_cases same : x=a <;> simp_all [CircuitNormalization.optional]
theorem binaryWords {S : Finset Nat} {l : List Nat} {a b w : Nat} {ka kb : Bool}
    (eq : l.toFinset = insert a (insert b S)) (ne : a ≠ b) (na : a ∉ S) (nb : b ∉ S) :
    (child l w a b ka kb).toFinset = insert w (CircuitNormalization.optional (CircuitNormalization.optional S kb b) ka a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases ka <;> cases kb <;> by_cases sa : x=a <;> by_cases sb : x=b <;> simp_all [CircuitNormalization.optional,or_comm,or_left_comm]
theorem allowedIf {ws : List Nat} {z} (nc : Nonconstant full z) (fresh : z∉ws.toFinset) :
    allowed full ws z=true := by
  have outside : z∉ws := by simpa using fresh
  simp [allowed,outside,nc.1,nc.2]
theorem step {p : Node} {ls b u S} (tr : Trace ls b u S) (repr : p.core.words.toFinset=S)
    (prior : ls=p.last) (bh : b≤p.core.bin) (uh : u≤p.core.inv) :
    doneAt target p.core=true ∨ ∃ q∈children p, Fits q := by
  cases tr with
  | done =>
    left
    have h : target ∈ p.core.words := by rw [←List.mem_toFinset,repr]; simp
    have all (x : Nat) (hx : x∈p.core.words) : (x==target)=true := by
      rw [←List.mem_toFinset,repr] at hx
      exact beq_iff_eq.mpr (Finset.mem_singleton.mp hx)
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr h,List.all_eq_true.mpr all⟩
  | unary a k ord na fresh nc run =>
    right
    have ha : a∈p.core.words := by rw [←List.mem_toFinset,repr]; simp
    let q : Node := ⟨⟨child p.core.words (inverter full a) a a k k,p.core.bin,p.core.inv-1⟩,inverter full a⟩
    have has : Fits q := ⟨_,_,bh,by change _ ≤ p.core.inv-1; omega,(unaryWords repr na).symm ▸ run⟩
    exact ⟨q,inUnary (by omega) ha (allowedIf nc (repr ▸ fresh)) (prior ▸ ord) (possible has),has⟩
  | binary a b op ka kb ord ne na nb fresh nc run =>
    right
    have ha : a∈p.core.words := by rw [←List.mem_toFinset,repr]; simp
    have hb : b∈p.core.words := by rw [←List.mem_toFinset,repr]; simp
    let q : Node := ⟨⟨child p.core.words (gateOut full op a b) a b ka kb,p.core.bin-1,p.core.inv⟩,gateOut full op a b⟩
    have has : Fits q := ⟨_,_,by change _ ≤ p.core.bin-1; omega,uh,(binaryWords repr ne na nb).symm ▸ run⟩
    exact ⟨q,inBinary (by omega) ha hb ne (allowedIf nc (repr ▸ fresh)) (prior ▸ ord) (possible has),has⟩
theorem complete {p : Node} (h : Fits p) : doneAt target p.core=true ∨ ∃ q∈children p, Fits q := by
  obtain ⟨_,_,bh,uh,tr⟩ := h
  exact step tr rfl rfl bh uh
end Scheduled
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace GReport
open SixInputPrefix SixInputCompact MorningSuffix
def sensors (l : List Nat) : List (Nat × Nat) :=
  let ds := Matrix.difTable l
  (l.map fun w => (w,Matrix.sensitive ds w)).filter fun a => Matrix.bothSigns a.1 a.2
def autoCut (s : State) : Bool :=
  decide s.words.Nodup && (let ms := sensors s.words
    if s.bin < s.words.length then !ms.isEmpty
    else if s.bin = s.words.length then
      ms.any fun a => ms.any fun b => decide (a.1 < b.1) && sensorEdge a b
    else false)
theorem memSensors {x : Nat × Nat} {l : List Nat} (h : x ∈ sensors l) :
    x.1 ∈ l ∧ x.2 = Matrix.sensitive (Matrix.difTable l) x.1 ∧ Matrix.bothSigns x.1 x.2 = true := by
  obtain ⟨mapped, marked⟩ := List.mem_filter.mp h
  obtain ⟨w, hw, e⟩ := List.mem_map.mp mapped
  subst x
  exact ⟨hw,rfl,marked⟩
theorem autoSound {s : State} (h : autoCut s = true) : ¬Possible full target s := by
  obtain ⟨nd,pass⟩ := Bool.and_eq_true_iff.mp h
  have nd := of_decide_eq_true nd
  dsimp only at pass
  split at pass
  next hb =>
    obtain ⟨a,ha⟩ : ∃ a, a ∈ sensors s.words := by
      cases eq : sensors s.words with
      | nil => simp [eq] at pass
      | cons a l => exact ⟨a,by simp⟩
    obtain ⟨hw,he,mark⟩ := memSensors ha
    rw [he] at mark
    have size : s.bin+1 < s.words.length+1 := by omega
    apply Matrix.binateClique_sound (vs := [a.1])
    simp [Matrix.binateClique,nd,hw,size,mark]
  next =>
    split at pass
    next hb =>
      obtain ⟨a,ha,hb1⟩ := List.any_eq_true.mp pass
      obtain ⟨b,hb2,ab⟩ := List.any_eq_true.mp hb1
      obtain ⟨alt,e⟩ := Bool.and_eq_true_iff.mp ab
      have lt := of_decide_eq_true alt
      obtain ⟨ha',ae,ma⟩ := memSensors ha
      obtain ⟨hb',be,mb⟩ := memSensors hb2
      have edge : sensorEdge (a.1,Matrix.sensitive (Matrix.difTable s.words) a.1) (b.1,Matrix.sensitive (Matrix.difTable s.words) b.1) = true := by
        rw [←ae,←be]
        exact e
      rw [ae] at ma
      rw [be] at mb
      have size : s.bin+1 < s.words.length+2 := by omega
      have ne : a.1 ≠ b.1 := by omega
      apply Matrix.binateClique_sound (vs := [a.1,b.1])
      simp [Matrix.binateClique,nd,ha',hb',size,ma,mb,ne,show a.1 ≤ b.1 by omega,edge]
    next => contradiction
end GReport
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace PairCache
open SixInputPrefix MorningSuffix CircuitNormalization Scheduled

def materialize {α : Type} (ps : List (Nat × Nat)) (f : List (Nat × Nat) → α) : α :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → α) → α) (fun g => g [])
    (fun p _ next g => Matrix.forceN p.2 fun x => next (fun rest => g ((p.1,x)::rest))) ps) f

theorem materializeEq {α : Type} (ps : List (Nat × Nat)) (f : List (Nat × Nat) → α) : materialize ps f=f ps := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    change Matrix.forceN p.2 (fun x => materialize ps (fun rest => f ((p.1,x)::rest))) = _
    rw [Matrix.forceN_eq,ih]

def pairData {α : Type} (use : Bool) (ws : List Nat) (ds : List (Nat × Nat)) (a b : Nat)
    (f : Nat → Nat → Nat → α) : α :=
  let tail := Fused.rest ds a b
  let base := Fused.combine tail
  let score := Inherit.score ws a b
  if use then Matrix.forceN base fun x => Matrix.forceN tail.length fun n => Matrix.forceN score (f x n)
  else f base tail.length score

theorem pairDataEq {α : Type} (use : Bool) (ws : List Nat) (ds : List (Nat × Nat)) (a b : Nat) (f : Nat → Nat → Nat → α) :
    pairData use ws ds a b f=f (Fused.combine (Fused.rest ds a b)) (Fused.rest ds a b).length (Inherit.score ws a b) := by
  cases use <;> simp [pairData,Matrix.forceN_eq]

def flags (nc : Bool) (base n score : Nat) (ws : List Nat) (bin inv : Nat) (a b : Nat × Nat) (z : Nat) (pairs : List (Bool × Bool)) : List State :=
  Matrix.forceN (Fused.mask (inv==0) z) fun zm =>
    Matrix.forceN (base ||| zm) fun both =>
    pairs.filterMap fun k =>
      if nc && decide (bin+1<Fused.count n a.1 b.1 k.1 k.2 + score) then none
      else if (Matrix.sparseTarget &&& (both ||| Fused.reserve k.1 a.2 ||| Fused.reserve k.2 b.2)) != Matrix.sparseTarget then none
      else some ⟨child ws z a.1 b.1 k.1 k.2,bin,inv⟩

def children (p : Node) : List Node :=
  let s:=p.core
  let nd:=decide s.words.Nodup
  (if s.inv=0 then [] else
    let u:=s.inv-1
    materialize (Fused.bank (u==0) s.words) fun ds =>
    ds.flatMap fun a =>
      let z:=inverter full a.1
      if keep p.last a.1 a.1 z && allowed full s.words z then
        pairData true s.words ds a.1 a.1 fun base n scr =>
        (flags nd base n scr s.words s.bin u a a z Fused.oneFlags).map (fun c => ⟨c,z⟩) else []) ++
  (if s.bin=0 then [] else
    materialize (Fused.bank (s.inv==0) s.words) fun ds =>
    ds.flatMap fun a => ds.flatMap fun b =>
      if b.1<a.1 then
        let legal z := keep p.last a.1 b.1 z && allowed full s.words z
        let wanted := legal (gateOut full false a.1 b.1) || legal (gateOut full true a.1 b.1)
        pairData wanted s.words ds a.1 b.1 fun base n scr => keepFlags.flatMap (fun op =>
          let z:=gateOut full op a.1 b.1
          if legal z then (flags nd base n scr s.words (s.bin-1) s.inv a b z Fused.bothFlags).map (fun c => ⟨c,z⟩) else []) else [])
theorem childrenEq (p : Node) : children p=Scheduled.children p := by
  simp only [children,Scheduled.children,materializeEq,pairDataEq,flags,Fused.flags,Matrix.forceN_eq,Fused.flagsMask]
  rfl
end PairCache
namespace OReport
open SixInputPrefix SixInputCompact MorningSuffix Scheduled
theorem relax {ls n u S} (tr : Trace ls n u S) : Trace 0 n u S := by
  cases tr with
  | done => exact .done 0
  | unary a k _ na fresh nc child => exact .unary a k (Or.inl rfl) na fresh nc child
  | binary a b op ka kb _ ne na nb fresh nc child => exact .binary a b op ka kb (Or.inl rfl) ne na nb fresh nc child
def matchNode (out : Option Node) (t : Node) : Bool :=
  match out with
  | none => false
  | some p => if p.last=0 then decide (p.core=t.core) else decide (p=t)
theorem linkSound {next : Nat → Option Node} {i t} (later : ∀ j q, next j=some q → ¬Fits q)
    (link : matchNode (next i) t=true) : ¬Fits t := by
  intro h
  cases out : next i with
  | none => simp [out,matchNode] at link
  | some p =>
    apply later i p out
    by_cases zero : p.last=0
    · have core : p.core=t.core := by simpa [out,matchNode,zero] using link
      obtain ⟨b,u,bh,uh,tr⟩ := h
      exact ⟨b,u,core ▸ bh,core ▸ uh,by rw [zero,core]; exact relax tr⟩
    · have eq : p=t := by simpa [out,matchNode,zero] using link
      exact eq ▸ h
def edges (book : Array Nat) (next : Nat → Option Node) (nw hw : Nat) : List Node → Nat → Bool
  | [], _ => true
  | t :: ts, data =>
    if data.testBit 0 then
      if data.testBit 1 then
        let long := data.testBit 2
        let width := if long then hw else 5
        let idx := (if long then 32 else 0) + (data >>> 3) % (2^width)
        packedHint t.core (book[idx]?.getD 0) && edges book next nw hw ts (data >>> (width+3))
      else
        matchNode (next ((data >>> 2) % (2^nw))) t && edges book next nw hw ts (data >>> (nw+2))
    else GReport.autoCut t.core && edges book next nw hw ts (data >>> 1)
theorem edgesSound {book next nw hw ts data}
    (later : ∀ i t, next i = some t → ¬Fits t)
    (ok : edges book next nw hw ts data = true) : ∀ t ∈ ts, ¬Fits t := by
  induction ts generalizing data with
  | nil => simp
  | cons t ts ih =>
    simp only [edges] at ok
    split at ok
    · split at ok
      · obtain ⟨cut, tail⟩ := Bool.and_eq_true_iff.mp ok
        exact List.forall_mem_cons.mpr ⟨fun h => packedHint_sound cut (possible h), ih tail⟩
      · obtain ⟨link, tail⟩ := Bool.and_eq_true_iff.mp ok
        exact List.forall_mem_cons.mpr ⟨linkSound later link, ih tail⟩
    · obtain ⟨cut, tail⟩ := Bool.and_eq_true_iff.mp ok
      exact List.forall_mem_cons.mpr ⟨fun h => GReport.autoSound cut (possible h), ih tail⟩
def forceWords (ws : List Nat) (f : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => Matrix.forceN w (fun v => next (fun rest => k (v :: rest)))) ws) f
theorem forceWords_eq (ws : List Nat) (f : List Nat → Bool) : forceWords ws f = f ws := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih =>
    change Matrix.forceN w (fun v => forceWords ws (fun r => f (v :: r))) = _
    rw [Matrix.forceN_eq, ih]
def rowOK (book : Array Nat) (next : Nat → Option Node) (nw hw : Nat) (s : Node) (data : Nat) :=
  Matrix.forceN s.core.bin fun b => Matrix.forceN s.core.inv fun u => Matrix.forceN s.last fun last => forceWords s.core.words fun ws =>
    let v : Node := ⟨⟨ws,b,u⟩,last⟩
    !doneAt target v.core && edges book next nw hw (PairCache.children v) data
theorem rowSound {book next nw hw s data}
    (later : ∀ i t, next i = some t → ¬Fits t)
    (ok : rowOK book next nw hw s data = true) : ¬Fits s := by
  simp only [rowOK,Matrix.forceN_eq,forceWords_eq,PairCache.childrenEq] at ok
  obtain ⟨fresh, checked⟩ := Bool.and_eq_true_iff.mp ok
  intro pos
  rcases Scheduled.complete pos with done | ⟨t, mem, h⟩
  · simp [done] at fresh
  · exact edgesSound later checked t mem h
def extra (dictionary : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => if v = 0 then [] else dictionary[(v % 1024)-1]?.getD 0 :: extra dictionary k (v >>> 10)
def stateVal (dict : Array Nat) (total z : Nat) : Node :=
  let j:=z%16
  let code:=z>>>4
  let u := code % 8
  let ws := wordsFor roots ((code >>> 3) % 32) ++ extra dict 8 (code >>> 8)
  let sorted:=ws.foldr insertWord []
  ⟨⟨sorted,total-u,u⟩,if j=0 then 0 else sorted.getD (j-1) 0⟩
def bank (dict : Array Nat) (total count width : Nat) (pages : Array Nat) (i : Nat) : Option Node :=
  if i<count then some (stateVal dict total (((pages[i/16]?.getD 0) >>> (width*(i%16))) % (2^width))) else none
def Safe (page : Nat → Option Node) (start len : Nat) :=
  ∀ i, start ≤ i → i < start+len → ∀ t, page i = some t → ¬Fits t
theorem joinSafe {p start a b} (x : Safe p start a) (y : Safe p (start+a) b) : Safe p start (a+b) := by
  intro i lo hi
  by_cases h : i < start+a
  · exact x i lo h
  · exact y i (by omega) (by omega)
def chunk (book : Array Nat) (page next : Nat → Option Node) (nw hw : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match page start with
    | none => false
    | some s =>
      let n := code % 1024
      let bits := code >>> 10
      rowOK book next nw hw s (bits % (2^n)) && chunk book page next nw hw (start+1) len (bits >>> n)
theorem chunkSafe {book page next nw hw start len code}
    (later : ∀ i t, next i = some t → ¬Fits t)
    (ok : chunk book page next nw hw start len code = true) : Safe page start len := by
  induction len generalizing start code with
  | zero => intro i lo hi; omega
  | succ l ih =>
    cases e : page start with
    | none => simp [chunk,e] at ok
    | some s =>
      obtain ⟨pass, tail⟩ := Bool.and_eq_true_iff.mp (by simpa only [chunk,e] using ok)
      intro i lo hi t get
      by_cases same : i = start
      · subst i
        rw [e] at get
        exact Option.some.inj get ▸ rowSound later pass
      · exact ih tail i (by omega) (by omega) t get
theorem afterBank {dict total count width pages}
    (safe : Safe (bank dict total count width pages) 0 count) :
    ∀ i t, bank dict total count width pages i = some t → ¬Fits t := by
  intro i t h
  by_cases sub : i<count
  · exact safe i (by omega) (by omega) t h
  · simp [bank,sub] at h
theorem noLast : ∀ (i : Nat) (t : Node), (none : Option Node)=some t → ¬Fits t := by
  intro i t h
  contradiction
end OReport
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
open SixInputPrefix SixInputCompact MorningSuffix Scheduled OReport
namespace LiteralBank
abbrev W0 : Nat := 0xf0f0f0f0
abbrev W1 : Nat := 0xaaaaaaaa
abbrev W2 : Nat := 0xffff0000
abbrev W3 : Nat := 0xcccccccc
abbrev W4 : Nat := 0xff00ff00
abbrev W5 : Nat := 0xffffff00
abbrev W6 : Nat := 0xffffaaaa
abbrev W7 : Nat := 0xfcfcfcfc
abbrev W8 : Nat := 0xf0f0f0f
abbrev W9 : Nat := 0xfffff0f0
abbrev Wa : Nat := 0xeeeeeeee
abbrev Wb : Nat := 0xffffcccc
abbrev Wc : Nat := 0x4444cccc
abbrev Wd : Nat := 0xaaaa0000
abbrev We : Nat := 0x5555ffff
abbrev Wf : Nat := 0xf0f0000
abbrev Wg : Nat := 0xfafafafa
abbrev Wh : Nat := 0xffccffcc
abbrev Wi : Nat := 0x3333ffff
abbrev Wj : Nat := 0xcccc0000
abbrev Wk : Nat := 0xa0a0a0a0
abbrev Wl : Nat := 0xffffa0a0
abbrev Wm : Nat := 0xcc00cc00
abbrev Wn : Nat := 0xfff0fff0
abbrev Wo : Nat := 0x5f5f5f5f
abbrev Wp : Nat := 0xc0c0c0c
abbrev Wq : Nat := 0xffaaffaa
abbrev Wr : Nat := 0xa0a0a0a
abbrev Ws : Nat := 0xfffcfffc
abbrev Wt : Nat := 0xcccccc00
abbrev Wu : Nat := 0xfcfccccc
abbrev Wv : Nat := 0xffffcc00
abbrev Ww : Nat := 0xf0f00000
abbrev Wx : Nat := 0xfafaaaaa
abbrev Wy : Nat := 0x303ffff
abbrev Wz : Nat := 0x88888888
abbrev WA : Nat := 0xfcfc0000
abbrev WB : Nat := 0xffccff00
abbrev WC : Nat := 0x333333ff
abbrev WD : Nat := 0xecececec
abbrev WE : Nat := 0xffffeeee
abbrev WF : Nat := 0xeeeecccc
abbrev WG : Nat := 0xffffffcc
abbrev WH : Nat := 0xfafaf0f0
abbrev WI : Nat := 0xffaaff00
abbrev WJ : Nat := 0xfcfcf0f0
abbrev WK : Nat := 0xf0fffff
abbrev WL : Nat := 0x5f5f0000
abbrev WM : Nat := 0xffffffaa
abbrev WN : Nat := 0xf0f0a0a0
abbrev WO : Nat := 0xf0f5f5f
abbrev WP : Nat := 0xfffffff0
abbrev WQ : Nat := 0x4c4c4c4c
abbrev WR : Nat := 0x5555ff00
abbrev WS : Nat := 0xf4f4fcfc
abbrev WT : Nat := 0xfefefefe
abbrev WU : Nat := 0x55550000
abbrev WV : Nat := 0xff000000
abbrev WW : Nat := 0xfffffcfc
abbrev WX : Nat := 0xffa0ffa0
abbrev WY : Nat := 0xc0ccccc
abbrev WZ : Nat := 0xfafa0000
abbrev W10 : Nat := 0xaaaaa0a0
abbrev W11 : Nat := 0x5500ff00
abbrev W12 : Nat := 0xaa00aa00
abbrev W13 : Nat := 0xa0aaaaa
abbrev W14 : Nat := 0x55555f5f
abbrev W15 : Nat := 0xc0c0c0c0
abbrev W16 : Nat := 0xffffffa0
abbrev W17 : Nat := 0x505ffff
abbrev W18 : Nat := 0xaaaa
abbrev W19 : Nat := 0x3030f0f
abbrev W1a : Nat := 0x88880000
abbrev W1b : Nat := 0xfff0ff00
abbrev W1c : Nat := 0x44444c4c
abbrev W1d : Nat := 0xcccc
abbrev W1e : Nat := 0xa0a0000
abbrev W1f : Nat := 0x3f3f3f3f
abbrev W1g : Nat := 0x7777ffff
abbrev W1h : Nat := 0x5050f0f
abbrev W1i : Nat := 0x404cccc
abbrev W1j : Nat := 0xf5f5ffff
abbrev W1k : Nat := 0xeeee0000
abbrev W1l : Nat := 0xc4c4cccc
abbrev W1m : Nat := 0xc0c0000
abbrev W1n : Nat := 0xff0fff00
abbrev W1o : Nat := 0xf3f3ffff
abbrev W1p : Nat := 0x5454fcfc
abbrev W1q : Nat := 0xffffc0c0
abbrev W1r : Nat := 0x1111ffff
abbrev W1s : Nat := 0xfffffffc
abbrev W1t : Nat := 0xffffaa00
abbrev W1u : Nat := 0xf000f000
abbrev W1v : Nat := 0xccccc0c0
abbrev W1w : Nat := 0xaaaaaa00
abbrev W1x : Nat := 0x3f3f0000
abbrev W1y : Nat := 0x3300ff00
abbrev W1z : Nat := 0x5f5f5f00
abbrev W1A : Nat := 0xaaa0aaa0
abbrev W1B : Nat := 0xe0e0e0e
abbrev W1C : Nat := 0xffff8888
abbrev W1D : Nat := 0xfcf0fcf0
abbrev W1E : Nat := 0xeeeeaaaa
abbrev W1F : Nat := 0xbbbbaaaa
abbrev W1G : Nat := 0xafafafaf
abbrev W1H : Nat := 0xffcc0000
abbrev W1I : Nat := 0xaeaeaeae
abbrev W1J : Nat := 0xa8a8a8a8
abbrev W1K : Nat := 0xf0c0f0c
abbrev W1L : Nat := 0xfefefcfc
abbrev W1M : Nat := 0x33333f3f
abbrev W1N : Nat := 0xff5fff00
abbrev W1O : Nat := 0xf0fff00
abbrev W1P : Nat := 0xffeeffee
abbrev W1Q : Nat := 0xeecceecc
abbrev W1R : Nat := 0xeeaaeeaa
abbrev W1S : Nat := 0xf0f0c0c
abbrev W1T : Nat := 0xfffcff00
abbrev W1U : Nat := 0x33330000
abbrev W1V : Nat := 0xf000f00
abbrev W1W : Nat := 0xffff0f0f
abbrev W1X : Nat := 0xfffafffa
abbrev W1Y : Nat := 0xfc00fc00
abbrev W1Z : Nat := 0xffaa0000
abbrev W20 : Nat := 0xfffff000
abbrev W21 : Nat := 0xf0f0f00
abbrev W22 : Nat := 0xff88ff00
abbrev W23 : Nat := 0xe0e0e0e0
abbrev W24 : Nat := 0xffaaaaaa
abbrev W25 : Nat := 0xffffecec
abbrev W26 : Nat := 0xfffcfff0
abbrev W27 : Nat := 0x4444eeee
abbrev W28 : Nat := 0xcfcfcfcf
abbrev W29 : Nat := 0xfffffafa
abbrev W2a : Nat := 0xcc88cc88
abbrev W2b : Nat := 0xaa88aa88
abbrev W2c : Nat := 0xfcccfccc
abbrev W2d : Nat := 0xcccc8888
abbrev W2e : Nat := 0xf0f0c0c0
abbrev W2f : Nat := 0xffff0f00
abbrev W2g : Nat := 0xcfcfcccc
abbrev W2h : Nat := 0xfefecccc
abbrev W2i : Nat := 0x5f005f00
abbrev W2j : Nat := 0xbbbbffff
abbrev W2k : Nat := 0xeeeeecec
abbrev W2l : Nat := 0x5c5c5c5c
abbrev W2m : Nat := 0xf500ff00
abbrev W2n : Nat := 0xf5f50000
abbrev W2o : Nat := 0xff55ff00
abbrev W2p : Nat := 0x5555cccc
abbrev W2q : Nat := 0xf5f5fff0
abbrev W2r : Nat := 0xf8f8f8f8
abbrev W2s : Nat := 0xfaf0faf0
abbrev W2t : Nat := 0xaa000000
abbrev W2u : Nat := 0xff00aa00
abbrev W2v : Nat := 0xaaaa8888
abbrev W2w : Nat := 0xffcccccc
abbrev W2y : Nat := 0xffff0c0c
abbrev W2z : Nat := 0xfefeaaaa
abbrev W2A : Nat := 0xfcfcecec
abbrev W2B : Nat := 0x5050f0f0
abbrev W2C : Nat := 0xffaaffa0
abbrev Q0 : List Nat := [W2]
abbrev Q1 : List Nat := [W5]
abbrev Q2 : List Nat := [W6]
abbrev Q3 : List Nat := [W9]
abbrev Q4 : List Nat := [Wb]
abbrev Q5 : List Nat := [Wl]
abbrev Q6 : List Nat := [W4]
abbrev Q7 : List Nat := [Wv]
abbrev Q8 : List Nat := [WG]
abbrev Q9 : List Nat := [WM]
abbrev Qa : List Nat := [WP]
abbrev Qb : List Nat := [WE]
abbrev Qc : List Nat := [WW]
abbrev Qd : List Nat := [W16]
abbrev Qe : List Nat := [W0]
abbrev Qf : List Nat := [W1s]
abbrev Qg : List Nat := [W1t]
abbrev Qh : List Nat := [0xffff0a0a]
abbrev Qi : List Nat := [0xffffffee]
abbrev Qj : List Nat := W4::Q0
abbrev Qk : List Nat := W2::Q1
abbrev Ql : List Nat := W2::Q2
abbrev Qm : List Nat := W2::Q3
abbrev Qn : List Nat := W2::Q4
abbrev Qo : List Nat := W6::Q1
abbrev Qp : List Nat := W4::Q2
abbrev Qq : List Nat := W0::Q0
abbrev Qr : List Nat := Wh::Q0
abbrev Qs : List Nat := Wb::Q1
abbrev Qt : List Nat := Wn::Q0
abbrev Qu : List Nat := Wq::Q0
abbrev Qv : List Nat := Ws::Q0
abbrev Qw : List Nat := W0::Q6
abbrev Qx : List Nat := W6::Q3
abbrev Qy : List Nat := WI::Q0
abbrev Qz : List Nat := W4::Q5
abbrev QA : List Nat := WB::Q0
abbrev QB : List Nat := W0::Q1
abbrev QC : List Nat := W2::Q7
abbrev QD : List Nat := W9::Q1
abbrev QE : List Nat := W2::Q5
abbrev QF : List Nat := WX::Q0
abbrev QG : List Nat := W2::Q8
abbrev QH : List Nat := W2::Qa
abbrev QI : List Nat := Wl::Qd
abbrev QJ : List Nat := W2::Qc
abbrev QK : List Nat := W6::Qb
abbrev QL : List Nat := W6::Q9
abbrev QM : List Nat := W1b::Q0
abbrev QN : List Nat := W4::Q3
abbrev QO : List Nat := Wl::Q1
abbrev QP : List Nat := W7::Q1
abbrev QQ : List Nat := W0::Q2
abbrev QR : List Nat := W2::Q9
abbrev QS : List Nat := W5::Q8
abbrev QT : List Nat := W5::Qa
abbrev QU : List Nat := W4::Q7
abbrev QV : List Nat := W3::Qe
abbrev QW : List Nat := W2::Qb
abbrev QX : List Nat := W6::Q4
abbrev QY : List Nat := WE::Q1
abbrev QZ : List Nat := W1n::Q0
abbrev Q10 : List Nat := [W2,W1q]
abbrev Q11 : List Nat := 0xffeeff00::Q0
abbrev Q12 : List Nat := 0xfffaff00::Q0
abbrev Q13 : List Nat := 0xffa0ff00::Q0
abbrev Q14 : List Nat := W0::Qj
abbrev Q15 : List Nat := W0::Qk
abbrev Q16 : List Nat := W4::Ql
abbrev Q17 : List Nat := W7::Qj
abbrev Q18 : List Nat := W4::Qm
abbrev Q19 : List Nat := W4::Qn
abbrev Q1a : List Nat := W7::Qk
abbrev Q1b : List Nat := W0::Qp
abbrev Q1c : List Nat := W4::Qk
abbrev Q1d : List Nat := W4::Qr
abbrev Q1e : List Nat := W3::Qq
abbrev Q1f : List Nat := W4::Qt
abbrev Q1g : List Nat := W0::Qo
abbrev Q1h : List Nat := Wg::Qj
abbrev Q1i : List Nat := W4::Qu
abbrev Q1j : List Nat := W2::Qo
abbrev Q1k : List Nat := W3::Qw
abbrev Q1l : List Nat := W4::Qv
abbrev Q1m : List Nat := WH::Qj
abbrev Q1n : List Nat := W0::Qy
abbrev Q1o : List Nat := W4::Qx
abbrev Q1p : List Nat := W2::Qs
abbrev Q1q : List Nat := WT::Qj
abbrev Q1r : List Nat := W0::Qz
abbrev Q1s : List Nat := Wh::Ql
abbrev Q1t : List Nat := WJ::Qj
abbrev Q1u : List Nat := W0::QA
abbrev Q1v : List Nat := W4::QE
abbrev Q1w : List Nat := Wu::Qj
abbrev Q1x : List Nat := W3::QB
abbrev Q1y : List Nat := Wn::Ql
abbrev Q1z : List Nat := W4::QJ
abbrev Q1A : List Nat := W4::QC
abbrev Q1B : List Nat := Wx::Qj
abbrev Q1C : List Nat := W0::Qs
abbrev Q1D : List Nat := WS::Qj
abbrev Q1E : List Nat := Wg::Qk
abbrev Q1F : List Nat := W0::QF
abbrev Q1G : List Nat := Ws::Ql
abbrev Q1H : List Nat := WV::Qj
abbrev Q1I : List Nat := Wh::Qm
abbrev Q1J : List Nat := W4::Qo
abbrev Q1K : List Nat := W1::Qq
abbrev Q1L : List Nat := W1::QV
abbrev Q1M : List Nat := W4::QW
abbrev Q1N : List Nat := W2::QD
abbrev Q1O : List Nat := W0::QM
abbrev Q1P : List Nat := W3::QQ
abbrev Q1Q : List Nat := W4::QR
abbrev Q1R : List Nat := W4::QH
abbrev Q1S : List Nat := W2::QK
abbrev Q1T : List Nat := W2::QL
abbrev Q1U : List Nat := W1L::Qj
abbrev Q1V : List Nat := W4::Q10
abbrev Q1W : List Nat := W1j::Qj
abbrev Q1X : List Nat := W0::W22::Q0
abbrev Q1Y : List Nat := W2::W6::Q8
abbrev Q1Z : List Nat := W0::Wx::Q1
abbrev Q20 : List Nat := [W4,W2,W1C]
abbrev Q21 : List Nat := W0::WB::Q2
abbrev Q22 : List Nat := W2::Wb::Q3
abbrev Q23 : List Nat := W0::WZ::Q1
abbrev Q24 : List Nat := W4::Wh::Q5
abbrev Q25 : List Nat := W0::W4::Qg
abbrev Q26 : List Nat := W0::W7::Q0
abbrev Q27 : List Nat := W4::W6::Qa
abbrev Q28 : List Nat := W0::Wu::Q1
abbrev Q29 : List Nat := [W4,W2,W20]
abbrev Q2a : List Nat := W4::W24::Q0
abbrev Q2b : List Nat := W0::W1q::Q1
abbrev Q2c : List Nat := W4::W26::Q0
abbrev Q2d : List Nat := 0xfefef0f0::Qj
abbrev Q2e : List Nat := W3::Q14
abbrev Q2f : List Nat := W3::Q15
abbrev Q2g : List Nat := W0::Q16
abbrev Q2h : List Nat := W0::Q17
abbrev Q2i : List Nat := W0::Q19
abbrev Q2j : List Nat := Wa::Q14
abbrev Q2k : List Nat := W0::Q18
abbrev Q2l : List Nat := W1::Q14
abbrev Q2m : List Nat := W3::Q1b
abbrev Q2n : List Nat := Wa::Q15
abbrev Q2o : List Nat := W1::Q1e
abbrev Q2p : List Nat := W0::Q1d
abbrev Q2q : List Nat := W0::Q1c
abbrev Q2r : List Nat := W0::Q1a
abbrev Q2s : List Nat := W3::Q1g
abbrev Q2t : List Nat := W0::Q1i
abbrev Q2u : List Nat := W0::Q1f
abbrev Q2v : List Nat := W0::Q1h
abbrev Q2w : List Nat := WF::Q14
abbrev Q2x : List Nat := W1::Q1k
abbrev Q2y : List Nat := W3::Q1r
abbrev Q2z : List Nat := W3::Q1n
abbrev Q2A : List Nat := WD::Q14
abbrev Q2B : List Nat := W7::Q16
abbrev Q2C : List Nat := W3::Q1u
abbrev Q2D : List Nat := W0::Q1w
abbrev Q2E : List Nat := W0::Q1q
abbrev Q2F : List Nat := W0::Q1l
abbrev Q2G : List Nat := W0::Q1o
abbrev Q2H : List Nat := W1::Q1x
abbrev Q2I : List Nat := W3::Q17
abbrev Q2J : List Nat := W0::Q1B
abbrev Q2K : List Nat := W0::Q1z
abbrev Q2L : List Nat := W0::Q1D
abbrev Q2M : List Nat := W4::Q1y
abbrev Q2N : List Nat := W0::Q1j
abbrev Q2O : List Nat := Ww::Q14
abbrev Q2P : List Nat := W4::Q1s
abbrev Q2Q : List Nat := W0::Q1p
abbrev Q2R : List Nat := W0::Q1v
abbrev Q2S : List Nat := W7::Q19
abbrev Q2T : List Nat := W7::Q18
abbrev Q2U : List Nat := W0::Q1m
abbrev Q2V : List Nat := W0::Q1H
abbrev Q2W : List Nat := W0::Q1M
abbrev Q2X : List Nat := W3::Q1F
abbrev Q2Y : List Nat := W0::Q1A
abbrev Q2Z : List Nat := W0::Q1R
abbrev Q30 : List Nat := W3::Q1t
abbrev Q31 : List Nat := W3::Q1C
abbrev Q32 : List Nat := W1::Q15
abbrev Q33 : List Nat := Wg::Q16
abbrev Q34 : List Nat := W4::Q1I
abbrev Q35 : List Nat := W4::Q1S
abbrev Q36 : List Nat := WD::Q15
abbrev Q37 : List Nat := W0::Q1J
abbrev Q38 : List Nat := WA::Q17
abbrev Q39 : List Nat := W4::Wq::Ql
abbrev Q3a : List Nat := W4::Q1T
abbrev Q3b : List Nat := W3::Q1O
abbrev Q3c : List Nat := W3::Q1m
abbrev Q3d : List Nat := W4::Q1G
abbrev Q3e : List Nat := W3::Q1h
abbrev Q3f : List Nat := W3::W0::Qu
abbrev Q3g : List Nat := W1E::Q14
abbrev Q3h : List Nat := W0::Q1t
abbrev Q3i : List Nat := W3::Q1a
abbrev Q3j : List Nat := W0::Q1W
abbrev Q3k : List Nat := W1u::Q14
abbrev Q3l : List Nat := W3::W0::Qt
abbrev Q3m : List Nat := W0::Wn::Qk
abbrev Q3n : List Nat := W0::W2::QT
abbrev Q3o : List Nat := W3::W0::QI
abbrev Q3p : List Nat := W0::Wu::Qk
abbrev Q3q : List Nat := W0::Wh::Qk
abbrev Q3r : List Nat := W4::W2::QX
abbrev Q3s : List Nat := W0::W2::QS
abbrev Q3t : List Nat := W3::W0::QZ
abbrev Q3u : List Nat := W3::W0::QO
abbrev Q3v : List Nat := W4::Wh::Qx
abbrev Q3w : List Nat := W3::W0::QU
abbrev Q3x : List Nat := W0::Wx::Qk
abbrev Q3y : List Nat := W0::WZ::Qj
abbrev Q3z : List Nat := W3::W7::Qz
abbrev Q3A : List Nat := W0::W7::Qp
abbrev Q3B : List Nat := W0::W1o::Qj
abbrev Q3C : List Nat := Wt::W0::QG
abbrev Q3D : List Nat := W0::W7::Qs
abbrev Q3E : List Nat := W3::W1D::Qj
abbrev Q3F : List Nat := W0::W4::W2::Qg
abbrev Q3G : List Nat := W4::W2::W9::Qc
abbrev Q3H : List Nat := W0::W2::W5::Q9
abbrev Q3I : List Nat := W3::W0::WA::Q1
abbrev Q3J : List Nat := W4::W2::WE::Q9
abbrev Q3K : List Nat := W0::W4::0xff0fff0f::Q0
abbrev Q3L : List Nat := W3::W0::0xffc0ff00::Q0
abbrev Q3M : List Nat := W1::Q2e
abbrev Q3N : List Nat := W1::Q2f
abbrev Q3O : List Nat := W3::Q2g
abbrev Q3P : List Nat := W3::Q2h
abbrev Q3Q : List Nat := W3::Q2k
abbrev Q3R : List Nat := W3::Q2j
abbrev Q3S : List Nat := W3::Q2i
abbrev Q3T : List Nat := Wj::Q2e
abbrev Q3U : List Nat := W3::Q2p
abbrev Q3V : List Nat := W3::Q2q
abbrev Q3W : List Nat := W3::Q2u
abbrev Q3X : List Nat := W3::Q2t
abbrev Q3Y : List Nat := W3::Q2n
abbrev Q3Z : List Nat := W3::Q2v
abbrev Q40 : List Nat := W1::Q2m
abbrev Q41 : List Nat := W1::Q2z
abbrev Q42 : List Nat := W3::Q2F
abbrev Q43 : List Nat := W1::Q2y
abbrev Q44 : List Nat := W3::Q2r
abbrev Q45 : List Nat := W1::Q2C
abbrev Q46 : List Nat := W3::Q2G
abbrev Q47 : List Nat := W1::Q2I
abbrev Q48 : List Nat := W1::Q2w
abbrev Q49 : List Nat := W1::Q2h
abbrev Q4a : List Nat := W3::Q2E
abbrev Q4b : List Nat := W1::Q2j
abbrev Q4c : List Nat := W1::Q2A
abbrev Q4d : List Nat := W0::Q2B
abbrev Q4e : List Nat := W3::Q2K
abbrev Q4f : List Nat := W3::Q2N
abbrev Q4g : List Nat := W3::Q2J
abbrev Q4h : List Nat := Wa::Q2h
abbrev Q4i : List Nat := Wm::Q2e
abbrev Q4j : List Nat := W3::Q2O
abbrev Q4k : List Nat := W3::Q2V
abbrev Q4l : List Nat := W1::Q2X
abbrev Q4m : List Nat := W1::Q2D
abbrev Q4n : List Nat := W1::Q2i
abbrev Q4o : List Nat := W3::Q2Z
abbrev Q4p : List Nat := Wj::Q2m
abbrev Q4q : List Nat := W1::Q30
abbrev Q4r : List Nat := W1::Q2n
abbrev Q4s : List Nat := W1::Q31
abbrev Q4t : List Nat := Wa::Q2g
abbrev Q4u : List Nat := Wa::Q2i
abbrev Q4v : List Nat := W3::Q2W
abbrev Q4w : List Nat := W0::Q33
abbrev Q4x : List Nat := W3::Q2R
abbrev Q4y : List Nat := W0::Q2S
abbrev Q4z : List Nat := W0::Q2M
abbrev Q4A : List Nat := W0::Q35
abbrev Q4B : List Nat := W3::Q2U
abbrev Q4C : List Nat := W3::Q2T
abbrev Q4D : List Nat := W1::Q3c
abbrev Q4E : List Nat := W3::Q37
abbrev Q4F : List Nat := W15::Q2e
abbrev Q4G : List Nat := W3::W0::Q1E
abbrev Q4H : List Nat := W1::W3::Q1X
abbrev Q4I : List Nat := W3::W0::Q1V
abbrev Q4J : List Nat := W3::W0::W4::QG
abbrev Q4K : List Nat := W3::W1R::Q14
abbrev Q4L : List Nat := W3::W0::W4::QA
abbrev Q4M : List Nat := W3::W0::Q1N
abbrev Q4N : List Nat := W3::Ww::Q15
abbrev Q4O : List Nat := W3::W7::Q1f
abbrev Q4P : List Nat := W1::W3::Q26
abbrev Q4Q : List Nat := W3::W0::WA::Qj
abbrev Q4R : List Nat := W0::W4::Wq::Qn
abbrev Q4S : List Nat := W3::W0::Wg::Qp
abbrev Q4T : List Nat := W3::W0::W4::QK
abbrev Q4U : List Nat := W3::W0::W4::QL
abbrev Q4V : List Nat := W3::W0::W4::QX
abbrev Q4W : List Nat := W1::W3::Ww::QB
abbrev Q4X : List Nat := W1::W3::Wa::QB
abbrev Q4Y : List Nat := W3::W0::W4::W1P::Q0
abbrev Q4Z : List Nat := W3::W0::W4::W1X::Q0
abbrev Q50 : List Nat := W3::W0::W4::W1Z::Q0
abbrev Q51 : List Nat := W3::W0::W4::W1H::Q0
abbrev Q52 : List Nat := W1::0xececcccc::Q14
abbrev Q53 : List Nat := W3::0xeaeaaaaa::Q14
abbrev Q54 : List Nat := W1::0xeecccccc::Q14
abbrev Q55 : List Nat := W1::W3::W0::W2C::Q0
abbrev Q56 : List Nat := W1::Q3P
abbrev Q57 : List Nat := W1::Q3O
abbrev Q58 : List Nat := W1::Q3Q
abbrev Q59 : List Nat := W1::Q3R
abbrev Q5a : List Nat := Wd::Q3M
abbrev Q5b : List Nat := W1::Q3S
abbrev Q5c : List Nat := W1::Q3U
abbrev Q5d : List Nat := W1::Q3T
abbrev Q5e : List Nat := W1::Q3V
abbrev Q5f : List Nat := W1::Q3W
abbrev Q5g : List Nat := W1::Q42
abbrev Q5h : List Nat := W1::Q3X
abbrev Q5i : List Nat := W1::Q3Y
abbrev Q5j : List Nat := W1::Q44
abbrev Q5k : List Nat := W8::Q3M
abbrev Q5l : List Nat := W1::Q3Z
abbrev Q5m : List Nat := W1::Q4i
abbrev Q5n : List Nat := W1::Q4a
abbrev Q5o : List Nat := W1::Q4e
abbrev Q5p : List Nat := W1::Q4k
abbrev Q5q : List Nat := Wf::Q3M
abbrev Q5r : List Nat := Wz::Q3M
abbrev Q5s : List Nat := Wk::Q3M
abbrev Q5t : List Nat := W12::Q3M
abbrev Q5u : List Nat := W1::Q4j
abbrev Q5v : List Nat := W1::Q4B
abbrev Q5w : List Nat := Wi::Q3M
abbrev Q5x : List Nat := W3::W0::Q39
abbrev Q5y : List Nat := W3::W0::Q34
abbrev Q5z : List Nat := W3::W0::Q3a
abbrev Q5A : List Nat := W1::W3::Q3k
abbrev Q5B : List Nat := W3::W0::Q2P
abbrev Q5C : List Nat := W1::W3::Q3q
abbrev Q5D : List Nat := W1::W3::Q2Y
abbrev Q5E : List Nat := W1::W3::Q2w
abbrev Q5F : List Nat := W1::W3::Q3h
abbrev Q5G : List Nat := W1::W3::Q3s
abbrev Q5H : List Nat := W1::Wt::Q2f
abbrev Q5I : List Nat := W3::W0::Q3d
abbrev Q5J : List Nat := W1::Wm::Q2f
abbrev Q5K : List Nat := W1::W3::Q3m
abbrev Q5L : List Nat := W1::W3::Q2Q
abbrev Q5M : List Nat := W1::W3::Q3n
abbrev Q5N : List Nat := W1::W3::Q2L
abbrev Q5O : List Nat := W1::W3::W1k::Q14
abbrev Q5P : List Nat := W1::W3::W0::Q20
abbrev Q5Q : List Nat := W3::W0::Wg::Q1d
abbrev Q5R : List Nat := W1::W3::W0::Q1Q
abbrev Q5S : List Nat := W1::W3::W0::Q1U
abbrev Q5T : List Nat := [W1,W3,W0,W4,W2,W1W]
abbrev Q5U : List Nat := W1::W3::W0::W4::W2::Qh
abbrev Q5V : List Nat := W1::W3::W0::Q38
def bank (total count : Nat) (pages : Array (Array (List Nat))) (tagsData : Array Nat) (i : Nat) : Option Node :=
  if i<count then
    let ws := ((pages[i/24]?.getD #[])[i%24]?).getD []
    let tag := (tagsData[i/32]?.getD 0 >>> (7*(i%32))) % 128
    let u := tag % 8
    let j := tag / 8
    some ⟨⟨ws,total-u,u⟩,if j=0 then 0 else ws.getD (j-1) 0⟩
  else none
theorem after {total count pages tagsData} (safe : Safe (bank total count pages tagsData) 0 count) :
    ∀ i t, bank total count pages tagsData i = some t → ¬Fits t := by
  intro i t h
  by_cases inside : i<count
  · exact safe i (by omega) (by omega) t h
  · simp [bank,inside] at h
end LiteralBank
open LiteralBank
def v0k0 : Array (List Nat) := #[Q3M]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def g10u2p0 := LiteralBank.bank 12 1 #[v0k0] #[0x2]
def v1k0 : Array (List Nat) := #[Q5k,Q59,Q5r,Q5l,Q5s,Q56,W1::Q4F,Q5h,Q5t,Q5c,Q5m,Q5f,Q5A,Q57,Q5a,Q5b,Q5d,Q58,Q5u,Q3N,Q5e,Q5p]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def g10u2p1 := LiteralBank.bank 11 22 #[v1k0] #[0x11325469912642991a544950a544910a4428d09]
def v2k0 : Array (List Nat) := #[W8::W1::W1G::Q2e,Wr::Q3M,Wr::Q5k,W8::W1::W3::W28::Q14,Wp::Q3M,Wp::Q5k,W8::Q59,W8::Q5r,W8::Q5l,W8::Q5s,W8::Q56,W8::W1::Q4F,W8::W1::W3::Q3K,W1V::Q5k,W8::Q5h,W8::Q5t,W8::Q5c,W8::Q5m,W8::Q5f,W8::Q5A,W8::Q5T,Q5q,Wf::Q5k,W8::Q57]
def v2k1 : Array (List Nat) := #[W8::Q5a,W8::Q5b,W8::Q5d,W8::Q58,W8::Q5u,W8::Q3N,W8::Q5e,W8::Q5p,W1::W3::Wa::Q2v,W1::Q4h,W1::W3::Q4h,Q5n,W1::W3::Wa::Q2E,W1::W3::W23::Q14,W1::W3::W23::Q2j,W1::W3::Wa::Q2t,W1::Q4Y,W1::W3::0xee00ee00::Q14,W1::W3::Wa::Q2u,W1::W3::Q4t,W1::Q4u,W1::W3::Q4u,W1::Q4v,W1::W3::Wa::Q2W]
def v2k2 : Array (List Nat) := #[Q5O,W1::W3::W1k::Q2j,W1::W3::Wa::Q2k,W1::W3::Wa::Q2O,Q5i,W1::W3::Wa::Q2q,Wz::Q4b,Wz::Q3R,Wz::Q59,W1::W3::W0::W2r::Qj,0x80808080::Q3M,Wz::Q56,W1::W3::W0::W4::0xff88ff88::Q0,Wz::W1::W3::W0::W4::0xff88ff88::Q0,0x88008800::Q3M,0x88008800::Q5r,Wz::Q5h,Wz::Q5t,Wz::Q5c,Wz::Q5m,Wz::Q5f,Q5P,Wz::Q5P,W1a::Q3M]
def v2k3 : Array (List Nat) := #[W1a::Q5r,Wz::Q3O,Wz::Q57,Wz::Q5a,Wz::Q5b,Wz::Q5d,Wz::Q58,Wz::Q3N,Wz::Q5e,Wz::Q5p,W1::W3::W0::Wg::Q17,W1::W3::W0::Wg::Q1q,W1::0xc8c8c8c8::Q2e,W1::W3::W0::Wg::Q1i,W1::Q5Q,W1::W3::W0::Wg::Q1f,W1::Q4Z,W1::W3::W0::Wg::W4::W1X::Q0,W1::W3::W0::0xfa00fa00::Qj,W1::W3::W0::0xfa00fa00::Q1h,W3::Q4w,W1::W3::Q4w,W1::W3::W0::Wg::Q19,W1::W3::W0::Wg::Q18]
def v2k4 : Array (List Nat) := #[[W1,W3,W0,W4,W2,W29],W1::W3::Q3y,W1::W3::W0::WZ::Q1h,W1::Q4G,W1::W3::W0::Wg::Q1c,W1::W3::W0::Wg::Q1H,Wo::Q3M,Wo::Q5s,Q4c,Wk::Q4c,W1::W3::Q2A,Wk::W1::W3::Q2A,Wk::Q59,Wk::W1::Q3e,Wk::Q3Z,Wk::Q47,Wk::Q56,Q4l,Wk::Q4l,W1::W3::W0::W4::QF,Wk::W1::W3::W0::W4::QF,0xa000a000::Q3M,Wk::Q5h,Wk::Q5t]
def v2k5 : Array (List Nat) := #[Wk::Q5c,Wk::Q5m,Wk::Q5f,Q43,Wk::Q43,W1::Q4x,Wk::W1::Q4x,0xa0a00000::Q3M,Wk::Q57,Wk::Q5a,Wk::Q5b,Wk::Q5d,Wk::Q58,Wk::Q3N,Wk::Q5e,Wk::Q5p,W1::W3::W0::W7::Q1q,W1J::Q3M,W1J::Q56,W1::W3::W0::W7::Q1i,W1::W3::W0::W7::Q1d,W1::W3::W0::W7::Q1f,Q5g,W1::W3::W0::W7::Q1l]
def v2k6 : Array (List Nat) := #[W1::W3::W0::W1Y::Qj,W1::W3::W0::W1Y::Q17,W1::W3::Q4d,W1::Q4y,W1::W3::Q4y,W1::W3::W0::Q2T,Q5o,W1::W3::W0::W7::Q1z,W1::Q4Q,Q5V,Q5j,W1::W3::W0::W7::Q1c,W1::W3::W0::W7::Q1H,W1f::Q3M,W1f::W1::Q4F,W1::W3::0xeaeaeaea::Q14,W1::W15::Q3R,W1::W15::Q2I,W1::W15::Q2h,W1::W15::Q3P,W1::W15::Q3X,W1::W3::W0::W4::0xffc0ffc0::Q0,W1::0xc000c000::Q2e,W1::W15::Q3O]
def v2k7 : Array (List Nat) := #[W1::Q4I,W1::W15::Q4I,W1::0xc0c00000::Q2e,W1::W15::Q3S,W1::W15::Q3T,W1::W15::Q3Q,W1::W15::Q2f,W1::W15::Q3V,W1::W3::W0::Wq::Qt,W1::W2a::Q2e,W1::W3::0xf0a0f0a0::Q14,W1::Q5x,W1::W3::Q4R,W1::W3::W0::W4::Wq::Qm,W1::W3::W0::Wq::Qk,Q5R,W1::Q50,W1::W3::W0::W4::W1Z::Qu,W1::W3::W1Q::Q14,W1::W3::W0::W2s::Qj,W12::Q5l,W12::Q56,W12::W1::Q3f,W12::Q3X]
def v2k8 : Array (List Nat) := #[W12::Q5h,W1::W3::Q3F,W12::W1::W3::Q3F,W2t::Q3M,W12::Q57,W12::Q5a,W12::Q5b,W12::Q5d,W12::Q58,W12::Q3N,W12::Q5e,W1::W3::W0::W4::Wh::Qt,W2b::Q3M,W2b::Q5c,W1::W3::W0::W4::Wh::Qv,W1::W3::0xf0c0f0c0::Q14,W1::Q5B,W1::W3::W0::W4::Wh::Qn,W1::Q5y,Q5C,W1::Q4J,W1::Q51,W1::W3::W0::W4::W1H::Qr,W1::Q4K]
def v2k9 : Array (List Nat) := #[W1::Wm::Q4K,W1::Wm::Q2j,W1::Wm::Q3Z,W1::W3::W0::W1D::Qj,W1::Wm::Q2h,W1::Wm::Q3P,W1::Wm::Q3f,W1::Wm::W3::W0::Qr,W1::Wm::Q2p,W1::Wm::Q3l,W1::Wm::Q3O,Q5D,W1::Wm::W3::Q2Y,W1::0xcc000000::Q2e,W1::Wm::Q3S,W1::Wm::Q3T,W1::Wm::Q3Q,Q5J,W1A::Q3M,W1A::Q5f,W1::W3::W0::W4::Wn::Qv,W1::0xccc0ccc0::Q2e,W1::W3::Q4z,W1::W3::W0::W4::Wn::Qn]
def v2k10 : Array (List Nat) := #[W1::W3::W0::W4::Wn::Qm,Q5K,W1::Q4o,W1::W3::W0::W4::0xfff00000::Q0,W1::W3::W0::0xfaaafaaa::Qj,W1::W3::W0::W2c::Qj,W1::W3::W1u::Q2h,W1::W3::W1u::Q2g,W1::W3::W1u::Q2i,W1::W3::W0::Q29,W1::W3::W1u::W0::Q29,W1::W3::0xf0000000::Q14,W1::W3::W1u::Q2k,W1::W3::W1u::Q15,W1::W3::W0::Q3r,W1::Q46,W1::W3::W0::W4::W2::Qx,W1::Q4f,W1::W3::W0::W4::Q1j,W1::W3::Q4A,W1::W2d::Q2e,W1::W2d::Q3O,[W1,W3,W0,W4,W2,W6,W29],W1::W3::WN::Q14]
def v2k11 : Array (List Nat) := #[W1::W3::WN::Q2g,W1::Q5z,W1::W3::W0::W2u::Qj,W1::W3::W0::W2u::Q16,We::Q3M,We::Q5a,Q48,Wd::Q48,Q5E,Wd::Q5E,W1a::Q5a,Wd::Q59,Q5v,Wd::Q5v,0xa0a00000::Q5a,Wd::Q5l,Wd::Q56,Wd::W1::Q4F,Q41,Wd::Q41,W1::W3::W0::W4::Qy,Wd::W1::W3::W0::W4::Qy,W2t::Q5a,Wd::Q5h]
def v2k12 : Array (List Nat) := #[Wd::Q5c,Wd::Q5m,Wd::Q5f,Wd::Q5A,Wd::Q40,Wd::Q3O,Wd::Q57,Wd::Q5b,Wd::Q5d,Wd::Q58,Wd::Q5u,Wd::Q3N,Wd::Q5e,Wd::Q5p,W1::W3::W0::W4::Q22,Q5L,W1::W3::W0::W4::Q1p,W1::W3::W0::W4::W2::Wb::Qb,W2v::Q3M,W2v::Q5b,W1::W3::W0::W4::W2::Wb::Qc,W1::W3::W2e::Q14,W1::W3::W2e::Q2i,W1::W3::W0::W4::W2::Wb::Q8]
def v2k13 : Array (List Nat) := #[W1::W3::W0::0xff00cc00::Qj,W1::W3::W0::0xff00cc00::Q19,Q5w,Wi::Q5d,W1::W3::Q3g,W1::Wj::W3::Q3g,W1a::Q5d,W1::Wj::Q3R,W1::Wj::Q3Z,Q5F,W1::Wj::W3::Q3h,W1::0xc0c00000::Q3T,W1::Wj::Q3P,W1::Wj::Q3X,Q45,W1::Wj::Q2C,W1::Q4L,W1::Wj::Q4L,W1::0xcc000000::Q3T,W1::Wj::Q3U,W1::Wj::Q3W,W1::Wj::W3::Q3k,W1::Q4p,W1::Wj::Q3O]
def v2k14 : Array (List Nat) := #[W1::Wj::W3::W0::W4::Q4,W1::Wj::Q2i,W1::Wj::Q3S,W1::Wj::Q3Q,W1::Wj::Q4j,W1::Wj::Q2f,W1::Wj::Q3V,W1::Wj::Q4k,W1::Q4M,W1::W3::W0::W4::Q1N,[W1,W3,W0,W4,W2,W9,W29],W10::Q3M,W10::Q58,W1::W3::W0::Q3G,W1::W1v::Q2e,W1::W1v::Q3Q,W1::W3::W0::W4::W2::W9::Qa,W1::W3::W0::0xff00f000::Qj,W1::W3::W0::0xff00f000::Q18,WK::Q3M,WK::Q5u,Q4g,W1::Q4g,W3::Ww::Q2J]
def v2k15 : Array (List Nat) := #[Q4m,W1::W3::Q2D,W1::Ww::Q2D,W1::W3::Ww::Q2D,W1::W3::Ww::Q2h,W1::W3::Ww::Q2t,W1::W3::Ww::Q2p,W1::Q3b,W1::W3::Ww::Q1O,W1::W3::W0::W4::QM,W1::W3::Ww::Q2g,W1::W3::Ww::Q2i,W1::W3::Ww::W0::QN,W1::W3::Ww::Q18,W1::W3::Ww::Q2k,W1::Q4N,W1::W3::Ww::Q2q,W1::W3::Q3H,W1w::Q3N,Q5G,Q5H,Q5M,W1::W3::0xf0f0f000::Q15,W1w::Q3M]
def v2k16 : Array (List Nat) := #[W1w::Q5e,W1::Wt::Q2e,W1::W3::0xf0f0f000::Q14,W1::W3::W0::Q2a,W1::W3::W0::WV::Q2a,W1::W3::W0::W4::W2w::Q0,W1::W3::W0::W4::0xfff0f0f0::Q0,W1::W3::W0::WV::Q1i,W1::W3::W0::WV::Qp,W1::W3::W0::WV::Q16,W1::W3::W0::WV::Q19,W1::W3::W0::WV::Q18,W1::W3::W0::WV::W4::Q1,W1::W3::W0::WV::Qk,W1::W3::W0::WV::Q1c]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def g10u2p2 := LiteralBank.bank 10 399 #[v2k0,v2k1,v2k2,v2k3,v2k4,v2k5,v2k6,v2k7,v2k8,v2k9,v2k10,v2k11,v2k12,v2k13,v2k14,v2k15,v2k16] #[0x52e58a17265c9172244b942c4cb122c44b132a48a922844894224499,0x142992a54291223469d3244e8d1a74c9d3274c8d2a6468d2a44a912a,0x74e9d32448992a64c991254a953a64e8d3a24e990a14e993234c8932,0x14e993254c8d3224c853254a912a44891224468d12122553a6489132,0x34244aa74c912274c9d3a64e912264a9932642852a54e993a34e893a,0x54a952a446952a64c9d3a746892a74c9d1a7449d3274495325489122,0x54a952244a8d2234a953264e9d3a34c850a64e993a34e893a14e9932,0x64e993a34e993a74a912254c993a74e8932142993a34e893a64e952a,0x642992a5488d2a5429522442911a34484894489d1a34e891274e993a,0x442911a12251227468d3a1429d3a64e953a6489d1a74e993244c8d32,0x2449d0a14e9d3254e992274e993274c9132644992a548992a24a912a,0x1469912642993a64e993274e952a44c992a548911a4488d09128913a,0xe993274e9d3264a9532546890a]
def v3k0 : Array (List Nat) := #[W8::0x8c8c8c8c::Q3M,W8::W1::W1G::Q3U,W8::W1::0xafaf0000::Q2e,W8::W1::W1G::Q2f,Wr::W1::W3::0xcececece::Q14,0x8080808::Q3M,Wr::Q59,Wr::Wk::Q2e,Wr::Q56,Wr::W1::W3::W0::W4::0xff0aff0a::Q0,0xa000a00::Wr::Q3M,Wr::Q5h,Wr::Q5t,Wr::Q5c,Wr::Q5m,Wr::Q5f,Wr::Q5U,W1e::Q3M,W1e::Wr::Q3M,Wr::Q3O,Wr::Q57,Wr::Q5a,Wr::Q5b,Wr::Q5d]
def v3k1 : Array (List Nat) := #[Wr::Q58,Wr::Q3N,Wr::Q5e,Wr::Q5p,Wr::W1G::Q2e,W8::W1::W3::0xcececece::Q14,Wr::Wp::Q3M,Wr::W1V::Q3M,Wr::W8::Q5c,W8::Q5U,W1e::Q5k,Wr::Q5q,Wr::W8::Q3O,Wr::W8::Q3N,W8::W1::W3::0xcf00cf00::Qq,W8::W1::W3::0xcfcf0000::Q14,W8::W1::W3::W28::Q15,Wp::W1::W1I::Q2e,0x8080808::Wp::Q3M,Wp::Q4b,Wp::Q59,Wp::Q5r,Wp::Q56,Wp::Q5l]
def v3k2 : Array (List Nat) := #[Wp::Q5s,Wp::W1::W15::Q14,Wp::Q5h,Wp::W1::Wm::Q14,Wp::Q5f,[Wp,W1,W3,W0,W4,W2,W2y],W1m::Q3M,W1m::Wp::Q3M,Wp::Q57,Wp::Q5a,Wp::Q4n,Wp::Q5b,Wp::Q5d,Wp::Q58,Wp::Q5u,Wp::Q3N,Wp::Q5e,W8::W1::W1I::Q2e,Wp::W1::W1G::Q2e,Wp::W1::W28::Q14,Wp::W1::W3::W28::Q14,Wp::W8::Q4b,W8::Q56,W8::W1::W3::W0::W4::0xff0cff0c::Q0]
def v3k3 : Array (List Nat) := #[Wp::W1::W3::Q3K,[W8,W1,W3,W0,W4,W2,W2y],W1m::Q5k,W1m::Wp::Q5k,Wp::Q5T,Wp::Q5q,Wp::Wf::Q5k,Wp::W8::Q57,Wp::W8::Q5a,Wp::W8::Q4n,Wp::W8::Q5d,Wp::W8::Q58,Wp::W8::Q3N,W1B::Q3M,W1B::Q5k,W1B::Q59,W8::W1::Q4h,W8::Q5n,W8::W1::W3::Wa::Q2t,W8::W1::Q4Y,W8::W1::W3::Q4t,W8::W1::Q4u,W8::W1::Q4v,W8::Q5O]
def v3k4 : Array (List Nat) := #[W8::W1::W3::W1k::Q2j,W8::W1::W3::Wa::Q2k,W8::Q5i,W8::W1::W3::Wa::Q2q,W8::Wz::Q5c,W8::Q5P,W8::W1a::Q3M,W8::Wz::Q3O,W8::Wz::Q3N,W8::Wz::Q5e,Wr::Q3M,W8::W1::Q5Q,W8::W3::Q4w,W8::W1::W3::Wg::Q18,W8::W1::W3::Q3y,W8::W1::Q4G,W8::Q4c,W8::W1::W3::Q2A,W8::Wk::Q3e,W8::Wk::Q47,W8::Q4l,W8::Wk::Q5c,W8::Q43,W8::W1::Q4x]
def v3k5 : Array (List Nat) := #[W8::Wk::Q3N,Wp::Q3M,Wp::Q5k,W8::W1::Q4O,W8::Q5g,W8::W1::W3::Q4d,W8::W1::Q4y,W8::W1::Q4C,W8::W1::W3::W0::Q2T,W8::Q5o,W8::W1::Q4Q,W8::Q5V,W8::Q5j,W8::W1::Q4I,W8::W1::W15::Q2f,W8::W1::0xcc0ccc0c::Q14,W8::W1::0xcc0ccc0c::Q2e,W8::W1::W3::W0::W4::0xff0f0000::Q0,W8::W1::0xafaaafaa::Q2e,W8::W1::W3::0xcfcccfcc::Q14,[W8,W1,W3,W0,W4,W2,W2f],W1V::Q5q,W1V::W8::Q57,W1V::W8::Q5d]
def v3k6 : Array (List Nat) := #[0xf0a0f0a::Q3M,W8::W1::W2a::Q2e,W8::W1::Q5x,W8::W1::W3::Q4R,W8::W1::Q50,W8::W1::W3::W1Q::Q14,W8::W1::W3::Q3F,W8::W12::Q3N,W1K::Q3M,W1K::Q5k,W8::W2b::Q5c,W8::W1::Q5B,W8::W1::Q5y,W8::Q5C,W8::W1::Q4J,W8::W1::Q51,W8::W1::W3::W0::W4::W1H::Qr,W8::W1::Wm::Q2j,W8::W1::Q3E,W8::W1::Wm::Q3f,W8::W1::Wm::W3::W0::Qr,W8::W1::Wm::Q3O,W8::Q5D,W8::W1::Wm::Q3T]
def v3k7 : Array (List Nat) := #[W8::Q5J,W8::W1A::Q3M,W8::W1::W3::Q4z,W8::W1::W3::W0::W2c::Qj,W8::W1::W3::W0::Q29,W8::W1::W3::W0::W2::W1W::Q1,W8::W1::0xcccc0c0c::Q2e,Wf::W1::0xafafaaaa::Q2e,W1e::Q5q,Wf::W1::W3::W2g::Q14,W1m::Q5q,Wf::Q59,Wf::Q5r,Wf::Q58,Wf::Q5l,Wf::Q5s,Wf::Q56,Wf::W1::Q4F,Wf::W1::Q3t,Wf::W1::W3::W0::W4::QZ,0xf000000::Q5q,Wf::Q5h,Wf::Q5t,Wf::Q5c]
def v3k8 : Array (List Nat) := #[Wf::Q5m,Wf::Q5f,Wf::Q5A,Wf::Q40,Wf::Q57,Wf::Q5a,Wf::Q5b,Wf::Q5d,Wf::W1::W3::Ww::Qw,Wf::Q5u,Wf::Q3N,Wf::Q5e,Wf::Q5p,Wf::W1::W1G::Q2e,W8::W1::W3::W2g::Q14,Wf::W8::W1::W3::W2g::Q14,Wf::W1::W3::W28::Q14,Wf::W8::Q59,W8::Q58,Wf::W8::Q56,W8::W1::Q3t,Wf::W8::W1::Q3t,Wf::W1::W3::Q3K,Wf::W8::Q5c]
def v3k9 : Array (List Nat) := #[[Wf,W1,W3,W0,W4,W1W],Wf::Q5T,Wf::W8::Q40,Wf::W8::Q5b,Wf::W8::Q3N,W8::W1::W3::W0::Q3r,W8::W1::Q46,W8::W1::Q4f,W8::W1::W3::W0::W4::Q1j,0xf0f0a0a::Q3M,0xf0f0a0a::Q57,W8::W1::W3::Q4A,W8::W1::W2d::Q2e,W8::W1::Q5z,W1e::Q5a,W8::Q48,W8::Wd::Q48,W8::Q5E,W8::Wd::Q5E,W8::Wd::Q59,W8::Q4D,W8::Wd::Q4D,W8::Q5v,W8::Wd::Q56]
def v3k10 : Array (List Nat) := #[W8::Q41,W8::Wd::Q41,W8::Wd::Q5c,W8::Wd::Q3O,W8::Wd::Q5b,W8::Wd::Q3N,W8::Wd::Q5e,W8::W1::W3::W0::W4::Q22,W8::Q5L,W8::W1::W3::W0::W4::Q1p,W1S::Q3M,W1S::Q5k,W1S::Q5b,W1m::Q5d,W8::W1::Wj::Q3R,W8::Q4q,W8::W1::Wj::Q30,W8::Q5F,W8::W1::Wj::Q3P,W8::W1::Wj::Q3X,W8::Q45,W8::W1::Wj::Q2C,W8::W1::Wj::Q4L,W8::W1::Wj::Q3U]
def v3k11 : Array (List Nat) := #[W8::W1::Wj::Q3W,W8::W1::Q4p,W8::W1::Wj::Q3S,W8::W1::Wj::Q2f,W8::W1::Wj::Q3V,W8::W1::Q4M,Q5q,Wf::Q5k,W8::W10::Q3M,W8::W1::W3::W0::Q3G,W8::W1::W1v::Q2e,W8::Q4g,W8::Q4m,W8::W1::W3::Q2D,W8::W1::Q3b,W8::W1::W3::Ww::QN,W8::W1::W3::Ww::Q18,W8::W1::Q4N,W21::Q3N,W8::W1w::Q3N,W8::Q5G,W8::Q5H,W21::Q3M,W8::W1w::Q3M]
def v3k12 : Array (List Nat) := #[W8::W1::Wt::Q2e,W8::W1::W3::W0::W4::W2w::Q0,W8::W1::W3::W0::WV::Q19,Q5n,W3::Wa::W0::Wg::Q1i,W1::W3::W0::Wg::W4::W1P::Q0,W3::Wa::Q4w,W1::W3::Wa::Q3y,W1::W3::Wa::W0::Q1E,W1J::Q4h,Q4c,W1::WD::Q2h,W1::Wa::W0::W7::Q1i,W1::Wa::Q4d,W1::W0::W7::Q1M,W1::Wa::W0::Q2T,W1::Wa::Q2K,W1::Wa::W0::Q38,W1::Wa::Q2r,W1::Wa::W0::W7::Q1c,W1::W3::Wa::Q2r,W1::W3::W0::W4::0xfffefffe::Q0,W1::W3::W0::WT::Q16,W1::W0::WT::Q19]
def v3k13 : Array (List Nat) := #[W1::W3::W0::WT::Q18,[W1,W3,W0,W4,W2,0xfffffefe],W1::W3::W0::0xfefe0000::Qj,W1::W3::W0::0xfefe0000::Q1q,W1::W3::W0::WT::Qk,W1::W3::Wa::W0::WT::Qk,0x1f1f1f1f::Q3M,W1::W3::W23::Q17,[W1,W3,W0,W4,W2,0xffffe0e0],W1::W3::W23::Q15,0x1f1f1f1f::Q59,W1::W3::W23::Q1q,[W1,W3,Wa,W0,W4,W2,0xffffe0e0],W1::W3::W23::Q2n,W1::W3::Wa::W0::Wq::Qt,W1::Wa::Q4R,W1::W3::W0::W4::Wq::QW,W1::W3::Wa::W0::W4::Wq::Qm,W1::W3::W0::W4::W1P::Ql,W1::W3::W0::W4::W1P::Qm,W1::W3::W0::W4::0xffee0000::Q0,W1::W3::0xee00ee00::Q2g,[W1,W3,W0,W4,W2,0xffffee00],W1::W3::0xee00ee00::Q15]
def v3k14 : Array (List Nat) := #[W1::0xccc0ccc0::Q2j,W1::W3::Wa::Q4z,W1::W3::Wa::Q3m,W1::Wa::W0::Q3r,W1::W3::Q4A,W1::W3::Wa::Q2G,W1::W3::Wa::Q2N,W1::W2d::Q2j,W1::Q4v,W1::Wa::W0::W4::Q22,W1::Wa::Q2Q,W2v::Q4u,Q48,W1::WF::Q2i,W1::W3::W0::W4::W2::WE::Q3,W1::W3::W0::W2::QY,W1r::Q3M,W1r::Q5O,Q5a,W1::W1k::Q2w,Q5d,W1::W3::W1k::Q2h,W1::W3::W0::Q2d,W1::W3::W0::Q11]
def v3k15 : Array (List Nat) := #[W1::W3::W1k::W0::Q11,W1::W3::W1k::Q2u,W1::W3::W1k::Q1b,W1::W3::W1k::W0::W4::Q4,W1::W1k::Q2i,W1::W3::W1k::Q15,W1r::Q59,W1::W1k::Q4h,W1::W3::Wa::W0::Q2d,W1::W3::W1k::Q2E,W1::W3::Wa::W0::Q11,W1::W1k::Wa::W0::W4::Q4,W1::W3::W1k::W0::W4::Qb,W1::W3::Wa::W0::Q1N,W10::Q3R,W10::W3::Wa::Q2k,W1::Wa::W0::Q3G,[W1,W3,W0,W4,W2,W9,0xfffffefe],W1::W3::0xeeeee0e0::Q14,WK::Q59,W1::W3::Wa::Ww::Q15,W1::Wt::Q2n,W1::W3::0xeeeeee00::Q15,W1::W3::Wa::Q3n]
def v3k16 : Array (List Nat) := #[W1::W3::Wa::0xf0f0f000::Q15,W1::Wt::Q2j,W1::Wa::W0::Q20,Wz::Q4r,Wz::Q3Y,W1::W3::Wa::W0::Q20,Wz::W3::Q4t,Q56,W1::W3::W0::W2r::Q1d,W3::W0::W2r::Q16,[W1,W3,W0,W4,W2,0xfffff8f8],W1::W3::W0::0xf8f80000::Qj,W1::W3::W0::W2r::Qk,W1::W3::W0::W2r::Q1c,0x7f7f7f7f::Q3M,W1::W3::W0::0xff80ff80::Q0,[W1,W3,W0,W4,0xffff8080],[W1,W3,W0,W4,W2,0xffff8080],Wz::Q5g,W1::W3::W0::W7::Q20,Wz::W3::Q4d,Wz::Q5j,W1::W3::W0::W4::0xff88ff88::Ql,W1::W3::W0::W4::0xff880000::Q0]
def v3k17 : Array (List Nat) := #[0x88008800::W1::Q3f,[W1,W3,W0,W4,W2,0xffff8800],0x88008800::Q3N,Wz::Q5x,Wz::Q4K,Wz::W3::Q4z,Wz::Q5K,Wz::W1::Q4o,W1::W3::W0::W4::W1C::Q3,W1::W3::W0::W2::W1C::Q1,Q57,Q5b,Wz::Q3O,W1g::Q3M,W1g::W1a::Q3M,W1::W3::W0::0xf8f8f0f0::Qj,W1a::Q56,Q4H,W1a::Q4H,W1a::Q40,W1a::Q3O,W1a::Q3N,W1g::Q5r,W1a::Wz::Q2m]
def v3k18 : Array (List Nat) := #[Wz::Q46,Wz::Q4f,Wz::W3::Q4A,Wz::Q5z,We::Q5r,W1a::Q3M,Wz::Wd::Q2m,Wi::Q5r,Wz::W3::Q3g,Wz::Q45,[W1,Wj,W3,W0,W4,W1C],Wz::Q4p,0x88888080::Q3M,0x88888800::Q3N,Wz::Q5M,0x88888800::Q3M,Wz::W3::W0::WV::Qp,W1::W3::W0::Wg::Q1l,W3::W0::Wg::Q2B,W1::W3::W0::Wg::Q1a,W1::W3::W0::Wg::W4::0xfffefffe::Q0,W3::W0::Wg::WT::Q16,W1::W3::W0::Wg::WT::Qk,0xc8c8c8c8::Q3O]
def v3k19 : Array (List Nat) := #[[W1,W3,W0,W4,W2,0xffffc8c8],W1::0xc8c80000::Q2e,W1::0xc8c8c8c8::Q2f,W3::W0::Wg::Q39,W3::W0::Wg::Q2P,W1::W3::W0::Wg::Q2P,W1::W3::W0::Wg::Q34,W1::W3::W0::Wg::Wh::Qk,W1::W3::W0::Wg::W4::QG,W1A::Q3Z,W3::W0::Wg::Q2M,W1::W3::W0::W4::W1X::Ql,W1::W3::W0::W4::0xfffa0000::Q0,W3::W0::Wg::W4::W1X::Ql,W1::W3::W0::0xfa00fa00::Qu,W1::W3::W0::0xfa00fa00::Qk,W3::W0::Wg::Q3r,W3::W0::Wg::Q1o,W3::W0::Wg::Q1j,W3::W0::Wg::W4::Q1j,W3::W0::Wg::Q35,W3::WN::Q1h,W3::WN::Q33,Q4g]
def v3k20 : Array (List Nat) := #[W3::W0::Wx::Q16,W3::W0::Wg::Q3a,W1::W3::W0::Wg::Q1p,W1::W3::W0::Wg::W4::Q1p,W10::Q3Z,Q5v,W17::Q3M,W17::W1::W3::Q3y,W1::W3::W0::WZ::Q17,W3::W0::WZ::Q1B,W1::W0::W2h::Qj,W1::W0::WZ::W2h::Qj,W1::W3::W0::Q12,W1::W3::W0::WZ::Q12,W1::W3::W0::WZ::Qp,W3::W0::WZ::Q16,W1::W3::W0::WZ::QN,W1::W3::Q23,W1::W3::W0::WZ::W4::Q1,W1::W3::W0::WZ::Qk,W17::Q5l,W1::W3::W0::WZ::Q1q,W3::W0::WZ::Wg::Qp,W1::W3::W0::WZ::Wg::Q1]
def v3k21 : Array (List Nat) := #[W1::W3::W0::Wg::W2::QS,W1::Wt::Q4G,W1::W3::W0::0xfafafa00::Qk,W1::Wt::Q3Z,W1::W3::W0::0xfafafa00::Qj,W3::W0::Wg::WV::Qp,Wr::Wo::Q2e,WQ::Q2l,WQ::Wo::Q2l,WQ::Q3M,WQ::Wo::Q3M,Wo::Q59,0x50505050::Wo::W1::W3::Qj,Wo::W1::Q3e,Wo::Q47,Wo::Q56,W2i::Wo::Q2o,W2i::Wo::Q3M,Wo::Q5h,Wo::Q5t,Wo::Q5c,Wo::Q5m,Wo::Q5f,WL::Q2x]
def v3k22 : Array (List Nat) := #[WL::Wo::Q2x,WL::Q3M,WL::Wo::Q3M,Wo::Q57,Wo::Q5a,Wo::Q5b,Wo::Q5d,Wo::Q58,Wo::Q3N,Wo::Q5e,Wo::Q5p,WQ::Wk::Q2l,WQ::Q5s,Wo::Q4c,Wo::W1::W3::Q2A,Wo::Wk::Q47,Wo::Q4l,Wo::W1::W3::W0::W4::QF,WL::Wk::Q2x,WL::Q5s,Wo::Q43,Wo::W1::Q4x,Wo::Wk::Q3N,W1::WD::Q2t]
def v3k23 : Array (List Nat) := #[W1::WD::Q2g,[W1,WD,W0,W4,W2,W25],W1::0xecec0000::Q2A,W1::WD::Q2k,W1::Q36,W1::WD::Q2q,Wk::W1::WD::Q17,W1::WD::Q1F,W1::WD::W0::W4::QF,W1::WD::Q1r,W1::WD::Q2R,Wk::W1::Q36,W1::W3::WD::Q2g,W1::WD::Q2i,[W1,W3,W0,W4,W2,W25],W1::W3::0xecec0000::Q14,W1::W3::WD::Q2k,W1::W3::Q36,Wk::Q47,W1::W3::WD::Q1F,W1::W3::WD::Q1r,W1::W3::WD::Q2R,Wk::W1::W3::Q36,Wk::W1::W3::Q1q]
def v3k24 : Array (List Nat) := #[W1::W3::Wa::Q1F,W1::W3::Wa::Q1r,W1::W3::Wa::Q2R,Wk::Q5i,Wk::W1::W3::Q1E,Wk::Q5Q,W3::W0::Wg::Qz,W3::W0::Wg::Q1v,Wk::Q4G,Wk::W1::W3::W7::QF,Wk::W1::W3::W7::Q1l,Wk::W1::Q3z,Wk::W1::W3::W7::Q1v,Wk::W1::W3::Q2B,Wk::W1::Q2S,Wk::W1::W3::Q38,Wk::W1::Q3i,Wk::W1::W3::W7::Q1c,W1::W3::W0::W7::QF,Wk::W1::Q4O,Wk::Q5g,W1::W3::W0::W7::Qz,W1::W3::W0::W7::Q1v,Wk::W1::Q4C]
def v3k25 : Array (List Nat) := #[Wk::Q5j,W1A::Q4l,W1::W3::W0::WX::Ql,W1::W3::W0::WX::Qn,W1::W3::W0::WX::Qm,W1::W3::W0::W2::Qd,W1::W3::W0::WX::Q5,W1::W3::W0::WX::QE,Wk::W1::W3::W0::W2::Qd,W1A::Q3M,W1::W3::W0::W4::WX::Ql,W1::W3::W0::W4::WX::Q5,W1::W3::W0::W4::WX::QE,W1::0xeccceccc::Q14,[W1,W3,W0,W4,0xffffa000],[W1,W3,W0,W4,W2,0xffffa000],0xa000a000::Q3N,W1::W3::W0::W4::Wq::Q5,W1::W3::W0::W4::Wq::QE,Wk::W1::W3::W2s::Qj,W12::Q43,W1::W3::W0::Q24,W1::W3::W0::W4::Wh::QE,Wk::W1::Q5y]
def v3k26 : Array (List Nat) := #[Wk::Q5C,Wk::W1::Q4J,W1::W3::0xeca0eca0::Q14,Wk::W1::Q3E,Wk::W1::Wm::Q17,W1::Wm::Q2y,W1::Wm::Q4x,Wk::Q5D,Wk::Q5J,W1::W3::W0::W4::Wn::Q5,W1::W3::W0::W4::Wn::QE,W1::W3::W0::W4::Wl::Q2,W10::Q43,[W1,W3,W0,W4,Wl,W25],W1::0xcccc8080::Q2y,W1::W3::W0::W4::Wl::Q3,W1::Q3o,W1::W3::W0::W4::QI,W1::W3::W0::0xff00a000::Qz,Wk::W1::Q3o,W1::W3::W0::W4::Wl::Q4,W1::W3::W0::W4::W2::Wl::Q4,W1::Q3u,W1::W3::W0::W4::QO]
def v3k27 : Array (List Nat) := #[W1::W3::W0::W2::QO,W1::W3::W0::W4::W2::QO,W10::Q3M,[W1,W3,W0,W4,W2,Wl,W25],W1::0xcccc8080::Q2e,Q58,W1::W3::W0::W2::QI,W1::W3::W0::W4::W2::QI,Wk::W1::Q3u,0x5f5fffff::Q3M,Q52,W1::W3::W0::Q13,We::Q5s,Wd::Q4c,Wk::Q4D,Wk::Wd::Q3e,Wd::Q4l,Wd::Q43,Wk::Q5L,Wi::Q5s,W1::W3::0xececa0a0::Q14,W1::Wj::Q2A,Wk::Q4q,W1::Wj::Q2X]
def v3k28 : Array (List Nat) := #[W1::Wj::Q2y,0xa0a0a000::Q3N,Wk::Q5G,Wk::Q5H,W1::W3::W0::W4::0xffa0a0a0::Q0,W1::W3::W0::WV::Qz,W1::W3::W0::W7::0xfefe0000::Qj,[W1,W3,W0,W4,W2,0xffffa8a8],0xa8a80000::Q3M,W1J::Q3O,W1J::Q3N,W1J::Q4a,W1J::Q5g,[W1,W3,W0,W7,W4,W2,0xffffa8a8],0xa8a80000::Q56,W1J::W3::Q4d,W1J::Q5j,W1::W2a::Q2h,W1::W3::0xf0a0f0a0::Q17,W1::W3::W0::W7::Q39,W1::W0::W7::W4::Wq::Qn,W1::W3::W0::W7::W4::W1Z::Q0,Q5g,W1::W3::W0::W7::Q2P]
def v3k29 : Array (List Nat) := #[W1::W3::W0::W7::W4::W1H::Q0,W1A::Q56,W1::W3::W0::W7::Q2M,0xaaa8aaa8::Q5g,W1::Q5I,W1::W3::W0::W4::Ws::Qm,W1::W3::W0::Ws::Qk,W1::W3::W0::W4::W2::Qf,W1::W3::W0::W4::0xfffc0000::Q0,W1::W3::W0::W4::0xfffc0000::Qv,W1::W3::W0::W7::Q3d,W1::W3::W0::W7::W4::0xfffc0000::Q0,W1::W3::W0::W1Y::Qu,W1::W3::W0::W1Y::Q16,W1::W3::W0::W1Y::Qk,W1::W3::W0::W1Y::Qv,W1::W3::W0::W1Y::Q2B,W1::W0::W7::Q3r,W1::W3::W0::W7::Q1o,W1::W3::W0::W4::W2::W6::Qc,W1::W3::W0::W7::Q1j,W1::W3::W0::W7::W4::Q1j,W1::W0::W7::Q35,W1::W3::WN::Q17]
def v3k30 : Array (List Nat) := #[W1::W3::WN::Q2B,[W1,W3,W0,W4,W2,W6,0xfffffefe],W1::W3::W0::0xfcfca8a8::Qj,W1::W3::W0::0xfcfca8a8::Q17,W1::W3::W0::W7::Q3a,W1::W0::W7::W4::Q22,W1::W0::W7::Q1p,W1::W0::W7::W4::Q1p,W1::W2e::Q2S,Q4m,W1::W0::Wu::Q17,W1::W0::Wu::Q19,W1::W3::W0::W7::Q1p,W1::W3::W2e::Q17,Q5o,W1::W3::W0::Q3G,W1::W3::W0::W7::Q1N,W10::Q56,W1::W1v::Q2h,W1::W1v::Q3P,Q5F,W1::W3::W0::WJ::Q17,W1::W3::W0::W2::WW::Q1,Wy::Q3M]
def v3k31 : Array (List Nat) := #[Wy::W1::Q4Q,Q5V,W1::W3::W0::W2z::Qj,W1::W0::WA::Q1w,W1::W3::W0::WA::Q1f,W1::W3::W0::W1T::Q0,W1::W3::W0::WA::W1T::Q0,W1::W3::W0::WA::Qp,W1::W3::W0::WA::W4::Q4,W1::W0::WA::Q19,W1::W3::W0::WA::QN,W1::Q3I,W1::W3::W0::WA::W4::Q1,W1::W3::W0::WA::Qk,Wy::Q56,Wy::Q5V,W1::W3::W0::W7::W2z::Qj,W1::W0::WA::Wu::Q17,W1::Wj::Q3P,W1::W3::W0::WA::Q1q,W1::W3::W0::W7::W1T::Q0,W1::W3::W0::WA::W7::W1T::Q0,W1::W3::W0::WA::Q1l,W1::W3::W0::WA::W7::Qp]
def v3k32 : Array (List Nat) := #[W1::W0::WA::W7::W4::Q4,W1::W0::WA::Q2S,W1::W3::W0::WA::W7::QN,W1::W3::W0::WA::W4::Qc,W1::W3::W0::WA::Q1z,W1::W3::W0::WA::QP,W1::W3::W0::WA::Q1a,W1w::Q5j,W1::Wt::Q2r,W1::W3::W0::W2::W5::Qf,W1::W3::W0::0xfcfcfc00::Qk,W1w::Q56,W1::Wt::Q2h,W1::W0::W7::W4::W2w::Q0,W1::W3::W0::W4::0xfffcfcfc::Q0,W1::W3::W0::W7::WV::Qp,W1::W0::W7::WV::Q19,W1::W3::W0::WV::Q1z,0x2a2a2a2a::Q3M,W1f::Q59,W1f::Q56,W1f::Q5h,W1x::Q3M,W1x::W1f::Q3M]
def v3k33 : Array (List Nat) := #[W1f::Q57,W1f::Q5a,W1f::Q5b,W1f::Q5d,W1f::Q58,W1f::Q3N,W1f::Q5e,W1x::W1::Q4F,W1f::W1::Q4I,W1f::W1::W15::Q2f,W3::0xeaeaeaea::Q2g,[W1,W3,W0,W4,W2,0xffffeaea],W1::W3::0xeaea0000::Q14,W1::W3::0xeaeaeaea::Q15,W1::W3::Wa::W0::Q1V,W1::W15::Q3Y,W1::W0::W7::Q1V,W1::W3::W0::W7::Q1V,W1::W15::Q4C,W1::W3::W0::W4::0xffc0ffc0::Ql,W3::0xeaaaeaaa::Q14,[W1,W3,W0,W4,0xffffc000],[W1,W3,W0,W4,W2,0xffffc000],[W1,W3,W0,W4,W6,W1q]]
def v3k34 : Array (List Nat) := #[W1::W3::Q2b,W1::W3::W0::W2::W1q::Q1,0xaaaa8080::Q3M,W1::W1v::Q2e,W1::W15::W3::Q2b,0x3f3fffff::Q3M,Q53,W1::Q3L,Wi::W1::Q4F,W1::0xc0c0c000::Q2f,W1A::W1::Q3f,Q4l,W1::W3::W0::Wq::Q1y,W1::W3::W0::Wq::Wn::Qn,W1::W2a::Q3l,W1::W2a::Q3O,[W1,W3,W0,W4,W2,0xffffcc88],W1::0xcc880000::Q2e,W1::W2a::Q3Q,0xf5f0f5f::Q3M,[W1,W3,W0,W4,W2,0xfffff0a0],W1::W3::W0::W4::Wq::Qx,W1::W3::W0::Wq::Q1j,W1::Q5z]
def v3k35 : Array (List Nat) := #[W1::W3::W0::W2u::Qu,W1::W3::W0::0xff00cc00::Qu,W10::Q3X,W1::W3::W0::W4::0xffaaf0a0::Q0,W1w::W1::Q3f,Q41,W1::W3::W0::W4::0xfffaf0f0::Q0,W1::W3::W0::W1Z::Qy,W1::W3::W0::W4::W1Z::Q2,W1::W3::W0::W1Z::Qk,W1::W1Q::Q2h,W1::W3::W0::0xfefcfefc::Qj,W1::W3::W1Q::Q2g,W1::W1Q::Q2i,[W1,W3,W0,W4,W2,0xffffeecc],W1::W3::0xeecc0000::Q14,W1::W3::W1Q::Q2k,W1::W3::W1Q::Q15,W1::W3::W0::W2s::Qu,W1::W3::W0::W2s::Qk,W12::W1::W3::W0::W7::Qu,W1::W3::W0::W7::W4::W2::Qg,W12::Q5j,W1::W3::W0::Wq::W2::Qg]
def v3k36 : Array (List Nat) := #[W12::W1::W3::W0::QR,W1::W3::W0::W4::Wq::W2::Qg,W12::Q5x,W1::W3::W0::W4::W1t::Q3,W1::W3::W0::W2::W1t::Q1,W1w::Q3M,Q3N,W12::Q3N,Q54,W2t::Q40,We::Q5t,W12::Q41,Wd::W1::W3::Q25,Wi::Q5t,W12::Q45,W1::Wj::W3::Q25,W1::W3::W0::W4::Wh::Q1y,[W1,W3,W0,W4,W2,0xffffaa88],0xaa880000::Q3M,W2b::Q3O,W2b::Q3N,W1::W3::W0::0xfaf8faf8::Q1d,W2b::Q5g,W1::W3::W0::W4::Wh::Q1G]
def v3k37 : Array (List Nat) := #[0xf3f0f3f::Q3M,[W1,W3,W0,W4,W2,0xfffff0c0],W1::W3::W0::Q3v,W1::W3::W0::W4::Wh::W2::Qx,W1::W3::W0::Wh::Q1j,W1::W3::W0::W4::Q1Y,[W1,W3,W0,W4,Wh,W2,W6,W29],W1::W3::WN::Q2p,W1::W3::WN::W0::Q2P,W1::W3::W0::W4::W2::W6::Qi,W1::W3::W0::Wh::Q1N,W1::W3::W0::W4::W2::W9::Q8,W10::W1::Q5y,W1::W3::W0::W4::W2::W9::Qf,W1::W3::W0::W4::0xffccf0c0::Q0,W1::Wt::W0::Qr,Q45,W1::W3::W0::W4::0xfffcf0f0::Q0,W1::W3::W0::W1H::QA,W1::W3::W0::W4::W1H::Q2,W1::W3::W0::W4::W1H::Q4,W1::W3::W0::W1H::Qk,W1::W3::W0::W4::Wh::0xfffcf0f0::Q0,W1::W3::W0::W4::W1H::Qv]
def v3k38 : Array (List Nat) := #[W1::W3::W1R::Q2i,[W1,W3,W0,W4,W2,0xffffeeaa],W1::W3::0xeeaa0000::Q14,W1::W3::W1R::Q15,W1::W3::W1R::Q2Y,[W1,Wm,W3,W0,W4,W2,0xffffeeaa],W1::Wa::W0::W1D::Qj,W1::Wm::Q2E,W1::Wm::Wa::W0::Qu,W1::Wm::Wa::W0::Qt,W1::Wm::Q4t,W1::Wa::Q2Y,W1::Wm::Wa::Q2k,W1::Wm::Q2n,W1::Wm::W3::W0::Wg::Qr,W1::Wm::W3::W0::W1X::Q0,Wm::W3::Q4w,W1::W3::W0::Wg::Q1A,W1::Wm::Q4G,0x30f030f::Q3M,0xa8a0a8a0::Q3M,W1::W3::W0::W1D::Qu,[W1,W3,W0,W4,W2,0xfffffcf0],W1::W3::W0::W1D::Qk]
def v3k39 : Array (List Nat) := #[W1::Wm::W0::W7::Qu,W1::Wm::W0::W7::Qv,W1::Wm::Q4d,W1::W0::W7::Q1A,W1::Wm::W0::Q38,W1::Wm::Q2r,W1::Wm::W0::W7::Qr,W1::Wm::W3::W0::Qv,W1::Wm::W3::Q4d,W1::W3::W0::W7::Q1A,W1::Wm::W3::W0::Wq::Ql,W1::W3::W0::Wq::QC,W1::Wm::W3::W0::Wq::Qm,W1::Wm::W3::W0::Q1s,W1::W3::W0::Wh::QC,W1::Wm::W3::W0::Q1I,W1::Wm::W0::Q2P,W1::Wm::W3::W0::Q1y,W1::W3::W0::Wn::QC,W1::Wm::W3::W0::QH,W1::W3::W0::W4::W2::W6::Q7,W1::Wm::Q46,W1::Wm::Q4f,W1::Wm::W3::W0::Q1T]
def v3k40 : Array (List Nat) := #[W1::W3::W0::W4::Wv::Q3,W1::W3::W0::W2::Wv::Q1,[W1,W3,W0,W4,W2,Wv,0xffffeeaa],0xaaaa8800::Q3M,W1::0xcc000000::Q2m,Wi::Q5m,W1::Wm::W3::Q3h,W1::Wm::Wj::Q2h,W1::Wm::Wj::W0::Qr,W1::Wm::Wj::Q3l,W1::Wj::Q3w,[W1,W3,W0,W4,W2,0xffffaaa0],W1A::Q5b,W1A::Q3N,W1A::Q5g,[W1,W3,W0,W4,Wn,W2,0xffffaaa0],W1::W3::W0::W4::Wn::Q1G,0x333f333f::Q3M,W1::0xccc0ccc0::Q3O,[W1,W3,W0,W4,W2,0xffffccc0],W1::W3::W0::W4::Wn::W2::QX,W1::W3::W0::W4::Wn::Qx,W1::W3::W0::Wn::Q1j,W1::W3::W0::W4::W2::W6::Qa]
def v3k41 : Array (List Nat) := #[W1::W3::W0::W4::Wn::Q1S,W1::W3::WN::Q1f,W1::W3::WN::Q2M,W1::W3::W0::Wn::Q1T,[W1,W3,W0,W4,W2,W6,0xfffffffa],W1::W3::W0::W4::0xfff0aaa0::Q0,W1::W3::W0::Wn::Q1p,W1::W1v::Q3W,W1::Wt::Q3l,W1::Q3b,0xaaaaaaa0::Q3M,W1::W3::W0::W4::0xfff00000::Q2,W1::W3::W0::0xfff00000::Qk,W3::W0::0xfaaafaaa::Q16,W1::W3::W0::0xfaaa0000::Qj,W1::W3::W0::0xfaaafaaa::Qk,W1::W3::W0::W2c::Q16,W1::W0::W2c::Q19,W1::W3::W0::W2c::Q18,W1::W3::W0::0xfccc0000::Qj,W1::W3::W0::W2c::Qk,W1::W3::W0::W7::Q29,[W1,W3,W0,W4,W6,W20],[W1,W3,W0,W4,Wb,W20]]
def v3k42 : Array (List Nat) := #[W1::W3::W0::W2::W20::Q1,0xaaaaa000::Q3M,W1::0xccccc000::Q2e,W3::W0::0xfaaaaaaa::Qj,W1::W0::0xfccccccc::Qj,W1::W3::W0::W4::W6::Wb::Q3,W1::W3::W0::W2::W6::Qs,W2v::Q3O,W1::W3::W0::0xff00cc00::Q16,Q5P,W1::W3::W0::W4::W6::W9::Q9,W10::Q40,W10::Q46,W1::W3::W0::W4::W6::W9::Qc,W1::W1v::Q2m,W1::W3::W0::W4::W6::W9::Qa,W1::W3::W0::0xff00f000::Qp,Q43,W1::W3::W0::W6::QD,W1::W3::W0::W4::W6::QD,W10::Q3O,W1::Q4x,W1::W3::W0::W2::W6::W5::Q9,W1w::Q4f]
def v3k43 : Array (List Nat) := #[W1::W3::W0::W2::W6::QS,W1::Wt::Q4f,W1::W3::W0::W2::W6::QT,W1w::Q3O,W1::Wt::Q3O,W1::W3::Q3F,W1::W3::W0::W4::W6::WE::Q3,W1::W3::W0::W2::W6::QY,W1::W3::W0::Q3J,W1::W3::W0::0xff00ee00::Q16,W1::W3::W0::0xfcfcf8f8::Qj,W1::W2d::Q2i,W1::W3::W0::W4::0xffccff88::Ql,W1::Q4p,W1::W2d::Q4v,WO::Q3M,W1::W0::W2A::Qj,W1::W3::W0::0xfff0ffa0::Q0,W1::W3::WN::Q18,W1::W3::WN::Q15,W1::W3::WN::Q2q,WO::Q57,W1::W0::W2A::Q16,W1::W3::W0::W2A::Q16]
def v3k44 : Array (List Nat) := #[W1::W3::W0::0xfff0ffa0::Ql,W1::W3::W0::W4::0xfff0ffa0::Ql,W1::W3::WN::Q1o,W1::W3::WN::W0::Q1Q,W1::0xcccccc88::Q3O,W1::W3::W0::W2u::Qk,W1::W3::W0::W4::0xffcceecc::Ql,W1::W3::W0::WV::Qp,W1::W3::W0::W2u::Q1Q,W18::We::Q2e,W18::We::Q3M,We::W1::W3::0xddddffff::Q14,Wc::Q2l,Wc::We::Q2l,Wc::Q3M,Wc::We::Q3M,We::Q59,W1::W3::Q3j,We::W1::W3::Q3j,W2B::We::Q3M,We::Q5l,We::Q56,We::W1::Q4F,We::W1::W3::W0::W4::0xff55ffff::Q0]
def v3k45 : Array (List Nat) := #[W11::We::Q2o,W11::We::Q3M,We::Q5h,We::Q5c,We::Q5m,We::Q5f,We::Q5A,WU::We::Q2x,WU::We::Q3M,We::Q3O,We::Q57,We::Q5a,We::Q5b,We::Q5d,We::Q58,We::Q5u,We::Q3N,We::Q5e,We::Q5p,W18::We::Wd::Q2e,Wc::Wd::Q2l,Wc::We::Wd::Q2l,Wc::Q5a,We::Q48]
def v3k46 : Array (List Nat) := #[We::Wd::Q48,We::Q5E,We::W1a::Q3M,Wd::W1::W3::Q3j,We::Q5v,We::0xa0a00000::Q3M,We::Wd::Q56,W11::We::Wd::Q2o,We::Q41,We::Wd::Q41,We::W1::W3::W0::W4::Qy,We::W2t::Q3M,WU::We::Wd::Q2x,We::Wd::Q3O,We::Wd::Q3N,W1::WF::W0::Q1U,W1::WF::Q2g,W1::WF::Q2k,W1::WF::Q15,W1::WF::Q2U,Wd::W1::WF::W0::Q1U,W1::WF::Q1n,Wd::W1::WF::Q1n,Wd::W1::WF::Q1b]
def v3k47 : Array (List Nat) := #[Wd::WF::Q2g,Wd::W1::WF::Q15,W1::WF::Q2h,Q5S,W1::W3::WF::Q2g,Q5O,W1::W3::WF::Q2k,W1::W3::WF::Q2U,Wd::W1::WF::Q2h,Wd::Q5S,W1g::Q5a,Wd::Q4H,W1a::Q41,W1::W3::Wa::Q2U,Wd::W1::Q4h,Wd::Q5n,Wd::W3::Q4t,Wd::W1::Q4u,Wd::W1::Q4v,Wd::Q5i,W1h::Q3M,W1h::Q5v,W1::W3::W0::WH::Q17,W1::W3::W0::WH::Q1U]
def v3k48 : Array (List Nat) := #[W1::0xc8c8c0c0::Q2e,W1::W3::W0::WH::Q1d,W1::W3::W0::WH::Qp,W3::W0::WH::Q16,W1::W3::W0::WH::Q19,W1::W3::Q3y,W1::W3::W0::WH::Qk,W1::W3::W0::WH::Q1c,W1h::Q5a,W1::W3::W0::WH::Qy,0x5f5fffff::Q5a,Wd::Q52,Wd::W1::W3::W0::Q13,Wd::Q4S,W1::W3::W0::W7::Qy,Wd::W1::W3::W0::W7::Qy,Wd::Q5g,Wd::W1::W3::Q3A,Wd::W3::Q4d,Wd::W1::Q4y,Wd::Q5o,Wd::Q5j,W1::W3::0xeaeac0c0::Q14,W1w::Q41]
def v3k49 : Array (List Nat) := #[W1::W3::W0::WI::Ql,W1::W3::W0::WI::Qn,W1::W3::W0::WI::Qm,Wd::W1::W3::W0::WI::Q2,Wd::W3::W0::WI::Ql,Wd::Q3N,W1::W3::W0::W4::WI::Ql,W1::Q50,Wd::Q54,Wd::W3::W0::W4::Wq::Q2,Wd::Q5x,Wd::W1::W3::W0::Wq::Qk,Wd::Q5R,Wd::Q4K,Wd::W1::Q3w,Wd::W3::Q4z,Wd::Q5K,Wd::W1::Q4o,W1::W3::W0::0xfaaaf000::Qj,Wd::W1::Q4T,Wd::W1::Q4U,Wd::Q46,Wd::Q2s,Wd::Q4E]
def v3k50 : Array (List Nat) := #[Wd::Q4f,Wd::W3::Q4A,Wd::Q5z,Wd::W1::Q4V,Wd::W1::Q2s,Wd::W1::Q4E,Wd::Q4s,Wi::Q5a,Wd::W3::Q3g,W1::Wj::Q2z,Wd::Q45,Wd::Q4p,WK::Q5a,Wd::Q4g,Wd::Q4m,Wd::W1::Q3b,Wd::Q4W,Wd::W1::W3::Q3H,Wd::Q5M,Wd::W3::W0::Q2a,W1::W3::W0::Wb::QD,W1::W3::W0::W4::Wb::QD,W1::W3::W0::W2::Wb::QD,W10::Q5b]
def v3k51 : Array (List Nat) := #[W1::W1v::Q2i,W1::Q4I,W1::Wt::Q2Q,W1::W3::W0::W2::Wb::QT,Q5D,W2v::Q3N,W1::W3::W0::W2::Wb::WW::Q1,0xf0f3f3f::Q3M,W1::W3::W2e::Q18,W1::W3::W2e::Q15,0xf0f3f3f::Q5b,W1::W3::W0::W4::0xffaaeeaa::Qn,Wi::W1::W2j::Q2e,0x2222aaaa::Q5w,W1d::Wi::Q2l,W1d::Q5w,Wi::Q59,W1::W3::Q3B,Wi::W1::W3::Q3B,0x3030f0f0::Q5w,Wi::Q5l,Wi::Q56,Wi::W1::W3::W0::W4::0xff33ffff::Q0,W1y::Wi::Q2o]
def v3k52 : Array (List Nat) := #[W1y::Q5w,Wi::Q5h,Wi::Q5c,Wi::Q5f,Wi::Q5A,W1U::Wi::Q2x,W1U::Q5w,Wi::Q40,Wi::Q57,Wi::Q5b,Wi::Q5d,Wi::Q58,Wi::Q5u,Wi::Q3N,Wi::Q5e,Wi::Q5p,Wi::W1::W3::Q3g,Wi::W1a::Q3M,W1d::Wi::W1::Wj::Q14,W1::Wj::W3::Q3B,Wi::Q5F,Wi::W1::0xc0c00000::Q2e,Wi::W1::Wj::Q3P,W1y::Wi::W1::Wj::Q1e]
def v3k53 : Array (List Nat) := #[Wi::Q45,Wi::W1::Wj::Q2C,Wi::W1::Q4L,Wi::W1::0xcc000000::Q2e,Wi::W1::Wj::Q3W,W1U::Wi::W1::Wj::Q1k,Wi::W1::Q4p,Wi::W1::Wj::Q2f,W1::W1E::Q2i,W1::W3::W1E::Q2i,W1::W3::W1E::Q15,W1g::Q5d,W1a::W3::Q3g,W1::Wj::W3::Q1X,W1a::Q45,W1a::Q4p,W1::W3::Wa::Q3h,W1::Wj::Q4h,W1::Wj::Q4a,W1::W3::Wa::Q1u,W1::Wj::W3::W0::W4::Qb,W1::Wj::Q4Z,Wj::Q4S,W19::Q3M]
def v3k54 : Array (List Nat) := #[W19::Q5F,0xa8a8a0a0::Q3M,W1::W3::W0::WJ::Q1i,W1::W3::W0::WJ::Q1d,W1::W3::W0::WJ::Q1f,W1::W3::W0::WJ::Q2c,W1::W3::W0::WJ::Qp,W1::W0::WJ::Q19,W1::W3::W0::WJ::Q19,W1::Q4Q,W1::W3::W0::WJ::Qk,W1::W3::W0::WJ::Q1c,W19::Q5d,W1::W3::W0::WJ::QA,W1::W3::W0::WJ::W4::QA,W1::Wj::W3::W0::Q2c,0x3f3fffff::Q5d,Wj::Q53,W1::Wj::Q3L,W1::W3::W0::W7::QA,W1::Wj::W3::W0::W7::QA,W1::Wj::Q42,W1::Wj::W3::Q3A,W1::Wj::Q4y]
def v3k55 : Array (List Nat) := #[W1::Wj::Q4e,W1::Wj::Q44,W1::Wj::W3::W0::Wq::Qt,0xaa88aa00::Q45,W1::W3::W0::WB::Ql,W1::W3::W0::WB::Qn,W1::W3::W0::WB::Qm,W1::Wj::W3::W0::WB::W26::Q0,W1::Wj::W3::Q21,W1::Wj::W3::W0::WB::Q4,W1::Wj::W0::WB::Qn,W1::Wj::Q2f,0xaa88aa00::Q3M,W1::W3::W0::W4::WB::Ql,W1::Q51,W1::Wj::W3::W0::WB::Qt,W1::Wj::W3::W0::W4::Wn::Q2,W1::Wj::W0::W4::Wn::Qn,W1::Wj::W3::Q3m,W1::Wj::Q4o,W1::W3::W0::0xfcccf000::Qj,W1::Wj::Q4T,W1::Wj::Q4U,W1::Wj::Q4V]
def v3k56 : Array (List Nat) := #[W1::Wj::Q2s,W1::Wj::Q4E,W1::Wj::Q2Q,W1::Wj::W3::W0::W4::Wb::Q3,W1::Wj::Q31,WK::Q5d,Wj::Q4g,W1::Wj::Q2D,W1::W3::Ww::Q1u,W1::Wj::Q3b,W1::Wj::W3::Ww::QB,W1::Wj::W3::Q3n,W1::W3::W0::W2::W9::QS,W1::Wt::Q4M,W1::W3::0xf0f0f000::Q1N,W1::Wt::Q3Q,W1::W3::W0::Q29,W14::Q3M,W14::W10::Q3M,W1::W2k::Q14,W10::W1::W2k::Q14,Q55,W10::Q55,W10::Q3N]
def v3k57 : Array (List Nat) := #[W10::Q5e,W14::Q58,W1::W2k::Q2k,W1::W3::W2k::Q2k,W1::W3::W0::W2C::Qm,[W10,W3,W0,W4,W2,W29],W10::Q5o,W10::W1::Q4o,W1::W3::W0::W2::W9::WW::Q1,W1M::Q3M,W1M::W1::W1v::Q2e,W1::W1v::Q2f,W1M::Q58,W1::W1v::Q4e,W1::W1v::Q4o,W1::0xccccccc0::Q3Q,W1::W3::W0::W4::0xffccfccc::Qm,W13::Q2e,W13::WK::Q2e,W13::Q3M,WY::Q2l,WY::WK::Q2l,WY::Q3M,WY::WK::Q3M]
def v3k58 : Array (List Nat) := #[0xf0f0::WK::W1::W3::Qj,WK::Q56,0xf00ff00::WK::Q2o,WK::Q5h,WK::Q5c,Wf::WK::Q2x,Wf::WK::Q3M,WK::Q57,WK::Q5b,WK::W1::W3::Q18,WK::Q58,WK::Q3N,WK::Q5e,W13::Q4j,WY::W1::Q2O,WY::Q5u,WK::Q4g,WK::Q4m,WK::W1::W3::Q2D,WK::W1::Q3b,WK::W1::W3::Ww::Q18,WK::W1::Q4N,W3::W0::Wx::Q17,W3::W0::Wx::W4::0xfffaffaa::Q0]
def v3k59 : Array (List Nat) := #[W3::W0::Wx::Q19,W3::W0::Wx::QN,W3::W0::Wx::Q18,W3::Q3x,W3::W0::Wx::Q1c,W3::W0::Wx::Q1i,W1::W3::Q3x,W1::W3::W0::Wx::Q1c,W0::Wx::Q1w,W3::W0::Wx::QM,W3::Ww::Wx::Q18,W3::Ww::Q3x,W1::W0::Wu::Q1i,W1::W0::Wu::Q16,W1::W0::Wu::Q18,W1::Q3p,W1::W0::Wu::Q1c,W1::W3::W0::Wu::Q16,W1::W3::W0::Wu::Q18,W1::W3::Q3p,W1::W0::Wu::QM,W1::Ww::Wu::Q18,W1::Ww::Q3p,W1::W3::W0::W7::QM]
def v3k60 : Array (List Nat) := #[W1::W3::Ww::Q2r,W1::W3::W0::W1b::Ql,W1::W3::W0::W1b::Qn,W1::W3::W0::W1b::Qm,W1::W3::Ww::W1b::Qm,W1::Q4N,W1::W3::W0::W4::W1b::Ql,W1::W3::Ww::Q1N,W1::W3::Ww::W0::QD,W1::W3::0xeeeeeecc::Q15,W1::W3::W0::0xfafafaf0::Qk,W1w::W1::W3::W0::QR,0xaaaaaa88::Q3N,WC::Q3N,W1::W3::0xeeeeeeaa::Q15,W1::W3::W0::0xfcfcfcf0::Qk,W1::Q3C,W1::Wt::W3::W0::QH,0xaaaaaaa0::Q3N,0xf0f0fff::Q3N,W1::W3::W0::0xfafafaaa::Qk,W1::W3::W0::0xfcfcfccc::Qk,W1::W3::W0::0xfafafaf0::Qj,W1w::Q3N]
def v3k61 : Array (List Nat) := #[WC::Q3M,W1::W3::W0::0xfcfcfcf0::Qj,0xf0f0fff::Q3M,W1::W3::W0::W24::Qk,W1::W3::W0::W4::W24::Qk,W1::W3::W0::W4::W2w::Ql,W1::W3::W0::W4::W2w::Qm,0xaaa0a0a0::Q3M,W1::W3::W0::W4::0xfff0f0f0::Q2,W1::W3::W0::W4::0xfff0f0f0::Qn,W1::W3::W0::WV::W4::QK,W1::W3::W0::WV::W4::QL,W1::W3::W0::WV::W4::QX,W1::W3::W0::WV::Q1J]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def g10u2p3 := LiteralBank.bank 9 1478 #[v3k0,v3k1,v3k2,v3k3,v3k4,v3k5,v3k6,v3k7,v3k8,v3k9,v3k10,v3k11,v3k12,v3k13,v3k14,v3k15,v3k16,v3k17,v3k18,v3k19,v3k20,v3k21,v3k22,v3k23,v3k24,v3k25,v3k26,v3k27,v3k28,v3k29,v3k30,v3k31,v3k32,v3k33,v3k34,v3k35,v3k36,v3k37,v3k38,v3k39,v3k40,v3k41,v3k42,v3k43,v3k44,v3k45,v3k46,v3k47,v3k48,v3k49,v3k50,v3k51,v3k52,v3k53,v3k54,v3k55,v3k56,v3k57,v3k58,v3k59,v3k60,v3k61] #[0x224509152e58b932e48b962244b9626589162258a902844a17265c91,0x6285c9972c48b91225cb132c409152048a13224cb94285cb92225cb9,0x42e5cc162e54a912244b98285c9982448b91225cb162a50a13264cb9,0x72e60b162244b972c5ca9528509972a5cb972260b97245cb982e60a1,0x62e5cc1824448972e50b18304c8943048b9426589932e5cb952a5cc1,0x624588962a4ca922a409142250893265cb953048b942e60b162850b1,0x72e60b982e5cb172c58a962e54a15284ca972c408132e48b96285899,0x42a448912260b98305cc172e58a962a54a152a50a1322609982244c1,0x2224cb92225cb962a54a142660911225cc17305cb972e58a972c54a9,0x4425d32448993a64e953a74c913274c9d32044813a54e99324505899,0x64e811204c9d3204e9d3a74ea10264c9d2a74ea13a74c9d3a4425932,0x746813a0269d3a0409d3264a952a542593264c992a44895120428489,0x74e9d1a74c992a54e9d3a74c992a4425d3244c993244e9d3264c8122,0x14e850a64c951a02c850174e9932642593264a912a442448264c9932,0x340813a74c993a64a9d2a74e813a750a13a74c893264e9d3274e9932,0x1225922048813a64c950964c953264c9522446812a122510284e9d02,0x5284c8912a5cb17265c91722448912c4cb122c448952850894224489,0x44e9d32540993a34c993a64c952a448992a644993254e5cb112258a9,0x64a953264c813a74e993264a9d3244c9d3a64c953264a993274e992a,0x44990204e993a74e99224469d3a84e993244e993264a893a64e8532,0x5488d1a02e992a4488d0144484b274c99127429d3264a9d32648992a,0x64c9d3a150813284a993a840813a7429d3244c990a64a992a34e8532,0x74c813a0408d0274c9d424489d0204ea13a74e9d4254c9d2a650952a,0x74c992a540912a122593254c993264a9132048950912c8122040813a,0x12e58b932e40b912258a94225d3a74a9502048990204e993a64e9d32,0x74a9d3a440890144484b2242992a64c951274e9d3274e991a64c9cb9,0x64e9d3264a993a34c993a448993204a9102540810274e9d3212e8932,0x509d3a84e990984c9132642994264a80b2540591204a850264e9d32,0x54c993a64e952a4489d3a646993a64c9932640952204a9d0274e9d02,0x74e9d3a64c9d3a74c9d3a64e9d4254a992264e952a64c950a12e9d3a,0x4e953a740814274e9d4264e84c274c993a64c992a54a80b214e8132,0x7409d0204e990204e9d1a344850264c9d3244e993a64899326429102,0x44684ba64c911a12e812a648913a74e990204e813a04e990274c9502,0x128589962c448962654a912a50a1122448942244ba04a991274c9522,0x44e5c8922c58a912c48a952450a1322448912a5cb142e4cb922e5889,0x54a848974e9d3a54a952a542552a54e8d3a448993264a912a44a9932,0x54e813264c99320469d3a74e9d3264a992a342550974c913a64c9912,0x548910164a951a02c9d3274e9d3264a993a7489d3a74c8d3a74e991a,0x12c54a912a50a11224499542593212e9932740990204e9d3254e9d32,0x72e44b932c58a912c4ca952248a152e58a17265cb962244a162c5889,0x64c950974c913a64c993264c850912c993254a952a64a951a12c9d32,0x74e9d2274e9d3a64a9d0a04c993264c993214c9d3a74e993254a8d09,0x74e992234484ba64a911a24244b2040813a74c952a44880b274c9d32,0x12244b962e58b972244b16225489122448912244aa24e9d0964244ba,0x54c992264e9d3254c992a64c911a74c953254c95325489cb952a50a1,0x14e9d3a64251096489122122992a446848a6488d3264e813264c993a,0x1d3a74e9d32]
def v4k0 : Array (List Nat) := #[W1K::W1::W1G::Q2e,Q5q,Wr::W3::0xcececece::Q2g,Wr::W1::W3::0xcececece::Q15,0x8080000::Q3M,0x8080808::Q3O,0x8080808::Q3N,Wr::W3::Q4t,Wr::Q5i,Wr::Wk::Q2I,Wr::Q2y,Wr::Q4x,Wr::Wk::Q2f,Wr::W1::Q4O,Wr::Q5g,Wr::W3::Q4d,Wr::W1::Q4C,Wr::Q5j,Wr::W3::W0::W4::0xff0aff0a::Ql,Wr::Q5x,Wr::Q5B,Wr::W1::Q5y,Wr::Q5C,Wr::W1::Q4J]
def v4k1 : Array (List Nat) := #[Wr::W1::Q3E,Wr::Wm::Q3O,Wr::Q5D,Wr::Q5J,Wr::W1A::Q2e,Wr::W3::Q4z,Wr::Q3O,W1e::W1::0xcececccc::Q14,W1e::Q4D,W1e::Q56,W1e::W1::W3::W0::0xff0aff00::Q0,W1e::Q3O,W1e::Q3N,Wr::Q4D,Wr::W3::W0::Q3r,Wr::Q46,Wr::Q4f,Wr::W3::W0::W4::Q1j,Wr::W3::Q4A,Wr::Q5z,W1e::Q3M,Wr::Q5L,Wr::Q4q,Wr::Q4p]
def v4k2 : Array (List Nat) := #[Wr::W10::Q2e,0xa0a0a00::Q3N,Wr::Q5G,Wr::Q5H,0xa0a0a00::Q3M,Wr::W1G::Q3U,Wr::W1G::Q2f,W1B::Q3M,Wr::W1I::Q2e,Wp::Q5U,Wr::Wp::Q3O,Wr::Wp::Q3N,Wr::0xafaaafaa::Q2e,[Wr,W1,W3,W0,W4,W2,W2f],Wr::W1V::Q3O,Wr::W8::Q5B,W8::Q4D,Wr::Wf::Q5c,Wf::W1::W3::W0::W4::Qh,Wr::Wf::Q2m,[W8,W1,W3,W0,W2,0xffffcf00],W8::W1::W3::0xcfcfcf00::Qq,Wp::Q4b,Wp::W1::W1I::Q2f]
def v4k3 : Array (List Nat) := #[0x8080808::W1I::Q2e,Wp::W1::Q4t,Wp::W1::Q2W,Wp::W1::Wa::Q2k,Wp::Q4r,Wp::W1::Wa::Q2q,Wp::Q5i,W1m::Q56,Wp::W1::Q4C,Wp::W3::Q4w,Wp::W1::Q4G,Wp::Q4c,Wp::Q43,Wp::W1::Q4x,Wp::Wk::Q3N,Wp::W1::W0::Q1V,Wp::W1::W15::Q15,Wp::W1::Q4R,Wp::W1::Wm::W0::Qu,Wp::W1::Wm::Q2g,Wp::W1::Q2Y,Wp::W1::Wm::Q15,Wp::W1::W3::Q4z,Wp::Q4n]
def v4k4 : Array (List Nat) := #[W1m::Q4q,W1m::W1::W3::W0::0xff0cff00::Q0,W1m::Q5f,W1m::Q40,W1m::Q3N,Wp::Q4q,Wp::Q5F,[W1m,W1,W3,W0,W4,W2y],Wp::W1::W0::Q3r,Wp::W1::Q46,Wp::W1::Q4f,Wp::W1::Q4A,Wp::Q5v,Wp::W1::W0::W4::Q22,Wp::W1::Q2Q,W1m::Q3M,Wp::W1::Q4M,Wp::W1::W1v::Q14,Wp::Q4g,Wp::Q4m,0xc0c0c00::Q3N,Wp::W1::Wt::Q15,W8::W1::W1I::Q2f,Wp::W1::W1G::Q2f]
def v4k5 : Array (List Nat) := #[Wp::W1::0xcf00cf00::Qq,Wp::W1::W28::Q15,Wp::W8::Q4r,W8::W1::Q4C,W8::W1::W3::W0::W4::0xff0cff0c::Ql,W8::W1::W3::W0::W2::W2y::Q1,W1S::Q3M,W8::Q4q,Wp::W8::Q4q,Wp::W1::W3::W0::W2::W1W::Q1,Wf::W1::W1I::Q2e,Wp::Wf::Q4b,Wf::Q56,Wp::Q58,[Wf,W1,W3,W0,W4,W2y],Wp::Wf::Q40,W8::Wd::W1I::Q2e,Wp::W8::Q4D,Wp::W8::W1::Q2Q,W1B::W1::Wm::Q14,0xe0e0000::Q3M,W1B::Q57,W1B::Q4n,W1B::Q58]
def v4k6 : Array (List Nat) := #[W1B::Q3N,W1B::Q5q,W1B::Q5i,W8::W1::Wa::Q2T,W8::W1::Wa::Q2r,W8::W1::W3::WT::Q18,0xf0e0f0e::Q3M,W8::W1::W3::W0::W4::W1P::Ql,W8::W1::Wa::Q2Q,W1S::Q4b,W8::W1::W3::W0::W2::QY,0xf0f0e0e::Q3M,W8::W1::W3::Q2d,W8::W1::W3::Wa::Q2d,Wf::Q59,W21::Q5i,W8::W1::Wt::Q2n,W8::W1::W3::0xeeeeee00::Q15,W8::W1::Wt::Q2j,0xf0f0808::Q3M,W8::W1::W3::0xf8f8f0f0::Qj,Wr::Q3N,W1K::Q5l,W8::W3::W0::Wg::Q2P]
def v4k7 : Array (List Nat) := #[W8::W1::W3::Wg::Q34,W8::W3::Wg::Q1o,W8::W10::Q3e,W8::W1::W3::WZ::QN,W8::W1::W3::Q23,W8::W1::Q36,W8::W1::W3::Q36,W8::Wk::W3::Wg::Q1d,W8::W3::Wg::Qz,W8::W3::Wg::Q1v,W8::Wk::W3::Q1E,W8::W1::W3::W7::QF,W8::W1::Q3z,W8::W1::W3::W7::Q1v,W8::Wk::W1::Q3i,W8::W1::W3::W0::Q24,W8::W1::W3::W0::W4::Wh::QE,Wf::Q43,W8::W1::Q3o,W8::W1::Q3u,Wp::Q57,Wp::Q3N,W8::W1A::Q47,W8::W1::W3::W7::Q2M]
def v4k8 : Array (List Nat) := #[W8::W1::Q5I,W8::W1::W3::W7::Q1o,W8::W1::W7::W4::Q22,W8::W1::W0::W7::Q1p,W8::W1::W3::W7::Q1N,Wf::W1::Q4C,W8::W10::Q47,W8::W1::W3::WJ::Q17,W8::W1::W3::WA::QN,W8::W1::Q3I,W8::W1::W3::WA::W7::QN,W8::W1::W3::Q2b,[W8,W1,W3,W0,W4,W2,0xffffafaa],W8::W1::W3::0xcfcccfcc::Q2g,Wf::W1::0xafaaafaa::Q2e,[Wf,W1,W3,W0,W4,W2f],W1V::Wf::Q40,W1V::W8::Q4q,[W8,W1,Wj,W3,W0,W4,W2f],0xf0a0f0a::W1::Wm::Q1e,0xf0a0000::Q3M,0xf0a0f0a::Q57,W8::W1::W3::W1Q::Q15,0xf0c0000::Q3M]
def v4k9 : Array (List Nat) := #[W1K::Q57,W1K::Q58,W1K::Q3N,W8::W1::0xafaeafae::Q2e,W1K::W8::Q57,W8::W1::W3::W0::Q3v,W8::W1::W3::W0::Wh::Q1j,W8::W1::W3::W0::W4::Q1Y,0xf0f0a0a::W1::Q5B,W8::W1::W3::W0::W4::W2::W6::Qi,W8::W1::Wt::W0::Qr,0xf0f0f0c::Q3M,W8::W1::Wa::W1D::Qj,W8::W1::Wa::Q2Y,W8::W1::Wm::Q2n,W8::W1::W3::W1D::Qu,W8::W1::W3::W1D::Qk,W8::W1::W3::W0::Wq::QC,W8::W1::Wm::W3::W0::Q1s,W8::W1::W3::W0::Wh::QC,0xf0f0c00::Q3M,W8::W1::Wm::Q30,W8::W1::Wm::Wj::W0::Qr,W8::W1::Wj::Q3w]
def v4k10 : Array (List Nat) := #[W21::W1::Wm::Q1e,Wf::W1::W3::0xefefeeee::Q14,Wf::Q40,W1e::0xafafaaaa::Q2e,Wf::W1::0xcececccc::Q14,Wf::Q4D,Wf::W1::W3::W0::0xff0aff00::Q0,W1e::W1::Q3t,W1e::Wf::Q2m,Wf::W1::W2g::Q2j,Wf::W1::W2g::Q2h,Wf::Q5o,Wf::W1::W3::W2g::Q1b,Wf::Q4q,Wf::W1::W3::W0::0xff0cff00::Q0,W1m::W1::Q3t,Wf::W1::Q4h,Wf::Q5n,Wf::W1::W3::Wa::W0::QZ,Wf::W1::Q4Y,Wf::W1::W3::Wa::Q1b,Wf::W1::Q4u,Wf::W1::Q4v,Wf::Q5i]
def v4k11 : Array (List Nat) := #[[Wf,W1,W3,W0,W4,W1C],Wf::Wz::Q2m,Wf::W1::W3::Ww::QN,Wf::W1::Q5Q,Wf::Q4S,Wf::W1::W3::W0::WZ::Q6,Wf::Q4c,Wf::Wk::Q3e,Wf::Wk::Q47,Wf::Q4l,Wf::Wk::Q5c,Wf::W1::W3::W0::W7::QZ,Wf::W1::Q4O,Wf::Q5g,Wf::W1::W3::Q3A,Wf::W1::Q4y,Wf::W1::W3::W0::WA::Q6,Wf::W1::W3::W0::WA::W7::Q6,Wf::Q5j,Wf::W1::W3::W0::W1n::Q2,Wf::Q3N,Wf::W1::W3::W0::W4::W1n::Q2,Wf::W1::W3::W0::W4::Wq::Q2,Wf::W1::W3::Q25]
def v4k12 : Array (List Nat) := #[Wf::W1::W3::W0::W4::Wh::Q2,Wf::W1::Wm::Q2j,Wf::W1::Q3E,Wf::W1::Wm::Q3f,Wf::W1::Wm::Q2m,Wf::W1::Q3w,Wf::W1::W3::W0::W4::Wn::Q2,Wf::W1::Q4T,Wf::W1::Q4U,Wf::W1::Q4V,Wf::W1::Q2s,Wf::W1::Q4E,Wf::Q48,Wf::Q41,Wf::Wd::Q2m,Wf::Q4s,Wf::Q45,Wf::W3::W0::Wx::Q6,[Wf,W1,W3,Ww,W0,W1n],Wf::Q4g,Wf::Q4m,Wf::W1::Q3b,Wf::Q4W,Wf::W1::W1G::Q3U]
def v4k13 : Array (List Nat) := #[Wf::W1::W3::0xcf00cf00::Qq,[Wf,W1,W3,W0,W1n,W1W],Wf::W1::0xcc0ccc0c::Q14,Wf::W8::W1::W3::W0::W4::Wh::Q2,Wf::W1::W3::W0::W1W::Q1,Wf::W8::Q4s,W1S::Q57,W21::W1::Q4f,W8::W1::W3::W0::W2::W6::QS,W8::W1::Wt::Q4f,W21::Q57,W8::W1::Wt::Q3O,W8::W1::W3::W0::Q3J,0xf0f0e0e::Q57,0xf0f0f0a::Q57,W1e::Q48,W1e::Q41,W8::W1::WF::Q1m,W8::W1::W3::WF::Q1m,W8::W1::W3::Wa::Q1m,W8::W1::W3::WH::Q1U,W8::W1::W3::WH::Q1d,W8::W3::WH::Q16,W8::W1::W3::WH::Q19]
def v4k14 : Array (List Nat) := #[W8::W1::W3::WH::Qk,W8::W1::W3::WH::Q1c,W8::W1::W3::WH::Qy,W8::W1::W3::WH::Q17,W8::Wd::Q2s,W8::Wd::Q4E,W8::Wd::Q4s,W8::W1::W3::W0::Wb::QD,W8::W1::Wt::Q2Q,W1S::Q58,W1S::Q3N,W1m::Q45,W8::W1::W3::Wa::Q1t,W8::W1::W3::WJ::Q1i,W8::W1::W3::WJ::Q1d,W8::W1::W3::WJ::Q2c,W8::W1::W3::WJ::Qp,W8::W1::W3::WJ::Q19,W8::W1::W3::WJ::Qk,W8::W1::W3::WJ::Q1c,W8::W1::W3::WJ::QA,W8::W1::W3::WJ::W4::QA,W8::W1::W3::WJ::Q1f,W8::W1::W3::W0::WB::Qn]
def v4k15 : Array (List Nat) := #[W8::W1::Wj::Q31,Wf::W1::Q3t,W8::W3::Wx::QN,W8::W3::Wx::Q18,W8::W3::Q3x,W8::W1::Wu::Q18,W8::W1::Q3p,W8::W1::W3::Wu::Q18,W8::W1::W3::Q3p,W8::W1::W3::Ww::QD,W21::W1::Wt::Q1e,W8::W1::W3::0xeeeeeecc::Q15,0xf0f0f0c::Q3N,W8::W1::W3::0xfcfcfcf0::Qk,W8::W1::Q3C,W8::W1::W3::0xfcfcfcf0::Qj,W3::W0::Wg::W4::W1P::Ql,W17::Q59,W1::W3::Wa::Q23,W1::Q36,W1::WD::Q2r,W1::W0::W7::W2::QY,W1::Wa::W0::W2::WW::Q1,Wy::W1::Q4h]
def v4k16 : Array (List Nat) := #[W1::Wa::W0::WA::QP,W1::0xeeeeee00::Q2r,W1::W3::W0::W4::0xfffefffe::Ql,W1::W0::WT::Q1p,0x101ffff::Q3M,W1::W3::W0::0xfefe0000::Q1,0x101ffff::Q5n,0x1f1f0000::Q3M,0x1f1f1f1f::Q3N,W1::W3::W23::Q1a,W1::W3::W0::0xffffe0e0::Q1,0x1f1f0000::Q59,0x1f1f1f1f::Q5i,W1::W3::W0::W4::W1P::Qx,W1::Wt::Wa::W0::Qt,W1::Wa::W0::Wb::QD,W10::Q4u,W1::W3::W0::WE::QD,W10::Q4v,W1d::W1r::Q2l,W1::W3::W0::0xf1f1ffff::Qj,W1r::Q56,0x1100ff00::W1r::Q2o,W1r::Q5f]
def v4k17 : Array (List Nat) := #[0x11110000::W1r::Q2x,W1r::Q40,W1r::Q3N,W1r::Q48,W1r::W1::W3::W0::Q11,We::Q3M,Q5w,0x1010f0f::Q3M,W1r::W1::Q4h,W1r::Q5n,0x1010f0f::Q59,W14::Q3R,W10::Q3Y,W14::W3::Wa::Q2k,0x11111f1f::Q3M,W13::Q3R,WY::Q4b,0xe0eeeee::Q3M,WK::Q5i,WC::Q4r,W1::Wt::Wa::W0::QH,0xf0f0fff::Q5i,WC::Q4b,0x707ffff::Q3M]
def v4k18 : Array (List Nat) := #[W1::W3::W0::0xf8f80000::Q1,WQ::Q2l,0x7f7f0000::Q2x,0x7f7f0000::Q3M,0x2222aaaa::W1g::Q2e,Wc::Q2l,Wc::W1g::Q2l,Wc::Q3M,W1::W3::W0::0xf7f7ffff::Qj,W1g::Q56,0x7700ff00::W1g::Q2o,0x77770000::W1g::Q2x,W1g::Q3O,W1g::Q3N,Wc::W1a::Q2l,W1g::Q4H,0x7070f0f::Q3M,W1a::Q2s,Wc::Wz::Q2l,W1g::Q3M,[Wi,W1,W3,W0,W4,W1C],Wi::Wz::Q2m,0x77777f7f::Q3M,0x777777ff::Q3N]
def v4k19 : Array (List Nat) := #[0x777777ff::Q3M,W3::W0::Wg::Q3d,W3::W0::Wg::W4::0xfffefffe::Ql,0x3737ffff::Q3M,W3::W0::Wg::Q3v,W3::W0::Wg::Wh::Q1j,W3::W0::Wg::W4::Q1Y,W3::WN::Wg::Q1d,W3::WN::Wg::Q2P,W3::W0::Wg::W4::W2::W6::Qi,W1::Wt::W0::Wg::Qr,W3::W0::Wg::W2::W6::QS,Wt::W3::W0::Wg::Q1j,Wt::W3::Q4w,W3::W0::Wg::Q3J,WO::Q3e,W3::WN::Q1E,W3::WN::Wg::Q1c,WO::W3::Q33,W3::WN::Wg::Q1Q,W3::Q3x,W1::Wt::W0::Wg::Q1p,W14::Q3Z,W1h::Q3M]
def v4k20 : Array (List Nat) := #[W18::W17::Q2e,W1i::Q2l,W1i::W17::Q2l,W1i::Q3M,W1::W3::Q3j,W17::Q56,0x500ff00::W17::Q2o,W17::Q3O,W17::Q2H,W17::W1::W3::W0::W4::Q1,W17::Q3N,W1i::W1::Q3y,W17::Q4g,W17::W1::W0::W2h::Qj,W17::W1::W3::W0::Q12,W17::W1::W3::Q23,W1::W3::W0::WZ::QP,W3::W0::WZ::Wx::Q1,W1::W0::W2h::Qk,W1::W0::WZ::W2h::Q1,W1::W3::Q23,W3::W0::WZ::Qo,W1i::W1::Q2v,W1i::Q5l]
def v4k21 : Array (List Nat) := #[W17::Q5n,W17::W1::W3::W0::Wg::Q1,W1::W3::W0::WZ::WT::Q1,WC::W1::Q4G,W1::Wt::W0::Wg::QG,WC::Q5l,Wr::Wo::Q2I,Wr::Wo::Q2f,WQ::Q4b,WQ::Q49,[WQ,W1,W0,W4,W2,0xffff4c4c],0x4c4c0000::WQ::Q2l,WQ::W1::Q2g,WQ::Wd::Q2l,WQ::W1::Q2k,WQ::Q32,WQ::Wo::W1::Q17,WQ::W2i::Q1K,WQ::WL::W1::Qw,WQ::WL::Q2l,WQ::Wo::Q32,0x4c4c0000::Q3M,WQ::Q57,WQ::Q4n]
def v4k22 : Array (List Nat) := #[WQ::W1::Wj::Q14,WQ::Q58,WQ::Q3N,Wo::Q47,WQ::Wo::Q3N,0x4e4e4e4e::Q3M,Wo::W1::W3::Q1q,Wo::Q5i,Wo::W1::W3::0xdcdcdcdc::Qj,0x50505050::Wo::W1::W3::Qk,Wo::W1::W3::Q1E,W2l::Wo::W1::W3::Qj,Wo::W1::W3::W7::Q1l,Wo::W1::W3::Q2B,Wo::W1::Q2S,Wo::W1::W3::Q38,Wo::W1::Q3i,Wo::W1::W3::W7::Q1c,W2l::Q3M,Wo::W1::Q4O,Wo::Q5g,Wo::W1::Q4C,Wo::Q5j,W2i::Wo::W1::W3::W7::Q0]
def v4k23 : Array (List Nat) := #[[Wo,W1,W3,W0,W2,0xffff5f00],W2i::WL::Q1L,W2i::WL::Q2o,0x5f0a5f0a::Q3M,Wo::W1::W3::W2s::Qj,Wo::W1::Q5y,Wo::Q5C,Wo::W1::Q4J,Wo::W1::Q3E,Wo::W1::Wm::Q17,Wo::Q5D,Wo::Q5J,WL::Q40,W1e::WL::Q2x,WL::W1::W3::0xdfdfcccc::Qw,0x4c4c0000::WL::Q2x,WL::W1::W3::Wa::Qw,WL::W1::W3::W0::QN,WL::W1::W3::W0::W7::Q6,[WL,W1,W3,W0,W1N],WL::Wo::W1::W3::W7::Q6,[WL,Wo,W1,W3,W0,W1N],WL::Q59,WL::Q56]
def v4k24 : Array (List Nat) := #[WL::W1::W3::W0::W1N::Q0,WL::Wd::Q2x,WL::W1::W3::W0::W4::Q4,WL::W1::Wj::Q1k,WL::Q2H,WL::Q3N,WL::Wo::Q47,Wo::W1::W3::W0::W1N::Q0,WL::Wo::Q2H,0x5f5f0a0a::Q3M,Wo::Q4D,Wo::Wd::Q3e,Wo::Q5L,0x5f5f4c4c::Q3M,Wo::Q4q,0x5f5f5050::Q3M,W1z::Q2o,W1z::Wo::Q2o,W1z::Q3N,Wo::Q5G,Wo::Q5H,W1z::Q3M,WQ::Q4c,WQ::Wk::W1::Q17]
def v4k25 : Array (List Nat) := #[WQ::W1::Q1F,WQ::W1::Q1r,WQ::W1::Q2R,WQ::Wk::Q32,WQ::Q43,WQ::W1::Q4x,WQ::Wk::Q3N,Wo::W1::WD::Q17,Wo::W1::Q36,Wo::W1::W3::Q36,W2l::Wk::W1::W3::Qj,Wo::W1::W3::W7::QF,Wo::W1::Q3z,Wo::W1::W3::W7::Q1v,Wo::Wk::W1::Q3i,Wo::W1::W3::W0::W2::Qd,WL::Q43,WL::W1::WD::Qw,WL::Wk::W1::W3::W7::Q6,[WL,Wk,W1,W3,W0,W1N],[WL,W1,W3,W0,WX],WL::Q4c,WL::Wk::Q47,WL::Q4l]
def v4k26 : Array (List Nat) := #[WL::Wk::Q2H,WL::Q2x,Wo::W1::Q3o,Wo::W1::Q3u,WL::Q3M,W1z::Wk::Q2o,0x1313ffff::Q4c,Wk::W1::WD::Q1a,W1::WD::W0::W2::Qd,W1::WD::W0::QI,W1::WD::W0::QO,0x1313ffff::Q3M,Wk::W1::Q3i,Wk::W1::W3::WT::Qk,W3::W0::Wg::Q24,W3::W0::Wg::W4::Wh::QE,W3::W0::Wg::QI,Wk::W1::W3::W7::W2::Qd,Wk::W1::W3::W7::QI,Wk::W1::W3::W7::QO,Wk::W1::W7::Q1p,Wy::Wk::Q47,Wk::W1::W3::WA::Q1l,Wk::W1::W3::WA::QP]
def v4k27 : Array (List Nat) := #[Wk::W1::Wt::Q1a,W1::W3::W0::W4::Ws::Q5,W1::W3::W0::W4::Ws::QE,W1::W3::W0::W7::QI,W1::W3::W0::W7::QO,W1::Q3o,W1::0xeccceccc::Q15,W1::W3::W0::0xffffa000::Q1,W1::W3::W0::W4::Wh::Wl::Q3,0x135f135f::Q3M,[W1,W3,W0,W4,W2,0xffffeca0],Wk::W1::Wm::W7::Qv,Wk::W1::W7::Q1A,Wk::W1::Wm::Q38,Wk::W1::Wm::Q1a,[W1,W3,W0,W4,Wl,0xffffeca0],W1::W3::W0::W4::Wl::Q7,W14::Q43,W1::W3::W0::Wl::W25::Qd,0x33337f7f::Q43,W1::W3::W0::Wl::Wb::Qd,W1::W3::W0::Wl::Qs,W14::Q3M,W1::W3::W0::Wl::W25::Q1]
def v4k28 : Array (List Nat) := #[W1::W3::W0::W2::W25::Qd,0x33337f7f::Q3M,W13::Q2e,0x4c4ccccc::Q2l,Wc::Wk::Q2l,We::Q4c,We::Wk::Q3e,We::Q4l,We::Q43,W1::0xb3b3ffff::Q2e,Wi::Q4c,Wi::Q4l,Wi::Q43,0x13135f5f::Q3M,0x5f5f5fff::Q3N,W1::0xecececcc::Q15,WC::Wk::Q3N,Wk::W1::Q3C,0x101ffff::Q56,0x5757ffff::Q3M,[W1,W3,W0,W4,Ws,W2,0xffffa8a8],W1J::Q5I,0x5757ffff::Q56,0xf5f0f5f::Q47]
def v4k29 : Array (List Nat) := #[W1::Q5I,[W1,W3,W0,W4,Ws,W2,0xffffaaa8],0xaaa8aaa8::Q5I,W1::W3::W0::W4::Ws::Qx,W1::W3::W0::Ws::Q1j,W1::W3::W0::W4::W2::W6::Qf,W1::W3::WN::Q1l,W1::W3::WN::Q3d,[W1,W3,W0,W4,W2,W6,0xfffffffe],W1::Wt::W0::Qv,W1::W3::W0::W4::Ws::0xfffeaaaa::Q0,W1::W3::W0::W4::0xfffc0000::Ws::Q2,W1::W3::W0::W1Y::Q1G,W1::Wt::W0::W7::Q1j,W1::W3::W0::W2::W6::W5::Qf,W1::Wt::Q4d,W1::W0::W7::Q3J,WO::Q47,W1::W3::WN::Q1a,W1::W3::WN::W7::Q1c,WO::W1::W3::Q2B,W1::W3::WN::W7::Q1Q,W1::W0::W7::Wb::QD,W1::Q3p]
def v4k30 : Array (List Nat) := #[W1::W0::Wu::Q1a,W14::Q56,W1M::Q56,W19::Q3M,W19::Q56,W1d::Wy::Q2l,W1::W3::Q3B,Wy::Q56,0x300ff00::Wy::Q2o,Wy::Q5f,Wy::Q40,Wy::W1::W3::W0::W4::Q4,Wy::Q4n,Wy::W1::W3::W0::QN,Wy::Q2H,Wy::W1::W3::W0::W4::Q1,Wy::Q3N,Wy::Q4m,Wy::W1::W3::W0::W1T::Q0,Wy::W1::Q3I,W1::W0::Wu::W1T::Q0,W1::W0::WA::Wu::Q1,W1::Q3I,W1d::Wy::Q49]
def v4k31 : Array (List Nat) := #[W1::W3::W0::W1o::Q17,0xfcfc::Wy::Q3M,Wy::Q5n,0x300ff00::Wy::Q4P,Wy::W1::Wm::Q2h,Wy::Q5g,Wy::W1::W3::Q3A,Wy::W1::W0::W7::W4::Q4,Wy::W1::Q4y,Wy::W1::W3::W0::W7::QN,Wy::W1::W3::W0::W4::Qc,Wy::Q5o,Wy::W1::W3::W0::QP,Wy::Q5j,Wy::W1::W0::Wu::Q17,Wy::W1::W3::W0::W7::W1T::Q0,Wy::W1::W3::W0::WA::W4::Qc,Wy::W1::W3::W0::WA::QP,W1::W3::W0::W2z::Q1l,W1::W0::Wu::W7::W1T::Q0,W1::W0::WA::Wu::QP,Wi::Q56,W1::W0::W7::W1T::Qn,W1::W3::W0::WA::W4::Ws::Q2]
def v4k32 : Array (List Nat) := #[W1::W0::WA::W7::Qs,W1::0xeeeeeecc::Q2r,WC::W1::Q2r,W1::Wt::W0::W2::Qf,0x30303ff::Q3N,WC::Q49,0x2a2a0000::Q3M,0x2a2a2a2a::Q3O,0x2a2a2a2a::Q3N,0x2e2e2e2e::Q3M,W1f::Q5i,0x3c3c3c3c::Q3M,W1f::W1::Q4C,0x3f2a3f2a::Q3M,W1x::Q59,W1x::Q56,W1x::W1::W3::W0::0xff3fff00::Q0,W1x::Q40,W1x::W1::Wj::Q1k,W1x::Q2H,W1x::Q3N,W1f::W1::W3::W0::0xff3fff00::Q0,W1x::W1f::Q2H,0x3f3f2a2a::Q3M]
def v4k33 : Array (List Nat) := #[0x3f3f0c0c::Q3M,0x3f3f3030::Q3M,0x3f3f3f00::Q3N,0x3f3f3f00::Q3M,W1x::W1::W15::Q1x,W1f::W1::W3::Q2b,W1x::Q3M,0x1515ffff::Q3M,0x55557f7f::Q3M,W1M::Q3M,0x2a2aaaaa::Q2e,WY::Q2l,0x3f3f3fff::Q3N,0x3377ffff::Q3M,0xf5f0000::Q3M,W14::Q3X,W1::W1Q::Q2r,0x1133ffff::Q3M,Wc::W12::Q2l,We::W1::W3::Q25,Wi::W1::W3::Q25,0x5577ffff::Q3M,0xf3f0000::Q3M,W1::W3::W0::W4::W6::W9::Qi]
def v4k34 : Array (List Nat) := #[W1::W3::W0::W4::W6::W9::Qf,W1::W3::W0::Wh::W6::QD,W1::W3::W0::W4::W6::W9::Q8,W1::Wt::W0::Q1s,WO::Q5c,W1::W3::WN::Q34,W1::W3::WN::Q3q,WO::W1::Q5B,W1::W3::WN::Q3v,W1::Wt::W0::Q1I,W14::W1::Q5y,WC::W1::W0::Qr,0x1155ffff::Q3M,0x30f030f::Q4b,W1::W0::WT::Q1A,W1::Wa::W0::Wq::QC,W1::Wa::W0::Wn::QC,W1::Wa::W0::W4::Wv::Q3,Wm::W3::W0::Wg::Q1s,W1::W3::W0::Wg::Wh::QC,W1::W3::W0::W1X::QC,0x30f030f::W1::Q3f,0x30f030f::Q3N,0x575f575f::Q3M]
def v4k35 : Array (List Nat) := #[W1::W0::W7::Wq::QC,W1::Wm::W0::W7::Q1G,W1::W0::W7::Ws::QC,W1::W0::0xfcfccc00::Q17,W1::Wm::W0::W7::W2z::Qj,W1::Wm::W0::WA::Qv,W1::Wm::W0::WA::W7::Qp,W1::W0::WA::W7::QU,W1::Wm::W0::W7::Q1s,W1::W0::W7::Wh::QC,W1::Wm::W3::W0::Q1G,W1::W3::W0::Ws::QC,W1::W3::W0::Wq::Wv::Q3,W1::Wm::W3::W0::Wh::Qx,W1::W3::W0::Wh::Wv::Q3,0x555577ff::Q3M,Wi::W1::Wm::Q2h,Wi::W1::Wm::W0::Qr,Wi::W1::Wm::Q3l,Wi::W1::Q3w,W19::Q5m,W1::Wm::W0::WJ::Qr,W1::W3::W0::WJ::QU,W1::Wm::Wj::W0::Qv]
def v4k36 : Array (List Nat) := #[W1::Wj::W0::W7::QU,W1::Wj::W3::W0::Wn::Q7,[W1,W3,W0,W4,Ws,W2,0xffffaaa0],0x333f333f::Q57,W1::Wt::W3::W0::Q1y,W1::W3::W0::Wn::W2::WE::Q9,WO::W1::W3::Q1f,W1::W3::WN::Wn::Qk,WO::W1::W3::Q2M,W1M::Q5f,WC::W1::Q3l,0x555ffff::Q3M,0x333ffff::Q3M,0x55555fff::Q3M,0x33333fff::Q3M,W14::Q46,W10::W3::W0::Q27,W1M::Q40,W1::W3::W0::W6::W9::QS,W1::Wt::W3::W0::W6::QD,W1::Wt::Q46,W14::Q3O,W10::Q2s,W1::Q3u]
def v4k37 : Array (List Nat) := #[Wd::Q2s,WC::W1::Q4f,W1::Wt::W3::WN::Q15,W1::Wt::W0::Q1Y,W1::Wt::W3::W0::W2::W6::Qa,WC::Q57,W1::W3::W0::W4::WE::W9::Q9,Wi::Q40,0xc0c4c4c::Q2l,WO::W1::W3::Q18,WO::Q3N,WO::Q5e,W1::W0::W2A::Qk,W1::W3::WN::Q3s,W1::W3::WN::W2::QT,0xc0c4c4c::W1::Q2g,0xc0c4c4c::Q57,WO::W1::W3::Q1o,WO::Q5R,W1::W0::W2A::Q1Q,W1::W3::WN::W4::W9::Q9,W18::Wc::Q14,W18::Wc::We::Q14,W18::Wc::Q2e]
def v4k38 : Array (List Nat) := #[W18::W3::Q3j,W18::We::Q3P,W18::W11::We::Q1e,We::Q3O,W18::We::Q2f,W18::Wc::Q2l,We::0x8888aaaa::Q2e,We::W1::W3::0xdd00ff00::Qq,We::W1::W3::0xdddd0000::Qw,Wc::Q4b,0x8888::Wc::Q2l,Wc::W1::Q2L,0x4040c0c0::Wc::Q2l,Wc::W1::Q2v,Wc::W1::W0::W4::0xff44ffcc::Q0,0x4400cc00::Wc::Q2l,Wc::W1::Q2t,Wc::W1::Q2u,Wc::W1::Q3k,Wc::Q4n,0x44440000::Wc::Q2l,Wc::Q2g,Wc::W1::Q2g,Wc::Wd::Q2l]
def v4k39 : Array (List Nat) := #[Wc::W1::Q2k,Wc::W1::Q2O,Wc::Q32,Wc::W1::Q2q,Wc::W1::Q2V,Wc::We::W1::Q2L,Wc::W1::Q3j,Wc::W2B::Q2l,Wc::W1::W0::W4::0xff55ffff::Q0,Wc::W11::Q1K,Wc::W11::We::Q1K,Wc::W11::Q2l,Wc::WU::W1::Qw,Wc::WU::We::W1::Qw,Wc::WU::Q2l,Wc::We::Q2g,Wc::We::Q32,Q5N,Wc::Q5N,Wc::Q5l,Wc::Q49,Wc::Q56,Wc::W1::W15::Q14,Wc::W1::Q2p]
def v4k40 : Array (List Nat) := #[Wc::W1::Wm::Q14,Wc::Q5f,Wc::Q3O,Wc::Q57,Wc::W1::Wj::Q14,Wc::Q58,Wc::Q3N,Wc::W1::0xddddffff::Q14,We::Q5N,Wc::W2B::Q3M,Wc::We::Q49,Wc::W11::Q2o,Wc::WU::Q2x,W27::Q3M,We::W1::Q4h,We::Q5n,We::W3::Q4t,We::W1::Q4u,We::W1::Q4v,We::Q5i,W1::W3::W0::W1j::Q17,0xa0a0aaaa::W3::Q3j,W1::W1l::Q14,W1::W1l::Q2e]
def v4k41 : Array (List Nat) := #[W1::W1l::Q3j,W1::W3::W0::W2m::W1j::Q0,W3::W0::W1j::Q16,W1::W3::W0::W2n::W1j::Q6,W1::W3::W0::W1j::Qk,We::0xa0a0aaaa::Q2e,We::W1::W1l::Q14,We::W1::W3::W0::W2m::Q0,We::W1::W3::W0::W2n::Q6,We::W1::W3::0xdcdcfcfc::Q14,W1p::Q3M,W1p::We::Q3M,W1p::Q56,We::Q5g,We::W3::Q4d,We::W1::Q4y,We::Q5o,We::Q5j,W1::W3::0xd5d5ffff::Q14,We::0xaa00aaaa::Q2e,We::W1::0xcc44cccc::Q14,[We,W1,W3,W0,W4,0xff550000],W11::W1::W3::W0::W1j::Q0,W11::We::Q4P]
def v4k42 : Array (List Nat) := #[We::Q3N,W11::WU::Q1L,W11::WU::We::Q1L,W11::WU::Q2o,W11::We::W3::W0::Ql,W11::WU::Q2x,We::Q5x,We::W1::W3::W0::Wq::Qk,We::Q5R,0x5544ffcc::Q3M,We::Q4K,We::W1::Q3w,We::W3::Q4z,We::Q5K,We::W1::Q4o,W1::W3::W0::0xf555ffff::Qj,WU::We::Q2m,WU::W1::W3::W0::W1j::Q6,WU::We::W1::W3::W0::W7::Q6,[WU,We,W1,W3,W0,W2o],We::W1::W3::W0::W2o::Q0,WU::We::Q2H,We::Q46,We::Q2s]
def v4k43 : Array (List Nat) := #[We::Q4E,We::Q4f,0x5555aaaa::We::Q2e,We::W3::Q4A,We::Q5z,We::W1::Q2s,We::W1::Q4E,We::Q48,We::Q41,We::Q4s,W2p::Q3M,We::W3::Q3g,We::Q45,We::Q4p,We::Q4g,We::Q4m,We::W1::Q3b,We::Q4W,WR::Q2o,WR::We::Q2o,WR::Q3N,We::W1::W3::Q3H,We::Q5M,WR::Q3M]
def v4k44 : Array (List Nat) := #[We::W3::W0::Q2a,W18::Wc::Wd::Q14,W18::We::Q2w,W18::We::Q2z,Wc::Q48,Wc::Wd::W1::Q2L,Wc::W1::Q2U,Wc::0xa0a00000::Q2l,Wc::W1::Q1n,Wc::Wd::W1::Q1n,Wc::W1::W0::W4::Qy,Wc::W2t::Q2l,Wc::Wd::Q2g,Wc::Wd::Q32,Wc::W11::Wd::Q1K,Wc::We::W1::Q1n,Wc::WU::Wd::W1::Qw,Wd::Q5N,Wc::Q5v,Wc::Wd::Q49,Wc::Q41,Wc::We::Q2l,W1::WF::Q3j,We::W1::WF::W0::Q1U]
def v4k45 : Array (List Nat) := #[We::WF::Q2g,We::W1::WF::Q15,We::W1::WF::Q1n,We::W1::WF::Q2h,We::Q5S,We::Q4H,W1::W3::W1j::Q1m,Wd::W1::W1l::Q14,W1::W3::W0::W1j::Qy,We::Q52,We::W1::W3::W0::Q13,W1p::Q5a,We::W1::W3::W0::W7::Qy,W11::We::W1::WF::Qq,W11::WU::Wd::Q1L,W11::We::Q2o,We::W3::W0::WI::Ql,We::Q54,WU::We::W1::WF::Qw,[WU,We,W1,W3,W0,WI],We::Wd::Q2s,WR::Wd::Q2o,W1h::Q48,Wd::WF::Q1g]
def v4k46 : Array (List Nat) := #[W1r::Q3M,W1h::Q5E,W1g::Q41,W1h::Q59,Wd::W3::Wa::Q1g,Wd::W1::Wa::Q1C,Wd::W1::W3::W0::QY,0x4040c0c::Q3M,0x4040c0c::W1h::Q3M,W1h::Q56,W1h::Q5c,W1h::Q3O,W1h::Q5b,W1h::Q3N,W1h::Q5e,0x4040c0c::Q5v,W1h::Q5S,0x37373f3f::Q3M,W3::W0::WH::Qo,W3::W0::WH::Q1J,W1::W3::W0::WH::Qs,W17::Q3M,W1h::Q41,W13::Wd::Q2e]
def v4k47 : Array (List Nat) := #[0x4c4ccccc::Wd::Q2l,Wd::W3::W0::W7::Qo,Wd::W1::Q3D,0x15153f3f::Q3M,Wd::W3::W0::Wq::Qo,Wd::W3::W0::Wn::Qo,Wd::W3::W0::Q27,0x5550fff::Q3M,Wd::W3::W0::W6::QT,Wd::W3::W0::W6::W5::Q9,Wd::W3::W0::W6::QY,Wi::Q41,Wi::Wd::Q2m,Wd::W3::Q21,WY::Wd::Q2l,WK::Wd::Q2H,Wd::W3::Q1Z,Wd::W1::Q28,W14::Q5b,W10::Q4s,WC::W1::Q2Q,0xf0f3f3f::W1::W3::Q18,0xf0f3f3f::Q3N,Wi::0x8888cccc::Q2l]
def v4k48 : Array (List Nat) := #[Wi::W1::0xb0b0f0f0::W3::Qj,Wi::W1::0xbb00ff00::Q1e,Wi::W2j::Q2m,Wi::W1::0xbbbb0000::Q1k,W1d::W1::W2j::Q14,W1d::Wi::W1::W0::0xf0f0fcfc::Qj,W1d::W1::Q3B,W1d::W1y::Wi::Q1K,W1d::Wi::W1::Q2u,W1d::W1U::Wi::W1::Qw,W1d::Wi::W1::Q1b,W1d::Wi::Q32,Wi::W1::W3::W0::0xf0f0fcfc::Qj,W1d::Wi::Q49,Wi::W1::Q4h,Wi::Q5n,W1::0xc0c0cccc::Q3B,W1::W3::W0::W1o::Q1f,W1::W3::W0::0xf300ff00::W1o::Q0,W1::W3::W0::W1o::Qp,W1::W3::W0::0xf3f30000::W1o::Q6,W1::W3::W0::W1o::Qk,Wi::W1::0xc0c0cccc::Q14,Wi::W1::W3::W0::0xf300ff00::Q0]
def v4k49 : Array (List Nat) := #[Wi::W1::W3::W0::0xf3f30000::Q6,0x3030f0f0::W1::W3::W1o::Qj,Wi::W1::W3::W0::W4::0xff30fff0::Q0,Wi::W1::Q4Z,Wi::Q4S,0x3030fcfc::Q5w,Wi::Q5g,Wi::W1::W3::Q3A,Wi::W1::Q4y,Wi::Q5o,Wi::Q5j,Wi::W1::0xcc00cccc::Q14,[Wi,W1,W3,W0,W4,0xff330000],W1y::W1::W2j::Q1e,W1y::Wi::W1::W3::W0::0xf3f0fff0::Q0,W1y::W1::W3::W0::W1o::Q0,W1y::Wi::Q4P,Wi::Q3N,W1y::W1U::Wi::Q1L,W1y::Wi::W1::Q1P,Wi::W1::W3::W0::0xf3f0fff0::Qj,W1y::Wi::W1::Q3l,Wi::W1::W3::W0::Wq::Qt,0x3330fff0::Q5w]
def v4k50 : Array (List Nat) := #[Wi::W1::W3::W0::W4::Wn::Q2,Wi::Q5K,Wi::W1::Q4o,W1::W3::W0::0xf333ffff::Qj,Wi::W1F::Q1k,W1U::Wi::W1F::Q1k,Wi::W1::W1F::Q1k,[W1U,Wi,W1,W3,W0,0xff33ff00],Wi::W1F::Q2e,Wi::W1::W3::W0::0xff33ff00::Q0,W1U::Wi::Q2H,0x3333aaaa::Wi::Q2x,Wi::W1::Q4T,Wi::W1::Q4U,Wi::W1::Q4V,Wi::W1::Q2s,Wi::W1::Q4E,Wi::Q4s,Wi::Q45,Wi::Q4g,Wi::Q4m,Wi::W1::Q3b,Wi::Q4W,0x3333ff00::Wi::Q2o]
def v4k51 : Array (List Nat) := #[Wi::Q5M,Wi::Q4H,Wi::W1a::Q2m,W1d::Wi::W1::Q1u,W1::W3::W1o::Q1t,W1::W3::W0::W1o::QA,Wi::W1::W3::W0::Q2c,Wi::Q53,Wi::W1::Q3L,Wi::W1::W3::W0::W7::QA,W1y::Wi::Q2o,Wi::W1::W3::W0::WB::W26::Q0,Wi::W1::W3::Q21,Wi::W1::W3::W0::WB::Qt,Wi::W1F::Wj::Q1k,[W1U,Wi,W1,W3,W0,WB],W1g::W3::Q3g,W1g::Q45,W1g::Q4p,W1a::W3::Q21,W19::Q59,0xc0c::W19::Q3M,0x3000f00::W19::Q3M,W19::Q5h]
def v4k52 : Array (List Nat) := #[W19::Q5c,W19::Q5f,W19::Q40,W19::Q4n,W19::Q5b,W19::Q3N,W19::Q5e,W19::W1::W3::W0::Q2c,0x57575f5f::Q3M,W1::W3::W0::WJ::Qs,Wy::Q3M,W19::Q45,W19::W1::Q4L,0x2a2aaaaa::Q3T,WY::W1::Wj::Q14,W1::Wj::Q3D,W1::W3::W0::WB::Wb::Q3,0x3330fff::Q3M,W13::Q3T,WK::Q45,WK::W1::Wj::Q1x,W3::W0::Wx::QA,Wj::W3::Q1Z,W1::Wj::Q28]
def v4k53 : Array (List Nat) := #[WC::W1::Q4M,W1::Wt::W0::W2::W9::Q8,WC::Q58,W1c::Q2l,W1c::W14::Q2l,W1c::Q3M,0x55005f00::W14::Q2o,WU::W14::Q2x,W14::Q3N,W14::Q5e,W1c::W10::Q2l,W14::W1::W2k::Q14,W14::Q55,W1::W2k::Q15,W1c::W1::Q2k,W1c::Q58,[W14,W3,W0,W4,W2,W29],W14::Q5o,W14::W1::Q4o,W1M::Q3N,W1M::Q5o,W1M::W1::Q4o,0x3333333f::Q58,W13::W3::0xceceeeee::Q14]
def v4k54 : Array (List Nat) := #[W13::Q3P,W13::Q3O,W1e::W13::Q2e,W13::Q3S,W13::Q3Q,W13::Q2f,W13::WY::Q14,W13::0xf00ff00::Q1e,W13::Wf::Q2e,W13::WK::W3::Q18,W13::WK::Q2f,W13::Q3N,WY::W1::0xaeaeeeee::Q14,WY::Q49,WY::Q4n,W1m::WY::Q2l,WY::W1::Q2g,WY::W1::Q2k,WY::Q32,WY::0xf00ff00::Q1K,WY::Wf::Q2l,WY::WK::W1::Q18,WY::WK::Q32,WY::Q57]
def v4k55 : Array (List Nat) := #[WY::Q58,WY::Q3N,WK::W1::W3::Q18,0xf0f0::WK::W1::W3::Qk,0xc0cfcfc::Q3M,WK::Q5j,WK::Q3N,0xf00ff00::Wf::Q2o,0xf00ff00::WK::W1::W3::Qm,0xf0affaa::Q3M,Wf::WK::W1::W3::QN,[Wf,WK,W1,W3,W0,W1n],WK::W1::Q3t,Wf::WK::Q2H,0xf0fcccc::Q3M,WK::W1::W3::Q1N,0xf0ff0f0::WK::W1::W3::Qj,0xf0ff0f0::Q3M,W1O::Q2o,W1O::WK::Q2o,W1O::Q3N,W1O::Q3M,W13::Q2D,W13::W3::Q2D]
def v4k56 : Array (List Nat) := #[W13::Q3b,W13::W3::Ww::Q18,W13::Q4N,WY::Q4m,WY::Q2J,WY::W1::Q1O,WY::W1::Ww::Q15,WY::Q4g,WK::W3::Wx::Q18,WK::W3::Q3x,WK::W1::Wu::Q18,WK::W1::Q3p,WK::W1::W3::W1b::Qm,0xf0ff0f0::W1::W3::Ww::Qj,W1O::W1::W3::Ww::Qq,W3::W0::Wx::Q1a,W3::W0::Wx::QD,W0::Wx::Wu::Qk,W1::W0::Wu::QD,W1::W3::W0::Wu::QD,W1::W3::W0::0xf3f3f3ff::Qk,WC::W1::W0::QG,WC::W1::W3::W0::QH,0x303030f::Q3N]
def v4k57 : Array (List Nat) := #[0xa0a0aaa::Q3N,0xc0c0ccc::Q3N,0x303030f::Q3M,0x555f5f5f::Q3M]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def g10u2p4 := LiteralBank.bank 8 1372 #[v4k0,v4k1,v4k2,v4k3,v4k4,v4k5,v4k6,v4k7,v4k8,v4k9,v4k10,v4k11,v4k12,v4k13,v4k14,v4k15,v4k16,v4k17,v4k18,v4k19,v4k20,v4k21,v4k22,v4k23,v4k24,v4k25,v4k26,v4k27,v4k28,v4k29,v4k30,v4k31,v4k32,v4k33,v4k34,v4k35,v4k36,v4k37,v4k38,v4k39,v4k40,v4k41,v4k42,v4k43,v4k44,v4k45,v4k46,v4k47,v4k48,v4k49,v4k50,v4k51,v4k52,v4k53,v4k54,v4k55,v4k56,v4k57] #[0x3205c9172e5ca172e60b972e5cb972c58b162a50b972c588972e4081,0x82e5c9172e5c9112c588932e44916285c8972e5cb162e50b162a5481,0x3058b172a5cb162e5cb102e5cb902e5cb172c5c9172050b162c5ca1,0x4225cc172e589972e4c890284cb912c5ca972e5cb962a50b162c5481,0x2054a112e40b98225cb972e40b172c5c8902e549972c5c814265ca9,0x82058b962c40c172e5cb152c58a962e58b162058c182058a11205081,0x83060c132c5cb912e5c8902e54b962660b962e58b102040b972e5cc1,0x52a50b972a50b152a5099220508172c54897305cb152e5ca11206081,0x62e5c8162e54a972e58b162e54a942654b172058b172e5cb962c54a9,0x205cb182658a172c54a142c50a962c549972c5cb972e58b962850b9,0x62c58a952c408172e5cb152a5cb172c58a952a50a932244c102040c1,0x2c993254c80ba42c508942658b972c58b162a54b972c58a972c5cb1,0x12040a902c588962254a112099026409d3912a9931122550964e8132,0x52058b112254a1122448912244aa12040b202e448102240b202254a9,0x1204102640592a02e81027409d0204e9d3a12e9d0912258b11205509,0x62840b202c98a9122550254a953262a508112c58a962254a11224489,0x42c5cb112c58a172844b902c5c9962e44b122448a152c48b112c5099,0x52858a952a58a112844b172e50a172e60a112448b152e5cb16225cb1,0x42e5cb162c54a14204499722448912844b942844b152a58a932c40a9,0x74c993212a952a642448962c44b152a4ca962a4c8162e5cb15225cb1,0x642593212c80b264c913254c848204a953264e990264c80b264c992a,0x409d3a74e9d3a0225d3a122590124244b152648b15284c8112244b2,0x62a58b162c5889528448112040b204c9d0174c80ba04e813a74c813a,0x74c80b254c9cb96285cb172c5cb962e588112a4481120952262a40b1,0x12258b1122448912c54b152058a952844b912e44b162240895404132,0x64c8089020413a02e9d0104e9d3a74244b162044b202244891224489,0x54c950162c54a912c9d3264e993a64e952a34c9d3212c54b274e9932,0x2e80ba640808254a808204e80b2022448912040816405d0272e9932,0x12a50894224ca142448b162454a122448b264e588912c9d2a72c5889,0x52654a152a50b1624489122448a922854a162a4cb102c548962654a9,0x52648b142c509122444a972e5cb952a449122a48a932c5c8172c5899,0x42e5cb962644b972e48b1224488162a58992265cb972e588912250a9,0x12e5c8912258a942858a932258a932e58b972258b152c58a962c54b1,0x32054a952a58b152844a952a549152458b122a54a1228548152648a9,0x12e58b962c548912c993202a408954044b16284cb112450b112a4ca9,0x22c5881640552a620553152c993212c993212c990902a44b264a84a9,0x72c44b162c50a952658a1628589152a54a962c48b1228549932c4c99,0x62e5cb912c54916264c9142e5cb912c58a962440b152c4cb132e5cb9,0x622448154c549962458b162258a932c548152c54b912c54a142a58b9,0x1224489120590154a913152044b264044b1522590962e58b962c58b1,0x12c509962c589122454b162258a13225cb962e5cb112255293225cb1,0x4264489122448962258a962c44b12205c8962c58b972c589122a58b1,0x122448912c54a164a952a64244b162c58b142c509902c58a1]
def v5k0 : Array (List Nat) := #[Wr::Q3z,Wr::W3::W7::Q1v,Wr::Wk::Q3i,Wr::Q3o,Wr::W3::W7::Q2M,Wr::Q5I,Wr::W3::W7::Q1o,Wr::W3::W0::Q3v,W1e::Q2s,Wr::W1::Q3C,Wr::W1I::Q2f,[Wr,W3,W0,W4,W2,0xffffafaa],Wr::Wf::W3::W0::W4::Wh::Q2,Wp::Q4r,Wp::W1::W0::W2::QY,Wp::W1::Q36,Wp::W1::Q3o,Wp::W1::Q3u,Wp::W1::Q2b,Wp::W1::W0::Wq::QC,Wp::W1::W0::Wb::QD,[Wp,W1,W0,W2,0xffffcf00],Wp::W1::0xcfcfcf00::Qq,W8::W1I::Q3c]
def v5k1 : Array (List Nat) := #[W1B::W1::Q2Y,W1B::W1::Q2Q,W1S::Q4r,W21::W1::Wt::Wa::Qq,W1K::W3::Q4w,W8::W3::Wg::Q3v,W8::W3::Wg::Q24,W8::W3::Wg::W4::Wh::QE,Wf::W3::Wg::Qz,W8::W3::Wg::QI,Wf::W1::Q3z,W8::W1::W3::W7::QI,W8::W1::W3::W7::QO,Wf::W1::W3::W0::Q24,W8::W1::W7::Wb::QD,[Wf,W1,W3,W0,W4,0xffffafaa],[W8,W1,W3,WJ,W4,W2f],0xf0a0f0a::W1::W3::W0::QC,W1K::W1::Q46,W8::W1::Wt::W0::Q1s,0xf0f0f0e::Q57,W8::W1::Wm::WJ::Qr,W8::W1::W3::WJ::QU,Wf::W3::WH::Qp]
def v5k2 : Array (List Nat) := #[W1e::W3::W0::W1n::Q2,Wf::W1::Wa::Q1C,Wf::W1::W3::W0::QY,Wf::W3::Wx::QN,Wf::W3::W0::Wg::W4::Wh::Q2,Wf::Wk::W3::Wg::Q1d,Wf::W1::W3::W7::W4::Wn::Q2,Wf::W1::W3::W0::W4::Ws::Q2,Wf::W1::Q3D,Wf::W1::Wa::W0::QU,Wf::W1::W3::W0::Wq::Q7,[Wf,W3,W0,Wx,W1n],Wf::W3::Q1Z,Wf::W1::Q28,[Wf,W1,W3,W0,0xffffcf00],W8::W1::Wt::W0::Q1Y,W8::W3::WH::Qo,W8::W3::WH::Q1J,W8::W1::W3::WH::Qs,W8::W1::W3::WJ::Qs,W8::W3::Wx::QD,W8::W1::Wu::QD,W8::W1::W3::Wu::QD,0xf0f0f0c::W1::Wt::Qq]
def v5k3 : Array (List Nat) := #[W17::Q4X,Wy::W1::Wa::W0::QP,0x101ffff::Q2H,0x1f1f0000::Q4X,WC::W1::Wa::W0::Qt,W14::Q4u,W14::Q4v,W1r::W1F::Q1k,Wc::Q2l,W14::Q3Y,W13::Q3Y,WY::Q4r,0xe0eeeee::Q3N,WC::W1::Wa::W0::QH,0xa0a0aaa::Q3Y,0xc0c0ccc::Q4r,W1i::Q2l,0x707ffff::Q2H,0x2222aaaa::Wc::Q14,Wc::W1::Q2L,Wc::Q2g,Wc::Q32,Wc::0x7700ff00::Q1K,Wc::0x77770000::W1::Qw]
def v5k4 : Array (List Nat) := #[Q5N,Wc::Q49,W1::W1l::Q14,0x7474fcfc::Q3M,0x7700ff00::0x77770000::Q1L,W1g::Q2s,0x7777ff00::Q2o,Wc::W1::Q1X,W1c::Q2l,Wt::W0::Wg::Q1s,WO::W3::Wg::Q1d,W3::WN::Wg::Wh::Qk,WO::W3::Wg::Q2P,WC::W1::W0::Wg::Qr,WC::W3::W0::Wg::Q1j,Wt::W3::WN::Q1E,Wt::W0::Wg::Q1Y,WC::W3::Q4w,WO::W3::Q1E,WO::W3::Wg::Q1c,W3::WN::Wg::W2::QS,WO::W3::Wg::Q1Q,WC::W1::W0::Wg::Q1p,W18::W1i::Q14]
def v5k5 : Array (List Nat) := #[W1i::W1::Q2L,W1i::Q2g,W1i::Q32,W1i::0x500ff00::Q1K,W1i::W17::W1::QB,W1i::Q49,0x404fcfc::Q3M,W17::W1::W3::W0::QP,W17::Q2H,W17::Q2s,0x505ff00::W17::Q1L,0x505ff00::Q2o,W1i::Q2J,W1i::W1::W0::Q12,W1i::W1::Q23,W17::W3::Q1Z,W17::W1::W0::W2h::Q1,[0x505ff00,W1,W3,W0,WZ],W1i::W1::Q2E,0x404fefe::Q3M,W17::W1::W3::W0::WT::Q1,WC::W1::W0::Wg::QG,Wr::Wo::Q3i,WQ::Q4r]
def v5k6 : Array (List Nat) := #[WQ::Wo::W1::Q1a,[WQ,W1,W0,W2,0xffff5f00],WQ::W1z::Q1K,Wo::W1::Q3i,Wo::W1::W3::WT::Qk,W1z::W1::W3::Wa::Qq,Wo::W1::W3::0xdcdcdcdc::Qk,W2l::Wo::W1::W3::Qk,Wo::W1::W7::Q1p,Wo::W1::W3::WA::Q1l,Wo::W1::W3::WA::QP,W1z::Wo::W1::W3::W7::Q0,Wo::W1::Wt::Q1a,W2l::Q3N,0x5f5c5f5c::Q3M,W1z::Q4P,[Wo,W1,W3,W7,W2,0xffff5f00],W1z::Q2o,WL::W1z::Q1L,0x5f5f5050::Q5c,Wo::W1::Wm::W7::Qv,Wo::W1::W7::Q1A,Wo::W1::Wm::Q38,Wo::W1::Wm::Q1a]
def v5k7 : Array (List Nat) := #[[WL,W1,W3,Wa,W0,W1N],[WL,Wo,W1,W3,W7,W1N],WL::Q4X,Wo::W1::W3::W7::W1N::Q0,WL::Wo::W1::W3::QP,Wo::W1::Q3C,WQ::W1::Q36,WQ::W1::W7::Qz,WQ::W1::W7::Q1v,WQ::Wk::W1::Q1a,WQ::W1::W0::QI,WQ::W1::W0::QO,WQ::W1::Q3o,WQ::W1::Q3u,Wo::W1::WD::Q1a,W1z::W1::WD::Qq,W2l::Wk::W1::W3::Qk,Wo::W1::W3::W7::W2::Qd,WL::W1::Q3z,Wo::W1::W3::W7::QI,Wo::W1::W3::W7::QO,W1z::Wk::W1::W3::W7::Q0,[WL,W1,WD,W0,W1N],[WL,Wk,W1,W3,W7,W1N]]
def v5k8 : Array (List Nat) := #[WL::W1::WD::QB,WL::Wk::W1::W3::QP,W1z::W1::W3::W0::Q5,Wy::Wk::W1::Wm::Q17,Wy::Wk::W1::W3::Q1l,Wy::Wk::W1::W3::QP,WC::Wk::W1::Q1a,Wk::W1::W7::Ws::QC,Wk::W1::Wm::WA::Qv,W1c::W1::Q1r,W1::0xe4e4ecec::Q14,Wc::W1::Q1F,Wc::W1::Q1r,0x4444ecec::Q2l,WC::Wk::W1::W0::QG,W1p::Q3M,W1::Wt::W0::Q1G,WO::W1::W3::Q1l,W1::W3::WN::Ws::Qk,WO::W1::W3::Q3d,WC::W1::W0::Qv,WC::W1::W0::W7::Q1j,W1::Wt::WN::Q1a,W1::Wt::W0::W2::W6::Qf]
def v5k9 : Array (List Nat) := #[WC::W1::Q4d,WO::W1::Q3i,WO::W1::W3::W7::Q1c,W1::W3::WN::W2::W5::Qf,WO::W1::W3::W7::Q1Q,W1c::Q49,0x54545c5c::Q3M,W1d::Wy::W1::QB,Wy::Q2H,0x303ff00::Wy::Q1L,Wy::W1::Q28,W1d::Wy::W1::W0::W4::Qc,W1d::Wy::W1::W0::QP,0xfcfc::Wy::Q2H,0x300ff00::Wy::W1::W3::W0::Qc,Wy::W1::Wm::W0::Qv,Wy::W1::Wm::Q3A,Wy::W1::W0::W7::QU,Wy::W1::W3::W0::W4::Ws::Q2,Wy::W1::Q3D,0x303fcfc::Wy::Q2x,[0x303ff00,Wy,W1,W3,W0,W7],Wy::W1::W0::Wu::QP,WC::W1::W0::W2::Qf]
def v5k10 : Array (List Nat) := #[0x2e2e2e2e::Q3N,W1x::Q4X,Wc::W1::Q25,W1::Wt::W0::Wh::Qx,WC::W1::W0::Q1s,WO::W1::W3::Q34,WO::Q5C,WO::W1::W3::Q3v,WC::W1::W0::Q1I,W1::W0::0xfcfccc00::Qv,0x30333ff::Q49,W1::Wm::W0::W2z::Qv,Wi::W1::Wm::W0::Qv,Wi::W1::W0::W7::QU,Wi::W1::W3::W0::Wn::Q7,W19::W1::Wm::W0::Qr,W19::W1::Q3w,WC::W1::W3::W0::Q1y,WO::W1::W3::Wn::Qk,0x444cccc::Q2l,0x44444ccc::Q2l,W1c::Q2G,W1c::Q46,W14::W3::W0::Q27]
def v5k11 : Array (List Nat) := #[WC::W1::W3::W0::W6::QD,W1::Wt::W0::W6::W9::Q8,WC::W1::Q46,W1c::Q2g,W14::Q2s,We::Q2s,WC::W1::W3::WN::Q15,WC::W1::W0::Q1Y,WC::W1::W3::W0::W2::W6::Qa,WO::Q5H,W1::Wt::WN::W0::QG,W1::Wt::W3::WN::QH,0xf0f5f00::Q2o,WO::Q5G,WO::W1::W3::W2::QT,WO::W1::W3::W4::W9::Q9,W18::Wc::Q2L,W18::Wc::Q15,W18::Wc::W11::Qq,W18::W3::Q2L,W18::Wc::Q2h,W18::W1l::Q14,W18::W1p::Q2e,W18::WR::Q1e]
def v5k12 : Array (List Nat) := #[W1::Wa::Q2L,Wc::W1::Q2E,Wc::Q4t,Wc::W1::Q2W,Wc::Q4r,Wc::W1::WS::Q1f,Wc::W1::W0::W4::0xfff4fffc::Q0,W1::W0::WS::Q19,Wc::W0::WS::Q16,Wc::W1::WS::Q18,Wc::W1::Q2K,Wc::W1::W0::WS::Qk,Wc::W1R::Q14,Wc::W1::0xf4f0fcf0::Qj,Wc::W1::W0::QU,Wc::W0::Q39,Wc::W1::W0::Wq::Qk,Wc::W1::W0::Q1Q,Wc::Q4z,Wc::W1::Q3m,Wc::W1::Q2Z,Wc::W1::Q1C,Wc::Q3g,Wc::W1::0xf4f4f0f0::Qj]
def v5k13 : Array (List Nat) := #[Wc::W1::W0::0xff44ff00::Q0,0x44440000::Wc::Q1b,Wc::Q2G,Wc::Q1g,Wc::Q37,Wc::Q2N,Wc::Q4A,Wc::W0::Q3a,Wc::W1::Q1g,Wc::W1::Q37,Wc::W1::Q1n,W1::W0::0xf4f4cccc::Qj,Wc::Q2J,Wc::W1::Q1O,Wc::W1::Ww::QB,Wc::W1::Q3H,Wc::W1::Q3n,Wc::W0::Q2a,Wc::W1p::Q2l,Wc::0xa0a0aaaa::Q14,Wc::W1::W0::W2m::Q0,Wc::W1::W0::W2n::Q6,Wc::W2B::W1::Q1D,Wc::0xaa00aaaa::Q14]
def v5k14 : Array (List Nat) := #[[Wc,W1,W0,W4,0xff550000],Wc::W11::W1::W0::WS::Q0,Wc::W11::W0::Ql,Wc::W11::WU::W1::Qe,Wc::WU::Q1b,Wc::WU::W1::W0::WS::Q6,[Wc,WU,W1,W0,W2o],Wc::W1::W0::W2o::Q0,Wc::WU::W1::QB,Wc::We::Q1g,Wc::0x5555aaaa::Q14,Wc::WR::Q1K,W1::W1l::Q2L,W1::W3::WS::Q1f,W3::W0::WS::Q16,W1::W3::WS::Q18,W1::W3::W0::WS::Qk,Wc::W1::Q2F,Wc::Q4d,Wc::W1::Q2r,Wc::Q46,Wc::Q2s,Wc::W1::Q2s,Wc::W1::Q1u]
def v5k15 : Array (List Nat) := #[Wc::Wj::Q1b,Wc::0x8888aaaa::Q14,Wc::W1::0xdd00ff00::Qq,Wc::W1::0xdddd0000::Qw,Wc::W1::0xdcdcfcfc::Q14,W2B::W1::W3::Q1D,W11::W1::W3::W0::WS::Q0,Wc::W11::W1::Q26,WU::W1::W3::W0::WS::Q6,Wc::WU::W1::W0::W7::Q6,W1::W3::W0::0xf4f4fefe::Qj,W27::Q49,W27::Q3O,W27::Q4n,W27::Q3N,W1p::Q4b,0x5454fefe::Q3M,We::W3::Wa::Q1g,We::W1::Wa::Q1C,W2p::Q4b,We::W1::W3::W0::QY,0x5555eeee::Q3M,WR::W1::W3::Wa::Qq,0xa0a0aaaa::W1l::Q14]
def v5k16 : Array (List Nat) := #[W1l::Q2g,W1::W1l::Q15,W1::W1l::Q2h,W1::W1l::W0::W2m::Q0,W1::W1l::W0::W2n::Q6,[W1,W3,W0,W2m,W2n],W3::W0::W1j::Qo,W1::W3::W0::0xf5f5ff00::Q0,W1p::Q3O,W1p::Q4n,W1p::Q3N,W1p::W11::Q2o,W1p::WU::Q2x,0x5554fffc::Q3M,We::W3::W0::W7::Qo,We::W1::Q3D,W2p::Q49,0x5555fcfc::Q3M,WR::Q4P,W11::W1::W1l::Qq,[W11,W1,W3,W0,W2n],WR::Q2o,WU::WR::Q1L,W11::WU::Q1P]
def v5k17 : Array (List Nat) := #[[W11,WU,W1,W3,W0,W7],We::W3::W0::Wq::Qo,WR::W1::Q3f,0x5555ffaa::Q3M,W1::W3::W0::0xf5f4fffc::Qj,0x5555cc00::Q2x,We::W3::W0::Wn::Qo,We::W3::W0::Q27,WR::W1::Q3l,0x5555fff0::Q3M,W1::0xc444cccc::Q14,WU::W1::W1l::Qw,[WU,W1,W3,W0,W2m],We::W3::W0::W2o::Q2,WR::Q1P,WR::We::Q1P,WR::Q2s,We::W3::W0::W6::QT,We::W3::W0::W6::W5::Q9,WR::Q2m,WR::W3::W0::Ql,We::W3::W0::W6::QY,0x5555eeee::Q3O,0x5555ffaa::Q3O]
def v5k18 : Array (List Nat) := #[WR::W1::Q1P,WR::W1::Q2s,WR::Q40,WR::W1::W3::W0::Q4,W1::W3::W0::0xf5f5fcfc::Qj,W2p::Q2H,0x5544ff00::Q2o,We::W3::Q21,We::W3::Q1Z,0x5454cccc::Q2l,We::W1::Q28,WR::W1::W3::Ww::Qe,WR::W1::W3::W0::QR,WR::W1::W3::W0::W2q::Q0,W1::W3::W0::W2q::Qk,WR::W1::W3::W0::QH,0x5555ffaa::Q3N,0x5555fff0::Q3N,W1::W3::W0::W2q::Qj,W18::Wc::Q1n,W18::Wc::Q14,W1::WF::Q2L,Wc::W1::W0::Q1U,Wc::W1::WS::Q1m]
def v5k19 : Array (List Nat) := #[Wc::W1::W0::WS::Qy,W1::0xe4e4cccc::Q14,Wc::W1::W0::Q13,Wc::W0::WI::Ql,Wc::Wd::Q1g,Wc::W11::Q1K,[Wc,WU,W1,W0,WI],W1::W3::WS::Q1m,W1::W3::W0::WS::Qy,Wc::W1::W0::W7::Qy,Wc::WU::W1::Qw,W1p::Q48,We::WF::Q1g,WR::W1::WF::Qq,W1::W1l::Q1n,W1p::Q41,W11::WU::W1::WF::Qe,W11::WU::Q1L,WR::Wd::Q1P,W1h::W1I::Q2e,W1h::Q2s,W1h::Q4E,W1h::Q4s,W14::Q4s]
def v5k20 : Array (List Nat) := #[Wi::W1F::Q1k,W1d::W2j::Q1b,W1d::Wi::W1F::Qw,W1d::0x3333ff00::Q1K,W3::W0::W1o::0xfbfbaaaa::Q6,Wi::W3::W0::0xfbfbaaaa::Q6,Wi::W1::Q3D,W1y::W2j::Q1P,W1y::Wi::W1F::QV,[Wi,W1F,W3,W0,0xff33ff00],Wi::W1F::Q1x,Wi::W3::Q1Z,Wi::W1::Q28,[Wi,W1F,W3,W0,WB],0x7744ff00::Q2o,W1g::W3::Q21,W19::0xaaaaaeae::Q2e,W19::0xabaaafaa::Q2e,[W19,W1,W3,W0,W4,W2f],W19::Q4s,WC::W1::W0::W2::W9::Q8,W1c::W1::Q2L,W1c::Q32,W1c::0x55005f00::Q1K]
def v5k21 : Array (List Nat) := #[W1c::WU::W1::Qw,0x55005f00::WU::Q1L,0x55555f00::Q2o,W1c::W1::W0::W2C::Q0,W1c::W1::WS::Q18,W1c::W1::Q2K,W1c::W1::Q2Z,0x55555c5c::Q3M,0x55555f50::Q3M,W13::W3::0xceceeeee::Q15,W13::W1O::Q1e,WY::W1::0xaeaeeeee::Q15,WY::W1O::Q1K,0xc0cfcfc::Q3N,W1O::Q2o,W13::Wu::Q18,W13::Q3p,WY::Q3x,W1O::W3::W0::Wx::Q0,W1O::W1::W0::Wu::Q0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def g10u2p5 := LiteralBank.bank 7 524 #[v5k0,v5k1,v5k2,v5k3,v5k4,v5k5,v5k6,v5k7,v5k8,v5k9,v5k10,v5k11,v5k12,v5k13,v5k14,v5k15,v5k16,v5k17,v5k18,v5k19,v5k20,v5k21] #[0x72c5cb902c58b142654b162a58b162c58b962c58a972c5cb952c58a9,0x72a54a952c58b172e58b902c58a952c548902e58b162c40b16205481,0x22440a9424548902058b162c5881220408162a58b102c54a962c58a9,0x62250a922a54a122058b262a40b204040816404109422549112440a1,0x22588102c58b162c40b162454b162c58b112844a952a50811225481,0x62a40b162058b102c58b152a58b152c58b152c58b162858a902044b1,0x52240b964e5881640808102c808212c44a942440aa64058b102058a9,0x52c58a9542410172e5c8104a58b152c448962e58b952c58b162a4481,0x22448a142654a162c5c8964c80b962040a90205901620408912c40b1,0x62c54a942a54a132454b162c58b162a4c9162c58b162a54b162c50a1,0x2c548122454a942a54a932a54a922850a122050b162a509932858a9,0x22044b102c588902c58b142854a952a509932648a942c54b162c54b1,0x62c44a112058b152044a9320448162c448102c58b142a54a142854a9,0x62854b102a44a952254a10204081122588102c588102054a93244481,0x62c58a922040a152840a902054a902a40a952848a942850914284489,0x12c5899422489122a50b162c489152254a952a549952c50a12265491,0x2054a952258916245889]
def v6k0 : Array (List Nat) := #[Wr::W3::W7::QI,Wf::W3::Wg::Q24,Wc::Q1g,0x7777ff00::Q1P,WC::W0::Wg::Q1s,WO::W3::Wg::Wh::Qk,WC::W3::WN::Q1E,WC::W0::Wg::Q1Y,WO::Wt::W3::Q1E,Wt::WN::Wg::QG,WO::W3::Wg::W2::QS,W1i::Q1g,0x505ff00::Q1P,W1i::Q1Z,[0x505ff00,W3,W0,Wx],Wo::W1::W7::Ws::QC,Wo::W1::Wm::WA::Qv,Wy::Wk::W1::Wm::Qv,WC::W1::W0::Q1G,WO::W1::W3::Ws::Qk,WC::W1::WN::Q1a,WC::W1::W0::W2::W6::Qf,WO::W1::Wt::Q1a,W1::Wt::WN::W2::Qf]
def v6k1 : Array (List Nat) := #[WO::W1::W3::W2::W5::Qf,0xfcfc::0x303ff00::Q1L,0x300ff00::0x303fcfc::Q1L,WC::W1::W0::Wh::Qx,0x30333ff::W1::W0::Qv,W1c::WS::Q1o,W1c::W0::Q27,W3::WS::Q1o,0x55555f50::Q2m,WC::W1::W0::W6::W9::Q8,W1c::Q1g,0x55555f00::Q1P,WR::Q1P,WO::WC::Q3N,WC::W1::WN::W0::QG,WC::W1::W3::WN::QH,WO::W1::Q3C,WO::W1::Wt::W3::QH,Wc::Wa::Q1g,Wc::W1::W0::QY,W1::W0::WS::Qs,Wc::WS::Q1o,Wc::W0::WS::Qo,Wc::W0::Wq::Qo]
def v6k2 : Array (List Nat) := #[Wc::W0::Wn::Qo,Wc::W0::Q27,Wc::0xf4f4f0f0::Qp,Wc::W0::0xff44ff00::Q2,Wc::W0::W6::QT,Wc::W0::W6::W5::Q9,Wc::W0::W6::QY,W1::W0::0xf4f4cccc::Q1,Wc::Q1Z,Wc::W0::W2o::Q2,Wc::WR::QQ,W3::W0::WS::Qo,Wc::W0::W7::Qo,Wc::Q21,W27::Q2s,W27::W1::Q1C,WR::W3::Wa::QQ,WR::W1::Wa::W0::Q4,W2p::W1::Wa::QB,WR::W1::W3::W0::Qb,0x5555eeee::Q2H,W1l::Q1g,W3::W0::0xf5f5ff00::Q2,W1p::Q2s]
def v6k3 : Array (List Nat) := #[W1p::W1::Q1C,WR::W3::W0::W7::Q2,WR::W1::W0::W7::Q4,W2p::W1::W0::QP,WR::W3::W0::Wq::Q2,WR::W3::W0::Wn::Q2,0x5555fff0::Q2m,WR::W3::W0::W2q::Q2,WR::W3::W0::QL,WR::W3::W0::QK,W3::W0::W2q::Qo,WR::W3::W0::W6::Qa,0x5555fff0::Q2s,0x5555ffaa::Q2s,W3::W0::W2q::Qp,0x5555eeee::Q2s,0x5544ff00::Q1P,[WR,W3,W0,Wx],0x5454cccc::W1::QB,[WR,W1,W0,Wu],WR::WF::QQ,0x7744ff00::Q1P]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def g10u2p6 := LiteralBank.bank 6 94 #[v6k0,v6k1,v6k2,v6k3] #[0x2a408102448b1540588162054a9620508142c5501620588102040a9,0x52a50a952050a142a54a942854a952a54a952a58b162c40010285881,0x108102840a1520408152040a9020408152040a952050a902a4081]
def v7k0 : Array (List Nat) := #[WO::WC::W3::Q1E,WC::WN::Wg::QG,WO::Wt::Wg::QG,WO::WC::W1::Q1a,WC::W1::WN::W2::Qf,WO::W1::Wt::W2::Qf,WO::WC::W1::W0::QG,WO::WC::W1::W3::QH]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def g10u2p7 := LiteralBank.bank 5 8 #[v7k0] #[0x60c14a900a5480]
def v8k0 : Array (List Nat) := #[WO::WC::Wg::QG,WO::WC::W1::W2::Qf]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def g10u2p8 := LiteralBank.bank 4 2 #[v8k0] #[0x1428]
def g10u2h : Array Nat := #[0x8f,0x1f6cb06,0x4f,0x9b,0x504022,0x97,0x1f6ca0a,0xd3,0x174d20a,0xa7,0x1241412,0xb0c512,0x174d242,0x11b,0xab,0x2f,0x5b,0xb04012,0xcb,0xa08006,0x50400a,0x1f,0x1a3,0x1f6ca22,0x57,0xb24512,0x12b,0xb04512,0x133,0x193,0x174ca22,0x70d20a,0x6b,0x504042,0x174cb06,0x37,0x1f6da22,0x1f6cb0e,0xb4d242,0x117,0x67,0xc7,0xd30a0a,0x10f,0x1f6cb26,0x3b,0xb04042,0x174ca0a,0xb0c506,0x14b,0x1d6ca0a,0xe3,0x1f6da62,0x1208022,0x74d242,0xf6cb06,0xb0c70a,0x1f4cb06,0xe10506,0x127,0x1a61412,0xb0d242,0xb3,0x719412,0x1d64b06,0x1e6cb06,0x153,0xd24a0a,0x1d6cb06,0xb0d20a,0x154d242,0x70d242,0x1a6cb06,0x708a22,0x164d20a,0x1e6ca0a,0x176cb06,0x89,0xe18506,0x1d6da22,0x73,0x174cb26,0x74d20a,0x49,0x1c3,0x1d64a0a,0x718a22,0xe30506,0xf6ca0a,0x74ca22,0x85,0x141000a,0x176ca22,0x1545242,0x174d206,0x4d,0xd20a0a,0xf4cb06,0xf4d242,0xf6ca22,0x91,0x45,0x18b,0x1410006,0x709242,0x1d65a22,0x105,0x70ca0a,0x124cb06,0x51,0x147,0x719242,0x1f6ca06,0x154ca22,0x1d6ca22,0x154520a,0xa04012,0x164d242,0xb0ca0a,0x1a60a0a,0x70ca22,0x1208006,0x1240512,0x154d20a,0x70d206,0x1208012,0xf4ca22,0x70c506,0xa1,0xb0c71a,0xb0c50a,0x1f64b06,0x1544506,0x718506,0x1c60a0a,0x164ca22,0x1e6ca22,0x176ca0a,0x109,0x154ca0a,0xb6da22,0xaf,0xd30e1a,0xb24a0a,0x1a6cb0e,0x176cb26,0xe19242,0x74d206,0x1a6ca0a,0x1241432,0x1a61c22,0x1d4cb06,0x164ca0a,0xb4d20a,0x174ca12,0xd31422,0xbb,0x9f,0x187,0x8d,0x1544512,0x1744512,0x1a60e12,0x1618506,0xe1850e,0x154d206,0x1c30a0a,0x71920a,0x3f,0x156ca22,0x54d242,0x1f6ca12,0x1f6ce12,0xa08012,0x1d6cb0e,0x174da62,0x174d262,0x124cb26,0x1a6cb26,0x6d,0x1c61a22,0x719612,0xb6ca0a,0x5f,0x174cb0e,0x1e4cb06,0x154cb26,0x1545206,0xd31446,0xd31412,0x54ca22,0x1430a0a,0xb45242,0x166cb06,0xf4ca0a,0x79,0x59,0xd31546,0x154cb06]
namespace g10u2m8
abbrev K := chunk g10u2h g10u2p8 (fun _ => none) 1 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p8 i n := chunkSafe noLast h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 2 0x0 = true := by decide +kernel
theorem A : ∀ i t, g10u2p8 i = some t → ¬Fits t := LiteralBank.after (S a0)
end g10u2m8
abbrev g10u2l8 := g10u2m8.A
namespace g10u2m7
abbrev K := chunk g10u2h g10u2p7 g10u2p8 1 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p7 i n := chunkSafe g10u2l8 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 8 0xa01d00c0000280600000403 = true := by decide +kernel
theorem A : ∀ i t, g10u2p7 i = some t → ¬Fits t := LiteralBank.after (S a0)
end g10u2m7
abbrev g10u2l7 := g10u2m7.A
namespace g10u2m6
abbrev K := chunk g10u2h g10u2p6 g10u2p7 3 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p6 i n := chunkSafe g10u2l7 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0x518109040b000a08164de0613780d0000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 12 0x1fc0bab40a0031681467c0b19f01a0040099f02c0000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a24 : K 24 12 0x93781819f0340000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a36 : K 36 12 0x800000015016a01a202c4037729bda107c00 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a48 : K 48 12 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a60 : K 60 12 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a72 : K 72 12 0x20000000000000000000100000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a84 : K 84 10 0x801 = true := by decide +kernel
theorem A : ∀ i t, g10u2p6 i = some t → ¬Fits t := LiteralBank.after (joinSafe (joinSafe (joinSafe (S a0) (S a12)) (joinSafe (S a24) (S a36))) (joinSafe (joinSafe (S a48) (S a60)) (joinSafe (S a72) (S a84))))
end g10u2m6
abbrev g10u2l6 := g10u2m6.A
namespace g10u2m5
abbrev K := chunk g10u2h g10u2p5 g10u2p6 7 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p5 i n := chunkSafe g10u2l6 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0x800004003002002000000020080a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 12 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a24 : K 24 12 0xe700e0000280c0020050300080060040000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a36 : K 36 12 0x10536d81516f117a98b6db06a004000000000039c01417002 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a48 : K 48 12 0x1001014090020000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a60 : K 60 12 0x10000000000000004008b60280000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a72 : K 72 12 0x10010010000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a84 : K 84 12 0x24090481200000000000000000400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a96 : K 96 12 0x13794f05c0a80c26f0d706f4699f6c22238010001a04834090000080000001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a108 : K 108 12 0x28013c702d8380c108a409983808819a30204a2306f3621a30c87e1d06401701101a003 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a120 : K 120 12 0xc4090006204800003df01800000000002d02400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a132 : K 132 12 0x40087be038008e4090007204800000d409 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a144 : K 144 12 0x40000200000000000000000200001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a156 : K 156 12 0x4116f060b78161e9ff0540060000000001000a00001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a168 : K 168 12 0x100000400800800004000000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a180 : K 180 12 0x40000200400801000000000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a192 : K 192 12 0x21981267c9b82c00400800811403800600400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a204 : K 204 12 0xfe061748c1b87f2c9466c411545100602480c00245e53c161340591780b8370feb6494ce2500100200001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a216 : K 216 12 0x18000030fe058b7818612c8130b782481a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a228 : K 228 12 0x8000000000001000006003348126502400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a240 : K 240 12 0x198107111381719f01ed7ce2b74de6c4606d01a000b780d19f0305bc6d124221488bc1ba0fa35336a0f11c0000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a252 : K 252 12 0x102048fa051e47504c00000b780c16f02481a0000080000001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a264 : K 264 12 0x2ebd7050baa30494aa119f164210950f855028550293a4c99f0a2190254404882412468124480b05bcda0628c0842833e01a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a276 : K 276 12 0x48812004000000080000000004c20498402c00 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a288 : K 288 12 0x2b95a824588140040030015a0495205001002 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a300 : K 300 12 0x19204800000000058ac1048000025e81400400001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a312 : K 312 12 0x6e812000011aa05800d902400315aa099aa68828c50140033409 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a324 : K 324 12 0x38409 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a336 : K 336 12 0xe9024007481200394097281200000000240900000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a348 : K 348 12 0x7a812000000040078812004000fa053b4fa09000c00 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a360 : K 360 12 0x80080000200001000000000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a372 : K 372 12 0x21b0580837110150d0261202a0a04c0409001800c003f40a3e40a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a384 : K 384 12 0x10012102a3a04c64098c81200000000000045409 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a396 : K 396 12 0x910252204800002532504c00cb4054a40992812002001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a408 : K 408 12 0x1390149a80b9c81335024008004003310153102400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a420 : K 420 12 0xaa814ae80ba2812002824d6b20f55409a8812a0a9aa483ce902545505254f42800000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a432 : K 432 12 0x16db28256d026d204d9409002c2048000050d94c141c262030a080c869015041e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a444 : K 444 12 0x20000100000ac80a5440a5540a001490293d02800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a456 : K 456 12 0x1000000000080000000090240000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a468 : K 468 12 0x100000801001710240000000002e204dc409 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a480 : K 480 12 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a492 : K 492 12 0x2000000040000000000005d40900000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a504 : K 504 12 0x4080078003000000ea050008d01400001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a516 : K 516 8 0x0 = true := by decide +kernel
theorem A : ∀ i t, g10u2p5 i = some t → ¬Fits t := LiteralBank.after (joinSafe (joinSafe (joinSafe (joinSafe (joinSafe (S a0) (S a12)) (joinSafe (S a24) (joinSafe (S a36) (S a48)))) (joinSafe (joinSafe (S a60) (joinSafe (S a72) (S a84))) (joinSafe (S a96) (joinSafe (S a108) (S a120))))) (joinSafe (joinSafe (joinSafe (S a132) (S a144)) (joinSafe (S a156) (joinSafe (S a168) (S a180)))) (joinSafe (joinSafe (S a192) (joinSafe (S a204) (S a216))) (joinSafe (S a228) (joinSafe (S a240) (S a252)))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a264) (S a276)) (joinSafe (S a288) (joinSafe (S a300) (S a312)))) (joinSafe (joinSafe (S a324) (joinSafe (S a336) (S a348))) (joinSafe (S a360) (joinSafe (S a372) (S a384))))) (joinSafe (joinSafe (joinSafe (S a396) (S a408)) (joinSafe (S a420) (joinSafe (S a432) (S a444)))) (joinSafe (joinSafe (S a456) (joinSafe (S a468) (S a480))) (joinSafe (S a492) (joinSafe (S a504) (S a516)))))))
end g10u2m5
abbrev g10u2l5 := g10u2m5.A
namespace g10u2m4
abbrev K := chunk g10u2h g10u2p4 g10u2p5 10 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p4 i n := chunkSafe g10u2l5 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0xe03c00d0100090028004260000080000098100000026040005 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 12 0x4004001403a0680100000000a00640f002a0098008804c00 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a24 : K 24 12 0x840c000006000981006380f00204c0a002002001002 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a36 : K 36 12 0x6f01c000989820000000040080700d0020de03400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a48 : K 48 12 0x200302900e00100000104c08025317003a0040000384c15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a60 : K 60 12 0x6a01cb604298100000006218e00e000c5ae0681681802d00f01680e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a72 : K 72 12 0x3d00780000200100100000800800607206001001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a84 : K 84 12 0x700200400809a0680100009206001004502208200f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a96 : K 96 12 0x100080000200050000000200000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a108 : K 108 12 0x1f3d82a0040040082605000260400002881c003 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a120 : K 120 12 0x6001400001000180080002981c0030001640c05508e01c22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a132 : K 132 12 0x183281800426260801840d0000060ba060010020018005 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a144 : K 144 12 0x5300b0001a54c0a80002981c002000c00001800001400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a156 : K 156 12 0x7503c03880583600000c00cb000e0b601b9606d00640da01000100040006 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a168 : K 168 12 0xc00001c07810a04083801f40f20e0000000000401c038038068005 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a180 : K 180 12 0xe000c00000c008000e704a800e112102082005304414c2540c8010004880b811a02241d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a192 : K 192 12 0x400002002000120040000004c81c0020039c11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a204 : K 204 12 0x98100002c0913020294c5c1800028401e13a0604e81813a00f014c0e014c0e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a216 : K 216 12 0x18a60ad0175b0076d80b898db0b102c0a618e0638270b600e05680e00180a6070a60db01900e05800802c2a417 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a228 : K 228 12 0x16c0505c816a01d0980a2981202981c29814004008010a605001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a240 : K 240 12 0x1000600060818260405e818260400000200102380e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a252 : K 252 12 0xc903018a068000040000080030004c0800000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a264 : K 264 12 0x42547380362604022473800f020435406c4c0800ef6260dbd898201a200443340c00000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a276 : K 276 12 0x181f1304c1c20680103740110d900e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a288 : K 288 12 0x1001001000000010010021d20340087280705f80d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a300 : K 300 12 0x5001ec080f577e0b878866ccf08c4c080edc30cd0804c0800000130204c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a312 : K 312 12 0xd5c075d4c658568b66d805402c007b2c3f516002ea616cdb00a016c01c0170044002800000a605098090003e411c18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a324 : K 324 12 0x21207841440419001000800500100060009810016a60638c700c4029b2cdb0460007 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a336 : K 336 12 0xa001b600b844000019602596016004004006003 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a348 : K 348 12 0x3fc0f00200100018006003021a078000040040010004 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a360 : K 360 12 0xb601806d08e08e1200000008c82000022a0700008881c19a07c1700000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a372 : K 372 12 0x49424f2fe129181046041181046041181024200802ee07000d6c23a0aa2c0508e805c19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a384 : K 384 12 0x968011230208c08002ac4c10004e93c1a230204a60c142302005816460ddafadcd79b0e48c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a396 : K 396 12 0x20001380c130200028748e7dd5391f1391108c0811f48f37d53a3f1351108c0800f15f9659c4c4bb8820ef03400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a408 : K 408 12 0x1451391356185a00141381649e06000341811062820a418110604218100044f40c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a420 : K 420 12 0x165831610804c60c05815d159069e6048aa86f0190022a204c4c1f14d0078a4803c009ff003c8c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a432 : K 432 12 0xc881831a06098c482806143020e0be8bc8302ea2e3f616d0b45a40cab13042ac087b130408c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a444 : K 444 12 0x418d082800400418a0828b9dec4c1b23020004830206744c141990304c65414 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a456 : K 456 12 0xf1c0c034a6301f4605f6c6d46b8aa10f03410f27e57cab9471b140e28835a55e03caf9579b1a940e2d0af8181a529e0c03bc0d831610500d70380d703800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a468 : K 468 12 0xc006011d183702fb63b235c4b2306f37174615843c0d0ea80362042c1cd1c170de8e8b3f230b039a3926186a70c0398708e2c821e0718381a506b8372ae51f6e8c714651c10de8118d706e99f6e8c6e462 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a480 : K 480 12 0x219215211130b08340c0027790482e2640a0a1008183fa3f20644c6241403ea1810707c47b4181e91e5fb0f085b39c77417 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a492 : K 492 12 0xfb11480c3ec4520b118104640317473616118104604118104604112818403060a1108b083043a01c84423 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a504 : K 504 12 0x4d560880000148f401e0011c80700e281b5008d460488d407646e400bc8c0800208c48b41a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a516 : K 516 12 0x826041248195626046ac3782648a61c1724100e0000084c26088005 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a528 : K 528 12 0x25d00e0000025901a4aa0612884c1501313050009268260b00000209d584c19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a540 : K 540 12 0x14081a4fa06000804f208000304ea0098380049c49b41809a4265004210e4c20c063818021c0f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a552 : K 552 12 0x200329d29914a94884383e002002001851a070010c302eaca1414289030a140c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a564 : K 564 12 0x82a90012289030a940c0000040022a100eab7b04000ab7bab060004 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a576 : K 576 12 0x4004ab18e02c51206050a071588ab41900000ab7bab06000ab7bab13082ac08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a588 : K 588 12 0x2c52c115e84c2e2b9013062af0c4c182b527100d8015581013680f28902e27d12a862ab1468034003ab10e260d801 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a600 : K 600 12 0x5ca034b8408e0c8012dd030b6411c1800202d50245a20083d8101ec0b341b0b24041ec08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a612 : K 612 12 0x156f6081828ba433c2530177e0bd58115683c137b2fd1748425f2060ab020f2e9029285030b94bd4182e517881a2ed17481a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a624 : K 624 12 0x41810118153dc0b51e0591811060418485ea0b75ec31ab13040309038c240cab022ac08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a636 : K 636 12 0x8c080cc0a0c5431130d002e230208c0839e05f981073c0b0abc0e016e1dc1a230208c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a648 : K 648 12 0x63a33058c60480080b772e71ccba9a079b1248c1bc5d1cd85646041cf02c23028e781603181c02dc3b8342306e1fcc666c9c43f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a660 : K 660 12 0x11810831a10548c0839e05832e071cf02c65cc941805b81a16e06118100c845bcc34272de4dc16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a672 : K 672 12 0x1060400186260800183020008cd40c1989968ca4267b021ec0883023cc08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a684 : K 684 12 0x867a30a0ca6c0900bc0e831410500138bf836a3024ce4319007a8c08285ab7b07041816003 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a696 : K 696 12 0xb024058161a098c0787f5b35102f362a058100b27e668669a81ca388c3493180f334334540f362803302c68229e0c83bc0d4d81201781c02c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a708 : K 708 12 0x11837a38b9b0ac8c0802c0a1b880d340c70b075eec1436d1acf991852369365068a0986409381c1d70d042c1ba199ad9b094717407f0386ba35908c0b8370feb66aa99c6402c0a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a720 : K 720 12 0x1000870206004e07098106fa060010001c138160de43750748c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a732 : K 732 12 0x1c89c689b848467031747361611810460421810703060a1c480705d0c08001e79c282e0045fc0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a744 : K 744 12 0x9c060ec5b38300045fceb4180020018752318301d29d09ce830d00e4e6403804e069ca86303004e5fc17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a756 : K 756 12 0x58120ae0601397f05c8c082302019816860402702c0043b90bf83286040ed40d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a768 : K 768 12 0xe001e0803c0000189898200d846a201004c0180fe061de81aa86320ac460ddafadcff9b0e88c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a780 : K 780 12 0x100000000005589820005560400031e28011001801 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a792 : K 792 12 0x1ec087b02000c18d0829062c20a5589820000001300b5580589802c00 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a804 : K 804 12 0xbf0344c088314105000ab020f240c830208c080070304c0883022adec10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a816 : K 816 12 0xde3e11e89a8c1c19870da8b244e000541e698d0bd1a99f08179b14a2c0801ee8d3406c40c03ae53c1822f8b0503d93d5034503520e875c79a3411a502e0de8c2b62cf45338f60e381c3cd29e0c071c0d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a828 : K 828 12 0x10020058c08318120d703541c0c3de059ef02cf78160060c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a840 : K 840 12 0x18c090160598c090160580f02c058160cc0b1f680b060f941f48367ca4dc171d70582a4dc0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a852 : K 852 12 0xcc0901e05a8c094011fe8070009fc8fc40d0fc40d3f51f88320001b8180ef0340dc0c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a864 : K 864 12 0x8340d0502028d442620a800601a6802c75cdb82c409068aab04c0b381c3ae0d04b383715f974680b43c63001806703c0781603c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a876 : K 876 12 0x11814460404e4431042d0ac1d71e680dc5fa1a9d1a148bf18909422f0460dd07a9d1a10a0f18828b81e0050f81683a20c905427002834110520c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a888 : K 888 12 0x1ab803d165115154451066293d1f065ec4c107d8120bf034d5c10a44053d13611c50288d77cc151aed182a89a44945e1ac86f408c1bc5a22d1a1ccd90c44143d4390421219aa8dc81648e6e2e8d0d42c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a900 : K 900 12 0x11c51b41b4690311945c7ec8c21685f81849c0b00111740c0001200024db5eb82e6da07f0648c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a912 : K 912 12 0x25692a5295287ed27493292a4851ad73bd82692248d489090a902200010604000fbfb0451f40c13435050004790311d40c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a924 : K 924 12 0x14244c142629234a0aa03f61d93f49f29ea9e29da9d225272a70a6ea6c8604a9246a6a84c0013453353244990cc98a98297afb0b84b925aa5884e12640f7d921416002 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a936 : K 936 12 0x254d031527ec5d55142c54153d060a725290694d54c54b42452901aa4a06134498a0d1484a3a0d28ca8aa88a868604d125481b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a948 : K 948 12 0x2c281e0c481c002c692a5627ec585242890fb24280c06140d58115f52755e7ec5755710c481915b40c5695650615855455745c430001565557ed5442c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a960 : K 960 12 0xb7ab720da9480d5b52d88cf42619e80e5ad5a95a509000254807ad0acea6c8985848d1667ec2327c9655644260b0a02297212c44c23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a972 : K 972 12 0xc1218106d815807ecae216afe8183020357e40c5f55f1060bdabd20c8bca0717840d17740e5d95d55d10b9a2e48a089a5c55c101b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a984 : K 984 12 0x18c58b40cb14b12b10fd800c0aee94a45040d067a03400830205040c0018740c0030d8641461503184583418 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a996 : K 996 12 0x18b406b28b26830000a081800098c4828c920632281864163d064c72068c6a03c6140c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1008 : K 1008 12 0x19d40e0024199c45042366d030cd2068cca0700141a1a828cbacaa0c000661fb65d6590b59550d45d424 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1020 : K 1020 12 0x6a9352b50b4eb4c87ccfa0359640c695655061965a5418631031a45a34180004da2414685030d020699f59e419 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1032 : K 1032 12 0xc3021b55f6c826d15ed1410486cd0320c08141030d92068d52d8a6c109daf40c6b96b506297816d620619f5ab5aa425 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1044 : K 1044 12 0x6c96ad34099a60c4ce120a6e0a063808186fd3788d8ad426f904369d031bb5b35ac5b05a65965ecc926f52fc9bc4846ed0320c086e96e5061b840c001b75b6418 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1056 : K 1056 12 0x26040010002eae5bf610394b9283038c81ce4271971d09438c9c541c001c440c70d14106000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1068 : K 1068 12 0xe9a0609b92828e92e6a0c0013a29c641938c807ba0873d06dce4504187350314260c14001cc40c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1080 : K 1080 12 0x75d74d01a830205040c13021d644c14130220c0833d030e9a03a0c087550304dd4414 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1092 : K 1092 12 0x46040008ed2eaaf6103b4818eca063a48182820609a1a828eca063b0c1828e6a06001 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1104 : K 1104 12 0xeeaee20c8008004b676d0540c0810230208c0823020002c181000160c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1116 : K 1116 12 0x2786262610001201831610808c0843e058bdc8c1500200473d50e0c800c0061de40f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1128 : K 1128 12 0x20c08230200b817e60400176041b702d638160048c08230204c4c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1140 : K 1140 12 0xab0200000037801d9020230204e477d09a828230208c080004c4c109b02000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1152 : K 1152 12 0x1e340c002f120600000000005e140c781031e040c8302000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1164 : K 1164 12 0x20c080010c08791030000000080004e059278180001380d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1176 : K 1176 12 0x43020138162fef320c00063024c602800002002001e540c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1188 : K 1188 12 0x10020020018017a10310c08630200000279d8305000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1200 : K 1200 12 0x7810340043021ea40c000007a50300084c08430208604801 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1212 : K 1212 12 0x106043d8818f5a0641810001f6050f3df60b06ce077d810d9c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1224 : K 1224 12 0x10c0800000c181000001130204c0800000830210c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1236 : K 1236 12 0x37c965be28425b7c1054002cd810f6043debdc8302604000f6a0610c0530c09 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1248 : K 1248 12 0x6381830508c08418d082a0040060030f9a07801000008004 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1260 : K 1260 12 0x230208c082302000c30204f0c100021fe06118102756260c09d5820003 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1272 : K 1272 12 0x342068c95fb42611000c3f4810002fca0341ba860586129f85f740d3eca1692f3ea887c310c04293e10088a3028fa201084024 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1284 : K 1284 12 0x402803c004430201381600113a004192273feffa090ffbd8267f510655f4141fe4fea4157f1068460420c09 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1296 : K 1296 12 0x20240cab0204c087b021ec080000080013c3130600028005 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1308 : K 1308 12 0x120440cab0204c087b02000002000a275608001000b01a00f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1320 : K 1320 12 0x61898201bc0b819032065edec1c00302a0260c06f02eac08000004 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1332 : K 1332 12 0xc10c0e830618980a0005002adec049078008801560404c090020640c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1344 : K 1344 12 0x41681826044148198604001001ec08825c305000800001ec08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1356 : K 1356 12 0x1301677a034ef43786f30e16801230208c08230208c08230220b60a5ec20ab13c3062ac08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1368 : K 1368 4 0x831304400415d00e15900e = true := by decide +kernel
theorem A : ∀ i t, g10u2p4 i = some t → ¬Fits t := LiteralBank.after (joinSafe (joinSafe (joinSafe (joinSafe (joinSafe (joinSafe (S a0) (joinSafe (S a12) (S a24))) (joinSafe (joinSafe (S a36) (S a48)) (joinSafe (S a60) (S a72)))) (joinSafe (joinSafe (S a84) (joinSafe (S a96) (S a108))) (joinSafe (joinSafe (S a120) (S a132)) (joinSafe (S a144) (S a156))))) (joinSafe (joinSafe (joinSafe (S a168) (joinSafe (S a180) (S a192))) (joinSafe (joinSafe (S a204) (S a216)) (joinSafe (S a228) (S a240)))) (joinSafe (joinSafe (S a252) (joinSafe (S a264) (S a276))) (joinSafe (joinSafe (S a288) (S a300)) (joinSafe (S a312) (S a324)))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a336) (joinSafe (S a348) (S a360))) (joinSafe (joinSafe (S a372) (S a384)) (joinSafe (S a396) (S a408)))) (joinSafe (joinSafe (S a420) (joinSafe (S a432) (S a444))) (joinSafe (joinSafe (S a456) (S a468)) (joinSafe (S a480) (S a492))))) (joinSafe (joinSafe (joinSafe (S a504) (joinSafe (S a516) (S a528))) (joinSafe (joinSafe (S a540) (S a552)) (joinSafe (S a564) (S a576)))) (joinSafe (joinSafe (joinSafe (S a588) (S a600)) (joinSafe (S a612) (S a624))) (joinSafe (joinSafe (S a636) (S a648)) (joinSafe (S a660) (S a672))))))) (joinSafe (joinSafe (joinSafe (joinSafe (joinSafe (S a684) (joinSafe (S a696) (S a708))) (joinSafe (joinSafe (S a720) (S a732)) (joinSafe (S a744) (S a756)))) (joinSafe (joinSafe (S a768) (joinSafe (S a780) (S a792))) (joinSafe (joinSafe (S a804) (S a816)) (joinSafe (S a828) (S a840))))) (joinSafe (joinSafe (joinSafe (S a852) (joinSafe (S a864) (S a876))) (joinSafe (joinSafe (S a888) (S a900)) (joinSafe (S a912) (S a924)))) (joinSafe (joinSafe (joinSafe (S a936) (S a948)) (joinSafe (S a960) (S a972))) (joinSafe (joinSafe (S a984) (S a996)) (joinSafe (S a1008) (S a1020)))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a1032) (joinSafe (S a1044) (S a1056))) (joinSafe (joinSafe (S a1068) (S a1080)) (joinSafe (S a1092) (S a1104)))) (joinSafe (joinSafe (S a1116) (joinSafe (S a1128) (S a1140))) (joinSafe (joinSafe (S a1152) (S a1164)) (joinSafe (S a1176) (S a1188))))) (joinSafe (joinSafe (joinSafe (S a1200) (joinSafe (S a1212) (S a1224))) (joinSafe (joinSafe (S a1236) (S a1248)) (joinSafe (S a1260) (S a1272)))) (joinSafe (joinSafe (joinSafe (S a1284) (S a1296)) (joinSafe (S a1308) (S a1320))) (joinSafe (joinSafe (S a1332) (S a1344)) (joinSafe (S a1356) (S a1368))))))))
end g10u2m4
abbrev g10u2l4 := g10u2m4.A
namespace g10u2m3
abbrev K := chunk g10u2h g10u2p3 g10u2p4 11 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p3 i n := chunkSafe g10u2l4 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0x9a04506cb0480124088045008201e8580720351d9d858d000c40169d80a4ec04b2676767676163c008400742c6389f0ec032015008858d81887933b7318801a001218e27c3400037d58d96cad4c0014ac4c0a616c00082614c0acad6c0dcc6c3e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 12 0x2f42cec0b993008a589602e9d8582d42b12f833b0254ec1627623800502b64c0a9052828413a0991604be0cec0953b0c812208dfb1b030448cf02142c1020114b03eb1f26800f204800ea00e40e236061e81b406903292c62e0614b931b4b1ac05d02c81540a200e4ecac5405b2c6cec22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a24 : K 24 12 0x8684272c10507618e0ec162363406cb610100d85837060d89a985414c1fa16c02703e40f50d81e236362183b40e901ca31dcc1c2760dd17c53003db5b06e81876036400e06a9d89f933b13425e26e636061680ba0d11308c19a0c9062bd85e00c105889827 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a36 : K 36 12 0xa480a280b09e7616228050413d0185010ea1cedcc2709c8087070135098825a04a424a20e060649c438ee10e21c24212047402320f04540d0deab1b03535b000a061306d4c22213031b935b5b1ee360606388007601cb5c1f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a48 : K 48 12 0x6061290dc86d4371cc06c42ce6a1c02296258035a0948e6160b0d4869434231033ae604f41990654410c89070c68312360618519e09e858604022764985f407005e4060d858581750b885b40c2d256e6060696e613cadcc2c8f016539b9958521610ae81958184f2b730b1542b20554151398585342c50 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a60 : K 60 12 0x2987c406b6363981e589603da398341e92982b5b030c481e126e61087944c0c0c3c2060696e6062d01dd0016061301d929832c04feded8374ec59731cf0c1a0ea81d103e138e61cd0e49585801c5006f42c161c110416e606641950b06f52c4c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a72 : K 72 12 0x1008056c00e958988a60b850044ab6088402b0014c12029ad80320874432e608542110835cc10486f43f24009881405c2d88040c8cb00d96c3fa06036b61f9130faa994c2201cc0d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a84 : K 84 12 0x32c0d80c4e2b606c462062a8ded89b44c4d2a61d2d8d89944c2a619000a60905312e86f6c4b2061f0530032c1d025501ba0f894424d06c2321909241b627c232190a61228db08c120847a08e423508c41622d1b2b5bdb0bdb734b3b0b2b800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a96 : K 96 12 0x2a114e82d8a641c029500f20b10b1b0318e7677267676963f32c00d65801a2d7034365b2b1488022361e8dad828d13530bc5b00c0144809c5e58a1428113e81710c04f2088db09d56c025 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a108 : K 108 12 0x20ced4c00280705daa61341749da982e500e1c85317085ba0e700de0d4c26363636061c82d902d50b441ce0b342502c90b14ec5822bd3b3b13e2d0ae4a6036b6b6e606210ad46d4c13031b03735b3b0a6818d80002b11568d8d840439b982c44d6c690203060aa413b9c98470a9429 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a120 : K 120 12 0xca40c7413d05c0c9464201bcb0d87f43986f44d6c6f0fc80e02110400c743faa65b2dad863218aad8c454c787373c31868c243200060a0b81ce3010e613005fa36b6e62f90702980ad6c0c2717a842a17d0bc437a1606365606e616e61193b0b2820c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a132 : K 132 12 0x1a480d172c02a00198a983a34119e86c19c8d8d88506370606623626a6200a60cd43606b6b7b639818a829819885b13e37b606cec53131b0353000a061b8a60cb5b035b03730311e0c6d4c13031b1bcb03035b3b73031c8001b53000a2632d0d000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a144 : K 144 12 0xe1422d17b6038102c1637d1bca98dd54c8816c2d80b8a61b8836d6c0021b68903690d943611ae85c981c98d95b985321726e6967616560010637060d89a986435929801adadb981884360639c1a88186400070029822298cb5b033b73030f60c0d546a2163634d1b0318e31c0c6dcd2cec2c98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a156 : K 156 12 0x1deb2c7725b0ed401020c6d4c076226a61c8014c11298eb47525b4986a531d2b6c69a160e846d4c063639d035b8b3b1b1b1ac732531cab2f6c72222d1382d81ce0361b031ce0d740c331b5b071a26138d8e240b0005 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a168 : K 168 12 0x1074a620c905482220688129620290042d4c118878a96590ff47f23f53b0bc1f8a587da3e90b078a3e51587c23dd1ec8f547a23cd1383c903b0f14148a6006b606e6061b0010636a600144c2f0a601adb98185a001ce0a06c2f9cb13e3606cec45cb0f0416 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a180 : K 180 12 0x120445510346ba56161208fa058d9584e47910346a206180d8e704c8ea010238a991b419ea61ba58160911a44652308fb462a45d22c88aa451089a33c40509e837a1f685858c54e50b94738892088a1d910487a08720b1d0435218842d24c405058898ae1f690a467862a0b0f484a42119e058045cc44 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a192 : K 192 12 0x100113648524d519ec9c9a24cd15eac9920642913132b2628180142c6c2608cf1fab1f0de8588a1f688324bd0583325c92d4678f54962160b10b17010644ad254a99294401284ac49d17ea61b81858215649911541b130d492a491246a5891248506d2c5c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a204 : K 204 12 0x4ed16c053094274810272a982b06a619e370636061e001ed04c00281e1b6b6a624501613846781905b5b5301e14c01adad87e40c3a6189ba07602619e39c6c2c26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a216 : K 216 12 0x1c2b6ca2a2888a61e1060a61e4e587020b18e31c0b03c8e106a600142c6c6c0c639d89c1b9a59d9d90432ca1a37d14240d4659414a0227e8343b07920b81be96c4f90530cc002d84f5530812f0d4c1809e2a6062aeaf0c0d4c28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a228 : K 228 12 0x1002c4a9a0e8a925b05c5452a0c5a994f4a724bc0c6ca6a8b298adc59d82062cb01b6b652d02216d6ca5204229801adadb98186c1b2d94940860c6d4c13031b03035b3b7303188a4233c10251d63e1eb6c38528c82500d6dcc0c22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a240 : K 240 12 0x530b60a95a45655313e400a160d958870b10e265734b3b0b28c0002865958401709814caba0cb2c02d960165b0ab20c0aaa5515ae1305b003c00c1a984c0c6c6c0c39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a252 : K 252 12 0x5b00c659960986580741a996740b818d8d81890db0cb02c004059901bd18e85c1965951644b6180b1a5898b532c2abf2c080cafa365792ba91631d5b8b3b0c0c599836d6cae204456d19e1810944384385f424 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a264 : K 264 12 0xb625ad732d4b0c6cae4e4e4c23ad8e632c16d6c0c3fa0de81894565034763618c8aa44f840406c0b13b1980fd58d96d4c05e471ab531e4836065a519e10885a984f21bd4b0589d9540032c02d960165b0b423fc23002003 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a276 : K 276 12 0x365b2bcb00d12b0ea0d4c509002858d8d8f046c6c0c6c6789c18e6960d10b2cb2cbb22995842828175b8b2eaed8a040e881724a0d6c2e8bd84e5b8bcb17340c502e200d86f2e4c1a989fa47102ef61bc27d0e881706281729c000b8a0790a40f8310639c26363636261e17042de836b6e626b62316e42dae18d95b9ad87370c59 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a288 : K 288 12 0x17c413701eb7c4badc379b15cbdae677c20007c2f12eb68fe13882460417a405e507c05dc1002f080b070083e088058185b00b0a6035b73030b053050d0bcb1c48d96c0cbbbb62891cc0c84 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a300 : K 300 12 0x998348f84000581c0c12160c1181029703460551e4610980417f41d132fc9af0801370384cbea49c2000938220049c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a312 : K 312 12 0x5814631062d30f13e0dd08c89c460418a58c153128cc16310861d131b037361e76363ddccac0cecac8a230208c08018641230a898998442a0581218c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a324 : K 324 12 0x46043d819c1501605898a704c0630380c6a160c806303c0581608f81c00f38244604018c0d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a336 : K 336 12 0x11f65ecbd53a3f2ee21118101904c7a7bc270b021bfa1b7f0b23e5dc3c230200ef0382c08047c0e0c726dc1a00160787bc07a9f8b0b53e5dc49 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a348 : K 348 12 0x3d8d91830019f413066058999e4151301ea7e2e8ccdb3621898999d41d0b338a199b52786a66966e3fccca1666119746ccb2860632a8d99441399340ccceccb2302032499158c2435e91d4fc5b379b0f1edce8c18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a360 : K 360 12 0x23e05918100b0240d1208812e070ff1fe931a14d0202749e29118114604198100b024bb0288c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a372 : K 372 12 0x798180c0a63c1b35881f08c1b8a062c0b9ab4bb8ca46041aa40279499a940cd4269d15c266990582c081af030ff8c69fcfba9a3f23e695158d2264932098c079f754e8fc8f9a3474230202c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a384 : K 384 12 0x6c11313c335e8640bc0b4d8120660601981817703400bc1065e059181047c0b31ce1803d0c51316166b92ee2f81ad411 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a396 : K 396 12 0x4c5382602c0b230226c08005e078cc097b7b63061ec5b80f079ec6c8c188336681f364898da5a1818d8d95b9959b14ecac9a2ec0a3cc8c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a408 : K 408 12 0x6604002c0d230204c3bc142ec0a0db81a9b024b3c0c1bf0308c087b630402c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a420 : K 420 12 0x136042e78343384998d87046041c166c150b0208c087b1b2306066048380820166fd4337c998646f5378fd859bb46cdd286063728d9b84dba6d936a999b44bb4d93f3ef1746e1c3a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a432 : K 432 12 0x4d8140bc0b230226c0838a9c450ccc6cec3a9b0204ce1a0aae78343384998d81880160405810460403bc0d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a444 : K 444 12 0x9b0208c0801ae0781ca42c192302006b81e07250660e4d81026721054f3028e3a0689899c641d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a456 : K 456 12 0x2c0d035c0e00f2af3796674655c420cc0a1d2453c1a03181a00b03474507411cf4e7273539890f1ae3481bf03c8c08131339683a0bc0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a468 : K 468 12 0x3b8e1c9cd84a3b6803a088793f2ae55ca39da4afd18f43b29d8423811c73d30eabc079572af27372675d2bf46580e8a1d6443c291d54e72d1c261d44e9acfc8c2e08e0ef0607390af83646040581006b81cf62629c1b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a480 : K 480 12 0x1f344e8c1d3e48dd183a7c5c31301e55e6cf6317462c1f040cc193de9d9ee50cf6a7b13d695f170f527a53d0c3f3cefd9db98d9e650c0c7951b3c88bca78d3c49e140cccf02567c83be82008e00f439b15499d19de45302ec0e03baf9918420e8a43c1b0021e4fcab95728f1657e8c5a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a492 : K 492 12 0x46040d702c3f482c180fca07fed0c7e1333ee8fb22be3391811760479918200ee061f566c15058127d123055ec6c8c18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a504 : K 504 12 0x85d042c89f42a86c8510830768214268188c849211508283d20e506a1606363656068057310e3616e613d002769670083141681a0a423856068250309e13c2784f410938062681d0340ca05502280d404818195818d8d84f09e3680510f268013843fe8e601dccff27627e4cee4c641ae058986704c03aa8e9206301e8617b7467f51ae389f44c78303f881dd43a8811b183702fb7467ed1ae4001fc0d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a516 : K 516 12 0xabab7b7b03f561bead1daf68e94b2b0de8e54b470a3751b28d54689b2022450c1b4669192118a8c11b931208bd45ca2d4448b98188e22c46c0c1f045682201bc1581b1152268a5c3114289d2b4b2b18044c88950891446911224910a88143e887943a887142c8874368f021a48593b13f11c3b10ca49c9a184ecec3e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a528 : K 528 12 0x25b4ad2d213d2ca158184f4b084f09e95d3b4ac9272a41b730488bd4aa898469514a6a52528a9417b124127a0481d9272835930b88bd49a89a4c4301d925a9293b058807110124a0482484ab048ea46407756915ab488d5a39521a909482a3441b034808cf23f46c2c8f941a8582c42cf3ab11ea8f12b4bab03e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a540 : K 540 12 0x12703933a9d506826744e889cd05e27244d0a5a7143309c100fa68426f40cf4dc84da8163781fab4b4d889ad4d495a581f134b4d28769a117e4f00d818267401d0d2d0c334cc932a4c8931a98911130a084d4beb9866260400ee697d933b4ac84f3628cc979097525c4734ae8595a5652c67 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a552 : K 552 12 0x13c2460a84f0827a44dc2d13ca4570ee13852e0709e144f15e13277412e0d29702d47918261370344d3b20a89702c049c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a564 : K 564 12 0x27d40b05c46048031820016e1dc1b02bc0e4f88c603d0ccc2bcda134522302018c0c13134f683a66040989704c02c0c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a576 : K 576 12 0xa090b70ee1200cc0d50282bc1a2302011c08e55e128a0108e0b70ee1904fe93f257c292302046048031820016e1dc1b02bc0e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a588 : K 588 12 0x119c0f0014623184228b405b8770a428a4a2533098045f0480af0397604a88540be646150a1d1432028543128442b8320b02540a50698c24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a600 : K 600 12 0x5b87706802c0c09867053cc080f60a353184a28d416e1dc2783f304063029a781602ce080078af8ba39b71e1d08c09 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a612 : K 612 12 0x3181401482c60e029045b87709c1dc0c23781a03181c02dc3b83446043da8f58c1d51ea1701e11a8e5ce8c1d018c0e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a624 : K 624 12 0x5f8ef32e65e2ce3d18bf16800c608802dc3b83823024524b182e2924a616309452e8b70ee12a9654aa528949a333311c5de068a491309a9142d0cc0a053c0e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a636 : K 636 12 0x9887c1728f4a355ee4617853a998300985389c7094e78161970350f81673ce782c029045bb9732e65d4ce3d1cd8c4003a9b41b14d271c1a00700e1dccbc5d1cda99452 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a648 : K 648 12 0x1ec6c8c187b73a30620d3a207d38a369686063656e656a8d033b2b54493e28d48c17bb023cfcc1018c0a131354283aa8153e9984400e2626a790a45d8161efcc8c1b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a660 : K 660 12 0x262bc1311605899df04c01c131355a8561562aad4309f5549daa9453118120ee06098af04c9b0288b0284c4cef836550aa750ca9913ea955489d9e446b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a672 : K 672 12 0x2870348c08136058989ab341d002f04002b241403b81a01c1314e102b1451082b042d03f81aa3d55eaae42701dc0e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a684 : K 684 12 0x2c0e0ae10cc1a014e0780ae07000b03c6301e8666add0af36228c603d0ccd6e3bcd880460404d8182b640f000bc120ad55688cc26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a696 : K 696 12 0x538242570160c0b0d0b0914e153d898a706c330284d60a29e108318184ae58082bf4af90af5578abb42c2c730ae92b940bc2a0016078003d0ccc5f215e6c33898029c0f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a708 : K 708 12 0x165ab290af918c07a1a199ac942bcd8f02c8449c1b0af558e97613858cac55e64617057a83306c07781e00ae08000b03c5888cc181181202c0b02c0a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a720 : K 720 12 0x9748eb7c4bc5cd878b4104dc07adf12e15d6e6c5759e8dd183a15d7faff12e21e6c3f052e07828f2305c59c937068b0102c18257005e0d801305e0d16020583059a82bf40b27e868666b310ae51c6f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a732 : K 732 12 0x5c0adf56f2b755b8adb56d2e7065b2836b6143032d746d6b20275aa8199859ea4604007a199ad4463a15e6c490169a09807a199ad8575a4cd88815d0c2bad8579b0e40003d0ccc63215e6d68a289181066040cc095febfccc438579b0f08c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a744 : K 744 12 0x1e6460801dc0da3020cc0802c0a5cc9182af636460c02ec0d5caae4407adfa35c2c5cd8aa00581c066062e3403ae250d70a5fc45 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a756 : K 756 12 0x2c0b17fa1983208c0b17f2460b80b02c03d0ccd6c2bafd66c445f88bed0ae1385f4805838be55f08bdd4304ebd92fe2a2f54bd12f34bc95e2af04bbd5dc85daaec42eb50c5d48275d2827142a5d097f413ae74bf8cc2d3123022ec08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a768 : K 768 12 0x1e8666b615e6c3388a5cc8c110740fe06b0340b15288446c60dc3fadb0240bcd8f8180a460dc3fad8579b31e2a1181046040cc09330201dc0c30042b83215c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a780 : K 780 12 0x62cd5b1540918a356c4dab624b1141b036208cf30f46c2cc390de85b0642cc4061a81832186230b41f614830941e18423075832160636067676372676769641998100ae0602c090660582615c15058eac1418c07a199adb0542e6c6a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a792 : K 792 12 0x5810130bb82c0031e58ea0d31c5ec67816150c6d1305c634bd82e31940f1b03786f44c2a63081a360db064ac27062e8981a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a804 : K 804 12 0x1303bc167b03ec60d81f42e03c210df562727361580b02cb60480c6073d85704c8c0803181a4604098989b1f425 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a816 : K 816 12 0x3d8d8af06c97cb3ab7a32cee3c4003e1bd9221186f7300c6d6b2193d8d91830f727360c41b1e40f8da5a1818d95b995b234ecad91256491181064281c262626c810948c0803e01c8c1e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a828 : K 828 12 0x2c08058e0780ef03ded8c10831932263636369606add3b1b1eee60676564786302c4d92a0a80bc0d02c0a05781a34f034059c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a840 : K 840 12 0xcc0c65082625c2223020160480f238ff1747361b029c0d7b1b230612f81756f466fd2f87e2629c1300f59e86a9e8d93a1f80785a1c5d19bf0dd2f85a5f56f466fc3c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a852 : K 852 12 0x25f02c8c0800ce0785810460416702c8c080c6058989b2941d330204c8f82602c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a864 : K 864 12 0x460432b47bb2a46c0c350b021edce8c182306f1747361fc3683230404c338262331e0de2e8e6c37130370506fc0c00670402c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a876 : K 876 12 0x16068cc0900bc0e230209b0284c4d96a0e82f02c00b03833816460432c47b8d9d85019c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a888 : K 888 12 0x1981a6728a78345808582c0ce12bf40e820593f33438b66ea0728e400cd966a815f20e7a3180f33438b668a079b22cb010582e15ea33064ccd14f0682bd4664b3158c34520819820cbd16e3bc46630220d972261bc6c0dcc6cadcc0cecac70 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a900 : K 900 12 0x6604814e071181066040160500f2390f1747361b029c0d7b1b230600f99ca666ac170c7496301ee7463898b736768179b2a8538161981444e29040c69fccd0d4d03cdb3a46b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a912 : K 912 12 0x6829ef0680b028d0115e0c99fa160b19f2160b19ea0702c0906303046048989b3c41d00581a0cc0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a924 : K 924 12 0x11812c6040b3818131368e83cd191b06c4c4da2a3606f6bbc0c0c67ab9818d9d93c230240630380d7038d110b058686b424661288c0907bc0e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a936 : K 936 12 0xd516305c0b02803181e0016081a9ad49198486a2b504661208c091a7ad3969a86969a62bb1151a5a26e0c92b80b05cd296928cc2434842c16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a948 : K 948 12 0x2c081181207781c06303576048c605002c0d058120c60661b5658c1d06aa8583218c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a960 : K 960 12 0x7b019c1900f031b0a6be85784e6bed182cd8135f4661235e46ba86b8858d6d35a5acae6d6101b031442c0813136ae83a05814011b18378ba302f36220980dc15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a972 : K 972 12 0x15eabb0646c88db83603bc0f0af5033070630280581601cd8d0b131b731b03731b0353ee6566656460016070019c110d8933061ec8c100cc0a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a984 : K 984 12 0x160484c33828f636460c0364560a31c98c078afcba36d49679b1ec00fbb43cba36d2cd886036e0804c338285808582c1670340afd0164fd77a1b684ce8ca38c66ce857c8c603d77a1b664ce8e6c6b2c0436542c26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a996 : K 996 12 0x4d238262609f82c0c606118102626db1074318162615c130160591810262786dad095861bf0588c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1008 : K 1008 12 0x2ffec97d18bf25e1e065e8bf06c1781600b27e8687174651c434d93f3ef1746e1c3a2302033243bc1c7b1ba30600fc9cd836261336e41f1313136da84a46c685e2e8e6c33 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1020 : K 1020 12 0x1bc247360de2e8e4788a05c0b0f60ddd3184a3248dd909b27e7dcfbc599d1b7546f1ba2cc921f0a03735b925ee46188a3505b87709c5ffdfd92fa317e1c8cc121f06c2fccbc5d1b7145f87e330471c1b6e080ef9b73ee7d4ce3d1b6f462 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1032 : K 1032 12 0x1460400bc0d0430300160691810197adf91de143d86704c95c1ba2364599a58e87550583743286c5d1b7d4a394f364fcfbc5d1c970e42c65e60c9be2ded6f48373458a87511181706e5058ba36f2a672ac2c641fc1c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1044 : K 1044 12 0xcc0d38b4012e25c2a38a4c383638943c96d099ba86432cc4ed27109c3a03c96212baec1770c87b6f4b857cc8c4207fe4fc5842f6362bc1b7088d897080e0d704b814ec002a58076cc99a236968606b25933b3ae9d89f7309ee01033b3b2b4282c0805a1c5d1b7f4a387200bc0f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1056 : K 1056 12 0x3985cbae5909df63dfed0dcaa18b944ec7bb937edc92722b905c7ae3971a908160402fefec97d19470dc0cc0c23020005e0880b02dc63160a85d81803ce2bc1b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1068 : K 1068 12 0x7dabec5f5a13836fa905df4a7d0be75f33f67ca8f3d7c8be35f1201916fb3cf46c1f0f7031f0a11be05efaf797ba868f710b7b6bda7ec0deca8606f617aebd640deaa66f512b5e9a7a4bd15e823cf5e7279a8be3cc5e5a794bc94790bc745378c9e2af117469e1af09fb3b0b3c15e02efd1b2b3be5deaef13bb436ee97729c25cca369691bb85dbbf6ed976abb45d9aec9762bb05d7aeb93ad4a5758bab5d52ea5750ba75d32e95fb748ba35d12e85654ba05cfae79548b9d5ce2e6d734b99526 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1080 : K 1080 12 0x410607a0d1fc27a499a073035fb11d03140b5d3c0a5d3c09604301d80c8e7015800c045c9a1a4035009802fdc0043d1b7fe82a7fcbfd5fe23e546c0c477f687f48d8185a1f2afe503094fe17eebf65f6361c8fd51b05dfa3f6fcd7e4bf15f827debee46c6c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1092 : K 1092 12 0x43961c3f60686ec3661230d536a8d843450cd43250c537cc2452c5b860c2f617303d0d216b0b1fb856c2a614b0a184ec26509520f09120e508f7846a1c22610a67511e10236060e9ff27f0c1f42941e5075838c1b60d221c1960c305d82c8d9e44493fe4fa13b04b055828c134ec0c373e84f49824c11436 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1104 : K 1104 12 0x1125030541b0290c087e0c487ed0e23a861fc46622b04109e222878c43414c42620a79109c8788d82e168710187e998dc3e44787a8182a21e30ed1b742b874ba741a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1116 : K 1116 12 0x20e0591810f636460c0d781822720841918201ef034041c10035e07c4d40d3389882b12d89499d427 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1128 : K 1128 12 0x13230402e2928636e9d331b1086604809703c228a08831818262714107402c0c03303004c4b82e460444f66c15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1140 : K 1140 12 0x660406605118187cc5f41522f31750345c62da4bcec4d1691b0345962cf23168a6c5862ba031b3b38c8c088ac8582a8aa91f0651512ee0c81605009703c114d0488c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1152 : K 1152 12 0x2627460c24146d0dcc6e34319d0588a8230251992b45151390ac3c176058f32304cfa22627871950c84644cc18463631336118bf02c0cc0c46140e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1164 : K 1164 12 0x1e4717473663c3609c6b41623020cc0846a42b8331a59b0542c080330308c08046058d702c4c8c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1176 : K 1176 12 0x2c70311b137e0c8166fc151313a30604c53826016063785ec8d8e2e8e6df822537866c1502e058c60507f02c005c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1188 : K 1188 12 0x46e638b7611a38a8e0f9918591b90ef0642c080b0204e37a0add81036e0646e636b3611003c0d2cf0302c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1200 : K 1200 12 0x26c088ea899183a2646084d8111d18e6a19d998d9d88446042ec09238be6460f86605058111c90b0548c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1212 : K 1212 12 0x19248f6864119a47438b66f371e91bc8c08087c0e017b9183336047981005c0b230204c8c108f28989d184b1e1c39b0763ba3686e6371d98ce82c4ac5c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1224 : K 1224 12 0x5815061f90870be85c4604458111f98fa80144c6c0dcc438d8f7732b033b2b2348c0823021ec630481e60681f003ba88e8c1b95862e3e205e6c7103ec609d1a7f4357e41e6c39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1236 : K 1236 12 0x20e3fe55a872a9952a54329d4a6652a3dca4651a0d4a25285940a4fa93c923d04f27504e3b0938a4da48f46e4c3d00f724d293297ea1dc9864bb25909e4aa1725120f24d03924a181c91648209cce4d742508ff247b2390270cc7fa578ff6348d413923114a45b22994f22520e3fd22190ec8652159089161bfa8676104836413205900c7f441 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1248 : K 1248 12 0x4b252853b04b309035285013cc147f866066980cbf52f90d52f54bc47fcb797687f2e920f2e520f2e10f65ba3fc83cb665ab2d11281b96682e964cb1483a58293ca4da95e8d8063812796305c9368d81cae42c256a364ac426 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1260 : K 1260 12 0x8730905668a09c189a0ccf56b21384ce45fa8d850168733504e573310f413ccb58ccf216cca664a76111bfa1983027c6c0c1b4b244306132110e63a8616cc6662b3119868dad6449 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1272 : K 1272 12 0x26d21736543788cd84ec4c2302019816a30250c081981335d33ccd64274ce50c0b818104ce46e6aa12218112a520e3fe6a29a6a1cd250c5b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1284 : K 1284 12 0x2733395034e4671b38973134e15ae33814df66f236033dad462d6b3169b8cdd41380c6ced211ae058160505810460402c090cc0a09b882336044db48c1513230426c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1296 : K 1296 12 0x176058f32304d73226273a90a84e94cc18518122fc0bbb020bb0280cc0c00b03001c4c4e7421489cea18b514cc413841 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1308 : K 1308 12 0x13bd0ae0c85810330248c0804605899182027360831246d0c37cee437b3b513eec080bb0300f32305827629d687b00c34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1320 : K 1320 12 0x8d8e2e8e54b361ad18101fc0b017033cc0818c0a09e087f070005c1031e05879c0d23020cc08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1332 : K 1332 12 0x19816160405810269e282d76040db819460402c09079c0e1314e098058182619c13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1344 : K 1344 12 0xf30208c0813230404c8c109ee89d183b3d99eacd8453d19e6a1b9cee437a073c91648c080ff0308c082ec0a3cc8c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1356 : K 1356 12 0x3df99183800e2bc177b1b15e0d8038073be115055ccef8405328bfa08a1d0368123628280b40147a5baa4bc2e7fa01d93a373f943032d14ef276791346cfd67e33ed031b1b43ded8c1000dd1672818d0ba1a9d1cfa42e6c6e238b42eebd93cd8729f280373411b1a1753a39f08179b1c401fc10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1368 : K 1368 12 0x8c0802703285a41db8a16266d28d81969215c6d6b209dbb999d94e4604113aec152273fe33080ffcd82615e0603302c35e77c1850a5425a109d9b7a2fcce908634ad07541911a2ec0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1380 : K 1380 12 0x76060952954a19dcd1e549d0de85818d8d9581d1d46c2c279a84ed2cc5a4cd254ae922f6560748d03031900c4e912074858ecd2068fb47903032b031b1b09e13c6e8eb27471358a36919da2282c42cac0c6c0cee4cee4cecd3a769652d1a68ca574617b2b4ba2e81a581d1640c810313a2a81d14679344da24d1140c0cacac6c0cae88277267743d34033028287208dd8106604286a50c4c3858013841 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1392 : K 1392 12 0x53c69db4e90a4a72a0f069dbd3865fd37430a6c80781d80da6ad3269a34a90d299a374c97b0a81cc0c14298a060bd3052e97a274b92b4b11e96a0a5883f4ad76e01e9523de4dcdcc53 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1404 : K 1404 12 0x21e05d4f40af839539036a6a06d2e6a62363696861d0e60554b6a52e60750d2b646899525a90b995c995aa24471cc0ea1b51d2b0d2a32c9c0c0c0c0ea2a569613ea229750d24e46d426a0a060606075012b4ba7ed3e52e4c8791853d40f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1416 : K 1416 12 0x1181116041dc70dcc8c25aa2c18dd184a17606079918298643c131a381a33f23054aa0aaf0693f87705857c0c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1428 : K 1428 12 0x46059181116042cf70c6c8c25230202a9ac60c80581829703451e460a954926e0d009382049c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1440 : K 1440 12 0x1702cfa218f06860287f0688c082302002c0c59e9dc48c1bc5d2e68e6c528b02063028d3c0c01670408c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1452 : K 1452 12 0x8c08019c0e5cc81fc1a3e8805c1a0de1be0c7bbaf2388178330e35ad5940bd5840b93af663c13606bcc1660681f00f46159732aae83800b81d5590de01eaaa01c039da7c31f137940ba1b0255827ed02f55135680730e1fc0ba0531c0b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1464 : K 1464 12 0x2c080b020198162fc0b0071313ab685218c0b016058bb02c8c0883830028986f0de369606363ddcc0cecac86156904003a7d3066fa8589b6a46dcd9dae6367606c151fd46cacd72e63dcccece4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1476 : K 1476 2 0x2ec0a0cc0a = true := by decide +kernel
theorem A : ∀ i t, g10u2p3 i = some t → ¬Fits t := LiteralBank.after (joinSafe (joinSafe (joinSafe (joinSafe (joinSafe (joinSafe (S a0) (joinSafe (S a12) (S a24))) (joinSafe (joinSafe (S a36) (S a48)) (joinSafe (S a60) (S a72)))) (joinSafe (joinSafe (joinSafe (S a84) (S a96)) (joinSafe (S a108) (S a120))) (joinSafe (joinSafe (S a132) (S a144)) (joinSafe (S a156) (S a168))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a180) (S a192)) (joinSafe (S a204) (S a216))) (joinSafe (joinSafe (S a228) (S a240)) (joinSafe (S a252) (S a264)))) (joinSafe (joinSafe (joinSafe (S a276) (S a288)) (joinSafe (S a300) (S a312))) (joinSafe (joinSafe (S a324) (S a336)) (joinSafe (S a348) (S a360)))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a372) (joinSafe (S a384) (S a396))) (joinSafe (joinSafe (S a408) (S a420)) (joinSafe (S a432) (S a444)))) (joinSafe (joinSafe (joinSafe (S a456) (S a468)) (joinSafe (S a480) (S a492))) (joinSafe (joinSafe (S a504) (S a516)) (joinSafe (S a528) (S a540))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a552) (S a564)) (joinSafe (S a576) (S a588))) (joinSafe (joinSafe (S a600) (S a612)) (joinSafe (S a624) (S a636)))) (joinSafe (joinSafe (joinSafe (S a648) (S a660)) (joinSafe (S a672) (S a684))) (joinSafe (joinSafe (S a696) (S a708)) (joinSafe (S a720) (S a732))))))) (joinSafe (joinSafe (joinSafe (joinSafe (joinSafe (S a744) (joinSafe (S a756) (S a768))) (joinSafe (joinSafe (S a780) (S a792)) (joinSafe (S a804) (S a816)))) (joinSafe (joinSafe (joinSafe (S a828) (S a840)) (joinSafe (S a852) (S a864))) (joinSafe (joinSafe (S a876) (S a888)) (joinSafe (S a900) (S a912))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a924) (S a936)) (joinSafe (S a948) (S a960))) (joinSafe (joinSafe (S a972) (S a984)) (joinSafe (S a996) (S a1008)))) (joinSafe (joinSafe (joinSafe (S a1020) (S a1032)) (joinSafe (S a1044) (S a1056))) (joinSafe (joinSafe (S a1068) (S a1080)) (joinSafe (S a1092) (S a1104)))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a1116) (joinSafe (S a1128) (S a1140))) (joinSafe (joinSafe (S a1152) (S a1164)) (joinSafe (S a1176) (S a1188)))) (joinSafe (joinSafe (joinSafe (S a1200) (S a1212)) (joinSafe (S a1224) (S a1236))) (joinSafe (joinSafe (S a1248) (S a1260)) (joinSafe (S a1272) (S a1284))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a1296) (S a1308)) (joinSafe (S a1320) (S a1332))) (joinSafe (joinSafe (S a1344) (S a1356)) (joinSafe (S a1368) (S a1380)))) (joinSafe (joinSafe (joinSafe (S a1392) (S a1404)) (joinSafe (S a1416) (S a1428))) (joinSafe (joinSafe (S a1440) (S a1452)) (joinSafe (S a1464) (S a1476))))))))
end g10u2m3
abbrev g10u2l3 := g10u2m3.A
namespace g10u2m2
abbrev K := chunk g10u2h g10u2p2 g10u2p3 11 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p2 i n := chunkSafe g10u2l3 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0x219d35334c42a5617f4f4dac1f88f5b5bb307fc7d60fdac2cc3042220d104840a2010fe83f21f505b587c43da0bb30b282e43d21e53700f0d9a99c61ddb30ec9dd98e707578daecc3a245cd38737aecc393c61c5b30e0f5d9d9d985a5606f4372361b506c64dadaf2c35a23ecc2cbd7661a95b2c41a50d0d9a9819d0cc8654eecf2c191e36b22e69d6cd3d9f19a78bebb35bebebebb3b3b300ad9f185a860c6862516185530c085f417905d42e20b0bf96d616d0b485b5c5c585976f6c2c2b6b7b615d0ac85542dac2d5b02a28b0a6a985241450a084f427213504c425a1290495af2c1f845c243c611d07ed716b717b61195b5b08a84441f8434213661056834c2020fd07c83d41e20ed07483941c20dd06c83542c4783444783374c8b83248ba1e98588f06282e443830417a0b90b10e0b505882b415201505285bbe0a16b5304e8d80dadadadac132d617f4f4e2c47adadf5d9b598c0256cd4c0488234ec112085b3cb02040fa45f8dacd3add99a78bb3ebb3db03cf5d981d6cecc0e29c01b40d2065eb03081740b2055028813409204502085f580f407203501880b4052860250bb30108c7b300ef58c7eb0b18f66019b300a80442dc1001b66a60024eceecf2c005d36b22e69d6eccd3c5f5d9ed8005afacda = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 12 0x358e546e2fae2f6c6f6c3911c685e4713c63850b3b0b1c08df54c6f2a63753d06e31607e2d4c36d1b48d940f8d862f2c35d06b3c6d63551a8a2c69ab717b634953530d1434104a467a33919a8226cd781988cb46523251908b554c63a31918a8c4461a3091828c045fa2f917a8bc50c5da162e919e2e51708b745b22d50b531688b345920d9162858b0408a2bd0b7c1ac6c6dae2c5723766762b5536b530e636d6a6d62b101b5b5bef0beb7d7a62ade3eb0bed61656358d8d8e70aa40f4c3e22a56b6be3431ec543a6a629d698a6452a5617f4f4f2d1b8a4451a0fc47adade985f8b6bd3144ed850a0ff8faf4f8d0c1fb585abe28113e84f213a89c54c26d0585f6b8b5b0f8ad89a6cc16dd313289842dac2f2cff12ef1a99c62591b07fc6d6addac1fadedf18df8b6be3cb718955ac2f8f8d0f4f4c2d0e1288d8da9893449216d6d716d6d7b62450b6b5f189042fb585b5b5e59c23df8d4c47a08e446a37c62316b1bf17c645f8dac6fbe76b5b8bdb6be3cb1af8c45a87c62294a444a3636a6036b6b8b6b1108875aecdadadaf2c98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a24 : K 24 12 0x9e24ed27489ca4e113749b2064d5058590a4d104b246a59986c266932498a26092f44b925a9592c495a964a92529d89712e6004a124e824c8495248c992352c2c6d1b835324492f036b0be17dae2dadac73e992178c8bb5f1a185f6b0b3706dae2e0c6f2c90227923e8d8df191e44c6c2c941b8b83cb23a91c48db063dc8d30605c7a2329185ac8ba036b6b6b6b22c85f5bebd311e455228f188feb226818d859dad636224911440a4411b16a90f4872435204431216c5a990a55f8ff21285a2c8439641d699065ac82a41120682c812b7a717164052008ff76c7f20b0ccf58fd42520d90b6b0b689ac4f316d716b62055bb30bc8fc47da3e90b1b0b1f28f847baa66687b23d58b530f4479a4bc2e2f2c3c9e36b1e28f042d163bd5bdbe38b8b1dc8ed47623ad06647523a51d08e74161639904481142f4c2dad = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a36 : K 36 12 0x160401e1819394afa5790b0b13d2cac2966612959304aea965712b69d95a4aca6bc8f8f804995445610aba2ac9554aa254d0b0b1f42a485450326a9504bb128a7a0653929a81a5a58181a595a58dc9b5a191e531c3c329694a40c9aba6162e02929484a3a4995a594642c5928a82888a1a27d2ca122594140ca0203034b27ec99595a592a4ee4dac9f24d13d402c19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a48 : K 48 12 0xcaa0ca264d19246620c18d99146cc8236063663d1be331c8e831a98c4c5a62918940c0cc427661d3b93eb05e4c01864c2a161318440388f47e171834c1213c8b8587025e19816ec2730097f4bf207cbebe6462797c412c0cacac7b97b44902f497944e517844c12ee8bb22eab1b19025d12e68b925c51704b7a965b9194b6a5b12d696a45a503032d096740cb325952c896352cae2589932c29604ec = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a60 : K 60 12 0x1ad4d626ad1b033549a946a11b34e9a64d2a471a44178300626066294b3469d9a24d0a68105e0bc7f19f4cf26750c923607762792c6711b4b430bc3249982f070636768614033682c198343040cd2366653308d81b9f1a18ae05e0619744c4ccb206069656760606d60bc75 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a72 : K 72 12 0x1c640e2a38882c370e1a07091c152648d9333150e0226e63606861a8cfa6fd13bb0ac6f937abdf99186633e86f131498c333769ba4dca6e136aa59b745600e66099b660cec6cdaa766d111c016068d9a3648073629b042e6c5135ec19d9ae42a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a84 : K 84 12 0x3ca8987913185e3a0c99394f1a7891988c4989c980b0947853c084f3be9de4279dd47713b69da4eca76121e35cb055843050eba06275675903032b2b1b936b431c807551c442c283a889898e9a964d56b0b140074903031c14e8b762283a08e7a1ce47353989263889354705125466664d00e5b26072624a858807293929c84e3a5606765726967727660bc87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a96 : K 96 12 0x8f908f523c51da8e945c998b48e523851ba8d946aa3440cacac0cc3a4ad3b4b4b11e665a08cd1192768c54609da2f5173267625cef910068b545881a2b51528a545081819595a274ac95b26769625cef99c2264b344ad9a24511a9dd1127766885b3440a1a774322e87debb3b334e1766879b343aa1c5fba1b7aececc03ab221a50ca861eb42ea1650aa851426a12508a84141e9d85f5a0e506a831416a0a504a868214322e176681d40cd9f590f40ad985a046cd01a809402a004ffbd617661a93fcc381fd40c0c4b430c4fe2267ed3a0dd86e7e97b3f29f87cc8c3f0fbb567d9933ea813e13cfa22f9f34f927c53e09ef4f7206067b53d8819e54e4a7ad2b3d49624f4b2677d3d09e74f32890189a59395ec6c2c3d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a108 : K 108 12 0x26c46c9ad1b1b4c2a189213524d28584c9a11b4ce8da6646d2c6d32bc6863604c8931b7613018989a6240c0cacad30a06065606d77641098125f4ed2f279c5789006269754b8a5b52d206065656965033ce2bc8f12c2257495925549514a68949331b09454a0a4f449ca4d526292d24a524a8fd3333258490923b2691948ac9f5cd8ae244476768fdb30b0f521a1212482a4051fa27c2c58 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a120 : K 120 12 0x2a04ed4fa53ca9d46d4e2a6d1889c51b46ca9a4cc382994ed4c252ea964ed4aa36a295288ea00b0360c6c0c6d49a369636a49e35228ce13020a41318540351ea8e44d2eb26a3528c545a8d95149a2544aa2150ea8653faa15508a7b58d8d07141a0b70ee13a82540aa01934fea7e53ea9f14f68b70ee43027a49e52546ec354f093ba9d92754ac4e8a734ac6d392863f938a9c14dea6e49b525446caccc69 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a132 : K 132 12 0x161a0b090cc28582ac04afd2be55ea578abb4ec4d533332100ae90356ca5ab957622ab8415ba56ad94b0cc4556a8568ab34ac9aaac9562858c22b042af5572ab52ac4155a8e925292b4179142aa4552aa8553a06360726772696767696764a9b305e58153202c19152a0636a91430d09c51b13bb09951aa89542bda6052ebe6462c818c0d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a144 : K 144 12 0x15abf5862c2d5d870c29612b08583af32311583260ab044c0d604b014c015feafe45faafc4bed2e557d2be52da5572be15eeaf650c5eaaf4579abc95e2af0577a0606bb95daaec406b912c8aeb4ad6caaa15d4ae95742b9d460660481abf4ec9ca5cc9999890172ab915be96f25c6ae24b852e056fac6c64615ade56eab711987056b6d5b4ad956c2964b95aead64b5512e15c8f16a22d35692b45139568259e8b3912e566ab31596aca564a16166780b2158e89621868b1903c358a8195ac440c0cacac6cadad0c87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a156 : K 156 12 0x2b646997a16178472b65c95b2d40f958d8dc9b2c74d0c7d031313656818195958d81b5dd8ca056060616120654994a661361b2874c2b85187a6660c327432642c25192ac9164699120606360726767697d61643b2174d902c7d2bd36bd307fa7a7a60fc2c4783f062f1f5d98df32dad8f2c756b638b1b58d2c65630b1758b23616d6d7a7a7c6c55e3436b0bd362892710f67d7c616c3ecd89a45c3caddecd893a616ce8c45620b0f40d872c3510c55 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a168 : K 168 12 0xe6d1d098d210290b475a32d150b0b1dc4c0da220303030303676ab264cacacee4dada1a4e8473425a0ad0167eb3e4acac0d58a572696772623c179602626cf56788181b3b52c0d9d2d679c772b132ec1a672bd9e646138c60501f2b00f95b3359c2211981186560656cdd1b1b9366ce9b35467668b182a062606a356669a35992c8d662e1b3058d8c8b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a180 : K 180 12 0x6b59e09b605afa16161535e435d4d7106da9a662500b02dada062603036b495b53530b26d619c786b29ac2d5d6acb555aa2065606d4d6a49da588f33291edec0629c246a289b5040da7a06d350369cb414acb12e629c53942062697863616180981b4d5ec4d2c4da62f636b1c656968989834a4c61b81e1b4941484cc35 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a192 : K 192 12 0x6e081ab64acbb0e2ec086c0f99183a0d89b1834dbd6dc8da5b6d43706dab2660fb6c5b5a3636d956d48881b0202c1b836d28d818da58db6878d0c5a6ce8670600db2226d9903134b6acb654d12d916c68670ce4c86c4b6142c25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a204 : K 204 12 0x726b925c8ae41930303939313e13d2d2fac2c94ab03e71e959c7229c4271a89b8c5c5a06e290371081b894b2256dc97314e29cae0357e9de1b99986a2656e2103f8696e1d03ee653c631c32e152bf41c221c1ae0963631a0af0cac3308803702b0c700b7f5bf21beadf16f6b7a42c2c9013036f2bd8181a595958dc9b5b7847206ee8660d8dd9ab375417860dd16e6b725b8a0636063726967697660bc87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a216 : K 216 12 0xde0a26d990374ca59a34f0d784b915e0af016363298efd04700ace55722bbe5deaef10b0b1e9dda774bb9427baf5cfba62bc6077084f2b4bd3a30e023bb75db2ed575ea588f3316823bb45d9aec973e95a588f0b1881d8aec175ebae419886eb57589d5aea909eea54b7508e5d3333205d3a06e990181ba54acc3ae91936b7468fee890e85740b9f4e790e5d2b93058dce7539c5cdae6973295a5b985cbae5911e16460e55728a592c2c35 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a228 : K 228 12 0x6afd030f79330d47babdc4267b684ded27b287b09ebaf597aabd442c2cac08e56f4d7a4959581a5a5958195046d2f4de8a4b83d043306c079e9e7206030303388e3cd4f311b79681b3a46c0d2caced2b94e8a7606369619c33984eed08e11e4c8c33776856e9918c2e7949e4af214b78e9e322b4b78a8d211c330570de2256063727a6862284739558c21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a240 : K 240 12 0x26565656fd11b4b937e6b5a18c426c60801bf044db3206a357e4e1bf144df82c6c64301e1bef4cc2500c4c3ee42c2a0fb519832fb17d6e1bea5f4afa1032b0330e9d95e99991c3e75f32267ca81818d81c99d95f5858f4f9113ab7c6818181be140c0cacac6dcdac5392496afd7c4898ddd8742606f857b137b7c089bd8d9b71940c4eadefa18c30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a252 : K 252 12 0x838c1b60d32607015938029eca0607270656feacf427c99dd4ac4f95c184ec27c99df7ae0ba961ee25a281613082ce1882aa0a234882f13c23c134b22fe52b032b8249574ee4c4782f22a08ae052d1608281ec0e42c2c60206a68e899ebb0316fa902d68ec064f77776479b230197b40a604b0214076033e6463b40544cf5d2cb60224036012c63127f53db0054005ffa7fcbfd5fe2fed7f48b71de4d0fe51544ac2fe16fa965a3f74aa21fb2fd5333326dec6c8c187b18c12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a264 : K 264 12 0x23da8f4c7963c24b47763b31d50b1ba3a31cd1b8e485e25a38b1c18de9987411d1b98da9a34aeb1b1032b2b038d6c6a4ed2d2c47999651a58d0c6740e333195464631a6be8c7703138c481c614b1a5758c0818195958195c5f64ced2cd7d19831798bafd85c5c42e2db1698b2c5850e2ba86168acc5562a21714d8a4c51628313d89cc4d6262166712d33556253125890c476233115888c436213105fb88085c3f61f30f5878c3b5b530e9872a1c3850e1ba170d986aa9461a30cd0b864c314da30c185ec2e616b0b185685c2a4ce14b10a14226427484ca18790950381ab4840c0cacac6dcdad0c6f3dc6122e050b0b0e108d00e21129ed7b4a10a840b80568277920fb0793c0c1d4bc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a276 : K 276 12 0x948ca365129428587c363728143094bb02a4fa262727903034b2b6ca81819581b5dd90f275938c9b7cc8c3769e89b6664d32659308181a595c9740fcc8c8e2b0ac6e4b2c650d24aa928c936493245490523d91ca3baab92a851c58d6999997e91ac9a3ba16160dc8c5cc6e45b2290fd225471644214a43b21990aa8d642320d9048181c8152018fec6b5453271f98fac7c4dd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a288 : K 288 12 0x984a60be646164c065fa06972f997a8dc8565e233254a92898c25976cba65ca772e136ac6d65ba31a4a28f4cb64cc314a451e94b565a32cd0b1312c94b165832bd95ccad42e6c604ac52ad0b0b0b00c6e5528612a54b2a194e92411b03bb13e532258ae52a369686228920b724accc2d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a300 : K 300 12 0xcc0a132d856db3490c268b341039928181a5add4ad2cad6ca3726d733d27a672660a80715b4aea0bc3199abf74b12fe51b031b934b3b3b4b3b2b8d982f2702c08998e198601fbb0d1e0a07d32d9949e6462293255be96f213214c74e0d5becc6662b311636326e4e61a3727d430c92a54a46ec24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a312 : K 312 12 0x15d2240fd2169021d051f68f2a3a97d347111d46da34d19546b461a2ed1640745503a28d136892666ae54c3b445935cad10687a828a1ca86a49a852725930b14e862a16a853425a108589741da0cd05682340d10505524c2c2028131b5344d0168020607272613d2d2fac2c8e9fe9071ff3f90b9fa85a7e33ed9f4cf967c2873dd430b4f667ab3d10b9e68279e48279e2cf04cc2d3e9decee676b3b19d6cea674a41c7fcb7674339d9cc85ce5672338d78ace25b6b3859c0a1cdf50e6f216ce19baa9b66e336d0b9b4cd94dbb3619ae8279accd54ce6a21709e189a6a184186073317f08195b4940c0cacac6dcdad0c87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a324 : K 324 12 0x2a0b50153f42c3553e54f5a1885858720195d3c50c2753b69d34e553854950ad47d0350d6eeec82292a660b95a182051f69bb761253644c4e9aa060696574d103032b6bbb1fe99b4c9a62d3054bdf323149c5226d99a5cd2d6962060696574ad03f323238a1ab4140e952061620d2954a1a4ea932a4aa92348d50a4cccc7d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a336 : K 336 12 0xab0d57531d808bfb4b130154f8c015a523607559aaa970a7913b3ca9764de297551aa6d526a8a9a0bca0b05ea82262753d7068f77624bf05eea73535a989e646270189f2ba6ca1860a769760c2a5a7991841529a92d4852ea3a57465a8cd4546b53b54a13184aa509511a869986550957f461050c4cccc1d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a348 : K 348 12 0xb26d9252cad2ec8a3dc6ec828de6c7258f6c73215344c98f02060763593933b2b09fd6165195d8c6c5a7a53c0d8a6c4b6214bb0e958d84f09f263761921f36675856c22d632503e3216b6b6bb06b58df430bed7c617a623ec13605e311fd7601afe83fafc85feb07f5f507ead35d7c6bdad75e9af28bfa8ad7865e35ddaec90e6baad6d7a75d1e3ae6f1a1d7250dac2f4eb8b67d7c6175c1b32f6d6f6b735b5ad8b585d9d6b6b535a5d30b7ceadffab4286148981d50600356060656563606d686395675c2a5d848accab2a61c15910e6b1b3212c8cc95ff27be9581ae3571256b91378a5d626b0a5e9c2a2f2ab0266661d2afaabcd5d4ff14fe9c2215712eeaadaab4d59499 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a360 : K 360 12 0xcc0a00581a06262769903032b2b1b03036bbb1b6d2b691036b230c80c4db3368db44da140c0cacac6c0cf39190e01958566612018180616115a04167d3309c2b3304acf36754b034bb38897a314acdb465346d9a56db665032b030330e9d95ada74ccca82bb30d97575ab6db2cd9540c0caeca296b6913e0625e8cb6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a372 : K 372 12 0xb6ec0b4b13035036988d81c975a6a6168ddb64dfa9619c33982f6f7539b4abf059cb6d5542db446ed9a40047612db25ee0fcc3db6281f08f6c108ea9acca699af05812b0859cb6bd3f297d4deb6b993b5a9da26c25b5881f00e1fc437bb56c0764ead91307550b6a937ada94c798f2504dec2381f7b8302e20976051e6460916a16305ed3b01e2c204fe1dc16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a384 : K 384 12 0xc4563058c450cc1805c56e221613ae1af6b848585868f60b0440d46a27705b80818195b0e6dfa06d629c84a6c9a370edf36f5032b0361c9d95e99990309d02c1793e9a26de36ed0181c981a5959170b1e04c4c0ea82f6f6060606f852b2b1b936bb7491e11d53dc32c8ccc6062f812b4b70e9581a5b8852d862576e53f69814dfb2623edc2840984db3a2619c31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a396 : K 396 3 0x2ec0a1b23041ee0eec18 = true := by decide +kernel
theorem A : ∀ i t, g10u2p2 i = some t → ¬Fits t := LiteralBank.after (joinSafe (joinSafe (joinSafe (joinSafe (joinSafe (S a0) (S a12)) (joinSafe (S a24) (S a36))) (joinSafe (joinSafe (S a48) (S a60)) (joinSafe (S a72) (S a84)))) (joinSafe (joinSafe (joinSafe (S a96) (S a108)) (joinSafe (S a120) (S a132))) (joinSafe (joinSafe (S a144) (S a156)) (joinSafe (S a168) (joinSafe (S a180) (S a192)))))) (joinSafe (joinSafe (joinSafe (joinSafe (S a204) (S a216)) (joinSafe (S a228) (S a240))) (joinSafe (joinSafe (S a252) (S a264)) (joinSafe (S a276) (S a288)))) (joinSafe (joinSafe (joinSafe (S a300) (S a312)) (joinSafe (S a324) (S a336))) (joinSafe (joinSafe (S a348) (S a360)) (joinSafe (S a372) (joinSafe (S a384) (S a396)))))))
end g10u2m2
abbrev g10u2l2 := g10u2m2.A
namespace g10u2m1
abbrev K := chunk g10u2h g10u2p1 g10u2p2 9 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p1 i n := chunkSafe g10u2l2 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0x5f79a06f240de2bc177aee41fbb57628e5d6ba90be586eeecc507e96e941fba173ae646fb95722e35c483f07ee146fb816fa37dbcb756e237d4c83f6dada53bb65d31f2d85aea1a1aead65aa95b512b69ad25a2b411becf59ca3966acc41f8a165a66666835b2964ad6c858eb1962ac478d86b0960ad6d7a7a6c057eaf9d35eabc78ceab5aed11fc63e447ae9434353d72ae1035ba06b656aad159a17d6485f2c237d6283f14217d6083f0b0b3981fabd5720fd5aab155a37d54aa5542a741f83f1be37c6fa9907ea5548a8d512a17ad40e98e9eb4fa9e53aaae9c536a694ca9852ea594aa94526a4948a9051ea3946a8c516a2944a884469999a048750ca15eb42283504a05403667f4fc9f53e27b7acf49e53c2774ecd99d53a2734e49c5b33826f7acdc9b5363663a4d69a934a684ce9996e4ca99131a624c2c99812fa5e4ba9712da5a4b29612ba564aaf595129a234a48585a0e514a093deb2724d49892d2524949091d232457ac8890d212414808fd1f23d478d98edb3ebb31d3d6394708dd1b20bc17b0437c6a8d119a324628c117a2e45a8b115a9dc54a7714a37c508df13a2644a89111a224428810b0b4e43e8790ea1c62c36a98690ca1842e8590aa1442c26c5849cb08a1041e83906a860c42c16c58295b04b160876c0e81902a044068580900a0042dc8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 10 0x31ce35c638b714e25c4217c1fe1d0befb42fe1907ee541fe156b61b84706a1a19fe078244de4a5e05c36a3806fe89addbbbb216fcdf5be37b6f4de5f3231482fde1bbb766eadd1b9b7242f85f7da17ee2dc1b7b6e6dadb146e0fd54dadb53696d0b59fd46f676ccd95b2363568b13616c0bc9afb5e6baa59ae35b6b4981acb5858d8caaabb566aad51a9b526a2d41a7b4e69ad31a5b4a5cad25a434768cd15a2343554d09a0b4067ecf923b3d678ced9d2b5ce59c3375a8cd99ab3452cccd9933145ccc197b2e4ccccb596b2c656ca994b2864ec9992b24646c8990b2063ec7961b1d638c6d8d319630c5d8b27f62ac5189b1248ec458830f61cc35862cbc2d8530956ec2183b064c0c158230345cc0980b005febf90b0b32c2f81bf50befc42fbed7d2f95f0bdd0bedbdb78df0bef651b83f53237deab59d546ef450d0d28 = true := by decide +kernel
theorem A : ∀ i t, g10u2p1 i = some t → ¬Fits t := LiteralBank.after (joinSafe (S a0) (S a12))
end g10u2m1
abbrev g10u2l1 := g10u2m1.A
namespace g10u2m0
abbrev K := chunk g10u2h g10u2p0 g10u2p1 5 8
theorem S {i n v} (h : K i n v = true) : Safe g10u2p0 i n := chunkSafe g10u2l1 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 1 0x55a3364c582f5cb562b54a54274c9522344856301e8686062cce8c2e6ce5 = true := by decide +kernel
theorem A : ∀ i t, g10u2p0 i = some t → ¬Fits t := LiteralBank.after (S a0)
end g10u2m0
abbrev g10u2l0 := g10u2m0.A
theorem bound10 : ¬Fits ⟨rootState 10 2,0⟩ := g10u2l0 0 _ (by decide +kernel)
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace FreePhase
open SixInputPrefix CircuitNormalization MorningSuffix
open PEqualNP.Outside.V_meta_127808__k14
theorem firstBit : full.testBit 0=true := by decide
def zeroPhase (w : Nat) := if w.testBit 0 then inverter full w else w &&& full
def gate (a b : Nat) (i : Fin 4) : Nat :=
  if i.val=0 then gateOut full true a b else if i.val=1 then gateOut full true a (inverter full b)
  else if i.val=2 then gateOut full true (inverter full a) b else gateOut full false a b
theorem evalInv (w j : Nat) : (inverter full w).testBit j = (full.testBit j ^^ (full.testBit j && w.testBit j)) := by
  simp only [inverter,Nat.testBit_and,Nat.testBit_xor]
theorem evalGate (op : Bool) (a b j : Nat) : (gateOut full op a b).testBit j =
    ((if op then a.testBit j && b.testBit j else a.testBit j || b.testBit j) && full.testBit j) := by
  cases op <;> simp only [gateOut,Nat.testBit_and,Nat.testBit_or,ite_true,ite_false,Bool.false_eq_true]
theorem evalPhase (w j : Nat) : (zeroPhase w).testBit j =
    (if w.testBit 0 then full.testBit j ^^ (full.testBit j && w.testBit j) else w.testBit j && full.testBit j) := by
  unfold zeroPhase
  split
  · exact evalInv w j
  · exact Nat.testBit_and _ _ _
theorem evalFree (a b : Nat) (i : Fin 4) (j : Nat) : (gate a b i).testBit j =
    (if i.val=0 then (a.testBit j && b.testBit j) && full.testBit j
     else if i.val=1 then (a.testBit j && (full.testBit j ^^ (full.testBit j && b.testBit j))) && full.testBit j
     else if i.val=2 then ((full.testBit j ^^ (full.testBit j && a.testBit j)) && b.testBit j) && full.testBit j
     else (a.testBit j || b.testBit j) && full.testBit j) := by
  fin_cases i <;> simp [gate,evalGate,evalInv]
theorem validInv (w : Nat) : Valid full (inverter full w) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and,evalInv]
  cases full.testBit j <;> cases w.testBit j <;> rfl
theorem validGate (op : Bool) (a b : Nat) : Valid full (gateOut full op a b) := by
  cases op <;> simp [Valid,gateOut,Nat.and_assoc]
theorem validPhase (w : Nat) : Valid full (zeroPhase w) := by
  unfold zeroPhase
  split
  · exact validInv w
  · simp [Valid,Nat.and_assoc]
theorem doubleInv (w : Nat) : inverter full (inverter full w)=w &&& full := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [evalInv,Nat.testBit_and]
  cases full.testBit j <;> cases w.testBit j <;> rfl
theorem phaseInv (w : Nat) : zeroPhase (inverter full w)=zeroPhase w := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [evalPhase,evalInv,firstBit]
  cases w.testBit 0 <;> cases full.testBit j <;> cases w.testBit j <;> rfl
theorem phaseNonzero {w : Nat} (ok : Valid full w) (nc : Nonconstant full w) : zeroPhase w≠0 := by
  unfold zeroPhase
  split
  · intro h
    have ee:=congrArg (inverter full) h
    rw [doubleInv,show w &&& full=w from ok,show inverter full 0=full by decide] at ee
    exact nc.2 ee
  · simpa [show w &&& full=w from ok] using nc.1
theorem phaseGate (a b : Nat) (op : Bool) :
    ∃ i : Fin 4, zeroPhase (gateOut full op a b)=gate (zeroPhase a) (zeroPhase b) i := by
  cases ha : a.testBit 0 <;> cases hb : b.testBit 0 <;> cases op
  · refine ⟨3,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [evalPhase,evalGate,evalFree,ha,hb,firstBit]
    cases full.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl
  · refine ⟨0,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [evalPhase,evalGate,evalFree,ha,hb,firstBit]
    cases full.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl
  · refine ⟨2,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [evalPhase,evalGate,evalFree,ha,hb,firstBit]
    cases full.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl
  · refine ⟨1,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [evalPhase,evalGate,evalFree,ha,hb,firstBit]
    cases full.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl
  · refine ⟨1,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [evalPhase,evalGate,evalFree,ha,hb,firstBit]
    cases full.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl
  · refine ⟨2,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [evalPhase,evalGate,evalFree,ha,hb,firstBit]
    cases full.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl
  · refine ⟨0,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [evalPhase,evalGate,evalFree,ha,hb,firstBit]
    cases full.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl
  · refine ⟨3,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [evalPhase,evalGate,evalFree,ha,hb,firstBit]
    cases full.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl
theorem diagonal {x : Nat} (v : Valid full x) (i : Fin 4) : gate x x i=x ∨ gate x x i=0 := by
  have xs : x &&& full=x := v
  have mask : gateOut full true x (inverter full x)=0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    cases a : x.testBit j <;> cases d : full.testBit j <;> simp [gateOut,inverter,Nat.testBit_xor,Nat.testBit_and,a,d]
  fin_cases i <;> simp [gate,gateOut, xs, show x &&& inverter full x &&& full=0 from mask,Nat.and_comm (inverter full x) x]
def binary (a b : Nat) : Finset Nat :=
  ((Finset.univ : Finset (Fin 4)).image (gate a b)).filter (fun z => z≠0)
def noUnary (_ : Nat) : Finset Nat := ∅
theorem optSub {t : Finset Nat} {b w : Nat} {k : Bool} (h : w∈CircuitNormalization.optional t k b) : w∈insert b t := by
  cases k <;> simp_all [CircuitNormalization.optional]
theorem buildFrom {b u S} (tr : TwoRun full target b u S) {A : Finset Nat}
    (cover : ∀ w∈S,zeroPhase w∈A) : Por.build binary noUnary (zeroPhase target) b A := by
  induction tr generalizing A with
  | done => exact cover _ (by simp)
  | unary a k na fresh useful child ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with eq|rest
    · subst w
      rw [phaseInv]
      exact cover _ (by simp)
    · apply cover
      cases k <;> simp_all [CircuitNormalization.optional]
  | @binary n nInv tail a b op ka kb ne na nb fresh useful child ih =>
    let z:=gateOut full op a b
    obtain ⟨i,eq⟩ := phaseGate a b op
    have nz : zeroPhase z≠0 := phaseNonzero (validGate op a b) useful
    have hold {A' : Finset Nat} (sub : A⊆A') (added : zeroPhase z∈A') :
        Por.build binary noUnary (zeroPhase target) n A' := by
      apply ih
      intro w hw
      rcases Finset.mem_insert.mp hw with e|rest
      · exact e ▸ added
      · apply sub
        apply cover
        rcases Finset.mem_insert.mp (optSub rest) with eq|inside
        · exact Finset.mem_insert.mpr (Or.inl eq)
        · exact Finset.mem_insert_of_mem (optSub inside)
    by_cases same : zeroPhase a=zeroPhase b
    · apply Or.inl
      rw [same] at eq
      rcases diagonal (validPhase b) i with self|zero
      · exact hold (Finset.Subset.rfl) (eq.trans self ▸ cover b (by simp))
      · exact (nz (eq.trans zero)).elim
    · apply Or.inr
      apply Or.inl
      refine ⟨zeroPhase a,cover _ (by simp),zeroPhase b,cover _ (by simp),same,zeroPhase z,?_,?_⟩
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq.symm⟩,nz⟩
      · exact hold (Finset.subset_insert _ _) (by simp)
end FreePhase
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace FreePhase
open SixInputPrefix CircuitNormalization MorningSuffix
open PEqualNP.Outside.V_meta_127808__k14
def Good (w : Nat) := Valid full w ∧ w.testBit 0=false ∧ w≠0
theorem goodNeFull {w} (g : Good w) : w≠full := by
  intro eq
  have b:=g.2.1
  rw [eq,firstBit] at b
  contradiction
theorem goodGate {a b} (ha : Good a) (hb : Good b) (i : Fin 4) (nz : gate a b i≠0) : Good (gate a b i) := by
  refine ⟨?_,?_,nz⟩
  · unfold gate
    split
    · exact validGate true a b
    · split
      · exact validGate true a _
      · split
        · exact validGate true _ b
        · exact validGate false a b
  · simp only [evalFree,ha.2.1,hb.2.1,firstBit]
    fin_cases i <;> rfl
theorem invBit {a} (h : Good a) : (inverter full a).testBit 0=true := by simp only [evalInv,firstBit,h.2.1];rfl
theorem invDiff {a b} (ha : Good a) (hb : Good b) : inverter full a ≠ b := by
  intro eq
  have h:=invBit ha
  rw [eq,hb.2.1] at h
  contradiction
theorem invNonconstant {a} (h : Good a) : Nonconstant full (inverter full a) := by
  constructor
  · intro eq
    have b := invBit h
    rw [eq] at b
    contradiction
  · intro eq
    have ee := congrArg (inverter full) eq
    rw [doubleInv,show a &&& full=a from h.1,show inverter full full=0 by decide] at ee
    exact h.2.2 ee
inductive Live : Nat → Finset Nat → Prop
  | done : Live 0 {target}
  | step {n tail} (a b : Nat) (i : Fin 4) (ka kb : Bool)
      (ne : a≠b) (na : a∉tail) (nb : b∉tail)
      (fresh : gate a b i∉insert a (insert b tail)) (nz : gate a b i≠0)
      (child : Live n (insert (gate a b i) (CircuitNormalization.optional (CircuitNormalization.optional tail kb b) ka a))) :
      Live (n+1) (insert a (insert b tail))
theorem subTail {t : Finset Nat} {b w : Nat} {k : Bool} (h : w∈CircuitNormalization.optional t k b) : w∈insert b t := by
  cases k <;> simp_all [CircuitNormalization.optional]
theorem swapTail (t : Finset Nat) (a b : Nat) (ka kb : Bool) :
    CircuitNormalization.optional (CircuitNormalization.optional t kb b) ka a =
    CircuitNormalization.optional (CircuitNormalization.optional t ka a) kb b := by
  cases ka <;> cases kb <;> simp [CircuitNormalization.optional,Finset.insert_comm]
theorem mixRight {n u a b : Nat} {t : Finset Nat} {ka kb : Bool} (ne : a≠b) (na : a∉t) (nb : b∉t)
    (g : ∀ w∈insert a (insert b t), Good w)
    (fresh : gateOut full true a (inverter full b) ∉insert a (insert b t))
    (useful : Nonconstant full (gateOut full true a (inverter full b)))
    (gz : Good (gateOut full true a (inverter full b)))
    (next : TwoRun full target n u (insert (gateOut full true a (inverter full b))
      (CircuitNormalization.optional (CircuitNormalization.optional t kb b) ka a))) :
    TwoRun full target (n+1) (u+1) (insert a (insert b t)) := by
  let z := gateOut full true a (inverter full b)
  let bt := CircuitNormalization.optional t kb b
  have ha := g a (by simp)
  have hb := g b (by simp)
  have old {w} (hw : w∈bt) : w∈insert a (insert b t) := Finset.mem_insert_of_mem (subTail hw)
  have tn : a∉bt := fun h => (Finset.mem_insert.mp (subTail h)).elim ne na
  have ni : inverter full b∉bt := fun h => invDiff hb (g _ (old h)) rfl
  have zz : z∉insert a (insert (inverter full b) bt) := by
    intro hz
    rcases Finset.mem_insert.mp hz with eq|ins
    · exact fresh (by simpa [z,eq])
    · rcases Finset.mem_insert.mp ins with eq|tail
      · exact invDiff hb gz eq.symm
      · exact fresh (old tail)
  have binaryRun : TwoRun full target (n+1) u (insert a (insert (inverter full b) bt)) :=
    .binary a (inverter full b) true ka false (Ne.symm (invDiff hb ha)) tn ni zz useful
      (by simpa [bt,CircuitNormalization.optional] using next)
  have repr : insert (inverter full b) (CircuitNormalization.optional (insert a t) kb b) =
      insert a (insert (inverter full b) bt) := by
    cases kb <;> simp [bt,CircuitNormalization.optional,Finset.insert_comm]
  have nf : inverter full b∉insert b (insert a t) := fun h =>
    invDiff hb (g _ (by simpa [Finset.insert_comm b a] using h)) rfl
  have result : TwoRun full target (n+1) (u+1) (insert b (insert a t)) :=
    .unary b kb (by simp [Ne.symm ne,nb]) nf (invNonconstant hb) (repr.symm ▸ binaryRun)
  simpa [Finset.insert_comm b a] using result
theorem actualize {n S} (run : Live n S) (good : ∀ w∈S, Good w) : ∃ u≤n, TwoRun full target n u S := by
  induction run with
  | done => exact ⟨0,by omega,.done⟩
  | step a b i ka kb ne na nb fresh nz child ih =>
    have gz := goodGate (good a (by simp)) (good b (by simp)) i nz
    have nc : Nonconstant full (gate a b i) := ⟨nz,goodNeFull gz⟩
    obtain ⟨u,hu,tail⟩ := ih (fun w h => by
      rcases Finset.mem_insert.mp h with eq|rest
      · exact eq ▸ gz
      · apply good
        rcases Finset.mem_insert.mp (subTail rest) with eq|inside
        · simp [eq]
        · exact Finset.mem_insert_of_mem (subTail inside))
    fin_cases i
    · exact ⟨u,by omega,.binary a b true ka kb ne na nb fresh nc tail⟩
    · exact ⟨u+1,by omega,mixRight ne na nb good fresh nc gz tail⟩
    · change gateOut full true (inverter full a) b ∉ _ at fresh
      change Nonconstant full (gateOut full true (inverter full a) b) at nc
      change Good (gateOut full true (inverter full a) b) at gz
      change TwoRun full target _ u (insert (gateOut full true (inverter full a) b) _) at tail
      have swap : gateOut full true b (inverter full a)=gateOut full true (inverter full a) b := by
        simp [gate,gateOut,Nat.and_comm b (inverter full a)]
      have r := mixRight (a:=b) (b:=a) (ka:=kb) (kb:=ka) ne.symm nb na
        (by simpa only [Finset.insert_comm b a] using good)
        (by simpa only [swap,Finset.insert_comm b a] using fresh)
        (by simpa only [swap] using nc) (by simpa only [swap] using gz)
        (by simpa only [swap,swapTail _ b a kb ka] using tail)
      exact ⟨u+1,by omega,by simpa only [Finset.insert_comm b a] using r⟩
    · exact ⟨u,by omega,.binary a b false ka kb ne na nb fresh nc tail⟩
theorem reify {zs S} (tr : Por.liveTrace binary noUnary target zs S) : Live zs.length S := by
  induction zs generalizing S with
  | nil =>
    change S={target} at tr
    exact tr ▸ Live.done
  | cons z zs ih =>
    obtain ⟨S',⟨args,rest,op,fresh,old,new⟩,tail⟩ := tr
    have path := ih tail
    subst S'
    rcases op with ⟨a,b,ne,rfl,out⟩ | ⟨a,rfl,out⟩
    · obtain ⟨written,nz⟩ := Finset.mem_filter.mp out
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp written
      let t := (rest.erase a).erase b
      let ka := decide (a∈rest)
      let kb := decide (b∈rest)
      have before : S = insert a (insert b t) := by
        rw [old]
        ext x
        by_cases x=a <;> by_cases x=b <;> simp_all [t]
      have after : rest=CircuitNormalization.optional (CircuitNormalization.optional t kb b) ka a := by
        ext x
        by_cases x=a <;> by_cases x=b <;> by_cases a∈rest <;> by_cases b∈rest <;> simp_all [t,ka,kb,CircuitNormalization.optional]
      rw [before]
      exact .step a b i ka kb ne (by simp [t]) (by simp [t]) (before ▸ fresh) nz (after ▸ path)
    · simpa [noUnary] using out
theorem root {n u} (r : TwoRun full target n u roots.toFinset) : ∃ k≤n, Live k roots.toFinset := by
  have rootPhases : ∀ w∈roots, zeroPhase w=w := by decide
  have build := buildFrom r (A:=roots.toFinset) (fun w mem => by rwa [rootPhases _ (List.mem_toFinset.mp mem)])
  rw [show zeroPhase target=target by decide] at build
  obtain ⟨zs,le,S,sub,trail⟩ := Por.compress_trace build
  have run := reify trail
  have rawOK : ∀ w∈roots,Good w := by unfold Good Valid; decide
  obtain ⟨u',_,ordinary⟩ := actualize run (fun w mem => rawOK _ (List.mem_toFinset.mp (sub mem)))
  have essential : ∀ x ∈ roots, ∃ i j : Fin 32, target.testBit i.val ≠ target.testBit j.val ∧
        ∀ w∈roots,w≠x → w.testBit i.val=w.testBit j.val := by decide
  have all : ∀ p : Fin 32, full.testBit p.val=true := by decide
  have eq := root_live (Scheduled.plain ordinary) (fun w mem => List.mem_toFinset.mp (sub mem)) (fun w mem => by
    obtain ⟨r,q,out,quiet⟩ := essential w mem
    exact ⟨r.val,q.val,(all r).trans (all q).symm,out,quiet⟩)
  exact ⟨zs.length,le,eq ▸ run⟩
end FreePhase
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace FreeSearch
open SixInputPrefix SixInputCompact MorningSuffix FreePhase CircuitNormalization
open PEqualNP.Outside.V_meta_127808__k14

def Fits (s : State) := s.inv = s.bin+1 ∧ (∀ w∈s.words.toFinset,Good w) ∧ ∃ n≤s.bin,Live n s.words.toFinset

theorem possible {s : State} (h : Fits s) : Possible full target s := by
  obtain ⟨eq,good,n,le,r⟩ := h
  obtain ⟨u,hu,p⟩ := actualize r good
  exact ⟨n,u,le,by omega,p⟩

def children (s : State) : List State :=
  if s.bin=0 then [] else
    let bin:=s.bin-1
    let inv:=bin+1
    let ds:=Fused.bank (inv==0) s.words
    ds.flatMap fun a => ds.flatMap fun b =>
      if b.1<a.1 then (List.finRange 4).flatMap (fun i =>
        let z:=gate a.1 b.1 i
        if allowed full s.words z then Fused.flags s.words bin inv ds a b z Fused.bothFlags else []) else []

theorem dep (a b : Nat) (i : Fin 4) : Inherit.Dep a b (gate a b i) := by
  intro r q hr hq ha hb
  simp only [evalFree,hr,hq,ha,hb]

def mirror (i : Fin 4) : Fin 4 := if i=1 then 2 else if i=2 then 1 else i

theorem gateSwap (a b : Nat) (i : Fin 4) : gate b a (mirror i)=gate a b i := by
  fin_cases i <;> simp [mirror,gate,gateOut,Nat.and_comm,Nat.or_comm]

theorem inLt {s : State} {a b i ka kb} (live : s.bin≠0) (ha : a∈s.words) (hb : b∈s.words)
    (lt : b<a) (ok : allowed full s.words (gate a b i)=true)
    (pos : Possible full target ⟨child s.words (gate a b i) a b ka kb,s.bin-1,(s.bin-1)+1⟩) :
    (⟨child s.words (gate a b i) a b ka kb,s.bin-1,(s.bin-1)+1⟩ : State) ∈ children s := by
  simp only [children,live,ite_false]
  apply List.mem_flatMap.mpr
  refine ⟨(a,Fused.mask (((s.bin-1)+1)==0) a), Fused.bank_mem _ ha, List.mem_flatMap.mpr
    ⟨(b,Fused.mask (((s.bin-1)+1)==0) b), Fused.bank_mem _ hb,?_⟩⟩
  simp only [lt,ite_true]
  apply List.mem_flatMap.mpr
  refine ⟨i,by fin_cases i <;> decide,?_⟩
  simp only [ok,ite_true]
  have flags (k : Bool) : k∈keepFlags := by cases k <;> decide
  exact Fused.emit (List.mem_flatMap.mpr ⟨ka,flags ka,List.mem_map.mpr ⟨kb,flags kb,rfl⟩⟩)
    ha hb (Fused.fresh_allowed ok) (dep a b i) pos

theorem inBoth {s : State} {a b i ka kb} (live : s.bin≠0) (ha : a∈s.words) (hb : b∈s.words)
    (ne : a≠b) (ok : allowed full s.words (gate a b i)=true)
    (pos : Possible full target ⟨child s.words (gate a b i) a b ka kb,s.bin-1,(s.bin-1)+1⟩) :
    (⟨child s.words (gate a b i) a b ka kb,s.bin-1,(s.bin-1)+1⟩ : State) ∈ children s := by
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · have member := inLt (i:=mirror i) (ka:=kb) (kb:=ka) live hb ha lt (by simpa only [gateSwap] using ok)
      (by simpa only [gateSwap,Scheduled.kidsSwap _ _ a b ka kb] using pos)
    simpa only [gateSwap,Scheduled.kidsSwap _ _ a b ka kb] using member
  · exact inLt live ha hb lt ok pos

theorem step {s : State} {n S} (tr : Live n S) (repr : s.words.toFinset=S)
    (good : ∀w∈s.words.toFinset,Good w) (le : n≤s.bin) :
    doneAt target s=true ∨ ∃ q∈children s, Fits q := by
  cases tr with
  | done =>
    left
    have h : target ∈ s.words := by rw [←List.mem_toFinset,repr]; simp
    have all (x : Nat) (hx : x∈s.words) : (x==target)=true := by
      rw [←List.mem_toFinset,repr] at hx
      exact beq_iff_eq.mpr (Finset.mem_singleton.mp hx)
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr h,List.all_eq_true.mpr all⟩
  | step a b i ka kb ne na nb fresh nz run =>
    right
    have ha : a∈s.words := by rw [←List.mem_toFinset,repr]; simp
    have hb : b∈s.words := by rw [←List.mem_toFinset,repr]; simp
    have gz := goodGate (good _ (List.mem_toFinset.mpr ha)) (good _ (List.mem_toFinset.mpr hb)) i nz
    let q : State := ⟨child s.words (gate a b i) a b ka kb,s.bin-1,(s.bin-1)+1⟩
    have has : Fits q := by
      refine ⟨rfl,?_,_,by change _≤s.bin-1; omega,(Scheduled.binaryWords repr ne na nb).symm ▸ run⟩
      intro w mem
      rcases memChild.mp (List.mem_toFinset.mp mem) with eq|rest
      · exact eq ▸ gz
      · exact good w (List.mem_toFinset.mpr rest.1)
    exact ⟨q,inBoth (by omega) ha hb ne (Scheduled.allowedIf ⟨nz,goodNeFull gz⟩ (repr ▸ fresh)) (possible has),has⟩

theorem complete {s : State} (h : Fits s) : doneAt target s=true ∨ ∃ q∈children s,Fits q := by
  obtain ⟨_,good,n,le,r⟩ := h
  exact step r rfl good le
end FreeSearch
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace FreeReport
open SixInputPrefix SixInputCompact MorningSuffix FreeSearch
def edges (book : Array Nat) (next : Nat → Option State) (nw hw : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, data =>
    if data.testBit 0 then
      if data.testBit 1 then
        let long := data.testBit 2
        let width := if long then hw else 5
        let idx := (if long then 32 else 0) + (data >>> 3) % (2^width)
        packedHint t (book[idx]?.getD 0) && edges book next nw hw ts (data >>> (width+3))
      else
        decide (next ((data >>> 2) % (2^nw)) = some t) && edges book next nw hw ts (data >>> (nw+2))
    else GReport.autoCut t && edges book next nw hw ts (data >>> 1)
theorem edgesSound {book next nw hw ts data}
    (later : ∀ i t, next i = some t → ¬Fits t)
    (ok : edges book next nw hw ts data = true) : ∀ t ∈ ts, ¬Fits t := by
  induction ts generalizing data with
  | nil => simp
  | cons t ts ih =>
    simp only [edges] at ok
    split at ok
    · split at ok
      · obtain ⟨cut, tail⟩ := Bool.and_eq_true_iff.mp ok
        exact List.forall_mem_cons.mpr ⟨fun h => packedHint_sound cut (possible h), ih tail⟩
      · obtain ⟨link, tail⟩ := Bool.and_eq_true_iff.mp ok
        exact List.forall_mem_cons.mpr ⟨later _ _ (of_decide_eq_true link), ih tail⟩
    · obtain ⟨cut, tail⟩ := Bool.and_eq_true_iff.mp ok
      exact List.forall_mem_cons.mpr ⟨fun h => GReport.autoSound cut (possible h), ih tail⟩
def forceWords (ws : List Nat) (f : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => Matrix.forceN w (fun v => next (fun rest => k (v :: rest)))) ws) f
theorem forceWords_eq (ws : List Nat) (f : List Nat → Bool) : forceWords ws f = f ws := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih =>
    change Matrix.forceN w (fun v => forceWords ws (fun r => f (v :: r))) = _
    rw [Matrix.forceN_eq, ih]
def rowOK (book : Array Nat) (next : Nat → Option State) (nw hw : Nat) (s : State) (data : Nat) :=
  Matrix.forceN s.bin fun b => Matrix.forceN s.inv fun u => forceWords s.words fun ws =>
    let v : State := ⟨ws,b,u⟩
    !doneAt target v && edges book next nw hw (FreeSearch.children v) data
theorem rowSound {book next nw hw s data}
    (later : ∀ i t, next i = some t → ¬Fits t)
    (ok : rowOK book next nw hw s data = true) : ¬Fits s := by
  simp only [rowOK,Matrix.forceN_eq,forceWords_eq] at ok
  obtain ⟨fresh, checked⟩ := Bool.and_eq_true_iff.mp ok
  intro pos
  rcases FreeSearch.complete pos with done | ⟨t, mem, h⟩
  · simp [done] at fresh
  · exact edgesSound later checked t mem h
def extra (dictionary : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => if v = 0 then [] else dictionary[(v % 1024)-1]?.getD 0 :: extra dictionary k (v >>> 10)
def stateVal (dict : Array Nat) (total code : Nat) : State :=
  let ws := wordsFor roots ((code >>> 3) % 32) ++ extra dict 8 (code >>> 8)
  ⟨ws.foldr insertWord [], total-1, total⟩
def bank (dict : Array Nat) (total count width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if i<count then some (stateVal dict total (((pages[i/16]?.getD 0) >>> (width*(i%16))) % (2^width))) else none
def Safe (page : Nat → Option State) (start len : Nat) :=
  ∀ i, start ≤ i → i < start+len → ∀ t, page i = some t → ¬Fits t
theorem joinSafe {p start a b} (x : Safe p start a) (y : Safe p (start+a) b) : Safe p start (a+b) := by
  intro i lo hi
  by_cases h : i < start+a
  · exact x i lo h
  · exact y i (by omega) (by omega)
def chunk (book : Array Nat) (page next : Nat → Option State) (nw hw : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match page start with
    | none => false
    | some s =>
      let n := code % 1024
      let bits := code >>> 10
      rowOK book next nw hw s (bits % (2^n)) && chunk book page next nw hw (start+1) len (bits >>> n)
theorem chunkSafe {book page next nw hw start len code}
    (later : ∀ i t, next i = some t → ¬Fits t)
    (ok : chunk book page next nw hw start len code = true) : Safe page start len := by
  induction len generalizing start code with
  | zero => intro i lo hi; omega
  | succ l ih =>
    cases e : page start with
    | none => simp [chunk,e] at ok
    | some s =>
      obtain ⟨pass, tail⟩ := Bool.and_eq_true_iff.mp (by simpa only [chunk,e] using ok)
      intro i lo hi t get
      by_cases same : i = start
      · subst i
        rw [e] at get
        exact Option.some.inj get ▸ rowSound later pass
      · exact ih tail i (by omega) (by omega) t get
theorem afterBank {dict total count width pages}
    (safe : Safe (bank dict total count width pages) 0 count) :
    ∀ i t, bank dict total count width pages i = some t → ¬Fits t := by
  intro i t h
  by_cases sub : i<count
  · exact safe i (by omega) (by omega) t h
  · simp [bank,sub] at h
theorem noLast : ∀ (i : Nat) (t : State), (none : Option State)=some t → ¬Fits t := by
  intro i t h
  contradiction
end FreeReport
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
namespace FreeCatalogue
open SixInputPrefix SixInputCompact MorningSuffix FreeSearch FreeReport
def g9u1x : Array Nat := #[0x88888888,0x44444444,0x22222222,0xeeeeeeee,0xa0a0a0a0,0x50505050,0xa0a0a0a,0xfafafafa,0xc0c0c0c0,0x30303030,0xc0c0c0c,0xfcfcfcfc,0xaa00aa00,0x55005500,0xaa00aa,0xffaaffaa,0xcc00cc00,0x33003300,0xcc00cc,0xffccffcc,0xf000f000,0xf000f00,0xf000f0,0xfff0fff0,0xaaaa0000,0x55550000,0xaaaa,0xffffaaaa,0xcccc0000,0x33330000,0xcccc,0xffffcccc,0xf0f00000,0xf0f0000,0xf0f0,0xfffff0f0,0xff000000,0xff0000,0xff00,0xffffff00,0x88880000,0x77770000,0xffff8888,0xb0b0b0b0,0x4040404,0xf4f4f4f4,0xbbbb0000,0xffff4444,0xdd00dd00,0xff22ff22,0xdddd0000,0xffff2222,0xe0e0e0e,0xfefefefe,0xeeee0000,0x11110000,0xeeee,0xffffeeee,0x4c4c4c4c,0xecececec,0x5f005f00,0xffa0ffa0,0x5f5f0000,0xffffa0a0,0xdcdcdcdc,0xafaf0000,0xffff5050,0xc4c4c4c4,0xa0a0000,0xf5f50000,0xffff0a0a,0xfafa0000,0xfafa,0x3f3f0000,0xffffc0c0,0xcf00cf00,0xff30ff30,0xcfcf0000,0xffff3030,0xaeaeaeae,0xc0c0000,0xf3f30000,0xc0c,0xffff0c0c,0x54545454,0xfc00fc,0xfffcfffc,0xfcfc0000,0xfcfc,0xfffffcfc,0x55ff0000,0xffffaa00,0xaaff0000,0xffff5500,0xcc44cc44,0xcceeccee,0xff550000,0xffff00aa,0xffaa0000,0xffaa,0x22aa22aa,0x33ff0000,0xffffcc00,0xbbaabbaa,0xccff0000,0xffff3300,0xf0fcf0fc,0xff330000,0xffff00cc,0x55445544,0xffcc0000,0xffcc,0xfff0000,0xfffff000,0xa0aaa0aa,0xafaaafaa,0xf0ff0000,0xffff0f00,0xcc0ccc0c,0xccfcccfc,0xff0f0000,0xffff00f0,0xaaa0aaa0,0x55505550,0x4444cccc,0xeeeecccc,0xfafaf0f0,0x5500ff00,0xffaaff00,0x8888cccc,0xddddcccc,0xaa00ff00,0xff55ff00,0x33332222,0x4444,0x5500,0xffffffaa,0x2222aaaa,0xfcfcf0f0,0x3300ff00,0xffccff00,0x8888aaaa,0xbbbbaaaa,0xcc00ff00,0xff33ff00,0xaaaa2222,0xaaaaeeee,0xf0f03030,0xf0f0fcfc,0x55554444,0xf0f0c0c,0xa0aaaaa,0xfafaaaaa,0xc0ccccc,0xfcfccccc,0xf00ff00,0xfff0ff00,0xa0a0aaaa,0xc0c0cccc,0xf000ff00,0xff0fff00,0xccccfcfc,0xaaaaa0a0,0xccccc0c0,0x33333030,0xaaaaaa,0xaaffaaaa,0xaaaa00aa,0xaaaaffaa,0xaaaaaa00,0x55555500,0xfff4fff4,0xf4f4,0xfffff4f4,0xffffdd00,0xffffff22,0xdddddd00,0xfefe,0xf0f0fefe,0xffff5f00,0x5f00,0xffffffa0,0x5f5f5f00,0xdcdc,0x5050dcdc,0xc4c4cccc,0x404cccc,0xffffcf00,0x3030fcfc,0xfbfbaaaa,0x5454,0xffff5454,0xffff00fc,0x55545554,0xfffc,0x5454fcfc,0xa8a8fcfc,0xfcfc5454,0xaaaafefe,0xffff22aa,0xf5f4f5f4,0xf0f0fffc,0xffffa0aa,0xffffafaa,0xccfc,0xf0ccfc,0xffff5550,0xf4f4fcfc,0x5555ff00,0xf0f0f4f4,0xf0f0f5f0,0x3333ff00,0xfff0ff30,0xf0fff00,0x44444c4c,0xaaaaaeae,0x4444cc44]
def g9u1p0 := bank g9u1x 10 1 8 #[0xf9]
def g9u1p1 := bank g9u1x 9 42 14 #[0x43e4ff93be4df933e4bf92be49f923e47f91be45f913e43f90be41f9,0x83e5ff97be5df973e5bf96be59f963e57f95be55f953e53f94be51f9,0xa3e68b99fe67b99be65f993e63f98be61f9]
def g9u1p2 := bank g9u1x 8 333 26 #[0xc00ba4080be9000bbe4b802d9000bb64002df92c00b64002cd928006e40427b91c007c4041bf1000afe4002af9000a7e40002f9,0xcde40032b9000c6e4a002b90209ee49002f92000ba4081fe91c00be47002f10206fc40030f9000bfe46002f90204ba44402e9,0xebe40039f9000e3e40037f920013a4101fe91c013e4101af9000dbe40035f90c013a4100be92800ee40034f9000d1e40033f9,0x604fe40041f928016e41427b900103e4004079000ffe4003f79000fae4003db90c01764003ce9000efa4a004b924013e41022f9,0x804fe4a007b90709ee47007f10706fc40047f90011be40045f90c01f640044f92801ae41827b90607fe40043f90010be45006f9,0x13fe4004ef900136e4004cb900033e4a009b90012fe4004af928022e42027b900127e40048f90807fe47008f10806fc45008f9,0xc067e40057f90015be40055f92802ee4900bf92002fa42c1fe91c02fe40054f90014fe40052f900147e40050f92802ae4281ff9,0x28032e43027b90016be43059f900167e43058f900163e4900cf90c08be4800ce90c07fe4301fe90c077e4700cf90c06fe4301af9,0x1006be43c27b90018be400627900187e400617900183a4005fe92803ae4700ef90017be4005df928036e4005cf90016fe4400db9,0x1b7e4006cf91804ee4006bf91c04be4006af9001a7e40068f90019fe40066f91c047e40065f900193e40063f91009ee47010f9,0x1e3a40077e91c05be40076f9001d7e40074f9001cfe40072f9001c7e40070f9001bfe49014f91c053e4006ef92404fe47013f9,0x1fba4007df9191f7a4007de90006fe4641bf11807fe4601df91c063e4601af9001f3e4007bf91707fe4007af9001e7e40078f9,0x20fe40082f900073e4701af128066e46427b91c067c47019790006be4641a7981066e40081b919202e40080b9001ffe5f819e9,0x2006fe4701b792806ae46827b91a09de468273925069e4901a791a089e4681f791d069e40019f98506ae40085b98406ae40084b9,0x28073e4a01cb91c09fe47027b91c09de47027391c095e4901c791c089e4801cf91c07fe4701f791c075e4a01bf92806ee49c1bb9,0x20075e4001ef91d079e6341db900236e4748cb900232e4008bf90007fe4741fe90022be6241cf91c223e4e81cf91c21fe40086f9,0x1e07de4001df99107ae40091b99007ae40090b900083e4801ee90023fe63c1ef10023fc6381ef10023bc4a01db91d09ee4801de9,0x28082e48027b924083e4a01fb92707ee4901ff92307fe4801f799507fe40095f99407fe40093f90024be4a01eb91e09ee4781fe9,0x282e40024f92408b64009ff90027be4a021b924087640022f900276e4009cb90026fa4009ae900267c40098f10025fe40096f9,0x29be56824f92414fe400a5f900293e400a3f928092e49027b92808ee400a2f92808ae48827b92208f668422b900286e68022b9,0xabf9002abe4a0abb9282aae400a9f9002a3e4a027b92809ce6a427b9a809ee40028b90029fe40027b9]
def g9u1p3 := bank g9u1x 7 205 36 #[0xa02e99000b82799002b82ed9000b8add9000802ec9000b81fc9000702ed9000702ed1000b81bd1002b02ed9000b812c9000b811c91c0042731000a82739000007de9000002ed9,0x703079000a02f39000008ff12803002a90c00827a90000859e91c03002e10c0081be1000c00ce9000a02eb9000b827b9000902ed9000b81fe9000702ef1000b81bf1000602ed9,0xb3f90025404e900000b2f9000d81fe92803004a90001059e90003039e9280100ba900000b1b9000a03439002c0343900000afb90025402e91c00827312407002711c0081f61,0x1c03007d100000b9f90010c14f90010c13f9001b406f9000a041b900000b8f9001041fe900000b7b9000a04039001002739002d8403900100b53900000b4b9280300599000a03ca9,0xbdf9001341fb900000bcb90000059f9000301fe9000a0483900000bbe91c02027311c0201f711c05008f11c02013f1001b408f91c01c273100118273900000bae9280300799,0xc4f9000307de900000c3f90007057f900000c2f90007056f900000c1f9000a055b90015427b9001541fe90007055f1001541bf100000c0f900000bff90000095f900000bef1,0xa05839000905979000885979000309fe9280800ca92003027a9280301fa90c09c1fa91c03027390007059791c0301f6900000c6f90c06827390006859790c0681f6900000c5f9,0xc9f9240701379000706d791c06013b9001b418b9001f013b9000706a790007068f100000c879001882739000705e790016827b9000a059b9000a059390009c59b900000c7f9,0x707de1000707d69000687d69003407de9001f41be10006095d900000cff90025417d900000cef900000cdf9001e01fe9001e0cde900000ccf900000cb7900000caf9240701479,0x3442739002801a39002541a79000688c390007027391c068273100000d1b928070193100068273900070803900068803900000d0f9002047da9002007da9000a07da9001f427a9,0x70a9f12807027391c2a427b100070a8713a07027398907027391c2a427311c2a0273100070a039200702739280701f390007093f1000709579000708c39280801b39003441a39,0xa095b90025427b90009095d90025423d9003541fb9002448fb1002408fb1000a08fb10023c27b1000808fe10023c1fe10023c1f7100000d4b9000748f7100070d3d900070d2d9,0xd9e9002ac2739000a0a9b90036427a900090d8f100000d7e9000a0a2b900000d6b9000a09ba9000a099b12809020392808c1f39002881fe9]
def g9u1p4 := bank g9u1x 6 23 43 #[0xe182f200705509cc400e0aa0fb080000a0b8390050020b252007095009840140042c94f00c00827210038010b2c200702e09cc40120381728801c0b81f6100381704e2202b81c0b94400e05c0fa080ac0b81189,0x1c3658400e1b213908000070d13100500e0fa4200706d060e400003861bc8000070c2f1]
def g9u1h : Array Nat := #[0x9b,0x4f,0x8f,0x5b,0xab,0xd3,0x2f,0x97,0x1f,0xa7,0x57,0xb3,0xcb,0x6b,0x67,0xe3,0x37,0x3b,0x4d,0xc7,0x19,0x85,0x89,0x99,0x49,0x91]
namespace g9u1m4
abbrev K := chunk g9u1h g9u1p4 (fun _ => none) 1 1
theorem S {i n v} (h : K i n v = true) : Safe g9u1p4 i n := chunkSafe noLast h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0x2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 11 0x2000800000004006003001000600400 = true := by decide +kernel
theorem A : ∀ i t, g9u1p4 i = some t → ¬Fits t := afterBank (joinSafe (S a0) (S a12))
end g9u1m4
abbrev g9u1l4 := g9u1m4.A
namespace g9u1m3
abbrev K := chunk g9u1h g9u1p3 g9u1p4 5 1
theorem S {i n v} (h : K i n v = true) : Safe g9u1p3 i n := chunkSafe g9u1l4 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0x20280580080d120a0c00100102c008020280000000002 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 12 0x1000c80e2a041101cc9511058000006002068058901c00 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a24 : K 24 12 0x2901c108c8680e8a810004414520840080000250094202129d03909d03800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a36 : K 36 12 0x2002d010b407000000000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a48 : K 48 12 0x218808620380000000800200100100000400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a60 : K 60 12 0x200071560300ab010002000000020030000040006 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a72 : K 72 12 0x18000e00000000000040040000000002 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a84 : K 84 12 0x100114cbb301c598452081e20b0ecc07000f404807a010001b90050d40500e4d4030003 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a96 : K 96 12 0x400800800391082403a06350100040000100000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a108 : K 108 12 0x200000800000b5282000400180000200400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a120 : K 120 12 0x40080060014008004024aac0b809203c4928c14a3518120010004 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a132 : K 132 12 0x2680e00000000000030a301a0040080100000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a144 : K 144 12 0xa880f4407a3340e0000000000800004d01c00 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a156 : K 156 12 0x400180114810000015101c0080000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a168 : K 168 12 0x40080100050022c81200400600215409 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a180 : K 180 12 0x20000080100000000000000000000 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a192 : K 192 12 0x155009000008008000000000400800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a204 : K 204 1 0x59009 = true := by decide +kernel
theorem A : ∀ i t, g9u1p3 i = some t → ¬Fits t := afterBank (joinSafe (joinSafe (joinSafe (joinSafe (S a0) (S a12)) (joinSafe (S a24) (S a36))) (joinSafe (joinSafe (S a48) (S a60)) (joinSafe (S a72) (joinSafe (S a84) (S a96))))) (joinSafe (joinSafe (joinSafe (S a108) (S a120)) (joinSafe (S a132) (S a144))) (joinSafe (joinSafe (S a156) (S a168)) (joinSafe (S a180) (joinSafe (S a192) (S a204))))))
end g9u1m3
abbrev g9u1l3 := g9u1m3.A
namespace g9u1m2
abbrev K := chunk g9u1h g9u1p2 g9u1p3 8 1
theorem S {i n v} (h : K i n v = true) : Safe g9u1p2 i n := chunkSafe g9u1l3 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0xf4390d43102d0a4250840e80c8054112000040c00040e331b53730b0b0c0000350c090700340c0b0210c028090b530b0882c6c050680042c14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 12 0x3e82501100075112428811942482105506108a0740924c0418fa174168f21636028ea170001040b002a0200088160c0e2368691946117401625016050b22ac9dd828809a2488a020806502c0a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a24 : K 24 12 0x332749943090cc6c996b0098956b535373530c90e2c2c6c20438b040cc6c102446dcd4c2220c791c42c83d0661002241b42a8390360e8930428a20880b40c08104d05211a0143a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a36 : K 36 12 0x528bd00d05858ea0d058d8583016040588b90300000b00003016a0b106800082b42a4528585250800f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a48 : K 48 12 0x660d801b21aa00703446680e6d61621c5858d840870608198d820648d82462802c173046c12331b0b0b0800ad28418000200008 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a60 : K 60 12 0x10107e8010880040c0e9007800307083e4038001ea78810058d82001ea00170f1076800223a43941c2118666e9b286628304198493562c06c6c6c6c36 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a72 : K 72 12 0x8e962006d4dcc2424748ca2a020800800232006404548880024101002286a1a1201004341fa01d00b0310c084242d4c2c220b0b0b41422 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a84 : K 84 12 0x198d80030163608198d93901d4d46dcc2c2209884b41a83430420c0290c2d4c1810d290061210010430031290b1b0b4954c34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a96 : K 96 12 0x142003c00080004b40160c80000d002145298583a16a616a0858541616080000519b98209c92d4f41f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a108 : K 108 12 0xda81451b10949685b5ad48056003695a119561402c559001304f52d0580a48019d332655715a41551fa328de2a21910610276358930a0c0803205f45e41a2ea0b8816d0522d21650058054584ae8565555454d524000045f = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a120 : K 120 12 0x19a18094599a983086040734e486f5ad6945848098a568e2373a2e28d4b42ceb1a0ae80da2d1313a20b0096820e69c9714dcb6a332c4800a282a46907054908f013125a0db7a1636161100dc811 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a132 : K 132 12 0x12ec8d8d8d8443666ec80e19bb21636110d858d830663608198d820663616361000001d502466036ea8084cc6c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a144 : K 144 12 0xf283c2078cc0cde5004666360800f0804ccc06c001c33530400000c1dd430b0b0910c1b0482c6c104300a0000a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a156 : K 156 12 0xcc2c103306e0500f858d820010080170010097102320c07f401e04987e40044001f93ea7c48a803b1b930106fa9ed0888ed09a1636080f887b47a42c0bc93bb0001c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a168 : K 168 12 0x8850aa1d0118d819828163608086442a0386636844074cc6c2d4c2020d0012338340d804266a60810680112094353530b0b0cd0c10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a180 : K 180 12 0x331b040179128807a35936498b42c30916418f6398b6358c409200516858240114813000600002e21f10158000902250f4802202c0a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a192 : K 192 12 0x265984ce4509a5d1b9046c240b9863d0710e598e41c9742d4c1a956350b0706c2e4d068cc6c109546e490b09259954cc6c2400060b1b0141a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a204 : K 204 12 0x9e50c126153a806271430482c6c2c0508a5d53048cc6d0ccc209742c12331b0410c0800200136801a0b9a412 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a216 : K 216 12 0x289030000160142800649b40c0285009858112e8d82534cca0a2180531a26d9a6819f4359742c120006 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a228 : K 228 12 0x15c8160ae536814aa6103600ae457a0800299134ab92b506f5490c0016ac42fab44d32ed52863b26742428691206d4b509124da06358402fc84282d14e8012005320500a540a44108014cca91d51a2043d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a240 : K 240 12 0x331b0402c08a2671331b0900000384b4a280682c0810c0a05520783ab62abd08c15681e03ed82a4423530b531d422 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a252 : K 252 12 0x3ac9ba6e5b642c30b86ddb66d5b46c901002d4c75068cc6c10b340a730214c08430202d4c750b0882ec90486c08 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a264 : K 264 12 0x14c2c6c05091cee13306add1bb341cb554c12b450c120b1b0414ee90b068cc6c100bb954c1a331b040000bb6412 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a276 : K 276 12 0xc25429ad015ba2029935202900c2412c154a9a55fa000d06857c80680bd408e0b78b0126202d0b0212d001f7edf24c4bd6f1a367508a6210000b923483bb412d28a118148811 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a288 : K 288 12 0x10c0ac571133c34cc2e430202c2c10331b040cc6c10c45ac12331b0430d6b5333088cc6c10002002 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a300 : K 300 12 0x60ac640318c8988c04230b023150290c080b020cc6c100b020cc6e9d9e42400102c081b128a01a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a312 : K 312 12 0x150bb32e83792864863608000936cba668612016051b900705eb9081900b530500086b0b1b0bc742c0c2407ba200d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a324 : K 324 9 0xcb40b0502c08cb403000ca415e94c222b10b1b0bcc42e0ae465201e43cb4cc6c2210c4baad55299483a = true := by decide +kernel
theorem A : ∀ i t, g9u1p2 i = some t → ¬Fits t := afterBank (joinSafe (joinSafe (joinSafe (joinSafe (S a0) (joinSafe (S a12) (S a24))) (joinSafe (joinSafe (S a36) (S a48)) (joinSafe (S a60) (S a72)))) (joinSafe (joinSafe (S a84) (joinSafe (S a96) (S a108))) (joinSafe (joinSafe (S a120) (S a132)) (joinSafe (S a144) (S a156))))) (joinSafe (joinSafe (joinSafe (S a168) (joinSafe (S a180) (S a192))) (joinSafe (joinSafe (S a204) (S a216)) (joinSafe (S a228) (S a240)))) (joinSafe (joinSafe (S a252) (joinSafe (S a264) (S a276))) (joinSafe (joinSafe (S a288) (S a300)) (joinSafe (S a312) (S a324))))))
end g9u1m2
abbrev g9u1l2 := g9u1m2.A
namespace g9u1m1
abbrev K := chunk g9u1h g9u1p1 g9u1p2 9 1
theorem S {i n v} (h : K i n v = true) : Safe g9u1p1 i n := chunkSafe g9u1l2 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 12 0x7f47e41f53e27b4467a4f29e11dd0ec9d53a239a724e29c137a6e4da818991a581191918189d0336256464676764746a89507acc9ad2b3520d29a133a0cc995322634ec4cec8c4c0c8cec0c4cb6918910727626624149595a406156c6042fa065e40c4c0cba81898197103233b03137b7b3b132da465606560680169232ca06584ec4c0c0cececec4c4c0c4c8c4d8cac0c0cb915d15902caa9595114d0a4945130303132824f42b2b13a0a4acad8cacad8d8cad02139135009892d25206494908981898191d7b2b2b7b2b632b4b032325656567988a888821a1092b20a064047e826067606c656f6f656f63e40c8c0d8d8ce90f50f10076958e92b1ca963840c4cac6e8181a58d9031aaf6c65656f656f696563440c8e6c66819595a923258c6286085e8b916a2c4568a914a1423b230313234b13a2640c4c4a89123234b002469696469a08d2b112462148c40b587d0313230f20626c61d40c4c0c4c0c8c8d8c8d2c8cac8d050e21b43480ca1842e8590550289184d2b0920228413b233b0307a0e41a83105a0a4ec12821034b23639b2b9b4b4b5c00e81902a044068180900a26060606c6560606964647360066c8c8cd8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : K 12 12 0x58181898581972970add2d9018181819b923033b13035aab440c0ccccd3a9d898181248d0dad9668b240d6281819d918989818989ac10357a069606ae40cac0cac0ced1b5b56a15881aad03033b233b2b23035b133b13034b034b0355206a940cea0b0354206a744ccccc4cec0cec0c4cec8c0ced8cac0c0cb65353206a554c8d48851a08c8cdc81918981819d81a892b23033b4b2822023c1acad42850213e91a79034ea5646765626465676464f43f49c48c4c0cec4d2c8c8c0d106b5b4da13481a6503033b2b233b23233b13033b032308a76069840cac0cea73234ba06964ed2a83b233b4b132303234b234b131303033b23134b082c69440c0d0a0b49a069242d22a4123d0181898181899d9191a58981898191a5818989a013d06d1ca3503462068b40d1481819dad9d898189818981a581a25034b0344206067682a1d5b43210a81a1103035b2b23133b5b5b035b130303034b032303131339d06ada090340a0626804ed6c0d6c4c0c0c0d2c0c8c0c0cecbc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a24 : K 24 12 0x18185818189cb59433e4facf532a9e29da1606573a672ce10396b2944e3ac691d0b61522a1403c26a418a0d258e6ead81ccd8b0346525c81898189818981cd9034b032b2b2b2b32a6acd196b3362d0dceb5d13430139933140c4e60cbd033ba25ccb518212c8e5898d2b2b95a48530952072944c0d0e50a18989c9d03033b93226060696772544c8e48819da5b1c8d132b912060695c617baa60646267d40e4289c217f22f48e4095c7d8f31d4461843005feb996fa01d934a2b432a611c636c698ca4618830f5ecb957223594258c2b9566876462606754e88d098114d10d45d8b232b1544c062a430c397b31448e2681b4512622c218830f5fac397ea0270d618819dc2d85206c646760709610c1d8330545a95c1181a069840980b005febd97eafe5fab8d6aab8409bf17da0606fa5f29d9cd0f84c6819dbdd7b2c6f54ac02a70de576bd10b79a060309859581b1bc917af148cf0496cc58ebbd772ed5d8bad7523a5742e75ccb9572238d6f2cc592b215ba56a51aa0536a554824323926742924c45282e8590158e5c4b853811be86f256b6ba59ab791303130338a0a292d1303632b0aa0452c8d2c0da8ae9479bab716dada5b2b616bad65aab312b5b632d458cad908f409b4d6920606d15a0819c10c656060628433d16ace4ad9ab3160996b2964ac8574b1963ac644d8ab11030361ac240cde860a4840c0d2d80afd035f2bd5788055daba540 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a36 : K 36 6 0x8606360616060626a646469616074c696d1943a2a361666ef5c4816363616a6d6d6e6163687506a754668ad01331b1b0b836b6b73331ba5349672cdd9ab2a63ec71893025dcb856eacb4fe9ad30a5a4ae93922a3d46488d0e20758fa32874556e0c0ddabad1b682d0c0d6d6c0c8cad6c8d22a395b5b1303130313034b034b03a42074740d469c2b73440e3cc6d88b015d8ba9702dc5b4b29a334268a9f92b5b232b24d4888f1035b035b632b0da0658d6d8d6e88add0d5b6406d6e0d0c4d0c2c6e8489818981a581a581d05032b032b82ccc0d0c0d0dd2b650303a022606062676460676473f40c0cc4 = true := by decide +kernel
theorem A : ∀ i t, g9u1p1 i = some t → ¬Fits t := afterBank (joinSafe (joinSafe (S a0) (S a12)) (joinSafe (S a24) (S a36)))
end g9u1m1
abbrev g9u1l1 := g9u1m1.A
namespace g9u1m0
abbrev K := chunk g9u1h g9u1p0 g9u1p1 6 1
theorem S {i n v} (h : K i n v = true) : Safe g9u1p0 i n := chunkSafe g9u1l1 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : K 0 1 0x296867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a49484746454443424140550 = true := by decide +kernel
theorem A : ∀ i t, g9u1p0 i = some t → ¬Fits t := afterBank (S a0)
end g9u1m0
abbrev g9u1l0 := g9u1m0.A
theorem bound9 : ¬Fits (rootState 9 10) := g9u1l0 0 _ (by decide +kernel)
end FreeCatalogue
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Front
open SixInputPrefix MorningSuffix Scheduled CircuitNormalization PEqualNP.MetaComplexity
theorem rootBudget {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 7 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have test : Matrix.binateClique (rootState 6 u).words (SixInputCompact.wordsFor roots 19) (rootState 6 u).bin = true :=
      (by decide +kernel : Matrix.binateClique roots (SixInputCompact.wordsFor roots 19) 6 = true)
    exact Matrix.binateClique_sound test ⟨b,u,by change b ≤ 6; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 1) (xs := [11,27,31]) run (by decide)
    have two : successiveDrops target 1 [11,27,31] = 2 := by decide
    rw [two] at bound
    by_contra! low
    have h : u = 0 ∨ u = 1 := by omega
    rcases h with hu | hu <;> simp_all
theorem coreLower (s : Nat) (has : HasCircuitSize 5 (fun x : Fin 5 → Bool => (185275230 : Nat).testBit (tableIndex x)) s) : 13 ≤ s := by
  obtain ⟨C,fan,size,ev⟩ := has
  have sampleTarget : ∀ r : Fin 32, target.testBit (tableIndex (fun i : Fin 5 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 32) : C.eval (sample i) = target.testBit i.val :=
    (ev _).trans (sampleTarget i)
  obtain ⟨b0,u0,total,base⟩ := initial fan rep
  obtain ⟨b,u,tally,run⟩ := schedule base
  obtain ⟨hb,hu⟩ := rootBudget (forget run)
  by_contra! low
  have signed : b=10 := by
    by_contra ne
    have le : b≤9 := by omega
    obtain ⟨k,kl,free⟩ := FreePhase.root (forget run)
    have rawOK : ∀ w∈roots, FreePhase.Good w := by unfold FreePhase.Good Valid; decide
    exact FreeCatalogue.bound9 ⟨rfl,fun w mem => rawOK _ (List.mem_toFinset.mp mem),k,by change k≤9; omega,free⟩
  subst b
  exact bound10 ⟨10,u,by rfl,by change u ≤ 2; omega,run⟩
end PEqualNP.Outside.V_meta_127808__k14.Front

namespace PEqualNP.Outside.V_meta_127808__k14.Elim

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity


def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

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

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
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

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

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

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)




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
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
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
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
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
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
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
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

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
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2


def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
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

theorem gate_elim_one (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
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
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ s := by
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
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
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
    refine ⟨acc.2.length, hlen, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

abbrev table (n mask : Nat) : (Fin n → Bool) → Bool := fun x => mask.testBit (tableIndex x)

end PEqualNP.Outside.V_meta_127808__k14.Elim

namespace PEqualNP.Outside.V_meta_127808__k14.Relabel
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def idx {n : Nat} (p : Fin n → Fin n) (i : Nat) : Nat :=
  if h : i < n then (p ⟨i,h⟩).val else i

def gate {n} (p : Fin n → Fin n) (g : Gate) : Gate := ⟨g.op, g.inputs.map (idx p)⟩

theorem getD_eq {n} (p : Fin n → Fin n) (x : Fin n → Bool) (w : List Bool) (i : Nat) :
    (List.ofFn (fun j => x (p j)) ++ w).getD i false =
    (List.ofFn x ++ w).getD (idx p i) false := by
  by_cases h : i < n
  · simp only [idx, dite_eq_left h]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simpa using h), List.getElem?_append_left (by simp)]
    simp [h]
  · simp only [idx, dite_eq_right h, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt h),
        List.getElem?_append_right (by simpa using Nat.le_of_not_gt h)]
    simp

def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w

theorem simulate {n} (p : Fin n → Fin n) (x : Fin n → Bool) :
    ∀ (gs : List Gate) (w : List Bool), ∃ t : List Bool,
      run gs (List.ofFn (fun j => x (p j)) ++ w) = List.ofFn (fun j => x (p j)) ++ t ∧
      run (gs.map (gate p)) (List.ofFn x ++ w) = List.ofFn x ++ t := by
  intro gs; induction gs with
  | nil => intro w; exact ⟨w,rfl,rfl⟩
  | cons g gs ih =>
    intro w
    let v := g.op.eval (g.inputs.map fun i => (List.ofFn x ++ w).getD (idx p i) false)
    have eqv : g.op.eval (g.inputs.map fun i => (List.ofFn (fun j => x (p j)) ++ w).getD i false) = v := by
      dsimp [v]; congr 1; apply List.map_congr_left; intro i _; exact getD_eq p x w i
    obtain ⟨t,ha,hb⟩ := ih (w ++ [v])
    refine ⟨t, ?_, ?_⟩
    · change run gs ((List.ofFn (fun j => x (p j)) ++ w) ++ [_]) = _
      simpa only [eqv, List.append_assoc] using ha
    · change run (gs.map (gate p)) ((List.ofFn x ++ w) ++ [_]) = _
      simpa [gate, v, List.map_map, Function.comp_def, List.append_assoc] using hb

theorem relabel {n t} (p : Fin n → Fin n) {f : (Fin n → Bool) → Bool} (h : HasCircuitSize n f t) :
    HasCircuitSize n (fun x => f (fun j => x (p j))) t := by
  obtain ⟨C, hf, hs, he⟩ := h
  refine ⟨⟨C.gates.map (gate p), idx p C.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0,hg0,rfl⟩ := List.mem_map.mp hg
    simpa [gate] using hf g0 hg0
  · simpa [Circuit.size] using hs
  · intro x
    obtain ⟨w,ha,hb⟩ := simulate p x C.gates []
    rw [List.append_nil] at ha hb
    change _ = f (fun j => x (p j))
    rw [← he (fun j => x (p j))]
    change (run (C.gates.map (gate p)) (List.ofFn x)).getD (idx p C.output) false =
      (run C.gates (List.ofFn (fun j => x (p j)))).getD C.output false
    rw [ha,hb]; exact (getD_eq p x w C.output).symm
end PEqualNP.Outside.V_meta_127808__k14.Relabel

namespace PEqualNP.Outside.V_meta_127808__k14.Combine
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds PEqualNP.Outside.V_meta_127808__k14.Elim
def perm : Fin 6 → Fin 6 := ![0,1,5,2,4,3]
theorem project {s : Nat} (hs : HasCircuitSize 6 (table 6 122460525706499566) s) :
    ∃ u, u + 1 ≤ s ∧ HasCircuitSize 5 (table 5 185275230) u := by
  have hre := PEqualNP.Outside.V_meta_127808__k14.Relabel.relabel perm hs
  have ident : (fun x : Fin 6 → Bool => table 6 122460525706499566 (fun j => x (perm j))) = table 6 795751053933810526 := by
    funext x
    exact (by decide +kernel : ∀ x : Fin 6 → Bool, table 6 122460525706499566 (fun j => x (perm j)) = table 6 795751053933810526 x) x
  rw [ident] at hre
  have dep : ∃ x : Fin 6 → Bool, table 6 795751053933810526 (Function.update x (Fin.last 5) (!x (Fin.last 5))) ≠ table 6 795751053933810526 x :=
    ⟨fun i => (16 : Nat).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 5 → Bool, table 6 795751053933810526 (Fin.snoc y true) ≠ table 6 795751053933810526 (Fin.snoc y' true) :=
    ⟨fun i => (1 : Nat).testBit i.val, fun i => (0 : Nat).testBit i.val, by decide +kernel⟩
  have eq : (fun y : Fin 5 → Bool => table 6 795751053933810526 (Fin.snoc y true)) = table 5 185275230 := by
    funext y
    exact (by decide +kernel : ∀ y : Fin 5 → Bool, table 6 795751053933810526 (Fin.snoc y true) = table 5 185275230 y) y
  simpa only [eq] using gate_elim_one 5 (table 6 795751053933810526) true s dep nc hre
end PEqualNP.Outside.V_meta_127808__k14.Combine

namespace PEqualNP.Outside.V_meta_127808__k14.Witness
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def circuit : Circuit := {
  gates := [⟨.and, [2, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [3, 11]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.or, [16, 3]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [17, 18]⟩]
  output := 19 }
theorem upper : HasCircuitSize 6 (fun x : Fin 6 → Bool => (122460525706499566 : Nat).testBit (tableIndex x)) 14 := by
  refine ⟨circuit, ?_, by decide, ?_⟩
  · intro g hg
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst g <;> simp
  · decide +kernel
end PEqualNP.Outside.V_meta_127808__k14.Witness

theorem PEqualNP.Outside.V_meta_127808__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (122460525706499566 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (122460525706499566 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_127808__k14.Witness.upper, ?_⟩
  intro s hs
  obtain ⟨u, hu, core⟩ := PEqualNP.Outside.V_meta_127808__k14.Combine.project hs
  have h := PEqualNP.Outside.V_meta_127808__k14.Front.coreLower u core
  omega
