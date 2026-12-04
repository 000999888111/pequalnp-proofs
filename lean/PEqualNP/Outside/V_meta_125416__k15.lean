import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125416__k15_aux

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
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 12718920155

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
lemma hGOAL_eq : enc (allCells.map (fun p => (12718920155 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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

theorem prove_rootFree {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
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
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

theorem filter_reqIn_nil (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => reqIn M [] l && p l) = L.filter p := by
  have h : (fun l => reqIn M [] l && p l) = p := by
    funext l; simp [reqIn]
  rw [h]

theorem prove_submatA {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K := by
  refine subRefuteFrom_of_rootFree (prove_rootFree (req := []) hchk hL ?_)
  rw [filter_reqIn_nil]; exact hRoots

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

theorem prove_submatAS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  prove_submatA (checkNodeA_mk hchk) hL hRoots

theorem prove_rootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFree (checkNodeA_mk hchk) hL hRoots

theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl

theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)

/-! ## freek15 additions (type-free, free NOT): packed transports, Bool batches, root expansion -/

/-- packed swap list: each swap (a,b) is one base-4096 digit `1 + 64*a + b` (a b < 64), least significant first;
a zero digit ends the list. -/
def unpackSwF : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, h =>
    if Nat.beq (Nat.mod h 4096) 0 then []
    else (Nat.div (Nat.sub (Nat.mod h 4096) 1) 64, Nat.mod (Nat.sub (Nat.mod h 4096) 1) 64) :: unpackSwF n (Nat.div h 4096)

abbrev unpackSw (h : ℕ) : List (ℕ × ℕ) := unpackSwF 96 h

/-- one transport side condition as a Bool (the three side goals of `transportA`). -/
def chkTr (xs : List (ℕ × ℕ)) (M M' : ℕ) (A A' : List ℕ) : Bool :=
  Nat.beq (permGateWord xs M) M' &&
  Nat.beq (permGateWord xs (Nat.land TARGET_FULL M)) (Nat.land TARGET_FULL M') &&
  decide ((avMA M A).image (permGateWord xs) = avMA M' A')

theorem transportP (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (h : chkTr xs M M' A A' = true) (hs : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  unfold chkTr at h
  simp only [Bool.and_eq_true, Nat.beq_eq, land_eq, decide_eq_true_eq] at h
  exact transportA xs h.1.1 h.1.2 h.2 hs

/-- projections out of a `&&`-batched Bool fact (`a && b` is left-nested by the parser). -/
theorem andL {a b : Bool} (h : (a && b) = true) : a = true := (Bool.and_eq_true a b).mp h |>.1
theorem andR {a b : Bool} (h : (a && b) = true) : b = true := (Bool.and_eq_true a b).mp h |>.2

/-- input-set weakening as a Bool side condition (same as `subRefuteFrom_mono`). -/
theorem weakA {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (hs : SubRefuteFrom M A' k) : SubRefuteFrom M A k := subRefuteFrom_mono h hs

/-- root expansion (odinfree `l4`): a root list L at fuel k+3 is refuted when no state of L is a goal and every
child state (`kidsL` at k+2, in `List.flatMap` order) is refuted at fuel k+2. The child list can be chunked with
`all_first` / `all_next`, and expanded again. -/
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

/-! h3: fast root enumeration (rootsF_eq: same list as sublists.filter okRoot) -/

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

theorem okRoot_len {m60 guard binit k : ℕ} {l : List W} (h : okRoot m60 guard binit k l = true) :
    l.length ≤ k + 1 := by
  unfold okRoot at h
  simp only [Bool.and_eq_true] at h
  exact Nat.le_of_ble_eq_true h.1.1.1.2

theorem okRoot_cuts {m60 guard binit k : ℕ} {l : List W} (h : okRoot m60 guard binit k l = true) :
    ncuts (!Nat.beq l.length (k + 1)) l = m60 := by
  unfold okRoot at h
  simp only [Bool.and_eq_true] at h
  exact Nat.eq_of_beq_eq_true h.1.2

theorem cuts_bound {dd : Bool} {x acc rv : List W} (hx : ∀ w ∈ x, w ∈ rv) (r : ℕ)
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

theorem rGo_eq (M m60 guard binit k : ℕ) (q : List ℕ) :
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

theorem rootsF_eq (M : ℕ) (q : List ℕ) (m60 guard binit k : ℕ) (inpw : List W) :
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
  let P := (List.range NM).filter fun b => M.testBit b && target.testBit b
  let Q := (List.range NM).filter fun b => M.testBit b && !target.testBit b
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkWF P Q (2 ^ Q.length) lanes)

theorem enc_append (l1 l2 : List Bool) : enc (l1 ++ l2) = enc l1 + 2 ^ l1.length * enc l2 := by
  induction l1 with
  | nil => simp [enc]
  | cons b l ih => simp only [List.cons_append, enc, ih, List.length_cons, pow_succ]; ring

theorem enc_replicate (n : ℕ) (b : Bool) : enc (List.replicate n b) = (Bool.rec 0 (2 ^ n - 1) b : ℕ) := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    rw [List.replicate_succ, enc, ih, pow_succ]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    cases b <;> simp <;> omega

theorem encF_eq (w : ℕ) (Q : List ℕ) : encF w Q = enc (Q.map w.testBit) := by
  induction Q with
  | nil => rfl
  | cons q Q ih => simp only [List.map_cons, enc]; rw [← ih]; rfl

theorem loF_eq (w : ℕ) (P Q : List ℕ) :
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

theorem hiF_eq (w : ℕ) (P Q : List ℕ) :
    hiF (encF w Q) (2 ^ Q.length) P = hiOf (P.flatMap fun p => Q.map fun q => (p, q)) w := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    have e : ((p :: P).flatMap fun p => Q.map fun q => (p, q)).map (fun pq => w.testBit pq.2) =
        Q.map w.testBit ++ (P.flatMap fun p => Q.map fun q => (p, q)).map (fun pq => w.testBit pq.2) := by
      simp [List.flatMap_cons, List.map_append, List.map_map, Function.comp_def]
    unfold hiOf; rw [e, enc_append, List.length_map, ← encF_eq]
    unfold hiOf at ih; rw [← ih]; rfl

theorem mkInpwF_eq (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    mkInpwF M target lanes A = mkInpwA M target lanes A := by
  unfold mkInpwF mkInpwA
  simp only
  congr 1
  funext y
  unfold mkWF mkW mkPairs
  rw [loF_eq, hiF_eq]

theorem prove_rootFreeF {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (rootsF M req m60 guard binit K (mkInpwF M target lanes A)).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFreeS hchk hL (by rw [← rootsF_eq, ← mkInpwF_eq]; exact hRoots)

theorem prove_submatAF {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (rootsF M [] m60 guard binit K (mkInpwF M target lanes A)).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  prove_submatAS hchk hL (by rw [← filter_reqIn_nil M (okRoot m60 guard binit K), ← rootsF_eq, ← mkInpwF_eq]; exact hRoots)

theorem N {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ} (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true) (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1)) (hRoots : (rootsF M req m60 guard binit K (mkInpwF M target lanes A)).all (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) : RootFree M A K req:=prove_rootFreeF hchk hL hRoots
theorem O {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true) (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1)) (hRoots : (rootsF M [] m60 guard binit K (mkInpwF M target lanes A)).all (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) : SubRefuteFrom M A K:=prove_submatAF hchk hL hRoots
abbrev X (M:ℕ) (A:List ℕ) (k:ℕ):Prop:=SubRefuteFrom M A k
abbrev T (M:ℕ) (A:List ℕ) (K:ℕ) (q:List ℕ):Prop:=RootFree M A K q
theorem U (xs:List (ℕ×ℕ)) {M M2 k:ℕ} {A A2:List ℕ} (h:chkTr xs M M2 A A2=true) (hs:SubRefuteFrom M2 A2 k):SubRefuteFrom M A k:=transportP xs h hs
theorem Y (am:ℕ) {M k:ℕ} (h:SubRefuteFrom M INP_ALL k):SubRefuteFrom M (inpA am) k:=subRefuteFrom_of_full am h
theorem Z {M k:ℕ} {A A2:List ℕ} (h:A.all (fun a=>A2.contains a)=true) (hs:SubRefuteFrom M A2 k):SubRefuteFrom M A k:=weakA h hs
theorem B (w:ℕ) {M K:ℕ} {A A2 q:List ℕ} (hA:A.all (fun a=>a==w||A2.contains a)=true) (h1:RootFree M A2 K q) (h2:RootFree M A K (w::q)):RootFree M A K q:=rootFree_split w hA h1 h2
theorem E {α:Type} {P:α→Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l, P x):∀ x ∈ a::l, P x:=bc ha hl
theorem J {α:Type} {P:α→Prop}:∀ x ∈ ([]:List α), P x:=ball_nil
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=andL (andL (andL h))
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=andR (andL (andL h))
theorem F {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=andR (andL h)
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=andR h
abbrev Rt (M t:ℕ) (L:List (ℕ×ℕ)) (A:List ℕ) (m g b K:ℕ):List St:=rootsF M [] m g b K (mkInpwF M t L A)
abbrev Rq (M t:ℕ) (L:List (ℕ×ℕ)) (A q:List ℕ) (m g b K:ℕ):List St:=rootsF M q m g b K (mkInpwF M t L A)
abbrev Fn (M t n m g K:ℕ) (s:St):Bool:=!noptF M t n m g K s.ls s.pz s.ws
abbrev A0:=1863687
abbrev A4:=5857302
abbrev AW:=3461133
abbrev AX:=7987230
abbrev AY:=7190208
abbrev AZ:=1331205
abbrev EA:=732868608
abbrev EB:=903089525
abbrev EC:=630458725
abbrev ED:=426088000
abbrev EE:=426086400
abbrev EF:=639258627
abbrev EG:=453097152
abbrev EH:=869010675
abbrev EI:=771943342
abbrev EJ:=494143325
abbrev Ef:=839068850
abbrev Eg:=671252520
abbrev Eh:=671091240
abbrev Ei:=687868480
abbrev Ej:=715825194
abbrev Ek:=392000960
abbrev El:=664535079
abbrev Em:=238551054
abbrev En:=511180830
abbrev Eo:=647651366
abbrev Ep:=119304192
abbrev Er:=771940398
abbrev Es:=596523200
abbrev Et:=939524152
abbrev Eu:=251720655
abbrev Ev:=503441310
abbrev Ew:=443129856
abbrev Ex:=855846963
abbrev Ey:=788532207
abbrev Ez:=800852975
abbrev l3:=0x7ffffffffffffffffffffff
abbrev l5:=0xfffffffffffffffffffffffff
abbrev l7:=32723558430
abbrev l8:=0x40839a3024543e058c51e4865647096036e11852630df
abbrev l9:=4363141380
abbrev lA:=68719476735
abbrev lB:=0x7fffffffffffffff
abbrev lC:=788724719
abbrev lE:=0xfffffffffffffffffffffffffffffffffffffff
abbrev lF:=0x7ffffffffffffffffffffffff
abbrev lH:=66537656189
abbrev lJ:=1090785345
abbrev lK:=34905131040
abbrev lM:=32220241950
abbrev lN:=0xffffffffffffffffffffffffffffffff
abbrev lO:=66537902141
abbrev lQ:=64340868859
abbrev lT:=31146233885
abbrev lU:=8726282760
abbrev lV:=0xffffffffffffffff
abbrev lW:=25088062935
abbrev lX:=33294251999
abbrev lY:=385971671
abbrev lZ:=17452565520
abbrev lw:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev lx:=0xffffffffffffffffffffffff
abbrev ly:=0x3fffffffffffffffffffffffffffffffffffff
abbrev lz:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev m3:=33294251968
abbrev m8:=62159588985
abbrev mH:=855850227
abbrev mI:=664697319
abbrev mL:=32715694110
abbrev mQ:=637686219
abbrev mR:=151038500
abbrev mS:=0x601230a101f1640e2
abbrev mU:=25088061463
abbrev mV:=16515072
abbrev mX:=12718920155
abbrev mY:=56000556580
abbrev ma:=0xffffffffffffffffffffffffffffffffffff
abbrev ml:=766958445
abbrev mm:=1056964608
abbrev mo:=0xfffffffffffffff
abbrev ms:=2233928386592
abbrev mt:=33806219231
abbrev mu:=67645734912
abbrev mv:=766774125
abbrev mx:=2181570690
abbrev my:=766955565
abbrev n3:=30534533148
abbrev n6:=10537357337
abbrev n7:=56000544804
abbrev n8:=12650221787
abbrev n9:=51690647072
abbrev nC:=587345955
abbrev nJ:=62292467770
abbrev nK:=30072225820
abbrev nO:=869216307
abbrev nQ:=721599211
abbrev nc:=64356331579
abbrev nd:=31146235741
abbrev nf:=0xfffffffffffffffffffff
abbrev ng:=922975735
abbrev nj:=8521760
abbrev nl:=0x41259871e28c0601240a101f1630e2
abbrev nq:=545392672
abbrev nt:=10537140569
abbrev nu:=56000515620
abbrev nv:=258048
abbrev o0:=687868521
abbrev o1:=664694823
abbrev o2:=0x820820820820820
abbrev oA:=31146235712
abbrev oB:=21496079364
abbrev oC:=11812819419
abbrev oD:=21481432580
abbrev oJ:=0x820820820820
abbrev oM:=0x4f65b1c94d57e134311115075c2ca5d68e244400d
abbrev oN:=27917395584
abbrev oO:=32220241920
abbrev oP:=22900901205
abbrev oQ:=11108171802
abbrev oR:=21615386628
abbrev oS:=49085337600
abbrev oV:=3591983571
abbrev oW:=0x3464023853044433c14c35865024815c554465e71e69e61c1c52832061842c22417e48a48247a2
abbrev oZ:=822086769
abbrev ob:=0x7fffffffffffff
abbrev oh:=11451115
abbrev oq:=596520960
abbrev os:=654473703
abbrev ot:=30072225792
abbrev ou:=30064772892
abbrev ov:=0x8c67818447c2885803
abbrev ow:=34359738367
abbrev oy:=63250341946
abbrev oz:=31146116957
abbrev p0:=30534534940
abbrev p3:=23628177430
abbrev p4:=28353601536
abbrev p5:=251719695
abbrev p6:=30064885788
abbrev p7:=10739073050
abbrev p8:=21481168900
abbrev p9:=161745444
abbrev pA:=26172456984
abbrev pB:=22900901184
abbrev pC:=61069066296
abbrev pD:=0x75d2cb8e31455d7451
abbrev pE:=32212379550
abbrev pF:=55616679987
abbrev pG:=65446871100
abbrev pH:=62277267130
abbrev pI:=31632774976
abbrev pJ:=587348160
abbrev pK:=318846144
abbrev pL:=9150170671482912
abbrev pM:=630607909
abbrev pQ:=0x6d969a0cd01008e04f11115255351425018d20f1ce2912d284d79080e7cf8918d2
abbrev pU:=570564642
abbrev pV:=620759397
abbrev pW:=27924209664
abbrev pX:=44711283264
abbrev pY:=21481422852
abbrev pZ:=40812306432
abbrev pv:=2080
abbrev px:=30072111132
abbrev py:=22906404885
abbrev q1:=0x6d65500411c76534cd3597df71759160d48d69550f7585d2
abbrev q2:=1039650877
abbrev q5:=3670030
abbrev q6:=25082032151
abbrev q7:=22906404864
abbrev q8:=38168309760
abbrev q9:=20719939584
abbrev qA:=27263078400
abbrev qB:=31625054016
abbrev qD:=32212379520
abbrev qE:=27262977600
abbrev qF:=10383399
abbrev qG:=61069069880
abbrev qH:=0x5d775d8e34512cb145
abbrev qJ:=31632656221
abbrev qK:=59070443575
abbrev qM:=133152
abbrev qN:=0xa10600e216412301f
abbrev qO:=0x20820820820820820
abbrev qR:=323825664
abbrev qS:=681574440
abbrev qT:=218104653
abbrev qU:=391999488
abbrev qV:=889195893
abbrev qW:=391999511
abbrev qX:=4294967295
abbrev qY:=12247086
abbrev qZ:=0xffffffffffff
abbrev qa:=49085156160
abbrev qb:=28998219456
abbrev qc:=0x5cc75250968f4c71d364d3597df04159328771940d89f10148760d54a6d0
abbrev qd:=0x69d08b10914c0070ca048517391823
abbrev qe:=0x6d00411c764d4d33597df71168f752
abbrev qf:=0x40d59364870768960b74c6ca10189f
abbrev qg:=0x1c771168f75264d60e6d04d30417df
abbrev qh:=11983725
abbrev ql:=352322880
abbrev qm:=579477504
abbrev qn:=704815146
abbrev qo:=630456357
abbrev qp:=749731884
abbrev qq:=9664811033
abbrev qr:=783999022
abbrev qs:=323826880
abbrev qt:=855641331
abbrev qu:=605028681
abbrev qv:=937393655
abbrev qw:=3408717
abbrev qx:=7722845
abbrev qy:=60129771576
abbrev qz:=28353495040
abbrev r3:=40358903808
abbrev r4:=0x1931d42152562972d8
abbrev r5:=31146233856
abbrev r6:=18538893312
abbrev r7:=26843648000
abbrev r8:=29444124672
abbrev r9:=14176748352
abbrev rA:=234938382
abbrev rB:=306782208
abbrev rC:=0x5984948a47a071275160e64d68f6d028c188106002
abbrev rD:=11182122
abbrev rF:=117469191
abbrev rG:=285213777
abbrev rI:=754977645
abbrev rJ:=698781737
abbrev rK:=0x31f42289028a59671c1043617cf1c94d565b043464
abbrev rL:=639259075
abbrev rN:=605180233
abbrev rO:=161778212
abbrev rP:=0x6dd69a0c508255751424b20885178d80e7cf8908d2
abbrev rQ:=0x54a50958b4c75cc4880413dc39b41d35945e31a7df
abbrev rS:=801042479
abbrev rT:=0x417df68f75264d60e6d07115095cc4c748854a58b
abbrev rV:=1048575
abbrev rW:=3591983123
abbrev rX:=4032
abbrev rZ:=0x6d071164e68f75260d
abbrev ra:=30534534912
abbrev rb:=50164067200
abbrev rc:=12180345307
abbrev rd:=21625873924
abbrev re:=30064887580
abbrev rf:=25769902104
abbrev rg:=15032386432
abbrev rh:=49073359680
abbrev ri:=0x6037557096e164f7848d688a7d01852d71d115304d4d2
abbrev rj:=32723558400
abbrev rk:=53435433009
abbrev rl:=53448278065
abbrev rm:=64440483900
abbrev rn:=44722196480
abbrev ro:=31625170973
abbrev rp:=31632773149
abbrev rq:=25088061440
abbrev rs:=21496078340
abbrev rz:=100687878
abbrev s3:=5857280
abbrev s4:=16788512
abbrev s5:=10117120
abbrev s6:=0x58371b40f1158a12895c64c2544481
abbrev s7:=0x41259828c0a101f1240e216306071e
abbrev s8:=6124992
abbrev s9:=1863680
abbrev sB:=46892494848
abbrev sC:=25082033600
abbrev sD:=11812819392
abbrev sE:=21481432576
abbrev sF:=117469184
abbrev sG:=553785408
abbrev sH:=839061715
abbrev sI:=605179913
abbrev sJ:=161775652
abbrev sK:=783810606
abbrev sL:=738200364
abbrev sM:=302064768
abbrev sN:=755161965
abbrev sO:=654313959
abbrev sP:=460173312
abbrev sQ:=732868651
abbrev sR:=906187219
abbrev sW:=7518056448
abbrev sX:=195567
abbrev sY:=9664811353
abbrev sc:=0x5988a471e28c412106
abbrev sd:=0x14344f75b8e15d52c9
abbrev se:=0x54a50958b4c85cc487
abbrev sf:=30541873180
abbrev sg:=0x55724b0c53d16dd863
abbrev sh:=11106598938
abbrev si:=21609095172
abbrev sj:=28353601562
abbrev sk:=27269632000
abbrev sl:=11799405
abbrev sn:=31632656192
abbrev so:=57811402805
abbrev sp:=22906490901
abbrev sq:=0x820820820820820820
abbrev sr:=25438244
abbrev ss:=47994372096
abbrev su:=65514246013
abbrev sv:=62174531193
abbrev sw:=12650745883
abbrev sx:=51705585696
abbrev sy:=21481424388
abbrev t0:=83886405
abbrev t1:=13312050
abbrev t4:=16786436
abbrev t5:=143395
abbrev t6:=29630496
abbrev t7:=10791456
abbrev tA:=22900899840
abbrev tB:=44023582720
abbrev tC:=20406153216
abbrev tD:=13962052416
abbrev tE:=13962104832
abbrev tF:=15267266560
abbrev tG:=15036112896
abbrev tH:=40349206848
abbrev tI:=22900899861
abbrev tJ:=20724920320
abbrev tK:=31625054045
abbrev tL:=57797512565
abbrev tM:=16110060480
abbrev tN:=28991141568
abbrev tO:=62159818809
abbrev tP:=61083746360
abbrev tQ:=22554083349
abbrev tR:=65431146300
abbrev tS:=44034333248
abbrev tT:=28998219483
abbrev tU:=41886314496
abbrev tV:=49073544000
abbrev tX:=9318435
abbrev tY:=262143
abbrev tZ:=11714604
abbrev ta:=0x31150948b58754a5cc4c80057a361d
abbrev tb:=0x3434053823014463c44d565b1c97e1
abbrev tc:=14377014
abbrev td:=0x2832052c61c218124471b40f5958a1
abbrev te:=0x3117a319d49760b0051da21b25c2de
abbrev tg:=0x2cb0a10600e216312401f4515d775d
abbrev th:=16788516
abbrev ti:=0x5234665e7e44d81cc00d1110d008f
abbrev tj:=477102108
abbrev tk:=688033833
abbrev tm:=687865897
abbrev tn:=369185235
abbrev tp:=352321557
abbrev tq:=357827925
abbrev tr:=596520995
abbrev ts:=839585811
abbrev tu:=0x3fffffffffffff
abbrev tv:=494260253
abbrev tw:=570560715
abbrev tx:=151038496
abbrev tz:=392000983
abbrev uB:=5324820
abbrev uC:=183084
abbrev uD:=174762
abbrev uE:=178923
abbrev uF:=5059776
abbrev uH:=191406
abbrev uJ:=2145
abbrev uK:=3993615
abbrev uf:=587204800
abbrev ug:=340787220
abbrev uh:=91542
abbrev ui:=318844928
abbrev uj:=822083633
abbrev uk:=620759360
abbrev ul:=852172850
abbrev um:=374956054
abbrev un:=834931825
abbrev uo:=721596459
abbrev up:=486541149
abbrev uq:=620910949
abbrev ur:=0x820820820820820820820
abbrev v0:=0x8c68037817c2885844
abbrev v2:=48330365760
abbrev v3:=26843649600
abbrev v4:=0x6957586546136d6717
abbrev v5:=0x4c85cc48758b54a509
abbrev v6:=46892497600
abbrev v7:=28353603200
abbrev v8:=63250108090
abbrev v9:=27917395610
abbrev vA:=55616471091
abbrev vB:=0x7a261c49600431018a
abbrev vC:=63250104378
abbrev vD:=23991509014
abbrev vE:=38177484800
abbrev vF:=0x2c61812442031c2285
abbrev vG:=0x28c5981068a471e412
abbrev vH:=24702186944
abbrev vI:=16357848000
abbrev vJ:=16110121920
abbrev vK:=0x7c28037818448c6885
abbrev vL:=35996182690
abbrev vM:=44034330624
abbrev vN:=0x4c858b5094875cc54a
abbrev vO:=0x54a58b4c85095cc487
abbrev vQ:=31146116928
abbrev vR:=64424759100
abbrev vS:=0x2151d42562d8297193
abbrev vT:=40359055360
abbrev vU:=41876093376
abbrev vV:=54761041971
abbrev vW:=13581555
abbrev vX:=0x5536d93cd0c185f247
abbrev vY:=44711448576
abbrev vZ:=42540628416
abbrev vf:=30534533120
abbrev vg:=30064885760
abbrev vh:=60129771520
abbrev vi:=30064887552
abbrev vj:=0x1d42972d8193256215
abbrev vk:=21480079380
abbrev vl:=44711280640
abbrev vm:=13958644544
abbrev vn:=0x50948758b54a5cc4c8
abbrev vo:=0x71168f75264e6d060d
abbrev vp:=0x1d42152d8193297256
abbrev vq:=32715696000
abbrev vr:=31625172800
abbrev vs:=22554083328
abbrev vt:=30072111104
abbrev vu:=32715573150
abbrev vv:=0x20f18d2502912d21ce
abbrev vw:=27263078425
abbrev vx:=22554169365
abbrev vy:=23622411670
abbrev vz:=49392315264
abbrev w1:=0x6016401f1230e20a1
abbrev w2:=0x8682469e39251820c
abbrev wc:=27262977625
abbrev wd:=23622411648
abbrev we:=46182349504
abbrev wf:=16506942
abbrev wg:=42540625920
abbrev wh:=31138633536
abbrev yj:=0x47a261c31049618a
abbrev yk:=5370040320
abbrev yl:=0x531161d7a349718b
abbrev ym:=659659
abbrev A3:=[rX,lU]
abbrev a1:=[(os,10)]
abbrev a2:=inpA 1416
abbrev a3:=inpA 2264
abbrev a4:=inpA 1238
abbrev a5:=inpA 1073
abbrev a6:=inpA 3121
abbrev a7:=inpA 3999
abbrev a8:=inpA 2392
abbrev a9:=inpA 2569
abbrev aA:=inpA 3579
abbrev aB:=inpA 3067
abbrev aC:=inpA 4027
abbrev aD:=inpA 2039
abbrev aE:=inpA 4015
abbrev aF:=inpA 4029
abbrev aG:=inpA 3831
abbrev aH:=inpA 3567
abbrev aI:=inpA 2046
abbrev aJ:=inpA 3070
abbrev aK:=inpA 3069
abbrev aL:=inpA 3055
abbrev aM:=inpA 897
abbrev aN:=inpA 3551
abbrev aO:=inpA 3581
abbrev aP:=inpA 197
abbrev aQ:=inpA 1825
abbrev aR:=inpA 3959
abbrev aS:=inpA 3837
abbrev aT:=inpA 3823
abbrev aU:=inpA 3965
abbrev aV:=inpA 3807
abbrev aW:=inpA 3835
abbrev aX:=inpA 3935
abbrev aY:=inpA 3582
abbrev aZ:=inpA 2015
abbrev ad:=inpA 4091
abbrev ae:=inpA 4087
abbrev af:=inpA 4079
abbrev ag:=inpA 3071
abbrev ah:=inpA 4031
abbrev ai:=inpA 3583
abbrev aj:=inpA 2047
abbrev ak:=inpA 4093
abbrev al:=inpA 4094
abbrev an:=inpA 3967
abbrev ao:=inpA 2031
abbrev ap:=inpA 4063
abbrev aq:=inpA 3063
abbrev ar:=inpA 3839
abbrev au:=inpA 3951
abbrev aw:=inpA 3575
abbrev ax:=inpA 3039
abbrev ay:=inpA 4023
abbrev az:=inpA 2045
abbrev b2:=inpA 452
abbrev b3:=inpA 2242
abbrev b4:=inpA 281
abbrev b5:=inpA 277
abbrev b6:=inpA 156
abbrev b7:=inpA 86
abbrev b8:=inpA 2708
abbrev b9:=inpA 916
abbrev bA:=inpA 612
abbrev bB:=inpA 860
abbrev bC:=inpA 198
abbrev bD:=inpA 610
abbrev bE:=inpA 1702
abbrev bF:=inpA 2393
abbrev bG:=inpA 2200
abbrev bH:=inpA 1200
abbrev bI:=inpA 369
abbrev bJ:=inpA 456
abbrev bK:=inpA 204
abbrev bL:=inpA 1840
abbrev bM:=inpA 325
abbrev bN:=inpA 332
abbrev bO:=inpA 2117
abbrev bP:=inpA 1345
abbrev bQ:=inpA 1043
abbrev bR:=inpA 1957
abbrev bS:=inpA 2381
abbrev bT:=inpA 3267
abbrev bU:=inpA 477
abbrev bV:=inpA 2906
abbrev bW:=inpA 1635
abbrev bX:=inpA 2505
abbrev bY:=inpA 2519
abbrev bZ:=inpA 1461
abbrev bd:=inpA 805
abbrev bf:=inpA 1329
abbrev bg:=inpA 756
abbrev bh:=inpA 3966
abbrev bi:=inpA 928
abbrev bj:=inpA 3395
abbrev bk:=inpA 2503
abbrev bl:=inpA 2437
abbrev bn:=inpA 1717
abbrev bo:=inpA 2891
abbrev bp:=inpA 3963
abbrev bq:=inpA 1346
abbrev br:=inpA 2069
abbrev bs:=inpA 1328
abbrev bt:=inpA 1240
abbrev bu:=inpA 842
abbrev bv:=inpA 3105
abbrev bw:=inpA 3075
abbrev bx:=inpA 323
abbrev bz:=inpA 1176
abbrev c2:=inpA 2765
abbrev c3:=inpA 3838
abbrev c4:=inpA 4030
abbrev c5:=inpA 3977
abbrev c6:=inpA 843
abbrev c7:=inpA 1849
abbrev c8:=[(p3,9)]
abbrev c9:=inpA 2397
abbrev cA:=inpA 1379
abbrev cB:=inpA 3465
abbrev cC:=inpA 1157
abbrev cD:=inpA 1268
abbrev cE:=inpA 2262
abbrev cF:=[(lM,10)]
abbrev cG:=inpA 1293
abbrev cH:=inpA 3271
abbrev cI:=inpA 605
abbrev cJ:=inpA 3129
abbrev cK:=inpA 3385
abbrev cL:=inpA 141
abbrev cM:=[(lT,10)]
abbrev cN:=inpA 3275
abbrev cO:=inpA 2909
abbrev cP:=inpA 626
abbrev cQ:=[(py,9)]
abbrev cR:=inpA 2662
abbrev cS:=inpA 1351
abbrev cT:=inpA 1429
abbrev cU:=inpA 2043
abbrev cV:=inpA 980
abbrev cW:=inpA 1701
abbrev cX:=inpA 3189
abbrev cY:=[(rI,9)]
abbrev cZ:=inpA 1360
abbrev ca:=inpA 2371
abbrev cb:=inpA 1223
abbrev cc:=inpA 2440
abbrev cd:=inpA 1336
abbrev ce:=inpA 1324
abbrev cf:=inpA 678
abbrev cg:=inpA 2822
abbrev ch:=inpA 1313
abbrev ci:=inpA 228
abbrev cj:=inpA 579
abbrev ck:=inpA 2697
abbrev cl:=inpA 2755
abbrev cm:=inpA 1172
abbrev cn:=inpA 2972
abbrev co:=inpA 1444
abbrev cp:=inpA 932
abbrev cq:=[(nK,9)]
abbrev cr:=inpA 950
abbrev cs:=inpA 1421
abbrev ct:=inpA 1330
abbrev cu:=inpA 692
abbrev cv:=inpA 725
abbrev cw:=inpA 1496
abbrev cx:=inpA 1320
abbrev cy:=inpA 1367
abbrev cz:=inpA 2839
abbrev d0:=inpA 2951
abbrev d1:=inpA 2930
abbrev d2:=inpA 1897
abbrev d3:=inpA 1331
abbrev d4:=inpA 1319
abbrev d5:=[(px,8)]
abbrev d6:=[(oO,9)]
abbrev d7:=inpA 886
abbrev d8:=inpA 1159
abbrev d9:=inpA 1242
abbrev dA:=inpA 2627
abbrev dB:=inpA 2701
abbrev dC:=inpA 2476
abbrev dD:=inpA 1260
abbrev dE:=inpA 874
abbrev dF:=inpA 851
abbrev dG:=inpA 903
abbrev dH:=inpA 2253
abbrev dI:=inpA 404
abbrev dJ:=inpA 1842
abbrev dK:=inpA 1827
abbrev dL:=inpA 1869
abbrev dM:=inpA 596
abbrev dN:=inpA 1061
abbrev dO:=[(qR,7)]
abbrev dP:=inpA 1498
abbrev dQ:=inpA 594
abbrev dR:=inpA 946
abbrev dS:=inpA 1094
abbrev dT:=[(uh,8)]
abbrev dU:=inpA 1285
abbrev dV:=inpA 3077
abbrev dW:=inpA 2196
abbrev dX:=inpA 1541
abbrev dY:=[(p6,8)]
abbrev dZ:=inpA 629
abbrev da:=inpA 2973
abbrev db:=inpA 1006
abbrev dc:=[(o0,8)]
abbrev de:=inpA 3301
abbrev df:=[(uo,9)]
abbrev dg:=inpA 3543
abbrev dh:=[(p5,9)]
abbrev di:=inpA 2525
abbrev dj:=inpA 269
abbrev dk:=inpA 1316
abbrev dl:=inpA 1816
abbrev dm:=inpA 2307
abbrev dn:=inpA 1318
abbrev dp:=inpA 684
abbrev dq:=inpA 216
abbrev dr:=inpA 2580
abbrev ds:=inpA 624
abbrev dt:=inpA 354
abbrev du:=inpA 356
abbrev dv:=inpA 3241
abbrev dw:=inpA 2563
abbrev dx:=[(ot,8)]
abbrev dy:=inpA 653
abbrev dz:=inpA 2840
abbrev e0:=inpA 2759
abbrev e1:=inpA 2887
abbrev e2:=inpA 331
abbrev e3:=inpA 2918
abbrev e4:=inpA 894
abbrev e5:=inpA 606
abbrev e6:=inpA 3337
abbrev e7:=inpA 2377
abbrev e8:=inpA 1574
abbrev e9:=inpA 2703
abbrev eA:=inpA 3139
abbrev eB:=inpA 1742
abbrev eC:=inpA 2969
abbrev eD:=inpA 1002
abbrev eE:=inpA 967
abbrev eF:=inpA 2684
abbrev eG:=inpA 3635
abbrev eH:=inpA 2364
abbrev eI:=inpA 3373
abbrev eJ:=inpA 2499
abbrev eK:=inpA 1867
abbrev eL:=inpA 1807
abbrev eM:=inpA 1973
abbrev eN:=inpA 3641
abbrev eO:=inpA 867
abbrev eP:=inpA 2389
abbrev eQ:=inpA 500
abbrev eR:=inpA 2323
abbrev eS:=inpA 2360
abbrev eT:=inpA 3939
abbrev eU:=[(mv,10)]
abbrev eV:=inpA 1363
abbrev eW:=inpA 3897
abbrev eX:=[(tK,10)]
abbrev eY:=[(tq,9)]
abbrev eZ:=inpA 3751
abbrev ea:=inpA 1370
abbrev eb:=inpA 2418
abbrev ec:=inpA 1393
abbrev ed:=inpA 1933
abbrev ee:=inpA 1447
abbrev ef:=[(AX,9)]
abbrev eg:=inpA 1500
abbrev eh:=inpA 1486
abbrev ei:=inpA 3283
abbrev ej:=inpA 3229
abbrev ek:=inpA 2292
abbrev el:=inpA 1076
abbrev em:=inpA 3600
abbrev en:=inpA 1716
abbrev eo:=inpA 941
abbrev ep:=inpA 935
abbrev er:=inpA 1485
abbrev es:=inpA 2329
abbrev et:=inpA 3753
abbrev eu:=[(nC,8)]
abbrev ev:=inpA 1221
abbrev ew:=inpA 1752
abbrev ex:=inpA 636
abbrev ey:=inpA 3123
abbrev ez:=[(rJ,8)]
abbrev f0:=inpA 1708
abbrev f1:=inpA 2643
abbrev f2:=inpA 2835
abbrev f3:=inpA 2841
abbrev f4:=inpA 1230
abbrev f5:=inpA 1244
abbrev f6:=inpA 3207
abbrev f7:=inpA 3213
abbrev f8:=[(tZ,6),(rD,6),(3727374,6),(10117158,6)]
abbrev f9:=[(tZ,7),(qn,7),(rA,7),(sK,8),(qY,8),(pU,5),(rz,5)]
abbrev fA:=inpA 2796
abbrev fB:=inpA 3363
abbrev fC:=inpA 2396
abbrev fD:=inpA 1235
abbrev fE:=inpA 1884
abbrev fF:=inpA 2966
abbrev fG:=inpA 1482
abbrev fH:=inpA 4035
abbrev fI:=[(A4,8)]
abbrev fJ:=inpA 3523
abbrev fK:=[(lY,10)]
abbrev fL:=inpA 2550
abbrev fM:=[(pE,10),(lM,10)]
abbrev fN:=inpA 1830
abbrev fO:=inpA 2831
abbrev fP:=inpA 1838
abbrev fQ:=[(587202595,5)]
abbrev fR:=[(pU,5),(805309488,4)]
abbrev fS:=[(nC,8),(pU,5),(553783329,5),(553650273,5),(pJ,8),(Ef,8),(uf,5),(oZ,7),(587202595,5),(sG,5)]
abbrev fT:=[(vh,5),(229432,5)]
abbrev fU:=[(tA,5)]
abbrev fV:=[(tk,8),(qo,7),(qp,7),(tZ,7),(553783329,5),(qS,5),(tm,5),(167977,5)]
abbrev fW:=[(43620764160,5),(vl,5),(Ei,5)]
abbrev fX:=[(pU,5),(qS,5),(qm,5),(qn,7)]
abbrev fY:=[(r5,9)]
abbrev fZ:=[(uD,7),(145600,5)]
abbrev fa:=[(my,10)]
abbrev fb:=inpA 2903
abbrev fc:=inpA 3411
abbrev fd:=inpA 2269
abbrev fe:=inpA 2773
abbrev ff:=inpA 1382
abbrev fg:=inpA 1228
abbrev fh:=inpA 1384
abbrev fj:=inpA 1385
abbrev fk:=inpA 3108
abbrev fl:=inpA 2261
abbrev fm:=inpA 1894
abbrev fn:=inpA 2141
abbrev fo:=[(sB,9)]
abbrev fp:=inpA 1653
abbrev fq:=[(m8,10)]
abbrev fr:=inpA 501
abbrev fs:=inpA 850
abbrev ft:=inpA 1442
abbrev fu:=inpA 373
abbrev fv:=inpA 2675
abbrev fw:=inpA 891
abbrev fx:=inpA 461
abbrev fy:=inpA 3031
abbrev fz:=inpA 2893
abbrev g0:=[(4792338,5),(rB,5),(tr,8)]
abbrev g1:=[(oq,6),(ui,5),(uj,5),(587202595,5),(ul,7)]
abbrev g2:=[(t1,6),(tX,6),(uj,5),(323825683,7)]
abbrev g3:=[(tX,7),(t1,7)]
abbrev g4:=[(t1,6),(nC,6),(qR,6),(ul,7),(323825683,7)]
abbrev g5:=inpA 3293
abbrev g6:=inpA 2511
abbrev g7:=inpA 1518
abbrev g8:=inpA 1014
abbrev g9:=inpA 975
abbrev gA:=inpA 1958
abbrev gB:=[(oO,8),(q5,5),(5767190,5),(px,7),(ot,6)]
abbrev gC:=[(lM,10),(rj,10)]
abbrev gD:=[(n3,8)]
abbrev gE:=[(n3,7),(rA,7),(sj,8)]
abbrev gF:=[(qz,5),(n3,7),(pA,5),(tF,5),(vg,5),(p6,7)]
abbrev gG:=[(mL,10),(AX,9)]
abbrev gH:=[(tG,8)]
abbrev gI:=inpA 1394
abbrev gJ:=[(ot,7),(p6,6),(rf,5),(tG,7),(p3,8)]
abbrev gK:=[(mL,10),(lM,10)]
abbrev gL:=[(oZ,7),(uf,5)]
abbrev gM:=inpA 2709
abbrev gN:=[(qo,6)]
abbrev gO:=inpA 2521
abbrev gP:=[(tj,6),(Em,5)]
abbrev gQ:=inpA 1945
abbrev gR:=inpA 2515
abbrev gS:=inpA 3313
abbrev gT:=inpA 3761
abbrev gU:=inpA 779
abbrev gV:=inpA 2641
abbrev gW:=inpA 921
abbrev gX:=inpA 476
abbrev gY:=[(738197548,4),(637689894,5)]
abbrev gZ:=[(qY,8),(qp,6),(rA,6),(qn,6),(sK,7),(Eo,7),(Er,7)]
abbrev ga:=[(ot,7),(15036055552,5),(pW,6)]
abbrev gb:=inpA 2829
abbrev gc:=inpA 1836
abbrev ge:=[(tE,7),(ot,7),(px,6)]
abbrev gf:=[(q9,8),(pK,8),(oN,8),(vr,10)]
abbrev gg:=[(798912,5),(rB,5),(qR,6)]
abbrev gh:=[(qA,8),(p0,9),(re,9),(ra,7),(oP,8),(r6,5)]
abbrev gi:=[(31625172829,12)]
abbrev gj:=[(qA,7),(p4,7),(r6,5),(r7,5),(20401172480,5),(20719861760,5),(19629416448,5)]
abbrev gk:=[(qs,9),(s8,8),(qU,8),(91520,5),(sF,5),(s9,5),(s3,5)]
abbrev gl:=[(r9,7),(419432000,5),(pB,7)]
abbrev gm:=[(p0,9)]
abbrev gn:=[(uh,8),(29444124699,10),(vu,10),(31138633565,10)]
abbrev gp:=[(rF,8)]
abbrev gq:=[(rz,5),(ui,5),(50344128,5),(sM,5),(90134,5)]
abbrev gr:=[(qD,9),(re,9),(p0,9),(vr,10),(lY,10),(oN,7),(qE,7),(74898,5),(rG,5)]
abbrev gt:=[(r7,5),(AW,7),(tE,7),(31138631709,8),(vx,7)]
abbrev gu:=inpA 2957
abbrev gv:=inpA 2899
abbrev gw:=[(nK,8),(31138631709,8),(114716,5),(r7,5)]
abbrev gx:=[(oZ,7),(tp,5),(uj,5),(t0,5),(uk,5),(ql,5),(pV,7)]
abbrev gy:=[(rj,10),(lM,10)]
abbrev gz:=inpA 2982
abbrev h5:=[(uk,5),(qp,6),(qT,7)]
abbrev h6:=[(qT,6),(o0,7),(qp,7),(sL,7)]
abbrev h7:=[(pV,8)]
abbrev h8:=[(o0,7),(Eh,5),(qS,5),(562298913,5),(t0,5),(uk,5),(pV,7)]
abbrev h9:=[(qy,7),(pW,7),(rD,7),(t1,7)]
abbrev hB:=inpA 1943
abbrev hC:=[(n3,7),(32715571230,8),(rj,9),(511303710,9),(tF,5),(qz,5),(469762076,5),(vD,7)]
abbrev hE:=inpA 917
abbrev hG:=inpA 1829
abbrev hH:=[(p6,6),(15267323904,6),(23622410262,6),(rA,6),(sj,7),(vD,7)]
abbrev hI:=inpA 2668
abbrev hJ:=[(mL,9),(511303710,9),(oO,8),(nK,8),(sf,8),(3727374,6),(p4,6),(23622410262,6),(15267323904,6),(Ew,5)]
abbrev hO:=inpA 1981
abbrev hQ:=[(pK,8),(q9,8),(qE,8),(32715696030,11)]
abbrev hU:=inpA 1837
abbrev hV:=[(tp,5),(117440519,5),(ui,5),(sF,5)]
abbrev hW:=[(vq,10),(pE,10),(vr,10),(tK,10),(29444124699,10),(lY,10),(oN,7),(qE,7),(p0,8),(re,8),(q6,9),(pA,5),(20719861760,5),(20401172480,5),(ra,6)]
abbrev hX:=[(rk,8),(pB,8),(pV,8)]
abbrev hY:=[(rz,5)]
abbrev hZ:=[(rF,8),(pK,8),(ui,5),(50344128,5),(318768320,5),(117440519,5),(369190294,8),(385877463,8),(rz,5),(sM,5)]
abbrev hk:=inpA 983
abbrev i0:=inpA 2676
abbrev i1:=inpA 1833
abbrev i2:=[(62174761017,10),(31632773120,9),(tO,9),(my,9),(oS,9),(sf,8),(py,8),(nK,8),(tk,6),(n3,6),(tQ,6),(tI,6)]
abbrev i3:=[(oP,9),(qa,10),(m8,10),(pF,10),(mv,10),(32715696030,11),(lO,12)]
abbrev i4:=[(pX,8),(956305017,9),(rk,7),(pC,7),(tm,5),(43620764160,5)]
abbrev i5:=[(px,7),(tQ,7),(5506389,6),(vQ,7)]
abbrev i6:=[(24702185472,8),(tJ,8),(rB,5),(q7,6),(tC,6)]
abbrev i7:=[(A0,8)]
abbrev i8:=[(qo,7),(798723,5),(10385895,9),(798912,5),(AZ,5),(Es,8),(tr,8)]
abbrev i9:=[(tr,9)]
abbrev iA:=inpA 3015
abbrev iB:=[(Ey,9),(mv,9),(721423083,7),(sK,7),(3933135,7),(El,7)]
abbrev iC:=inpA 3035
abbrev iD:=inpA 2780
abbrev iE:=inpA 2653
abbrev iF:=[(pM,8)]
abbrev iG:=inpA 2965
abbrev iH:=[(tZ,6),(AW,6),(755159085,7),(rJ,7),(pM,7)]
abbrev iI:=[(qp,7)]
abbrev iJ:=[(qp,6),(tZ,6),(218157069,6),(qo,6),(755159085,7),(rJ,7)]
abbrev iK:=[(rn,8),(pG,9),(rm,9),(57811619893,10),(tO,10),(tP,7),(my,9)]
abbrev iL:=inpA 3027
abbrev iM:=inpA 2534
abbrev iN:=[(so,10),(vT,8),(53435633713,8),(pM,8),(sp,9),(AZ,5),(61203517497,7)]
abbrev iO:=[(ro,10),(lT,10)]
abbrev iP:=[(AW,7)]
abbrev iQ:=[(114716,5),(5592405,7)]
abbrev iR:=[(py,8),(sf,8),(nK,8),(pA,5),(sk,8),(vw,8),(tv,9)]
abbrev iS:=[(rp,11)]
abbrev iT:=[(tX,7),(t1,7),(9320640,7),(uF,7),(212211,8)]
abbrev iU:=[(tv,10)]
abbrev iV:=[(py,8),(my,9),(oS,9),(rk,7),(pC,7)]
abbrev iW:=inpA 1909
abbrev iX:=[(tO,9),(rn,7),(tP,7),(60144451640,7),(sk,7),(rl,7),(rJ,7)]
abbrev iY:=inpA 2940
abbrev iZ:=inpA 1652
abbrev ia:=[(318846163,9)]
abbrev ib:=[(pJ,8)]
abbrev ic:=[(oZ,8)]
abbrev ie:=[(oZ,7),(uf,5),(uj,5),(318768320,5)]
abbrev ig:=[(qT,7),(qo,7),(qp,7),(sl,8),(rI,8),(qS,5)]
abbrev ii:=[(rm,10),(pG,10)]
abbrev ij:=[(oS,11)]
abbrev ik:=[(rn,8),(971477049,9),(vl,5),(rk,7),(pC,7)]
abbrev il:=[(rI,8),(qp,7)]
abbrev im:=inpA 1692
abbrev io:=[(2929344,5),(6657600,4),(uF,6)]
abbrev ip:=inpA 1898
abbrev iq:=[(rI,8),(qp,6),(qo,6),(qw,6),(sl,7)]
abbrev ir:=inpA 2907
abbrev it:=inpA 2938
abbrev iu:=inpA 1914
abbrev iv:=inpA 3879
abbrev iw:=inpA 3885
abbrev ix:=inpA 971
abbrev iy:=[(187245,7),(62415,7),(162279,7),(uE,7)]
abbrev iz:=[(uH,8)]
abbrev j0:=[(El,7),(Eo,7),(AZ,5),(tr,8)]
abbrev j1:=[(tX,6),(rF,6),(qo,7)]
abbrev j2:=inpA 469
abbrev j3:=[(nC,6),(tX,6),(rF,6),(A0,6),(El,7),(pM,7),(Eo,7),(664694784,7)]
abbrev j4:=[(lM,10),(pI,11),(nd,11),(lO,12),(lH,12),(nc,12),(tQ,7),(tq,8),(qs,8),(o1,9),(511303710,9),(3994575,9),(nJ,9),(oh,9),(qb,9),(ml,11),(vZ,11),(tP,7),(rl,7),(20406153235,7)]
abbrev j5:=[(qF,9),(pJ,8),(AZ,5),(798912,5),(nC,8)]
abbrev j6:=[(tk,6),(721423083,7),(uE,7),(sG,5)]
abbrev j7:=[(uE,8)]
abbrev j8:=[(pK,6)]
abbrev j9:=inpA 1750
abbrev jA:=[(AZ,5),(rJ,7),(qo,7),(698616425,7),(698784320,7),(qh,9),(sN,10)]
abbrev jB:=inpA 1614
abbrev jC:=inpA 1628
abbrev jD:=[(mv,9),(qh,9),(my,9),(AZ,5),(tZ,6),(AW,6),(qo,6),(10918505,7),(rJ,7),(698781696,4)]
abbrev jE:=[(tv,9)]
abbrev jF:=[(my,9)]
abbrev jG:=inpA 3933
abbrev jH:=[(29451202560,9),(sQ,9),(63366475835,10),(rn,7),(rJ,7),(rl,8)]
abbrev jI:=[(nJ,9),(nO,9),(tP,7),(60144451640,7),(sk,8)]
abbrev jJ:=[(nJ,10)]
abbrev jK:=[(54774411315,10)]
abbrev jL:=[(62174761017,10),(nJ,9),(29451202560,9),(sQ,9),(tr,8),(rn,7),(tP,7),(rl,7),(rJ,7)]
abbrev jM:=[(pG,10),(lM,10),(my,10),(pI,11),(nc,12)]
abbrev jN:=[(ot,7),(tD,6),(6657600,4),(26850203200,7)]
abbrev jO:=[(qb,10)]
abbrev jP:=[(tq,8),(qs,8),(5767190,5),(uB,5),(4792338,5),(rB,5),(s8,7),(un,7),(qW,9)]
abbrev jQ:=[(mI,11)]
abbrev jR:=[(qE,7),(un,7)]
abbrev jS:=[(sv,10)]
abbrev jT:=[(py,9),(oz,10),(lM,10),(pI,11),(tT,11),(qv,12),(64356093691,11),(qs,8),(511303710,9)]
abbrev jU:=[(ot,7),(r7,5),(13958696960,5)]
abbrev jV:=[(so,10),(pI,11),(ml,11),(nc,12),(rl,8),(698616425,7),(22554084693,9)]
abbrev jW:=[(tU,9),(p3,9),(qF,9),(tc,9),(54774411315,10),(pZ,7),(53687296050,7),(24702091287,7),(53687296000,5),(t5,5),(s5,5)]
abbrev jX:=[(22554084693,9)]
abbrev jY:=[(oA,10)]
abbrev jZ:=[(px,7),(tQ,7),(uB,5),(oA,9)]
abbrev ja:=[(o1,10)]
abbrev jb:=[(tr,8),(Es,8),(10385895,9),(AZ,5),(s9,5),(tX,6),(10117158,6),(El,7)]
abbrev jc:=[(tR,10),(pG,10)]
abbrev jd:=[(tq,8),(qo,6),(un,7),(13897077,7)]
abbrev je:=[(px,7),(tQ,7),(48330181440,7),(sl,7)]
abbrev jf:=[(qa,9),(pG,9),(EB,9),(su,10),(sv,10),(qo,6)]
abbrev jg:=[(rh,9)]
abbrev jh:=[(qa,10)]
abbrev ji:=[(pX,7),(o0,7),(qV,8),(tR,9),(so,9),(qp,6)]
abbrev jj:=[(oP,9),(so,10)]
abbrev jk:=[(qJ,11)]
abbrev jl:=[(sn,10)]
abbrev jm:=[(mv,9),(px,7),(sn,9),(tQ,7),(tq,8)]
abbrev jn:=inpA 3699
abbrev jo:=inpA 2387
abbrev jp:=[(m8,9),(oz,9),(p0,8),(sf,8),(py,8),(rh,8),(qB,8),(rI,8),(5506389,6),(oZ,6),(qE,6),(ou,6),(qp,6)]
abbrev jq:=[(vM,5)]
abbrev jr:=[(rD,6),(tX,6),(10918505,7),(798912,5),(11451072,7)]
abbrev js:=[(nJ,10),(o1,10),(vZ,11),(lH,12),(rm,9),(qh,9),(v2,9),(sv,10),(tP,7),(o0,7)]
abbrev jt:=[(562298913,5),(pV,7)]
abbrev ju:=[(11980845,9)]
abbrev jv:=[(qh,10)]
abbrev jw:=[(qE,7),(sk,8),(sn,9),(q7,6),(ot,6),(ED,7),(oA,9)]
abbrev jx:=[(vr,10)]
abbrev jy:=[(o0,6)]
abbrev jz:=[(uE,7),(798912,5),(170601,5),(tX,6)]
abbrev k0:=[(228855,10)]
abbrev k3:=[(224694,8)]
abbrev k4:=inpA 2461
abbrev k5:=[(rF,6),(pK,6),(oZ,6),(208050,6),(uh,6),(uq,7),(sO,7),(162279,7)]
abbrev k6:=inpA 1503
abbrev k7:=inpA 2556
abbrev k8:=inpA 1532
abbrev k9:=[(tz,10),(25082033623,10),(rq,9),(24702185495,9),(sp,9),(py,8),(uF,6),(rF,6),(23622410262,6)]
abbrev kA:=[(tK,10),(49085340480,11),(lQ,12),(qD,9),(ml,11),(uH,9)]
abbrev kB:=[(uo,9),(p5,9)]
abbrev kC:=[(sX,10)]
abbrev kD:=[(rI,8),(sX,9),(nQ,9),(EI,9),(Eu,9),(os,9),(845,5),(uk,5)]
abbrev kE:=[(o0,7),(EI,9),(721599168,7),(p5,8)]
abbrev kF:=[(uD,7),(sN,9),(721599168,7),(p5,8)]
abbrev kG:=[(uH,8),(nQ,9),(rI,8),(p5,8)]
abbrev kH:=[(721599168,7),(uH,8),(nQ,9),(Eu,9),(rI,8),(pJ,6),(rF,6),(pV,6),(EI,9),(sN,9)]
abbrev kI:=[(lY,10),(tK,10),(66572251070,11),(lC,11),(33806219200,11),(49085340480,11),(lQ,12),(ou,7),(vz,8),(Ev,9),(m8,9),(pH,9),(qh,9),(vH,9),(oA,9),(qb,9),(we,9),(ml,11),(v8,8),(187245,7),(721423083,7),(wc,7),(570566784,5),(74898,5),(1365,5),(1430,5),(ra,6),(sL,6),(uD,6)]
abbrev kJ:=[(uo,9),(up,9),(uK,9),(AX,9),(tq,9),(mv,10),(qx,10),(tv,10),(qp,7),(tj,7),(Et,5)]
abbrev kK:=[(tc,9),(rD,7),(229432,5),(114716,5),(3727374,6)]
abbrev kL:=[(224694,9),(162279,8),(212211,8),(t5,5),(28679,5),(145600,5),(79040,5)]
abbrev kM:=[(257982,10),(228855,10)]
abbrev kN:=[(22906492245,11)]
abbrev kO:=[(q9,8)]
abbrev kP:=[(py,8),(q6,9),(24702185472,8),(qW,9)]
abbrev kQ:=[(lY,10),(mU,11)]
abbrev kR:=[(22906406229,10),(357913941,10)]
abbrev kS:=[(p3,9),(lY,10)]
abbrev kT:=[(24702186967,11)]
abbrev kU:=[(tz,11)]
abbrev kV:=[(oP,9)]
abbrev kW:=[(25088062912,11)]
abbrev kX:=[(pV,7)]
abbrev kY:=[(uq,8),(qt,8)]
abbrev kZ:=[(mH,9)]
abbrev ka:=[(o0,7),(721599168,7)]
abbrev kb:=[(o0,6),(uD,6),(nC,6),(pJ,6),(721423083,7),(721599168,7)]
abbrev kc:=inpA 2775
abbrev kd:=inpA 2806
abbrev ke:=inpA 1718
abbrev kf:=inpA 3719
abbrev kg:=[(qG,8),(60129775160,8),(nQ,9),(29444126400,9),(o0,6),(uD,6),(oy,10),(44711451200,7),(45097331328,6)]
abbrev kh:=[(sB,9),(uo,9)]
abbrev kk:=[(pF,10),(v6,9),(29444126400,9),(tN,7),(uE,7),(vV,7),(oZ,7),(sG,5)]
abbrev kl:=[(qt,7),(un,7)]
abbrev km:=inpA 3291
abbrev kn:=inpA 3763
abbrev ko:=[(29444124699,10),(qE,7),(oN,7),(mH,9),(61203521145,8),(v8,8)]
abbrev kp:=[(pF,10),(mH,10)]
abbrev kq:=[(oy,10)]
abbrev kr:=inpA 1703
abbrev ks:=[(m8,9),(oy,9),(tO,9),(pH,9),(nQ,9),(v6,9),(29444126400,9),(44711451200,7),(v9,7),(wc,7),(oZ,6),(oN,6),(q8,6),(q9,6),(pK,6),(208050,6)]
abbrev kt:=[(tU,9),(224694,9),(nJ,10),(lT,10),(lQ,12),(pZ,7),(s3,5)]
abbrev ku:=inpA 1651
abbrev kv:=[(sX,10),(m8,10),(rb,10),(pH,10),(su,10),(qv,12),(qV,8),(224694,8),(tR,9),(os,9),(50163878784,7),(771754926,7)]
abbrev kw:=[(145600,5)]
abbrev kx:=[(uD,7)]
abbrev ky:=[(145600,5),(uD,6),(2929344,5),(11451072,7)]
abbrev kz:=[(sN,9),(qh,9),(mv,9),(uk,5),(845,5),(sL,6),(o0,6)]
abbrev l6:=[63,rX,nv,mV,mu,lJ,mx,l9,lU,lZ]
abbrev lD:=[lJ,l9,lU,lK]
abbrev lG:=[mx,l9,lU,lZ]
abbrev lI:=[lJ,lU,lK]
abbrev lL:=[mx,l9,lZ]
abbrev lP:=[lJ,lU,lZ,lK]
abbrev lR:=[lJ,l9,lU,lZ]
abbrev lS:=[lU,lK]
abbrev la:=[(sB,9),(tV,10),(rb,10),(lT,10),(sn,10),(lM,10),(32715696030,11),(lW,12),(ss,7),(30541873152,7),(r3,7)]
abbrev lc:=[(16110120960,9),(up,9),(p5,9),(22906406229,10),(pG,10),(lT,10),(qw,7),(rh,8)]
abbrev ld:=[(qD,9)]
abbrev le:=[(ot,7),(oN,7),(24702185472,8)]
abbrev lf:=[(oN,8)]
abbrev lg:=inpA 718
abbrev lh:=[(pW,7),(qD,8),(24702185472,8),(r7,5),(20401172480,5),(uF,6),(22554084672,5)]
abbrev li:=[(lH,12),(937390135,11),(12516335,11),(oy,10),(pG,9),(rm,9),(vR,9),(sB,9),(uo,9),(qV,8),(224694,8),(48330181440,7),(187245,7),(vU,7),(vA,7),(pX,7),(uD,7),(45108338688,7),(47982840576,6),(qp,6),(tZ,6),(tH,6),(tB,5),(704643114,5),(167977,5)]
abbrev lj:=[(qp,7),(p5,8),(qY,8),(my,9),(qn,6),(EA,7),(sQ,9)]
abbrev lk:=[(tR,10),(pE,10),(lM,10),(51266908160,11),(lC,11),(lQ,12),(ss,7),(vi,7),(uC,7),(qp,7),(rh,8)]
abbrev ll:=inpA 2967
abbrev lm:=[(tN,7),(qb,9),(798723,5)]
abbrev ln:=[(31138514781,7),(wh,7),(oz,9),(lT,9),(oA,9),(vJ,9),(vH,9),(qx,9),(6125015,9),(tT,10),(798723,5),(3933135,7),(62415,7),(3994575,9)]
abbrev lp:=[(vy,9),(p3,9)]
abbrev lq:=[(pE,10)]
abbrev lr:=[(16110120960,9)]
abbrev lt:=[(qD,8),(nK,8),(oz,9),(24702185495,9),(uF,6),(uh,6),(5506389,6),(A0,6),(58254,6),(vJ,9),(3994575,9),(vH,9)]
abbrev lu:=[(lX,12),(tV,10),(so,10),(pF,10),(sC,10),(sN,10),(os,10),(24702185495,9),(oP,9),(721423083,7),(13897077,7),(162279,7),(wc,7),(rk,7)]
abbrev lv:=[(lX,12),(lQ,12),(lO,12),(lH,12),(lW,12),(33806219200,11),(l7,11),(lC,11),(32715696030,11),(51254590400,11),(q2,10),(25082033623,10),(Ez,10),(29444126400,9),(24702185495,9),(nO,9),(511303710,9),(nJ,9),(pH,9),(nQ,9),(wg,9),(tO,9),(m8,9),(10385895,9),(oz,9),(3994575,9),(vR,9),(31632773120,9),(EH,8),(oO,8),(qY,8),(vz,8),(qB,8),(py,8),(sf,8),(p0,8),(rI,8),(rh,8),(EA,7)]
abbrev m0:=[63,mu,lJ,mx,lU,lZ,lK]
abbrev m1:=[63,lJ,mx,l9,lK]
abbrev m2:=[mu,lJ,mx,lU,lZ,lK]
abbrev m4:=[lJ,lK]
abbrev m5:=[63,nv,lJ,l9,lU,lZ,lK]
abbrev m6:=[lJ,mx,l9,lZ]
abbrev m7:=[lJ,mx,lU,lZ]
abbrev m9:=[nv,lJ,l9,lU,lZ,lK]
abbrev mA:=[63,rX,mu,lJ,mx,l9,lZ]
abbrev mB:=[63,rX,mu,lJ,mx,lU,lZ]
abbrev mC:=[63,rX,nv,mV,mm,mu,lJ,mx,l9,lZ]
abbrev mD:=[lJ,mx,lZ,lK]
abbrev mE:=[63,nv,mm,mu,lJ,l9,lU,lZ,lK]
abbrev mF:=[63,nv,mm,mu,lJ,mx,lU,lZ,lK]
abbrev mG:=[63,rX,nv,mm,mx,l9,lK]
abbrev mJ:=[63,mm,mx,l9,lU,lZ]
abbrev mK:=[63,nv,mV,mm,mu,mx,l9,lU,lZ]
abbrev mM:=[lJ,l9,lU,lZ,lK]
abbrev mN:=[lJ,mx,lU,lZ,lK]
abbrev mO:=[63,rX,nv,mm,lJ,mx,l9,lU,lK]
abbrev mP:=[mx,lZ]
abbrev mT:=[63,rX,mm,lJ,mx,l9]
abbrev mW:=[63,rX,mV,mu,lJ,lU,lZ,lK]
abbrev mZ:=[63,rX,nv,mm,l9,lK]
abbrev mb:=[63,rX,mV,mm,mu,lJ,mx,l9,lZ]
abbrev md:=[63,mm,mu,lJ,mx,lU,lZ,lK]
abbrev me:=[lJ,lZ]
abbrev mf:=[63,rX,nv,mV,mu,lJ,mx,lU,lZ]
abbrev mg:=[63,mV,mm,mu,mx,l9,lU,lZ]
abbrev mh:=[63,nv,mu,lJ,l9,lU,lZ,lK]
abbrev mi:=[lJ,l9,lZ]
abbrev mj:=[63,rX,mm,mu,lJ,mx,l9,lZ]
abbrev mk:=[63,rX,mV,mu,lJ,mx,lU,lZ]
abbrev mn:=[lU]
abbrev mq:=[lJ]
abbrev mr:=[63,rX,nv,mm,lJ,mx,l9,lK]
abbrev mw:=[63,mV,mm,mx,l9,lU,lZ]
abbrev mz:=[63,rX,mu,lJ,lU,lZ,lK]
abbrev n0:=[63,rX,nv,mV,mm,lJ,mx,l9,lU,lZ,lK]
abbrev n1:=[63,rX,nv,mV,mm,mu,lJ,mx,l9,lU,lZ]
abbrev n2:=[63,rX,mV,mm,mu,lU]
abbrev n4:=[l9,lU,lZ]
abbrev n5:=[l9,lU,lK]
abbrev nA:=[nv,mV,mm,mu]
abbrev nB:=[63,rX,nv,mV,mm,mu,lJ,mx,l9,lU,lZ,lK]
abbrev nD:=[mu,lJ,mx,l9,lZ]
abbrev nE:=[mu,lJ,mx,lU,lZ]
abbrev nF:=[63,rX,nv,mm,lK]
abbrev nG:=[rX,nv,mV,mm,mu,lJ,mx,l9,lU,lZ,lK]
abbrev nH:=[l9,lK]
abbrev nI:=[63,nv,mV,mm,mu,lJ,mx,l9,lU,lZ,lK]
abbrev nL:=[63,rX,mm]
abbrev nM:=[63,mx,l9,lK]
abbrev nN:=[63,rX,mV,mm,mu,lJ,mx,l9,lU,lZ,lK]
abbrev nP:=[63,rX,nv,mm,mu,lJ,mx,l9,lU,lZ,lK]
abbrev nR:=[mV]
abbrev nS:=[63,rX,nv,mV,mu,lJ,mx,l9,lU,lZ,lK]
abbrev nT:=[63,rX,nv,mV,mm,mu,lJ,mx,lU,lZ,lK]
abbrev nU:=[63,rX,nv,mV,mm,mu,lJ,mx,l9,lZ,lK]
abbrev nV:=[63,rX,nv,mV,mm,mu,mx,l9,lU,lZ,lK]
abbrev nW:=[nv,mm]
abbrev nX:=[lJ,lZ,lK]
abbrev nY:=[63,rX,lJ,mx,l9,lU]
abbrev nZ:=[rX,nv,mm,lZ]
abbrev nh:=[63,rX,mm,lJ,mx,l9,lU]
abbrev ni:=[lZ]
abbrev nm:=[63,mu,lJ,lU,lZ,lK]
abbrev nn:=[63,rX,lJ,mx,l9]
abbrev np:=[63,rX,mm,lJ,mx]
abbrev nr:=[63,mu,lJ,mx,l9,lZ]
abbrev ns:=[63,mu,lJ,mx,lU,lZ]
abbrev nx:=[63,lJ,mx,l9,lU,lK]
abbrev ny:=[63,rX,mV,mm,lU]
abbrev nz:=[mu,lJ,lU,lZ,lK]
abbrev o3:=[63,l9,lK]
abbrev o4:=[63,rX,nv,mm]
abbrev o5:=[63,rX,nv,mm,mu]
abbrev oE:=[l9,lZ]
abbrev oF:=[lU,mx,l9,lZ]
abbrev oG:=[lJ,mx,l9,lK]
abbrev oH:=[63,rX,lJ,mx]
abbrev oI:=[63,rX,mm,mx]
abbrev oK:=[lJ,lU]
abbrev oL:=[nv,mm,lJ]
abbrev oT:=[rX,mm,lZ]
abbrev oU:=[nv,lJ,lU,lK]
abbrev oX:=[63,rX,nv,mu]
abbrev oY:=[nv,mV,mm]
abbrev oa:=[lJ,lU,lZ]
abbrev oc:=[63,nv,mV,mm,mu,lJ,mx,l9,lZ,lK]
abbrev od:=[63,nv,mV,mm,mu,lJ,mx,l9,lU,lZ]
abbrev oe:=[lJ,l9,lU]
abbrev og:=[lJ,mx,l9]
abbrev oi:=[63,mx,l9,lU,lZ]
abbrev oj:=[63,rX,nv,mm,mu,lJ,mx,l9,lZ,lK]
abbrev ol:=[63,rX,nv,mm,mu,mx,l9,lU,lZ,lK]
abbrev om:=[63,rX,nv,mm,mu,lJ,mx,l9,lU,lZ]
abbrev on:=[63,rX,nv,mm,mu,lJ,mx,l9,lU,lK]
abbrev oo:=[rX,nv,mm,lZ,lK]
abbrev ox:=[rX,mm]
abbrev pN:=[lZ,lK]
abbrev pO:=[rX,nv,mu]
abbrev pP:=[mx,lZ,lK]
abbrev pR:=[lK,lU]
abbrev pS:=[lJ,l9,lK]
abbrev pT:=[rX,nv,mV,mu]
abbrev q0:=[rX,mV,lU]
abbrev q3:=[rX,mu]
abbrev qC:=[nv,mu]
abbrev qI:=[63,rX,mV,lU]
abbrev qL:=[63,rX,lJ]
abbrev qP:=[mx]
abbrev qQ:=[mm]
abbrev qi:=[63,nv,mV,mm]
abbrev qj:=[nv,lJ,lK]
abbrev qk:=[mV,mm]
abbrev rE:=[nv]
abbrev rH:=[63,nv,mu]
abbrev rM:=[lJ,l9]
abbrev rR:=[63,lK]
abbrev rU:=[63,nv,mV,mm,mu]
abbrev rY:=[mV,lU]
abbrev rr:=[lZ,lJ,lU,lK]
abbrev rt:=[63,mV,mm]
abbrev ru:=[mu,lU]
abbrev rx:=[l9,lJ,lU,lK]
abbrev ry:=[lZ,lJ]
abbrev sS:=[nv,lJ]
abbrev sT:=[l9,mx,lZ]
abbrev sU:=[mm,mu,lU]
abbrev sV:=[l9,lJ,lZ]
abbrev sZ:=[63,nv,mm,lJ]
abbrev t8:=[lZ,mx]
abbrev t9:=[lK]
abbrev tf:=[l9]
abbrev ty:=[63,rX]
abbrev uG:=[rX]
abbrev uI:=[63,nv,mm]
abbrev ua:=[lK,lJ]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o7:((((((((((checkNodeS s3 1654784 4202496 255 0 0 4 [])&&(chkTr (unpackSw 0x35941a39b31d45e3dc4dd59951b49a5de55c1c72870411017df89f) sF s3 af a2))&&(a2.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x65d6dd75d38934b3c844a40c30708904c0cb14810a0071ca24c2cb4d75575d77e38638e3) ql sF af b2))&&((((b2.all (fun a=>af.contains a))&&(chkTr (unpackSw 0x6946166d37157576585185942021842412832c51c608610238e31040e44e8207a28a08e0) q5 ql ae bq))&&(bq.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x5594da49c51e5db59d0c704800a08c14910b3cd39285f824) uf q5 af aM)))&&((((aM.all (fun a=>ae.contains a))&&(chkTr (unpackSw 0x1c21812c62852442037c27818c6885844803) 587202595 uf af b3))&&(b3.all (fun a=>af.contains a)))&&(checkNodeS nC 570560515 16785440 tY 32 34 7 fQ)))&&((((ao.all (fun a=>af.contains a))&&(chkTr (unpackSw 0x55750558b4d15dd4a324b2041d02dc1a20c504f15b0213d145a3206dd624863) uB q5 ag aM))&&(chkTr (unpackSw 0x41d29d39b21b3dc25c31919945e2de35a1da) ug uB ag dj))&&(dj.all (fun a=>ag.contains a))))&&(((((((chkTr (unpackSw 0x58e71a4141028a028850f5d475a44e1428e02c84ce55048d) rz ug an b4)&&(b4.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x8669e20c51882439210671e28c5988a4412) pU rz an b5))&&(b5.all (fun a=>an.contains a)))&&((((chkTr (unpackSw ti) pU pU aj br)&&(br.all (fun a=>an.contains a)))&&(chkTr (unpackSw 0x59871e4061128a428c51469a38208e8202083c4301) qm ug aj b4))&&(chkTr (unpackSw qc) sG qm aj b6)))&&((((b6.all (fun a=>aj.contains a))&&(chkTr (unpackSw 0x2c68c61817812448441c27c2285885203803) 553783329 sG aj b7))&&(b7.all (fun a=>aj.contains a)))&&(checkNodeS vf 8925478912 21609054208 511 0 0 4 [])))&&((((chkTr (unpackSw rZ) vg vf ai bs)&&(bs.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x85f5532473d96cd0c139b41d35a45e) tA vg ah dk))&&(dk.all (fun a=>ai.contains a)))))&&(((((((chkTr (unpackSw 0x49d01a19b31c79e58510271a2834048864c21d53567d850338a80c5c415675c2ca4508d03e2) 553650273 tA af bs)&&(bs.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x8910b14c0070ca048) pJ nC ao aP))&&(aP.all (fun a=>ao.contains a)))&&((((checkNodeS 805309488 805306384 3104 511 0 0 3 [])&&(checkNodeS Ef 839057554 11296 qX pv 2274 7 fR))&&(ao.all (fun a=>aj.contains a)))&&(checkNodeS oq 571084800 25436160 rV 0 0 6 [])))&&((((chkTr (unpackSw 0x4513d13915d755751775d6dd69d2cb24b20b1450c50858e3863823) qR oq ad a3)&&(a3.all (fun a=>ad.contains a)))&&(chkTr (unpackSw oW) qn qR al bt))&&(bt.all (fun a=>ad.contains a))))&&((((chkTr (unpackSw 0x14310300375b71b61b8e18a17a144f40f30f5d55954952c9289189) rA qn al b8)&&(b8.all (fun a=>al.contains a)))&&(chkTr (unpackSw 0x450057e37a365d61d3954583573143d64134d34971cb18b) tj rA al b9))&&(b9.all (fun a=>al.contains a)))))&&(((((((chkTr (unpackSw 0x4985d70061456ca64860c68974b70718b2cb3124517a48e3) qw tj al dl)&&(dl.all (fun a=>al.contains a)))&&(chkTr (unpackSw 0x5465015844c55c248324c20728c1cc0de09911c05d15a01b3dd39941a35e45c31b86481f8a47e4) pV qw af bu))&&(bu.all (fun a=>al.contains a)))&&((((chkTr (unpackSw qd) oZ pV af ca)&&(ca.all (fun a=>af.contains a)))&&(checkNodeS mH sH s4 ob o2 0x9658e58a2965962 10 fS))&&(chkTr (unpackSw 0x39251869e1e02a322419f2e1262086) q6 mH aT cb)))&&((((cb.all (fun a=>ao.contains a))&&(chkKill q6 10 14 aT))&&(chkKill mH 10 14 ao))&&(chkTr (unpackSw 0x30a7a219649c61000440b29759d3567e21dc4d064a04438c82421851e6920863dc25c55c4582de) vh tA ai bs)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma uL:X s3 ad 4:=O (G (G (G o7))) J (by decide +kernel)
lemma yn:X sF af 4:=U _ (H (G (G o7))) (Z (F (G (G o7))) uL)
lemma w3:X ql af 4:=U _ (I (G (G o7))) (Z (G (H (G o7))) yn)
lemma ub:X q5 ae 4:=U _ (H (H (G o7))) (Z (F (H (G o7))) w3)
lemma wi:X uf af 4:=U _ (I (H (G o7))) (Z (G (F (G o7))) ub)
lemma yo:X 587202595 af 4:=U _ (H (F (G o7))) (Z (F (F (G o7))) wi)
lemma uc:X nC ao 7:=O (I (F (G o7))) (E (Z (G (I (G o7))) yo) J) (by decide +kernel)
lemma EK:X uB ag 4:=U _ (H (I (G o7))) (Z (G (F (G o7))) ub)
lemma A5:X ug ag 4:=U _ (F (I (G o7))) (Z (I (I (G o7))) EK)
lemma wj:X rz an 4:=U _ (G (G (H o7))) (Z (H (G (H o7))) A5)
lemma yp:X pU an 4:=U _ (F (G (H o7))) (Z (I (G (H o7))) wj)
lemma yv:X pU aj 4:=U _ (G (H (H o7))) (Z (H (H (H o7))) yp)
lemma yq:X qm aj 4:=U _ (F (H (H o7))) (Z (H (G (H o7))) A5)
lemma yr:X sG aj 4:=U _ (I (H (H o7))) (Z (G (F (H o7))) yq)
lemma A8:X 553783329 aj 4:=U _ (H (F (H o7))) (Z (F (F (H o7))) yr)
lemma EL:X vf ai 4:=O (I (F (H o7))) J (by decide +kernel)
lemma A6:X vg ai 4:=U _ (G (I (H o7))) (Z (H (I (H o7))) EL)
lemma yu:X tA ah 4:=U _ (F (I (H o7))) (Z (I (I (H o7))) A6)
lemma EN:X 553650273 af 4:=U _ (G (G (F o7))) (Z (H (G (F o7))) yu)
lemma wm:X pJ ao 7:=U _ (F (G (F o7))) (Z (I (G (F o7))) uc)
lemma EM:X 805309488 ao 3:=O (G (H (F o7))) J (by decide +kernel)
lemma A9:X Ef ao 7:=O (H (H (F o7))) (E (Z (F (H (F o7))) yv) (E EM J)) (by decide +kernel)
lemma wk:X oq ad 6:=O (I (H (F o7))) J (by decide +kernel)
lemma wl:X qR ad 6:=U _ (G (F (F o7))) (Z (H (F (F o7))) wk)
lemma yw:X qn al 6:=U _ (F (F (F o7))) (Z (I (F (F o7))) wl)
lemma w4:X rA al 6:=U _ (G (I (F o7))) (Z (H (I (F o7))) yw)
lemma A7:X tj al 6:=U _ (F (I (F o7))) (Z (I (I (F o7))) w4)
lemma yx:X qw al 6:=U _ (G (G (I o7))) (Z (H (G (I o7))) A7)
lemma uZ:X pV af 6:=U _ (F (G (I o7))) (Z (I (G (I o7))) yx)
lemma wn:X oZ af 6:=U _ (G (H (I o7))) (Z (H (H (I o7))) uZ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yy:X mH ao 10:=O (F (H (I o7))) (E uc (E (Z (F (H (F o7))) yv) (E (Z (F (H (F o7))) A8) (E (Z (G (I (G o7))) EN) (E wm (E A9 (E (Z (G (I (G o7))) wi) (E (Z (G (I (G o7))) wn) (E (Z (G (I (G o7))) yo) (E (Z (F (H (F o7))) yr) J)))))))))) (by decide +kernel)
lemma EO:X q6 aT 10:=U _ (I (H (I o7))) (Z (G (F (I o7))) yy)
lemma Rw:T lA aT 14 [63,rX,nv,mV,mu,lJ,mx,lU,lZ,lK]:=killP (H (F (I o7))) EO
lemma Rx:T lA ao 14 l6:=killP (F (F (I o7))) yy
lemma Bb:X vh ai 4:=U _ (I (F (I o7))) (Z (H (G (F o7))) yu)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o8:((((((((((chkTr (unpackSw 0x41231259849871e61e28c18c1060068a47a4) s5 s3 ad a2)&&(chkTr (unpackSw 0x3cf3913515c64815435054c45827466016c56826437042c61812422041c52838618237e3) 229432 s5 ad cc))&&(cc.all (fun a=>ad.contains a)))&&(checkNodeS qy 8590131224 51539640352 rV pv 2210 7 fT))&&((((aA.all (fun a=>ai.contains a))&&(aA.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x35a7c831c61078a1a200449645e8cc39b80941d88b) oZ qy aE bv))&&(bv.all (fun a=>aA.contains a))))&&((((chkTr (unpackSw 0x40f59571b1c22832051812c62448a1) pV oZ aE bw)&&(bw.all (fun a=>aE.contains a)))&&(chkTr (unpackSw 0x6816066c370574464251349855820d19224f2912d01ce08600439231081f7a4864) tk pV aI dm))&&(dm.all (fun a=>aE.contains a))))&&((((checkNodeS q7 1410334720 21496070144 rV 32 33 6 fU)&&(chkTr (unpackSw 0x201a23234a46211c43454c664321c39d51e3cb54c10628c41759871e8a4458) r3 q7 ap cd))&&(cd.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x8c67818447c2803885) qo r3 al a8)))&&(((((((a8.all (fun a=>ap.contains a))&&(chkTr (unpackSw yj) qp qo al a8))&&(a8.all (fun a=>al.contains a)))&&(chkTr (unpackSw 0x35a7a200418a31c49661041d45e39b) ot q7 ai cd))&&((((chkTr (unpackSw 0x54a48750958b4c85cc) vi ot ai ce)&&(ce.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x437cf1c936165b4d50c585124b3e36dd55778d8d2) oN vi ag dn))&&(dn.all (fun a=>ai.contains a))))&&((((chkTr (unpackSw vj) pW oN ag cf)&&(cf.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x58b70c40910888a2875076983870948162135cc44c15a8dc2d94c83487c41c154a3ca25f307) ou pW ak dp))&&(dp.all (fun a=>ag.contains a))))&&((((chkTr (unpackSw 0x2041c22432c528618109004e0cf15111200d8107ce84f8d189278d5165d769c75d) uC ou al aQ)&&(aQ.all (fun a=>ak.contains a)))&&(chkTr (unpackSw r4) tZ uC al cg))&&(cg.all (fun a=>al.contains a)))))&&(((((((checkNodeS vk 1048592 21479030788 255 0 0 4 [])&&(chkTr (unpackSw 0x55b51e59c4dd5da49924920c28c1cc0c30861060463cf3924123526e16a472266376061f8608238a47e4) qS vk af ch))&&(ch.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x6c660168364270574455824c8643d2) qS qS al a9))&&((((a9.all (fun a=>af.contains a))&&(checkNodeS 51130368 34082816 17047552 511 0 0 4 []))&&(chkTr (unpackSw oW) Eg 51130368 al dq))&&(dq.all (fun a=>ad.contains a))))&&((((chkTr (unpackSw 0x1641240de05201808c76272265061668a8e37d179780b4574183d634d3133874d35082cb1c7) vl Eg aj dr)&&(dr.all (fun a=>al.contains a)))&&(chkTr (unpackSw ov) tm vl aj ds))&&(ds.all (fun a=>aj.contains a))))&&((((checkNodeS vm 9663676736 4294967808 255 0 0 4 [])&&(chkTr (unpackSw 0x8552533d76d40d878f49718d31160e01220f3a36a00a429170810c1ce05e2d2) yk vm ae dt))&&(dt.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x51b4da4995de59d55c8037c27818c688584438934830744c40b3ca2031c21812c6285244) t0 yk af du))))&&(((((((du.all (fun a=>ae.contains a))&&(chkTr (unpackSw 0x6d060e69164d70f7520d601409705311515825018d20f1ce2912d285078e8117cd88f8d2) rB t0 ad bx))&&(bx.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x36441239831e44c3c64e258651649c5ca54465f71e69c7476c11e02a422219f2e024206312008601f1640e07e18e2) tB rB aj bz))&&((((bz.all (fun a=>ad.contains a))&&(chkTr (unpackSw ov) 167977 tB aj bA))&&(bA.all (fun a=>aj.contains a)))&&(checkNodeS my sI sJ lV oJ 0x9659658e38e2 10 fV)))&&((((aI.all (fun a=>al.contains a))&&(aI.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x3434013823054443c64d55935d666171f6a06237626e41e02a322119f2e42627e189f8e2) nJ my aA bB))&&(bB.all (fun a=>aI.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Ba:X s5 ad 4:=U _ (G (G (G o8))) (Z (F (G (G o7))) uL)
lemma Bc:X 229432 ad 4:=U _ (H (G (G o8))) (Z (F (G (G o8))) Ba)
lemma yz:X qy aA 7:=O (I (G (G o8))) (E (Z (G (H (G o8))) Bb) (E (Z (H (H (G o8))) Bc) J)) (by decide +kernel)
lemma w5:X oZ aE 7:=U _ (F (H (G o8))) (Z (I (H (G o8))) yz)
lemma yA:X pV aE 7:=U _ (G (F (G o8))) (Z (H (F (G o8))) w5)
lemma Bh:X tk aI 7:=U _ (F (F (G o8))) (Z (I (F (G o8))) yA)
lemma Bd:X q7 ah 6:=O (G (I (G o8))) (E yu J) (by decide +kernel)
lemma w6:X r3 ap 6:=U _ (H (I (G o8))) (Z (F (I (G o8))) Bd)
lemma w7:X qo al 6:=U _ (I (I (G o8))) (Z (G (G (H o8))) w6)
lemma w8:X qp al 6:=U _ (H (G (H o8))) (Z (F (G (H o8))) w7)
lemma wo:X ot ai 6:=U _ (I (G (H o8))) (Z (F (I (G o8))) Bd)
lemma Be:X vi ai 6:=U _ (G (H (H o8))) (Z (H (H (H o8))) wo)
lemma u0:X oN ag 6:=U _ (F (H (H o8))) (Z (I (H (H o8))) Be)
lemma Bf:X pW ag 6:=U _ (G (F (H o8))) (Z (H (F (H o8))) u0)
lemma u2:X ou ak 6:=U _ (F (F (H o8))) (Z (I (F (H o8))) Bf)
lemma Bg:X uC al 6:=U _ (G (I (H o8))) (Z (H (I (H o8))) u2)
lemma Bi:X tZ al 6:=U _ (F (I (H o8))) (Z (I (I (H o8))) Bg)
lemma EP:X vk ae 4:=O (G (G (F o8))) J (by decide +kernel)
lemma u3:X qS af 4:=U _ (H (G (F o8))) (Z (F (G (F o8))) EP)
lemma Bj:X qS al 4:=U _ (I (G (F o8))) (Z (G (H (F o8))) u3)
lemma EQ:X 51130368 ad 4:=O (H (H (F o8))) J (by decide +kernel)
lemma ER:X Eg al 4:=U _ (F (H (F o8))) (Z (I (H (F o8))) EQ)
lemma yB:X vl aj 4:=U _ (G (F (F o8))) (Z (H (F (F o8))) ER)
lemma Bk:X tm aj 4:=U _ (F (F (F o8))) (Z (I (F (F o8))) yB)
lemma ES:X vm ai 4:=O (G (I (F o8))) J (by decide +kernel)
lemma ET:X yk ae 4:=U _ (H (I (F o8))) (Z (F (I (F o8))) ES)
lemma wp:X t0 af 4:=U _ (I (I (F o8))) (Z (G (G (I o8))) ET)
lemma yC:X rB ad 4:=U _ (H (G (I o8))) (Z (F (G (I o8))) wp)
lemma yD:X tB aj 4:=U _ (I (G (I o8))) (Z (G (H (I o8))) yC)
lemma Bl:X 167977 aj 4:=U _ (H (H (I o8))) (Z (F (H (I o8))) yD)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma w9:X my aI 10:=O (I (H (I o8))) (E Bh (E (Z (G (F (I o8))) w7) (E (Z (G (F (I o8))) w8) (E (Z (G (F (I o8))) Bi) (E (Z (H (F (I o8))) A8) (E (Z (G (F (I o8))) Bj) (E (Z (H (F (I o8))) Bk) (E (Z (H (F (I o8))) Bl) J)))))))) (by decide +kernel)
lemma Bm:X nJ aA 10:=U _ (F (F (I o8))) (Z (I (F (I o8))) w9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o6:((((((((((chkTr (unpackSw 0x417527116d064d60e68f7df5cc58b54a4c7488509) m8 nJ aH dv)&&(dv.all (fun a=>aA.contains a)))&&(chkKill m8 10 14 aH))&&(chkTr (unpackSw w1) q8 nC ao aP))&&((((chkTr (unpackSw rC) q9 q8 aB ci)&&(ci.all (fun a=>ao.contains a)))&&(chkTr (unpackSw 0x68f60e6d071275164d49459818828c0021067a08a4) pK pJ aB bC))&&(bC.all (fun a=>ao.contains a))))&&((((chkTr (unpackSw 0x54a4875094c858b5cc) Eh qS af a9)&&(chkTr (unpackSw 0xa10600e216412301f5214e05625e45a349f) 43620764160 Eh af dw))&&(dw.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x6cc6066986647120c709305f10d54a48750a4e25905cc2491e128f86188e3cf) Ei qS aj a9)))&&((((checkNodeS pX 10200547392 34510735872 rV qM 141474 7 fW)&&(chkTr (unpackSw rC) oN pX aB bD))&&(bD.all (fun a=>ao.contains a)))&&(chkTr (unpackSw 0x7c27818c6885844803) o0 pX ao bD)))&&(((((((chkTr (unpackSw 0x4e6604c81504447628dc5ca2d600f30362179b48919510441071c8a259628a0d06e254a) ot o0 aN cj)&&(cj.all (fun a=>ao.contains a)))&&(checkNodeS lT qq pY lB 32 33 9 dx))&&(chkTr (unpackSw 0x1240d205e01808c7206ce61468885179780b31638a507) qn qn aj b8))&&((((checkNodeS Ej 571080714 144744480 lA nj 8796387 8 fX)&&(chkTr (unpackSw 0x16104f01b0d51097d279e85888c64d6d37073954583503133d640a5095cc4ca48755758b1cb) r5 Ej a7 dy))&&(dy.all (fun a=>ao.contains a)))&&(checkNodeS lT qq pY lB 32 32 9 fY)))&&((((chkTr (unpackSw 0x15c11d0de05a01b0998e27a145030f5ca58b54c4c8489507) o0 qp af dz)&&(dz.all (fun a=>al.contains a)))&&(chkTr (unpackSw 0x68f6516d075270d60e34d40d0451012151d72562d82931944d35937e389f) rD o0 ad dA))&&(dA.all (fun a=>af.contains a))))&&((((chkTr (unpackSw vn) uD rD ad ck)&&(ck.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x3103cf5cc48a5495074c858b74c6096c768a64870b0040c37a2861) 145600 s5 ad cc))&&(checkNodeS uE 135371 43552 ow pv 2208 7 fZ))))&&(((((((chkTr (unpackSw 0x3434053813024443c64c15855024835c654464970b68760874a6cc1c22852031812c42460410811447e181f8e2) sK uE al cl)&&(cl.all (fun a=>ad.contains a)))&&(checkNodeS oN 10737483904 17179911680 rV 0 0 5 []))&&(chkTr (unpackSw 0x1d41932972562d8215) pW oN INP_ALL bE))&&((((chkTr (unpackSw 0x8447c259841288612428c71e4983127a400618c61e8c6803) rD pW INP_ALL f0)&&(chkTr (unpackSw 0x4135964d7df4c71d345e5cc41d58b3dc54a39b509) o0 rD INP_ALL dB))&&(chkTr (unpackSw 0x45030f5d64957446036c66816427052ca1898e27a1) sL o0 INP_ALL f1))&&(chkTr (unpackSw 0x61c0042152972d81962531d43107a2) qo sL INP_ALL f2)))&&((((chkTr (unpackSw 0x31049661c18a0047a2) qp qo INP_ALL bF)&&(chkTr (unpackSw vo) tZ qp INP_ALL f3))&&(checkNodeS pZ 2149203968 38663102464 rV 0 0 5 []))&&(chkTr (unpackSw 0x51f4e04a15e35a456269975d38d4512072cb081145) tC pZ INP_ALL dC)))&&((((chkTr (unpackSw 0x31f78742288a29059671c1043617c91cf4d565b04338a81022251669c0843e284a4648cc) tD tC INP_ALL dD)&&(chkTr (unpackSw 0x8c68038447818857c25de51b55c49959d4da) qT tD INP_ALL dE))&&(chkTr (unpackSw 0x6956136d6717758654) qw qT INP_ALL dF))&&(chkTr (unpackSw 0x55050f5914d25cd48e1cc2c704614134d44d65e7597e48df) 58254 qw INP_ALL c6))))&&(((((((chkTr (unpackSw r4) 3727374 58254 INP_ALL dG)&&(chkTr (unpackSw 0x78788b7c880984a8cc) uF tC INP_ALL dD))&&(chkTr (unpackSw 0x29921b2de1da19d25c40d59310189f) qR uF INP_ALL f4))&&(chkTr (unpackSw 0x3124c858b50948c5c754a6427056836067416c47a4) 208050 qR INP_ALL f5))&&((((chkTr (unpackSw 0x1d410140d29358771989f2d8256215) tX 208050 INP_ALL f6)&&(chkTr (unpackSw yl) t1 tX INP_ALL dH))&&(chkTr (unpackSw s6) 10117158 t1 INP_ALL f7))&&(checkNodeS qY 1720330 10526756 lA nj 8788065 7 f8)))&&((((chkTr (unpackSw 0x41239231259851849871e69e61e28c20c18c1060860068a48247a4) qm rB ad bz)&&(chkTr (unpackSw 0x44830c3c738a34b4095cb48854c5074c958a75a61a6da69a65d2c918b2481420020c20820458e07a08608207e3) sM qm ak bG))&&(bG.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x2832052c61c218124471b40f5855035c64c24815441038a1) rz sM al cm)))&&((((cm.all (fun a=>ak.contains a))&&true)&&true)&&true)))=true:=by decide +kernel
lemma EU:X m8 aH 10:=U _ (G (G (G o6))) (Z (H (G (G o6))) Bm)
lemma Ry:T lA aH 14 [63,rX,nv,mV,mu,lJ,mx,l9,lZ,lK]:=killP (F (G (G o6))) EU
lemma Bn:X q8 ao 7:=U _ (I (G (G o6))) (Z (I (G (F o7))) uc)
lemma Fb:X q9 aB 7:=U _ (G (H (G o6))) (Z (H (H (G o6))) Bn)
lemma Fc:X pK aB 7:=U _ (F (H (G o6))) (Z (I (H (G o6))) wm)
lemma Bo:X Eh af 4:=U _ (G (F (G o6))) (Z (G (H (F o8))) u3)
lemma Bp:X 43620764160 af 4:=U _ (H (F (G o6))) (Z (F (F (G o6))) Bo)
lemma Bq:X Ei aj 4:=U _ (I (F (G o6))) (Z (G (H (F o8))) u3)
lemma xc:X pX ao 7:=O (G (I (G o6))) (E (Z (G (I (G o7))) Bp) (E (Z (F (H (F o7))) yB) (E (Z (F (H (F o7))) Bq) J))) (by decide +kernel)
lemma BE:X oN aB 7:=U _ (H (I (G o6))) (Z (F (I (G o6))) xc)
lemma wq:X o0 ao 7:=U _ (I (I (G o6))) (Z (F (I (G o6))) xc)
lemma Br:X ot aN 7:=U _ (G (G (H o6))) (Z (H (G (H o6))) wq)
lemma E8:T lT aN 9 []:=N (F (G (H o6))) (E Br J) (by decide +kernel)
lemma EV:X qn aj 6:=U _ (I (G (H o6))) (Z (H (I (F o7))) yw)
lemma EW:X Ej ao 8:=O (G (H (H o6))) (E (Z (F (H (F o7))) yv) (E (Z (G (I (G o7))) u3) (E (Z (F (H (F o7))) yq) (E (Z (F (H (F o7))) EV) J)))) (by decide +kernel)
lemma EX:X r5 a7 8:=U _ (H (H (H o6))) (Z (F (H (H o6))) EW)
lemma E6:T lT a7 9 mn:=N (I (H (H o6))) (E EX J) (by decide +kernel)
lemma wr:X o0 af 6:=U _ (G (F (H o6))) (Z (H (F (H o6))) w8)
lemma xd:X rD ad 6:=U _ (F (F (H o6))) (Z (I (F (H o6))) wr)
lemma Bs:X uD ad 6:=U _ (G (I (H o6))) (Z (H (I (H o6))) xd)
lemma Bt:X 145600 ad 4:=U _ (F (I (H o6))) (Z (F (G (G o8))) Ba)
lemma yE:X uE ad 7:=O (I (I (H o6))) (E Bs (E Bt J)) (by decide +kernel)
lemma EY:X sK al 7:=U _ (G (G (F o6))) (Z (H (G (F o6))) yE)
lemma yF:X oN INP_ALL 5:=O (F (G (F o6))) J (by decide +kernel)
lemma Bu:X pW INP_ALL 5:=U _ (I (G (F o6))) (Y 1702 yF)
lemma xe:X rD INP_ALL 5:=U _ (G (H (F o6))) (Y 1708 Bu)
lemma wt:X o0 INP_ALL 5:=U _ (H (H (F o6))) (Y 2701 xe)
lemma yG:X sL INP_ALL 5:=U _ (F (H (F o6))) (Y 2643 wt)
lemma ut:X qo INP_ALL 5:=U _ (I (H (F o6))) (Y 2835 yG)
lemma uu:X qp INP_ALL 5:=U _ (G (F (F o6))) (Y 2393 ut)
lemma u4:X tZ INP_ALL 5:=U _ (H (F (F o6))) (Y 2841 uu)
lemma Bv:X pZ INP_ALL 5:=O (F (F (F o6))) J (by decide +kernel)
lemma yH:X tC INP_ALL 5:=U _ (I (F (F o6))) (Y 2476 Bv)
lemma yI:X tD INP_ALL 5:=U _ (G (I (F o6))) (Y 1260 yH)
lemma yJ:X qT INP_ALL 5:=U _ (H (I (F o6))) (Y 874 yI)
lemma xf:X qw INP_ALL 5:=U _ (F (I (F o6))) (Y 851 yJ)
lemma yK:X 58254 INP_ALL 5:=U _ (I (I (F o6))) (Y 843 xf)
lemma yO:X 3727374 INP_ALL 5:=U _ (G (G (I o6))) (Y 903 yK)
lemma wu:X uF INP_ALL 5:=U _ (H (G (I o6))) (Y 1260 yH)
lemma yL:X qR INP_ALL 5:=U _ (F (G (I o6))) (Y 1230 wu)
lemma yM:X 208050 INP_ALL 5:=U _ (I (G (I o6))) (Y 1244 yL)
lemma uv:X tX INP_ALL 5:=U _ (G (H (I o6))) (Y 3207 yM)
lemma yN:X t1 INP_ALL 5:=U _ (H (H (I o6))) (Y 2253 uv)
lemma Bw:X 10117158 INP_ALL 5:=U _ (F (H (I o6))) (Y 3213 yN)
lemma wv:X qY INP_ALL 7:=O (I (H (I o6))) (E u4 (E xe (E yO (E Bw J)))) (by decide +kernel)
lemma yP:X qm ad 4:=U _ (G (F (I o6))) (Z (G (H (I o8))) yC)
lemma Bx:X sM ak 4:=U _ (H (F (I o6))) (Z (F (F (I o6))) yP)
lemma By:X rz al 4:=U _ (I (F (I o6))) (Z (G (I (I o6))) Bx)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o9:((((((((((chkTr (unpackSw w2) pU rz al dI)&&(dI.all (fun a=>al.contains a)))&&(checkNodeS qr 639254538 144744484 lB ms 2513118308514 9 f9))&&(chkTr (unpackSw 0x55750558b4d15e349d2512022881ce2e019a0c510204f16101b3ce46231c6dd71a75f8638a0) lT qr ar cn))&&((((cn.all (fun a=>al.contains a))&&(aV.all (fun a=>ar.contains a)))&&(chkTr (unpackSw 0x35c42239031644a3c44dd5a35224a35cb54572069c6207486c21c22a12041a22c424306011f09f0231620e38a481f) qz rB ai bz))&&(chkTr (unpackSw 0x54a25c10358929b71540f8a14c81da51b21b5cc2de487199) 15036055552 qz ai bH)))&&((((bH.all (fun a=>ai.contains a))&&(checkNodeS oO 10739073024 21481168896 lA qM 141537 8 ga))&&(aw.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x69a0823a020880e51431f6dd0c53e324b851557464) oO oO aq co)))&&((((co.all (fun a=>aw.contains a))&&(chkTr (unpackSw 0x5dd48b4c55115638dc78a7c481060c6466921c120d343) nK oO aq cp))&&(cp.all (fun a=>aq.contains a)))&&(chkTr (unpackSw 0x3843014053c344634252249f5a35615e44e020a69c) nK nK ax bd)))&&(((((((bd.all (fun a=>aq.contains a))&&(checkNodeS lT qq pY lB 32 32 9 cq))&&(chkTr (unpackSw 0x25020f2911ce2d218d0e20a112306016401f6e26a172366076461f) tE qw ap bu))&&(chkTr (unpackSw vp) px ou ae aQ))&&((((chkTr (unpackSw 0x5615225a34e05e449f2490cf09011104e15200d6db) ot px ap aQ)&&(aQ.all (fun a=>ae.contains a)))&&(chkTr (unpackSw s7) ot tZ INP_ALL gb))&&(chkTr (unpackSw 0x54a3dc48731950939b58b41d4c835a5cc45e) ra ot INP_ALL gc)))&&((((chkTr (unpackSw 0x68409c39022280a5166421e060119f7052a37462e4) ou ra INP_ALL dJ)&&(chkTr (unpackSw 0x2d82152561932971d4) px ou INP_ALL dK))&&(checkNodeS lT qq pY lB qM 145570 9 ge))&&(ap.all (fun a=>a==lZ||ax.contains a))))&&((((lR.all (fun r=>[lZ,lJ,l9,lU].contains r))&&(ap.all (fun a=>a==l9||aV.contains a)))&&(oe.all (fun r=>[l9,lJ,lU].contains r)))&&(ap.all (fun a=>a==lJ||a7.contains a)))))&&(((((((ap.all (fun a=>a==lU||aN.contains a))&&(chkTr (unpackSw 0xa116105501b0cf1098247d879e85288c69e6536cd7073984553543133d44084d658a20c1ca) rb lT aj dL))&&(dL.all (fun a=>ap.contains a)))&&(chkTr (unpackSw 0x45175d8e32cb1455d7) vq rb ag cr))&&((((cr.all (fun a=>aj.contains a))&&(chkTr (unpackSw qe) vr vq ag cr))&&(cr.all (fun a=>ag.contains a)))&&(checkNodeS mt rc rd ma nj 9062692 12 gf)))&&((((aB.all (fun a=>ag.contains a))&&(chkTr (unpackSw 0x71e0a112416301f0e20602212a32e419f2621e05215a45e349f5624e0412) qA tk ax dM))&&(dM.all (fun a=>aI.contains a)))&&(chkTr (unpackSw 0x39b31c41d3d945e35a49621b19929d25c2de1da0047a261c) py nK aq bd)))&&((((chkTr (unpackSw 0x5a1d44e009c68421652280a39011d2975a315e2d85e400461c1a248a7963100dc) p0 py ax bI)&&(bI.all (fun a=>aq.contains a)))&&(chkTr (unpackSw 0x3843014053c344634252249f5a35615e44e022119f2a32622e41e082269c) re nK ax bd))&&(chkTr (unpackSw 0x2611e019f2e42222a33cf5556c3642601746684705) ra ou ap aQ))))&&(((((((chkTr (unpackSw 0x4543183d63953534175d349474860c6ca68964770b2c71881420028e07a0) 798912 qm ae bG)&&(chkTr (unpackSw 0x2972152d81d4193256) rB sM ae cm))&&(checkNodeS qs 302584000 21242880 ow qM 137378 7 gg))&&(chkTr (unpackSw 0x38d4e05a351f4a15e45626427056816037466c41e02a322119f2e426281f) p3 qs ap a4))&&((((a4.all (fun a=>ae.contains a))&&(chkTr (unpackSw rT) oP p3 ap cs))&&(cs.all (fun a=>ap.contains a)))&&(chkTr (unpackSw 0x623506447dc4d61ca1634517458dd5d72cb01c31062278449618a11d7230a16a1) rf pU ai br)))&&((((chkTr (unpackSw 0x3dc31939b41d35a45e) pA rf ai dN)&&(dN.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x24b5570d185d6e33c528759310d89971f40100d79904e7da1528de08f81b) r6 pA ag a5))&&(a5.all (fun a=>ai.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Bz:X pU al 4:=U _ (G (G (G o9))) (Z (H (G (G o9))) By)
lemma BA:X qr al 9:=O (F (G (G o9))) (E Bi (E yw (E w4 (E EY (E (Y 4094 wv) (E Bz (E By J))))))) (by decide +kernel)
lemma xg:X lT ar 9:=U _ (I (G (G o9))) (Z (G (H (G o9))) BA)
lemma E4:T lT aV 9 oK:=rootFree_of_subRefuteFrom _ (Z (H (H (G o9))) xg)
lemma xh:X qz ai 4:=U _ (F (H (G o9))) (Z (G (H (I o8))) yC)
lemma EZ:X 15036055552 ai 4:=U _ (I (H (G o9))) (Z (G (F (G o9))) xh)
lemma yQ:X oO aw 8:=O (H (F (G o9))) (E (Z (F (F (G o9))) wo) (E (Z (F (F (G o9))) EZ) (E (Y 3575 Bu) J))) (by decide +kernel)
lemma yR:X oO aq 8:=U _ (I (F (G o9))) (Z (G (I (G o9))) yQ)
lemma u5:X nK aq 8:=U _ (H (I (G o9))) (Z (F (I (G o9))) yR)
lemma E0:X nK ax 8:=U _ (I (I (G o9))) (Z (G (G (H o9))) u5)
lemma E2:T lT ax 9 oe:=N (H (G (H o9))) (E E0 J) (by decide +kernel)
lemma E1:X tE ap 6:=U _ (F (G (H o9))) (Z (I (G (I o7))) yx)
lemma uM:X px ae 6:=U _ (I (G (H o9))) (Z (H (I (H o8))) u2)
lemma yU:X ot ap 6:=U _ (G (H (H o9))) (Z (H (H (H o9))) uM)
lemma yS:X ot INP_ALL 5:=U _ (F (H (H o9))) (Y 2829 u4)
lemma xi:X ra INP_ALL 5:=U _ (I (H (H o9))) (Y 1836 yS)
lemma yT:X ou INP_ALL 5:=U _ (G (F (H o9))) (Y 1842 xi)
lemma BB:X px INP_ALL 5:=U _ (H (F (H o9))) (Y 1827 yT)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma E3:T lT ap 9 lR:=N (F (F (H o9))) (E E1 (E yU (E (Y 4063 BB) J))) (by decide +kernel)
lemma E5:T lT ap 9 oe:=B lZ (I (F (H o9))) E2 (rootFree_reqMono (G (I (H o9))) E3)
lemma E7:T lT ap 9 oK:=B l9 (H (I (H o9))) E4 (rootFree_reqMono (F (I (H o9))) E5)
lemma E9:T lT ap 9 mn:=B lJ (I (I (H o9))) E6 E7
lemma Fa:T lT ap 9 []:=B lU (G (G (F o9))) E8 E9
lemma yV:X lT ap 9:=subRefuteFrom_of_rootFree Fa
lemma BC:X rb aj 9:=U _ (H (G (F o9))) (Z (F (G (F o9))) yV)
lemma BD:X vq ag 9:=U _ (I (G (F o9))) (Z (G (H (F o9))) BC)
lemma ww:X vr ag 9:=U _ (H (H (F o9))) (Z (F (H (F o9))) BD)
lemma HC:T mt aB 12 []:=N (I (H (F o9))) (E Fb (E Fc (E BE (E (Z (G (F (F o9))) ww) J)))) (by decide +kernel)
lemma Fe:X qA ax 7:=U _ (H (F (F o9))) (Z (F (F (F o9))) Bh)
lemma uN:X py aq 8:=U _ (I (F (F o9))) (Z (G (G (H o9))) u5)
lemma Ff:X p0 ax 8:=U _ (G (I (F o9))) (Z (H (I (F o9))) uN)
lemma Fg:X re ax 8:=U _ (F (I (F o9))) (Z (G (G (H o9))) u5)
lemma Fh:X ra ap 6:=U _ (I (I (F o9))) (Z (H (I (H o8))) u2)
lemma BF:X 798912 ae 4:=U _ (G (G (I o9))) (Z (F (F (I o6))) yP)
lemma xj:X rB ae 4:=U _ (H (G (I o9))) (Z (G (I (I o6))) Bx)
lemma uO:X qs ae 7:=O (F (G (I o9))) (E BF (E xj (E (Y 4087 yL) J))) (by decide +kernel)
lemma yW:X p3 ap 7:=U _ (I (G (I o9))) (Z (G (H (I o9))) uO)
lemma BG:X oP ap 7:=U _ (H (H (I o9))) (Z (F (H (I o9))) yW)
lemma Fd:X rf ai 4:=U _ (I (H (I o9))) (Z (H (H (H o7))) yp)
lemma u6:X pA ai 4:=U _ (G (F (I o9))) (Z (H (F (I o9))) Fd)
lemma BH:X r6 ag 4:=U _ (F (F (I o9))) (Z (I (F (I o9))) u6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pa:((((((((((checkNodeS 31625172829 9999307097 21625865732 lx lK 41398970531 11 gh)&&(ax.all (fun a=>ap.contains a)))&&(ax.all (fun a=>ag.contains a)))&&(checkNodeS mt rc rd ma 32 32 12 gi))&&((((chkTr (unpackSw 0x6816036c47067456425034815445855c64c220728c08110638d41281f8a4) uh pJ aJ bC)&&(chkTr (unpackSw 0x6876d370175f64d50a5845e24d02832e11cf1630513a131f3e24234643648e0) pB pV ah ca))&&(chkTr (unpackSw 0x1847a261c00a4963102838a171b10959540f1ca7e265c0444d63502c48e275c14a5d6450) n3 pB ai ct))&&(ct.all (fun a=>ah.contains a))))&&((((chkTr (unpackSw 0x8620c69e518392824) pC n3 ai bf)&&(bf.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x24b5570dd8516e33c528859411a88e72040201978d60d1cc4d805e7d266434609b80f68f) p4 pC ag a6))&&(a6.all (fun a=>ai.contains a))))&&((((chkTr (unpackSw 0x71168f7524d364d3590417df1c76d0) qA p4 ag cu)&&(cu.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x2cb75d8e31455d74511cb65d7e30454d7351) r7 tB ag bA))&&(chkTr (unpackSw 0x8600c23ce5542486da8e014244e5d42c875a) 20401172480 r7 ag bA)))&&(((((((bA.all (fun a=>ag.contains a))&&(chkTr (unpackSw 0xc524b6e35573d185d66010128771f59340d89961f6a1764) 20719861760 qz ag bH))&&(chkTr (unpackSw 0x5e32d775d4518cb14550b22369d3918170854e01e049f19f562262) 19629416448 qm ag b6))&&(checkNodeS r8 12113219584 17330905088 ow ms 2443359172705 8 gj))&&((((chkTr (unpackSw 0x59571b40f1218832891640600e201f) p5 r8 ar bg)&&(bg.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x69108e38d20d81051265d05d3591d17dc4de60b01130778a48c6d70de3cc25285655870589e5868d8) qs p5 ad cv))&&(cv.all (fun a=>ar.contains a))))&&((((checkNodeS qU 370757632 21241856 qX 32 32 7 dO)&&(chkTr (unpackSw qf) s8 qU ad cw))&&(cw.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x40d59371928710189f) s9 s3 ad a2)))&&((((chkTr (unpackSw ta) 91520 s9 ad bJ)&&(bJ.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x40d4da59951b49d5de55c28710189f) sF s3 ad a2))&&(checkNodeS Ek 370758080 21242880 ob ms 2513169422432 9 gk))))&&(((((((chkTr (unpackSw 0x36341d38531d4573cb4e259c50448b5d654a6607206826237626c81df2a32011a02e32600611210211440e17e48a2) 29444124699 Ek ag dP)&&(dP.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x436491d54db7cf36169521570b2978911417472d35d98cd45f00460a19649c790322850) r9 oq aF bK))&&(bK.all (fun a=>ao.contains a)))&&((((chkTr (unpackSw 0x5c72d375f4598cd14151320768d39f8190814c866036058a29672241c8901044876d03e2) vs Ei ah dQ)&&(dQ.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x3107a218a49661c0043507e21ca4d665c044) vt vs ai cx))&&(cx.all (fun a=>ah.contains a))))&&((((chkTr (unpackSw 0x84755925f3d36cd0c178949b1a131560f00380b51d22339769108559d41d7c84da35a8cc5de45e) 419432000 vt ah cx)&&(cx.all (fun a=>ai.contains a)))&&(checkNodeS qB 9999221056 21625832960 lA qM 137441 8 gl))&&(aF.all (fun a=>ah.contains a))))&&((((chkTr (unpackSw 0x6e160365570974f0df05310714d5605885ce2632d18d0) p0 qB aJ bL)&&(bL.all (fun a=>aF.contains a)))&&(checkNodeS vu 11106517402 21609055748 mo 32 32 9 gm))&&(chkTr (unpackSw 0x7525d218860e7a000249a3146d05506544ce71159168f50f) 31138633565 vu aJ dR))))&&(((((((dR.all (fun a=>aJ.contains a))&&(checkNodeS mt rc rd ma nj 9054372 12 gn))&&(aJ.all (fun a=>ag.contains a)))&&(chkTr (unpackSw vj) qD oO aK cp))&&((((chkTr (unpackSw vn) re nK aK bd)&&(chkTr (unpackSw 0x1d42152972d800461c19648a7a2310) p0 py aK bI))&&(chkTr (unpackSw 0x4f34365b7e14d51c914344f75b8e15d52c908f0d000d111) rF nC au aP))&&(chkTr (unpackSw 0x5172442052831c22c618139169d823) pK rF au bM)))&&((((bM.all (fun a=>au.contains a))&&(chkTr (unpackSw 0xdc25c05a1da11b28370959540f8a100919b60349530f7a115e2de) uh pK aU dS))&&(dS.all (fun a=>au.contains a)))&&(checkNodeS lY tn t4 qZ 32 33 9 dT)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Fi:X 31625172829 ax 11:=O (G (G (G pa))) (E Fe (E Ff (E Fg (E (Z (H (G (G pa))) Fh) (E (Z (H (G (G pa))) BG) (E (Z (F (G (G pa))) BH) J)))))) (by decide +kernel)
lemma HA:T mt ax 12 rE:=N (I (G (G pa))) (E Fi J) (by decide +kernel)
lemma Fu:X uh aJ 7:=U _ (G (H (G pa))) (Z (I (H (G o6))) wm)
lemma yX:X pB ah 6:=U _ (H (H (G pa))) (Z (H (H (I o7))) uZ)
lemma u7:X n3 ai 6:=U _ (F (H (G pa))) (Z (I (H (G pa))) yX)
lemma wx:X pC ai 6:=U _ (G (F (G pa))) (Z (H (F (G pa))) u7)
lemma yY:X p4 ag 6:=U _ (F (F (G pa))) (Z (I (F (G pa))) wx)
lemma Fj:X qA ag 6:=U _ (G (I (G pa))) (Z (H (I (G pa))) yY)
lemma yZ:X r7 ag 4:=U _ (F (I (G pa))) (Z (F (H (I o8))) yD)
lemma y0:X 20401172480 ag 4:=U _ (I (I (G pa))) (Z (G (G (H pa))) yZ)
lemma BI:X 20719861760 ag 4:=U _ (H (G (H pa))) (Z (G (F (G o9))) xh)
lemma Fk:X 19629416448 ag 4:=U _ (F (G (H pa))) (Z (G (F (H o7))) yq)
lemma y1:X r8 ag 8:=O (I (G (H pa))) (E Fj (E yY (E BH (E yZ (E y0 (E BI (E Fk J))))))) (by decide +kernel)
lemma u8:X p5 ar 8:=U _ (G (H (H pa))) (Z (H (H (H pa))) y1)
lemma BJ:X qs ad 8:=U _ (F (H (H pa))) (Z (I (H (H pa))) u8)
lemma y2:X qU ad 7:=O (G (F (H pa))) (E wl J) (by decide +kernel)
lemma BK:X s8 ad 7:=U _ (H (F (H pa))) (Z (F (F (H pa))) y2)
lemma xk:X s9 ad 4:=U _ (I (F (H pa))) (Z (F (G (G o7))) uL)
lemma Fl:X 91520 ad 4:=U _ (G (I (H pa))) (Z (H (I (H pa))) xk)
lemma Fm:X sF ad 4:=U _ (F (I (H pa))) (Z (F (G (G o7))) uL)
lemma Fo:X Ek ad 9:=O (I (I (H pa))) (E BJ (E BK (E y2 (E Fl (E Fm (E xk (E uL J))))))) (by decide +kernel)
lemma y5:X 29444124699 ag 9:=U _ (G (G (F pa))) (Z (H (G (F pa))) Fo)
lemma y3:X oq ao 6:=O (I (H (F o7))) J (by decide +kernel)
lemma Fr:X r9 aF 6:=U _ (F (G (F pa))) (Z (I (G (F pa))) y3)
lemma Fp:X vs ah 4:=U _ (G (H (F pa))) (Z (H (H (F pa))) Bq)
lemma Fq:X vt ai 4:=U _ (F (H (F pa))) (Z (I (H (F pa))) Fp)
lemma Fs:X 419432000 ah 4:=U _ (G (F (F pa))) (Z (H (F (F pa))) Fq)
lemma y4:X qB aF 8:=O (F (F (F pa))) (E Fr (E (Z (I (F (F pa))) Fs) (E (Z (I (F (F pa))) yX) J))) (by decide +kernel)
lemma Ft:X p0 aJ 8:=U _ (G (I (F pa))) (Z (H (I (F pa))) y4)
lemma BL:X vu aJ 9:=O (F (I (F pa))) (E Ft J) (by decide +kernel)
lemma Fv:X 31138633565 aJ 9:=U _ (I (I (F pa))) (Z (G (G (I pa))) BL)
lemma Hy:T mt aJ 12 qC:=N (H (G (I pa))) (E Fu (E (Z (F (G (I pa))) y5) (E BL (E Fv J)))) (by decide +kernel)
lemma BS:X qD aK 8:=U _ (I (G (I pa))) (Z (F (I (G o9))) yR)
lemma FL:X re aK 8:=U _ (G (H (I pa))) (Z (G (G (H o9))) u5)
lemma FM:X p0 aK 8:=U _ (H (H (I pa))) (Z (H (I (F o9))) uN)
lemma xl:X rF au 7:=U _ (F (H (I pa))) (Z (I (G (F o7))) uc)
lemma BM:X pK au 7:=U _ (I (H (I pa))) (Z (G (F (I pa))) xl)
lemma Fw:X uh aU 7:=U _ (H (F (I pa))) (Z (F (F (I pa))) BM)
lemma FI:T lY aU 9 []:=N (I (F (I pa))) (E Fw J) (by decide +kernel)
abbrev y7:List St:=(Rq lY tn gq an nL qZ nq 613566756 9).flatMap (kidsL lY qZ nq 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FD:(Rq lY tn gq an nL qZ nq 613566756 9).all (fun s=>!isGoalW tn s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FC:(y7.take 31).all (Fn lY tn t4 qZ nq 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FB:(y7.drop 31).all (Fn lY tn t4 qZ nq 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pb:((((((((((checkNodeS lY tn t4 qZ 32 33 9 gp)&&(chkTr (unpackSw 0x59d72342312351e6a439809280620c5da76045414e8c22c84d965f35304d7c11c755c6e23e20e248d60d30101f) sW nC aX aP))&&(chkTr (unpackSw 0x2211e02622e429f1a30950540d61581130178157d48568d889779340d719) uh sW bh bN))&&(bN.all (fun a=>aX.contains a)))&&((((chkTr (unpackSw vv) 83906565 t0 af bx)&&(chkTr (unpackSw 0x6826c875472060e3853603cb4574233230c91551210212d62a21a25a44a489f) 90134 83906565 an bM))&&(bM.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x8669e20c518824392) 204850 90134 an dU)))&&((((dU.all (fun a=>an.contains a))&&(chkTr (unpackSw 0x10140d28759371989f) t5 204850 an dV))&&(dV.all (fun a=>an.contains a)))&&(chkTr (unpackSw 0x5a15944d7418df5d32c701d3116057a349718b11d0dc09b) ui t5 an bO)))&&((((bO.all (fun a=>an.contains a))&&(chkTr (unpackSw 0x54a4c84875095cc58b6ca64860768974c70b) 910 q5 ak aM))&&(chkTr (unpackSw qN) rg 910 ak aM))&&(aM.all (fun a=>ak.contains a))))&&(((((((chkTr (unpackSw 0x24e1a02d421a28284d8d381988145639c40451e586703) 50344128 rg an bi)&&(bi.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x4808b69d20551782339114c0070ca) sM rz an b5))&&(checkNodeS lY tn t4 qZ nq 613566756 9 gq))&&((((an.all (fun a=>a==63||bh.contains a))&&(an.all (fun a=>a==mm||au.contains a)))&&(ox.all (fun r=>[mm,rX].contains r)))&&(an.all (fun a=>a==rX||aU.contains a))))&&((((chkTr (unpackSw 0x4734b6497cc4ca15f4637615e230560348470f5906d5) lY lY ak cy)&&(cy.all (fun a=>an.contains a)))&&(chkTr (unpackSw 0x21d2d11d718526374f6556036e13583063e44825600df) qE ou ag aQ))&&(chkTr (unpackSw 0x1631240e006201f0a17647236e266061f6a18e38604513ce5d75542cb248) rf pU ap dW)))&&((((dW.all (fun a=>al.contains a))&&(chkTr (unpackSw 0x88b7878487ca8098cc0c23ce6da554) 74898 rf ak dX))&&(dX.all (fun a=>ap.contains a)))&&(chkTr (unpackSw 0x69d5172051812442832c61c2391823) tp ql af bq))))&&(((((((chkTr (unpackSw 0x6877017536cd65f08b1570d10632d524f1e15524e4362) rG tp ah bP)&&(bP.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x19d7a360b00549731121b1da2de25c) rG rG ag bQ))&&(bQ.all (fun a=>ah.contains a)))&&((((checkNodeS mt rc rd ma pL 0x279e59628a38e3 12 gr)&&(aK.all (fun a=>ag.contains a)))&&(aK.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x890480070ca71e10c4122868a4598) pK nC aL aP)))&&((((chkTr (unpackSw sc) q9 q8 aL ci)&&(chkTr (unpackSw sc) qE pX aL bD))&&(chkTr (unpackSw 0x5024da48e5c85a055a68465c61074a7228037c478f8c98838423813504474012051c21812cb283244086044) nK qB aB bL))&&(aW.all (fun a=>ar.contains a))))&&((((chkTr (unpackSw sd) p6 qy aA bv)&&(checkNodeS lT qq pY lB 32 33 9 dY))&&(chkTr (unpackSw 0x2501cd18e2d221128f7df8234d351765969d041085) r7 rg ad bi))&&(chkTr (unpackSw 0x4413043c63823434055d34965147446066c16836427052c61812442021c32851410048df7a2820) AW oq aC bK))))&&(((((((chkTr (unpackSw 0x4965145d600408214418a2082ca71161068e64f74d6d289179280f7ce8d084d38e) tE oq aC bK)&&(chkTr (unpackSw 0x36338531d4573cb4e258b50449c5d654a65f68175c6c71e02a320219f2e22600611440e17e4) vw qU ag cw))&&(chkTr (unpackSw 0x2605640df6e13e328e59210d70f1824866034cc649755) 31138631709 vw ad dZ))&&(dZ.all (fun a=>ag.contains a)))&&((((checkNodeS pM 605179905 25428004 ow 0 0 6 [])&&(chkTr (unpackSw 0x41238d4e05a451f4a15e35626427066816037456c41c22852031812c62440601230a101f1640e28a481f) vx pM ad bF))&&(bF.all (fun a=>ad.contains a)))&&(checkNodeS lT qq pY lB nq 579217572 9 gt)))&&((((aC.all (fun a=>ad.contains a))&&(chkTr (unpackSw se) uH qY INP_ALL gu))&&(chkTr (unpackSw qg) rI uH INP_ALL d0))&&(chkTr (unpackSw 0x16401f0e20a1060123) rh rI INP_ALL gv)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma FG:T lY au 9 uG:=N (G (G (G pb))) (E xl J) (by decide +kernel)
lemma y6:X sW aX 7:=U _ (H (G (G pb))) (Z (I (G (F o7))) uc)
lemma Fx:X uh bh 7:=U _ (F (G (G pb))) (Z (I (G (G pb))) y6)
lemma FE:T lY bh 9 ox:=N (I (F (I pa))) (E Fx J) (by decide +kernel)
lemma Fy:X 83906565 af 4:=U _ (G (H (G pb))) (Z (F (G (I o8))) wp)
lemma BN:X 90134 an 4:=U _ (H (H (G pb))) (Z (F (H (G pb))) Fy)
lemma Fz:X 204850 an 4:=U _ (I (H (G pb))) (Z (G (F (G pb))) BN)
lemma xm:X t5 an 4:=U _ (H (F (G pb))) (Z (F (F (G pb))) Fz)
lemma BO:X ui an 4:=U _ (I (F (G pb))) (Z (G (I (G pb))) xm)
lemma FA:X 910 ak 4:=U _ (H (I (G pb))) (Z (G (F (G o7))) ub)
lemma xn:X rg ak 4:=U _ (F (I (G pb))) (Z (I (I (G pb))) FA)
lemma BP:X 50344128 an 4:=U _ (G (G (H pb))) (Z (H (G (H pb))) xn)
lemma BQ:X sM an 4:=U _ (F (G (H pb))) (Z (I (G (H o7))) wj)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FF:T lY an 9 nL:=N (I (G (H pb))) (E wj (E BO (E BP (E BQ (E BN J))))) (expandR lY tn t4 qZ nq 6 (Rq lY tn gq an nL qZ nq 613566756 9) FD (all_first y7 (Fn lY tn t4 qZ nq 8) 31 FC FB))
lemma FH:T lY an 9 ox:=B 63 (G (H (H pb))) FE FF
lemma FJ:T lY an 9 uG:=B mm (H (H (H pb))) FG (rootFree_reqMono (F (H (H pb))) FH)
lemma FK:T lY an 9 []:=B rX (I (H (H pb))) FI FJ
lemma y8:X lY an 9:=subRefuteFrom_of_rootFree FK
lemma xo:X lY ak 9:=U _ (G (F (H pb))) (Z (H (F (H pb))) y8)
lemma u9:X qE ag 6:=U _ (F (F (H pb))) (Z (H (I (H o8))) u2)
lemma BR:X rf ap 4:=U _ (I (F (H pb))) (Z (G (I (H pb))) Bz)
lemma xp:X 74898 ak 4:=U _ (H (I (H pb))) (Z (F (I (H pb))) BR)
lemma wy:X tp af 4:=U _ (I (I (H pb))) (Z (F (H (G o7))) w3)
lemma y9:X rG ah 4:=U _ (G (G (F pb))) (Z (H (G (F pb))) wy)
lemma FN:X rG ag 4:=U _ (F (G (F pb))) (Z (I (G (F pb))) y9)
lemma Hw:T mt aK 12 rH:=N (G (H (F pb))) (E BS (E FL (E FM (E (Z (H (H (F pb))) ww) (E (Z (F (H (F pb))) xo) (E (Z (H (H (F pb))) u0) (E (Z (H (H (F pb))) u9) (E (Z (F (H (F pb))) xp) (E (Z (H (H (F pb))) FN) J))))))))) (by decide +kernel)
lemma Hn:X pK aL 7:=U _ (I (H (F pb))) (Z (I (G (F o7))) uc)
lemma Ch:X q9 aL 7:=U _ (G (F (F pb))) (Z (H (H (G o6))) Bn)
lemma Ho:X qE aL 7:=U _ (H (F (F pb))) (Z (F (I (G o6))) xc)
lemma FO:X nK aB 8:=U _ (F (F (F pb))) (Z (H (I (F pa))) y4)
lemma FX:T lT aB 9 []:=N (H (G (H o9))) (E FO J) (by decide +kernel)
lemma FV:T lT aW 9 ni:=rootFree_of_subRefuteFrom _ (Z (I (F (F pb))) xg)
lemma zd:X p6 aA 7:=U _ (G (I (F pb))) (Z (I (H (G o8))) yz)
lemma FT:T lT aA 9 oE:=N (H (I (F pb))) (E zd J) (by decide +kernel)
lemma zf:X r7 ad 4:=U _ (F (I (F pb))) (Z (H (G (H pb))) xn)
lemma BU:X AW aC 6:=U _ (I (I (F pb))) (Z (I (G (F pa))) y3)
lemma FP:X tE aC 6:=U _ (G (G (I pb))) (Z (I (G (F pa))) y3)
lemma BT:X vw ag 7:=U _ (H (G (I pb))) (Z (F (F (H pa))) y2)
lemma BV:X 31138631709 ad 7:=U _ (F (G (I pb))) (Z (I (G (I pb))) BT)
lemma ze:X pM ad 6:=O (G (H (I pb))) J (by decide +kernel)
lemma BW:X vx ad 6:=U _ (H (H (I pb))) (Z (F (H (I pb))) ze)
lemma FQ:T lT aC 9 n4:=N (I (H (I pb))) (E (Z (G (F (I pb))) zf) (E BU (E FP (E (Z (G (F (I pb))) BV) (E (Z (G (F (I pb))) BW) J))))) (by decide +kernel)
lemma wz:X uH INP_ALL 7:=U _ (H (F (I pb))) (Y 2957 wv)
lemma ud:X rI INP_ALL 7:=U _ (F (F (I pb))) (Y 2951 wz)
lemma va:X rh INP_ALL 7:=U _ (I (F (I pb))) (Y 2899 ud)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pc:((((((((((chkTr (unpackSw ri) sf rh INP_ALL d1)&&(chkTr (unpackSw rZ) nK sf INP_ALL c7))&&(chkTr (unpackSw 0x55050f58e4d15d248d25020f2911ce2d218d10240e71a8a0) 114716 q5 ad aM))&&(checkNodeS lT qq pY lB nj 9586785 9 gw))&&((((ad.all (fun a=>a==lJ||aC.contains a))&&(ad.all (fun a=>a==lU||aA.contains a)))&&(n4.all (fun r=>[lU,l9,lZ].contains r)))&&(ad.all (fun a=>a==l9||aW.contains a))))&&((((ad.all (fun a=>a==lZ||aB.contains a))&&(chkTr (unpackSw 0x35340738145f3d94d658a5044995e255c65c7086827601ca2052e30441617e2) sN lT ah d2))&&(d2.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x48202060e19431a7885a010871a28240e8944c60646521d835e7cc5030a168f2215440e26d0262) rj sN an cz)))&&((((cz.all (fun a=>ah.contains a))&&(chkTr (unpackSw 0x69e08620c518392824) uj tp af bP))&&(chkTr (unpackSw 0x71e59828c1064128a4) uk ql af bq))&&(checkNodeS qV 872415569 16780324 ow ms 2305920219361 8 gx)))&&(((((((chkTr (unpackSw 0x50849a5e058254e68775f7016cd80c88685238a404283) oP qV ah bj)&&(bj.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x6d07111884940027a060e31a75268f) vy oP an d3))&&(d3.all (fun a=>ah.contains a)))&&((((chkTr (unpackSw 0x1d42152972d8193256) p3 vy an d4)&&(d4.all (fun a=>an.contains a)))&&(checkNodeS lM p7 p8 lB 32 32 9 c8))&&(checkNodeS l7 oQ oR lx pv pv 10 gy)))&&((((aR.all (fun a=>an.contains a))&&(checkNodeS lM p7 p8 lB 32 32 9 cq))&&(chkTr (unpackSw 0x6541e008669822451e80c39210171329f59988740d0046161a249c78a3106d6262) px o0 aG cj))&&(checkNodeS lM p7 p8 lB 32 33 9 d5)))&&((((checkNodeS lM p7 p8 lB 32 32 9 d6)&&(chkTr (unpackSw qN) vz uH INP_ALL d0))&&(chkTr (unpackSw 0x2cb8e34515d775d145) qD vz INP_ALL gz))&&(chkTr (unpackSw r4) oO qD INP_ALL gA))))&&(((((((chkTr (unpackSw sg) 5767190 q5 ae aM)&&(checkNodeS lM p7 p8 lB nq 596265249 9 gB))&&(ae.all (fun a=>a==lU||aw.contains a)))&&(lG.all (fun r=>oF.contains r)))&&((((ae.all (fun a=>a==l9||aG.contains a))&&(lL.all (fun r=>sT.contains r)))&&(ae.all (fun a=>a==lZ||aq.contains a)))&&(mP.all (fun r=>t8.contains r))))&&((((ae.all (fun a=>a==mx||aR.contains a))&&(chkTr (unpackSw 0x34341531b4493e14c549d5cb5636417476df1c62640e0) lM lM ag bR))&&(bR.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x2566d02977111944880027a060e31a2d875221568f) rj vr ag d7)))&&((((d7.all (fun a=>ag.contains a))&&(checkNodeS l7 oQ oR lx pv pv 10 gC))&&(checkNodeS mL sh si mo 32 33 9 dY))&&(chkTr (unpackSw 0x35a14345b74f8e15d52c93dc31941d) n3 qy aH bv))))&&(((((((checkNodeS mL sh si mo 32 33 9 gD)&&(chkTr (unpackSw 0xd924d6c15473df85305d1d16454cb3637d72a359101b18f60348932179509e21268650c3a4818) sj Ef aY d8))&&(d8.all (fun a=>ao.contains a)))&&(checkNodeS mL sh si mo qM 137378 9 gE))&&((((aY.all (fun a=>ai.contains a))&&(aY.all (fun a=>al.contains a)))&&(chkTr (unpackSw 0x10359528971b40f8a1) tF qz ai bH))&&(chkTr (unpackSw rZ) p6 n3 ai bf)))&&((((checkNodeS mL sh si mo lK 37120788644 9 gF)&&(ai.all (fun a=>a==63||aY.contains a)))&&(ai.all (fun a=>a==mm||aH.contains a)))&&(nW.all (fun r=>[mm,nv].contains r))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma uw:X sf INP_ALL 7:=U _ (G (G (G pc))) (Y 2930 va)
lemma vb:X nK INP_ALL 7:=U _ (H (G (G pc))) (Y 1849 uw)
lemma zg:X 114716 ad 4:=U _ (F (G (G pc))) (Z (G (F (G o7))) ub)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FR:T lT ad 9 lR:=N (I (G (G pc))) (E (Y 4091 vb) (E BV (E zg (E zf J)))) (by decide +kernel)
lemma FU:T lT ad 9 n4:=B lJ (G (H (G pc))) FQ FR
lemma FW:T lT ad 9 oE:=B lU (H (H (G pc))) FT (rootFree_reqMono (F (H (G pc))) FU)
lemma FY:T lT ad 9 ni:=B l9 (I (H (G pc))) FV FW
lemma FZ:T lT ad 9 []:=B lZ (G (F (G pc))) FX FY
lemma wB:X lT ad 9:=subRefuteFrom_of_rootFree FZ
lemma xq:X sN ah 9:=U _ (H (F (G pc))) (Z (F (F (G pc))) wB)
lemma F0:X rj an 9:=U _ (I (F (G pc))) (Z (G (I (G pc))) xq)
lemma zh:X uj af 4:=U _ (H (I (G pc))) (Z (H (G (F pb))) wy)
lemma zi:X uk af 4:=U _ (F (I (G pc))) (Z (F (H (G o7))) w3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xr:X qV af 8:=O (I (I (G pc))) (E wn (E wy (E zh (E wp (E zi (E w3 (E uZ J))))))) (by decide +kernel)
lemma zj:X oP ah 8:=U _ (G (G (H pc))) (Z (H (G (H pc))) xr)
lemma BX:X vy an 8:=U _ (F (G (H pc))) (Z (I (G (H pc))) zj)
lemma xt:X p3 an 8:=U _ (G (H (H pc))) (Z (H (H (H pc))) BX)
lemma zk:X lM an 9:=O (F (H (H pc))) (E xt J) (by decide +kernel)
lemma Hk:T l7 an 10 []:=N (I (H (H pc))) (E F0 (E zk J)) (by decide +kernel)
lemma F7:T lM aR 9 []:=rootFree_of_subRefuteFrom _ (Z (G (F (H pc))) zk)
lemma F5:T lM aq 9 qP:=N (H (F (H pc))) (E u5 J) (by decide +kernel)
lemma BY:X px aG 7:=U _ (F (F (H pc))) (Z (H (G (H o6))) wq)
lemma F3:T lM aG 9 mP:=N (I (F (H pc))) (E BY J) (by decide +kernel)
lemma F1:T lM aw 9 lL:=N (G (I (H pc))) (E yQ J) (by decide +kernel)
lemma zl:X vz INP_ALL 7:=U _ (H (I (H pc))) (Y 2951 wz)
lemma zm:X qD INP_ALL 7:=U _ (F (I (H pc))) (Y 2982 zl)
lemma zn:X oO INP_ALL 7:=U _ (I (I (H pc))) (Y 1958 zm)
lemma BZ:X 5767190 ae 4:=U _ (G (G (F pc))) (Z (G (F (G o7))) ub)
lemma F2:T lM ae 9 lG:=N (H (G (F pc))) (E (Y 4087 zn) (E ub (E BZ (E uM (E (Y 4087 yS) J))))) (by decide +kernel)
lemma F4:T lM ae 9 lL:=B lU (F (G (F pc))) F1 (rootFree_reqMono (I (G (F pc))) F2)
lemma F6:T lM ae 9 mP:=B l9 (G (H (F pc))) F3 (rootFree_reqMono (H (H (F pc))) F4)
lemma F8:T lM ae 9 qP:=B lZ (F (H (F pc))) F5 (rootFree_reqMono (I (H (F pc))) F6)
lemma F9:T lM ae 9 []:=B mx (G (F (F pc))) F7 F8
lemma uQ:X lM ae 9:=subRefuteFrom_of_rootFree F9
lemma xu:X lM ag 9:=U _ (H (F (F pc))) (Z (F (F (F pc))) uQ)
lemma Ga:X rj ag 9:=U _ (I (F (F pc))) (Z (G (I (F pc))) ww)
lemma Hi:T l7 ag 10 qP:=N (H (I (F pc))) (E xu (E Ga J)) (by decide +kernel)
lemma Gj:T mL aA 9 []:=N (F (I (F pc))) (E zd J) (by decide +kernel)
lemma Gb:X n3 aH 7:=U _ (I (I (F pc))) (Z (I (H (G o8))) yz)
lemma Gh:T mL aH 9 rE:=N (G (G (I pc))) (E Gb J) (by decide +kernel)
lemma Gc:X sj aY 7:=U _ (H (G (I pc))) (Z (F (G (I pc))) A9)
lemma Gf:T mL aY 9 nW:=N (I (G (I pc))) (E (Z (G (H (I pc))) u7) (E (Z (H (H (I pc))) w4) (E Gc J))) (by decide +kernel)
lemma Gd:X tF ai 4:=U _ (F (H (I pc))) (Z (G (F (G o9))) xh)
lemma Ge:X p6 ai 6:=U _ (I (H (I pc))) (Z (H (F (G pa))) u7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gg:T mL ai 9 uI:=N (G (F (I pc))) (E xh (E u7 (E u6 (E Gd (E A6 (E Ge J)))))) (by decide +kernel)
lemma Gi:T mL ai 9 nW:=B 63 (H (F (I pc))) Gf Gg
lemma Gk:T mL ai 9 rE:=B mm (F (F (I pc))) Gh (rootFree_reqMono (I (F (I pc))) Gi)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pd:((((((((((ai.all (fun a=>a==nv||aA.contains a))&&(chkTr (unpackSw 0x5d7d11cb3636454d70de85224c3e46c655808682420c39269e51801e79218c324606498) oy mL aj bZ))&&(bZ.all (fun a=>ai.contains a)))&&(chkTr (unpackSw sd) mL oy ar bn))&&((((bn.all (fun a=>aj.contains a))&&(chkTr (unpackSw tb) tq qs al d9))&&(d9.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x8d88138567958977d420715e0990dc01b11d05a38d) oP tq af ea)))&&((((ea.all (fun a=>al.contains a))&&(chkTr (unpackSw 0x5e34914dd50554b7927de80684c60e6826c82912d218d1ce20124d310384004) qF oP an cA))&&(cA.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x4f34365b7e14d51c915044475c8e25d62ca01130561d7a349718b) AX qF ar bS)))&&((((bS.all (fun a=>an.contains a))&&(checkNodeS l7 oQ oR lx pv 2144 10 gG))&&(chkTr (unpackSw 0x54950a5884cb5cc4872432042821c52c61810c31023e13a242036346431f6db71a) tG p6 aV ch))&&(ch.all (fun a=>aA.contains a))))&&(((((((checkNodeS lM p7 p8 lB 32 33 9 gH)&&(aX.all (fun a=>an.contains a)))&&(checkNodeS lM p7 p8 lB 32 33 9 dx))&&(chkTr (unpackSw qc) tH pZ INP_ALL dC))&&((((chkTr (unpackSw pD) pB tH INP_ALL eb)&&(chkTr (unpackSw 0x1812838a171b10959540f1c22c6244) tI pB INP_ALL gI))&&(chkTr (unpackSw 0x47a268f75264e6106cd71149618a) p6 tI INP_ALL ec))&&(chkTr (unpackSw 0xa116406001f0e21236957586546136d6717) tG rA ap b9)))&&((((checkNodeS lM p7 p8 lB nq 562710754 9 gJ)&&(ap.all (fun a=>a==mx||aX.contains a)))&&(chkTr (unpackSw 0x56351158b4c55cb49d26421228c1c619e0e008e10601a3e141231b6df71e8a4) pE lM ai ed))&&(ed.all (fun a=>ap.contains a))))&&((((chkTr (unpackSw 0x1d41932d8256215297) lM pE ai ee)&&(ee.all (fun a=>ai.contains a)))&&(checkNodeS l7 oQ oR lx pv pv 10 gK))&&(chkTr (unpackSw 0x2972152d81d319425671168f75264d60e6d04173954583543133d60417df) tc qV ad bj))))&&(((((((chkTr (unpackSw 0x3434023853014443c64c55835024815c654465b71b75c1c92892ca1447e18a18e2) AX tc al cB)&&(cB.all (fun a=>ad.contains a)))&&(checkNodeS l7 oQ oR lx 32 33 10 ef))&&(chkTr (unpackSw 0xdd55a25e3d985b5822864018831d83537d522439f447) n3 n3 af bf))&&((((checkNodeS qt 838861011 16780320 qX pv 2208 7 gL)&&(chkTr (unpackSw 0x2a32242e11e01a225f69e61c4233a146436031f3e25a35245e14e04a255f086004) 32715571230 qt af bT))&&(bT.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x861061991da21e25c29b2dd3924124994da51d55c59e5db8248a4) qn 58254 INP_ALL dG)))&&((((chkTr (unpackSw 0x75b1435d544f2c98e1) rA qn INP_ALL gM)&&(checkNodeS pM 605179905 25428004 ow 32 32 6 gN))&&(chkTr (unpackSw l8) El pM INP_ALL c9))&&(chkTr (unpackSw 0x61c49618a0043107a2) sK El INP_ALL gO)))&&((((chkTr (unpackSw 0x8c68038447858817c22de21b25c19d2991da497311) tj tD INP_ALL dE)&&(checkNodeS Em 102236170 136314884 tY 0 0 4 []))&&(checkNodeS En 370671642 140509188 qX pv 2144 6 gP))&&(chkTr (unpackSw pQ) qU En INP_ALL gQ))))&&(((((((chkTr (unpackSw qf) s8 qU INP_ALL eg)&&(chkTr (unpackSw 0x28c2081c771268e75164d60f6d038d34d5865025c54c14835440810418a48207df) sO s8 INP_ALL eh))&&(chkTr (unpackSw qd) qt sO INP_ALL gR))&&(chkTr (unpackSw 0x2e419f2621e02a3221) vA qt INP_ALL ei))&&((((chkTr (unpackSw vB) vC vA INP_ALL gS)&&(chkTr (unpackSw 0x14e11a0e00140887516e361768b8d079680a31838c507) sj vC INP_ALL gT))&&(chkTr (unpackSw 0x5d7d11cb3636454d70db84f2493e16c355501978d15e8d2) vD sj INP_ALL bn))&&(chkTr (unpackSw 0x4e008669e20c5248183925a349f562) ul vD INP_ALL bZ)))&&((((chkTr (unpackSw s6) Eo ul INP_ALL ej)&&(checkNodeS 3146508 1048840 2097668 511 0 0 3 []))&&(chkTr (unpackSw 0x55c50459c4ca5d04a22592012a21c72cd19f0de08611004d1520243db39241e3643216dd6626237df) tm 3146508 INP_ALL gU))&&(chkTr (unpackSw 0x15c11d0de05a01b0998e27a145030f5d64952ca189) 738197548 tm INP_ALL gV)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Gl:T mL ai 9 []:=B nv (G (G (G pd))) Gj Gk
lemma zo:X mL ai 9:=subRefuteFrom_of_rootFree Gl
lemma xv:X oy aj 9:=U _ (H (G (G pd))) (Z (F (G (G pd))) zo)
lemma Gm:X mL ar 9:=U _ (I (G (G pd))) (Z (G (H (G pd))) xv)
lemma xw:X tq al 8:=U _ (H (H (G pd))) (Z (F (H (G pd))) BJ)
lemma xx:X oP af 8:=U _ (I (H (G pd))) (Z (G (F (G pd))) xw)
lemma xy:X qF an 8:=U _ (H (F (G pd))) (Z (F (F (G pd))) xx)
lemma Gn:X AX ar 8:=U _ (I (F (G pd))) (Z (G (I (G pd))) xy)
lemma Hg:T l7 ar 10 mP:=N (H (I (G pd))) (E Gm (E Gn J)) (by decide +kernel)
lemma Gx:T lM ax 9 []:=rootFree_of_subRefuteFrom _ (Z (F (G (G pa))) xu)
lemma Go:X tG aV 7:=U _ (F (I (G pd))) (Z (I (I (G pd))) zd)
lemma Gv:T lM aV 9 ni:=N (G (G (H pd))) (E Go J) (by decide +kernel)
lemma Gt:T lM aX 9 oE:=rootFree_of_subRefuteFrom _ (Z (H (G (H pd))) zk)
lemma Gr:T lM aN 9 lL:=N (F (G (H pd))) (E Br J) (by decide +kernel)
lemma zp:X tH INP_ALL 5:=U _ (I (G (H pd))) (Y 2476 Bv)
lemma Gp:X pB INP_ALL 5:=U _ (G (H (H pd))) (Y 2418 zp)
lemma zq:X tI INP_ALL 5:=U _ (H (H (H pd))) (Y 1394 Gp)
lemma zr:X p6 INP_ALL 5:=U _ (F (H (H pd))) (Y 1393 zq)
lemma Gq:X tG ap 6:=U _ (I (H (H pd))) (Z (I (I (F o7))) w4)
lemma Gs:T lM ap 9 lG:=N (G (F (H pd))) (E yU (E (Y 4063 zr) (E BR (E Gq (E yW J))))) (by decide +kernel)
lemma Gu:T lM ap 9 lL:=B lU (G (G (F o9))) Gr (rootFree_reqMono (I (G (F pc))) Gs)
lemma Gw:T lM ap 9 oE:=B mx (H (F (H pd))) Gt Gu
lemma Gy:T lM ap 9 ni:=B l9 (H (I (H o9))) Gv Gw
lemma Gz:T lM ap 9 []:=B lZ (I (F (H o9))) Gx Gy
lemma xz:X lM ap 9:=subRefuteFrom_of_rootFree Gz
lemma zt:X pE ai 9:=U _ (F (F (H pd))) (Z (I (F (H pd))) xz)
lemma zu:X lM ai 9:=U _ (G (I (H pd))) (Z (H (I (H pd))) zt)
lemma He:T l7 ai 10 lL:=N (F (I (H pd))) (E zo (E zu J)) (by decide +kernel)
lemma zv:X tc ad 8:=U _ (I (I (H pd))) (Z (H (G (H pc))) xr)
lemma zw:X AX al 8:=U _ (G (G (F pd))) (Z (H (G (F pd))) zv)
lemma Hc:T l7 al 10 lG:=N (F (G (F pd))) (E zw J) (by decide +kernel)
lemma GY:X n3 af 6:=U _ (I (G (F pd))) (Z (H (F (G pa))) u7)
lemma xA:X qt af 7:=O (G (H (F pd))) (E wn (E wi J)) (by decide +kernel)
lemma GZ:X 32715571230 af 7:=U _ (H (H (F pd))) (Z (F (H (F pd))) xA)
lemma zx:X qn INP_ALL 5:=U _ (I (H (F pd))) (Y 903 yK)
lemma zB:X rA INP_ALL 5:=U _ (G (F (F pd))) (Y 2709 zx)
lemma xB:X pM INP_ALL 6:=O (H (F (F pd))) (E ut J) (by decide +kernel)
lemma wC:X El INP_ALL 6:=U _ (F (F (F pd))) (Y 2397 xB)
lemma xD:X sK INP_ALL 6:=U _ (I (F (F pd))) (Y 2521 wC)
lemma GA:X tj INP_ALL 5:=U _ (G (I (F pd))) (Y 874 yI)
lemma B0:X Em INP_ALL 4:=O (H (I (F pd))) J (by decide +kernel)
lemma GB:X En INP_ALL 6:=O (F (I (F pd))) (E GA (E B0 J)) (by decide +kernel)
lemma B1:X qU INP_ALL 6:=U _ (I (I (F pd))) (Y 1945 GB)
lemma zy:X s8 INP_ALL 6:=U _ (G (G (I pd))) (Y 1500 B1)
lemma B2:X sO INP_ALL 6:=U _ (H (G (I pd))) (Y 1486 zy)
lemma zz:X qt INP_ALL 6:=U _ (F (G (I pd))) (Y 2515 B2)
lemma B3:X vA INP_ALL 6:=U _ (I (G (I pd))) (Y 3283 zz)
lemma GC:X vC INP_ALL 6:=U _ (G (H (I pd))) (Y 3313 B3)
lemma B4:X sj INP_ALL 6:=U _ (H (H (I pd))) (Y 3761 GC)
lemma zA:X vD INP_ALL 6:=U _ (F (H (I pd))) (Y 1717 B4)
lemma xC:X ul INP_ALL 6:=U _ (I (H (I pd))) (Y 1461 zA)
lemma xE:X Eo INP_ALL 6:=U _ (G (F (I pd))) (Y 3229 xC)
lemma GD:X 3146508 INP_ALL 3:=O (H (F (I pd))) J (by decide +kernel)
lemma GE:X tm INP_ALL 3:=U _ (F (F (I pd))) (Y 779 GD)
lemma GG:X 738197548 INP_ALL 3:=U _ (I (F (I pd))) (Y 2641 GE)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pe:((((((((((chkTr (unpackSw pQ) Ep Em INP_ALL gW)&&(chkTr (unpackSw 0x41439a3024483e04da59551b4835c956164870969e60674c6e428c1852631030860df8a1824) 637689894 Ep INP_ALL gX))&&(checkNodeS Er 637681674 134258724 ow pv 2146 6 gY))&&(checkNodeS qr 639254538 144744484 lB ms 2303738914976 8 gZ))&&((((chkTr (unpackSw 0x59871e41212488628c0a10600e201f) rj qr INP_ALL da)&&(chkTr (unpackSw vp) 4792338 74898 ae cC))&&(cC.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x19f1e02212622a32e4) tJ qs ae a4)))&&((((chkTr (unpackSw sc) vE tJ ae cD)&&(cD.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x8097c87878cc88b84a) Es vE ae ek))&&(ek.all (fun a=>ae.contains a))))&&((((chkTr (unpackSw vF) tr Es ae cE)&&(cE.all (fun a=>ae.contains a)))&&(checkNodeS nO ts t6 mo qM 133347 8 g0))&&(chkTr (unpackSw 0x5a15944d7418df5d32c711d0dc09b) oq tX INP_ALL dH)))&&(((((((chkTr (unpackSw 0x2475530cd85f6d93c111104e15208f) r6 pA ah a5)&&(chkTr (unpackSw 0x31d79a19b49c01e88e28f5901121e14e206450a08c0d8) ui r6 af el))&&(el.all (fun a=>ah.contains a)))&&(checkNodeS nO ts t6 mo nq 562968802 8 g1))&&((((chkTr (unpackSw 0xc52426c65413c384504b64c4c73497cb11d28c71e59941b88601961831579809b692812764) Et pA al a5)&&(chkTr (unpackSw 0xc10416d965985f7df3cd34d5534d32471c7) uj Et al em))&&(em.all (fun a=>al.contains a)))&&(chkTr (unpackSw 0x7056835d374144d1598df2c76425536d93cd0c185f247601) 323825683 ul INP_ALL ej)))&&((((checkNodeS nO ts t6 mo nj 8796322 8 g2)&&(chkTr (unpackSw 0x44d5d37416066c46836427052c61812442031c22851418df) tX oq ad a3))&&(chkTr (unpackSw 0x3124986427056836067416c41c22852031812c62440067a4) t1 qR ad bt))&&(checkNodeS nO ts t6 mo pv uJ 8 g3)))&&((((checkNodeS pK 302059712 16786432 tY 0 0 5 [])&&(chkTr (unpackSw vG) pJ pK INP_ALL a4))&&(chkTr (unpackSw vF) nC pJ INP_ALL cE))&&(checkNodeS nO ts t6 mo nq 562440354 8 g4))))&&(((((((INP_ALL.all (fun a=>a==nv||ad.contains a))&&(qi.all (fun r=>[nv,63,mV,mm].contains r)))&&(INP_ALL.all (fun a=>a==63||al.contains a)))&&(INP_ALL.all (fun a=>a==mm||af.contains a)))&&((((qk.all (fun r=>[mm,mV].contains r))&&(INP_ALL.all (fun a=>a==mV||ae.contains a)))&&(chkTr (unpackSw l8) 10385895 nO INP_ALL g5))&&(chkTr (unpackSw 0x4513d15d755775d6dd2cb24b16301f0e40a10601228e2863) vH 10385895 INP_ALL g6)))&&((((chkTr (unpackSw 0x31f49942289028a59c7161043617cf1c94db6550434645de) vI vH INP_ALL g7)&&(chkTr (unpackSw 0x7586956136547176d6) vJ vI INP_ALL g8))&&(chkTr (unpackSw vK) 3994575 vJ INP_ALL db))&&(chkTr (unpackSw 0x55c51b59d4da5de499) Eu 3994575 INP_ALL g9)))&&((((chkTr (unpackSw 0x64874c6896ca00531160b7a349719d) Ev Eu INP_ALL hk)&&(chkTr (unpackSw 0x2561d42971932152d8) 511303710 Ev INP_ALL hB))&&(chkTr (unpackSw 0x25c1da1992de21b29d3dc35a31945e39b41d55c4da4995de51b59d) tF rg af bi))&&(chkTr (unpackSw 0xda25955b3de85d1c14c33467c529f5a142448930c398) qz pA af a5))))&&(((((((chkTr (unpackSw 0x61c00418a4963107a2) 469762076 tp af bP)&&(checkNodeS l7 oQ oR lx oJ 0x8e59658618a3 10 hC))&&(checkNodeS l7 oQ oR lx 32 32 10 cF))&&(chkTr (unpackSw 0x51b4d949a5de59d55c68f64d60e7527116d07df38934730844c40b3ca041) p3 oP ad cA))&&((((checkNodeS l7 oQ oR lx 32 33 10 c8)&&(chkTr (unpackSw 0x69d0a339120580b5170601e061d00b3111a37854970e22621642e4) p4 rA INP_ALL hE))&&(chkTr (unpackSw 0x1038a128940f71b595) 15267323904 p4 INP_ALL en))&&(chkTr (unpackSw 0x8602480c23ce6da554) 23622410262 p6 INP_ALL hG)))&&((((checkNodeS mL sh si mo lK vL 8 hH)&&(checkNodeS vM 9663811584 34370519040 rV 0 0 4 []))&&(chkTr (unpackSw 0x8540d36d82553d779a49801961e19b31d8ce5d715d7522cf4518a059411a70e2a14207c264e1c380309b68f) Ew vM INP_ALL hI))&&(checkNodeS l7 oQ oR lx o2 0x9649249228a2861 10 hJ)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma GF:X Ep INP_ALL 4:=U _ (G (G (G pe))) (Y 921 B0)
lemma GH:X 637689894 INP_ALL 4:=U _ (H (G (G pe))) (Y 476 GF)
lemma B5:X Er INP_ALL 6:=O (F (G (G pe))) (E GG (E GH J)) (by decide +kernel)
lemma zC:X qr INP_ALL 8:=O (I (G (G pe))) (E wv (E uu (E zB (E zx (E xD (E xE (E B5 J))))))) (by decide +kernel)
lemma G0:X rj INP_ALL 8:=U _ (G (H (G pe))) (Y 2973 zC)
lemma B6:X 4792338 ae 4:=U _ (H (H (G pe))) (Z (F (H (G pe))) xp)
lemma zD:X tJ ae 7:=U _ (I (H (G pe))) (Z (G (H (I o9))) uO)
lemma GI:X vE ae 7:=U _ (G (F (G pe))) (Z (H (F (G pe))) zD)
lemma zE:X Es ae 7:=U _ (F (F (G pe))) (Z (I (F (G pe))) GI)
lemma wD:X tr ae 7:=U _ (G (I (G pe))) (Z (H (I (G pe))) zE)
lemma GU:T nO ae 8 []:=N (F (I (G pe))) (E B6 (E xj (E wD J))) (by decide +kernel)
lemma GK:X oq INP_ALL 5:=U _ (I (I (G pe))) (Y 2253 uv)
lemma GJ:X r6 ah 4:=U _ (G (G (H pe))) (Z (I (F (I o9))) u6)
lemma B7:X ui af 4:=U _ (H (G (H pe))) (Z (F (G (H pe))) GJ)
lemma GS:T nO af 8 nR:=N (I (G (H pe))) (E (Y 4079 GK) (E B7 (E zh (E yo (E (Y 4079 xC) J))))) (by decide +kernel)
lemma B8:X Et al 4:=U _ (G (H (H pe))) (Z (I (F (I o9))) u6)
lemma GM:X uj al 4:=U _ (H (H (H pe))) (Z (F (H (H pe))) B8)
lemma B9:X 323825683 INP_ALL 6:=U _ (I (H (H pe))) (Y 3229 xC)
lemma GQ:T nO al 8 qk:=N (G (F (H pe))) (E (Y 4094 yN) (E (Y 4094 uv) (E GM (E (Y 4094 B9) J)))) (by decide +kernel)
lemma Ca:X tX ad 6:=U _ (H (F (H pe))) (Z (H (F (F o7))) wk)
lemma zF:X t1 ad 6:=U _ (F (F (H pe))) (Z (I (F (F o7))) wl)
lemma GN:T nO ad 8 rt:=N (I (F (H pe))) (E Ca (E zF J)) (by decide +kernel)
lemma wE:X pK INP_ALL 5:=O (G (I (H pe))) J (by decide +kernel)
lemma xF:X pJ INP_ALL 5:=U _ (H (I (H pe))) (Y 1238 wE)
lemma wF:X nC INP_ALL 5:=U _ (F (I (H pe))) (Y 2262 xF)
lemma GP:T nO INP_ALL 8 qi:=N (I (I (H pe))) (E yN (E wF (E yL (E xC (E B9 J))))) (by decide +kernel)
lemma GR:T nO INP_ALL 8 rt:=B nv (G (G (F pe))) GN (rootFree_reqMono (H (G (F pe))) GP)
lemma GT:T nO INP_ALL 8 qk:=B 63 (F (G (F pe))) GQ GR
lemma GV:T nO INP_ALL 8 nR:=B mm (I (G (F pe))) GS (rootFree_reqMono (G (H (F pe))) GT)
lemma GW:T nO INP_ALL 8 []:=B mV (H (H (F pe))) GU GV
lemma zG:X nO INP_ALL 8:=subRefuteFrom_of_rootFree GW
lemma xG:X 10385895 INP_ALL 8:=U _ (F (H (F pe))) (Y 3293 zG)
lemma xH:X vH INP_ALL 8:=U _ (I (H (F pe))) (Y 2511 xG)
lemma GX:X vI INP_ALL 8:=U _ (G (F (F pe))) (Y 1518 xH)
lemma zH:X vJ INP_ALL 8:=U _ (H (F (F pe))) (Y 1014 GX)
lemma wG:X 3994575 INP_ALL 8:=U _ (F (F (F pe))) (Y 1006 zH)
lemma zI:X Eu INP_ALL 8:=U _ (I (F (F pe))) (Y 975 wG)
lemma Cb:X Ev INP_ALL 8:=U _ (G (I (F pe))) (Y 983 zI)
lemma wH:X 511303710 INP_ALL 8:=U _ (H (I (F pe))) (Y 1943 Cb)
lemma G1:X tF af 4:=U _ (F (I (F pe))) (Z (H (G (H pb))) xn)
lemma G2:X qz af 4:=U _ (I (I (F pe))) (Z (I (F (I o9))) u6)
lemma G3:X 469762076 af 4:=U _ (G (G (I pe))) (Z (H (G (F pb))) wy)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ha:T l7 af 10 oi:=N (H (G (I pe))) (E GY (E GZ (E (Y 4079 G0) (E (Y 4079 wH) (E G1 (E G2 (E G3 (E (Y 4079 zA) J)))))))) (by decide +kernel)
lemma G8:T l7 ae 10 mJ:=N (F (G (I pe))) (E uQ J) (by decide +kernel)
lemma G6:T l7 ap 10 mw:=N (F (G (I pe))) (E xz J) (by decide +kernel)
lemma Cc:X p3 ad 8:=U _ (I (G (I pe))) (Z (F (F (G pd))) xx)
lemma G4:T l7 ad 10 mg:=N (G (H (I pe))) (E Cc J) (by decide +kernel)
lemma zJ:X p4 INP_ALL 5:=U _ (H (H (I pe))) (Y 917 zB)
lemma Cd:X 15267323904 INP_ALL 5:=U _ (F (H (I pe))) (Y 1716 zJ)
lemma zK:X 23622410262 INP_ALL 5:=U _ (I (H (I pe))) (Y 1829 zr)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zL:X mL INP_ALL 8:=O (G (F (I pe))) (E zr (E Cd (E zK (E zB (E B4 (E zA J)))))) (by decide +kernel)
lemma Ce:X vM INP_ALL 4:=O (H (F (I pe))) J (by decide +kernel)
lemma Cf:X Ew INP_ALL 4:=U _ (F (F (I pe))) (Y 2668 Ce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma G5:T l7 INP_ALL 10 mK:=N (I (F (I pe))) (E zL (E wH (E zn (E vb (E uw (E yO (E zJ (E zK (E Cd (E Cf J)))))))))) (by decide +kernel)
abbrev zN:List St:=(Rq mt rc hW ag o5 ma 0x20820820820820820820820 0x269e79e39249658a28a28a2 12).flatMap (kidsL mt ma 0x20820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hs:(Rq mt rc hW ag o5 ma 0x20820820820820820820820 0x269e79e39249658a28a28a2 12).all (fun s=>!isGoalW rc s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hr:(zN.take 8).all (Fn mt rc rd ma 0x20820820820820820820820 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hq:(zN.drop 8).all (Fn mt rc rd ma 0x20820820820820820820820 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pf:((((((((((mK.all (fun r=>[nv,63,mV,mm,mu,mx,l9,lU,lZ].contains r))&&(INP_ALL.all (fun a=>a==mu||ap.contains a)))&&(mg.all (fun r=>[mu,63,mV,mm,mx,l9,lU,lZ].contains r)))&&(mw.all (fun r=>[mV,63,mm,mx,l9,lU,lZ].contains r)))&&((((mJ.all (fun r=>[mm,63,mx,l9,lU,lZ].contains r))&&(INP_ALL.all (fun a=>a==lU||ai.contains a)))&&(INP_ALL.all (fun a=>a==l9||ar.contains a)))&&(INP_ALL.all (fun a=>a==lZ||ag.contains a))))&&((((INP_ALL.all (fun a=>a==mx||an.contains a))&&(chkTr (unpackSw vN) 32715696030 l7 INP_ALL hO))&&(checkNodeS mt rc rd ma nj 8800548 12 hQ))&&(chkTr (unpackSw 0x4c85cc50954a48758b) pE lM ag eo)))&&((((eo.all (fun a=>ag.contains a))&&(chkTr (unpackSw 0x417df1c735964d4d33dc41d39b45e) tK pE ag ep))&&(ep.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x4565d1d14d77e334b20f2d218d250) lY lY ag cy)))&&(((((((chkTr (unpackSw vO) p0 sf INP_ALL c7)&&(chkTr (unpackSw 0x58b50954a4875cc4c8) re nK INP_ALL hU))&&(chkTr (unpackSw 0x69a3823433c4446405301208514820) 117440519 sF af b2))&&(checkNodeS qW 370757651 21241860 ob nj 9320675 8 hV))&&((((chkTr (unpackSw 0x4493153e134341b5c755f4c159974b6e36452641c60e0) qW qW ag er)&&(er.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0xdc56205a4e011d5a301b1896034a130f79515e5e4) q6 qW ag bU))&&(bU.all (fun a=>ag.contains a))))&&((((chkTr (unpackSw 0xc524b6e35573d185d66061f6a1764) pA pA ag a5)&&(checkNodeS mt rc rd ma 0x20820820820820820820820 0x269e79e39249658a28a28a2 12 hW))&&(ag.all (fun a=>a==mm||aL.contains a)))&&(o5.all (fun r=>[mm,63,rX,nv,mu].contains r))))&&((((ag.all (fun a=>a==rX||aK.contains a))&&(oX.all (fun r=>[rX,63,nv,mu].contains r)))&&(ag.all (fun a=>a==63||aJ.contains a)))&&(ag.all (fun a=>a==mu||ax.contains a)))))&&(((((((qC.all (fun r=>[mu,nv].contains r))&&(ag.all (fun a=>a==nv||aB.contains a)))&&(chkKill mt 12 14 aL))&&(aL.all (fun a=>ag.contains a)))&&((((chkTr (unpackSw 0x1e02a322119f2e4262) rk oZ aE bw)&&(chkTr (unpackSw 0x40f39259551871b69e1e02a122419f2e32620601240a301f1610e2) pB oZ aE bw))&&(checkNodeS tL 1946157393 55851355172 lV qM 141474 10 hX))&&(chkKill tL 10 14 aE)))&&((((chkTr (unpackSw pD) 318768320 uf af b3)&&(checkNodeS um 370753554 4202500 134217727 32 34 7 hY))&&(au.all (fun a=>an.contains a)))&&(chkTr (unpackSw se) 369190294 um au cG)))&&((((cG.all (fun a=>au.contains a))&&(chkTr (unpackSw 0x3874013d345f3595094875835495e14db20a2842e21dc08416305d8227de69c) 385877463 um au cG))&&(checkNodeS lY tn t4 qZ o2 0x9658a29659658a2 10 hZ))&&(au.all (fun a=>af.contains a)))))&&(((((((chkKill lY 10 14 au)&&(checkNodeS mv qu p9 lB 32 33 9 dc))&&(chkTr (unpackSw 0x44931b3cf3953434215ca49c5554c45a27476db64171f2491c62a40c3120861) qT oq ar a3))&&(checkNodeS mv qu p9 lB qM 141540 9 h5))&&((((aT.all (fun a=>af.contains a))&&(aT.all (fun a=>ar.contains a)))&&(chkTr (unpackSw 0x8d67847d081c88a75560364f7094864d258c04d107408) qp r3 ai a8))&&(chkTr (unpackSw 0x54a3ca4c83485cc44c50938948730758b40b) sL qp ai es)))&&((((es.all (fun a=>ai.contains a))&&(checkNodeS mv qu p9 lB nj 9054371 9 h6))&&(aH.all (fun a=>af.contains a)))&&(aH.all (fun a=>ai.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma G7:T l7 INP_ALL 10 mg:=B nv (G (G (F pe))) G4 (rootFree_reqMono (G (G (G pf))) G5)
lemma G9:T l7 INP_ALL 10 mw:=B mu (H (G (G pf))) G6 (rootFree_reqMono (F (G (G pf))) G7)
lemma Hb:T l7 INP_ALL 10 mJ:=B mV (H (H (F pe))) G8 (rootFree_reqMono (I (G (G pf))) G9)
lemma Hd:T l7 INP_ALL 10 oi:=B mm (I (G (F pe))) Ha (rootFree_reqMono (G (H (G pf))) Hb)
lemma Hf:T l7 INP_ALL 10 lG:=B 63 (F (G (F pe))) Hc Hd
lemma Hh:T l7 INP_ALL 10 lL:=B lU (H (H (G pf))) He (rootFree_reqMono (I (G (F pc))) Hf)
lemma Hj:T l7 INP_ALL 10 mP:=B l9 (F (H (G pf))) Hg (rootFree_reqMono (H (H (F pc))) Hh)
lemma Hl:T l7 INP_ALL 10 qP:=B lZ (I (H (G pf))) Hi (rootFree_reqMono (I (H (F pc))) Hj)
lemma Hm:T l7 INP_ALL 10 []:=B mx (G (F (G pf))) Hk Hl
lemma Cg:X l7 INP_ALL 10:=subRefuteFrom_of_rootFree Hm
lemma xI:X 32715696030 INP_ALL 10:=U _ (H (F (G pf))) (Y 1981 Cg)
lemma Hu:T mt aL 12 oX:=N (F (F (G pf))) (E Hn (E Ch (E Ho (E (Y 3055 xI) J)))) (by decide +kernel)
lemma zM:X pE ag 9:=U _ (I (F (G pf))) (Z (G (I (G pf))) xu)
lemma Cj:X tK ag 9:=U _ (H (I (G pf))) (Z (F (I (G pf))) zM)
lemma Ck:X lY ag 9:=U _ (I (I (G pf))) (Z (H (F (H pb))) y8)
lemma zO:X p0 INP_ALL 7:=U _ (G (G (H pf))) (Y 1849 uw)
lemma Ht:X re INP_ALL 7:=U _ (H (G (H pf))) (Y 1837 vb)
lemma Ci:X 117440519 af 4:=U _ (F (G (H pf))) (Z (G (H (G o7))) yn)
lemma Hp:X qW af 8:=O (I (G (H pf))) (E wy (E Ci (E B7 (E yn J)))) (by decide +kernel)
lemma wI:X qW ag 8:=U _ (G (H (H pf))) (Z (H (H (H pf))) Hp)
lemma zP:X q6 ag 8:=U _ (F (H (H pf))) (Z (I (H (H pf))) wI)
lemma Cl:X pA ag 4:=U _ (G (F (H pf))) (Z (I (F (I o9))) u6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hv:T mt ag 12 o5:=N (H (F (H pf))) (E BD (E zM (E ww (E Cj (E y5 (E Ck (E u0 (E u9 (E (Y 3071 zO) (E (Y 3071 Ht) (E zP (E Cl (E BI (E y0 (E (Y 3071 xi) J))))))))))))))) (expandR mt rc rd ma 0x20820820820820820820820 9 (Rq mt rc hW ag o5 ma 0x20820820820820820820820 0x269e79e39249658a28a28a2 12) Hs (all_first zN (Fn mt rc rd ma 0x20820820820820820820820 11) 8 Hr Hq))
lemma Hx:T mt ag 12 oX:=B mm (F (F (H pf))) Hu (rootFree_reqMono (I (F (H pf))) Hv)
lemma Hz:T mt ag 12 rH:=B rX (G (I (H pf))) Hw (rootFree_reqMono (H (I (H pf))) Hx)
lemma HB:T mt ag 12 qC:=B 63 (F (I (H pf))) Hy Hz
lemma HD:T mt ag 12 rE:=B mu (I (I (H pf))) HA (rootFree_reqMono (G (G (F pf))) HB)
lemma HE:T mt ag 12 []:=B nv (H (G (F pf))) HC HD
lemma vc:X mt ag 12:=subRefuteFrom_of_rootFree HE
lemma Rz:T lA aL 14 [63,rX,nv,mV,mu,lJ,mx,l9,lU,lK]:=killP (F (G (F pf))) (Z (I (G (F pf))) vc)
lemma HF:X rk aE 7:=U _ (G (H (F pf))) (Z (H (F (G o8))) w5)
lemma HG:X pB aE 7:=U _ (H (H (F pf))) (Z (H (F (G o8))) w5)
lemma Cm:X tL aE 10:=O (F (H (F pf))) (E HF (E HG (E yA J))) (by decide +kernel)
lemma RA:T lA aE 14 [63,rX,nv,mV,mu,mx,l9,lU,lZ,lK]:=killP (I (H (F pf))) Cm
lemma Co:X 318768320 af 4:=U _ (G (F (F pf))) (Z (F (F (G o7))) wi)
lemma Cn:X um au 7:=O (H (F (F pf))) (E (Z (F (F (F pf))) wj) J) (by decide +kernel)
lemma HH:X 369190294 au 7:=U _ (I (F (F pf))) (Z (G (I (F pf))) Cn)
lemma HI:X 385877463 au 7:=U _ (H (I (F pf))) (Z (G (I (F pf))) Cn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zQ:X lY au 10:=O (F (I (F pf))) (E xl (E BM (E (Z (F (F (F pf))) BO) (E (Z (F (F (F pf))) BP) (E (Z (I (I (F pf))) Co) (E (Z (I (I (F pf))) Ci) (E HH (E HI (E (Z (F (F (F pf))) wj) (E (Z (F (F (F pf))) BQ) J)))))))))) (by decide +kernel)
lemma RB:T lA au 14 [63,rX,nv,mV,mu,lJ,l9,lU,lZ,lK]:=killP (G (G (I pf))) zQ
lemma HQ:T mv ao 9 []:=N (H (G (I pf))) (E wq J) (by decide +kernel)
lemma HJ:X qT ar 6:=U _ (F (G (I pf))) (Z (H (F (F o7))) wk)
lemma HO:T mv aT 9 t9:=N (I (G (I pf))) (E (Z (G (H (I pf))) zi) (E (Y 3823 uu) (E (Z (H (H (I pf))) HJ) J))) (by decide +kernel)
lemma vd:X qp ai 6:=U _ (F (H (I pf))) (Z (G (G (H o8))) w6)
lemma Cp:X sL ai 6:=U _ (I (H (I pf))) (Z (G (F (I pf))) vd)
lemma HM:T mv aH 9 nH:=N (H (F (I pf))) (E (Y 3567 yJ) (E (Z (F (F (I pf))) wr) (E (Z (I (F (I pf))) vd) (E (Z (I (F (I pf))) Cp) J)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pg:((((((((((checkNodeS mv qu p9 lB 32 33 9 h7)&&(chkTr (unpackSw 0x6d90c155324785f3cd) 562298913 qS af a9))&&(checkNodeS mv qu p9 lB ms 2375730481442 9 h8))&&(af.all (fun a=>a==lJ||aE.contains a)))&&((((af.all (fun a=>a==lU||aH.contains a))&&(n5.all (fun r=>[lU,l9,lK].contains r)))&&(af.all (fun a=>a==l9||aT.contains a)))&&(af.all (fun a=>a==lK||ao.contains a))))&&((((chkTr (unpackSw mS) qa mv af bo)&&(bo.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x24d54e0d18526d03cf28158288671140348878c60d3097d864e35575246168f) qy pC ad a6))&&(chkTr (unpackSw s7) pW rD ad ck)))&&((((checkNodeS nJ 10738139162 51554328608 lV nj 9054370 9 h9)&&(chkTr (unpackSw 0x35941d39a31b45e3dc4c758b5084895cc54a65b6991c92070410817df81f) m8 nJ af et))&&(et.all (fun a=>ad.contains a)))&&(checkNodeS Ex 839061523 16785440 134217727 32 32 8 eu)))&&(((((((chkTr (unpackSw 0x65160b75d7056e36971d218c2c52862642187d07a48e388481604d0050934cf4985d7312451) 318846163 Ex aL ev)&&(ev.all (fun a=>ao.contains a)))&&(checkNodeS mH sH s4 ob 32 32 9 ia))&&(checkNodeS mH sH s4 ob 32 33 9 ib))&&((((chkTr (unpackSw ti) nC nC au aP)&&(checkNodeS mH sH s4 ob 32 33 9 eu))&&(checkNodeS mH sH s4 ob 32 33 9 ic))&&(checkNodeS mH sH s4 ob nj 9586978 9 ie)))&&((((af.all (fun a=>a==mx||au.contains a))&&(pN.all (fun r=>[lK,lZ].contains r)))&&(af.all (fun a=>a==lZ||aL.contains a)))&&(chkTr (unpackSw 0x1e019f2e42a3262221) pF mH af cH)))&&((((cH.all (fun a=>af.contains a))&&(chkTr (unpackSw 0x55c51b59d4da5de4993dc39b41d35a45e319) qT qw al bu))&&(checkNodeS sP 302583808 157589504 ow 32 32 7 dO))&&(chkTr (unpackSw 0x34641238c31e4643d84c459850a49c5e264171e68775f1c22862021812e024404512408601f1630e27e3824) rJ sP aj ew))))&&(((((((ew.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x6016345175d8c55d72cb01f0e20a1) sk rJ ag cI))&&(cI.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x4e66010d40128759371f8991504442ca5d67628dc08f6a1) rl sk ah ex))&&((((ex.all (fun a=>ag.contains a))&&(chkTr (unpackSw 0x1d431061c7a219600448a2d8215297) qG rl ai cJ))&&(cJ.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x2465450c18416c33c228c58c1078867094081a448601f6213201de4c90617c365b35b2d875544968f) sl qG al ey)))&&((((ey.all (fun a=>ai.contains a))&&(checkNodeS mv qu p9 lB lK 39217146018 9 ig))&&(chkTr (unpackSw qN) qa mv ap bV))&&(bV.all (fun a=>al.contains a))))&&((((chkTr (unpackSw 0x51e4d248658c56464f6037096e17d078488a302408185) pG qa ai bV)&&(bV.all (fun a=>ap.contains a)))&&(chkTr (unpackSw 0x6d064e75268f60d711) rm pG ai cK))&&(cK.all (fun a=>ai.contains a)))))&&(((((((checkNodeS lO n6 n7 lE pv uJ 11 ii)&&(chkTr (unpackSw mS) oS my aZ bB))&&(checkNodeS lO n6 n7 lE 32 32 11 ij))&&(chkTr (unpackSw w1) rn rJ aj cI))&&((((checkNodeS 971477049 805507097 165969952 lV 32 32 8 ez)&&(chkTr (unpackSw 0x2a32212e41e019f2624233a146436031f3e25a35215e44e049f562) rk oZ af eA))&&(eA.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x85e5590dd25a3db7980171943151632e0461282403349) pC pC af a6)))&&((((checkNodeS lO n6 n7 lE nq 613574819 11 ik)&&(checkNodeS mv qu p9 lB pv 2144 8 il))&&(chkTr (unpackSw 0x25c1da59340d89f1012997072de21b) 2929344 Ew INP_ALL im))&&(checkNodeS 6657600 69696 6587904 tY 0 0 3 [])))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma HK:T mv aE 9 n5:=N (G (G (G pg))) (E yA J) (by decide +kernel)
lemma Cq:X 562298913 af 4:=U _ (H (G (G pg))) (Z (G (H (F o8))) u3)
lemma HL:T mv af 9 lD:=N (F (G (G pg))) (E wr (E Bo (E u3 (E Cq (E wp (E zi (E uZ J))))))) (by decide +kernel)
lemma HN:T mv af 9 n5:=B lJ (I (G (G pg))) HK HL
lemma HP:T mv af 9 nH:=B lU (G (H (G pg))) HM (rootFree_reqMono (H (H (G pg))) HN)
lemma HR:T mv af 9 t9:=B l9 (F (H (G pg))) HO HP
lemma HS:T mv af 9 []:=B lK (I (H (G pg))) HQ HR
lemma zR:X mv af 9:=subRefuteFrom_of_rootFree HS
lemma Jd:X qa af 9:=U _ (G (F (G pg))) (Z (H (F (G pg))) zR)
lemma HT:X qy ad 6:=U _ (F (F (G pg))) (Z (I (F (G pa))) wx)
lemma HU:X pW ad 6:=U _ (I (F (G pg))) (Z (H (I (H o6))) xd)
lemma Cr:X nJ ad 9:=O (G (I (G pg))) (E HT (E HU (E xd (E zF J)))) (by decide +kernel)
lemma CW:X m8 af 9:=U _ (H (I (G pg))) (Z (F (I (G pg))) Cr)
lemma HV:X Ex ao 8:=O (I (I (G pg))) (E uc J) (by decide +kernel)
lemma HW:X 318846163 aL 8:=U _ (G (G (H pg))) (Z (H (G (H pg))) HV)
lemma H4:T mH aL 9 []:=N (F (G (H pg))) (E HW J) (by decide +kernel)
lemma H2:T mH ao 9 ni:=N (I (G (H pg))) (E wm J) (by decide +kernel)
lemma HX:X nC au 7:=U _ (G (H (H pg))) (Z (I (G (F o7))) uc)
lemma H0:T mH au 9 pN:=N (H (H (H pg))) (E HX J) (by decide +kernel)
lemma HY:T mH aE 9 pP:=N (F (H (H pg))) (E w5 J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HZ:T mH af 9 mD:=N (I (H (H pg))) (E wn (E wi (E zh (E Co J)))) (by decide +kernel)
lemma H1:T mH af 9 pP:=B lJ (I (G (G pg))) HY HZ
lemma H3:T mH af 9 pN:=B mx (G (F (H pg))) H0 H1
lemma H5:T mH af 9 ni:=B lK (I (H (G pg))) H2 (rootFree_reqMono (H (F (H pg))) H3)
lemma H6:T mH af 9 []:=B lZ (F (F (H pg))) H4 H5
lemma Cs:X mH af 9:=subRefuteFrom_of_rootFree H6
lemma CX:X pF af 9:=U _ (I (F (H pg))) (Z (G (I (H pg))) Cs)
lemma H8:X qT al 6:=U _ (H (I (H pg))) (Z (I (G (I o7))) yx)
lemma H7:X sP ad 7:=O (F (I (H pg))) (E wl J) (by decide +kernel)
lemma xJ:X rJ aj 7:=U _ (I (I (H pg))) (Z (G (G (F pg))) H7)
lemma xK:X sk ag 7:=U _ (H (G (F pg))) (Z (F (G (F pg))) xJ)
lemma xL:X rl ah 7:=U _ (I (G (F pg))) (Z (G (H (F pg))) xK)
lemma Ct:X qG ai 7:=U _ (H (H (F pg))) (Z (F (H (F pg))) xL)
lemma H9:X sl al 7:=U _ (I (H (F pg))) (Z (G (F (F pg))) Ct)
lemma xM:X mv al 9:=O (H (F (F pg))) (E H8 (E w7 (E w8 (E H9 (E (Y 4094 ud) (E Bj J)))))) (by decide +kernel)
lemma Cu:X qa ap 9:=U _ (F (F (F pg))) (Z (I (F (F pg))) xM)
lemma xN:X pG ai 9:=U _ (G (I (F pg))) (Z (H (I (F pg))) Cu)
lemma Cv:X rm ai 9:=U _ (F (I (F pg))) (Z (I (I (F pg))) xN)
lemma Ja:T lO ai 11 []:=N (G (G (I pg))) (E Cv (E xN J)) (by decide +kernel)
lemma Cw:X oS aZ 10:=U _ (H (G (I pg))) (Z (I (F (I o8))) w9)
lemma Iw:T lO aZ 11 mn:=N (F (G (I pg))) (E Cw J) (by decide +kernel)
lemma Cx:X rn aj 7:=U _ (I (G (I pg))) (Z (F (G (F pg))) xJ)
lemma Ia:X 971477049 aj 8:=O (G (H (I pg))) (E xJ J) (by decide +kernel)
lemma zS:X rk af 6:=U _ (H (H (I pg))) (Z (F (H (I pg))) wn)
lemma zT:X pC af 6:=U _ (I (H (I pg))) (Z (I (F (G pa))) wx)
lemma Iu:T lO ao 11 ru:=N (G (F (I pg))) (E (Z (F (H (F o7))) Cx) (E (Z (F (H (F o7))) Ia) (E (Z (F (H (F o7))) yB) (E (Z (G (I (G o7))) zS) (E (Z (G (I (G o7))) zT) J))))) (by decide +kernel)
lemma Ib:T mv ai 8 []:=N (H (F (I pg))) (E (Y 3583 ud) (E vd J)) (by decide +kernel)
lemma zU:X 2929344 INP_ALL 4:=U _ (F (F (I pg))) (Y 1692 Cf)
lemma zV:X 6657600 INP_ALL 3:=O (I (F (I pg))) J (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ph:((((((((((checkNodeS AY 594112 6596096 ow qM 133281 6 io)&&(chkTr (unpackSw rK) vQ AY INP_ALL eB))&&(chkTr (unpackSw 0x88612441259828c71e8038447817c2) sl vQ INP_ALL ip))&&(checkNodeS mv qu p9 lB nq 562702496 8 iq))&&((((chkTr (unpackSw mS) qa mv INP_ALL ir)&&(chkTr (unpackSw qH) sn qa INP_ALL it))&&(chkTr (unpackSw 0x88a10740858c70981008d38e51220868e0df3e05646e030248660245475435a) vR sn INP_ALL iu))&&(chkTr (unpackSw vS) rm vR INP_ALL iv)))&&((((chkTr (unpackSw 0x35a45e31941d3dc39b) pG rm INP_ALL iw)&&(chkTr (unpackSw 0x4135964d7df4c71d345e5cc39b5093dc54a41d58b) 187245 sK INP_ALL eC))&&(chkTr (unpackSw 0x2d67628dc14a5c445019562179b00948330f2440d61d466005428371b8a111558940f6a1) tM qt INP_ALL ei))&&(chkTr (unpackSw vK) 3933135 tM INP_ALL eD)))&&((((chkTr (unpackSw 0x55050f5914cd5d248e1c70416597df) 62415 3933135 INP_ALL ix)&&(chkTr (unpackSw 0x20824c08e04f0d215011100d82086451455869a6de) 162279 62415 INP_ALL eE))&&(chkTr (unpackSw 0x6a06c274871460e39f3c14474130a30540c514b1170132211e02632e129519f5225575e3824) tN pM ah bF))&&(chkTr (unpackSw 0xe228c59812488671e41201f0600a1) uE tN ah bE)))&&(((((((bE.all (fun a=>ah.contains a))&&(checkNodeS sX 152011 43556 tu nj 8788065 8 iy))&&(checkNodeS sX 152011 43556 tu 32 32 8 iz))&&(INP_ALL.all (fun a=>a==lJ||ah.contains a)))&&((((chkTr (unpackSw 0x218831a35939b3dc41d45e4994da51b55c59d5de61a7a0) Ey sX INP_ALL iA)&&(chkTr (unpackSw 0x5a4c815c4507448e25ca2d609938d68181f50721311d58b) 721423083 sK INP_ALL eC))&&(checkNodeS Ez 639107531 p9 lF lK 37086701600 9 iB))&&(chkTr (unpackSw l8) 57811619893 Ez INP_ALL iC)))&&((((chkTr (unpackSw 0x4135964d7df4d31c745e41d3dc39b) tO oy aj bn)&&(chkTr (unpackSw 0x610619e1da21b25c2992dd31241249859861d71e7a48a4) EA AY INP_ALL eB))&&(chkTr (unpackSw 0x31e3d838c34642449c50a4c45a268764171f1c32a1120) rJ EA INP_ALL iD))&&(chkTr (unpackSw 0xa116406001f0e2123) rn rJ INP_ALL iE)))&&((((chkTr (unpackSw 0x5094c848b5ca58754c6a166062376271f6e43833423054444013c6) qG rn INP_ALL eF)&&(chkTr (unpackSw 0x1d41932d8297256215) tP qG INP_ALL eG))&&(chkTr (unpackSw 0x35940738145f3d34da5885024995e055a65d70b6856077636c81e328c20619f2e42600451061610e17e38e2) vT uE ah cl))&&(chkTr (unpackSw ov) pM vT ah eH))))&&(((((((eH.all (fun a=>ah.contains a))&&(checkNodeS my sI sJ lV 32 32 8 iF))&&(checkNodeS my sI sJ lV 32 32 8 ez))&&(chkTr (unpackSw 0x25020f2911ce2d218d) AW qw INP_ALL c6))&&((((chkTr (unpackSw 0x35941a39b31d45e3dc4d359365d7191c72870411017df89f) 755159085 Er INP_ALL iG)&&(checkNodeS my sI sJ lV nq 562436258 8 iH))&&(checkNodeS my sI sJ lV 32 33 8 iI))&&(chkTr (unpackSw vv) 218157069 qT INP_ALL dF)))&&((((checkNodeS my sI sJ lV lK vL 8 iJ)&&(oU.all (fun r=>[lU,nv,lJ,lK].contains r)))&&(INP_ALL.all (fun a=>a==lK||aj.contains a)))&&(m4.all (fun r=>ua.contains r))))&&((((checkNodeS lO n6 n7 lE ms 2375679355043 11 iK)&&(aj.all (fun a=>a==mm||ao.contains a)))&&(aj.all (fun a=>a==mu||aZ.contains a)))&&(chkTr (unpackSw 0x35a45e39b0c13d96cd85f55324741d) so rm ah eI))))&&(((((((eI.all (fun a=>ai.contains a))&&(chkTr (unpackSw td) sO qt af bT))&&(chkTr (unpackSw 0x6d368164d70775f0d801f08605210c1645184d058a5e220c1d12e38247cf392) 53435633713 sO ah eJ))&&(eJ.all (fun a=>af.contains a)))&&((((chkTr (unpackSw 0xd52576d33d485810970740888c04f64d7d268180675f) sp Ey INP_ALL iL)&&(chkTr (unpackSw 0x49918d59a10271428e4088a051b20f5de2d255c250) 798723 rG ah bQ))&&(chkTr (unpackSw 0xd04f1c93434d565b7e10d0111152) AZ 798723 ah cL))&&(cL.all (fun a=>ah.contains a))))&&((((chkTr (unpackSw 0x4df3537cd0416591c750d39f8130816992075643d88520c66de24c5d24645a3423) vU tM INP_ALL eD)&&(chkTr (unpackSw 0x1c21812c624439169d82320508b517) vV vU INP_ALL iM))&&(chkTr (unpackSw 0x4435065c7e24d61ca) 61203517497 vV INP_ALL de))&&(checkNodeS lO n6 n7 lE ms 2515283097825 11 iN)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Cy:X AY INP_ALL 6:=O (G (G (G ph))) (E zU (E zV (E wu J))) (by decide +kernel)
lemma Cz:X vQ INP_ALL 6:=U _ (H (G (G ph))) (Y 1742 Cy)
lemma wJ:X sl INP_ALL 6:=U _ (F (G (G ph))) (Y 1898 Cz)
lemma Ic:T mv INP_ALL 8 mn:=N (I (G (G ph))) (E ud (E uu (E ut (E xf (E wJ J))))) (by decide +kernel)
lemma Ie:T mv INP_ALL 8 []:=B lU (H (H (G pf))) Ib Ic
lemma wK:X mv INP_ALL 8:=subRefuteFrom_of_rootFree Ie
lemma CA:X qa INP_ALL 8:=U _ (G (H (G ph))) (Y 2907 wK)
lemma zW:X sn INP_ALL 8:=U _ (H (H (G ph))) (Y 2938 CA)
lemma zX:X vR INP_ALL 8:=U _ (F (H (G ph))) (Y 1914 zW)
lemma xO:X rm INP_ALL 8:=U _ (I (H (G ph))) (Y 3879 zX)
lemma wN:X pG INP_ALL 8:=U _ (G (F (G ph))) (Y 3885 xO)
lemma zZ:X 187245 INP_ALL 6:=U _ (H (F (G ph))) (Y 2969 xD)
lemma CB:X tM INP_ALL 6:=U _ (F (F (G ph))) (Y 3283 zz)
lemma zY:X 3933135 INP_ALL 6:=U _ (I (F (G ph))) (Y 1002 CB)
lemma xP:X 62415 INP_ALL 6:=U _ (G (I (G ph))) (Y 971 zY)
lemma z3:X 162279 INP_ALL 6:=U _ (H (I (G ph))) (Y 967 xP)
lemma xQ:X tN ah 6:=U _ (F (I (G ph))) (Z (F (H (I pb))) ze)
lemma xR:X uE ah 6:=U _ (I (I (G ph))) (Z (G (G (H ph))) xQ)
lemma If:T sX ah 8 []:=N (H (G (H ph))) (E (Y 4031 zZ) (E (Y 4031 xP) (E (Y 4031 z3) (E xR J)))) (by decide +kernel)
lemma Ig:T sX INP_ALL 8 mq:=N (F (G (H ph))) (E wz J) (by decide +kernel)
lemma Ih:T sX INP_ALL 8 []:=B lJ (I (G (H ph))) If Ig
lemma CC:X sX INP_ALL 8:=subRefuteFrom_of_rootFree Ih
lemma CD:X Ey INP_ALL 8:=U _ (G (H (H ph))) (Y 3015 CC)
lemma wL:X 721423083 INP_ALL 6:=U _ (H (H (H ph))) (Y 2969 xD)
lemma CE:X Ez INP_ALL 9:=O (F (H (H ph))) (E CD (E wK (E wL (E xD (E zY (E wC J)))))) (by decide +kernel)
lemma Is:X 57811619893 INP_ALL 9:=U _ (I (H (H ph))) (Y 3035 CE)
lemma It:X tO aj 9:=U _ (G (F (H ph))) (Z (G (H (G pd))) xv)
lemma z4:X EA INP_ALL 6:=U _ (H (F (H ph))) (Y 1742 Cy)
lemma ux:X rJ INP_ALL 6:=U _ (F (F (H ph))) (Y 2780 z4)
lemma wM:X rn INP_ALL 6:=U _ (I (F (H ph))) (Y 2653 ux)
lemma CF:X qG INP_ALL 6:=U _ (G (I (H ph))) (Y 2684 wM)
lemma uy:X tP INP_ALL 6:=U _ (H (I (H ph))) (Y 3635 CF)
lemma CG:X vT ah 7:=U _ (F (I (H ph))) (Z (H (G (F o6))) yE)
lemma CH:X pM ah 7:=U _ (I (I (H ph))) (Z (G (G (F ph))) CG)
lemma Ip:T my ah 8 []:=N (H (G (F ph))) (E CH J) (by decide +kernel)
lemma In:T my aj 8 mq:=N (F (G (F ph))) (E xJ J) (by decide +kernel)
lemma CI:X AW INP_ALL 5:=U _ (I (G (F ph))) (Y 843 xf)
lemma CJ:X 755159085 INP_ALL 6:=U _ (G (H (F ph))) (Y 2965 B5)
lemma Il:T my ad 8 m4:=N (H (H (F ph))) (E (Y 4091 u4) (E (Y 4091 CI) (E (Y 4091 CJ) (E (Y 4091 ux) (E ze J))))) (by decide +kernel)
lemma Ij:T my ai 8 qj:=N (F (H (F ph))) (E vd J) (by decide +kernel)
lemma Ii:X 218157069 INP_ALL 5:=U _ (I (H (F ph))) (Y 851 yJ)
lemma Ik:T my INP_ALL 8 oU:=N (G (F (F ph))) (E uu (E u4 (E Ii (E ut (E CJ (E ux J)))))) (by decide +kernel)
lemma Im:T my INP_ALL 8 qj:=B lU (H (H (G pf))) Ij (rootFree_reqMono (H (F (F ph))) Ik)
lemma Io:T my INP_ALL 8 m4:=B nv (G (G (F pe))) Il Im
lemma Iq:T my INP_ALL 8 mq:=B lK (F (F (F ph))) In (rootFree_reqMono (I (F (F ph))) Io)
lemma Ir:T my INP_ALL 8 []:=B lJ (I (G (H ph))) Ip Iq
lemma uz:X my INP_ALL 8:=subRefuteFrom_of_rootFree Ir
lemma Iv:T lO aj 11 sU:=N (G (I (F ph))) (E Cx (E (Y 2047 wN) (E (Y 2047 xO) (E (Y 2047 Is) (E It (E (Y 2047 uy) (E (Y 2047 uz) J))))))) (by decide +kernel)
lemma Ix:T lO aj 11 ru:=B mm (H (I (F ph))) Iu Iv
lemma I8:T lO aj 11 mn:=B mu (F (I (F ph))) Iw Ix
lemma wP:X so ah 9:=U _ (I (I (F ph))) (Z (G (G (I ph))) Cv)
lemma Iy:X sO af 7:=U _ (H (G (I ph))) (Z (F (H (F pd))) xA)
lemma Iz:X 53435633713 ah 7:=U _ (F (G (I ph))) (Z (I (G (I ph))) Iy)
lemma CM:X sp INP_ALL 8:=U _ (G (H (I ph))) (Y 3027 CD)
lemma wO:X 798723 ah 4:=U _ (H (H (I ph))) (Z (I (G (F pb))) y9)
lemma xS:X AZ ah 4:=U _ (F (H (I ph))) (Z (I (H (I ph))) wO)
lemma CK:X vU INP_ALL 6:=U _ (G (F (I ph))) (Y 1002 CB)
lemma CL:X vV INP_ALL 6:=U _ (H (F (I ph))) (Y 2534 CK)
lemma IA:X 61203517497 INP_ALL 6:=U _ (F (F (I ph))) (Y 3301 CL)
lemma I6:T lO ah 11 lS:=N (I (F (I ph))) (E wP (E CG (E Iz (E CH (E (Y 4031 CM) (E xS (E (Y 4031 IA) J))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pj:((((((((((chkTr (unpackSw 0x35964d7df1c70414d345b74f8e12c91435d53dc41d) ro oy ar bn)&&(checkNodeS lO n6 n7 lE pv uJ 11 iO))&&(checkNodeS rp 10000355353 21632417796 lF 32 32 10 cM))&&(aB.all (fun a=>ad.contains a)))&&((((chkTr (unpackSw 0x85f5530c16d92473cd) py sf INP_ALL c7)&&(checkNodeS qx 1134937 6587908 lB 32 33 8 iP))&&(chkTr (unpackSw 0x29320d2d91c125f7186926466e44153433e14c55630e0) 5592405 s8 INP_ALL eh))&&(checkNodeS qx 1134937 6587908 lB pv 2147 8 iQ)))&&((((chkTr (unpackSw 0x2052dd1e31912576866646126d838135f3d35044e2061) qx qx ah eK)&&(eK.all (fun a=>ad.contains a)))&&(chkTr (unpackSw te) tv qx ag eL))&&(eL.all (fun a=>ah.contains a))))&&((((checkNodeS rp 10000355353 21632417796 lF ms 2304830220450 10 iR)&&(checkNodeS lO n6 n7 lE 32 32 11 iS))&&(checkNodeS lO n6 n7 lE 32 33 11 cM))&&(chkTr (unpackSw 0x44d5d374760c6ca68964870b1418df) 9320640 oq ad a3)))&&(((((((chkTr (unpackSw qf) uF qR ad bt)&&(chkTr (unpackSw qg) 212211 qt ad bT))&&(checkNodeS vW 725203 12856352 lB nq 562702498 9 iT))&&(chkTr (unpackSw 0x3434013823054443c64d55935d664970768860b74a6cc7e189f8e2) tv vW al cN))&&((((cN.all (fun a=>ad.contains a))&&(checkNodeS lO n6 n7 lE 32 33 11 iU))&&(chkTr (unpackSw mS) oS my INP_ALL cO))&&(checkNodeS lO n6 n7 lE nq 613558435 11 iV)))&&((((chkTr (unpackSw qe) ro mL INP_ALL eM)&&(chkTr (unpackSw 0x39282420c51869e086) tO ro INP_ALL iW))&&(chkTr (unpackSw vo) 60144451640 tP INP_ALL eN))&&(chkTr (unpackSw qH) sk rn INP_ALL eF)))&&((((chkTr (unpackSw vX) rl tP INP_ALL eN)&&(checkNodeS 62174761017 10469183513 51705577504 l5 ms 2373548910752 9 iX))&&(chkTr (unpackSw qH) 31632773120 oS INP_ALL iY))&&(chkTr (unpackSw qe) qA p4 INP_ALL en))))&&(((((((chkTr (unpackSw 0x28c5981068a471e4121cc4d80467e465e352) vY qA INP_ALL iZ)&&(chkTr (unpackSw ov) tk vY INP_ALL i0))&&(chkTr (unpackSw yj) n3 tI INP_ALL ec))&&(chkTr (unpackSw 0x85f0c13cd5532476d9) tQ px INP_ALL i1))&&((((checkNodeS lO n6 n7 lE sq 0x9659658e38e28a28a1 11 i2)&&(mE.all (fun r=>[mm,63,nv,mu,lJ,l9,lU,lZ,lK].contains r)))&&(mh.all (fun r=>[mu,63,nv,lJ,l9,lU,lZ,lK].contains r)))&&(mM.all (fun r=>[lZ,lJ,l9,lU,lK].contains r))))&&((((lD.all (fun r=>rx.contains r))&&(lS.all (fun r=>pR.contains r)))&&(checkNodeS lA mX mY lw ms 2374656739621 14 i3))&&(checkNodeS 956305017 805306457 150998560 lA 32 32 8 dc)))&&((((checkNodeS m8 10468982873 51690606112 lV lK 40358525026 10 i4)&&(chkTr (unpackSw 0x5640df6e12633e04866031853027552d74547094087e14d504365b1c935b68f) oz m8 aG bW))&&(bW.all (fun a=>ao.contains a)))&&(chkKill oz 10 14 aG))))&&(((((((chkTr (unpackSw 0x1d42152d81962972537a200431061c) tQ ou ae aQ)&&(chkTr (unpackSw sg) 5506389 qw INP_ALL c6))&&(checkNodeS oz 9664725337 21481391620 lV nj 9058466 9 i5))&&(aq.all (fun a=>ae.contains a)))&&((((chkTr (unpackSw 0x3484143823084603da4ca59650449a5e255c64b71c68560a7631c72012df0411041617df8a2) my oz aw eO)&&(eO.all (fun a=>aq.contains a)))&&(chkTr (unpackSw 0x24c5580d285e6e43c628759310d89971f4011c94d504f7db661343) nJ my aD eP))&&(eP.all (fun a=>aw.contains a))))&&((((chkTr (unpackSw 0x5dd4a34d150b5458d97cd80784170b75b60764f6896c32c91d224644f3c2143) 24702185472 tJ ag cD)&&(chkTr (unpackSw nl) q7 qo INP_ALL bF))&&(checkNodeS rq 3591983104 21496078336 mo nq 596527201 9 i6))&&(aq.all (fun a=>ag.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma CN:X ro ar 9:=U _ (G (G (G pj))) (Z (G (H (G pd))) xv)
lemma I4:T lO ar 11 lI:=N (H (G (G pj))) (E CN (E xg J)) (by decide +kernel)
lemma IH:T rp aB 10 []:=N (F (G (G pj))) (E (Z (I (G (G pj))) wB) J) (by decide +kernel)
lemma uR:X py INP_ALL 7:=U _ (G (H (G pj))) (Y 1849 uw)
lemma IC:T qx aC 8 []:=N (H (H (G pj))) (E BU J) (by decide +kernel)
lemma IB:X 5592405 INP_ALL 6:=U _ (F (H (G pj))) (Y 1486 zy)
lemma IE:T qx ad 8 mq:=N (I (H (G pj))) (E zg (E (Y 4091 IB) J)) (by decide +kernel)
lemma IF:T qx ad 8 []:=B lJ (G (H (G pc))) IC IE
lemma IG:X qx ad 8:=subRefuteFrom_of_rootFree IF
lemma CO:X qx ah 8:=U _ (G (F (G pj))) (Z (H (F (G pj))) IG)
lemma CP:X tv ag 8:=U _ (F (F (G pj))) (Z (I (F (G pj))) CO)
lemma II:T rp ag 10 rE:=N (G (I (G pj))) (E (Y 3071 uR) (E (Y 3071 uw) (E (Y 3071 vb) (E Cl (E xK (E BT (E CP J))))))) (by decide +kernel)
lemma IJ:T rp ag 10 []:=B nv (H (G (F pf))) IH II
lemma IK:X rp ag 10:=subRefuteFrom_of_rootFree IJ
lemma I2:T lO ag 11 lD:=N (H (I (G pj))) (E IK J) (by decide +kernel)
lemma I0:T lO ad 11 mM:=N (F (I (G pj))) (E wB J) (by decide +kernel)
lemma IL:X 9320640 ad 6:=U _ (I (I (G pj))) (Z (H (F (F o7))) wk)
lemma IM:X uF ad 6:=U _ (G (G (H pj))) (Z (I (F (F o7))) wl)
lemma CQ:X 212211 ad 7:=U _ (H (G (H pj))) (Z (F (H (F pd))) xA)
lemma CR:X vW ad 9:=O (F (G (H pj))) (E Ca (E zF (E IL (E IM (E CQ J))))) (by decide +kernel)
lemma z5:X tv al 9:=U _ (I (G (H pj))) (Z (G (H (H pj))) CR)
lemma IY:T lO al 11 m9:=N (H (H (H pj))) (E z5 J) (by decide +kernel)
lemma IW:T lO ap 11 m5:=N (F (I (G pj))) (E yV J) (by decide +kernel)
lemma z6:X oS INP_ALL 8:=U _ (F (H (H pj))) (Y 2909 uz)
lemma IU:T lO af 11 mh:=N (I (H (H pj))) (E (Y 4079 uR) (E (Y 4079 uz) (E (Y 4079 z6) (E zS (E zT J))))) (by decide +kernel)
lemma IN:X ro INP_ALL 8:=U _ (G (F (H pj))) (Y 1973 zL)
lemma xT:X tO INP_ALL 8:=U _ (H (F (H pj))) (Y 1909 IN)
lemma CS:X 60144451640 INP_ALL 6:=U _ (F (F (H pj))) (Y 3641 uy)
lemma IP:X sk INP_ALL 6:=U _ (I (F (H pj))) (Y 2684 wM)
lemma z7:X rl INP_ALL 6:=U _ (G (I (H pj))) (Y 3641 uy)
lemma CT:X 62174761017 INP_ALL 9:=O (H (I (H pj))) (E xT (E wM (E uy (E CS (E IP (E z7 (E ux J))))))) (by decide +kernel)
lemma CU:X 31632773120 INP_ALL 8:=U _ (F (I (H pj))) (Y 2940 z6)
lemma IQ:X qA INP_ALL 5:=U _ (I (I (H pj))) (Y 1716 zJ)
lemma IR:X vY INP_ALL 5:=U _ (G (G (F pj))) (Y 1652 IQ)
lemma CV:X tk INP_ALL 5:=U _ (H (G (F pj))) (Y 2676 IR)
lemma IS:X n3 INP_ALL 5:=U _ (F (G (F pj))) (Y 1393 zq)
lemma IT:X tQ INP_ALL 5:=U _ (I (G (F pj))) (Y 1833 BB)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IV:T lO INP_ALL 11 mE:=N (G (H (F pj))) (E CT (E CU (E xT (E uz (E z6 (E uw (E uR (E vb (E CV (E IS (E IT (E zq J)))))))))))) (by decide +kernel)
lemma IX:T lO INP_ALL 11 mh:=B mm (I (G (F pe))) IU (rootFree_reqMono (H (H (F pj))) IV)
lemma IZ:T lO INP_ALL 11 m5:=B mu (H (G (G pf))) IW (rootFree_reqMono (F (H (F pj))) IX)
lemma I1:T lO INP_ALL 11 m9:=B 63 (F (G (F pe))) IY IZ
lemma I3:T lO INP_ALL 11 mM:=B nv (G (G (F pe))) I0 I1
lemma I5:T lO INP_ALL 11 lD:=B lZ (I (H (G pf))) I2 (rootFree_reqMono (I (H (F pj))) I3)
lemma I7:T lO INP_ALL 11 lI:=B l9 (F (H (G pf))) I4 (rootFree_reqMono (G (F (F pj))) I5)
lemma I9:T lO INP_ALL 11 lS:=B lJ (I (G (H ph))) I6 I7
lemma Jb:T lO INP_ALL 11 mn:=B lK (F (F (F ph))) I8 (rootFree_reqMono (H (F (F pj))) I9)
lemma Jc:T lO INP_ALL 11 []:=B lU (H (H (G pf))) Ja Jb
lemma z8:X lO INP_ALL 11:=subRefuteFrom_of_rootFree Jc
lemma RC:T lA af 14 nS:=N (F (F (F pj))) (E xx (E Jd (E CW (E CX (E zR (E (Y 4079 xI) (E (Y 4079 z8) J))))))) (by decide +kernel)
lemma Je:X 956305017 ao 8:=O (I (F (F pj))) (E wq J) (by decide +kernel)
lemma z9:X m8 ao 10:=O (G (I (F pj))) (E xc (E Je (E (Z (G (I (G o7))) zS) (E (Z (G (I (G o7))) zT) (E (Z (F (H (F o7))) Bk) (E (Z (G (I (G o7))) Bp) J)))))) (by decide +kernel)
lemma Jf:X oz aG 10:=U _ (H (I (F pj))) (Z (F (I (F pj))) z9)
lemma RD:T lA aG 14 [63,rX,nv,mm,mu,lJ,mx,lU,lZ,lK]:=killP (I (I (F pj))) Jf
lemma wQ:X tQ ae 6:=U _ (G (G (I pj))) (Z (H (I (H o8))) u2)
lemma Aa:X 5506389 INP_ALL 5:=U _ (H (G (I pj))) (Y 843 xf)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CY:X oz aq 9:=O (F (G (I pj))) (E (Z (I (G (I pj))) uM) (E (Z (I (G (I pj))) wQ) (E (Y 3063 Aa) (E (Y 3063 Cz) J)))) (by decide +kernel)
lemma xU:X my aw 9:=U _ (G (H (I pj))) (Z (H (H (I pj))) CY)
lemma x8:X nJ aD 9:=U _ (F (H (I pj))) (Z (I (H (I pj))) xU)
lemma xV:X 24702185472 ag 7:=U _ (G (F (I pj))) (Z (H (F (G pe))) zD)
lemma CZ:X q7 INP_ALL 5:=U _ (H (F (I pj))) (Y 2393 ut)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jg:X rq aq 9:=O (F (F (I pj))) (E (Z (I (F (I pj))) xV) (E (Z (I (G (I pj))) zD) (E (Z (I (G (I pj))) xj) (E (Y 3063 CZ) (E (Y 3063 yH) J))))) (by decide +kernel)
abbrev Ac:List St:=(Rq mI rL jb ae oG l3 oJ 0x8e49259618a2 10).flatMap (kidsL mI l3 oJ 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jo:(Rq mI rL jb ae oG l3 oJ 0x8e49259618a2 10).all (fun s=>!isGoalW rL s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jn:(Ac.take 24).all (Fn mI rL sr l3 oJ 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jm:(Ac.drop 24).all (Fn mI rL sr l3 oJ 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pk:((((((((((chkTr (unpackSw nl) o1 rq aD eQ)&&(eQ.all (fun a=>aq.contains a)))&&(chkTr (unpackSw 0x54a50858b4c95cc48725c21a29d1db2de1990d008e11104f15200d69a820) A0 rF aG bM))&&(checkNodeS mI rL sr l3 32 34 10 i7))&&((((chkTr (unpackSw 0x2560e229712319301f1d40602d81642150a1) ss sL ai eR)&&(eR.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x8415530df6d92473cd8c68857c2803) qo ss ah eS))&&(eS.all (fun a=>ai.contains a))))&&((((chkTr (unpackSw 0x70480890ca10b14c) 798912 798723 ah cL)&&(checkNodeS mI rL sr l3 ms 2373600024931 10 i8))&&(ay.all (fun a=>ah.contains a)))&&(ay.all (fun a=>ae.contains a))))&&((((chkTr (unpackSw td) os mH af cH)&&(chkTr (unpackSw 0x6876d371f74164d50a5a25c44d02a12c31cf124052420) os os ah bk))&&(bk.all (fun a=>af.contains a)))&&(checkNodeS mI rL sr l3 32 32 10 a1)))&&(((((((ah.all (fun a=>a==mV||ay.contains a))&&(chkTr (unpackSw 0x68f6506d175270d60e3513cd0440c51012151d62572d82931944d75537e286389f) qF qV ad bj))&&(chkTr (unpackSw 0x4543023c839a42048654c51e5a474c6046ca68a6487221832492a10c311f861) tr qF an bX))&&(bX.all (fun a=>ad.contains a)))&&((((checkNodeS mI rL sr l3 32 33 10 i9)&&(checkNodeS mI rL sr l3 32 32 10 ja))&&(chkTr (unpackSw 0x6956136d671775865420f18d2502912d21ce) AZ t0 ae bx))&&(chkTr (unpackSw 0x3953144173d64583531880027a061a) s9 s9 ae bJ)))&&((((checkNodeS mI rL sr l3 oJ 0x8e49259618a2 10 jb)&&(ae.all (fun a=>a==lK||aD.contains a)))&&(oG.all (fun r=>[lK,lJ,mx,l9].contains r)))&&(og.all (fun r=>[mx,lJ,l9].contains r))))&&((((ae.all (fun a=>a==lJ||ay.contains a))&&(chkTr (unpackSw mS) vZ mI ae bY))&&(bY.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x2d819661c7a200448a3101d4297215) tR so ai cK))))&&(((((((cK.all (fun a=>ah.contains a))&&(checkNodeS lH nt nu lz pv uJ 11 jc))&&(chkTr (unpackSw tb) tq qs ae a4))&&(chkTr (unpackSw 0x61c1d41962d82972532157d47938d8897856815004496310) un qG INP_ALL eG))&&((((chkTr (unpackSw sg) 13897077 sl INP_ALL bo)&&(checkNodeS EB 873464145 29625380 lV nj 8788128 8 jd))&&(chkTr (unpackSw 0xe201f0a1060123164) 48330181440 sl INP_ALL bo))&&(checkNodeS su 9664725337 55849520676 lx nj 9054370 9 je)))&&((((chkTr (unpackSw l8) sv su aj eT)&&(eT.all (fun a=>ae.contains a)))&&(checkNodeS lH nt nu lz lK 40290887842 11 jf))&&(aD.all (fun a=>ae.contains a))))&&((((aD.all (fun a=>aj.contains a))&&(chkTr (unpackSw 0x40839a3204543c258c51e4a45467096216c31a32450601230a101f1640df7a2) rh py az bI))&&(checkNodeS lH nt nu lz 32 34 11 jg))&&(checkNodeS lH nt nu lz 32 33 11 eU))))&&(((((((checkNodeS lH nt nu lz 32 35 11 dc)&&(checkNodeS lH nt nu lz 32 33 11 jh))&&(aZ.all (fun a=>ap.contains a)))&&(chkTr (unpackSw 0x8a410641259828c71e82408639251820c69e) pX qE aj cP))&&((((cP.all (fun a=>ag.contains a))&&(chkTr (unpackSw ov) o0 pX aj cP))&&(cP.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x80c85879e8867d225519b2831cf49c5844d001d05164d) qV oP aj eV)))&&((((eV.all (fun a=>ap.contains a))&&(chkTr (unpackSw vO) tR pG INP_ALL eW))&&(chkTr (unpackSw vX) so pG INP_ALL eW))&&(checkNodeS lH nt nu lz lK 40307931428 11 ji)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma C3:X o1 aD 9:=U _ (G (G (G pk))) (Z (H (G (G pk))) Jg)
lemma Jh:X A0 aG 7:=U _ (F (G (G pk))) (Z (G (F (I pa))) xl)
lemma Jw:T mI aG 10 []:=N (I (G (G pk))) (E Jh J) (by decide +kernel)
lemma C0:X ss ai 6:=U _ (G (H (G pk))) (Z (H (H (G pk))) Cp)
lemma C1:X qo ah 6:=U _ (F (H (G pk))) (Z (I (H (G pk))) C0)
lemma Ab:X 798912 ah 4:=U _ (G (F (G pk))) (Z (I (H (I ph))) wO)
lemma Ji:T mI ay 10 []:=N (H (F (G pk))) (E (Z (F (F (G pk))) C1) (E (Z (F (F (G pk))) wO) (E (Y 4023 xG) (E (Z (F (F (G pk))) Ab) (E (Z (F (F (G pk))) xS) (E (Z (I (F (G pk))) zE) (E (Z (I (F (G pk))) wD) J))))))) (by decide +kernel)
lemma uS:X os af 9:=U _ (G (I (G pk))) (Z (G (I (H pg))) Cs)
lemma wR:X os ah 9:=U _ (H (I (G pk))) (Z (F (I (G pk))) uS)
lemma Jj:T mI ah 10 nR:=N (I (I (G pk))) (E wR J) (by decide +kernel)
lemma Jk:T mI ah 10 []:=B mV (G (G (H pk))) Ji Jj
lemma Jl:X mI ah 10:=subRefuteFrom_of_rootFree Jk
lemma Ju:T mI ay 10 tf:=rootFree_of_subRefuteFrom _ (Z (F (F (G pk))) Jl)
lemma xW:X qF ad 8:=U _ (H (G (H pk))) (Z (H (G (H pc))) xr)
lemma C2:X tr an 8:=U _ (F (G (H pk))) (Z (I (G (H pk))) xW)
lemma Js:T mI aR 10 rM:=N (G (H (H pk))) (E (Z (G (F (H pc))) C2) J) (by decide +kernel)
lemma Jq:T mI aD 10 og:=N (H (H (H pk))) (E C3 J) (by decide +kernel)
lemma Ad:X AZ ae 4:=U _ (F (H (H pk))) (Z (F (G (I o8))) wp)
lemma Jp:X s9 ae 4:=U _ (I (H (H pk))) (Z (H (I (H pa))) xk)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jr:T mI ae 10 oG:=N (G (F (H pk))) (E wD (E zE (E (Y 4087 xG) (E Ad (E Jp (E (Y 4087 uv) (E (Y 4087 Bw) (E (Y 4087 wC) J)))))))) (expandR mI rL sr l3 oJ 7 (Rq mI rL jb ae oG l3 oJ 0x8e49259618a2 10) Jo (all_first Ac (Fn mI rL sr l3 oJ 9) 24 Jn Jm))
lemma Jt:T mI ae 10 og:=B lK (H (F (H pk))) Jq (rootFree_reqMono (F (F (H pk))) Jr)
lemma Jv:T mI ae 10 rM:=B mx (G (F (F pc))) Js (rootFree_reqMono (I (F (H pk))) Jt)
lemma Jx:T mI ae 10 tf:=B lJ (G (I (H pk))) Ju Jv
lemma Jy:T mI ae 10 []:=B l9 (G (H (F pc))) Jw Jx
lemma xX:X mI ae 10:=subRefuteFrom_of_rootFree Jy
lemma Aj:X vZ ae 10:=U _ (H (I (H pk))) (Z (F (I (H pk))) xX)
lemma C4:X tR ai 9:=U _ (I (I (H pk))) (Z (G (G (F pk))) wP)
lemma J3:T lH ai 11 []:=N (H (G (F pk))) (E C4 (E xN J)) (by decide +kernel)
lemma xY:X tq ae 7:=U _ (F (G (F pk))) (Z (G (H (I o9))) uO)
lemma C5:X un INP_ALL 6:=U _ (I (G (F pk))) (Y 3635 CF)
lemma C6:X 13897077 INP_ALL 6:=U _ (G (H (F pk))) (Y 2891 wJ)
lemma C9:X EB ae 8:=O (H (H (F pk))) (E xY (E (Y 4087 ut) (E (Y 4087 C5) (E (Y 4087 C6) J)))) (by decide +kernel)
lemma C7:X 48330181440 INP_ALL 6:=U _ (F (H (F pk))) (Y 2891 wJ)
lemma C8:X su ae 9:=O (I (H (F pk))) (E uM (E wQ (E (Y 4087 C7) (E (Y 4087 wJ) J)))) (by decide +kernel)
lemma Da:X sv aj 9:=U _ (G (F (F pk))) (Z (H (F (F pk))) C8)
lemma JJ:T lH aD 11 mn:=N (F (F (F pk))) (E (Y 2039 CA) (E (Y 2039 wN) (E (Z (I (F (F pk))) C9) (E (Z (I (F (F pk))) C8) (E (Z (G (I (F pk))) Da) (E (Y 2039 ut) J)))))) (by decide +kernel)
lemma Jz:X rh az 8:=U _ (H (I (F pk))) (Z (H (I (F o9))) uN)
lemma JH:T lH az 11 rY:=N (F (I (F pk))) (E Jz J) (by decide +kernel)
lemma JF:T lH aI 11 q0:=N (I (I (F pk))) (E (Z (G (F (I o8))) xM) J) (by decide +kernel)
lemma JD:T lH ao 11 qI:=N (G (G (I pk))) (E wq J) (by decide +kernel)
lemma JB:T lH aZ 11 ny:=N (H (G (I pk))) (E (Z (F (G (I pk))) Cu) J) (by decide +kernel)
lemma Ae:X pX aj 6:=U _ (I (G (I pk))) (Z (G (H (I pk))) u9)
lemma Db:X o0 aj 6:=U _ (H (H (I pk))) (Z (F (H (I pk))) Ae)
lemma Af:X qV aj 7:=U _ (I (H (I pk))) (Z (G (F (I pk))) BG)
lemma Dc:X tR INP_ALL 8:=U _ (H (F (I pk))) (Y 3897 wN)
lemma JA:X so INP_ALL 8:=U _ (F (F (I pk))) (Y 3897 wN)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma JC:T lH aj 11 n2:=N (I (F (I pk))) (E Ae (E Db (E Af (E (Y 2047 Dc) (E (Y 2047 JA) (E (Y 2047 uu) J)))))) (by decide +kernel)
abbrev Ak:List St:=(Rt pI 10000355648 jw aq l5 ms 2305937250467 10).flatMap (kidsL pI l5 ms 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kb:(Rt pI 10000355648 jw aq l5 ms 2305937250467 10).all (fun s=>!isGoalW 10000355648 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ka:(Ak.take 15).all (Fn pI 10000355648 21632419328 l5 ms 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma J9:(Ak.drop 15).all (Fn pI 10000355648 21632419328 l5 ms 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pl:((((((((((n2.all (fun r=>[mu,63,rX,mV,mm,lU].contains r))&&(ny.all (fun r=>[mm,63,rX,mV,lU].contains r)))&&(aj.all (fun a=>a==63||aI.contains a)))&&(aj.all (fun a=>a==rX||az.contains a)))&&((((aj.all (fun a=>a==mV||aD.contains a))&&(checkNodeS lH nt nu lz pv 2146 11 jj))&&(checkNodeS qJ 10000269657 21632386564 l5 32 33 10 cQ))&&(checkNodeS qJ 10000269657 21632386564 l5 32 32 10 eX)))&&((((ag.all (fun a=>a==mV||aq.contains a))&&(checkNodeS lH nt nu lz 32 32 11 jk))&&(chkTr (unpackSw nl) sn mv ap bV))&&(checkNodeS lH nt nu lz 32 33 11 jl)))&&((((checkNodeS lH nt nu lz 32 34 11 eY)&&(chkTr (unpackSw se) pE lM ak bR))&&(chkTr (unpackSw qg) tK pE ak bR))&&(bR.all (fun a=>ak.contains a))))&&(((((((checkNodeS lH nt nu lz 32 33 11 eX)&&(checkNodeS lH nt nu lz nq 596781346 11 jm))&&(chkTr (unpackSw 0x3434013823054443c64c958750848b5ca54c66171f6a06237626e4) pH my INP_ALL cO))&&(chkTr (unpackSw 0x7a018800241d31a3dc35939b45e494) m8 pH INP_ALL eZ))&&((((chkTr (unpackSw ri) oz m8 INP_ALL jn)&&(chkTr (unpackSw pD) qB rh INP_ALL d1))&&(chkTr (unpackSw v0) pV tH INP_ALL eb))&&(chkTr (unpackSw qd) oZ pV INP_ALL jo)))&&((((chkTr (unpackSw q1) qE oN INP_ALL bE)&&(checkNodeS lH nt nu lz 0x20820820820820820820 0x259659658e38e38e38a2 11 jp))&&(mW.all (fun r=>[mV,63,rX,mu,lJ,lU,lZ,lK].contains r)))&&(INP_ALL.all (fun a=>a==rX||ak.contains a))))&&((((mz.all (fun r=>[rX,63,mu,lJ,lU,lZ,lK].contains r))&&(lP.all (fun r=>rr.contains r)))&&(checkNodeS tS 9663811648 34370521600 ow 32 33 6 jq))&&(chkTr (unpackSw v0) 10918505 tS ae cR))))&&(((((((cR.all (fun a=>ae.contains a))&&(chkTr (unpackSw 0x55851459424c2082880d208e10f05115000d39140e6de69a71a8648208a0) 11451072 sl INP_ALL bo))&&(checkNodeS oh ym t7 lV nq 562960546 8 jr))&&(chkTr (unpackSw oM) qh oh ae e0))&&((((e0.all (fun a=>ae.contains a))&&(chkTr (unpackSw qN) v2 qh ae e1))&&(e1.all (fun a=>ae.contains a)))&&(checkNodeS lA mX mY lw o2 0x9e79259658a3924 14 js)))&&((((checkNodeS EC 605028673 25430052 lA pv 2147 8 jt)&&(chkTr (unpackSw 0x5c35a65b7dd4de1d915645e7558d72d309039b81120d0e23dd6d186355725f02331161d7854971a341d88b) 11980845 EC aG e2))&&(e2.all (fun a=>ao.contains a)))&&(checkNodeS qh 1200457 10783268 lV 32 32 9 ju)))&&((((checkNodeS ml rN rO l5 32 32 10 jv)&&(checkNodeS ED 268505152 157582848 qX 0 0 6 []))&&(chkTr (unpackSw qH) oA v2 ae e3))&&(e3.all (fun a=>ae.contains a)))))&&(((((((checkNodeS pI 10000355648 21632419328 l5 ms 2305937250467 10 jw)&&(checkNodeS pI 10000355648 21632419328 l5 32 32 10 jx))&&(chkTr (unpackSw nl) ml pI aj e4))&&(e4.all (fun a=>ag.contains a)))&&((((checkNodeS 698616425 536870985 161745440 qX 32 32 6 jy)&&(chkTr (unpackSw 0x64868910170729959389f40d1417592c75d38df44d6076ca) 698784320 ED ah e5))&&(e5.all (fun a=>ag.contains a)))&&(checkNodeS 13844532 1261584 12582948 rV 0 0 4 [])))&&((((chkTr (unpackSw 0x40f38d4c25835014855c654471b6992892071010818a181f) 9850917 13844532 ad e6)&&(e6.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x4473d339f3594015ca5224dc58474c6076ca6a464c7062c919f2622211e42831430a3063820) v3 9850917 ah e7))&&(e7.all (fun a=>ad.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma JE:T lH aj 11 ny:=B mu (F (I (F ph))) JB (rootFree_reqMono (G (G (G pl))) JC)
lemma JG:T lH aj 11 qI:=B mm (H (I (F ph))) JD (rootFree_reqMono (H (G (G pl))) JE)
lemma JI:T lH aj 11 q0:=B 63 (F (G (G pl))) JF JG
lemma JK:T lH aj 11 rY:=B rX (I (G (G pl))) JH JI
lemma J1:T lH aj 11 mn:=B mV (G (H (G pl))) JJ JK
lemma JZ:T lH ah 11 lS:=N (H (H (G pl))) (E zj (E wP J)) (by decide +kernel)
lemma JL:T qJ aq 10 []:=N (F (H (G pl))) (E uN J) (by decide +kernel)
lemma JM:T qJ ag 10 nR:=N (I (H (G pl))) (E Cj J) (by decide +kernel)
lemma JN:T qJ ag 10 []:=B mV (G (F (G pl))) JL JM
lemma Dd:X qJ ag 10:=subRefuteFrom_of_rootFree JN
lemma JX:T lH ag 11 lI:=N (H (F (G pl))) (E Dd J) (by decide +kernel)
lemma De:X sn ap 9:=U _ (F (F (G pl))) (Z (I (F (F pg))) xM)
lemma JV:T lH ap 11 lP:=N (I (F (G pl))) (E De J) (by decide +kernel)
lemma JT:T lH al 11 nz:=N (G (I (G pl))) (E xw J) (by decide +kernel)
lemma Df:X pE ak 9:=U _ (H (I (G pl))) (Z (F (F (F pc))) uQ)
lemma Ag:X tK ak 9:=U _ (F (I (G pl))) (Z (I (I (G pl))) Df)
lemma JR:T lH ak 11 nm:=N (G (G (H pl))) (E Ag J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma JP:T lH ae 11 mz:=N (H (G (H pl))) (E (Y 4087 wK) (E uM (E (Y 4087 zW) (E wQ (E xY J))))) (by decide +kernel)
lemma wS:X pH INP_ALL 8:=U _ (F (G (H pl))) (Y 2909 uz)
lemma wT:X m8 INP_ALL 8:=U _ (I (G (H pl))) (Y 3751 wS)
lemma xZ:X oz INP_ALL 8:=U _ (G (H (H pl))) (Y 3699 wT)
lemma Dh:X qB INP_ALL 7:=U _ (H (H (H pl))) (Y 2930 va)
lemma Dg:X pV INP_ALL 5:=U _ (F (H (H pl))) (Y 2418 zp)
lemma Ah:X oZ INP_ALL 5:=U _ (I (H (H pl))) (Y 2387 Dg)
lemma JO:X qE INP_ALL 5:=U _ (G (F (H pl))) (Y 1702 yF)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma JQ:T lH INP_ALL 11 mW:=N (H (F (H pl))) (E wT (E xZ (E zO (E uw (E uR (E va (E Dh (E ud (E Aa (E Ah (E JO (E yT (E uu J))))))))))))) (by decide +kernel)
lemma JS:T lH INP_ALL 11 mz:=B mV (H (H (F pe))) JP (rootFree_reqMono (F (F (H pl))) JQ)
lemma JU:T lH INP_ALL 11 nm:=B rX (I (F (H pl))) JR (rootFree_reqMono (G (I (H pl))) JS)
lemma JW:T lH INP_ALL 11 nz:=B 63 (F (G (F pe))) JT JU
lemma JY:T lH INP_ALL 11 lP:=B mu (H (G (G pf))) JV JW
lemma J0:T lH INP_ALL 11 lI:=B lZ (I (H (G pf))) JX (rootFree_reqMono (H (I (H pl))) JY)
lemma J2:T lH INP_ALL 11 lS:=B lJ (I (G (H ph))) JZ J0
lemma J4:T lH INP_ALL 11 mn:=B lK (F (F (F ph))) J1 (rootFree_reqMono (H (F (F pj))) J2)
lemma J5:T lH INP_ALL 11 []:=B lU (H (H (G pf))) J3 J4
lemma x9:X lH INP_ALL 11:=subRefuteFrom_of_rootFree J5
lemma Di:X tS ae 6:=O (F (I (H pl))) (E (Y 4087 Ce) J) (by decide +kernel)
lemma Dj:X 10918505 ae 6:=U _ (I (I (H pl))) (Z (G (G (F pl))) Di)
lemma Dk:X 11451072 INP_ALL 6:=U _ (H (G (F pl))) (Y 2891 wJ)
lemma Dl:X oh ae 8:=O (F (G (F pl))) (E (Y 4087 xe) (E (Y 4087 uv) (E Dj (E BF (E (Y 4087 Dk) J))))) (by decide +kernel)
lemma Ai:X qh ae 8:=U _ (I (G (F pl))) (Z (G (H (F pl))) Dl)
lemma Dm:X v2 ae 8:=U _ (H (H (F pl))) (Z (F (H (F pl))) Ai)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma RE:T lA aD 14 om:=N (I (H (F pl))) (E x8 (E C3 (E (Z (I (F (F pk))) Aj) (E (Y 2039 x9) (E (Y 2039 xO) (E (Z (I (F (F pk))) Ai) (E (Z (I (F (F pk))) Dm) (E (Z (G (I (F pk))) Da) (E (Y 2039 uy) (E (Z (G (I (F pk))) Db) J)))))))))) (by decide +kernel)
lemma J6:X EC ao 8:=O (G (F (F pl))) (E (Z (G (I (G o7))) Cq) (E (Z (G (I (G o7))) uZ) J)) (by decide +kernel)
lemma J7:X 11980845 aG 8:=U _ (H (F (F pl))) (Z (F (F (F pl))) J6)
lemma J8:X qh aG 9:=O (I (F (F pl))) (E J7 J) (by decide +kernel)
lemma KA:T ml aG 10 []:=N (G (I (F pl))) (E J8 J) (by decide +kernel)
lemma Dn:X ED ag 6:=O (H (I (F pl))) J (by decide +kernel)
lemma Al:X oA ae 8:=U _ (F (I (F pl))) (Z (I (I (F pl))) Dm)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kc:T pI aq 10 []:=N (G (G (I pl))) (E (Z (I (F (I pj))) u9) (E (Z (I (F (I pj))) xK) (E (Y 3063 zW) (E (Y 3063 CZ) (E (Y 3063 yS) (E (Z (I (F (I pj))) Dn) (E (Z (I (G (I pj))) Al) J))))))) (expandR pI 10000355648 21632419328 l5 ms 7 (Rt pI 10000355648 jw aq l5 ms 2305937250467 10) Kb (all_first Ak (Fn pI 10000355648 21632419328 l5 ms 9) 15 Ka J9))
lemma Kd:T pI ag 10 nR:=N (H (G (I pl))) (E ww J) (by decide +kernel)
lemma Ke:T pI ag 10 []:=B mV (G (F (G pl))) Kc Kd
lemma Do:X pI ag 10:=subRefuteFrom_of_rootFree Ke
lemma Dp:X ml aj 10:=U _ (F (G (I pl))) (Z (I (G (I pl))) Do)
lemma Ky:T ml aD 10 tf:=rootFree_of_subRefuteFrom _ (Z (G (I (F pk))) Dp)
lemma Dq:X 698616425 ah 6:=O (G (H (I pl))) (E (Y 4031 wt) J) (by decide +kernel)
lemma Kk:X 698784320 ah 6:=U _ (H (H (I pl))) (Z (F (H (I pl))) Dn)
lemma Kf:X 13844532 ad 4:=O (I (H (I pl))) J (by decide +kernel)
lemma Kg:X 9850917 ad 4:=U _ (G (F (I pl))) (Z (H (F (I pl))) Kf)
lemma Kh:X v3 ah 4:=U _ (F (F (I pl))) (Z (I (F (I pl))) Kg)
abbrev ue:List St:=(Rq ml rN jD ae lD l5 o2 0x9a38e4924961861 10).flatMap (kidsL ml l5 o2 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kr:(Rq ml rN jD ae lD l5 o2 0x9a38e4924961861 10).all (fun s=>!isGoalW rN s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kq:(ue.take 9).all (Fn ml rN rO l5 o2 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kp:((ue.drop 9).take 5).all (Fn ml rN rO l5 o2 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ko:((ue.drop 14).take 9).all (Fn ml rN rO l5 o2 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kn:((ue.drop 23).take 22).all (Fn ml rN rO l5 o2 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Km:(ue.drop 45).all (Fn ml rN rO l5 o2 9)=true:=by decide +kernel
abbrev Ao:List St:=(Rq nc sw jL ae mD lz pL 0x249249238a28a1 11).flatMap (kidsL nc lz pL 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KJ:(Rq nc sw jL ae mD lz pL 0x249249238a28a1 11).all (fun s=>!isGoalW sw s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KI:(Ao.take 8).all (Fn nc sw sx lz pL 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KH:(Ao.drop 8).all (Fn nc sw sx lz pL 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pm:((((((((((chkTr (unpackSw 0xe228c59812488671e41201f1cc4d80467e465e3521640a1) 170601 v3 ah e8)&&(e8.all (fun a=>ah.contains a)))&&(checkNodeS oh ym t7 lV nj 9058529 8 jz))&&(chkTr (unpackSw oM) qh oh ah e9))&&((((e9.all (fun a=>ah.contains a))&&(checkNodeS ml rN rO l5 ms 2235053258981 10 jA))&&(checkNodeS ml rN rO l5 32 32 10 fa))&&(chkTr (unpackSw te) EE 6657600 INP_ALL jB)))&&((((chkTr (unpackSw 0x41239259851871e69e28c20c1060868a4824) 698781696 EE INP_ALL jC)&&(checkNodeS ml rN rO l5 o2 0x9a38e4924961861 10 jD))&&(lD.all (fun r=>[lU,lJ,l9,lK].contains r)))&&(nH.all (fun r=>[lK,l9].contains r))))&&((((chkTr (unpackSw nl) pI ml ae fb)&&(fb.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x34b41d38531d4573e34ca59c5044a35d656264870868260b74a6e01c72012e325f06311f0860201620e4822) sQ EB ai fc))&&(fc.all (fun a=>ae.contains a))))&&(((((((chkTr (unpackSw 0x6d30d43d82558576413461c37c574d2cf8d168780b79d) sQ sQ ae fd)&&(fd.all (fun a=>ai.contains a)))&&(chkTr (unpackSw tg) 29451202560 sQ ae fe))&&(fe.all (fun a=>ae.contains a)))&&((((checkNodeS q2 873680921 165969956 lF 32 32 9 jE)&&(checkNodeS q2 873680921 165969956 lF 32 32 9 jF))&&(chkTr (unpackSw 0x55851459324c2082870d208e10d04f1500116e46a071f661762623) 63366475835 q2 INP_ALL jG))&&(checkNodeS nc sw sx lz lK 38194518178 11 jH)))&&((((chkTr (unpackSw vS) nJ pH INP_ALL eZ)&&(checkNodeS nc sw sx lz nq 596789410 11 jI))&&(checkNodeS nc sw sx lz 32 33 11 jJ))&&(chkTr (unpackSw 0x4543023da38842048655e50c5a460468a7222e418526220b1e02a308511f823) 54774411315 vW an cN)))&&((((checkNodeS nc sw sx lz 32 33 11 jK)&&(checkNodeS nc sw sx lz pL 0x249249238a28a1 11 jL))&&(mD.all (fun r=>[mx,lJ,lZ,lK].contains r)))&&(nX.all (fun r=>[lK,lJ,lZ].contains r)))))&&(((((((me.all (fun r=>ry.contains r))&&(checkNodeS lA mX mY lw nq 579750180 14 jM))&&(aw.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x8e35d714575d2cb451) 26850203200 tS ae cR))&&((((checkNodeS oA 9664811328 21481424384 lV nj 9066722 9 jN)&&(chkTr (unpackSw 0xc524b6dd5573e38510431c965b4d53617cf31f464) qb oA aq ff))&&(ff.all (fun a=>aw.contains a)))&&(checkNodeS tT 11811754203 17186465280 lx 32 32 10 jO)))&&((((chkTr (unpackSw 0x1d52142d81932972567e104f08e15200d1110d065b) uB 74898 ae cC)&&(checkNodeS sP 302583808 157589504 ow 0 0 6 []))&&(chkTr (unpackSw 0x5a65d1db4de7dc35909c6a322152482239f11d29c5868844011597412df5d28d044d00461c1a249f78a322250562) un sP aq fg))&&(fg.all (fun a=>aH.contains a))))&&((((checkNodeS qv 907760083 29633572 ma pL 9730994233567459 11 jP)&&(checkNodeS qv 907760083 29633572 ma 32 32 11 jQ))&&(checkNodeS sv 10468982873 51705548320 lx pv 2210 9 jR))&&(checkNodeS 64356093691 12650545371 51705548320 lE 32 32 10 jS))))&&(((((((checkNodeS lA mX mY lw pL 0x259a38a38e4925 14 jT)&&(chkTr (unpackSw 0x2501cd18e2d220f2917df4d3659041) 13958696960 rg ad bi))&&(checkNodeS r5 9664811008 21481422848 lA qM 145633 8 jU))&&(chkTr (unpackSw 0x8a112241f5a12a47208030843815222066820d63d32586d47860183074a418c6088d815844c74e7c2054348) 22554084693 r5 ay fh))&&((((fh.all (fun a=>aA.contains a))&&(checkNodeS lA mX mY lw ms 2585143163108 14 jV))&&(chkTr (unpackSw 0x6066016476401f61f1237230e26e20a16a1) tU qF an bS))&&(chkTr (unpackSw yl) tc qF an bS)))&&((((chkTr (unpackSw 0x59a71442010288e28851469a38e0828202085dc7564621448d02ca4da36049931f) pZ p4 an cu)&&(chkTr (unpackSw 0xc25542486ce3da86071108651820c69239e82460d) 53687296050 n3 an bf))&&(chkTr (unpackSw 0x3943024203c845a81778584b8dd2161842dc0931595db) 24702091287 vx an fj))&&(fj.all (fun a=>ad.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Ki:X 170601 ah 4:=U _ (G (G (G pm))) (Z (H (G (G pm))) Kh)
lemma Kj:X oh ah 8:=O (F (G (G pm))) (E xR (E Ab (E Ki (E (Y 4031 uv) J)))) (by decide +kernel)
lemma Dr:X qh ah 8:=U _ (I (G (G pm))) (Z (G (H (G pm))) Kj)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Am:X ml ah 10:=O (H (H (G pm))) (E xS (E (Y 4031 ux) (E C1 (E Dq (E Kk (E Dr (E xq J))))))) (by decide +kernel)
lemma Kw:T ml ay 10 nH:=rootFree_of_subRefuteFrom _ (Z (F (F (G pk))) Am)
lemma Ku:T ml aw 10 pS:=N (F (H (G pm))) (E xU J) (by decide +kernel)
lemma Kl:X EE INP_ALL 3:=U _ (I (H (G pm))) (Y 1614 zV)
lemma Kt:X 698781696 INP_ALL 3:=U _ (G (F (G pm))) (Y 1628 Kl)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kv:T ml ae 10 lD:=N (H (F (G pm))) (E (Y 4087 wK) (E Ai (E (Y 4087 uz) (E Ad (E (Y 4087 u4) (E (Y 4087 CI) (E (Y 4087 ut) (E Dj (E (Y 4087 ux) (E (Y 4087 Kt) J)))))))))) (expandR ml rN rO l5 o2 7 (Rq ml rN jD ae lD l5 o2 0x9a38e4924961861 10) Kr (all_first ue (Fn ml rN rO l5 o2 9) 9 Kq (all_next ue (Fn ml rN rO l5 o2 9) 9 5 Kp (all_next ue (Fn ml rN rO l5 o2 9) 14 9 Ko (all_next ue (Fn ml rN rO l5 o2 9) 23 22 Kn Km)))))
lemma Kx:T ml ae 10 pS:=B lU (F (G (F pc))) Ku (rootFree_reqMono (F (F (G pm))) Kv)
lemma Kz:T ml ae 10 nH:=B lJ (G (I (H pk))) Kw Kx
lemma KB:T ml ae 10 tf:=B lK (H (F (H pk))) Ky (rootFree_reqMono (I (F (G pm))) Kz)
lemma KC:T ml ae 10 []:=B l9 (G (H (F pc))) KA KB
lemma Ds:X ml ae 10:=subRefuteFrom_of_rootFree KC
lemma Ap:X pI ae 10:=U _ (G (I (G pm))) (Z (H (I (G pm))) Ds)
lemma Dt:X sQ ai 8:=U _ (F (I (G pm))) (Z (I (I (G pm))) C9)
lemma An:X sQ ae 8:=U _ (G (G (H pm))) (Z (H (G (H pm))) Dt)
lemma Dv:X 29451202560 ae 8:=U _ (F (G (H pm))) (Z (I (G (H pm))) An)
lemma KD:T q2 ag 9 []:=N (G (H (H pm))) (E CP J) (by decide +kernel)
lemma KE:T q2 INP_ALL 9 ni:=N (H (H (H pm))) (E uz J) (by decide +kernel)
lemma KF:T q2 INP_ALL 9 []:=B lZ (I (H (G pf))) KD KE
lemma Du:X q2 INP_ALL 9:=subRefuteFrom_of_rootFree KF
lemma KG:X 63366475835 INP_ALL 9:=U _ (F (H (H pm))) (Y 3933 Du)
lemma KQ:T nc ay 11 []:=N (I (H (H pm))) (E (Z (I (F (G pk))) Dv) (E (Z (I (F (G pk))) An) (E (Y 4023 KG) (E (Y 4023 wM) (E (Y 4023 ux) (E (Z (F (F (G pk))) xL) J)))))) (by decide +kernel)
lemma ya:X nJ INP_ALL 8:=U _ (G (F (H pm))) (Y 3751 wS)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KO:T nc aq 11 mq:=N (H (F (H pm))) (E (Y 3063 ya) (E (Y 3063 zG) (E (Y 3063 uy) (E (Y 3063 CS) (E (Z (I (F (I pj))) xK) J))))) (by decide +kernel)
lemma KM:T nc aD 11 me:=N (F (F (H pm))) (E x8 J) (by decide +kernel)
lemma Dw:X 54774411315 an 9:=U _ (I (F (H pm))) (Z (G (H (H pj))) CR)
lemma KK:T nc aR 11 nX:=N (G (I (H pm))) (E (Z (G (F (H pc))) Dw) J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KL:T nc ae 11 mD:=N (H (I (H pm))) (E (Y 4087 CT) (E (Y 4087 ya) (E Dv (E An (E wD (E (Y 4087 wM) (E (Y 4087 uy) (E (Y 4087 z7) (E (Y 4087 ux) J))))))))) (expandR nc sw sx lz pL 8 (Rq nc sw jL ae mD lz pL 0x249249238a28a1 11) KJ (all_first Ao (Fn nc sw sx lz pL 10) 8 KI KH))
lemma KN:T nc ae 11 nX:=B mx (G (F (F pc))) KK (rootFree_reqMono (F (I (H pm))) KL)
lemma KP:T nc ae 11 me:=B lK (H (F (H pk))) KM (rootFree_reqMono (I (I (H pm))) KN)
lemma KR:T nc ae 11 mq:=B lZ (F (H (F pc))) KO (rootFree_reqMono (G (G (F pm))) KP)
lemma KS:T nc ae 11 []:=B lJ (G (I (H pk))) KQ KR
lemma Aq:X nc ae 11:=subRefuteFrom_of_rootFree KS
lemma RF:T lA aw 14 oj:=N (H (G (F pm))) (E (Z (F (F (G o9))) xN) (E (Z (F (G (F pm))) uQ) (E xU (E (Z (F (G (F pm))) Ap) (E (Z (F (G (F pm))) Aq) J))))) (by decide +kernel)
lemma KT:X 26850203200 ae 6:=U _ (I (G (F pm))) (Z (G (G (F pl))) Di)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dx:X oA aw 9:=O (G (H (F pm))) (E (Z (F (F (G o9))) wo) (E (Y 3575 yI) (E (Y 3575 zV) (E (Z (F (G (F pm))) KT) J)))) (by decide +kernel)
lemma KU:X qb aq 9:=U _ (H (H (F pm))) (Z (F (H (F pm))) Dx)
lemma KZ:X tT aq 10:=O (I (H (F pm))) (E KU J) (by decide +kernel)
lemma Dy:X uB ae 4:=U _ (G (F (F pm))) (Z (F (H (G pe))) xp)
lemma KV:X sP aH 6:=O (H (F (F pm))) J (by decide +kernel)
lemma Dz:X un aq 6:=U _ (F (F (F pm))) (Z (I (F (F pm))) KV)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KW:T qv aq 11 []:=N (G (I (F pm))) (E (Z (I (G (I pj))) xY) (E (Z (I (G (I pj))) uO) (E (Z (I (G (I pj))) BZ) (E (Z (I (G (I pj))) Dy) (E (Z (I (G (I pj))) B6) (E (Z (I (G (I pj))) xj) (E (Y 3063 zy) (E Dz (E (Z (I (F (I pj))) wI) J))))))))) (by decide +kernel)
lemma KX:T qv ae 11 ni:=N (H (I (F pm))) (E xX J) (by decide +kernel)
lemma KY:T qv ae 11 []:=B lZ (F (H (F pc))) KW KX
lemma DB:X qv ae 11:=subRefuteFrom_of_rootFree KY
lemma DA:X sv aq 9:=O (F (I (F pm))) (E (Z (I (F (I pj))) u9) (E Dz J)) (by decide +kernel)
lemma K0:X 64356093691 aq 10:=O (I (I (F pm))) (E DA J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma RG:T lA aq 14 on:=N (G (G (I pm))) (E uN (E CY (E (Z (I (G (I pj))) uQ) (E (Z (I (F (I pj))) Do) (E KZ (E (Z (I (G (I pj))) DB) (E K0 (E (Z (I (G (I pj))) uO) (E (Y 3063 wH) J))))))))) (by decide +kernel)
lemma K1:X 13958696960 ad 4:=U _ (H (G (I pm))) (Z (H (G (H pb))) xn)
lemma K2:X r5 aA 8:=O (F (G (I pm))) (E (Z (G (H (G o8))) wo) (E (Z (H (H (G o8))) zf) (E (Z (H (H (G o8))) K1) J))) (by decide +kernel)
lemma DC:X 22554084693 ay 8:=U _ (I (G (I pm))) (Z (G (H (I pm))) K2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma RH:T lA ay 14 ol:=N (H (H (I pm))) (E (Z (F (F (G pk))) wP) (E (Z (I (F (G pk))) Ap) (E (Z (F (F (G pk))) Am) (E (Z (I (F (G pk))) Aq) (E (Z (F (F (G pk))) xL) (E (Z (F (F (G pk))) Dq) (E DC J))))))) (by decide +kernel)
lemma K6:X tU an 8:=U _ (F (H (I pm))) (Z (G (I (G pd))) xy)
lemma K7:X tc an 8:=U _ (I (H (I pm))) (Z (G (I (G pd))) xy)
lemma K8:X pZ an 6:=U _ (G (F (I pm))) (Z (H (I (G pa))) yY)
lemma K9:X 53687296050 an 6:=U _ (H (F (I pm))) (Z (H (F (G pa))) u7)
lemma La:X 24702091287 an 6:=U _ (F (F (I pm))) (Z (I (F (I pm))) BW)
abbrev Ar:List St:=(Rt qK 3223015443 jW an lF qO 0x269a69249218a28a2 11).flatMap (kidsL qK lF qO 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma K5:(Rt qK 3223015443 jW an lF qO 0x269a69249218a28a2 11).all (fun s=>!isGoalW 3223015443 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma K4:(Ar.take 32).all (Fn qK 3223015443 55847428132 lF qO 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma K3:(Ar.drop 32).all (Fn qK 3223015443 55847428132 lF qO 10)=true:=by decide +kernel
abbrev wV:List St:=(Rq lA mX j4 ae nP lw 0x820820820820820820820820820820 0x9e79e38e59659659669a78a28a38e4 14).flatMap (kidsL lA lw 0x820820820820820820820820820820 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lv:(Rq lA mX j4 ae nP lw 0x820820820820820820820820820820 0x9e79e38e59659659669a78a28a38e4 14).all (fun s=>!isGoalW mX s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lu:(wV.take 7).all (Fn lA mX mY lw 0x820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lt:((wV.drop 7).take 2).all (Fn lA mX mY lw 0x820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ls:(wV.drop 9).all (Fn lA mX mY lw 0x820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pn:((((((((((chkTr (unpackSw 0x5543ce8600c22486da) 53687296000 vh an fk)&&(fk.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x546547d41587588d801530f60379b4a118912140f71588359b2890db3cf6e1855543249) s5 t5 an bO))&&(checkNodeS qK 3223015443 55847428132 lF qO 0x269a69249218a28a2 11 jW))&&((((chkKill qK 11 14 aR)&&(checkNodeS nd sY sy lF 32 33 10 jX))&&(checkNodeS nd sY sy lF 32 33 10 cq))&&(checkNodeS nd sY sy lF 32 34 10 d5)))&&((((checkNodeS nd sY sy lF 32 32 10 jY)&&(checkNodeS nd sY sy lF nj 8804579 10 jZ))&&(lR.all (fun r=>[lU,lJ,l9,lZ].contains r)))&&(mi.all (fun r=>sV.contains r))))&&((((checkNodeS o1 EF 25436196 mo nj 8534113 8 j0)&&(chkTr (unpackSw sd) rF nC INP_ALL fl))&&(checkNodeS o1 EF 25436196 mo qM 137378 8 j1))&&(chkTr (unpackSw v4) A0 rF INP_ALL j2)))&&(((((((chkTr (unpackSw 0x41259871e28c1068a4) 664694784 qU INP_ALL eg)&&(checkNodeS o1 EF 25436196 mo oJ 0x8618618a28a2 8 j3))&&(chkTr (unpackSw rP) qb oA ae fm))&&(fm.all (fun a=>ae.contains a)))&&((((chkTr (unpackSw 0x20d1df2532c729918108e0600d415f11a02080f7cf8558cd89b78e39135b3d745941d31a5174d75d359c49c69975d) 20406153235 62415 INP_ALL eE)&&(checkNodeS lA mX mY lw 0x820820820820820820820820820820 0x9e79e38e59659659669a78a28a38e4 14 j4))&&(chkTr (unpackSw 0x39b31d41a3dc45e35949759421b19a29925c2de1dd0051027a38a0) lY lY aF cS))&&(cS.all (fun a=>au.contains a))))&&((((chkTr (unpackSw 0x34b40838730944c3ca4d75136457026816037466c47e381f) lY lY aW cT)&&(cT.all (fun a=>aF.contains a)))&&(chkKill lY 10 14 aW))&&(chkTr (unpackSw 0x64d60e7527116d068f1c77df0414ce48d5d259155050f34d) pH m8 cU bW)))&&((((chkKill pH 10 14 cU)&&(chkKill nJ 10 14 aA))&&(chkKill mt 12 14 aB))&&(chkTr (unpackSw 0x68f60e6d071174d6524945d420f1922502912ce1cd0021427a08e0) pJ pJ aC bC))))&&(((((((chkTr (unpackSw 0x5e3466527e44d81cc15944174d8df5d32c711d41d0dc3dc09b39b) nC nC aC aP)&&(checkNodeS mI rL sr l3 nq 597321954 11 j5))&&(aC.all (fun a=>ah.contains a)))&&(chkKill mI 11 14 aC))&&((((chkKill qK 11 14 bp)&&(bp.all (fun a=>an.contains a)))&&(chkTr (unpackSw 0x40f38d4e05a151f4a35e456271b69928920706011f0a30211640e2) tU tc ad cB))&&(chkTr (unpackSw ta) 224694 qF ad bX)))&&((((chkTr (unpackSw 0x6036465f7e34e21e116474d8d15d02cf01f79d49c19b1235842830e22550a1) sB tr ap fn)&&(fn.all (fun a=>an.contains a)))&&(checkNodeS lQ n8 n9 ly 32 34 11 fo))&&(aN.all (fun a=>ap.contains a))))&&((((chkTr (unpackSw 0x35a1d431c6107a219600448a45e2d839b21541d297) 60129775160 rl ai cJ)&&(chkTr (unpackSw 0x2d97478df1415d344d25c1da29d21b) sG sG ah b7))&&(checkNodeS nQ tw tx lB nj 9312354 8 j6))&&(checkNodeS nQ tw tx lB 32 32 8 j7))))&&(((((((checkNodeS EG 302059712 151037440 lA 32 32 6 j8)&&(chkTr (unpackSw 0x10671e28c5988a4412) 721599168 EG INP_ALL j9))&&(checkNodeS nQ tw tx lB pv uJ 8 ka))&&(chkTr (unpackSw 0x4443013c63823434055dc49955e51a4db59d2ca2088e2820) p5 qF al bX))&&((((chkTr (unpackSw w2) uo p5 al cV)&&(cV.all (fun a=>al.contains a)))&&(checkNodeS nQ tw tx lB 32 31 8 df))&&(chkTr (unpackSw v5) uD rD INP_ALL dB)))&&((((checkNodeS nQ tw tx lB lK vL 8 kb)&&(oL.all (fun r=>[mm,nv,lJ].contains r)))&&(chkTr (unpackSw mS) v6 nQ INP_ALL kc))&&(chkTr (unpackSw pD) 29444126400 v6 INP_ALL kd)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Lb:X 53687296000 an 4:=U _ (G (G (G pn))) (Z (H (G (G pn))) Bb)
lemma Lc:X s5 an 4:=U _ (F (G (G pn))) (Z (G (I (G pb))) xm)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wU:X qK an 11:=O (I (G (G pn))) (E K6 (E xt (E xy (E K7 (E Dw (E K8 (E K9 (E La (E Lb (E xm (E Lc J))))))))))) (expandR qK 3223015443 55847428132 lF qO 8 (Rt qK 3223015443 jW an lF qO 0x269a69249218a28a2 11) K5 (all_first Ar (Fn qK 3223015443 55847428132 lF qO 10) 32 K4 K3))
lemma RI:T lA aR 14 [63,rX,nv,mm,mu,lJ,l9,lU,lZ,lK]:=killP (G (H (G pn))) (Z (G (F (H pc))) wU)
lemma Lj:T nd ay 10 []:=N (H (H (G pn))) (E DC J) (by decide +kernel)
lemma Lh:T nd aq 10 mq:=N (F (H (G pn))) (E u5 J) (by decide +kernel)
lemma Lf:T nd aG 10 me:=N (I (H (G pn))) (E BY J) (by decide +kernel)
lemma Ld:T nd aw 10 mi:=N (G (F (G pn))) (E Dx J) (by decide +kernel)
lemma Le:T nd ae 10 lR:=N (H (F (G pn))) (E uM (E wQ (E Dy (E Al J)))) (by decide +kernel)
lemma Lg:T nd ae 10 mi:=B lU (F (G (F pc))) Ld (rootFree_reqMono (F (F (G pn))) Le)
lemma Li:T nd ae 10 me:=B l9 (G (H (F pc))) Lf (rootFree_reqMono (I (F (G pn))) Lg)
lemma Lk:T nd ae 10 mq:=B lZ (F (H (F pc))) Lh (rootFree_reqMono (G (G (F pm))) Li)
lemma Ll:T nd ae 10 []:=B lJ (G (I (H pk))) Lj Lk
lemma Lw:X nd ae 10:=subRefuteFrom_of_rootFree Ll
lemma Lp:T o1 ae 8 []:=N (G (I (G pn))) (E (Y 4087 wC) (E (Y 4087 xE) (E Ad (E wD J)))) (by decide +kernel)
lemma ve:X rF INP_ALL 5:=U _ (H (I (G pn))) (Y 2261 wF)
lemma Ln:T o1 al 8 nR:=N (F (I (G pn))) (E (Y 4094 uv) (E (Y 4094 ve) (E w7 J))) (by decide +kernel)
lemma DD:X A0 INP_ALL 5:=U _ (I (I (G pn))) (Y 469 ve)
lemma Lm:X 664694784 INP_ALL 6:=U _ (G (G (H pn))) (Y 1500 B1)
lemma Lo:T o1 INP_ALL 8 [63,mV]:=N (H (G (H pn))) (E wF (E uv (E ve (E DD (E wC (E xB (E xE (E Lm J)))))))) (by decide +kernel)
lemma Lq:T o1 INP_ALL 8 nR:=B 63 (F (G (F pe))) Ln Lo
lemma Lr:T o1 INP_ALL 8 []:=B mV (H (H (F pe))) Lp Lq
lemma DE:X o1 INP_ALL 8:=subRefuteFrom_of_rootFree Lr
lemma Lx:X qb ae 8:=U _ (F (G (H pn))) (Z (I (G (H pn))) Al)
lemma Ly:X 20406153235 INP_ALL 6:=U _ (G (H (H pn))) (Y 967 xP)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma RJ:T lA ae 14 nP:=N (H (H (H pn))) (E uQ (E Ap (E Lw (E (Y 4087 z8) (E (Y 4087 x9) (E Aq (E wQ (E xY (E uO (E (Y 4087 DE) (E (Y 4087 wH) (E (Y 4087 wG) (E (Y 4087 ya) (E Dl (E Lx (E Ds (E Aj (E (Y 4087 uy) (E (Y 4087 z7) (E (Y 4087 Ly) J)))))))))))))))))))) (expandR lA mX mY lw 0x820820820820820820820820820820 11 (Rq lA mX j4 ae nP lw 0x820820820820820820820820820820 0x9e79e38e59659659669a78a28a38e4 14) Lv (all_first wV (Fn lA mX mY lw 0x820820820820820820820820820820 13) 7 Lu (all_next wV (Fn lA mX mY lw 0x820820820820820820820820820820 13) 7 2 Lt Ls)))
lemma As:X lY aF 10:=U _ (F (H (H pn))) (Z (I (H (H pn))) zQ)
lemma DF:X lY aW 10:=U _ (G (F (H pn))) (Z (H (F (H pn))) As)
lemma RK:T lA aW 14 [63,rX,mV,mm,mu,lJ,mx,lU,lZ,lK]:=killP (F (F (H pn))) DF
lemma Lz:X pH cU 10:=U _ (I (F (H pn))) (Z (F (I (F pj))) z9)
lemma RL:T lA cU 14 [63,rX,mV,mm,mu,lJ,mx,l9,lU,lZ]:=killP (G (I (H pn))) Lz
lemma RM:T lA aA 14 [63,rX,mV,mm,mu,lJ,mx,l9,lZ,lK]:=killP (H (I (H pn))) Bm
lemma RN:T lA aB 14 [63,rX,mV,mm,mu,lJ,mx,l9,lU,lK]:=killP (F (I (H pn))) (Z (G (F (F o9))) vc)
lemma LA:X pJ aC 7:=U _ (I (I (H pn))) (Z (I (H (G o6))) wm)
lemma LB:X nC aC 7:=U _ (G (G (F pn))) (Z (I (G (F o7))) uc)
lemma LC:X mI aC 11:=O (H (G (F pn))) (E (Z (G (F (I pb))) xW) (E LA (E (Z (F (G (F pn))) xS) (E (Z (F (G (F pn))) Ab) (E LB J))))) (by decide +kernel)
lemma RO:T lA aC 14 [63,rX,mV,mm,mu,mx,l9,lU,lZ,lK]:=killP (I (G (F pn))) LC
lemma RP:T lA bp 14 [63,rX,mV,mm,mu,lJ,l9,lU,lZ,lK]:=killP (G (H (F pn))) (Z (H (H (F pn))) wU)
lemma Mr:X tU ad 8:=U _ (F (H (F pn))) (Z (H (G (F pd))) zv)
lemma DN:X 224694 ad 8:=U _ (I (H (F pn))) (Z (I (G (H pk))) xW)
lemma At:X sB ap 8:=U _ (G (F (F pn))) (Z (H (F (F pn))) C2)
lemma LS:T lQ aN 11 []:=N (F (F (F pn))) (E (Z (I (F (F pn))) At) J) (by decide +kernel)
lemma LP:X 60129775160 ai 7:=U _ (G (I (F pn))) (Z (F (H (F pg))) xL)
lemma DG:X sG ah 4:=U _ (H (I (F pn))) (Z (F (F (H o7))) yr)
lemma LK:T nQ ah 8 []:=N (F (I (F pn))) (E (Y 4031 CV) (E (Y 4031 wL) (E xR (E DG J)))) (by decide +kernel)
lemma LI:T nQ ad 8 mq:=N (I (I (F pn))) (E yE J) (by decide +kernel)
lemma LD:X EG INP_ALL 6:=O (G (G (I pn))) (E wE J) (by decide +kernel)
lemma wW:X 721599168 INP_ALL 6:=U _ (H (G (I pn))) (Y 1750 LD)
lemma LG:T nQ af 8 sS:=N (F (G (I pn))) (E wr (E (Y 4079 wW) J)) (by decide +kernel)
lemma Au:X p5 al 8:=U _ (I (G (I pn))) (Z (I (G (H pk))) xW)
lemma yb:X uo al 8:=U _ (G (H (I pn))) (Z (H (H (I pn))) Au)
lemma LE:T nQ al 8 oL:=N (F (H (I pn))) (E yb J) (by decide +kernel)
lemma yc:X uD INP_ALL 5:=U _ (I (H (I pn))) (Y 2701 xe)
lemma LF:T nQ INP_ALL 8 sZ:=N (G (F (I pn))) (E wt (E yc (E wF (E xF (E wL (E wW J)))))) (by decide +kernel)
lemma LH:T nQ INP_ALL 8 oL:=B 63 (F (G (F pe))) LE LF
lemma LJ:T nQ INP_ALL 8 sS:=B mm (I (G (F pe))) LG (rootFree_reqMono (H (F (I pn))) LH)
lemma LL:T nQ INP_ALL 8 mq:=B nv (G (G (F pe))) LI LJ
lemma LM:T nQ INP_ALL 8 []:=B lJ (I (G (H ph))) LK LL
lemma uT:X nQ INP_ALL 8:=subRefuteFrom_of_rootFree LM
lemma Av:X v6 INP_ALL 8:=U _ (F (F (I pn))) (Y 2775 uT)
lemma yd:X 29444126400 INP_ALL 8:=U _ (I (F (I pn))) (Y 2806 Av)
abbrev AA:List St:=(Rq lQ n8 ks INP_ALL mF ly 0x820820820820820820820820 0x9659659659249228a28a28a2 11).flatMap (kidsL lQ ly 0x820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L2:(Rq lQ n8 ks INP_ALL mF ly 0x820820820820820820820820 0x9659659659249228a28a28a2 11).all (fun s=>!isGoalW n8 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L1:(AA.take 18).all (Fn lQ n8 n9 ly 0x820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L0:(AA.drop 18).all (Fn lQ n8 n9 ly 0x820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma po:((((((((((chkTr (unpackSw 0x49701d62318b30579159411a72028840288e04e64e36051609c6a220a3848105d61627502ca45c8c40d06d03e2) oy ro ai fp)&&(fp.all (fun a=>ar.contains a)))&&(checkNodeS v7 11039473792 17314129408 lA 0 0 6 []))&&(chkTr (unpackSw 0xc76cb5493cc8480411c76454c33467c110d28c71158f41288601918c61249b31e79e09b68f39881815e464) 241338 v7 INP_ALL ke))&&((((chkTr (unpackSw 0x5f0930c710d1591e22162902dc3193643983dc41245e49f4e05205625a45da61f6616a06e27217607e3824) 44711451200 241338 INP_ALL kf)&&(chkTr (unpackSw 0x2121cf24e2d129018d0a40610e016312201f8117d284f8d088e78d38e3503d14515184d85585d769e65e6de75d) 45097331328 ou INP_ALL dK))&&(checkNodeS lQ n8 n9 ly pL 0x259219658a28e3 11 kg))&&(ai.all (fun a=>a==mu||aN.contains a))))&&((((chkTr (unpackSw rT) m8 nJ az cW)&&(cW.all (fun a=>aD.contains a)))&&(checkNodeS lQ n8 n9 ly 32 33 11 fq))&&(chkTr (unpackSw vG) sB r8 aj bg)))&&((((chkTr (unpackSw ov) uo sB aj bg)&&(bg.all (fun a=>aj.contains a)))&&(checkNodeS lQ n8 n9 ly pv 2210 11 kh))&&(chkTr (unpackSw 0x7928587de80c88660e6d468870249050a58401108b387) pF pF an de)))&&(((((((de.all (fun a=>af.contains a))&&(chkTr (unpackSw 0x3dc4d33597df0411c764d41d45e39b) pF pF ah cX))&&(cX.all (fun a=>an.contains a)))&&(chkTr (unpackSw 0x25355f0c18476d93cd2975a319f49f1d44e02d85e4215521) oZ pC ah a6))&&((((checkNodeS lQ n8 n9 ly oJ 0x9a49249228a1 11 kk)&&(chkTr (unpackSw 0x7c884a88b08680c22439269e518787) mH q6 ag fr))&&(fr.all (fun a=>ag.contains a)))&&(checkNodeS EH 839385299 29625376 lB pv pv 7 kl)))&&((((chkTr (unpackSw 0x3104c858b50948a5cc54761c1e02a32211a22e425f0047a2) v8 EH INP_ALL km)&&(chkTr (unpackSw 0x7a018849400275268f6d060e71164d) 61203521145 v8 INP_ALL kn))&&(checkNodeS lQ n8 n9 ly lK 38177229089 11 ko))&&(chkTr (unpackSw 0x68271474860e6e008611814c0120e40482182972d71912631d451748f5613924123df8248a4) mH os an bk)))&&((((checkNodeS lQ n8 n9 ly pv uJ 11 kp)&&(checkNodeS lQ n8 n9 ly 32 34 11 df))&&(chkTr (unpackSw 0x5d7de1db35c4d90d185224f54d88628358108682422439269e51f00678c1a431261e4a48d8) oy mL ad bZ))&&(checkNodeS lQ n8 n9 ly 32 33 11 kq))))&&(((((((chkTr (unpackSw 0x51820c08639269e824) oy mL INP_ALL eM)&&(chkTr (unpackSw 0x8e15004f0110d210d81a8dc7db79d85e8995085ca4c948b54c587) v9 pM INP_ALL c9))&&(chkTr (unpackSw q1) wc v9 INP_ALL kr))&&(chkTr (unpackSw 0x2e419f2622211e02a316401f0e20a1060123) q8 pJ INP_ALL cE))&&((((chkTr (unpackSw 0x1631240e206001f0a175d4515d72cb) q9 nC INP_ALL fl)&&(checkNodeS lQ n8 n9 ly 0x820820820820820820820820 0x9659659659249228a28a28a2 11 ks))&&(mF.all (fun r=>[nv,63,mm,mu,lJ,mx,lU,lZ,lK].contains r)))&&(md.all (fun r=>[mm,63,mu,lJ,mx,lU,lZ,lK].contains r))))&&((((mN.all (fun r=>[mx,lJ,lU,lZ,lK].contains r))&&(chkTr (unpackSw 0x45f3223e43a03614235d949c55e51a4db59d74760a6cc68864970b2e21a425f2211e02a31620240df0a0061123) r9 oq ap a3))&&(chkTr (unpackSw 0x8d280e78f7cd89085108200210420818828a75268d60e64f7116d0410514494596) wd r9 ad fs))&&(fs.all (fun a=>ap.contains a))))&&((((chkTr (unpackSw 0x4123d28a48641d42151932982572d60540950131160d815771e6de) pZ wd ad ft)&&(ft.all (fun a=>ad.contains a)))&&(checkNodeS lA mX mY lw ms 2859954489701 14 kt))&&(chkTr (unpackSw 0x51459325c21a2991db2de19d0d008e10d04f15201182089f) lY lY aS cS))))&&(((((((chkKill lY 10 14 aS)&&(checkNodeS sp 1410420753 21496070148 tu 32 32 9 cQ))&&(chkTr (unpackSw 0x35340738d3014593df4d858c5194865de5646597096816037416e11cc2071852c52630410860e07e481f7a4) sX sp az fu))&&(fu.all (fun a=>aq.contains a)))&&((((chkTr (unpackSw v5) pH nJ az cW)&&(chkTr (unpackSw l8) su sv az fv))&&(fv.all (fun a=>aq.contains a)))&&(chkTr (unpackSw l8) qv qv aj dg)))&&((((dg.all (fun a=>ae.contains a))&&(chkTr (unpackSw 0x21d2d71d118526375564f6036e14543023e04865640df) 224694 qs aj a4))&&(chkTr (unpackSw 0x58c70940810788b28a51e39a09980921c4541538cc2d604d7c81d00df84a787) os qW ak bU))&&(chkTr (unpackSw 0x8495470c86ca24c3cb79b49901a60c19e31d8d55cc1544578a159b1207092954217c34da64834380f509689) 50163878784 wc INP_ALL ku)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma LQ:X oy ai 9:=U _ (G (G (G po))) (Z (H (G (G po))) CN)
lemma LN:X v7 INP_ALL 6:=O (F (G (G po))) J (by decide +kernel)
lemma LO:X 241338 INP_ALL 6:=U _ (I (G (G po))) (Y 1718 LN)
lemma DH:X 44711451200 INP_ALL 6:=U _ (G (H (G po))) (Y 3719 LO)
lemma LR:X 45097331328 INP_ALL 5:=U _ (H (H (G po))) (Y 1827 yT)
lemma LT:T lQ ai 11 [mu]:=N (F (H (G po))) (E Ct (E LP (E (Y 3583 uT) (E (Y 3583 yd) (E (Y 3583 wt) (E (Y 3583 yc) (E LQ (E (Y 3583 DH) (E (Y 3583 LR) J))))))))) (by decide +kernel)
lemma Mm:T lQ ai 11 []:=B mu (I (H (G po))) LS LT
lemma DI:X m8 az 9:=U _ (G (F (G po))) (Z (H (F (G po))) x8)
lemma LU:T lQ az 11 mn:=N (F (F (G po))) (E DI J) (by decide +kernel)
lemma Aw:X sB aj 8:=U _ (I (F (G po))) (Z (H (H (H pa))) y1)
lemma Ax:X uo aj 8:=U _ (G (I (G po))) (Z (H (I (G po))) Aw)
lemma LV:T lQ aj 11 A3:=N (F (I (G po))) (E Aw (E Ax J)) (by decide +kernel)
lemma Mk:T lQ aj 11 mn:=B rX (I (G (G pl))) LU LV
lemma Ay:X pF an 9:=U _ (I (I (G po))) (Z (G (G (H po))) CX)
lemma DJ:X pF ah 9:=U _ (H (G (H po))) (Z (F (G (H po))) Ay)
lemma LW:X oZ ah 6:=U _ (I (G (H po))) (Z (I (F (G pa))) wx)
lemma Mi:T lQ ah 11 lS:=N (G (H (H po))) (E DJ (E (Y 4031 Av) (E (Y 4031 yd) (E xQ (E xR (E (Y 4031 CL) (E LW (E DG J)))))))) (by decide +kernel)
lemma DL:X mH ag 8:=U _ (H (H (H po))) (Z (F (H (H po))) zP)
lemma DK:X EH INP_ALL 7:=O (I (H (H po))) (E zz (E C5 J)) (by decide +kernel)
lemma Az:X v8 INP_ALL 7:=U _ (G (F (H po))) (Y 3291 DK)
lemma LX:X 61203521145 INP_ALL 7:=U _ (H (F (H po))) (Y 3763 Az)
lemma Mg:T lQ ag 11 lI:=N (F (F (H po))) (E y5 (E u9 (E u0 (E DL (E (Y 3071 LX) (E (Y 3071 Az) J)))))) (by decide +kernel)
lemma LY:X mH an 9:=U _ (I (F (H po))) (Z (F (I (G pk))) uS)
lemma Me:T lQ an 11 lP:=N (G (I (H po))) (E Ay (E LY J)) (by decide +kernel)
lemma Mc:T lQ ap 11 mN:=N (F (F (F pn))) (E At J) (by decide +kernel)
lemma Ma:T lQ al 11 m2:=N (H (I (H po))) (E yb J) (by decide +kernel)
lemma L8:T lQ af 11 m0:=N (F (F (G po))) (E CW J) (by decide +kernel)
lemma LZ:X oy ad 9:=U _ (F (I (H po))) (Z (F (G (G pd))) zo)
lemma L6:T lQ ad 11 md:=N (I (I (H po))) (E LZ J) (by decide +kernel)
lemma L3:X oy INP_ALL 8:=U _ (G (G (F po))) (Y 1973 zL)
lemma DM:X v9 INP_ALL 6:=U _ (H (G (F po))) (Y 2397 xB)
lemma ye:X wc INP_ALL 6:=U _ (F (G (F po))) (Y 1703 DM)
lemma L4:X q8 INP_ALL 5:=U _ (I (G (F po))) (Y 2262 xF)
lemma L5:X q9 INP_ALL 5:=U _ (G (H (F po))) (Y 2261 wF)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L7:T lQ INP_ALL 11 mF:=N (H (H (F po))) (E wT (E L3 (E xT (E wS (E uT (E Av (E yd (E DH (E DM (E ye (E Ah (E yF (E L4 (E L5 (E wE (E yM J)))))))))))))))) (expandR lQ n8 n9 ly 0x820820820820820820820820 8 (Rq lQ n8 ks INP_ALL mF ly 0x820820820820820820820820 0x9659659659249228a28a28a2 11) L2 (all_first AA (Fn lQ n8 n9 ly 0x820820820820820820820820 10) 18 L1 L0))
lemma L9:T lQ INP_ALL 11 md:=B nv (G (G (F pe))) L6 (rootFree_reqMono (F (H (F po))) L7)
lemma Mb:T lQ INP_ALL 11 m0:=B mm (I (G (F pe))) L8 (rootFree_reqMono (I (H (F po))) L9)
lemma Md:T lQ INP_ALL 11 m2:=B 63 (F (G (F pe))) Ma Mb
lemma Mf:T lQ INP_ALL 11 mN:=B mu (H (G (G pf))) Mc Md
lemma Mh:T lQ INP_ALL 11 lP:=B mx (G (F (G pf))) Me (rootFree_reqMono (G (F (F po))) Mf)
lemma Mj:T lQ INP_ALL 11 lI:=B lZ (I (H (G pf))) Mg (rootFree_reqMono (H (I (H pl))) Mh)
lemma Ml:T lQ INP_ALL 11 lS:=B lJ (I (G (H ph))) Mi Mj
lemma Mn:T lQ INP_ALL 11 mn:=B lK (F (F (F ph))) Mk (rootFree_reqMono (H (F (F pj))) Ml)
lemma Mo:T lQ INP_ALL 11 []:=B lU (H (H (G pf))) Mm Mn
lemma wX:X lQ INP_ALL 11:=subRefuteFrom_of_rootFree Mo
lemma Mp:X r9 ap 6:=U _ (H (F (F po))) (Z (H (F (F o7))) wk)
lemma Mq:X wd ad 6:=U _ (F (F (F po))) (Z (I (F (F po))) Mp)
lemma Mt:X pZ ad 6:=U _ (G (I (F po))) (Z (H (I (F po))) Mq)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma RQ:T lA ad 14 nN:=N (F (I (F po))) (E Mr (E DN (E Cr (E wB (E (Y 4091 wX) (E Mt (E uL J))))))) (by decide +kernel)
lemma Mu:X lY aS 10:=U _ (I (I (F po))) (Z (I (H (H pn))) zQ)
lemma RR:T lA aS 14 [63,nv,mV,mm,mu,lJ,mx,lU,lZ,lK]:=killP (G (G (I po))) Mu
lemma Mv:X sp aq 9:=O (H (G (I po))) (E uN J) (by decide +kernel)
lemma DO:X sX az 9:=U _ (F (G (I po))) (Z (I (G (I po))) Mv)
lemma MN:X pH az 9:=U _ (G (H (I po))) (Z (H (F (G po))) x8)
lemma MO:X su az 9:=U _ (H (H (I po))) (Z (F (H (I po))) DA)
lemma MP:X qv aj 11:=U _ (I (H (I po))) (Z (G (F (I po))) DB)
lemma AC:X 224694 aj 7:=U _ (H (F (I po))) (Z (G (H (I o9))) uO)
lemma DP:X os ak 8:=U _ (F (F (I po))) (Z (I (H (H pf))) wI)
lemma MQ:X 50163878784 INP_ALL 6:=U _ (I (F (I po))) (Y 1651 ye)
abbrev uU:List St:=(Rq lA mX kv az od lw sq 0x9e79659a68a4924924 14).flatMap (kidsL lA lw sq 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MM:(Rq lA mX kv az od lw sq 0x9e79659a68a4924924 14).all (fun s=>!isGoalW mX s.ws)=true:=by decide +kernel
abbrev uV:List St:=(uU.take 1).flatMap (kidsL lA lw sq 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ME:(uU.take 1).all (fun s=>!isGoalW mX s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MD:(uV.take 2).all (Fn lA mX mY lw sq 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MC:((uV.drop 2).take 3).all (Fn lA mX mY lw sq 12)=true:=by decide +kernel
abbrev wY:List St:=((uV.drop 5).take 1).flatMap (kidsL lA lw sq 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mz:((uV.drop 5).take 1).all (fun s=>!isGoalW mX s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma My:(wY.take 2).all (Fn lA mX mY lw sq 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mx:((wY.drop 2).take 5).all (Fn lA mX mY lw sq 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mw:(wY.drop 7).all (Fn lA mX mY lw sq 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MB:((uV.drop 5).take 1).all (Fn lA mX mY lw sq 12)=true:=(expandR lA mX mY lw sq 9 ((uV.drop 5).take 1) Mz (all_first wY (Fn lA mX mY lw sq 11) 2 My (all_next wY (Fn lA mX mY lw sq 11) 2 5 Mx Mw)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MA:(uV.drop 6).all (Fn lA mX mY lw sq 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ML:(uU.take 1).all (Fn lA mX mY lw sq 13)=true:=(expandR lA mX mY lw sq 10 (uU.take 1) ME (all_first uV (Fn lA mX mY lw sq 12) 2 MD (all_next uV (Fn lA mX mY lw sq 12) 2 3 MC (all_next uV (Fn lA mX mY lw sq 12) 5 1 MB MA))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MK:((uU.drop 1).take 3).all (Fn lA mX mY lw sq 13)=true:=by decide +kernel
abbrev AB:List St:=((uU.drop 4).take 1).flatMap (kidsL lA lw sq 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MH:((uU.drop 4).take 1).all (fun s=>!isGoalW mX s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MG:(AB.take 2).all (Fn lA mX mY lw sq 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MF:(AB.drop 2).all (Fn lA mX mY lw sq 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MJ:((uU.drop 4).take 1).all (Fn lA mX mY lw sq 13)=true:=(expandR lA mX mY lw sq 10 ((uU.drop 4).take 1) MH (all_first AB (Fn lA mX mY lw sq 12) 2 MG MF))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MI:(uU.drop 5).all (Fn lA mX mY lw sq 13)=true:=by decide +kernel
abbrev AD:List St:=(Rq ml rN kz ak lD l5 ms 2513186461793 10).flatMap (kidsL ml l5 ms 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M0:(Rq ml rN kz ak lD l5 ms 2513186461793 10).all (fun s=>!isGoalW rN s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MZ:(AD.take 29).all (Fn ml rN rO l5 ms 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma MY:(AD.drop 29).all (Fn ml rN rO l5 ms 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pp:((((((((((chkTr (unpackSw 0x29121d2d11d718526370f74f6556036e140e3954573543023e05d44865641200a11630640040e28a48e07a2) 771754926 pM INP_ALL c9)&&(checkNodeS lA mX mY lw sq 0x9e79659a68a4924924 14 kv))&&(az.all (fun a=>aj.contains a)))&&(az.all (fun a=>ak.contains a)))&&((((chkTr (unpackSw 0x600e212488628c41271e5980a10067a418c31261e498164) qY oO aw co)&&(chkTr (unpackSw rQ) rI qY aO bl))&&(bl.all (fun a=>aw.contains a)))&&(checkNodeS ml rN rO l5 32 33 10 cY)))&&((((chkTr (unpackSw 0x89c12241059628a70481909f38d51320768185e0e43d255824c6c67810197da05a) rI qB aS bL)&&(checkNodeS mv qu p9 lB 32 32 9 cY))&&(checkNodeS ml rN rO l5 32 32 10 eU))&&(chkTr (unpackSw rQ) sN qr INP_ALL da)))&&((((chkTr (unpackSw 0x48800960b30c78a59a11b41e89c0553587d63868048d0) ql rG ak bQ)&&(chkTr (unpackSw 0x28c2071c771268d75164f60e6d038e34d5985134d31060810418a481f7df) 145600 ql ak cZ))&&(cZ.all (fun a=>ak.contains a)))&&(checkNodeS oh ym t7 lV 32 35 8 kw)))&&(((((((aF.all (fun a=>ak.contains a))&&(chkTr (unpackSw 0x544da66011841228c59e72488615e5e401349961f0d655c6e209551b6a1) uD oN aj cf))&&(checkNodeS oh ym t7 lV 32 33 8 kx))&&(checkNodeS oh ym t7 lV nj 8796323 8 ky))&&((((ak.all (fun a=>a==lK||az.contains a))&&(ak.all (fun a=>a==lJ||aF.contains a)))&&(chkTr (unpackSw oM) qh oh ak c2))&&(c2.all (fun a=>ak.contains a))))&&((((chkTr (unpackSw 0x28c71e4125981068a4) uk ql ak cZ)&&(chkTr (unpackSw 0x54a50958b4c75c848c1cc2c704114134d44d6597597df8df) 845 q5 ak aM))&&(checkNodeS ml rN rO l5 ms 2513186461793 10 kz))&&(ak.all (fun a=>a==l9||aS.contains a))))&&((((ak.all (fun a=>a==lU||aO.contains a))&&(chkTr (unpackSw mS) 49085340480 ml ak cO))&&(cO.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x2031c22442c52861810a10600e216312401f8157d48568d789879345175d) qD qY aO bl))))&&(((((((chkTr (unpackSw 0x2211e02622e42a319f8157d48568d8897793) uH qY aO bl)&&(checkNodeS lA mX mY lw lK 40325490916 14 kA))&&(aO.all (fun a=>ak.contains a)))&&(chkKill mt 12 14 aK))&&((((chkKill lY 10 14 aF)&&(chkTr (unpackSw 0x68f64d6d075271160e0411c74d37df) lY lY aU cT))&&(chkKill lY 10 14 aU))&&(chkTr (unpackSw 0xe02636e15643df05a1dd65b4de3597e111d70958c40701b18960348631b7a168f51215e752) 66572251070 qJ ak fw)))&&((((fw.all (fun a=>ag.contains a))&&(checkNodeS lC mQ mR lx pv uJ 10 kB))&&(checkNodeS lC mQ mR lx 32 32 10 kC))&&(checkNodeS lC mQ mR lx 32 33 10 cY)))&&((((chkTr (unpackSw 0x68860e6d472074250a4905a25c418f2a12c301212441f) os os an bk)&&(checkNodeS lC mQ mR lx 32 32 10 a1))&&(aU.all (fun a=>an.contains a)))&&(chkTr (unpackSw vN) EI qr INP_ALL da))))&&(((((((checkNodeS lC mQ mR lx oJ 0x965861861862 10 kD)&&(nx.all (fun r=>[lU,63,lJ,mx,l9,lK].contains r)))&&(m1.all (fun r=>[lJ,63,mx,l9,lK].contains r)))&&(ak.all (fun a=>a==mx||aU.contains a)))&&((((nM.all (fun r=>[mx,63,l9,lK].contains r))&&(o3.all (fun r=>[l9,63,lK].contains r)))&&(rR.all (fun r=>[lK,63].contains r)))&&(aE.all (fun a=>af.contains a))))&&((((checkNodeS lC mQ mR lx 32 33 10 dh)&&(chkTr (unpackSw 0x15a1140e000808e7186e460c69289678a8104153095cc59354a4c8487509287) uK p3 ai cs))&&(chkTr (unpackSw 0x4994da51b55c59d5de) p5 uK ai fx))&&(fx.all (fun a=>ai.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma MR:X 771754926 INP_ALL 6:=U _ (G (G (G pp))) (Y 2397 xB)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma RS:T lA az 14 od:=N (H (G (G pp))) (E DO (E DI (E (Z (F (G (G pp))) BC) (E MN (E MO (E (Z (F (G (G pp))) MP) (E (Z (F (G (G pp))) Af) (E (Z (F (G (G pp))) AC) (E (Y 2045 Dc) (E (Z (I (G (G pp))) DP) (E (Y 2045 MQ) (E (Y 2045 MR) J)))))))))))) (expandR lA mX mY lw sq 11 (Rq lA mX kv az od lw sq 0x9e79659a68a4924924 14) MM (all_first uU (Fn lA mX mY lw sq 13) 1 ML (all_next uU (Fn lA mX mY lw sq 13) 1 3 MK (all_next uU (Fn lA mX mY lw sq 13) 4 1 MJ MI))))
lemma yf:X qY aw 8:=U _ (G (H (G pp))) (Z (G (I (G o9))) yQ)
lemma DQ:X rI aO 8:=U _ (H (H (G pp))) (Z (F (H (G pp))) yf)
lemma M8:T ml aO 10 []:=N (I (H (G pp))) (E DQ J) (by decide +kernel)
lemma M6:T ml az 10 mn:=rootFree_of_subRefuteFrom _ (Z (F (G (G pp))) Dp)
lemma M4:T ml aF 10 lS:=rootFree_of_subRefuteFrom _ (Z (I (F (F pa))) Am)
lemma DR:X rI aS 8:=U _ (G (F (G pp))) (Z (H (I (F pa))) y4)
lemma MS:X mv aS 9:=O (H (F (G pp))) (E DR J) (by decide +kernel)
lemma M1:T ml aS 10 lI:=N (F (F (G pp))) (E MS J) (by decide +kernel)
lemma AE:X sN INP_ALL 8:=U _ (I (F (G pp))) (Y 2973 zC)
lemma DS:X ql ak 4:=U _ (G (I (G pp))) (Z (I (G (F pb))) y9)
lemma DT:X 145600 ak 4:=U _ (H (I (G pp))) (Z (F (I (G pp))) DS)
lemma MV:T oh aF 8 []:=N (I (I (G pp))) (E (Z (G (G (H pp))) DT) J) (by decide +kernel)
lemma DU:X uD aj 6:=U _ (H (G (H pp))) (Z (H (F (H o8))) u0)
lemma MT:T oh az 8 mq:=N (F (G (H pp))) (E (Z (F (G (G pp))) DU) J) (by decide +kernel)
lemma MU:T oh ak 8 m4:=N (I (G (H pp))) (E DT (E (Y 4093 yc) (E (Y 4093 zU) (E (Y 4093 Dk) J)))) (by decide +kernel)
lemma MW:T oh ak 8 mq:=B lK (G (H (H pp))) MT (rootFree_reqMono (I (F (F ph))) MU)
lemma MX:T oh ak 8 []:=B lJ (H (H (H pp))) MV MW
lemma DV:X oh ak 8:=subRefuteFrom_of_rootFree MX
lemma AF:X qh ak 8:=U _ (F (H (H pp))) (Z (I (H (H pp))) DV)
lemma DW:X uk ak 4:=U _ (G (F (H pp))) (Z (F (I (G pp))) DS)
lemma DX:X 845 ak 4:=U _ (H (F (H pp))) (Z (G (F (G o7))) ub)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M3:T ml ak 10 lD:=N (F (F (H pp))) (E (Y 4093 AE) (E AF (E (Y 4093 wK) (E DW (E DX (E (Y 4093 yG) (E (Y 4093 wt) J))))))) (expandR ml rN rO l5 ms 7 (Rq ml rN kz ak lD l5 ms 2513186461793 10) M0 (all_first AD (Fn ml rN rO l5 ms 9) 29 MZ MY))
lemma M5:T ml ak 10 lI:=B l9 (I (F (H pp))) M1 (rootFree_reqMono (G (F (F pj))) M3)
lemma M7:T ml ak 10 lS:=B lJ (H (H (H pp))) M4 M5
lemma M9:T ml ak 10 mn:=B lK (G (H (H pp))) M6 (rootFree_reqMono (H (F (F pj))) M7)
lemma Na:T ml ak 10 []:=B lU (G (I (H pp))) M8 M9
lemma AG:X ml ak 10:=subRefuteFrom_of_rootFree Na
lemma DY:X 49085340480 ak 10:=U _ (H (I (H pp))) (Z (F (I (H pp))) AG)
lemma Nb:X qD aO 8:=U _ (I (I (H pp))) (Z (F (H (G pp))) yf)
lemma Nc:X uH aO 8:=U _ (G (G (F pp))) (Z (F (H (G pp))) yf)
lemma RT:T lA aO 14 oc:=N (H (G (F pp))) (E (Z (F (G (F pp))) Ag) (E (Z (F (G (F pp))) DY) (E (Y 3581 wX) (E Nb (E (Z (F (G (F pp))) AG) (E Nc J)))))) (by decide +kernel)
lemma RU:T lA aK 14 [63,nv,mV,mm,mu,lJ,mx,l9,lU,lK]:=killP (I (G (F pp))) (Z (H (H (F pb))) vc)
lemma RV:T lA aF 14 [63,nv,mV,mm,mu,mx,l9,lU,lZ,lK]:=killP (G (H (F pp))) As
lemma Nd:X lY aU 10:=U _ (H (H (F pp))) (Z (H (F (H pn))) As)
lemma RW:T lA aU 14 [63,nv,mV,mm,mu,lJ,l9,lU,lZ,lK]:=killP (F (H (F pp))) Nd
lemma Of:X 66572251070 ak 10:=U _ (I (H (F pp))) (Z (G (F (F pp))) Dd)
lemma NY:T lC al 10 []:=N (H (F (F pp))) (E yb (E Au J)) (by decide +kernel)
lemma Nn:T lC az 10 [63]:=N (F (F (F pp))) (E DO J) (by decide +kernel)
lemma Nl:T lC aS 10 rR:=N (I (F (F pp))) (E DR J) (by decide +kernel)
lemma AH:X os an 9:=U _ (G (I (F pp))) (Z (F (I (G pk))) uS)
lemma Nj:T lC aU 10 o3:=N (H (I (F pp))) (E (Z (F (I (F pp))) AH) J) (by decide +kernel)
lemma Nh:T lC aF 10 nM:=N (H (I (F pp))) (E (Z (I (F (F pa))) wR) J) (by decide +kernel)
lemma Nf:T lC aO 10 m1:=N (I (F (F pp))) (E DQ J) (by decide +kernel)
lemma yg:X EI INP_ALL 8:=U _ (I (I (F pp))) (Y 2973 zC)
lemma Ng:T lC ak 10 nx:=N (G (G (I pp))) (E (Y 4093 ud) (E (Y 4093 CC) (E (Y 4093 uT) (E (Y 4093 yg) (E (Y 4093 zI) (E DP (E DX (E DW J)))))))) (by decide +kernel)
lemma Ni:T lC ak 10 m1:=B lU (G (I (H pp))) Nf (rootFree_reqMono (H (G (I pp))) Ng)
lemma Nk:T lC ak 10 nM:=B lJ (H (H (H pp))) Nh (rootFree_reqMono (F (G (I pp))) Ni)
lemma Nm:T lC ak 10 o3:=B mx (I (G (I pp))) Nj (rootFree_reqMono (G (H (I pp))) Nk)
lemma No:T lC ak 10 rR:=B l9 (I (F (H pp))) Nl (rootFree_reqMono (H (H (I pp))) Nm)
lemma NW:T lC ak 10 [63]:=B lK (G (H (H pp))) Nn (rootFree_reqMono (F (H (I pp))) No)
lemma Nw:T lC aE 10 ty:=N (H (I (F pp))) (E (Z (I (H (I pp))) uS) J) (by decide +kernel)
lemma Nu:T lC au 10 qL:=N (H (I (F pp))) (E (Z (I (I (F pf))) uS) J) (by decide +kernel)
lemma Ns:T lC aT 10 oH:=N (G (F (I pp))) (E (Z (H (H (I pf))) u8) J) (by decide +kernel)
lemma Np:X uK ai 7:=U _ (H (F (I pp))) (Z (F (H (I o9))) yW)
lemma yh:X p5 ai 7:=U _ (F (F (I pp))) (Z (I (F (I pp))) Np)
abbrev tW:List St:=(Rq lA mX kI ak nI lw 0x20820820820820820820820820820820820820820820 0x28a28a69a699e79e68e59659659659669e28e38e3924 14).flatMap (kidsL lA lw 0x20820820820820820820820820820820820820820820 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oe:(Rq lA mX kI ak nI lw 0x20820820820820820820820820820820820820820820 0x28a28a69a699e79e68e59659659659669e28e38e3924 14).all (fun s=>!isGoalW mX s.ws)=true:=by decide +kernel
abbrev AI:List St:=(tW.take 1).flatMap (kidsL lA lw 0x20820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma N3:(tW.take 1).all (fun s=>!isGoalW mX s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma N2:(AI.take 7).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma N1:(AI.drop 7).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Od:(tW.take 1).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820 13)=true:=(expandR lA mX mY lw 0x20820820820820820820820820820820820820820820 10 (tW.take 1) N3 (all_first AI (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820 12) 7 N2 N1))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oc:((tW.drop 1).take 2).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820 13)=true:=by decide +kernel
abbrev AJ:List St:=((tW.drop 3).take 1).flatMap (kidsL lA lw 0x20820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma N6:((tW.drop 3).take 1).all (fun s=>!isGoalW mX s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma N5:(AJ.take 10).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma N4:(AJ.drop 10).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ob:((tW.drop 3).take 1).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820 13)=true:=(expandR lA mX mY lw 0x20820820820820820820820820820820820820820820 10 ((tW.drop 3).take 1) N6 (all_first AJ (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820 12) 10 N5 N4))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oa:((tW.drop 4).take 7).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma N9:((tW.drop 11).take 1).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma N8:((tW.drop 12).take 1).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma N7:(tW.drop 13).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ps:((((((((((checkNodeS lC mQ mR lx nj 9058403 10 kE)&&(nY.all (fun r=>[lU,63,rX,lJ,mx,l9].contains r)))&&(nn.all (fun r=>[l9,63,rX,lJ,mx].contains r)))&&(oH.all (fun r=>[mx,63,rX,lJ].contains r)))&&((((qL.all (fun r=>[lJ,63,rX].contains r))&&(checkNodeS lC mQ mR lx nj 9058403 10 kF))&&(chkTr (unpackSw 0x4f64d7d24d11d014344f7418c35c52c401b79b49d19c10941071c88458b28a0e13cf6db843561243095809) os pF ad cX))&&(nh.all (fun r=>[lU,63,rX,mm,lJ,mx,l9].contains r))))&&((((mT.all (fun r=>[l9,63,rX,mm,lJ,mx].contains r))&&(np.all (fun r=>[lJ,63,rX,mm,mx].contains r)))&&(ad.all (fun a=>a==mx||bp.contains a)))&&(oI.all (fun r=>[mx,63,rX,mm].contains r))))&&((((checkNodeS lC mQ mR lx 32 33 10 df)&&(checkNodeS lC mQ mR lx nj 9054306 10 kG))&&(checkNodeS lC mQ mR lx o2 0x8619249228618a3 10 kH))&&(mO.all (fun r=>[lU,63,rX,nv,mm,lJ,mx,l9,lK].contains r))))&&(((((((mr.all (fun r=>[lJ,63,rX,nv,mm,mx,l9,lK].contains r))&&(mG.all (fun r=>[mx,63,rX,nv,mm,l9,lK].contains r)))&&(mZ.all (fun r=>[l9,63,rX,nv,mm,lK].contains r)))&&(nF.all (fun r=>[lK,63,rX,nv,mm].contains r)))&&((((o4.all (fun r=>[nv,63,rX,mm].contains r))&&(nL.all (fun r=>[mm,63,rX].contains r)))&&(ty.all (fun r=>[rX,63].contains r)))&&(chkTr (unpackSw 0x4515d775d2cb16301f0e20a1060124) 33806219200 lC INP_ALL fy)))&&((((chkTr (unpackSw tg) oA qh ak fz)&&(fz.all (fun a=>ak.contains a)))&&(chkTr (unpackSw mS) we oh ak c2))&&(chkTr (unpackSw pD) qb we ak fA)))&&((((fA.all (fun a=>ak.contains a))&&(chkTr (unpackSw 0x4483073ca38934c40b5cc48754a5094c858b75a2c81428e0) 570566784 qm ak bG))&&(chkTr (unpackSw 0x54b50958a4c75c848c1cc2c70c50411413d134d44d6dd6597598637df8df) 1365 q5 ak aM))&&(chkTr (unpackSw 0x54b50958a4c85cc4870c53d16dd863) 1430 q5 ak aM))))&&(((((((checkNodeS lA mX mY lw 0x20820820820820820820820820820820820820820820 0x28a28a69a699e79e68e59659659659669e28e38e3924 14 kI)&&(chkTr (unpackSw 0x38d4504e05a351f4a15e25646427056816037446c62072ca) EJ tL c3 fB))&&(fB.all (fun a=>aE.contains a)))&&(chkKill EJ 10 14 c3))&&((((chkKill my 10 14 aI)&&(chkTr (unpackSw 0x8dc81d85e79b8997da2d62172581952931d45134971500910d200f10d04e69961d38d311) oS m8 aN bW))&&(chkTr (unpackSw 0x8c68037c2885781844) my oS aY fC))&&(fC.all (fun a=>aN.contains a))))&&((((chkKill my 10 14 aY)&&(chkKill mt 12 14 aJ))&&(chkTr (unpackSw 0xdc6d011d71118849401a7a060e3021c94d505b7e164f34315e752) lY lY c4 fD))&&(fD.all (fun a=>aW.contains a))))&&((((chkKill lY 10 14 c4)&&(chkKill qK 11 14 bh))&&(bh.all (fun a=>an.contains a)))&&(chkTr (unpackSw 0x6816036c670574464251355820724c38d3d281f864) up qV al bj))))&&(((((((chkTr (unpackSw v4) uK p5 al cV)&&(chkTr (unpackSw 0x64860b74c7076ca6897a3005497311) qx tv al fE))&&(fE.all (fun a=>al.contains a)))&&(checkNodeS lA mX mY lw qO 0x299e7924925965965 14 kJ))&&((((chkTr (unpackSw 0x34d41938130745f3d34d959d50548b5e355d64b71c68460a7621c72022e00411041617df8a2) oz my aV bB)&&(chkKill oz 10 14 aV))&&(chkKill oS 10 14 aZ))&&(chkKill oS 10 14 aN)))&&((((chkKill mt 12 14 ax)&&(chkTr (unpackSw 0x40839431a4603c24e058c51849e5e454670769e75f6c120c2e32450601230a401f1610e48e2) sC mH a7 cb))&&(chkKill sC 10 14 a7))&&(chkKill qK 11 14 aX)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Nq:T lC aH 10 nn:=N (G (G (G ps))) (E (Z (F (F (I pf))) wr) (E (Y 3567 yg) (E (Y 3567 wW) (E (Z (I (F (I pf))) yh) J)))) (by decide +kernel)
lemma Nr:T lC af 10 nY:=N (H (I (F pp))) (E uS J) (by decide +kernel)
lemma Nt:T lC af 10 nn:=B lU (G (H (G pg))) Nq (rootFree_reqMono (H (G (G ps))) Nr)
lemma Nv:T lC af 10 oH:=B l9 (F (H (G pg))) Ns (rootFree_reqMono (F (G (G ps))) Nt)
lemma Nx:T lC af 10 qL:=B mx (G (F (H pg))) Nu (rootFree_reqMono (I (G (G ps))) Nv)
lemma NU:T lC af 10 ty:=B lJ (I (G (G pg))) Nw (rootFree_reqMono (G (H (G ps))) Nx)
lemma NF:T lC bp 10 nL:=N (H (I (F pp))) (E (Z (H (H (F pn))) AH) J) (by decide +kernel)
lemma ND:T lC aC 10 oI:=N (H (I (F pp))) (E (Z (F (G (F pn))) wR) J) (by decide +kernel)
lemma NB:T lC aW 10 np:=N (G (F (I pp))) (E (Z (I (F (F pb))) u8) J) (by decide +kernel)
lemma Nz:T lC aA 10 mT:=N (H (H (G ps))) (E (Z (H (H (G o8))) Bs) (E (Y 3579 AE) (E (Y 3579 wW) (E (Z (G (H (G o8))) yh) J)))) (by decide +kernel)
lemma Ny:X os ad 9:=U _ (F (H (G ps))) (Z (F (G (H po))) Ay)
lemma NA:T lC ad 10 nh:=N (H (I (F pp))) (E Ny J) (by decide +kernel)
lemma NC:T lC ad 10 mT:=B lU (H (H (G pc))) Nz (rootFree_reqMono (I (H (G ps))) NA)
lemma NE:T lC ad 10 np:=B l9 (I (H (G pc))) NB (rootFree_reqMono (G (F (G ps))) NC)
lemma NG:T lC ad 10 oI:=B lJ (G (H (G pc))) ND (rootFree_reqMono (H (F (G ps))) NE)
lemma NS:T lC ad 10 nL:=B mx (F (F (G ps))) NF (rootFree_reqMono (I (F (G ps))) NG)
lemma NQ:T lC aj 10 o4:=N (G (I (G ps))) (E Ax J) (by decide +kernel)
lemma NO:T lC ar 10 nF:=N (G (F (I pp))) (E u8 J) (by decide +kernel)
lemma NL:T lC an 10 mZ:=N (H (I (F pp))) (E AH J) (by decide +kernel)
lemma NJ:T lC ah 10 mG:=N (H (I (F pp))) (E wR J) (by decide +kernel)
lemma NH:T lC ai 10 mr:=N (H (I (G ps))) (E (Y 3583 wz) (E (Y 3583 uT) (E (Y 3583 ud) (E yh J)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma NI:T lC INP_ALL 10 mO:=N (F (I (G ps))) (E wW (E wz (E uT (E zI (E ud (E xF (E ve (E Dg (E yg (E AE J)))))))))) (by decide +kernel)
lemma NK:T lC INP_ALL 10 mr:=B lU (H (H (G pf))) NH (rootFree_reqMono (I (I (G ps))) NI)
lemma NN:T lC INP_ALL 10 mG:=B lJ (I (G (H ph))) NJ (rootFree_reqMono (G (G (H ps))) NK)
lemma NP:T lC INP_ALL 10 mZ:=B mx (G (F (G pf))) NL (rootFree_reqMono (H (G (H ps))) NN)
lemma NR:T lC INP_ALL 10 nF:=B l9 (F (H (G pf))) NO (rootFree_reqMono (F (G (H ps))) NP)
lemma NT:T lC INP_ALL 10 o4:=B lK (F (F (F ph))) NQ (rootFree_reqMono (I (G (H ps))) NR)
lemma NV:T lC INP_ALL 10 nL:=B nv (G (G (F pe))) NS (rootFree_reqMono (G (H (H ps))) NT)
lemma NX:T lC INP_ALL 10 ty:=B mm (I (G (F pe))) NU (rootFree_reqMono (H (H (H ps))) NV)
lemma NZ:T lC INP_ALL 10 [63]:=B rX (I (F (H pl))) NW (rootFree_reqMono (F (H (H ps))) NX)
lemma N0:T lC INP_ALL 10 []:=B 63 (F (G (F pe))) NY NZ
lemma wZ:X lC INP_ALL 10:=subRefuteFrom_of_rootFree N0
lemma D0:X 33806219200 INP_ALL 10:=U _ (I (H (H ps))) (Y 3031 wZ)
lemma Og:X oA ak 8:=U _ (G (F (H ps))) (Z (H (F (H ps))) AF)
lemma DZ:X we ak 8:=U _ (F (F (H ps))) (Z (I (H (H pp))) DV)
lemma Oh:X qb ak 8:=U _ (I (F (H ps))) (Z (G (I (H ps))) DZ)
lemma Oi:X 570566784 ak 4:=U _ (H (I (H ps))) (Z (F (F (I o6))) yP)
lemma Oj:X 1365 ak 4:=U _ (F (I (H ps))) (Z (G (F (G o7))) ub)
lemma Ok:X 1430 ak 4:=U _ (I (I (H ps))) (Z (G (F (G o7))) ub)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma RX:T lA ak 14 nI:=N (G (G (F ps))) (E xo (E Ag (E Of (E (Y 4093 wZ) (E (Y 4093 D0) (E DY (E (Y 4093 wX) (E u2 (E (Y 4093 zl) (E (Y 4093 Cb) (E (Y 4093 wT) (E (Y 4093 wS) (E AF (E (Y 4093 xH) (E Og (E Oh (E DZ (E AG (E (Y 4093 Az) (E (Y 4093 zZ) (E (Y 4093 wL) (E (Y 4093 ye) (E Oi (E xp (E Oj (E Ok (E (Y 4093 xi) (E (Y 4093 yG) (E (Y 4093 yc) J))))))))))))))))))))))))))))) (expandR lA mX mY lw 0x20820820820820820820820820820820820820820820 11 (Rq lA mX kI ak nI lw 0x20820820820820820820820820820820820820820820 0x28a28a69a699e79e68e59659659659669e28e38e3924 14) Oe (all_first tW (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820 13) 1 Od (all_next tW (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820 13) 1 2 Oc (all_next tW (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820 13) 3 1 Ob (all_next tW (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820 13) 4 7 Oa (all_next tW (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820 13) 11 1 N9 (all_next tW (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820 13) 12 1 N8 N7)))))))
lemma Ol:X EJ c3 10:=U _ (H (G (F ps))) (Z (F (G (F ps))) Cm)
lemma RY:T lA c3 14 [rX,nv,mV,mm,mu,lJ,mx,lU,lZ,lK]:=killP (I (G (F ps))) Ol
lemma RZ:T lA aI 14 [rX,nv,mV,mm,mu,lJ,mx,l9,lU,lZ]:=killP (G (H (F ps))) w9
lemma D1:X oS aN 10:=U _ (H (H (F ps))) (Z (F (I (F pj))) z9)
lemma Om:X my aY 10:=U _ (F (H (F ps))) (Z (I (H (F ps))) D1)
lemma R0:T lA aY 14 [rX,nv,mV,mm,mu,lJ,mx,l9,lZ,lK]:=killP (G (F (F ps))) Om
lemma R1:T lA aJ 14 [rX,nv,mV,mm,mu,lJ,mx,l9,lU,lK]:=killP (H (F (F ps))) (Z (F (G (I pa))) vc)
lemma On:X lY c4 10:=U _ (F (F (F ps))) (Z (I (F (F ps))) DF)
lemma R2:T lA c4 14 [rX,nv,mV,mm,mu,mx,l9,lU,lZ,lK]:=killP (G (I (F ps))) On
lemma R3:T lA bh 14 [rX,nv,mV,mm,mu,lJ,l9,lU,lZ,lK]:=killP (H (I (F ps))) (Z (F (I (F ps))) wU)
lemma Oo:X up al 8:=U _ (I (I (F ps))) (Z (H (G (H pc))) xr)
lemma Op:X uK al 8:=U _ (G (G (I ps))) (Z (H (H (I pn))) Au)
lemma Oq:X qx al 9:=U _ (H (G (I ps))) (Z (F (G (I ps))) z5)
lemma R4:T lA al 14 nG:=N (I (G (I ps))) (E yb (E Oo (E Op (E zw (E xw (E xM (E Oq (E z5 (E w8 (E A7 (E B8 J))))))))))) (by decide +kernel)
lemma Os:X oz aV 10:=U _ (G (H (I ps))) (Z (I (F (I o8))) w9)
lemma R5:T lA aV 14 [63,rX,nv,mV,mm,lJ,mx,lU,lZ,lK]:=killP (H (H (I ps))) Os
lemma R6:T lA aZ 14 [63,rX,nv,mV,mm,lJ,mx,l9,lU,lZ]:=killP (F (H (I ps))) Cw
lemma R7:T lA aN 14 [63,rX,nv,mV,mm,lJ,mx,l9,lZ,lK]:=killP (I (H (I ps))) D1
lemma R8:T lA ax 14 [63,rX,nv,mV,mm,lJ,mx,l9,lU,lK]:=killP (G (F (I ps))) (Z (F (G (G pa))) vc)
lemma Ot:X sC a7 10:=U _ (H (F (I ps))) (Z (G (F (I o7))) yy)
lemma R9:T lA a7 14 [63,rX,nv,mV,mm,mx,l9,lU,lZ,lK]:=killP (F (F (I ps))) Ot
lemma Sa:T lA aX 14 [63,rX,nv,mV,mm,lJ,l9,lU,lZ,lK]:=killP (I (F (I ps))) (Z (H (G (H pd))) wU)
abbrev AL:List St:=(Rq lW oV k9 INP_ALL mC lN pL 0x259658e28a2861 11).flatMap (kidsL lW lN pL 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pa:(Rq lW oV k9 INP_ALL mC lN pL 0x259658e28a2861 11).all (fun s=>!isGoalW oV s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O9:(AL.take 24).all (Fn lW oV oB lN pL 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O8:(AL.drop 24).all (Fn lW oV oB lN pL 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pt:((((((((((chkTr (unpackSw 0x4c858b5094875cc54a0601230a101f1640e2) rb qr ap cn)&&(chkTr (unpackSw 0x64d60e7527116d068f1c77df0414d3) tV rb ap fF))&&(fF.all (fun a=>ap.contains a)))&&(checkNodeS wf 1785882 14721060 0xffffffffffffff nq 596789408 9 kK))&&((((chkTr (unpackSw 0x4c858b5094875cc54a64870b68960774c6ca) 257982 wf ad c5)&&(c5.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x38d4123d25014835865455c44c220728c24c1040c681f8a486469971e6de) 162279 s8 ad fG))&&(fG.all (fun a=>ad.contains a))))&&((((chkTr (unpackSw 0x5264d7d14d01cf7418c55c42c379d49c19b5a22a1255) t5 pU ad br)&&(chkTr (unpackSw 0x38d5014835855445c64c22031812852442c61c208181f699) 28679 s9 ad bJ))&&(chkTr (unpackSw 0x38d4c858b5074895cc54a64870b68960774c6ca20708181f) 79040 s3 ad a2))&&(checkNodeS 228855 217555 11300 0x3ffffffffffff ms 2513169422432 9 kL)))&&((((checkNodeS tY 217563 44580 0x1fffffffffffffffffff pv pv 10 kM)&&(chkTr (unpackSw 0x35940738145f3d34da5885024995e055a65e70c68661f7646e01cc2052e32630461610e18e2) 22906492245 tY ah fH))&&(fH.all (fun a=>ad.contains a)))&&(checkNodeS lW oV oB lN 32 32 11 kN)))&&(((((((checkNodeS mU rW rs l3 32 34 10 kO)&&(chkTr (unpackSw 0x2081cb2870a00630e216411f02180e7d18508d288d78f3943573d645841331569a65d719) A4 sW aB bN))&&(checkNodeS mU rW rs l3 32 34 10 fI))&&(checkNodeS mU rW rs l3 32 33 10 cQ))&&((((chkTr (unpackSw 0x21a1c22602d428218e0990410df15310e00d81c7df8d689f79039b3593dc45541a31b51d4d955c5d759b49a69e719) py qY ax bl)&&(chkTr (unpackSw 0x1cb2870a10630e216411f0207df89f3953573d64584133144d359365d719) A4 sW aJ bN))&&(checkNodeS mU rW rs l3 nj 8792162 10 kP))&&(nA.all (fun r=>[mu,nv,mV,mm].contains r))))&&((((oY.all (fun r=>[mV,nv,mm].contains r))&&(checkNodeS lW oV oB lN pv 2081 11 kQ))&&(chkTr (unpackSw 0x34340939b31b4553e14c558b51d4895cb5636427086826037456e01c628c2051862640411060df7df8a481f) 22906406229 wf ar c5))&&(chkTr (unpackSw 0x38930941b3e145534350a4a159c5625e24c420729925f2e11c109901b11d0e315c05d89e8647dc71a) 357913941 228855 ar fJ)))&&((((fJ.all (fun a=>ad.contains a))&&(checkNodeS lW oV oB lN pv uJ 11 kR))&&(checkNodeS lW oV oB lN pv 2146 11 kS))&&(chkTr (unpackSw 0x56251f5a44e05e34a120728c0e20a112306016401f38d4126e269f724660763621) 24702186967 mI ap bY))))&&(((((((checkNodeS lW oV oB lN 32 32 11 kT)&&(checkNodeS lW oV oB lN 32 34 11 eY))&&(checkNodeS tz 370758099 21242884 nf 32 32 10 fK))&&(checkNodeS lW oV oB lN 32 32 11 kU))&&((((checkNodeS lW oV oB lN 32 34 11 kV)&&(chkTr (unpackSw 0x2cb5d78e314545175d) 25088062912 vZ ae fL))&&(fL.all (fun a=>ae.contains a)))&&(checkNodeS lW oV oB lN 32 32 11 kW)))&&((((checkNodeS lW oV oB lN 32 34 11 c8)&&(checkNodeS uq 604131649 16779300 qX 32 32 7 kX))&&(checkNodeS ng sR th nf pv uJ 9 kY))&&(checkNodeS ng sR th nf 32 31 9 fK)))&&((((checkNodeS ng sR th nf 32 32 9 kZ)&&(checkNodeS ng sR th nf 32 31 9 k0))&&(checkNodeS ng sR th nf 32 33 9 k3))&&(chkTr (unpackSw 0x38d5136427056816037466c420781f) uh pK INP_ALL a4))))&&(((((((chkTr (unpackSw 0x6d054a64d0414c73591d37df7525cc68f50971158b) uq Eo INP_ALL k4)&&(checkNodeS ng sR th nf oJ 0x8a28a38e38e3 9 k5))&&(oo.all (fun r=>[lK,rX,nv,mm,lZ].contains r)))&&(nZ.all (fun r=>[nv,rX,mm,lZ].contains r)))&&((((oT.all (fun r=>[lZ,rX,mm].contains r))&&(chkTr (unpackSw 0x88a10740858c70981c09939a51e0df3e0564302486454) tz ng INP_ALL dg))&&(chkTr (unpackSw 0x38d4e05a351f4a15e45626427056816037466c4207) 25082033623 tz INP_ALL k6))&&(chkTr (unpackSw mS) wg o1 INP_ALL di)))&&((((chkTr (unpackSw 0x5d74518e314575d2cb) rq wg INP_ALL k7)&&(chkTr (unpackSw 0x30f7951894a160301b8977057d46428566c48d8746) 24702185495 rq INP_ALL k8))&&(checkNodeS lW oV oB lN pL 0x259658e28a2861 11 k9))&&(mC.all (fun r=>[nv,63,rX,mV,mm,mu,lJ,mx,l9,lZ].contains r))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma D2:X rb ap 9:=U _ (G (G (G pt))) (Z (G (H (G o9))) BA)
lemma Px:X tV ap 9:=U _ (H (G (G pt))) (Z (F (G (G pt))) D2)
lemma D3:X wf ad 9:=O (I (G (G pt))) (E zv (E xd (E Bc (E zg (E (Y 4091 yO) J))))) (by decide +kernel)
lemma Oy:X 257982 ad 9:=U _ (G (H (G pt))) (Z (H (H (G pt))) D3)
lemma Ou:X 162279 ad 7:=U _ (F (H (G pt))) (Z (I (H (G pt))) BK)
lemma Ov:X t5 ad 4:=U _ (G (F (G pt))) (Z (H (H (H o7))) yp)
lemma Ow:X 28679 ad 4:=U _ (H (F (G pt))) (Z (H (I (H pa))) xk)
lemma Ox:X 79040 ad 4:=U _ (F (F (G pt))) (Z (F (G (G o7))) uL)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AK:X 228855 ad 9:=O (I (F (G pt))) (E DN (E Ou (E CQ (E Ov (E Ow (E Bt (E Ox J))))))) (by decide +kernel)
lemma Oz:X tY ad 10:=O (G (I (G pt))) (E Oy (E AK J)) (by decide +kernel)
lemma OA:X 22906492245 ah 10:=U _ (H (I (G pt))) (Z (F (I (G pt))) Oz)
lemma Pu:T lW ah 11 []:=N (I (I (G pt))) (E OA J) (by decide +kernel)
lemma OM:T mU aL 10 []:=N (G (G (H pt))) (E Ch J) (by decide +kernel)
lemma OB:X A4 aB 7:=U _ (H (G (H pt))) (Z (I (G (G pb))) y6)
lemma OK:T mU aB 10 qQ:=N (F (G (H pt))) (E OB J) (by decide +kernel)
lemma OI:T mU aq 10 nW:=N (I (G (H pt))) (E uN J) (by decide +kernel)
lemma OC:X py ax 8:=U _ (G (H (H pt))) (Z (F (H (G pp))) yf)
lemma OG:T mU ax 10 oY:=N (I (G (H pt))) (E OC J) (by decide +kernel)
lemma OD:X A4 aJ 7:=U _ (H (H (H pt))) (Z (I (G (G pb))) y6)
lemma OE:T mU aJ 10 nA:=N (F (G (H pt))) (E OD J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma OF:T mU ag 10 rU:=N (F (H (H pt))) (E (Y 3071 uR) (E zP (E xV (E wI J)))) (by decide +kernel)
lemma OH:T mU ag 10 nA:=B 63 (F (I (H pf))) OE OF
lemma OJ:T mU ag 10 oY:=B mu (I (I (H pf))) OG (rootFree_reqMono (I (H (H pt))) OH)
lemma OL:T mU ag 10 nW:=B mV (G (F (G pl))) OI (rootFree_reqMono (G (F (H pt))) OJ)
lemma ON:T mU ag 10 qQ:=B nv (H (G (F pf))) OK OL
lemma OO:T mU ag 10 []:=B mm (F (F (H pf))) OM ON
lemma OP:X mU ag 10:=subRefuteFrom_of_rootFree OO
lemma Ps:T lW ag 11 mq:=N (H (F (H pt))) (E Ck (E OP J)) (by decide +kernel)
lemma D4:X 22906406229 ar 9:=U _ (F (F (H pt))) (Z (H (H (G pt))) D3)
lemma OQ:X 357913941 ar 9:=U _ (I (F (H pt))) (Z (G (I (H pt))) AK)
lemma Pq:T lW ar 11 me:=N (H (I (H pt))) (E D4 (E OQ J)) (by decide +kernel)
lemma Po:T lW an 11 mi:=N (F (I (H pt))) (E xt (E y8 J)) (by decide +kernel)
lemma OR:X 24702186967 ap 10:=U _ (I (I (H pt))) (Z (F (I (H pk))) xX)
lemma Pm:T lW ap 11 m6:=N (G (G (F pt))) (E OR J) (by decide +kernel)
lemma Pk:T lW al 11 nD:=N (H (G (F pt))) (E xw J) (by decide +kernel)
lemma OS:X tz ak 10:=O (F (G (F pt))) (E xo J) (by decide +kernel)
lemma Ph:T lW ak 11 nr:=N (I (G (F pt))) (E OS J) (by decide +kernel)
lemma Pf:T lW af 11 mA:=N (G (H (F pt))) (E xx J) (by decide +kernel)
lemma OT:X 25088062912 ae 10:=U _ (H (H (F pt))) (Z (F (H (F pt))) Aj)
lemma Pd:T lW ae 11 mj:=N (I (H (F pt))) (E OT J) (by decide +kernel)
lemma Pb:T lW ad 11 mb:=N (G (F (F pt))) (E Cc J) (by decide +kernel)
lemma OU:X uq af 7:=O (H (F (F pt))) (E uZ J) (by decide +kernel)
lemma O4:T ng af 9 []:=N (F (F (F pt))) (E OU (E xA J)) (by decide +kernel)
lemma O2:T ng ak 9 qQ:=N (I (F (F pt))) (E xo J) (by decide +kernel)
lemma O0:T ng ag 9 ox:=N (G (I (F pt))) (E DL J) (by decide +kernel)
lemma OY:T ng ad 9 oT:=N (H (I (F pt))) (E AK J) (by decide +kernel)
lemma OW:T ng aj 9 nZ:=N (F (I (F pt))) (E AC J) (by decide +kernel)
lemma D5:X uh INP_ALL 5:=U _ (I (I (F pt))) (Y 1238 wE)
lemma OV:X uq INP_ALL 6:=U _ (G (G (I pt))) (Y 2461 xE)
lemma OX:T ng INP_ALL 9 oo:=N (H (G (I pt))) (E ve (E wE (E Ah (E yM (E D5 (E OV (E B2 (E z3 J)))))))) (by decide +kernel)
lemma OZ:T ng INP_ALL 9 nZ:=B lK (F (F (F ph))) OW (rootFree_reqMono (F (G (I pt))) OX)
lemma O1:T ng INP_ALL 9 oT:=B nv (G (G (F pe))) OY (rootFree_reqMono (I (G (I pt))) OZ)
lemma O3:T ng INP_ALL 9 ox:=B lZ (I (H (G pf))) O0 (rootFree_reqMono (G (H (I pt))) O1)
lemma O5:T ng INP_ALL 9 qQ:=B rX (I (F (H pl))) O2 O3
lemma O6:T ng INP_ALL 9 []:=B mm (I (G (F pe))) O4 O5
lemma O7:X ng INP_ALL 9:=subRefuteFrom_of_rootFree O6
lemma D6:X tz INP_ALL 9:=U _ (H (H (I pt))) (Y 3543 O7)
lemma D9:X 25082033623 INP_ALL 9:=U _ (F (H (I pt))) (Y 1503 D6)
lemma D7:X wg INP_ALL 8:=U _ (I (H (I pt))) (Y 2525 DE)
lemma D8:X rq INP_ALL 8:=U _ (G (F (I pt))) (Y 2556 D7)
lemma yi:X 24702185495 INP_ALL 8:=U _ (H (F (I pt))) (Y 1532 D8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pc:T lW INP_ALL 11 mC:=N (F (F (I pt))) (E D6 (E D9 (E D8 (E yi (E CM (E uR (E wu (E ve (E zK J))))))))) (expandR lW oV oB lN pL 8 (Rq lW oV k9 INP_ALL mC lN pL 0x259658e28a2861 11) Pa (all_first AL (Fn lW oV oB lN pL 10) 24 O9 O8))
lemma Pe:T lW INP_ALL 11 mb:=B nv (G (G (F pe))) Pb (rootFree_reqMono (I (F (I pt))) Pc)
abbrev uW:List St:=(Rq lA mX li aj n1 lw 0x20820820820820820820820820820820820820 0x29a69a28a289e79e79e79e69a59659659238e2 14).flatMap (kidsL lA lw 0x20820820820820820820820820820820820820 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma P0:(Rq lA mX li aj n1 lw 0x20820820820820820820820820820820820820 0x29a69a28a289e79e79e79e69a59659659238e2 14).all (fun s=>!isGoalW mX s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PZ:(uW.take 3).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820 13)=true:=by decide +kernel
abbrev uX:List St:=((uW.drop 3).take 1).flatMap (kidsL lA lw 0x20820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PV:((uW.drop 3).take 1).all (fun s=>!isGoalW mX s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PU:(uX.take 1).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PT:((uX.drop 1).take 7).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820 12)=true:=by decide +kernel
abbrev AM:List St:=((uX.drop 8).take 1).flatMap (kidsL lA lw 0x20820820820820820820820820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PQ:((uX.drop 8).take 1).all (fun s=>!isGoalW mX s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PP:(AM.take 10).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PO:(AM.drop 10).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PS:((uX.drop 8).take 1).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820 12)=true:=(expandR lA mX mY lw 0x20820820820820820820820820820820820820 9 ((uX.drop 8).take 1) PQ (all_first AM (Fn lA mX mY lw 0x20820820820820820820820820820820820820 11) 10 PP PO))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PR:(uX.drop 9).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PY:((uW.drop 3).take 1).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820 13)=true:=(expandR lA mX mY lw 0x20820820820820820820820820820820820820 10 ((uW.drop 3).take 1) PV (all_first uX (Fn lA mX mY lw 0x20820820820820820820820820820820820820 12) 1 PU (all_next uX (Fn lA mX mY lw 0x20820820820820820820820820820820820820 12) 1 7 PT (all_next uX (Fn lA mX mY lw 0x20820820820820820820820820820820820820 12) 8 1 PS PR))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PX:((uW.drop 4).take 5).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PW:(uW.drop 9).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820 13)=true:=by decide +kernel
abbrev AN:List St:=(Rq lA mX lk ai nU lw qO 0x269e79e78a38e4924 14).flatMap (kidsL lA lw qO 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qc:(Rq lA mX lk ai nU lw qO 0x269e79e78a38e4924 14).all (fun s=>!isGoalW mX s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qb:(AN.take 11).all (Fn lA mX mY lw qO 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qa:(AN.drop 11).all (Fn lA mX mY lw qO 13)=true:=by decide +kernel
abbrev AO:List St:=(Rq lX oC ln ah mn ly ur 0x8a49268628a28a28a2924 11).flatMap (kidsL lX ly ur 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qi:(Rq lX oC ln ah mn ly ur 0x8a49268628a28a28a2924 11).all (fun s=>!isGoalW oC s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qh:(AO.take 45).all (Fn lX oC oD ly ur 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qg:(AO.drop 45).all (Fn lX oC oD ly ur 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pu:((((((((((mb.all (fun r=>[mV,63,rX,mm,mu,lJ,mx,l9,lZ].contains r))&&(mj.all (fun r=>[mm,63,rX,mu,lJ,mx,l9,lZ].contains r)))&&(mA.all (fun r=>[rX,63,mu,lJ,mx,l9,lZ].contains r)))&&(m6.all (fun r=>[mx,lJ,l9,lZ].contains r)))&&((((chkTr (unpackSw vB) ss r3 ap a8)&&(chkTr (unpackSw 0x5614e049f5225e45a30db05a01909c15e11d2493cf) 30541873152 px ap aQ))&&(checkNodeS lA mX mY lw qO 0x279e78a3924924925 14 la))&&(chkTr (unpackSw 0x59b71540f1038a12895de4da55c499) 16110120960 r8 ar bg)))&&((((chkTr (unpackSw 0x38965d04534b1d17e34d73073ca44c) up p5 ar cv)&&(chkTr (unpackSw 0x40839a3024543e058c51e4865647096036e11852630601230a10041640e27a2) pG mv ar bo))&&(chkTr (unpackSw 0x30f7951894a160301b41089628a5a270411c3507e21ca4d665c0448566c48d8746) qw pB ar ct))&&(checkNodeS lA mX mY lw oJ 0x9a7924925965 14 lc)))&&((((chkTr (unpackSw l8) 937390135 mI aj bY)&&(checkNodeS m3 sD sE lF 32 33 10 ld))&&(checkNodeS m3 sD sE lF qM 141539 10 le))&&(checkNodeS m3 sD sE lF 32 34 10 lf)))&&(((((((checkNodeS m3 sD sE lF 32 33 10 d6)&&(chkTr (unpackSw 0x31893154a160f79b0431c93614db6557cf39b51b6a10c524b3d75636d185d42359d4585e4764) 22554084672 2929344 INP_ALL lg))&&(checkNodeS m3 sD sE lF ms 2581905942691 10 lh))&&(pT.all (fun r=>[mV,rX,nv,mu].contains r)))&&((((pO.all (fun r=>[nv,rX,mu].contains r))&&(q3.all (fun r=>[mu,rX].contains r)))&&(chkTr (unpackSw 0x4127c28037818868448c528c59871e) 12516335 m3 aj db))&&(db.all (fun a=>ag.contains a))))&&((((chkTr (unpackSw 0x85255824c3e46de0c678d80e5142083a069a0828a459828c41271e1068d2) 45108338688 ot aj ce)&&(chkTr (unpackSw 0x71e10641228c8a4598) 47982840576 ra INP_ALL dJ))&&(chkTr (unpackSw 0x5e3466527e44d81cc15c4447508e25d62ca00431061c7a249618a11c4047108a259628a0d03dc09b39b) 704643114 t5 aj bO))&&(checkNodeS lA mX mY lw 0x20820820820820820820820820820820820820 0x29a69a28a289e79e79e79e69a59659659238e2 14 li)))&&((((checkNodeS rS 639258635 161783844 lF 32 32 10 fa)&&(checkNodeS rS 639258635 161783844 lF ms 2305936468131 10 lj))&&(ai.all (fun a=>a==mV||aw.contains a)))&&(chkTr (unpackSw mS) 51266908160 rS ai di))))&&(((((((di.all (fun a=>ai.contains a))&&(chkTr (unpackSw 0x1605c09012214a1981de2122a431535b4214d959f720) uC uC ai cg))&&(checkNodeS lA mX mY lw qO 0x269e79e78a38e4924 14 lk))&&(chkKill mt 12 14 ag))&&((((checkNodeS lX oC oD ly pv uJ 11 fM)&&(chkTr (unpackSw rK) wh tN ah bE))&&(chkTr (unpackSw 0x8495552613c36cf0db78730160139b68388b4057057c83426428cc446746) 31138514781 wh ah fN))&&(fN.all (fun a=>ah.contains a))))&&((((chkTr (unpackSw 0x4f3501d14d064d7d210940a58a70788c1614625e275f01b31c49c0d53d6395) lT EI INP_ALL ll)&&(chkTr (unpackSw 0x71e59828c0a101f0e2124163060412) oA qh ah fO))&&(fO.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x25c1da10129970759340d89f21b2de) 6125015 qW ah bU)))&&((((chkTr (unpackSw rP) qb oA ah fP)&&(fP.all (fun a=>ah.contains a)))&&(checkNodeS tT 11811754203 17186465280 lx qM 149538 9 lm))&&(checkNodeS lX oC oD ly ur 0x8a49268628a28a28a2924 11 ln))))&&(((((((checkNodeS lX oC oD ly pv 2210 11 lp)&&(checkNodeS lX oC oD ly 32 33 11 cF))&&(checkNodeS lX oC oD ly 32 34 11 ef))&&(checkNodeS lX oC oD ly 32 33 11 lq))&&((((checkNodeS lX oC oD ly 32 33 11 cM)&&(checkNodeS lX oC oD ly 32 34 11 lr))&&(checkNodeS lX oC oD ly sq 0x8a28a59659658a28e3 11 lt))&&(l6.all (fun r=>[l9,63,rX,nv,mV,mu,lJ,mx,lU,lZ].contains r))))&&((((mf.all (fun r=>[nv,63,rX,mV,mu,lJ,mx,lU,lZ].contains r))&&(mk.all (fun r=>[mV,63,rX,mu,lJ,mx,lU,lZ].contains r)))&&(mB.all (fun r=>[rX,63,mu,lJ,mx,lU,lZ].contains r)))&&(m7.all (fun r=>[mx,lJ,lU,lZ].contains r))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Pg:T lW INP_ALL 11 mj:=B mV (H (H (F pe))) Pd (rootFree_reqMono (G (G (G pu))) Pe)
lemma Pj:T lW INP_ALL 11 mA:=B mm (I (G (F pe))) Pf (rootFree_reqMono (H (G (G pu))) Pg)
lemma Pl:T lW INP_ALL 11 nr:=B rX (I (F (H pl))) Ph (rootFree_reqMono (F (G (G pu))) Pj)
lemma Pn:T lW INP_ALL 11 nD:=B 63 (F (G (F pe))) Pk Pl
lemma Pp:T lW INP_ALL 11 m6:=B mu (H (G (G pf))) Pm Pn
lemma Pr:T lW INP_ALL 11 mi:=B mx (G (F (G pf))) Po (rootFree_reqMono (I (G (G pu))) Pp)
lemma Pt:T lW INP_ALL 11 me:=B l9 (F (H (G pf))) Pq (rootFree_reqMono (I (F (G pn))) Pr)
lemma Pv:T lW INP_ALL 11 mq:=B lZ (I (H (G pf))) Ps (rootFree_reqMono (G (G (F pm))) Pt)
lemma Pw:T lW INP_ALL 11 []:=B lJ (I (G (H ph))) Pu Pv
lemma Ea:X lW INP_ALL 11:=subRefuteFrom_of_rootFree Pw
lemma Py:X ss ap 6:=U _ (G (H (G pu))) (Z (G (G (H o8))) w6)
lemma Pz:X 30541873152 ap 6:=U _ (H (H (G pu))) (Z (H (H (H o9))) uM)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sb:T lA ap 14 n0:=N (F (H (G pu))) (E At (E Px (E D2 (E yV (E De (E xz (E (Y 4063 xI) (E (Y 4063 Ea) (E Py (E Pz (E w6 J))))))))))) (by decide +kernel)
lemma Eb:X 16110120960 ar 8:=U _ (I (H (G pu))) (Z (H (H (H pa))) y1)
lemma PA:X up ar 8:=U _ (G (F (G pu))) (Z (I (H (H pa))) u8)
lemma PB:X pG ar 9:=U _ (H (F (G pu))) (Z (H (F (G pg))) zR)
lemma PC:X qw ar 6:=U _ (F (F (G pu))) (Z (I (H (G pa))) yX)
lemma Sc:T lA ar 14 nT:=N (I (F (G pu))) (E Eb (E PA (E u8 (E D4 (E PB (E xg (E PC (E (Y 3839 va) J)))))))) (by decide +kernel)
lemma P1:X 937390135 aj 10:=U _ (G (I (G pu))) (Z (F (I (H pk))) xX)
lemma PK:T m3 aK 10 []:=N (H (I (G pu))) (E BS J) (by decide +kernel)
lemma PI:T m3 ax 10 uG:=N (F (I (G pu))) (E (Z (H (G (G pa))) yU) (E (Z (F (G (G pa))) u0) (E (Z (F (G (G pa))) xV) J))) (by decide +kernel)
lemma PG:T m3 aB 10 q3:=N (I (I (G pu))) (E BE J) (by decide +kernel)
lemma PE:T m3 aq 10 pO:=N (G (G (H pu))) (E yR J) (by decide +kernel)
lemma PD:X 22554084672 INP_ALL 4:=U _ (H (G (H pu))) (Y 718 zU)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PF:T m3 ag 10 pT:=N (F (G (H pu))) (E Bf (E (Y 3071 zm) (E xV (E yZ (E y0 (E (Y 3071 wu) (E (Y 3071 PD) J))))))) (by decide +kernel)
lemma PH:T m3 ag 10 pO:=B mV (G (F (G pl))) PE (rootFree_reqMono (I (G (H pu))) PF)
lemma PJ:T m3 ag 10 q3:=B nv (H (G (F pf))) PG (rootFree_reqMono (G (H (H pu))) PH)
lemma PL:T m3 ag 10 uG:=B mu (I (I (H pf))) PI (rootFree_reqMono (H (H (H pu))) PJ)
lemma PM:T m3 ag 10 []:=B rX (G (I (H pf))) PK PL
lemma PN:X m3 ag 10:=subRefuteFrom_of_rootFree PM
lemma P2:X 12516335 aj 10:=U _ (F (H (H pu))) (Z (I (H (H pu))) PN)
lemma P3:X 45108338688 aj 6:=U _ (G (F (H pu))) (Z (H (H (H o8))) wo)
lemma P4:X 47982840576 INP_ALL 5:=U _ (H (F (H pu))) (Y 1842 xi)
lemma P5:X 704643114 aj 4:=U _ (F (F (H pu))) (Z (G (I (G pb))) xm)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sd:T lA aj 14 n1:=N (I (F (H pu))) (E (Y 2047 x9) (E P1 (E P2 (E xv (E (Y 2047 wN) (E (Y 2047 xO) (E (Y 2047 zX) (E Aw (E Ax (E Af (E AC (E (Y 2047 C7) (E (Y 2047 zZ) (E (Y 2047 CK) (E (Y 2047 B3) (E Ae (E DU (E P3 (E (Y 2047 P4) (E (Y 2047 uu) (E (Y 2047 u4) (E (Y 2047 zp) (E yD (E P5 (E Bl J))))))))))))))))))))))))) (expandR lA mX mY lw 0x20820820820820820820820820820820820820 11 (Rq lA mX li aj n1 lw 0x20820820820820820820820820820820820820 0x29a69a28a289e79e79e79e69a59659659238e2 14) P0 (all_first uW (Fn lA mX mY lw 0x20820820820820820820820820820820820820 13) 3 PZ (all_next uW (Fn lA mX mY lw 0x20820820820820820820820820820820820820 13) 3 1 PY (all_next uW (Fn lA mX mY lw 0x20820820820820820820820820820820820820 13) 4 5 PX PW))))
lemma P6:T rS aw 10 []:=N (G (I (H pu))) (E xU J) (by decide +kernel)
lemma P7:T rS ai 10 nR:=N (H (I (H pu))) (E vd (E yh (E (Y 3583 wv) (E (Y 3583 uz) (E (Y 3583 zx) (E (Y 3583 z4) (E Dt J))))))) (by decide +kernel)
lemma P8:T rS ai 10 []:=B mV (F (I (H pu))) P6 P7
lemma P9:X rS ai 10:=subRefuteFrom_of_rootFree P8
lemma Qd:X 51266908160 ai 10:=U _ (I (I (H pu))) (Z (G (G (F pu))) P9)
lemma Qe:X uC ai 6:=U _ (H (G (F pu))) (Z (I (I (H o8))) Bg)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Se:T lA ai 14 nU:=N (F (G (F pu))) (E C4 (E zt (E zu (E Qd (E (Y 3583 wZ) (E (Y 3583 wX) (E C0 (E Be (E Qe (E vd (E (Y 3583 va) J))))))))))) (expandR lA mX mY lw qO 11 (Rq lA mX lk ai nU lw qO 0x269e79e78a38e4924 14) Qc (all_first AN (Fn lA mX mY lw qO 13) 11 Qb Qa))
lemma Sf:T lA ag 14 [63,rX,nv,mV,mm,mu,lJ,mx,l9,lU,lK]:=killP (I (G (F pu))) vc
lemma QF:T lX ai 11 []:=N (G (H (F pu))) (E zt (E zu J)) (by decide +kernel)
lemma Ec:X wh ah 6:=U _ (H (H (F pu))) (Z (G (G (H ph))) xQ)
lemma Qj:X 31138514781 ah 6:=U _ (F (H (F pu))) (Z (I (H (F pu))) Ec)
lemma Qk:X lT INP_ALL 8:=U _ (G (F (F pu))) (Y 2967 yg)
lemma Ed:X oA ah 8:=U _ (H (F (F pu))) (Z (F (F (F pu))) Dr)
lemma Ql:X 6125015 ah 8:=U _ (I (F (F pu))) (Z (I (H (H pf))) wI)
lemma Qf:X qb ah 8:=U _ (G (I (F pu))) (Z (H (I (F pu))) Ed)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qm:X tT ah 9:=O (F (I (F pu))) (E xQ (E Qf (E wO J))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QD:T lX ah 11 mn:=N (I (I (F pu))) (E Qj (E Ec (E (Y 4031 xZ) (E (Y 4031 Qk) (E Ed (E (Y 4031 zH) (E (Y 4031 xH) (E CO (E Ql (E Qm (E wO (E (Y 4031 zY) (E (Y 4031 xP) (E (Y 4031 wG) J)))))))))))))) (expandR lX oC oD ly ur 8 (Rq lX oC ln ah mn ly ur 0x8a49268628a28a28a2924 11) Qi (all_first AO (Fn lX oC oD ly ur 10) 45 Qh Qg))
lemma QB:T lX ag 11 oK:=N (G (H (F pu))) (E zM (E xu J)) (by decide +kernel)
lemma Qz:T lX an 11 oa:=N (G (G (I pu))) (E BX (E xt J)) (by decide +kernel)
lemma Qx:T lX ap 11 m7:=N (H (G (I pu))) (E xz J) (by decide +kernel)
lemma Qv:T lX al 11 nE:=N (F (G (I pu))) (E zw J) (by decide +kernel)
lemma Qt:T lX ak 11 ns:=N (I (G (I pu))) (E Df J) (by decide +kernel)
lemma Qr:T lX ae 11 mB:=N (H (G (I pu))) (E uQ J) (by decide +kernel)
lemma Qp:T lX ad 11 mk:=N (G (H (I pu))) (E wB J) (by decide +kernel)
lemma Qn:T lX ar 11 mf:=N (H (H (I pu))) (E Eb J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qo:T lX INP_ALL 11 l6:=N (F (H (I pu))) (E zm (E vb (E xZ (E yi (E wu (E D5 (E Aa (E DD (E yK (E zH (E wG (E xH J)))))))))))) (by decide +kernel)
lemma Qq:T lX INP_ALL 11 mf:=B l9 (F (H (G pf))) Qn (rootFree_reqMono (I (H (I pu))) Qo)
lemma Qs:T lX INP_ALL 11 mk:=B nv (G (G (F pe))) Qp (rootFree_reqMono (G (F (I pu))) Qq)
lemma Qu:T lX INP_ALL 11 mB:=B mV (H (H (F pe))) Qr (rootFree_reqMono (H (F (I pu))) Qs)
lemma Qw:T lX INP_ALL 11 ns:=B rX (I (F (H pl))) Qt (rootFree_reqMono (F (F (I pu))) Qu)
lemma Qy:T lX INP_ALL 11 nE:=B 63 (F (G (F pe))) Qv Qw
lemma QA:T lX INP_ALL 11 m7:=B mu (H (G (G pf))) Qx Qy
lemma QC:T lX INP_ALL 11 oa:=B mx (G (F (G pf))) Qz (rootFree_reqMono (I (F (I pu))) QA)
abbrev AP:List St:=(Rq lA mX lu ah nV lw ur 0x9e79e79e5964924924922 14).flatMap (kidsL lA lw ur 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QK:(Rq lA mX lu ah nV lw ur 0x9e79e79e5964924924922 14).all (fun s=>!isGoalW mX s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QJ:(AP.take 8).all (Fn lA mX mY lw ur 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QI:(AP.drop 8).all (Fn lA mX mY lw ur 13)=true:=by decide +kernel
abbrev q4:List St:=(Rq lA mX lv INP_ALL nB lw 0x20820820820820820820820820820820820820820820820820820820820 0x279a69a69a69a69a69659659659659659659659649248e38e38e28a28a2 14).flatMap (kidsL lA lw 0x20820820820820820820820820820820820820820820820820820820820 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ru:(Rq lA mX lv INP_ALL nB lw 0x20820820820820820820820820820820820820820820820820820820820 0x279a69a69a69a69a69659659659659659659659649248e38e38e28a28a2 14).all (fun s=>!isGoalW mX s.ws)=true:=by decide +kernel
abbrev AQ:List St:=(q4.take 1).flatMap (kidsL lA lw 0x20820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QQ:(q4.take 1).all (fun s=>!isGoalW mX s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QP:(AQ.take 9).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QO:(AQ.drop 9).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rs:(q4.take 1).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 10 (q4.take 1) QQ (all_first AQ (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 12) 9 QP QO))
abbrev AR:List St:=((q4.drop 1).take 1).flatMap (kidsL lA lw 0x20820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QT:((q4.drop 1).take 1).all (fun s=>!isGoalW mX s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QS:(AR.take 9).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QR:(AR.drop 9).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rr:((q4.drop 1).take 1).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 10 ((q4.drop 1).take 1) QT (all_first AR (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 12) 9 QS QR))
abbrev AS:List St:=((q4.drop 2).take 1).flatMap (kidsL lA lw 0x20820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QW:((q4.drop 2).take 1).all (fun s=>!isGoalW mX s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QV:(AS.take 9).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QU:(AS.drop 9).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rp:((q4.drop 2).take 1).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 10 ((q4.drop 2).take 1) QW (all_first AS (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 12) 9 QV QU))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ro:((q4.drop 3).take 4).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rn:((q4.drop 7).take 3).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rm:((q4.drop 10).take 2).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
abbrev AT:List St:=((q4.drop 12).take 1).flatMap (kidsL lA lw 0x20820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QZ:((q4.drop 12).take 1).all (fun s=>!isGoalW mX s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QY:(AT.take 14).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QX:(AT.drop 14).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rl:((q4.drop 12).take 1).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 10 ((q4.drop 12).take 1) QZ (all_first AT (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 12) 14 QY QX))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rk:((q4.drop 13).take 1).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rj:((q4.drop 14).take 1).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ri:((q4.drop 15).take 3).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rh:((q4.drop 18).take 3).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rg:((q4.drop 21).take 3).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
abbrev uY:List St:=((q4.drop 24).take 1).flatMap (kidsL lA lw 0x20820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Q4:((q4.drop 24).take 1).all (fun s=>!isGoalW mX s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Q3:(uY.take 3).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Q2:((uY.drop 3).take 5).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Q1:((uY.drop 8).take 4).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Q0:(uY.drop 12).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rf:((q4.drop 24).take 1).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 10 ((q4.drop 24).take 1) Q4 (all_first uY (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 12) 3 Q3 (all_next uY (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 12) 3 5 Q2 (all_next uY (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 12) 8 4 Q1 Q0))))
abbrev AU:List St:=((q4.drop 25).take 1).flatMap (kidsL lA lw 0x20820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Q7:((q4.drop 25).take 1).all (fun s=>!isGoalW mX s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Q6:(AU.take 19).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Q5:(AU.drop 19).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Re:((q4.drop 25).take 1).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 10 ((q4.drop 25).take 1) Q7 (all_first AU (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 12) 19 Q6 Q5))
abbrev AV:List St:=((q4.drop 26).take 1).flatMap (kidsL lA lw 0x20820820820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ra:((q4.drop 26).take 1).all (fun s=>!isGoalW mX s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Q9:(AV.take 14).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Q8:(AV.drop 14).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rd:((q4.drop 26).take 1).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=(expandR lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 10 ((q4.drop 26).take 1) Ra (all_first AV (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 12) 14 Q9 Q8))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rc:((q4.drop 27).take 5).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rb:(q4.drop 32).all (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
abbrev Sj:List ℕ:=[3823,2031,3567,3055,4015,3951,4079,3831,2039,3575,3063,4023,3959,4087,3835,2043,3579,3067,4027,3963,4091,3837,2045,3581,3069,4029,3965,4093,3838,2046,3582,3070,4030,3966,4094,3807,2015,3551,3039,3999,3935,4063,3839,2047,3583,3071,4031,3967,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uA:(((((((oa.all (fun r=>[lZ,lJ,lU].contains r))&&(chkTr (unpackSw 0xe212301f0601640a1) tV sN ah cz))&&(chkTr (unpackSw 0x68770175f6d364d08b1630d70512e12551cf5215a35e449f5644d24603e08e2) sC os ah bk))&&(chkTr (unpackSw 0x2475530c185f6d93cd) rk pC ah a6))&&((((checkNodeS lA mX mY lw ur 0x9e79e79e5964924924922 14 lu)&&(chkKill qK 11 14 an))&&(chkTr (unpackSw 0xe20a112306016401f) 51254590400 lC INP_ALL fy))&&(checkNodeS lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 0x279a69a69a69a69a69659659659659659659659649248e38e38e28a28a2 14 lv)))&&(((true&&true)&&true)&&true))&&(((true&&true)&&true)&&true))=true:=by decide +kernel
lemma QE:T lX INP_ALL 11 oK:=B lZ (I (H (G pf))) QB (rootFree_reqMono (G (G uA)) QC)
lemma QG:T lX INP_ALL 11 mn:=B lJ (I (G (H ph))) QD QE
lemma QH:T lX INP_ALL 11 []:=B lU (H (H (G pf))) QF QG
lemma Ee:X lX INP_ALL 11:=subRefuteFrom_of_rootFree QH
lemma QL:X tV ah 9:=U _ (H (G uA)) (Z (G (I (G pc))) xq)
lemma QM:X sC ah 9:=U _ (F (G uA)) (Z (F (I (G pk))) uS)
lemma QN:X rk ah 6:=U _ (I (G uA)) (Z (I (F (G pa))) wx)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sg:T lA ah 14 nV:=N (G (H uA)) (E (Y 4031 Ee) (E QL (E wP (E DJ (E QM (E xq (E wR (E (Y 4031 yi) (E zj (E (Y 4031 wL) (E (Y 4031 C6) (E (Y 4031 z3) (E (Y 4031 ye) (E QN J)))))))))))))) (expandR lA mX mY lw ur 11 (Rq lA mX lu ah nV lw ur 0x9e79e79e5964924924922 14) QK (all_first AP (Fn lA mX mY lw ur 13) 8 QJ QI))
lemma Sh:T lA an 14 [63,rX,nv,mV,mm,mu,lJ,l9,lU,lZ,lK]:=killP (H (H uA)) wU
lemma Rv:X 51254590400 INP_ALL 10:=U _ (F (H uA)) (Y 3031 wZ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Si:T lA INP_ALL 14 nB:=N (I (H uA)) (E Ee (E wX (E z8 (E x9 (E Ea (E D0 (E Cg (E wZ (E xI (E Rv (E Du (E D9 (E CE (E yd (E yi (E zG (E wH (E ya (E wS (E uT (E D7 (E xT (E wT (E xG (E xZ (E wG (E zX (E CU (E DK (E zn (E wv (E zl (E Dh (E uR (E uw (E zO (E ud (E va (E z4 J))))))))))))))))))))))))))))))))))))))) (expandR lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 11 (Rq lA mX lv INP_ALL nB lw 0x20820820820820820820820820820820820820820820820820820820820 0x279a69a69a69a69a69659659659659659659659649248e38e38e28a28a2 14) Ru (all_first q4 (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13) 1 Rs (all_next q4 (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13) 1 1 Rr (all_next q4 (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13) 2 1 Rp (all_next q4 (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13) 3 4 Ro (all_next q4 (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13) 7 3 Rn (all_next q4 (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13) 10 2 Rm (all_next q4 (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13) 12 1 Rl (all_next q4 (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13) 13 1 Rk (all_next q4 (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13) 14 1 Rj (all_next q4 (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13) 15 3 Ri (all_next q4 (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13) 18 3 Rh (all_next q4 (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13) 21 3 Rg (all_next q4 (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13) 24 1 Rf (all_next q4 (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13) 25 1 Re (all_next q4 (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13) 26 1 Rd (all_next q4 (Fn lA mX mY lw 0x20820820820820820820820820820820820820820820820820820820820 13) 27 5 Rc Rb)))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sk:X 68719476735 INP_ALL 14:=coverTop (masks:=Sj) (by decide +kernel) (E Rw (E Rx (E Ry (E Rz (E RA (E RB (E RC (E RD (E RE (E RF (E RG (E RH (E RI (E RJ (E RK (E RL (E RM (E RN (E RO (E RP (E RQ (E RR (E RS (E RT (E RU (E RV (E RW (E RX (E RY (E RZ (E R0 (E R1 (E R2 (E R3 (E R4 (E R5 (E R6 (E R7 (E R8 (E R9 (E Sa (E Sb (E Sc (E Sd (E Se (E Sf (E Sg (E Sh (E Si J)))))))))))))))))))))))))))))))))))))))))))))))))

lemma main_refute : SubRefute 68719476735 14 := subRefute_of_all Sk

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (12718920155 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
theorem lower (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (12718920155 : ℕ).testBit (6 * u.val + v.val)) C) : 15 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125416__k15_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 6]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [3, 15]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [10, 16]⟩, ⟨.or, [12, 15]⟩, ⟨.not, [17]⟩, ⟨.or, [5, 20]⟩, ⟨.and, [19, 21]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [1, 18]⟩, ⟨.and, [23, 24]⟩, ⟨.or, [22, 25]⟩], 26⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125416__k15_aux

open PEqualNP.Outside.V_meta_125416__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125416__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 12718920155 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 12718920155 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_⟩, fun C hb hrb hr => lower C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
