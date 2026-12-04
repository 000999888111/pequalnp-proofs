import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125295__k15_aux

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
def TARGET_FULL : ℕ := 4106408566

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
lemma hGOAL_eq : enc (allCells.map (fun p => (4106408566 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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
abbrev Bj:=301991058
abbrev Bk:=171450376
abbrev Bl:=234938382
abbrev Bm:=647498112
abbrev Bn:=0xffffffffffffff
abbrev Bo:=647498150
abbrev Bp:=374957440
abbrev i5:=0xfffffffffffffffffffffffffffffffffffffff
abbrev i6:=0xfffffffffffffffffffffffff
abbrev i7:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev i8:=0x7ffffffffffffffffffffffff
abbrev i9:=0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820
abbrev j2:=63366479552
abbrev j4:=25088061440
abbrev j5:=2233928386592
abbrev j7:=23628177408
abbrev j8:=34359738367
abbrev j9:=33814343711
abbrev jG:=28998217755
abbrev jH:=31146116957
abbrev jP:=1090785345
abbrev jQ:=32723437440
abbrev jR:=54774414528
abbrev jT:=62292471424
abbrev jU:=15978300
abbrev jY:=0xfffffffffffffff
abbrev jZ:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev ja:=68719476735
abbrev jb:=0x7fffffffffffffff
abbrev jc:=24702185495
abbrev jd:=16510910
abbrev je:=0xffffffffffffffff
abbrev jh:=0x3fffffffffffffffffffffffffffffffffffff
abbrev jj:=17452565520
abbrev jk:=34905131040
abbrev jp:=8726282760
abbrev jq:=2181570690
abbrev jt:=65514495869
abbrev ju:=63366479611
abbrev jv:=50478382063
abbrev jw:=33814218719
abbrev jx:=4363141380
abbrev k5:=7456540
abbrev k8:=61218463296
abbrev k9:=21476745217
abbrev kC:=32220243840
abbrev kD:=63250341888
abbrev kE:=0x2d11e325719d2053643d831e38685479a8027587176546d66166845535010c1
abbrev kF:=65514491965
abbrev kI:=14913024
abbrev kJ:=11811160779
abbrev kK:=31138633565
abbrev kP:=3747208
abbrev kQ:=26843648025
abbrev kR:=0x820820820820
abbrev kS:=0x1020c114240e3cd44e2882472c88a085f8e05945535d471a6d975a
abbrev kW:=511303710
abbrev kX:=0xc11413cd44d2472c785f8df5535d36d9759
abbrev ka:=64440487740
abbrev kf:=67645734912
abbrev kg:=31146235741
abbrev kk:=16515072
abbrev ko:=32723437470
abbrev kp:=54774411315
abbrev ks:=26843547225
abbrev ku:=511305630
abbrev kx:=12763702
abbrev lA:=0x7fffffffffffff
abbrev lB:=116508
abbrev lC:=12250030
abbrev lE:=258048
abbrev lF:=10740040320
abbrev lG:=13958644557
abbrev lH:=15032442894
abbrev lI:=42540625920
abbrev lJ:=64613068169
abbrev lK:=25088061463
abbrev lL:=1086509684
abbrev lM:=3229799014
abbrev lN:=3560964694
abbrev lO:=3233976946
abbrev lP:=8521760
abbrev ld:=749734656
abbrev le:=0xffffffffffffffffffffffff
abbrev lf:=0x1170980d615501305439220c8978158568d87937d451869e
abbrev lg:=12763700
abbrev lk:=0xc11413cd44d2a322125f2e21a41e08648df5535d36d9759
abbrev ln:=54526156800
abbrev lp:=0x820820820820820
abbrev lq:=64427986185
abbrev lr:=47248583049
abbrev lt:=30253254025
abbrev lu:=60132502665
abbrev lw:=3221225667
abbrev lx:=3225440278
abbrev ly:=0x1240980de01204c4233973dd46432334b2a121525b2d81971d58a281685c8de79d7db59b51455a49a69a6d9
abbrev lz:=0x75b7036556c968f6214494043563ca38a3222c32851d72452041a38e18817d38418011450580c35d5595555
abbrev m0:=0x40b3893ca44c307348
abbrev m1:=51540470912
abbrev m2:=11814044352
abbrev m3:=60132240512
abbrev m4:=64427724040
abbrev m5:=42540466215
abbrev m6:=16106189775
abbrev m7:=33286123551
abbrev m8:=33806219200
abbrev mA:=0x10a09016201605c40c3923e246431835e20c2e31971dd8247957db5184d969e
abbrev mB:=15032443790
abbrev mC:=22554169365
abbrev mD:=24696156183
abbrev mE:=53700403200
abbrev mF:=37590141155
abbrev mG:=37590282275
abbrev mH:=61203521145
abbrev mK:=0x10340938b3ca44c3073488a159571b
abbrev mL:=0x4d665c1e22e426019f2a3221044350
abbrev mM:=15445690
abbrev mO:=0x1020c114240e3cd44e2882472c88948158538d77967d85985d471a6d975a
abbrev mP:=0x75f6247206636e26a12e419f2a31e026222144d40e8df8a05d3594141102
abbrev mQ:=0x431c931f3613a03e242346449f4e05215625a35e461f6616a06e2723764
abbrev mR:=0x20820820820820820820820820820
abbrev mS:=0x219628a39659659659628a38e38e5
abbrev mU:=477103872
abbrev mV:=9150170671482912
abbrev mX:=40358903808
abbrev mY:=43620764160
abbrev mZ:=36516137088
abbrev md:=25769902104
abbrev me:=41449684992
abbrev mf:=24702185472
abbrev mg:=0x6837466017056c4642
abbrev mh:=41886314535
abbrev mi:=4106408566
abbrev mm:=114716
abbrev mn:=0x8639220c82451869e
abbrev mq:=14909440
abbrev ms:=7633633728
abbrev mt:=3221237763
abbrev mv:=22554083349
abbrev mw:=27924209690
abbrev mx:=545392672
abbrev mz:=52626395136
abbrev n2:=704645802
abbrev n3:=0x10441c39b3dd45e31935a2962152572d81931d48a2
abbrev n4:=939757056
abbrev n5:=11537196
abbrev n6:=477216768
abbrev n7:=0x11008f0d115200e04d28a1888a27a059649471c61a
abbrev n8:=0x1c92cb7cf80e8d189285078d4d55d704314565b75d
abbrev n9:=15445632
abbrev nA:=40812306432
abbrev nB:=30253326345
abbrev nC:=0x10a09016201605c40946131535b2e31971dd7987de4d9
abbrev nD:=20401172499
abbrev nE:=25082032128
abbrev nF:=37580966115
abbrev nG:=37590138915
abbrev nH:=57996435456
abbrev nI:=28998108864
abbrev nJ:=3214600
abbrev nK:=48330365805
abbrev nL:=19332071442
abbrev nM:=30068245769
abbrev nN:=54774411264
abbrev nO:=16110121935
abbrev nP:=37590282240
abbrev nQ:=28998108891
abbrev nR:=0x48451c4e258a5d030639e36440c09905f10721d1e381a
abbrev nS:=0x10d0870d315905f38b3d745d3632552db1e18548da5dc
abbrev nT:=60132502656
abbrev nc:=6922266
abbrev nd:=630458688
abbrev nf:=238608398
abbrev ng:=3233943616
abbrev nh:=0x418a31049661c7a2
abbrev ni:=15441978
abbrev nj:=2160230912
abbrev nn:=45097331328
abbrev np:=31146115101
abbrev nq:=37077649536
abbrev nr:=27924209664
abbrev ns:=44711283264
abbrev nt:=45108169386
abbrev nu:=14176748352
abbrev nv:=15267267470
abbrev nx:=50175937454
abbrev ny:=62159822400
abbrev nz:=20406076608
abbrev o0:=117440967
abbrev o1:=339788310
abbrev o2:=171517320
abbrev o3:=0x20820820820820820
abbrev o6:=0x820820820820820820820820820820820
abbrev o9:=2487222806
abbrev oA:=0x59d51b55c5de4994da
abbrev oB:=37590141120
abbrev oC:=31146233885
abbrev oD:=38168168640
abbrev oE:=0x6c4601746705683642
abbrev oF:=16106188815
abbrev oG:=0x1170950d61580130542972152562d81931d4
abbrev oH:=32723558400
abbrev oI:=25772761097
abbrev oJ:=21527076864
abbrev oK:=13844480
abbrev oL:=16110120975
abbrev oM:=30064887580
abbrev oN:=60144455168
abbrev oO:=60129775160
abbrev oP:=30068180233
abbrev oR:=46182173419
abbrev oS:=38168309760
abbrev oT:=62292471482
abbrev oU:=64427982857
abbrev oV:=6817434
abbrev oW:=167772810
abbrev oX:=681576960
abbrev oY:=234881934
abbrev oZ:=7456512
abbrev oa:=11717420
abbrev oc:=1048575
abbrev od:=4294967295
abbrev oe:=7341852
abbrev og:=133152
abbrev oh:=7516221440
abbrev oi:=3561017366
abbrev oj:=7454748
abbrev ol:=7516221447
abbrev om:=1077989972
abbrev oo:=3233976896
abbrev os:=49932
abbrev ot:=10905191040
abbrev ou:=2080
abbrev ov:=30236214664
abbrev ow:=15032386446
abbrev ox:=0x7587176546d6613695
abbrev oy:=27924104858
abbrev oz:=0x6d96993cd38d24720785f81f0c1081553513
abbrev p0:=53700198400
abbrev p3:=32212379550
abbrev p4:=13958697805
abbrev p5:=25087967255
abbrev p6:=11814044363
abbrev p7:=61069299200
abbrev p8:=20406153235
abbrev p9:=28991031003
abbrev pB:=117440960
abbrev pC:=511182750
abbrev pD:=822284288
abbrev pE:=973319808
abbrev pF:=233016
abbrev pG:=15032443776
abbrev pH:=23622410240
abbrev pI:=30068516224
abbrev pJ:=12884902668
abbrev pK:=45801802410
abbrev pL:=99864
abbrev pM:=62159818752
abbrev pN:=37581107200
abbrev pO:=41886314496
abbrev pP:=22548664341
abbrev pQ:=26850201600
abbrev pR:=27917393946
abbrev pS:=23997186048
abbrev pT:=60144451584
abbrev pU:=40812150822
abbrev pV:=28353601536
abbrev pW:=45108341376
abbrev pX:=11811205131
abbrev pY:=23997276160
abbrev pZ:=37581107235
abbrev pa:=5452615680
abbrev pb:=7633661959
abbrev pc:=3225456658
abbrev pe:=3560984576
abbrev pf:=102425
abbrev pg:=1077936724
abbrev pj:=1086509108
abbrev pk:=0x5536d91e02e425f1a22a32210c13cd
abbrev pl:=2662410
abbrev pm:=12249984
abbrev pn:=0x5532a322125f1a22e41e00c13cd6d9
abbrev po:=0x20c8244da51e5db59d55c499086392
abbrev ps:=4032
abbrev pt:=13581555
abbrev pu:=0x820820820820820820820820820820
abbrev py:=0x8639220c82459d51e55c5db4994da
abbrev q7:=0x20820820820820820820820
abbrev qH:=6444048384
abbrev qI:=262143
abbrev qJ:=2151727616
abbrev qK:=28679
abbrev qL:=6442475526
abbrev qM:=174762
abbrev qN:=172074
abbrev qO:=5368729605
abbrev qP:=3221245958
abbrev qQ:=7633633287
abbrev qR:=5368709445
abbrev qS:=7516221895
abbrev qT:=7635468295
abbrev qU:=7518056455
abbrev qV:=3233943602
abbrev qW:=1056964608
abbrev qX:=14380416
abbrev qY:=0x820820820820820820820820
abbrev qa:=30072225820
abbrev qb:=35442266112
abbrev qc:=44034333248
abbrev qd:=53700403250
abbrev qe:=39738146853
abbrev qf:=0x820820820820820820820820820
abbrev qg:=51540467713
abbrev qh:=44034165312
abbrev qi:=16357786575
abbrev qj:=29444015808
abbrev qk:=16357786560
abbrev ql:=42540468672
abbrev qm:=67628687360
abbrev qr:=0x20820820820820820820820820
abbrev qu:=5326080
abbrev qv:=5058579
abbrev rJ:=436209306
abbrev rK:=939753472
abbrev rL:=822287424
abbrev rM:=58254
abbrev rN:=340869120
abbrev rO:=511303680
abbrev rP:=409042944
abbrev rQ:=503439390
abbrev rR:=339787798
abbrev rS:=171515912
abbrev rT:=29127
abbrev rW:=503441310
abbrev rX:=477218560
abbrev sv:=5592405
abbrev sw:=1864135
abbrev t0:=30541987840
abbrev t1:=32715694080
abbrev t4:=20719939603
abbrev t5:=10652160
abbrev t6:=15974460
abbrev t7:=0x7467056426c4601683
abbrev t8:=55848419328
abbrev t9:=61069295616
abbrev tF:=0x2473cd85f6d95530c1
abbrev tG:=32220120960
abbrev tH:=0x20c82451808639269e
abbrev tI:=0x2c914375b44f5d58e1
abbrev tJ:=30236214656
abbrev tK:=50176125824
abbrev tL:=11012778
abbrev tM:=12888048396
abbrev tN:=30064885788
abbrev tO:=0x5533cd0c124785f6d9
abbrev tP:=60297388032
abbrev tQ:=0x6546137177586956d6
abbrev tR:=0x3cd5536d90c185f247
abbrev tS:=38168312000
abbrev tT:=46182173376
abbrev tU:=22906490880
abbrev tV:=30064887552
abbrev tW:=31138514781
abbrev tX:=30064837897
abbrev tY:=0x6837056c4642601746
abbrev tZ:=30072227584
abbrev u7:=0xc13cd24785f5536d9
abbrev ua:=65447116800
abbrev ub:=15036113806
abbrev uc:=62292467770
abbrev ud:=0x59810671e28c8a4412
abbrev ue:=45097331370
abbrev uf:=38656548865
abbrev ug:=38168309795
abbrev uh:=0x2cb8e35d714545175d
abbrev ui:=64340868859
abbrev uj:=11184810
abbrev uk:=46892494848
abbrev ul:=24702186944
abbrev um:=57811619840
abbrev un:=0x2476d90c185f5533cd
abbrev uo:=23622410262
abbrev up:=33286125535
abbrev uq:=33294251968
abbrev ur:=24702186967
abbrev wn:=2145
abbrev wo:=2487222784
abbrev wp:=145635
abbrev wq:=2952953856
abbrev wr:=7633633735
abbrev wt:=1073795668
abbrev wu:=1022607360
abbrev wv:=7635468743
abbrev ww:=7518028224
abbrev wx:=3221279302
abbrev wy:=7518056896
abbrev wz:=3229765670
abbrev yG:=3146508
abbrev yH:=5324820
abbrev yI:=5857302
abbrev yJ:=5591061
abbrev yK:=87381
abbrev yL:=7989150
abbrev Bq:=[63,ps]
abbrev Mo:=[ps,kk]
abbrev a1:=inpA 3823
abbrev a2:=inpA 3039
abbrev a3:=inpA 2392
abbrev a4:=inpA 1188
abbrev a5:=inpA 1542
abbrev a6:=inpA 3063
abbrev a7:=inpA 3807
abbrev a8:=inpA 2045
abbrev a9:=inpA 2705
abbrev aA:=inpA 2031
abbrev aB:=inpA 3581
abbrev aC:=inpA 3067
abbrev aD:=inpA 3935
abbrev aE:=inpA 3070
abbrev aF:=inpA 3837
abbrev aG:=inpA 1796
abbrev aH:=inpA 4030
abbrev aI:=inpA 3999
abbrev aJ:=inpA 3838
abbrev aK:=inpA 3582
abbrev aL:=inpA 610
abbrev aM:=inpA 3590
abbrev aN:=inpA 737
abbrev aO:=inpA 2046
abbrev aP:=inpA 1798
abbrev aQ:=inpA 680
abbrev aR:=inpA 3965
abbrev aS:=inpA 2039
abbrev aT:=inpA 4023
abbrev aU:=inpA 774
abbrev aV:=inpA 3575
abbrev aW:=inpA 3069
abbrev aX:=inpA 2210
abbrev aY:=inpA 1572
abbrev aZ:=inpA 3718
abbrev ad:=inpA 4091
abbrev ae:=inpA 4094
abbrev af:=inpA 4093
abbrev ag:=inpA 3839
abbrev ah:=inpA 4087
abbrev ai:=inpA 3967
abbrev aj:=inpA 4063
abbrev ak:=inpA 2047
abbrev al:=inpA 3583
abbrev an:=inpA 3835
abbrev ao:=inpA 4031
abbrev ap:=inpA 4027
abbrev aq:=inpA 4079
abbrev ar:=inpA 2043
abbrev au:=inpA 3963
abbrev aw:=inpA 3071
abbrev ax:=inpA 3966
abbrev ay:=inpA 3831
abbrev az:=inpA 3959
abbrev b2:=inpA 3084
abbrev b3:=inpA 2565
abbrev b4:=inpA 486
abbrev b5:=inpA 998
abbrev b6:=inpA 1528
abbrev b7:=inpA 746
abbrev b8:=[(mC,9)]
abbrev b9:=inpA 2726
abbrev bA:=inpA 1508
abbrev bB:=inpA 3551
abbrev bC:=inpA 1769
abbrev bD:=inpA 1830
abbrev bE:=inpA 1677
abbrev bF:=inpA 1605
abbrev bG:=inpA 1637
abbrev bH:=inpA 2842
abbrev bI:=inpA 402
abbrev bJ:=inpA 688
abbrev bK:=inpA 2608
abbrev bL:=inpA 1316
abbrev bM:=inpA 649
abbrev bN:=inpA 1705
abbrev bO:=inpA 198
abbrev bP:=inpA 3588
abbrev bQ:=inpA 3140
abbrev bR:=inpA 1638
abbrev bS:=inpA 2274
abbrev bT:=inpA 101
abbrev bU:=inpA 3124
abbrev bV:=inpA 226
abbrev bW:=inpA 1539
abbrev bX:=inpA 116
abbrev bY:=inpA 454
abbrev bZ:=inpA 2283
abbrev bd:=inpA 2840
abbrev bf:=inpA 242
abbrev bg:=inpA 1636
abbrev bh:=inpA 452
abbrev bi:=inpA 3579
abbrev bj:=inpA 3592
abbrev bk:=inpA 1898
abbrev bl:=[(k5,9)]
abbrev bn:=inpA 1543
abbrev bo:=inpA 3372
abbrev bp:=inpA 1896
abbrev bq:=inpA 657
abbrev br:=inpA 1286
abbrev bs:=inpA 2584
abbrev bt:=inpA 403
abbrev bu:=inpA 2015
abbrev bv:=inpA 163
abbrev bw:=inpA 801
abbrev bx:=inpA 3721
abbrev bz:=inpA 1547
abbrev c2:=inpA 424
abbrev c3:=inpA 1320
abbrev c4:=[(jQ,11)]
abbrev c5:=inpA 929
abbrev c6:=inpA 1545
abbrev c7:=inpA 945
abbrev c8:=inpA 1977
abbrev c9:=inpA 3238
abbrev cA:=inpA 1945
abbrev cB:=inpA 245
abbrev cC:=inpA 754
abbrev cD:=inpA 3302
abbrev cE:=inpA 1772
abbrev cF:=inpA 1560
abbrev cG:=inpA 777
abbrev cH:=inpA 2396
abbrev cI:=inpA 3814
abbrev cJ:=inpA 4029
abbrev cK:=inpA 1818
abbrev cL:=inpA 2424
abbrev cM:=inpA 2247
abbrev cN:=[(mf,9)]
abbrev cO:=inpA 1550
abbrev cP:=inpA 1359
abbrev cQ:=inpA 3727
abbrev cR:=inpA 463
abbrev cS:=inpA 1635
abbrev cT:=[(jH,10)]
abbrev cU:=[(uj,9)]
abbrev cV:=[(yL,10)]
abbrev cW:=inpA 3055
abbrev cX:=inpA 3567
abbrev cY:=inpA 4015
abbrev cZ:=inpA 3252
abbrev ca:=inpA 1675
abbrev cb:=inpA 1834
abbrev cc:=inpA 866
abbrev cd:=inpA 2737
abbrev ce:=inpA 2729
abbrev cf:=inpA 626
abbrev cg:=inpA 3001
abbrev ch:=inpA 3142
abbrev ci:=inpA 2408
abbrev cj:=inpA 1304
abbrev ck:=inpA 675
abbrev cl:=inpA 225
abbrev cm:=inpA 2275
abbrev cn:=inpA 1799
abbrev co:=inpA 2472
abbrev cp:=inpA 1420
abbrev cq:=inpA 3732
abbrev cr:=inpA 1673
abbrev cs:=inpA 1762
abbrev ct:=inpA 1944
abbrev cu:=inpA 3244
abbrev cv:=inpA 169
abbrev cw:=[(jU,10)]
abbrev cx:=inpA 2521
abbrev cy:=inpA 3686
abbrev cz:=inpA 3951
abbrev d0:=inpA 1182
abbrev d1:=inpA 2420
abbrev d2:=[(mM,10)]
abbrev d3:=inpA 3078
abbrev d4:=inpA 3278
abbrev d5:=inpA 661
abbrev d6:=inpA 740
abbrev d7:=inpA 1948
abbrev d8:=inpA 1933
abbrev d9:=inpA 1930
abbrev dA:=inpA 1943
abbrev dB:=inpA 747
abbrev dC:=inpA 3638
abbrev dD:=inpA 3758
abbrev dE:=inpA 1708
abbrev dF:=inpA 1716
abbrev dG:=inpA 1763
abbrev dH:=inpA 3343
abbrev dI:=[(ka,11)]
abbrev dJ:=inpA 871
abbrev dK:=inpA 379
abbrev dL:=inpA 687
abbrev dM:=inpA 1835
abbrev dN:=inpA 2020
abbrev dO:=inpA 3753
abbrev dP:=inpA 435
abbrev dQ:=inpA 1195
abbrev dR:=[(nN,9)]
abbrev dS:=inpA 3305
abbrev dT:=[(mG,9)]
abbrev dU:=inpA 2831
abbrev dV:=inpA 1960
abbrev dW:=inpA 2793
abbrev dX:=inpA 1765
abbrev dY:=inpA 669
abbrev dZ:=inpA 3466
abbrev da:=inpA 809
abbrev db:=inpA 1042
abbrev dc:=inpA 796
abbrev de:=inpA 2445
abbrev df:=inpA 1816
abbrev dg:=inpA 993
abbrev dh:=inpA 3606
abbrev di:=inpA 2281
abbrev dj:=inpA 3628
abbrev dk:=[(pV,8)]
abbrev dl:=inpA 3622
abbrev dm:=inpA 230
abbrev dn:=[(nE,9)]
abbrev dp:=inpA 2786
abbrev dq:=inpA 1820
abbrev dr:=inpA 935
abbrev ds:=inpA 325
abbrev dt:=[(pZ,8)]
abbrev du:=inpA 233
abbrev dv:=inpA 1380
abbrev dw:=[(oF,9)]
abbrev dx:=inpA 3240
abbrev dy:=inpA 1959
abbrev dz:=inpA 1895
abbrev e0:=[(kW,10),(mC,9),(pb,9),(nE,9),(kQ,6),(mv,6),(ol,6),(pP,6),(pQ,6),(pR,6),(20406153216,6),(436314138,6),(22554169344,6),(qQ,6),(nD,6),(pS,6),(22906404864,6),(tN,5),(7518056448,5),(3727374,5),(Bl,5),(374956032,5),(1863687,5),(7518027783,5),(15267266574,5),(27924103194,5),(14176800768,5),(qH,5),(pH,5),(21480161280,5),(pl,5),(10740080640,5)]
abbrev e1:=[(45801971712,7),(ln,7)]
abbrev e2:=[(pW,9),(mE,7),(n9,8),(mZ,5),(19332145152,5),(nr,8),(27924104832,8)]
abbrev e3:=[(oH,11)]
abbrev e4:=[(mw,9),(kQ,6),(11811205120,5),(pX,7),(qv,7),(pQ,6)]
abbrev e5:=[(oD,8)]
abbrev e6:=[(6123543,9)]
abbrev e7:=[(j7,8)]
abbrev e8:=[(qv,7),(yJ,7),(20406153216,6),(yH,5),(86037,5),(qK,5)]
abbrev e9:=[(pY,9)]
abbrev eA:=[(15032442880,5)]
abbrev eB:=[(15267267456,8)]
abbrev eC:=[(tG,7),(mU,7),(ot,5),(25776096768,5),(13086229248,5),(26172458496,5),(204473088,5),(408946176,5)]
abbrev eD:=[(yG,5),(32220120990,10),(pC,10),(oY,7),(oe,7),(nv,9),(26172458496,5),(jQ,10),(oW,5),(201327372,5),(pJ,5),(6293016,5),(rJ,7),(28353496730,9)]
abbrev eE:=[(44711280640,5),(35987263488,5),(rK,5),(53435633664,7),(pD,5)]
abbrev eF:=[(pM,9),(rK,5),(ns,8),(687868480,5),(rL,7),(n4,7),(553785408,5),(mY,5)]
abbrev eG:=[(57358,5),(15032442880,5),(qL,5)]
abbrev eH:=[(qH,5),(pN,5),(oh,5),(40802344960,5),(nA,7)]
abbrev eI:=[(nz,7),(mz,8),(13048896,8),(37590284480,9)]
abbrev eJ:=[(oC,11)]
abbrev eK:=[(yG,5)]
abbrev eL:=[(57358,5),(167813130,5),(102236166,4)]
abbrev eM:=[(tL,8),(n5,8),(12061568,6),(166440,5),(os,5),(2622090,5),(2860,5),(rM,7),(pm,8),(qM,7)]
abbrev eN:=[(kW,11)]
abbrev eO:=[(n4,7)]
abbrev eP:=[(nc,7),(mq,5),(qN,5)]
abbrev eQ:=[(yH,5),(nc,7),(oj,7),(rO,8),(pl,5),(mm,5),(57358,5),(rP,5),(rQ,8)]
abbrev eR:=[(lH,7),(6442475904,5),(rM,7),(qL,5)]
abbrev eS:=[(pP,7),(nD,7),(qK,5),(mt,5),(qO,5),(7516192775,5),(20401094675,5),(86037,5)]
abbrev eT:=inpA 2695
abbrev eU:=inpA 3598
abbrev eV:=inpA 2488
abbrev eW:=inpA 3342
abbrev eX:=inpA 909
abbrev eY:=inpA 461
abbrev eZ:=inpA 1829
abbrev ea:=inpA 1514
abbrev eb:=inpA 1444
abbrev ec:=inpA 1513
abbrev ed:=inpA 2253
abbrev ee:=[(jT,11)]
abbrev ef:=[(k8,11)]
abbrev eg:=inpA 1976
abbrev eh:=inpA 937
abbrev ei:=inpA 2703
abbrev ej:=inpA 1897
abbrev ek:=inpA 244
abbrev el:=[(mv,6)]
abbrev em:=[(oW,5),(2730,4)]
abbrev en:=[(21480161280,5)]
abbrev eo:=[(7989120,7),(pG,7),(qH,5),(pH,5),(nr,8),(j7,8),(10740080640,5),(27917393920,5),(15032442880,5)]
abbrev ep:=[(44711280640,5),(mY,5)]
abbrev er:=[(oY,8),(rJ,8),(oe,8),(mU,8)]
abbrev es:=[(pC,11)]
abbrev et:=[(lF,5),(25776096768,5)]
abbrev eu:=[(mY,5),(oW,5),(42949675560,5),(ot,5),(n2,7),(45097159338,7)]
abbrev ev:=[(oe,7),(pJ,5),(tG,7),(yG,5),(ow,7),(oy,9)]
abbrev ew:=[(oV,7),(201327372,5),(oY,7),(rJ,7),(mU,7),(oe,7)]
abbrev ex:=[(32220120990,10),(oY,7),(oe,7),(15267267456,8),(13086229248,5),(pJ,5),(201327372,5),(pC,10)]
abbrev ey:=[(nr,8),(oZ,7),(j7,8),(27924104832,8),(pG,7)]
abbrev ez:=[(mU,8)]
abbrev f0:=[(mq,5),(229432,5),(oK,5),(oj,7)]
abbrev f1:=[(pF,7),(kI,7),(t6,8),(oa,7)]
abbrev f2:=inpA 1803
abbrev f3:=[(k5,8),(t6,8),(oa,7),(oj,7),(oe,6),(oZ,6),(lB,6),(kI,6),(pF,6),(n5,6),(13847808,5),(mm,5),(oK,5),(mq,5),(229432,5),(yH,5),(pL,4),(6391296,4),(1820,4),(3640,4),(6389784,4),(14683648,4)]
abbrev f4:=[(nG,7),(qQ,7),(me,7),(mX,7)]
abbrev f5:=[(mH,10)]
abbrev f6:=[(k8,10)]
abbrev f7:=inpA 3687
abbrev f8:=[(n6,6)]
abbrev f9:=inpA 3868
abbrev fA:=[(6389784,4),(pl,5),(md,5)]
abbrev fB:=inpA 1269
abbrev fC:=inpA 1831
abbrev fD:=inpA 3630
abbrev fE:=inpA 3623
abbrev fF:=[(ol,6),(7518056448,5),(7518027783,5),(1863687,5)]
abbrev fG:=[(3727374,5)]
abbrev fH:=[(jG,10),(kW,10),(jc,10),(j4,10),(oL,10),(oC,9),(p5,9),(oH,9),(mw,9),(mD,9),(oF,9),(6123543,9),(nE,9),(rO,8),(rQ,8),(mC,8),(tU,8),(mf,8),(t4,8),(391999488,8),(p8,8),(28991139867,8),(7635496960,7),(t0,7),(qa,7),(qT,7),(qU,7),(28998107163,7),(mv,7),(nc,7),(pX,7),(qv,7),(n6,7),(lH,7),(oj,7),(yJ,7),(nf,6),(kQ,6),(ol,6),(pP,6),(pQ,6),(pR,6),(20406153216,6),(436314138,6),(22554169344,6),(qQ,6),(nD,6),(pS,6),(22906404864,6),(tN,5),(7518056448,5),(3727374,5),(374956032,5),(1863687,5),(7518027783,5),(15267266574,5),(27924103194,5),(14176800768,5),(qH,5),(21480161280,5),(pl,5),(10740080640,5),(mm,5)]
abbrev fI:=[(jG,10),(kW,10),(jc,10),(j4,10),(oC,9),(p5,9),(oH,9),(mw,9),(oF,9),(rO,8),(rQ,8),(mC,8),(tU,8),(t4,8),(nE,8),(391999488,8),(p8,8),(28991139867,8),(7635496960,7),(t0,7),(qa,7),(qT,7),(qU,7),(28998107163,7),(nc,7),(pX,7),(qv,7),(n6,7),(lH,7),(oj,7),(yJ,7),(nf,6),(kQ,6),(mv,6),(ol,6),(pP,6),(pQ,6),(pR,6),(20406153216,6),(436314138,6),(22554169344,6),(qQ,6),(nD,6),(pS,6),(22906404864,6),(tN,5),(7518056448,5),(3727374,5),(374956032,5),(1863687,5),(7518027783,5),(15267266574,5),(27924103194,5),(14176800768,5),(qH,5),(21480161280,5),(pl,5),(10740080640,5),(mm,5),(qK,5),(oh,5),(mt,5),(11811205120,5)]
abbrev fJ:=[(ks,8)]
abbrev fK:=[(lG,7),(ks,7),(np,7),(oe,7)]
abbrev fL:=[(lG,8)]
abbrev fM:=[(lG,7),(ks,7),(mv,6),(1311045,5),(yG,5),(pJ,5),(qR,5),(np,7),(18253612113,5),(mv,7)]
abbrev fN:=[(np,7),(tW,7),(ks,7),(lG,7),(mv,6),(oe,6),(26850100800,6),(pJ,5),(yG,5),(qR,5),(1311045,5),(18253612113,5),(22548578325,4),(1365,4),(1820,4)]
abbrev fO:=[(kI,7),(229432,5),(mq,5),(oe,7),(pF,7),(lB,7),(oa,8)]
abbrev fP:=[(jH,10),(14114165,10)]
abbrev fQ:=[(p0,4)]
abbrev fR:=[(53700198450,5)]
abbrev fS:=[(t5,5),(qb,5),(35433615393,5),(qc,8),(44023585385,8),(48330181485,10),(oa,7)]
abbrev fT:=[(t5,5),(qb,5),(35433615393,5),(qc,8),(44023585385,8),(48330181485,10)]
abbrev fU:=[(nK,11)]
abbrev fV:=[(oe,7),(jU,10),(qa,7),(n5,7),(oN,8),(oM,8),(oO,8)]
abbrev fW:=[(oZ,7),(yH,5),(oe,6),(qu,5)]
abbrev fX:=[(mC,8),(lG,7),(mv,6),(22554169344,6),(20805,5),(os,5),(qO,5),(k5,8),(sv,8),(oe,6)]
abbrev fY:=[(kg,11)]
abbrev fZ:=[(oj,8)]
abbrev fa:=inpA 455
abbrev fb:=[(lH,6),(rM,6),(pG,6),(ow,6)]
abbrev fc:=inpA 499
abbrev fd:=[(tU,8),(352407552,5),(rN,5),(21480161280,5),(oh,5),(20406153216,6),(391999488,8),(nE,8),(22554169344,6)]
abbrev fe:=[(oh,5),(qL,5),(mt,5)]
abbrev ff:=[(lB,6),(tV,4),(tN,5)]
abbrev fg:=[(lG,6),(ks,6),(22548578325,4),(1365,4),(1820,4)]
abbrev fh:=inpA 1891
abbrev fj:=[(mB,8),(pR,6),(lB,6),(oM,7),(pL,4),(27917289114,6),(27917395610,7)]
abbrev fk:=[(oM,8)]
abbrev fl:=[(lG,7),(20805,5),(qO,5)]
abbrev fm:=[(tV,4)]
abbrev fn:=[(lG,6)]
abbrev fo:=[(kQ,6),(lB,6),(lG,6),(ks,6),(pP,6),(yK,6),(31138633536,5),(qR,4),(p4,7),(oM,7),(tW,7)]
abbrev fp:=[(oZ,7)]
abbrev fq:=[(62277267072,8),(mE,7)]
abbrev fr:=[(oN,8)]
abbrev fs:=[(n9,8)]
abbrev ft:=[(pW,9)]
abbrev fu:=inpA 2458
abbrev fv:=[(kJ,6),(11814043659,4),(m2,5)]
abbrev fw:=inpA 1852
abbrev fx:=[(nn,6),(6391296,4),(14683648,4),(mE,6),(45108338688,6),(kI,6),(oN,7)]
abbrev fy:=[(7516192775,5),(lw,5),(mt,5),(qO,5),(20805,5),(qK,5),(7516193223,7),(rT,7)]
abbrev fz:=inpA 1404
abbrev g0:=[(nz,6),(wr,8),(20406076627,8),(16106128335,8),(p9,8),(28998107163,7),(ks,6),(ms,6),(27917289114,6),(qQ,6),(pS,6),(nu,6),(22906404864,6),(357827904,6),(mU,6),(oY,6),(oV,6),(26850100800,6),(oe,6),(15267266574,5),(p5,9),(27924103194,5)]
abbrev g1:=[(62292467712,9),(46171077355,10)]
abbrev g2:=[(46182349504,10),(oR,10)]
abbrev g3:=[(oB,7),(nN,8),(mZ,5),(mz,7),(19332145152,5),(nz,7),(13581504,8)]
abbrev g4:=[(mM,10),(62277267130,10)]
abbrev g5:=[(nI,9),(jG,10)]
abbrev g6:=[(jR,10)]
abbrev g7:=[(oR,10)]
abbrev g8:=[(pX,6),(nN,8),(46170901227,8),(28991139867,8),(ue,8),(jT,9),(mH,9),(ks,6),(pQ,6),(wp,6),(nc,6),(203889,6),(pF,6),(nD,6),(20406076627,8),(mM,9),(pt,9),(pZ,6),(kp,10)]
abbrev g9:=[(p8,9)]
abbrev gA:=inpA 2727
abbrev gB:=[(nN,8),(mt,5),(qv,7),(200753,5),(798723,5),(20406153216,6),(nD,6)]
abbrev gC:=[(7518056448,5),(1864128,4),(ww,4)]
abbrev gD:=[(lG,7),(sw,7),(7518028231,7),(ub,9),(m6,10),(wy,7),(qU,8)]
abbrev gE:=[(qU,7),(lG,7),(sw,7),(7518028231,7),(ub,9),(m6,10)]
abbrev gF:=[(nO,11)]
abbrev gG:=[(tT,9)]
abbrev gH:=[(nt,9)]
abbrev gI:=[(qS,9)]
abbrev gJ:=inpA 485
abbrev gK:=[(qU,7),(nP,6),(qe,6),(1863687,5),(ol,6),(40812306470,7),(nA,6),(nG,6),(pZ,6),(39738298405,7),(qL,5),(nA,7),(143395,5)]
abbrev gL:=[(qU,7),(nP,6),(qe,6),(1863687,5),(ol,6),(40812306470,7),(nA,6),(nG,6),(pZ,6),(39738298405,7),(mG,9)]
abbrev gM:=[(qU,7),(nP,6),(qe,6),(1863687,5),(ol,6),(40812306470,7),(nA,6),(nG,6),(pZ,6),(39738298405,7)]
abbrev gN:=[(Bm,4)]
abbrev gO:=inpA 2459
abbrev gP:=inpA 3636
abbrev gQ:=[(mh,9),(mB,8),(mF,8),(ue,8),(16106128335,8),(46170901227,8),(p4,7),(sw,7),(3728270,7),(oa,7),(p6,7),(qc,7),(7518028231,7),(qU,7),(40812306470,7),(39738298405,7),(nn,6),(pG,6),(lG,6),(ow,6),(kJ,6),(nP,6),(ol,6),(pZ,6),(nF,6),(wp,6),(qM,6),(45108338688,6),(pX,6),(lH,6),(rT,6),(rM,6),(tL,6),(nA,6),(nG,6),(n5,6),(qe,6),(9701733,6),(qh,6),(10119590,5),(m2,5),(7518056448,5),(11184768,5),(3727374,5),(1863687,5),(7518027783,5),(1864128,4),(ww,4),(11814043659,4),(47256174636,4),(2730,4),(36516274176,4),(qR,4)]
abbrev gR:=[(qi,10),(nQ,10)]
abbrev gS:=[(jH,10),(31632656192,10)]
abbrev gT:=[(nv,9),(oy,9)]
abbrev gU:=[(lG,7),(qT,8),(qk,9),(119275975,7),(238551950,7),(qi,10),(15270937472,7)]
abbrev gV:=[(16361718735,11)]
abbrev gW:=[(jH,10),(qj,9)]
abbrev gX:=[(qk,9)]
abbrev gY:=[(nI,9)]
abbrev gZ:=[(nQ,10)]
abbrev ga:=[(kI,6),(pF,6),(k5,8),(3640,4),(n5,6),(oa,7),(t6,7)]
abbrev gb:=[(t0,7),(t8,5),(t9,5),(wu,7)]
abbrev gc:=inpA 3900
abbrev ge:=[(jU,9),(t8,5),(oN,7),(64440483900,8),(47256177452,7),(oO,7)]
abbrev gf:=[(qa,8),(k5,8)]
abbrev gg:=[(kI,7),(oM,8)]
abbrev gh:=inpA 911
abbrev gi:=[(wr,8),(qT,7),(7518028231,7)]
abbrev gj:=[(30072227612,9)]
abbrev gk:=inpA 490
abbrev gl:=[(jU,9),(qa,7),(oO,7),(oN,7),(47256174636,4),(n5,6),(pT,5),(t8,5)]
abbrev gm:=[(qe,7),(mv,7),(mH,9),(k8,9),(oC,9),(kQ,6),(22554169344,6),(ka,10)]
abbrev gn:=[(sv,8),(k5,8),(mC,8),(mH,9),(kK,9),(p4,7),(pF,6),(pQ,6),(203889,6),(kI,6),(ks,6),(9701733,6),(qe,6),(mz,6),(qc,7),(k8,9),(pT,5),(jH,10)]
abbrev gp:=[(sv,8),(k5,8),(mC,8),(mH,9),(kK,9),(p4,7),(pF,6),(pQ,6),(203889,6),(kI,6),(ks,6),(9701733,6),(qe,6),(mz,6),(qc,7),(k8,9),(pT,5)]
abbrev gq:=inpA 1805
abbrev gr:=[(lG,7),(57358,5),(rM,7),(pX,6),(qS,9)]
abbrev gt:=[(46171077355,10),(pW,9)]
abbrev gu:=[(kQ,7),(md,5),(57358,5),(pX,6),(mD,9),(pR,7)]
abbrev gv:=[(kQ,7),(md,5),(57358,5),(pX,6),(mD,9)]
abbrev gw:=[(37590284515,10)]
abbrev gx:=[(mE,6),(mw,9),(45108338688,6),(mq,5),(36507361314,5),(229432,5),(45097328682,7),(ni,8)]
abbrev gy:=[(46182349504,10),(48330181485,10)]
abbrev gz:=[(nt,9),(lC,10)]
abbrev h5:=[(lC,10)]
abbrev h6:=inpA 462
abbrev h7:=[(119304192,4),(me,7),(nA,7),(nP,6),(7635496960,7)]
abbrev h8:=[(mE,8)]
abbrev h9:=[(nz,6),(20406153216,6),(nP,7),(mz,7),(pN,5)]
abbrev hB:=[(nD,8)]
abbrev hC:=[(mw,8),(p8,8),(28991139867,8),(28998107163,7),(kQ,7),(nD,7),(nc,6),(pX,6),(qv,6),(pQ,6),(pR,6),(20406153216,6),(27924103194,5),(md,5),(pl,5),(mt,5),(20401094675,5),(798723,5),(11814043659,4),(pf,4),(6389784,4)]
abbrev hE:=[(pX,6),(nN,8),(46170901227,8),(28991139867,8),(ue,8),(jT,9),(mH,9),(ks,6),(pQ,6),(wp,6),(nc,6),(203889,6),(pF,6),(nD,6),(20406076627,8),(mM,9),(pt,9),(pZ,6),(nQ,10)]
abbrev hG:=[(pX,6),(nN,8),(46170901227,8),(28991139867,8),(ue,8),(jT,9),(mH,9),(ks,6),(pQ,6),(wp,6),(nc,6),(203889,6),(pF,6),(nD,6),(20406076627,8),(mM,9),(pt,9),(pZ,6),(37590284515,10)]
abbrev hH:=[(k8,9),(mH,9),(mM,9),(pt,9),(jT,9),(mF,8),(ue,8),(nN,8),(p9,8),(20406076627,8),(p8,8),(46170901227,8),(28991139867,8),(n9,7),(27917395610,7),(p6,7),(qc,7),(oN,7),(oO,7),(28998107163,7),(nn,6),(kQ,6),(oV,6),(ks,6),(kJ,6),(kI,6),(nP,6),(pZ,6),(nF,6),(wp,6),(qM,6),(mE,6),(45108338688,6),(nc,6),(pX,6),(qv,6),(pQ,6),(pR,6),(27917289114,6),(tL,6),(pF,6),(nG,6),(nz,6),(20406153216,6),(mz,6),(203889,6),(nD,6),(qh,6),(26850100800,6),(m2,5),(pT,5),(53700198450,5),(11184768,5),(27924103194,5),(11814043659,4),(2730,4),(pL,4),(pf,4),(36516274176,4),(p0,4),(6391296,4),(3640,4),(6389784,4)]
abbrev hI:=[(oK,5)]
abbrev hJ:=[(Bl,5)]
abbrev hO:=[(57358,5),(qN,5),(pm,6),(oa,7)]
abbrev hQ:=[(nc,7),(jU,10),(qN,5),(57358,5),(qX,7),(n9,7),(7989120,7),(lC,9),(pm,6)]
abbrev hU:=[(15978240,9)]
abbrev hV:=[(oZ,8)]
abbrev hW:=[(k5,8),(oa,7),(t6,7),(oZ,7),(kI,7),(oe,6),(lB,6),(pF,6),(oj,6),(n5,6),(13847808,5),(qu,5),(mq,5),(t5,5),(pL,4),(6391296,4),(1820,4),(3640,4),(6389784,4),(14683648,4)]
abbrev hX:=[(qM,6),(tL,6),(3728270,7),(qN,5),(pm,7),(10119590,5),(11184768,5)]
abbrev hY:=[(yL,9),(nc,6),(3728270,7),(oZ,7),(n9,8),(tL,6),(jU,10),(lC,9),(pm,7),(qX,7)]
abbrev hZ:=[(yL,9),(nc,6),(3728270,7),(oZ,7),(n9,8),(tL,6),(jU,10)]
abbrev hk:=[(28998217728,9)]
abbrev i0:=[(qU,7),(mv,7),(qv,7),(mD,9),(mf,8)]
abbrev i1:=[(nL,5),(20406075411,7),(yJ,7),(mf,9)]
abbrev i2:=[(22554169344,6),(mC,8),(pP,6),(nD,6),(qv,6),(1863687,5),(7518056448,5),(mv,6),(7518027783,5),(p8,8),(ol,6),(qU,7),(yH,5),(qO,5),(qL,5),(pH,5),(oh,5)]
abbrev i3:=[(22554169344,6),(mC,8),(pP,6),(nD,6),(qv,6),(1863687,5),(7518056448,5),(mv,6),(7518027783,5),(p8,8),(ol,6),(qU,7)]
abbrev i4:=[(ju,12),(ui,12),(66537905984,12),(jv,12),(jw,12),(jt,12),(33806219231,12),(jd,11),(14646775,11),(ka,10),(jc,10),(mH,9),(rW,9),(855850227,9),(m5,9),(lI,9),(63250345600,9),(jT,9),(oH,9),(pt,9),(385971671,9),(k8,9),(kK,9),(mM,9),(p3,9),(yL,9),(jU,9),(oC,9),(um,9),(56922427445,9),(p5,9),(mh,9),(ua,8),(64440483900,8),(mF,8),(t4,8),(nE,8),(ue,8),(mB,8),(38168168675,8),(20406076627,8),(nN,8),(tU,8),(mC,8),(k5,8),(rX,8),(sv,8),(n9,7),(nf,6),(ld,6),(rM,6),(ln,6),(nc,6),(nA,6),(oe,6),(lB,6),(lH,6),(kQ,6),(mE,6),(ow,6),(ol,6),(mX,6),(me,6)]
abbrev iA:=[(j9,13),(jt,12),(66537905984,12),(jv,12),(jw,12),(ju,12),(ui,12),(33806219231,12),(jd,11),(14646775,11),(nK,11),(ka,11),(ku,11),(uc,10),(46182349504,10),(jG,10),(oR,10),(jU,10),(kW,10),(48330181485,10),(ql,10),(jc,10),(j4,10),(kp,10),(k8,9),(mH,9),(kK,9),(mM,9),(pt,9),(855850227,9),(p3,9),(yL,9),(lC,9),(lI,9),(m5,9),(oC,9),(ul,9),(49404185518,9),(um,9),(56922427445,9),(p5,9),(jT,9),(mh,9),(rW,9),(oH,9),(63250345600,9),(385971671,9),(mw,9),(mG,9),(oF,9),(ug,9),(ua,8),(64440483900,8),(ni,8),(mB,8),(k5,8),(rO,8),(rQ,8),(t6,8),(mF,8),(sv,8),(qc,8),(44023585385,8)]
abbrev iB:=[(855850227,9),(46182349504,10),(oR,10),(ni,7),(14646775,11),(jd,11),(66537905984,12),(ug,9),(ql,10),(49404185518,9),(um,9),(35987263488,5),(44034162688,5),(44711280640,5),(me,6),(qb,5),(tL,6),(lC,9),(56922427445,9),(9318435,5)]
abbrev iC:=[(p5,10),(25082032151,10),(jc,10),(tU,8),(t4,8),(5453905920,5),(19634061312,5),(18543280128,5),(19629416448,5),(18538823697,5),(qQ,7),(pS,7),(pb,9),(pY,9),(j4,10),(mv,8)]
abbrev iD:=[(p5,10),(25082032151,10),(jc,10),(tU,8),(t4,8),(5453905920,5),(19634061312,5),(18543280128,5),(19629416448,5),(18538823697,5),(qQ,7),(pS,7),(pb,9),(pY,9),(j4,10)]
abbrev iE:=[(jR,11)]
abbrev iF:=[(45108169344,8),(kI,8),(nr,8)]
abbrev iG:=[(qH,5),(40802344960,5),(me,8),(nA,8),(7633661952,7),(oS,7)]
abbrev iH:=[(k8,10),(jR,10),(jT,9),(tT,9),(nI,9),(28998217728,9),(n9,8),(nN,8),(13581504,8),(qc,7),(oN,7),(kI,7),(pQ,7),(nz,7),(mz,7),(oB,7),(qh,7),(nn,6),(nP,6),(mE,6),(45108338688,6),(20406153216,6),(26850100800,6),(m2,5),(pT,5),(11184768,5),(mZ,5),(qb,5),(mq,5),(t5,5),(19332145152,5),(8788032,5),(42960161280,5),(4527168,5),(36516274176,4),(p0,4),(6391296,4),(14683648,4)]
abbrev iI:=[(mD,9),(ks,8),(lB,7),(yK,7),(md,5),(mm,5),(uo,5),(1625,5)]
abbrev iJ:=[(31138631709,9)]
abbrev iK:=[(qa,7),(qO,5),(yH,5),(22554169344,6),(mv,6),(mC,8),(qe,6)]
abbrev iL:=[(jv,12),(kC,10),(kF,11),(14646775,11),(tT,9),(qk,9),(jw,12)]
abbrev iM:=[(j9,13),(jt,12),(66537905984,12),(jv,12),(jw,12),(ju,12),(ui,12),(33806219231,12),(jd,11),(14646775,11),(ka,11),(kg,11),(nO,11),(kF,11),(16361718735,11),(ku,11),(uc,10),(jG,10),(jU,10),(kW,10),(m6,10),(jc,10),(j4,10),(kp,10),(qi,10),(oL,10),(k8,9),(mH,9),(kK,9),(mM,9),(pt,9),(855850227,9),(p3,9),(yL,9),(lC,9),(lI,9),(m5,9),(oC,9),(ul,9),(um,9),(56922427445,9),(p5,9),(jT,9),(mh,9),(rW,9),(10385895,9),(oH,9),(63250345600,9),(385971671,9),(ub,9),(30072227612,9),(mw,9),(mB,9),(k5,9),(mC,9),(oF,9),(pb,9),(qk,9),(nE,9),(ua,8),(64440483900,8),(ni,8),(rO,8)]
abbrev iN:=[(rX,9)]
abbrev iO:=[(pC,10)]
abbrev iP:=inpA 1807
abbrev iQ:=[(yL,9),(rW,9),(k5,8),(rX,8),(3728270,7),(Bp,7),(rQ,7),(238551950,7),(nf,6),(oV,6),(mU,6),(oY,6),(oe,6),(oZ,6),(lB,6),(nc,6),(n6,6),(rM,6),(oj,6),(436314138,6),(3727374,5),(Bl,5),(374956032,5),(os,5),(yH,5),(201376512,5),(pL,4),(6391296,4),(1820,4),(6389784,4)]
abbrev iR:=[(lG,7),(qk,9),(qT,8),(14646775,11),(mB,8),(m6,10),(66537905984,12),(t1,8),(pb,9),(10385895,9),(ku,11),(kF,11),(os,5),(oY,6),(pS,6),(Bl,5)]
abbrev iS:=[(nH,9),(pY,9),(pH,5),(ln,7),(40812150784,5),(me,7),(41439723520,5),(kD,9),(62292467712,9),(50176122880,10)]
abbrev iT:=[(mD,9)]
abbrev iU:=[(jt,12),(66537905984,12),(jv,12),(jw,12),(ju,12),(ui,12),(33806219231,12),(qm,12),(jd,11),(14646775,11),(ka,10),(mH,10),(jG,10),(jH,10),(m6,10),(jc,10),(46171077355,10),(qi,10),(nQ,10),(50176122880,10),(m7,10),(k8,9),(kK,9),(mM,9),(pt,9),(855850227,9),(p3,9),(yL,9),(jU,9),(lC,9),(kW,9),(lI,9),(m5,9),(oC,9),(um,9),(56922427445,9),(p5,9),(jT,9),(mh,9),(rW,9),(oH,9),(63250345600,9),(385971671,9),(wv,9),(uj,9),(mD,9),(qS,9),(nH,9),(pY,9),(kD,9),(pW,9),(62292467712,9),(p8,9),(ua,8),(64440483900,8),(mw,8),(mB,8),(k5,8),(mF,8),(sv,8),(nf,8),(mC,8),(tU,8)]
abbrev iV:=[(j9,13),(jt,12),(66537905984,12),(jv,12),(jw,12),(ju,12),(ui,12),(33806219231,12),(jd,11),(14646775,11),(ka,11),(ku,11),(uc,10),(jG,10),(jU,10),(kW,10),(jH,10),(14114165,10),(ql,10),(jc,10),(j4,10),(kp,10),(31632656192,10),(oL,10),(24702092759,10),(46892321515,10),(37590284515,10),(k8,9),(mH,9),(kK,9),(mM,9),(pt,9),(855850227,9),(p3,9),(yL,9),(lC,9),(lI,9),(m5,9),(oC,9),(ul,9),(um,9),(56922427445,9),(p5,9),(jT,9),(mh,9),(rW,9),(oH,9),(63250345600,9),(385971671,9),(mw,9),(mD,9),(oF,9),(6123543,9),(nE,9),(ua,8),(64440483900,8),(ni,8),(mB,8),(k5,8),(rO,8),(rQ,8),(t6,8),(mF,8)]
abbrev iW:=[(mD,9),(qS,9),(24702092759,10),(20406076627,8),(18253612113,5),(yK,8)]
abbrev iX:=[(mD,9),(jH,10),(14114165,10),(52613550129,7),(ql,10),(46892321515,10)]
abbrev iY:=[(14646775,11),(mD,9),(qS,9),(jH,10),(jd,11),(nQ,10),(pF,7),(uo,5),(p3,9)]
abbrev iZ:=[(20406153216,6),(oh,5),(mt,5),(pH,5),(nL,5),(qL,5),(p8,8),(qU,7)]
abbrev ia:=[(mE,7),(mz,6),(nz,7),(20406153216,6)]
abbrev ib:=[(nP,8)]
abbrev ic:=[(nN,8),(nP,7),(mE,7),(nz,6),(20406153216,6),(mz,6),(mZ,5),(pN,5),(36516274176,4),(p0,4)]
abbrev ie:=[(mM,9),(yL,9),(jU,9),(k5,8),(n9,7),(3728270,7),(oa,7),(t6,7),(oV,7),(oe,7),(n5,7),(oZ,6),(lB,6),(kI,6),(qM,6),(nc,6),(rM,6),(tL,6),(pF,6),(oj,6),(10119590,5),(13847808,5),(11184768,5),(3727374,5),(yG,5),(6293016,5),(2622090,5),(2730,4),(pL,4),(6391296,4),(1820,4),(3640,4),(6389784,4),(14683648,4)]
abbrev ig:=[(n9,7),(ni,7),(qM,7),(pF,7),(oV,6),(kI,6),(nc,6),(tL,6),(11184768,5),(11182122,5),(pl,5),(pL,5),(t5,5),(2730,4),(6391296,4),(3640,4),(6389784,4),(14683648,4)]
abbrev ii:=[(44711280640,5),(45801799680,5),(35987263488,5),(oS,7)]
abbrev ij:=[(mM,9),(yL,9),(jU,9),(k5,8),(n9,7),(3728270,7),(oa,7),(t6,7),(lB,7),(qM,7),(rM,7),(pF,7),(oV,6),(oe,6),(oZ,6),(kI,6),(nc,6),(tL,6),(oj,6),(n5,6),(10119590,5),(13847808,5),(11184768,5),(3727374,5),(yI,5),(pl,5),(yG,5),(pL,5),(mm,5),(os,5),(57358,5),(2730,4),(6391296,4),(1820,4),(3640,4),(6389784,4),(14683648,4)]
abbrev ik:=[(mM,9),(yL,9),(tL,6),(nc,6),(rM,6),(n9,7),(qN,5),(13847808,5),(lC,9),(pm,7),(qM,6)]
abbrev il:=[(57358,5),(pl,5),(oj,6),(yI,5),(436314138,6),(nc,6)]
abbrev im:=[(mM,9),(yL,9),(jU,9),(lC,9),(k5,8),(n9,7),(ni,7),(3728270,7),(oa,7),(t6,7),(14377014,6),(oV,6),(oe,6),(oZ,6),(lB,6),(kI,6),(qM,6),(nc,6),(rM,6),(tL,6),(pF,6),(oj,6),(n5,6),(10119590,5),(13847808,5),(11184768,5),(3727374,5),(11182122,5),(t5,5),(2730,4),(pL,4),(6391296,4),(1820,4),(3640,4),(6389784,4),(14683648,4)]
abbrev io:=[(469876736,5),(nf,6),(374956032,5),(436314138,6),(rQ,7)]
abbrev ip:=[(469876736,5),(nf,6),(374956032,5),(436314138,6)]
abbrev iq:=[(jU,9),(yL,9),(os,5),(yH,5),(oZ,6),(oe,6),(lC,9)]
abbrev ir:=[(mM,9),(yL,9),(jU,9),(k5,8),(n9,7),(3728270,7),(oa,7),(t6,7),(oV,6),(oe,6),(oZ,6),(lB,6),(kI,6),(qM,6),(nc,6),(rM,6),(tL,6),(pF,6),(oj,6),(n5,6),(10119590,5),(13847808,5),(11184768,5),(3727374,5),(2730,4),(pL,4),(6391296,4),(1820,4),(3640,4),(6389784,4),(14683648,4)]
abbrev it:=inpA 3983
abbrev iu:=[(kW,10)]
abbrev iv:=inpA 3279
abbrev iw:=inpA 2553
abbrev ix:=[(21480161280,5),(oh,5),(qH,5),(20406153216,6),(22554169344,6),(6124992,7)]
abbrev iy:=inpA 3855
abbrev iz:=inpA 3452
abbrev j0:=[63,lE,kk,jP,jx,jp,jk]
abbrev j1:=[63,ps,lE,kk,kf,jP,jq,jx,jp,jk]
abbrev j3:=[63,ps,lE,kk,jq,jj,jk]
abbrev j6:=[jP,jq,jx,jp,jk]
abbrev jA:=[jP,jq,jx,jp,jj]
abbrev jB:=[jq,jp]
abbrev jC:=[jP,jq]
abbrev jD:=[jp,jj]
abbrev jE:=[ps,lE,kk,kf,jP,jq,jx,jp,jk]
abbrev jF:=[63,ps,kk,qW,jP,jq,jx,jp,jj]
abbrev jI:=[63,lE,kk,kf]
abbrev jJ:=[63,ps,lE,kk,kf,jP,jx,jp,jk]
abbrev jK:=[ps,lE,kk,kf,jq,jp,jj,jk]
abbrev jL:=[63,lE,kk,kf,jP,jx,jp,jk]
abbrev jM:=[jP,jq,jj,jk]
abbrev jN:=[jP,jq,jx]
abbrev jO:=[jP,jq,jx,jj]
abbrev jS:=[63,ps,lE,kk,jq,jx,jj,jk]
abbrev jV:=[jq,jk]
abbrev jW:=[kk,kf,jq,jp,jj,jk]
abbrev jX:=[jP,jq,jj]
abbrev jf:=[jx,jp,jj,jk]
abbrev jg:=[jx,jp,jj]
abbrev ji:=[63,ps,kk,qW,kf,jP,jq,jx,jp,jj]
abbrev jl:=[jq]
abbrev jm:=[jp,jj,jk]
abbrev jn:=[jq,jp,jj]
abbrev jo:=[jP,jq,jk]
abbrev jr:=[jq,jx,jp,jj]
abbrev js:=[jP,jq,jp,jk]
abbrev jy:=[63,ps,lE,kk,kf,jP,jx,jp,jj,jk]
abbrev jz:=[63,ps,lE,kk,kf,jP,jq,jp,jj,jk]
abbrev k0:=[lE,jP,jx,jp,jk]
abbrev k3:=[63,ps,lE,kk,jq]
abbrev k4:=[63,ps,lE,kk,qW,kf,jP,jq,jx,jp,jj]
abbrev k6:=[jP]
abbrev k7:=[ps,lE,kk,qW,kf,jP,jx,jp,jj,jk]
abbrev kA:=[kk,jP,jq,jx,jp,jk]
abbrev kB:=[63,lE,kk,kf,jP,jq,jj]
abbrev kG:=[kk,jq,jx,jp]
abbrev kH:=[jj]
abbrev kL:=[63,ps,lE,kk]
abbrev kM:=[63,ps,lE,kk,qW,kf,jP,jq,jx,jp,jj,jk]
abbrev kN:=[jP,jq,jp,jj,jk]
abbrev kO:=[ps,lE,kk,qW,kf,jP,jq,jx,jp,jj,jk]
abbrev kT:=[63,lE,jP,jx,jp,jk]
abbrev kU:=[kk,jq,jp,jj,jk]
abbrev kV:=[kk,kf,jP,jq,jj]
abbrev kY:=[63,ps,lE,kk,qW,kf,jP,jq,jp,jj,jk]
abbrev kZ:=[63,ps,lE,kk,qW,kf,jq,jx,jp,jj,jk]
abbrev kb:=[63,ps,lE,kk,kf,jq,jp,jj,jk]
abbrev kc:=[63,ps,lE,kk,jq,jx,jp,jj,jk]
abbrev kd:=[kk,jq,jx,jp,jk]
abbrev ke:=[63,kk,qW,jP,jq,jx,jp,jj]
abbrev kh:=[ps,lE,kk,jP,jq,jx,jp,jk]
abbrev kl:=[kk,qW,jP,jq,jx,jp,jj]
abbrev km:=[63,lE,kk,kf,jP,jq,jx,jj]
abbrev kn:=[jP,jx]
abbrev kq:=[lE,kk,jP,jq,jx,jp,jk]
abbrev kr:=[ps,kk,kf,jq,jp,jj,jk]
abbrev kt:=[jq,jp,jj,jk]
abbrev kv:=[jP,jx,jp,jk]
abbrev kw:=[qW,jP,jq,jx,jp,jj]
abbrev ky:=[kk,jq,jx,jp,jj,jk]
abbrev kz:=[jP,jq,jx,jp]
abbrev lD:=[kk,kf,jq,jp]
abbrev la:=[jP,jp,jk]
abbrev lc:=[jq,jp,jk]
abbrev lh:=[jP,jq,jp]
abbrev li:=[63,ps,kk,qW,kf,jP,jq,jp,jj,jk]
abbrev lj:=[63,ps,kk,qW,kf,jq,jx,jp,jj,jk]
abbrev ll:=[63,ps,lE,qW,kf,jP,jq,jp,jj,jk]
abbrev lm:=[63,ps,lE,kk,jq,jj]
abbrev lv:=[kk,jx,jp]
abbrev m9:=[lE,kk,kf]
abbrev mI:=[ps,lE,kk,qW]
abbrev mJ:=[lE,kk,kf,jP,jq,jj]
abbrev mN:=[kk,jq,jp]
abbrev mT:=[kk,jp]
abbrev mW:=[jq,jx,jp,jj,jk]
abbrev mk:=[jp]
abbrev ml:=[63,ps,lE,kk,kf]
abbrev mo:=[jj,jq,jp]
abbrev mr:=[jP,jk]
abbrev mu:=[kk]
abbrev my:=[jp,jq]
abbrev n0:=[jp,jk]
abbrev nU:=[jj,jP,jq,jx]
abbrev nV:=[jP,jx,jp,jj]
abbrev nW:=[jk]
abbrev nX:=[jk,jq]
abbrev nY:=[jp,jP,jq,jk]
abbrev nZ:=[jP,jq,jp,jj]
abbrev nl:=[jj,jk]
abbrev nm:=[63,kk,kf]
abbrev o4:=[63,ps,lE,kk,qW]
abbrev o7:=[jk,jP,jq]
abbrev o8:=[jj,jP,jq]
abbrev oQ:=[63,lE,kk]
abbrev ob:=[kk,jP,jq,jj]
abbrev on:=[ps,lE,kk]
abbrev oq:=[kk,kf]
abbrev pd:=[jq,jP,jx]
abbrev ph:=[63,ps,kk]
abbrev pp:=[lE,kk]
abbrev qs:=[lE,kk,qW]
abbrev rU:=[jx,jP]
abbrev rV:=[jx,jp]
abbrev rg:=[jx,jj]
abbrev rh:=[kf]
abbrev ri:=[63,kk]
abbrev sX:=[kk,qW]
abbrev sx:=[qW]
abbrev wE:List St:=(Rt kC qJ eo au lA mV 0x259658a29658e3 10).flatMap (kidsL kC lA mV 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bu:(Rt kC qJ eo au lA mV 0x259658a29658e3 10).all (fun s=>!isGoalW qJ s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bt:(wE.take 15).all (Fn kC qJ pI lA mV 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bs:(wE.drop 15).all (Fn kC qJ pI lA mV 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lR:((((((((((checkNodeS ln 2952921088 51573235712 oc 0 0 5 [])&&(chkTr (unpackSw 0x75071264e6d168f60d44a40c3483cb3893078e28a21441045d6596) nn ln INP_ALL cZ))&&(chkTr (unpackSw 0x4503103512e21a425f2211e32a08c47868418037c58820455d64964d775c61c65d) kQ nn INP_ALL b9))&&(chkTr (unpackSw 0x10a0890c814c00b0474083893c744c30a34b2872471888968158548d87977d359455371c6da61a) oV kQ INP_ALL bG))&&((((chkTr (unpackSw 0x11d0dc15e4d505b6431c97e134f019) mU oV INP_ALL ca)&&(chkTr (unpackSw 0x28c71e1068a45984121cc65e0467e44d835218c61e0067a4498312) ld mU INP_ALL cK))&&(chkTr (unpackSw pk) mX ld INP_ALL bH))&&(chkTr (unpackSw 0x6838e374515d5d72cb4516016c4642) mv mX INP_ALL cL)))&&((((checkNodeS np 1077936148 30068178953 od 32 32 6 el)&&(chkTr (unpackSw 0x11008f0ce15201104d40e3cd2a22212602e41a31df8968158548d87977d359355349471c6da61a) 7989120 np ad bp))&&(bp.all (fun a=>ae.contains a)))&&(checkNodeS pB 67108928 50332032 255 0 0 4 [])))&&((((chkTr (unpackSw 0x718a30948b60878c0481dc35b4dd7de08c2223a152369e8240ca3cc54584610628c4245a471e89214c5e4) ot pB af bI)&&(bI.all (fun a=>ao.contains a)))&&(chkTr (unpackSw 0x7c28c68857818448034c25c6585481544503) oW ot af bJ))&&(bJ.all (fun a=>af.contains a))))&&(((((((checkNodeS 2730 546 2184 511 0 0 3 [])&&(checkNodeS n2 536871458 167774344 oc ou 2209 6 em))&&(chkTr (unpackSw 0x1c905b15e0dc09a11d0196557586d66947176133554583d63944173137e1) ld n2 af a9))&&(a9.all (fun a=>af.contains a)))&&((((chkTr (unpackSw tF) nd ld af bd)&&(bd.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x1d52e128319b24f65375f7016cd7d888685258254e0d1) ms nd ag a3))&&(a3.all (fun a=>af.contains a))))&&((((chkTr (unpackSw 0x5146a080e09a2083827648d215264e7c27238911115536df84d0d92473c160d781) pG ms ai bf)&&(bf.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x1ce2d224f21029118d0601640e10a212301f6547586d56967176134e05e45625215a349f) qH oW ad bq))&&(bq.all (fun a=>af.contains a))))&&((((chkTr (unpackSw 0x21a030849460e79a0451e334b4d76517dd2213a16a10c52513dd5576e384b2e4464764) pH pB ai bI)&&(chkTr (unpackSw 0x1cc66476072361f6e26a14d8046352) mY ot af bJ))&&(chkTr (unpackSw 0x2da29d1dc25e19921b44e3508dc89d7de85a79981b5d44d6142044) nq mY aq bK))&&(bK.all (fun a=>af.contains a)))))&&(((((((chkTr (unpackSw 0x7586137176546d66954583134173543d6395) mZ nq ah aX)&&(aX.all (fun a=>aq.contains a)))&&(chkTr (unpackSw 0x4c45c55424865815036427416c46057066831e22e32601a429f2217d08d184e79288d80f044350) md mZ ae aX))&&(aX.all (fun a=>ah.contains a)))&&((((chkTr (unpackSw 0x1170960d51580130543902972152562d81931d48978168558d87937d469c) qu md ah aY)&&(aY.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x55048d5114ce58f5d208526219f2231e02a12e469d) 21480161280 qu ad br))&&(br.all (fun a=>ah.contains a))))&&((((checkNodeS j7 2151694336 21476483072 qI 32 34 7 en)&&(aC.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x20b8234ce5115d258f55048d08569d) j7 j7 ay c2))&&(c2.all (fun a=>aC.contains a))))&&((((chkTr (unpackSw 0x65b4644233613e23a031f1c90434d5) j7 j7 az a4)&&(a4.all (fun a=>ay.contains a)))&&(chkTr (unpackSw 0x1034153973d64583133542898a171b) j7 j7 au bL))&&(bL.all (fun a=>az.contains a)))))&&(((((((chkTr (unpackSw 0x51620a08439082269c) nr j7 au c3)&&(c3.all (fun a=>au.contains a)))&&(chkTr (unpackSw 0x1ce2d225020f29118d6547586d6695717613) pl oW ad bq))&&(chkTr (unpackSw 0xe201f1641230a1060) 10740080640 pl ad bM))&&((((bM.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x2ce2881da26019420240e35e3e43183868de89a7dd85a79780565c6166845944d6501102044) 27917393920 mY ai bK))&&(checkNodeS oX 545260032 136316928 511 0 0 4 []))&&(chkTr (unpackSw 0x2ce2881da26019420240e35e3e43183868de89a7dd85a79780565c6166845c65824c4545495503104044003) 15032442880 oX ai bs)))&&((((bs.all (fun a=>af.contains a))&&(checkNodeS kC qJ pI lA mV 0x259658a29658e3 10 eo))&&(au.all (fun a=>ad.contains a)))&&(au.all (fun a=>ai.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma wB:X ln INP_ALL 5:=O (G (G (G lR))) J (by decide +kernel)
lemma rY:X nn INP_ALL 5:=U _ (H (G (G lR))) (Y 3252 wB)
lemma qn:X kQ INP_ALL 5:=U _ (F (G (G lR))) (Y 2726 rY)
lemma qZ:X oV INP_ALL 5:=U _ (I (G (G lR))) (Y 1637 qn)
lemma ut:X mU INP_ALL 5:=U _ (G (H (G lR))) (Y 1675 qZ)
lemma sy:X ld INP_ALL 5:=U _ (H (H (G lR))) (Y 1818 ut)
lemma u8:X mX INP_ALL 5:=U _ (F (H (G lR))) (Y 2842 sy)
lemma rj:X mv INP_ALL 5:=U _ (I (H (G lR))) (Y 2424 u8)
lemma sB:X np ae 6:=O (G (F (G lR))) (E (Y 4094 rj) J) (by decide +kernel)
lemma wF:X 7989120 ad 6:=U _ (H (F (G lR))) (Z (F (F (G lR))) sB)
lemma wC:X pB ao 4:=O (I (F (G lR))) J (by decide +kernel)
lemma uu:X ot af 4:=U _ (G (I (G lR))) (Z (H (I (G lR))) wC)
lemma sC:X oW af 4:=U _ (F (I (G lR))) (Z (I (I (G lR))) uu)
lemma rZ:X 2730 INP_ALL 3:=O (G (G (H lR))) J (by decide +kernel)
lemma sY:X n2 af 6:=O (H (G (H lR))) (E sC (E (Y 4093 rZ) J)) (by decide +kernel)
lemma uv:X ld af 6:=U _ (F (G (H lR))) (Z (I (G (H lR))) sY)
lemma sZ:X nd af 6:=U _ (G (H (H lR))) (Z (H (H (H lR))) uv)
lemma uw:X ms ag 6:=U _ (F (H (H lR))) (Z (I (H (H lR))) sZ)
lemma yM:X pG ai 6:=U _ (G (F (H lR))) (Z (H (F (H lR))) uw)
lemma s7:X qH ad 4:=U _ (F (F (H lR))) (Z (I (F (H lR))) sC)
lemma wG:X pH ai 4:=U _ (G (I (H lR))) (Z (H (I (G lR))) wC)
lemma u9:X mY af 4:=U _ (H (I (H lR))) (Z (I (I (G lR))) uu)
lemma va:X nq aq 4:=U _ (F (I (H lR))) (Z (I (I (H lR))) u9)
lemma s3:X mZ ah 4:=U _ (G (G (F lR))) (Z (H (G (F lR))) va)
lemma qw:X md ae 4:=U _ (F (G (F lR))) (Z (I (G (F lR))) s3)
lemma s4:X qu ah 4:=U _ (G (H (F lR))) (Z (H (H (F lR))) qw)
lemma s5:X 21480161280 ad 4:=U _ (F (H (F lR))) (Z (I (H (F lR))) s4)
lemma Br:X j7 aC 7:=O (G (F (F lR))) (E (Z (H (F (F lR))) s5) J) (by decide +kernel)
lemma s6:X j7 ay 7:=U _ (F (F (F lR))) (Z (I (F (F lR))) Br)
lemma vb:X j7 az 7:=U _ (G (I (F lR))) (Z (H (I (F lR))) s6)
lemma wD:X j7 au 7:=U _ (F (I (F lR))) (Z (I (I (F lR))) vb)
lemma Bv:X nr au 7:=U _ (G (G (I lR))) (Z (H (G (I lR))) wD)
lemma sD:X pl ad 4:=U _ (F (G (I lR))) (Z (I (F (H lR))) sC)
lemma vd:X 10740080640 ad 4:=U _ (I (G (I lR))) (Z (G (H (I lR))) sD)
lemma Bw:X 27917393920 ai 4:=U _ (H (H (I lR))) (Z (I (I (H lR))) u9)
lemma vc:X oX af 4:=O (F (H (I lR))) J (by decide +kernel)
lemma wH:X 15032442880 ai 4:=U _ (I (H (I lR))) (Z (G (F (I lR))) vc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bx:X kC au 10:=O (H (F (I lR))) (E (Z (F (F (I lR))) wF) (E (Z (I (F (I lR))) yM) (E (Z (F (F (I lR))) s7) (E (Z (I (F (I lR))) wG) (E Bv (E wD (E (Z (F (F (I lR))) vd) (E (Z (I (F (I lR))) Bw) (E (Z (I (F (I lR))) wH) J))))))))) (expandR kC qJ pI lA mV 7 (Rt kC qJ eo au lA mV 0x259658a29658e3 10) Bu (all_first wE (Fn kC qJ pI lA mV 9) 15 Bt Bs))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lS:((((((((((chkTr (unpackSw ly) jQ kC aW cb)&&(cb.all (fun a=>au.contains a)))&&(checkNodeS ko o9 ov le 32 32 11 c4))&&(chkTr (unpackSw 0x5584925244c659e5cc3d239f3414194470e401f0a106111b14924c2221e429c82089a6de69a) 44711280640 qu ak br))&&((((chkTr (unpackSw 0x65c3502e42a31e226022119f0444d6) mY nq aq aX)&&(checkNodeS ns 1610613312 43100669952 oc ou 2210 7 ep))&&(aA.all (fun a=>ak.contains a)))&&(aA.all (fun a=>aq.contains a))))&&((((chkTr (unpackSw 0x5984120dc01909b05a11e15d28c8a4) ks ns aE aL)&&(aL.all (fun a=>aA.contains a)))&&(chkTr (unpackSw 0x2c62841c524218320141035030f8de89c7dd85a79b81971a65c5964d6495102044) oY ks aB aL))&&(aL.all (fun a=>aE.contains a))))&&((((chkTr (unpackSw 0x5965544945d42842032421852c11c61020c60061424103ce30e44e89c81b85a79d8d97de71a6de61e75a) rJ ks aB aL)&&(chkTr (unpackSw 0x59050d54f4915d24ce2842012431852c61c21030c142239f3e132346436089f82285f71c6996d9) oe ks aB aL))&&(chkTr (unpackSw 0x1060810c114141238d3cd44d29e21925b2dc19d1da8988138558d67977d45965165535d371c69c6d9759) mU ns aB aL))&&(checkNodeS pC 339739158 171443592 jb lP 9054370 10 er)))&&(((((((checkNodeS ko o9 ov le 32 32 11 es)&&(chkTr (unpackSw 0x2d62981d42571932154624243603e331f3a18dc89e7da85d79981b5d7596144104) oZ ld ah bd))&&(chkTr (unpackSw 0x54b4875094c858a5cc3c53013833424044468636dd) oe oZ af aP))&&(aP.all (fun a=>ah.contains a)))&&((((chkTr (unpackSw 0x6547587176136d6695) lF ot af bJ)&&(chkTr (unpackSw 0x1c97c38028c68858447814c25035c658554448104334f65b) pJ lF af aQ))&&(aQ.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x10a0890cb14c0070484163953d74583133548a271c) 25776096768 md af aY)))&&((((checkNodeS tG 2151678464 30068442496 134217727 ou wn 6 et)&&(chkTr (unpackSw 0x1c97c38028c68858447814d534f65b) yG lF af aQ))&&(chkTr (unpackSw 0x5414835044c25855c63cd30f0c300325f1a12221e02a32e48617a16d961b) kQ oZ ae aP))&&(chkTr (unpackSw mK) lG kQ ae bg)))&&((((bg.all (fun a=>ae.contains a))&&(chkTr (unpackSw 0x804708a0c910b14c30e39049451661a69c7a0822) ow lG af cc))&&(cc.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x7467056426c46016835c65854c2544481503) 42949675560 mY af bK))))&&(((((((chkTr (unpackSw tH) 45097159338 ow af c5)&&(c5.all (fun a=>af.contains a)))&&(checkNodeS pK 2684355106 43117447304 j8 jk 35996448995 8 eu))&&(chkTr (unpackSw ox) nt pK af cd))&&((((cd.all (fun a=>af.contains a))&&(chkTr (unpackSw 0x1ce20f2d129225018d8e35d714575d) mw nt ad ce))&&(ce.all (fun a=>af.contains a)))&&(chkTr (unpackSw m0) oy mw af bN)))&&((((bN.all (fun a=>ad.contains a))&&(checkNodeS 32220120990 2151678486 30068442504 jY jk 34939742498 9 ev))&&(chkTr (unpackSw tI) oY n2 af a9))&&(chkTr (unpackSw 0x75260d71064e6d168f2d81932961d42572158a2104) 15267267456 j7 aF a4)))&&((((chkTr (unpackSw 0x10a08b0c914c00704841c39d3db45e31935a28920a8a282259b51c55d5de4994da) 13086229248 md af aY)&&(checkNodeS 12483 4162 8321 511 0 0 4 []))&&(chkTr (unpackSw 0xb04a0870c810914c18920b3173563933d441545849551761d65c69d7a37e2823) 6293016 12483 af bO))&&(bO.all (fun a=>ae.contains a)))))&&(((((((chkTr (unpackSw 0x20b3914c25445055835c648105a0dc09d11b15e01969d823) 201327372 6293016 af c6)&&(c6.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x2cb20b1450856547576d66987156133544553d63974183138e3823) oV n2 af a9))&&(chkTr (unpackSw 0x8098cc4d665c7ca0441e235059671c8a210428a41084a787) nu ms ag bf))&&((((chkTr (unpackSw 0x20168709f81951338d2857051232426c80e085a5543ce1e064219f6012c6746164) o0 nu ao cf)&&(cf.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0xb18a30a48960878c05d1dc35c4db7de08520438b50569d8060d125054b8521178981582d2) rJ o0 af bt))&&(bt.all (fun a=>ao.contains a))))&&((((chkTr (unpackSw 0x50c68a80b0883875e47628e31602cb45f4e36567d70631cb35370488540155f6d08410d32473cd48160d781) mU ms af bf)&&(checkNodeS pC 339739158 171443592 jb jk 37086701858 9 ew))&&(checkNodeS ko o9 ov le kR 0x8669a68e4921 11 ex))&&(aF.all (fun a=>af.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma yN:X jQ aW 10:=U _ (G (G (G lS))) (Z (H (G (G lS))) Bx)
lemma B4:T ko aW 11 []:=N (F (G (G lS))) (E yN J) (by decide +kernel)
lemma ve:X 44711280640 ak 4:=U _ (I (G (G lS))) (Z (I (H (F lR))) s4)
lemma yO:X mY aq 4:=U _ (G (H (G lS))) (Z (H (G (F lR))) va)
lemma ux:X ns aA 7:=O (H (H (G lS))) (E (Z (F (H (G lS))) ve) (E (Z (I (H (G lS))) yO) J)) (by decide +kernel)
lemma rk:X ks aE 7:=U _ (G (F (G lS))) (Z (H (F (G lS))) ux)
lemma By:X oY aB 7:=U _ (F (F (G lS))) (Z (I (F (G lS))) rk)
lemma Bz:X rJ aB 7:=U _ (G (I (G lS))) (Z (I (F (G lS))) rk)
lemma BA:X oe aB 7:=U _ (H (I (G lS))) (Z (I (F (G lS))) rk)
lemma yP:X mU aB 7:=U _ (F (I (G lS))) (Z (H (F (G lS))) ux)
lemma BB:X pC aB 10:=O (I (I (G lS))) (E By (E Bz (E BA (E yP J)))) (by decide +kernel)
lemma B2:T ko aB 11 kH:=N (G (G (H lS))) (E BB J) (by decide +kernel)
lemma r3:X oZ ah 6:=U _ (H (G (H lS))) (Z (H (H (H lR))) uv)
lemma uy:X oe af 6:=U _ (F (G (H lS))) (Z (I (G (H lS))) r3)
lemma rl:X lF af 4:=U _ (G (H (H lS))) (Z (I (I (G lR))) uu)
lemma wJ:X pJ af 4:=U _ (H (H (H lS))) (Z (F (H (H lS))) rl)
lemma yQ:X 25776096768 af 4:=U _ (I (H (H lS))) (Z (H (H (F lR))) qw)
lemma wK:X tG af 6:=O (G (F (H lS))) (E rl (E yQ J)) (by decide +kernel)
lemma vf:X yG af 4:=U _ (H (F (H lS))) (Z (F (H (H lS))) rl)
lemma s8:X kQ ae 6:=U _ (F (F (H lS))) (Z (I (G (H lS))) r3)
lemma s9:X lG ae 6:=U _ (I (F (H lS))) (Z (G (I (H lS))) s8)
lemma yR:X ow af 6:=U _ (H (I (H lS))) (Z (F (I (H lS))) s9)
lemma BC:X 42949675560 af 4:=U _ (I (I (H lS))) (Z (I (I (H lR))) u9)
lemma BD:X 45097159338 af 6:=U _ (G (G (F lS))) (Z (H (G (F lS))) yR)
lemma yS:X pK af 8:=O (F (G (F lS))) (E u9 (E sC (E BC (E uu (E sY (E BD J)))))) (by decide +kernel)
lemma wI:X nt af 8:=U _ (I (G (F lS))) (Z (G (H (F lS))) yS)
lemma q8:X mw ad 8:=U _ (H (H (F lS))) (Z (F (H (F lS))) wI)
lemma BE:X oy af 8:=U _ (I (H (F lS))) (Z (G (F (F lS))) q8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yX:X 32220120990 af 9:=O (H (F (F lS))) (E uy (E wJ (E wK (E vf (E yR (E BE J)))))) (by decide +kernel)
lemma wO:X oY af 6:=U _ (F (F (F lS))) (Z (I (G (H lR))) sY)
lemma yY:X 15267267456 aF 7:=U _ (I (F (F lS))) (Z (H (I (F lR))) s6)
lemma yZ:X 13086229248 af 4:=U _ (G (I (F lS))) (Z (H (H (F lR))) qw)
lemma wL:X 12483 ae 4:=O (H (I (F lS))) J (by decide +kernel)
lemma wM:X 6293016 af 4:=U _ (F (I (F lS))) (Z (I (I (F lS))) wL)
lemma wN:X 201327372 af 4:=U _ (G (G (I lS))) (Z (H (G (I lS))) wM)
lemma yU:X oV af 6:=U _ (F (G (I lS))) (Z (I (G (H lR))) sY)
lemma yT:X nu ag 6:=U _ (I (G (I lS))) (Z (H (F (H lR))) uw)
lemma vg:X o0 ao 6:=U _ (G (H (I lS))) (Z (H (H (I lS))) yT)
lemma yV:X rJ af 6:=U _ (F (H (I lS))) (Z (I (H (I lS))) vg)
lemma yW:X mU af 6:=U _ (G (F (I lS))) (Z (H (F (H lR))) uw)
lemma vh:X pC af 9:=O (H (F (I lS))) (E yU (E wN (E wO (E yV (E yW (E uy J)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma B0:T ko aF 11 jD:=N (F (F (I lS))) (E (Z (I (F (I lS))) yX) (E (Z (I (F (I lS))) wO) (E (Z (I (F (I lS))) uy) (E yY (E (Z (I (F (I lS))) yZ) (E (Z (I (F (I lS))) wJ) (E (Z (I (F (I lS))) wN) (E (Z (I (F (I lS))) vh) J)))))))) (by decide +kernel)
abbrev wP:List St:=(Rq ko o9 eD af jr le 0x820820820820820820820 0x8a49a69a68668a4921866 11).flatMap (kidsL ko le 0x820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BW:(Rq ko o9 eD af jr le 0x820820820820820820820 0x8a49a69a68668a4921866 11).all (fun s=>!isGoalW o9 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BV:(wP.take 12).all (Fn ko o9 ov le 0x820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BU:(wP.drop 12).all (Fn ko o9 ov le 0x820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lT:((((((((((chkTr (unpackSw 0x8439020a82251669c) nr j7 az bL)&&(chkTr (unpackSw 0x8440b38a3c944c30734882251669c) 27924104832 j7 az bL))&&(checkNodeS kC qJ pI lA mx 596256994 10 ey))&&(az.all (fun a=>ah.contains a)))&&((((az.all (fun a=>ai.contains a))&&(chkTr (unpackSw n3) jQ kC aR bD))&&(bD.all (fun a=>az.contains a)))&&(chkTr (unpackSw tI) nv pK af cd)))&&((((chkTr (unpackSw 0x10a0890cb14c00704841c39b3dd45e31935a8a259d51b55c5de4994da71c) 26172458496 md af aY)&&(checkNodeS kC qJ pI lA 0 0 9 []))&&(checkNodeS jQ wo tJ lA 32 33 9 ez))&&(checkNodeS kC qJ pI lA 32 36 9 eA)))&&((((checkNodeS jQ wo tJ lA 32 33 9 eB)&&(chkTr (unpackSw 0x1c92c905b15a0dc09e11d0196557546d66987176133544583d63954173134d55d57e18e1) 204473088 oW af bq))&&(checkNodeS pL 33296 66568 511 0 0 4 []))&&(chkTr (unpackSw 0x10a0890cb14c0070484163953d745831335429c21b25d2de1991da89c81b85d8de7997da) 408946176 pL af a5)))&&(((((((a5.all (fun a=>ae.contains a))&&(checkNodeS jQ wo tJ lA kR 0x9249249248a2 9 eC))&&(af.all (fun a=>a==jx||aF.contains a)))&&(jr.all (fun r=>[jx,jq,jp,jj].contains r)))&&((((af.all (fun a=>a==jj||aW.contains a))&&(jn.all (fun r=>mo.contains r)))&&(af.all (fun a=>a==jp||aB.contains a)))&&(jB.all (fun r=>my.contains r))))&&((((af.all (fun a=>a==jq||aR.contains a))&&(chkTr (unpackSw 0x8520b39151769d823) 28353496730 nv af c7))&&(c7.all (fun a=>af.contains a)))&&(checkNodeS ko o9 ov le 0x820820820820820820820 0x8a49a69a68668a4921866 11 eD)))&&((((chkTr (unpackSw 0x10641228c8a459871e) nx ko af c8)&&(c8.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x2e42a31e226019f2214464053443c230138365c4d6) tK nx aj cg))&&(cg.all (fun a=>af.contains a)))))&&(((((((chkKill tK 11 14 bu)&&(bu.all (fun a=>aj.contains a)))&&(checkNodeS lw 3221225538 129 255 0 0 4 []))&&(chkTr (unpackSw 0x41853044826067830501d13444c46527cf08a20b38551168c80b0d62576d885111829d40659271e88c764) mm lw ae bv))&&((((bv.all (fun a=>ao.contains a))&&(chkTr (unpackSw kS) qK mm ae aG))&&(aG.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x1c05d09e0d911a15b1991da21b25c29d2de31035139249c4dd51e55959a5db7a27e3824) rK qK aq bh)))&&((((bh.all (fun a=>ae.contains a))&&(chkTr (unpackSw oz) pD rK aq bP))&&(bP.all (fun a=>aq.contains a)))&&(chkTr (unpackSw 0x75262471264c6d86862d11a32921d225720544d31f4243633d33818e37a08548025d3494594504141002102) 35987263488 pD ak bQ)))&&((((bQ.all (fun a=>aq.contains a))&&(checkNodeS kJ 3221226050 8589934729 oc 0 0 6 []))&&(chkTr (unpackSw 0x1c42c22452062811830451440c108565c75c6dd69d7193564543d73984133154e25e056352459f4a17df8e3861) lB kJ ae aN))&&(aN.all (fun a=>af.contains a)))))&&(((((((chkTr (unpackSw lf) kI lB ah aP)&&(aP.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x55c49951b4da59d5de0dc01909b05a11d15e85c79981b7da89d8de) n4 kI aq aM))&&(aM.all (fun a=>ah.contains a)))&&((((chkTr (unpackSw oz) rL n4 aq aM)&&(aM.all (fun a=>aq.contains a)))&&(chkTr (unpackSw 0x2e419f2a31e0262221) 53435633664 rL aq ch))&&(ch.all (fun a=>aq.contains a))))&&((((checkNodeS pM 1879216128 60280602624 ja mx 595998947 8 eE)&&(chkTr (unpackSw 0xc05e0860d21181641d920c24d2932df35c3924164624994da51e55c59a5e061f65b6a46e271e7617e18a4) 687868480 12483 ak bO))&&(chkTr (unpackSw 0x11e0920cc02405841938d3c746431f35329d21925d2de1a31d789b81f8597d559c51b55d5de4994dd71a699) 553785408 mm ak aG))&&(checkNodeS ny 1879216704 60280605696 je kR 0x9658e3962961 10 eF)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma y0:X nr az 7:=U _ (G (G (G lT))) (Z (I (I (F lR))) vb)
lemma y1:X 27924104832 az 7:=U _ (H (G (G lT))) (Z (I (I (F lR))) vb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y2:X kC az 10:=O (F (G (G lT))) (E y0 (E (Z (I (G (G lT))) r3) (E vb (E y1 (E (Z (G (H (G lT))) yM) J))))) (by decide +kernel)
lemma y3:X jQ aR 10:=U _ (H (H (G lT))) (Z (F (H (G lT))) y2)
lemma BY:T ko aR 11 jg:=N (F (G (G lS))) (E y3 J) (by decide +kernel)
lemma y5:X nv af 8:=U _ (I (H (G lT))) (Z (G (H (F lS))) yS)
lemma y4:X 26172458496 af 4:=U _ (G (F (G lT))) (Z (H (H (F lR))) qw)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BF:X kC az 9:=O (H (F (G lT))) J (by decide +kernel)
lemma BG:X jQ aR 9:=U _ (H (H (G lT))) (Z (F (H (G lT))) BF)
lemma BR:T jQ aR 9 []:=rootFree_of_subRefuteFrom _ BG
lemma BP:T jQ aB 9 jl:=N (F (F (G lT))) (E yP J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BH:X kC au 9:=O (I (F (G lT))) (E (Z (I (F (I lR))) wH) J) (by decide +kernel)
lemma BI:X jQ aW 9:=U _ (G (G (G lS))) (Z (H (G (G lS))) BH)
lemma BN:T jQ aW 9 jB:=rootFree_of_subRefuteFrom _ BI
lemma BL:T jQ aF 9 jn:=N (G (I (G lT))) (E yY J) (by decide +kernel)
lemma BJ:X 204473088 af 4:=U _ (H (I (G lT))) (Z (I (F (H lR))) sC)
lemma r4:X pL ae 4:=O (F (I (G lT))) J (by decide +kernel)
lemma BK:X 408946176 af 4:=U _ (I (I (G lT))) (Z (G (G (H lT))) r4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BM:T jQ af 9 jr:=N (H (G (H lT))) (E wK (E yW (E uu (E yQ (E yZ (E y4 (E BJ (E BK J)))))))) (by decide +kernel)
lemma BO:T jQ af 9 jn:=B jx (F (G (H lT))) BL (rootFree_reqMono (I (G (H lT))) BM)
lemma BQ:T jQ af 9 jB:=B jj (G (H (H lT))) BN (rootFree_reqMono (H (H (H lT))) BO)
lemma BS:T jQ af 9 jl:=B jp (F (H (H lT))) BP (rootFree_reqMono (I (H (H lT))) BQ)
lemma BT:T jQ af 9 []:=B jq (G (F (H lT))) BR BS
lemma y6:X jQ af 9:=subRefuteFrom_of_rootFree BT
lemma BX:X 28353496730 af 8:=U _ (H (F (H lT))) (Z (F (F (H lT))) y5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BZ:T ko af 11 jr:=N (I (F (H lT))) (E vf (E yX (E vh (E wO (E uy (E y5 (E y4 (E y6 (E sC (E wN (E wJ (E wM (E yV (E BX J)))))))))))))) (expandR ko o9 ov le 0x820820820820820820820 8 (Rq ko o9 eD af jr le 0x820820820820820820820 0x8a49a69a68668a4921866 11) BW (all_first wP (Fn ko o9 ov le 0x820820820820820820820 10) 12 BV BU))
lemma B1:T ko af 11 jg:=B jq (G (F (H lT))) BY BZ
lemma B3:T ko af 11 jD:=B jx (F (G (H lT))) B0 B1
lemma B5:T ko af 11 kH:=B jp (F (H (H lT))) B2 B3
lemma B6:T ko af 11 []:=B jj (G (H (H lT))) B4 B5
lemma y7:X ko af 11:=subRefuteFrom_of_rootFree B6
lemma vi:X nx af 11:=U _ (G (I (H lT))) (Z (H (I (H lT))) y7)
lemma B7:X tK aj 11:=U _ (F (I (H lT))) (Z (I (I (H lT))) vi)
lemma LA:T ja bu 14 [63,ps,lE,kk,qW,jP,jq,jx,jp,jj]:=killP (G (G (F lT))) (Z (H (G (F lT))) B7)
lemma vj:X lw ao 4:=O (F (G (F lT))) J (by decide +kernel)
lemma pA:X mm ae 4:=U _ (I (G (F lT))) (Z (G (H (F lT))) vj)
lemma sE:X qK ae 4:=U _ (H (H (F lT))) (Z (F (H (F lT))) pA)
lemma vk:X rK aq 4:=U _ (I (H (F lT))) (Z (G (F (F lT))) sE)
lemma vl:X pD aq 4:=U _ (H (F (F lT))) (Z (F (F (F lT))) vk)
lemma wS:X 35987263488 ak 4:=U _ (I (F (F lT))) (Z (G (I (F lT))) vl)
lemma q9:X kJ af 6:=O (H (I (F lT))) J (by decide +kernel)
lemma rm:X lB ae 6:=U _ (F (I (F lT))) (Z (I (I (F lT))) q9)
lemma qx:X kI ah 6:=U _ (G (G (I lT))) (Z (H (G (I lT))) rm)
lemma wQ:X n4 aq 6:=U _ (F (G (I lT))) (Z (I (G (I lT))) qx)
lemma wR:X rL aq 6:=U _ (G (H (I lT))) (Z (H (H (I lT))) wQ)
lemma B8:X 53435633664 aq 6:=U _ (F (H (I lT))) (Z (I (H (I lT))) wR)
lemma wT:X pM aA 8:=O (G (F (I lT))) (E (Z (F (H (G lS))) ve) (E (Z (F (H (G lS))) wS) (E (Z (I (H (G lS))) vk) (E (Z (I (H (G lS))) B8) (E (Z (I (H (G lS))) vl) J))))) (by decide +kernel)
lemma B9:X 687868480 ak 4:=U _ (H (F (I lT))) (Z (I (I (F lS))) wL)
lemma Ca:X 553785408 ak 4:=U _ (F (F (I lT))) (Z (F (H (F lT))) pA)
lemma vm:X ny aA 10:=O (I (F (I lT))) (E wT (E (Z (I (H (G lS))) vk) (E ux (E (Z (F (H (G lS))) B9) (E (Z (I (H (G lS))) wR) (E (Z (I (H (G lS))) wQ) (E (Z (F (H (G lS))) Ca) (E (Z (I (H (G lS))) yO) J)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lU:((((((((((chkKill ny 10 14 aA)&&(chkTr (unpackSw oA) k8 ny aS bR))&&(bR.all (fun a=>aA.contains a)))&&(chkKill k8 10 14 aS))&&((((chkTr (unpackSw 0x6988130972143968d915d2da45c7c704b34a88140484d) oB ms ah bf)&&(chkTr (unpackSw 0x5d755775d6dd2cb24b8e38631450c54513d1) nz oB ah bS))&&(bS.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0xe05008f0cd1111521881ca3103504944d661a65c7a07e2) 57358 qK ad bh)))&&((((chkTr (unpackSw 0xe18230849461a7a00481ce08f20f0d02501112911522d2) mt lw ai bv)&&(chkTr (unpackSw 0x7c230f61b49518978302140f71b5952898a110344f75b5d52c98c3161844) qL mt ai bT))&&(bT.all (fun a=>ai.contains a)))&&(checkNodeS lH 2147532806 12884910088 oc og 141474 7 eG)))&&((((chkTr (unpackSw 0x10f0920d115000e04d4153983d74563143532962172582d51941d38a18248647a071b69e6de61a) mz lH aT bw)&&(bw.all (fun a=>au.contains a)))&&(chkTr (unpackSw 0x2e02a21df2631a12244544163533d73153988df7e175a71c65961b5c25844c1545483506143104043003) 13048896 lH aT bw))&&(chkTr (unpackSw 0x11208d0ce15100f05042439f3e04633213622a421f2602e31a11e259851355471e6996da) pN mm ad aG)))&&(((((((chkTr (unpackSw 0x6514d21d07cd04f6234a41a202159e29c11b2d615539069c51620a82208a244) oh mt ad bT)&&(chkTr (unpackSw 0x1200820ce14801405a42139a3da44931535b2a42082481981de8208607977dd59d51b55a5de49a4dc69c61a) 40802344960 pL ai a5))&&(chkTr (unpackSw 0x2da2941a024220e7186246c669289384180d545511090) ln nd ai a3))&&(chkTr (unpackSw 0x35465431361341570f59b2898a110345875839b6953d66d6) nA ln ai bU))&&((((bU.all (fun a=>ai.contains a))&&(checkNodeS pO 3229765632 38656548864 ja mx 562968803 8 eH))&&(chkTr (unpackSw 0x8b0dd1630110573873d945f35325b2e11d585e7d855a) 37590284480 pO aT ci))&&(ci.all (fun a=>au.contains a))))&&((((checkNodeS jR ng m1 jb lP 8792227 10 eI)&&(aT.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x11808c0de0120644153893db44c30936129620a25c2de19b1e289381b8598de79c7dc51655d49d4dd6996da) oC jR aC c9))&&(c9.all (fun a=>aT.contains a))))&&((((checkNodeS j9 oi nB jZ 32 33 12 eJ)&&(chkTr (unpackSw 0xc23ce2a32212602e419f1e25546da) oD ns aA aL))&&(chkTr (unpackSw 0x51b6898035dc74a8c41622d64504da6487c259d70b8855596c78410df2533cd781) tL oD aB bV))&&(bV.all (fun a=>aA.contains a)))))&&(((((((chkTr (unpackSw 0x75971c65c6db2c11862841c524320244d4103503cf8d37988967d78558145954d6103044) n5 ks aB aL)&&(checkNodeS tM 516 12888047880 4095 32 32 5 eK))&&(chkTr (unpackSw 0x1e22162c429019c8148c288e79a5c358f49b11201e31d) 12061568 tM al da))&&(da.all (fun a=>af.contains a)))&&((((chkTr (unpackSw mA) 166440 mm al aG)&&(chkTr (unpackSw nC) os mm al aG))&&(chkTr (unpackSw 0x7c28038c6885844781) 2622090 lF af aQ))&&(chkTr (unpackSw 0x10a09016201605c40946131535b28c2212622e41981de8a47977dd5984d971e) 2860 pL al a5)))&&((((chkTr (unpackSw 0x1c42222d629c1907c38d589b78f4c659e49211a00e35a39b45e41d3dc31d719) rM kJ al aN)&&(chkTr (unpackSw nh) 57358 qK ae bh))&&(chkTr (unpackSw 0x1c42c62422032851810501520ce08f11100d65c3504d67e2) 167813130 oW ae bq))&&(checkNodeS Bj 268435474 33555584 511 0 0 3 [])))&&((((chkTr (unpackSw 0x1d47d425685629571b1038895a140f2e175b1438d55c944f193793) 102236166 Bj ax db)&&(db.all (fun a=>ax.contains a)))&&(checkNodeS nf 67158022 Bk j8 og 145570 7 eL))&&(ax.all (fun a=>ae.contains a)))))&&(((((((chkTr (unpackSw 0x2e329d1dd25718521146441e3633d83063a48df8997c585378180674671b6466d56036815c55864c15414825031421030c1) pm nf aB dc)&&(dc.all (fun a=>ax.contains a)))&&(chkTr (unpackSw 0x2e229c1c419021646341d3453dc31d39789e7c679e8187196416935934c3101) qM kJ al aN))&&(checkNodeS lC 8569382 3680648 je lp 0x8e28e59659648a2 10 eM))&&((((aB.all (fun a=>al.contains a))&&(aB.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x10b09d0d114b02305740939b3db45d32135528a21c25b2dc1a21d689c81e85d8db79b7d859651a55a5da49a6996de) kW lC bi de))&&(de.all (fun a=>aB.contains a))))&&((((checkNodeS j9 oi nB jZ 32 33 12 eN)&&(checkNodeS os 49668 264 255 0 0 4 []))&&(chkTr (unpackSw 0x11008f0d115200d04e41c39b3dd45e31935a2962152572d81931d489c81b85d8de7997da) rN os ad aU))&&(aU.all (fun a=>ae.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma LB:T ja aA 14 [63,ps,lE,kk,kf,jP,jq,jx,jp,jj]:=killP (G (G (G lU))) vm
lemma y8:X k8 aS 10:=U _ (H (G (G lU))) (Z (F (G (G lU))) vm)
lemma LC:T ja aS 14 [63,ps,lE,qW,kf,jP,jq,jx,jp,jj]:=killP (I (G (G lU))) y8
lemma uz:X oB ah 6:=U _ (G (H (G lU))) (Z (H (F (H lR))) uw)
lemma wV:X nz ah 6:=U _ (H (H (G lU))) (Z (F (H (G lU))) uz)
lemma vn:X 57358 ad 4:=U _ (I (H (G lU))) (Z (G (F (F lT))) sE)
lemma uA:X mt ai 4:=U _ (G (F (G lU))) (Z (G (H (F lT))) vj)
lemma vo:X qL ai 4:=U _ (H (F (G lU))) (Z (F (F (G lU))) uA)
lemma vp:X lH au 7:=O (I (F (G lU))) (E (Z (F (F (I lR))) vn) (E (Z (I (F (I lR))) wH) (E (Z (I (F (I lR))) vo) J))) (by decide +kernel)
lemma Cc:X mz aT 7:=U _ (G (I (G lU))) (Z (H (I (G lU))) vp)
lemma ze:X 13048896 aT 7:=U _ (F (I (G lU))) (Z (H (I (G lU))) vp)
lemma Cb:X pN ad 4:=U _ (I (I (G lU))) (Z (F (H (F lT))) pA)
lemma vr:X oh ad 4:=U _ (G (G (H lU))) (Z (F (F (G lU))) uA)
lemma y9:X 40802344960 ai 4:=U _ (H (G (H lU))) (Z (G (G (H lT))) r4)
lemma vq:X ln ai 6:=U _ (F (G (H lU))) (Z (I (H (H lR))) sZ)
lemma wU:X nA ai 6:=U _ (I (G (H lU))) (Z (G (H (H lU))) vq)
lemma zd:X pO au 8:=O (H (H (H lU))) (E (Z (F (F (I lR))) s7) (E (Z (F (F (I lR))) Cb) (E (Z (F (F (I lR))) vr) (E (Z (I (F (I lR))) y9) (E (Z (I (F (I lR))) wU) J))))) (by decide +kernel)
lemma Cd:X 37590284480 aT 8:=U _ (F (H (H lU))) (Z (I (H (H lU))) zd)
lemma wW:X jR aT 10:=O (G (F (H lU))) (E (Z (H (F (H lU))) wV) (E Cc (E ze (E Cd J)))) (by decide +kernel)
lemma zf:X oC aC 10:=U _ (F (F (H lU))) (Z (I (F (H lU))) wW)
lemma DB:T j9 aC 12 []:=N (G (I (H lU))) (E zf J) (by decide +kernel)
lemma vs:X oD aA 7:=U _ (H (I (H lU))) (Z (H (F (G lS))) ux)
lemma Ci:X tL aB 7:=U _ (F (I (H lU))) (Z (I (I (H lU))) vs)
lemma Cj:X n5 aB 7:=U _ (G (G (F lU))) (Z (I (F (G lS))) rk)
lemma Ce:X tM af 5:=O (H (G (F lU))) (E vf J) (by decide +kernel)
lemma Ck:X 12061568 al 5:=U _ (F (G (F lU))) (Z (I (G (F lU))) Ce)
lemma Cl:X 166440 al 4:=U _ (G (H (F lU))) (Z (F (H (F lT))) pA)
lemma Cm:X os al 4:=U _ (H (H (F lU))) (Z (F (H (F lT))) pA)
lemma zh:X 2622090 af 4:=U _ (F (H (F lU))) (Z (F (H (H lS))) rl)
lemma Cn:X 2860 al 4:=U _ (I (H (F lU))) (Z (G (G (H lT))) r4)
lemma Co:X rM al 6:=U _ (G (F (F lU))) (Z (I (I (F lT))) q9)
lemma ta:X 57358 ae 4:=U _ (H (F (F lU))) (Z (G (F (F lT))) sE)
lemma Cg:X 167813130 ae 4:=U _ (F (F (F lU))) (Z (I (F (H lR))) sC)
lemma Cf:X Bj ax 3:=O (I (F (F lU))) J (by decide +kernel)
lemma Ch:X 102236166 ax 3:=U _ (G (I (F lU))) (Z (H (I (F lU))) Cf)
lemma zg:X nf ax 7:=O (F (I (F lU))) (E (Z (I (I (F lU))) ta) (E (Z (I (I (F lU))) Cg) (E Ch J))) (by decide +kernel)
lemma Cp:X pm aB 7:=U _ (G (G (I lU))) (Z (H (G (I lU))) zg)
lemma Cq:X qM al 6:=U _ (F (G (I lU))) (Z (I (I (F lT))) q9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zi:X lC aB 10:=O (I (G (I lU))) (E Ci (E Cj (E (Z (G (H (I lU))) Ck) (E (Z (G (H (I lU))) Cl) (E (Z (G (H (I lU))) Cm) (E (Z (H (H (I lU))) zh) (E (Z (G (H (I lU))) Cn) (E (Z (G (H (I lU))) Co) (E Cp (E (Z (G (H (I lU))) Cq) J)))))))))) (by decide +kernel)
lemma zj:X kW bi 10:=U _ (F (H (I lU))) (Z (I (H (I lU))) zi)
lemma Dz:T j9 bi 12 kH:=N (G (F (I lU))) (E zj J) (by decide +kernel)
lemma rn:X os ae 4:=O (H (F (I lU))) J (by decide +kernel)
lemma wX:X rN ad 4:=U _ (F (F (I lU))) (Z (I (F (I lU))) rn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lV:((((((((((chkTr (unpackSw oE) yH rN ad cj)&&(cj.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x1ce2d125021228f18d1450856547576d669871561344f3915d55178e3823) nc n2 ad a9))&&(chkTr (unpackSw 0x2d228e1d125018f20d8de89a7dd85c79b8195c65824c5544483501) n6 kJ ad aN))&&((((chkTr (unpackSw oE) oj n6 ad df)&&(df.all (fun a=>ad.contains a)))&&(checkNodeS pE 805470720 167849088 j8 32 32 7 eO))&&(chkTr (unpackSw 0x1d42d52572182961930541580d609511701364e74f6d169271060d5d55578e1863) rO pE ad aZ)))&&((((aZ.all (fun a=>aq.contains a))&&(chkTr (unpackSw 0x11008f0d115200d04e28a8a259671c) mm mm ad aG))&&(chkTr (unpackSw 0x2d12921ce25018d20f8e375d5d7145) rP oX ad bs))&&(chkTr (unpackSw 0x1170980d61550130543922972152562d81931d48978188568d57937d469e) mq mm ah aG)))&&((((chkTr (unpackSw 0x55148d50f4ce5905d20c524b8636dd) mq mq ad bP)&&(bP.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x40e38e5444815c65825054c36c46017467036826458a0820288208) qN mq ad bj))&&(bj.all (fun a=>ad.contains a))))&&(((((((checkNodeS ni 12746802 2695176 j8 og 141472 7 eP)&&(chkTr (unpackSw py) rQ ni ad bx))&&(bx.all (fun a=>ad.contains a)))&&(checkNodeS kW rR rS je mV 9449517074491556 9 eQ))&&((((chkTr (unpackSw 0x2d22911ce25018f20d8c68857c284478380161b495) lH kJ ad aN)&&(chkTr (unpackSw 0x1ce2122d129024f18d8248e38a24ce5115d058f55248d04e09014f1120d100d69e75d71c) 6442475904 lF ad aQ))&&(checkNodeS lB 49684 66824 oc 0 0 6 []))&&(chkTr (unpackSw 0x10214200240e44e30e2882c81888a08e07a05945d449471a75a61a) rM lB an bW)))&&((((bW.all (fun a=>an.contains a))&&(chkTr (unpackSw 0x2118f30949561b7830601ce0e22501232911642d2) qL lw ag bv))&&(checkNodeS mB 2147533318 12884910472 ja lP 9312481 8 eR))&&(an.all (fun a=>ad.contains a))))&&((((an.all (fun a=>ag.contains a))&&(chkTr (unpackSw 0x1cb2cb7d78158d48988567934d85d704514535145165d75d) k5 mB an ck))&&(ck.all (fun a=>an.contains a)))&&(chkTr (unpackSw pn) mC k5 an bz))))&&(((((((bz.all (fun a=>an.contains a))&&(chkTr (unpackSw lk) pP lB ae aP))&&(chkTr (unpackSw 0x2c62841c12451822034464053423c43013838a27df71c6595964d3104041) nD kJ ae aN))&&(chkTr (unpackSw 0x1c12032c62852441827df4c25035c658554448104d08f1521110d000e659) mt lw ae cl))&&((((cl.all (fun a=>af.contains a))&&(chkTr (unpackSw lk) qO os ae aU))&&(chkTr (unpackSw mQ) 7516192775 qK ae bh))&&(chkTr (unpackSw 0x3db31544f4213833495595d559f5014c775b72268464a14312404c8e17cb2c9) pa mq ag bj)))&&((((chkTr (unpackSw 0x8016855062043828d975d1455dd2dc45a6234a31a23207172964146d63c8654) 20401094675 pa ae bX)&&(bX.all (fun a=>ag.contains a)))&&(chkTr (unpackSw kX) 86037 mm ae aG))&&(checkNodeS mD 3221245974 21474910209 j8 kR 0x8e38e38e3861 8 eS)))&&((((chkTr (unpackSw n7) oF mD ad bA)&&(bA.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x55c4845104e259c5ca3db30336141b4490d905f11914725d19921b1e329c2dc85a89a8da6de) pb oF ag dg))&&(dg.all (fun a=>ad.contains a)))))&&(((((((chkTr (unpackSw 0x21169008d81250e2a372211f8a45a04122620d985e55a1e465e0477cc4e435219f7864868d8) nE k5 an bz)&&(checkNodeS ol qP 4294975489 qI 0 0 5 []))&&(checkNodeS nF 3221225570 34359740545 oc 0 0 5 []))&&(chkTr (unpackSw 0x1cc65e7d28ce89178d85080f4ce5d259148d55050f046352) wp nF INP_ALL cm))&&((((chkTr (unpackSw 0x31018a7a200449661c) qM wp INP_ALL cM)&&(chkTr (unpackSw 0x1cb20b05d15e0dc09a11b01965b69d3513914d75177e3823) n4 qM INP_ALL eT))&&(chkTr (unpackSw ox) kI n4 INP_ALL dh))&&(chkTr (unpackSw 0x20c3924c25445065855c348169e824) lB kI INP_ALL eU)))&&((((chkTr (unpackSw lk) pP lB INP_ALL cn)&&(chkTr (unpackSw oG) pQ kQ INP_ALL bG))&&(chkTr (unpackSw n7) pR kQ INP_ALL bG))&&(chkTr (unpackSw 0x2918912508502d28d21ce7ce20f80f18d78d) nc oV INP_ALL ca)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma w3:X yH ad 4:=U _ (G (G (G lV))) (Z (H (G (G lV))) wX)
lemma sF:X nc ad 6:=U _ (F (G (G lV))) (Z (I (G (H lR))) sY)
lemma wY:X n6 ad 6:=U _ (I (G (G lV))) (Z (I (I (F lT))) q9)
lemma uB:X oj ad 6:=U _ (G (H (G lV))) (Z (H (H (G lV))) wY)
lemma wZ:X pE aq 7:=O (F (H (G lV))) (E wQ J) (by decide +kernel)
lemma r6:X rO ad 7:=U _ (I (H (G lV))) (Z (G (F (G lV))) wZ)
lemma vt:X mm ad 4:=U _ (H (F (G lV))) (Z (F (H (F lT))) pA)
lemma w4:X rP ad 4:=U _ (F (F (G lV))) (Z (G (F (I lR))) vc)
lemma w1:X mq ah 4:=U _ (I (F (G lV))) (Z (F (H (F lT))) pA)
lemma ro:X mq ad 4:=U _ (G (I (G lV))) (Z (H (I (G lV))) w1)
lemma w2:X qN ad 4:=U _ (F (I (G lV))) (Z (I (I (G lV))) ro)
lemma r5:X ni ad 7:=O (G (G (H lV))) (E sF (E ro (E w2 J))) (by decide +kernel)
lemma uC:X rQ ad 7:=U _ (H (G (H lV))) (Z (F (G (H lV))) r5)
lemma sd:X kW ad 9:=O (I (G (H lV))) (E w3 (E sF (E uB (E r6 (E sD (E vt (E vn (E w4 (E uC J))))))))) (by decide +kernel)
lemma w6:X lH ad 6:=U _ (G (H (H lV))) (Z (I (I (F lT))) q9)
lemma Cr:X 6442475904 ad 4:=U _ (H (H (H lV))) (Z (F (H (H lS))) rl)
lemma w5:X lB an 6:=O (F (H (H lV))) J (by decide +kernel)
lemma Cs:X rM an 6:=U _ (I (H (H lV))) (Z (G (F (H lV))) w5)
lemma zk:X qL ag 4:=U _ (H (F (H lV))) (Z (G (H (F lT))) vj)
lemma w7:X mB an 8:=O (F (F (H lV))) (E (Z (I (F (H lV))) w6) (E (Z (I (F (H lV))) Cr) (E Cs (E (Z (G (I (H lV))) zk) J)))) (by decide +kernel)
lemma sG:X k5 an 8:=U _ (H (I (H lV))) (Z (F (I (H lV))) w7)
lemma vv:X mC an 8:=U _ (I (I (H lV))) (Z (G (G (F lV))) sG)
lemma Ct:X pP ae 6:=U _ (H (G (F lV))) (Z (H (G (I lT))) rm)
lemma zm:X nD ae 6:=U _ (F (G (F lV))) (Z (I (I (F lT))) q9)
lemma zl:X lw af 4:=O (F (G (F lT))) J (by decide +kernel)
lemma w9:X mt ae 4:=U _ (I (G (F lV))) (Z (G (H (F lV))) zl)
lemma zn:X qO ae 4:=U _ (H (H (F lV))) (Z (I (F (I lU))) rn)
lemma zo:X 7516192775 ae 4:=U _ (F (H (F lV))) (Z (G (F (F lT))) sE)
lemma w8:X pa ag 4:=U _ (I (H (F lV))) (Z (I (I (G lV))) ro)
lemma zp:X 20401094675 ae 4:=U _ (G (F (F lV))) (Z (H (F (F lV))) w8)
lemma Cu:X 86037 ae 4:=U _ (F (F (F lV))) (Z (F (H (F lT))) pA)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r7:X mD ae 8:=O (I (F (F lV))) (E Ct (E zm (E sE (E w9 (E zn (E zo (E zp (E Cu J)))))))) (by decide +kernel)
lemma sH:X oF ad 8:=U _ (G (I (F lV))) (Z (H (I (F lV))) r7)
lemma vw:X pb ag 8:=U _ (F (I (F lV))) (Z (I (I (F lV))) sH)
lemma xd:X nE an 8:=U _ (G (G (I lV))) (Z (G (G (F lV))) sG)
lemma qz:X ol INP_ALL 5:=O (H (G (I lV))) J (by decide +kernel)
lemma tb:X nF INP_ALL 5:=O (F (G (I lV))) J (by decide +kernel)
lemma r8:X wp INP_ALL 5:=U _ (I (G (I lV))) (Y 2275 tb)
lemma r9:X qM INP_ALL 5:=U _ (G (H (I lV))) (Y 2247 r8)
lemma zq:X n4 INP_ALL 5:=U _ (H (H (I lV))) (Y 2695 r9)
lemma qy:X kI INP_ALL 5:=U _ (F (H (I lV))) (Y 3606 zq)
lemma qo:X lB INP_ALL 5:=U _ (I (H (I lV))) (Y 3598 qy)
lemma tc:X pP INP_ALL 5:=U _ (G (F (I lV))) (Y 1799 qo)
lemma q2:X pQ INP_ALL 5:=U _ (H (F (I lV))) (Y 1637 qn)
lemma td:X pR INP_ALL 5:=U _ (F (F (I lV))) (Y 1637 qn)
lemma o5:X nc INP_ALL 5:=U _ (I (F (I lV))) (Y 1675 qZ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lW:((((((((((chkTr (unpackSw 0x3d73164584133953545534976dd61d0e302216411f0a106085f7a324b18b) 20406153216 nc INP_ALL bE)&&(chkTr (unpackSw 0x55c4995de59d51b4da) 436314138 nc INP_ALL bE))&&(chkTr (unpackSw 0x1170960d51580130543902972152562d81931d482251669c) 22554169344 kQ INP_ALL bG))&&(chkTr (unpackSw 0x1d42d32971982562156547587176136d66957c28c18857868448035d344d) nG nF INP_ALL cm))&&((((chkTr (unpackSw 0x4da5db55e49959c51d75d6db2c92492898e18618a11430c310344f3cf40f) qQ nG INP_ALL di)&&(chkTr (unpackSw 0x1ce2d129218d25020f64e75271160d6d068f8e34ce5d159248d55050f145) nD nF INP_ALL cm))&&(chkTr (unpackSw mL) me ld INP_ALL bH))&&(chkTr (unpackSw 0x5d775d8e31452cb451) pS me INP_ALL eV)))&&((((chkTr (unpackSw 0x8e375d1455d72cb451) 22906404864 mX INP_ALL cL)&&(checkNodeS m2 3221226048 8592818304 oc 0 0 4 []))&&(chkTr (unpackSw 0x4e25e05634a459f52165c75c6dd61d1e32e225f1a02a42217d08ce85179288d80f05214d0ce01111008f) pT m2 INP_ALL b7))&&(chkTr (unpackSw 0x2a35550c36db2618493cf2e44d504365b1c97e134f22119f) 13847808 pT INP_ALL dj)))&&((((chkTr (unpackSw 0x5855045414865c34c22a322225f1a42e11e00810c63903cd31281f86469c6d961e) tN 13847808 INP_ALL eW)&&(chkTr (unpackSw 0x5555956db71b1ce2d224f18d2902118618a104e1520d100d10f090) 7518056448 m2 INP_ALL b7))&&(chkTr (unpackSw 0x1ce2122d128d25018f7c28068c58818447835185d759304e09114d10f0d001269e75d719) 3727374 m2 INP_ALL b7))&&(checkNodeS pU 2155872294 38656278528 oc 0 0 4 [])))&&(((((((chkTr (unpackSw n8) yI pU ae co)&&(co.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x1de2582062921a405b0d510f02165d7526d768f7116233513d43204d74a27e3) Bl yI ag cp))&&(cp.all (fun a=>ae.contains a)))&&((((chkTr (unpackSw 0x1d52e128324f19b7d78038e388585179d5d758254e49a1450d201e45131c75d) 374956032 m2 INP_ALL b7)&&(chkTr (unpackSw tO) 1863687 3727374 INP_ALL eX))&&(chkTr (unpackSw 0x431c931f3613a03e24234644d561f6606a16e27237647e1) 7518027783 1863687 INP_ALL eY))&&(chkTr (unpackSw 0x11b0e114f00905541a3953e044e30835429d21b2632da19d1d789c8e079c7d659e5d449a719) 15267266574 tN INP_ALL eZ)))&&((((chkTr (unpackSw 0x4d65dc56248458a51065c6e460670c6921e22e42601822a220e8637858110440c508d3503d1) 27924103194 m2 INP_ALL b7)&&(chkTr (unpackSw 0x1ca2ca28705014e0d208f10d0116527506ce68f71160d40d4e25e056452159f4a37e48e2) 14176800768 yI ad cp))&&(chkTr (unpackSw 0x1e12d528324f19b8d488284e79a4c25035d758555149d1450d201e45131c75d) pH lF ag aQ))&&(checkNodeS j9 oi nB jZ 0x820820820820820820820820820820820820820820820820 0x9e79e79e79e79e79e79e79e69a69a69a69a69a69a68e38e2 12 e0)))&&((((chkTr (unpackSw 0x4483023e039a4142c718125f2191c22938d978386181b7da8951410d909e1185d355551d6db) nH mw ai bN)&&(chkTr (unpackSw 0x65461371775839069651c20a822084) kD nH ai bo))&&(bo.all (fun a=>ai.contains a)))&&(aD.all (fun a=>ai.contains a)))))&&(((((((chkTr (unpackSw 0x28824718940e3cd30f8de89a7dd85979b81c7587146576d36156965941020c1003) pV j7 bB a4)&&(checkNodeS kD wq tP j8 32 32 8 dk))&&(chkTr (unpackSw 0x2881ca24718945e41a35c3d931b39d8de89c7d985b79d81a7587146566d36156975954d55554951020440c1003) pV j7 a2 a4))&&(chkTr (unpackSw 0x2e42a31df2601a12224644233613df3223a08d88977d38547958167587176546d66136954d35534950410c1003) 45801971712 ld aj bd))&&((((chkTr (unpackSw 0x1df2e42a21a026122365971c6db8a18614cd5d259048e54f51104e15210f00d0d109034d) ln nd aj a3)&&(checkNodeS kD wq tP j8 ou wn 8 e1))&&(aj.all (fun a=>a==jj||a2.contains a)))&&(aj.all (fun a=>a==jp||bB.contains a))))&&((((aj.all (fun a=>a==jq||aD.contains a))&&(chkTr (unpackSw kE) pW kD ai cq))&&(cq.all (fun a=>aj.contains a)))&&(chkTr (unpackSw tQ) mE ln ai bU)))&&((((chkTr (unpackSw 0x6547586d6695717613) n9 pE ah aZ)&&(chkTr (unpackSw 0x3d73164534183953545584976dd61d75d0e302215f1240a10608647a324b18b2cb) 19332145152 pl ah bM))&&(checkNodeS jT nj m3 jY j5 2373600028897 10 e2))&&(chkTr (unpackSw 0x10408641c39e3dd45b31935a2962182572d51931d48a282459d51b55c5de4994da) oH jT au dl))))&&(((((((dl.all (fun a=>az.contains a))&&(checkNodeS j9 oi nB jZ 32 33 12 e3))&&(chkTr (unpackSw 0x11008d0ce15100f05242239f3e04633213642a421f2632e01a11e25965135545d471c6996da75a) 11811205120 mm ad aG))&&(chkTr (unpackSw 0x2d22911ce25018d20f) pX kJ ad aN))&&((((chkTr (unpackSw tR) qv nc ad cr)&&(cr.all (fun a=>ad.contains a)))&&(checkNodeS jG pc oI jb jk 38160451808 9 e4))&&(checkNodeS tS 3758231616 34410080384 ja 32 32 8 e5)))&&((((chkTr (unpackSw 0x10a0a20dc15001c0564093a13db46132235528822025a2d51961d489481485d8e079a7d759555e5d449b71e69a6d9) 6123543 tS ap dm)&&(dm.all (fun a=>aA.contains a)))&&(checkNodeS jc lx k9 je 32 32 9 e6))&&(checkNodeS jc lx k9 je 32 32 9 b8)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma qp:X 20406153216 INP_ALL 5:=U _ (G (G (G lW))) (Y 1677 o5)
lemma sK:X 436314138 INP_ALL 5:=U _ (H (G (G lW))) (Y 1677 o5)
lemma ra:X 22554169344 INP_ALL 5:=U _ (F (G (G lW))) (Y 1637 qn)
lemma sI:X nG INP_ALL 5:=U _ (I (G (G lW))) (Y 2275 tb)
lemma vx:X qQ INP_ALL 5:=U _ (G (H (G lW))) (Y 2281 sI)
lemma rb:X nD INP_ALL 5:=U _ (H (H (G lW))) (Y 2275 tb)
lemma xc:X me INP_ALL 5:=U _ (F (H (G lW))) (Y 2842 sy)
lemma uE:X pS INP_ALL 5:=U _ (I (H (G lW))) (Y 2488 xc)
lemma vy:X 22906404864 INP_ALL 5:=U _ (G (F (G lW))) (Y 2424 u8)
lemma rp:X m2 INP_ALL 4:=O (H (F (G lW))) J (by decide +kernel)
lemma sJ:X pT INP_ALL 4:=U _ (F (F (G lW))) (Y 746 rp)
lemma sc:X 13847808 INP_ALL 4:=U _ (I (F (G lW))) (Y 3628 sJ)
lemma uD:X tN INP_ALL 4:=U _ (G (I (G lW))) (Y 3342 sc)
lemma se:X 7518056448 INP_ALL 4:=U _ (H (I (G lW))) (Y 746 rp)
lemma q0:X 3727374 INP_ALL 4:=U _ (F (I (G lW))) (Y 746 rp)
lemma zr:X pU ae 4:=O (I (I (G lW))) J (by decide +kernel)
lemma vu:X yI ae 4:=U _ (G (G (H lW))) (Z (H (G (H lW))) zr)
lemma uF:X Bl ag 4:=U _ (F (G (H lW))) (Z (I (G (H lW))) vu)
lemma te:X 374956032 INP_ALL 4:=U _ (G (H (H lW))) (Y 746 rp)
lemma q1:X 1863687 INP_ALL 4:=U _ (H (H (H lW))) (Y 909 q0)
lemma sL:X 7518027783 INP_ALL 4:=U _ (F (H (H lW))) (Y 461 q1)
lemma vz:X 15267266574 INP_ALL 4:=U _ (I (H (H lW))) (Y 1829 uD)
lemma tf:X 27924103194 INP_ALL 4:=U _ (G (F (H lW))) (Y 746 rp)
lemma xe:X 14176800768 ad 4:=U _ (H (F (H lW))) (Z (I (G (H lW))) vu)
lemma zt:X pH ag 4:=U _ (F (F (H lW))) (Z (F (H (H lS))) rl)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dx:T j9 an 12 jD:=N (I (F (H lW))) (E (Z (I (F (H lV))) sd) (E vv (E (Z (G (I (H lV))) vw) (E xd (E (Y 3835 qn) (E (Y 3835 rj) (E (Y 3835 qz) (E (Y 3835 tc) (E (Y 3835 q2) (E (Y 3835 td) (E (Y 3835 qp) (E (Y 3835 sK) (E (Y 3835 ra) (E (Y 3835 vx) (E (Y 3835 rb) (E (Y 3835 uE) (E (Y 3835 vy) (E (Y 3835 uD) (E (Y 3835 se) (E (Y 3835 q0) (E (Z (G (I (H lV))) uF) (E (Y 3835 te) (E (Y 3835 q1) (E (Y 3835 sL) (E (Y 3835 vz) (E (Y 3835 tf) (E (Z (I (F (H lV))) xe) (E (Z (I (F (H lV))) s7) (E (Z (G (I (H lV))) zt) (E (Z (I (F (H lV))) s5) (E (Z (I (F (H lV))) sD) (E (Z (I (F (H lV))) vd) J)))))))))))))))))))))))))))))))) (by decide +kernel)
lemma tg:X nH ai 8:=U _ (G (I (H lW))) (Z (G (F (F lS))) q8)
lemma xf:X kD ai 8:=U _ (H (I (H lW))) (Z (F (I (H lW))) tg)
lemma CD:T kD aD 8 []:=rootFree_of_subRefuteFrom _ (Z (I (I (H lW))) xf)
lemma Cv:X pV bB 7:=U _ (G (G (F lW))) (Z (H (I (F lR))) s6)
lemma CB:T kD bB 8 jl:=N (H (G (F lW))) (E Cv J) (by decide +kernel)
lemma Cw:X pV a2 7:=U _ (F (G (F lW))) (Z (H (I (F lR))) s6)
lemma Cz:T kD a2 8 jB:=N (H (G (F lW))) (E Cw J) (by decide +kernel)
lemma Cx:X 45801971712 aj 6:=U _ (I (G (F lW))) (Z (H (H (H lR))) uv)
lemma Cy:X ln aj 6:=U _ (G (H (F lW))) (Z (I (H (H lR))) sZ)
lemma CA:T kD aj 8 jn:=N (H (H (F lW))) (E Cx (E Cy J)) (by decide +kernel)
lemma CC:T kD aj 8 jB:=B jj (F (H (F lW))) Cz (rootFree_reqMono (H (H (H lT))) CA)
lemma CE:T kD aj 8 jl:=B jp (I (H (F lW))) CB (rootFree_reqMono (I (H (H lT))) CC)
lemma CF:T kD aj 8 []:=B jq (G (F (F lW))) CD CE
lemma zu:X kD aj 8:=subRefuteFrom_of_rootFree CF
lemma xg:X pW ai 8:=U _ (H (F (F lW))) (Z (F (F (F lW))) zu)
lemma zv:X mE ai 6:=U _ (I (F (F lW))) (Z (G (H (H lU))) vq)
lemma rq:X n9 ah 7:=U _ (G (I (F lW))) (Z (G (F (G lV))) wZ)
lemma xh:X 19332145152 ah 4:=U _ (H (I (F lW))) (Z (G (H (I lR))) sD)
lemma zw:X jT az 10:=O (F (I (F lW))) (E (Z (G (H (G lT))) xg) (E (Z (G (H (G lT))) zv) (E (Z (I (G (G lT))) rq) (E (Z (I (G (G lT))) s3) (E (Z (I (G (G lT))) xh) (E y0 (E y1 J))))))) (by decide +kernel)
lemma zx:X oH au 10:=U _ (I (I (F lW))) (Z (G (G (I lW))) zw)
lemma Dv:T j9 au 12 jg:=N (H (G (I lW))) (E zx J) (by decide +kernel)
lemma zy:X 11811205120 ad 4:=U _ (F (G (I lW))) (Z (F (H (F lT))) pA)
lemma xi:X pX ad 6:=U _ (I (G (I lW))) (Z (I (I (F lT))) q9)
lemma uG:X qv ad 6:=U _ (G (H (I lW))) (Z (H (H (I lW))) sF)
lemma rz:X jG ad 9:=O (F (H (I lW))) (E q8 (E (Y 4091 qn) (E zy (E xi (E uG (E (Y 4091 q2) J)))))) (by decide +kernel)
lemma CG:X tS aA 8:=O (I (H (I lW))) (E vs J) (by decide +kernel)
lemma xj:X 6123543 ap 8:=U _ (G (F (I lW))) (Z (H (F (I lW))) CG)
lemma CO:T jc ap 9 []:=N (F (F (I lW))) (E xj J) (by decide +kernel)
lemma CM:T jc an 9 k6:=N (I (F (I lW))) (E vv J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lX:((((((((((checkNodeS jc lx k9 je 32 33 9 e7)&&(chkTr (unpackSw 0x35165d4e31cb7d704531261e4a418c798006521562) mf nH aw bo))&&(checkNodeS jc lx k9 je 32 32 9 cN))&&(aC.all (fun a=>aw.contains a)))&&((((chkTr (unpackSw kS) rT lB ae aP)&&(chkTr (unpackSw 0x1104d08f0ce1101521971d32152542962d83103514964d761d65d6dd7a37e3863) yJ rT ad bY))&&(bY.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x10d08f0d115001204e4123cd2872472c789f85f8df5935535d37196d9759) 86037 mm ad aG)))&&((((chkTr (unpackSw 0xe04d08f0d011115218849461a7a0) qK qK ad bh)&&(checkNodeS jc lx k9 je jk 39268268194 9 e8))&&(ad.all (fun a=>a==jj||aC.contains a)))&&(jO.all (fun r=>nU.contains r))))&&((((ad.all (fun a=>a==jq||au.contains a))&&(jN.all (fun r=>pd.contains r)))&&(ad.all (fun a=>a==jx||an.contains a)))&&(kn.all (fun r=>rU.contains r))))&&(((((((ad.all (fun a=>a==jP||ap.contains a))&&(chkTr (unpackSw 0x21508f29671c1108a258a4041d404e19300d2d8152) k5 k5 aJ bz))&&(chkTr (unpackSw 0x55a49450e4c25a05c83db30e3434214490d900211f14725d1a02211df2a32e385c79a81b7d989c8dd6de61a) nE k5 ap cO))&&(cO.all (fun a=>aJ.contains a)))&&((((checkNodeS j4 pe oJ jb 32 32 9 dn)&&(chkTr (unpackSw 0x2cd28e1d225019120f45134d8d38947d88567978157577186536d66146955d45934d3141102041) tT kD ah cq))&&(chkTr (unpackSw 0x5d775d2cb8e3145451) nI tT ah dp))&&(dp.all (fun a=>ah.contains a))))&&((((chkTr (unpackSw 0x1d524f2a12c319b35642244431c5a05c249a12401e71f) pY nI ai cs)&&(cs.all (fun a=>ah.contains a)))&&(checkNodeS j4 pe oJ jb 32 32 9 e9))&&(checkNodeS j4 pe oJ jb 32 32 9 cN)))&&((((chkTr (unpackSw 0x1d464e0547d42576d10cb8455633dd2a31172d574f1498c35e145b22109519360d013793) n6 n4 INP_ALL dh)&&(chkTr (unpackSw 0x5216835e47464e36457d705d1cb3515626c449f601) lH n6 INP_ALL dq))&&(chkTr (unpackSw kS) rT lB INP_ALL cn))&&(chkTr (unpackSw nh) rM rT INP_ALL fa))))&&(((((((chkTr (unpackSw 0x44f30f2c91898e17a11430035d549575b61b) pG nn INP_ALL b9)&&(chkTr (unpackSw 0x4e45e056249f5a35216467426c46017056831cc352) ow ld INP_ALL bH))&&(checkNodeS mB 2147533318 12884910472 ja lP 8788065 7 fb))&&(chkTr (unpackSw 0x1230a00e416102205f42339f3e14603243622972142582d51961d38978138558d47987d669a6de75a61a) mF mB INP_ALL dr))&&((((chkTr (unpackSw n8) sv mF INP_ALL bZ)&&(chkTr (unpackSw 0x1905a09b0dc11d15e19f1e02212622a32e4) tU sv INP_ALL cP))&&(chkTr (unpackSw 0x74f61170d6526ce6902c918b1c924945034f8e17a37e18615d54974d55551430050430c3) 352407552 pD ad bQ))&&(chkTr (unpackSw tF) 391999488 rO ad ct)))&&((((ct.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x20c8244da51e5db59d55c49908635a39b45e41d3dc31969e) wr mF INP_ALL bZ))&&(chkTr (unpackSw 0x1919d31c49e61a79b05c1d13504d26507cf09b2233a25246a20d024554611d41d58c15e45e) nE wr INP_ALL fc))&&(checkNodeS j4 pe oJ jb mV 9999065657002273 9 fd)))&&((((chkTr (unpackSw 0x1d52e128325b18f7d888685e79258255a48e0dd01135a39b45e41d3dc31c6d9) oK lw ag cl)&&(chkTr (unpackSw 0x50e69481a0a02083825d27528d21524c264e7c204e59071689c12228a4045446d08440d048d60d78d00d) qN oK ai b2))&&(b2.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x602496db0e18435553cf28971b1038a159540f2c775915f8c15d344d0a1) oh qN ai b3))))&&(((((((b3.all (fun a=>ai.contains a))&&(checkNodeS ol qP 4294975489 qI og 141474 7 fe))&&(chkTr (unpackSw 0x820c21424233a03e146231f3642082482c88248605145545d469a6da75a) pZ ol ar ds))&&(ds.all (fun a=>aD.contains a)))&&((((checkNodeS mG 3229749282 34360532993 j8 32 32 8 dt)&&(chkTr (unpackSw 0x1090950db15502104f4083943da45432028a21625c2db1a21da8a28138598d359c51c55d5dd4994da71b6de) mD mG ax du))&&(du.all (fun a=>ar.contains a)))&&(chkTr (unpackSw 0x59649428a18811008f0d100e15204d8a27a071c61a) oF mD ap dv)))&&((((dv.all (fun a=>ax.contains a))&&(checkNodeS oL 3221278726 12888842249 jb 32 32 9 dw))&&(checkNodeS tV 49664 30064837888 qI 0 0 3 []))&&(checkNodeS oM 49684 30064837896 j8 og 137376 6 ff)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma CK:T jc au 9 kn:=N (G (G (G lX))) (E wD J) (by decide +kernel)
lemma xk:X mf aw 8:=U _ (H (G (G lX))) (Z (F (I (H lW))) tg)
lemma CI:T jc aC 9 jN:=N (F (G (G lX))) (E (Z (I (G (G lX))) xk) J) (by decide +kernel)
lemma vA:X rT ae 6:=U _ (G (H (G lX))) (Z (H (G (I lT))) rm)
lemma xl:X yJ ad 6:=U _ (H (H (G lX))) (Z (F (H (G lX))) vA)
lemma CH:X 86037 ad 4:=U _ (I (H (G lX))) (Z (F (H (F lT))) pA)
lemma zz:X qK ad 4:=U _ (G (F (G lX))) (Z (G (F (F lT))) sE)
lemma CJ:T jc ad 9 jO:=N (H (F (G lX))) (E uG (E xl (E (Y 4091 qp) (E w3 (E CH (E zz J)))))) (by decide +kernel)
lemma CL:T jc ad 9 jN:=B jj (F (F (G lX))) CI (rootFree_reqMono (I (F (G lX))) CJ)
lemma CN:T jc ad 9 kn:=B jq (G (I (G lX))) CK (rootFree_reqMono (H (I (G lX))) CL)
lemma CP:T jc ad 9 k6:=B jx (F (I (G lX))) CM (rootFree_reqMono (I (I (G lX))) CN)
lemma CQ:T jc ad 9 []:=B jP (G (G (H lX))) CO CP
lemma sk:X jc ad 9:=subRefuteFrom_of_rootFree CQ
lemma vB:X k5 aJ 8:=U _ (H (G (H lX))) (Z (G (G (F lV))) sG)
lemma xm:X nE ap 8:=U _ (F (G (H lX))) (Z (I (G (H lX))) vB)
lemma CY:T j4 ap 9 []:=N (G (H (H lX))) (E xm J) (by decide +kernel)
lemma CW:T j4 an 9 k6:=N (G (H (H lX))) (E xd J) (by decide +kernel)
lemma vC:X tT ah 8:=U _ (H (H (H lX))) (Z (F (F (F lW))) zu)
lemma vD:X nI ah 8:=U _ (F (H (H lX))) (Z (I (H (H lX))) vC)
lemma xn:X pY ai 8:=U _ (G (F (H lX))) (Z (H (F (H lX))) vD)
lemma CU:T j4 au 9 kn:=N (F (F (H lX))) (E (Z (I (F (I lR))) xn) J) (by decide +kernel)
lemma CS:T j4 aC 9 jN:=N (I (F (H lX))) (E (Z (I (G (G lX))) xk) J) (by decide +kernel)
lemma vE:X n6 INP_ALL 5:=U _ (G (I (H lX))) (Y 3606 zq)
lemma xo:X lH INP_ALL 5:=U _ (H (I (H lX))) (Y 1820 vE)
lemma zA:X rT INP_ALL 5:=U _ (F (I (H lX))) (Y 1799 qo)
lemma sf:X rM INP_ALL 5:=U _ (I (I (H lX))) (Y 455 zA)
lemma zB:X pG INP_ALL 5:=U _ (G (G (F lX))) (Y 2726 rY)
lemma xp:X ow INP_ALL 5:=U _ (H (G (F lX))) (Y 2842 sy)
lemma rr:X mB INP_ALL 7:=O (F (G (F lX))) (E xo (E sf (E zB (E xp J)))) (by decide +kernel)
lemma qA:X mF INP_ALL 7:=U _ (I (G (F lX))) (Y 935 rr)
lemma rs:X sv INP_ALL 7:=U _ (G (H (F lX))) (Y 2283 qA)
lemma sg:X tU INP_ALL 7:=U _ (H (H (F lX))) (Y 1359 rs)
lemma CR:X 352407552 ad 4:=U _ (F (H (F lX))) (Z (G (I (F lT))) vl)
lemma xr:X 391999488 ad 7:=U _ (I (H (F lX))) (Z (G (F (F lX))) r6)
lemma xq:X wr INP_ALL 7:=U _ (H (F (F lX))) (Y 2283 qA)
lemma xt:X nE INP_ALL 7:=U _ (F (F (F lX))) (Y 499 xq)
lemma CT:T j4 ad 9 jO:=N (I (F (F lX))) (E (Y 4091 sg) (E CR (E wX (E s5 (E vr (E (Y 4091 qp) (E xr (E (Y 4091 xt) (E (Y 4091 ra) J))))))))) (by decide +kernel)
lemma CV:T j4 ad 9 jN:=B jj (F (F (G lX))) CS (rootFree_reqMono (I (F (G lX))) CT)
lemma CX:T j4 ad 9 kn:=B jq (G (I (G lX))) CU (rootFree_reqMono (H (I (G lX))) CV)
lemma CZ:T j4 ad 9 k6:=B jx (F (I (G lX))) CW (rootFree_reqMono (I (I (G lX))) CX)
lemma C0:T j4 ad 9 []:=B jP (G (G (H lX))) CY CZ
lemma sl:X j4 ad 9:=subRefuteFrom_of_rootFree C0
lemma xu:X oK ag 4:=U _ (G (I (F lX))) (Z (G (H (F lV))) zl)
lemma uH:X qN ai 4:=U _ (H (I (F lX))) (Z (F (I (F lX))) xu)
lemma zC:X oh ai 4:=U _ (I (I (F lX))) (Z (G (G (I lX))) uH)
lemma C1:X ol aD 7:=O (H (G (I lX))) (E (Z (I (I (H lW))) zC) (E (Z (I (I (H lW))) vo) (E (Z (I (I (H lW))) uA) J))) (by decide +kernel)
lemma zD:X pZ ar 7:=U _ (F (G (I lX))) (Z (I (G (I lX))) C1)
lemma zE:X mG ar 8:=O (G (H (I lX))) (E zD J) (by decide +kernel)
lemma C2:X mD ax 8:=U _ (H (H (I lX))) (Z (F (H (I lX))) zE)
lemma C3:X oF ap 8:=U _ (I (H (I lX))) (Z (G (F (I lX))) C2)
lemma xC:X oL ap 9:=O (H (F (I lX))) (E C3 J) (by decide +kernel)
lemma xv:X tV INP_ALL 3:=O (F (F (I lX))) J (by decide +kernel)
lemma xx:X oM INP_ALL 6:=O (I (F (I lX))) (E qo (E xv (E uD J))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lY:((((((((((checkNodeS p0 2160066560 51540131840 511 0 0 3 [])&&(chkTr (unpackSw 0x1d42202d428e24219a7d78238ce89184579d4d65055c259054449c04509115010f0d101b34f45131e65c69d75c71c) 6391296 p0 INP_ALL dx))&&(chkTr (unpackSw 0x4c25445035855c6481) pL 6391296 INP_ALL cO))&&(chkTr (unpackSw 0x4e45e056249f5a15236467426c46017036851cc28935240f) 27917289114 ld INP_ALL bH))&&((((chkTr (unpackSw mK) lG kQ INP_ALL bG)&&(chkTr (unpackSw m0) ks kQ INP_ALL bG))&&(checkNodeS pf 36880 65545 511 0 0 3 []))&&(chkTr (unpackSw 0x11f0a20e31640210604213a33df4643223602a221f2612e41a31e059351655371969c6d9) 22548578325 pf INP_ALL bF)))&&((((chkTr (unpackSw 0x10708a0cb14c00904840938b3c744c30a34828a20724789f82285f59351655371969c6d9) 1365 pf INP_ALL bF)&&(chkTr (unpackSw 0x10a08c0cb14700904840b3873ca44930c34828a8a28248df5965185d371c69e759) 1820 pf INP_ALL bF))&&(checkNodeS tW 1073742420 30064772361 j8 mx 579479584 6 fg))&&(chkTr (unpackSw 0x11008a0e215602205c40f3893e145530a35b29b2082602d419c1da89a81b85a8d779b7dd5955145544944de69c61a) 27917395610 tW INP_ALL fh)))&&((((checkNodeS p3 2147533334 30064846216 jb j5 2304862726304 8 fj)&&(chkTr (unpackSw 0x11008f0d115200e04d2962152572d81941d38a27a071c61a) oC p3 INP_ALL dy))&&(chkTr (unpackSw 0x54448451c4e258a5d03c331c39b36140945b0c109905f10715c24721d1e32dd85f81a8da69e) oM n9 al aZ))&&(aZ.all (fun a=>ah.contains a))))&&(((((((checkNodeS kK wt tX je 32 32 8 fk)&&(chkTr (unpackSw tY) lG nu ag cf))&&(chkTr (unpackSw 0x34965b4d51e17cf04330719f42171b59528f88910344f75b5d52c98e11433892213ca262) 20805 mt ag bT))&&(chkTr (unpackSw mg) qO pa ag bX))&&((((checkNodeS kK wt tX je og 145633 8 fl)&&(chkTr (unpackSw kX) yK lB INP_ALL cn))&&(checkNodeS 31138633536 1073795648 30064837888 ja 32 32 4 fm))&&(chkTr (unpackSw 0x10308f0c915502105b42138d3c745331f35929f22125f2d71a31dd8a185f8d67dc5955135534de71b6996d9) qR pf INP_ALL bF)))&&((((checkNodeS p4 1073795652 12884902153 j8 32 32 6 fn)&&(checkNodeS kK wt tX je o3 0x218619238a28a28a2 8 fo))&&(INP_ALL.all (fun a=>a==jx||ag.contains a)))&&(INP_ALL.all (fun a=>a==jp||al.contains a))))&&((((chkTr (unpackSw 0x10a0900d616201605c40c3923d846432235e20c2572e31971dd89d81e8548e079c7da59d51a55a5de49e4db6de61a) mM kK INP_ALL dz)&&(chkTr (unpackSw po) rW mM INP_ALL cQ))&&(chkTr (unpackSw 0x20168308580450638229970589c59e41a25f6c45643e01d364605e7e44d835860148c30c5d2) p5 rW INP_ALL dA))&&(checkNodeS tZ 4243968 30067983616 od 32 32 7 fp))))&&(((((((chkTr (unpackSw 0x54e4945084c25a05da30e38a34442245c00208711f15925c19a20c1d92a42de7a08248dd69e) 62277267072 tZ ai bD)&&(bD.all (fun a=>ah.contains a)))&&(checkNodeS jT nj m3 jY ou 2144 8 fq))&&(chkTr (unpackSw 0x48451c4e258a5d030639e36440c09905f10721d1e385c79981b7db89d8de69a) oN n9 al aZ))&&((((checkNodeS jT nj m3 jY 32 32 8 fr)&&(checkNodeS jT nj m3 jY 32 32 8 fs))&&(chkTr (unpackSw 0x1e42212e22a326019f7d88158d689785479305208f1501110ce00d35045065e75c) pW nt aj ce))&&(checkNodeS jT nj m3 jY 32 31 8 ft)))&&((((chkTr (unpackSw 0x1e22202e42a326119f7e18224d651604408435039065c69c) 14683648 p0 INP_ALL dx)&&(chkTr (unpackSw 0x7586547176d6695613) mE ln INP_ALL cZ))&&(chkTr (unpackSw 0x2d62971d42581932154508e27587176546d66136955d6144) 45108338688 nn INP_ALL b9))&&(chkTr (unpackSw 0x1c12c428618224520365975c71c7df8e28a24d35d659614510434d450410) kJ nF INP_ALL cm)))&&((((checkNodeS Bm 612368384 35129728 qI 0 0 3 [])&&(chkTr (unpackSw 0x4c45c25464855835016627606e462372169f1c62c42421832812057e48e27a18a135045031140f) 11814043659 Bm INP_ALL fu))&&(checkNodeS p6 3221226050 8592818313 j8 og 137376 6 fv))&&(chkTr (unpackSw 0x4e35e05624a15a451f64b7486ca60970c6871d12ce25018f29220d7ce8d285078f89180d0521510d000f10e08d) t0 p6 INP_ALL dB))))&&(((((((chkTr (unpackSw 0x82469208650c21839e60d4878a271010458a29641c64e4c8) p7 t0 INP_ALL fw)&&(chkTr (unpackSw ox) oN p7 INP_ALL dC))&&(checkNodeS jT nj m3 jY j5 2304829442338 8 fx))&&(INP_ALL.all (fun a=>a==kf||aj.contains a)))&&((((lD.all (fun r=>[kf,kk,jq,jp].contains r))&&(INP_ALL.all (fun a=>a==kk||ah.contains a)))&&(INP_ALL.all (fun a=>a==jq||ai.contains a)))&&(chkTr (unpackSw 0x59010470a2968a241c55c2505cf1437492d58e145b4ce6481ce51b20f48d60718d) oH jT INP_ALL dD)))&&((((chkTr (unpackSw 0x820c11424233a03df4613223642082472c88248e05145535d469a6d975a) lw os ae aU)&&(chkTr (unpackSw kX) 20805 os ae aU))&&(chkTr (unpackSw 0x5414845054c65835c23df3223a336442146024720b1cc6d969d65e) 7516193223 kI ae aM))&&(checkNodeS qS 3221246022 4294975873 j8 kR 0x8618e38e38e3 8 fy)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma th:X p0 INP_ALL 3:=O (G (G (G lY))) J (by decide +kernel)
lemma qB:X 6391296 INP_ALL 3:=U _ (H (G (G lY))) (Y 3240 th)
lemma sh:X pL INP_ALL 3:=U _ (F (G (G lY))) (Y 1550 qB)
lemma xy:X 27917289114 INP_ALL 5:=U _ (I (G (G lY))) (Y 2842 sy)
lemma vF:X lG INP_ALL 5:=U _ (G (H (G lY))) (Y 1637 qn)
lemma qC:X ks INP_ALL 5:=U _ (H (H (G lY))) (Y 1637 qn)
lemma rt:X pf INP_ALL 3:=O (F (H (G lY))) J (by decide +kernel)
lemma zF:X 22548578325 INP_ALL 3:=U _ (I (H (G lY))) (Y 1605 rt)
lemma zG:X 1365 INP_ALL 3:=U _ (G (F (G lY))) (Y 1605 rt)
lemma ru:X 1820 INP_ALL 3:=U _ (H (F (G lY))) (Y 1605 rt)
lemma xw:X tW INP_ALL 6:=O (F (F (G lY))) (E vF (E qC (E zF (E zG (E ru J))))) (by decide +kernel)
lemma zH:X 27917395610 INP_ALL 6:=U _ (I (F (G lY))) (Y 1891 xw)
lemma si:X p3 INP_ALL 8:=O (G (I (G lY))) (E rr (E td (E qo (E xx (E sh (E xy (E zH J))))))) (by decide +kernel)
lemma sn:X oC INP_ALL 8:=U _ (H (I (G lY))) (Y 1959 si)
lemma xz:X oM al 7:=U _ (F (I (G lY))) (Z (I (I (G lY))) rq)
lemma C8:T kK al 8 []:=N (G (G (H lY))) (E xz J) (by decide +kernel)
lemma ti:X lG ag 6:=U _ (H (G (H lY))) (Z (H (H (I lS))) yT)
lemma zI:X 20805 ag 4:=U _ (F (G (H lY))) (Z (F (F (G lU))) uA)
lemma vG:X qO ag 4:=U _ (I (G (H lY))) (Z (H (F (F lV))) w8)
lemma C6:T kK ag 8 mk:=N (G (H (H lY))) (E ti (E zI (E vG J))) (by decide +kernel)
lemma C4:X yK INP_ALL 5:=U _ (H (H (H lY))) (Y 1799 qo)
lemma C5:X 31138633536 INP_ALL 4:=O (F (H (H lY))) (E xv J) (by decide +kernel)
lemma zJ:X qR INP_ALL 3:=U _ (I (H (H lY))) (Y 1605 rt)
lemma tj:X p4 INP_ALL 6:=O (G (F (H lY))) (E vF J) (by decide +kernel)
lemma C7:T kK INP_ALL 8 rV:=N (H (F (H lY))) (E qn (E qo (E vF (E qC (E tc (E C4 (E C5 (E zJ (E tj (E xx (E xw J))))))))))) (by decide +kernel)
lemma C9:T kK INP_ALL 8 mk:=B jx (F (F (H lY))) C6 C7
lemma Da:T kK INP_ALL 8 []:=B jp (I (F (H lY))) C8 C9
lemma rx:X kK INP_ALL 8:=subRefuteFrom_of_rootFree Da
lemma pv:X mM INP_ALL 8:=U _ (G (I (H lY))) (Y 1895 rx)
lemma sj:X rW INP_ALL 8:=U _ (H (I (H lY))) (Y 3727 pv)
lemma so:X p5 INP_ALL 8:=U _ (F (I (H lY))) (Y 1943 sj)
lemma Db:X tZ ah 7:=O (I (I (H lY))) (E r3 J) (by decide +kernel)
lemma Dc:X 62277267072 ai 7:=U _ (G (G (F lY))) (Z (H (G (F lY))) Db)
lemma Dk:T jT ai 8 []:=N (F (G (F lY))) (E Dc (E zv J)) (by decide +kernel)
lemma zK:X oN al 7:=U _ (I (G (F lY))) (Z (I (I (G lY))) rq)
lemma Di:T jT al 8 jl:=N (G (H (F lY))) (E zK J) (by decide +kernel)
lemma Dg:T jT ah 8 jB:=N (H (H (F lY))) (E rq J) (by decide +kernel)
lemma Dd:X pW aj 8:=U _ (F (H (F lY))) (Z (F (H (F lS))) wI)
lemma De:T jT aj 8 mN:=N (I (H (F lY))) (E Dd J) (by decide +kernel)
lemma ry:X 14683648 INP_ALL 3:=U _ (G (F (F lY))) (Y 3240 th)
lemma uI:X mE INP_ALL 5:=U _ (H (F (F lY))) (Y 3252 wB)
lemma uJ:X 45108338688 INP_ALL 5:=U _ (F (F (F lY))) (Y 2726 rY)
lemma xA:X kJ INP_ALL 5:=U _ (I (F (F lY))) (Y 2275 tb)
lemma zL:X Bm INP_ALL 3:=O (G (I (F lY))) J (by decide +kernel)
lemma vH:X 11814043659 INP_ALL 3:=U _ (H (I (F lY))) (Y 2458 zL)
lemma vI:X p6 INP_ALL 6:=O (F (I (F lY))) (E xA (E vH (E rp J))) (by decide +kernel)
lemma vJ:X t0 INP_ALL 6:=U _ (I (I (F lY))) (Y 747 vI)
lemma zM:X p7 INP_ALL 6:=U _ (G (G (I lY))) (Y 1852 vJ)
lemma tk:X oN INP_ALL 6:=U _ (H (G (I lY))) (Y 3638 zM)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Df:T jT INP_ALL 8 lD:=N (F (G (I lY))) (E rY (E qB (E ry (E uI (E uJ (E qy (E tk J))))))) (by decide +kernel)
lemma Dh:T jT INP_ALL 8 mN:=B kf (I (G (I lY))) De (rootFree_reqMono (G (H (I lY))) Df)
lemma Dj:T jT INP_ALL 8 jB:=B kk (H (H (I lY))) Dg Dh
lemma Dl:T jT INP_ALL 8 jl:=B jp (I (F (H lY))) Di (rootFree_reqMono (I (H (H lT))) Dj)
lemma Dm:T jT INP_ALL 8 []:=B jq (F (H (I lY))) Dk Dl
lemma qD:X jT INP_ALL 8:=subRefuteFrom_of_rootFree Dm
lemma sN:X oH INP_ALL 8:=U _ (I (H (I lY))) (Y 3758 qD)
lemma Dn:X lw ae 4:=U _ (G (F (I lY))) (Z (I (F (I lU))) rn)
lemma Do:X 20805 ae 4:=U _ (H (F (I lY))) (Z (I (F (I lU))) rn)
lemma Dp:X 7516193223 ae 6:=U _ (F (F (I lY))) (Z (I (G (I lT))) qx)
lemma sM:X qS ae 8:=O (I (F (I lY))) (E zo (E Dn (E w9 (E zn (E Do (E sE (E Dp (E vA J)))))))) (by decide +kernel)
abbrev xG:List St:=(Rq j9 oi fI ad jA jZ i9 0x279e79e79e79e79e79e79e79e79e69a69a69a69a69a69a69a59659659659659659659249249249249238e38e38a28a2 12).flatMap (kidsL j9 jZ i9 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ds:(Rq j9 oi fI ad jA jZ i9 0x279e79e79e79e79e79e79e79e79e69a69a69a69a69a69a69a59659659659659659659249249249249238e38e38a28a2 12).all (fun s=>!isGoalW oi s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dr:(xG.take 10).all (Fn j9 oi nB jZ i9 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dq:(xG.drop 10).all (Fn j9 oi nB jZ i9 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lZ:((((((((((chkTr (unpackSw 0x10708d0d315905f4093d545b3612572dd1e38548da5dc) mD qS ao b4)&&(b4.all (fun a=>ae.contains a)))&&(chkTr (unpackSw mg) mC tU INP_ALL fz))&&(chkTr (unpackSw 0x11008a16201605c38b46331735d2e11951db7987de4d9) 6389784 pf INP_ALL bF))&&((((chkTr (unpackSw 0x1c42032c62852421817d080f8d289184e78d4d665c) pl lF ae aQ)&&(checkNodeS mw 2151710738 25772498952 j8 og 141475 7 fA))&&(chkTr (unpackSw 0x10f0e114901505b40e39b3e044831435a2882641981de89a81b85a8de7977dd59d51b55a5de49a4dc71c61a) t1 mw ag dE))&&(dE.all (fun a=>ae.contains a))))&&((((chkTr (unpackSw 0x51969f81308120738d5de7644dd6637d70451cb3515a372355f6d38590c12473cd) mf t1 ao dF)&&(dF.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x1ce20f2d129225018d8e34da51b5dd59e55c499145) t4 mF INP_ALL bZ))&&(chkTr (unpackSw tQ) p8 t4 INP_ALL fB)))&&((((chkTr (unpackSw 0x4d09f0d31071591d12232572dd3a03d445a5225dc61f6606a16e2723761824) p9 sv INP_ALL cP)&&(chkTr (unpackSw 0x25018d2911ce2d220f) 28991139867 p9 INP_ALL dG))&&(chkTr (unpackSw mO) sw oM INP_ALL fC))&&(chkTr (unpackSw 0x2106009f0e212316419b1da21925c29d2de30f49561f6606a16e2723764) 7635496960 sw INP_ALL cR)))&&(((((((chkTr (unpackSw 0x5855445c64c2503481) oO oN INP_ALL fD)&&(chkTr (unpackSw 0x2571932961d42d52188638e10d100d11004e14f0926dd75b) qa oO INP_ALL fE))&&(chkTr (unpackSw 0x2105f0a00e212316419b1d921a25c29d2de32036139f3e24234644954d561a65b) qT sw INP_ALL cR))&&(checkNodeS qU qP 4296810497 ja lP 8788064 6 fF))&&((((chkTr (unpackSw 0x4e25dc48458a51066460670c6921e318521178280e08d) 28998107163 p6 INP_ALL dB)&&(chkTr (unpackSw 0x4709f0d310d15918d1cb2232572912dd3513a03d445a4d75225dc65d6a47e3) mv lG ao cc))&&(checkNodeS nf 67158022 Bk j8 32 32 5 fG))&&(checkNodeS j9 oi nB jZ i9 0x279e79e79e79e79e79e79e69a69a69a69a69a69a69659659659659659659659249249249249238e38e38e38e28a28a2 12 fH)))&&((((ap.all (fun a=>ad.contains a))&&(ap.all (fun a=>ao.contains a)))&&(chkTr (unpackSw 0x31245140e38e5444865c55825014c36e262476372069f6610051421030827a38e08a182018c2cb288208) mt rN ad cj))&&(checkNodeS j9 oi nB jZ i9 0x279e79e79e79e79e79e79e79e79e69a69a69a69a69a69a69a59659659659659659659249249249249238e38e38a28a2 12 fI)))&&((((ad.all (fun a=>a==jp||bi.contains a))&&(checkNodeS jH pg oP jY 32 33 9 fJ))&&(chkTr (unpackSw m0) ks kQ ae bg))&&(chkTr (unpackSw 0x418a31049c6167a20431c934f4db6557e108520b39151d69782359d5de) oe o0 al bt))))&&(((((((checkNodeS jH pg oP jY lP 9054370 9 fK)&&(aK.all (fun a=>ae.contains a)))&&(aK.all (fun a=>al.contains a)))&&(chkTr (unpackSw 0x59528910340f8a171b) lG ks aJ aL))&&((((checkNodeS jH pg oP jY 32 33 9 fL)&&(chkTr (unpackSw 0x1030c114140938b3c744a30c34824c2c78958178538d67987d45585d371b6d9759) 1311045 md ae aY))&&(chkTr (unpackSw 0x10340938b3ca44c3073488958178568d87937d471b) yG md ae aY))&&(chkTr (unpackSw mK) pJ md ae aY)))&&((((chkTr (unpackSw mQ) qR 12483 ae bO)&&(chkTr (unpackSw 0xc114140b3893c744a30c3482a322125f2e21a41e05535d36d9759) 18253612113 pL ae a5))&&(checkNodeS jH pg oP jY lp 0x8a48a49249238a2 9 fM))&&(aH.all (fun a=>ae.contains a))))&&((((aH.all (fun a=>ao.contains a))&&(chkTr (unpackSw 0x4d504365b1c97e134f) oe oV INP_ALL ca))&&(chkTr (unpackSw 0xd60131170541580953d6313417354458395) 26850100800 ks INP_ALL cS))&&(checkNodeS jH pg oP jY q7 0x259659249249238e38a28a2 9 fN))))&&(((((((ae.all (fun a=>a==jP||aH.contains a))&&(ae.all (fun a=>a==jx||aJ.contains a)))&&(ae.all (fun a=>a==jp||aK.contains a)))&&(ae.all (fun a=>a==jj||aE.contains a)))&&((((chkTr (unpackSw 0x10709f0d314d05940c3a43d835e2232571dd8557db4dc) jH jH ao bk)&&(bk.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x4dc5d04a258a50474e6207086822d11a32058cd80114f) kI kI al aM))&&(chkTr (unpackSw 0x1ca65c0507e24d634424b6dd0d18635573c511115208f00d) 229432 qN al b3)))&&((((chkTr (unpackSw 0x82269c08451620a3907a261c00449618a310) mq oK al b2)&&(chkTr (unpackSw mA) pF lB al aP))&&(chkTr (unpackSw nC) lB lB al aP))&&(chkTr (unpackSw 0x1060a40cc15201e05840c3a23ca44a31c35628a22319d1d789e81f85d8dc7997d359c51955e5dd49b4d961a) oa ni al bx)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma vM:X mD ao 8:=U _ (G (G (G lZ))) (Z (H (G (G lZ))) sM)
lemma rc:X mC INP_ALL 7:=U _ (F (G (G lZ))) (Y 1404 sg)
lemma q3:X 6389784 INP_ALL 3:=U _ (I (G (G lZ))) (Y 1605 rt)
lemma uK:X pl ae 4:=U _ (G (H (G lZ))) (Z (F (H (H lS))) rl)
lemma xB:X mw ae 7:=O (H (H (G lZ))) (E (Y 4094 q3) (E uK (E qw J))) (by decide +kernel)
lemma zN:X t1 ag 7:=U _ (F (H (G lZ))) (Z (I (H (G lZ))) xB)
lemma zO:X mf ao 7:=U _ (G (F (G lZ))) (Z (H (F (G lZ))) zN)
lemma tm:X t4 INP_ALL 7:=U _ (F (F (G lZ))) (Y 2283 qA)
lemma sO:X p8 INP_ALL 7:=U _ (I (F (G lZ))) (Y 1269 tm)
lemma vK:X p9 INP_ALL 7:=U _ (G (I (G lZ))) (Y 1359 rs)
lemma sP:X 28991139867 INP_ALL 7:=U _ (H (I (G lZ))) (Y 1763 vK)
lemma tn:X sw INP_ALL 6:=U _ (F (I (G lZ))) (Y 1831 xx)
lemma xD:X 7635496960 INP_ALL 6:=U _ (I (I (G lZ))) (Y 463 tn)
lemma vL:X oO INP_ALL 6:=U _ (G (G (H lZ))) (Y 3630 tk)
lemma uL:X qa INP_ALL 6:=U _ (H (G (H lZ))) (Y 3623 vL)
lemma xE:X qT INP_ALL 6:=U _ (F (G (H lZ))) (Y 463 tn)
lemma q4:X qU INP_ALL 6:=O (I (G (H lZ))) (E qz (E se (E sL (E q1 J)))) (by decide +kernel)
lemma uM:X 28998107163 INP_ALL 6:=U _ (G (H (H lZ))) (Y 747 vI)
lemma xF:X mv ao 6:=U _ (H (H (H lZ))) (Z (F (I (H lS))) s9)
lemma uN:X nf INP_ALL 5:=O (F (H (H lZ))) (E q0 J) (by decide +kernel)
lemma Dt:T j9 ap 12 jr:=N (I (H (H lZ))) (E (Z (G (F (H lZ))) rz) (E (Z (G (F (H lZ))) sd) (E (Z (G (F (H lZ))) sk) (E (Z (G (F (H lZ))) sl) (E xC (E (Y 4027 sn) (E (Y 4027 so) (E (Y 4027 sN) (E (Z (G (F (H lZ))) q8) (E (Z (H (F (H lZ))) vM) (E (Z (G (F (H lZ))) sH) (E xj (E xm (E (Z (G (F (H lZ))) r6) (E (Z (G (F (H lZ))) uC) (E (Y 4027 rc) (E (Y 4027 sg) (E (Z (H (F (H lZ))) zO) (E (Y 4027 tm) (E (Z (G (F (H lZ))) xr) (E (Y 4027 sO) (E (Y 4027 sP) (E (Y 4027 xD) (E (Y 4027 vJ) (E (Y 4027 uL) (E (Y 4027 xE) (E (Y 4027 q4) (E (Y 4027 uM) (E (Z (H (F (H lZ))) xF) (E (Z (G (F (H lZ))) sF) (E (Z (G (F (H lZ))) xi) (E (Z (G (F (H lZ))) uG) (E (Z (G (F (H lZ))) wY) (E (Z (G (F (H lZ))) w6) (E (Z (G (F (H lZ))) uB) (E (Z (G (F (H lZ))) xl) (E (Y 4027 uN) (E (Y 4027 qn) (E (Y 4027 qz) (E (Y 4027 tc) (E (Y 4027 q2) (E (Y 4027 td) (E (Y 4027 qp) (E (Y 4027 sK) (E (Y 4027 ra) (E (Y 4027 vx) (E (Y 4027 rb) (E (Y 4027 uE) (E (Y 4027 vy) (E (Y 4027 uD) (E (Y 4027 se) (E (Y 4027 q0) (E (Y 4027 te) (E (Y 4027 q1) (E (Y 4027 sL) (E (Y 4027 vz) (E (Y 4027 tf) (E (Z (G (F (H lZ))) xe) (E (Z (G (F (H lZ))) s7) (E (Z (G (F (H lZ))) s5) (E (Z (G (F (H lZ))) sD) (E (Z (G (F (H lZ))) vd) (E (Z (G (F (H lZ))) vt) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma zP:X mt ad 4:=U _ (F (F (H lZ))) (Z (H (G (G lV))) wX)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Du:T j9 ad 12 jA:=N (I (F (H lZ))) (E rz (E sd (E sk (E sl (E (Y 4091 sn) (E (Y 4091 so) (E (Y 4091 sN) (E q8 (E sH (E r6 (E uC (E (Y 4091 rc) (E (Y 4091 sg) (E (Y 4091 tm) (E (Y 4091 xt) (E xr (E (Y 4091 sO) (E (Y 4091 sP) (E (Y 4091 xD) (E (Y 4091 vJ) (E (Y 4091 uL) (E (Y 4091 xE) (E (Y 4091 q4) (E (Y 4091 uM) (E sF (E xi (E uG (E wY (E w6 (E uB (E xl (E (Y 4091 uN) (E (Y 4091 qn) (E (Y 4091 rj) (E (Y 4091 qz) (E (Y 4091 tc) (E (Y 4091 q2) (E (Y 4091 td) (E (Y 4091 qp) (E (Y 4091 sK) (E (Y 4091 ra) (E (Y 4091 vx) (E (Y 4091 rb) (E (Y 4091 uE) (E (Y 4091 vy) (E (Y 4091 uD) (E (Y 4091 se) (E (Y 4091 q0) (E (Y 4091 te) (E (Y 4091 q1) (E (Y 4091 sL) (E (Y 4091 vz) (E (Y 4091 tf) (E xe (E s7 (E s5 (E sD (E vd (E vt (E zz (E vr (E zP (E zy J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (expandR j9 oi nB jZ i9 9 (Rq j9 oi fI ad jA jZ i9 0x279e79e79e79e79e79e79e79e79e69a69a69a69a69a69a69a59659659659659659659249249249249238e38e38a28a2 12) Ds (all_first xG (Fn j9 oi nB jZ i9 11) 10 Dr Dq))
lemma Dw:T j9 ad 12 jr:=B jP (G (G (H lX))) Dt Du
lemma Dy:T j9 ad 12 jg:=B jq (G (I (G lX))) Dv Dw
lemma DA:T j9 ad 12 jD:=B jx (F (I (G lX))) Dx Dy
lemma DC:T j9 ad 12 kH:=B jp (G (I (H lZ))) Dz DA
lemma DD:T j9 ad 12 []:=B jj (F (F (G lX))) DB DC
lemma wj:X j9 ad 12:=subRefuteFrom_of_rootFree DD
lemma DL:T jH aE 9 []:=N (H (I (H lZ))) (E rk J) (by decide +kernel)
lemma xH:X ks ae 6:=U _ (F (I (H lZ))) (Z (G (I (H lS))) s8)
lemma xI:X oe al 6:=U _ (I (I (H lZ))) (Z (I (H (I lS))) vg)
lemma DJ:T jH aK 9 kH:=N (G (G (F lZ))) (E (Z (H (G (F lZ))) s9) (E (Z (H (G (F lZ))) xH) (E (Z (H (G (F lZ))) sB) (E (Z (F (G (F lZ))) xI) J)))) (by decide +kernel)
lemma DE:X lG aJ 7:=U _ (I (G (F lZ))) (Z (I (F (G lS))) rk)
lemma DH:T jH aJ 9 jD:=N (G (H (F lZ))) (E DE J) (by decide +kernel)
lemma zQ:X 1311045 ae 4:=U _ (H (H (F lZ))) (Z (H (H (F lR))) qw)
lemma xJ:X yG ae 4:=U _ (F (H (F lZ))) (Z (H (H (F lR))) qw)
lemma zR:X pJ ae 4:=U _ (I (H (F lZ))) (Z (H (H (F lR))) qw)
lemma zS:X qR ae 4:=U _ (G (F (F lZ))) (Z (I (I (F lS))) wL)
lemma xK:X 18253612113 ae 4:=U _ (H (F (F lZ))) (Z (G (G (H lT))) r4)
lemma DF:T jH aH 9 jg:=N (F (F (F lZ))) (E (Z (I (F (F lZ))) s9) (E (Z (I (F (F lZ))) xH) (E (Y 4030 rj) (E (Z (I (F (F lZ))) zQ) (E (Z (I (F (F lZ))) xJ) (E (Z (I (F (F lZ))) zR) (E (Z (I (F (F lZ))) zS) (E (Z (I (F (F lZ))) sB) (E (Z (I (F (F lZ))) xK) (E (Z (G (I (F lZ))) xF) J)))))))))) (by decide +kernel)
lemma qt:X oe INP_ALL 5:=U _ (H (I (F lZ))) (Y 1675 qZ)
lemma vN:X 26850100800 INP_ALL 5:=U _ (F (I (F lZ))) (Y 1635 qC)
lemma DG:T jH ae 9 nV:=N (I (I (F lZ))) (E sB (E (Y 4094 xw) (E xH (E s9 (E (Y 4094 rj) (E (Y 4094 qt) (E (Y 4094 vN) (E zR (E xJ (E zS (E zQ (E xK (E (Y 4094 zF) (E (Y 4094 zG) (E (Y 4094 ru) J))))))))))))))) (by decide +kernel)
lemma DI:T jH ae 9 jg:=B jP (G (G (I lZ))) DF DG
lemma DK:T jH ae 9 jD:=B jx (H (G (I lZ))) DH DI
lemma DM:T jH ae 9 kH:=B jp (F (G (I lZ))) DJ DK
lemma DN:T jH ae 9 []:=B jj (I (G (I lZ))) DL DM
lemma sp:X jH ae 9:=subRefuteFrom_of_rootFree DN
lemma uO:X jH ao 9:=U _ (G (H (I lZ))) (Z (H (H (I lZ))) sp)
lemma zT:X kI al 6:=U _ (F (H (I lZ))) (Z (I (G (I lT))) qx)
lemma DO:X 229432 al 4:=U _ (I (H (I lZ))) (Z (G (G (I lX))) uH)
lemma DP:X mq al 4:=U _ (G (F (I lZ))) (Z (F (I (F lX))) xu)
lemma DQ:X pF al 6:=U _ (H (F (I lZ))) (Z (H (G (I lT))) rm)
lemma DR:X lB al 6:=U _ (F (F (I lZ))) (Z (H (G (I lT))) rm)
lemma DS:X oa al 7:=U _ (I (F (I lZ))) (Z (F (G (H lV))) r5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l3:((((((((((checkNodeS jU lg nJ jb j5 2304829442338 9 fO)&&(chkTr (unpackSw u7) 14114165 jU ao dH))&&(dH.all (fun a=>al.contains a)))&&(checkNodeS jt lL lq i5 ou wn 11 fP))&&((((chkTr (unpackSw 0x3d831e40c38636449c58a5044e270768165f0ca00714c10b08b06384a7878cc88980b7cb288) t5 mq ak bj)&&(chkTr (unpackSw 0x1180920e400c05e41338d3df44c3073592972132632d81971dd8958178578d87937db5965134dc71c6996d9) qb mm ak aG))&&(chkTr (unpackSw 0x1060920e414c01805e41838d3df44731335928c2182631971dd8978138538d87957db5985534dc71e6996d9) 35433615393 mm ak aG))&&(chkTr (unpackSw 0x48451c4e258a5d030639e36440c09905f10725c19921b1e129b2de81a89a69d) qc ni ak bx)))&&((((chkTr (unpackSw 0x54448451c4e258a5d03c630639e36440c0c109905f10725919c21b1e129b2de85f81a89a69d) 44023585385 ni ak bx)&&(chkTr (unpackSw 0x1060980e415200c05e4123973e330b35d28c21325f1d98a48167dc5984db71e) 48330181485 jH ak bk))&&(checkNodeS 53700198450 2160066610 51540131840 qI 32 32 4 fQ))&&(checkNodeS qd 2160197682 51540205568 j8 32 33 6 fR)))&&((((chkTr (unpackSw 0x10f0910cd15200e0504153973d34583143562a122325f2e41a01e28607a059571b6d961a) oa qd ad cu)&&(cu.all (fun a=>ae.contains a)))&&(checkNodeS nK 1082315364 47248050441 i6 j5 2440120916325 10 fS))&&(ar.all (fun a=>ak.contains a))))&&(((((((ar.all (fun a=>ad.contains a))&&(checkNodeS nK 1082315364 47248050441 i6 jk 34939230565 10 fT))&&(ak.all (fun a=>a==lE||ar.contains a)))&&(checkNodeS jt lL lq i5 32 32 11 fU))&&((((chkTr (unpackSw 0x1d62c421c2901a205809e11202465570f6213544583d63954143204d74a37e3) n5 n2 al a9)&&(chkTr (unpackSw 0x75070a6626c468461640c3643c63863181e32452051978428027940c3015555) oO pE al aZ))&&(checkNodeS ka lg m4 i8 j5 2373549176867 10 fV))&&(checkNodeS jt lL lq i5 32 32 11 dI)))&&((((chkTr (unpackSw 0x2319730b49161d7850601d435408521139750b69d8230e324b3d15576dd8452974171642d8458) nL lw aw bv)&&(chkTr (unpackSw 0x58f10371b2898954215508505d28d24e104365b1c97cf35548d78d) yH nL ag cv))&&(cv.all (fun a=>aw.contains a)))&&(checkNodeS k5 4243988 3212552 ja lP 9316577 8 fW)))&&((((ay.all (fun a=>ah.contains a))&&(ay.all (fun a=>ag.contains a)))&&(checkNodeS kg om nM i8 32 33 10 bl))&&(chkTr (unpackSw 0x1d42152d82932571967d48158d889685379704e08f15210d0d10104103cd7196d9) mC k5 a7 bn))))&&(((((((bn.all (fun a=>ay.contains a))&&(checkNodeS kg om nM i8 32 33 10 b8))&&(chkTr (unpackSw 0x11008f0d115200d04e2962152572d81931d48a271c) k5 k5 aF bn))&&(chkTr (unpackSw 0x10308f0c916101505b4093903ca46231635c28a2e31971dd8a18227987de5955164d971b69c) os mm ag aG))&&((((chkTr (unpackSw 0x404418a1ca3103504964d661c65c7a27e2) k5 sv INP_ALL cP)&&(checkNodeS kg om nM i8 lp 0x9228a59659248e2 10 fX))&&(ag.all (fun a=>a==ps||aF.contains a)))&&(ml.all (fun r=>[ps,63,lE,kk,kf].contains r))))&&((((ag.all (fun a=>a==kf||a7.contains a))&&(jI.all (fun r=>[kf,63,lE,kk].contains r)))&&(ag.all (fun a=>a==63||aJ.contains a)))&&(ag.all (fun a=>a==lE||an.contains a))))&&((((ag.all (fun a=>a==kk||ay.contains a))&&(checkNodeS jt lL lq i5 32 32 11 fY))&&(chkTr (unpackSw 0x2888567938947d78d881510240e71a) oj lH aC bw))&&(checkNodeS jU lg nJ jb 32 33 9 fZ))))&&(((((((checkNodeS jU lg nJ jb 32 32 9 bl)&&(bi.all (fun a=>al.contains a)))&&(chkTr (unpackSw mn) pF lB ar bW))&&(chkTr (unpackSw lf) kI lB ar bW))&&((((chkTr (unpackSw 0x1100920d114f00d04e28a20c8a282459651871c69e) 229432 mm ad aG)&&(chkTr (unpackSw 0x3cf30f5554956db61b0c30038617a1249189) oK mq ad bj))&&(checkNodeS t6 12763188 3211272 od lP 8530082 7 f0))&&(checkNodeS jU lg nJ jb lP 9050274 9 f1)))&&((((chkTr (unpackSw 0x58a50954b4875cc4c811008f0d100d15204e8a271c) oZ oe INP_ALL f2)&&(chkTr (unpackSw mn) pF lB INP_ALL cn))&&(chkTr (unpackSw 0x6427466c46017056837c28c6844781885803) n5 ld INP_ALL bH))&&(chkTr (unpackSw 0x10a0890cb14700c04840b3893ca44c30734828a2c78a28df5965d371c759) 3640 pf INP_ALL bF)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma tp:X jU al 9:=O (G (G (G l3))) (E zT (E DO (E DP (E xI (E DQ (E DR (E DS J))))))) (by decide +kernel)
lemma xL:X 14114165 ao 9:=U _ (H (G (G l3))) (Z (F (G (G l3))) tp)
lemma EY:T jt ao 11 []:=N (I (G (G l3))) (E uO (E xL J)) (by decide +kernel)
lemma vO:X t5 ak 4:=U _ (G (H (G l3))) (Z (I (I (G lV))) ro)
lemma xM:X qb ak 4:=U _ (H (H (G l3))) (Z (F (H (F lT))) pA)
lemma zW:X 35433615393 ak 4:=U _ (F (H (G l3))) (Z (F (H (F lT))) pA)
lemma xN:X qc ak 7:=U _ (I (H (G l3))) (Z (F (G (H lV))) r5)
lemma xO:X 44023585385 ak 7:=U _ (G (F (G l3))) (Z (F (G (H lV))) r5)
lemma vQ:X 48330181485 ak 9:=U _ (H (F (G l3))) (Z (H (H (I lZ))) sp)
lemma zU:X 53700198450 INP_ALL 4:=O (F (F (G l3))) (E th J) (by decide +kernel)
lemma zV:X qd ae 6:=O (I (F (G l3))) (E (Y 4094 zU) J) (by decide +kernel)
lemma vR:X oa ad 6:=U _ (G (I (G l3))) (Z (H (I (G l3))) zV)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DT:T nK ar 10 []:=N (F (I (G l3))) (E (Z (I (I (G l3))) vO) (E (Z (I (I (G l3))) xM) (E (Z (I (I (G l3))) zW) (E (Z (I (I (G l3))) xN) (E (Z (I (I (G l3))) xO) (E (Z (I (I (G l3))) vQ) (E (Z (G (G (H l3))) vR) J))))))) (by decide +kernel)
lemma DU:T nK ak 10 [lE]:=N (H (G (H l3))) (E vO (E xM (E zW (E xN (E xO (E vQ J)))))) (by decide +kernel)
lemma DV:T nK ak 10 []:=B lE (F (G (H l3))) DT DU
lemma zX:X nK ak 10:=subRefuteFrom_of_rootFree DV
lemma EW:T jt ak 11 k6:=N (I (G (H l3))) (E zX J) (by decide +kernel)
lemma DW:X n5 al 6:=U _ (G (H (H l3))) (Z (I (G (H lR))) sY)
lemma DX:X oO al 7:=U _ (H (H (H l3))) (Z (G (F (G lV))) wZ)
lemma DY:X ka al 10:=O (F (H (H l3))) (E xI (E tp (E (Y 3583 uL) (E DW (E zK (E xz (E DX J))))))) (by decide +kernel)
lemma EU:T jt al 11 mr:=N (I (H (H l3))) (E DY J) (by decide +kernel)
lemma xP:X nL aw 4:=U _ (G (F (H l3))) (Z (G (H (F lT))) vj)
lemma uQ:X yH ag 4:=U _ (H (F (H l3))) (Z (F (F (H l3))) xP)
lemma sq:X k5 ay 8:=O (I (F (H l3))) (E (Z (G (I (H l3))) r3) (E (Z (H (I (H l3))) uQ) (E (Y 3831 qt) (E (Z (G (I (H l3))) s4) J)))) (by decide +kernel)
lemma D7:T kg ay 10 []:=N (F (I (H l3))) (E sq J) (by decide +kernel)
lemma D5:T kg an 10 mu:=N (F (I (H l3))) (E sG J) (by decide +kernel)
lemma D3:T kg aJ 10 pp:=N (F (I (H l3))) (E vB J) (by decide +kernel)
lemma zY:X mC a7 8:=U _ (I (I (H l3))) (Z (G (G (F l3))) sq)
lemma D1:T kg a7 10 oQ:=N (H (G (F l3))) (E zY J) (by decide +kernel)
lemma zZ:X k5 aF 8:=U _ (F (G (F l3))) (Z (G (G (F l3))) sq)
lemma DZ:T kg aF 10 jI:=N (F (I (H l3))) (E zZ J) (by decide +kernel)
lemma vS:X os ag 4:=U _ (I (G (F l3))) (Z (F (H (F lT))) pA)
lemma px:X k5 INP_ALL 7:=U _ (G (H (F l3))) (Y 1359 rs)
lemma D0:T kg ag 10 ml:=N (H (H (F l3))) (E (Y 3839 rc) (E ti (E (Y 3839 rj) (E (Y 3839 ra) (E zI (E vS (E vG (E (Y 3839 px) (E (Y 3839 rs) (E (Y 3839 qt) J)))))))))) (by decide +kernel)
lemma D2:T kg ag 10 jI:=B ps (F (H (F l3))) DZ (rootFree_reqMono (I (H (F l3))) D0)
lemma D4:T kg ag 10 oQ:=B kf (G (F (F l3))) D1 (rootFree_reqMono (H (F (F l3))) D2)
lemma D6:T kg ag 10 pp:=B 63 (F (F (F l3))) D3 D4
lemma D8:T kg ag 10 mu:=B lE (I (F (F l3))) D5 D6
lemma D9:T kg ag 10 []:=B kk (G (I (F l3))) D7 D8
lemma z3:X kg ag 10:=subRefuteFrom_of_rootFree D9
lemma ES:T jt ag 11 la:=N (H (I (F l3))) (E z3 J) (by decide +kernel)
lemma xQ:X oj aC 7:=U _ (F (I (F l3))) (Z (H (I (G lU))) vp)
lemma Ei:T jU aC 9 []:=N (I (I (F l3))) (E xQ J) (by decide +kernel)
lemma Eg:T jU an 9 kH:=N (G (G (I l3))) (E sG J) (by decide +kernel)
lemma Ee:T jU bi 9 rg:=rootFree_of_subRefuteFrom _ (Z (H (G (I l3))) tp)
lemma Ea:X pF ar 6:=U _ (F (G (I l3))) (Z (G (F (H lV))) w5)
lemma Eb:X kI ar 6:=U _ (I (G (I l3))) (Z (G (F (H lV))) w5)
lemma xR:X 229432 ad 4:=U _ (G (H (I l3))) (Z (F (H (F lT))) pA)
lemma xS:X oK ad 4:=U _ (H (H (I l3))) (Z (I (I (G lV))) ro)
lemma vT:X t6 ad 7:=O (F (H (I l3))) (E ro (E xR (E xS (E uB J)))) (by decide +kernel)
lemma Ec:T jU ar 9 jg:=N (I (H (I l3))) (E Ea (E Eb (E (Z (G (G (H l3))) vT) (E (Z (G (G (H l3))) vR) J)))) (by decide +kernel)
lemma sQ:X oZ INP_ALL 5:=U _ (G (F (I l3))) (Y 1803 qt)
lemma qE:X pF INP_ALL 5:=U _ (H (F (I l3))) (Y 1799 qo)
lemma sr:X n5 INP_ALL 5:=U _ (F (F (I l3))) (Y 2842 sy)
lemma rA:X 3640 INP_ALL 3:=U _ (I (F (I l3))) (Y 1605 rt)
abbrev uU:List St:=(Rq jt lL gp INP_ALL jy i5 qr 0x268a49659659659659228a38e3 11).flatMap (kidsL jt i5 qr 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EF:(Rq jt lL gp INP_ALL jy i5 qr 0x268a49659659659659228a38e3 11).all (fun s=>!isGoalW lL s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EE:(uU.take 6).all (Fn jt lL lq i5 qr 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ED:((uU.drop 6).take 25).all (Fn jt lL lq i5 qr 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EC:(uU.drop 31).all (Fn jt lL lq i5 qr 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lQ:((((((((((checkNodeS jU lg nJ jb o6 0x9659659659249249248e38e38e38a2861 9 f3)&&(ad.all (fun a=>a==jk||ar.contains a)))&&(jf.all (fun r=>[jk,jx,jp,jj].contains r)))&&(jg.all (fun r=>[jp,jx,jj].contains r)))&&((((checkNodeS ka lg m4 i8 32 32 10 cw)&&(chkTr (unpackSw 0x4e25e05644a359f52165c75c61d1e42e226019f2a32217a305014e0d201110d08f352450) nG kI aj aM))&&(chkTr (unpackSw 0x1e12e42a31a025f2226627647236216e069f7c38c68857828418044d549555534f30f3cf) qQ kJ aj aN))&&(chkTr (unpackSw 0x1e32e429f1a026222165d7197df89f4d759304510135140d) me nd aj a3)))&&((((chkTr (unpackSw 0x1e02e42a319f262221) mX nd aj a3)&&(checkNodeS m5 3833593894 38706872321 je lP 9054370 9 f4))&&(chkTr (unpackSw 0x1c62042c12822431857d88168d38948557974d35d705209014d10e0cf01135e39c45941a3db31d) k8 m5 ah cx))&&(cx.all (fun a=>aj.contains a))))&&((((chkTr (unpackSw 0x4c25c65444815855036427466c4601705683) mH k8 ae cy)&&(cy.all (fun a=>ah.contains a)))&&(checkNodeS jt lL lq i5 32 33 11 f5))&&(checkNodeS jt lL lq i5 32 33 11 f6)))&&(((((((chkTr (unpackSw 0x1e02e42a319f2622216427467056016c4683) qe nd aj a3)&&(chkTr (unpackSw 0x3df3224644233a03615535146e261f7647236a16600c108285f820247208) mv nc aj cr))&&(chkTr (unpackSw mn) mH kK INP_ALL dz))&&(chkTr (unpackSw 0x1580130d6095054117) k8 mH INP_ALL f7))&&((((chkTr (unpackSw 0x10b08a0c914700c04839044d8978168558d37987d469c759) oa p4 INP_ALL dJ)&&(checkNodeS wu 885178368 137428992 od 32 32 6 f8))&&(chkTr (unpackSw t7) t6 wu INP_ALL f9))&&(checkNodeS jU lg nJ jb j5 2303756208290 8 ga)))&&((((chkTr (unpackSw 0x5550c36db2498613cf4d504365b1c97e134f) t8 pT INP_ALL dj)&&(chkTr (unpackSw 0x82268409651c20a3907461587a261601c48418a310705117642054) t9 t8 INP_ALL bo))&&(checkNodeS ua 885178368 64561938432 je lP 8530080 7 gb))&&(chkTr (unpackSw mg) 64440483900 ua INP_ALL gc)))&&((((chkTr (unpackSw 0xc0520980e410615e1cd21325f28c2d93943e041245a5615985db6e371e8a4) 47256177452 np ak bp)&&(checkNodeS ka lg m4 i8 jk 37086439712 9 ge))&&(chkTr (unpackSw 0x2921e425819e2063633d731d38585479a8027467056426d561b683495504003) qa rO aw ct))&&(checkNodeS ka lg m4 i8 ou wn 9 gf))))&&(((((((checkNodeS ka lg m4 i8 ou 2146 9 gg)&&(chkTr (unpackSw nh) 3728270 sw INP_ALL cR))&&(chkTr (unpackSw 0x5535143df3223a03614234640c10822472086d969a) 7518028231 3728270 INP_ALL gh))&&(checkNodeS wv 3288334406 4347134337 0x3fffffffffffff og 137312 8 gi))&&((((chkTr (unpackSw 0x7647236616df6a06224644233603e23a131f1c92477e185f0430c14d5553) ub wv ag dK)&&(dK.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x56249f5214e35a05e43510451cb65d) 30072227612 ub ag dL))&&(dL.all (fun a=>ag.contains a))))&&((((checkNodeS ka lg m4 i8 32 32 9 gj)&&(checkNodeS ww 3221225536 4296802688 qI 0 0 3 []))&&(chkTr (unpackSw 0x1d52162d42972531987c38048c28858417864c45015c35855464820460861410c134f3904503cd65b69c75c6d9) 47256174636 ww INP_ALL gk))&&(checkNodeS ka lg m4 i8 kR 0x9248e58a28a0 9 gl)))&&((((INP_ALL.all (fun a=>a==jj||aw.contains a))&&(INP_ALL.all (fun a=>a==jk||ak.contains a)))&&(checkNodeS jt lL lq i5 kR 0x8659628a2924 11 gm))&&(chkTr (unpackSw 0xb30848960c78a0514cf6527d00976988160e36e4706) jH jH af dM))))&&(((((((dM.all (fun a=>ao.contains a))&&(checkNodeS jt lL lq i5 32 33 11 cT))&&(chkTr (unpackSw 0x3511cb7e30454d765d) 203889 wp INP_ALL cM))&&(chkTr (unpackSw 0x5535145983c730a38834940c44b0c108210685f8208a46d969a71e) 9701733 nc INP_ALL bE))&&((((chkTr (unpackSw mg) qe mX INP_ALL cL)&&(chkTr (unpackSw 0x3512e419f2622211e32a01580130d609505711465d) mz wp INP_ALL cM))&&(chkTr (unpackSw 0x1170980d615501305439220c82469e) qc p4 INP_ALL dJ))&&(chkTr (unpackSw 0x970e315100b05d3983e430c35e21325f1d98167dc4db) jH jH aw bk)))&&((((checkNodeS jt lL lq i5 qf 0x8668a49659659659659228a38e3 11 gn)&&(checkNodeS jt lL lq i5 qr 0x268a49659659659659228a38e3 11 gp))&&(jy.all (fun r=>[jj,63,ps,lE,kk,kf,jP,jx,jp,jk].contains r)))&&(INP_ALL.all (fun a=>a==ps||af.contains a))))&&((((jJ.all (fun r=>[ps,63,lE,kk,kf,jP,jx,jp,jk].contains r))&&true)&&true)&&true)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ed:T jU ad 9 jf:=N (G (G (G lQ))) (E (Y 4091 px) (E vT (E vR (E uB (E (Y 4091 qt) (E (Y 4091 sQ) (E (Y 4091 qo) (E (Y 4091 qy) (E (Y 4091 qE) (E (Y 4091 sr) (E (Y 4091 sc) (E vt (E xS (E ro (E xR (E w3 (E (Y 4091 sh) (E (Y 4091 qB) (E (Y 4091 ru) (E (Y 4091 rA) (E (Y 4091 q3) (E (Y 4091 ry) J)))))))))))))))))))))) (by decide +kernel)
lemma Ef:T jU ad 9 jg:=B jk (H (G (G lQ))) Ec (rootFree_reqMono (F (G (G lQ))) Ed)
lemma Eh:T jU ad 9 rg:=B jp (G (I (H lZ))) Ee (rootFree_reqMono (I (G (G lQ))) Ef)
lemma Ej:T jU ad 9 kH:=B jx (F (I (G lX))) Eg Eh
lemma Ek:T jU ad 9 []:=B jj (F (F (G lX))) Ei Ej
lemma uR:X jU ad 9:=subRefuteFrom_of_rootFree Ek
lemma vU:X ka ad 10:=O (G (H (G lQ))) (E uR J) (by decide +kernel)
lemma EQ:T jt ad 11 kv:=N (I (H (H l3))) (E vU J) (by decide +kernel)
lemma El:X nG aj 6:=U _ (H (H (G lQ))) (Z (I (G (I lT))) qx)
lemma xT:X qQ aj 6:=U _ (F (H (G lQ))) (Z (I (I (F lT))) q9)
lemma Em:X me aj 6:=U _ (I (H (G lQ))) (Z (I (H (H lR))) sZ)
lemma En:X mX aj 6:=U _ (G (F (G lQ))) (Z (I (H (H lR))) sZ)
lemma z4:X m5 aj 9:=O (H (F (G lQ))) (E El (E xT (E Em (E En J)))) (by decide +kernel)
lemma vV:X k8 ah 9:=U _ (F (F (G lQ))) (Z (I (F (G lQ))) z4)
lemma z5:X mH ae 9:=U _ (G (I (G lQ))) (Z (H (I (G lQ))) vV)
lemma EO:T jt ae 11 k0:=N (F (I (G lQ))) (E z5 J) (by decide +kernel)
lemma EM:T jt ah 11 kT:=N (I (I (G lQ))) (E vV J) (by decide +kernel)
lemma EA:X qe aj 6:=U _ (G (G (H lQ))) (Z (I (H (H lR))) sZ)
lemma EB:X mv aj 6:=U _ (H (G (H lQ))) (Z (H (H (I lW))) sF)
lemma qF:X mH INP_ALL 8:=U _ (F (G (H lQ))) (Y 1895 rx)
lemma rC:X k8 INP_ALL 8:=U _ (I (G (H lQ))) (Y 3687 qF)
lemma rB:X oa INP_ALL 6:=U _ (G (H (H lQ))) (Y 871 tj)
lemma z6:X wu INP_ALL 6:=O (H (H (H lQ))) (E vE J) (by decide +kernel)
lemma tq:X t6 INP_ALL 6:=U _ (F (H (H lQ))) (Y 3868 z6)
lemma rd:X jU INP_ALL 8:=O (I (H (H lQ))) (E qy (E qE (E px (E rA (E sr (E rB (E tq J))))))) (by decide +kernel)
lemma vW:X t8 INP_ALL 4:=U _ (G (F (H lQ))) (Y 3628 sJ)
lemma z7:X t9 INP_ALL 4:=U _ (H (F (H lQ))) (Y 3372 vW)
lemma tr:X ua INP_ALL 7:=O (F (F (H lQ))) (E vJ (E vW (E z7 (E z6 J)))) (by decide +kernel)
lemma ts:X 64440483900 INP_ALL 7:=U _ (I (F (H lQ))) (Y 3900 tr)
lemma Eo:X 47256177452 ak 6:=U _ (G (I (H lQ))) (Z (F (F (G lR))) sB)
lemma Ex:T ka ak 9 []:=N (H (I (H lQ))) (E (Y 2047 rd) (E (Y 2047 vW) (E (Y 2047 tk) (E (Y 2047 ts) (E Eo (E (Y 2047 vL) J)))))) (by decide +kernel)
lemma Ep:X qa aw 7:=U _ (F (I (H lQ))) (Z (G (F (F lX))) r6)
lemma Ev:T ka aw 9 nW:=N (I (I (H lQ))) (E Ep (E (Y 3071 px) J)) (by decide +kernel)
lemma Et:T ka al 9 nl:=N (G (G (F lQ))) (E zT (E xz J)) (by decide +kernel)
lemma re:X 3728270 INP_ALL 6:=U _ (H (G (F lQ))) (Y 463 tn)
lemma vX:X 7518028231 INP_ALL 6:=U _ (F (G (F lQ))) (Y 911 re)
lemma z8:X wv ai 8:=O (I (G (F lQ))) (E (Y 3967 xq) (E (Y 3967 xE) (E (Y 3967 vX) J))) (by decide +kernel)
lemma vY:X ub ag 8:=U _ (G (H (F lQ))) (Z (H (H (F lQ))) z8)
lemma z9:X 30072227612 ag 8:=U _ (F (H (F lQ))) (Z (I (H (F lQ))) vY)
lemma Er:T ka ag 9 jm:=N (G (F (F lQ))) (E z9 J) (by decide +kernel)
lemma xU:X ww INP_ALL 3:=O (H (F (F lQ))) J (by decide +kernel)
lemma Aa:X 47256174636 INP_ALL 3:=U _ (F (F (F lQ))) (Y 490 xU)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Es:T ka INP_ALL 9 jf:=N (I (F (F lQ))) (E rd (E uL (E vL (E tk (E Aa (E sr (E sJ (E vW J)))))))) (by decide +kernel)
lemma Eu:T ka INP_ALL 9 jm:=B jx (F (F (H lY))) Er Es
lemma Ew:T ka INP_ALL 9 nl:=B jp (I (F (H lY))) Et Eu
lemma Ey:T ka INP_ALL 9 nW:=B jj (G (I (F lQ))) Ev Ew
lemma Ez:T ka INP_ALL 9 []:=B jk (H (I (F lQ))) Ex Ey
lemma xV:X ka INP_ALL 9:=subRefuteFrom_of_rootFree Ez
lemma EK:T jt aj 11 j0:=N (F (I (F lQ))) (E EA (E EB (E (Y 4063 qF) (E (Y 4063 rC) (E (Y 4063 sn) (E (Y 4063 qn) (E (Y 4063 ra) (E (Y 4063 xV) J)))))))) (by decide +kernel)
lemma xW:X jH af 9:=U _ (I (I (F lQ))) (Z (G (G (I lQ))) uO)
lemma EI:T jt af 11 jL:=N (H (G (I lQ))) (E xW J) (by decide +kernel)
lemma tu:X 203889 INP_ALL 5:=U _ (F (G (I lQ))) (Y 2247 r8)
lemma xX:X 9701733 INP_ALL 5:=U _ (I (G (I lQ))) (Y 1677 o5)
lemma sR:X qe INP_ALL 5:=U _ (G (H (I lQ))) (Y 2424 u8)
lemma uS:X mz INP_ALL 5:=U _ (H (H (I lQ))) (Y 2247 r8)
lemma uT:X qc INP_ALL 6:=U _ (F (H (I lQ))) (Y 871 tj)
lemma Ab:X jH aw 9:=U _ (I (H (I lQ))) (Z (H (H (I lZ))) sp)
lemma EG:T jt aw 11 jJ:=N (G (F (I lQ))) (E (Y 3071 rs) (E (Y 3071 px) (E (Y 3071 rc) (E (Y 3071 qF) (E (Y 3071 rx) (E (Y 3071 tj) (E (Y 3071 qE) (E (Y 3071 q2) (E (Y 3071 tu) (E (Y 3071 qy) (E (Y 3071 qC) (E (Y 3071 xX) (E (Y 3071 sR) (E (Y 3071 uS) (E (Y 3071 uT) (E (Y 3071 rC) (E (Y 3071 sJ) (E Ab J)))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EH:T jt INP_ALL 11 jy:=N (H (F (I lQ))) (E rs (E px (E rc (E qF (E rx (E tj (E qE (E q2 (E tu (E qy (E qC (E xX (E sR (E uS (E uT (E rC (E sJ J))))))))))))))))) (expandR jt lL lq i5 qr 8 (Rq jt lL gp INP_ALL jy i5 qr 0x268a49659659659659228a38e3 11) EF (all_first uU (Fn jt lL lq i5 qr 10) 6 EE (all_next uU (Fn jt lL lq i5 qr 10) 6 25 ED EC)))
lemma EJ:T jt INP_ALL 11 jJ:=B jj (G (I (F lQ))) EG (rootFree_reqMono (F (F (I lQ))) EH)
lemma EL:T jt INP_ALL 11 jL:=B ps (I (F (I lQ))) EI (rootFree_reqMono (G (I (I lQ))) EJ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l5:((((((((((jL.all (fun r=>[kf,63,lE,kk,jP,jx,jp,jk].contains r))&&(j0.all (fun r=>[kk,63,lE,jP,jx,jp,jk].contains r)))&&(INP_ALL.all (fun a=>a==63||ae.contains a)))&&(INP_ALL.all (fun a=>a==lE||ad.contains a)))&&((((kv.all (fun r=>[jx,jP,jp,jk].contains r))&&(la.all (fun r=>[jp,jP,jk].contains r)))&&(mr.all (fun r=>[jk,jP].contains r)))&&(INP_ALL.all (fun a=>a==jP||ao.contains a))))&&((((chkTr (unpackSw 0x11d09b0dc15e01905a) 66537905984 jt INP_ALL cz)&&(chkTr (unpackSw nh) rM rT ae bY))&&(chkTr (unpackSw oE) oj n6 INP_ALL dq))&&(chkTr (unpackSw 0x5444835014c55825c630f3510e202109f0631201642621a121f1e32a02e461b65d) pX oj INP_ALL gq)))&&((((checkNodeS m6 wx 12884910473 jb mx 546187554 9 gr)&&(chkTr (unpackSw 0x1140a00c815a00e41339f3c74592962222dc89882485c8de7997da5185dd69e) 46171077355 m6 ai b5))&&(b5.all (fun a=>ae.contains a)))&&(checkNodeS jv lM lr i5 ou 2209 11 gt)))&&(((((((chkTr (unpackSw 0x419030a49662279c0451d134b4d76637dd08520b39151769d8232917232d2764) pR o0 al bt)&&(checkNodeS m7 3221278742 30064844809 Bn jk 37053417762 9 gu))&&(checkNodeS m7 3221278742 30064844809 Bn mx 546195746 9 gv))&&(chkTr (unpackSw 0x10708d0d315905f40c3923d845e31936420c2572dd1e38248548da59d51e55e5db4994da6de) 37590284515 m7 ao dN))&&((((dN.all (fun a=>ae.contains a))&&(checkNodeS jv lM lr i5 32 33 11 gw))&&(chkTr (unpackSw 0x1110920ce14f01004d3cd30e2a32242602e11a21df85f7a051855449469e6da61a) 36507361314 os ad aU))&&(chkTr (unpackSw 0x2d128d1ce25019220f44d40d8c58817c284478680375d7195d7593141101) 45097328682 kJ ad aN)))&&((((checkNodeS uc 2160230450 60132237320 je kR 0x862924923823 9 gx)&&(chkTr (unpackSw 0x1070810d314d01905f40c38d3d831e36420725719d1e381f85479a51349c699) 46182349504 uc ak dO))&&(dO.all (fun a=>ad.contains a)))&&(checkNodeS jv lM lr i5 ou wn 11 gy)))&&((((chkTr (unpackSw 0x1ce24f2102912d218d5550c36db861) mf nI ah cs)&&(chkTr (unpackSw 0x58a51c4845d04e221d1852d11e309914d05f41d39b3dc31945b36181a8da69e) nv mf al bA))&&(bA.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x2086a008281451a38e28871410289a5a040e6e285661f7937648d8) oy nv al dP))))&&(((((((dP.all (fun a=>al.contains a))&&(chkTr (unpackSw ud) nt oy al dQ))&&(dQ.all (fun a=>al.contains a)))&&(chkTr (unpackSw lz) lC kW al cA))&&((((cA.all (fun a=>ad.contains a))&&(checkNodeS jv lM lr i5 ou 2146 11 gz))&&(chkTr (unpackSw 0x11f08d0d31410070594243923d844730c35e2a32242572df1a31dd8a18558df7db59b51e5545d949d4da71e6996da) nN k5 au bn))&&(checkNodeS kp qV qg jb 32 32 9 dR)))&&((((checkNodeS kp qV qg jb 32 33 9 dt)&&(chkTr (unpackSw 0x4845104e258a5dc3dc30639236440c45e08605f10715920c1e32dd8248da69e) kp m6 ao b5))&&(chkTr (unpackSw 0x20e2c229426019a7ce80f8c389584f79b5115c555149d0920d201e35a38d45e41d3db3196d9) nN k5 aC bn))&&(chkTr (unpackSw mn) ue mB INP_ALL dr)))&&((((chkTr (unpackSw 0x5841017032818824060d36d52538543d814d74f2cd8ce05f6611df099219007) nN ue INP_ALL gA)&&(chkTr (unpackSw 0x3cd5414845c65855034c26c46017467056836420c185f247) 200753 mq ad bj))&&(chkTr (unpackSw 0x74d61271164e6d068f2d31982971d42562158c17868857c2844803) 798723 nq ad aX))&&(checkNodeS kp qV qg jb j5 2443376208161 9 gB))))&&(((((((jM.all (fun r=>[jj,jP,jq,jk].contains r))&&(jV.all (fun r=>nX.contains r)))&&(chkTr (unpackSw 0x3d530344f40939b3614845d558a51c4e260675b70c66414310705f8e18882c9) m6 kp ag dS))&&(dS.all (fun a=>ad.contains a)))&&((((chkTr (unpackSw mO) 1864128 tV INP_ALL bD)&&(checkNodeS wy 3221246016 4296810880 j8 og 141473 6 gC))&&(checkNodeS qU qP 4296810497 ja 0 0 7 []))&&(checkNodeS nO wx 12888842633 i8 j5 2374588840163 10 gD)))&&((((checkNodeS nO wx 12888842633 i8 jk 34922707171 10 gE)&&(checkNodeS jv lM lr i5 32 32 11 gF))&&(checkNodeS jv lM lr i5 32 34 11 gG))&&(checkNodeS jv lM lr i5 32 34 11 dw)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma EN:T jt INP_ALL 11 j0:=B kf (I (G (I lY))) EK (rootFree_reqMono (G (G (G l5))) EL)
lemma EP:T jt INP_ALL 11 kT:=B kk (H (H (I lY))) EM (rootFree_reqMono (H (G (G l5))) EN)
lemma ER:T jt INP_ALL 11 k0:=B 63 (F (G (G l5))) EO EP
lemma ET:T jt INP_ALL 11 kv:=B lE (I (G (G l5))) EQ ER
lemma EV:T jt INP_ALL 11 la:=B jx (F (F (H lY))) ES (rootFree_reqMono (G (H (G l5))) ET)
lemma EX:T jt INP_ALL 11 mr:=B jp (I (F (H lY))) EU (rootFree_reqMono (H (H (G l5))) EV)
lemma EZ:T jt INP_ALL 11 k6:=B jk (H (I (F lQ))) EW (rootFree_reqMono (F (H (G l5))) EX)
lemma E0:T jt INP_ALL 11 []:=B jP (I (H (G l5))) EY EZ
lemma tv:X jt INP_ALL 11:=subRefuteFrom_of_rootFree E0
lemma sW:X 66537905984 INP_ALL 11:=U _ (G (F (G l5))) (Y 3951 tv)
lemma Ac:X rM ae 6:=U _ (H (F (G l5))) (Z (F (H (G lX))) vA)
lemma ss:X oj INP_ALL 5:=U _ (F (F (G l5))) (Y 1820 vE)
lemma rD:X pX INP_ALL 5:=U _ (I (F (G l5))) (Y 1805 ss)
lemma vZ:X m6 ae 9:=O (G (I (G l5))) (E s9 (E ta (E Ac (E (Y 4094 rD) (E sM J))))) (by decide +kernel)
lemma xY:X 46171077355 ai 9:=U _ (H (I (G l5))) (Z (F (I (G l5))) vZ)
lemma FU:T jv ai 11 []:=N (I (I (G l5))) (E xY (E xg J)) (by decide +kernel)
lemma E1:X pR al 6:=U _ (G (G (H l5))) (Z (I (H (I lS))) vg)
lemma E2:T m7 aK 9 []:=N (H (G (H l5))) (E (Z (H (G (F lZ))) s8) (E (Z (H (G (F lZ))) qw) (E (Z (H (G (F lZ))) ta) (E (Y 3582 rD) (E (Z (H (G (F lZ))) r7) (E (Z (F (G (F lZ))) E1) J)))))) (by decide +kernel)
lemma E3:T m7 ae 9 mk:=N (F (G (H l5))) (E s8 (E qw (E ta (E (Y 4094 rD) (E r7 J))))) (by decide +kernel)
lemma E4:T m7 ae 9 []:=B jp (F (G (I lZ))) E2 E3
lemma Ad:X m7 ae 9:=subRefuteFrom_of_rootFree E4
lemma xZ:X 37590284515 ao 9:=U _ (I (G (H l5))) (Z (G (H (H l5))) Ad)
lemma FR:T jv ao 11 jl:=N (H (H (H l5))) (E xZ J) (by decide +kernel)
lemma E5:X 36507361314 ad 4:=U _ (F (H (H l5))) (Z (I (F (I lU))) rn)
lemma E6:X 45097328682 ad 6:=U _ (I (H (H l5))) (Z (I (I (F lT))) q9)
lemma v0:X uc ad 9:=O (G (F (H l5))) (E (Y 4091 uI) (E q8 (E (Y 4091 uJ) (E ro (E E5 (E xR (E E6 (E r5 J)))))))) (by decide +kernel)
lemma v2:X 46182349504 ak 9:=U _ (H (F (H l5))) (Z (F (F (H l5))) v0)
lemma FP:T jv ak 11 jC:=N (I (F (H l5))) (E v2 (E vQ J)) (by decide +kernel)
lemma v3:X mf ah 8:=U _ (G (I (H l5))) (Z (H (F (H lX))) vD)
lemma Ae:X nv al 8:=U _ (H (I (H l5))) (Z (F (I (H l5))) v3)
lemma Af:X oy al 8:=U _ (I (I (H l5))) (Z (G (G (F l5))) Ae)
lemma E7:X nt al 8:=U _ (H (G (F l5))) (Z (F (G (F l5))) Af)
lemma Ag:X lC al 9:=U _ (I (G (F l5))) (Z (G (H (F l5))) sd)
lemma FN:T jv al 11 jo:=N (H (H (F l5))) (E E7 (E Ag J)) (by decide +kernel)
lemma E8:X nN au 8:=U _ (F (H (F l5))) (Z (G (G (F l3))) sq)
lemma Fi:T kp au 9 []:=N (I (H (F l5))) (E E8 J) (by decide +kernel)
lemma Fg:T kp ar 9 jl:=N (G (F (F l5))) (E zD J) (by decide +kernel)
lemma Ah:X kp ao 9:=U _ (H (F (F l5))) (Z (F (I (G l5))) vZ)
lemma Fe:T kp ap 9 jV:=rootFree_of_subRefuteFrom _ (Z (H (F (H lZ))) Ah)
lemma E9:X nN aC 8:=U _ (F (F (F l5))) (Z (G (G (F l3))) sq)
lemma Fc:T kp aC 9 jo:=N (I (H (F l5))) (E E9 J) (by decide +kernel)
lemma sS:X ue INP_ALL 7:=U _ (I (F (F l5))) (Y 935 rr)
lemma rE:X nN INP_ALL 7:=U _ (G (I (F l5))) (Y 2727 sS)
lemma Fa:X 200753 ad 4:=U _ (H (I (F l5))) (Z (I (I (G lV))) ro)
lemma Fb:X 798723 ad 4:=U _ (F (I (F l5))) (Z (H (G (F lR))) va)
lemma Fd:T kp ad 9 jM:=N (I (I (F l5))) (E (Y 4091 rE) (E zP (E uG (E Fa (E Fb (E (Y 4091 qp) (E (Y 4091 rb) J))))))) (by decide +kernel)
lemma Ff:T kp ad 9 jo:=B jj (F (F (G lX))) Fc (rootFree_reqMono (G (G (I l5))) Fd)
lemma Fh:T kp ad 9 jV:=B jP (G (G (H lX))) Fe Ff
lemma Fj:T kp ad 9 jl:=B jk (H (G (G lQ))) Fg (rootFree_reqMono (H (G (I l5))) Fh)
lemma Fk:T kp ad 9 []:=B jq (G (I (G lX))) Fi Fj
lemma v4:X kp ad 9:=subRefuteFrom_of_rootFree Fk
lemma v5:X m6 ag 9:=U _ (F (G (I l5))) (Z (I (G (I l5))) v4)
lemma x8:X 1864128 INP_ALL 3:=U _ (G (H (I l5))) (Y 1830 xv)
lemma Ai:X wy ah 6:=O (H (H (I l5))) (E (Y 4087 se) (E (Y 4087 x8) (E (Y 4087 xU) J))) (by decide +kernel)
lemma Fl:X qU ay 7:=O (F (H (I l5))) J (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fm:T nO ay 10 []:=N (I (H (I l5))) (E (Z (H (I (H l3))) ti) (E (Y 3831 tn) (E (Y 3831 vX) (E (Z (H (I (H l3))) vY) (E (Z (H (I (H l3))) v5) (E (Z (G (I (H l3))) Ai) (E Fl J))))))) (by decide +kernel)
lemma Fo:T nO ag 10 mu:=N (G (F (I l5))) (E (Y 3839 q4) (E ti (E (Y 3839 tn) (E (Y 3839 vX) (E vY (E v5 J)))))) (by decide +kernel)
lemma Fp:T nO ag 10 []:=B kk (G (I (F l3))) Fm Fo
lemma Aj:X nO ag 10:=subRefuteFrom_of_rootFree Fp
lemma FL:T jv ag 11 js:=N (H (F (I l5))) (E Aj J) (by decide +kernel)
lemma FJ:T jv ah 11 j6:=N (F (F (I l5))) (E vC J) (by decide +kernel)
lemma FH:T jv ad 11 kA:=N (I (F (I l5))) (E sH J) (by decide +kernel)
abbrev yb:List St:=(Rq jv lM gQ INP_ALL j1 i5 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820 0x279e79e79e79a69a69a69a59659659659659659659659659659659659249249249249248e38e38e2 11).flatMap (kidsL jv i5 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FA:(Rq jv lM gQ INP_ALL j1 i5 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820 0x279e79e79e79a69a69a69a59659659659659659659659659659659659249249249249248e38e38e2 11).all (fun s=>!isGoalW lM s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fz:(yb.take 15).all (Fn jv lM lr i5 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fy:(yb.drop 15).all (Fn jv lM lr i5 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l6:((((((((((checkNodeS jv lM lr i5 32 34 11 gH)&&(chkTr (unpackSw 0x12309f0e116202406038d3cd44d2972132552d61981d482485f5185536996d9759) mG qS aj b4))&&(checkNodeS jv lM lr i5 32 34 11 dT))&&(checkNodeS jv lM lr i5 32 34 11 gI))&&((((chkTr (unpackSw 0x4d36591c77df04d1520d000e11108f) nP nG INP_ALL di)&&(chkTr (unpackSw 0x5544942a32212601a22e41df11108f0ce01015204d3cd30e85f7a06da61a) 40812306470 oa INP_ALL dU))&&(chkTr (unpackSw 0x44f3cf2d51932582161d42978e18611560130d509805411775b6db) nA nn INP_ALL b9))&&(chkTr (unpackSw tH) pZ ol INP_ALL gJ)))&&((((chkTr (unpackSw pn) 39738298405 oa INP_ALL dU)&&(chkTr (unpackSw 0x2476d90c185f5533cd28771910189f59340d20769908181f51338d) 143395 qN ai b3))&&(checkNodeS mh wz uf jb 0x20820820820820820820 0x238638628a28628e28a1 8 gK))&&(chkTr (unpackSw 0x82469e08651820c392) ug pb ak cB)))&&((((cB.all (fun a=>ag.contains a))&&(chkTr (unpackSw 0x6546d6717758695613) mG ug ak cB))&&(cB.all (fun a=>ak.contains a)))&&(checkNodeS mh wz uf jb o3 0x1f8628a28628e28a1 8 gL)))&&(((((((checkNodeS mh wz uf jb lp 0x8628a28628e28a1 8 gM)&&(chkTr (unpackSw 0x2892c98a18e110314340f44f5955d571b75b) 16106128335 p9 INP_ALL dG))&&(chkTr (unpackSw 0x4e25ca48459c51066374b6056911e418621278280e08d) 46170901227 mF INP_ALL bZ))&&(chkTr (unpackSw ud) tL oV INP_ALL ca))&&((((chkTr (unpackSw 0x28c1cc8a47e40d60131180571540953d631341435845739571e65e) qh ks INP_ALL cS)&&(checkNodeS Bo 612368422 35129728 ja 32 32 4 gN))&&(chkTr (unpackSw 0x68f80f7528d264e7ce7118916d085060d78d) 10119590 Bo INP_ALL gO))&&(chkTr (unpackSw kE) 11184768 t9 INP_ALL gP)))&&((((chkTr (unpackSw 0x1200820ce14801405a4243883d244c31835e2a32202642e31971dd8a181a85d8e07957db59d51e55a5db49a4dc71e69c61a) 36516274176 pf INP_ALL bF)&&(checkNodeS jv lM lr i5 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820 0x279e79e79e79a69a69a69a59659659659659659659659659659659659249249249249248e38e38e2 11 gQ))&&(jE.all (fun r=>[kf,ps,lE,kk,jP,jq,jx,jp,jk].contains r)))&&(j6.all (fun r=>[jx,jP,jq,jp,jk].contains r))))&&((((js.all (fun r=>nY.contains r))&&(jo.all (fun r=>o7.contains r)))&&(chkTr (unpackSw 0x74d7076596d369f60144e4083413d43a03022c12811c22582241868e08a07df8557831421010d75d45944d3) qi j4 ai b6))&&(b6.all (fun a=>ad.contains a)))))&&(((((((chkTr (unpackSw 0x58a5225504845dc4d028922124f1832db1e211b0a40d200615e05c4223a03ce31c45a8a179b8dd61e) nQ j4 ai b6)&&(checkNodeS jw lN lt jh ou wn 11 gR))&&(chkTr (unpackSw 0x49c5224d058a5c431a3a04084420dc01909f05a10715919d2232dd79b8db61e) 31632656192 jH ao bk))&&(checkNodeS jw lN lt jh ou wn 11 gS))&&((((checkNodeS jw lN lt jh ou 2210 11 gT)&&(chkTr (unpackSw 0x4d55c356148959b50f6437466e460c7066921c92c125f28120d7e18c488481005214509134f) qT n9 ag aZ))&&(chkTr (unpackSw 0x11f0810d914d01304742339f3dd46331734b2a121325b2df1951d38a281985c8dd7967db59b55a5d94946de) qj mw aw bN))&&(chkTr (unpackSw 0x8a128971b10359540f8e12c975b1435d544f) qk qj ag cC)))&&((((cC.all (fun a=>aw.contains a))&&(chkTr (unpackSw 0x10309b0d514f00906141b39d3d745b30b36329521c2562d71961e289c8198538d57967d659951a5545dc69e) 119275975 np ag bp))&&(chkTr (unpackSw 0x904f09b0d511b1611cd2192532992df31935139d3d741b4634994db51a55b59d5e061f66369e6e07217647e1864) 238551950 np ag bp))&&(chkTr (unpackSw 0x10708d0d915305f4093db45536125d2d71e385a8d459d51b55c5dc4994da6de) qi jG ag bC)))&&((((bC.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x470930d911f14d1931c921525b2a12cf31f3613973dd4234634d555a5a05e161f6606a16de7247637e1863) 15270937472 tG ag dV))&&(dV.all (fun a=>af.contains a)))&&(checkNodeS 16361718735 3288334918 13073383817 0x7ffffffffffffffffffffff j5 2440137939107 10 gU))))&&(((((((checkNodeS jw lN lt jh 32 32 11 gV)&&(checkNodeS jw lN lt jh ou 2209 11 gW))&&(chkTr (unpackSw 0x840c518d1ce21025128f2d23913d14994da51c55d59b5de69d6dd822863) qk mf aq bA))&&(checkNodeS jw lN lt jh 32 34 11 gX))&&((((checkNodeS jw lN lt jh 32 34 11 gY)&&(checkNodeS jw lN lt jh 32 33 11 cT))&&(chkTr (unpackSw 0x51455429120e24f18d2d21d011d09a0db01915e05c4233a03e131f46436269c6da) nQ j4 aj b6))&&(checkNodeS jw lN lt jh 32 33 11 gZ)))&&((((chkTr (unpackSw 0x26019f2a31e22e42210d40131170561580953d63134173544583955546da) nz ks INP_ALL cS)&&(chkTr (unpackSw uh) 20406076627 mF INP_ALL bZ))&&(chkTr (unpackSw 0x54948a50b4c85875cc3db31c39d35a41945e0e10220a306011f16424b18985d79b8197da89c8de) ms nc INP_ALL bE))&&(chkTr (unpackSw 0x4e05df5614a45a35226487476c960c70b68a1410c344d3cf) nu ld INP_ALL bH)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma FF:T jv af 11 kq:=N (G (G (G l6))) (E wI J) (by decide +kernel)
lemma x9:X mG aj 8:=U _ (H (G (G l6))) (Z (H (G (G lZ))) sM)
lemma FD:T jv aj 11 kh:=N (F (G (G l6))) (E x9 J) (by decide +kernel)
lemma FB:T jv ae 11 jE:=N (I (G (G l6))) (E sM J) (by decide +kernel)
lemma sT:X nP INP_ALL 5:=U _ (G (H (G l6))) (Y 2281 sI)
lemma v6:X 40812306470 INP_ALL 6:=U _ (H (H (G l6))) (Y 2831 rB)
lemma uV:X nA INP_ALL 5:=U _ (F (H (G l6))) (Y 2726 rY)
lemma su:X pZ INP_ALL 5:=U _ (I (H (G l6))) (Y 485 qz)
lemma v7:X 39738298405 INP_ALL 6:=U _ (G (F (G l6))) (Y 2831 rB)
lemma Fq:X 143395 ai 4:=U _ (H (F (G l6))) (Z (G (G (I lX))) uH)
lemma Fu:T mh ai 8 []:=N (F (F (G l6))) (E (Y 3967 q4) (E (Y 3967 sT) (E (Y 3967 sR) (E (Y 3967 q1) (E (Y 3967 qz) (E (Y 3967 v6) (E (Y 3967 uV) (E (Y 3967 sI) (E (Y 3967 su) (E (Y 3967 v7) (E vo (E wU (E Fq J))))))))))))) (by decide +kernel)
lemma ya:X ug ak 8:=U _ (I (F (G l6))) (Z (G (I (G l6))) vw)
lemma Fr:X mG ak 8:=U _ (H (I (G l6))) (Z (F (I (G l6))) ya)
lemma Fs:T mh ak 8 jl:=N (I (I (G l6))) (E (Y 2047 q4) (E (Y 2047 sT) (E (Y 2047 sR) (E (Y 2047 q1) (E (Y 2047 qz) (E (Y 2047 v6) (E (Y 2047 uV) (E (Y 2047 sI) (E (Y 2047 su) (E (Y 2047 v7) (E Fr J))))))))))) (by decide +kernel)
lemma Ft:T mh INP_ALL 8 jV:=N (G (G (H l6))) (E q4 (E sT (E sR (E q1 (E qz (E v6 (E uV (E sI (E su (E v7 J)))))))))) (by decide +kernel)
lemma Fv:T mh INP_ALL 8 jl:=B jk (H (I (F lQ))) Fs (rootFree_reqMono (H (G (I l5))) Ft)
lemma Fw:T mh INP_ALL 8 []:=B jq (F (H (I lY))) Fu Fv
lemma tw:X mh INP_ALL 8:=subRefuteFrom_of_rootFree Fw
lemma Ak:X 16106128335 INP_ALL 7:=U _ (H (G (H l6))) (Y 1763 vK)
lemma uW:X 46170901227 INP_ALL 7:=U _ (F (G (H l6))) (Y 2283 qA)
lemma qG:X tL INP_ALL 5:=U _ (I (G (H l6))) (Y 1675 qZ)
lemma Al:X qh INP_ALL 5:=U _ (G (H (H l6))) (Y 1635 qC)
lemma Fx:X Bo INP_ALL 4:=O (H (H (H l6))) (E zL J) (by decide +kernel)
lemma tx:X 10119590 INP_ALL 4:=U _ (F (H (H l6))) (Y 2459 Fx)
lemma rF:X 11184768 INP_ALL 4:=U _ (I (H (H l6))) (Y 3636 z7)
lemma v8:X 36516274176 INP_ALL 3:=U _ (G (F (H l6))) (Y 1605 rt)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FC:T jv INP_ALL 11 j1:=N (H (F (H l6))) (E tw (E rr (E qA (E sS (E Ak (E uW (E tj (E tn (E re (E rB (E vI (E uT (E vX (E q4 (E v6 (E v7 (E rY (E zB (E vF (E xp (E xA (E sT (E qz (E su (E tb (E r8 (E r9 (E uJ (E rD (E xo (E zA (E sf (E qG (E uV (E sI (E sr (E sR (E xX (E Al (E tx (E rp (E se (E rF (E q0 (E q1 (E sL (E x8 (E xU (E vH (E Aa (E rZ (E v8 (E zJ J))))))))))))))))))))))))))))))))))))))))))))))))))))) (expandR jv lM lr i5 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820 8 (Rq jv lM gQ INP_ALL j1 i5 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820 0x279e79e79e79a69a69a69a59659659659659659659659659659659659249249249249248e38e38e2 11) FA (all_first yb (Fn jv lM lr i5 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820 10) 15 Fz Fy))
lemma FE:T jv INP_ALL 11 jE:=B 63 (F (G (G l5))) FB FC
lemma FG:T jv INP_ALL 11 kh:=B kf (I (G (I lY))) FD (rootFree_reqMono (F (F (H l6))) FE)
lemma FI:T jv INP_ALL 11 kq:=B ps (I (F (I lQ))) FF FG
lemma FK:T jv INP_ALL 11 kA:=B lE (I (G (G l5))) FH FI
lemma FM:T jv INP_ALL 11 j6:=B kk (H (H (I lY))) FJ FK
lemma FO:T jv INP_ALL 11 js:=B jx (F (F (H lY))) FL (rootFree_reqMono (I (F (H l6))) FM)
lemma FQ:T jv INP_ALL 11 jo:=B jp (I (F (H lY))) FN (rootFree_reqMono (G (I (H l6))) FO)
lemma FT:T jv INP_ALL 11 jC:=B jk (H (I (F lQ))) FP (rootFree_reqMono (H (I (H l6))) FQ)
lemma FV:T jv INP_ALL 11 jl:=B jP (I (H (G l5))) FR FT
lemma FW:T jv INP_ALL 11 []:=B jq (F (H (I lY))) FU FV
lemma tB:X jv INP_ALL 11:=subRefuteFrom_of_rootFree FW
lemma Am:X qi ai 9:=U _ (F (I (H l6))) (Z (I (I (H l6))) sl)
lemma An:X nQ ai 9:=U _ (G (G (F l6))) (Z (I (I (H l6))) sl)
lemma Gq:T jw ai 11 []:=N (H (G (F l6))) (E Am (E An J)) (by decide +kernel)
lemma Ao:X 31632656192 ao 9:=U _ (F (G (F l6))) (Z (H (H (I lZ))) sp)
lemma Go:T jw ao 11 jl:=N (I (G (F l6))) (E uO (E Ao J)) (by decide +kernel)
lemma Gm:T jw al 11 jC:=N (G (H (F l6))) (E Ae (E Af J)) (by decide +kernel)
lemma Ap:X qT ag 7:=U _ (H (H (F l6))) (Z (I (I (G lY))) rq)
lemma yc:X qj aw 8:=U _ (F (H (F l6))) (Z (G (F (F lS))) q8)
lemma v9:X qk ag 8:=U _ (I (H (F l6))) (Z (G (F (F l6))) yc)
lemma FX:X 119275975 ag 6:=U _ (H (F (F l6))) (Z (F (F (G lR))) sB)
lemma Aq:X 238551950 ag 6:=U _ (F (F (F l6))) (Z (F (F (G lR))) sB)
lemma Ar:X qi ag 9:=U _ (I (F (F l6))) (Z (G (I (F l6))) rz)
lemma FY:X 15270937472 ag 6:=U _ (H (I (F l6))) (Z (F (I (F l6))) wK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma As:X 16361718735 ag 10:=O (I (I (F l6))) (E ti (E Ap (E v9 (E FX (E Aq (E Ar (E FY J))))))) (by decide +kernel)
lemma Gk:T jw ag 11 lh:=N (G (G (I l6))) (E As J) (by decide +kernel)
lemma Gi:T jw aw 11 kz:=N (H (G (I l6))) (E Ab (E yc J)) (by decide +kernel)
lemma FZ:X qk aq 8:=U _ (F (G (I l6))) (Z (F (I (H l5))) v3)
lemma Gg:T jw aq 11 jA:=N (I (G (I l6))) (E FZ J) (by decide +kernel)
lemma Ge:T jw ah 11 kw:=N (G (H (I l6))) (E vD J) (by decide +kernel)
lemma Gc:T jw ae 11 kl:=N (H (H (I l6))) (E sp J) (by decide +kernel)
lemma Ga:T jw af 11 ke:=N (H (H (I l6))) (E xW J) (by decide +kernel)
lemma F0:X nQ aj 9:=U _ (F (H (I l6))) (Z (I (I (H l6))) sl)
lemma F8:T jw aj 11 jF:=N (I (H (I l6))) (E F0 J) (by decide +kernel)
lemma wc:X nz INP_ALL 5:=U _ (G (F (I l6))) (Y 1635 qC)
lemma sU:X 20406076627 INP_ALL 7:=U _ (H (F (I l6))) (Y 2283 qA)
lemma F5:X ms INP_ALL 5:=U _ (F (F (I l6))) (Y 1677 o5)
lemma F6:X nu INP_ALL 5:=U _ (I (F (I l6))) (Y 2842 sy)
abbrev uX:List St:=(Rq jw lN g0 INP_ALL ji jh o6 0x9a29a59659659659659659659238e38e5 11).flatMap (kidsL jw jh o6 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma F4:(Rq jw lN g0 INP_ALL ji jh o6 0x9a29a59659659659659659659238e38e5 11).all (fun s=>!isGoalW lN s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma F3:(uX.take 5).all (Fn jw lN lt jh o6 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma F2:((uX.drop 5).take 25).all (Fn jw lN lt jh o6 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma F1:(uX.drop 30).all (Fn jw lN lt jh o6 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l7:((((((((((chkTr (unpackSw 0x2476d90c185f5533cd1c76590417df4d334d) 357827904 mU INP_ALL cK)&&(chkTr (unpackSw 0x2086820a081451a38e28872011489a58240e6c40e28566540547d460101f7937461648d8) oY mU INP_ALL cK))&&(checkNodeS jw lN lt jh o6 0x9a29a59659659659659659659238e38e5 11 g0))&&(ji.all (fun r=>[kf,63,ps,kk,qW,jP,jq,jx,jp,jj].contains r)))&&((((jF.all (fun r=>[ps,63,kk,qW,jP,jq,jx,jp,jj].contains r))&&(INP_ALL.all (fun a=>a==qW||aq.contains a)))&&(jA.all (fun r=>[jj,jP,jq,jx,jp].contains r)))&&(kz.all (fun r=>[jx,jP,jq,jp].contains r))))&&((((lh.all (fun r=>[jp,jP,jq].contains r))&&(chkTr (unpackSw 0x39069c51620a822084) 62292467712 nH ai bo))&&(checkNodeS ju lO lu i5 ou 2146 11 g1))&&(chkTr (unpackSw 0x10608640c38b3ca44930734828920c8a482459851871e69e) oR jG af bC)))&&((((chkTr (unpackSw 0x1e421229e25818680e89a85478251059c48408d11941b) oR oR ak dW)&&(dW.all (fun a=>af.contains a)))&&(checkNodeS ju lO lu i5 ou wn 11 g2))&&(chkTr (unpackSw 0x3d830640c39e36448458a51c4e26c460174670768165f0031090617a1888189) mM k8 al cy)))&&(((((((chkTr (unpackSw pk) mz kI ah aM)&&(chkTr (unpackSw 0x5536d924785f0c13cd) 13581504 n9 ah aZ))&&(checkNodeS jR ng m1 jb j5 2304862996578 9 g3))&&(chkTr (unpackSw nR) 62277267130 jR al cD))&&((((cD.all (fun a=>ah.contains a))&&(checkNodeS ju lO lu i5 ou wn 11 g4))&&(chkTr (unpackSw 0x6130137171177581586540546d60d6695095) nI qj aw cC))&&(chkTr (unpackSw nS) jG jG aw bC)))&&((((checkNodeS ju lO lu i5 ou 2146 11 g5)&&(checkNodeS ju lO lu i5 32 33 11 g6))&&(checkNodeS ju lO lu i5 32 34 11 dT))&&(checkNodeS ju lO lu i5 32 33 11 g7)))&&((((chkTr (unpackSw 0x24785f5530c13cd6d9) pt mM INP_ALL cQ)&&(checkNodeS ju lO lu i5 mR mS 11 g8))&&(chkTr (unpackSw 0x2119530348961b78f04f1c93614d565b7c32150e32573c554b6dd8511114231642d8464) p8 mB ax ck))&&(checkNodeS jG pc oI jb 32 32 9 g9))))&&(((((((chkTr (unpackSw 0x8420a39051669c822) 28998217728 mf ah bA)&&(checkNodeS jG pc oI jb 32 32 9 hk))&&(chkTr (unpackSw nS) jG jG al dX))&&(dX.all (fun a=>ah.contains a)))&&((((aE.all (fun a=>aw.contains a))&&(chkTr (unpackSw 0x1210a00e316202405f42039f3e14633223642892082482c818889f8248605955145545d449471b69a6da75a61a) nD lH aH bw))&&(checkNodeS jG pc oI jb 32 33 9 hB))&&(chkTr (unpackSw tR) qv nc INP_ALL bE)))&&((((chkTr (unpackSw 0x5444835014c55825c630f3510ca00908704b10814c1891cb7a17e361b65d) 798723 qu ae br)&&(checkNodeS jG pc oI jb 0x20820820820820820820820820820820 0x259659249249248e38e38e38a28a1861 9 hC))&&(ae.all (fun a=>a==jq||ax.contains a)))&&(chkTr (unpackSw m0) nQ jG ae cE)))&&((((cE.all (fun a=>ae.contains a))&&(checkNodeS ju lO lu i5 mR mS 11 hE))&&(checkNodeS ju lO lu i5 mR mS 11 hG))&&(chkTr (unpackSw kE) n9 p7 INP_ALL dC))))&&(((((((checkNodeS ju lO lu i5 i9 0x279e79e79e79e79a69a69a59659659659659659659659659659659659659659659249249249238e38e38e38e28a28a2 11 hH)&&(jz.all (fun r=>[jP,63,ps,lE,kk,kf,jq,jp,jj,jk].contains r)))&&(jK.all (fun r=>[lE,ps,kk,kf,jq,jp,jj,jk].contains r)))&&(jW.all (fun r=>[kf,kk,jq,jp,jj,jk].contains r)))&&((((kt.all (fun r=>[jj,jq,jp,jk].contains r))&&(lc.all (fun r=>[jp,jq,jk].contains r)))&&(chkTr (unpackSw oA) ui ju INP_ALL a1))&&(chkTr (unpackSw 0x2c944f8e175b5d5143) 33806219231 ui INP_ALL ay)))&&((((checkNodeS qX 12730368 1650048 od 32 33 6 hI)&&(checkNodeS nf 67158022 Bk j8 32 32 5 hJ))&&(chkTr (unpackSw 0x21168f09280d50e39029d71011e89959a41c2500cc8475481da64e0587d319e61200678649830c2d2752164) pm nf ad dY))&&(dY.all (fun a=>ag.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma F7:X 357827904 INP_ALL 5:=U _ (G (G (G l7))) (Y 1818 ut)
lemma yd:X oY INP_ALL 5:=U _ (H (G (G l7))) (Y 1818 ut)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma F9:T jw INP_ALL 11 ji:=N (F (G (G l7))) (E wc (E xq (E sU (E Ak (E vK (E uM (E qC (E F5 (E xy (E vx (E uE (E F6 (E vy (E F7 (E ut (E yd (E qZ (E vN (E qt (E vz (E so (E tf J)))))))))))))))))))))) (expandR jw lN lt jh o6 8 (Rq jw lN g0 INP_ALL ji jh o6 0x9a29a59659659659659659659238e38e5 11) F4 (all_first uX (Fn jw lN lt jh o6 10) 5 F3 (all_next uX (Fn jw lN lt jh o6 10) 5 25 F2 F1)))
lemma Gb:T jw INP_ALL 11 jF:=B kf (I (G (I lY))) F8 (rootFree_reqMono (I (G (G l7))) F9)
lemma Gd:T jw INP_ALL 11 ke:=B ps (I (F (I lQ))) Ga (rootFree_reqMono (G (H (G l7))) Gb)
lemma Gf:T jw INP_ALL 11 kl:=B 63 (F (G (G l5))) Gc Gd
lemma Gh:T jw INP_ALL 11 kw:=B kk (H (H (I lY))) Ge Gf
lemma Gj:T jw INP_ALL 11 jA:=B qW (H (H (G l7))) Gg Gh
lemma Gl:T jw INP_ALL 11 kz:=B jj (G (I (F lQ))) Gi (rootFree_reqMono (F (H (G l7))) Gj)
lemma Gn:T jw INP_ALL 11 lh:=B jx (F (F (H lY))) Gk (rootFree_reqMono (I (H (G l7))) Gl)
lemma Gp:T jw INP_ALL 11 jC:=B jp (I (F (H lY))) Gm (rootFree_reqMono (G (F (G l7))) Gn)
lemma Gr:T jw INP_ALL 11 jl:=B jP (I (H (G l5))) Go Gp
lemma Gs:T jw INP_ALL 11 []:=B jq (F (H (I lY))) Gq Gr
lemma tC:X jw INP_ALL 11:=subRefuteFrom_of_rootFree Gs
lemma ye:X 62292467712 ai 8:=U _ (H (F (G l7))) (Z (F (I (H lW))) tg)
lemma G3:T ju ai 11 []:=N (F (F (G l7))) (E ye (E xY J)) (by decide +kernel)
lemma At:X oR af 9:=U _ (I (F (G l7))) (Z (G (I (F l6))) rz)
lemma yf:X oR ak 9:=U _ (G (I (G l7))) (Z (H (I (G l7))) At)
lemma G1:T ju ak 11 jl:=N (F (I (G l7))) (E v2 (E yf J)) (by decide +kernel)
lemma Gt:X mM al 9:=U _ (I (I (G l7))) (Z (H (I (G lQ))) vV)
lemma Au:X mz ah 6:=U _ (G (G (H l7))) (Z (I (G (I lT))) qx)
lemma Av:X 13581504 ah 7:=U _ (H (G (H l7))) (Z (I (I (G lY))) rq)
lemma wd:X jR ah 9:=O (F (G (H l7))) (E uz (E (Y 4087 rE) (E s3 (E Au (E xh (E wV (E Av J))))))) (by decide +kernel)
lemma Gu:X 62277267130 al 9:=U _ (I (G (H l7))) (Z (G (H (H l7))) wd)
lemma GZ:T ju al 11 jV:=N (H (H (H l7))) (E Gt (E Gu J)) (by decide +kernel)
lemma Gv:X nI aw 8:=U _ (F (H (H l7))) (Z (G (F (F l6))) yc)
lemma Aw:X jG aw 9:=U _ (I (H (H l7))) (Z (G (I (F l6))) rz)
lemma GX:T ju aw 11 lc:=N (G (F (H l7))) (E Gv (E Aw J)) (by decide +kernel)
lemma GV:T ju ah 11 kt:=N (H (F (H l7))) (E wd J) (by decide +kernel)
lemma GT:T ju aj 11 kU:=N (F (F (H l7))) (E x9 J) (by decide +kernel)
lemma GR:T ju af 11 jW:=N (I (F (H l7))) (E At J) (by decide +kernel)
lemma rf:X pt INP_ALL 8:=U _ (G (I (H l7))) (Y 3727 pv)
lemma GP:T ju ad 11 kr:=N (H (I (H l7))) (E (Y 4091 rD) (E (Y 4091 rE) (E (Y 4091 uW) (E (Y 4091 sP) (E (Y 4091 sS) (E (Y 4091 qD) (E (Y 4091 qF) (E (Y 4091 qC) (E (Y 4091 q2) (E (Y 4091 r8) (E (Y 4091 o5) (E (Y 4091 tu) (E (Y 4091 qE) (E (Y 4091 rb) (E (Y 4091 sU) (E (Y 4091 pv) (E (Y 4091 rf) (E (Y 4091 su) (E v4 J))))))))))))))))))) (by decide +kernel)
lemma Ax:X p8 ax 8:=U _ (F (I (H l7))) (Z (F (I (H lV))) w7)
lemma GG:T jG ax 9 []:=N (I (I (H l7))) (E Ax J) (by decide +kernel)
lemma Ay:X 28998217728 ah 8:=U _ (G (G (F l7))) (Z (F (I (H l5))) v3)
lemma Gw:X jG ah 9:=O (H (G (F l7))) (E Ay J) (by decide +kernel)
lemma Gx:X jG al 9:=U _ (F (G (F l7))) (Z (I (G (F l7))) Gw)
lemma GE:T jG aK 9 jl:=rootFree_of_subRefuteFrom _ (Z (F (G (F lZ))) Gx)
lemma GC:T jG aE 9 jB:=rootFree_of_subRefuteFrom _ (Z (G (H (F l7))) Aw)
lemma Gy:X nD aH 7:=U _ (H (H (F l7))) (Z (H (I (G lU))) vp)
lemma GA:T jG aH 9 jn:=N (F (H (F l7))) (E Gy J) (by decide +kernel)
lemma we:X qv INP_ALL 5:=U _ (I (H (F l7))) (Y 1677 o5)
lemma Gz:X 798723 ae 4:=U _ (G (F (F l7))) (Z (I (H (F lR))) s4)
lemma GB:T jG ae 9 nZ:=N (H (F (F l7))) (E xB (E (Y 4094 sO) (E (Y 4094 sP) (E (Y 4094 uM) (E s8 (E zm (E (Y 4094 o5) (E (Y 4094 rD) (E (Y 4094 we) (E (Y 4094 q2) (E (Y 4094 td) (E (Y 4094 qp) (E (Y 4094 tf) (E qw (E uK (E w9 (E zp (E Gz (E (Y 4094 vH) (E (Y 4094 rt) (E (Y 4094 q3) J))))))))))))))))))))) (by decide +kernel)
lemma GD:T jG ae 9 jn:=B jP (G (G (I lZ))) GA GB
lemma GF:T jG ae 9 jB:=B jj (I (G (I lZ))) GC (rootFree_reqMono (H (H (H lT))) GD)
lemma GH:T jG ae 9 jl:=B jp (F (G (I lZ))) GE (rootFree_reqMono (I (H (H lT))) GF)
lemma GI:T jG ae 9 []:=B jq (F (F (F l7))) GG GH
lemma yg:X jG ae 9:=subRefuteFrom_of_rootFree GI
lemma Az:X nQ ae 9:=U _ (I (F (F l7))) (Z (G (I (F l7))) yg)
lemma GM:T ju ae 11 jK:=N (H (I (F l7))) (E (Y 4094 rD) (E (Y 4094 rE) (E (Y 4094 uW) (E (Y 4094 sP) (E (Y 4094 sS) (E (Y 4094 qD) (E (Y 4094 qF) (E (Y 4094 qC) (E (Y 4094 q2) (E (Y 4094 r8) (E (Y 4094 o5) (E (Y 4094 tu) (E (Y 4094 qE) (E (Y 4094 rb) (E (Y 4094 sU) (E (Y 4094 pv) (E (Y 4094 rf) (E (Y 4094 su) (E Az J))))))))))))))))))) (by decide +kernel)
lemma GJ:T ju ao 11 kb:=N (F (I (F l7))) (E (Y 4031 rD) (E (Y 4031 rE) (E (Y 4031 uW) (E (Y 4031 sP) (E (Y 4031 sS) (E (Y 4031 qD) (E (Y 4031 qF) (E (Y 4031 qC) (E (Y 4031 q2) (E (Y 4031 r8) (E (Y 4031 o5) (E (Y 4031 tu) (E (Y 4031 qE) (E (Y 4031 rb) (E (Y 4031 sU) (E (Y 4031 pv) (E (Y 4031 rf) (E (Y 4031 su) (E xZ J))))))))))))))))))) (by decide +kernel)
lemma rG:X n9 INP_ALL 6:=U _ (I (I (F l7))) (Y 3638 zM)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma GK:T ju INP_ALL 11 jz:=N (G (G (I l7))) (E rC (E qF (E pv (E rf (E qD (E qA (E sS (E rE (E vK (E sU (E sO (E uW (E sP (E rG (E zH (E vI (E uT (E tk (E vL (E uM (E rY (E qn (E qZ (E qC (E xA (E qy (E sT (E su (E tb (E r8 (E r9 (E uI (E uJ (E o5 (E rD (E we (E q2 (E td (E xy (E qG (E qE (E sI (E wc (E qp (E uS (E tu (E rb (E Al (E vN (E rp (E sJ (E zU (E rF (E tf (E vH (E rZ (E sh (E rt (E v8 (E th (E qB (E rA (E q3 J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma GN:T ju INP_ALL 11 kb:=B jP (I (H (G l5))) GJ (rootFree_reqMono (H (G (I l7))) GK)
lemma GQ:T ju INP_ALL 11 jK:=B 63 (F (G (G l5))) GM GN
lemma GS:T ju INP_ALL 11 kr:=B lE (I (G (G l5))) GP (rootFree_reqMono (F (G (I l7))) GQ)
lemma GU:T ju INP_ALL 11 jW:=B ps (I (F (I lQ))) GR GS
lemma GW:T ju INP_ALL 11 kU:=B kf (I (G (I lY))) GT (rootFree_reqMono (I (G (I l7))) GU)
lemma GY:T ju INP_ALL 11 kt:=B kk (H (H (I lY))) GV GW
lemma G0:T ju INP_ALL 11 lc:=B jj (G (I (F lQ))) GX (rootFree_reqMono (G (H (I l7))) GY)
lemma G2:T ju INP_ALL 11 jV:=B jp (I (F (H lY))) GZ (rootFree_reqMono (H (H (I l7))) G0)
lemma G4:T ju INP_ALL 11 jl:=B jk (H (I (F lQ))) G1 (rootFree_reqMono (H (G (I l5))) G2)
lemma G5:T ju INP_ALL 11 []:=B jq (F (H (I lY))) G3 G4
lemma ty:X ju INP_ALL 11:=subRefuteFrom_of_rootFree G5
lemma tz:X ui INP_ALL 11:=U _ (F (H (I l7))) (Y 3823 ty)
lemma uZ:X 33806219231 INP_ALL 11:=U _ (I (H (I l7))) (Y 3831 tz)
lemma AC:X qX ad 6:=O (G (F (I l7))) (E xS J) (by decide +kernel)
lemma AA:X nf ag 5:=O (H (F (I l7))) (E uF J) (by decide +kernel)
lemma AB:X pm ad 5:=U _ (F (F (I l7))) (Z (I (F (I l7))) AA)
abbrev yi:List St:=(Rt jd kx hY az i6 lp 0x8e38609228e3921 10).flatMap (kidsL jd i6 lp 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hj:(Rt jd kx hY az i6 lp 0x8e38609228e3921 10).all (fun s=>!isGoalW kx s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hi:(yi.take 17).all (Fn jd kx kP i6 lp 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hh:(yi.drop 17).all (Fn jd kx kP i6 lp 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l8:((((((((((checkNodeS lC 8569382 3680648 je lP 8792291 8 hO)&&(checkNodeS jd kx kP i6 mV 0x248638e3965823 10 hQ))&&(chkTr (unpackSw 0x10240e2888948158568d87937d771a) yL p3 INP_ALL dy))&&(chkTr (unpackSw 0x810c138d3cd2a321f2612e41a21e082285f59d51955b5de49c4da69c6d9) 15978240 pM aS bg))&&((((bg.all (fun a=>aA.contains a))&&(checkNodeS jU lg nJ jb 32 32 9 hU))&&(aV.all (fun a=>al.contains a)))&&(chkTr (unpackSw 0x2d22911ce24f19020d4644233603e132239f6db61b5c65854c25434845010c1003) oZ ks a6 aL)))&&((((checkNodeS jU lg nJ jb 32 33 9 hV)&&(chkTr (unpackSw lf) t5 os ah aU))&&(checkNodeS jU lg nJ jb pu 0x9659659659249248e38e38e28a28a1 9 hW))&&(ah.all (fun a=>a==jx||ay.contains a))))&&((((ah.all (fun a=>a==jj||a6.contains a))&&(jm.all (fun r=>[jj,jp,jk].contains r)))&&(ah.all (fun a=>a==jp||aV.contains a)))&&(ah.all (fun a=>a==jk||aS.contains a))))&&(((((((chkTr (unpackSw 0x8b0e315d01105742338a3e245c3223562612db1a11d589d81b8648de79c7d85585da49a759) pm wy ai b4)&&(b4.all (fun a=>ah.contains a)))&&(checkNodeS lC 8569382 3680648 je j5 2443325610146 8 hX))&&(chkTr (unpackSw 0x71864c6e46926064153493e1303294260182896784113) Bp qX ag dZ))&&((((dZ.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x6988160932143978dc1592da45d7ca04734b89010d0df) qX Bp ah d0))&&(d0.all (fun a=>ag.contains a)))&&(checkNodeS jd kx kP i6 lp 0x8e38609228e3921 10 hY)))&&((((checkNodeS jd kx kP i6 j5 2238257707297 10 hZ)&&(ah.all (fun a=>a==jq||az.contains a)))&&(checkNodeS jd kx kP i6 32 32 10 h5))&&(checkNodeS jd kx kP i6 32 33 10 bl)))&&((((chkTr (unpackSw 0x319b1da21925c29d2de30f4957a1) 119304192 1864128 INP_ALL h6)&&(chkTr (unpackSw 0x35431341571b58f2898a11034583d6) me ln ai bU))&&(checkNodeS lI 3833745408 38706880512 je mx 579741861 9 h7))&&(chkTr (unpackSw 0x74564b6e369761144640534c3e43983062c32971c92612151988c47e18167841410580934d5) mM lI aR d1))))&&(((((((d1.all (fun a=>az.contains a))&&(checkNodeS jd kx kP i6 32 32 10 d2))&&(chkTr (unpackSw 0x1230970dd16301104b4243983de46332334c2a121525b2d71981d58a281685c8dd79e7db59b51455a5da49b71e6d9) uj pO a8 ci))&&(checkNodeS jd kx kP i6 32 33 10 cU))&&((((chkTr (unpackSw 0x1d120f2ce29024d1927d78158d48968537984d050f5d158d55248e0451451040c135d39b45a41c3d931e) mE oD aD bV)&&(checkNodeS jR ng m1 jb 32 33 9 h8))&&(chkTr (unpackSw 0x5644a25214e35a05df3d23123510c600604525f1a42211e02a32e27e36de61e65d) nP kI aj aM))&&(chkTr (unpackSw 0x5534815074d959f5cd3cd30638c35e4240c108a05c12225f1a220b1dd2a32e48237db6d969d) mz kI ao aM)))&&((((chkTr (unpackSw mP) pN pD aj bQ)&&(checkNodeS jR ng m1 jb mx 613034211 9 h9))&&(aI.all (fun a=>aj.contains a)))&&(aI.all (fun a=>ao.contains a))))&&((((chkTr (unpackSw 0x4e35e05624a459f52165d75d61d1d12ce25019228d20f7df8e304d1510d000e11208f35244d311) mE oB aj bS)&&(chkTr (unpackSw 0x51d69782308520b3915d775d8e31452cb4514da59d55c499) nz ms aw bf))&&(checkNodeS jR ng m1 jb lP 9316578 9 ia))&&(a2.all (fun a=>aj.contains a)))))&&(((((((a2.all (fun a=>aw.contains a))&&(chkTr (unpackSw 0x75971a44d40e2d32941d72562151988d88977d48568157931411025d3594) nP 13048896 bu d3))&&(d3.all (fun a=>aT.contains a)))&&(checkNodeS jR ng m1 jb 32 33 9 ib))&&((((chkTr (unpackSw 0x4e45e056249f5a352165e1cc046352) mZ mZ aj aX)&&(checkNodeS jR ng m1 jb lp 0x9659248e38e28a1 9 ic))&&(aj.all (fun a=>a==jk||bu.contains a)))&&(jM.all (fun r=>[jk,jP,jq,jj].contains r))))&&((((jX.all (fun r=>o8.contains r))&&(aj.all (fun a=>a==jP||aI.contains a)))&&(chkTr (unpackSw 0x56248451c4e258a5d03e130339b35c40945b0df09905f10715926019f21a1e22a22dc86381d8da6da69e65d) yL jR aw d4))&&(d4.all (fun a=>aj.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma wf:X lC ad 8:=O (G (G (G l8))) (E vn (E w2 (E AB (E vR J)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uY:X jd ad 10:=O (H (G (G l8))) (E sF (E uR (E w2 (E vn (E AC (E (Y 4091 rG) (E wF (E wf (E AB J))))))))) (by decide +kernel)
lemma qq:X yL INP_ALL 8:=U _ (F (G (G l8))) (Y 1959 si)
lemma G6:X 15978240 aS 8:=U _ (I (G (G l8))) (Z (G (H (G l8))) wT)
lemma He:T jU aS 9 []:=N (H (H (G l8))) (E G6 J) (by decide +kernel)
lemma Hc:T jU aV 9 nW:=rootFree_of_subRefuteFrom _ (Z (F (H (G l8))) tp)
lemma G7:X oZ a6 7:=U _ (I (H (G l8))) (Z (I (F (G lS))) rk)
lemma Ha:T jU a6 9 n0:=N (G (F (G l8))) (E G7 J) (by decide +kernel)
lemma G8:T jU ay 9 jm:=N (G (G (I l3))) (E sq J) (by decide +kernel)
lemma AD:X t5 ah 4:=U _ (H (F (G l8))) (Z (I (F (I lU))) rn)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma G9:T jU ah 9 jf:=N (F (F (G l8))) (E (Y 4087 px) (E (Y 4087 rB) (E (Y 4087 tq) (E r3 (E qx (E (Y 4087 qt) (E (Y 4087 qo) (E (Y 4087 qE) (E (Y 4087 ss) (E (Y 4087 sr) (E (Y 4087 sc) (E s4 (E w1 (E AD (E (Y 4087 sh) (E (Y 4087 qB) (E (Y 4087 ru) (E (Y 4087 rA) (E (Y 4087 q3) (E (Y 4087 ry) J)))))))))))))))))))) (by decide +kernel)
lemma Hb:T jU ah 9 jm:=B jx (I (F (G l8))) G8 G9
lemma Hd:T jU ah 9 n0:=B jj (G (I (G l8))) Ha (rootFree_reqMono (H (I (G l8))) Hb)
lemma Hf:T jU ah 9 nW:=B jp (F (I (G l8))) Hc Hd
lemma Hg:T jU ah 9 []:=B jk (I (I (G l8))) He Hf
lemma yj:X jU ah 9:=subRefuteFrom_of_rootFree Hg
lemma yh:X pm ai 6:=U _ (G (G (H l8))) (Z (H (G (H l8))) Ai)
lemma yk:X lC ai 8:=O (F (G (H l8))) (E (Y 3967 r9) (E (Y 3967 qG) (E (Y 3967 re) (E uH (E yh (E (Y 3967 tx) (E (Y 3967 rF) J))))))) (by decide +kernel)
lemma AE:X Bp ag 6:=U _ (I (G (H l8))) (Z (G (H (H l8))) AC)
lemma Hk:X qX ah 6:=U _ (H (H (H l8))) (Z (F (H (H l8))) AE)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hl:T jd az 10 []:=N (I (H (H l8))) (E (Y 3959 qq) (E (Y 3959 o5) (E (Y 3959 re) (E (Z (I (G (G lT))) r3) (E (Z (I (G (G lT))) rq) (E (Y 3959 qG) (E (Z (I (G (G lT))) yj) (E (Z (G (H (G lT))) yk) (E (Z (G (H (G lT))) yh) (E (Z (I (G (G lT))) Hk) J)))))))))) (expandR jd kx kP i6 lp 7 (Rt jd kx hY az i6 lp 0x8e38609228e3921 10) Hj (all_first yi (Fn jd kx kP i6 lp 9) 17 Hi Hh))
lemma Hm:T jd ah 10 jl:=N (G (F (H l8))) (E (Y 4087 qq) (E (Y 4087 o5) (E (Y 4087 re) (E r3 (E rq (E (Y 4087 qG) (E yj J))))))) (by decide +kernel)
lemma IU:T jd ah 10 []:=B jq (H (F (H l8))) Hl Hm
lemma HO:T jd aB 10 mu:=N (F (F (H l8))) (E (Z (G (H (I lU))) Ag) J) (by decide +kernel)
lemma HM:T jd aF 10 mT:=N (I (F (H l8))) (E zZ J) (by decide +kernel)
lemma Hn:X 119304192 INP_ALL 3:=U _ (G (I (H l8))) (Y 462 x8)
lemma AF:X me ai 6:=U _ (H (I (H l8))) (Z (G (H (H lU))) vq)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ho:X lI az 9:=O (F (I (H l8))) (E (Y 3959 Hn) (E (Z (G (H (G lT))) AF) (E (Z (G (H (G lT))) wU) (E (Y 3959 sT) (E (Y 3959 xD) J))))) (by decide +kernel)
lemma Hp:X mM aR 9:=U _ (I (I (H l8))) (Z (G (G (F l8))) Ho)
lemma HK:T jd aR 10 lv:=N (H (G (F l8))) (E Hp J) (by decide +kernel)
lemma AG:X uj a8 8:=U _ (F (G (F l8))) (Z (I (H (H lU))) zd)
lemma HI:T jd a8 10 kG:=N (I (G (F l8))) (E AG J) (by decide +kernel)
lemma Hq:X mE aD 7:=U _ (G (H (F l8))) (Z (I (I (H lU))) vs)
lemma HB:T jR aD 9 []:=N (H (H (F l8))) (E Hq J) (by decide +kernel)
lemma AH:X nP aj 6:=U _ (F (H (F l8))) (Z (I (G (I lT))) qx)
lemma Hr:X mz ao 6:=U _ (I (H (F l8))) (Z (I (G (I lT))) qx)
lemma AI:X pN aj 4:=U _ (G (F (F l8))) (Z (G (I (F lT))) vl)
lemma Hz:T jR aI 9 jl:=N (H (F (F l8))) (E (Y 3999 wc) (E (Y 3999 qp) (E (Z (F (F (F l8))) AH) (E (Z (I (F (F l8))) Hr) (E (Z (F (F (F l8))) AI) J))))) (by decide +kernel)
lemma AJ:X mE aj 6:=U _ (G (I (F l8))) (Z (F (H (G lU))) uz)
lemma Hs:X nz aw 6:=U _ (H (I (F l8))) (Z (H (F (H lR))) uw)
lemma Hx:T jR a2 9 jC:=N (F (I (F l8))) (E (Z (I (I (F l8))) AJ) (E (Y 3039 uS) (E (Z (G (G (I l8))) Hs) (E (Y 3039 qp) J)))) (by decide +kernel)
lemma Ht:X nP bu 7:=U _ (H (G (I l8))) (Z (F (G (I l8))) ze)
lemma Hv:T jR bu 9 jX:=N (I (G (I l8))) (E Ht J) (by decide +kernel)
lemma Hu:X mZ aj 4:=U _ (G (H (I l8))) (Z (I (G (F lR))) s3)
lemma Hw:T jR aj 9 jM:=N (H (H (I l8))) (E (Y 4063 rE) (E AH (E AJ (E (Y 4063 wc) (E (Y 4063 qp) (E (Y 4063 uS) (E Hu (E AI (E (Y 4063 v8) (E (Y 4063 th) J)))))))))) (by decide +kernel)
lemma Hy:T jR aj 9 jX:=B jk (F (H (I l8))) Hv (rootFree_reqMono (I (H (I l8))) Hw)
lemma HA:T jR aj 9 jC:=B jj (F (H (F lW))) Hx (rootFree_reqMono (G (F (I l8))) Hy)
lemma HC:T jR aj 9 jl:=B jP (H (F (I l8))) Hz HA
lemma HD:T jR aj 9 []:=B jq (G (F (F lW))) HB HC
lemma HE:X jR aj 9:=subRefuteFrom_of_rootFree HD
lemma yl:X yL aw 9:=U _ (F (F (I l8))) (Z (I (F (I l8))) HE)
abbrev rH:List St:=(Rq jd kx ik ai kL i6 o3 0x248e19658e4924861 10).flatMap (kidsL jd i6 o3 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma H9:(Rq jd kx ik ai kL i6 o3 0x248e19658e4924861 10).all (fun s=>!isGoalW kx s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma H8:(rH.take 14).all (Fn jd kx kP i6 o3 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma H7:((rH.drop 14).take 11).all (Fn jd kx kP i6 o3 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma H6:((rH.drop 25).take 10).all (Fn jd kx kP i6 o3 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma H5:((rH.drop 35).take 7).all (Fn jd kx kP i6 o3 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma H4:(rH.drop 42).all (Fn jd kx kP i6 o3 9)=true:=by decide +kernel
abbrev yn:List St:=(Rq jd kx im ak kL i6 0x820820820820820820820820820820820820820820820820820820 0x9a69a69a69a59659659649249249249249249248e38e38e2861861 10).flatMap (kidsL jd i6 0x820820820820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ic:(Rq jd kx im ak kL i6 0x820820820820820820820820820820820820820820820820820820 0x9a69a69a69a59659659649249249249249249248e38e38e2861861 10).all (fun s=>!isGoalW kx s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ib:(yn.take 30).all (Fn jd kx kP i6 0x820820820820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ia:(yn.drop 30).all (Fn jd kx kP i6 0x820820820820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
abbrev yo:List St:=(Rq jd kx iq ag j3 i6 j5 2307011270753 10).flatMap (kidsL jd i6 j5 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iu:(Rq jd kx iq ag j3 i6 j5 2307011270753 10).all (fun s=>!isGoalW kx s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma It:(yo.take 32).all (Fn jd kx kP i6 j5 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Is:(yo.drop 32).all (Fn jd kx kP i6 j5 9)=true:=by decide +kernel
abbrev q5:List St:=(Rq jd kx ir INP_ALL kc i6 0x20820820820820820820820820820820820820820820820 0x269a69a69a69659659249249249249249248e38e38a1861 10).flatMap (kidsL jd i6 0x20820820820820820820820820820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IB:(Rq jd kx ir INP_ALL kc i6 0x20820820820820820820820820820820820820820820820 0x269a69a69a69659659249249249249249248e38e38a1861 10).all (fun s=>!isGoalW kx s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IA:(q5.take 13).all (Fn jd kx kP i6 0x20820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iz:((q5.drop 13).take 13).all (Fn jd kx kP i6 0x20820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iy:((q5.drop 26).take 5).all (Fn jd kx kP i6 0x20820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ix:((q5.drop 31).take 13).all (Fn jd kx kP i6 0x20820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iw:((q5.drop 44).take 10).all (Fn jd kx kP i6 0x20820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iv:(q5.drop 54).all (Fn jd kx kP i6 0x20820820820820820820820820820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l9:((((((((((checkNodeS jd kx kP i6 32 32 10 cV)&&(aW.all (fun a=>aw.contains a)))&&(chkTr (unpackSw t7) n5 ld af bd))&&(checkNodeS jd kx kP i6 0x820820820820820820820820820820820820820820820820820 0x9a69a69a69a59659659659249249249249238e38e38e38a1861 10 ie))&&((((ky.all (fun r=>[jj,kk,jq,jx,jp,jk].contains r))&&(af.all (fun a=>a==jk||a8.contains a)))&&(kd.all (fun r=>[jk,kk,jq,jx,jp].contains r)))&&(kG.all (fun r=>[jq,kk,jx,jp].contains r))))&&((((lv.all (fun r=>[jx,kk,jp].contains r))&&(mT.all (fun r=>[jp,kk].contains r)))&&(checkNodeS jd kx kP i6 32 32 10 cw))&&(chkTr (unpackSw 0x11808c0e401e0524143883e031a29526119b89679c49d) ni qd ak cu)))&&((((chkTr (unpackSw 0x5444815034c55825c63511cb7e365d) qM kI ae aM)&&(chkTr (unpackSw mn) pF lB ae aP))&&(chkTr (unpackSw 0x51e69882408620c3924da59d55c499) 11182122 Bl ak d5))&&(d5.all (fun a=>ag.contains a))))&&(((((((checkNodeS mM 12747314 2698376 je qf 0x9659659649249248e38e38a28a2 9 ig)&&(aO.all (fun a=>ak.contains a)))&&(aO.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x5584925244c659e5cc3c630e3a034241a4480c800209f11914724c22229c8647a089b6de61a) 45801799680 qu ak br))&&((((chkTr (unpackSw 0x1e425e2062981920601640da0a011400e6626a27166103614643e23a04153204e35234a37df) oS kJ ak aN)&&(checkNodeS uk 3758264320 43134230528 ja lP 8796387 8 ii))&&(chkTr (unpackSw 0x12309d0d716301104b42439e3d846332334c2a121b2552dd19e1db8a281c8568d77987d55985195534de71969a6de) uj uk ax d6))&&(d6.all (fun a=>aA.contains a))))&&((((checkNodeS jd kx kP i6 0x20820820820820820820820820820820820820820820820820820820 0x269a69a69a59659659659659659249249249248e38e38e38e38a1861 10 ij)&&(ae.all (fun a=>a==jk||aO.contains a)))&&(jm.all (fun r=>[jk,jp,jj].contains r)))&&(jD.all (fun r=>[jj,jp].contains r))))&&((((checkNodeS jd kx kP i6 o3 0x248e19658e4924861 10 ik)&&(aS.all (fun a=>ah.contains a)))&&(checkNodeS kW rR rS je jk 37086963939 8 il))&&(chkTr (unpackSw 0x1d72dd24b2112851a305815e0dd09211e02465575b6d168f7126213564513cf3225d55575174a08e1863823) lC kW ak d7))))&&(((((((d7.all (fun a=>ae.contains a))&&(checkNodeS 14377014 12730422 1646592 od 0 0 5 []))&&(checkNodeS jd kx kP i6 0x820820820820820820820820820820820820820820820820820820 0x9a69a69a69a59659659649249249249249249248e38e38e2861861 10 im))&&(kL.all (fun r=>[lE,63,ps,kk].contains r)))&&((((ak.all (fun a=>a==kk||aS.contains a))&&(ph.all (fun r=>[kk,63,ps].contains r)))&&(ak.all (fun a=>a==63||aO.contains a)))&&(ak.all (fun a=>a==ps||a8.contains a))))&&((((chkTr (unpackSw 0x75b65b44f34f2c91c98e17e11430435d54d5) 469876736 rK aq bP)&&(chkTr (unpackSw 0x59d55c5db1437552c98e144f4da499) rQ ni ag bE))&&(bE.all (fun a=>ak.contains a)))&&(checkNodeS kW rR rS je mx 562706595 8 io)))&&((((a1.all (fun a=>aq.contains a))&&(a1.all (fun a=>ag.contains a)))&&(checkNodeS kW rR rS je lP 9058467 8 ip))&&(aq.all (fun a=>a==jx||a1.contains a)))))&&(((((((chkTr (unpackSw lz) lC kW ag d8)&&(d8.all (fun a=>aq.contains a)))&&(checkNodeS jd kx kP i6 j5 2307011270753 10 iq))&&(checkNodeS jd kx kP i6 0x20820820820820820820820820820820820820820820820 0x269a69a69a69659659249249249249249248e38e38a1861 10 ir))&&((((kc.all (fun r=>[jp,63,ps,lE,kk,jq,jx,jj,jk].contains r))&&(jS.all (fun r=>[jx,63,ps,lE,kk,jq,jj,jk].contains r)))&&(j3.all (fun r=>[jk,63,ps,lE,kk,jq,jj].contains r)))&&(lm.all (fun r=>[jj,63,ps,lE,kk,jq].contains r))))&&((((k3.all (fun r=>[jq,63,ps,lE,kk].contains r))&&(on.all (fun r=>[lE,ps,kk].contains r)))&&(chkTr (unpackSw u7) 14646775 jd INP_ALL it))&&(checkNodeS ku o1 o2 i8 32 32 10 iu)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma HG:T jd aW 10 kd:=N (G (G (G l9))) (E (Z (H (G (G l9))) yl) J) (by decide +kernel)
lemma HF:X n5 af 6:=U _ (F (G (G l9))) (Z (H (H (H lR))) uv)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HH:T jd af 10 ky:=N (I (G (G l9))) (E (Y 4093 pv) (E (Y 4093 qq) (E (Y 4093 rd) (E (Y 4093 px) (E (Y 4093 rG) (E (Y 4093 re) (E (Y 4093 rB) (E (Y 4093 tq) (E yU (E uy (E HF (E (Y 4093 sQ) (E (Y 4093 qo) (E (Y 4093 qy) (E (Y 4093 r9) (E (Y 4093 o5) (E (Y 4093 sf) (E (Y 4093 qG) (E (Y 4093 qE) (E (Y 4093 ss) (E (Y 4093 tx) (E (Y 4093 sc) (E (Y 4093 rF) (E (Y 4093 q0) (E vf (E wM (E zh (E (Y 4093 rZ) (E (Y 4093 sh) (E (Y 4093 qB) (E (Y 4093 ru) (E (Y 4093 rA) (E (Y 4093 q3) (E (Y 4093 ry) J)))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma HJ:T jd af 10 kd:=B jj (G (H (H lT))) HG (rootFree_reqMono (G (H (G l9))) HH)
lemma HL:T jd af 10 kG:=B jk (H (H (G l9))) HI (rootFree_reqMono (F (H (G l9))) HJ)
lemma HN:T jd af 10 lv:=B jq (G (F (H lT))) HK (rootFree_reqMono (I (H (G l9))) HL)
lemma HP:T jd af 10 mT:=B jx (F (G (H lT))) HM (rootFree_reqMono (G (F (G l9))) HN)
lemma IS:T jd af 10 mu:=B jp (F (H (H lT))) HO (rootFree_reqMono (H (F (G l9))) HP)
lemma IQ:T jd ad 10 Mo:=rootFree_of_subRefuteFrom _ uY
lemma H1:T jd aK 10 []:=N (F (F (G l9))) (E (Z (F (G (F lZ))) tp) J) (by decide +kernel)
lemma HZ:T jd aE 10 mk:=N (G (G (G l9))) (E (Z (G (H (F l7))) yl) J) (by decide +kernel)
lemma wg:X ni ak 6:=U _ (I (F (G l9))) (Z (H (I (G l3))) zV)
lemma AK:X qM ae 6:=U _ (G (I (G l9))) (Z (I (G (I lT))) qx)
lemma ym:X pF ae 6:=U _ (H (I (G l9))) (Z (H (G (I lT))) rm)
lemma AL:X 11182122 ak 4:=U _ (F (I (G l9))) (Z (I (I (G l9))) uF)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HQ:X mM aO 9:=O (G (G (H l9))) (E (Y 2046 rG) (E (Z (H (G (H l9))) wg) (E (Z (F (G (H l9))) AK) (E (Z (F (G (H l9))) ym) (E (Y 2046 qZ) (E (Y 2046 qy) (E (Y 2046 o5) (E (Y 2046 qG) (E (Y 2046 rF) (E (Z (H (G (H l9))) AL) (E (Z (F (G (H l9))) uK) (E (Z (F (G (H l9))) r4) (E (Z (H (G (H l9))) vO) (E (Y 2046 rZ) (E (Y 2046 qB) (E (Y 2046 rA) (E (Y 2046 q3) (E (Y 2046 ry) J)))))))))))))))))) (by decide +kernel)
lemma HX:T jd aO 10 jD:=N (H (G (F l8))) (E HQ J) (by decide +kernel)
lemma HV:T jd aJ 10 jm:=N (I (F (H l8))) (E vB J) (by decide +kernel)
lemma HR:X 45801799680 ak 4:=U _ (I (G (H l9))) (Z (I (H (F lR))) s4)
lemma AM:X oS ak 6:=U _ (G (H (H l9))) (Z (I (I (F lT))) q9)
lemma HS:X uk aA 8:=O (H (H (H l9))) (E (Z (F (H (G lS))) ve) (E (Z (F (H (G lS))) HR) (E (Z (F (H (G lS))) wS) (E (Z (F (H (G lS))) AM) J)))) (by decide +kernel)
lemma AN:X uj ax 8:=U _ (F (H (H l9))) (Z (I (H (H l9))) HS)
lemma HT:T jd ax 10 jf:=N (I (G (F l8))) (E AN J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HU:T jd ae 10 mW:=N (G (F (H l9))) (E (Y 4094 pv) (E (Y 4094 qq) (E (Y 4094 rd) (E (Y 4094 px) (E (Y 4094 rG) (E (Y 4094 re) (E (Y 4094 rB) (E (Y 4094 tq) (E rm (E AK (E Ac (E ym (E (Y 4094 qZ) (E (Y 4094 qt) (E (Y 4094 sQ) (E (Y 4094 qy) (E (Y 4094 o5) (E (Y 4094 qG) (E (Y 4094 ss) (E (Y 4094 sr) (E (Y 4094 tx) (E (Y 4094 sc) (E (Y 4094 rF) (E (Y 4094 q0) (E vu (E uK (E xJ (E r4 (E pA (E rn (E ta (E (Y 4094 rZ) (E (Y 4094 qB) (E (Y 4094 ru) (E (Y 4094 rA) (E (Y 4094 q3) (E (Y 4094 ry) J))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma HW:T jd ae 10 jf:=B jq (F (F (F l7))) HT HU
lemma HY:T jd ae 10 jm:=B jx (H (G (I lZ))) HV HW
lemma H0:T jd ae 10 jD:=B jk (H (F (H l9))) HX (rootFree_reqMono (F (F (H l9))) HY)
lemma H2:T jd ae 10 mk:=B jj (I (G (I lZ))) HZ (rootFree_reqMono (I (F (H l9))) H0)
lemma H3:T jd ae 10 []:=B jp (F (G (I lZ))) H1 H2
lemma wh:X jd ae 10:=subRefuteFrom_of_rootFree H3
lemma IN:T jd ae 10 on:=rootFree_of_subRefuteFrom _ wh
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IL:T jd ai 10 kL:=N (G (I (H l9))) (E (Y 3967 pv) (E (Y 3967 qq) (E (Y 3967 qG) (E (Y 3967 o5) (E (Y 3967 sf) (E (Y 3967 rG) (E uH (E (Y 3967 sc) (E yk (E yh (E (Y 3967 r9) J))))))))))) (expandR jd kx kP i6 o3 7 (Rq jd kx ik ai kL i6 o3 0x248e19658e4924861 10) H9 (all_first rH (Fn jd kx kP i6 o3 9) 14 H8 (all_next rH (Fn jd kx kP i6 o3 9) 14 11 H7 (all_next rH (Fn jd kx kP i6 o3 9) 25 10 H6 (all_next rH (Fn jd kx kP i6 o3 9) 35 7 H5 H4)))))
lemma IJ:T jd aw 10 k3:=N (G (G (G l9))) (E yl J) (by decide +kernel)
lemma Il:T jd a8 10 []:=N (I (G (F l8))) (E AG J) (by decide +kernel)
lemma Ij:T jd aO 10 [ps]:=rootFree_of_subRefuteFrom _ (Z (F (G (H l9))) wh)
lemma Ih:T jd aS 10 Bq:=N (F (F (G l9))) (E (Z (H (I (H l9))) yj) J) (by decide +kernel)
lemma If:T jd ar 10 ph:=rootFree_of_subRefuteFrom _ (Z (G (G (H l3))) uY)
lemma AO:X kW ae 8:=O (F (I (H l9))) (E ta (E uK (E (Y 4094 ss) (E vu (E (Y 4094 sK) (E (Y 4094 o5) J)))))) (by decide +kernel)
lemma AP:X lC ak 8:=U _ (I (I (H l9))) (Z (G (G (F l9))) AO)
lemma Ie:X 14377014 ak 5:=O (H (G (F l9))) J (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ig:T jd ak 10 kL:=N (F (G (F l9))) (E (Y 2047 pv) (E (Y 2047 qq) (E (Y 2047 rd) (E AP (E (Y 2047 px) (E (Y 2047 rG) (E wg (E (Y 2047 re) (E (Y 2047 rB) (E (Y 2047 tq) (E Ie (E (Y 2047 qZ) (E (Y 2047 qt) (E (Y 2047 sQ) (E (Y 2047 qo) (E (Y 2047 qy) (E (Y 2047 r9) (E (Y 2047 o5) (E (Y 2047 sf) (E (Y 2047 qG) (E (Y 2047 qE) (E (Y 2047 ss) (E (Y 2047 sr) (E (Y 2047 tx) (E (Y 2047 sc) (E (Y 2047 rF) (E (Y 2047 q0) (E AL (E vO (E (Y 2047 rZ) (E (Y 2047 sh) (E (Y 2047 qB) (E (Y 2047 ru) (E (Y 2047 rA) (E (Y 2047 q3) (E (Y 2047 ry) J)))))))))))))))))))))))))))))))))))) (expandR jd kx kP i6 0x820820820820820820820820820820820820820820820820820820 7 (Rq jd kx im ak kL i6 0x820820820820820820820820820820820820820820820820820820 0x9a69a69a69a59659659649249249249249249248e38e38e2861861 10) Ic (all_first yn (Fn jd kx kP i6 0x820820820820820820820820820820820820820820820820820820 9) 30 Ib Ia))
lemma Ii:T jd ak 10 ph:=B lE (F (G (H l3))) If (rootFree_reqMono (I (G (F l9))) Ig)
lemma Ik:T jd ak 10 Bq:=B kk (G (H (F l9))) Ih (rootFree_reqMono (H (H (F l9))) Ii)
lemma Im:T jd ak 10 [ps]:=B 63 (F (H (F l9))) Ij Ik
lemma In:T jd ak 10 []:=B ps (I (H (F l9))) Il Im
lemma AQ:X jd ak 10:=subRefuteFrom_of_rootFree In
lemma IH:T jd ak 10 lm:=rootFree_of_subRefuteFrom _ AQ
lemma AR:X 469876736 aq 4:=U _ (G (F (F l9))) (Z (F (F (F lT))) vk)
lemma AS:X rQ ag 6:=U _ (H (F (F l9))) (Z (F (F (F l9))) wg)
lemma Io:T kW a1 8 []:=N (I (F (F l9))) (E (Z (G (I (F l9))) AR) (E (Y 3823 uN) (E (Y 3823 te) (E (Y 3823 sK) (E (Z (H (I (F l9))) AS) J))))) (by decide +kernel)
lemma Ip:T kW aq 8 [jx]:=N (F (I (F l9))) (E AR (E (Y 4079 uN) (E (Y 4079 te) (E (Y 4079 sK) J)))) (by decide +kernel)
lemma Iq:T kW aq 8 []:=B jx (I (I (F l9))) Io Ip
lemma Ir:X kW aq 8:=subRefuteFrom_of_rootFree Iq
lemma AT:X lC ag 8:=U _ (G (G (I l9))) (Z (H (G (I l9))) Ir)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IF:T jd ag 10 j3:=N (F (G (I l9))) (E (Y 3839 rd) (E (Y 3839 qq) (E vS (E uQ (E (Y 3839 sQ) (E (Y 3839 qt) (E AT J))))))) (expandR jd kx kP i6 j5 7 (Rq jd kx iq ag j3 i6 j5 2307011270753 10) Iu (all_first yo (Fn jd kx kP i6 j5 9) 32 It Is))
lemma IC:T jd al 10 jS:=N (F (F (G l9))) (E tp J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IE:T jd INP_ALL 10 kc:=N (I (G (I l9))) (E pv (E qq (E rd (E px (E rG (E re (E rB (E tq (E qZ (E qt (E sQ (E qo (E qy (E r9 (E o5 (E sf (E qG (E qE (E ss (E sr (E tx (E sc (E rF (E q0 (E rZ (E sh (E qB (E ru (E rA (E q3 (E ry J))))))))))))))))))))))))))))))) (expandR jd kx kP i6 0x20820820820820820820820820820820820820820820820 7 (Rq jd kx ir INP_ALL kc i6 0x20820820820820820820820820820820820820820820820 0x269a69a69a69659659249249249249249248e38e38a1861 10) IB (all_first q5 (Fn jd kx kP i6 0x20820820820820820820820820820820820820820820820 9) 13 IA (all_next q5 (Fn jd kx kP i6 0x20820820820820820820820820820820820820820820820 9) 13 13 Iz (all_next q5 (Fn jd kx kP i6 0x20820820820820820820820820820820820820820820820 9) 26 5 Iy (all_next q5 (Fn jd kx kP i6 0x20820820820820820820820820820820820820820820820 9) 31 13 Ix (all_next q5 (Fn jd kx kP i6 0x20820820820820820820820820820820820820820820820 9) 44 10 Iw Iv))))))
lemma IG:T jd INP_ALL 10 jS:=B jp (I (F (H lY))) IC (rootFree_reqMono (G (H (I l9))) IE)
lemma II:T jd INP_ALL 10 j3:=B jx (F (F (H lY))) IF (rootFree_reqMono (H (H (I l9))) IG)
lemma IK:T jd INP_ALL 10 lm:=B jk (H (I (F lQ))) IH (rootFree_reqMono (F (H (I l9))) II)
lemma IM:T jd INP_ALL 10 k3:=B jj (G (I (F lQ))) IJ (rootFree_reqMono (I (H (I l9))) IK)
lemma IP:T jd INP_ALL 10 kL:=B jq (F (H (I lY))) IL (rootFree_reqMono (G (F (I l9))) IM)
lemma IR:T jd INP_ALL 10 on:=B 63 (F (G (G l5))) IN IP
lemma IT:T jd INP_ALL 10 Mo:=B lE (I (G (G l5))) IQ (rootFree_reqMono (H (F (I l9))) IR)
lemma IV:T jd INP_ALL 10 mu:=B ps (I (F (I lQ))) IS IT
lemma IW:T jd INP_ALL 10 []:=B kk (H (H (I lY))) IU IV
lemma AU:X jd INP_ALL 10:=subRefuteFrom_of_rootFree IW
lemma rI:X 14646775 INP_ALL 10:=U _ (F (F (I l9))) (Y 3983 AU)
lemma wk:X ku ad 10:=O (I (F (I l9))) (E sd J) (by decide +kernel)
abbrev u4:List St:=(Rq ja mi iB ak k4 i7 pu 0xa65968a68a69a659649628e39e4925 14).flatMap (kidsL ja i7 pu 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma I2:(Rq ja mi iB ak k4 i7 pu 0xa65968a68a69a659649628e39e4925 14).all (fun s=>!isGoalW mi s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma I1:(u4.take 6).all (Fn ja mi lJ i7 pu 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma I0:((u4.drop 6).take 8).all (Fn ja mi lJ i7 pu 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IZ:(u4.drop 14).all (Fn ja mi lJ i7 pu 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ma:((((((((((chkTr (unpackSw 0x5494a14cf59b5c33ca32238934a41c4440cc02404c11e24719f2211e22992e47a089a6d961a) ql jH ak bk)&&(chkTr (unpackSw 0x4994da51b55c59d5de) 855850227 pt INP_ALL iv))&&(chkTr (unpackSw 0x56148f5094c959b5c33e030e38834941a4420e400208c04c11e25f1892997a082089c61a69a) m5 mM INP_ALL cQ))&&(chkTr (unpackSw 0x1c76597df4d304d15211100e0d008f) lI m5 INP_ALL iw))&&((((chkTr (unpackSw tO) 6124992 7989120 ad d9)&&(d9.all (fun a=>ad.contains a)))&&(checkNodeS ul 3225440320 21476746624 jY jk 36012964067 8 ix))&&(chkTr (unpackSw 0x2cf2891e125b18321540f3643de3063988a185a7828147587156546d56056975554841030c3) 49404185518 ul ak ea)))&&((((ea.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x5532a322125f1a22e41e011d09b0d901c15e05a3cd) um jU INP_ALL iy))&&(chkTr (unpackSw mg) 56922427445 um INP_ALL iz))&&(chkTr (unpackSw oA) 63250345600 jT INP_ALL dD)))&&((((chkTr (unpackSw un) 385971671 rW INP_ALL dA)&&(checkNodeS ja mi lJ i7 i9 0x269a69a69a69a69a69a59659659659659659659659659659659659659659249249249249249238e38e38a28a28a28a1 14 iA))&&(chkKill nx 11 14 a8))&&(a8.all (fun a=>af.contains a))))&&(((((((chkTr (unpackSw tY) mH ny aO bR)&&(chkKill mH 10 14 aO))&&(chkTr (unpackSw 0x619830c49262479e0441d634a4d06627dc08621239850c69e8242503d610628c41259872489e2d8458) 44034162688 pB ak bI))&&(chkTr (unpackSw 0x2c928975b71b8e18a14ce5cf59248d55051114310345140f) uo pU ae co))&&((((chkTr (unpackSw 0x1180920cc16401e06441338d3c745f31935e2972132572e319d1d889481e8588e079a5955195535de49b4da71b6d9) 9318435 uo ak eb)&&(eb.all (fun a=>ae.contains a)))&&(checkNodeS ja mi lJ i7 pu 0xa65968a68a69a659649628e39e4925 14 iB))&&(chkTr (unpackSw uh) p5 m5 aj cx)))&&((((chkTr (unpackSw 0x5574955143c53033823414044460e30210a005f12216425d19b21a1d929c2de86361a69a) 25082032151 m6 aj b5)&&(chkTr (unpackSw 0x824233a03e246431f36120851469a) jc jc aj ec))&&(ec.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x3df3224644233a03615535146e261f7647236a16600df0221641230a0061247208) 5453905920 pl aj bM)))&&((((chkTr (unpackSw 0x1200a10e316202405f4143953d745631835329a21b25d2dc19e1d989f8608df7a05935545d34947196da75961a) 19634061312 pL aj a5)&&(chkTr (unpackSw 0x3df3224644233a13605536d90e201f1641230a106085f247) 18543280128 rP aj cF))&&(cF.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x7607246636e26a161f44840c34b3ca3893072cb2888e38a01421025d4594) 19629416448 nq aj aX))))&&(((((((chkTr (unpackSw 0x2e32a41e025f1a22214644233603e231f3a18e385f75d6d95c55864c2541484503) 18538823697 oX aj bs)&&(chkTr (unpackSw 0x2e32a41e226019f2214644233603e231f3a18e37e275d65c5d74d6145044) pS ld aj bd))&&(chkTr (unpackSw po) pb mG aj ed))&&(ed.all (fun a=>aj.contains a)))&&((((chkTr (unpackSw 0x36365f4e11e406230b60748918c7a400a70b58f29211074c5db15c6890966ca) pY nH aj bo)&&(chkTr (unpackSw 0x11d09c0da15e01905b4233a23e046431f36129d21a25b2de1991dc820860516554) j4 jG aj bC))&&(chkTr (unpackSw 0xb19731149d6237850491d534f4db6617c309521b5216a10ca25655c6e210c29841259e72488615e2e45de764) mv oD aI bV))&&(checkNodeS lK 3560984598 21527076865 i6 qY 0x8e18a29249a69a69a38e1861 11 iC)))&&((((checkNodeS lK 3560984598 21527076865 i6 q7 0x218a29249a69a69a38e1861 11 iD)&&(chkKill lK 11 14 a2))&&(checkNodeS j2 oo nT i8 32 32 11 ee))&&(checkNodeS j2 oo nT i8 32 32 11 iE)))&&((((checkNodeS j2 oo nT i8 32 32 11 ef)&&(chkTr (unpackSw 0x1da2dd29e19925b21c6427457066016c36848e38615d755504e15111200d0cf090) 45108169344 j7 aV a4))&&(chkTr (unpackSw 0x1c22c324520628418104e14f0d109211000d75b6dd3544553d73984163138e1863) kI oj aV cG))&&(cG.all (fun a=>aC.contains a)))))&&(((((((chkTr (unpackSw 0x2496db8615550c33cf) nr j7 aV a4)&&(checkNodeS jT nj m3 jY og 141474 10 iF))&&(chkTr (unpackSw 0x1e12242e32a226019f7cf8128d189084e78d4d55185d759605109014e10f0d200d35039045041065b69e75d71c) qH lF aj aQ))&&(chkTr (unpackSw 0x1dd2d929a19e25b21c7d78d38947988558164c55c15824865435040451410c335144d3cf) me ks aD aL))&&((((chkTr (unpackSw 0x8414200240b38a3c944830c3472c71888978168558d47987d359d51c55b5da49e4d969c) nA ns aD aL)&&(chkTr (unpackSw 0x2106009f0e212316419b1da21925c29d2de30f49f4e05215625a35e47a1) 7633661952 rT aj bY))&&(chkTr (unpackSw mP) oS rL aj ch))&&(checkNodeS lI 3833745408 38706880512 je jk 38177220965 10 iG)))&&((((aD.all (fun a=>aj.contains a))&&(chkTr (unpackSw 0x1030840c214140f3903ce44d29b21c25a2d919e1dd8958168548d37987d759651471c69a) k8 lI a6 cH))&&(cH.all (fun a=>aD.contains a)))&&(chkTr (unpackSw oG) pQ kQ ah bg)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma AV:X ql ak 9:=U _ (G (G (G ma))) (Z (H (H (I lZ))) sp)
lemma tD:X 855850227 INP_ALL 8:=U _ (H (G (G ma))) (Y 3279 rf)
lemma tA:X m5 INP_ALL 8:=U _ (F (G (G ma))) (Y 3727 pv)
lemma u0:X lI INP_ALL 8:=U _ (I (G (G ma))) (Y 2553 tA)
lemma IX:X 6124992 ad 6:=U _ (G (H (G ma))) (Z (H (H (G ma))) wF)
lemma wi:X ul ad 8:=O (F (H (G ma))) (E s5 (E vr (E s7 (E (Y 4091 qp) (E (Y 4091 ra) (E IX J)))))) (by decide +kernel)
lemma AW:X 49404185518 ak 8:=U _ (I (H (G ma))) (Z (G (F (G ma))) wi)
lemma sV:X um INP_ALL 8:=U _ (H (F (G ma))) (Y 3855 rd)
lemma tE:X 56922427445 INP_ALL 8:=U _ (F (F (G ma))) (Y 3452 sV)
lemma u2:X 63250345600 INP_ALL 8:=U _ (I (F (G ma))) (Y 3758 qD)
lemma u3:X 385971671 INP_ALL 8:=U _ (G (I (G ma))) (Y 1943 sj)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LD:T ja ar 14 ji:=N (H (I (G ma))) (E (Z (G (G (H l3))) wj) (E (Y 2043 tv) (E (Y 2043 sW) (E (Y 2043 tB) (E (Y 2043 tC) (E (Y 2043 ty) (E (Y 2043 tz) (E (Y 2043 uZ) (E (Z (G (G (H l3))) uY) (E (Y 2043 rI) (E (Z (I (I (G l3))) zX) (E (Z (G (G (H l3))) vU) (E (Z (G (G (H l3))) wk) (E (Z (G (G (H l3))) v0) (E (Z (I (I (G l3))) v2) (E (Z (G (G (H l3))) rz) (E (Z (I (I (G l3))) yf) (E (Z (G (G (H l3))) uR) (E (Z (G (G (H l3))) sd) (E (Z (I (I (G l3))) vQ) (E (Z (I (I (G l3))) AV) (E (Z (G (G (H l3))) sk) (E (Z (G (G (H l3))) sl) (E (Z (G (G (H l3))) v4) (E (Y 2043 rC) (E (Y 2043 qF) (E (Y 2043 rx) (E (Y 2043 pv) (E (Y 2043 rf) (E (Y 2043 tD) (E (Y 2043 si) (E (Y 2043 qq) (E (Z (G (G (H l3))) wf) (E (Y 2043 u0) (E (Y 2043 tA) (E (Y 2043 sn) (E (Z (G (G (H l3))) wi) (E (Z (I (I (G l3))) AW) (E (Y 2043 sV) (E (Y 2043 tE) (E (Y 2043 so) (E (Y 2043 qD) (E (Y 2043 tw) (E (Y 2043 sj) (E (Y 2043 sN) (E (Y 2043 u2) (E (Y 2043 u3) (E (Z (G (G (H l3))) q8) (E zE (E (Z (G (G (H l3))) sH) (E (Z (I (I (G l3))) ya) (E (Y 2043 tr) (E (Y 2043 ts) (E (Z (G (G (H l3))) r5) (E (Y 2043 rr) (E (Y 2043 px) (E (Z (G (G (H l3))) r6) (E (Z (G (G (H l3))) uC) (E (Z (G (G (H l3))) vT) (E (Y 2043 qA) (E (Y 2043 rs) (E (Z (I (I (G l3))) xN) (E (Z (I (I (G l3))) xO) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma LE:T ja a8 14 [63,lE,kk,qW,kf,jP,jq,jx,jp,jj]:=killP (F (I (G ma))) (Z (I (I (G ma))) vi)
lemma IY:X mH aO 10:=U _ (G (G (H ma))) (Z (F (G (G lU))) vm)
lemma LF:T ja aO 14 [ps,lE,kk,qW,kf,jP,jq,jx,jp,jj]:=killP (H (G (H ma))) IY
lemma I3:X 44034162688 ak 4:=U _ (F (G (H ma))) (Z (H (I (G lR))) wC)
lemma yp:X uo ae 4:=U _ (I (G (H ma))) (Z (H (G (H lW))) zr)
lemma I4:X 9318435 ak 4:=U _ (G (H (H ma))) (Z (H (H (H ma))) yp)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LG:T ja ak 14 k4:=N (F (H (H ma))) (E (Y 2047 tD) (E v2 (E yf (E wg (E (Y 2047 rI) (E AQ (E (Y 2047 sW) (E ya (E AV (E AW (E (Y 2047 sV) (E wS (E I3 (E ve (E (Y 2047 xc) (E xM (E (Y 2047 qG) (E AP (E (Y 2047 tE) (E I4 J)))))))))))))))))))) (expandR ja mi lJ i7 pu 11 (Rq ja mi iB ak k4 i7 pu 0xa65968a68a69a659649628e39e4925 14) I2 (all_first u4 (Fn ja mi lJ i7 pu 13) 6 I1 (all_next u4 (Fn ja mi lJ i7 pu 13) 6 8 I0 IZ)))
lemma AX:X p5 aj 9:=U _ (I (H (H ma))) (Z (I (F (G lQ))) z4)
lemma AY:X 25082032151 aj 9:=U _ (G (F (H ma))) (Z (F (I (G l5))) vZ)
lemma wl:X jc aj 9:=U _ (H (F (H ma))) (Z (F (F (H ma))) sk)
lemma AZ:X 5453905920 aj 4:=U _ (I (F (H ma))) (Z (G (H (I lR))) sD)
lemma A0:X 19634061312 aj 4:=U _ (G (I (H ma))) (Z (G (G (H lT))) r4)
lemma A3:X 18543280128 aj 4:=U _ (H (I (H ma))) (Z (F (I (H ma))) w4)
lemma A4:X 19629416448 aj 4:=U _ (I (I (H ma))) (Z (H (G (F lR))) va)
lemma A5:X 18538823697 aj 4:=U _ (G (G (F ma))) (Z (G (F (I lR))) vc)
lemma A6:X pS aj 6:=U _ (H (G (F ma))) (Z (H (H (H lR))) uv)
lemma A7:X pb aj 8:=U _ (F (G (F ma))) (Z (I (G (F ma))) x9)
lemma A8:X pY aj 8:=U _ (G (H (F ma))) (Z (F (I (H lW))) tg)
lemma A9:X j4 aj 9:=U _ (H (H (F ma))) (Z (G (I (F l6))) rz)
lemma I5:X mv aI 7:=U _ (F (H (F ma))) (Z (I (I (H lU))) vs)
lemma I6:T lK aI 11 []:=N (I (H (F ma))) (E (Z (F (F (F l8))) AX) (E (Z (F (F (F l8))) AY) (E (Z (F (F (F l8))) wl) (E (Y 3999 sg) (E (Y 3999 tm) (E (Z (F (F (F l8))) AZ) (E (Z (F (F (F l8))) A0) (E (Z (F (F (F l8))) A3) (E (Z (F (F (F l8))) A4) (E (Z (F (F (F l8))) A5) (E (Z (F (F (F l8))) xT) (E (Z (F (F (F l8))) A6) (E (Z (F (F (F l8))) A7) (E (Z (F (F (F l8))) A8) (E (Z (F (F (F l8))) A9) (E I5 J)))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma I7:T lK aj 11 k6:=N (G (F (F ma))) (E AX (E AY (E wl (E (Y 4063 sg) (E (Y 4063 tm) (E AZ (E A0 (E A3 (E A4 (E A5 (E xT (E A6 (E A7 (E A8 (E A9 J))))))))))))))) (by decide +kernel)
lemma I8:T lK aj 11 []:=B jP (H (F (I l8))) I6 I7
lemma wm:X lK aj 11:=subRefuteFrom_of_rootFree I8
lemma LH:T ja a2 14 [63,ps,lE,kk,qW,jP,jq,jx,jp,jk]:=killP (H (F (F ma))) (Z (I (I (F l8))) wm)
lemma Jy:T j2 az 11 []:=N (F (F (F ma))) (E zw J) (by decide +kernel)
lemma Jw:T j2 aT 11 jl:=N (I (F (F ma))) (E wW J) (by decide +kernel)
lemma Ju:T j2 aS 11 jC:=N (G (I (F ma))) (E y8 J) (by decide +kernel)
lemma I9:X 45108169344 aV 7:=U _ (H (I (F ma))) (Z (H (I (F lR))) s6)
lemma Ja:X kI aV 7:=U _ (F (I (F ma))) (Z (I (I (F ma))) xQ)
lemma Jb:X nr aV 7:=U _ (G (G (I ma))) (Z (H (I (F lR))) s6)
lemma Ba:X jT aV 10:=O (H (G (I ma))) (E I9 (E Ja (E Jb J))) (by decide +kernel)
lemma Js:T j2 aV 11 jo:=N (F (F (F ma))) (E Ba J) (by decide +kernel)
lemma Jc:X qH aj 4:=U _ (F (G (I ma))) (Z (F (H (H lS))) rl)
lemma Jd:X me aD 7:=U _ (I (G (I ma))) (Z (I (F (G lS))) rk)
lemma Je:X nA aD 7:=U _ (G (H (I ma))) (Z (H (F (G lS))) ux)
lemma Jf:X 7633661952 aj 6:=U _ (H (H (I ma))) (Z (F (H (G lX))) vA)
lemma Jg:X oS aj 6:=U _ (F (H (I ma))) (Z (I (H (I lT))) wR)
lemma yq:X lI aD 10:=O (I (H (I ma))) (E (Z (G (F (I ma))) Jc) (E (Z (I (I (H lW))) y9) (E Jd (E Je (E (Z (G (F (I ma))) Jf) (E (Z (G (F (I ma))) Jg) J)))))) (by decide +kernel)
lemma Bb:X k8 a6 10:=U _ (H (F (I ma))) (Z (F (F (I ma))) yq)
lemma Jq:T j2 a6 11 js:=N (G (I (F ma))) (E Bb J) (by decide +kernel)
lemma Jk:X pQ ah 6:=U _ (I (F (I ma))) (Z (G (I (H lS))) s8)
abbrev yr:List St:=(Rq j2 oo iH ah kN i8 0x820820820820820820820820820820820820820820820820820820820 0x9e79e79a69a69a69a69a69a59659659649249249249238e38a28a2861 11).flatMap (kidsL j2 i8 0x820820820820820820820820820820820820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jj:(Rq j2 oo iH ah kN i8 0x820820820820820820820820820820820820820820820820820820820 0x9e79e79a69a69a69a69a69a59659659649249249249238e38a28a2861 11).all (fun s=>!isGoalW oo s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ji:(yr.take 11).all (Fn j2 oo nT i8 0x820820820820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jh:(yr.drop 11).all (Fn j2 oo nT i8 0x820820820820820820820820820820820820820820820820820820820 10)=true:=by decide +kernel
abbrev yw:List St:=(Rq kF pj iK ag jI i6 j5 2511021955427 10).flatMap (kidsL kF i6 j5 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma JJ:(Rq kF pj iK ag jI i6 j5 2511021955427 10).all (fun s=>!isGoalW pj s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma JI:(yw.take 26).all (Fn kF pj oU i6 j5 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma JH:(yw.drop 26).all (Fn kF pj oU i6 j5 9)=true:=by decide +kernel
abbrev q6:List St:=(Rq ja mi iR ag kY i7 qY 0xa68a298e39659a29268e6967 14).flatMap (kidsL ja i7 qY 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Km:(Rq ja mi iR ag kY i7 qY 0xa68a298e39659a29268e6967 14).all (fun s=>!isGoalW mi s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kl:(q6.take 6).all (Fn ja mi lJ i7 qY 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kk:((q6.drop 6).take 1).all (Fn ja mi lJ i7 qY 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kj:((q6.drop 7).take 2).all (Fn ja mi lJ i7 qY 13)=true:=by decide +kernel
abbrev yy:List St:=((q6.drop 9).take 1).flatMap (kidsL ja i7 qY 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kc:((q6.drop 9).take 1).all (fun s=>!isGoalW mi s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kb:(yy.take 10).all (Fn ja mi lJ i7 qY 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ka:(yy.drop 10).all (Fn ja mi lJ i7 qY 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ki:((q6.drop 9).take 1).all (Fn ja mi lJ i7 qY 13)=true:=(expandR ja mi lJ i7 qY 10 ((q6.drop 9).take 1) Kc (all_first yy (Fn ja mi lJ i7 qY 12) 10 Kb Ka))
abbrev yz:List St:=((q6.drop 10).take 1).flatMap (kidsL ja i7 qY 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kf:((q6.drop 10).take 1).all (fun s=>!isGoalW mi s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ke:(yz.take 10).all (Fn ja mi lJ i7 qY 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kd:(yz.drop 10).all (Fn ja mi lJ i7 qY 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kh:((q6.drop 10).take 1).all (Fn ja mi lJ i7 qY 13)=true:=(expandR ja mi lJ i7 qY 10 ((q6.drop 10).take 1) Kf (all_first yz (Fn ja mi lJ i7 qY 12) 10 Ke Kd))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kg:(q6.drop 11).all (Fn ja mi lJ i7 qY 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mb:((((((((((chkTr (unpackSw mL) qh oB ah bS)&&(chkTr (unpackSw 0x1170980d31550160543923cd2a322425f2e11a21e08978158568d87937d469e6d9) qb os ah aU))&&(chkTr (unpackSw 0x1170980d31550160543923cd20c2478978158568d87937d451855369e6d9) 8788032 os ah aU))&&(chkTr (unpackSw mL) 42960161280 mZ ah aX))&&((((chkTr (unpackSw 0x1170950d31560180543cd44d2472c78978158588d37967d46d9759) 4527168 pL ah a5)&&(checkNodeS j2 oo nT i8 0x820820820820820820820820820820820820820820820820820820820 0x9e79e79a69a69a69a69a69a59659659649249249249238e38a28a2861 11 iH))&&(kN.all (fun r=>[jj,jP,jq,jp,jk].contains r)))&&(ah.all (fun a=>a==jP||aT.contains a))))&&((((chkTr (unpackSw py) m8 j2 aq cI)&&(cI.all (fun a=>ah.contains a)))&&(chkKill m8 11 14 cW))&&(cW.all (fun a=>aq.contains a))))&&((((chkKill k8 10 14 a6)&&(chkKill oC 10 14 aC))&&(chkKill jQ 10 14 aW))&&(chkTr (unpackSw kX) yK lB ae aP)))&&(((((((chkTr (unpackSw 0x3c531145740b39d3635444855c458a51c4e26c160b74570768b65f0c600a10c08c06484c7878ca88980b7cb189288) 1625 rP aw cF)&&(checkNodeS up 3221279318 30064846217 i6 kR 0x9a69a69248e2 11 iI))&&(aE.all (fun a=>ae.contains a)))&&(chkKill up 11 14 aE))&&((((chkTr (unpackSw 0x2d129d1e325718521d41e3643d830639e89a85478281a75871c6546d66046975554831040c3) uq nx aw cg)&&(chkKill uq 11 14 aw))&&(chkTr (unpackSw nR) oT j2 al cI))&&(chkKill oT 11 14 bB)))&&((((bB.all (fun a=>al.contains a))&&(chkKill m8 11 14 cX))&&(cX.all (fun a=>aq.contains a)))&&(chkKill jT 10 14 aV)))&&((((chkKill kW 10 14 bi)&&(chkKill lC 10 14 aB))&&(chkKill oT 11 14 aK))&&(chkKill oT 11 14 al))))&&(((((((chkKill lK 11 14 a7)&&(a7.all (fun a=>aj.contains a)))&&(chkKill m8 11 14 a1))&&(chkTr (unpackSw 0xc51931d42152572962d831935a39b3dd41c45e863) kC jQ ah eg))&&((((eg.all (fun a=>af.contains a))&&(checkNodeS kF pj oU i6 32 33 10 b8))&&(chkTr (unpackSw 0x2e42a31e025f1a22213cd6d95530c1) mC k5 ay bn))&&(chkTr (unpackSw 0x51820c11d09e0dc01915b05a392824) 31138631709 pM aJ bg)))&&((((checkNodeS kF pj oU i6 32 33 10 iJ)&&(checkNodeS kF pj oU i6 j5 2511021955427 10 iK))&&(checkNodeS ja mi lJ i7 j5 2376820734242 14 iL))&&(chkTr (unpackSw 0x12309f0e216402106038d207513699) oL oL an eh)))&&((((eh.all (fun a=>ap.contains a))&&(chkTr (unpackSw un) 10385895 lC ag ei))&&(ei.all (fun a=>ag.contains a)))&&(checkNodeS ja mi lJ i7 i9 0x269a69a59659659659659659659659659659659659659659659659659249249249249248e38e38e38e38a28a28a28a1 14 iM))))&&(((((((chkKill ko 11 14 aF)&&(chkTr (unpackSw 0x51868682409e20c3926427056c4601) kK ny aJ bR))&&(chkKill kK 10 14 aJ))&&(chkTr (unpackSw 0x58a50954b4875cc4c811008f0d100d15204e41c39b3dd31945e35a89c81b85d7998de7da) rX k5 a1 bz))&&((((checkNodeS ku o1 o2 i8 32 33 10 iN)&&(checkNodeS ku o1 o2 i8 32 33 10 bl))&&(checkNodeS ku o1 o2 i8 32 32 10 iO))&&(chkTr (unpackSw 0x5a15e0dc09b11d019) rX k5 INP_ALL iP)))&&((((chkTr (unpackSw 0x8090895098cc14c5cc78a61c02248419631089671c10a5a22844108440d654a7c80484c8) 201376512 pa ag bX)&&(checkNodeS ku o1 o2 i8 0x820820820820820820820820820820820820820820820 0x9a69a69659659659249249249249249248e38e38a2861 10 iQ))&&(ag.all (fun a=>a==qW||a1.contains a)))&&(checkNodeS ja mi lJ i7 qY 0xa68a298e39659a29268e6967 14 iR)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Jl:X qh ah 6:=U _ (G (G (G mb))) (Z (F (H (G lU))) uz)
lemma Jm:X qb ah 4:=U _ (H (G (G mb))) (Z (I (F (I lU))) rn)
lemma Jn:X 8788032 ah 4:=U _ (F (G (G mb))) (Z (I (F (I lU))) rn)
lemma Jo:X 42960161280 ah 4:=U _ (I (G (G mb))) (Z (I (G (F lR))) s3)
lemma Jp:X 4527168 ah 4:=U _ (G (H (G mb))) (Z (G (G (H lT))) r4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jr:T j2 ah 11 kN:=N (H (H (G mb))) (E vV (E wd (E (Y 4087 qD) (E vC (E vD (E Ay (E rq (E (Y 4087 rE) (E Av (E (Y 4087 uT) (E (Y 4087 tk) (E qx (E Jk (E wV (E Au (E uz (E Jl (E (Y 4087 rY) (E (Y 4087 sT) (E (Y 4087 uI) (E (Y 4087 uJ) (E (Y 4087 qp) (E (Y 4087 vN) (E (Y 4087 rp) (E (Y 4087 sJ) (E (Y 4087 rF) (E s3 (E Jm (E w1 (E AD (E xh (E Jn (E Jo (E Jp (E (Y 4087 v8) (E (Y 4087 th) (E (Y 4087 qB) (E (Y 4087 ry) J)))))))))))))))))))))))))))))))))))))) (expandR j2 oo nT i8 0x820820820820820820820820820820820820820820820820820820820 8 (Rq j2 oo iH ah kN i8 0x820820820820820820820820820820820820820820820820820820820 0x9e79e79a69a69a69a69a69a59659659649249249249238e38a28a2861 11) Jj (all_first yr (Fn j2 oo nT i8 0x820820820820820820820820820820820820820820820820820820820 10) 11 Ji Jh))
lemma Jt:T j2 ah 11 js:=B jj (G (I (G l8))) Jq (rootFree_reqMono (F (H (G mb))) Jr)
lemma Jv:T j2 ah 11 jo:=B jp (F (I (G l8))) Js (rootFree_reqMono (G (I (H l6))) Jt)
lemma Jx:T j2 ah 11 jC:=B jk (I (I (G l8))) Ju (rootFree_reqMono (H (I (H l6))) Jv)
lemma Jz:T j2 ah 11 jl:=B jP (I (H (G mb))) Jw Jx
lemma JA:T j2 ah 11 []:=B jq (H (F (H l8))) Jy Jz
lemma yu:X j2 ah 11:=subRefuteFrom_of_rootFree JA
lemma u5:X m8 aq 11:=U _ (G (F (G mb))) (Z (H (F (G mb))) yu)
lemma LI:T ja cW 14 j1:=killP (F (F (G mb))) (Z (I (F (G mb))) u5)
lemma LJ:T ja a6 14 [63,ps,lE,qW,kf,jP,jq,jx,jp,jk]:=killP (G (I (G mb))) Bb
lemma LK:T ja aC 14 [63,ps,kk,qW,kf,jP,jq,jx,jp,jk]:=killP (H (I (G mb))) zf
lemma LL:T ja aW 14 [63,lE,kk,qW,kf,jP,jq,jx,jp,jk]:=killP (F (I (G mb))) yN
lemma JB:X yK ae 6:=U _ (I (I (G mb))) (Z (H (G (I lT))) rm)
lemma JC:X 1625 aw 4:=U _ (G (G (H mb))) (Z (F (I (H ma))) w4)
lemma JD:X up aE 11:=O (H (G (H mb))) (E (Z (F (G (H mb))) r7) (E rk (E (Z (F (G (H mb))) rm) (E (Z (F (G (H mb))) JB) (E (Z (F (G (H mb))) qw) (E (Z (F (G (H mb))) pA) (E (Z (F (G (H mb))) yp) (E (Z (G (H (F l7))) JC) J)))))))) (by decide +kernel)
lemma LM:T ja aE 14 [ps,lE,kk,qW,kf,jP,jq,jx,jp,jk]:=killP (I (G (H mb))) JD
lemma JE:X uq aw 11:=U _ (G (H (H mb))) (Z (I (I (H lT))) vi)
lemma LN:T ja aw 14 [63,ps,lE,kk,qW,kf,jP,jq,jx,jp,jk]:=killP (H (H (H mb))) JE
lemma yv:X oT al 11:=U _ (F (H (H mb))) (Z (H (F (G mb))) yu)
lemma LO:T ja bB 14 [63,ps,lE,kk,qW,jP,jq,jx,jj,jk]:=killP (I (H (H mb))) (Z (G (F (H mb))) yv)
lemma LP:T ja cX 14 [63,ps,lE,kk,kf,jP,jq,jx,jj,jk]:=killP (H (F (H mb))) (Z (F (F (H mb))) u5)
lemma LQ:T ja aV 14 [63,ps,lE,qW,kf,jP,jq,jx,jj,jk]:=killP (I (F (H mb))) Ba
lemma LR:T ja bi 14 [63,ps,kk,qW,kf,jP,jq,jx,jj,jk]:=killP (G (I (H mb))) zj
lemma LS:T ja aB 14 [63,lE,kk,qW,kf,jP,jq,jx,jj,jk]:=killP (H (I (H mb))) zi
lemma LT:T ja aK 14 [ps,lE,kk,qW,kf,jP,jq,jx,jj,jk]:=killP (F (I (H mb))) (Z (F (G (F lZ))) yv)
lemma LU:T ja al 14 [63,ps,lE,kk,qW,kf,jP,jq,jx,jj,jk]:=killP (I (I (H mb))) yv
lemma LV:T ja a7 14 [63,ps,lE,kk,qW,jP,jq,jp,jj,jk]:=killP (G (G (F mb))) (Z (H (G (F mb))) wm)
lemma LW:T ja a1 14 jz:=killP (F (G (F mb))) (Z (G (I (F l9))) u5)
lemma JT:X kC ah 9:=U _ (I (G (F mb))) (Z (G (H (F mb))) y6)
lemma JQ:T kF a7 10 []:=N (H (H (F mb))) (E zY J) (by decide +kernel)
lemma JF:X mC ay 8:=U _ (F (H (F mb))) (Z (G (G (F l3))) sq)
lemma JO:T kF ay 10 rh:=N (H (H (F mb))) (E JF J) (by decide +kernel)
lemma JM:T kF an 10 oq:=N (H (H (F mb))) (E vv J) (by decide +kernel)
lemma JG:X 31138631709 aJ 8:=U _ (I (H (F mb))) (Z (G (H (G l8))) wT)
lemma JK:T kF aJ 10 m9:=N (G (F (F mb))) (E JG J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma JL:T kF ag 10 jI:=N (H (F (F mb))) (E (Y 3839 uL) (E vG (E uQ (E (Y 3839 ra) (E (Y 3839 rj) (E (Y 3839 rc) (E (Y 3839 sR) J))))))) (expandR kF pj oU i6 j5 7 (Rq kF pj iK ag jI i6 j5 2511021955427 10) JJ (all_first yw (Fn kF pj oU i6 j5 9) 26 JI JH))
lemma JN:T kF ag 10 m9:=B 63 (F (F (F l3))) JK JL
lemma JP:T kF ag 10 oq:=B lE (I (F (F l3))) JM JN
lemma JR:T kF ag 10 rh:=B kk (G (I (F l3))) JO JP
lemma JS:T kF ag 10 []:=B kf (G (F (F l3))) JQ JR
lemma yx:X kF ag 10:=subRefuteFrom_of_rootFree JS
lemma LX:T ja ay 14 ll:=N (F (F (F mb))) (E (Y 3831 tB) (E (Z (G (I (H l3))) JT) (E (Z (H (I (H l3))) yx) (E (Y 3831 rI) (E (Z (G (I (H l3))) vC) (E (Z (H (I (H l3))) v9) (E (Y 3831 tC) J))))))) (by decide +kernel)
lemma JU:X oL an 9:=U _ (I (F (F mb))) (Z (G (I (F mb))) xC)
lemma Bc:X 10385895 ag 8:=U _ (H (I (F mb))) (Z (F (I (F mb))) AT)
lemma LY:T ja an 14 li:=N (I (I (F mb))) (E (Z (I (F (H lV))) wj) (E (Y 3835 tv) (E (Y 3835 sW) (E (Y 3835 tB) (E (Y 3835 tC) (E (Y 3835 ty) (E (Y 3835 tz) (E (Y 3835 uZ) (E (Z (I (F (H lV))) uY) (E (Y 3835 rI) (E (Z (I (F (H lV))) vU) (E (Z (G (I (H lV))) z3) (E (Z (G (I (H lV))) Aj) (E (Z (G (I (H lV))) yx) (E (Z (G (I (H lV))) As) (E (Z (I (F (H lV))) wk) (E (Z (I (F (H lV))) v0) (E (Z (I (F (H lV))) rz) (E (Z (I (F (H lV))) uR) (E (Z (I (F (H lV))) sd) (E (Z (G (I (H lV))) v5) (E (Z (I (F (H lV))) sk) (E (Z (I (F (H lV))) sl) (E (Z (I (F (H lV))) v4) (E (Z (G (I (H lV))) Ar) (E JU (E (Y 3835 rC) (E (Y 3835 qF) (E (Y 3835 rx) (E (Y 3835 pv) (E (Y 3835 rf) (E (Y 3835 tD) (E (Y 3835 si) (E (Y 3835 qq) (E (Z (I (F (H lV))) wf) (E (Y 3835 u0) (E (Y 3835 tA) (E (Y 3835 sn) (E (Z (I (F (H lV))) wi) (E (Y 3835 sV) (E (Y 3835 tE) (E (Y 3835 so) (E (Y 3835 qD) (E (Y 3835 tw) (E (Y 3835 sj) (E (Z (G (I (H lV))) Bc) (E (Y 3835 sN) (E (Y 3835 u2) (E (Y 3835 u3) (E (Z (G (I (H lV))) vY) (E (Z (G (I (H lV))) z9) (E (Z (I (F (H lV))) q8) (E w7 (E sG (E vv (E (Z (I (F (H lV))) sH) (E (Z (G (I (H lV))) vw) (E (Z (G (I (H lV))) v9) (E xd (E (Y 3835 tr) (E (Y 3835 ts) (E (Z (I (F (H lV))) r5) (E (Z (I (F (H lV))) r6) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma LZ:T ja aF 14 [63,lE,kk,qW,kf,jP,jq,jp,jj,jk]:=killP (G (G (I mb))) (Z (I (F (I lS))) y7)
lemma JV:X kK aJ 10:=U _ (H (G (I mb))) (Z (F (G (G lU))) vm)
lemma L0:T ja aJ 14 [ps,lE,kk,qW,kf,jP,jq,jp,jj,jk]:=killP (F (G (I mb))) JV
lemma JW:X rX a1 8:=U _ (I (G (I mb))) (Z (G (G (F lV))) sG)
lemma J7:T ku a1 10 []:=N (G (H (I mb))) (E JW J) (by decide +kernel)
lemma J5:T ku ay 10 sx:=N (H (H (I mb))) (E sq J) (by decide +kernel)
lemma J3:T ku an 10 sX:=rootFree_of_subRefuteFrom _ (Z (I (F (H lV))) wk)
lemma JX:X ku af 10:=O (F (H (I mb))) (E vh J) (by decide +kernel)
lemma J1:T ku aF 10 qs:=rootFree_of_subRefuteFrom _ (Z (I (F (I lS))) JX)
lemma JZ:T ku aJ 10 mI:=N (H (H (I mb))) (E vB J) (by decide +kernel)
lemma Bd:X rX INP_ALL 7:=U _ (I (H (I mb))) (Y 1807 px)
lemma JY:X 201376512 ag 4:=U _ (G (F (I mb))) (Z (H (F (F lV))) w8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma J0:T ku ag 10 o4:=N (H (F (I mb))) (E (Y 3839 qq) (E (Y 3839 sj) (E (Y 3839 px) (E (Y 3839 Bd) (E (Y 3839 re) (E AE (E AS (E Aq (E AA (E (Y 3839 qZ) (E (Y 3839 ut) (E (Y 3839 yd) (E (Y 3839 qt) (E (Y 3839 sQ) (E (Y 3839 qo) (E (Y 3839 o5) (E (Y 3839 vE) (E (Y 3839 sf) (E (Y 3839 ss) (E (Y 3839 sK) (E (Y 3839 q0) (E uF (E (Y 3839 te) (E vS (E uQ (E JY (E (Y 3839 sh) (E (Y 3839 qB) (E (Y 3839 ru) (E (Y 3839 q3) J)))))))))))))))))))))))))))))) (by decide +kernel)
lemma J2:T ku ag 10 mI:=B 63 (F (F (F l3))) JZ J0
lemma J4:T ku ag 10 qs:=B ps (F (H (F l3))) J1 J2
lemma J6:T ku ag 10 sX:=B lE (I (F (F l3))) J3 J4
lemma J8:T ku ag 10 sx:=B kk (G (I (F l3))) J5 J6
lemma J9:T ku ag 10 []:=B qW (F (F (I mb))) J7 J8
lemma Kn:X ku ag 10:=subRefuteFrom_of_rootFree J9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L1:T ja ag 14 kY:=N (I (F (I mb))) (E ti (E v9 (E Ap (E (Y 3839 rI) (E (Y 3839 rr) (E v5 (E (Y 3839 sW) (E zN (E vw (E Bc (E Kn (E yx (E vS (E (Y 3839 yd) (E (Y 3839 uE) (E uF J)))))))))))))))) (expandR ja mi lJ i7 qY 11 (Rq ja mi iR ag kY i7 qY 0xa68a298e39659a29268e6967 14) Km (all_first q6 (Fn ja mi lJ i7 qY 13) 6 Kl (all_next q6 (Fn ja mi lJ i7 qY 13) 6 1 Kk (all_next q6 (Fn ja mi lJ i7 qY 13) 7 2 Kj (all_next q6 (Fn ja mi lJ i7 qY 13) 9 1 Ki (all_next q6 (Fn ja mi lJ i7 qY 13) 10 1 Kh Kg))))))
abbrev yA:List St:=(Rt qm 3032662016 iS ai i8 lp 0x8628a69269268a2 11).flatMap (kidsL qm i8 lp 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kq:(Rt qm 3032662016 iS ai i8 lp 0x8628a69269268a2 11).all (fun s=>!isGoalW 3032662016 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kp:(yA.take 32).all (Fn qm 3032662016 64596025344 i8 lp 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ko:(yA.drop 32).all (Fn qm 3032662016 64596025344 i8 lp 10)=true:=by decide +kernel
abbrev yD:List St:=(Rq jc lx i3 INP_ALL km je 0x820820820820820820 0x8a38648e49238e3863 9).flatMap (kidsL jc je 0x820820820820820820 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KP:(Rq jc lx i3 INP_ALL km je 0x820820820820820820 0x8a38648e49238e3863 9).all (fun s=>!isGoalW lx s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KO:(yD.take 29).all (Fn jc lx k9 je 0x820820820820820820 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KN:(yD.drop 29).all (Fn jc lx k9 je 0x820820820820820820 8)=true:=by decide +kernel
abbrev n1:List St:=(Rq ja mi i4 INP_ALL kM i7 i9 0x28a28a28a28a28a28a28a289e69a69a69a69a69a69a69a69659659659659659659659659659659649238e28a28a28a2 14).flatMap (kidsL ja i7 i9 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lx:(Rq ja mi i4 INP_ALL kM i7 i9 0x28a28a28a28a28a28a28a289e69a69a69a69a69a69a69a69659659659659659659659659659659649238e28a28a28a2 14).all (fun s=>!isGoalW mi s.ws)=true:=by decide +kernel
abbrev u6:List St:=(n1.take 1).flatMap (kidsL ja i7 i9 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma La:(n1.take 1).all (fun s=>!isGoalW mi s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma K9:(u6.take 3).all (Fn ja mi lJ i7 i9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma K8:((u6.drop 3).take 5).all (Fn ja mi lJ i7 i9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma K7:(u6.drop 8).all (Fn ja mi lJ i7 i9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lw:(n1.take 1).all (Fn ja mi lJ i7 i9 13)=true:=(expandR ja mi lJ i7 i9 10 (n1.take 1) La (all_first u6 (Fn ja mi lJ i7 i9 12) 3 K9 (all_next u6 (Fn ja mi lJ i7 i9 12) 3 5 K8 K7)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lv:((n1.drop 1).take 5).all (Fn ja mi lJ i7 i9 13)=true:=by decide +kernel
abbrev yE:List St:=((n1.drop 6).take 1).flatMap (kidsL ja i7 i9 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ld:((n1.drop 6).take 1).all (fun s=>!isGoalW mi s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lc:(yE.take 10).all (Fn ja mi lJ i7 i9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lb:(yE.drop 10).all (Fn ja mi lJ i7 i9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lu:((n1.drop 6).take 1).all (Fn ja mi lJ i7 i9 13)=true:=(expandR ja mi lJ i7 i9 10 ((n1.drop 6).take 1) Ld (all_first yE (Fn ja mi lJ i7 i9 12) 10 Lc Lb))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lt:((n1.drop 7).take 1).all (Fn ja mi lJ i7 i9 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ls:((n1.drop 8).take 2).all (Fn ja mi lJ i7 i9 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lr:((n1.drop 10).take 2).all (Fn ja mi lJ i7 i9 13)=true:=by decide +kernel
abbrev yF:List St:=((n1.drop 12).take 1).flatMap (kidsL ja i7 i9 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lg:((n1.drop 12).take 1).all (fun s=>!isGoalW mi s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lf:(yF.take 12).all (Fn ja mi lJ i7 i9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Le:(yF.drop 12).all (Fn ja mi lJ i7 i9 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lq:((n1.drop 12).take 1).all (Fn ja mi lJ i7 i9 13)=true:=(expandR ja mi lJ i7 i9 10 ((n1.drop 12).take 1) Lg (all_first yF (Fn ja mi lJ i7 i9 12) 12 Lf Le))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lp:((n1.drop 13).take 1).all (Fn ja mi lJ i7 i9 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lo:((n1.drop 14).take 4).all (Fn ja mi lJ i7 i9 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ln:((n1.drop 18).take 1).all (Fn ja mi lJ i7 i9 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lm:((n1.drop 19).take 1).all (Fn ja mi lJ i7 i9 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ll:((n1.drop 20).take 2).all (Fn ja mi lJ i7 i9 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lk:((n1.drop 22).take 2).all (Fn ja mi lJ i7 i9 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lj:((n1.drop 24).take 1).all (Fn ja mi lJ i7 i9 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Li:((n1.drop 25).take 9).all (Fn ja mi lJ i7 i9 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lh:(n1.drop 34).all (Fn ja mi lJ i7 i9 13)=true:=by decide +kernel
abbrev Mn:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mj:((((((((((chkKill lI 10 14 aD)&&(chkTr (unpackSw 0x1d42142c228e26019a7d88028c689284679e4d55c358f54249b04f08e1451110d201d34f41031c65b75d71c) 40812150784 lF ai aQ))&&(chkTr (unpackSw 0x2da2881ce26019420245d40e3e33173858dc8a079680471a6186865c65824c5544495503003) 41439723520 oX ai bs))&&(chkTr (unpackSw 0x11209e0e400c05839d3e330b35729721a2602d81881d489781985f8d87947d351c5546d961a) 50176122880 pC ai cA))&&((((cA.all (fun a=>af.contains a))&&(checkNodeS qm 3032662016 64596025344 i8 lp 0x8628a69269268a2 11 iS))&&(chkKill qm 11 14 cz))&&(cz.all (fun a=>ai.contains a))))&&((((chkKill kC 10 14 az)&&(chkKill oH 10 14 au))&&(chkKill jQ 10 14 aR))&&(checkNodeS jc lx k9 je 32 32 9 iT)))&&((((checkNodeS ja mi lJ i7 i9 0x269a69a69a69a69a59659659659659659659659659659659659659659659659649249249249249248e38a28a28a28a2 14 iU)&&(ax.all (fun a=>ai.contains a)))&&(chkKill qm 11 14 ai))&&(chkKill lK 11 14 aI)))&&(((((((chkKill m8 11 14 cY)&&(cY.all (fun a=>aq.contains a)))&&(chkKill jR 10 14 aT))&&(chkTr (unpackSw 0x59b5494a15c34cf29922124719f2c11cd11e0c102405241d39b3d932345e35d89a81b85a7a08de7dd71c61a) ql jH ao ej))&&((((ej.all (fun a=>af.contains a))&&(chkTr (unpackSw 0x54d4815194c15875df3ce30239a3414084600c109c10a16225a19c21b1d929b2e185979a81d7dc89b8db69e) 24702092759 jR ao cD))&&(chkTr (unpackSw 0x10708d0d915305f40c3923de45831336420c25d2d71e382485a8d459d51e55c5dc4994da69c) 46892321515 jG ao cE))&&(checkNodeS ja mi lJ i7 i9 0x269a69a69a69a69659659659659659659659659659659659659659649249249249249249249248e38e38a28a28a28a1 14 iV)))&&((((chkTr (unpackSw 0x34c64b4c81c97c704a31261148c18f79201041e58b29b89e11c44675c5ca2c38d014438a50980309654a844) pt lI cJ cH)&&(chkKill pt 10 14 cJ))&&(chkTr (unpackSw 0xe19430248861a7a00501d63444ca65c7e208f2150d12573c554b6dd8631522d8) yK oj aH cG))&&(checkNodeS ur 3225440342 21476746625 i8 jk 38227810466 11 iW)))&&((((chkKill ur 11 14 aH)&&(chkTr (unpackSw 0x5415074d959f5cd3c638c35e42408a05c12226219f20b1dd2a32e48237db69d) 52613550129 kI ao aM))&&(checkNodeS ja mi lJ i7 jk 39269058853 14 iX))&&(chkKill lK 11 14 aj))))&&(((((((chkKill m8 11 14 aq)&&(chkKill j2 11 14 ah))&&(chkKill j9 12 14 ad))&&(chkKill nx 11 14 af))&&((((checkNodeS ja mi lJ i7 mV 0x25a67923925963 14 iY)&&(chkTr (unpackSw 0x5a010271a28889440e5625e452149f) nL nL ai cv))&&(checkNodeS jc lx k9 je kR 0x8a1924924923 9 iZ))&&(ai.all (fun a=>a==lE||au.contains a))))&&((((jI.all (fun r=>[lE,63,kk,kf].contains r))&&(ai.all (fun a=>a==kf||aD.contains a)))&&(nm.all (fun r=>[kf,63,kk].contains r)))&&(ai.all (fun a=>a==kk||az.contains a))))&&((((ri.all (fun r=>[kk,63].contains r))&&(ai.all (fun a=>a==63||ax.contains a)))&&(chkTr (unpackSw 0x18d4991ce4da08521138b51d6978230c524b3d15576dd86329159d2d25de) qv o0 ao bt))&&(checkNodeS jc lx k9 je mx 562178210 9 i0))))&&(((((((chkTr (unpackSw 0x2cb7575dd4451518e31c76534d934104d7df6d63c4695383) 20406075411 oS aw ek)&&(ek.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x4dd5c555148b5237426ce6086a02c124d21f7c28c685278188580604e1440d000d1110923cf) yJ kI aw aM))&&(checkNodeS jc lx k9 je lP 8530084 9 i1))&&((((chkTr (unpackSw 0x81b6830958d97411535df2c744d78161389a7021145a028840e8426d40e055a2483ce7d4654054) oh oK ag b2)&&(checkNodeS jc lx k9 je qr 0x249249248a38648e49238e3863 9 i2))&&(checkNodeS jc lx k9 je 0x820820820820820820 0x8a38648e49238e3863 9 i3))&&(km.all (fun r=>[jx,63,lE,kk,kf,jP,jq,jj].contains r))))&&((((kV.all (fun r=>[kf,kk,jP,jq,jj].contains r))&&(chkTr (unpackSw 0x4da5de55c49959d51b) 38168168675 mF INP_ALL bZ))&&(checkNodeS ja mi lJ i7 i9 0x28a28a28a28a28a28a28a289e69a69a69a69a69a69a69a69659659659659659659659659659659649238e28a28a28a2 14 i4))&&true))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma L2:T ja aD 14 [63,ps,lE,kk,qW,jP,jx,jp,jj,jk]:=killP (G (G (G mj))) yq
lemma Kr:X 40812150784 ai 4:=U _ (H (G (G mj))) (Z (F (H (H lS))) rl)
lemma Kt:X 41439723520 ai 4:=U _ (F (G (G mj))) (Z (G (F (I lR))) vc)
lemma Be:X 50176122880 ai 9:=U _ (I (G (G mj))) (Z (G (H (G mj))) vh)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yB:X qm ai 11:=O (H (H (G mj))) (E tg (E xn (E wG (E vq (E Kr (E AF (E Kt (E xf (E ye (E Be J)))))))))) (expandR qm 3032662016 64596025344 i8 lp 8 (Rt qm 3032662016 iS ai i8 lp 0x8628a69269268a2 11) Kq (all_first yA (Fn qm 3032662016 64596025344 i8 lp 10) 32 Kp Ko))
lemma L3:T ja cz 14 jy:=killP (F (H (G mj))) (Z (I (H (G mj))) yB)
lemma L4:T ja az 14 [63,ps,lE,qW,kf,jP,jx,jp,jj,jk]:=killP (G (F (G mj))) y2
lemma L5:T ja au 14 [63,ps,kk,qW,kf,jP,jx,jp,jj,jk]:=killP (H (F (G mj))) zx
lemma L6:T ja aR 14 [63,lE,kk,qW,kf,jP,jx,jp,jj,jk]:=killP (F (F (G mj))) y3
lemma yC:X jc ae 9:=O (I (F (G mj))) (E r7 J) (by decide +kernel)
lemma L7:T ja ax 14 k7:=N (G (I (G mj))) (E (Y 3966 tv) (E (Y 3966 sW) (E (Y 3966 tB) (E (Y 3966 tC) (E (Y 3966 ty) (E (Y 3966 tz) (E (Y 3966 uZ) (E (Z (H (I (G mj))) yB) (E (Z (I (I (F lU))) wh) (E (Y 3966 rI) (E (Y 3966 xV) (E (Z (I (I (F lU))) z5) (E (Z (I (I (F lU))) yg) (E (Z (I (I (F lU))) sp) (E (Z (I (I (F lU))) vZ) (E (Z (I (I (F lU))) yC) (E (Z (H (I (G mj))) xY) (E (Z (H (I (G mj))) Am) (E (Z (H (I (G mj))) An) (E (Z (H (I (G mj))) Be) (E (Z (I (I (F lU))) Ad) (E (Y 3966 rC) (E (Y 3966 rx) (E (Y 3966 pv) (E (Y 3966 rf) (E (Y 3966 tD) (E (Y 3966 si) (E (Y 3966 qq) (E (Y 3966 rd) (E (Z (H (I (G mj))) yk) (E (Z (I (I (F lU))) AO) (E (Y 3966 u0) (E (Y 3966 tA) (E (Y 3966 sn) (E (Y 3966 sV) (E (Y 3966 tE) (E (Y 3966 so) (E (Y 3966 qD) (E (Y 3966 tw) (E (Y 3966 sj) (E (Y 3966 sN) (E (Y 3966 u2) (E (Y 3966 u3) (E (Z (H (I (G mj))) z8) (E AN (E (Z (I (I (F lU))) r7) (E (Z (I (I (F lU))) sM) (E (Z (H (I (G mj))) tg) (E (Z (H (I (G mj))) xn) (E (Z (H (I (G mj))) xf) (E (Z (H (I (G mj))) xg) (E (Z (H (I (G mj))) ye) (E Ax (E (Y 3966 tr) (E (Y 3966 ts) (E (Z (I (I (F lU))) xB) (E (Y 3966 rr) (E (Y 3966 px) (E (Y 3966 qA) (E (Y 3966 rs) (E zg (E (Y 3966 rc) (E (Y 3966 sg) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma L8:T ja ai 14 [63,ps,lE,kk,qW,kf,jP,jx,jp,jj,jk]:=killP (F (I (G mj))) yB
lemma L9:T ja aI 14 [63,ps,lE,kk,qW,jq,jx,jp,jj,jk]:=killP (I (I (G mj))) (Z (F (F (F l8))) wm)
lemma Ma:T ja cY 14 [63,ps,lE,kk,kf,jq,jx,jp,jj,jk]:=killP (G (G (H mj))) (Z (H (G (H mj))) u5)
lemma Mb:T ja aT 14 [63,ps,lE,qW,kf,jq,jx,jp,jj,jk]:=killP (F (G (H mj))) wW
lemma Bf:X ql ao 9:=U _ (I (G (H mj))) (Z (G (H (H mj))) xW)
lemma Bg:X 24702092759 ao 9:=U _ (H (H (H mj))) (Z (G (H (H l7))) wd)
lemma Bh:X 46892321515 ao 9:=U _ (F (H (H mj))) (Z (G (I (F l7))) yg)
lemma Mc:T ja ap 14 lj:=N (I (H (H mj))) (E (Z (G (F (H lZ))) wj) (E (Y 4027 tv) (E (Y 4027 sW) (E (Y 4027 tB) (E (Y 4027 tC) (E (Y 4027 ty) (E (Y 4027 tz) (E (Y 4027 uZ) (E (Z (G (F (H lZ))) uY) (E (Y 4027 rI) (E (Z (G (F (H lZ))) vU) (E (Z (G (F (H lZ))) wk) (E (Z (G (F (H lZ))) v0) (E (Z (G (F (H lZ))) rz) (E (Z (G (F (H lZ))) uR) (E (Z (G (F (H lZ))) sd) (E (Z (H (F (H lZ))) uO) (E (Z (H (F (H lZ))) xL) (E (Z (H (F (H lZ))) Bf) (E (Z (G (F (H lZ))) sk) (E (Z (G (F (H lZ))) sl) (E (Z (H (F (H lZ))) Ah) (E (Z (H (F (H lZ))) Ao) (E xC (E (Z (H (F (H lZ))) Bg) (E (Z (H (F (H lZ))) Bh) (E (Z (H (F (H lZ))) xZ) (E (Y 4027 rC) (E (Y 4027 qF) (E (Y 4027 rx) (E (Y 4027 pv) (E (Y 4027 rf) (E (Y 4027 tD) (E (Y 4027 si) (E (Y 4027 qq) (E (Z (G (F (H lZ))) wf) (E (Y 4027 u0) (E (Y 4027 tA) (E (Y 4027 sn) (E (Z (G (F (H lZ))) wi) (E (Y 4027 sV) (E (Y 4027 tE) (E (Y 4027 so) (E (Y 4027 qD) (E (Y 4027 tw) (E (Y 4027 sj) (E (Y 4027 sN) (E (Y 4027 u2) (E (Y 4027 u3) (E (Z (G (F (H lZ))) q8) (E (Z (H (F (H lZ))) vM) (E (Z (G (F (H lZ))) sH) (E xj (E xm (E (Y 4027 tr) (E (Y 4027 ts) (E (Z (G (F (H lZ))) r5) (E (Y 4027 rr) (E (Y 4027 px) (E (Z (G (F (H lZ))) r6) (E (Z (G (F (H lZ))) uC) (E (Z (G (F (H lZ))) vT) (E (Y 4027 qA) J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma Ku:X pt cJ 10:=U _ (G (F (H mj))) (Z (F (F (I ma))) yq)
lemma Md:T ja cJ 14 [63,lE,kk,qW,kf,jq,jx,jp,jj,jk]:=killP (H (F (H mj))) Ku
lemma Kv:X yK aH 7:=U _ (F (F (H mj))) (Z (I (I (F ma))) xQ)
lemma Kw:X ur aH 11:=O (I (F (H mj))) (E (Z (I (F (F lZ))) r7) (E (Z (I (F (F lZ))) sM) (E (Z (G (I (F lZ))) Bg) (E (Y 4030 sU) (E (Z (I (F (F lZ))) xK) (E Kv J)))))) (by decide +kernel)
lemma Me:T ja aH 14 [ps,lE,kk,qW,kf,jq,jx,jp,jj,jk]:=killP (G (I (H mj))) Kw
lemma Kx:X 52613550129 ao 6:=U _ (H (I (H mj))) (Z (I (G (I lT))) qx)
lemma Mf:T ja ao 14 kZ:=N (F (I (H mj))) (E vM (E uO (E xL (E Kx (E Bf (E Bh J)))))) (by decide +kernel)
lemma Mg:T ja aj 14 [63,ps,lE,kk,qW,jP,jq,jx,jp,jj,jk]:=killP (I (I (H mj))) wm
lemma Mh:T ja aq 14 [63,ps,lE,kk,kf,jP,jq,jx,jp,jj,jk]:=killP (G (G (F mj))) u5
lemma Mi:T ja ah 14 [63,ps,lE,qW,kf,jP,jq,jx,jp,jj,jk]:=killP (H (G (F mj))) yu
lemma Mj:T ja ad 14 [63,ps,kk,qW,kf,jP,jq,jx,jp,jj,jk]:=killP (F (G (F mj))) wj
lemma Mk:T ja af 14 [63,lE,kk,qW,kf,jP,jq,jx,jp,jj,jk]:=killP (I (G (F mj))) vi
lemma Ml:T ja ae 14 kO:=N (G (H (F mj))) (E (Y 4094 rI) (E r7 (E sM (E sp (E wh (E Az (E ym (E yp (E (Y 4094 si) J))))))))) (by decide +kernel)
lemma KF:T jc ax 9 []:=rootFree_of_subRefuteFrom _ (Z (I (I (F lU))) yC)
lemma Bi:X jc ah 9:=O (F (G (G lX))) (E v3 J) (by decide +kernel)
lemma KD:T jc az 9 [63]:=rootFree_of_subRefuteFrom _ (Z (I (G (G lT))) Bi)
lemma KB:T jc aD 9 ri:=rootFree_of_subRefuteFrom _ (Z (G (F (I ma))) wl)
lemma Kz:T jc au 9 nm:=rootFree_of_subRefuteFrom _ (Z (F (F (I lR))) sk)
lemma Ky:X nL ai 4:=U _ (H (H (F mj))) (Z (F (F (H l3))) xP)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KA:T jc ai 9 jI:=N (F (H (F mj))) (E (Y 3967 qp) (E zC (E uA (E wG (E Ky (E vo (E (Y 3967 sO) (E (Y 3967 q4) J)))))))) (by decide +kernel)
lemma KC:T jc ai 9 nm:=B lE (I (H (F mj))) Kz (rootFree_reqMono (G (F (F mj))) KA)
lemma KE:T jc ai 9 ri:=B kf (H (F (F mj))) KB (rootFree_reqMono (F (F (F mj))) KC)
lemma KG:T jc ai 9 [63]:=B kk (I (F (F mj))) KD (rootFree_reqMono (G (I (F mj))) KE)
lemma K4:T jc ai 9 []:=B 63 (H (I (F mj))) KF KG
lemma KH:X qv ao 6:=U _ (F (I (F mj))) (Z (I (H (I lS))) vg)
lemma KI:X jc ao 9:=O (I (I (F mj))) (E (Y 4031 q4) (E xF (E KH (E vM (E zO J))))) (by decide +kernel)
lemma K2:T jc ao 9 jl:=rootFree_of_subRefuteFrom _ KI
lemma KJ:X 20406075411 aw 6:=U _ (G (G (I mj))) (Z (H (G (I mj))) AM)
lemma KK:X yJ aw 6:=U _ (F (G (I mj))) (Z (I (G (I lT))) qx)
lemma KL:X jc aw 9:=O (I (G (I mj))) (E xP (E KJ (E KK (E xk J)))) (by decide +kernel)
lemma K0:T jc aw 9 jC:=rootFree_of_subRefuteFrom _ KL
lemma KY:T jc ah 9 jX:=rootFree_of_subRefuteFrom _ Bi
lemma KW:T jc aj 9 ob:=rootFree_of_subRefuteFrom _ wl
lemma KU:T jc ad 9 kV:=rootFree_of_subRefuteFrom _ sk
lemma KS:T jc ae 9 mJ:=rootFree_of_subRefuteFrom _ yC
lemma KM:X oh ag 4:=U _ (G (H (I mj))) (Z (F (I (F lX))) xu)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KQ:T jc ag 9 kB:=N (H (H (I mj))) (E (Y 3839 ra) (E (Y 3839 rc) (E (Y 3839 tc) (E (Y 3839 rb) (E (Y 3839 we) (E (Y 3839 q1) (E (Y 3839 se) (E (Y 3839 rj) (E (Y 3839 sL) (E (Y 3839 sO) (E (Y 3839 qz) (E (Y 3839 q4) (E uQ (E vG (E zk (E zt (E KM J))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma KR:T jc INP_ALL 9 km:=N (F (H (I mj))) (E ra (E rc (E tc (E rb (E we (E q1 (E se (E rj (E sL (E sO (E qz (E q4 J)))))))))))) (expandR jc lx k9 je 0x820820820820820820 6 (Rq jc lx i3 INP_ALL km je 0x820820820820820820 0x8a38648e49238e3863 9) KP (all_first yD (Fn jc lx k9 je 0x820820820820820820 8) 29 KO KN))
lemma KT:T jc INP_ALL 9 kB:=B jx (F (F (H lY))) KQ (rootFree_reqMono (I (H (I mj))) KR)
lemma KV:T jc INP_ALL 9 mJ:=B 63 (F (G (G l5))) KS KT
lemma KX:T jc INP_ALL 9 kV:=B lE (I (G (G l5))) KU KV
lemma KZ:T jc INP_ALL 9 ob:=B kf (I (G (I lY))) KW (rootFree_reqMono (G (F (I mj))) KX)
lemma K1:T jc INP_ALL 9 jX:=B kk (H (H (I lY))) KY KZ
lemma K3:T jc INP_ALL 9 jC:=B jj (G (I (F lQ))) K0 (rootFree_reqMono (G (F (I l8))) K1)
lemma K5:T jc INP_ALL 9 jl:=B jP (I (H (G l5))) K2 K3
lemma K6:T jc INP_ALL 9 []:=B jq (F (H (I lY))) K4 K5
lemma Ly:X jc INP_ALL 9:=subRefuteFrom_of_rootFree K6
lemma Lz:X 38168168675 INP_ALL 7:=U _ (H (F (I mj))) (Y 2283 qA)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mm:T ja INP_ALL 14 kM:=N (F (F (I mj))) (E ty (E tz (E sW (E tB (E tC (E tv (E uZ (E AU (E rI (E xV (E Ly (E qF (E sj (E tD (E tA (E u0 (E u2 (E qD (E sN (E rf (E u3 (E rC (E rx (E pv (E si (E qq (E rd (E sn (E sV (E tE (E so (E tw (E tr (E ts (E qA (E tm (E xt (E sS (E rr (E Lz (E sU (E rE (E sg (E rc (E px (E Bd (E rs (E rG (E uN (E sy (E sf (E wB (E o5 (E uV (E qt (E qo (E xo (E qn (E uI (E xp (E qz (E u8 (E xc J))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (expandR ja mi lJ i7 i9 11 (Rq ja mi i4 INP_ALL kM i7 i9 0x28a28a28a28a28a28a28a289e69a69a69a69a69a69a69a69659659659659659659659659659659649238e28a28a28a2 14) Lx (all_first n1 (Fn ja mi lJ i7 i9 13) 1 Lw (all_next n1 (Fn ja mi lJ i7 i9 13) 1 5 Lv (all_next n1 (Fn ja mi lJ i7 i9 13) 6 1 Lu (all_next n1 (Fn ja mi lJ i7 i9 13) 7 1 Lt (all_next n1 (Fn ja mi lJ i7 i9 13) 8 2 Ls (all_next n1 (Fn ja mi lJ i7 i9 13) 10 2 Lr (all_next n1 (Fn ja mi lJ i7 i9 13) 12 1 Lq (all_next n1 (Fn ja mi lJ i7 i9 13) 13 1 Lp (all_next n1 (Fn ja mi lJ i7 i9 13) 14 4 Lo (all_next n1 (Fn ja mi lJ i7 i9 13) 18 1 Ln (all_next n1 (Fn ja mi lJ i7 i9 13) 19 1 Lm (all_next n1 (Fn ja mi lJ i7 i9 13) 20 2 Ll (all_next n1 (Fn ja mi lJ i7 i9 13) 22 2 Lk (all_next n1 (Fn ja mi lJ i7 i9 13) 24 1 Lj (all_next n1 (Fn ja mi lJ i7 i9 13) 25 9 Li Lh))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mp:X 68719476735 INP_ALL 14:=coverTop (masks:=Mn) (by decide +kernel) (E LA (E LB (E LC (E LD (E LE (E LF (E LG (E LH (E LI (E LJ (E LK (E LL (E LM (E LN (E LO (E LP (E LQ (E LR (E LS (E LT (E LU (E LV (E LW (E LX (E LY (E LZ (E L0 (E L1 (E L2 (E L3 (E L4 (E L5 (E L6 (E L7 (E L8 (E L9 (E Ma (E Mb (E Mc (E Md (E Me (E Mf (E Mg (E Mh (E Mi (E Mj (E Mk (E Ml (E Mm J)))))))))))))))))))))))))))))))))))))))))))))))))

lemma main_refute : SubRefute 68719476735 14 := subRefute_of_all Mp

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (4106408566 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
      (4106408566 : ℕ).testBit (6 * u.val + v.val)) C) : 15 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125295__k15_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 6]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [10, 16]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [15, 22]⟩, ⟨.and, [19, 22]⟩, ⟨.not, [23]⟩, ⟨.or, [24, 25]⟩], 26⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125295__k15_aux

open PEqualNP.Outside.V_meta_125295__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125295__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4106408566 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4106408566 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_⟩, fun C hb hrb hr => lower C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
