import PEqualNP.Defs

/- Adapted the chronological circuit normalization and submatrix verifier from the Apache-2.0 upstream proof V_meta_123964__k12. The table, restrictions, and support-specific bounds are modified here. -/
namespace PEqualNP.Outside.V_meta_124051__k12_aux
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
           (Bool.rec (motive := fun _ => Bool) false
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
             (isFreshW cell tt ws))
           (Nat.beq (Nat.land pz0 guard) guard))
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

def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub pz a.c) fun pz0 =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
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
def TARGET_FULL : ℕ := 26983786

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 5 × Fin 5) := [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4),(3,0),(3,1),(3,2),(3,3),(3,4),(4,0),(4,1),(4,2),(4,3),(4,4)]
def oneRow (p : Fin 5 × Fin 5) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM M)

def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)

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
lemma hGOAL_eq : enc (allCells.map (fun p => (26983786 : ℕ).testBit (5 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

end CircP

def avFor (inputs : List ℕ) (M : ℕ) : Finset ℕ := (inputs.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubFor (inputs : List ℕ) (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avFor inputs M)

def checkFor (inputs : List ℕ) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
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
  inputs.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (inputs.map (fun x => Nat.land x M)).contains w.tt)

theorem proveForBranches {inputs : List ℕ} {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkFor inputs M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubFor inputs p.1 (p.2 - 1))
    (handler : ∀ l ∈ inpw.sublists.filter (okRoot m60 guard binit K), ∀ zs : List Nat,
      zs.length ≤ K → livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset →
      noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true → False) :
    SubFor inputs M K := by
  unfold checkFor at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avFor inputs p.1) := by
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
      simp only [avFor, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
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
  have hinv_l : LaneInv (avFor inputs) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avFor inputs (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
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
  exact handler l hl_root zs hzs_le hpor' h1

theorem proveFor {inputs : List ℕ} {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkFor inputs M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubFor inputs p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubFor inputs M K := by
  apply proveForBranches hchk hL
  intro l hl zs length actual accepted
  have no := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at no
  rw [accepted] at no
  exact Bool.noConfusion no

theorem rejectFixed {inputs : List ℕ} {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkFor inputs M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubFor inputs p.1 (p.2 - 1))
    {l : List W} {zs : List ℕ} (hpart : ∀ w ∈ l, w ∈ inpw) (hl_nd : (l.map W.tt).Nodup)
    (hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset)
    (hzs_le : zs.length ≤ K)
    (hval : noptF M target ngoal m60 guard K 0 (binit - sumC l) l = false) : False := by
  unfold checkFor at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avFor inputs p.1) := by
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
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw => checkW_WWF (hwf_inpw w (hpart w hw))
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
  have hinv_l : LaneInv (avFor inputs) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avFor inputs (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := hpart w hw
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  rw [hval] at h1
  exact Bool.noConfusion h1

theorem proveCases {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hCases : ∀ l ∈ inpw.sublists.filter (okRoot m60 guard binit K), ∀ zs : List ℕ, zs.length ≤ K →
      livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset → False) :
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
  exact hCases l hl_root zs hzs_le hpor'
theorem rejectFlat {M M' target K k : ℕ} {l : List ℕ} {zs : List ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') (ht : target &&& M' = TARGET_FULL &&& M')
    (hk : K < k + 1 + (l.toFinset.filter (fun w => isFlatOn M' w = true)).card)
    (hfloor : SubFor l M' k) (hpor : livePor (bopM M) (uopM M) target 0 zs l.toFinset) (hlen : zs.length ≤ K) :
    False := by
  have hcov : ∀ w ∈ l.toFinset, inAvailM M' (avFor l M') (w &&& M') := by
    intro w hw
    by_cases h0 : w &&& M' = 0
    · exact Or.inl h0
    by_cases h1 : w &&& M' = M'
    · exact Or.inr (Or.inl h1)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, List.mem_toFinset.mp hw, rfl⟩), h0, h1⟩))
  obtain ⟨m, hm, hb⟩ := liveTrace_proj_submat hsub ht0 ht1 zs l.toFinset _ (livePor_to_trace hpor) hcov
  rw [ht] at hb
  exact hfloor (build_mono hb (by omega))

def BankReject (M target k : ℕ) (ws : List ℕ) : Prop :=
  ∀ zs : List ℕ, zs.length ≤ k → livePor (bopM M) (uopM M) target 0 zs ws.toFinset → False

theorem subForOf {s t : List ℕ} {M k : ℕ} (h : avFor s M ⊆ avFor t M)
    (ht : SubFor t M k) : SubFor s M k := fun hs => ht (build_subset hs h)

theorem listsToCases {inpw : List W} {ok : List W → Bool} {xs : List (List ℕ)} {M target K : ℕ}
    (he : (inpw.sublists.filter ok).map (fun l => l.map W.tt) = xs)
    (h : ∀ ws ∈ xs, BankReject M target K ws) :
    ∀ l ∈ inpw.sublists.filter ok, ∀ zs : List ℕ, zs.length ≤ K →
      livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset → False := by
  intro l hl
  exact h _ (he ▸ List.mem_map.mpr ⟨l, hl, rfl⟩)

structure KnownFloor where
  domain : Nat
  excluded : Nat
  raw : List Nat

def KnownFloor.covers (f : KnownFloor) (M target K : Nat) (ws : List Nat) : Bool :=
  decide (f.domain &&& M = f.domain ∧ target &&& f.domain ≠ 0 ∧ target &&& f.domain ≠ f.domain ∧
    target &&& f.domain = TARGET_FULL &&& f.domain ∧
    K < f.excluded + 1 + (ws.toFinset.filter (fun w => isFlatOn f.domain w = true)).card ∧
    avFor ws f.domain ⊆ avFor f.raw f.domain)

theorem KnownFloor.reject {f : KnownFloor} {M target K : Nat} {ws : List Nat}
    (checked : f.covers M target K ws = true) (floor : SubFor f.raw f.domain f.excluded) : BankReject M target K ws := by
  obtain ⟨sub, nz, nf, goal, charge, bank⟩ := of_decide_eq_true checked
  intro zs hl hp
  exact rejectFlat sub nz nf goal charge (subForOf bank floor) hp hl

def survivesFloors (known : List KnownFloor) (M target K : Nat) (l : List W) : Bool :=
  !(known.any fun fact => fact.covers M target K (l.map W.tt))

theorem proveWithKnownFloors {inputs : List Nat} {M target ngoal m60 guard binit K : Nat} {lanes : List (Nat × Nat)} {inpw : List W}
    (layout : checkFor inputs M target ngoal m60 guard binit K lanes inpw = true)
    (lanesValid : ∀ p ∈ lanes, SubFor inputs p.1 (p.2 - 1))
    (known : List KnownFloor) (valid : ∀ f ∈ known, SubFor f.raw f.domain f.excluded)
    (remain : ((inpw.sublists.filter (okRoot m60 guard binit K)).filter (survivesFloors known M target K)).all
      (fun l => !noptF M target ngoal m60 guard K 0 (binit - sumC l) l) = true) : SubFor inputs M K := by
  apply proveForBranches layout lanesValid
  intro l hl zs hlen hpor accepted
  by_cases hr : survivesFloors known M target K l = true
  · have h := List.all_eq_true.mp remain l (List.mem_filter.mpr ⟨hl, hr⟩)
    simp [accepted] at h
  · unfold survivesFloors at hr
    have yes : (known.any fun f => f.covers M target K (l.map W.tt)) = true := by simpa using hr
    obtain ⟨f, mem, hit⟩ := List.any_eq_true.mp yes
    exact KnownFloor.reject hit (valid f mem) zs hlen hpor

def banks430v80v3 : List W := [⟨0x1200000, 12, 10, 4, 6, 0, 0, 0⟩, ⟨0x200002, 3, 10, 1, 9, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts430v80v3 : checkFor [32505856, 2164802] 18874386 16777218 2097168 15 0 0 3 [] banks430v80v3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes430v80v3 : ((banks430v80v3.sublists.filter (okRoot 15 0 0 3)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 18874386 16777218 2097168 15 0 3 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers430v80v3 : SubFor [32505856, 2164802] 18874386 3 := proveFor layouts430v80v3 ball_nil excludes430v80v3

def banks179v332v4 : List W := [⟨26624, 15, 85, 10, 90, 0, 0, 0⟩, ⟨851968, 240, 170, 80, 90, 0, 0, 0⟩, ⟨67584, 51, 0, 51, 51, 0, 0, 0⟩, ⟨270336, 12, 170, 4, 166, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts179v332v4 : checkFor [31744, 1015808, 2164802, 8659208] 878592 600064 278528 255 0 0 4 [] banks179v332v4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes179v332v4 : ((banks179v332v4.sublists.filter (okRoot 255 0 0 4)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 878592 600064 278528 255 0 4 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers179v332v4 : SubFor [31744, 1015808, 2164802, 8659208] 878592 4 := proveFor layouts179v332v4 ball_nil excludes179v332v4

def banks181v328v4 : List W := [⟨851968, 240, 170, 80, 90, 0, 0, 0⟩, ⟨65600, 51, 0, 51, 51, 0, 0, 0⟩, ⟨262400, 12, 170, 4, 166, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts181v328v4 : checkFor [1015808, 2164802, 8659208] 852800 590144 262656 255 0 0 4 [] banks181v328v4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes181v328v4 : ((banks181v328v4.sublists.filter (okRoot 255 0 0 4)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 852800 590144 262656 255 0 4 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers181v328v4 : SubFor [1015808, 2164802, 8659208] 852800 4 := proveFor layouts181v328v4 ball_nil excludes181v328v4

def banks211v300v4 : List W := [⟨25600, 15, 85, 10, 90, 0, 0, 0⟩, ⟨819200, 240, 170, 80, 90, 0, 0, 0⟩, ⟨33792, 51, 0, 51, 51, 0, 0, 0⟩, ⟨270336, 12, 170, 4, 166, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts211v300v4 : checkFor [31744, 1015808, 1082401, 8659208] 844800 566272 278528 255 0 0 4 [] banks211v300v4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes211v300v4 : ((banks211v300v4.sublists.filter (okRoot 255 0 0 4)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 844800 566272 278528 255 0 4 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers211v300v4 : SubFor [31744, 1015808, 1082401, 8659208] 844800 4 := proveFor layouts211v300v4 ball_nil excludes211v300v4

def banks302v209v4 : List W := [⟨22, 15, 51, 12, 60, 0, 0, 0⟩, ⟨0x1600000, 240, 204, 48, 60, 0, 0, 0⟩, ⟨0x200002, 15, 68, 11, 75, 0, 0, 0⟩, ⟨0x400004, 0, 153, 0, 153, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts302v209v4 : checkFor [31, 32505856, 2164802, 4329604] 23068694 16777218 6291476 255 0 0 4 [] banks302v209v4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes302v209v4 : ((banks302v209v4.sublists.filter (okRoot 255 0 0 4)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 23068694 16777218 6291476 255 0 4 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers302v209v4 : SubFor [31, 32505856, 2164802, 4329604] 23068694 4 := proveFor layouts302v209v4 ball_nil excludes302v209v4

def banks419v92v4 : List W := [⟨18432, 3, 85, 2, 86, 0, 0, 0⟩, ⟨589824, 60, 0, 60, 60, 0, 0, 0⟩, ⟨0x1200000, 192, 170, 64, 106, 0, 0, 0⟩, ⟨0x210800, 15, 170, 5, 165, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts419v92v4 : checkFor [31744, 1015808, 32505856, 2164802] 19482624 17369088 2113536 255 0 0 4 [] banks419v92v4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes419v92v4 : ((banks419v92v4.sublists.filter (okRoot 255 0 0 4)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 19482624 17369088 2113536 255 0 4 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers419v92v4 : SubFor [31744, 1015808, 32505856, 2164802] 19482624 4 := proveFor layouts419v92v4 ball_nil excludes419v92v4

def bankr495 : List W := [⟨26624, 63, 37449, 54, 37494, 0, 0, 0⟩, ⟨851968, 4032, 74898, 2880, 76626, 0, 0, 0⟩, ⟨0x210800, 455, 149796, 195, 149731, 0, 0, 0⟩, ⟨0x842000, 28728, 74898, 20520, 87210, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr495 : checkFor [31744, 1015808, 2164802, 8659208] 28141568 25765888 2375680 262143 0 0 7 [] bankr495 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluder495 : ((bankr495.sublists.filter (okRoot 262143 0 0 7)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 28141568 25765888 2375680 262143 0 7 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowerr495 : SubFor [31744, 1015808, 2164802, 8659208] 28141568 7 := proveFor layoutr495 ball_nil excluder495

def bankr503 : List W := [⟨28672, 63, 37449, 54, 37494, 0, 0, 0⟩, ⟨0x1c00000, 258048, 149796, 110592, 112932, 0, 0, 0⟩, ⟨0x421000, 455, 149796, 195, 149731, 0, 0, 0⟩, ⟨0x842000, 28728, 74898, 20520, 87210, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr503 : checkFor [31744, 32505856, 4329604, 8659208] 30306304 25833472 4472832 262143 0 0 7 [] bankr503 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluder503 : ((bankr503.sublists.filter (okRoot 262143 0 0 7)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 30306304 25833472 4472832 262143 0 7 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowerr503 : SubFor [31744, 32505856, 4329604, 8659208] 30306304 7 := proveFor layoutr503 ball_nil excluder503

def bankr751 : List W := [⟨26624, 63, 37449, 54, 37494, 0, 0, 0⟩, ⟨851968, 4032, 74898, 2880, 76626, 0, 0, 0⟩, ⟨0x210800, 455, 149796, 195, 149731, 0, 0, 0⟩, ⟨0x1084000, 232960, 37449, 199680, 203849, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr751 : checkFor [31744, 1015808, 2164802, 17318416] 28141568 25765888 2375680 262143 0 0 7 [] bankr751 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluder751 : ((bankr751.sublists.filter (okRoot 262143 0 0 7)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 28141568 25765888 2375680 262143 0 7 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowerr751 : SubFor [31744, 1015808, 2164802, 17318416] 28141568 7 := proveFor layoutr751 ball_nil excluder751

def bankr759 : List W := [⟨896, 15, 209715, 12, 209724, 0, 0, 0⟩, ⟨0x1c00000, 0xff000, 559240, 487424, 489608, 0, 0, 0⟩, ⟨0x420080, 240, 629145, 96, 629097, 0, 0, 0⟩, ⟨0x1080200, 986880, 139810, 855296, 863522, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr759 : checkFor [992, 32505856, 4329604, 17318416] 30278528 25821440 4457088 0xfffff 0 0 7 [] bankr759 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluder759 : ((bankr759.sublists.filter (okRoot 0xfffff 0 0 7)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 30278528 25821440 4457088 0xfffff 0 7 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowerr759 : SubFor [992, 32505856, 4329604, 17318416] 30278528 7 := proveFor layoutr759 ball_nil excluder759

def bankr763 : List W := [⟨851968, 4032, 74898, 2880, 76626, 0, 0, 0⟩, ⟨0x1a00000, 258048, 149796, 110592, 112932, 0, 0, 0⟩, ⟨0x210800, 455, 149796, 195, 149731, 0, 0, 0⟩, ⟨0x1084000, 232960, 37449, 199680, 203849, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr763 : checkFor [1015808, 32505856, 2164802, 17318416] 28141568 25765888 2375680 262143 0 0 7 [] bankr763 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluder763 : ((bankr763.sublists.filter (okRoot 262143 0 0 7)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 28141568 25765888 2375680 262143 0 7 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowerr763 : SubFor [1015808, 32505856, 2164802, 17318416] 28141568 7 := proveFor layoutr763 ball_nil excluder763

def bankr765 : List W := [⟨851968, 4032, 74898, 2880, 76626, 0, 0, 0⟩, ⟨0x1a00000, 258048, 149796, 110592, 112932, 0, 0, 0⟩, ⟨0x210040, 455, 149796, 195, 149731, 0, 0, 0⟩, ⟨0x1080200, 232960, 37449, 199680, 203849, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr765 : checkFor [1015808, 32505856, 2164802, 17318416] 28115776 25755968 2359808 262143 0 0 7 [] bankr765 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluder765 : ((bankr765.sublists.filter (okRoot 262143 0 0 7)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 28115776 25755968 2359808 262143 0 7 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowerr765 : SubFor [1015808, 32505856, 2164802, 17318416] 28115776 7 := proveFor layoutr765 ball_nil excluder765

def bankr766 : List W := [⟨360448, 4032, 74898, 2880, 76626, 0, 0, 0⟩, ⟨0xb00000, 258048, 149796, 110592, 112932, 0, 0, 0⟩, ⟨0x108001, 29120, 37449, 24960, 58249, 0, 0, 0⟩, ⟨0x210002, 3591, 149796, 1539, 149283, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr766 : checkFor [1015808, 32505856, 1082401, 2164802] 11894795 9535498 2359297 262143 0 0 7 [] bankr766 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluder766 : ((bankr766.sublists.filter (okRoot 262143 0 0 7)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 11894795 9535498 2359297 262143 0 7 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowerr766 : SubFor [1015808, 32505856, 1082401, 2164802] 11894795 7 := proveFor layoutr766 ball_nil excluder766

def bankr887 : List W := [⟨28672, 63, 37449, 54, 37494, 0, 0, 0⟩, ⟨0x1c00000, 258048, 149796, 110592, 112932, 0, 0, 0⟩, ⟨0x842000, 28728, 74898, 20520, 87210, 0, 0, 0⟩, ⟨0x1084000, 232960, 37449, 199680, 203849, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr887 : checkFor [31744, 32505856, 8659208, 17318416] 30306304 25833472 4472832 262143 0 0 7 [] bankr887 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluder887 : ((bankr887.sublists.filter (okRoot 262143 0 0 7)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 30306304 25833472 4472832 262143 0 7 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowerr887 : SubFor [31744, 32505856, 8659208, 17318416] 30306304 7 := proveFor layoutr887 ball_nil excluder887

def bankr891 : List W := [⟨917504, 4032, 74898, 2880, 76626, 0, 0, 0⟩, ⟨0x1c00000, 258048, 149796, 110592, 112932, 0, 0, 0⟩, ⟨0x842000, 28728, 74898, 20520, 87210, 0, 0, 0⟩, ⟨0x1084000, 232960, 37449, 199680, 203849, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr891 : checkFor [1015808, 32505856, 8659208, 17318416] 30306304 25833472 4472832 262143 0 0 7 [] bankr891 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluder891 : ((bankr891.sublists.filter (okRoot 262143 0 0 7)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 30306304 25833472 4472832 262143 0 7 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowerr891 : SubFor [1015808, 32505856, 8659208, 17318416] 30306304 7 := proveFor layoutr891 ball_nil excluder891

def bankr943 : List W := [⟨19, 15, 209715, 12, 209724, 0, 0, 0⟩, ⟨19456, 4080, 279620, 2992, 281524, 0, 0, 0⟩, ⟨0x100401, 61680, 69905, 57568, 123361, 0, 0, 0⟩, ⟨0x1004010, 983040, 419430, 589824, 616038, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr943 : checkFor [31, 31744, 1082401, 17318416] 19942419 17828866 2113553 0xfffff 0 0 7 [] bankr943 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluder943 : ((bankr943.sublists.filter (okRoot 0xfffff 0 0 7)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 19942419 17828866 2113553 0xfffff 0 7 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowerr943 : SubFor [31, 31744, 1082401, 17318416] 19942419 7 := proveFor layoutr943 ball_nil excluder943

def bankr951 : List W := [⟨26624, 63, 37449, 54, 37494, 0, 0, 0⟩, ⟨0x1a00000, 258048, 149796, 110592, 112932, 0, 0, 0⟩, ⟨0x842000, 28728, 74898, 20520, 87210, 0, 0, 0⟩, ⟨0x1084000, 232960, 37449, 199680, 203849, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr951 : checkFor [31744, 32505856, 8659208, 17318416] 28141568 25765888 2375680 262143 0 0 7 [] bankr951 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluder951 : ((bankr951.sublists.filter (okRoot 262143 0 0 7)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 28141568 25765888 2375680 262143 0 7 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowerr951 : SubFor [31744, 32505856, 8659208, 17318416] 28141568 7 := proveFor layoutr951 ball_nil excluder951

def bankr955 : List W := [⟨851968, 4032, 74898, 2880, 76626, 0, 0, 0⟩, ⟨0x1a00000, 258048, 149796, 110592, 112932, 0, 0, 0⟩, ⟨0x842000, 28728, 74898, 20520, 87210, 0, 0, 0⟩, ⟨0x1084000, 232960, 37449, 199680, 203849, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr955 : checkFor [1015808, 32505856, 8659208, 17318416] 28141568 25765888 2375680 262143 0 0 7 [] bankr955 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluder955 : ((bankr955.sublists.filter (okRoot 262143 0 0 7)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 28141568 25765888 2375680 262143 0 7 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowerr955 : SubFor [1015808, 32505856, 8659208, 17318416] 28141568 7 := proveFor layoutr955 ball_nil excluder955

def bankr957 : List W := [⟨851968, 4032, 74898, 2880, 76626, 0, 0, 0⟩, ⟨0x1a00000, 258048, 149796, 110592, 112932, 0, 0, 0⟩, ⟨0x840100, 28728, 74898, 20520, 87210, 0, 0, 0⟩, ⟨0x1080200, 232960, 37449, 199680, 203849, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr957 : checkFor [1015808, 32505856, 8659208, 17318416] 28115776 25755968 2359808 262143 0 0 7 [] bankr957 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluder957 : ((bankr957.sublists.filter (okRoot 262143 0 0 7)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 28115776 25755968 2359808 262143 0 7 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowerr957 : SubFor [1015808, 32505856, 8659208, 17318416] 28115776 7 := proveFor layoutr957 ball_nil excluder957

def bankr958 : List W := [⟨360448, 4032, 74898, 2880, 76626, 0, 0, 0⟩, ⟨0xb00000, 258048, 149796, 110592, 112932, 0, 0, 0⟩, ⟨0x108001, 29120, 37449, 24960, 58249, 0, 0, 0⟩, ⟨0x840008, 229432, 74898, 163880, 173226, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr958 : checkFor [1015808, 32505856, 1082401, 8659208] 11894795 9535498 2359297 262143 0 0 7 [] bankr958 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluder958 : ((bankr958.sublists.filter (okRoot 262143 0 0 7)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 11894795 9535498 2359297 262143 0 7 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowerr958 : SubFor [1015808, 32505856, 1082401, 8659208] 11894795 7 := proveFor layoutr958 ball_nil excluder958

def bankr975 : List W := [⟨11, 63, 37449, 54, 37494, 0, 0, 0⟩, ⟨360448, 4032, 74898, 2880, 76626, 0, 0, 0⟩, ⟨0x210002, 3591, 149796, 1539, 149283, 0, 0, 0⟩, ⟨0x840008, 229432, 74898, 163880, 173226, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr975 : checkFor [31, 1015808, 2164802, 8659208] 11894795 9535498 2359297 262143 0 0 7 [] bankr975 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluder975 : ((bankr975.sublists.filter (okRoot 262143 0 0 7)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 11894795 9535498 2359297 262143 0 7 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowerr975 : SubFor [31, 1015808, 2164802, 8659208] 11894795 7 := proveFor layoutr975 ball_nil excluder975

def bankr983 : List W := [⟨11, 63, 37449, 54, 37494, 0, 0, 0⟩, ⟨0xb00000, 258048, 149796, 110592, 112932, 0, 0, 0⟩, ⟨0x210002, 3591, 149796, 1539, 149283, 0, 0, 0⟩, ⟨0x840008, 229432, 74898, 163880, 173226, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr983 : checkFor [31, 32505856, 2164802, 8659208] 11894795 9535498 2359297 262143 0 0 7 [] bankr983 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluder983 : ((bankr983.sublists.filter (okRoot 262143 0 0 7)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 11894795 9535498 2359297 262143 0 7 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowerr983 : SubFor [31, 32505856, 2164802, 8659208] 11894795 7 := proveFor layoutr983 ball_nil excluder983

def banks101v410v5 : List W := [⟨896, 15, 209715, 12, 209724, 0, 0, 0⟩, ⟨917504, 4080, 279620, 2992, 281524, 0, 0, 0⟩, ⟨0x1c00000, 0xff000, 559240, 487424, 489608, 0, 0, 0⟩, ⟨0x420080, 240, 629145, 96, 629097, 0, 0, 0⟩, ⟨0x840100, 61455, 279620, 45067, 308299, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts101v410v5 : checkFor [992, 1015808, 32505856, 4329604, 8659208] 30278528 25821440 4457088 0xfffff 0 0 5 [] banks101v410v5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes101v410v5 : ((banks101v410v5.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 30278528 25821440 4457088 0xfffff 0 5 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers101v410v5 : SubFor [992, 1015808, 32505856, 4329604, 8659208] 30278528 5 := proveFor layouts101v410v5 ball_nil excludes101v410v5

def banks101v666v6 : List W := [⟨896, 15, 209715, 12, 209724, 0, 0, 0⟩, ⟨917504, 4080, 279620, 2992, 281524, 0, 0, 0⟩, ⟨0x1c00000, 0xff000, 559240, 487424, 489608, 0, 0, 0⟩, ⟨0x420080, 240, 629145, 96, 629097, 0, 0, 0⟩, ⟨0x1080200, 986880, 139810, 855296, 863522, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts101v666v6 : checkFor [992, 1015808, 32505856, 4329604, 17318416] 30278528 25821440 4457088 0xfffff 0 0 6 [] banks101v666v6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes101v666v6 : ((banks101v666v6.sublists.filter (okRoot 0xfffff 0 0 6)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 30278528 25821440 4457088 0xfffff 0 6 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers101v666v6 : SubFor [992, 1015808, 32505856, 4329604, 17318416] 30278528 6 := proveFor layouts101v666v6 ball_nil excludes101v666v6

def banks102v913v6 : List W := [⟨28, 15, 209715, 12, 209724, 0, 0, 0⟩, ⟨0x1c00000, 0xff000, 559240, 487424, 489608, 0, 0, 0⟩, ⟨0x420004, 240, 629145, 96, 629097, 0, 0, 0⟩, ⟨0x840008, 61455, 279620, 45067, 308299, 0, 0, 0⟩, ⟨0x1080010, 986880, 139810, 855296, 863522, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts102v913v6 : checkFor [31, 32505856, 4329604, 8659208, 17318416] 30277660 25821192 4456468 0xfffff 0 0 6 [] banks102v913v6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes102v913v6 : ((banks102v913v6.sublists.filter (okRoot 0xfffff 0 0 6)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 30277660 25821192 4456468 0xfffff 0 6 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers102v913v6 : SubFor [31, 32505856, 4329604, 8659208, 17318416] 30277660 6 := proveFor layouts102v913v6 ball_nil excludes102v913v6

def banks114v901v6 : List W := [⟨28, 15, 209715, 12, 209724, 0, 0, 0⟩, ⟨28672, 4080, 279620, 2992, 281524, 0, 0, 0⟩, ⟨135172, 61680, 69905, 57568, 123361, 0, 0, 0⟩, ⟨270344, 3855, 559240, 1799, 558983, 0, 0, 0⟩, ⟨540688, 983040, 419430, 589824, 616038, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts114v901v6 : checkFor [31, 31744, 4329604, 8659208, 17318416] 946204 667656 278548 0xfffff 0 0 6 [] banks114v901v6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes114v901v6 : ((banks114v901v6.sublists.filter (okRoot 0xfffff 0 0 6)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 946204 667656 278548 0xfffff 0 6 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers114v901v6 : SubFor [31, 31744, 4329604, 8659208, 17318416] 946204 6 := proveFor layouts114v901v6 ball_nil excludes114v901v6

def banks166v345v5 : List W := [⟨26, 63, 37449, 54, 37494, 0, 0, 0⟩, ⟨851968, 4032, 74898, 2880, 76626, 0, 0, 0⟩, ⟨0x1a00000, 258048, 149796, 110592, 112932, 0, 0, 0⟩, ⟨0x210002, 455, 149796, 195, 149731, 0, 0, 0⟩, ⟨0x840008, 28728, 74898, 20520, 87210, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts166v345v5 : checkFor [31, 1015808, 32505856, 2164802, 8659208] 28114970 25755658 2359312 262143 0 0 5 [] banks166v345v5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes166v345v5 : ((banks166v345v5.sublists.filter (okRoot 262143 0 0 5)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 28114970 25755658 2359312 262143 0 5 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers166v345v5 : SubFor [31, 1015808, 32505856, 2164802, 8659208] 28114970 5 := proveFor layouts166v345v5 ball_nil excludes166v345v5

def banks195v316v5 : List W := [⟨25600, 15, 5461, 10, 5466, 0, 0, 0⟩, ⟨819200, 240, 10922, 80, 10842, 0, 0, 0⟩, ⟨0x1900000, 16128, 0, 16128, 16128, 0, 0, 0⟩, ⟨0x108400, 819, 0, 819, 819, 0, 0, 0⟩, ⟨0x842000, 3084, 10922, 1028, 9894, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts195v316v5 : checkFor [31744, 1015808, 32505856, 1082401, 8659208] 27059200 26780672 278528 16383 0 0 5 [] banks195v316v5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes195v316v5 : ((banks195v316v5.sublists.filter (okRoot 16383 0 0 5)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 27059200 26780672 278528 16383 0 5 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers195v316v5 : SubFor [31744, 1015808, 32505856, 1082401, 8659208] 27059200 5 := proveFor layouts195v316v5 ball_nil excludes195v316v5

def banks297v214v6 : List W := [⟨704, 31, 101475, 28, 101500, 0, 0, 0⟩, ⟨22528, 32736, 135300, 28512, 159588, 0, 0, 0⟩, ⟨0x1600000, 0xf8000, 811800, 229376, 254744, 0, 0, 0⟩, ⟨0x200840, 1023, 270600, 759, 271095, 0, 0, 0⟩, ⟨0x401080, 31744, 575025, 14336, 571953, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts297v214v6 : checkFor [992, 31744, 32505856, 2164802, 4329604] 23091904 16783424 6308480 0xfffff 0 0 6 [] banks297v214v6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes297v214v6 : ((banks297v214v6.sublists.filter (okRoot 0xfffff 0 0 6)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 23091904 16783424 6308480 0xfffff 0 6 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers297v214v6 : SubFor [992, 31744, 32505856, 2164802, 4329604] 23091904 6 := proveFor layouts297v214v6 ball_nil excludes297v214v6

def banks297v710v6 : List W := [⟨704, 31, 101475, 28, 101500, 0, 0, 0⟩, ⟨22528, 32736, 135300, 28512, 159588, 0, 0, 0⟩, ⟨0x200840, 1023, 270600, 759, 271095, 0, 0, 0⟩, ⟨0x401080, 31744, 575025, 14336, 571953, 0, 0, 0⟩, ⟨0x1004200, 0xf8000, 202950, 819200, 825542, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts297v710v6 : checkFor [992, 31744, 2164802, 4329604, 17318416] 23091904 16783424 6308480 0xfffff 0 0 6 [] banks297v710v6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes297v710v6 : ((banks297v710v6.sublists.filter (okRoot 0xfffff 0 0 6)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 23091904 16783424 6308480 0xfffff 0 6 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers297v710v6 : SubFor [992, 31744, 2164802, 4329604, 17318416] 23091904 6 := proveFor layouts297v710v6 ball_nil excludes297v710v6

def banks298v209v6 : List W := [⟨22, 31, 101475, 28, 101500, 0, 0, 0⟩, ⟨0x1600000, 0xf8000, 811800, 229376, 254744, 0, 0, 0⟩, ⟨0x200802, 1023, 270600, 759, 271095, 0, 0, 0⟩, ⟨0x401004, 31744, 575025, 14336, 571953, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts298v209v6 : checkFor [31, 32505856, 2164802, 4329604] 23091222 16783362 6307860 0xfffff 0 0 6 [] banks298v209v6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes298v209v6 : ((banks298v209v6.sublists.filter (okRoot 0xfffff 0 0 6)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 23091222 16783362 6307860 0xfffff 0 6 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers298v209v6 : SubFor [31, 32505856, 2164802, 4329604] 23091222 6 := proveFor layouts298v209v6 ball_nil excludes298v209v6

def banks298v709v6 : List W := [⟨22, 31, 101475, 28, 101500, 0, 0, 0⟩, ⟨22528, 32736, 135300, 28512, 159588, 0, 0, 0⟩, ⟨0x200802, 1023, 270600, 759, 271095, 0, 0, 0⟩, ⟨0x401004, 31744, 575025, 14336, 571953, 0, 0, 0⟩, ⟨0x1004010, 0xf8000, 202950, 819200, 825542, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts298v709v6 : checkFor [31, 31744, 2164802, 4329604, 17318416] 23091222 16783362 6307860 0xfffff 0 0 6 [] banks298v709v6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes298v709v6 : ((banks298v709v6.sublists.filter (okRoot 0xfffff 0 0 6)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 23091222 16783362 6307860 0xfffff 0 6 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers298v709v6 : SubFor [31, 31744, 2164802, 4329604, 17318416] 23091222 6 := proveFor layouts298v709v6 ball_nil excludes298v709v6

def banks389v120v5 : List W := [⟨622592, 1008, 0, 1008, 1008, 0, 0, 0⟩, ⟨0x1300000, 15360, 10922, 5120, 5802, 0, 0, 0⟩, ⟨0x108020, 3123, 0, 3123, 3123, 0, 0, 0⟩, ⟨0x210040, 204, 10922, 68, 10854, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts389v120v5 : checkFor [1015808, 32505856, 1082401, 2164802] 20546144 18448480 2097664 16383 0 0 5 [] banks389v120v5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes389v120v5 : ((banks389v120v5.sublists.filter (okRoot 16383 0 0 5)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 20546144 18448480 2097664 16383 0 5 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers389v120v5 : SubFor [1015808, 32505856, 1082401, 2164802] 20546144 5 := proveFor layouts389v120v5 ball_nil excludes389v120v5

def banks394v117v5 : List W := [⟨19, 15, 209715, 12, 209724, 0, 0, 0⟩, ⟨19456, 4080, 279620, 2992, 281524, 0, 0, 0⟩, ⟨0x1300000, 0xff000, 559240, 487424, 489608, 0, 0, 0⟩, ⟨0x100401, 61680, 69905, 57568, 123361, 0, 0, 0⟩, ⟨0x200802, 3855, 559240, 1799, 558983, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts394v117v5 : checkFor [31, 31744, 32505856, 1082401, 2164802] 19942419 17828866 2113553 0xfffff 0 0 5 [] banks394v117v5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes394v117v5 : ((banks394v117v5.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 19942419 17828866 2113553 0xfffff 0 5 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers394v117v5 : SubFor [31, 31744, 32505856, 1082401, 2164802] 19942419 5 := proveFor layouts394v117v5 ball_nil excludes394v117v5

def banks394v593v6 : List W := [⟨19, 15, 209715, 12, 209724, 0, 0, 0⟩, ⟨0x1300000, 0xff000, 559240, 487424, 489608, 0, 0, 0⟩, ⟨0x200802, 3855, 559240, 1799, 558983, 0, 0, 0⟩, ⟨0x1004010, 983040, 419430, 589824, 616038, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts394v593v6 : checkFor [31, 32505856, 2164802, 17318416] 19942419 17828866 2113553 0xfffff 0 0 6 [] banks394v593v6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes394v593v6 : ((banks394v593v6.sublists.filter (okRoot 0xfffff 0 0 6)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 19942419 17828866 2113553 0xfffff 0 6 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers394v593v6 : SubFor [31, 32505856, 2164802, 17318416] 19942419 6 := proveFor layouts394v593v6 ball_nil excludes394v593v6

def banks394v613v6 : List W := [⟨19, 15, 209715, 12, 209724, 0, 0, 0⟩, ⟨19456, 4080, 279620, 2992, 281524, 0, 0, 0⟩, ⟨0x100401, 61680, 69905, 57568, 123361, 0, 0, 0⟩, ⟨0x200802, 3855, 559240, 1799, 558983, 0, 0, 0⟩, ⟨0x1004010, 983040, 419430, 589824, 616038, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts394v613v6 : checkFor [31, 31744, 1082401, 2164802, 17318416] 19942419 17828866 2113553 0xfffff 0 0 6 [] banks394v613v6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes394v613v6 : ((banks394v613v6.sublists.filter (okRoot 0xfffff 0 0 6)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 19942419 17828866 2113553 0xfffff 0 6 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers394v613v6 : SubFor [31, 31744, 1082401, 2164802, 17318416] 19942419 6 := proveFor layouts394v613v6 ball_nil excludes394v613v6

def banks396v114v5 : List W := [⟨608, 4080, 279620, 2992, 281524, 0, 0, 0⟩, ⟨0x1300000, 0xff000, 559240, 487424, 489608, 0, 0, 0⟩, ⟨0x100021, 61680, 69905, 57568, 123361, 0, 0, 0⟩, ⟨0x200042, 3855, 559240, 1799, 558983, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts396v114v5 : checkFor [992, 32505856, 1082401, 2164802] 19923571 17825890 2097681 0xfffff 0 0 5 [] banks396v114v5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes396v114v5 : ((banks396v114v5.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 19923571 17825890 2097681 0xfffff 0 5 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers396v114v5 : SubFor [992, 32505856, 1082401, 2164802] 19923571 5 := proveFor layouts396v114v5 ball_nil excludes396v114v5

def banks396v593v6 : List W := [⟨19, 15, 209715, 12, 209724, 0, 0, 0⟩, ⟨0x1300000, 0xff000, 559240, 487424, 489608, 0, 0, 0⟩, ⟨0x200042, 3855, 559240, 1799, 558983, 0, 0, 0⟩, ⟨0x1000210, 983040, 419430, 589824, 616038, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts396v593v6 : checkFor [31, 32505856, 2164802, 17318416] 19923571 17825890 2097681 0xfffff 0 0 6 [] banks396v593v6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes396v593v6 : ((banks396v593v6.sublists.filter (okRoot 0xfffff 0 0 6)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 19923571 17825890 2097681 0xfffff 0 6 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers396v593v6 : SubFor [31, 32505856, 2164802, 17318416] 19923571 6 := proveFor layouts396v593v6 ball_nil excludes396v593v6

def banks396v611v6 : List W := [⟨19, 15, 209715, 12, 209724, 0, 0, 0⟩, ⟨608, 4080, 279620, 2992, 281524, 0, 0, 0⟩, ⟨0x100021, 61680, 69905, 57568, 123361, 0, 0, 0⟩, ⟨0x200042, 3855, 559240, 1799, 558983, 0, 0, 0⟩, ⟨0x1000210, 983040, 419430, 589824, 616038, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts396v611v6 : checkFor [31, 992, 1082401, 2164802, 17318416] 19923571 17825890 2097681 0xfffff 0 0 6 [] banks396v611v6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes396v611v6 : ((banks396v611v6.sublists.filter (okRoot 0xfffff 0 0 6)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 19923571 17825890 2097681 0xfffff 0 6 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers396v611v6 : SubFor [31, 992, 1082401, 2164802, 17318416] 19923571 6 := proveFor layouts396v611v6 ball_nil excludes396v611v6

def banks549v218v6 : List W := [⟨448, 255, 69905, 238, 70126, 0, 0, 0⟩, ⟨458752, 65280, 139810, 56576, 187682, 0, 0, 0⟩, ⟨0xe00000, 983040, 838860, 196608, 249036, 0, 0, 0⟩, ⟨0x210040, 3855, 279620, 2827, 281419, 0, 0, 0⟩, ⟨0x420080, 61440, 629145, 24576, 616857, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts549v218v6 : checkFor [992, 1015808, 32505856, 2164802, 4329604] 15139264 8585536 6553728 0xfffff 0 0 6 [] banks549v218v6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes549v218v6 : ((banks549v218v6.sublists.filter (okRoot 0xfffff 0 0 6)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 15139264 8585536 6553728 0xfffff 0 6 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers549v218v6 : SubFor [992, 1015808, 32505856, 2164802, 4329604] 15139264 6 := proveFor layouts549v218v6 ball_nil excludes549v218v6

def banks596v393v6 : List W := [⟨13, 15, 209715, 12, 209724, 0, 0, 0⟩, ⟨425984, 0xff000, 559240, 487424, 489608, 0, 0, 0⟩, ⟨131204, 983040, 419430, 589824, 616038, 0, 0, 0⟩, ⟨262408, 3855, 559240, 1799, 558983, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts596v393v6 : checkFor [31, 1015808, 4329604, 8659208] 426413 164136 262277 0xfffff 0 0 6 [] banks596v393v6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes596v393v6 : ((banks596v393v6.sublists.filter (okRoot 0xfffff 0 0 6)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 426413 164136 262277 0xfffff 0 6 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers596v393v6 : SubFor [31, 1015808, 4329604, 8659208] 426413 6 := proveFor layouts596v393v6 ball_nil excludes596v393v6

def bankr1015 : List W := [⟨28, 31, 0xc6318c63, 28, 0xc6318c7c, 0, 0, 0⟩, ⟨28672, 32736, 0x108421084, 28512, 0x108426f64, 1, 0, 1⟩, ⟨0x1c00000, 0x7fe000000, 0x421084210, 0x3de000000, 0x3df084210, 64, 0, 64⟩, ⟨0x421004, 0xf83e0, 0x46318c631, 459200, 0x4631745d1, 0, 0, 0⟩, ⟨0x842008, 0x3e007c1f, 0x210842108, 0x2e005c17, 0x22e845d17, 0, 0, 0⟩, ⟨0x1084010, 0x7c1f00000, 0x18c6318c6, 0x641900000, 0x64d9318c6, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr1015 : checkFor [31, 31744, 32505856, 4329604, 8659208, 17318416] 30306332 25833480 4472852 0x7ffffffff 2080 2145 8 [(30277660, 7), (946204, 7)] bankr1015 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluder1015 : ((bankr1015.sublists.filter (okRoot 0x7ffffffff 2080 2145 8)).map (fun l => (⟨0, Nat.sub 2145 (sumC l), l⟩ : St))).all (fun s : St => !noptF 30306332 25833480 4472852 0x7ffffffff 2080 8 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowerr1015 : SubFor [31, 31744, 32505856, 4329604, 8659208, 17318416] 30306332 8 := proveFor layoutr1015 (ball_cons (subForOf (t := [31, 32505856, 4329604, 8659208, 17318416]) (by decide +kernel) lowers102v913v6) (ball_cons (subForOf (t := [31, 31744, 4329604, 8659208, 17318416]) (by decide +kernel) lowers114v901v6) ball_nil)) excluder1015

def bankr507 : List W := [⟨23, 63, 0x1c71c71c7, 56, 0x1c71c71f8, 0, 0, 0⟩, ⟨0x1700000, 0xfff000000, 0xc30c30c30, 0x3cf000000, 0x3cfc30c30, 0, 0, 0⟩, ⟨0x100401, 0x3f000fc0, 0x41041041, 0x3e000f80, 0x7e041f81, 1, 0, 1⟩, ⟨0x200802, 258111, 0x410410410, 192559, 0x41042f42f, 0, 0, 0⟩, ⟨0x401004, 0xfc0000, 0x8a28a28a2, 0x740000, 0x8a27628a2, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr507 : checkFor [31, 32505856, 1082401, 2164802, 4329604] 24140823 17832962 6307861 0xfffffffff 32 33 8 [(23091222, 7)] bankr507 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluder507 : ((bankr507.sublists.filter (okRoot 0xfffffffff 32 33 8)).map (fun l => (⟨0, Nat.sub 33 (sumC l), l⟩ : St))).all (fun s : St => !noptF 24140823 17832962 6307861 0xfffffffff 32 8 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowerr507 : SubFor [31, 32505856, 1082401, 2164802, 4329604] 24140823 8 := proveFor layoutr507 (ball_cons (subForOf (t := [31, 32505856, 2164802, 4329604]) (by decide +kernel) lowers298v209v6) ball_nil) excluder507

def bankr767 : List W := [⟨960, 1023, 0xc6318c63, 924, 0xc6318f9c, 0, 0, 0⟩, ⟨983040, 0x1fffc00, 0x108421084, 0x1bdec00, 0x109bdec84, 0, 0, 0⟩, ⟨0x1e00000, 0x7fe000000, 0x6318c6318, 0x1ce000000, 0x1cf8c6318, 0, 0, 0⟩, ⟨0x210040, 31775, 0x210842108, 23575, 0x210845d17, 1, 0, 1⟩, ⟨0x420080, 0xf8000, 0x46318c631, 458752, 0x463174631, 0, 0, 0⟩, ⟨0x1080200, 0x7c1f00000, 0x84210842, 0x741d00000, 0x745d10842, 64, 0, 64⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr767 : checkFor [992, 1015808, 32505856, 2164802, 4329604, 17318416] 32441280 25887040 6554240 0x7ffffffff 2080 2145 8 [(30278528, 7), (15139264, 7)] bankr767 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluder767 : ((bankr767.sublists.filter (okRoot 0x7ffffffff 2080 2145 8)).map (fun l => (⟨0, Nat.sub 2145 (sumC l), l⟩ : St))).all (fun s : St => !noptF 32441280 25887040 6554240 0x7ffffffff 2080 8 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowerr767 : SubFor [992, 1015808, 32505856, 2164802, 4329604, 17318416] 32441280 8 := proveFor layoutr767 (ball_cons (subForOf (t := [992, 1015808, 32505856, 4329604, 17318416]) (by decide +kernel) lowers101v666v6) (ball_cons (subForOf (t := [992, 1015808, 32505856, 2164802, 4329604]) (by decide +kernel) lowers549v218v6) ball_nil)) excluder767

def banks133v856v7 : List W := [⟨884736, 261632, 0x2492492, 186880, 0x24ada92, 0, 0, 0⟩, ⟨0x1b00000, 0x7fc0000, 0x4924924, 0x36c0000, 0x36e4924, 0, 0, 0⟩, ⟨0x210040, 28728, 0x4924924, 12312, 0x492391c, 0, 0, 0⟩, ⟨0x840100, 0xe001c0, 0x2492492, 0xa00140, 0x2a92552, 0, 0, 0⟩, ⟨0x1080200, 0x7038000, 0x1249249, 0x6030000, 0x6271249, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts133v856v7 : checkFor [1015808, 32505856, 2164802, 8659208, 17318416] 29197152 26837344 2359808 0x7ffffff 0 0 7 [] banks133v856v7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes133v856v7 : ((banks133v856v7.sublists.filter (okRoot 0x7ffffff 0 0 7)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 29197152 26837344 2359808 0x7ffffff 0 7 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers133v856v7 : SubFor [1015808, 32505856, 2164802, 8659208, 17318416] 29197152 7 := proveFor layouts133v856v7 ball_nil excludes133v856v7

def banks138v821v7 : List W := [⟨27, 255, 0x33333333, 204, 0x333333cc, 0, 0, 0⟩, ⟨27648, 0xfff00, 0x44444444, 768768, 0x444bbb44, 0, 0, 0⟩, ⟨0x1b00000, 0xfff00000, 0x88888888, 0x77700000, 0x77788888, 0, 0, 0⟩, ⟨0x100401, 0xf00f00, 0x11111111, 0xe00e00, 0x11e11e11, 0, 0, 0⟩, ⟨0x802008, 0xf0f00f0, 0, 0xf0f00f0, 0xf0f00f0, 0, 0, 0⟩, ⟨0x1004010, 0xf0000000, 0x66666666, 0x90000000, 0x96666666, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts138v821v7 : checkFor [31, 31744, 32505856, 1082401, 8659208, 17318416] 28339227 26225674 2113553 0xffffffff 0 0 7 [] banks138v821v7 = true := by decide +kernel

def smallers138v821v7 : List KnownFloor := [⟨19942419, 6, [31, 31744, 1082401, 2164802, 17318416]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma residuals138v821v7 : ((banks138v821v7.sublists.filter (okRoot 0xffffffff 0 0 7)).filter (survivesFloors smallers138v821v7 28339227 26225674 7)).all (fun l => !noptF 28339227 26225674 2113553 0xffffffff 0 7 0 (0 - sumC l) l) = true := by decide +kernel

lemma lowers138v821v7 : SubFor [31, 31744, 32505856, 1082401, 8659208, 17318416] 28339227 7 := proveWithKnownFloors layouts138v821v7 ball_nil smallers138v821v7 (ball_cons lowers394v613v6 ball_nil) residuals138v821v7

def banks140v371v6 : List W := [⟨27, 255, 0x33333333, 204, 0x333333cc, 0, 0, 0⟩, ⟨864, 0xfff00, 0x44444444, 768768, 0x444bbb44, 0, 0, 0⟩, ⟨0x1b00000, 0xfff00000, 0x88888888, 0x77700000, 0x77788888, 0, 0, 0⟩, ⟨0x100021, 0xf00f00, 0x11111111, 0xe00e00, 0x11e11e11, 0, 0, 0⟩, ⟨0x200042, 61455, 0x88888888, 28679, 0x88887887, 0, 0, 0⟩, ⟨0x800108, 0xf0f00f0, 0, 0xf0f00f0, 0xf0f00f0, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts140v371v6 : checkFor [31, 992, 32505856, 1082401, 2164802, 8659208] 28312443 26214762 2097681 0xffffffff 0 0 6 [] banks140v371v6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes140v371v6 : ((banks140v371v6.sublists.filter (okRoot 0xffffffff 0 0 6)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 28312443 26214762 2097681 0xffffffff 0 6 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers140v371v6 : SubFor [31, 992, 32505856, 1082401, 2164802, 8659208] 28312443 6 := proveFor layouts140v371v6 ball_nil excludes140v371v6

def banks148v363v6 : List W := [⟨27, 255, 0x33333333, 204, 0x333333cc, 0, 0, 0⟩, ⟨864, 0xfff00, 0x44444444, 768768, 0x444bbb44, 0, 0, 0⟩, ⟨884736, 0xfff00000, 0x88888888, 0x77700000, 0x77788888, 0, 0, 0⟩, ⟨32801, 0xf00f00, 0x11111111, 0xe00e00, 0x11e11e11, 0, 0, 0⟩, ⟨65602, 0xf00f00f, 0, 0xf00f00f, 0xf00f00f, 0, 0, 0⟩, ⟨262408, 983280, 0x88888888, 458864, 0x88878878, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts148v363v6 : checkFor [31, 992, 1015808, 1082401, 2164802, 8659208] 885627 622954 262673 0xffffffff 0 0 6 [] banks148v363v6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes148v363v6 : ((banks148v363v6.sublists.filter (okRoot 0xffffffff 0 0 6)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 885627 622954 262673 0xffffffff 0 6 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers148v363v6 : SubFor [31, 992, 1015808, 1082401, 2164802, 8659208] 885627 6 := proveFor layouts148v363v6 ball_nil excludes148v363v6

def banks265v722v7 : List W := [⟨736, 1023, 0xc6318c63, 924, 0xc6318f9c, 0, 0, 0⟩, ⟨0x1700000, 0x7fe000000, 0x6318c6318, 0x1ce000000, 0x1cf8c6318, 0, 0, 0⟩, ⟨0x200840, 0xf83e0, 0x210842108, 754400, 0x2108ba2e8, 0, 0, 0⟩, ⟨0x401080, 0x1f00000, 0x46318c631, 0xe00000, 0x462e8c631, 0, 0, 0⟩, ⟨0x1004200, 0x7c0000000, 0x18c6318c6, 0x640000000, 0x64c6318c6, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts265v722v7 : checkFor [992, 32505856, 2164802, 4329604, 17318416] 24141536 17833056 6308480 0x7ffffffff 0 0 7 [] banks265v722v7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes265v722v7 : ((banks265v722v7.sublists.filter (okRoot 0x7ffffffff 0 0 7)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 24141536 17833056 6308480 0x7ffffffff 0 7 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers265v722v7 : SubFor [992, 32505856, 2164802, 4329604, 17318416] 24141536 7 := proveFor layouts265v722v7 ball_nil excludes265v722v7

def banks265v726v6 : List W := [⟨736, 1023, 0xc6318c63, 924, 0xc6318f9c, 0, 0, 0⟩, ⟨23552, 0x1fffc00, 0x108421084, 0x1bdec00, 0x109bdec84, 0, 0, 0⟩, ⟨0x1700000, 0x7fe000000, 0x6318c6318, 0x1ce000000, 0x1cf8c6318, 0, 0, 0⟩, ⟨0x200840, 0xf83e0, 0x210842108, 754400, 0x2108ba2e8, 0, 0, 0⟩, ⟨0x401080, 0x1f00000, 0x46318c631, 0xe00000, 0x462e8c631, 0, 0, 0⟩, ⟨0x1004200, 0x7c0000000, 0x18c6318c6, 0x640000000, 0x64c6318c6, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts265v726v6 : checkFor [992, 31744, 32505856, 2164802, 4329604, 17318416] 24141536 17833056 6308480 0x7ffffffff 0 0 6 [] banks265v726v6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes265v726v6 : ((banks265v726v6.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 24141536 17833056 6308480 0x7ffffffff 0 6 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers265v726v6 : SubFor [992, 31744, 32505856, 2164802, 4329604, 17318416] 24141536 6 := proveFor layouts265v726v6 ball_nil excludes265v726v6

def banks268v242v6 : List W := [⟨736, 0x1fff80, 0x183060c18, 0x19f380, 0x18319f398, 0, 0, 0⟩, ⟨0x1700000, 0x7ffe00000, 0x60c183060, 0x1f3e00000, 0x1f3f83060, 0, 0, 0⟩, ⟨0x100021, 0xfe03f80, 0x10204081, 0xfc03f00, 0x1fc07f01, 0, 0, 0⟩, ⟨0x200042, 0x1fc07f, 0x204081020, 0x17c05f, 0x20417d05f, 0, 0, 0⟩, ⟨0x400084, 0, 0x4a952a54a, 0, 0x4a952a54a, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts268v242v6 : checkFor [992, 32505856, 1082401, 2164802, 4329604] 24118007 17825890 6292117 0x7ffffffff 0 0 6 [] banks268v242v6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes268v242v6 : ((banks268v242v6.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 24118007 17825890 6292117 0x7ffffffff 0 6 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers268v242v6 : SubFor [992, 32505856, 1082401, 2164802, 4329604] 24118007 6 := proveFor layouts268v242v6 ball_nil excludes268v242v6

def banks268v611v7 : List W := [⟨23, 127, 0x70e1c387, 120, 0x70e1c3f8, 0, 0, 0⟩, ⟨736, 0x1fff80, 0x183060c18, 0x19f380, 0x18319f398, 0, 0, 0⟩, ⟨0x100021, 0xfe03f80, 0x10204081, 0xfc03f00, 0x1fc07f01, 0, 0, 0⟩, ⟨0x200042, 0x1fc07f, 0x204081020, 0x17c05f, 0x20417d05f, 0, 0, 0⟩, ⟨0x1000210, 0x7f0000000, 0x142850a14, 0x6b0000000, 0x6b2850a14, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts268v611v7 : checkFor [31, 992, 1082401, 2164802, 17318416] 24118007 17825890 6292117 0x7ffffffff 0 0 7 [] banks268v611v7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes268v611v7 : ((banks268v611v7.sublists.filter (okRoot 0x7ffffffff 0 0 7)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 24118007 17825890 6292117 0x7ffffffff 0 7 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers268v611v7 : SubFor [31, 992, 1082401, 2164802, 17318416] 24118007 7 := proveFor layouts268v611v7 ball_nil excludes268v611v7

def banks268v721v7 : List W := [⟨23, 127, 0x70e1c387, 120, 0x70e1c3f8, 0, 0, 0⟩, ⟨0x1700000, 0x7ffe00000, 0x60c183060, 0x1f3e00000, 0x1f3f83060, 0, 0, 0⟩, ⟨0x200042, 0x1fc07f, 0x204081020, 0x17c05f, 0x20417d05f, 0, 0, 0⟩, ⟨0x400084, 0, 0x4a952a54a, 0, 0x4a952a54a, 0, 0, 0⟩, ⟨0x1000210, 0x7f0000000, 0x142850a14, 0x6b0000000, 0x6b2850a14, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts268v721v7 : checkFor [31, 32505856, 2164802, 4329604, 17318416] 24118007 17825890 6292117 0x7ffffffff 0 0 7 [] banks268v721v7 = true := by decide +kernel

def smallers268v721v7 : List KnownFloor := [⟨19923571, 6, [31, 32505856, 2164802, 17318416]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma residuals268v721v7 : ((banks268v721v7.sublists.filter (okRoot 0x7ffffffff 0 0 7)).filter (survivesFloors smallers268v721v7 24118007 17825890 7)).all (fun l => !noptF 24118007 17825890 6292117 0x7ffffffff 0 7 0 (0 - sumC l) l) = true := by decide +kernel

lemma lowers268v721v7 : SubFor [31, 32505856, 2164802, 4329604, 17318416] 24118007 7 := proveWithKnownFloors layouts268v721v7 ball_nil smallers268v721v7 (ball_cons lowers396v593v6 ball_nil) residuals268v721v7

def banks289v220v7 : List W := [⟨22528, 32736, 0x108421084, 28512, 0x108426f64, 0, 0, 0⟩, ⟨720896, 0x3fff8000, 0, 0x3fff8000, 0x3fff8000, 0, 0, 0⟩, ⟨0x1600000, 0x7c0000000, 0x6318c6318, 0x1c0000000, 0x1f18c6318, 0, 0, 0⟩, ⟨0x210840, 0xf83ff, 0x210842108, 754423, 0x2108ba2f7, 0, 0, 0⟩, ⟨0x421080, 0x1f07c00, 0x46318c631, 0xe03800, 0x462e8ba31, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts289v220v7 : checkFor [31744, 1015808, 32505856, 2164802, 4329604] 23812800 17504320 6308480 0x7ffffffff 0 0 7 [] banks289v220v7 = true := by decide +kernel

def smallers289v220v7 : List KnownFloor := [⟨23091904, 6, [992, 31744, 32505856, 2164802, 4329604]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma residuals289v220v7 : ((banks289v220v7.sublists.filter (okRoot 0x7ffffffff 0 0 7)).filter (survivesFloors smallers289v220v7 23812800 17504320 7)).all (fun l => !noptF 23812800 17504320 6308480 0x7ffffffff 0 7 0 (0 - sumC l) l) = true := by decide +kernel

lemma lowers289v220v7 : SubFor [31744, 1015808, 32505856, 2164802, 4329604] 23812800 7 := proveWithKnownFloors layouts289v220v7 ball_nil smallers289v220v7 (ball_cons lowers297v214v6 ball_nil) residuals289v220v7

def banks296v214v6 : List W := [⟨704, 16256, 0xc183060c, 14720, 0xc183398c, 0, 0, 0⟩, ⟨22528, 0xfffc000, 0x102040810, 0xdfbc000, 0x10dfbc810, 0, 0, 0⟩, ⟨0x1600000, 0x7f0000000, 0x60c183060, 0x1f0000000, 0x1fc183060, 0, 0, 0⟩, ⟨0x200842, 0x1fffff, 0x204081020, 0x17efdf, 0x20417efdf, 0, 0, 0⟩, ⟨0x401084, 0xfe00000, 0x458b162c5, 0x7400000, 0x4575162c5, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts296v214v6 : checkFor [992, 31744, 32505856, 2164802, 4329604] 23091926 16783426 6308500 0x7ffffffff 0 0 6 [] banks296v214v6 = true := by decide +kernel

def smallers296v214v6 : List KnownFloor := [⟨23091904, 6, [992, 31744, 32505856, 2164802, 4329604]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma residuals296v214v6 : ((banks296v214v6.sublists.filter (okRoot 0x7ffffffff 0 0 6)).filter (survivesFloors smallers296v214v6 23091926 16783426 6)).all (fun l => !noptF 23091926 16783426 6308500 0x7ffffffff 0 6 0 (0 - sumC l) l) = true := by decide +kernel

lemma lowers296v214v6 : SubFor [992, 31744, 32505856, 2164802, 4329604] 23091926 6 := proveWithKnownFloors layouts296v214v6 ball_nil smallers296v214v6 (ball_cons lowers297v214v6 ball_nil) residuals296v214v6

def banks328v182v6 : List W := [⟨672, 127, 0x183060c18, 103, 0x183060c67, 0, 0, 0⟩, ⟨21504, 0x1fff80, 0x204081020, 0x17ef80, 0x20417efa0, 0, 0, 0⟩, ⟨0x1500000, 0x7ffe00000, 0x408102040, 0x3f7e00000, 0x3f7f02040, 0, 0, 0⟩, ⟨0x100421, 0xfe03fff, 0x10204081, 0xfc03f7e, 0x1fc07f7e, 0, 0, 0⟩, ⟨0x401084, 0x1fc000, 0x4a952a54a, 868352, 0x4a94d654a, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts328v182v6 : checkFor [992, 31744, 32505856, 1082401, 4329604] 22042293 17830944 4211349 0x7ffffffff 0 0 6 [] banks328v182v6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes328v182v6 : ((banks328v182v6.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 22042293 17830944 4211349 0x7ffffffff 0 6 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers328v182v6 : SubFor [992, 31744, 32505856, 1082401, 4329604] 22042293 6 := proveFor layouts328v182v6 ball_nil excludes328v182v6

def banks37v856v7 : List W := [⟨983040, 0x1fffc00, 0x108421084, 0x1bdec00, 0x109bdec84, 0, 0, 0⟩, ⟨0x1e00000, 0x7fe000000, 0x6318c6318, 0x1ce000000, 0x1cf8c6318, 0, 0, 0⟩, ⟨0x210040, 31775, 0x210842108, 23575, 0x210845d17, 0, 0, 0⟩, ⟨0x840100, 0x3e0003e0, 0x108421084, 0x36000360, 0x136421364, 0, 0, 0⟩, ⟨0x1080200, 0x7c1f00000, 0x84210842, 0x741d00000, 0x745d10842, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts37v856v7 : checkFor [1015808, 32505856, 2164802, 8659208, 17318416] 32441280 25887040 6554240 0x7ffffffff 0 0 7 [] banks37v856v7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes37v856v7 : ((banks37v856v7.sublists.filter (okRoot 0x7ffffffff 0 0 7)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 32441280 25887040 6554240 0x7ffffffff 0 7 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers37v856v7 : SubFor [1015808, 32505856, 2164802, 8659208, 17318416] 32441280 7 := proveFor layouts37v856v7 ball_nil excludes37v856v7

def banks386v125v6 : List W := [⟨19, 15, 0x33333333, 12, 0x3333333c, 0, 0, 0⟩, ⟨19456, 4080, 0x44444444, 2992, 0x44444bb4, 0, 0, 0⟩, ⟨622592, 0xfff000, 0, 0xfff000, 0xfff000, 0, 0, 0⟩, ⟨0x1300000, 0xff000000, 0x88888888, 0x77000000, 0x77888888, 0, 0, 0⟩, ⟨0x108401, 0xf00f0f0, 0x11111111, 0xe00e0e0, 0x1e11e1e1, 0, 0, 0⟩, ⟨0x210802, 986895, 0x88888888, 460551, 0x88878787, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts386v125v6 : checkFor [31, 31744, 1015808, 32505856, 1082401, 2164802] 20565011 18451458 2113553 0xffffffff 0 0 6 [] banks386v125v6 = true := by decide +kernel

def smallers386v125v6 : List KnownFloor := [⟨19942419, 5, [31, 31744, 32505856, 1082401, 2164802]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma residuals386v125v6 : ((banks386v125v6.sublists.filter (okRoot 0xffffffff 0 0 6)).filter (survivesFloors smallers386v125v6 20565011 18451458 6)).all (fun l => !noptF 20565011 18451458 2113553 0xffffffff 0 6 0 (0 - sumC l) l) = true := by decide +kernel

lemma lowers386v125v6 : SubFor [31, 31744, 1015808, 32505856, 1082401, 2164802] 20565011 6 := proveWithKnownFloors layouts386v125v6 ball_nil smallers386v125v6 (ball_cons lowers394v117v5 ball_nil) residuals386v125v6

def banks386v573v7 : List W := [⟨19, 15, 0x33333333, 12, 0x3333333c, 0, 0, 0⟩, ⟨19456, 4080, 0x44444444, 2992, 0x44444bb4, 0, 0, 0⟩, ⟨622592, 0xfff000, 0, 0xfff000, 0xfff000, 0, 0, 0⟩, ⟨0x1300000, 0xff000000, 0x88888888, 0x77000000, 0x77888888, 0, 0, 0⟩, ⟨0x108401, 0xf00f0f0, 0x11111111, 0xe00e0e0, 0x1e11e1e1, 0, 0, 0⟩, ⟨0x1084010, 0xf0f00000, 0x66666666, 0x90900000, 0x96966666, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts386v573v7 : checkFor [31, 31744, 1015808, 32505856, 1082401, 17318416] 20565011 18451458 2113553 0xffffffff 0 0 7 [] banks386v573v7 = true := by decide +kernel

def smallers386v573v7 : List KnownFloor := [⟨19942419, 6, [31, 31744, 1082401, 2164802, 17318416]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma residuals386v573v7 : ((banks386v573v7.sublists.filter (okRoot 0xffffffff 0 0 7)).filter (survivesFloors smallers386v573v7 20565011 18451458 7)).all (fun l => !noptF 20565011 18451458 2113553 0xffffffff 0 7 0 (0 - sumC l) l) = true := by decide +kernel

lemma lowers386v573v7 : SubFor [31, 31744, 1015808, 32505856, 1082401, 17318416] 20565011 7 := proveWithKnownFloors layouts386v573v7 ball_nil smallers386v573v7 (ball_cons lowers394v613v6 ball_nil) residuals386v573v7

def banks388v571v7 : List W := [⟨19, 15, 0x33333333, 12, 0x3333333c, 0, 0, 0⟩, ⟨608, 4080, 0x44444444, 2992, 0x44444bb4, 0, 0, 0⟩, ⟨622592, 0xfff000, 0, 0xfff000, 0xfff000, 0, 0, 0⟩, ⟨0x1300000, 0xff000000, 0x88888888, 0x77000000, 0x77888888, 0, 0, 0⟩, ⟨0x108021, 0xf00f0f0, 0x11111111, 0xe00e0e0, 0x1e11e1e1, 0, 0, 0⟩, ⟨0x1080210, 0xf0f00000, 0x66666666, 0x90900000, 0x96966666, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts388v571v7 : checkFor [31, 992, 1015808, 32505856, 1082401, 17318416] 20546163 18448482 2097681 0xffffffff 0 0 7 [] banks388v571v7 = true := by decide +kernel

def smallers388v571v7 : List KnownFloor := [⟨19923571, 6, [31, 992, 1082401, 2164802, 17318416]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma residuals388v571v7 : ((banks388v571v7.sublists.filter (okRoot 0xffffffff 0 0 7)).filter (survivesFloors smallers388v571v7 20546163 18448482 7)).all (fun l => !noptF 20546163 18448482 2097681 0xffffffff 0 7 0 (0 - sumC l) l) = true := by decide +kernel

lemma lowers388v571v7 : SubFor [31, 992, 1015808, 32505856, 1082401, 17318416] 20546163 7 := proveWithKnownFloors layouts388v571v7 ball_nil smallers388v571v7 (ball_cons lowers396v611v6 ball_nil) residuals388v571v7

def banks38v857v7 : List W := [⟨30, 1023, 0xc6318c63, 924, 0xc6318f9c, 0, 0, 0⟩, ⟨983040, 0x1fffc00, 0x108421084, 0x1bdec00, 0x109bdec84, 0, 0, 0⟩, ⟨0x1e00000, 0x7fe000000, 0x6318c6318, 0x1ce000000, 0x1cf8c6318, 0, 0, 0⟩, ⟨0x210002, 31775, 0x210842108, 23575, 0x210845d17, 0, 0, 0⟩, ⟨0x840008, 0x3e0003e0, 0x108421084, 0x36000360, 0x136421364, 0, 0, 0⟩, ⟨0x1080010, 0x7c1f00000, 0x84210842, 0x741d00000, 0x745d10842, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts38v857v7 : checkFor [31, 1015808, 32505856, 2164802, 8659208, 17318416] 32440350 25886730 6553620 0x7ffffffff 0 0 7 [] banks38v857v7 = true := by decide +kernel

def smallers38v857v7 : List KnownFloor := [⟨30277660, 6, [31, 32505856, 4329604, 8659208, 17318416]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma residuals38v857v7 : ((banks38v857v7.sublists.filter (okRoot 0x7ffffffff 0 0 7)).filter (survivesFloors smallers38v857v7 32440350 25886730 7)).all (fun l => !noptF 32440350 25886730 6553620 0x7ffffffff 0 7 0 (0 - sumC l) l) = true := by decide +kernel

lemma lowers38v857v7 : SubFor [31, 1015808, 32505856, 2164802, 8659208, 17318416] 32440350 7 := proveWithKnownFloors layouts38v857v7 ball_nil smallers38v857v7 (ball_cons lowers102v913v6 ball_nil) residuals38v857v7

def banks392v118v6 : List W := [⟨608, 32736, 0x108421084, 28512, 0x108426f64, 0, 0, 0⟩, ⟨19456, 0x1ff8000, 0x210842108, 0x17b8000, 0x2117ba108, 0, 0, 0⟩, ⟨0x1300000, 0x7fe000000, 0x421084210, 0x3de000000, 0x3df084210, 0, 0, 0⟩, ⟨0x100421, 0x3e0f83e0, 0x42108421, 0x3c0f03c0, 0x7c1f07c1, 0, 0, 0⟩, ⟨0x200842, 0x1f07c1f, 0x421084210, 0xf03c0f, 0x420f83e0f, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts392v118v6 : checkFor [992, 31744, 32505856, 1082401, 2164802] 19943027 17828962 2114065 0x7ffffffff 0 0 6 [] banks392v118v6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes392v118v6 : ((banks392v118v6.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 19943027 17828962 2114065 0x7ffffffff 0 6 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers392v118v6 : SubFor [992, 31744, 32505856, 1082401, 2164802] 19943027 6 := proveFor layouts392v118v6 ball_nil excludes392v118v6

def banks49v462v6 : List W := [⟨960, 255, 0x33333333, 204, 0x333333cc, 0, 0, 0⟩, ⟨30720, 0xfff00, 0x44444444, 768768, 0x444bbb44, 0, 0, 0⟩, ⟨983040, 0xfff00000, 0x88888888, 0x77700000, 0x77788888, 0, 0, 0⟩, ⟨67648, 0xf00f0f, 0, 0xf00f0f, 0xf00f0f, 0, 0, 0⟩, ⟨135296, 0xf00f000, 0x11111111, 0xe00e000, 0x1e11e111, 0, 0, 0⟩, ⟨270592, 983280, 0x88888888, 458864, 0x88878878, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts49v462v6 : checkFor [992, 31744, 1015808, 2164802, 4329604, 8659208] 1014720 735552 279168 0xffffffff 0 0 6 [] banks49v462v6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes49v462v6 : ((banks49v462v6.sublists.filter (okRoot 0xffffffff 0 0 6)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 1014720 735552 279168 0xffffffff 0 6 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers49v462v6 : SubFor [992, 31744, 1015808, 2164802, 4329604, 8659208] 1014720 6 := proveFor layouts49v462v6 ball_nil excludes49v462v6

def banks517v474v6 : List W := [⟨480, 4095, 0x11111111, 3822, 0x11111eee, 0, 0, 0⟩, ⟨491520, 0xfff000, 0x22222222, 0xddd000, 0x22ddd222, 0, 0, 0⟩, ⟨0xf00000, 0xff000000, 0xcccccccc, 0x33000000, 0x33cccccc, 0, 0, 0⟩, ⟨0x210040, 983280, 0x44444444, 721072, 0x444b44b4, 0, 0, 0⟩, ⟨0x420080, 0xf00000, 0x99999999, 0x600000, 0x99699999, 0, 0, 0⟩, ⟨0x840100, 0xf0000f00, 0x22222222, 0xd0000d00, 0xd2222d22, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts517v474v6 : checkFor [992, 1015808, 32505856, 2164802, 4329604, 8659208] 16220640 9666912 6553728 0xffffffff 0 0 6 [] banks517v474v6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes517v474v6 : ((banks517v474v6.sublists.filter (okRoot 0xffffffff 0 0 6)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 16220640 9666912 6553728 0xffffffff 0 6 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers517v474v6 : SubFor [992, 1015808, 32505856, 2164802, 4329604, 8659208] 16220640 6 := proveFor layouts517v474v6 ball_nil excludes517v474v6

def banks518v377v7 : List W := [⟨15, 1023, 0xc6318c63, 924, 0xc6318f9c, 0, 0, 0⟩, ⟨491520, 0x1fffc00, 0x108421084, 0x1bdec00, 0x109bdec84, 0, 0, 0⟩, ⟨0xf00000, 0x7fe000000, 0x6318c6318, 0x1ce000000, 0x1cf8c6318, 0, 0, 0⟩, ⟨0x108001, 0x3e007c00, 0x42108421, 0x3c007800, 0x7c10f821, 0, 0, 0⟩, ⟨0x210002, 0xf801f, 0x210842108, 753687, 0x2108ba117, 0, 0, 0⟩, ⟨0x840008, 0x7c00003e0, 0x108421084, 0x6c0000360, 0x6c8421364, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts518v377v7 : checkFor [31, 1015808, 32505856, 1082401, 2164802, 8659208] 16220175 9666570 6553605 0x7ffffffff 0 0 7 [] banks518v377v7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes518v377v7 : ((banks518v377v7.sublists.filter (okRoot 0x7ffffffff 0 0 7)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 16220175 9666570 6553605 0x7ffffffff 0 7 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers518v377v7 : SubFor [31, 1015808, 32505856, 1082401, 2164802, 8659208] 16220175 7 := proveFor layouts518v377v7 ball_nil excludes518v377v7

def banks67v444v6 : List W := [⟨29696, 511, 0x1249249, 438, 0x12493b6, 0, 0, 0⟩, ⟨950272, 261632, 0x2492492, 186880, 0x24ada92, 0, 0, 0⟩, ⟨0x1d00000, 0x7fc0000, 0x4924924, 0x36c0000, 0x36e4924, 0, 0, 0⟩, ⟨0x108400, 0x1c0e07, 0, 0x1c0e07, 0x1c0e07, 0, 0, 0⟩, ⟨0x421000, 28728, 0x4924924, 12312, 0x492391c, 0, 0, 0⟩, ⟨0x842000, 0xe001c0, 0x2492492, 0xa00140, 0x2a92552, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts67v444v6 : checkFor [31744, 1015808, 32505856, 1082401, 4329604, 8659208] 31388672 26915840 4472832 0x7ffffff 0 0 6 [] banks67v444v6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes67v444v6 : ((banks67v444v6.sublists.filter (okRoot 0x7ffffff 0 0 6)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 31388672 26915840 4472832 0x7ffffff 0 6 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers67v444v6 : SubFor [31744, 1015808, 32505856, 1082401, 4329604, 8659208] 31388672 6 := proveFor layouts67v444v6 ball_nil excludes67v444v6

def banks69v922v6 : List W := [⟨928, 255, 0x33333333, 204, 0x333333cc, 0, 0, 0⟩, ⟨950272, 0xfff00, 0x44444444, 768768, 0x444bbb44, 0, 0, 0⟩, ⟨0x1d00000, 0xfff00000, 0x88888888, 0x77700000, 0x77788888, 0, 0, 0⟩, ⟨0x420080, 61440, 0x99999999, 24576, 0x99996999, 0, 0, 0⟩, ⟨0x840100, 0xf0000f0, 0x44444444, 0xb0000b0, 0x4b4444b4, 0, 0, 0⟩, ⟨0x1080200, 0xf00f0000, 0x22222222, 0xd00d0000, 0xd22d2222, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts69v922v6 : checkFor [992, 1015808, 32505856, 4329604, 8659208, 17318416] 31359904 26902816 4457088 0xffffffff 0 0 6 [] banks69v922v6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes69v922v6 : ((banks69v922v6.sublists.filter (okRoot 0xffffffff 0 0 6)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 31359904 26902816 4457088 0xffffffff 0 6 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers69v922v6 : SubFor [992, 1015808, 32505856, 4329604, 8659208, 17318416] 31359904 6 := proveFor layouts69v922v6 ball_nil excludes69v922v6

def banks776v211v7 : List W := [⟨7, 31, 0xc6318c63, 28, 0xc6318c7c, 0, 0, 0⟩, ⟨224, 32736, 0x108421084, 28512, 0x108426f64, 0, 0, 0⟩, ⟨0x700000, 0x7c0000000, 0x6318c6318, 0x1c0000000, 0x1f18c6318, 0, 0, 0⟩, ⟨0x200842, 0x1f07c1f, 0x210842108, 0x1705c17, 0x211745d17, 0, 0, 0⟩, ⟨0x401084, 0x3e000000, 0x5ad6b5ad6, 0x12000000, 0x5936b5ad6, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts776v211v7 : checkFor [31, 992, 32505856, 2164802, 4329604] 7347431 1055842 6291589 0x7ffffffff 0 0 7 [] banks776v211v7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes776v211v7 : ((banks776v211v7.sublists.filter (okRoot 0x7ffffffff 0 0 7)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 7347431 1055842 6291589 0x7ffffffff 0 7 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers776v211v7 : SubFor [31, 992, 32505856, 2164802, 4329604] 7347431 7 := proveFor layouts776v211v7 ball_nil excludes776v211v7

def banks81v910v6 : List W := [⟨928, 255, 0x33333333, 204, 0x333333cc, 0, 0, 0⟩, ⟨29696, 0xfff00, 0x44444444, 768768, 0x444bbb44, 0, 0, 0⟩, ⟨950272, 0xfff00000, 0x88888888, 0x77700000, 0x77788888, 0, 0, 0⟩, ⟨135296, 0xf00f000, 0x11111111, 0xe00e000, 0x1e11e111, 0, 0, 0⟩, ⟨270592, 983280, 0x88888888, 458864, 0x88878878, 0, 0, 0⟩, ⟨541184, 0xf0000000, 0x66666666, 0x90000000, 0x96666666, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts81v910v6 : checkFor [992, 31744, 1015808, 4329604, 8659208, 17318416] 980896 701728 279168 0xffffffff 0 0 6 [] banks81v910v6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes81v910v6 : ((banks81v910v6.sublists.filter (okRoot 0xffffffff 0 0 6)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 980896 701728 279168 0xffffffff 0 6 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers81v910v6 : SubFor [992, 31744, 1015808, 4329604, 8659208, 17318416] 980896 6 := proveFor layouts81v910v6 ball_nil excludes81v910v6

def banks97v796v7 : List W := [⟨28672, 32736, 0x108421084, 28512, 0x108426f64, 0, 0, 0⟩, ⟨917504, 0x1ff8000, 0x210842108, 0x17b8000, 0x2117ba108, 0, 0, 0⟩, ⟨0x1c00000, 0x7fe000000, 0x421084210, 0x3de000000, 0x3df084210, 0, 0, 0⟩, ⟨0x842100, 0x3e007c1f, 0x210842108, 0x2e005c17, 0x22e845d17, 0, 0, 0⟩, ⟨0x1084200, 0x7c1f00000, 0x18c6318c6, 0x641900000, 0x64d9318c6, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts97v796v7 : checkFor [31744, 1015808, 32505856, 8659208, 17318416] 30307200 25833728 4473472 0x7ffffffff 0 0 7 [] banks97v796v7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes97v796v7 : ((banks97v796v7.sublists.filter (okRoot 0x7ffffffff 0 0 7)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 30307200 25833728 4473472 0x7ffffffff 0 7 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers97v796v7 : SubFor [31744, 1015808, 32505856, 8659208, 17318416] 30307200 7 := proveFor layouts97v796v7 ball_nil excludes97v796v7

def banks98v796v7 : List W := [⟨28672, 32736, 0x108421084, 28512, 0x108426f64, 0, 0, 0⟩, ⟨917504, 0x1ff8000, 0x210842108, 0x17b8000, 0x2117ba108, 0, 0, 0⟩, ⟨0x1c00000, 0x7fe000000, 0x421084210, 0x3de000000, 0x3df084210, 0, 0, 0⟩, ⟨0x842008, 0x3e007c1f, 0x210842108, 0x2e005c17, 0x22e845d17, 0, 0, 0⟩, ⟨0x1084010, 0x7c1f00000, 0x18c6318c6, 0x641900000, 0x64d9318c6, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts98v796v7 : checkFor [31744, 1015808, 32505856, 8659208, 17318416] 30306332 25833480 4472852 0x7ffffffff 0 0 7 [] banks98v796v7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes98v796v7 : ((banks98v796v7.sublists.filter (okRoot 0x7ffffffff 0 0 7)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 30306332 25833480 4472852 0x7ffffffff 0 7 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers98v796v7 : SubFor [31744, 1015808, 32505856, 8659208, 17318416] 30306332 7 := proveFor layouts98v796v7 ball_nil excludes98v796v7

def banks6v889v8 : List W := [⟨31, 4095, 0x71c71c71c71c7, 3640, 0x71c71c71c7e38, 0, 0, 0⟩, ⟨0xf8000, 0xffffff000, 0x8208208208208, 0xdf7df7000, 0x8208df7df7208, 0, 0, 0⟩, ⟨0x1f00000, 0x3ffff000000000, 0x30c30c30c30c30, 0xf3cf000000000, 0xf3cfc30c30c30, 0, 0, 0⟩, ⟨0x108001, 0x3f00003f000, 0x1041041041041, 0x3e00003e000, 0x107e04107e041, 0, 0, 0⟩, ⟨0x210002, 0xfc003f, 0x10410410410410, 0xbc002f, 0x10410410bd042f, 0, 0, 0⟩, ⟨0x840008, 0xfc0000000fc0, 0x8208208208208, 0xdc0000000dc0, 0x8dc8208208dc8, 0, 0, 0⟩, ⟨0x1080010, 0x3f000fc0000000, 0x4104104104104, 0x3b000ec0000000, 0x3b104ec4104104, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts6v889v8 : checkFor [31, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416] 33521695 26968074 6553621 0x3fffffffffffff 0 0 8 [] banks6v889v8 = true := by decide +kernel

def smallers6v889v8 : List KnownFloor := [⟨32440350, 7, [31, 1015808, 32505856, 2164802, 8659208, 17318416]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma residuals6v889v8 : ((banks6v889v8.sublists.filter (okRoot 0x3fffffffffffff 0 0 8)).filter (survivesFloors smallers6v889v8 33521695 26968074 8)).all (fun l => !noptF 33521695 26968074 6553621 0x3fffffffffffff 0 8 0 (0 - sumC l) l) = true := by decide +kernel

lemma lowers6v889v8 : SubFor [31, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416] 33521695 8 := proveWithKnownFloors layouts6v889v8 ball_nil smallers6v889v8 (ball_cons lowers38v857v7 ball_nil) residuals6v889v8

def banks96v413v7 : List W := [⟨28, 127, 0x60c183060c183, 124, 0x60c183060c1fc, 0, 0, 0⟩, ⟨28672, 0xfffc000, 0x20408102040810, 0xdfbc000, 0x2040810dfbc810, 0, 0, 0⟩, ⟨917504, 0x3fff0000000, 0x40810204081020, 0x2fdf0000000, 0x4082fdf4081020, 0, 0, 0⟩, ⟨0x1c00000, 0xfffc0000000000, 0x81020408102040, 0x7efc0000000000, 0x7efe0408102040, 0, 0, 0⟩, ⟨0x421084, 0x7f01fc000, 0x8b162c58b162c5, 0x3a00e8000, 0x8b162ba8aea2c5, 0, 0, 0⟩, ⟨0x842108, 0x1fc000fe03fff, 0x40810204081020, 0x17c000be02fdf, 0x417d020be82fdf, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts96v413v7 : checkFor [31, 31744, 1015808, 32505856, 4329604, 8659208] 30307228 25833736 4473492 0xffffffffffffff 0 0 7 [] banks96v413v7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes96v413v7 : ((banks96v413v7.sublists.filter (okRoot 0xffffffffffffff 0 0 7)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 30307228 25833736 4473492 0xffffffffffffff 0 7 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers96v413v7 : SubFor [31, 31744, 1015808, 32505856, 4329604, 8659208] 30307228 7 := proveFor layouts96v413v7 ball_nil excludes96v413v7

def bankr510 : List W := [⟨736, 0xffff00, 0x1818181818181818, 0xe7e700, 0x1818181818e7e718, 0x40000040000, 0, 0x40000040000⟩, ⟨23552, 0xffffff000000, 0x2020202020202020, 0xdfdfdf000000, 0x2020dfdfdf202020, 0x41000040001, 0, 0x41000040001⟩, ⟨0x1700000, 0xffff000000000000, 0xc0c0c0c0c0c0c0c0, 0x3f3f000000000000, 0x3f3fc0c0c0c0c0c0, 0, 0, 0⟩, ⟨0x100421, 0xff0000ff00ff00, 0x101010101010101, 0xfe0000fe00fe00, 0x1fe0101fe01fe01, 0x40000041040, 0, 0x40000041040⟩, ⟨0x200842, 0xff00ff00ff, 0x4040404040404040, 0xbf00bf00bf, 0x404040bf40bf40bf, 0x1000000, 0, 0x1000000⟩, ⟨0x401084, 0xff0000000000, 0x8a8a8a8a8a8a8a8a, 0x750000000000, 0x8a8a758a8a8a8a8a, 0x41040000000, 0, 0x41040000000⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr510 : checkFor [992, 31744, 32505856, 1082401, 2164802, 4329604] 24141559 17833058 6308501 0xffffffffffffffff 0x820820820820 0x9638a29228a2 9 [(24118007, 7), (23091926, 7), (23091904, 7), (23068694, 5), (22042293, 7), (19943027, 7), (19923571, 6), (18874386, 4)] bankr510 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluder510 : ((bankr510.sublists.filter (okRoot 0xffffffffffffffff 0x820820820820 0x9638a29228a2 9)).map (fun l => (⟨0, Nat.sub 0x9638a29228a2 (sumC l), l⟩ : St))).all (fun s : St => !noptF 24141559 17833058 6308501 0xffffffffffffffff 0x820820820820 9 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowerr510 : SubFor [992, 31744, 32505856, 1082401, 2164802, 4329604] 24141559 9 := proveFor layoutr510 (ball_cons (subForOf (t := [992, 32505856, 1082401, 2164802, 4329604]) (by decide +kernel) lowers268v242v6) (ball_cons (subForOf (t := [992, 31744, 32505856, 2164802, 4329604]) (by decide +kernel) lowers296v214v6) (ball_cons (subForOf (t := [992, 31744, 32505856, 2164802, 4329604]) (by decide +kernel) lowers297v214v6) (ball_cons (subForOf (t := [31, 32505856, 2164802, 4329604]) (by decide +kernel) lowers302v209v4) (ball_cons (subForOf (t := [992, 31744, 32505856, 1082401, 4329604]) (by decide +kernel) lowers328v182v6) (ball_cons (subForOf (t := [992, 31744, 32505856, 1082401, 2164802]) (by decide +kernel) lowers392v118v6) (ball_cons (subForOf (t := [992, 32505856, 1082401, 2164802]) (by decide +kernel) lowers396v114v5) (ball_cons (subForOf (t := [32505856, 2164802]) (by decide +kernel) lowers430v80v3) ball_nil)))))))) excluder510

def bankr879 : List W := [⟨23, 255, 0x707070707070707, 248, 0x7070707070707f8, 64, 0, 64⟩, ⟨736, 0xffff00, 0x1818181818181818, 0xe7e700, 0x1818181818e7e718, 4096, 0, 4096⟩, ⟨23552, 0xffffff000000, 0x2020202020202020, 0xdfdfdf000000, 0x2020dfdfdf202020, 1, 0, 1⟩, ⟨0x100421, 0xff0000ff00ff00, 0x101010101010101, 0xfe0000fe00fe00, 0x1fe0101fe01fe01, 4160, 0, 4160⟩, ⟨0x200842, 0xff00ff00ff, 0x4040404040404040, 0xbf00bf00bf, 0x404040bf40bf40bf, 0, 0, 0⟩, ⟨0x1004210, 0xff00000000000000, 0x3434343434343434, 0xcb00000000000000, 0xcb34343434343434, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr879 : checkFor [31, 992, 31744, 1082401, 2164802, 17318416] 24141559 17833058 6308501 0xffffffffffffffff 133152 141473 9 [(24118007, 8), (23091904, 7), (23091222, 7)] bankr879 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluder879 : ((bankr879.sublists.filter (okRoot 0xffffffffffffffff 133152 141473 9)).map (fun l => (⟨0, Nat.sub 141473 (sumC l), l⟩ : St))).all (fun s : St => !noptF 24141559 17833058 6308501 0xffffffffffffffff 133152 9 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowerr879 : SubFor [31, 992, 31744, 1082401, 2164802, 17318416] 24141559 9 := proveFor layoutr879 (ball_cons (subForOf (t := [31, 992, 1082401, 2164802, 17318416]) (by decide +kernel) lowers268v611v7) (ball_cons (subForOf (t := [992, 31744, 2164802, 4329604, 17318416]) (by decide +kernel) lowers297v710v6) (ball_cons (subForOf (t := [31, 31744, 2164802, 4329604, 17318416]) (by decide +kernel) lowers298v709v6) ball_nil))) excluder879

def bankr893 : List W := [⟨30720, 0x3ffff000, 0x104104104104104, 0x3befb000, 0x10410413befb104, 1, 0, 1⟩, ⟨983040, 0xffffc0000000, 0x208208208208208, 0xdf7dc0000000, 0x208df7dc8208208, 0, 0, 0⟩, ⟨0x1e00000, 0xfff000000000000, 0xc30c30c30c30c30, 0x3cf000000000000, 0x3cfc30c30c30c30, 0, 0, 0⟩, ⟨0x210840, 0xfc003f03f, 0x410410410410410, 0xbc002f02f, 0x410410bd042f42f, 64, 0, 64⟩, ⟨0x842100, 0x3f00003f000fc0, 0x208208208208208, 0x37000037000dc0, 0x237208237208dc8, 0, 0, 0⟩, ⟨0x1084200, 0xfc0fc0000000000, 0x186186186186186, 0xe40e40000000000, 0xe46e46186186186, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr893 : checkFor [31744, 1015808, 32505856, 2164802, 8659208, 17318416] 32472000 25901376 6570624 0xfffffffffffffff 2080 2145 9 [(32441280, 8), (30307200, 8)] bankr893 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluder893 : ((bankr893.sublists.filter (okRoot 0xfffffffffffffff 2080 2145 9)).map (fun l => (⟨0, Nat.sub 2145 (sumC l), l⟩ : St))).all (fun s : St => !noptF 32472000 25901376 6570624 0xfffffffffffffff 2080 9 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowerr893 : SubFor [31744, 1015808, 32505856, 2164802, 8659208, 17318416] 32472000 9 := proveFor layoutr893 (ball_cons (subForOf (t := [1015808, 32505856, 2164802, 8659208, 17318416]) (by decide +kernel) lowers37v856v7) (ball_cons (subForOf (t := [31744, 1015808, 32505856, 8659208, 17318416]) (by decide +kernel) lowers97v796v7) ball_nil)) excluder893

def bankr894 : List W := [⟨30720, 0x3ffff000, 0x104104104104104, 0x3befb000, 0x10410413befb104, 1, 0, 1⟩, ⟨983040, 0xffffc0000000, 0x208208208208208, 0xdf7dc0000000, 0x208df7dc8208208, 0, 0, 0⟩, ⟨0x1e00000, 0xfff000000000000, 0xc30c30c30c30c30, 0x3cf000000000000, 0x3cfc30c30c30c30, 0, 0, 0⟩, ⟨0x210802, 0xfc003f03f, 0x410410410410410, 0xbc002f02f, 0x410410bd042f42f, 64, 0, 64⟩, ⟨0x842008, 0x3f00003f000fc0, 0x208208208208208, 0x37000037000dc0, 0x237208237208dc8, 0, 0, 0⟩, ⟨0x1084010, 0xfc0fc0000000000, 0x186186186186186, 0xe40e40000000000, 0xe46e46186186186, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr894 : checkFor [31744, 1015808, 32505856, 2164802, 8659208, 17318416] 32471070 25901066 6570004 0xfffffffffffffff 2080 2145 9 [(32440350, 8), (30306332, 8)] bankr894 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluder894 : ((bankr894.sublists.filter (okRoot 0xfffffffffffffff 2080 2145 9)).map (fun l => (⟨0, Nat.sub 2145 (sumC l), l⟩ : St))).all (fun s : St => !noptF 32471070 25901066 6570004 0xfffffffffffffff 2080 9 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowerr894 : SubFor [31744, 1015808, 32505856, 2164802, 8659208, 17318416] 32471070 9 := proveFor layoutr894 (ball_cons (subForOf (t := [31, 1015808, 32505856, 2164802, 8659208, 17318416]) (by decide +kernel) lowers38v857v7) (ball_cons (subForOf (t := [31744, 1015808, 32505856, 8659208, 17318416]) (by decide +kernel) lowers98v796v7) ball_nil)) excluder894

def bankr987 : List W := [⟨23, 255, 0x707070707070707, 248, 0x7070707070707f8, 1, 0, 1⟩, ⟨736, 0xffff00, 0x1818181818181818, 0xe7e700, 0x1818181818e7e718, 64, 0, 64⟩, ⟨0x1700000, 0xffff000000000000, 0xc0c0c0c0c0c0c0c0, 0x3f3f000000000000, 0x3f3fc0c0c0c0c0c0, 0, 0, 0⟩, ⟨0x200842, 0xff00ff00ff, 0x4040404040404040, 0xbf00bf00bf, 0x404040bf40bf40bf, 0, 0, 0⟩, ⟨0x401084, 0xff0000000000, 0x8a8a8a8a8a8a8a8a, 0x750000000000, 0x8a8a758a8a8a8a8a, 64, 0, 64⟩, ⟨0x1004210, 0xff00000000000000, 0x3434343434343434, 0xcb00000000000000, 0xcb34343434343434, 4096, 0, 4096⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr987 : checkFor [31, 992, 32505856, 2164802, 4329604, 17318416] 24141559 17833058 6308501 0xffffffffffffffff 133152 137377 9 [(24141536, 8), (19942419, 7), (7347431, 8)] bankr987 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluder987 : ((bankr987.sublists.filter (okRoot 0xffffffffffffffff 133152 137377 9)).map (fun l => (⟨0, Nat.sub 137377 (sumC l), l⟩ : St))).all (fun s : St => !noptF 24141559 17833058 6308501 0xffffffffffffffff 133152 9 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowerr987 : SubFor [31, 992, 32505856, 2164802, 4329604, 17318416] 24141559 9 := proveFor layoutr987 (ball_cons (subForOf (t := [992, 32505856, 2164802, 4329604, 17318416]) (by decide +kernel) lowers265v722v7) (ball_cons (subForOf (t := [31, 32505856, 2164802, 17318416]) (by decide +kernel) lowers394v593v6) (ball_cons (subForOf (t := [31, 992, 32505856, 2164802, 4329604]) (by decide +kernel) lowers776v211v7) ball_nil))) excluder987

def banks130v889v8 : List W := [⟨27, 1023, 0xc6318c6318c63, 924, 0xc6318c6318f9c, 0, 0, 0⟩, ⟨884736, 0xfffe000000, 0x21084210842108, 0xbdee000000, 0x2108bdee842108, 0, 0, 0⟩, ⟨0x1b00000, 0x7fff0000000000, 0x42108421084210, 0x3def0000000000, 0x3def8421084210, 0, 0, 0⟩, ⟨0x108401, 0x1f003e007c00, 0x4210842108421, 0x1e003c007800, 0x43e087c10f821, 0, 0, 0⟩, ⟨0x210802, 0x7c00f801f, 0x42108421084210, 0x3c007800f, 0x421083e107c20f, 0, 0, 0⟩, ⟨0x842008, 0x3e00001f003e0, 0x21084210842108, 0x2e000017002e0, 0x22e842117422e8, 0, 0, 0⟩, ⟨0x1084010, 0x7c00f800000000, 0x18c6318c6318c6, 0x6400c800000000, 0x64c6c98c6318c6, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts130v889v8 : checkFor [31, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416] 29223963 26848266 2375697 0x7fffffffffffff 0 0 8 [] banks130v889v8 = true := by decide +kernel

def smallers130v889v8 : List KnownFloor := [⟨19942419, 6, [31, 32505856, 2164802, 17318416]⟩, ⟨28339227, 7, [31, 31744, 32505856, 1082401, 8659208, 17318416]⟩, ⟨28141568, 7, [1015808, 32505856, 2164802, 17318416]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma residuals130v889v8 : ((banks130v889v8.sublists.filter (okRoot 0x7fffffffffffff 0 0 8)).filter (survivesFloors smallers130v889v8 29223963 26848266 8)).all (fun l => !noptF 29223963 26848266 2375697 0x7fffffffffffff 0 8 0 (0 - sumC l) l) = true := by decide +kernel

lemma lowers130v889v8 : SubFor [31, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416] 29223963 8 := proveWithKnownFloors layouts130v889v8 ball_nil smallers130v889v8 (ball_cons lowers394v593v6 (ball_cons lowers138v821v7 (ball_cons lowerr763 ball_nil))) residuals130v889v8

def banks132v859v8 : List W := [⟨27, 1023, 0xc6318c6318c63, 924, 0xc6318c6318f9c, 0, 0, 0⟩, ⟨864, 0x1fffc00, 0x10842108421084, 0x1bdec00, 0x10842109bdec84, 0, 0, 0⟩, ⟨884736, 0xfffe000000, 0x21084210842108, 0xbdee000000, 0x2108bdee842108, 0, 0, 0⟩, ⟨0x1b00000, 0x7fff0000000000, 0x42108421084210, 0x3def0000000000, 0x3def8421084210, 0, 0, 0⟩, ⟨0x210042, 0x7c00f801f, 0x42108421084210, 0x3c007800f, 0x421083e107c20f, 0, 0, 0⟩, ⟨0x840108, 0x3e00001f003e0, 0x21084210842108, 0x2e000017002e0, 0x22e842117422e8, 0, 0, 0⟩, ⟨0x1080210, 0x7c00f800000000, 0x18c6318c6318c6, 0x6400c800000000, 0x64c6c98c6318c6, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts132v859v8 : checkFor [31, 992, 1015808, 32505856, 2164802, 8659208, 17318416] 29197179 26837354 2359825 0x7fffffffffffff 0 0 8 [] banks132v859v8 = true := by decide +kernel

def smallers132v859v8 : List KnownFloor := [⟨19923571, 6, [31, 32505856, 2164802, 17318416]⟩, ⟨19923571, 6, [31, 992, 1082401, 2164802, 17318416]⟩, ⟨11894795, 7, [31, 32505856, 2164802, 8659208]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma residuals132v859v8 : ((banks132v859v8.sublists.filter (okRoot 0x7fffffffffffff 0 0 8)).filter (survivesFloors smallers132v859v8 29197179 26837354 8)).all (fun l => !noptF 29197179 26837354 2359825 0x7fffffffffffff 0 8 0 (0 - sumC l) l) = true := by decide +kernel

lemma lowers132v859v8 : SubFor [31, 992, 1015808, 32505856, 2164802, 8659208, 17318416] 29197179 8 := proveWithKnownFloors layouts132v859v8 ball_nil smallers132v859v8 (ball_cons lowers396v593v6 (ball_cons lowers396v611v6 (ball_cons lowerr983 ball_nil))) residuals132v859v8

def banks132v889v8 : List W := [⟨27, 1023, 0xc6318c6318c63, 924, 0xc6318c6318f9c, 0, 0, 0⟩, ⟨884736, 0xfffe000000, 0x21084210842108, 0xbdee000000, 0x2108bdee842108, 0, 0, 0⟩, ⟨0x1b00000, 0x7fff0000000000, 0x42108421084210, 0x3def0000000000, 0x3def8421084210, 0, 0, 0⟩, ⟨0x108021, 0x1f003e007c00, 0x4210842108421, 0x1e003c007800, 0x43e087c10f821, 0, 0, 0⟩, ⟨0x210042, 0x7c00f801f, 0x42108421084210, 0x3c007800f, 0x421083e107c20f, 0, 0, 0⟩, ⟨0x840108, 0x3e00001f003e0, 0x21084210842108, 0x2e000017002e0, 0x22e842117422e8, 0, 0, 0⟩, ⟨0x1080210, 0x7c00f800000000, 0x18c6318c6318c6, 0x6400c800000000, 0x64c6c98c6318c6, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts132v889v8 : checkFor [31, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416] 29197179 26837354 2359825 0x7fffffffffffff 0 0 8 [] banks132v889v8 = true := by decide +kernel

def smallers132v889v8 : List KnownFloor := [⟨19923571, 6, [31, 32505856, 2164802, 17318416]⟩, ⟨20546163, 7, [31, 992, 1015808, 32505856, 1082401, 17318416]⟩, ⟨28115776, 7, [1015808, 32505856, 2164802, 17318416]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma residuals132v889v8 : ((banks132v889v8.sublists.filter (okRoot 0x7fffffffffffff 0 0 8)).filter (survivesFloors smallers132v889v8 29197179 26837354 8)).all (fun l => !noptF 29197179 26837354 2359825 0x7fffffffffffff 0 8 0 (0 - sumC l) l) = true := by decide +kernel

lemma lowers132v889v8 : SubFor [31, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416] 29197179 8 := proveWithKnownFloors layouts132v889v8 ball_nil smallers132v889v8 (ball_cons lowers396v593v6 (ball_cons lowers388v571v7 (ball_cons lowerr765 ball_nil))) residuals132v889v8

def banks257v734v7 : List W := [⟨736, 1023, 0xc6318c6318c63, 924, 0xc6318c6318f9c, 0, 0, 0⟩, ⟨23552, 0x1fffc00, 0x10842108421084, 0x1bdec00, 0x10842109bdec84, 0, 0, 0⟩, ⟨753664, 0x1ffffe000000, 0, 0x1ffffe000000, 0x1ffffe000000, 0, 0, 0⟩, ⟨0x1700000, 0x7fe00000000000, 0x6318c6318c6318, 0x1ce00000000000, 0x1cf8c6318c6318, 0, 0, 0⟩, ⟨0x210840, 0x7c00f83e0, 0x21084210842108, 0x5c00b82e0, 0x210845d08ba2e8, 0, 0, 0⟩, ⟨0x421080, 0xf801f00000, 0x46318c6318c631, 0x7000e00000, 0x46317462e8c631, 0, 0, 0⟩, ⟨0x1084200, 0x7c1f0000000000, 0x18c6318c6318c6, 0x64190000000000, 0x64d9318c6318c6, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts257v734v7 : checkFor [992, 31744, 1015808, 32505856, 2164802, 4329604, 17318416] 24895200 18586720 6308480 0x7fffffffffffff 0 0 7 [] banks257v734v7 = true := by decide +kernel

def smallers257v734v7 : List KnownFloor := [⟨24141536, 6, [992, 31744, 32505856, 2164802, 4329604, 17318416]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma residuals257v734v7 : ((banks257v734v7.sublists.filter (okRoot 0x7fffffffffffff 0 0 7)).filter (survivesFloors smallers257v734v7 24895200 18586720 7)).all (fun l => !noptF 24895200 18586720 6308480 0x7fffffffffffff 0 7 0 (0 - sumC l) l) = true := by decide +kernel

lemma lowers257v734v7 : SubFor [992, 31744, 1015808, 32505856, 2164802, 4329604, 17318416] 24895200 7 := proveWithKnownFloors layouts257v734v7 ball_nil smallers257v734v7 (ball_cons lowers265v726v6 ball_nil) residuals257v734v7

def banks264v727v8 : List W := [⟨23, 255, 0x707070707070707, 248, 0x7070707070707f8, 0, 0, 0⟩, ⟨736, 0xffff00, 0x1818181818181818, 0xe7e700, 0x1818181818e7e718, 0, 0, 0⟩, ⟨23552, 0xffffff000000, 0x2020202020202020, 0xdfdfdf000000, 0x2020dfdfdf202020, 0, 0, 0⟩, ⟨0x1700000, 0xffff000000000000, 0xc0c0c0c0c0c0c0c0, 0x3f3f000000000000, 0x3f3fc0c0c0c0c0c0, 0, 0, 0⟩, ⟨0x200842, 0xff00ff00ff, 0x4040404040404040, 0xbf00bf00bf, 0x404040bf40bf40bf, 0, 0, 0⟩, ⟨0x401084, 0xff0000000000, 0x8a8a8a8a8a8a8a8a, 0x750000000000, 0x8a8a758a8a8a8a8a, 0, 0, 0⟩, ⟨0x1004210, 0xff00000000000000, 0x3434343434343434, 0xcb00000000000000, 0xcb34343434343434, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts264v727v8 : checkFor [31, 992, 31744, 32505856, 2164802, 4329604, 17318416] 24141559 17833058 6308501 0xffffffffffffffff 0 0 8 [] banks264v727v8 = true := by decide +kernel

def smallers264v727v8 : List KnownFloor := [⟨19923571, 6, [31, 32505856, 2164802, 17318416]⟩, ⟨19942419, 6, [31, 32505856, 2164802, 17318416]⟩, ⟨19942419, 6, [31, 31744, 1082401, 2164802, 17318416]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma residuals264v727v8 : ((banks264v727v8.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).filter (survivesFloors smallers264v727v8 24141559 17833058 8)).all (fun l => !noptF 24141559 17833058 6308501 0xffffffffffffffff 0 8 0 (0 - sumC l) l) = true := by decide +kernel

lemma lowers264v727v8 : SubFor [31, 992, 31744, 32505856, 2164802, 4329604, 17318416] 24141559 8 := proveWithKnownFloors layouts264v727v8 ball_nil smallers264v727v8 (ball_cons lowers396v593v6 (ball_cons lowers394v593v6 (ball_cons lowers394v613v6 ball_nil))) residuals264v727v8

def banks264v755v8 : List W := [⟨23, 255, 0x707070707070707, 248, 0x7070707070707f8, 0, 0, 0⟩, ⟨736, 0xffff00, 0x1818181818181818, 0xe7e700, 0x1818181818e7e718, 0, 0, 0⟩, ⟨0x1700000, 0xffff000000000000, 0xc0c0c0c0c0c0c0c0, 0x3f3f000000000000, 0x3f3fc0c0c0c0c0c0, 0, 0, 0⟩, ⟨0x100421, 0xff0000ff00ff00, 0x101010101010101, 0xfe0000fe00fe00, 0x1fe0101fe01fe01, 0, 0, 0⟩, ⟨0x200842, 0xff00ff00ff, 0x4040404040404040, 0xbf00bf00bf, 0x404040bf40bf40bf, 0, 0, 0⟩, ⟨0x401084, 0xff0000000000, 0x8a8a8a8a8a8a8a8a, 0x750000000000, 0x8a8a758a8a8a8a8a, 0, 0, 0⟩, ⟨0x1004210, 0xff00000000000000, 0x3434343434343434, 0xcb00000000000000, 0xcb34343434343434, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts264v755v8 : checkFor [31, 992, 32505856, 1082401, 2164802, 4329604, 17318416] 24141559 17833058 6308501 0xffffffffffffffff 0 0 8 [] banks264v755v8 = true := by decide +kernel

def smallers264v755v8 : List KnownFloor := [⟨19942419, 6, [31, 32505856, 2164802, 17318416]⟩, ⟨23091904, 6, [992, 31744, 32505856, 2164802, 4329604]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma residuals264v755v8 : ((banks264v755v8.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).filter (survivesFloors smallers264v755v8 24141559 17833058 8)).all (fun l => !noptF 24141559 17833058 6308501 0xffffffffffffffff 0 8 0 (0 - sumC l) l) = true := by decide +kernel

lemma lowers264v755v8 : SubFor [31, 992, 32505856, 1082401, 2164802, 4329604, 17318416] 24141559 8 := proveWithKnownFloors layouts264v755v8 ball_nil smallers264v755v8 (ball_cons lowers394v593v6 (ball_cons lowers297v214v6 ball_nil)) residuals264v755v8

def banks264v757v8 : List W := [⟨23, 255, 0x707070707070707, 248, 0x7070707070707f8, 0, 0, 0⟩, ⟨23552, 0xffffff000000, 0x2020202020202020, 0xdfdfdf000000, 0x2020dfdfdf202020, 0, 0, 0⟩, ⟨0x1700000, 0xffff000000000000, 0xc0c0c0c0c0c0c0c0, 0x3f3f000000000000, 0x3f3fc0c0c0c0c0c0, 0, 0, 0⟩, ⟨0x100421, 0xff0000ff00ff00, 0x101010101010101, 0xfe0000fe00fe00, 0x1fe0101fe01fe01, 0, 0, 0⟩, ⟨0x200842, 0xff00ff00ff, 0x4040404040404040, 0xbf00bf00bf, 0x404040bf40bf40bf, 0, 0, 0⟩, ⟨0x401084, 0xff0000000000, 0x8a8a8a8a8a8a8a8a, 0x750000000000, 0x8a8a758a8a8a8a8a, 0, 0, 0⟩, ⟨0x1004210, 0xff00000000000000, 0x3434343434343434, 0xcb00000000000000, 0xcb34343434343434, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts264v757v8 : checkFor [31, 31744, 32505856, 1082401, 2164802, 4329604, 17318416] 24141559 17833058 6308501 0xffffffffffffffff 0 0 8 [] banks264v757v8 = true := by decide +kernel

def smallers264v757v8 : List KnownFloor := [⟨19923571, 6, [31, 32505856, 2164802, 17318416]⟩, ⟨23091904, 6, [992, 31744, 32505856, 2164802, 4329604]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma residuals264v757v8 : ((banks264v757v8.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).filter (survivesFloors smallers264v757v8 24141559 17833058 8)).all (fun l => !noptF 24141559 17833058 6308501 0xffffffffffffffff 0 8 0 (0 - sumC l) l) = true := by decide +kernel

lemma lowers264v757v8 : SubFor [31, 31744, 32505856, 1082401, 2164802, 4329604, 17318416] 24141559 8 := proveWithKnownFloors layouts264v757v8 ball_nil smallers264v757v8 (ball_cons lowers396v593v6 (ball_cons lowers297v214v6 ball_nil)) residuals264v757v8

def banks264v758v8 : List W := [⟨736, 0xffff00, 0x1818181818181818, 0xe7e700, 0x1818181818e7e718, 0, 0, 0⟩, ⟨23552, 0xffffff000000, 0x2020202020202020, 0xdfdfdf000000, 0x2020dfdfdf202020, 0, 0, 0⟩, ⟨0x1700000, 0xffff000000000000, 0xc0c0c0c0c0c0c0c0, 0x3f3f000000000000, 0x3f3fc0c0c0c0c0c0, 0, 0, 0⟩, ⟨0x100421, 0xff0000ff00ff00, 0x101010101010101, 0xfe0000fe00fe00, 0x1fe0101fe01fe01, 0, 0, 0⟩, ⟨0x200842, 0xff00ff00ff, 0x4040404040404040, 0xbf00bf00bf, 0x404040bf40bf40bf, 0, 0, 0⟩, ⟨0x401084, 0xff0000000000, 0x8a8a8a8a8a8a8a8a, 0x750000000000, 0x8a8a758a8a8a8a8a, 0, 0, 0⟩, ⟨0x1004210, 0xff00000000000000, 0x3434343434343434, 0xcb00000000000000, 0xcb34343434343434, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts264v758v8 : checkFor [992, 31744, 32505856, 1082401, 2164802, 4329604, 17318416] 24141559 17833058 6308501 0xffffffffffffffff 0 0 8 [] banks264v758v8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes264v758v8 : ((banks264v758v8.sublists.filter (okRoot 0xffffffffffffffff 0 0 8)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 24141559 17833058 6308501 0xffffffffffffffff 0 8 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers264v758v8 : SubFor [992, 31744, 32505856, 1082401, 2164802, 4329604, 17318416] 24141559 8 := proveFor layouts264v758v8 ball_nil excludes264v758v8

def banks33v990v8 : List W := [⟨960, 4095, 0xc30c30c30c30c3, 3900, 0xc30c30c30c3f3c, 0, 0, 0⟩, ⟨30720, 0x3ffff000, 0x104104104104104, 0x3befb000, 0x10410413befb104, 0, 0, 0⟩, ⟨983040, 0xffffc0000000, 0x208208208208208, 0xdf7dc0000000, 0x208df7dc8208208, 0, 0, 0⟩, ⟨0x1e00000, 0xfff000000000000, 0xc30c30c30c30c30, 0x3cf000000000000, 0x3cfc30c30c30c30, 0, 0, 0⟩, ⟨0x210840, 0xfc003f03f, 0x410410410410410, 0xbc002f02f, 0x410410bd042f42f, 0, 0, 0⟩, ⟨0x421080, 0x3f000fc0000, 0x861861861861861, 0x1e000780000, 0x86185e8617a1861, 0, 0, 0⟩, ⟨0x842100, 0x3f00003f000fc0, 0x208208208208208, 0x37000037000dc0, 0x237208237208dc8, 0, 0, 0⟩, ⟨0x1084200, 0xfc0fc0000000000, 0x186186186186186, 0xe40e40000000000, 0xe46e46186186186, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts33v990v8 : checkFor [992, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416] 32472000 25901376 6570624 0xfffffffffffffff 0 0 8 [] banks33v990v8 = true := by decide +kernel

def smallers33v990v8 : List KnownFloor := [⟨23091904, 6, [992, 31744, 2164802, 4329604, 17318416]⟩, ⟨32441280, 8, [992, 1015808, 32505856, 2164802, 4329604, 17318416]⟩, ⟨23091904, 6, [992, 31744, 32505856, 2164802, 4329604]⟩, ⟨28141568, 7, [1015808, 32505856, 8659208, 17318416]⟩, ⟨32441280, 7, [1015808, 32505856, 2164802, 8659208, 17318416]⟩, ⟨30306304, 7, [1015808, 32505856, 8659208, 17318416]⟩, ⟨28115776, 7, [1015808, 32505856, 8659208, 17318416]⟩, ⟨30306304, 7, [31744, 32505856, 8659208, 17318416]⟩, ⟨28141568, 7, [31744, 32505856, 8659208, 17318416]⟩, ⟨30306304, 7, [31744, 32505856, 4329604, 8659208]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma residuals33v990v8 : ((banks33v990v8.sublists.filter (okRoot 0xfffffffffffffff 0 0 8)).filter (survivesFloors smallers33v990v8 32472000 25901376 8)).all (fun l => !noptF 32472000 25901376 6570624 0xfffffffffffffff 0 8 0 (0 - sumC l) l) = true := by decide +kernel

lemma lowers33v990v8 : SubFor [992, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416] 32472000 8 := proveWithKnownFloors layouts33v990v8 ball_nil smallers33v990v8 (ball_cons lowers297v710v6 (ball_cons lowerr767 (ball_cons lowers297v214v6 (ball_cons lowerr955 (ball_cons lowers37v856v7 (ball_cons lowerr891 (ball_cons lowerr957 (ball_cons lowerr887 (ball_cons lowerr951 (ball_cons lowerr503 ball_nil)))))))))) residuals33v990v8

def banks34v988v8 : List W := [⟨30720, 0x3ffff000, 0x104104104104104, 0x3befb000, 0x10410413befb104, 0, 0, 0⟩, ⟨983040, 0xffffc0000000, 0x208208208208208, 0xdf7dc0000000, 0x208df7dc8208208, 0, 0, 0⟩, ⟨0x1e00000, 0xfff000000000000, 0xc30c30c30c30c30, 0x3cf000000000000, 0x3cfc30c30c30c30, 0, 0, 0⟩, ⟨0x210802, 0xfc003f03f, 0x410410410410410, 0xbc002f02f, 0x410410bd042f42f, 0, 0, 0⟩, ⟨0x421004, 0x3f000fc0000, 0x861861861861861, 0x1e000780000, 0x86185e8617a1861, 0, 0, 0⟩, ⟨0x842008, 0x3f00003f000fc0, 0x208208208208208, 0x37000037000dc0, 0x237208237208dc8, 0, 0, 0⟩, ⟨0x1084010, 0xfc0fc0000000000, 0x186186186186186, 0xe40e40000000000, 0xe46e46186186186, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts34v988v8 : checkFor [31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416] 32471070 25901066 6570004 0xfffffffffffffff 0 0 8 [] banks34v988v8 = true := by decide +kernel

def smallers34v988v8 : List KnownFloor := [⟨32440350, 7, [31, 1015808, 32505856, 2164802, 8659208, 17318416]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma residuals34v988v8 : ((banks34v988v8.sublists.filter (okRoot 0xfffffffffffffff 0 0 8)).filter (survivesFloors smallers34v988v8 32471070 25901066 8)).all (fun l => !noptF 32471070 25901066 6570004 0xfffffffffffffff 0 8 0 (0 - sumC l) l) = true := by decide +kernel

lemma lowers34v988v8 : SubFor [31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416] 32471070 8 := proveWithKnownFloors layouts34v988v8 ball_nil smallers34v988v8 (ball_cons lowers38v857v7 ball_nil) residuals34v988v8

def banks514v381v8 : List W := [⟨15, 1023, 0xc6318c6318c63, 924, 0xc6318c6318f9c, 0, 0, 0⟩, ⟨15360, 0x3ffffc00, 0, 0x3ffffc00, 0x3ffffc00, 0, 0, 0⟩, ⟨491520, 0x1fffc0000000, 0x10842108421084, 0x1bdec0000000, 0x109bdec8421084, 0, 0, 0⟩, ⟨0xf00000, 0x7fe00000000000, 0x6318c6318c6318, 0x1ce00000000000, 0x1cf8c6318c6318, 0, 0, 0⟩, ⟨0x108401, 0x3e007c0007c00, 0x4210842108421, 0x3c00780007800, 0x7c10f8210f821, 0, 0, 0⟩, ⟨0x210802, 0xf8000f801f, 0x21084210842108, 0xb8000b8017, 0x2108ba108ba117, 0, 0, 0⟩, ⟨0x842008, 0x7c00003e0003e0, 0x10842108421084, 0x6c000036000360, 0x6c842136421364, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts514v381v8 : checkFor [31, 31744, 1015808, 32505856, 1082401, 2164802, 8659208] 16235535 9681930 6553605 0x7fffffffffffff 0 0 8 [] banks514v381v8 = true := by decide +kernel

def smallers514v381v8 : List KnownFloor := [⟨16220175, 7, [31, 1015808, 32505856, 1082401, 2164802, 8659208]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma residuals514v381v8 : ((banks514v381v8.sublists.filter (okRoot 0x7fffffffffffff 0 0 8)).filter (survivesFloors smallers514v381v8 16235535 9681930 8)).all (fun l => !noptF 16235535 9681930 6553605 0x7fffffffffffff 0 8 0 (0 - sumC l) l) = true := by decide +kernel

lemma lowers514v381v8 : SubFor [31, 31744, 1015808, 32505856, 1082401, 2164802, 8659208] 16235535 8 := proveWithKnownFloors layouts514v381v8 ball_nil smallers514v381v8 (ball_cons lowers518v377v7 ball_nil) residuals514v381v8

def banks516v507v8 : List W := [⟨15, 4095, 0xc30c30c30c30c3, 3900, 0xc30c30c30c3f3c, 0, 0, 0⟩, ⟨480, 0x3ffff000, 0x104104104104104, 0x3befb000, 0x10410413befb104, 0, 0, 0⟩, ⟨491520, 0xffffc0000000, 0x208208208208208, 0xdf7dc0000000, 0x208df7dc8208208, 0, 0, 0⟩, ⟨0xf00000, 0xfff000000000000, 0xc30c30c30c30c30, 0x3cf000000000000, 0x3cfc30c30c30c30, 0, 0, 0⟩, ⟨0x108021, 0x3f000fc003f000, 0x41041041041041, 0x3e000f8003e000, 0x7e041f8107e041, 0, 0, 0⟩, ⟨0x210042, 0x3f000fc003f, 0x410410410410410, 0x2f000bc002f, 0x41042f410bd042f, 0, 0, 0⟩, ⟨0x420084, 0xfc0000000000, 0x9a69a69a69a69a6, 0x640000000000, 0x9a66669a69a69a6, 0, 0, 0⟩, ⟨0x840108, 0xfc000003f000fc0, 0x208208208208208, 0xdc0000037000dc0, 0xdc8208237208dc8, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts516v507v8 : checkFor [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 16220655 9666922 6553733 0xfffffffffffffff 0 0 8 [] banks516v507v8 = true := by decide +kernel

def smallers516v507v8 : List KnownFloor := [⟨15139264, 6, [992, 1015808, 32505856, 2164802, 4329604]⟩, ⟨16220175, 7, [31, 1015808, 32505856, 1082401, 2164802, 8659208]⟩, ⟨426413, 6, [31, 1015808, 4329604, 8659208]⟩, ⟨11894795, 7, [31, 1015808, 2164802, 8659208]⟩, ⟨11894795, 7, [1015808, 32505856, 1082401, 8659208]⟩, ⟨11894795, 7, [1015808, 32505856, 1082401, 2164802]⟩, ⟨11894795, 7, [31, 32505856, 2164802, 8659208]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma residuals516v507v8 : ((banks516v507v8.sublists.filter (okRoot 0xfffffffffffffff 0 0 8)).filter (survivesFloors smallers516v507v8 16220655 9666922 8)).all (fun l => !noptF 16220655 9666922 6553733 0xfffffffffffffff 0 8 0 (0 - sumC l) l) = true := by decide +kernel

lemma lowers516v507v8 : SubFor [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 16220655 8 := proveWithKnownFloors layouts516v507v8 ball_nil smallers516v507v8 (ball_cons lowers549v218v6 (ball_cons lowers518v377v7 (ball_cons lowers596v393v6 (ball_cons lowerr975 (ball_cons lowerr958 (ball_cons lowerr766 (ball_cons lowerr983 ball_nil))))))) residuals516v507v8

def banks65v956v8 : List W := [⟨29696, 0x1fffc00, 0x10842108421084, 0x1bdec00, 0x10842109bdec84, 0, 0, 0⟩, ⟨950272, 0xfffe000000, 0x21084210842108, 0xbdee000000, 0x2108bdee842108, 0, 0, 0⟩, ⟨0x1d00000, 0x7fff0000000000, 0x42108421084210, 0x3def0000000000, 0x3def8421084210, 0, 0, 0⟩, ⟨0x108420, 0x1f003e007c1f, 0, 0x1f003e007c1f, 0x1f003e007c1f, 0, 0, 0⟩, ⟨0x421080, 0x7c00f8000, 0x46318c6318c631, 0x380070000, 0x46318ba3174631, 0, 0, 0⟩, ⟨0x842100, 0x3e00001f003e0, 0x21084210842108, 0x2e000017002e0, 0x22e842117422e8, 0, 0, 0⟩, ⟨0x1084200, 0x7c00f800000000, 0x18c6318c6318c6, 0x6400c800000000, 0x64c6c98c6318c6, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts65v956v8 : checkFor [31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416] 31389600 26916128 4473472 0x7fffffffffffff 0 0 8 [] banks65v956v8 = true := by decide +kernel

def smallers65v956v8 : List KnownFloor := [⟨30307200, 7, [31744, 1015808, 32505856, 8659208, 17318416]⟩, ⟨30278528, 6, [992, 1015808, 32505856, 4329604, 17318416]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma residuals65v956v8 : ((banks65v956v8.sublists.filter (okRoot 0x7fffffffffffff 0 0 8)).filter (survivesFloors smallers65v956v8 31389600 26916128 8)).all (fun l => !noptF 31389600 26916128 4473472 0x7fffffffffffff 0 8 0 (0 - sumC l) l) = true := by decide +kernel

lemma lowers65v956v8 : SubFor [31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416] 31389600 8 := proveWithKnownFloors layouts65v956v8 ball_nil smallers65v956v8 (ball_cons lowers97v796v7 (ball_cons lowers101v666v6 ball_nil)) residuals65v956v8

def banks66v957v8 : List W := [⟨29, 63, 0x1c71c71c71c71c7, 56, 0x1c71c71c71c71f8, 0, 0, 0⟩, ⟨29696, 0xffffc0, 0x208208208208208, 0xdf7dc0, 0x208208208df7dc8, 0, 0, 0⟩, ⟨950272, 0x3ffff000000, 0x410410410410410, 0x2fbef000000, 0x41042fbef410410, 0, 0, 0⟩, ⟨0x1d00000, 0xffffc0000000000, 0x820820820820820, 0x7df7c0000000000, 0x7df7e0820820820, 0, 0, 0⟩, ⟨0x108401, 0xfc003f000fc0, 0x41041041041041, 0xf8003e000f80, 0x41f8107e041f81, 0, 0, 0⟩, ⟨0x421004, 0xfc003f000, 0x8a28a28a28a28a2, 0x74001d000, 0x8a28a276289d8a2, 0, 0, 0⟩, ⟨0x842008, 0x3f000000fc003f, 0x410410410410410, 0x2f000000bc002f, 0x42f410410bd042f, 0, 0, 0⟩, ⟨0x1084010, 0xfc003f000000000, 0x30c30c30c30c30c, 0xcc0033000000000, 0xccc33330c30c30c, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts66v957v8 : checkFor [31, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416] 31388701 26915848 4472853 0xfffffffffffffff 0 0 8 [] banks66v957v8 = true := by decide +kernel

def smallers66v957v8 : List KnownFloor := [⟨30306332, 8, [31, 31744, 32505856, 4329604, 8659208, 17318416]⟩, ⟨30306304, 7, [1015808, 32505856, 8659208, 17318416]⟩, ⟨30306332, 7, [31744, 1015808, 32505856, 8659208, 17318416]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma residuals66v957v8 : ((banks66v957v8.sublists.filter (okRoot 0xfffffffffffffff 0 0 8)).filter (survivesFloors smallers66v957v8 31388701 26915848 8)).all (fun l => !noptF 31388701 26915848 4472853 0xfffffffffffffff 0 8 0 (0 - sumC l) l) = true := by decide +kernel

lemma lowers66v957v8 : SubFor [31, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416] 31388701 8 := proveWithKnownFloors layouts66v957v8 ball_nil smallers66v957v8 (ball_cons lowerr1015 (ball_cons lowerr891 (ball_cons lowers98v796v7 ball_nil))) residuals66v957v8

def banks68v441v8 : List W := [⟨29, 127, 0x70e1c3870e1c387, 120, 0x70e1c3870e1c3f8, 0, 0, 0⟩, ⟨950272, 0x3ffffe00000, 0x2040810204081020, 0x2fdfbe00000, 0x204082fdfbe81020, 0, 0, 0⟩, ⟨0x1d00000, 0x7ffffc0000000000, 0x4081020408102040, 0x3f7efc0000000000, 0x3f7efe0408102040, 0, 0, 0⟩, ⟨0x108021, 0x1fc000fe03f80, 0x102040810204081, 0x1f8000fc03f00, 0x103f8081fc07f01, 0, 0, 0⟩, ⟨0x420084, 0x7f0000000, 0x4a952a54a952a54a, 0x350000000, 0x4a952a535952a54a, 0, 0, 0⟩, ⟨0x840108, 0xfe0000001fc07f, 0x2040810204081020, 0xbe00000017c05f, 0x20be81020417d05f, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts68v441v8 : checkFor [31, 1015808, 32505856, 1082401, 4329604, 8659208] 31359933 26902824 4457109 0x7fffffffffffffff 0 0 8 [] banks68v441v8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes68v441v8 : ((banks68v441v8.sublists.filter (okRoot 0x7fffffffffffffff 0 0 8)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 31359933 26902824 4457109 0x7fffffffffffffff 0 8 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers68v441v8 : SubFor [31, 1015808, 32505856, 1082401, 4329604, 8659208] 31359933 8 := proveFor layouts68v441v8 ball_nil excludes68v441v8

def banks80v911v8 : List W := [⟨29, 127, 0x70e1c3870e1c387, 120, 0x70e1c3870e1c3f8, 0, 0, 0⟩, ⟨928, 0x1fff80, 0x183060c183060c18, 0x19f380, 0x183060c18319f398, 0, 0, 0⟩, ⟨29696, 0x3ffffe00000, 0x2040810204081020, 0x2fdfbe00000, 0x204082fdfbe81020, 0, 0, 0⟩, ⟨950272, 0x7ffffc0000000000, 0x4081020408102040, 0x3f7efc0000000000, 0x3f7efe0408102040, 0, 0, 0⟩, ⟨135300, 0xfe0007f0000000, 0xa142850a142850a, 0xea000750000000, 0xaea28575142850a, 0, 0, 0⟩, ⟨270600, 0x3f8001fc07f, 0x4081020408102040, 0x1f8000fc03f, 0x408101fc080fe03f, 0, 0, 0⟩, ⟨541200, 0x7f00000000000000, 0x3468d1a3468d1a34, 0x4b00000000000000, 0x4b68d1a3468d1a34, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts80v911v8 : checkFor [31, 992, 31744, 1015808, 4329604, 8659208, 17318416] 980925 701736 279189 0x7fffffffffffffff 0 0 8 [] banks80v911v8 = true := by decide +kernel

def smallers80v911v8 : List KnownFloor := [⟨426413, 6, [31, 1015808, 4329604, 8659208]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma residuals80v911v8 : ((banks80v911v8.sublists.filter (okRoot 0x7fffffffffffffff 0 0 8)).filter (survivesFloors smallers80v911v8 980925 701736 8)).all (fun l => !noptF 980925 701736 279189 0x7fffffffffffffff 0 8 0 (0 - sumC l) l) = true := by decide +kernel

lemma lowers80v911v8 : SubFor [31, 992, 31744, 1015808, 4329604, 8659208, 17318416] 980925 8 := proveWithKnownFloors layouts80v911v8 ball_nil smallers80v911v8 (ball_cons lowers596v393v6 ball_nil) residuals80v911v8

def banks80v939v8 : List W := [⟨29, 127, 0x70e1c3870e1c387, 120, 0x70e1c3870e1c3f8, 0, 0, 0⟩, ⟨928, 0x1fff80, 0x183060c183060c18, 0x19f380, 0x183060c18319f398, 0, 0, 0⟩, ⟨950272, 0x7ffffc0000000000, 0x4081020408102040, 0x3f7efc0000000000, 0x3f7efe0408102040, 0, 0, 0⟩, ⟨33825, 0x1fc000fe03f80, 0x102040810204081, 0x1f8000fc03f00, 0x103f8081fc07f01, 0, 0, 0⟩, ⟨135300, 0xfe0007f0000000, 0xa142850a142850a, 0xea000750000000, 0xaea28575142850a, 0, 0, 0⟩, ⟨270600, 0x3f8001fc07f, 0x4081020408102040, 0x1f8000fc03f, 0x408101fc080fe03f, 0, 0, 0⟩, ⟨541200, 0x7f00000000000000, 0x3468d1a3468d1a34, 0x4b00000000000000, 0x4b68d1a3468d1a34, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts80v939v8 : checkFor [31, 992, 1015808, 1082401, 4329604, 8659208, 17318416] 980925 701736 279189 0x7fffffffffffffff 0 0 8 [] banks80v939v8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes80v939v8 : ((banks80v939v8.sublists.filter (okRoot 0x7fffffffffffffff 0 0 8)).map (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all (fun s : St => !noptF 980925 701736 279189 0x7fffffffffffffff 0 8 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers80v939v8 : SubFor [31, 992, 1015808, 1082401, 4329604, 8659208, 17318416] 980925 8 := proveFor layouts80v939v8 ball_nil excludes80v939v8

def words1v990v9v0 : ℕ := (Nat.lor (49932 <<< 64) 0x30c30c30c30c30c3)
def words1v990v9v1 : ℕ := (Nat.lor (49932 <<< 64) 0x30c30c30c30fcf3c)
def words1v990v9v2 : ℕ := (Nat.lor (66576 <<< 64) 0x4104104104104104)
def words1v990v9v3 : ℕ := (Nat.lor (66576 <<< 64) 0x410413befbec4104)
def words1v990v9v4 : ℕ := (Nat.lor (3 <<< 64) 0xfffffc0000000000)
def words1v990v9v5 : ℕ := (Nat.lor (133152 <<< 64) 0x8208208208208208)
def words1v990v9v6 : ℕ := (Nat.lor (3 <<< 64) 0x7df7dc0000000000)
def words1v990v9v7 : ℕ := (Nat.lor (133155 <<< 64) 0x7df7dc8208208208)
def words1v990v9v8 : ℕ := (Nat.lor (0xffffc <<< 64) 0)
def words1v990v9v9 : ℕ := (Nat.lor (798915 <<< 64) 0xc30c30c30c30c30)
def words1v990v9v10 : ℕ := (Nat.lor (249660 <<< 64) 0)
def words1v990v9v11 : ℕ := (Nat.lor (249663 <<< 64) 0xc30c30c30c30c30)
def words1v990v9v12 : ℕ := (Nat.lor (266305 <<< 64) 0x410410410410410)
def words1v990v9v13 : ℕ := (Nat.lor (266305 <<< 64) 0x42f41042f410bd0)
def words1v990v9v14 : ℕ := (Nat.lor (549254 <<< 64) 0x1861861861861861)
def words1v990v9v15 : ℕ := (Nat.lor (549254 <<< 64) 0x17a18617a1861861)
def words1v990v9v16 : ℕ := (Nat.lor (16128 <<< 64) 0x3f00003f000)
def words1v990v9v17 : ℕ := (Nat.lor (14080 <<< 64) 0x37000037000)
def words1v990v9v18 : ℕ := (Nat.lor (145184 <<< 64) 0x8208237208237208)
def words1v990v9v19 : ℕ := (Nat.lor (0xfc003 <<< 64) 0xf000000000000000)
def words1v990v9v20 : ℕ := (Nat.lor (99864 <<< 64) 0x6186186186186186)
def words1v990v9v21 : ℕ := (Nat.lor (933891 <<< 64) 0x9000000000000000)
def words1v990v9v22 : ℕ := (Nat.lor (935451 <<< 64) 0x9186186186186186)
def words1v990v9v23 : ℕ := (Nat.lor (0xfffff <<< 64) 0xffffffffffffffff)
def banks1v990v9 : List W := [⟨992, 262143, words1v990v9v0, 249660, words1v990v9v1, 0, 0, 0⟩, ⟨31744, 0x3fffffc0000, words1v990v9v2, 0x3befbec0000, words1v990v9v3, 0x1000001, 0, 0x1000001⟩, ⟨0xf8000, words1v990v9v4, words1v990v9v5, words1v990v9v6, words1v990v9v7, 262144, 0, 262144⟩, ⟨0x1f00000, words1v990v9v8, words1v990v9v9, words1v990v9v10, words1v990v9v11, 64, 0, 64⟩, ⟨0x210840, 0x3f00003f000fc0, words1v990v9v12, 0x2f00002f000bc0, words1v990v9v13, 65, 0, 65⟩, ⟨0x421080, 0xfc0000fc0000000, words1v990v9v14, 0x780000780000000, words1v990v9v15, 0, 0, 0⟩, ⟨0x842100, words1v990v9v16, words1v990v9v5, words1v990v9v17, words1v990v9v18, 266240, 0, 266240⟩, ⟨0x1084200, words1v990v9v19, words1v990v9v20, words1v990v9v21, words1v990v9v22, 0x1000000, 0, 0x1000000⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layouts1v990v9 : checkFor [992, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416] 33554400 26983776 6570624 words1v990v9v23 0x20820820 0x228a18a2 9 [(31359904, 7), (980896, 7), (24895200, 8), (24141536, 7), (16220640, 7)] banks1v990v9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excludes1v990v9 : ((banks1v990v9.sublists.filter (okRoot words1v990v9v23 0x20820820 0x228a18a2 9)).map (fun l => (⟨0, Nat.sub 0x228a18a2 (sumC l), l⟩ : St))).all (fun s : St => !noptF 33554400 26983776 6570624 words1v990v9v23 0x20820820 9 s.ls s.pz s.ws) = true := by decide +kernel

lemma lowers1v990v9 : SubFor [992, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416] 33554400 9 := proveFor layouts1v990v9 (ball_cons (subForOf (t := [992, 1015808, 32505856, 4329604, 8659208, 17318416]) (by decide +kernel) lowers69v922v6) (ball_cons (subForOf (t := [992, 31744, 1015808, 4329604, 8659208, 17318416]) (by decide +kernel) lowers81v910v6) (ball_cons (subForOf (t := [992, 31744, 1015808, 32505856, 2164802, 4329604, 17318416]) (by decide +kernel) lowers257v734v7) (ball_cons (subForOf (t := [992, 31744, 32505856, 2164802, 4329604, 17318416]) (by decide +kernel) lowers265v726v6) (ball_cons (subForOf (t := [992, 1015808, 32505856, 2164802, 4329604, 8659208]) (by decide +kernel) lowers517v474v6) ball_nil))))) excludes1v990v9

lemma root495 : BankReject 33554431 26983786 11 [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208] := by
  intro zs hlen hpor
  apply rejectFlat (M' := 28141568) (k := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ hpor hlen
  exact subForOf (by decide +kernel) lowerr495

lemma root503 : BankReject 33554431 26983786 11 [31, 992, 31744, 32505856, 1082401, 2164802, 4329604, 8659208] := by
  intro zs hlen hpor
  apply rejectFlat (M' := 30306304) (k := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ hpor hlen
  exact subForOf (by decide +kernel) lowerr503

lemma root507 : BankReject 33554431 26983786 11 [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] := by
  intro zs hlen hpor
  apply rejectFlat (M' := 24140823) (k := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ hpor hlen
  exact subForOf (by decide +kernel) lowerr507

def wordr509v0 : ℕ := (Nat.lor ((Nat.lor (897 <<< 64) 0xc0e070381c0e0703) <<< 64) 0x81c0e070381c0e07)
def wordr509v1 : ℕ := (Nat.lor ((Nat.lor (897 <<< 64) 0xc0e070381c0e0703) <<< 64) 0x81c0e070381ff1f8)
def wordr509v2 : ℕ := (Nat.lor (131071 <<< 64) 0xffffe00000000000)
def wordr509v3 : ℕ := (Nat.lor ((Nat.lor (4104 <<< 64) 0x402010080402010) <<< 64) 0x804020100804020)
def wordr509v4 : ℕ := (Nat.lor (122863 <<< 64) 0xf7fbe00000000000)
def wordr509v5 : ℕ := (Nat.lor ((Nat.lor (4104 <<< 64) 0x40201008041dfef) <<< 64) 0xf7fbe20100804020)
def wordr509v6 : ℕ := (Nat.lor (0x1ffffffffe0000 <<< 64) 0)
def wordr509v7 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x804020100804020) <<< 64) 0x1008040201008040)
def wordr509v8 : ℕ := (Nat.lor (0x1bfdfeff7e0000 <<< 64) 0)
def wordr509v9 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x81bfdfeff7e4020) <<< 64) 0x1008040201008040)
def wordr509v10 : ℕ := (Nat.lor ((Nat.lor (65535 <<< 64) 0xffe0000000000000) <<< 64) 0)
def wordr509v11 : ℕ := (Nat.lor ((Nat.lor (49248 <<< 64) 0x30180c06030180c0) <<< 64) 0x6030180c06030180)
def wordr509v12 : ℕ := (Nat.lor ((Nat.lor (16287 <<< 64) 0xcfe0000000000000) <<< 64) 0)
def wordr509v13 : ℕ := (Nat.lor ((Nat.lor (16287 <<< 64) 0xcff80c06030180c0) <<< 64) 0x6030180c06030180)
def wordr509v14 : ℕ := (Nat.lor (0x3fe0000003fe0000 <<< 64) 0x3fe00007fc0000)
def wordr509v15 : ℕ := (Nat.lor ((Nat.lor (128 <<< 64) 0x4020100804020100) <<< 64) 0x8040201008040201)
def wordr509v16 : ℕ := (Nat.lor (0x3fc0000003fc0000 <<< 64) 0x3fc00007f80000)
def wordr509v17 : ℕ := (Nat.lor ((Nat.lor (128 <<< 64) 0x7fc0100807fc0100) <<< 64) 0x807fc0100ff80201)
def wordr509v18 : ℕ := (Nat.lor (0x7fc000000 <<< 64) 0x7fc0000ff80001ff)
def wordr509v19 : ℕ := (Nat.lor ((Nat.lor (16416 <<< 64) 0x1008040201008040) <<< 64) 0x2010080402010080)
def wordr509v20 : ℕ := (Nat.lor (0x5fc000000 <<< 64) 0x5fc0000bf800017f)
def wordr509v21 : ℕ := (Nat.lor ((Nat.lor (16416 <<< 64) 0x10080405fd008040) <<< 64) 0x5fd0080bfa01017f)
def wordr509v22 : ℕ := (Nat.lor (0xff8000000ff <<< 64) 0x8000000000000000)
def wordr509v23 : ℕ := (Nat.lor ((Nat.lor (34114 <<< 64) 0xa150a8542a150a85) <<< 64) 0x42a150a8542a150a)
def wordr509v24 : ℕ := (Nat.lor (0x7a80000007a <<< 64) 0x8000000000000000)
def wordr509v25 : ℕ := (Nat.lor ((Nat.lor (34114 <<< 64) 0xa150a7ac2a150a7a) <<< 64) 0xc2a150a8542a150a)
def wordr509v26 : ℕ := (Nat.lor ((Nat.lor (127 <<< 64) 0xc00000000001ff00) <<< 64) 0x1ff00003fe00)
def wordr509v27 : ℕ := (Nat.lor ((Nat.lor (111 <<< 64) 0xc00000000001bf00) <<< 64) 0x1bf000037e00)
def wordr509v28 : ℕ := (Nat.lor ((Nat.lor (8303 <<< 64) 0xc80402010081bf20) <<< 64) 0x10081bf201037e40)
def wordr509v29 : ℕ := (Nat.lor ((Nat.lor (65535 <<< 64) 0xffffffffffffffff) <<< 64) 0xffffffffffffffff)
def bankr509 : List W := [⟨31, 262143, wordr509v0, 258552, wordr509v1, 0x1041040000, 0, 0x1041040000⟩, ⟨31744, wordr509v2, wordr509v3, wordr509v4, wordr509v5, 0x1000041001, 0, 0x1000041001⟩, ⟨0xf8000, wordr509v6, wordr509v7, wordr509v8, wordr509v9, 0x40000000, 0, 0x40000000⟩, ⟨0x1f00000, wordr509v10, wordr509v11, wordr509v12, wordr509v13, 262144, 0, 262144⟩, ⟨0x108421, wordr509v14, wordr509v15, wordr509v16, wordr509v17, 0x41040040, 0, 0x41040040⟩, ⟨0x210842, wordr509v18, wordr509v19, wordr509v20, wordr509v21, 65, 0, 65⟩, ⟨0x421084, wordr509v22, wordr509v23, wordr509v24, wordr509v25, 0x1000041000, 0, 0x1000041000⟩, ⟨0x842108, wordr509v26, wordr509v7, wordr509v27, wordr509v28, 0x1041000000, 0, 0x1041000000⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr509 : checkFor [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 33554431 26983786 6570645 wordr509v29 0x20820820820 0x259239a28e2 11 [(31359933, 9), (30307228, 8), (29197179, 9), (852800, 5), (23812800, 8), (23091904, 7), (20546144, 6)] bankr509 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numr509 : noptF 33554431 26983786 6570645 wordr509v29 0x20820820820 11 0 (0x259239a28e2 - sumC bankr509) bankr509 = false := by decide +kernel

lemma root509 : BankReject 33554431 26983786 11 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] := by
  intro zs hlen hpor
  apply rejectFixed (zs := zs) layoutr509 (ball_cons (subForOf (t := [31, 1015808, 32505856, 1082401, 4329604, 8659208]) (by decide +kernel) lowers68v441v8) (ball_cons (subForOf (t := [31, 31744, 1015808, 32505856, 4329604, 8659208]) (by decide +kernel) lowers96v413v7) (ball_cons (subForOf (t := [31, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416]) (by decide +kernel) lowers132v889v8) (ball_cons (subForOf (t := [1015808, 2164802, 8659208]) (by decide +kernel) lowers181v328v4) (ball_cons (subForOf (t := [31744, 1015808, 32505856, 2164802, 4329604]) (by decide +kernel) lowers289v220v7) (ball_cons (subForOf (t := [992, 31744, 32505856, 2164802, 4329604]) (by decide +kernel) lowers297v214v6) (ball_cons (subForOf (t := [1015808, 32505856, 1082401, 2164802]) (by decide +kernel) lowers389v120v5) ball_nil))))))) (l := bankr509) (fun _ h => h) (by decide +kernel) _ hlen numr509
  exact hpor

lemma root510 : BankReject 33554431 26983786 11 [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] := by
  intro zs hlen hpor
  apply rejectFlat (M' := 24141559) (k := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ hpor hlen
  exact subForOf (by decide +kernel) lowerr510

def wordr511v0 : ℕ := (Nat.lor ((Nat.lor (897 <<< 64) 0xc0e070381c0e0703) <<< 64) 0x81c0e070381c0e07)
def wordr511v1 : ℕ := (Nat.lor ((Nat.lor (897 <<< 64) 0xc0e070381c0e0703) <<< 64) 0x81c0e070381ff1f8)
def wordr511v2 : ℕ := (Nat.lor (16384 <<< 64) 0x41041000001041)
def wordr511v3 : ℕ := (Nat.lor ((Nat.lor (3078 <<< 64) 0x30180c06030180c) <<< 64) 0x6030180c0603018)
def wordr511v4 : ℕ := (Nat.lor ((Nat.lor (3078 <<< 64) 0x30180c06030180c) <<< 64) 0x6031e7f3f9c3018)
def wordr511v5 : ℕ := (Nat.lor (16644 <<< 64) 0x1001041040000040)
def wordr511v6 : ℕ := (Nat.lor (131071 <<< 64) 0xffffe00000000000)
def wordr511v7 : ℕ := (Nat.lor ((Nat.lor (4104 <<< 64) 0x402010080402010) <<< 64) 0x804020100804020)
def wordr511v8 : ℕ := (Nat.lor (122863 <<< 64) 0xf7fbe00000000000)
def wordr511v9 : ℕ := (Nat.lor ((Nat.lor (4104 <<< 64) 0x40201008041dfef) <<< 64) 0xf7fbe20100804020)
def wordr511v10 : ℕ := (Nat.lor (0x1ffffffffe0000 <<< 64) 0)
def wordr511v11 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x804020100804020) <<< 64) 0x1008040201008040)
def wordr511v12 : ℕ := (Nat.lor (0x1bfdfeff7e0000 <<< 64) 0)
def wordr511v13 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x81bfdfeff7e4020) <<< 64) 0x1008040201008040)
def wordr511v14 : ℕ := (Nat.lor (256 <<< 64) 0x1040000000040000)
def wordr511v15 : ℕ := (Nat.lor ((Nat.lor (65535 <<< 64) 0xffe0000000000000) <<< 64) 0)
def wordr511v16 : ℕ := (Nat.lor ((Nat.lor (49248 <<< 64) 0x30180c06030180c0) <<< 64) 0x6030180c06030180)
def wordr511v17 : ℕ := (Nat.lor ((Nat.lor (16287 <<< 64) 0xcfe0000000000000) <<< 64) 0)
def wordr511v18 : ℕ := (Nat.lor ((Nat.lor (16287 <<< 64) 0xcff80c06030180c0) <<< 64) 0x6030180c06030180)
def wordr511v19 : ℕ := (Nat.lor (0x3fe0000003fe0000 <<< 64) 0x3fe00007fc0000)
def wordr511v20 : ℕ := (Nat.lor ((Nat.lor (128 <<< 64) 0x4020100804020100) <<< 64) 0x8040201008040201)
def wordr511v21 : ℕ := (Nat.lor (0x3fc0000003fc0000 <<< 64) 0x3fc00007f80000)
def wordr511v22 : ℕ := (Nat.lor ((Nat.lor (128 <<< 64) 0x7fc0100807fc0100) <<< 64) 0x807fc0100ff80201)
def wordr511v23 : ℕ := (Nat.lor (16384 <<< 64) 0x1040001040001001)
def wordr511v24 : ℕ := (Nat.lor (0x7fc000000 <<< 64) 0x7fc0000ff80001ff)
def wordr511v25 : ℕ := (Nat.lor ((Nat.lor (16416 <<< 64) 0x1008040201008040) <<< 64) 0x2010080402010080)
def wordr511v26 : ℕ := (Nat.lor (0x5fc000000 <<< 64) 0x5fc0000bf800017f)
def wordr511v27 : ℕ := (Nat.lor ((Nat.lor (16416 <<< 64) 0x10080405fd008040) <<< 64) 0x5fd0080bfa01017f)
def wordr511v28 : ℕ := (Nat.lor (0xff8000000ff <<< 64) 0x8000000000000000)
def wordr511v29 : ℕ := (Nat.lor ((Nat.lor (34114 <<< 64) 0xa150a8542a150a85) <<< 64) 0x42a150a8542a150a)
def wordr511v30 : ℕ := (Nat.lor (0x7a80000007a <<< 64) 0x8000000000000000)
def wordr511v31 : ℕ := (Nat.lor ((Nat.lor (34114 <<< 64) 0xa150a7ac2a150a7a) <<< 64) 0xc2a150a8542a150a)
def wordr511v32 : ℕ := (Nat.lor (16644 <<< 64) 0x1041041040000)
def wordr511v33 : ℕ := (Nat.lor ((Nat.lor (127 <<< 64) 0xc00000000001ff00) <<< 64) 0x1ff00003fe00)
def wordr511v34 : ℕ := (Nat.lor ((Nat.lor (111 <<< 64) 0xc00000000001bf00) <<< 64) 0x1bf000037e00)
def wordr511v35 : ℕ := (Nat.lor ((Nat.lor (8303 <<< 64) 0xc80402010081bf20) <<< 64) 0x10081bf201037e40)
def wordr511v36 : ℕ := (Nat.lor (16644 <<< 64) 0x1040000000000000)
def wordr511v37 : ℕ := (Nat.lor ((Nat.lor (65535 <<< 64) 0xffffffffffffffff) <<< 64) 0xffffffffffffffff)
def wordr511v38 : ℕ := (Nat.lor (532610 <<< 64) 0x820820820820820)
def wordr511v39 : ℕ := (Nat.lor (632210 <<< 64) 0x6926966964925924)
def bankr511 : List W := [⟨31, 262143, wordr511v0, 258552, wordr511v1, wordr511v2, 0, wordr511v2⟩, ⟨992, 0x1ffffffc0000, wordr511v3, 0x1e7f3f9c0000, wordr511v4, wordr511v5, 0, wordr511v5⟩, ⟨31744, wordr511v6, wordr511v7, wordr511v8, wordr511v9, 0x1000000041041000, 0, 0x1000000041041000⟩, ⟨0xf8000, wordr511v10, wordr511v11, wordr511v12, wordr511v13, wordr511v14, 0, wordr511v14⟩, ⟨0x1f00000, wordr511v15, wordr511v16, wordr511v17, wordr511v18, 0x1001001000001, 0, 0x1001001000001⟩, ⟨0x108421, wordr511v19, wordr511v20, wordr511v21, wordr511v22, wordr511v23, 0, wordr511v23⟩, ⟨0x210842, wordr511v24, wordr511v25, wordr511v26, wordr511v27, 0x1040000001040, 0, 0x1040000001040⟩, ⟨0x421084, wordr511v28, wordr511v29, wordr511v30, wordr511v31, wordr511v32, 0, wordr511v32⟩, ⟨0x842108, wordr511v33, wordr511v11, wordr511v34, wordr511v35, wordr511v36, 0, wordr511v36⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr511 : checkFor [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] 33554431 26983786 6570645 wordr511v37 wordr511v38 wordr511v39 11 [(1014720, 7), (31388672, 7), (30278528, 6), (28312443, 7), (885627, 7), (28114970, 6), (878592, 5), (27059200, 6), (844800, 5), (23091904, 7), (23068694, 5), (20565011, 7), (19942419, 6), (19482624, 5)] bankr511 = true := by decide +kernel

def childrenr511 : List St := kidsL 33554431 wordr511v37 wordr511v38 10 (⟨0, (wordr511v39 - sumC bankr511), bankr511⟩ : St)

abbrev childRejectr511 (s : St) : Bool := !noptF 33554431 26983786 6570645 wordr511v37 wordr511v38 10 s.ls s.pz s.ws

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr511v0 : ((childrenr511.drop 0).take 7).all childRejectr511 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr511v1 : ((childrenr511.drop 7).take 16).all childRejectr511 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr511v2 : ((childrenr511.drop 23).take 2).all childRejectr511 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr511v3 : (childrenr511.drop 25).all childRejectr511 = true := by decide +kernel

lemma groupr511 : childrenr511.all childRejectr511 = true := by
  apply all_first childrenr511 childRejectr511 7 bandr511v0
  apply all_next childrenr511 childRejectr511 7 16 bandr511v1
  apply all_next childrenr511 childRejectr511 23 2 bandr511v2
  exact bandr511v3

lemma numr511 : noptF 33554431 26983786 6570645 wordr511v37 wordr511v38 11 0 (wordr511v39 - sumC bankr511) bankr511 = false := by
  have h := expand_refute 33554431 26983786 6570645 wordr511v37 wordr511v38 8 [(⟨0, (wordr511v39 - sumC bankr511), bankr511⟩ : St)] (by decide +kernel) (by simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, childrenr511, childRejectr511, Nat.reduceAdd] using groupr511)
  simpa only [List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_true', Nat.reduceAdd] using h

lemma root511 : BankReject 33554431 26983786 11 [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208] := by
  intro zs hlen hpor
  apply rejectFixed (zs := zs) layoutr511 (ball_cons (subForOf (t := [992, 31744, 1015808, 2164802, 4329604, 8659208]) (by decide +kernel) lowers49v462v6) (ball_cons (subForOf (t := [31744, 1015808, 32505856, 1082401, 4329604, 8659208]) (by decide +kernel) lowers67v444v6) (ball_cons (subForOf (t := [992, 1015808, 32505856, 4329604, 8659208]) (by decide +kernel) lowers101v410v5) (ball_cons (subForOf (t := [31, 992, 32505856, 1082401, 2164802, 8659208]) (by decide +kernel) lowers140v371v6) (ball_cons (subForOf (t := [31, 992, 1015808, 1082401, 2164802, 8659208]) (by decide +kernel) lowers148v363v6) (ball_cons (subForOf (t := [31, 1015808, 32505856, 2164802, 8659208]) (by decide +kernel) lowers166v345v5) (ball_cons (subForOf (t := [31744, 1015808, 2164802, 8659208]) (by decide +kernel) lowers179v332v4) (ball_cons (subForOf (t := [31744, 1015808, 32505856, 1082401, 8659208]) (by decide +kernel) lowers195v316v5) (ball_cons (subForOf (t := [31744, 1015808, 1082401, 8659208]) (by decide +kernel) lowers211v300v4) (ball_cons (subForOf (t := [992, 31744, 32505856, 2164802, 4329604]) (by decide +kernel) lowers297v214v6) (ball_cons (subForOf (t := [31, 32505856, 2164802, 4329604]) (by decide +kernel) lowers302v209v4) (ball_cons (subForOf (t := [31, 31744, 1015808, 32505856, 1082401, 2164802]) (by decide +kernel) lowers386v125v6) (ball_cons (subForOf (t := [31, 31744, 32505856, 1082401, 2164802]) (by decide +kernel) lowers394v117v5) (ball_cons (subForOf (t := [31744, 1015808, 32505856, 2164802]) (by decide +kernel) lowers419v92v4) ball_nil)))))))))))))) (l := bankr511) (fun _ h => h) (by decide +kernel) _ hlen numr511
  exact hpor

lemma root751 : BankReject 33554431 26983786 11 [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 17318416] := by
  intro zs hlen hpor
  apply rejectFlat (M' := 28141568) (k := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ hpor hlen
  exact subForOf (by decide +kernel) lowerr751

lemma root759 : BankReject 33554431 26983786 11 [31, 992, 31744, 32505856, 1082401, 2164802, 4329604, 17318416] := by
  intro zs hlen hpor
  apply rejectFlat (M' := 30278528) (k := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ hpor hlen
  exact subForOf (by decide +kernel) lowerr759

lemma root763 : BankReject 33554431 26983786 11 [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416] := by
  intro zs hlen hpor
  apply rejectFlat (M' := 28141568) (k := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ hpor hlen
  exact subForOf (by decide +kernel) lowerr763

lemma root765 : BankReject 33554431 26983786 11 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416] := by
  intro zs hlen hpor
  apply rejectFlat (M' := 28115776) (k := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ hpor hlen
  exact subForOf (by decide +kernel) lowerr765

lemma root766 : BankReject 33554431 26983786 11 [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416] := by
  intro zs hlen hpor
  apply rejectFlat (M' := 11894795) (k := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ hpor hlen
  exact subForOf (by decide +kernel) lowerr766

lemma root767 : BankReject 33554431 26983786 11 [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416] := by
  intro zs hlen hpor
  apply rejectFlat (M' := 32441280) (k := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ hpor hlen
  exact subForOf (by decide +kernel) lowerr767

lemma root879 : BankReject 33554431 26983786 11 [31, 992, 31744, 1015808, 1082401, 2164802, 8659208, 17318416] := by
  intro zs hlen hpor
  apply rejectFlat (M' := 24141559) (k := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ hpor hlen
  exact subForOf (by decide +kernel) lowerr879

lemma root887 : BankReject 33554431 26983786 11 [31, 992, 31744, 32505856, 1082401, 2164802, 8659208, 17318416] := by
  intro zs hlen hpor
  apply rejectFlat (M' := 30306304) (k := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ hpor hlen
  exact subForOf (by decide +kernel) lowerr887

lemma root891 : BankReject 33554431 26983786 11 [31, 992, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416] := by
  intro zs hlen hpor
  apply rejectFlat (M' := 30306304) (k := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ hpor hlen
  exact subForOf (by decide +kernel) lowerr891

lemma root893 : BankReject 33554431 26983786 11 [31, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416] := by
  intro zs hlen hpor
  apply rejectFlat (M' := 32472000) (k := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ hpor hlen
  exact subForOf (by decide +kernel) lowerr893

lemma root894 : BankReject 33554431 26983786 11 [992, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416] := by
  intro zs hlen hpor
  apply rejectFlat (M' := 32471070) (k := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ hpor hlen
  exact subForOf (by decide +kernel) lowerr894

def wordr895v0 : ℕ := (Nat.lor ((Nat.lor (897 <<< 64) 0xc0e070381c0e0703) <<< 64) 0x81c0e070381c0e07)
def wordr895v1 : ℕ := (Nat.lor ((Nat.lor (897 <<< 64) 0xc0e070381c0e0703) <<< 64) 0x81c0e070381ff1f8)
def wordr895v2 : ℕ := (Nat.lor ((Nat.lor (3078 <<< 64) 0x30180c06030180c) <<< 64) 0x6030180c0603018)
def wordr895v3 : ℕ := (Nat.lor ((Nat.lor (3078 <<< 64) 0x30180c06030180c) <<< 64) 0x6031e7f3f9c3018)
def wordr895v4 : ℕ := (Nat.lor (131071 <<< 64) 0xffffe00000000000)
def wordr895v5 : ℕ := (Nat.lor ((Nat.lor (4104 <<< 64) 0x402010080402010) <<< 64) 0x804020100804020)
def wordr895v6 : ℕ := (Nat.lor (122863 <<< 64) 0xf7fbe00000000000)
def wordr895v7 : ℕ := (Nat.lor ((Nat.lor (4104 <<< 64) 0x40201008041dfef) <<< 64) 0xf7fbe20100804020)
def wordr895v8 : ℕ := (Nat.lor (0x1ffffffffe0000 <<< 64) 0)
def wordr895v9 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x804020100804020) <<< 64) 0x1008040201008040)
def wordr895v10 : ℕ := (Nat.lor (0x1bfdfeff7e0000 <<< 64) 0)
def wordr895v11 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x81bfdfeff7e4020) <<< 64) 0x1008040201008040)
def wordr895v12 : ℕ := (Nat.lor ((Nat.lor (65535 <<< 64) 0xffe0000000000000) <<< 64) 0)
def wordr895v13 : ℕ := (Nat.lor ((Nat.lor (49248 <<< 64) 0x30180c06030180c0) <<< 64) 0x6030180c06030180)
def wordr895v14 : ℕ := (Nat.lor ((Nat.lor (16287 <<< 64) 0xcfe0000000000000) <<< 64) 0)
def wordr895v15 : ℕ := (Nat.lor ((Nat.lor (16287 <<< 64) 0xcff80c06030180c0) <<< 64) 0x6030180c06030180)
def wordr895v16 : ℕ := (Nat.lor (0x3fe0000003fe0000 <<< 64) 0x3fe00007fc0000)
def wordr895v17 : ℕ := (Nat.lor ((Nat.lor (128 <<< 64) 0x4020100804020100) <<< 64) 0x8040201008040201)
def wordr895v18 : ℕ := (Nat.lor (0x3fc0000003fc0000 <<< 64) 0x3fc00007f80000)
def wordr895v19 : ℕ := (Nat.lor ((Nat.lor (128 <<< 64) 0x7fc0100807fc0100) <<< 64) 0x807fc0100ff80201)
def wordr895v20 : ℕ := (Nat.lor (0x7fc000000 <<< 64) 0x7fc0000ff80001ff)
def wordr895v21 : ℕ := (Nat.lor ((Nat.lor (16416 <<< 64) 0x1008040201008040) <<< 64) 0x2010080402010080)
def wordr895v22 : ℕ := (Nat.lor (0x5fc000000 <<< 64) 0x5fc0000bf800017f)
def wordr895v23 : ℕ := (Nat.lor ((Nat.lor (16416 <<< 64) 0x10080405fd008040) <<< 64) 0x5fd0080bfa01017f)
def wordr895v24 : ℕ := (Nat.lor ((Nat.lor (127 <<< 64) 0xc00000000001ff00) <<< 64) 0x1ff00003fe00)
def wordr895v25 : ℕ := (Nat.lor ((Nat.lor (111 <<< 64) 0xc00000000001bf00) <<< 64) 0x1bf000037e00)
def wordr895v26 : ℕ := (Nat.lor ((Nat.lor (8303 <<< 64) 0xc80402010081bf20) <<< 64) 0x10081bf201037e40)
def wordr895v27 : ℕ := (Nat.lor ((Nat.lor (65408 <<< 64) 0x1ff00000000000) <<< 64) 0)
def wordr895v28 : ℕ := (Nat.lor ((Nat.lor (6669 <<< 64) 0x68341a0d068341a) <<< 64) 0xd068341a0d06834)
def wordr895v29 : ℕ := (Nat.lor ((Nat.lor (58752 <<< 64) 0x1cb00000000000) <<< 64) 0)
def wordr895v30 : ℕ := (Nat.lor ((Nat.lor (58765 <<< 64) 0x69cb1a0d068341a) <<< 64) 0xd068341a0d06834)
def wordr895v31 : ℕ := (Nat.lor ((Nat.lor (65535 <<< 64) 0xffffffffffffffff) <<< 64) 0xffffffffffffffff)
def bankr895 : List W := [⟨31, 262143, wordr895v0, 258552, wordr895v1, 64, 0, 64⟩, ⟨992, 0x1ffffffc0000, wordr895v2, 0x1e7f3f9c0000, wordr895v3, 0x41041001, 0, 0x41041001⟩, ⟨31744, wordr895v4, wordr895v5, wordr895v6, wordr895v7, 0x40001001, 0, 0x40001001⟩, ⟨0xf8000, wordr895v8, wordr895v9, wordr895v10, wordr895v11, 0, 0, 0⟩, ⟨0x1f00000, wordr895v12, wordr895v13, wordr895v14, wordr895v15, 0, 0, 0⟩, ⟨0x108421, wordr895v16, wordr895v17, wordr895v18, wordr895v19, 4160, 0, 4160⟩, ⟨0x210842, wordr895v20, wordr895v21, wordr895v22, wordr895v23, 262144, 0, 262144⟩, ⟨0x842108, wordr895v24, wordr895v9, wordr895v25, wordr895v26, 0, 0, 0⟩, ⟨0x1084210, wordr895v27, wordr895v28, wordr895v29, wordr895v30, 0x41000000, 0, 0x41000000⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr895 : checkFor [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416] 33554431 26983786 6570645 wordr895v31 0x820820820 0x8e28a38a2 11 [(33521695, 9), (32472000, 9), (32440350, 8), (31388701, 9), (16235535, 9), (16220175, 8)] bankr895 = true := by decide +kernel

def childrenr895 : List St := kidsL 33554431 wordr895v31 0x820820820 10 (⟨0, (0x8e28a38a2 - sumC bankr895), bankr895⟩ : St)

abbrev childRejectr895 (s : St) : Bool := !noptF 33554431 26983786 6570645 wordr895v31 0x820820820 10 s.ls s.pz s.ws

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr895v0 : ((childrenr895.drop 0).take 3).all childRejectr895 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr895v1 : ((childrenr895.drop 3).take 4).all childRejectr895 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr895v2 : ((childrenr895.drop 7).take 4).all childRejectr895 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr895v3 : ((childrenr895.drop 11).take 1).all childRejectr895 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr895v4 : ((childrenr895.drop 12).take 5).all childRejectr895 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr895v5 : ((childrenr895.drop 17).take 2).all childRejectr895 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr895v6 : ((childrenr895.drop 19).take 6).all childRejectr895 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr895v7 : (childrenr895.drop 25).all childRejectr895 = true := by decide +kernel

lemma groupr895 : childrenr895.all childRejectr895 = true := by
  apply all_first childrenr895 childRejectr895 3 bandr895v0
  apply all_next childrenr895 childRejectr895 3 4 bandr895v1
  apply all_next childrenr895 childRejectr895 7 4 bandr895v2
  apply all_next childrenr895 childRejectr895 11 1 bandr895v3
  apply all_next childrenr895 childRejectr895 12 5 bandr895v4
  apply all_next childrenr895 childRejectr895 17 2 bandr895v5
  apply all_next childrenr895 childRejectr895 19 6 bandr895v6
  exact bandr895v7

lemma numr895 : noptF 33554431 26983786 6570645 wordr895v31 0x820820820 11 0 (0x8e28a38a2 - sumC bankr895) bankr895 = false := by
  have h := expand_refute 33554431 26983786 6570645 wordr895v31 0x820820820 8 [(⟨0, (0x8e28a38a2 - sumC bankr895), bankr895⟩ : St)] (by decide +kernel) (by simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, childrenr895, childRejectr895, Nat.reduceAdd] using groupr895)
  simpa only [List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_true', Nat.reduceAdd] using h

lemma root895 : BankReject 33554431 26983786 11 [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416] := by
  intro zs hlen hpor
  apply rejectFixed (zs := zs) layoutr895 (ball_cons (subForOf (t := [31, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416]) (by decide +kernel) lowers6v889v8) (ball_cons (subForOf (t := [992, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416]) (by decide +kernel) lowers33v990v8) (ball_cons (subForOf (t := [31, 1015808, 32505856, 2164802, 8659208, 17318416]) (by decide +kernel) lowers38v857v7) (ball_cons (subForOf (t := [31, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416]) (by decide +kernel) lowers66v957v8) (ball_cons (subForOf (t := [31, 31744, 1015808, 32505856, 1082401, 2164802, 8659208]) (by decide +kernel) lowers514v381v8) (ball_cons (subForOf (t := [31, 1015808, 32505856, 1082401, 2164802, 8659208]) (by decide +kernel) lowers518v377v7) ball_nil)))))) (l := bankr895) (fun _ h => h) (by decide +kernel) _ hlen numr895
  exact hpor

lemma root943 : BankReject 33554431 26983786 11 [31, 992, 31744, 1015808, 1082401, 4329604, 8659208, 17318416] := by
  intro zs hlen hpor
  apply rejectFlat (M' := 19942419) (k := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ hpor hlen
  exact subForOf (by decide +kernel) lowerr943

lemma root951 : BankReject 33554431 26983786 11 [31, 992, 31744, 32505856, 1082401, 4329604, 8659208, 17318416] := by
  intro zs hlen hpor
  apply rejectFlat (M' := 28141568) (k := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ hpor hlen
  exact subForOf (by decide +kernel) lowerr951

lemma root955 : BankReject 33554431 26983786 11 [31, 992, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416] := by
  intro zs hlen hpor
  apply rejectFlat (M' := 28141568) (k := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ hpor hlen
  exact subForOf (by decide +kernel) lowerr955

lemma root957 : BankReject 33554431 26983786 11 [31, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416] := by
  intro zs hlen hpor
  apply rejectFlat (M' := 28115776) (k := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ hpor hlen
  exact subForOf (by decide +kernel) lowerr957

lemma root958 : BankReject 33554431 26983786 11 [992, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416] := by
  intro zs hlen hpor
  apply rejectFlat (M' := 11894795) (k := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ hpor hlen
  exact subForOf (by decide +kernel) lowerr958

def wordr959v0 : ℕ := (Nat.lor ((Nat.lor (897 <<< 64) 0xc0e070381c0e0703) <<< 64) 0x81c0e070381c0e07)
def wordr959v1 : ℕ := (Nat.lor ((Nat.lor (897 <<< 64) 0xc0e070381c0e0703) <<< 64) 0x81c0e070381ff1f8)
def wordr959v2 : ℕ := (Nat.lor ((Nat.lor (3078 <<< 64) 0x30180c06030180c) <<< 64) 0x6030180c0603018)
def wordr959v3 : ℕ := (Nat.lor ((Nat.lor (3078 <<< 64) 0x30180c06030180c) <<< 64) 0x6031e7f3f9c3018)
def wordr959v4 : ℕ := (Nat.lor (131071 <<< 64) 0xffffe00000000000)
def wordr959v5 : ℕ := (Nat.lor ((Nat.lor (4104 <<< 64) 0x402010080402010) <<< 64) 0x804020100804020)
def wordr959v6 : ℕ := (Nat.lor (122863 <<< 64) 0xf7fbe00000000000)
def wordr959v7 : ℕ := (Nat.lor ((Nat.lor (4104 <<< 64) 0x40201008041dfef) <<< 64) 0xf7fbe20100804020)
def wordr959v8 : ℕ := (Nat.lor (0x1ffffffffe0000 <<< 64) 0)
def wordr959v9 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x804020100804020) <<< 64) 0x1008040201008040)
def wordr959v10 : ℕ := (Nat.lor (0x1bfdfeff7e0000 <<< 64) 0)
def wordr959v11 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x81bfdfeff7e4020) <<< 64) 0x1008040201008040)
def wordr959v12 : ℕ := (Nat.lor ((Nat.lor (65535 <<< 64) 0xffe0000000000000) <<< 64) 0)
def wordr959v13 : ℕ := (Nat.lor ((Nat.lor (49248 <<< 64) 0x30180c06030180c0) <<< 64) 0x6030180c06030180)
def wordr959v14 : ℕ := (Nat.lor ((Nat.lor (16287 <<< 64) 0xcfe0000000000000) <<< 64) 0)
def wordr959v15 : ℕ := (Nat.lor ((Nat.lor (16287 <<< 64) 0xcff80c06030180c0) <<< 64) 0x6030180c06030180)
def wordr959v16 : ℕ := (Nat.lor (0x3fe0000003fe0000 <<< 64) 0x3fe00007fc0000)
def wordr959v17 : ℕ := (Nat.lor ((Nat.lor (128 <<< 64) 0x4020100804020100) <<< 64) 0x8040201008040201)
def wordr959v18 : ℕ := (Nat.lor (0x3fc0000003fc0000 <<< 64) 0x3fc00007f80000)
def wordr959v19 : ℕ := (Nat.lor ((Nat.lor (128 <<< 64) 0x7fc0100807fc0100) <<< 64) 0x807fc0100ff80201)
def wordr959v20 : ℕ := (Nat.lor (0xff8000000ff <<< 64) 0x8000000000000000)
def wordr959v21 : ℕ := (Nat.lor ((Nat.lor (34114 <<< 64) 0xa150a8542a150a85) <<< 64) 0x42a150a8542a150a)
def wordr959v22 : ℕ := (Nat.lor (0x7a80000007a <<< 64) 0x8000000000000000)
def wordr959v23 : ℕ := (Nat.lor ((Nat.lor (34114 <<< 64) 0xa150a7ac2a150a7a) <<< 64) 0xc2a150a8542a150a)
def wordr959v24 : ℕ := (Nat.lor ((Nat.lor (127 <<< 64) 0xc00000000001ff00) <<< 64) 0x1ff00003fe00)
def wordr959v25 : ℕ := (Nat.lor ((Nat.lor (111 <<< 64) 0xc00000000001bf00) <<< 64) 0x1bf000037e00)
def wordr959v26 : ℕ := (Nat.lor ((Nat.lor (8303 <<< 64) 0xc80402010081bf20) <<< 64) 0x10081bf201037e40)
def wordr959v27 : ℕ := (Nat.lor ((Nat.lor (65408 <<< 64) 0x1ff00000000000) <<< 64) 0)
def wordr959v28 : ℕ := (Nat.lor ((Nat.lor (6669 <<< 64) 0x68341a0d068341a) <<< 64) 0xd068341a0d06834)
def wordr959v29 : ℕ := (Nat.lor ((Nat.lor (58752 <<< 64) 0x1cb00000000000) <<< 64) 0)
def wordr959v30 : ℕ := (Nat.lor ((Nat.lor (58765 <<< 64) 0x69cb1a0d068341a) <<< 64) 0xd068341a0d06834)
def wordr959v31 : ℕ := (Nat.lor ((Nat.lor (65535 <<< 64) 0xffffffffffffffff) <<< 64) 0xffffffffffffffff)
def bankr959 : List W := [⟨31, 262143, wordr959v0, 258552, wordr959v1, 1, 0, 1⟩, ⟨992, 0x1ffffffc0000, wordr959v2, 0x1e7f3f9c0000, wordr959v3, 4160, 0, 4160⟩, ⟨31744, wordr959v4, wordr959v5, wordr959v6, wordr959v7, 0x1040000, 0, 0x1040000⟩, ⟨0xf8000, wordr959v8, wordr959v9, wordr959v10, wordr959v11, 64, 0, 64⟩, ⟨0x1f00000, wordr959v12, wordr959v13, wordr959v14, wordr959v15, 0, 0, 0⟩, ⟨0x108421, wordr959v16, wordr959v17, wordr959v18, wordr959v19, 1, 0, 1⟩, ⟨0x421084, wordr959v20, wordr959v21, wordr959v22, wordr959v23, 266304, 0, 266304⟩, ⟨0x842108, wordr959v24, wordr959v9, wordr959v25, wordr959v26, 266240, 0, 266240⟩, ⟨0x1084210, wordr959v27, wordr959v28, wordr959v29, wordr959v30, 0x1000000, 0, 0x1000000⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr959 : checkFor [31, 992, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416] 33554431 26983786 6570645 wordr959v31 0x20820820 0x228e38e2 11 [(32472000, 9), (28339227, 8), (20565011, 8), (20546163, 8), (16220655, 9)] bankr959 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numr959 : noptF 33554431 26983786 6570645 wordr959v31 0x20820820 11 0 (0x228e38e2 - sumC bankr959) bankr959 = false := by decide +kernel

lemma root959 : BankReject 33554431 26983786 11 [31, 992, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416] := by
  intro zs hlen hpor
  apply rejectFixed (zs := zs) layoutr959 (ball_cons (subForOf (t := [992, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416]) (by decide +kernel) lowers33v990v8) (ball_cons (subForOf (t := [31, 31744, 32505856, 1082401, 8659208, 17318416]) (by decide +kernel) lowers138v821v7) (ball_cons (subForOf (t := [31, 31744, 1015808, 32505856, 1082401, 17318416]) (by decide +kernel) lowers386v573v7) (ball_cons (subForOf (t := [31, 992, 1015808, 32505856, 1082401, 17318416]) (by decide +kernel) lowers388v571v7) (ball_cons (subForOf (t := [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208]) (by decide +kernel) lowers516v507v8) ball_nil))))) (l := bankr959) (fun _ h => h) (by decide +kernel) _ hlen numr959
  exact hpor

lemma root975 : BankReject 33554431 26983786 11 [31, 992, 31744, 1015808, 2164802, 4329604, 8659208, 17318416] := by
  intro zs hlen hpor
  apply rejectFlat (M' := 11894795) (k := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ hpor hlen
  exact subForOf (by decide +kernel) lowerr975

lemma root983 : BankReject 33554431 26983786 11 [31, 992, 31744, 32505856, 2164802, 4329604, 8659208, 17318416] := by
  intro zs hlen hpor
  apply rejectFlat (M' := 11894795) (k := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ hpor hlen
  exact subForOf (by decide +kernel) lowerr983

lemma root987 : BankReject 33554431 26983786 11 [31, 992, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416] := by
  intro zs hlen hpor
  apply rejectFlat (M' := 24141559) (k := 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ hpor hlen
  exact subForOf (by decide +kernel) lowerr987

def wordr989v0 : ℕ := (Nat.lor ((Nat.lor (897 <<< 64) 0xc0e070381c0e0703) <<< 64) 0x81c0e070381c0e07)
def wordr989v1 : ℕ := (Nat.lor ((Nat.lor (897 <<< 64) 0xc0e070381c0e0703) <<< 64) 0x81c0e070381ff1f8)
def wordr989v2 : ℕ := (Nat.lor (131071 <<< 64) 0xffffe00000000000)
def wordr989v3 : ℕ := (Nat.lor ((Nat.lor (4104 <<< 64) 0x402010080402010) <<< 64) 0x804020100804020)
def wordr989v4 : ℕ := (Nat.lor (122863 <<< 64) 0xf7fbe00000000000)
def wordr989v5 : ℕ := (Nat.lor ((Nat.lor (4104 <<< 64) 0x40201008041dfef) <<< 64) 0xf7fbe20100804020)
def wordr989v6 : ℕ := (Nat.lor (0x1ffffffffe0000 <<< 64) 0)
def wordr989v7 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x804020100804020) <<< 64) 0x1008040201008040)
def wordr989v8 : ℕ := (Nat.lor (0x1bfdfeff7e0000 <<< 64) 0)
def wordr989v9 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x81bfdfeff7e4020) <<< 64) 0x1008040201008040)
def wordr989v10 : ℕ := (Nat.lor ((Nat.lor (65535 <<< 64) 0xffe0000000000000) <<< 64) 0)
def wordr989v11 : ℕ := (Nat.lor ((Nat.lor (49248 <<< 64) 0x30180c06030180c0) <<< 64) 0x6030180c06030180)
def wordr989v12 : ℕ := (Nat.lor ((Nat.lor (16287 <<< 64) 0xcfe0000000000000) <<< 64) 0)
def wordr989v13 : ℕ := (Nat.lor ((Nat.lor (16287 <<< 64) 0xcff80c06030180c0) <<< 64) 0x6030180c06030180)
def wordr989v14 : ℕ := (Nat.lor (0x7fc000000 <<< 64) 0x7fc0000ff80001ff)
def wordr989v15 : ℕ := (Nat.lor ((Nat.lor (16416 <<< 64) 0x1008040201008040) <<< 64) 0x2010080402010080)
def wordr989v16 : ℕ := (Nat.lor (0x5fc000000 <<< 64) 0x5fc0000bf800017f)
def wordr989v17 : ℕ := (Nat.lor ((Nat.lor (16416 <<< 64) 0x10080405fd008040) <<< 64) 0x5fd0080bfa01017f)
def wordr989v18 : ℕ := (Nat.lor (0xff8000000ff <<< 64) 0x8000000000000000)
def wordr989v19 : ℕ := (Nat.lor ((Nat.lor (34114 <<< 64) 0xa150a8542a150a85) <<< 64) 0x42a150a8542a150a)
def wordr989v20 : ℕ := (Nat.lor (0x7a80000007a <<< 64) 0x8000000000000000)
def wordr989v21 : ℕ := (Nat.lor ((Nat.lor (34114 <<< 64) 0xa150a7ac2a150a7a) <<< 64) 0xc2a150a8542a150a)
def wordr989v22 : ℕ := (Nat.lor ((Nat.lor (127 <<< 64) 0xc00000000001ff00) <<< 64) 0x1ff00003fe00)
def wordr989v23 : ℕ := (Nat.lor ((Nat.lor (111 <<< 64) 0xc00000000001bf00) <<< 64) 0x1bf000037e00)
def wordr989v24 : ℕ := (Nat.lor ((Nat.lor (8303 <<< 64) 0xc80402010081bf20) <<< 64) 0x10081bf201037e40)
def wordr989v25 : ℕ := (Nat.lor ((Nat.lor (65408 <<< 64) 0x1ff00000000000) <<< 64) 0)
def wordr989v26 : ℕ := (Nat.lor ((Nat.lor (6669 <<< 64) 0x68341a0d068341a) <<< 64) 0xd068341a0d06834)
def wordr989v27 : ℕ := (Nat.lor ((Nat.lor (58752 <<< 64) 0x1cb00000000000) <<< 64) 0)
def wordr989v28 : ℕ := (Nat.lor ((Nat.lor (58765 <<< 64) 0x69cb1a0d068341a) <<< 64) 0xd068341a0d06834)
def wordr989v29 : ℕ := (Nat.lor ((Nat.lor (65535 <<< 64) 0xffffffffffffffff) <<< 64) 0xffffffffffffffff)
def bankr989 : List W := [⟨31, 262143, wordr989v0, 258552, wordr989v1, 1, 0, 1⟩, ⟨31744, wordr989v2, wordr989v3, wordr989v4, wordr989v5, 266305, 0, 266305⟩, ⟨0xf8000, wordr989v6, wordr989v7, wordr989v8, wordr989v9, 4160, 0, 4160⟩, ⟨0x1f00000, wordr989v10, wordr989v11, wordr989v12, wordr989v13, 262144, 0, 262144⟩, ⟨0x210842, wordr989v14, wordr989v15, wordr989v16, wordr989v17, 262144, 0, 262144⟩, ⟨0x421084, wordr989v18, wordr989v19, wordr989v20, wordr989v21, 4097, 0, 4097⟩, ⟨0x842108, wordr989v22, wordr989v7, wordr989v23, wordr989v24, 4160, 0, 4160⟩, ⟨0x1084210, wordr989v25, wordr989v26, wordr989v27, wordr989v28, 262144, 0, 262144⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr989 : checkFor [31, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416] 33554431 26983786 6570645 wordr989v29 0x820820 0x9248e3 11 [(29197152, 8), (24118007, 8), (19923571, 7), (426413, 7)] bankr989 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numr989 : noptF 33554431 26983786 6570645 wordr989v29 0x820820 11 0 (0x9248e3 - sumC bankr989) bankr989 = false := by decide +kernel

lemma root989 : BankReject 33554431 26983786 11 [31, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416] := by
  intro zs hlen hpor
  apply rejectFixed (zs := zs) layoutr989 (ball_cons (subForOf (t := [1015808, 32505856, 2164802, 8659208, 17318416]) (by decide +kernel) lowers133v856v7) (ball_cons (subForOf (t := [31, 32505856, 2164802, 4329604, 17318416]) (by decide +kernel) lowers268v721v7) (ball_cons (subForOf (t := [31, 32505856, 2164802, 17318416]) (by decide +kernel) lowers396v593v6) (ball_cons (subForOf (t := [31, 1015808, 4329604, 8659208]) (by decide +kernel) lowers596v393v6) ball_nil)))) (l := bankr989) (fun _ h => h) (by decide +kernel) _ hlen numr989
  exact hpor

def wordr990v0 : ℕ := (Nat.lor ((Nat.lor (3078 <<< 64) 0x30180c06030180c) <<< 64) 0x6030180c0603018)
def wordr990v1 : ℕ := (Nat.lor ((Nat.lor (3078 <<< 64) 0x30180c06030180c) <<< 64) 0x6031e7f3f9c3018)
def wordr990v2 : ℕ := (Nat.lor (131071 <<< 64) 0xffffe00000000000)
def wordr990v3 : ℕ := (Nat.lor ((Nat.lor (4104 <<< 64) 0x402010080402010) <<< 64) 0x804020100804020)
def wordr990v4 : ℕ := (Nat.lor (122863 <<< 64) 0xf7fbe00000000000)
def wordr990v5 : ℕ := (Nat.lor ((Nat.lor (4104 <<< 64) 0x40201008041dfef) <<< 64) 0xf7fbe20100804020)
def wordr990v6 : ℕ := (Nat.lor (0x1ffffffffe0000 <<< 64) 0)
def wordr990v7 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x804020100804020) <<< 64) 0x1008040201008040)
def wordr990v8 : ℕ := (Nat.lor (0x1bfdfeff7e0000 <<< 64) 0)
def wordr990v9 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x81bfdfeff7e4020) <<< 64) 0x1008040201008040)
def wordr990v10 : ℕ := (Nat.lor ((Nat.lor (65535 <<< 64) 0xffe0000000000000) <<< 64) 0)
def wordr990v11 : ℕ := (Nat.lor ((Nat.lor (49248 <<< 64) 0x30180c06030180c0) <<< 64) 0x6030180c06030180)
def wordr990v12 : ℕ := (Nat.lor ((Nat.lor (16287 <<< 64) 0xcfe0000000000000) <<< 64) 0)
def wordr990v13 : ℕ := (Nat.lor ((Nat.lor (16287 <<< 64) 0xcff80c06030180c0) <<< 64) 0x6030180c06030180)
def wordr990v14 : ℕ := (Nat.lor (0x7fc000000 <<< 64) 0x7fc0000ff80001ff)
def wordr990v15 : ℕ := (Nat.lor ((Nat.lor (16416 <<< 64) 0x1008040201008040) <<< 64) 0x2010080402010080)
def wordr990v16 : ℕ := (Nat.lor (0x5fc000000 <<< 64) 0x5fc0000bf800017f)
def wordr990v17 : ℕ := (Nat.lor ((Nat.lor (16416 <<< 64) 0x10080405fd008040) <<< 64) 0x5fd0080bfa01017f)
def wordr990v18 : ℕ := (Nat.lor (0xff8000000ff <<< 64) 0x8000000000000000)
def wordr990v19 : ℕ := (Nat.lor ((Nat.lor (34114 <<< 64) 0xa150a8542a150a85) <<< 64) 0x42a150a8542a150a)
def wordr990v20 : ℕ := (Nat.lor (0x7a80000007a <<< 64) 0x8000000000000000)
def wordr990v21 : ℕ := (Nat.lor ((Nat.lor (34114 <<< 64) 0xa150a7ac2a150a7a) <<< 64) 0xc2a150a8542a150a)
def wordr990v22 : ℕ := (Nat.lor ((Nat.lor (127 <<< 64) 0xc00000000001ff00) <<< 64) 0x1ff00003fe00)
def wordr990v23 : ℕ := (Nat.lor ((Nat.lor (111 <<< 64) 0xc00000000001bf00) <<< 64) 0x1bf000037e00)
def wordr990v24 : ℕ := (Nat.lor ((Nat.lor (8303 <<< 64) 0xc80402010081bf20) <<< 64) 0x10081bf201037e40)
def wordr990v25 : ℕ := (Nat.lor ((Nat.lor (65408 <<< 64) 0x1ff00000000000) <<< 64) 0)
def wordr990v26 : ℕ := (Nat.lor ((Nat.lor (6669 <<< 64) 0x68341a0d068341a) <<< 64) 0xd068341a0d06834)
def wordr990v27 : ℕ := (Nat.lor ((Nat.lor (58752 <<< 64) 0x1cb00000000000) <<< 64) 0)
def wordr990v28 : ℕ := (Nat.lor ((Nat.lor (58765 <<< 64) 0x69cb1a0d068341a) <<< 64) 0xd068341a0d06834)
def wordr990v29 : ℕ := (Nat.lor ((Nat.lor (65535 <<< 64) 0xffffffffffffffff) <<< 64) 0xffffffffffffffff)
def bankr990 : List W := [⟨992, 0x1ffffffc0000, wordr990v0, 0x1e7f3f9c0000, wordr990v1, 1, 0, 1⟩, ⟨31744, wordr990v2, wordr990v3, wordr990v4, wordr990v5, 0x1001000, 0, 0x1001000⟩, ⟨0xf8000, wordr990v6, wordr990v7, wordr990v8, wordr990v9, 262144, 0, 262144⟩, ⟨0x1f00000, wordr990v10, wordr990v11, wordr990v12, wordr990v13, 64, 0, 64⟩, ⟨0x210842, wordr990v14, wordr990v15, wordr990v16, wordr990v17, 65, 0, 65⟩, ⟨0x421084, wordr990v18, wordr990v19, wordr990v20, wordr990v21, 4096, 0, 4096⟩, ⟨0x842108, wordr990v22, wordr990v7, wordr990v23, wordr990v24, 262144, 0, 262144⟩, ⟨0x1084210, wordr990v25, wordr990v26, wordr990v27, wordr990v28, 0x1000000, 0, 0x1000000⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr990 : checkFor [992, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416] 33554431 26983786 6570645 wordr990v29 0x20820820 0x228a28a2 11 [(31388701, 9), (980925, 9), (29197179, 9), (24141559, 9), (16220655, 9)] bankr990 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numr990 : noptF 33554431 26983786 6570645 wordr990v29 0x20820820 11 0 (0x228a28a2 - sumC bankr990) bankr990 = false := by decide +kernel

lemma root990 : BankReject 33554431 26983786 11 [992, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416] := by
  intro zs hlen hpor
  apply rejectFixed (zs := zs) layoutr990 (ball_cons (subForOf (t := [31, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416]) (by decide +kernel) lowers66v957v8) (ball_cons (subForOf (t := [31, 992, 31744, 1015808, 4329604, 8659208, 17318416]) (by decide +kernel) lowers80v911v8) (ball_cons (subForOf (t := [31, 992, 1015808, 32505856, 2164802, 8659208, 17318416]) (by decide +kernel) lowers132v859v8) (ball_cons (subForOf (t := [992, 31744, 32505856, 1082401, 2164802, 4329604, 17318416]) (by decide +kernel) lowers264v758v8) (ball_cons (subForOf (t := [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208]) (by decide +kernel) lowers516v507v8) ball_nil))))) (l := bankr990) (fun _ h => h) (by decide +kernel) _ hlen numr990
  exact hpor

def wordr991v0 : ℕ := (Nat.lor ((Nat.lor (897 <<< 64) 0xc0e070381c0e0703) <<< 64) 0x81c0e070381c0e07)
def wordr991v1 : ℕ := (Nat.lor ((Nat.lor (897 <<< 64) 0xc0e070381c0e0703) <<< 64) 0x81c0e070381ff1f8)
def wordr991v2 : ℕ := (Nat.lor ((Nat.lor (3078 <<< 64) 0x30180c06030180c) <<< 64) 0x6030180c0603018)
def wordr991v3 : ℕ := (Nat.lor ((Nat.lor (3078 <<< 64) 0x30180c06030180c) <<< 64) 0x6031e7f3f9c3018)
def wordr991v4 : ℕ := (Nat.lor (131071 <<< 64) 0xffffe00000000000)
def wordr991v5 : ℕ := (Nat.lor ((Nat.lor (4104 <<< 64) 0x402010080402010) <<< 64) 0x804020100804020)
def wordr991v6 : ℕ := (Nat.lor (122863 <<< 64) 0xf7fbe00000000000)
def wordr991v7 : ℕ := (Nat.lor ((Nat.lor (4104 <<< 64) 0x40201008041dfef) <<< 64) 0xf7fbe20100804020)
def wordr991v8 : ℕ := (Nat.lor (0x1ffffffffe0000 <<< 64) 0)
def wordr991v9 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x804020100804020) <<< 64) 0x1008040201008040)
def wordr991v10 : ℕ := (Nat.lor (0x1bfdfeff7e0000 <<< 64) 0)
def wordr991v11 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x81bfdfeff7e4020) <<< 64) 0x1008040201008040)
def wordr991v12 : ℕ := (Nat.lor ((Nat.lor (65535 <<< 64) 0xffe0000000000000) <<< 64) 0)
def wordr991v13 : ℕ := (Nat.lor ((Nat.lor (49248 <<< 64) 0x30180c06030180c0) <<< 64) 0x6030180c06030180)
def wordr991v14 : ℕ := (Nat.lor ((Nat.lor (16287 <<< 64) 0xcfe0000000000000) <<< 64) 0)
def wordr991v15 : ℕ := (Nat.lor ((Nat.lor (16287 <<< 64) 0xcff80c06030180c0) <<< 64) 0x6030180c06030180)
def wordr991v16 : ℕ := (Nat.lor (0x7fc000000 <<< 64) 0x7fc0000ff80001ff)
def wordr991v17 : ℕ := (Nat.lor ((Nat.lor (16416 <<< 64) 0x1008040201008040) <<< 64) 0x2010080402010080)
def wordr991v18 : ℕ := (Nat.lor (0x5fc000000 <<< 64) 0x5fc0000bf800017f)
def wordr991v19 : ℕ := (Nat.lor ((Nat.lor (16416 <<< 64) 0x10080405fd008040) <<< 64) 0x5fd0080bfa01017f)
def wordr991v20 : ℕ := (Nat.lor (0xff8000000ff <<< 64) 0x8000000000000000)
def wordr991v21 : ℕ := (Nat.lor ((Nat.lor (34114 <<< 64) 0xa150a8542a150a85) <<< 64) 0x42a150a8542a150a)
def wordr991v22 : ℕ := (Nat.lor (0x7a80000007a <<< 64) 0x8000000000000000)
def wordr991v23 : ℕ := (Nat.lor ((Nat.lor (34114 <<< 64) 0xa150a7ac2a150a7a) <<< 64) 0xc2a150a8542a150a)
def wordr991v24 : ℕ := (Nat.lor ((Nat.lor (127 <<< 64) 0xc00000000001ff00) <<< 64) 0x1ff00003fe00)
def wordr991v25 : ℕ := (Nat.lor ((Nat.lor (111 <<< 64) 0xc00000000001bf00) <<< 64) 0x1bf000037e00)
def wordr991v26 : ℕ := (Nat.lor ((Nat.lor (8303 <<< 64) 0xc80402010081bf20) <<< 64) 0x10081bf201037e40)
def wordr991v27 : ℕ := (Nat.lor ((Nat.lor (65408 <<< 64) 0x1ff00000000000) <<< 64) 0)
def wordr991v28 : ℕ := (Nat.lor ((Nat.lor (6669 <<< 64) 0x68341a0d068341a) <<< 64) 0xd068341a0d06834)
def wordr991v29 : ℕ := (Nat.lor ((Nat.lor (58752 <<< 64) 0x1cb00000000000) <<< 64) 0)
def wordr991v30 : ℕ := (Nat.lor ((Nat.lor (58765 <<< 64) 0x69cb1a0d068341a) <<< 64) 0xd068341a0d06834)
def wordr991v31 : ℕ := (Nat.lor ((Nat.lor (65535 <<< 64) 0xffffffffffffffff) <<< 64) 0xffffffffffffffff)
def bankr991 : List W := [⟨31, 262143, wordr991v0, 258552, wordr991v1, 1, 0, 1⟩, ⟨992, 0x1ffffffc0000, wordr991v2, 0x1e7f3f9c0000, wordr991v3, 64, 0, 64⟩, ⟨31744, wordr991v4, wordr991v5, wordr991v6, wordr991v7, 0x40040000, 0, 0x40040000⟩, ⟨0xf8000, wordr991v8, wordr991v9, wordr991v10, wordr991v11, 0x1000000, 0, 0x1000000⟩, ⟨0x1f00000, wordr991v12, wordr991v13, wordr991v14, wordr991v15, 4096, 0, 4096⟩, ⟨0x210842, wordr991v16, wordr991v17, wordr991v18, wordr991v19, 4160, 0, 4160⟩, ⟨0x421084, wordr991v20, wordr991v21, wordr991v22, wordr991v23, 262144, 0, 262144⟩, ⟨0x842108, wordr991v24, wordr991v9, wordr991v25, wordr991v26, 0x1000000, 0, 0x1000000⟩, ⟨0x1084210, wordr991v27, wordr991v28, wordr991v29, wordr991v30, 0x40000000, 0, 0x40000000⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr991 : checkFor [31, 992, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416] 33554431 26983786 6570645 wordr991v31 0x820820820 0x8a28a28a1 11 [(33554400, 10), (31388701, 9), (980925, 9), (29197179, 9), (24141559, 9), (16220655, 9)] bankr991 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numr991 : noptF 33554431 26983786 6570645 wordr991v31 0x820820820 11 0 (0x8a28a28a1 - sumC bankr991) bankr991 = false := by decide +kernel

lemma root991 : BankReject 33554431 26983786 11 [31, 992, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416] := by
  intro zs hlen hpor
  apply rejectFixed (zs := zs) layoutr991 (ball_cons (subForOf (t := [992, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416]) (by decide +kernel) lowers1v990v9) (ball_cons (subForOf (t := [31, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416]) (by decide +kernel) lowers66v957v8) (ball_cons (subForOf (t := [31, 992, 31744, 1015808, 4329604, 8659208, 17318416]) (by decide +kernel) lowers80v911v8) (ball_cons (subForOf (t := [31, 992, 1015808, 32505856, 2164802, 8659208, 17318416]) (by decide +kernel) lowers132v859v8) (ball_cons (subForOf (t := [31, 992, 31744, 32505856, 2164802, 4329604, 17318416]) (by decide +kernel) lowers264v727v8) (ball_cons (subForOf (t := [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208]) (by decide +kernel) lowers516v507v8) ball_nil)))))) (l := bankr991) (fun _ h => h) (by decide +kernel) _ hlen numr991
  exact hpor

def wordr1007v0 : ℕ := (Nat.lor ((Nat.lor (897 <<< 64) 0xc0e070381c0e0703) <<< 64) 0x81c0e070381c0e07)
def wordr1007v1 : ℕ := (Nat.lor ((Nat.lor (897 <<< 64) 0xc0e070381c0e0703) <<< 64) 0x81c0e070381ff1f8)
def wordr1007v2 : ℕ := (Nat.lor ((Nat.lor (3078 <<< 64) 0x30180c06030180c) <<< 64) 0x6030180c0603018)
def wordr1007v3 : ℕ := (Nat.lor ((Nat.lor (3078 <<< 64) 0x30180c06030180c) <<< 64) 0x6031e7f3f9c3018)
def wordr1007v4 : ℕ := (Nat.lor (131071 <<< 64) 0xffffe00000000000)
def wordr1007v5 : ℕ := (Nat.lor ((Nat.lor (4104 <<< 64) 0x402010080402010) <<< 64) 0x804020100804020)
def wordr1007v6 : ℕ := (Nat.lor (122863 <<< 64) 0xf7fbe00000000000)
def wordr1007v7 : ℕ := (Nat.lor ((Nat.lor (4104 <<< 64) 0x40201008041dfef) <<< 64) 0xf7fbe20100804020)
def wordr1007v8 : ℕ := (Nat.lor (0x1ffffffffe0000 <<< 64) 0)
def wordr1007v9 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x804020100804020) <<< 64) 0x1008040201008040)
def wordr1007v10 : ℕ := (Nat.lor (0x1bfdfeff7e0000 <<< 64) 0)
def wordr1007v11 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x81bfdfeff7e4020) <<< 64) 0x1008040201008040)
def wordr1007v12 : ℕ := (Nat.lor (0x3fe0000003fe0000 <<< 64) 0x3fe00007fc0000)
def wordr1007v13 : ℕ := (Nat.lor ((Nat.lor (128 <<< 64) 0x4020100804020100) <<< 64) 0x8040201008040201)
def wordr1007v14 : ℕ := (Nat.lor (0x3fc0000003fc0000 <<< 64) 0x3fc00007f80000)
def wordr1007v15 : ℕ := (Nat.lor ((Nat.lor (128 <<< 64) 0x7fc0100807fc0100) <<< 64) 0x807fc0100ff80201)
def wordr1007v16 : ℕ := (Nat.lor (0x7fc000000 <<< 64) 0x7fc0000ff80001ff)
def wordr1007v17 : ℕ := (Nat.lor ((Nat.lor (16416 <<< 64) 0x1008040201008040) <<< 64) 0x2010080402010080)
def wordr1007v18 : ℕ := (Nat.lor (0x5fc000000 <<< 64) 0x5fc0000bf800017f)
def wordr1007v19 : ℕ := (Nat.lor ((Nat.lor (16416 <<< 64) 0x10080405fd008040) <<< 64) 0x5fd0080bfa01017f)
def wordr1007v20 : ℕ := (Nat.lor (0xff8000000ff <<< 64) 0x8000000000000000)
def wordr1007v21 : ℕ := (Nat.lor ((Nat.lor (34114 <<< 64) 0xa150a8542a150a85) <<< 64) 0x42a150a8542a150a)
def wordr1007v22 : ℕ := (Nat.lor (0x7a80000007a <<< 64) 0x8000000000000000)
def wordr1007v23 : ℕ := (Nat.lor ((Nat.lor (34114 <<< 64) 0xa150a7ac2a150a7a) <<< 64) 0xc2a150a8542a150a)
def wordr1007v24 : ℕ := (Nat.lor ((Nat.lor (127 <<< 64) 0xc00000000001ff00) <<< 64) 0x1ff00003fe00)
def wordr1007v25 : ℕ := (Nat.lor ((Nat.lor (111 <<< 64) 0xc00000000001bf00) <<< 64) 0x1bf000037e00)
def wordr1007v26 : ℕ := (Nat.lor ((Nat.lor (8303 <<< 64) 0xc80402010081bf20) <<< 64) 0x10081bf201037e40)
def wordr1007v27 : ℕ := (Nat.lor ((Nat.lor (65408 <<< 64) 0x1ff00000000000) <<< 64) 0)
def wordr1007v28 : ℕ := (Nat.lor ((Nat.lor (6669 <<< 64) 0x68341a0d068341a) <<< 64) 0xd068341a0d06834)
def wordr1007v29 : ℕ := (Nat.lor ((Nat.lor (58752 <<< 64) 0x1cb00000000000) <<< 64) 0)
def wordr1007v30 : ℕ := (Nat.lor ((Nat.lor (58765 <<< 64) 0x69cb1a0d068341a) <<< 64) 0xd068341a0d06834)
def wordr1007v31 : ℕ := (Nat.lor ((Nat.lor (65535 <<< 64) 0xffffffffffffffff) <<< 64) 0xffffffffffffffff)
def bankr1007 : List W := [⟨31, 262143, wordr1007v0, 258552, wordr1007v1, 1, 0, 1⟩, ⟨992, 0x1ffffffc0000, wordr1007v2, 0x1e7f3f9c0000, wordr1007v3, 4160, 0, 4160⟩, ⟨31744, wordr1007v4, wordr1007v5, wordr1007v6, wordr1007v7, 262144, 0, 262144⟩, ⟨0xf8000, wordr1007v8, wordr1007v9, wordr1007v10, wordr1007v11, 266305, 0, 266305⟩, ⟨0x108421, wordr1007v12, wordr1007v13, wordr1007v14, wordr1007v15, 65, 0, 65⟩, ⟨0x210842, wordr1007v16, wordr1007v17, wordr1007v18, wordr1007v19, 0, 0, 0⟩, ⟨0x421084, wordr1007v20, wordr1007v21, wordr1007v22, wordr1007v23, 266240, 0, 266240⟩, ⟨0x842108, wordr1007v24, wordr1007v9, wordr1007v25, wordr1007v26, 266305, 0, 266305⟩, ⟨0x1084210, wordr1007v27, wordr1007v28, wordr1007v29, wordr1007v30, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr1007 : checkFor [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208, 17318416] 33554431 26983786 6570645 wordr1007v31 0x820820 0x924924 11 [(23091904, 7), (23091222, 7), (19942419, 7), (19923571, 7)] bankr1007 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma numr1007 : noptF 33554431 26983786 6570645 wordr1007v31 0x820820 11 0 (0x924924 - sumC bankr1007) bankr1007 = false := by decide +kernel

lemma root1007 : BankReject 33554431 26983786 11 [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208, 17318416] := by
  intro zs hlen hpor
  apply rejectFixed (zs := zs) layoutr1007 (ball_cons (subForOf (t := [992, 31744, 2164802, 4329604, 17318416]) (by decide +kernel) lowers297v710v6) (ball_cons (subForOf (t := [31, 31744, 2164802, 4329604, 17318416]) (by decide +kernel) lowers298v709v6) (ball_cons (subForOf (t := [31, 31744, 1082401, 2164802, 17318416]) (by decide +kernel) lowers394v613v6) (ball_cons (subForOf (t := [31, 992, 1082401, 2164802, 17318416]) (by decide +kernel) lowers396v611v6) ball_nil)))) (l := bankr1007) (fun _ h => h) (by decide +kernel) _ hlen numr1007
  exact hpor

lemma root1015 : BankReject 33554431 26983786 11 [31, 992, 31744, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416] := by
  intro zs hlen hpor
  apply rejectFlat (M' := 30306332) (k := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ hpor hlen
  exact subForOf (by decide +kernel) lowerr1015

def wordr1019v0 : ℕ := (Nat.lor ((Nat.lor (897 <<< 64) 0xc0e070381c0e0703) <<< 64) 0x81c0e070381c0e07)
def wordr1019v1 : ℕ := (Nat.lor ((Nat.lor (897 <<< 64) 0xc0e070381c0e0703) <<< 64) 0x81c0e070381ff1f8)
def wordr1019v2 : ℕ := (Nat.lor ((Nat.lor (3078 <<< 64) 0x30180c06030180c) <<< 64) 0x6030180c0603018)
def wordr1019v3 : ℕ := (Nat.lor ((Nat.lor (3078 <<< 64) 0x30180c06030180c) <<< 64) 0x6031e7f3f9c3018)
def wordr1019v4 : ℕ := (Nat.lor (0x1ffffffffe0000 <<< 64) 0)
def wordr1019v5 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x804020100804020) <<< 64) 0x1008040201008040)
def wordr1019v6 : ℕ := (Nat.lor (0x1bfdfeff7e0000 <<< 64) 0)
def wordr1019v7 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x81bfdfeff7e4020) <<< 64) 0x1008040201008040)
def wordr1019v8 : ℕ := (Nat.lor ((Nat.lor (65535 <<< 64) 0xffe0000000000000) <<< 64) 0)
def wordr1019v9 : ℕ := (Nat.lor ((Nat.lor (49248 <<< 64) 0x30180c06030180c0) <<< 64) 0x6030180c06030180)
def wordr1019v10 : ℕ := (Nat.lor ((Nat.lor (16287 <<< 64) 0xcfe0000000000000) <<< 64) 0)
def wordr1019v11 : ℕ := (Nat.lor ((Nat.lor (16287 <<< 64) 0xcff80c06030180c0) <<< 64) 0x6030180c06030180)
def wordr1019v12 : ℕ := (Nat.lor (0x3fe0000003fe0000 <<< 64) 0x3fe00007fc0000)
def wordr1019v13 : ℕ := (Nat.lor ((Nat.lor (128 <<< 64) 0x4020100804020100) <<< 64) 0x8040201008040201)
def wordr1019v14 : ℕ := (Nat.lor (0x3fc0000003fc0000 <<< 64) 0x3fc00007f80000)
def wordr1019v15 : ℕ := (Nat.lor ((Nat.lor (128 <<< 64) 0x7fc0100807fc0100) <<< 64) 0x807fc0100ff80201)
def wordr1019v16 : ℕ := (Nat.lor (0x7fc000000 <<< 64) 0x7fc0000ff80001ff)
def wordr1019v17 : ℕ := (Nat.lor ((Nat.lor (16416 <<< 64) 0x1008040201008040) <<< 64) 0x2010080402010080)
def wordr1019v18 : ℕ := (Nat.lor (0x5fc000000 <<< 64) 0x5fc0000bf800017f)
def wordr1019v19 : ℕ := (Nat.lor ((Nat.lor (16416 <<< 64) 0x10080405fd008040) <<< 64) 0x5fd0080bfa01017f)
def wordr1019v20 : ℕ := (Nat.lor (0xff8000000ff <<< 64) 0x8000000000000000)
def wordr1019v21 : ℕ := (Nat.lor ((Nat.lor (34114 <<< 64) 0xa150a8542a150a85) <<< 64) 0x42a150a8542a150a)
def wordr1019v22 : ℕ := (Nat.lor (0x7a80000007a <<< 64) 0x8000000000000000)
def wordr1019v23 : ℕ := (Nat.lor ((Nat.lor (34114 <<< 64) 0xa150a7ac2a150a7a) <<< 64) 0xc2a150a8542a150a)
def wordr1019v24 : ℕ := (Nat.lor ((Nat.lor (127 <<< 64) 0xc00000000001ff00) <<< 64) 0x1ff00003fe00)
def wordr1019v25 : ℕ := (Nat.lor ((Nat.lor (111 <<< 64) 0xc00000000001bf00) <<< 64) 0x1bf000037e00)
def wordr1019v26 : ℕ := (Nat.lor ((Nat.lor (8303 <<< 64) 0xc80402010081bf20) <<< 64) 0x10081bf201037e40)
def wordr1019v27 : ℕ := (Nat.lor ((Nat.lor (65408 <<< 64) 0x1ff00000000000) <<< 64) 0)
def wordr1019v28 : ℕ := (Nat.lor ((Nat.lor (6669 <<< 64) 0x68341a0d068341a) <<< 64) 0xd068341a0d06834)
def wordr1019v29 : ℕ := (Nat.lor ((Nat.lor (58752 <<< 64) 0x1cb00000000000) <<< 64) 0)
def wordr1019v30 : ℕ := (Nat.lor ((Nat.lor (58765 <<< 64) 0x69cb1a0d068341a) <<< 64) 0xd068341a0d06834)
def wordr1019v31 : ℕ := (Nat.lor ((Nat.lor (65535 <<< 64) 0xffffffffffffffff) <<< 64) 0xffffffffffffffff)
def bankr1019 : List W := [⟨31, 262143, wordr1019v0, 258552, wordr1019v1, 1, 0, 1⟩, ⟨992, 0x1ffffffc0000, wordr1019v2, 0x1e7f3f9c0000, wordr1019v3, 262208, 0, 262208⟩, ⟨0xf8000, wordr1019v4, wordr1019v5, wordr1019v6, wordr1019v7, 0x1000000, 0, 0x1000000⟩, ⟨0x1f00000, wordr1019v8, wordr1019v9, wordr1019v10, wordr1019v11, 4096, 0, 4096⟩, ⟨0x108421, wordr1019v12, wordr1019v13, wordr1019v14, wordr1019v15, 1, 0, 1⟩, ⟨0x210842, wordr1019v16, wordr1019v17, wordr1019v18, wordr1019v19, 4160, 0, 4160⟩, ⟨0x421084, wordr1019v20, wordr1019v21, wordr1019v22, wordr1019v23, 262144, 0, 262144⟩, ⟨0x842108, wordr1019v24, wordr1019v5, wordr1019v25, wordr1019v26, 0x1000000, 0, 0x1000000⟩, ⟨0x1084210, wordr1019v27, wordr1019v28, wordr1019v29, wordr1019v30, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr1019 : checkFor [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416] 33554431 26983786 6570645 wordr1019v31 0x20820820 0x228a28a2 11 [(32472000, 9), (31388701, 9), (980925, 9), (29223963, 9), (24141559, 9)] bankr1019 = true := by decide +kernel

def childrenr1019 : List St := kidsL 33554431 wordr1019v31 0x20820820 10 (⟨0, (0x228a28a2 - sumC bankr1019), bankr1019⟩ : St)

abbrev childRejectr1019 (s : St) : Bool := !noptF 33554431 26983786 6570645 wordr1019v31 0x20820820 10 s.ls s.pz s.ws

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1019v0 : ((childrenr1019.drop 0).take 5).all childRejectr1019 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1019v1 : ((childrenr1019.drop 5).take 5).all childRejectr1019 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1019v2 : ((childrenr1019.drop 10).take 3).all childRejectr1019 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1019v3 : (childrenr1019.drop 13).all childRejectr1019 = true := by decide +kernel

lemma groupr1019 : childrenr1019.all childRejectr1019 = true := by
  apply all_first childrenr1019 childRejectr1019 5 bandr1019v0
  apply all_next childrenr1019 childRejectr1019 5 5 bandr1019v1
  apply all_next childrenr1019 childRejectr1019 10 3 bandr1019v2
  exact bandr1019v3

lemma numr1019 : noptF 33554431 26983786 6570645 wordr1019v31 0x20820820 11 0 (0x228a28a2 - sumC bankr1019) bankr1019 = false := by
  have h := expand_refute 33554431 26983786 6570645 wordr1019v31 0x20820820 8 [(⟨0, (0x228a28a2 - sumC bankr1019), bankr1019⟩ : St)] (by decide +kernel) (by simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, childrenr1019, childRejectr1019, Nat.reduceAdd] using groupr1019)
  simpa only [List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_true', Nat.reduceAdd] using h

lemma root1019 : BankReject 33554431 26983786 11 [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416] := by
  intro zs hlen hpor
  apply rejectFixed (zs := zs) layoutr1019 (ball_cons (subForOf (t := [992, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416]) (by decide +kernel) lowers33v990v8) (ball_cons (subForOf (t := [31, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416]) (by decide +kernel) lowers66v957v8) (ball_cons (subForOf (t := [31, 992, 1015808, 1082401, 4329604, 8659208, 17318416]) (by decide +kernel) lowers80v939v8) (ball_cons (subForOf (t := [31, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416]) (by decide +kernel) lowers130v889v8) (ball_cons (subForOf (t := [31, 992, 32505856, 1082401, 2164802, 4329604, 17318416]) (by decide +kernel) lowers264v755v8) ball_nil))))) (l := bankr1019) (fun _ h => h) (by decide +kernel) _ hlen numr1019
  exact hpor

def wordr1021v0 : ℕ := (Nat.lor ((Nat.lor (897 <<< 64) 0xc0e070381c0e0703) <<< 64) 0x81c0e070381c0e07)
def wordr1021v1 : ℕ := (Nat.lor ((Nat.lor (897 <<< 64) 0xc0e070381c0e0703) <<< 64) 0x81c0e070381ff1f8)
def wordr1021v2 : ℕ := (Nat.lor (131071 <<< 64) 0xffffe00000000000)
def wordr1021v3 : ℕ := (Nat.lor ((Nat.lor (4104 <<< 64) 0x402010080402010) <<< 64) 0x804020100804020)
def wordr1021v4 : ℕ := (Nat.lor (122863 <<< 64) 0xf7fbe00000000000)
def wordr1021v5 : ℕ := (Nat.lor ((Nat.lor (4104 <<< 64) 0x40201008041dfef) <<< 64) 0xf7fbe20100804020)
def wordr1021v6 : ℕ := (Nat.lor (0x1ffffffffe0000 <<< 64) 0)
def wordr1021v7 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x804020100804020) <<< 64) 0x1008040201008040)
def wordr1021v8 : ℕ := (Nat.lor (0x1bfdfeff7e0000 <<< 64) 0)
def wordr1021v9 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x81bfdfeff7e4020) <<< 64) 0x1008040201008040)
def wordr1021v10 : ℕ := (Nat.lor ((Nat.lor (65535 <<< 64) 0xffe0000000000000) <<< 64) 0)
def wordr1021v11 : ℕ := (Nat.lor ((Nat.lor (49248 <<< 64) 0x30180c06030180c0) <<< 64) 0x6030180c06030180)
def wordr1021v12 : ℕ := (Nat.lor ((Nat.lor (16287 <<< 64) 0xcfe0000000000000) <<< 64) 0)
def wordr1021v13 : ℕ := (Nat.lor ((Nat.lor (16287 <<< 64) 0xcff80c06030180c0) <<< 64) 0x6030180c06030180)
def wordr1021v14 : ℕ := (Nat.lor (0x3fe0000003fe0000 <<< 64) 0x3fe00007fc0000)
def wordr1021v15 : ℕ := (Nat.lor ((Nat.lor (128 <<< 64) 0x4020100804020100) <<< 64) 0x8040201008040201)
def wordr1021v16 : ℕ := (Nat.lor (0x3fc0000003fc0000 <<< 64) 0x3fc00007f80000)
def wordr1021v17 : ℕ := (Nat.lor ((Nat.lor (128 <<< 64) 0x7fc0100807fc0100) <<< 64) 0x807fc0100ff80201)
def wordr1021v18 : ℕ := (Nat.lor (0x7fc000000 <<< 64) 0x7fc0000ff80001ff)
def wordr1021v19 : ℕ := (Nat.lor ((Nat.lor (16416 <<< 64) 0x1008040201008040) <<< 64) 0x2010080402010080)
def wordr1021v20 : ℕ := (Nat.lor (0x5fc000000 <<< 64) 0x5fc0000bf800017f)
def wordr1021v21 : ℕ := (Nat.lor ((Nat.lor (16416 <<< 64) 0x10080405fd008040) <<< 64) 0x5fd0080bfa01017f)
def wordr1021v22 : ℕ := (Nat.lor (0xff8000000ff <<< 64) 0x8000000000000000)
def wordr1021v23 : ℕ := (Nat.lor ((Nat.lor (34114 <<< 64) 0xa150a8542a150a85) <<< 64) 0x42a150a8542a150a)
def wordr1021v24 : ℕ := (Nat.lor (0x7a80000007a <<< 64) 0x8000000000000000)
def wordr1021v25 : ℕ := (Nat.lor ((Nat.lor (34114 <<< 64) 0xa150a7ac2a150a7a) <<< 64) 0xc2a150a8542a150a)
def wordr1021v26 : ℕ := (Nat.lor ((Nat.lor (127 <<< 64) 0xc00000000001ff00) <<< 64) 0x1ff00003fe00)
def wordr1021v27 : ℕ := (Nat.lor ((Nat.lor (111 <<< 64) 0xc00000000001bf00) <<< 64) 0x1bf000037e00)
def wordr1021v28 : ℕ := (Nat.lor ((Nat.lor (8303 <<< 64) 0xc80402010081bf20) <<< 64) 0x10081bf201037e40)
def wordr1021v29 : ℕ := (Nat.lor ((Nat.lor (65408 <<< 64) 0x1ff00000000000) <<< 64) 0)
def wordr1021v30 : ℕ := (Nat.lor ((Nat.lor (6669 <<< 64) 0x68341a0d068341a) <<< 64) 0xd068341a0d06834)
def wordr1021v31 : ℕ := (Nat.lor ((Nat.lor (58752 <<< 64) 0x1cb00000000000) <<< 64) 0)
def wordr1021v32 : ℕ := (Nat.lor ((Nat.lor (58765 <<< 64) 0x69cb1a0d068341a) <<< 64) 0xd068341a0d06834)
def wordr1021v33 : ℕ := (Nat.lor ((Nat.lor (65535 <<< 64) 0xffffffffffffffff) <<< 64) 0xffffffffffffffff)
def bankr1021 : List W := [⟨31, 262143, wordr1021v0, 258552, wordr1021v1, 65, 0, 65⟩, ⟨31744, wordr1021v2, wordr1021v3, wordr1021v4, wordr1021v5, 0x1001000, 0, 0x1001000⟩, ⟨0xf8000, wordr1021v6, wordr1021v7, wordr1021v8, wordr1021v9, 262144, 0, 262144⟩, ⟨0x1f00000, wordr1021v10, wordr1021v11, wordr1021v12, wordr1021v13, 0, 0, 0⟩, ⟨0x108421, wordr1021v14, wordr1021v15, wordr1021v16, wordr1021v17, 1, 0, 1⟩, ⟨0x210842, wordr1021v18, wordr1021v19, wordr1021v20, wordr1021v21, 64, 0, 64⟩, ⟨0x421084, wordr1021v22, wordr1021v23, wordr1021v24, wordr1021v25, 4096, 0, 4096⟩, ⟨0x842108, wordr1021v26, wordr1021v7, wordr1021v27, wordr1021v28, 262144, 0, 262144⟩, ⟨0x1084210, wordr1021v29, wordr1021v30, wordr1021v31, wordr1021v32, 0x1000000, 0, 0x1000000⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr1021 : checkFor [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416] 33554431 26983786 6570645 wordr1021v33 0x20820820 0x228a28a2 11 [(32472000, 9), (31389600, 9), (29197179, 9), (24141559, 9), (16220655, 9)] bankr1021 = true := by decide +kernel

def childrenr1021 : List St := kidsL 33554431 wordr1021v33 0x20820820 10 (⟨0, (0x228a28a2 - sumC bankr1021), bankr1021⟩ : St)

abbrev childRejectr1021 (s : St) : Bool := !noptF 33554431 26983786 6570645 wordr1021v33 0x20820820 10 s.ls s.pz s.ws

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1021v0 : ((childrenr1021.drop 0).take 6).all childRejectr1021 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1021v1 : ((childrenr1021.drop 6).take 2).all childRejectr1021 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1021v2 : ((childrenr1021.drop 8).take 4).all childRejectr1021 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1021v3 : (childrenr1021.drop 12).all childRejectr1021 = true := by decide +kernel

lemma groupr1021 : childrenr1021.all childRejectr1021 = true := by
  apply all_first childrenr1021 childRejectr1021 6 bandr1021v0
  apply all_next childrenr1021 childRejectr1021 6 2 bandr1021v1
  apply all_next childrenr1021 childRejectr1021 8 4 bandr1021v2
  exact bandr1021v3

lemma numr1021 : noptF 33554431 26983786 6570645 wordr1021v33 0x20820820 11 0 (0x228a28a2 - sumC bankr1021) bankr1021 = false := by
  have h := expand_refute 33554431 26983786 6570645 wordr1021v33 0x20820820 8 [(⟨0, (0x228a28a2 - sumC bankr1021), bankr1021⟩ : St)] (by decide +kernel) (by simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, childrenr1021, childRejectr1021, Nat.reduceAdd] using groupr1021)
  simpa only [List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_true', Nat.reduceAdd] using h

lemma root1021 : BankReject 33554431 26983786 11 [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416] := by
  intro zs hlen hpor
  apply rejectFixed (zs := zs) layoutr1021 (ball_cons (subForOf (t := [992, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416]) (by decide +kernel) lowers33v990v8) (ball_cons (subForOf (t := [31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416]) (by decide +kernel) lowers65v956v8) (ball_cons (subForOf (t := [31, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416]) (by decide +kernel) lowers132v889v8) (ball_cons (subForOf (t := [31, 31744, 32505856, 1082401, 2164802, 4329604, 17318416]) (by decide +kernel) lowers264v757v8) (ball_cons (subForOf (t := [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208]) (by decide +kernel) lowers516v507v8) ball_nil))))) (l := bankr1021) (fun _ h => h) (by decide +kernel) _ hlen numr1021
  exact hpor

def wordr1022v0 : ℕ := (Nat.lor ((Nat.lor (3078 <<< 64) 0x30180c06030180c) <<< 64) 0x6030180c0603018)
def wordr1022v1 : ℕ := (Nat.lor ((Nat.lor (3078 <<< 64) 0x30180c06030180c) <<< 64) 0x6031e7f3f9c3018)
def wordr1022v2 : ℕ := (Nat.lor (131071 <<< 64) 0xffffe00000000000)
def wordr1022v3 : ℕ := (Nat.lor ((Nat.lor (4104 <<< 64) 0x402010080402010) <<< 64) 0x804020100804020)
def wordr1022v4 : ℕ := (Nat.lor (122863 <<< 64) 0xf7fbe00000000000)
def wordr1022v5 : ℕ := (Nat.lor ((Nat.lor (4104 <<< 64) 0x40201008041dfef) <<< 64) 0xf7fbe20100804020)
def wordr1022v6 : ℕ := (Nat.lor (0x1ffffffffe0000 <<< 64) 0)
def wordr1022v7 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x804020100804020) <<< 64) 0x1008040201008040)
def wordr1022v8 : ℕ := (Nat.lor (0x1bfdfeff7e0000 <<< 64) 0)
def wordr1022v9 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x81bfdfeff7e4020) <<< 64) 0x1008040201008040)
def wordr1022v10 : ℕ := (Nat.lor ((Nat.lor (65535 <<< 64) 0xffe0000000000000) <<< 64) 0)
def wordr1022v11 : ℕ := (Nat.lor ((Nat.lor (49248 <<< 64) 0x30180c06030180c0) <<< 64) 0x6030180c06030180)
def wordr1022v12 : ℕ := (Nat.lor ((Nat.lor (16287 <<< 64) 0xcfe0000000000000) <<< 64) 0)
def wordr1022v13 : ℕ := (Nat.lor ((Nat.lor (16287 <<< 64) 0xcff80c06030180c0) <<< 64) 0x6030180c06030180)
def wordr1022v14 : ℕ := (Nat.lor (0x3fe0000003fe0000 <<< 64) 0x3fe00007fc0000)
def wordr1022v15 : ℕ := (Nat.lor ((Nat.lor (128 <<< 64) 0x4020100804020100) <<< 64) 0x8040201008040201)
def wordr1022v16 : ℕ := (Nat.lor (0x3fc0000003fc0000 <<< 64) 0x3fc00007f80000)
def wordr1022v17 : ℕ := (Nat.lor ((Nat.lor (128 <<< 64) 0x7fc0100807fc0100) <<< 64) 0x807fc0100ff80201)
def wordr1022v18 : ℕ := (Nat.lor (0x7fc000000 <<< 64) 0x7fc0000ff80001ff)
def wordr1022v19 : ℕ := (Nat.lor ((Nat.lor (16416 <<< 64) 0x1008040201008040) <<< 64) 0x2010080402010080)
def wordr1022v20 : ℕ := (Nat.lor (0x5fc000000 <<< 64) 0x5fc0000bf800017f)
def wordr1022v21 : ℕ := (Nat.lor ((Nat.lor (16416 <<< 64) 0x10080405fd008040) <<< 64) 0x5fd0080bfa01017f)
def wordr1022v22 : ℕ := (Nat.lor (0xff8000000ff <<< 64) 0x8000000000000000)
def wordr1022v23 : ℕ := (Nat.lor ((Nat.lor (34114 <<< 64) 0xa150a8542a150a85) <<< 64) 0x42a150a8542a150a)
def wordr1022v24 : ℕ := (Nat.lor (0x7a80000007a <<< 64) 0x8000000000000000)
def wordr1022v25 : ℕ := (Nat.lor ((Nat.lor (34114 <<< 64) 0xa150a7ac2a150a7a) <<< 64) 0xc2a150a8542a150a)
def wordr1022v26 : ℕ := (Nat.lor ((Nat.lor (127 <<< 64) 0xc00000000001ff00) <<< 64) 0x1ff00003fe00)
def wordr1022v27 : ℕ := (Nat.lor ((Nat.lor (111 <<< 64) 0xc00000000001bf00) <<< 64) 0x1bf000037e00)
def wordr1022v28 : ℕ := (Nat.lor ((Nat.lor (8303 <<< 64) 0xc80402010081bf20) <<< 64) 0x10081bf201037e40)
def wordr1022v29 : ℕ := (Nat.lor ((Nat.lor (65408 <<< 64) 0x1ff00000000000) <<< 64) 0)
def wordr1022v30 : ℕ := (Nat.lor ((Nat.lor (6669 <<< 64) 0x68341a0d068341a) <<< 64) 0xd068341a0d06834)
def wordr1022v31 : ℕ := (Nat.lor ((Nat.lor (58752 <<< 64) 0x1cb00000000000) <<< 64) 0)
def wordr1022v32 : ℕ := (Nat.lor ((Nat.lor (58765 <<< 64) 0x69cb1a0d068341a) <<< 64) 0xd068341a0d06834)
def wordr1022v33 : ℕ := (Nat.lor ((Nat.lor (65535 <<< 64) 0xffffffffffffffff) <<< 64) 0xffffffffffffffff)
def bankr1022 : List W := [⟨992, 0x1ffffffc0000, wordr1022v0, 0x1e7f3f9c0000, wordr1022v1, 65, 0, 65⟩, ⟨31744, wordr1022v2, wordr1022v3, wordr1022v4, wordr1022v5, 262144, 0, 262144⟩, ⟨0xf8000, wordr1022v6, wordr1022v7, wordr1022v8, wordr1022v9, 4096, 0, 4096⟩, ⟨0x1f00000, wordr1022v10, wordr1022v11, wordr1022v12, wordr1022v13, 0, 0, 0⟩, ⟨0x108421, wordr1022v14, wordr1022v15, wordr1022v16, wordr1022v17, 1, 0, 1⟩, ⟨0x210842, wordr1022v18, wordr1022v19, wordr1022v20, wordr1022v21, 64, 0, 64⟩, ⟨0x421084, wordr1022v22, wordr1022v23, wordr1022v24, wordr1022v25, 0, 0, 0⟩, ⟨0x842108, wordr1022v26, wordr1022v7, wordr1022v27, wordr1022v28, 4096, 0, 4096⟩, ⟨0x1084210, wordr1022v29, wordr1022v30, wordr1022v31, wordr1022v32, 262144, 0, 262144⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr1022 : checkFor [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416] 33554431 26983786 6570645 wordr1022v33 0x820820 0x8a28a2 11 [(32471070, 9), (31388701, 9), (24141559, 9), (16220655, 9)] bankr1022 = true := by decide +kernel

def childrenr1022 : List St := kidsL 33554431 wordr1022v33 0x820820 10 (⟨0, (0x8a28a2 - sumC bankr1022), bankr1022⟩ : St)

abbrev childRejectr1022 (s : St) : Bool := !noptF 33554431 26983786 6570645 wordr1022v33 0x820820 10 s.ls s.pz s.ws

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1022v0 : ((childrenr1022.drop 0).take 7).all childRejectr1022 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1022v1 : ((childrenr1022.drop 7).take 4).all childRejectr1022 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1022v2 : ((childrenr1022.drop 11).take 7).all childRejectr1022 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1022v3 : (childrenr1022.drop 18).all childRejectr1022 = true := by decide +kernel

lemma groupr1022 : childrenr1022.all childRejectr1022 = true := by
  apply all_first childrenr1022 childRejectr1022 7 bandr1022v0
  apply all_next childrenr1022 childRejectr1022 7 4 bandr1022v1
  apply all_next childrenr1022 childRejectr1022 11 7 bandr1022v2
  exact bandr1022v3

lemma numr1022 : noptF 33554431 26983786 6570645 wordr1022v33 0x820820 11 0 (0x8a28a2 - sumC bankr1022) bankr1022 = false := by
  have h := expand_refute 33554431 26983786 6570645 wordr1022v33 0x820820 8 [(⟨0, (0x8a28a2 - sumC bankr1022), bankr1022⟩ : St)] (by decide +kernel) (by simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, childrenr1022, childRejectr1022, Nat.reduceAdd] using groupr1022)
  simpa only [List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_true', Nat.reduceAdd] using h

lemma root1022 : BankReject 33554431 26983786 11 [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416] := by
  intro zs hlen hpor
  apply rejectFixed (zs := zs) layoutr1022 (ball_cons (subForOf (t := [31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416]) (by decide +kernel) lowers34v988v8) (ball_cons (subForOf (t := [31, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416]) (by decide +kernel) lowers66v957v8) (ball_cons (subForOf (t := [992, 31744, 32505856, 1082401, 2164802, 4329604, 17318416]) (by decide +kernel) lowers264v758v8) (ball_cons (subForOf (t := [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208]) (by decide +kernel) lowers516v507v8) ball_nil)))) (l := bankr1022) (fun _ h => h) (by decide +kernel) _ hlen numr1022
  exact hpor

def wordr1023v0 : ℕ := (Nat.lor ((Nat.lor (897 <<< 64) 0xc0e070381c0e0703) <<< 64) 0x81c0e070381c0e07)
def wordr1023v1 : ℕ := (Nat.lor ((Nat.lor (897 <<< 64) 0xc0e070381c0e0703) <<< 64) 0x81c0e070381ff1f8)
def wordr1023v2 : ℕ := (Nat.lor ((Nat.lor (3078 <<< 64) 0x30180c06030180c) <<< 64) 0x6030180c0603018)
def wordr1023v3 : ℕ := (Nat.lor ((Nat.lor (3078 <<< 64) 0x30180c06030180c) <<< 64) 0x6031e7f3f9c3018)
def wordr1023v4 : ℕ := (Nat.lor (131071 <<< 64) 0xffffe00000000000)
def wordr1023v5 : ℕ := (Nat.lor ((Nat.lor (4104 <<< 64) 0x402010080402010) <<< 64) 0x804020100804020)
def wordr1023v6 : ℕ := (Nat.lor (122863 <<< 64) 0xf7fbe00000000000)
def wordr1023v7 : ℕ := (Nat.lor ((Nat.lor (4104 <<< 64) 0x40201008041dfef) <<< 64) 0xf7fbe20100804020)
def wordr1023v8 : ℕ := (Nat.lor (0x1ffffffffe0000 <<< 64) 0)
def wordr1023v9 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x804020100804020) <<< 64) 0x1008040201008040)
def wordr1023v10 : ℕ := (Nat.lor (0x1bfdfeff7e0000 <<< 64) 0)
def wordr1023v11 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x81bfdfeff7e4020) <<< 64) 0x1008040201008040)
def wordr1023v12 : ℕ := (Nat.lor ((Nat.lor (65535 <<< 64) 0xffe0000000000000) <<< 64) 0)
def wordr1023v13 : ℕ := (Nat.lor ((Nat.lor (49248 <<< 64) 0x30180c06030180c0) <<< 64) 0x6030180c06030180)
def wordr1023v14 : ℕ := (Nat.lor ((Nat.lor (16287 <<< 64) 0xcfe0000000000000) <<< 64) 0)
def wordr1023v15 : ℕ := (Nat.lor ((Nat.lor (16287 <<< 64) 0xcff80c06030180c0) <<< 64) 0x6030180c06030180)
def wordr1023v16 : ℕ := (Nat.lor (0x3fe0000003fe0000 <<< 64) 0x3fe00007fc0000)
def wordr1023v17 : ℕ := (Nat.lor ((Nat.lor (128 <<< 64) 0x4020100804020100) <<< 64) 0x8040201008040201)
def wordr1023v18 : ℕ := (Nat.lor (0x3fc0000003fc0000 <<< 64) 0x3fc00007f80000)
def wordr1023v19 : ℕ := (Nat.lor ((Nat.lor (128 <<< 64) 0x7fc0100807fc0100) <<< 64) 0x807fc0100ff80201)
def wordr1023v20 : ℕ := (Nat.lor (0x7fc000000 <<< 64) 0x7fc0000ff80001ff)
def wordr1023v21 : ℕ := (Nat.lor ((Nat.lor (16416 <<< 64) 0x1008040201008040) <<< 64) 0x2010080402010080)
def wordr1023v22 : ℕ := (Nat.lor (0x5fc000000 <<< 64) 0x5fc0000bf800017f)
def wordr1023v23 : ℕ := (Nat.lor ((Nat.lor (16416 <<< 64) 0x10080405fd008040) <<< 64) 0x5fd0080bfa01017f)
def wordr1023v24 : ℕ := (Nat.lor (0xff8000000ff <<< 64) 0x8000000000000000)
def wordr1023v25 : ℕ := (Nat.lor ((Nat.lor (34114 <<< 64) 0xa150a8542a150a85) <<< 64) 0x42a150a8542a150a)
def wordr1023v26 : ℕ := (Nat.lor (0x7a80000007a <<< 64) 0x8000000000000000)
def wordr1023v27 : ℕ := (Nat.lor ((Nat.lor (34114 <<< 64) 0xa150a7ac2a150a7a) <<< 64) 0xc2a150a8542a150a)
def wordr1023v28 : ℕ := (Nat.lor ((Nat.lor (127 <<< 64) 0xc00000000001ff00) <<< 64) 0x1ff00003fe00)
def wordr1023v29 : ℕ := (Nat.lor ((Nat.lor (111 <<< 64) 0xc00000000001bf00) <<< 64) 0x1bf000037e00)
def wordr1023v30 : ℕ := (Nat.lor ((Nat.lor (8303 <<< 64) 0xc80402010081bf20) <<< 64) 0x10081bf201037e40)
def wordr1023v31 : ℕ := (Nat.lor ((Nat.lor (65408 <<< 64) 0x1ff00000000000) <<< 64) 0)
def wordr1023v32 : ℕ := (Nat.lor ((Nat.lor (6669 <<< 64) 0x68341a0d068341a) <<< 64) 0xd068341a0d06834)
def wordr1023v33 : ℕ := (Nat.lor ((Nat.lor (58752 <<< 64) 0x1cb00000000000) <<< 64) 0)
def wordr1023v34 : ℕ := (Nat.lor ((Nat.lor (58765 <<< 64) 0x69cb1a0d068341a) <<< 64) 0xd068341a0d06834)
def wordr1023v35 : ℕ := (Nat.lor ((Nat.lor (65535 <<< 64) 0xffffffffffffffff) <<< 64) 0xffffffffffffffff)
def bankr1023 : List W := [⟨31, 262143, wordr1023v0, 258552, wordr1023v1, 1, 0, 1⟩, ⟨992, 0x1ffffffc0000, wordr1023v2, 0x1e7f3f9c0000, wordr1023v3, 64, 0, 64⟩, ⟨31744, wordr1023v4, wordr1023v5, wordr1023v6, wordr1023v7, 4096, 0, 4096⟩, ⟨0xf8000, wordr1023v8, wordr1023v9, wordr1023v10, wordr1023v11, 0, 0, 0⟩, ⟨0x1f00000, wordr1023v12, wordr1023v13, wordr1023v14, wordr1023v15, 0, 0, 0⟩, ⟨0x108421, wordr1023v16, wordr1023v17, wordr1023v18, wordr1023v19, 1, 0, 1⟩, ⟨0x210842, wordr1023v20, wordr1023v21, wordr1023v22, wordr1023v23, 64, 0, 64⟩, ⟨0x421084, wordr1023v24, wordr1023v25, wordr1023v26, wordr1023v27, 0, 0, 0⟩, ⟨0x842108, wordr1023v28, wordr1023v9, wordr1023v29, wordr1023v30, 0, 0, 0⟩, ⟨0x1084210, wordr1023v31, wordr1023v32, wordr1023v33, wordr1023v34, 4096, 0, 4096⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutr1023 : checkFor [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416] 33554431 26983786 6570645 wordr1023v35 133152 141474 11 [(32472000, 9), (31388701, 9), (16220655, 9)] bankr1023 = true := by decide +kernel

def childrenr1023 : List St := kidsL 33554431 wordr1023v35 133152 10 (⟨0, (141474 - sumC bankr1023), bankr1023⟩ : St)

abbrev childRejectr1023 (s : St) : Bool := !noptF 33554431 26983786 6570645 wordr1023v35 133152 10 s.ls s.pz s.ws

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1023v0 : ((childrenr1023.drop 0).take 3).all childRejectr1023 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1023v1 : ((childrenr1023.drop 3).take 4).all childRejectr1023 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1023v2 : ((childrenr1023.drop 7).take 2).all childRejectr1023 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1023v3 : ((childrenr1023.drop 9).take 2).all childRejectr1023 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1023v4 : ((childrenr1023.drop 11).take 2).all childRejectr1023 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1023v5 : ((childrenr1023.drop 13).take 3).all childRejectr1023 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1023v6 : ((childrenr1023.drop 16).take 1).all childRejectr1023 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1023v7 : ((childrenr1023.drop 17).take 2).all childRejectr1023 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1023v8 : ((childrenr1023.drop 19).take 4).all childRejectr1023 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1023v9 : ((childrenr1023.drop 23).take 2).all childRejectr1023 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1023v10 : ((childrenr1023.drop 25).take 2).all childRejectr1023 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1023v11 : ((childrenr1023.drop 27).take 3).all childRejectr1023 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1023v12 : ((childrenr1023.drop 30).take 3).all childRejectr1023 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1023v13 : ((childrenr1023.drop 33).take 2).all childRejectr1023 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1023v14 : ((childrenr1023.drop 35).take 1).all childRejectr1023 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1023v15 : ((childrenr1023.drop 36).take 3).all childRejectr1023 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1023v16 : ((childrenr1023.drop 39).take 1).all childRejectr1023 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1023v17 : ((childrenr1023.drop 40).take 7).all childRejectr1023 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1023v18 : ((childrenr1023.drop 47).take 9).all childRejectr1023 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1023v19 : ((childrenr1023.drop 56).take 10).all childRejectr1023 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bandr1023v20 : (childrenr1023.drop 66).all childRejectr1023 = true := by decide +kernel

lemma groupr1023 : childrenr1023.all childRejectr1023 = true := by
  apply all_first childrenr1023 childRejectr1023 3 bandr1023v0
  apply all_next childrenr1023 childRejectr1023 3 4 bandr1023v1
  apply all_next childrenr1023 childRejectr1023 7 2 bandr1023v2
  apply all_next childrenr1023 childRejectr1023 9 2 bandr1023v3
  apply all_next childrenr1023 childRejectr1023 11 2 bandr1023v4
  apply all_next childrenr1023 childRejectr1023 13 3 bandr1023v5
  apply all_next childrenr1023 childRejectr1023 16 1 bandr1023v6
  apply all_next childrenr1023 childRejectr1023 17 2 bandr1023v7
  apply all_next childrenr1023 childRejectr1023 19 4 bandr1023v8
  apply all_next childrenr1023 childRejectr1023 23 2 bandr1023v9
  apply all_next childrenr1023 childRejectr1023 25 2 bandr1023v10
  apply all_next childrenr1023 childRejectr1023 27 3 bandr1023v11
  apply all_next childrenr1023 childRejectr1023 30 3 bandr1023v12
  apply all_next childrenr1023 childRejectr1023 33 2 bandr1023v13
  apply all_next childrenr1023 childRejectr1023 35 1 bandr1023v14
  apply all_next childrenr1023 childRejectr1023 36 3 bandr1023v15
  apply all_next childrenr1023 childRejectr1023 39 1 bandr1023v16
  apply all_next childrenr1023 childRejectr1023 40 7 bandr1023v17
  apply all_next childrenr1023 childRejectr1023 47 9 bandr1023v18
  apply all_next childrenr1023 childRejectr1023 56 10 bandr1023v19
  exact bandr1023v20

lemma numr1023 : noptF 33554431 26983786 6570645 wordr1023v35 133152 11 0 (141474 - sumC bankr1023) bankr1023 = false := by
  have h := expand_refute 33554431 26983786 6570645 wordr1023v35 133152 8 [(⟨0, (141474 - sumC bankr1023), bankr1023⟩ : St)] (by decide +kernel) (by simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, childrenr1023, childRejectr1023, Nat.reduceAdd] using groupr1023)
  simpa only [List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_true', Nat.reduceAdd] using h

lemma root1023 : BankReject 33554431 26983786 11 [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416] := by
  intro zs hlen hpor
  apply rejectFixed (zs := zs) layoutr1023 (ball_cons (subForOf (t := [992, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416]) (by decide +kernel) lowers33v990v8) (ball_cons (subForOf (t := [31, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416]) (by decide +kernel) lowers66v957v8) (ball_cons (subForOf (t := [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208]) (by decide +kernel) lowers516v507v8) ball_nil))) (l := bankr1023) (fun _ h => h) (by decide +kernel) _ hlen numr1023
  exact hpor

def wordFullv0 : ℕ := (Nat.lor ((Nat.lor (897 <<< 64) 0xc0e070381c0e0703) <<< 64) 0x81c0e070381c0e07)
def wordFullv1 : ℕ := (Nat.lor ((Nat.lor (897 <<< 64) 0xc0e070381c0e0703) <<< 64) 0x81c0e070381ff1f8)
def wordFullv2 : ℕ := (Nat.lor ((Nat.lor (3078 <<< 64) 0x30180c06030180c) <<< 64) 0x6030180c0603018)
def wordFullv3 : ℕ := (Nat.lor ((Nat.lor (3078 <<< 64) 0x30180c06030180c) <<< 64) 0x6031e7f3f9c3018)
def wordFullv4 : ℕ := (Nat.lor (131071 <<< 64) 0xffffe00000000000)
def wordFullv5 : ℕ := (Nat.lor ((Nat.lor (4104 <<< 64) 0x402010080402010) <<< 64) 0x804020100804020)
def wordFullv6 : ℕ := (Nat.lor (122863 <<< 64) 0xf7fbe00000000000)
def wordFullv7 : ℕ := (Nat.lor ((Nat.lor (4104 <<< 64) 0x40201008041dfef) <<< 64) 0xf7fbe20100804020)
def wordFullv8 : ℕ := (Nat.lor (0x1ffffffffe0000 <<< 64) 0)
def wordFullv9 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x804020100804020) <<< 64) 0x1008040201008040)
def wordFullv10 : ℕ := (Nat.lor (0x1bfdfeff7e0000 <<< 64) 0)
def wordFullv11 : ℕ := (Nat.lor ((Nat.lor (8208 <<< 64) 0x81bfdfeff7e4020) <<< 64) 0x1008040201008040)
def wordFullv12 : ℕ := (Nat.lor ((Nat.lor (65535 <<< 64) 0xffe0000000000000) <<< 64) 0)
def wordFullv13 : ℕ := (Nat.lor ((Nat.lor (49248 <<< 64) 0x30180c06030180c0) <<< 64) 0x6030180c06030180)
def wordFullv14 : ℕ := (Nat.lor ((Nat.lor (16287 <<< 64) 0xcfe0000000000000) <<< 64) 0)
def wordFullv15 : ℕ := (Nat.lor ((Nat.lor (16287 <<< 64) 0xcff80c06030180c0) <<< 64) 0x6030180c06030180)
def wordFullv16 : ℕ := (Nat.lor (0x3fe0000003fe0000 <<< 64) 0x3fe00007fc0000)
def wordFullv17 : ℕ := (Nat.lor ((Nat.lor (128 <<< 64) 0x4020100804020100) <<< 64) 0x8040201008040201)
def wordFullv18 : ℕ := (Nat.lor (0x3fc0000003fc0000 <<< 64) 0x3fc00007f80000)
def wordFullv19 : ℕ := (Nat.lor ((Nat.lor (128 <<< 64) 0x7fc0100807fc0100) <<< 64) 0x807fc0100ff80201)
def wordFullv20 : ℕ := (Nat.lor (0x7fc000000 <<< 64) 0x7fc0000ff80001ff)
def wordFullv21 : ℕ := (Nat.lor ((Nat.lor (16416 <<< 64) 0x1008040201008040) <<< 64) 0x2010080402010080)
def wordFullv22 : ℕ := (Nat.lor (0x5fc000000 <<< 64) 0x5fc0000bf800017f)
def wordFullv23 : ℕ := (Nat.lor ((Nat.lor (16416 <<< 64) 0x10080405fd008040) <<< 64) 0x5fd0080bfa01017f)
def wordFullv24 : ℕ := (Nat.lor (0xff8000000ff <<< 64) 0x8000000000000000)
def wordFullv25 : ℕ := (Nat.lor ((Nat.lor (34114 <<< 64) 0xa150a8542a150a85) <<< 64) 0x42a150a8542a150a)
def wordFullv26 : ℕ := (Nat.lor (0x7a80000007a <<< 64) 0x8000000000000000)
def wordFullv27 : ℕ := (Nat.lor ((Nat.lor (34114 <<< 64) 0xa150a7ac2a150a7a) <<< 64) 0xc2a150a8542a150a)
def wordFullv28 : ℕ := (Nat.lor ((Nat.lor (127 <<< 64) 0xc00000000001ff00) <<< 64) 0x1ff00003fe00)
def wordFullv29 : ℕ := (Nat.lor ((Nat.lor (111 <<< 64) 0xc00000000001bf00) <<< 64) 0x1bf000037e00)
def wordFullv30 : ℕ := (Nat.lor ((Nat.lor (8303 <<< 64) 0xc80402010081bf20) <<< 64) 0x10081bf201037e40)
def wordFullv31 : ℕ := (Nat.lor ((Nat.lor (65408 <<< 64) 0x1ff00000000000) <<< 64) 0)
def wordFullv32 : ℕ := (Nat.lor ((Nat.lor (6669 <<< 64) 0x68341a0d068341a) <<< 64) 0xd068341a0d06834)
def wordFullv33 : ℕ := (Nat.lor ((Nat.lor (58752 <<< 64) 0x1cb00000000000) <<< 64) 0)
def wordFullv34 : ℕ := (Nat.lor ((Nat.lor (58765 <<< 64) 0x69cb1a0d068341a) <<< 64) 0xd068341a0d06834)
def wordFullv35 : ℕ := (Nat.lor ((Nat.lor (65535 <<< 64) 0xffffffffffffffff) <<< 64) 0xffffffffffffffff)
def bankFull : List W := [⟨31, 262143, wordFullv0, 258552, wordFullv1, 0, 0, 0⟩, ⟨992, 0x1ffffffc0000, wordFullv2, 0x1e7f3f9c0000, wordFullv3, 0, 0, 0⟩, ⟨31744, wordFullv4, wordFullv5, wordFullv6, wordFullv7, 0, 0, 0⟩, ⟨0xf8000, wordFullv8, wordFullv9, wordFullv10, wordFullv11, 0, 0, 0⟩, ⟨0x1f00000, wordFullv12, wordFullv13, wordFullv14, wordFullv15, 0, 0, 0⟩, ⟨0x108421, wordFullv16, wordFullv17, wordFullv18, wordFullv19, 0, 0, 0⟩, ⟨0x210842, wordFullv20, wordFullv21, wordFullv22, wordFullv23, 0, 0, 0⟩, ⟨0x421084, wordFullv24, wordFullv25, wordFullv26, wordFullv27, 0, 0, 0⟩, ⟨0x842108, wordFullv28, wordFullv9, wordFullv29, wordFullv30, 0, 0, 0⟩, ⟨0x1084210, wordFullv31, wordFullv32, wordFullv33, wordFullv34, 0, 0, 0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma layoutFull : checkNode 33554431 26983786 6570645 wordFullv35 0 0 11 [] bankFull = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootValues : (bankFull.sublists.filter (okRoot wordFullv35 0 0 11)).map (fun l => l.map W.tt) = [[31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208], [31, 992, 31744, 32505856, 1082401, 2164802, 4329604, 8659208], [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208], [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 17318416], [31, 992, 31744, 32505856, 1082401, 2164802, 4329604, 17318416], [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416], [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416], [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416], [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416], [31, 992, 31744, 1015808, 1082401, 2164802, 8659208, 17318416], [31, 992, 31744, 32505856, 1082401, 2164802, 8659208, 17318416], [31, 992, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416], [31, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416], [992, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416], [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 8659208, 17318416], [31, 992, 31744, 1015808, 1082401, 4329604, 8659208, 17318416], [31, 992, 31744, 32505856, 1082401, 4329604, 8659208, 17318416], [31, 992, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416], [31, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416], [992, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416], [31, 992, 31744, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416], [31, 992, 31744, 1015808, 2164802, 4329604, 8659208, 17318416], [31, 992, 31744, 32505856, 2164802, 4329604, 8659208, 17318416], [31, 992, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416], [31, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416], [992, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416], [31, 992, 31744, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416], [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208, 17318416], [31, 992, 31744, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416], [31, 992, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416], [31, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416], [992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416], [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma main_refute : SubRefute CELL_FULL 11 :=
  proveCases layoutFull ball_nil (listsToCases rootValues (ball_cons root495 (ball_cons root503 (ball_cons root507 (ball_cons root509 (ball_cons root510 (ball_cons root511 (ball_cons root751 (ball_cons root759 (ball_cons root763 (ball_cons root765 (ball_cons root766 (ball_cons root767 (ball_cons root879 (ball_cons root887 (ball_cons root891 (ball_cons root893 (ball_cons root894 (ball_cons root895 (ball_cons root943 (ball_cons root951 (ball_cons root955 (ball_cons root957 (ball_cons root958 (ball_cons root959 (ball_cons root975 (ball_cons root983 (ball_cons root987 (ball_cons root989 (ball_cons root990 (ball_cons root991 (ball_cons root1007 (ball_cons root1015 (ball_cons root1019 (ball_cons root1021 (ball_cons root1022 (ball_cons root1023 ball_nil)))))))))))))))))))))))))))))))))))))

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 5) (v : Fin 5) => (26983786 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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

end PEqualNP.Outside.V_meta_124051__k12_aux

namespace PEqualNP.Outside.V_meta_124051__k12

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [17]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 20]⟩], 21⟩

theorem wit_basis : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem wit_back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
  decide +kernel

theorem wit_size : wit.size ≤ 12 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wit_rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983786 (5 * i.val + j.val)) wit := by
  unfold PEqualNP.Represents.Represents
  decide +kernel

end PEqualNP.Outside.V_meta_124051__k12

open PEqualNP.Outside.V_meta_124051__k12 in
theorem PEqualNP.Outside.V_meta_124051__k12 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983786 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983786 (5 * i.val + j.val)) C →
  12 ≤ C.size) := by
  refine ⟨⟨wit, wit_basis, wit_back, wit_size, wit_rep⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124051__k12_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
