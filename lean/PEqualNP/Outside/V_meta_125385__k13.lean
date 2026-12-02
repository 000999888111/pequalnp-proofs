import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125385__k13_aux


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

def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 10448640384

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]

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
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (10448640384 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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
lemma sub_0 : SubRefute 60144222208 3 :=
  prove_node (M:=60144222208) (target:=8602517504) (ngoal:=51541704704) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_1 : SubRefute 61083746304 5 :=
  prove_node (M:=61083746304) (target:=9273606144) (ngoal:=51810140160) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(60144222208,4)]) (ball_cons sub_0 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_2 : SubRefute 52626194432 3 :=
  prove_node (M:=52626194432) (target:=1086324736) (ngoal:=51539869696) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_3 : SubRefute 53448278016 5 :=
  prove_node (M:=53448278016) (target:=1623195648) (ngoal:=51825082368) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(52626194432,4)]) (ball_cons sub_2 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_4 : SubRefute 44034162688 3 :=
  prove_node (M:=44034162688) (target:=9672065024) (ngoal:=34362097664) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_5 : SubRefute 44722028544 5 :=
  prove_node (M:=44722028544) (target:=10343153664) (ngoal:=34378874880) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(44034162688,4)]) (ball_cons sub_4 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_6 : SubRefute 26850099200 3 :=
  prove_node (M:=26850099200) (target:=9667870720) (ngoal:=17182228480) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_7 : SubRefute 27269529600 5 :=
  prove_node (M:=27269529600) (target:=9802088448) (ngoal:=17467441152) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(26850099200,4)]) (ball_cons sub_6 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_8 : SubRefute 61218226176 4 :=
  prove_node (M:=61218226176) (target:=9676259328) (ngoal:=51541966848) (m60:=0xffff) (guard:=2080) (binit:=2080) (K:=4) (lanes:=[(60144222208,4),(44034162688,4)]) (ball_cons sub_0 (ball_cons sub_4 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_9 : SubRefute 62174527488 7 :=
  prove_node (M:=62174527488) (target:=10347347968) (ngoal:=51827179520) (m60:=0xfffffffff) (guard:=545392672) (binit:=579213409) (K:=7) (lanes:=[(61083746304,6),(53448278016,6),(44722028544,6),(27269529600,6),(61218226176,5)]) (ball_cons sub_1 (ball_cons sub_3 (ball_cons sub_5 (ball_cons sub_7 (ball_cons sub_8 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_10 : SubRefute 35987263488 3 :=
  prove_node (M:=35987263488) (target:=1610616832) (ngoal:=34376646656) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_11 : SubRefute 53435633664 5 :=
  prove_node (M:=53435633664) (target:=1610682368) (ngoal:=51824951296) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(35987263488,4)]) (ball_cons sub_10 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_12 : SubRefute 52626395136 5 :=
  prove_node (M:=52626395136) (target:=1086394368) (ngoal:=51540000768) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(52626194432,4)]) (ball_cons sub_2 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_13 : SubRefute 822284288 3 :=
  prove_node (M:=822284288) (target:=536940544) (ngoal:=285343744) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_14 : SubRefute 835129344 5 :=
  prove_node (M:=835129344) (target:=549523456) (ngoal:=285605888) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(822284288,4)]) (ball_cons sub_13 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_15 : SubRefute 35995779072 3 :=
  prove_node (M:=35995779072) (target:=1619001344) (ngoal:=34376777728) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_16 : SubRefute 35995914240 4 :=
  prove_node (M:=35995914240) (target:=1619005440) (ngoal:=34376908800) (m60:=0xffff) (guard:=2080) (binit:=2080) (K:=4) (lanes:=[(35995779072,4),(35987263488,4)]) (ball_cons sub_15 (ball_cons sub_10 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_17 : SubRefute 53448478720 7 :=
  prove_node (M:=53448478720) (target:=1623265280) (ngoal:=51825213440) (m60:=0xfffffffff) (guard:=545392672) (binit:=579213409) (K:=7) (lanes:=[(53448278016,6),(53435633664,6),(52626395136,6),(835129344,6),(35995914240,5)]) (ball_cons sub_3 (ball_cons sub_11 (ball_cons sub_12 (ball_cons sub_14 (ball_cons sub_16 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_18 : SubRefute 62159818752 6 :=
  prove_node (M:=62159818752) (target:=10334867456) (ngoal:=51824951296) (m60:=0x7ffffffff) (guard:=32) (binit:=32) (K:=6) (lanes:=[(53435633664,6)]) (ball_cons sub_11 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_19 : SubRefute 60144451584 5 :=
  prove_node (M:=60144451584) (target:=8602615808) (ngoal:=51541835776) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(60144222208,4)]) (ball_cons sub_0 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_20 : SubRefute 26850201600 4 :=
  prove_node (M:=26850201600) (target:=9667973120) (ngoal:=17182228480) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_21 : SubRefute 10915840 3 :=
  prove_node (M:=10915840) (target:=8425472) (ngoal:=2490368) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_22 : SubRefute 61218459648 6 :=
  prove_node (M:=61218459648) (target:=9676361728) (ngoal:=51542097920) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579475488) (K:=6) (lanes:=[(60144451584,6),(52626395136,6),(26850201600,5),(44034162688,4),(10915840,4)]) (ball_cons sub_19 (ball_cons sub_12 (ball_cons sub_20 (ball_cons sub_4 (ball_cons sub_21 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_23 : SubRefute 562434048 3 :=
  prove_node (M:=562434048) (target:=545263616) (ngoal:=17170432) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_24 : SubRefute 698781696 5 :=
  prove_node (M:=698781696) (target:=679514112) (ngoal:=19267584) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(562434048,4)]) (ball_cons sub_23 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_25 : SubRefute 44711448576 4 :=
  prove_node (M:=44711448576) (target:=10334801920) (ngoal:=34376646656) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_26 : SubRefute 42960322560 3 :=
  prove_node (M:=42960322560) (target:=8598355968) (ngoal:=34361966592) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_27 : SubRefute 35442266112 3 :=
  prove_node (M:=35442266112) (target:=1082134528) (ngoal:=34360131584) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_28 : SubRefute 44722196480 6 :=
  prove_node (M:=44722196480) (target:=10343190528) (ngoal:=34379005952) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579475488) (K:=6) (lanes:=[(44722028544,6),(698781696,6),(44711448576,5),(42960322560,4),(35442266112,4)]) (ball_cons sub_5 (ball_cons sub_24 (ball_cons sub_25 (ball_cons sub_26 (ball_cons sub_27 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_29 : SubRefute 27269632000 6 :=
  prove_node (M:=27269632000) (target:=9802190848) (ngoal:=17467441152) (m60:=0x7ffffffff) (guard:=32) (binit:=32) (K:=6) (lanes:=[(27269529600,6)]) (ball_cons sub_7 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_30 : SubRefute 954433536 5 :=
  prove_node (M:=954433536) (target:=683769856) (ngoal:=270663680) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_31 : SubRefute 62174760960 8 :=
  prove_node (M:=62174760960) (target:=10347450368) (ngoal:=51827310592) (m60:=0x7fffffffffffffff) (guard:=2233928386592) (binit:=2372458125344) (K:=8) (lanes:=[(62174527488,8),(53448478720,8),(62159818752,7),(61218459648,7),(44722196480,7),(27269632000,7),(954433536,6)]) (ball_cons sub_9 (ball_cons sub_17 (ball_cons sub_18 (ball_cons sub_22 (ball_cons sub_28 (ball_cons sub_29 (ball_cons sub_30 ball_nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_32 : SubRefute 872628224 3 :=
  prove_node (M:=872628224) (target:=604045312) (ngoal:=268582912) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_33 : SubRefute 886259712 5 :=
  prove_node (M:=886259712) (target:=616628224) (ngoal:=269631488) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(872628224,4)]) (ball_cons sub_32 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_34 : SubRefute 620908544 3 :=
  prove_node (M:=620908544) (target:=603983872) (ngoal:=16924672) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_35 : SubRefute 630607872 5 :=
  prove_node (M:=630607872) (target:=612372480) (ngoal:=18235392) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(620908544,4)]) (ball_cons sub_34 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_36 : SubRefute 352407552 3 :=
  prove_node (M:=352407552) (target:=67178496) (ngoal:=285229056) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_37 : SubRefute 357912576 5 :=
  prove_node (M:=357912576) (target:=71372800) (ngoal:=286539776) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(352407552,4)]) (ball_cons sub_36 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_38 : SubRefute 889409536 4 :=
  prove_node (M:=889409536) (target:=604049408) (ngoal:=285360128) (m60:=0xffff) (guard:=2080) (binit:=2080) (K:=4) (lanes:=[(872628224,4),(822284288,4)]) (ball_cons sub_32 (ball_cons sub_13 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_39 : SubRefute 903303168 7 :=
  prove_node (M:=903303168) (target:=616632320) (ngoal:=286670848) (m60:=0xfffffffff) (guard:=545392672) (binit:=579213409) (K:=7) (lanes:=[(886259712,6),(835129344,6),(630607872,6),(357912576,6),(889409536,5)]) (ball_cons sub_33 (ball_cons sub_14 (ball_cons sub_35 (ball_cons sub_37 (ball_cons sub_38 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_40 : SubRefute 40349204480 3 :=
  prove_node (M:=40349204480) (target:=1677721600) (ngoal:=38671482880) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_41 : SubRefute 40358903808 5 :=
  prove_node (M:=40358903808) (target:=1686110208) (ngoal:=38672793600) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(40349204480,4)]) (ball_cons sub_40 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_42 : SubRefute 57811402752 6 :=
  prove_node (M:=57811402752) (target:=1690304512) (ngoal:=56121098240) (m60:=0x7ffffffff) (guard:=2080) (binit:=2080) (K:=6) (lanes:=[(53448278016,6),(40358903808,6)]) (ball_cons sub_3 (ball_cons sub_41 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_43 : SubRefute 5452615680 3 :=
  prove_node (M:=5452615680) (target:=1140854784) (ngoal:=4311760896) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_44 : SubRefute 22900985856 5 :=
  prove_node (M:=22900985856) (target:=1140920320) (ngoal:=21760065536) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(5452615680,4)]) (ball_cons sub_43 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_45 : SubRefute 57797726208 6 :=
  prove_node (M:=57797726208) (target:=1677791232) (ngoal:=56119934976) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579479584) (K:=6) (lanes:=[(53435633664,6),(22900985856,6),(40349204480,4),(872628224,4),(620908544,4)]) (ball_cons sub_11 (ball_cons sub_44 (ball_cons sub_40 (ball_cons sub_32 (ball_cons sub_34 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_46 : SubRefute 22554169344 4 :=
  prove_node (M:=22554169344) (target:=1078005760) (ngoal:=21476163584) (m60:=0xfffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_47 : SubRefute 55848419328 3 :=
  prove_node (M:=55848419328) (target:=12648448) (ngoal:=55835770880) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_48 : SubRefute 56922427392 6 :=
  prove_node (M:=56922427392) (target:=1086394368) (ngoal:=55836033024) (m60:=0x7ffffffff) (guard:=133152) (binit:=141408) (K:=6) (lanes:=[(52626395136,6),(22554169344,5),(55848419328,4)]) (ball_cons sub_12 (ball_cons sub_46 (ball_cons sub_47 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_49 : SubRefute 56720621568 4 :=
  prove_node (M:=56720621568) (target:=616562688) (ngoal:=56104058880) (m60:=0xfffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_50 : SubRefute 56720834560 6 :=
  prove_node (M:=56720834560) (target:=616628224) (ngoal:=56104206336) (m60:=0x7ffffffff) (guard:=133152) (binit:=141408) (K:=6) (lanes:=[(886259712,6),(56720621568,5),(55848419328,4)]) (ball_cons sub_33 (ball_cons sub_49 (ball_cons sub_47 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_51 : SubRefute 40359055360 6 :=
  prove_node (M:=40359055360) (target:=1686114304) (ngoal:=38672941056) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579479584) (K:=6) (lanes:=[(40358903808,6),(630607872,6),(35987263488,4),(35442266112,4),(5452615680,4)]) (ball_cons sub_41 (ball_cons sub_35 (ball_cons sub_10 (ball_cons sub_27 (ball_cons sub_43 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_52 : SubRefute 22906490880 6 :=
  prove_node (M:=22906490880) (target:=1145114624) (ngoal:=21761376256) (m60:=0x7ffffffff) (guard:=2080) (binit:=2080) (K:=6) (lanes:=[(22900985856,6),(357912576,6)]) (ball_cons sub_44 (ball_cons sub_37 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_53 : SubRefute 57811619840 8 :=
  prove_node (M:=57811619840) (target:=1690374144) (ngoal:=56121245696) (m60:=0x7fffffffffffffff) (guard:=142971416741920) (binit:=147439273515040) (K:=8) (lanes:=[(53448478720,8),(903303168,8),(57811402752,7),(57797726208,7),(56922427392,7),(56720834560,7),(40359055360,7),(22906490880,7)]) (ball_cons sub_17 (ball_cons sub_39 (ball_cons sub_42 (ball_cons sub_45 (ball_cons sub_48 (ball_cons sub_50 (ball_cons sub_51 (ball_cons sub_52 ball_nil)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_54 : SubRefute 66537902080 9 :=
  prove_node (M:=66537902080) (target:=10414559232) (ngoal:=56123342848) (m60:=0xfffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=9) (lanes:=[(62174760960,9),(57811619840,9)]) (ball_cons sub_31 (ball_cons sub_53 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_55 : SubRefute 27924103168 3 :=
  prove_node (M:=27924103168) (target:=8594653184) (ngoal:=19329449984) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_56 : SubRefute 28360310784 5 :=
  prove_node (M:=28360310784) (target:=8762425344) (ngoal:=19597885440) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(27924103168,4)]) (ball_cons sub_55 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_57 : SubRefute 20406075392 3 :=
  prove_node (M:=20406075392) (target:=1078460416) (ngoal:=19327614976) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_58 : SubRefute 20724842496 5 :=
  prove_node (M:=20724842496) (target:=1112014848) (ngoal:=19612827648) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(20406075392,4)]) (ball_cons sub_57 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_59 : SubRefute 11814043648 3 :=
  prove_node (M:=11814043648) (target:=9664200704) (ngoal:=2149842944) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_60 : SubRefute 11998593024 5 :=
  prove_node (M:=11998593024) (target:=9831972864) (ngoal:=2166620160) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(11814043648,4)]) (ball_cons sub_59 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_61 : SubRefute 28998107136 4 :=
  prove_node (M:=28998107136) (target:=9668395008) (ngoal:=19329712128) (m60:=0xffff) (guard:=2080) (binit:=2080) (K:=4) (lanes:=[(27924103168,4),(26850099200,4)]) (ball_cons sub_55 (ball_cons sub_6 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_62 : SubRefute 29451091968 7 :=
  prove_node (M:=29451091968) (target:=9836167168) (ngoal:=19614924800) (m60:=0xfffffffff) (guard:=545392672) (binit:=579213409) (K:=7) (lanes:=[(28360310784,6),(27269529600,6),(20724842496,6),(11998593024,6),(28998107136,5)]) (ball_cons sub_56 (ball_cons sub_7 (ball_cons sub_58 (ball_cons sub_60 (ball_cons sub_61 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_63 : SubRefute 3271569408 3 :=
  prove_node (M:=3271569408) (target:=1107300352) (ngoal:=2164269056) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_64 : SubRefute 20719939584 5 :=
  prove_node (M:=20719939584) (target:=1107365888) (ngoal:=19612573696) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(3271569408,4)]) (ball_cons sub_63 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_65 : SubRefute 20406153216 5 :=
  prove_node (M:=20406153216) (target:=1078530048) (ngoal:=19327623168) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(20406075392,4)]) (ball_cons sub_57 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_66 : SubRefute 318844928 3 :=
  prove_node (M:=318844928) (target:=33624064) (ngoal:=285220864) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_67 : SubRefute 323825664 5 :=
  prove_node (M:=323825664) (target:=38342656) (ngoal:=285483008) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(318844928,4)]) (ball_cons sub_66 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_68 : SubRefute 3272343552 3 :=
  prove_node (M:=3272343552) (target:=1107820544) (ngoal:=2164523008) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_69 : SubRefute 3272355840 4 :=
  prove_node (M:=3272355840) (target:=1107824640) (ngoal:=2164531200) (m60:=0xffff) (guard:=2080) (binit:=2080) (K:=4) (lanes:=[(3272343552,4),(3271569408,4)]) (ball_cons sub_68 (ball_cons sub_63 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_70 : SubRefute 20724920320 7 :=
  prove_node (M:=20724920320) (target:=1112084480) (ngoal:=19612835840) (m60:=0xfffffffff) (guard:=545392672) (binit:=579213409) (K:=7) (lanes:=[(20724842496,6),(20719939584,6),(20406153216,6),(323825664,6),(3272355840,5)]) (ball_cons sub_58 (ball_cons sub_64 (ball_cons sub_65 (ball_cons sub_67 (ball_cons sub_69 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_71 : SubRefute 29444124672 6 :=
  prove_node (M:=29444124672) (target:=9831550976) (ngoal:=19612573696) (m60:=0x7ffffffff) (guard:=32) (binit:=32) (K:=6) (lanes:=[(20719939584,6)]) (ball_cons sub_64 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_72 : SubRefute 27924209664 5 :=
  prove_node (M:=27924209664) (target:=8594751488) (ngoal:=19329458176) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(27924103168,4)]) (ball_cons sub_55 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_73 : SubRefute 2928640 3 :=
  prove_node (M:=2928640) (target:=561152) (ngoal:=2367488) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_74 : SubRefute 28998217728 6 :=
  prove_node (M:=28998217728) (target:=9668497408) (ngoal:=19329720320) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579475488) (K:=6) (lanes:=[(27924209664,6),(20406153216,6),(26850201600,5),(11814043648,4),(2928640,4)]) (ball_cons sub_72 (ball_cons sub_65 (ball_cons sub_20 (ball_cons sub_59 (ball_cons sub_73 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_75 : SubRefute 51130368 3 :=
  prove_node (M:=51130368) (target:=34082816) (ngoal:=17047552) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_76 : SubRefute 187478016 5 :=
  prove_node (M:=187478016) (target:=168333312) (ngoal:=19144704) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(51130368,4)]) (ball_cons sub_75 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_77 : SubRefute 11995754496 4 :=
  prove_node (M:=11995754496) (target:=9831485440) (ngoal:=2164269056) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_78 : SubRefute 10740080640 3 :=
  prove_node (M:=10740080640) (target:=8590491648) (ngoal:=2149588992) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_79 : SubRefute 3222024192 3 :=
  prove_node (M:=3222024192) (target:=1074270208) (ngoal:=2147753984) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_80 : SubRefute 11998638080 6 :=
  prove_node (M:=11998638080) (target:=9832009728) (ngoal:=2166628352) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579475488) (K:=6) (lanes:=[(11998593024,6),(187478016,6),(11995754496,5),(10740080640,4),(3222024192,4)]) (ball_cons sub_60 (ball_cons sub_76 (ball_cons sub_77 (ball_cons sub_78 (ball_cons sub_79 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_81 : SubRefute 443129856 5 :=
  prove_node (M:=443129856) (target:=172589056) (ngoal:=270540800) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=5) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_82 : SubRefute 29451202560 8 :=
  prove_node (M:=29451202560) (target:=9836269568) (ngoal:=19614932992) (m60:=0x7fffffffffffffff) (guard:=2233928386592) (binit:=2372458125344) (K:=8) (lanes:=[(29451091968,8),(20724920320,8),(29444124672,7),(28998217728,7),(27269632000,7),(11998638080,7),(443129856,6)]) (ball_cons sub_62 (ball_cons sub_70 (ball_cons sub_71 (ball_cons sub_74 (ball_cons sub_29 (ball_cons sub_80 (ball_cons sub_81 ball_nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_83 : SubRefute 64356089856 7 :=
  prove_node (M:=64356089856) (target:=10381426688) (ngoal:=53974663168) (m60:=0xffffffffffffff) (guard:=32) (binit:=31) (K:=7) (lanes:=[(62174527488,8)]) (ball_cons sub_9 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_84 : SubRefute 38168166400 3 :=
  prove_node (M:=38168166400) (target:=1644167168) (ngoal:=36523999232) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_85 : SubRefute 839065600 3 :=
  prove_node (M:=839065600) (target:=570490880) (ngoal:=268574720) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_86 : SubRefute 587345920 3 :=
  prove_node (M:=587345920) (target:=570429440) (ngoal:=16916480) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_87 : SubRefute 55616679936 6 :=
  prove_node (M:=55616679936) (target:=1644236800) (ngoal:=53972443136) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579479584) (K:=6) (lanes:=[(53435633664,6),(20719939584,6),(38168166400,4),(839065600,4),(587345920,4)]) (ball_cons sub_11 (ball_cons sub_64 (ball_cons sub_84 (ball_cons sub_85 (ball_cons sub_86 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_88 : SubRefute 64340865024 7 :=
  prove_node (M:=64340865024) (target:=10368421888) (ngoal:=53972443136) (m60:=0xffffffffffffff) (guard:=2080) (binit:=2080) (K:=7) (lanes:=[(62159818752,7),(55616679936,7)]) (ball_cons sub_18 (ball_cons sub_87 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_89 : SubRefute 55630049280 7 :=
  prove_node (M:=55630049280) (target:=1657344000) (ngoal:=53972705280) (m60:=0xffffffffffffffff) (guard:=32) (binit:=31) (K:=7) (lanes:=[(53448478720,8)]) (ball_cons sub_17 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_90 : SubRefute 45812809728 4 :=
  prove_node (M:=45812809728) (target:=9303490560) (ngoal:=36509319168) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_91 : SubRefute 37590138880 3 :=
  prove_node (M:=37590138880) (target:=1082654720) (ngoal:=36507484160) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_92 : SubRefute 46903590912 6 :=
  prove_node (M:=46903590912) (target:=10377232384) (ngoal:=36526358528) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579475488) (K:=6) (lanes:=[(44722028544,6),(11998593024,6),(45812809728,5),(38168166400,4),(37590138880,4)]) (ball_cons sub_5 (ball_cons sub_60 (ball_cons sub_90 (ball_cons sub_84 (ball_cons sub_91 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_93 : SubRefute 715825152 4 :=
  prove_node (M:=715825152) (target:=713588736) (ngoal:=2236416) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_94 : SubRefute 9318400 3 :=
  prove_node (M:=9318400) (target:=8916992) (ngoal:=401408) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_95 : SubRefute 732868608 6 :=
  prove_node (M:=732868608) (target:=713592832) (ngoal:=19275776) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579475488) (K:=6) (lanes:=[(698781696,6),(187478016,6),(715825152,5),(587345920,4),(9318400,4)]) (ball_cons sub_24 (ball_cons sub_76 (ball_cons sub_93 (ball_cons sub_86 (ball_cons sub_94 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_96 : SubRefute 45108166656 3 :=
  prove_node (M:=45108166656) (target:=8598847488) (ngoal:=36509319168) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_97 : SubRefute 46903767040 7 :=
  prove_node (M:=46903767040) (target:=10377269248) (ngoal:=36526497792) (m60:=0x7fffffffffffffff) (guard:=2233928386592) (binit:=2443358373920) (K:=7) (lanes:=[(46903590912,7),(44722196480,7),(11998638080,7),(732868608,7),(45108166656,4),(38168166400,4),(37590138880,4)]) (ball_cons sub_92 (ball_cons sub_28 (ball_cons sub_80 (ball_cons sub_95 (ball_cons sub_96 (ball_cons sub_84 (ball_cons sub_91 ball_nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_98 : SubRefute 64356331520 9 :=
  prove_node (M:=64356331520) (target:=10381529088) (ngoal:=53974802432) (m60:=0x7ffffffffffffffffffffffff) (guard:=9150170671482912) (binit:=10007928270886944) (K:=9) (lanes:=[(62174760960,9),(29451202560,9),(64356089856,8),(64340865024,8),(55630049280,8),(46903767040,8),(732868608,7),(61083746304,6),(60144451584,6)]) (ball_cons sub_31 (ball_cons sub_82 (ball_cons sub_83 (ball_cons sub_88 (ball_cons sub_89 (ball_cons sub_97 (ball_cons sub_95 (ball_cons sub_1 (ball_cons sub_19 ball_nil))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_99 : SubRefute 68719472640 10 :=
  prove_node (M:=68719472640) (target:=10448637952) (ngoal:=58270834688) (m60:=0xffffffffffffffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=10) (lanes:=[(66537902080,10),(64356331520,10)]) (ball_cons sub_54 (ball_cons sub_98 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_100 : SubRefute 44023417408 3 :=
  prove_node (M:=44023417408) (target:=9663678464) (ngoal:=34359738944) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_101 : SubRefute 44711283264 5 :=
  prove_node (M:=44711283264) (target:=10334767104) (ngoal:=34376516160) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(44023417408,4)]) (ball_cons sub_100 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_102 : SubRefute 61069069824 4 :=
  prove_node (M:=61069069824) (target:=9261025280) (ngoal:=51808044544) (m60:=0xfffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_103 : SubRefute 27262977600 3 :=
  prove_node (M:=27262977600) (target:=9797894144) (ngoal:=17465083456) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_104 : SubRefute 62159588928 6 :=
  prove_node (M:=62159588928) (target:=10334767104) (ngoal:=51824821824) (m60:=0x7ffffffff) (guard:=133152) (binit:=141408) (K:=6) (lanes:=[(44711283264,6),(61069069824,5),(27262977600,4)]) (ball_cons sub_101 (ball_cons sub_102 (ball_cons sub_103 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_105 : SubRefute 60144225792 5 :=
  prove_node (M:=60144225792) (target:=8602519552) (ngoal:=51541706240) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(60144222208,4)]) (ball_cons sub_0 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_106 : SubRefute 52626197568 5 :=
  prove_node (M:=52626197568) (target:=1086326784) (ngoal:=51539870784) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(52626194432,4)]) (ball_cons sub_2 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_107 : SubRefute 61218229824 6 :=
  prove_node (M:=61218229824) (target:=9676261376) (ngoal:=51541968448) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579479584) (K:=6) (lanes:=[(60144225792,6),(52626197568,6),(44034162688,4),(44023417408,4),(26850099200,4)]) (ball_cons sub_105 (ball_cons sub_106 (ball_cons sub_4 (ball_cons sub_100 (ball_cons sub_6 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_108 : SubRefute 62174531136 8 :=
  prove_node (M:=62174531136) (target:=10347350016) (ngoal:=51827181120) (m60:=0x7fffffffffffffff) (guard:=34905131040) (binit:=37086697568) (K:=8) (lanes:=[(62174527488,8),(62159588928,7),(61218229824,7),(60144225792,6),(52626197568,6),(44711283264,6)]) (ball_cons sub_9 (ball_cons sub_104 (ball_cons sub_107 (ball_cons sub_105 (ball_cons sub_106 (ball_cons sub_101 ball_nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_109 : SubRefute 13958644544 3 :=
  prove_node (M:=13958644544) (target:=9663676672) (ngoal:=4294967872) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_110 : SubRefute 14176748352 5 :=
  prove_node (M:=14176748352) (target:=9865003264) (ngoal:=4311745088) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(13958644544,4)]) (ball_cons sub_109 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_111 : SubRefute 47982840576 4 :=
  prove_node (M:=47982840576) (target:=9328134400) (ngoal:=38654706176) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_112 : SubRefute 39728449856 3 :=
  prove_node (M:=39728449856) (target:=1073744128) (ngoal:=38654705728) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_113 : SubRefute 49073359680 6 :=
  prove_node (M:=49073359680) (target:=10401876224) (ngoal:=38671483456) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579475488) (K:=6) (lanes:=[(44711283264,6),(14176748352,6),(47982840576,5),(40349204480,4),(39728449856,4)]) (ball_cons sub_101 (ball_cons sub_110 (ball_cons sub_111 (ball_cons sub_40 (ball_cons sub_112 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_114 : SubRefute 47244643072 3 :=
  prove_node (M:=47244643072) (target:=8589936896) (ngoal:=38654706176) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_115 : SubRefute 47256177408 5 :=
  prove_node (M:=47256177408) (target:=8598325504) (ngoal:=38657851904) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(47244643072,4)]) (ball_cons sub_114 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_116 : SubRefute 39738149184 5 :=
  prove_node (M:=39738149184) (target:=1082132736) (ngoal:=38656016448) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(39728449856,4)]) (ball_cons sub_112 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_117 : SubRefute 48330181440 6 :=
  prove_node (M:=48330181440) (target:=9672067328) (ngoal:=38658114112) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579479584) (K:=6) (lanes:=[(47256177408,6),(39738149184,6),(44034162688,4),(44023417408,4),(13958644544,4)]) (ball_cons sub_115 (ball_cons sub_116 (ball_cons sub_4 (ball_cons sub_100 (ball_cons sub_109 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_118 : SubRefute 47994374912 6 :=
  prove_node (M:=47994374912) (target:=9336523008) (ngoal:=38657851904) (m60:=0x7ffffffff) (guard:=32) (binit:=32) (K:=6) (lanes:=[(47256177408,6)]) (ball_cons sub_115 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_119 : SubRefute 14180155392 4 :=
  prove_node (M:=14180155392) (target:=9865003008) (ngoal:=4315152384) (m60:=0xfffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_120 : SubRefute 221512512 3 :=
  prove_node (M:=221512512) (target:=201326848) (ngoal:=20185664) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_121 : SubRefute 14180156224 6 :=
  prove_node (M:=14180156224) (target:=9865003264) (ngoal:=4315152960) (m60:=0x7ffffffff) (guard:=133152) (binit:=141408) (K:=6) (lanes:=[(14176748352,6),(14180155392,5),(221512512,4)]) (ball_cons sub_110 (ball_cons sub_119 (ball_cons sub_120 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_122 : SubRefute 766774080 4 :=
  prove_node (M:=766774080) (target:=746588416) (ngoal:=20185664) (m60:=0xfffffffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_123 : SubRefute 49085156160 8 :=
  prove_node (M:=49085156160) (target:=10410264832) (ngoal:=38674891328) (m60:=0xffffffffffffffff) (guard:=585610922974906400) (binit:=640226004170053729) (K:=8) (lanes:=[(49073359680,7),(48330181440,7),(47994374912,7),(14180156224,7),(47256177408,6),(44722028544,6),(44711283264,6),(40358903808,6),(39738149184,6),(766774080,5)]) (ball_cons sub_113 (ball_cons sub_117 (ball_cons sub_118 (ball_cons sub_121 (ball_cons sub_115 (ball_cons sub_5 (ball_cons sub_101 (ball_cons sub_41 (ball_cons sub_116 (ball_cons sub_122 ball_nil)))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_124 : SubRefute 66537656128 9 :=
  prove_node (M:=66537656128) (target:=10414459136) (ngoal:=56123196992) (m60:=0x7ffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=9) (lanes:=[(62174531136,9),(49085156160,9)]) (ball_cons sub_108 (ball_cons sub_123 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_125 : SubRefute 30534534912 4 :=
  prove_node (M:=30534534912) (target:=8791261440) (ngoal:=21743273472) (m60:=0xfffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_126 : SubRefute 31625054016 6 :=
  prove_node (M:=31625054016) (target:=9865003264) (ngoal:=21760050752) (m60:=0x7ffffffff) (guard:=133152) (binit:=141408) (K:=6) (lanes:=[(14176748352,6),(30534534912,5),(27262977600,4)]) (ball_cons sub_110 (ball_cons sub_125 (ball_cons sub_103 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_127 : SubRefute 31146116928 5 :=
  prove_node (M:=31146116928) (target:=9667870976) (ngoal:=21478245952) (m60:=0xffffffff) (guard:=2080) (binit:=2145) (K:=5) (lanes:=[(26850099200,4),(13958644544,4)]) (ball_cons sub_6 (ball_cons sub_109 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_128 : SubRefute 5452595520 3 :=
  prove_node (M:=5452595520) (target:=1140850944) (ngoal:=4311744576) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_129 : SubRefute 340788480 3 :=
  prove_node (M:=340788480) (target:=71303424) (ngoal:=269485056) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_130 : SubRefute 22906406208 5 :=
  prove_node (M:=22906406208) (target:=1145045248) (ngoal:=21761360960) (m60:=0xffffffff) (guard:=2080) (binit:=2145) (K:=5) (lanes:=[(5452595520,4),(340788480,4)]) (ball_cons sub_128 (ball_cons sub_129 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_131 : SubRefute 26178748416 3 :=
  prove_node (M:=26178748416) (target:=8728346624) (ngoal:=17450401792) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_132 : SubRefute 30541873152 5 :=
  prove_node (M:=30541873152) (target:=8795455488) (ngoal:=21746417664) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(26178748416,4)]) (ball_cons sub_131 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_133 : SubRefute 477102080 3 :=
  prove_node (M:=477102080) (target:=205520896) (ngoal:=271581184) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_134 : SubRefute 477103872 5 :=
  prove_node (M:=477103872) (target:=205521152) (ngoal:=271582720) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(477102080,4)]) (ball_cons sub_133 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_135 : SubRefute 31632656192 8 :=
  prove_node (M:=31632656192) (target:=9869197568) (ngoal:=21763458624) (m60:=0xfffffffffffffff) (guard:=2233928386592) (binit:=2373548910689) (K:=8) (lanes:=[(31625054016,7),(14180156224,7),(31146116928,6),(22906406208,6),(30541873152,6),(27269529600,6),(477103872,6)]) (ball_cons sub_126 (ball_cons sub_121 (ball_cons sub_127 (ball_cons sub_130 (ball_cons sub_132 (ball_cons sub_7 (ball_cons sub_134 ball_nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_136 : SubRefute 11811160768 3 :=
  prove_node (M:=11811160768) (target:=9663676544) (ngoal:=2147484224) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_137 : SubRefute 11995710144 5 :=
  prove_node (M:=11995710144) (target:=9831448704) (ngoal:=2164261440) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(11811160768,4)]) (ball_cons sub_136 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_138 : SubRefute 28353496704 4 :=
  prove_node (M:=28353496704) (target:=8757706880) (ngoal:=19595789824) (m60:=0xfffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_139 : SubRefute 29444015808 6 :=
  prove_node (M:=29444015808) (target:=9831448704) (ngoal:=19612567104) (m60:=0x7ffffffff) (guard:=133152) (binit:=141408) (K:=6) (lanes:=[(11995710144,6),(28353496704,5),(27262977600,4)]) (ball_cons sub_137 (ball_cons sub_138 (ball_cons sub_103 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_140 : SubRefute 27924104832 5 :=
  prove_node (M:=27924104832) (target:=8594653312) (ngoal:=19329451520) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(27924103168,4)]) (ball_cons sub_55 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_141 : SubRefute 20406076608 5 :=
  prove_node (M:=20406076608) (target:=1078460544) (ngoal:=19327616064) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(20406075392,4)]) (ball_cons sub_57 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_142 : SubRefute 28998108864 6 :=
  prove_node (M:=28998108864) (target:=9668395136) (ngoal:=19329713728) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579479584) (K:=6) (lanes:=[(27924104832,6),(20406076608,6),(26850099200,4),(11814043648,4),(11811160768,4)]) (ball_cons sub_140 (ball_cons sub_141 (ball_cons sub_6 (ball_cons sub_59 (ball_cons sub_136 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_143 : SubRefute 29451093696 8 :=
  prove_node (M:=29451093696) (target:=9836167296) (ngoal:=19614926400) (m60:=0x7fffffffffffffff) (guard:=34905131040) (binit:=37086697568) (K:=8) (lanes:=[(29451091968,8),(29444015808,7),(28998108864,7),(27924104832,6),(20406076608,6),(11995710144,6)]) (ball_cons sub_62 (ball_cons sub_139 (ball_cons sub_142 (ball_cons sub_140 (ball_cons sub_141 (ball_cons sub_137 ball_nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_144 : SubRefute 33814218688 9 :=
  prove_node (M:=33814218688) (target:=9903276416) (ngoal:=23910942272) (m60:=0x7ffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=9) (lanes:=[(31632656192,9),(29451093696,9)]) (ball_cons sub_135 (ball_cons sub_143 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_145 : SubRefute 64440241920 6 :=
  prove_node (M:=64440241920) (target:=8602519808) (ngoal:=55837722112) (m60:=0x7ffffffff) (guard:=2080) (binit:=2080) (K:=6) (lanes:=[(60144225792,6),(47256177408,6)]) (ball_cons sub_105 (ball_cons sub_115 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_146 : SubRefute 15032386432 3 :=
  prove_node (M:=15032386432) (target:=8589934976) (ngoal:=6442451456) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_147 : SubRefute 15036056448 5 :=
  prove_node (M:=15036056448) (target:=8590459264) (ngoal:=6445597184) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(15032386432,4)]) (ball_cons sub_146 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_148 : SubRefute 32220120960 6 :=
  prove_node (M:=32220120960) (target:=8594653568) (ngoal:=23625467392) (m60:=0x7ffffffff) (guard:=2080) (binit:=2080) (K:=6) (lanes:=[(27924104832,6),(15036056448,6)]) (ball_cons sub_140 (ball_cons sub_147 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_149 : SubRefute 55848209664 4 :=
  prove_node (M:=55848209664) (target:=12585216) (ngoal:=55835624448) (m60:=0xfffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_150 : SubRefute 57996217728 4 :=
  prove_node (M:=57996217728) (target:=13109632) (ngoal:=57983108096) (m60:=0xfffffffff) (guard:=32) (binit:=31) (K:=4) (lanes:=[(55848209664,5)]) (ball_cons sub_149 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_151 : SubRefute 45097159296 3 :=
  prove_node (M:=45097159296) (target:=8589936768) (ngoal:=36507222528) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_152 : SubRefute 66588249984 7 :=
  prove_node (M:=66588249984) (target:=8603044224) (ngoal:=57985205760) (m60:=0xffffffffffffff) (guard:=545392672) (binit:=596518944) (K:=7) (lanes:=[(64440241920,7),(32220120960,7),(57996217728,5),(45108166656,4),(45097159296,4)]) (ball_cons sub_145 (ball_cons sub_148 (ball_cons sub_150 (ball_cons sub_96 (ball_cons sub_151 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_153 : SubRefute 65446871040 6 :=
  prove_node (M:=65446871040) (target:=9340715008) (ngoal:=56106156032) (m60:=0xfffffffff) (guard:=2080) (binit:=2080) (K:=6) (lanes:=[(61083746304,6),(30541873152,6)]) (ball_cons sub_1 (ball_cons sub_132 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_154 : SubRefute 65446874880 7 :=
  prove_node (M:=65446874880) (target:=9340717312) (ngoal:=56106157568) (m60:=0xffffffffffffffff) (guard:=2080) (binit:=2080) (K:=7) (lanes:=[(65446871040,7),(64440241920,7)]) (ball_cons sub_153 (ball_cons sub_145 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_155 : SubRefute 32723435520 6 :=
  prove_node (M:=32723435520) (target:=8829534208) (ngoal:=23893901312) (m60:=0xfffffffff) (guard:=2080) (binit:=2080) (K:=6) (lanes:=[(30541873152,6),(28360310784,6)]) (ball_cons sub_132 (ball_cons sub_56 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_156 : SubRefute 32723437440 7 :=
  prove_node (M:=32723437440) (target:=8829534592) (ngoal:=23893902848) (m60:=0xffffffffffffffff) (guard:=2080) (binit:=2080) (K:=7) (lanes:=[(32723435520,7),(32220120960,7)]) (ball_cons sub_155 (ball_cons sub_148 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_157 : SubRefute 50175937408 6 :=
  prove_node (M:=50175937408) (target:=9370601856) (ngoal:=40805335552) (m60:=0xfffffffffffffff) (guard:=32) (binit:=31) (K:=6) (lanes:=[(47994374912,7)]) (ball_cons sub_118 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_158 : SubRefute 1022365440 6 :=
  prove_node (M:=1022365440) (target:=750782720) (ngoal:=271582720) (m60:=0x7ffffffff) (guard:=32) (binit:=32) (K:=6) (lanes:=[(477103872,6)]) (ball_cons sub_134 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_159 : SubRefute 1056444288 6 :=
  prove_node (M:=1056444288) (target:=784861568) (ngoal:=271582720) (m60:=0x3ffffffffffff) (guard:=32) (binit:=31) (K:=6) (lanes:=[(1022365440,7)]) (ball_cons sub_158 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_160 : SubRefute 63265308672 5 :=
  prove_node (M:=63265308672) (target:=9307684864) (ngoal:=53957623808) (m60:=0x7ffffffff) (guard:=32) (binit:=31) (K:=5) (lanes:=[(61083746304,6)]) (ball_cons sub_1 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_161 : SubRefute 45801802368 4 :=
  prove_node (M:=45801802368) (target:=9294579840) (ngoal:=36507222528) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_162 : SubRefute 63250108032 5 :=
  prove_node (M:=63250108032) (target:=9294579840) (ngoal:=53955528192) (m60:=0xfffffffff) (guard:=2080) (binit:=2080) (K:=5) (lanes:=[(61069069824,5),(45801802368,5)]) (ball_cons sub_102 (ball_cons sub_161 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_163 : SubRefute 67628437376 8 :=
  prove_node (M:=67628437376) (target:=9374796160) (ngoal:=58253641216) (m60:=0x7ffffffffffffffffffffffff) (guard:=2233928386592) (binit:=2373531863072) (K:=8) (lanes:=[(66588249984,8),(65446874880,8),(32723437440,8),(50175937408,7),(1056444288,7),(63265308672,6),(63250108032,6)]) (ball_cons sub_152 (ball_cons sub_154 (ball_cons sub_156 (ball_cons sub_157 (ball_cons sub_159 (ball_cons sub_160 (ball_cons sub_162 ball_nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_164 : SubRefute 51266718656 8 :=
  prove_node (M:=51266718656) (target:=10444343680) (ngoal:=40822374976) (m60:=0x7ffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=8) (lanes:=[(49085156160,9)]) (ball_cons sub_123 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_165 : SubRefute 1039404864 6 :=
  prove_node (M:=1039404864) (target:=750782720) (ngoal:=288622144) (m60:=0xffffffffffffff) (guard:=32) (binit:=31) (K:=6) (lanes:=[(1022365440,7)]) (ball_cons sub_158 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_166 : SubRefute 1073483712 7 :=
  prove_node (M:=1073483712) (target:=784861568) (ngoal:=288622144) (m60:=0xffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=7) (lanes:=[(1056444288,7),(1039404864,7)]) (ball_cons sub_159 (ball_cons sub_165 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_167 : SubRefute 37580966080 3 :=
  prove_node (M:=37580966080) (target:=1073744000) (ngoal:=36507222080) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_168 : SubRefute 46892321472 6 :=
  prove_node (M:=46892321472) (target:=10368321664) (ngoal:=36523999808) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579475488) (K:=6) (lanes:=[(44711283264,6),(11995710144,6),(45801802368,5),(38168166400,4),(37580966080,4)]) (ball_cons sub_101 (ball_cons sub_137 (ball_cons sub_161 (ball_cons sub_84 (ball_cons sub_167 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_169 : SubRefute 64340627136 7 :=
  prove_node (M:=64340627136) (target:=10368321664) (ngoal:=53972305472) (m60:=0xffffffffffffff) (guard:=2080) (binit:=2080) (K:=7) (lanes:=[(62159588928,7),(46892321472,7)]) (ball_cons sub_104 (ball_cons sub_168 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_170 : SubRefute 7633633280 3 :=
  prove_node (M:=7633633280) (target:=1174405120) (ngoal:=6459228160) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_171 : SubRefute 7635468288 5 :=
  prove_node (M:=7635468288) (target:=1174929408) (ngoal:=6460538880) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(7633633280,4)]) (ball_cons sub_170 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_172 : SubRefute 25087967232 6 :=
  prove_node (M:=25087967232) (target:=1179123712) (ngoal:=23908843520) (m60:=0x7ffffffff) (guard:=2080) (binit:=2080) (K:=6) (lanes:=[(20724842496,6),(7635468288,6)]) (ball_cons sub_58 (ball_cons sub_171 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_173 : SubRefute 58902183936 4 :=
  prove_node (M:=58902183936) (target:=650641408) (ngoal:=58251542528) (m60:=0xfffffffff) (guard:=32) (binit:=31) (K:=4) (lanes:=[(56720621568,5)]) (ball_cons sub_49 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_174 : SubRefute 59992965120 7 :=
  prove_node (M:=59992965120) (target:=1724383232) (ngoal:=58268581888) (m60:=0xffffffffffffff) (guard:=545392672) (binit:=596518944) (K:=7) (lanes:=[(57811402752,7),(25087967232,7),(58902183936,5),(38168166400,4),(37590138880,4)]) (ball_cons sub_42 (ball_cons sub_172 (ball_cons sub_173 (ball_cons sub_84 (ball_cons sub_91 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_175 : SubRefute 56922213696 6 :=
  prove_node (M:=56922213696) (target:=1086327040) (ngoal:=55835886656) (m60:=0x7ffffffff) (guard:=2080) (binit:=2080) (K:=6) (lanes:=[(52626197568,6),(39738149184,6)]) (ball_cons sub_106 (ball_cons sub_116 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_176 : SubRefute 7516193216 3 :=
  prove_node (M:=7516193216) (target:=1073742208) (ngoal:=6442451008) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_177 : SubRefute 7518028224 5 :=
  prove_node (M:=7518028224) (target:=1074266496) (ngoal:=6443761728) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(7516193216,4)]) (ball_cons sub_176 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_178 : SubRefute 24702092736 6 :=
  prove_node (M:=24702092736) (target:=1078460800) (ngoal:=23623631936) (m60:=0x7ffffffff) (guard:=2080) (binit:=2080) (K:=6) (lanes:=[(20406076608,6),(7518028224,6)]) (ball_cons sub_141 (ball_cons sub_177 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_179 : SubRefute 59070221760 7 :=
  prove_node (M:=59070221760) (target:=1086851456) (ngoal:=57983370304) (m60:=0xffffffffffffff) (guard:=545392672) (binit:=596518944) (K:=7) (lanes:=[(56922213696,7),(24702092736,7),(57996217728,5),(37590138880,4),(37580966080,4)]) (ball_cons sub_175 (ball_cons sub_178 (ball_cons sub_150 (ball_cons sub_91 (ball_cons sub_167 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_180 : SubRefute 68719218624 10 :=
  prove_node (M:=68719218624) (target:=10448537984) (ngoal:=58270680640) (m60:=0xffffffffffffffffffffffffffffffffffff) (guard:=9150170671482912) (binit:=9722056338184224) (K:=10) (lanes:=[(66537656128,10),(33814218688,10),(67628437376,9),(51266718656,9),(1073483712,8),(64356089856,8),(64340627136,8),(59992965120,8),(59070221760,8)]) (ball_cons sub_124 (ball_cons sub_144 (ball_cons sub_163 (ball_cons sub_164 (ball_cons sub_166 (ball_cons sub_83 (ball_cons sub_169 (ball_cons sub_174 (ball_cons sub_179 ball_nil))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_181 : SubRefute 68719476672 11 :=
  prove_node (M:=68719476672) (target:=10448640384) (ngoal:=58270836288) (m60:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=11) (lanes:=[(68719472640,11),(68719218624,11)]) (ball_cons sub_99 (ball_cons sub_180 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_182 : SubRefute 66537905984 10 :=
  prove_node (M:=66537905984) (target:=10414561536) (ngoal:=56123344448) (m60:=0xfffffffffffffffffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=10) (lanes:=[(66537902080,10),(66537656128,10)]) (ball_cons sub_54 (ball_cons sub_124 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_183 : SubRefute 66537902141 9 :=
  prove_node (M:=66537902141) (target:=10414559232) (ngoal:=56123342909) (m60:=0x3fffffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=9) (lanes:=[(66537902080,10)]) (ball_cons sub_54 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_184 : SubRefute 66537656189 9 :=
  prove_node (M:=66537656189) (target:=10414459136) (ngoal:=56123197053) (m60:=0xffffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=9) (lanes:=[(66537656128,10)]) (ball_cons sub_124 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_185 : SubRefute 42949839360 3 :=
  prove_node (M:=42949839360) (target:=8589969408) (ngoal:=34359869952) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_186 : SubRefute 60129775104 5 :=
  prove_node (M:=60129775104) (target:=8590034944) (ngoal:=51539740160) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(42949839360,4)]) (ball_cons sub_185 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_187 : SubRefute 10652160 3 :=
  prove_node (M:=10652160) (target:=8423424) (ngoal:=2228736) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_188 : SubRefute 14913024 5 :=
  prove_node (M:=14913024) (target:=12683264) (ngoal:=2229760) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(10652160,4)]) (ball_cons sub_187 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_189 : SubRefute 42960161280 3 :=
  prove_node (M:=42960161280) (target:=8598325248) (ngoal:=34361836032) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_190 : SubRefute 42960325120 4 :=
  prove_node (M:=42960325120) (target:=8598358016) (ngoal:=34361967104) (m60:=0xffff) (guard:=2080) (binit:=2080) (K:=4) (lanes:=[(42960322560,4),(42960161280,4)]) (ball_cons sub_26 (ball_cons sub_189 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_191 : SubRefute 60144455168 7 :=
  prove_node (M:=60144455168) (target:=8602617856) (ngoal:=51541837312) (m60:=0xfffffffff) (guard:=545392672) (binit:=579213409) (K:=7) (lanes:=[(60144451584,6),(60144225792,6),(60129775104,6),(14913024,6),(42960325120,5)]) (ball_cons sub_19 (ball_cons sub_105 (ball_cons sub_186 (ball_cons sub_188 (ball_cons sub_190 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_192 : SubRefute 5326080 3 :=
  prove_node (M:=5326080) (target:=4260096) (ngoal:=1065984) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_193 : SubRefute 13847808 5 :=
  prove_node (M:=13847808) (target:=12650752) (ngoal:=1197056) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(5326080,4)]) (ball_cons sub_192 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_194 : SubRefute 11717376 5 :=
  prove_node (M:=11717376) (target:=8423680) (ngoal:=3293696) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(10652160,4)]) (ball_cons sub_187 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_195 : SubRefute 7456512 5 :=
  prove_node (M:=7456512) (target:=4292864) (ngoal:=3163648) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(5326080,4)]) (ball_cons sub_192 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_196 : SubRefute 232960 3 :=
  prove_node (M:=232960) (target:=100352) (ngoal:=132608) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_197 : SubRefute 216320 3 :=
  prove_node (M:=216320) (target:=67840) (ngoal:=148480) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_198 : SubRefute 249600 4 :=
  prove_node (M:=249600) (target:=100608) (ngoal:=148992) (m60:=0xffff) (guard:=2080) (binit:=2080) (K:=4) (lanes:=[(232960,4),(216320,4)]) (ball_cons sub_196 (ball_cons sub_197 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_199 : SubRefute 15978240 7 :=
  prove_node (M:=15978240) (target:=12683520) (ngoal:=3294720) (m60:=0xfffffffff) (guard:=545392672) (binit:=579213409) (K:=7) (lanes:=[(14913024,6),(13847808,6),(11717376,6),(7456512,6),(249600,5)]) (ball_cons sub_188 (ball_cons sub_193 (ball_cons sub_194 (ball_cons sub_195 (ball_cons sub_198 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_200 : SubRefute 30072225792 4 :=
  prove_node (M:=30072225792) (target:=8594227200) (ngoal:=21477998592) (m60:=0xfffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_201 : SubRefute 64440483840 6 :=
  prove_node (M:=64440483840) (target:=8602615808) (ngoal:=55837868032) (m60:=0x7ffffffff) (guard:=133152) (binit:=141408) (K:=6) (lanes:=[(60144451584,6),(30072225792,5),(55848419328,4)]) (ball_cons sub_19 (ball_cons sub_200 (ball_cons sub_47 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_202 : SubRefute 12884951808 3 :=
  prove_node (M:=12884951808) (target:=8589967616) (ngoal:=4294984192) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_203 : SubRefute 30064887552 5 :=
  prove_node (M:=30064887552) (target:=8590033152) (ngoal:=21474854400) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(12884951808,4)]) (ball_cons sub_202 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_204 : SubRefute 183040 3 :=
  prove_node (M:=183040) (target:=35072) (ngoal:=147968) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_205 : SubRefute 64424759040 6 :=
  prove_node (M:=64424759040) (target:=8590035200) (ngoal:=55834723840) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579479584) (K:=6) (lanes:=[(60129775104,6),(30064887552,6),(47244643072,4),(216320,4),(183040,4)]) (ball_cons sub_186 (ball_cons sub_203 (ball_cons sub_114 (ball_cons sub_197 (ball_cons sub_204 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_206 : SubRefute 55848422656 6 :=
  prove_node (M:=55848422656) (target:=12650752) (ngoal:=55835771904) (m60:=0x7ffffffff) (guard:=133152) (binit:=141408) (K:=6) (lanes:=[(13847808,6),(55848209664,5),(55848419328,4)]) (ball_cons sub_193 (ball_cons sub_149 (ball_cons sub_47 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_207 : SubRefute 47256357632 6 :=
  prove_node (M:=47256357632) (target:=8598358272) (ngoal:=38657999360) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579479584) (K:=6) (lanes:=[(47256177408,6),(11717376,6),(42960322560,4),(42949839360,4),(12884951808,4)]) (ball_cons sub_115 (ball_cons sub_194 (ball_cons sub_26 (ball_cons sub_185 (ball_cons sub_202 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_208 : SubRefute 30072227584 6 :=
  prove_node (M:=30072227584) (target:=8594227456) (ngoal:=21478000128) (m60:=0x7ffffffff) (guard:=2080) (binit:=2080) (K:=6) (lanes:=[(30064887552,6),(7456512,6)]) (ball_cons sub_203 (ball_cons sub_195 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_209 : SubRefute 64440487680 8 :=
  prove_node (M:=64440487680) (target:=8602618112) (ngoal:=55837869568) (m60:=0x7fffffffffffffff) (guard:=142971416741920) (binit:=147439273515040) (K:=8) (lanes:=[(60144455168,8),(15978240,8),(64440483840,7),(64440241920,7),(64424759040,7),(55848422656,7),(47256357632,7),(30072227584,7)]) (ball_cons sub_191 (ball_cons sub_199 (ball_cons sub_201 (ball_cons sub_145 (ball_cons sub_205 (ball_cons sub_206 (ball_cons sub_207 (ball_cons sub_208 ball_nil)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_210 : SubRefute 35433617472 3 :=
  prove_node (M:=35433617472) (target:=1073747968) (ngoal:=34359869504) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_211 : SubRefute 52613553216 5 :=
  prove_node (M:=52613553216) (target:=1073813504) (ngoal:=51539739712) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(35433617472,4)]) (ball_cons sub_210 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_212 : SubRefute 8788032 3 :=
  prove_node (M:=8788032) (target:=8394752) (ngoal:=393280) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_213 : SubRefute 13048896 5 :=
  prove_node (M:=13048896) (target:=12654592) (ngoal:=394304) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(8788032,4)]) (ball_cons sub_212 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_214 : SubRefute 35442133056 3 :=
  prove_node (M:=35442133056) (target:=1082132480) (ngoal:=34360000576) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_215 : SubRefute 35442268224 4 :=
  prove_node (M:=35442268224) (target:=1082136576) (ngoal:=34360131648) (m60:=0xffff) (guard:=2080) (binit:=2080) (K:=4) (lanes:=[(35442266112,4),(35442133056,4)]) (ball_cons sub_27 (ball_cons sub_214 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_216 : SubRefute 52626398272 7 :=
  prove_node (M:=52626398272) (target:=1086396416) (ngoal:=51540001856) (m60:=0xfffffffff) (guard:=545392672) (binit:=579213409) (K:=7) (lanes:=[(52626395136,6),(52626197568,6),(52613553216,6),(13048896,6),(35442268224,5)]) (ball_cons sub_12 (ball_cons sub_106 (ball_cons sub_211 (ball_cons sub_213 (ball_cons sub_215 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_217 : SubRefute 9853248 5 :=
  prove_node (M:=9853248) (target:=8395008) (ngoal:=1458240) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(8788032,4)]) (ball_cons sub_212 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_218 : SubRefute 5592384 5 :=
  prove_node (M:=5592384) (target:=4264192) (ngoal:=1328192) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(5326080,4)]) (ball_cons sub_192 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_219 : SubRefute 203840 3 :=
  prove_node (M:=203840) (target:=71680) (ngoal:=132160) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_220 : SubRefute 220480 4 :=
  prove_node (M:=220480) (target:=71936) (ngoal:=148544) (m60:=0xffff) (guard:=2080) (binit:=2080) (K:=4) (lanes:=[(216320,4),(203840,4)]) (ball_cons sub_197 (ball_cons sub_219 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_221 : SubRefute 14114112 7 :=
  prove_node (M:=14114112) (target:=12654848) (ngoal:=1459264) (m60:=0xfffffffff) (guard:=545392672) (binit:=579213409) (K:=7) (lanes:=[(13847808,6),(13048896,6),(9853248,6),(5592384,6),(220480,5)]) (ball_cons sub_193 (ball_cons sub_213 (ball_cons sub_217 (ball_cons sub_218 (ball_cons sub_220 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_222 : SubRefute 5368729920 3 :=
  prove_node (M:=5368729920) (target:=1073746176) (ngoal:=4294983744) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_223 : SubRefute 22548665664 5 :=
  prove_node (M:=22548665664) (target:=1073811712) (ngoal:=21474853952) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(5368729920,4)]) (ball_cons sub_222 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_224 : SubRefute 153920 3 :=
  prove_node (M:=153920) (target:=6400) (ngoal:=147520) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_225 : SubRefute 56908537152 6 :=
  prove_node (M:=56908537152) (target:=1073813760) (ngoal:=55834723392) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579479584) (K:=6) (lanes:=[(52613553216,6),(22548665664,6),(39728449856,4),(216320,4),(153920,4)]) (ball_cons sub_211 (ball_cons sub_223 (ball_cons sub_112 (ball_cons sub_197 (ball_cons sub_224 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_226 : SubRefute 39738300736 6 :=
  prove_node (M:=39738300736) (target:=1082136832) (ngoal:=38656163904) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579479584) (K:=6) (lanes:=[(39738149184,6),(9853248,6),(35442266112,4),(35433617472,4),(5368729920,4)]) (ball_cons sub_116 (ball_cons sub_217 (ball_cons sub_27 (ball_cons sub_210 (ball_cons sub_222 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_227 : SubRefute 22554170688 6 :=
  prove_node (M:=22554170688) (target:=1078006016) (ngoal:=21476164672) (m60:=0x7ffffffff) (guard:=2080) (binit:=2080) (K:=6) (lanes:=[(22548665664,6),(5592384,6)]) (ball_cons sub_223 (ball_cons sub_218 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_228 : SubRefute 56922430784 8 :=
  prove_node (M:=56922430784) (target:=1086396672) (ngoal:=55836034112) (m60:=0x7fffffffffffffff) (guard:=142971416741920) (binit:=147439273515040) (K:=8) (lanes:=[(52626398272,8),(14114112,8),(56922427392,7),(56922213696,7),(56908537152,7),(55848422656,7),(39738300736,7),(22554170688,7)]) (ball_cons sub_216 (ball_cons sub_221 (ball_cons sub_48 (ball_cons sub_175 (ball_cons sub_225 (ball_cons sub_206 (ball_cons sub_226 (ball_cons sub_227 ball_nil)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_229 : SubRefute 65514491904 7 :=
  prove_node (M:=65514491904) (target:=9676361728) (ngoal:=55838130176) (m60:=0xffffffffffffff) (guard:=2080) (binit:=2080) (K:=7) (lanes:=[(64440483840,7),(61218459648,7)]) (ball_cons sub_201 (ball_cons sub_22 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_230 : SubRefute 61218463296 7 :=
  prove_node (M:=61218463296) (target:=9676363776) (ngoal:=51542099520) (m60:=0xffffffffffffffff) (guard:=32) (binit:=31) (K:=7) (lanes:=[(60144455168,8)]) (ball_cons sub_191 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_231 : SubRefute 170560 3 :=
  prove_node (M:=170560) (target:=38912) (ngoal:=131648) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_232 : SubRefute 54080 3 :=
  prove_node (M:=54080) (target:=37120) (ngoal:=16960) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_233 : SubRefute 11983680 6 :=
  prove_node (M:=11983680) (target:=8427776) (ngoal:=3555904) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579479584) (K:=6) (lanes:=[(11717376,6),(9853248,6),(10915840,4),(170560,4),(54080,4)]) (ball_cons sub_194 (ball_cons sub_217 (ball_cons sub_21 (ball_cons sub_231 (ball_cons sub_232 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_234 : SubRefute 48330365760 7 :=
  prove_node (M:=48330365760) (target:=9672104192) (ngoal:=38658261568) (m60:=0x7fffffffffffffff) (guard:=2233928386592) (binit:=2443358373920) (K:=7) (lanes:=[(48330181440,7),(47256357632,7),(39738300736,7),(11983680,7),(44034162688,4),(44023417408,4),(13958644544,4)]) (ball_cons sub_117 (ball_cons sub_207 (ball_cons sub_226 (ball_cons sub_233 (ball_cons sub_4 (ball_cons sub_100 (ball_cons sub_109 ball_nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_235 : SubRefute 16244544 7 :=
  prove_node (M:=16244544) (target:=12687616) (ngoal:=3556928) (m60:=0xffffffffffffff) (guard:=32) (binit:=31) (K:=7) (lanes:=[(15978240,8)]) (ball_cons sub_199 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_236 : SubRefute 31146235712 6 :=
  prove_node (M:=31146235712) (target:=9667973376) (ngoal:=21478262336) (m60:=0x7fffffffffffffff) (guard:=32) (binit:=31) (K:=6) (lanes:=[(30072227584,7)]) (ball_cons sub_208 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_237 : SubRefute 65514495808 9 :=
  prove_node (M:=65514495808) (target:=9676364032) (ngoal:=55838131776) (m60:=0x7ffffffffffffffffffffffff) (guard:=9150170671482912) (binit:=10003530224375840) (K:=9) (lanes:=[(64440487680,9),(56922430784,9),(65514491904,8),(61218463296,8),(48330365760,8),(16244544,8),(31146235712,7),(48330181440,7),(60129775104,6)]) (ball_cons sub_209 (ball_cons sub_228 (ball_cons sub_229 (ball_cons sub_230 (ball_cons sub_234 (ball_cons sub_235 (ball_cons sub_236 (ball_cons sub_117 (ball_cons sub_186 ball_nil))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_238 : SubRefute 65514495869 9 :=
  prove_node (M:=65514495869) (target:=9676364032) (ngoal:=55838131837) (m60:=0xffffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=9) (lanes:=[(65514495808,10)]) (ball_cons sub_237 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_239 : SubRefute 35987130432 3 :=
  prove_node (M:=35987130432) (target:=1610614784) (ngoal:=34376515648) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_240 : SubRefute 805506048 3 :=
  prove_node (M:=805506048) (target:=536938496) (ngoal:=268567552) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_241 : SubRefute 553785408 3 :=
  prove_node (M:=553785408) (target:=536877056) (ngoal:=16908352) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_242 : SubRefute 53435636800 6 :=
  prove_node (M:=53435636800) (target:=1610684416) (ngoal:=51824952384) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579479584) (K:=6) (lanes:=[(53435633664,6),(52613553216,6),(35987130432,4),(805506048,4),(553785408,4)]) (ball_cons sub_11 (ball_cons sub_211 (ball_cons sub_239 (ball_cons sub_240 (ball_cons sub_241 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_243 : SubRefute 335627520 3 :=
  prove_node (M:=335627520) (target:=67174656) (ngoal:=268452864) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_244 : SubRefute 83906880 3 :=
  prove_node (M:=83906880) (target:=67113216) (ngoal:=16793664) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_245 : SubRefute 22900987200 6 :=
  prove_node (M:=22900987200) (target:=1140920576) (ngoal:=21760066624) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579479584) (K:=6) (lanes:=[(22900985856,6),(22548665664,6),(5452595520,4),(335627520,4),(83906880,4)]) (ball_cons sub_44 (ball_cons sub_223 (ball_cons sub_128 (ball_cons sub_243 (ball_cons sub_244 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_246 : SubRefute 57797729600 7 :=
  prove_node (M:=57797729600) (target:=1677793536) (ngoal:=56119936064) (m60:=0x7fffffffffffffff) (guard:=2233928386592) (binit:=2443358373920) (K:=7) (lanes:=[(57797726208,7),(56908537152,7),(53435636800,7),(22900987200,7),(40349204480,4),(872628224,4),(620908544,4)]) (ball_cons sub_45 (ball_cons sub_225 (ball_cons sub_242 (ball_cons sub_245 (ball_cons sub_40 (ball_cons sub_32 (ball_cons sub_34 ball_nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_247 : SubRefute 886050048 4 :=
  prove_node (M:=886050048) (target:=616564992) (ngoal:=269485056) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_248 : SubRefute 886263040 6 :=
  prove_node (M:=886263040) (target:=616630528) (ngoal:=269632512) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579475488) (K:=6) (lanes:=[(886259712,6),(13847808,6),(886050048,5),(805506048,4),(335627520,4)]) (ball_cons sub_33 (ball_cons sub_193 (ball_cons sub_247 (ball_cons sub_240 (ball_cons sub_243 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_249 : SubRefute 56720837888 7 :=
  prove_node (M:=56720837888) (target:=616630528) (ngoal:=56104207360) (m60:=0xffffffffffffff) (guard:=2080) (binit:=2080) (K:=7) (lanes:=[(56720834560,7),(886263040,7)]) (ball_cons sub_50 (ball_cons sub_248 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_250 : SubRefute 53448481856 7 :=
  prove_node (M:=53448481856) (target:=1623267328) (ngoal:=51825214528) (m60:=0xffffffffffffff) (guard:=32) (binit:=31) (K:=7) (lanes:=[(53448478720,8)]) (ball_cons sub_17 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_251 : SubRefute 903306560 7 :=
  prove_node (M:=903306560) (target:=616634624) (ngoal:=286671936) (m60:=0xffffffffffffffff) (guard:=32) (binit:=31) (K:=7) (lanes:=[(903303168,8)]) (ball_cons sub_39 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_252 : SubRefute 57811406144 6 :=
  prove_node (M:=57811406144) (target:=1690306816) (ngoal:=56121099328) (m60:=0x7fffffffffffffff) (guard:=32) (binit:=31) (K:=6) (lanes:=[(57811402752,7)]) (ball_cons sub_42 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_253 : SubRefute 40359057728 6 :=
  prove_node (M:=40359057728) (target:=1686116608) (ngoal:=38672941120) (m60:=0xffffffffffffff) (guard:=32) (binit:=31) (K:=6) (lanes:=[(40359055360,7)]) (ball_cons sub_51 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_254 : SubRefute 57811623232 9 :=
  prove_node (M:=57811623232) (target:=1690376448) (ngoal:=56121246784) (m60:=0x7ffffffffffffffffffffffff) (guard:=585610922974906400) (binit:=640226003079534624) (K:=9) (lanes:=[(57811619840,9),(56922430784,9),(57797729600,8),(56720837888,8),(53448481856,8),(903306560,8),(57811406144,7),(40359057728,7),(22900987200,7),(53448278016,6)]) (ball_cons sub_53 (ball_cons sub_228 (ball_cons sub_246 (ball_cons sub_249 (ball_cons sub_250 (ball_cons sub_251 (ball_cons sub_252 (ball_cons sub_253 (ball_cons sub_245 (ball_cons sub_3 ball_nil)))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_255 : SubRefute 57811623285 9 :=
  prove_node (M:=57811623285) (target:=1690376448) (ngoal:=56121246837) (m60:=0x7fffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=9) (lanes:=[(57811623232,10)]) (ball_cons sub_254 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_256 : SubRefute 688036416 5 :=
  prove_node (M:=688036416) (target:=671127552) (ngoal:=16908864) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(553785408,4)]) (ball_cons sub_241 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_257 : SubRefute 218157888 5 :=
  prove_node (M:=218157888) (target:=201363712) (ngoal:=16794176) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(83906880,4)]) (ball_cons sub_244 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_258 : SubRefute 738380544 4 :=
  prove_node (M:=738380544) (target:=738232576) (ngoal:=147968) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_259 : SubRefute 755161920 6 :=
  prove_node (M:=755161920) (target:=738236672) (ngoal:=16925248) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579475488) (K:=6) (lanes:=[(688036416,6),(218157888,6),(738380544,5),(620908544,4),(153920,4)]) (ball_cons sub_256 (ball_cons sub_257 (ball_cons sub_258 (ball_cons sub_34 (ball_cons sub_224 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_260 : SubRefute 749914880 6 :=
  prove_node (M:=749914880) (target:=746621184) (ngoal:=3293696) (m60:=0x7ffffffff) (guard:=32) (binit:=32) (K:=6) (lanes:=[(11717376,6)]) (ball_cons sub_194 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_261 : SubRefute 221564928 4 :=
  prove_node (M:=221564928) (target:=201363456) (ngoal:=20201472) (m60:=0xfffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_262 : SubRefute 221565760 6 :=
  prove_node (M:=221565760) (target:=201363712) (ngoal:=20202048) (m60:=0x7ffffffff) (guard:=133152) (binit:=141408) (K:=6) (lanes:=[(218157888,6),(221564928,5),(221512512,4)]) (ball_cons sub_257 (ball_cons sub_261 (ball_cons sub_120 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_263 : SubRefute 766958400 8 :=
  prove_node (M:=766958400) (target:=746625280) (ngoal:=20333120) (m60:=0xffffffffffffffff) (guard:=585610922974906400) (binit:=640226004170053729) (K:=8) (lanes:=[(755161920,7),(749914880,7),(221565760,7),(11983680,7),(698781696,6),(688036416,6),(630607872,6),(11717376,6),(9853248,6),(766774080,5)]) (ball_cons sub_259 (ball_cons sub_260 (ball_cons sub_262 (ball_cons sub_233 (ball_cons sub_24 (ball_cons sub_256 (ball_cons sub_35 (ball_cons sub_194 (ball_cons sub_217 (ball_cons sub_122 ball_nil)))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_264 : SubRefute 49085337600 7 :=
  prove_node (M:=49085337600) (target:=10410299392) (ngoal:=38675038208) (m60:=0xffffffffffffffff) (guard:=2080) (binit:=2080) (K:=7) (lanes:=[(44722196480,7),(40359055360,7)]) (ball_cons sub_28 (ball_cons sub_51 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_265 : SubRefute 44711451200 6 :=
  prove_node (M:=44711451200) (target:=10334803968) (ngoal:=34376647232) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579475488) (K:=6) (lanes:=[(44711283264,6),(688036416,6),(44711448576,5),(42949839360,4),(35433617472,4)]) (ball_cons sub_101 (ball_cons sub_256 (ball_cons sub_25 (ball_cons sub_185 (ball_cons sub_210 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_266 : SubRefute 14176800768 4 :=
  prove_node (M:=14176800768) (target:=9865039872) (ngoal:=4311760896) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_267 : SubRefute 14176801600 6 :=
  prove_node (M:=14176801600) (target:=9865040128) (ngoal:=4311761472) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579475488) (K:=6) (lanes:=[(14176748352,6),(218157888,6),(14176800768,5),(12884951808,4),(5368729920,4)]) (ball_cons sub_110 (ball_cons sub_257 (ball_cons sub_266 (ball_cons sub_202 (ball_cons sub_222 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_268 : SubRefute 49073544000 7 :=
  prove_node (M:=49073544000) (target:=10401913088) (ngoal:=38671630912) (m60:=0x7fffffffffffffff) (guard:=2233928386592) (binit:=2443358373920) (K:=7) (lanes:=[(49073359680,7),(44711451200,7),(14176801600,7),(755161920,7),(47244643072,4),(40349204480,4),(39728449856,4)]) (ball_cons sub_113 (ball_cons sub_265 (ball_cons sub_267 (ball_cons sub_259 (ball_cons sub_114 (ball_cons sub_40 (ball_cons sub_112 ball_nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_269 : SubRefute 47994555136 7 :=
  prove_node (M:=47994555136) (target:=9336555776) (ngoal:=38657999360) (m60:=0xffffffffffffff) (guard:=2080) (binit:=2080) (K:=7) (lanes:=[(47994374912,7),(47256357632,7)]) (ball_cons sub_118 (ball_cons sub_207 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_270 : SubRefute 14180209472 7 :=
  prove_node (M:=14180209472) (target:=9865040128) (ngoal:=4315169344) (m60:=0xffffffffffffff) (guard:=2080) (binit:=2080) (K:=7) (lanes:=[(14180156224,7),(14176801600,7)]) (ball_cons sub_121 (ball_cons sub_267 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_271 : SubRefute 49085340480 9 :=
  prove_node (M:=49085340480) (target:=10410301696) (ngoal:=38675038784) (m60:=0xfffffffffffffffffffffffff) (guard:=9150170671482912) (binit:=9721986528188448) (K:=9) (lanes:=[(49085156160,9),(766958400,9),(49085337600,8),(49073544000,8),(48330365760,8),(47994555136,8),(14180209472,8),(44711451200,7),(39738300736,7)]) (ball_cons sub_123 (ball_cons sub_263 (ball_cons sub_264 (ball_cons sub_268 (ball_cons sub_234 (ball_cons sub_269 (ball_cons sub_270 (ball_cons sub_265 (ball_cons sub_226 ball_nil))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_272 : SubRefute 49085340525 9 :=
  prove_node (M:=49085340525) (target:=10410301696) (ngoal:=38675038829) (m60:=0xfffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=9) (lanes:=[(49085340480,10)]) (ball_cons sub_271 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_273 : SubRefute 31625170944 6 :=
  prove_node (M:=31625170944) (target:=9865105408) (ngoal:=21760065536) (m60:=0x7ffffffff) (guard:=32) (binit:=32) (K:=6) (lanes:=[(22900985856,6)]) (ball_cons sub_44 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_274 : SubRefute 469878528 5 :=
  prove_node (M:=469878528) (target:=201425152) (ngoal:=268453376) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(335627520,4)]) (ball_cons sub_243 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_275 : SubRefute 27263080000 4 :=
  prove_node (M:=27263080000) (target:=9797996544) (ngoal:=17465083456) (m60:=0xfffffffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_276 : SubRefute 31625172800 8 :=
  prove_node (M:=31625172800) (target:=9865105664) (ngoal:=21760067136) (m60:=0xffffffffffffffff) (guard:=585610922974906400) (binit:=640226004170053729) (K:=8) (lanes:=[(31625170944,7),(31625054016,7),(22900987200,7),(14176801600,7),(30064887552,6),(22900985856,6),(22548665664,6),(469878528,6),(218157888,6),(27263080000,5)]) (ball_cons sub_273 (ball_cons sub_126 (ball_cons sub_245 (ball_cons sub_267 (ball_cons sub_203 (ball_cons sub_44 (ball_cons sub_223 (ball_cons sub_274 (ball_cons sub_257 (ball_cons sub_275 ball_nil)))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_277 : SubRefute 31632774976 9 :=
  prove_node (M:=31632774976) (target:=9869299968) (ngoal:=21763475008) (m60:=0x7ffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=9) (lanes:=[(31632656192,9),(31625172800,9)]) (ball_cons sub_135 (ball_cons sub_276 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_278 : SubRefute 31632775005 9 :=
  prove_node (M:=31632775005) (target:=9869299968) (ngoal:=21763475037) (m60:=0x7fffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=9) (lanes:=[(31632774976,10)]) (ball_cons sub_277 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_279 : SubRefute 477216768 5 :=
  prove_node (M:=477216768) (target:=205619200) (ngoal:=271597568) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(477102080,4)]) (ball_cons sub_133 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_280 : SubRefute 340869120 3 :=
  prove_node (M:=340869120) (target:=71368704) (ngoal:=269500416) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_281 : SubRefute 340870400 4 :=
  prove_node (M:=340870400) (target:=71368960) (ngoal:=269501440) (m60:=0xffff) (guard:=2080) (binit:=2080) (K:=4) (lanes:=[(340869120,4),(340788480,4)]) (ball_cons sub_280 (ball_cons sub_129 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_282 : SubRefute 477218560 7 :=
  prove_node (M:=477218560) (target:=205619456) (ngoal:=271599104) (m60:=0xfffffffff) (guard:=545392672) (binit:=579213409) (K:=7) (lanes:=[(477216768,6),(477103872,6),(469878528,6),(7456512,6),(340870400,5)]) (ball_cons sub_279 (ball_cons sub_134 (ball_cons sub_274 (ball_cons sub_195 (ball_cons sub_281 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_283 : SubRefute 939757056 5 :=
  prove_node (M:=939757056) (target:=671188992) (ngoal:=268568064) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(805506048,4)]) (ball_cons sub_240 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_284 : SubRefute 1006882560 6 :=
  prove_node (M:=1006882560) (target:=738298112) (ngoal:=268584448) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579475488) (K:=6) (lanes:=[(939757056,6),(469878528,6),(738380544,5),(872628224,4),(216320,4)]) (ball_cons sub_283 (ball_cons sub_274 (ball_cons sub_258 (ball_cons sub_32 (ball_cons sub_197 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_285 : SubRefute 1022611200 8 :=
  prove_node (M:=1022611200) (target:=750881024) (ngoal:=271730176) (m60:=0x7fffffffffffffff) (guard:=2233928386592) (binit:=2372458125344) (K:=8) (lanes:=[(477218560,8),(15978240,8),(1022365440,7),(1006882560,7),(886263040,7),(749914880,7),(954433536,6)]) (ball_cons sub_282 (ball_cons sub_199 (ball_cons sub_158 (ball_cons sub_284 (ball_cons sub_248 (ball_cons sub_260 (ball_cons sub_30 ball_nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_286 : SubRefute 1039654720 9 :=
  prove_node (M:=1039654720) (target:=750885120) (ngoal:=288769600) (m60:=0xfffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=9) (lanes:=[(1022611200,9),(766958400,9)]) (ball_cons sub_285 (ball_cons sub_263 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_287 : SubRefute 1039654781 9 :=
  prove_node (M:=1039654781) (target:=750885120) (ngoal:=288769661) (m60:=0x3fffffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=9) (lanes:=[(1039654720,10)]) (ball_cons sub_286 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_288 : SubRefute 61083975680 6 :=
  prove_node (M:=61083975680) (target:=9273704448) (ngoal:=51810271232) (m60:=0x7ffffffff) (guard:=2080) (binit:=2080) (K:=6) (lanes:=[(61083746304,6),(60144451584,6)]) (ball_cons sub_1 (ball_cons sub_19 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_289 : SubRefute 954204216 4 :=
  prove_node (M:=954204216) (target:=683671552) (ngoal:=270532664) (m60:=0xfffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_290 : SubRefute 61069066296 3 :=
  prove_node (M:=61069066296) (target:=9261023232) (ngoal:=51808043064) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_291 : SubRefute 61083746360 6 :=
  prove_node (M:=61083746360) (target:=9273606144) (ngoal:=51810140216) (m60:=0x7ffffffff) (guard:=133152) (binit:=141408) (K:=6) (lanes:=[(61083746304,6),(954204216,5),(61069066296,4)]) (ball_cons sub_1 (ball_cons sub_289 (ball_cons sub_290 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_292 : SubRefute 61083975736 7 :=
  prove_node (M:=61083975736) (target:=9273704448) (ngoal:=51810271288) (m60:=0xffffffffffffff) (guard:=2080) (binit:=2080) (K:=7) (lanes:=[(61083975680,7),(61083746360,7)]) (ball_cons sub_288 (ball_cons sub_291 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_293 : SubRefute 30541987840 6 :=
  prove_node (M:=30541987840) (target:=8795553792) (ngoal:=21746434048) (m60:=0xfffffffff) (guard:=2080) (binit:=2080) (K:=6) (lanes:=[(30541873152,6),(477216768,6)]) (ball_cons sub_132 (ball_cons sub_279 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_294 : SubRefute 469876764 4 :=
  prove_node (M:=469876764) (target:=201424896) (ngoal:=268451868) (m60:=0xfffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_295 : SubRefute 7454748 3 :=
  prove_node (M:=7454748) (target:=4292608) (ngoal:=3162140) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_296 : SubRefute 477216796 6 :=
  prove_node (M:=477216796) (target:=205619200) (ngoal:=271597596) (m60:=0x7ffffffff) (guard:=133152) (binit:=141408) (K:=6) (lanes:=[(477216768,6),(469876764,5),(7454748,4)]) (ball_cons sub_279 (ball_cons sub_294 (ball_cons sub_295 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_297 : SubRefute 30541987868 7 :=
  prove_node (M:=30541987868) (target:=8795553792) (ngoal:=21746434076) (m60:=0x3fffffffffffff) (guard:=2080) (binit:=2080) (K:=7) (lanes:=[(30541987840,7),(477216796,7)]) (ball_cons sub_293 (ball_cons sub_296 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_298 : SubRefute 65447116860 8 :=
  prove_node (M:=65447116860) (target:=9340813312) (ngoal:=56106303548) (m60:=0xffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=8) (lanes:=[(61083975736,8),(30541987868,8)]) (ball_cons sub_292 (ball_cons sub_297 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_299 : SubRefute 65431392000 7 :=
  prove_node (M:=65431392000) (target:=9328232704) (ngoal:=56103159296) (m60:=0xffffffffffffffff) (guard:=2080) (binit:=2080) (K:=7) (lanes:=[(64424759040,7),(1006882560,7)]) (ball_cons sub_205 (ball_cons sub_284 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_300 : SubRefute 939753528 4 :=
  prove_node (M:=939753528) (target:=671186944) (ngoal:=268566584) (m60:=0xfffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_301 : SubRefute 939527736 3 :=
  prove_node (M:=939527736) (target:=671090688) (ngoal:=268437048) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_302 : SubRefute 939757112 6 :=
  prove_node (M:=939757112) (target:=671188992) (ngoal:=268568120) (m60:=0x7ffffffff) (guard:=133152) (binit:=141408) (K:=6) (lanes:=[(939757056,6),(939753528,5),(939527736,4)]) (ball_cons sub_283 (ball_cons sub_300 (ball_cons sub_301 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_303 : SubRefute 469763868 3 :=
  prove_node (M:=469763868) (target:=201326848) (ngoal:=268437020) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_304 : SubRefute 469878556 6 :=
  prove_node (M:=469878556) (target:=201425152) (ngoal:=268453404) (m60:=0x7ffffffff) (guard:=133152) (binit:=141408) (K:=6) (lanes:=[(469878528,6),(469876764,5),(469763868,4)]) (ball_cons sub_274 (ball_cons sub_294 (ball_cons sub_303 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_305 : SubRefute 1006882620 7 :=
  prove_node (M:=1006882620) (target:=738298112) (ngoal:=268584508) (m60:=0x7fffffffffffffff) (guard:=133152) (binit:=133152) (K:=7) (lanes:=[(1006882560,7),(939757112,7),(469878556,7)]) (ball_cons sub_284 (ball_cons sub_302 (ball_cons sub_304 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_306 : SubRefute 65431392060 8 :=
  prove_node (M:=65431392060) (target:=9328232704) (ngoal:=56103159356) (m60:=0xffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=8) (lanes:=[(65431392000,8),(1006882620,8)]) (ball_cons sub_299 (ball_cons sub_305 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_307 : SubRefute 64440487740 8 :=
  prove_node (M:=64440487740) (target:=8602618112) (ngoal:=55837869628) (m60:=0x7ffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=8) (lanes:=[(64440487680,9)]) (ball_cons sub_209 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_308 : SubRefute 62174531193 8 :=
  prove_node (M:=62174531193) (target:=10347350016) (ngoal:=51827181177) (m60:=0x7ffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=8) (lanes:=[(62174531136,9)]) (ball_cons sub_108 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_309 : SubRefute 62159822400 8 :=
  prove_node (M:=62159822400) (target:=10334869504) (ngoal:=51824952896) (m60:=0xffffffffffffffff) (guard:=585610922974906400) (binit:=640226004170053729) (K:=8) (lanes:=[(62159818752,7),(62159588928,7),(53435636800,7),(44711451200,7),(60129775104,6),(53435633664,6),(52613553216,6),(939757056,6),(688036416,6),(27263080000,5)]) (ball_cons sub_18 (ball_cons sub_104 (ball_cons sub_242 (ball_cons sub_265 (ball_cons sub_186 (ball_cons sub_11 (ball_cons sub_211 (ball_cons sub_283 (ball_cons sub_256 (ball_cons sub_275 ball_nil)))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_310 : SubRefute 62159822457 8 :=
  prove_node (M:=62159822457) (target:=10334869504) (ngoal:=51824952953) (m60:=0xffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=8) (lanes:=[(62159822400,9)]) (ball_cons sub_309 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_311 : SubRefute 66537906045 11 :=
  prove_node (M:=66537906045) (target:=10414561536) (ngoal:=56123344509) (m60:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard:=153514389792333863454752) (binit:=163109039149886873147488) (K:=11) (lanes:=[(66537905984,11),(66537902141,10),(66537656189,10),(65514495869,10),(57811623285,10),(49085340525,10),(31632775005,10),(1039654781,10),(65447116860,9),(65431392060,9),(64440487740,9),(62174531193,9),(62159822457,9)]) (ball_cons sub_182 (ball_cons sub_183 (ball_cons sub_184 (ball_cons sub_238 (ball_cons sub_255 (ball_cons sub_272 (ball_cons sub_278 (ball_cons sub_287 (ball_cons sub_298 (ball_cons sub_306 (ball_cons sub_307 (ball_cons sub_308 (ball_cons sub_310 ball_nil))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_312 : SubRefute 369188864 3 :=
  prove_node (M:=369188864) (target:=100728832) (ngoal:=268460032) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_313 : SubRefute 374956032 5 :=
  prove_node (M:=374956032) (target:=105447424) (ngoal:=269508608) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(369188864,4)]) (ball_cons sub_312 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_314 : SubRefute 117469184 3 :=
  prove_node (M:=117469184) (target:=100667392) (ngoal:=16801792) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_315 : SubRefute 119304192 5 :=
  prove_node (M:=119304192) (target:=101191680) (ngoal:=18112512) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(117469184,4)]) (ball_cons sub_314 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_316 : SubRefute 385970176 4 :=
  prove_node (M:=385970176) (target:=100732928) (ngoal:=285237248) (m60:=0xffff) (guard:=2080) (binit:=2080) (K:=4) (lanes:=[(369188864,4),(352407552,4)]) (ball_cons sub_312 (ball_cons sub_36 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_317 : SubRefute 391999488 7 :=
  prove_node (M:=391999488) (target:=105451520) (ngoal:=286547968) (m60:=0xfffffffff) (guard:=545392672) (binit:=579213409) (K:=7) (lanes:=[(374956032,6),(357912576,6),(323825664,6),(119304192,6),(385970176,5)]) (ball_cons sub_313 (ball_cons sub_37 (ball_cons sub_67 (ball_cons sub_315 (ball_cons sub_316 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_318 : SubRefute 25082032128 6 :=
  prove_node (M:=25082032128) (target:=1174474752) (ngoal:=23907557376) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579479584) (K:=6) (lanes:=[(22900985856,6),(20719939584,6),(7633633280,4),(369188864,4),(117469184,4)]) (ball_cons sub_44 (ball_cons sub_64 (ball_cons sub_170 (ball_cons sub_312 (ball_cons sub_314 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_319 : SubRefute 23628177408 3 :=
  prove_node (M:=23628177408) (target:=4784128) (ngoal:=23623393280) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_320 : SubRefute 24702185472 6 :=
  prove_node (M:=24702185472) (target:=1078530048) (ngoal:=23623655424) (m60:=0x7ffffffff) (guard:=133152) (binit:=141408) (K:=6) (lanes:=[(20406153216,6),(22554169344,5),(23628177408,4)]) (ball_cons sub_65 (ball_cons sub_46 (ball_cons sub_319 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_321 : SubRefute 23997186048 4 :=
  prove_node (M:=23997186048) (target:=105381888) (ngoal:=23891804160) (m60:=0xfffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_322 : SubRefute 23997276160 6 :=
  prove_node (M:=23997276160) (target:=105447424) (ngoal:=23891828736) (m60:=0x7ffffffff) (guard:=133152) (binit:=141408) (K:=6) (lanes:=[(374956032,6),(23997186048,5),(23628177408,4)]) (ball_cons sub_313 (ball_cons sub_321 (ball_cons sub_319 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_323 : SubRefute 7635496960 6 :=
  prove_node (M:=7635496960) (target:=1174933504) (ngoal:=6460563456) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579479584) (K:=6) (lanes:=[(7635468288,6),(119304192,6),(5452615680,4),(3271569408,4),(3222024192,4)]) (ball_cons sub_171 (ball_cons sub_315 (ball_cons sub_43 (ball_cons sub_63 (ball_cons sub_79 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_324 : SubRefute 25088061440 8 :=
  prove_node (M:=25088061440) (target:=1179193344) (ngoal:=23908868096) (m60:=0x7fffffffffffffff) (guard:=142971416741920) (binit:=147439273515040) (K:=8) (lanes:=[(20724920320,8),(391999488,8),(25087967232,7),(25082032128,7),(24702185472,7),(23997276160,7),(22906490880,7),(7635496960,7)]) (ball_cons sub_70 (ball_cons sub_317 (ball_cons sub_172 (ball_cons sub_318 (ball_cons sub_320 (ball_cons sub_322 (ball_cons sub_52 (ball_cons sub_323 ball_nil)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_325 : SubRefute 33814343680 9 :=
  prove_node (M:=33814343680) (target:=9903378432) (ngoal:=23910965248) (m60:=0xfffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=9) (lanes:=[(29451202560,9),(25088061440,9)]) (ball_cons sub_82 (ball_cons sub_324 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_326 : SubRefute 33814345664 10 :=
  prove_node (M:=33814345664) (target:=9903378816) (ngoal:=23910966848) (m60:=0xfffffffffffffffffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=10) (lanes:=[(33814343680,10),(33814218688,10)]) (ball_cons sub_325 (ball_cons sub_144 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_327 : SubRefute 33814343711 9 :=
  prove_node (M:=33814343711) (target:=9903378432) (ngoal:=23910965279) (m60:=0x3fffffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=9) (lanes:=[(33814343680,10)]) (ball_cons sub_325 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_328 : SubRefute 33814218719 9 :=
  prove_node (M:=33814218719) (target:=9903276416) (ngoal:=23910942303) (m60:=0xffffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=9) (lanes:=[(33814218688,10)]) (ball_cons sub_144 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_329 : SubRefute 3221237952 3 :=
  prove_node (M:=3221237952) (target:=1073746048) (ngoal:=2147491904) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_330 : SubRefute 20401173696 5 :=
  prove_node (M:=20401173696) (target:=1073811584) (ngoal:=19327362112) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(3221237952,4)]) (ball_cons sub_329 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_331 : SubRefute 3271557312 3 :=
  prove_node (M:=3271557312) (target:=1107296384) (ngoal:=2164260928) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_332 : SubRefute 302064768 3 :=
  prove_node (M:=302064768) (target:=33620096) (ngoal:=268444672) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_333 : SubRefute 50344128 3 :=
  prove_node (M:=50344128) (target:=33558656) (ngoal:=16785472) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_334 : SubRefute 20719940800 6 :=
  prove_node (M:=20719940800) (target:=1107366016) (ngoal:=19612574784) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579479584) (K:=6) (lanes:=[(20719939584,6),(20401173696,6),(3271557312,4),(302064768,4),(50344128,4)]) (ball_cons sub_64 (ball_cons sub_330 (ball_cons sub_331 (ball_cons sub_332 (ball_cons sub_333 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_335 : SubRefute 184595136 5 :=
  prove_node (M:=184595136) (target:=167809152) (ngoal:=16785984) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(50344128,4)]) (ball_cons sub_333 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_336 : SubRefute 10737459840 3 :=
  prove_node (M:=10737459840) (target:=8589967488) (ngoal:=2147492352) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_337 : SubRefute 11995755200 6 :=
  prove_node (M:=11995755200) (target:=9831485568) (ngoal:=2164269632) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579475488) (K:=6) (lanes:=[(11995710144,6),(184595136,6),(11995754496,5),(10737459840,4),(3221237952,4)]) (ball_cons sub_137 (ball_cons sub_335 (ball_cons sub_77 (ball_cons sub_336 (ball_cons sub_329 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_338 : SubRefute 27917395584 5 :=
  prove_node (M:=27917395584) (target:=8590033024) (ngoal:=19327362560) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(10737459840,4)]) (ball_cons sub_336 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_339 : SubRefute 436315776 5 :=
  prove_node (M:=436315776) (target:=167870592) (ngoal:=268445184) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(302064768,4)]) (ball_cons sub_332 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_340 : SubRefute 29444126400 8 :=
  prove_node (M:=29444126400) (target:=9831551104) (ngoal:=19612575296) (m60:=0xffffffffffffffff) (guard:=585610922974906400) (binit:=640226004170053729) (K:=8) (lanes:=[(29444124672,7),(29444015808,7),(20719940800,7),(11995755200,7),(27917395584,6),(20719939584,6),(20401173696,6),(436315776,6),(184595136,6),(27263080000,5)]) (ball_cons sub_71 (ball_cons sub_139 (ball_cons sub_334 (ball_cons sub_337 (ball_cons sub_338 (ball_cons sub_64 (ball_cons sub_330 (ball_cons sub_339 (ball_cons sub_335 (ball_cons sub_275 ball_nil)))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_341 : SubRefute 33806217216 7 :=
  prove_node (M:=33806217216) (target:=9898659840) (ngoal:=23907557376) (m60:=0xffffffffffffff) (guard:=2080) (binit:=2080) (K:=7) (lanes:=[(31625170944,7),(25082032128,7)]) (ball_cons sub_273 (ball_cons sub_318 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_342 : SubRefute 15267267456 4 :=
  prove_node (M:=15267267456) (target:=8824816000) (ngoal:=6442451456) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_343 : SubRefute 16357786560 6 :=
  prove_node (M:=16357786560) (target:=9898557824) (ngoal:=6459228736) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579475488) (K:=6) (lanes:=[(14176748352,6),(11995710144,6),(15267267456,5),(7633633280,4),(7516193216,4)]) (ball_cons sub_110 (ball_cons sub_137 (ball_cons sub_342 (ball_cons sub_170 (ball_cons sub_176 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_344 : SubRefute 33806092224 7 :=
  prove_node (M:=33806092224) (target:=9898557824) (ngoal:=23907534400) (m60:=0xffffffffffffff) (guard:=2080) (binit:=2080) (K:=7) (lanes:=[(31625054016,7),(16357786560,7)]) (ball_cons sub_126 (ball_cons sub_343 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_345 : SubRefute 91520 3 :=
  prove_node (M:=91520) (target:=65920) (ngoal:=25600) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_346 : SubRefute 58240 3 :=
  prove_node (M:=58240) (target:=33152) (ngoal:=25088) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_347 : SubRefute 32212379520 6 :=
  prove_node (M:=32212379520) (target:=8590033280) (ngoal:=23622346240) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579479584) (K:=6) (lanes:=[(30064887552,6),(27917395584,6),(15032386432,4),(91520,4),(58240,4)]) (ball_cons sub_203 (ball_cons sub_338 (ball_cons sub_146 (ball_cons sub_345 (ball_cons sub_346 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_348 : SubRefute 234939264 4 :=
  prove_node (M:=234939264) (target:=234914176) (ngoal:=25088) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_349 : SubRefute 503441280 6 :=
  prove_node (M:=503441280) (target:=234979712) (ngoal:=268461568) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579475488) (K:=6) (lanes:=[(469878528,6),(436315776,6),(234939264,5),(369188864,4),(91520,4)]) (ball_cons sub_274 (ball_cons sub_339 (ball_cons sub_348 (ball_cons sub_312 (ball_cons sub_345 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_350 : SubRefute 32715696000 7 :=
  prove_node (M:=32715696000) (target:=8824914304) (ngoal:=23890781696) (m60:=0xffffffffffffffff) (guard:=2080) (binit:=2080) (K:=7) (lanes:=[(32212379520,7),(503441280,7)]) (ball_cons sub_347 (ball_cons sub_349 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_351 : SubRefute 29120 3 :=
  prove_node (M:=29120) (target:=4480) (ngoal:=24640) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_352 : SubRefute 24696157632 6 :=
  prove_node (M:=24696157632) (target:=1073811840) (ngoal:=23622345792) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579479584) (K:=6) (lanes:=[(22548665664,6),(20401173696,6),(7516193216,4),(91520,4),(29120,4)]) (ball_cons sub_223 (ball_cons sub_330 (ball_cons sub_176 (ball_cons sub_345 (ball_cons sub_351 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_353 : SubRefute 25082033600 7 :=
  prove_node (M:=25082033600) (target:=1174475136) (ngoal:=23907558464) (m60:=0x7fffffffffffffff) (guard:=2233928386592) (binit:=2443358373920) (K:=7) (lanes:=[(25082032128,7),(24696157632,7),(22900987200,7),(20719940800,7),(7633633280,4),(369188864,4),(117469184,4)]) (ball_cons sub_318 (ball_cons sub_352 (ball_cons sub_245 (ball_cons sub_334 (ball_cons sub_170 (ball_cons sub_312 (ball_cons sub_314 ball_nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_354 : SubRefute 251720640 6 :=
  prove_node (M:=251720640) (target:=234918272) (ngoal:=16802368) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579475488) (K:=6) (lanes:=[(218157888,6),(184595136,6),(234939264,5),(117469184,4),(29120,4)]) (ball_cons sub_257 (ball_cons sub_335 (ball_cons sub_348 (ball_cons sub_314 (ball_cons sub_351 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_355 : SubRefute 16357785600 4 :=
  prove_node (M:=16357785600) (target:=9898557440) (ngoal:=6459228160) (m60:=0x7fff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_356 : SubRefute 16357847040 4 :=
  prove_node (M:=16357847040) (target:=9898594304) (ngoal:=6459252736) (m60:=0x7ffffffff) (guard:=32) (binit:=31) (K:=4) (lanes:=[(16357785600,5)]) (ball_cons sub_355 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_357 : SubRefute 5452616000 4 :=
  prove_node (M:=5452616000) (target:=1140855040) (ngoal:=4311760960) (m60:=0xffff) (guard:=2080) (binit:=2080) (K:=4) (lanes:=[(5452615680,4),(5452595520,4)]) (ball_cons sub_43 (ball_cons sub_128 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_358 : SubRefute 7633662400 4 :=
  prove_node (M:=7633662400) (target:=1174409600) (ngoal:=6459252800) (m60:=0xfffffffff) (guard:=32) (binit:=31) (K:=4) (lanes:=[(5452616000,5)]) (ball_cons sub_357 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_359 : SubRefute 16357848000 7 :=
  prove_node (M:=16357848000) (target:=9898594688) (ngoal:=6459253312) (m60:=0x7fffffffffffffff) (guard:=2233928386592) (binit:=2442267854880) (K:=7) (lanes:=[(16357786560,7),(14176801600,7),(11995755200,7),(251720640,7),(16357847040,5),(7633662400,5),(15032386432,4)]) (ball_cons sub_343 (ball_cons sub_267 (ball_cons sub_337 (ball_cons sub_354 (ball_cons sub_356 (ball_cons sub_358 (ball_cons sub_146 ball_nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_360 : SubRefute 33806219200 9 :=
  prove_node (M:=33806219200) (target:=9898660224) (ngoal:=23907558976) (m60:=0xfffffffffffffffffffffffff) (guard:=9150170671482912) (binit:=9721986528188448) (K:=9) (lanes:=[(31625172800,9),(29444126400,9),(33806217216,8),(33806092224,8),(32715696000,8),(25082033600,8),(16357848000,8),(24696157632,7),(251720640,7)]) (ball_cons sub_276 (ball_cons sub_340 (ball_cons sub_341 (ball_cons sub_344 (ball_cons sub_350 (ball_cons sub_353 (ball_cons sub_359 (ball_cons sub_352 (ball_cons sub_354 ball_nil))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_361 : SubRefute 33806219231 9 :=
  prove_node (M:=33806219231) (target:=9898660224) (ngoal:=23907559007) (m60:=0x3fffffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=9) (lanes:=[(33806219200,10)]) (ball_cons sub_360 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_362 : SubRefute 2663040 3 :=
  prove_node (M:=2663040) (target:=557184) (ngoal:=2105856) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_363 : SubRefute 6923904 5 :=
  prove_node (M:=6923904) (target:=4817024) (ngoal:=2106880) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(2663040,4)]) (ball_cons sub_362 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_364 : SubRefute 10740040320 3 :=
  prove_node (M:=10740040320) (target:=8590459008) (ngoal:=2149581312) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_365 : SubRefute 10740081280 4 :=
  prove_node (M:=10740081280) (target:=8590491776) (ngoal:=2149589504) (m60:=0xffff) (guard:=2080) (binit:=2080) (K:=4) (lanes:=[(10740080640,4),(10740040320,4)]) (ball_cons sub_78 (ball_cons sub_364 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_366 : SubRefute 27924211328 7 :=
  prove_node (M:=27924211328) (target:=8594751616) (ngoal:=19329459712) (m60:=0xfffffffff) (guard:=545392672) (binit:=579213409) (K:=7) (lanes:=[(27924209664,6),(27924104832,6),(27917395584,6),(6923904,6),(10740081280,5)]) (ball_cons sub_72 (ball_cons sub_140 (ball_cons sub_338 (ball_cons sub_363 (ball_cons sub_365 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_367 : SubRefute 5858688 5 :=
  prove_node (M:=5858688) (target:=4784512) (ngoal:=1074176) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(5326080,4)]) (ball_cons sub_192 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_368 : SubRefute 3728256 5 :=
  prove_node (M:=3728256) (target:=557440) (ngoal:=3170816) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(2663040,4)]) (ball_cons sub_362 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_369 : SubRefute 116480 3 :=
  prove_node (M:=116480) (target:=98560) (ngoal:=17920) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_370 : SubRefute 124800 4 :=
  prove_node (M:=124800) (target:=98688) (ngoal:=26112) (m60:=0xffff) (guard:=2080) (binit:=2080) (K:=4) (lanes:=[(116480,4),(91520,4)]) (ball_cons sub_369 (ball_cons sub_345 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_371 : SubRefute 7989120 7 :=
  prove_node (M:=7989120) (target:=4817280) (ngoal:=3171840) (m60:=0xfffffffff) (guard:=545392672) (binit:=579213409) (K:=7) (lanes:=[(7456512,6),(6923904,6),(5858688,6),(3728256,6),(124800,5)]) (ball_cons sub_195 (ball_cons sub_363 (ball_cons sub_367 (ball_cons sub_368 (ball_cons sub_370 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_372 : SubRefute 32220241920 6 :=
  prove_node (M:=32220241920) (target:=8594751488) (ngoal:=23625490432) (m60:=0x7ffffffff) (guard:=133152) (binit:=141408) (K:=6) (lanes:=[(27924209664,6),(30072225792,5),(23628177408,4)]) (ball_cons sub_72 (ball_cons sub_200 (ball_cons sub_319 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_373 : SubRefute 23628088704 4 :=
  prove_node (M:=23628088704) (target:=4718976) (ngoal:=23623369728) (m60:=0xfffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_374 : SubRefute 23628178816 6 :=
  prove_node (M:=23628178816) (target:=4784512) (ngoal:=23623394304) (m60:=0x7ffffffff) (guard:=133152) (binit:=141408) (K:=6) (lanes:=[(5858688,6),(23628088704,5),(23628177408,4)]) (ball_cons sub_367 (ball_cons sub_373 (ball_cons sub_319 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_375 : SubRefute 15036113792 6 :=
  prove_node (M:=15036113792) (target:=8590492032) (ngoal:=6445621760) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579479584) (K:=6) (lanes:=[(15036056448,6),(3728256,6),(12884951808,4),(10740080640,4),(10737459840,4)]) (ball_cons sub_147 (ball_cons sub_368 (ball_cons sub_202 (ball_cons sub_78 (ball_cons sub_336 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_376 : SubRefute 32220243840 8 :=
  prove_node (M:=32220243840) (target:=8594751872) (ngoal:=23625491968) (m60:=0x7fffffffffffffff) (guard:=142971416741920) (binit:=147439273515040) (K:=8) (lanes:=[(27924211328,8),(7989120,8),(32220241920,7),(32220120960,7),(32212379520,7),(30072227584,7),(23628178816,7),(15036113792,7)]) (ball_cons sub_366 (ball_cons sub_371 (ball_cons sub_372 (ball_cons sub_148 (ball_cons sub_347 (ball_cons sub_208 (ball_cons sub_374 (ball_cons sub_375 ball_nil)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_377 : SubRefute 798912 3 :=
  prove_node (M:=798912) (target:=528512) (ngoal:=270400) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_378 : SubRefute 5059776 5 :=
  prove_node (M:=5059776) (target:=4788352) (ngoal:=271424) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(798912,4)]) (ball_cons sub_377 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_379 : SubRefute 3222012096 3 :=
  prove_node (M:=3222012096) (target:=1074266240) (ngoal:=2147745856) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_380 : SubRefute 3222024384 4 :=
  prove_node (M:=3222024384) (target:=1074270336) (ngoal:=2147754048) (m60:=0xffff) (guard:=2080) (binit:=2080) (K:=4) (lanes:=[(3222024192,4),(3222012096,4)]) (ball_cons sub_79 (ball_cons sub_379 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_381 : SubRefute 20406154432 7 :=
  prove_node (M:=20406154432) (target:=1078530176) (ngoal:=19327624256) (m60:=0xfffffffff) (guard:=545392672) (binit:=579213409) (K:=7) (lanes:=[(20406153216,6),(20406076608,6),(20401173696,6),(5059776,6),(3222024384,5)]) (ball_cons sub_65 (ball_cons sub_141 (ball_cons sub_330 (ball_cons sub_378 (ball_cons sub_380 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_382 : SubRefute 1864128 5 :=
  prove_node (M:=1864128) (target:=528768) (ngoal:=1335360) (m60:=0xfffff) (guard:=32) (binit:=33) (K:=5) (lanes:=[(798912,4)]) (ball_cons sub_377 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_383 : SubRefute 87360 3 :=
  prove_node (M:=87360) (target:=69888) (ngoal:=17472) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_384 : SubRefute 95680 4 :=
  prove_node (M:=95680) (target:=70016) (ngoal:=25664) (m60:=0xffff) (guard:=2080) (binit:=2080) (K:=4) (lanes:=[(91520,4),(87360,4)]) (ball_cons sub_345 (ball_cons sub_383 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_385 : SubRefute 6124992 7 :=
  prove_node (M:=6124992) (target:=4788608) (ngoal:=1336384) (m60:=0xfffffffff) (guard:=545392672) (binit:=579213409) (K:=7) (lanes:=[(5858688,6),(5592384,6),(5059776,6),(1864128,6),(95680,5)]) (ball_cons sub_367 (ball_cons sub_218 (ball_cons sub_378 (ball_cons sub_382 (ball_cons sub_384 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_386 : SubRefute 7518056896 6 :=
  prove_node (M:=7518056896) (target:=1074270592) (ngoal:=6443786304) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579479584) (K:=6) (lanes:=[(7518028224,6),(1864128,6),(5368729920,4),(3222024192,4),(3221237952,4)]) (ball_cons sub_177 (ball_cons sub_382 (ball_cons sub_222 (ball_cons sub_79 (ball_cons sub_329 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_387 : SubRefute 24702186944 8 :=
  prove_node (M:=24702186944) (target:=1078530432) (ngoal:=23623656512) (m60:=0x7fffffffffffffff) (guard:=142971416741920) (binit:=147439273515040) (K:=8) (lanes:=[(20406154432,8),(6124992,8),(24702185472,7),(24702092736,7),(24696157632,7),(23628178816,7),(22554170688,7),(7518056896,7)]) (ball_cons sub_381 (ball_cons sub_385 (ball_cons sub_320 (ball_cons sub_178 (ball_cons sub_352 (ball_cons sub_374 (ball_cons sub_227 (ball_cons sub_386 ball_nil)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_388 : SubRefute 33294249984 7 :=
  prove_node (M:=33294249984) (target:=9668497408) (ngoal:=23625752576) (m60:=0xffffffffffffff) (guard:=2080) (binit:=2080) (K:=7) (lanes:=[(32220241920,7),(28998217728,7)]) (ball_cons sub_372 (ball_cons sub_74 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_389 : SubRefute 28998219456 7 :=
  prove_node (M:=28998219456) (target:=9668497536) (ngoal:=19329721920) (m60:=0xffffffffffffffff) (guard:=32) (binit:=31) (K:=7) (lanes:=[(27924211328,8)]) (ball_cons sub_366 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_390 : SubRefute 16110060480 6 :=
  prove_node (M:=16110060480) (target:=9664201088) (ngoal:=6445859392) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579479584) (K:=6) (lanes:=[(15036056448,6),(7518028224,6),(13958644544,4),(11814043648,4),(11811160768,4)]) (ball_cons sub_147 (ball_cons sub_177 (ball_cons sub_109 (ball_cons sub_59 (ball_cons sub_136 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_391 : SubRefute 45760 3 :=
  prove_node (M:=45760) (target:=36992) (ngoal:=8768) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_392 : SubRefute 3994560 6 :=
  prove_node (M:=3994560) (target:=561536) (ngoal:=3433024) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579479584) (K:=6) (lanes:=[(3728256,6),(1864128,6),(2928640,4),(54080,4),(45760,4)]) (ball_cons sub_368 (ball_cons sub_382 (ball_cons sub_73 (ball_cons sub_232 (ball_cons sub_391 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_393 : SubRefute 16110121920 7 :=
  prove_node (M:=16110121920) (target:=9664237952) (ngoal:=6445883968) (m60:=0x7fffffffffffffff) (guard:=2233928386592) (binit:=2443358373920) (K:=7) (lanes:=[(16110060480,7),(15036113792,7),(7518056896,7),(3994560,7),(13958644544,4),(11814043648,4),(11811160768,4)]) (ball_cons sub_390 (ball_cons sub_375 (ball_cons sub_386 (ball_cons sub_392 (ball_cons sub_109 (ball_cons sub_59 (ball_cons sub_136 ball_nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_394 : SubRefute 8255424 7 :=
  prove_node (M:=8255424) (target:=4821376) (ngoal:=3434048) (m60:=0xffffffffffffff) (guard:=32) (binit:=31) (K:=7) (lanes:=[(7989120,8)]) (ball_cons sub_371 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_395 : SubRefute 33294251968 9 :=
  prove_node (M:=33294251968) (target:=9668497792) (ngoal:=23625754176) (m60:=0x7ffffffffffffffffffffffff) (guard:=585610922974906400) (binit:=640507478056245280) (K:=9) (lanes:=[(32220243840,9),(24702186944,9),(33294249984,8),(28998219456,8),(16110121920,8),(8255424,8),(31146235712,7),(16110060480,7),(30064887552,6),(27917395584,6)]) (ball_cons sub_376 (ball_cons sub_387 (ball_cons sub_388 (ball_cons sub_389 (ball_cons sub_393 (ball_cons sub_394 (ball_cons sub_236 (ball_cons sub_390 (ball_cons sub_203 (ball_cons sub_338 ball_nil)))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_396 : SubRefute 33294251999 9 :=
  prove_node (M:=33294251999) (target:=9668497792) (ngoal:=23625754207) (m60:=0xffffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=9) (lanes:=[(33294251968,10)]) (ball_cons sub_395 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_397 : SubRefute 29451204288 9 :=
  prove_node (M:=29451204288) (target:=9836269696) (ngoal:=19614934592) (m60:=0xfffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=9) (lanes:=[(29451202560,9),(29451093696,9)]) (ball_cons sub_82 (ball_cons sub_143 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_398 : SubRefute 29451204315 9 :=
  prove_node (M:=29451204315) (target:=9836269696) (ngoal:=19614934619) (m60:=0xfffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=9) (lanes:=[(29451204288,10)]) (ball_cons sub_397 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_399 : SubRefute 374867328 4 :=
  prove_node (M:=374867328) (target:=105382272) (ngoal:=269485056) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_400 : SubRefute 374957440 6 :=
  prove_node (M:=374957440) (target:=105447808) (ngoal:=269509632) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579475488) (K:=6) (lanes:=[(374956032,6),(5858688,6),(374867328,5),(335627520,4),(302064768,4)]) (ball_cons sub_313 (ball_cons sub_367 (ball_cons sub_399 (ball_cons sub_243 (ball_cons sub_332 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_401 : SubRefute 23997277568 7 :=
  prove_node (M:=23997277568) (target:=105447808) (ngoal:=23891829760) (m60:=0xffffffffffffff) (guard:=2080) (binit:=2080) (K:=7) (lanes:=[(23997276160,7),(374957440,7)]) (ball_cons sub_322 (ball_cons sub_400 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_402 : SubRefute 20724921536 7 :=
  prove_node (M:=20724921536) (target:=1112084608) (ngoal:=19612836928) (m60:=0xffffffffffffff) (guard:=32) (binit:=31) (K:=7) (lanes:=[(20724920320,8)]) (ball_cons sub_70 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_403 : SubRefute 392000960 7 :=
  prove_node (M:=392000960) (target:=105451904) (ngoal:=286549056) (m60:=0xffffffffffffffff) (guard:=32) (binit:=31) (K:=7) (lanes:=[(391999488,8)]) (ball_cons sub_317 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_404 : SubRefute 25087968704 6 :=
  prove_node (M:=25087968704) (target:=1179124096) (ngoal:=23908844608) (m60:=0x7fffffffffffffff) (guard:=32) (binit:=31) (K:=6) (lanes:=[(25087967232,7)]) (ball_cons sub_172 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_405 : SubRefute 7635497408 6 :=
  prove_node (M:=7635497408) (target:=1174933888) (ngoal:=6460563520) (m60:=0xffffffffffffff) (guard:=32) (binit:=31) (K:=6) (lanes:=[(7635496960,7)]) (ball_cons sub_323 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_406 : SubRefute 25088062912 9 :=
  prove_node (M:=25088062912) (target:=1179193728) (ngoal:=23908869184) (m60:=0x7ffffffffffffffffffffffff) (guard:=585610922974906400) (binit:=640226003079534624) (K:=9) (lanes:=[(25088061440,9),(24702186944,9),(25082033600,8),(23997277568,8),(20724921536,8),(392000960,8),(25087968704,7),(7635497408,7),(22900987200,7),(20724842496,6)]) (ball_cons sub_324 (ball_cons sub_387 (ball_cons sub_353 (ball_cons sub_401 (ball_cons sub_402 (ball_cons sub_403 (ball_cons sub_404 (ball_cons sub_405 (ball_cons sub_245 (ball_cons sub_58 ball_nil)))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_407 : SubRefute 25088062935 9 :=
  prove_node (M:=25088062935) (target:=1179193728) (ngoal:=23908869207) (m60:=0x7fffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=9) (lanes:=[(25088062912,10)]) (ball_cons sub_406 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_408 : SubRefute 15270937472 6 :=
  prove_node (M:=15270937472) (target:=8825340288) (ngoal:=6445597184) (m60:=0x7ffffffff) (guard:=32) (binit:=32) (K:=6) (lanes:=[(15036056448,6)]) (ball_cons sub_147 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_409 : SubRefute 255591360 4 :=
  prove_node (M:=255591360) (target:=235405696) (ngoal:=20185664) (m60:=0xfffffffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_410 : SubRefute 16361718720 8 :=
  prove_node (M:=16361718720) (target:=9899082112) (ngoal:=6462636608) (m60:=0xffffffffffffffff) (guard:=585610922974906400) (binit:=640226004170053729) (K:=8) (lanes:=[(16357786560,7),(16110060480,7),(15270937472,7),(14180156224,7),(15036056448,6),(11998593024,6),(11995710144,6),(7635468288,6),(7518028224,6),(255591360,5)]) (ball_cons sub_343 (ball_cons sub_390 (ball_cons sub_408 (ball_cons sub_121 (ball_cons sub_147 (ball_cons sub_60 (ball_cons sub_137 (ball_cons sub_171 (ball_cons sub_177 (ball_cons sub_409 ball_nil)))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_411 : SubRefute 238609280 6 :=
  prove_node (M:=238609280) (target:=235438464) (ngoal:=3170816) (m60:=0x7ffffffff) (guard:=32) (binit:=32) (K:=6) (lanes:=[(3728256,6)]) (ball_cons sub_368 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_412 : SubRefute 255652800 8 :=
  prove_node (M:=255652800) (target:=235442560) (ngoal:=20210240) (m60:=0xffffffffffffffff) (guard:=585610922974906400) (binit:=640226004170053729) (K:=8) (lanes:=[(251720640,7),(238609280,7),(221565760,7),(3994560,7),(187478016,6),(184595136,6),(119304192,6),(3728256,6),(1864128,6),(255591360,5)]) (ball_cons sub_354 (ball_cons sub_411 (ball_cons sub_262 (ball_cons sub_392 (ball_cons sub_76 (ball_cons sub_335 (ball_cons sub_315 (ball_cons sub_368 (ball_cons sub_382 (ball_cons sub_409 ball_nil)))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_413 : SubRefute 16361779200 7 :=
  prove_node (M:=16361779200) (target:=9899118592) (ngoal:=6462660608) (m60:=0xffffffffffffffff) (guard:=2080) (binit:=2080) (K:=7) (lanes:=[(11998638080,7),(7635496960,7)]) (ball_cons sub_80 (ball_cons sub_323 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_414 : SubRefute 15270994816 7 :=
  prove_node (M:=15270994816) (target:=8825373056) (ngoal:=6445621760) (m60:=0xffffffffffffff) (guard:=2080) (binit:=2080) (K:=7) (lanes:=[(15270937472,7),(15036113792,7)]) (ball_cons sub_408 (ball_cons sub_375 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_415 : SubRefute 16361780160 9 :=
  prove_node (M:=16361780160) (target:=9899118976) (ngoal:=6462661184) (m60:=0xfffffffffffffffffffffffff) (guard:=9150170671482912) (binit:=9721986528188448) (K:=9) (lanes:=[(16361718720,9),(255652800,9),(16361779200,8),(16357848000,8),(16110121920,8),(15270994816,8),(14180209472,8),(11995755200,7),(7518056896,7)]) (ball_cons sub_410 (ball_cons sub_412 (ball_cons sub_413 (ball_cons sub_359 (ball_cons sub_393 (ball_cons sub_414 (ball_cons sub_270 (ball_cons sub_337 (ball_cons sub_386 ball_nil))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_416 : SubRefute 16361780175 9 :=
  prove_node (M:=16361780175) (target:=9899118976) (ngoal:=6462661199) (m60:=0xfffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=9) (lanes:=[(16361780160,10)]) (ball_cons sub_415 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_417 : SubRefute 511182720 6 :=
  prove_node (M:=511182720) (target:=239600000) (ngoal:=271582720) (m60:=0x7ffffffff) (guard:=32) (binit:=32) (K:=6) (lanes:=[(477103872,6)]) (ball_cons sub_134 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_418 : SubRefute 511305600 8 :=
  prove_node (M:=511305600) (target:=239698304) (ngoal:=271607296) (m60:=0x7fffffffffffffff) (guard:=2233928386592) (binit:=2372458125344) (K:=8) (lanes:=[(477218560,8),(7989120,8),(511182720,7),(503441280,7),(374957440,7),(238609280,7),(443129856,6)]) (ball_cons sub_282 (ball_cons sub_371 (ball_cons sub_417 (ball_cons sub_349 (ball_cons sub_400 (ball_cons sub_411 (ball_cons sub_81 ball_nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_419 : SubRefute 357913920 6 :=
  prove_node (M:=357913920) (target:=71373056) (ngoal:=286540864) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579479584) (K:=6) (lanes:=[(357912576,6),(5592384,6),(340788480,4),(335627520,4),(83906880,4)]) (ball_cons sub_37 (ball_cons sub_218 (ball_cons sub_129 (ball_cons sub_243 (ball_cons sub_244 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_420 : SubRefute 494262080 8 :=
  prove_node (M:=494262080) (target:=205623552) (ngoal:=288638528) (m60:=0x7fffffffffffffff) (guard:=34905131040) (binit:=37086697568) (K:=8) (lanes:=[(477218560,8),(357913920,7),(221565760,7),(357912576,6),(218157888,6),(5592384,6)]) (ball_cons sub_282 (ball_cons sub_419 (ball_cons sub_262 (ball_cons sub_37 (ball_cons sub_257 (ball_cons sub_218 ball_nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_421 : SubRefute 528349120 9 :=
  prove_node (M:=528349120) (target:=239702400) (ngoal:=288646720) (m60:=0xfffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=9) (lanes:=[(511305600,9),(494262080,9)]) (ball_cons sub_418 (ball_cons sub_420 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_422 : SubRefute 528349151 9 :=
  prove_node (M:=528349151) (target:=239702400) (ngoal:=288646751) (m60:=0x3fffffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=9) (lanes:=[(528349120,10)]) (ball_cons sub_421 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_423 : SubRefute 28360417280 6 :=
  prove_node (M:=28360417280) (target:=8762523648) (ngoal:=19597893632) (m60:=0x7ffffffff) (guard:=2080) (binit:=2080) (K:=6) (lanes:=[(28360310784,6),(27924209664,6)]) (ball_cons sub_56 (ball_cons sub_72 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_424 : SubRefute 443023386 4 :=
  prove_node (M:=443023386) (target:=172490752) (ngoal:=270532634) (m60:=0xfffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_425 : SubRefute 28353495066 3 :=
  prove_node (M:=28353495066) (target:=8757706752) (ngoal:=19595788314) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_426 : SubRefute 28360310810 6 :=
  prove_node (M:=28360310810) (target:=8762425344) (ngoal:=19597885466) (m60:=0x7ffffffff) (guard:=133152) (binit:=141408) (K:=6) (lanes:=[(28360310784,6),(443023386,5),(28353495066,4)]) (ball_cons sub_56 (ball_cons sub_424 (ball_cons sub_425 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_427 : SubRefute 28360417306 7 :=
  prove_node (M:=28360417306) (target:=8762523648) (ngoal:=19597893658) (m60:=0xffffffffffffff) (guard:=2080) (binit:=2080) (K:=7) (lanes:=[(28360417280,7),(28360310810,7)]) (ball_cons sub_423 (ball_cons sub_426 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_428 : SubRefute 32723558430 8 :=
  prove_node (M:=32723558430) (target:=8829632512) (ngoal:=23893925918) (m60:=0xffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=8) (lanes:=[(30541987868,8),(28360417306,8)]) (ball_cons sub_297 (ball_cons sub_427 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_429 : SubRefute 436314138 4 :=
  prove_node (M:=436314138) (target:=167870464) (ngoal:=268443674) (m60:=0xfffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_430 : SubRefute 436209306 3 :=
  prove_node (M:=436209306) (target:=167772288) (ngoal:=268437018) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_431 : SubRefute 436315802 6 :=
  prove_node (M:=436315802) (target:=167870592) (ngoal:=268445210) (m60:=0x7ffffffff) (guard:=133152) (binit:=141408) (K:=6) (lanes:=[(436315776,6),(436314138,5),(436209306,4)]) (ball_cons sub_339 (ball_cons sub_429 (ball_cons sub_430 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_432 : SubRefute 503441310 7 :=
  prove_node (M:=503441310) (target:=234979712) (ngoal:=268461598) (m60:=0x7fffffffffffffff) (guard:=133152) (binit:=133152) (K:=7) (lanes:=[(503441280,7),(469878556,7),(436315802,7)]) (ball_cons sub_349 (ball_cons sub_304 (ball_cons sub_431 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_433 : SubRefute 32715696030 8 :=
  prove_node (M:=32715696030) (target:=8824914304) (ngoal:=23890781726) (m60:=0xffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=8) (lanes:=[(32715696000,8),(503441310,8)]) (ball_cons sub_350 (ball_cons sub_432 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_434 : SubRefute 32220243870 8 :=
  prove_node (M:=32220243870) (target:=8594751872) (ngoal:=23625491998) (m60:=0x7ffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=8) (lanes:=[(32220243840,9)]) (ball_cons sub_376 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_435 : SubRefute 31632656221 8 :=
  prove_node (M:=31632656221) (target:=9869197568) (ngoal:=21763458653) (m60:=0xfffffffffffffffffffff) (guard:=32) (binit:=31) (K:=8) (lanes:=[(31632656192,9)]) (ball_cons sub_135 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_436 : SubRefute 33814345695 11 :=
  prove_node (M:=33814345695) (target:=9903378816) (ngoal:=23910966879) (m60:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard:=153514389792333863454752) (binit:=163109038868411896436832) (K:=11) (lanes:=[(33814345664,11),(33814343711,10),(33814218719,10),(33806219231,10),(33294251999,10),(29451204315,10),(25088062935,10),(16361780175,10),(528349151,10),(32723558430,9),(32715696030,9),(32220243870,9),(31632656221,9)]) (ball_cons sub_326 (ball_cons sub_327 (ball_cons sub_328 (ball_cons sub_361 (ball_cons sub_396 (ball_cons sub_398 (ball_cons sub_407 (ball_cons sub_416 (ball_cons sub_422 (ball_cons sub_428 (ball_cons sub_433 (ball_cons sub_434 (ball_cons sub_435 ball_nil))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_437 : SubRefute 68719472703 10 :=
  prove_node (M:=68719472703) (target:=10448637952) (ngoal:=58270834751) (m60:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=10) (lanes:=[(68719472640,11)]) (ball_cons sub_99 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_438 : SubRefute 66521911296 7 :=
  prove_node (M:=66521911296) (target:=10401976320) (ngoal:=56119934976) (m60:=0xffffffffffffff) (guard:=2080) (binit:=2080) (K:=7) (lanes:=[(62159818752,7),(57797726208,7)]) (ball_cons sub_18 (ball_cons sub_45 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_439 : SubRefute 66521665344 7 :=
  prove_node (M:=66521665344) (target:=10401876224) (ngoal:=56119789120) (m60:=0xffffffffffffff) (guard:=2080) (binit:=2080) (K:=7) (lanes:=[(62159588928,7),(49073359680,7)]) (ball_cons sub_104 (ball_cons sub_113 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_440 : SubRefute 66521915200 9 :=
  prove_node (M:=66521915200) (target:=10401978624) (ngoal:=56119936576) (m60:=0xfffffffffffffffffffffffff) (guard:=9150170671482912) (binit:=9721986528188448) (K:=9) (lanes:=[(62159822400,9),(31625172800,9),(66521911296,8),(66521665344,8),(65431392000,8),(57797729600,8),(49073544000,8),(56908537152,7),(755161920,7)]) (ball_cons sub_309 (ball_cons sub_276 (ball_cons sub_438 (ball_cons sub_439 (ball_cons sub_299 (ball_cons sub_246 (ball_cons sub_268 (ball_cons sub_225 (ball_cons sub_259 ball_nil))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_441 : SubRefute 68702961600 9 :=
  prove_node (M:=68702961600) (target:=10435533184) (ngoal:=58267428416) (m60:=0xffffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=9) (lanes:=[(66521915200,10)]) (ball_cons sub_440 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_442 : SubRefute 66521915261 9 :=
  prove_node (M:=66521915261) (target:=10401978624) (ngoal:=56119936637) (m60:=0x3fffffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=9) (lanes:=[(66521915200,10)]) (ball_cons sub_440 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_443 : SubRefute 208000 3 :=
  prove_node (M:=208000) (target:=67712) (ngoal:=140288) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_444 : SubRefute 174720 3 :=
  prove_node (M:=174720) (target:=34944) (ngoal:=139776) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_445 : SubRefute 62277267072 6 :=
  prove_node (M:=62277267072) (target:=8590035072) (ngoal:=53687232000) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579479584) (K:=6) (lanes:=[(60129775104,6),(27917395584,6),(45097159296,4),(208000,4),(174720,4)]) (ball_cons sub_186 (ball_cons sub_338 (ball_cons sub_151 (ball_cons sub_443 (ball_cons sub_444 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_446 : SubRefute 704817792 4 :=
  prove_node (M:=704817792) (target:=704678016) (ngoal:=139776) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_447 : SubRefute 973319808 6 :=
  prove_node (M:=973319808) (target:=704743552) (ngoal:=268576256) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579475488) (K:=6) (lanes:=[(939757056,6),(436315776,6),(704817792,5),(839065600,4),(208000,4)]) (ball_cons sub_283 (ball_cons sub_339 (ball_cons sub_446 (ball_cons sub_85 (ball_cons sub_443 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_448 : SubRefute 63250345600 7 :=
  prove_node (M:=63250345600) (target:=9294678144) (ngoal:=53955667456) (m60:=0xffffffffffffffff) (guard:=2080) (binit:=2080) (K:=7) (lanes:=[(62277267072,7),(973319808,7)]) (ball_cons sub_445 (ball_cons sub_447 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_449 : SubRefute 145600 3 :=
  prove_node (M:=145600) (target:=6272) (ngoal:=139328) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_450 : SubRefute 54761045184 6 :=
  prove_node (M:=54761045184) (target:=1073813632) (ngoal:=53687231552) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579479584) (K:=6) (lanes:=[(52613553216,6),(20401173696,6),(37580966080,4),(208000,4),(145600,4)]) (ball_cons sub_211 (ball_cons sub_330 (ball_cons sub_167 (ball_cons sub_443 (ball_cons sub_449 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_451 : SubRefute 55616683200 7 :=
  prove_node (M:=55616683200) (target:=1644238976) (ngoal:=53972444224) (m60:=0x7fffffffffffffff) (guard:=2233928386592) (binit:=2443358373920) (K:=7) (lanes:=[(55616679936,7),(54761045184,7),(53435636800,7),(20719940800,7),(38168166400,4),(839065600,4),(587345920,4)]) (ball_cons sub_87 (ball_cons sub_450 (ball_cons sub_242 (ball_cons sub_334 (ball_cons sub_84 (ball_cons sub_85 (ball_cons sub_86 ball_nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_452 : SubRefute 721599168 6 :=
  prove_node (M:=721599168) (target:=704682112) (ngoal:=16917056) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579475488) (K:=6) (lanes:=[(688036416,6),(184595136,6),(704817792,5),(587345920,4),(145600,4)]) (ball_cons sub_256 (ball_cons sub_335 (ball_cons sub_446 (ball_cons sub_86 (ball_cons sub_449 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_453 : SubRefute 46892497600 7 :=
  prove_node (M:=46892497600) (target:=10368358528) (ngoal:=36524139072) (m60:=0x7fffffffffffffff) (guard:=2233928386592) (binit:=2443358373920) (K:=7) (lanes:=[(46892321472,7),(44711451200,7),(11995755200,7),(721599168,7),(45097159296,4),(38168166400,4),(37580966080,4)]) (ball_cons sub_168 (ball_cons sub_265 (ball_cons sub_337 (ball_cons sub_452 (ball_cons sub_151 (ball_cons sub_84 (ball_cons sub_167 ball_nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_454 : SubRefute 64340868800 9 :=
  prove_node (M:=64340868800) (target:=10368424064) (ngoal:=53972444736) (m60:=0xfffffffffffffffffffffffff) (guard:=9150170671482912) (binit:=9721986528188448) (K:=9) (lanes:=[(62159822400,9),(29444126400,9),(64340865024,8),(64340627136,8),(63250345600,8),(55616683200,8),(46892497600,8),(54761045184,7),(721599168,7)]) (ball_cons sub_309 (ball_cons sub_340 (ball_cons sub_88 (ball_cons sub_169 (ball_cons sub_448 (ball_cons sub_451 (ball_cons sub_453 (ball_cons sub_450 (ball_cons sub_452 ball_nil))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_455 : SubRefute 64340868859 9 :=
  prove_node (M:=64340868859) (target:=10368424064) (ngoal:=53972444795) (m60:=0x3fffffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=9) (lanes:=[(64340868800,10)]) (ball_cons sub_454 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_456 : SubRefute 53435633713 5 :=
  prove_node (M:=53435633713) (target:=1610682368) (ngoal:=51824951345) (m60:=0xffffffff) (guard:=32) (binit:=31) (K:=5) (lanes:=[(53435633664,6)]) (ball_cons sub_11 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_457 : SubRefute 27263078425 4 :=
  prove_node (M:=27263078425) (target:=9797996544) (ngoal:=17465081881) (m60:=0xfffffffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_458 : SubRefute 44711280681 4 :=
  prove_node (M:=44711280681) (target:=10334765056) (ngoal:=34376515625) (m60:=0xfffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_459 : SubRefute 62159818809 7 :=
  prove_node (M:=62159818809) (target:=10334867456) (ngoal:=51824951353) (m60:=0x7fffffffffffffff) (guard:=545392672) (binit:=579479648) (K:=7) (lanes:=[(62159818752,7),(53435633713,6),(27263078425,5),(44711280681,5),(939753528,5)]) (ball_cons sub_18 (ball_cons sub_456 (ball_cons sub_457 (ball_cons sub_458 (ball_cons sub_300 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_460 : SubRefute 22900985877 5 :=
  prove_node (M:=22900985877) (target:=1140920320) (ngoal:=21760065557) (m60:=0xffffffff) (guard:=32) (binit:=31) (K:=5) (lanes:=[(22900985856,6)]) (ball_cons sub_44 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_461 : SubRefute 14176747533 4 :=
  prove_node (M:=14176747533) (target:=9865003008) (ngoal:=4311744525) (m60:=0xfffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_462 : SubRefute 31625170973 7 :=
  prove_node (M:=31625170973) (target:=9865105408) (ngoal:=21760065565) (m60:=0x7fffffffffffffff) (guard:=545392672) (binit:=579479648) (K:=7) (lanes:=[(31625170944,7),(22900985877,6),(27263078425,5),(14176747533,5),(469876764,5)]) (ball_cons sub_273 (ball_cons sub_460 (ball_cons sub_457 (ball_cons sub_461 (ball_cons sub_294 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_463 : SubRefute 57797726261 6 :=
  prove_node (M:=57797726261) (target:=1677791232) (ngoal:=56119935029) (m60:=0x7fffffffffffff) (guard:=32) (binit:=31) (K:=6) (lanes:=[(57797726208,7)]) (ball_cons sub_45 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_464 : SubRefute 66521911357 8 :=
  prove_node (M:=66521911357) (target:=10401976320) (ngoal:=56119935037) (m60:=0xffffffffffffffffffffffff) (guard:=8521760) (binit:=8783904) (K:=8) (lanes:=[(66521911296,8),(62159818809,8),(31625170973,8),(57797726261,7)]) (ball_cons sub_438 (ball_cons sub_459 (ball_cons sub_462 (ball_cons sub_463 ball_nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_465 : SubRefute 68702957631 8 :=
  prove_node (M:=68702957631) (target:=10435530752) (ngoal:=58267426879) (m60:=0x7fffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=8) (lanes:=[(66521911357,9)]) (ball_cons sub_464 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_466 : SubRefute 66521665405 7 :=
  prove_node (M:=66521665405) (target:=10401876224) (ngoal:=56119789181) (m60:=0x7ffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=7) (lanes:=[(66521665344,8)]) (ball_cons sub_439 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_467 : SubRefute 687868521 3 :=
  prove_node (M:=687868521) (target:=671090688) (ngoal:=16777833) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_468 : SubRefute 44711283305 6 :=
  prove_node (M:=44711283305) (target:=10334767104) (ngoal:=34376516201) (m60:=0x7ffffffff) (guard:=133152) (binit:=141408) (K:=6) (lanes:=[(44711283264,6),(44711280681,5),(687868521,4)]) (ball_cons sub_101 (ball_cons sub_458 (ball_cons sub_467 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_469 : SubRefute 218104653 3 :=
  prove_node (M:=218104653) (target:=201326848) (ngoal:=16777805) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_470 : SubRefute 14176748365 6 :=
  prove_node (M:=14176748365) (target:=9865003264) (ngoal:=4311745101) (m60:=0x7ffffffff) (guard:=133152) (binit:=141408) (K:=6) (lanes:=[(14176748352,6),(14176747533,5),(218104653,4)]) (ball_cons sub_110 (ball_cons sub_461 (ball_cons sub_469 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_471 : SubRefute 49073359725 7 :=
  prove_node (M:=49073359725) (target:=10401876224) (ngoal:=38671483501) (m60:=0x7fffffffffffffff) (guard:=133152) (binit:=133152) (K:=7) (lanes:=[(49073359680,7),(44711283305,7),(14176748365,7)]) (ball_cons sub_113 (ball_cons sub_468 (ball_cons sub_470 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_472 : SubRefute 51254397935 7 :=
  prove_node (M:=51254397935) (target:=10435430784) (ngoal:=40818967151) (m60:=0x7ffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=7) (lanes:=[(49073359725,8)]) (ball_cons sub_471 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_473 : SubRefute 68702703615 8 :=
  prove_node (M:=68702703615) (target:=10435430784) (ngoal:=58267272831) (m60:=0x7fffffffffffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=8) (lanes:=[(66521665405,8),(51254397935,8)]) (ball_cons sub_466 (ball_cons sub_472 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_474 : SubRefute 67612438462 8 :=
  prove_node (M:=67612438462) (target:=9361787264) (ngoal:=58250651198) (m60:=0x3fffffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=8) (lanes:=[(65431392060,9)]) (ball_cons sub_306 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_475 : SubRefute 49073544045 8 :=
  prove_node (M:=49073544045) (target:=10401913088) (ngoal:=38671630957) (m60:=0x7ffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=8) (lanes:=[(49073544000,8),(49073359725,8)]) (ball_cons sub_268 (ball_cons sub_471 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_476 : SubRefute 51254590447 8 :=
  prove_node (M:=51254590447) (target:=10435467648) (ngoal:=40819122799) (m60:=0x3ffffffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=8) (lanes:=[(49073544045,9)]) (ball_cons sub_475 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_477 : SubRefute 1040445374 7 :=
  prove_node (M:=1040445374) (target:=771852672) (ngoal:=268592702) (m60:=0x7ffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=7) (lanes:=[(1006882620,8)]) (ball_cons sub_305 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_478 : SubRefute 1023663997 7 :=
  prove_node (M:=1023663997) (target:=738302208) (ngoal:=285361789) (m60:=0xffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=7) (lanes:=[(1006882620,8)]) (ball_cons sub_305 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_479 : SubRefute 1057226751 8 :=
  prove_node (M:=1057226751) (target:=771856768) (ngoal:=285369983) (m60:=0xfffffffffffffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=8) (lanes:=[(1040445374,8),(1023663997,8)]) (ball_cons sub_477 (ball_cons sub_478 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_480 : SubRefute 66572251008 6 :=
  prove_node (M:=66572251008) (target:=8590035328) (ngoal:=57982215680) (m60:=0x3fffffffffffff) (guard:=32) (binit:=31) (K:=6) (lanes:=[(64424759040,7)]) (ball_cons sub_205 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_481 : SubRefute 65498505024 6 :=
  prove_node (M:=65498505024) (target:=9663781120) (ngoal:=55834723904) (m60:=0xffffffffffffff) (guard:=32) (binit:=31) (K:=6) (lanes:=[(64424759040,7)]) (ball_cons sub_205 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_482 : SubRefute 67645996992 7 :=
  prove_node (M:=67645996992) (target:=9663781248) (ngoal:=57982215744) (m60:=0xffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=7) (lanes:=[(66572251008,7),(65498505024,7)]) (ball_cons sub_480 (ball_cons sub_481 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_483 : SubRefute 67645997055 7 :=
  prove_node (M:=67645997055) (target:=9663781248) (ngoal:=57982215807) (m60:=0xffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=7) (lanes:=[(67645996992,8)]) (ball_cons sub_482 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_484 : SubRefute 59978776000 7 :=
  prove_node (M:=59978776000) (target:=1711348096) (ngoal:=58267427904) (m60:=0x7ffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=7) (lanes:=[(57797729600,8)]) (ball_cons sub_246 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_485 : SubRefute 59978776055 7 :=
  prove_node (M:=59978776055) (target:=1711348096) (ngoal:=58267427959) (m60:=0xffffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=7) (lanes:=[(59978776000,8)]) (ball_cons sub_484 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_486 : SubRefute 68702961663 10 :=
  prove_node (M:=68702961663) (target:=10435533184) (ngoal:=58267428479) (m60:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard:=37479099070394009632) (binit:=39821256819459885088) (K:=10) (lanes:=[(68702961600,10),(66521915261,10),(64340868859,10),(33806219231,10),(68702957631,9),(68702703615,9),(67612438462,9),(51254590447,9),(1057226751,9),(67645997055,8),(59978776055,8)]) (ball_cons sub_441 (ball_cons sub_442 (ball_cons sub_455 (ball_cons sub_361 (ball_cons sub_465 (ball_cons sub_473 (ball_cons sub_474 (ball_cons sub_476 (ball_cons sub_479 (ball_cons sub_483 (ball_cons sub_485 ball_nil))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_487 : SubRefute 57996438912 6 :=
  prove_node (M:=57996438912) (target:=13175168) (ngoal:=57983263744) (m60:=0x7fffffffffffffff) (guard:=32) (binit:=31) (K:=6) (lanes:=[(55848422656,7)]) (ball_cons sub_206 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_488 : SubRefute 49404373888 6 :=
  prove_node (M:=49404373888) (target:=8598882688) (ngoal:=40805491200) (m60:=0x7fffffffffffffff) (guard:=32) (binit:=31) (K:=6) (lanes:=[(47256357632,7)]) (ball_cons sub_207 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_489 : SubRefute 13315200 4 :=
  prove_node (M:=13315200) (target:=13174912) (ngoal:=140288) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_490 : SubRefute 11182080 3 :=
  prove_node (M:=11182080) (target:=8945664) (ngoal:=2236416) (m60:=0x1ff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_491 : SubRefute 15445632 6 :=
  prove_node (M:=15445632) (target:=13207680) (ngoal:=2237952) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579475488) (K:=6) (lanes:=[(14913024,6),(6923904,6),(13315200,5),(11182080,4),(174720,4)]) (ball_cons sub_188 (ball_cons sub_363 (ball_cons sub_489 (ball_cons sub_490 (ball_cons sub_444 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_492 : SubRefute 66588503936 9 :=
  prove_node (M:=66588503936) (target:=8603142528) (ngoal:=57985361408) (m60:=0x7ffffffffffffffffffffffff) (guard:=585610922974906400) (binit:=640511877193537568) (K:=9) (lanes:=[(64440487680,9),(32220243840,9),(66588249984,8),(57996438912,7),(49404373888,7),(62277267072,7),(15445632,7),(60144451584,6),(60144225792,6),(47256177408,6)]) (ball_cons sub_209 (ball_cons sub_376 (ball_cons sub_152 (ball_cons sub_487 (ball_cons sub_488 (ball_cons sub_445 (ball_cons sub_491 (ball_cons sub_19 (ball_cons sub_105 (ball_cons sub_115 ball_nil)))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_493 : SubRefute 67662512064 10 :=
  prove_node (M:=67662512064) (target:=9676888448) (ngoal:=57985623616) (m60:=0x7fffffffffffffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=10) (lanes:=[(66588503936,10),(65514495808,10)]) (ball_cons sub_492 (ball_cons sub_237 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_494 : SubRefute 67662512127 10 :=
  prove_node (M:=67662512127) (target:=9676888448) (ngoal:=57985623679) (m60:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=10) (lanes:=[(67662512064,11)]) (ball_cons sub_493 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_495 : SubRefute 920350080 6 :=
  prove_node (M:=920350080) (target:=650709376) (ngoal:=269640704) (m60:=0xfffffffffffffff) (guard:=32) (binit:=31) (K:=6) (lanes:=[(886263040,7)]) (ball_cons sub_248 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_496 : SubRefute 784001920 6 :=
  prove_node (M:=784001920) (target:=780700032) (ngoal:=3301888) (m60:=0xfffffffffffffff) (guard:=32) (binit:=31) (K:=6) (lanes:=[(749914880,7)]) (ball_cons sub_260 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_497 : SubRefute 1056698240 9 :=
  prove_node (M:=1056698240) (target:=784959872) (ngoal:=271738368) (m60:=0xffffffffffffffffffffffff) (guard:=9150170671482912) (binit:=10007929361672224) (K:=9) (lanes:=[(1022611200,9),(511305600,9),(1056444288,7),(920350080,7),(784001920,7),(973319808,7),(15445632,7),(954433536,6),(886259712,6)]) (ball_cons sub_285 (ball_cons sub_418 (ball_cons sub_159 (ball_cons sub_495 (ball_cons sub_496 (ball_cons sub_447 (ball_cons sub_491 (ball_cons sub_30 (ball_cons sub_33 ball_nil))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_498 : SubRefute 67628691328 10 :=
  prove_node (M:=67628691328) (target:=9374894464) (ngoal:=58253796864) (m60:=0xfffffffffffffffffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=10) (lanes:=[(66588503936,10),(1056698240,10)]) (ball_cons sub_492 (ball_cons sub_497 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_499 : SubRefute 67628691390 10 :=
  prove_node (M:=67628691390) (target:=9374894464) (ngoal:=58253796926) (m60:=0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=10) (lanes:=[(67628691328,11)]) (ball_cons sub_498 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_500 : SubRefute 58902405120 6 :=
  prove_node (M:=58902405120) (target:=650706944) (ngoal:=58251698176) (m60:=0x7fffffffffffffff) (guard:=32) (binit:=31) (K:=6) (lanes:=[(56720834560,7)]) (ball_cons sub_50 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_501 : SubRefute 42540625920 6 :=
  prove_node (M:=42540625920) (target:=1720193024) (ngoal:=40820432896) (m60:=0x7fffffffffffffff) (guard:=32) (binit:=31) (K:=6) (lanes:=[(40359055360,7)]) (ball_cons sub_51 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_502 : SubRefute 852172800 4 :=
  prove_node (M:=852172800) (target:=583598080) (ngoal:=268574720) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_503 : SubRefute 869216256 6 :=
  prove_node (M:=869216256) (target:=583602176) (ngoal:=285614080) (m60:=0x7ffffffff) (guard:=545392672) (binit:=579475488) (K:=6) (lanes:=[(835129344,6),(323825664,6),(852172800,5),(587345920,4),(9318400,4)]) (ball_cons sub_14 (ball_cons sub_67 (ball_cons sub_502 (ball_cons sub_86 (ball_cons sub_94 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_504 : SubRefute 59993190400 9 :=
  prove_node (M:=59993190400) (target:=1724452864) (ngoal:=58268737536) (m60:=0x7ffffffffffffffffffffffff) (guard:=585610922974906400) (binit:=640511877193537568) (K:=9) (lanes:=[(57811619840,9),(25088061440,9),(59992965120,8),(58902405120,7),(42540625920,7),(55616679936,7),(869216256,7),(53448278016,6),(52626395136,6),(40358903808,6)]) (ball_cons sub_53 (ball_cons sub_324 (ball_cons sub_174 (ball_cons sub_500 (ball_cons sub_501 (ball_cons sub_87 (ball_cons sub_503 (ball_cons sub_3 (ball_cons sub_12 (ball_cons sub_41 ball_nil)))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_505 : SubRefute 59993193920 9 :=
  prove_node (M:=59993193920) (target:=1724455296) (ngoal:=58268738624) (m60:=0xfffffffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=9) (lanes:=[(59993190400,10)]) (ball_cons sub_504 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_506 : SubRefute 59993190455 9 :=
  prove_node (M:=59993190455) (target:=1724452864) (ngoal:=58268737591) (m60:=0xffffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=9) (lanes:=[(59993190400,10)]) (ball_cons sub_504 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_507 : SubRefute 59993193975 10 :=
  prove_node (M:=59993193975) (target:=1724455296) (ngoal:=58268738679) (m60:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=10) (lanes:=[(59993193920,10),(59993190455,10)]) (ball_cons sub_505 (ball_cons sub_506 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_508 : SubRefute 51266911168 9 :=
  prove_node (M:=51266911168) (target:=10444380544) (ngoal:=40822530624) (m60:=0xfffffffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=9) (lanes:=[(49085340480,10)]) (ball_cons sub_271 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_509 : SubRefute 49085156205 8 :=
  prove_node (M:=49085156205) (target:=10410264832) (ngoal:=38674891373) (m60:=0xffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=8) (lanes:=[(49085156160,9)]) (ball_cons sub_123 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_510 : SubRefute 698613801 3 :=
  prove_node (M:=698613801) (target:=679477248) (ngoal:=19136553) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_511 : SubRefute 44722028585 6 :=
  prove_node (M:=44722028585) (target:=10343153664) (ngoal:=34378874921) (m60:=0x7ffffffff) (guard:=133152) (binit:=141408) (K:=6) (lanes:=[(44722028544,6),(44711280681,5),(698613801,4)]) (ball_cons sub_5 (ball_cons sub_458 (ball_cons sub_510 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_512 : SubRefute 11995709451 4 :=
  prove_node (M:=11995709451) (target:=9831448576) (ngoal:=2164260875) (m60:=0xfffff) (guard:=0) (binit:=0) (K:=4) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_513 : SubRefute 187432971 3 :=
  prove_node (M:=187432971) (target:=168296448) (ngoal:=19136523) (m60:=0x3ffff) (guard:=0) (binit:=0) (K:=3) (lanes:=[]) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_514 : SubRefute 11998593035 6 :=
  prove_node (M:=11998593035) (target:=9831972864) (ngoal:=2166620171) (m60:=0x7ffffffff) (guard:=133152) (binit:=141408) (K:=6) (lanes:=[(11998593024,6),(11995709451,5),(187432971,4)]) (ball_cons sub_60 (ball_cons sub_512 (ball_cons sub_513 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_515 : SubRefute 46903590955 7 :=
  prove_node (M:=46903590955) (target:=10377232384) (ngoal:=36526358571) (m60:=0x7fffffffffffffff) (guard:=133152) (binit:=133152) (K:=7) (lanes:=[(46903590912,7),(44722028585,7),(11998593035,7)]) (ball_cons sub_92 (ball_cons sub_511 (ball_cons sub_514 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_516 : SubRefute 51266718703 9 :=
  prove_node (M:=51266718703) (target:=10444343680) (ngoal:=40822375023) (m60:=0x3ffffffffffffffffffffffffffffffffffffff) (guard:=133152) (binit:=137248) (K:=9) (lanes:=[(51266718656,9),(49085156205,9),(46903590955,8)]) (ball_cons sub_164 (ball_cons sub_509 (ball_cons sub_515 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_517 : SubRefute 51266911215 10 :=
  prove_node (M:=51266911215) (target:=10444380544) (ngoal:=40822530671) (m60:=0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=10) (lanes:=[(51266911168,10),(51266718703,10)]) (ball_cons sub_508 (ball_cons sub_516 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_518 : SubRefute 1073741760 10 :=
  prove_node (M:=1073741760) (target:=784963968) (ngoal:=288777792) (m60:=0x7fffffffffffffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=10) (lanes:=[(1056698240,10),(1039654720,10)]) (ball_cons sub_497 (ball_cons sub_286 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_519 : SubRefute 1073741823 10 :=
  prove_node (M:=1073741823) (target:=784963968) (ngoal:=288777855) (m60:=0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=10) (lanes:=[(1073741760,11)]) (ball_cons sub_518 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_520 : SubRefute 64356093632 8 :=
  prove_node (M:=64356093632) (target:=10381428864) (ngoal:=53974664768) (m60:=0xfffffffffffffffffffffffff) (guard:=32) (binit:=31) (K:=8) (lanes:=[(62174531136,9)]) (ball_cons sub_108 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_521 : SubRefute 62174527545 7 :=
  prove_node (M:=62174527545) (target:=10347347968) (ngoal:=51827179577) (m60:=0xfffffffffffffff) (guard:=32) (binit:=31) (K:=7) (lanes:=[(62174527488,8)]) (ball_cons sub_9 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_522 : SubRefute 64356089915 8 :=
  prove_node (M:=64356089915) (target:=10381426688) (ngoal:=53974663227) (m60:=0xffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=8) (lanes:=[(62174527545,8),(46903590955,8)]) (ball_cons sub_521 (ball_cons sub_515 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_523 : SubRefute 64356093691 9 :=
  prove_node (M:=64356093691) (target:=10381428864) (ngoal:=53974664827) (m60:=0x3fffffffffffffffffffffffffffffffffffff) (guard:=2080) (binit:=2080) (K:=9) (lanes:=[(64356093632,9),(64356089915,9)]) (ball_cons sub_520 (ball_cons sub_522 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma main_refute : SubRefute CELL_FULL 12 :=
  prove_node (M:=68719476735) (target:=10448640384) (ngoal:=58270836351) (m60:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard:=37479099070394009632) (binit:=39803242420950665248) (K:=12) (lanes:=[(68719476672,12),(66537906045,12),(33814345695,12),(68719472703,11),(68702961663,11),(67662512127,11),(67628691390,11),(59993193975,11),(51266911215,11),(1073741823,11),(64356093691,10)]) (ball_cons sub_181 (ball_cons sub_311 (ball_cons sub_436 (ball_cons sub_437 (ball_cons sub_486 (ball_cons sub_494 (ball_cons sub_499 (ball_cons sub_507 (ball_cons sub_517 (ball_cons sub_519 (ball_cons sub_523 ball_nil))))))))))) (by decide +kernel)

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 12)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (10448640384 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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

section Wit
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.or, [2, 7]⟩,
      ⟨GateOp.or, [12, 11]⟩,
      ⟨GateOp.or, [13, 5]⟩,
      ⟨GateOp.and, [14, 6]⟩,
      ⟨GateOp.or, [15, 3]⟩,
      ⟨GateOp.or, [16, 9]⟩,
      ⟨GateOp.or, [4, 10]⟩,
      ⟨GateOp.or, [18, 14]⟩,
      ⟨GateOp.and, [19, 17]⟩,
      ⟨GateOp.or, [18, 1]⟩,
      ⟨GateOp.or, [13, 8]⟩,
      ⟨GateOp.and, [22, 21]⟩,
      ⟨GateOp.or, [23, 20]⟩], 24⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide

lemma oneNot : PEqualNP.NotBracket.notCount wit ≤ 1 := by decide

end Wit
end PEqualNP.Outside.V_meta_125385__k13_aux

namespace PEqualNP.Outside.V_meta_125385__k13.Exact
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def circuit : Circuit := ⟨[⟨.or, [2, 7]⟩,⟨.or, [12, 11]⟩,⟨.or, [13, 5]⟩,⟨.and, [14, 6]⟩,⟨.or, [15, 3]⟩,⟨.or, [16, 9]⟩,⟨.or, [4, 10]⟩,⟨.or, [18, 14]⟩,⟨.and, [19, 17]⟩,⟨.or, [18, 1]⟩,⟨.or, [13, 8]⟩,⟨.and, [22, 21]⟩,⟨.or, [23, 20]⟩], 24⟩

theorem arbitraryNotLower (C : Circuit) (hf : FanInTwo C) (hr : Represents (fun (i j : Fin 6) => Nat.testBit 10448640384 (6 * i.val + j.val)) C) : 13 ≤ C.size := by
  by_contra! small
  exact PEqualNP.Outside.V_meta_125385__k13_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr

theorem basis : FanInTwo circuit := by simp [circuit,FanInTwo]
set_option maxRecDepth 32000 in
theorem reads : NestedCover.ReadsBack 12 circuit := by unfold NestedCover.ReadsBack; decide +kernel
theorem size : circuit.size ≤ 13 := by decide +kernel
set_option maxRecDepth 32000 in
theorem computes : Represents (fun (i j : Fin 6) => Nat.testBit 10448640384 (6 * i.val + j.val)) circuit := by unfold Represents; decide +kernel

theorem exactWithBudget (b : Nat) (enough : 0 ≤ b) :
    (∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 12 C ∧
      PEqualNP.NotBracket.notCount C ≤ b ∧ C.size ≤ 13 ∧ Represents (fun (i j : Fin 6) => Nat.testBit 10448640384 (6 * i.val + j.val)) C) ∧
    (∀ C : Circuit, FanInTwo C → NestedCover.ReadsBack 12 C →
      PEqualNP.NotBracket.notCount C ≤ b → Represents (fun (i j : Fin 6) => Nat.testBit 10448640384 (6 * i.val + j.val)) C → 13 ≤ C.size) := by
  have neg : PEqualNP.NotBracket.notCount circuit = 0 := by decide +kernel
  exact ⟨⟨circuit,basis,reads,neg.le.trans enough,size,computes⟩,fun C hf _ _ hr => arbitraryNotLower C hf hr⟩
end PEqualNP.Outside.V_meta_125385__k13.Exact

open PEqualNP.Outside.V_meta_125385__k13.Exact in
theorem PEqualNP.Outside.V_meta_125385__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 10448640384 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 10448640384 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  exact ⟨⟨circuit,basis,reads,size,computes⟩, fun C hf _ hr => arbitraryNotLower C hf hr⟩
