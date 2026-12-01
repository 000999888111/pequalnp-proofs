import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124003__k12_aux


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
def TARGET_FULL : ℕ := 23776783

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 5 × Fin 5) := [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4),(3,0),(3,1),(3,2),(3,3),(3,4),(4,0),(4,1),(4,2),(4,3),(4,4)]
def oneRow (p : Fin 5 × Fin 5) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]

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
lemma hGOAL_eq : enc (allCells.map (fun p => (23776783 : ℕ).testBit (5 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

def inpw_0 : List W := [⟨29,0x1ff,0x1249,0x1b6,0x13b6,0,0,0⟩,⟨29696,0x7e00,0x6db6,0x1200,0x13b6,0,0,0⟩,⟨1025,0xe07,0x0,0xe07,0xe07,0,0,0⟩,⟨4100,0x38,0x2492,0x28,0x24aa,0,0,0⟩,⟨8200,0x1c0,0x4924,0xc0,0x48e4,0,0,0⟩,⟨16400,0x7000,0x1249,0x6000,0x6249,0,0,0⟩]
abbrev fn_0 (k : ℕ) (s : St) : Bool := !noptF 29725 17421 12304 0x7fff 0 k s.ls s.pz s.ws
abbrev rs_0 : List St := (inpw_0.sublists.filter (okRoot 0x7fff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_0 : checkNode 29725 17421 12304 0x7fff 0 0 4 [] inpw_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_0 : (rs_0).all (fn_0 4) = true := by decide +kernel
lemma sub_0 : SubRefute 29725 4 :=
  prove_submat chk_0 (ball_nil) ok_0
def inpw_1 : List W := [⟨30,0x1ff,0x1249,0x1b6,0x13b6,0,0,0⟩,⟨30720,0x7e00,0x6db6,0x1200,0x13b6,0,0,0⟩,⟨2050,0xe07,0x0,0xe07,0xe07,0,0,0⟩,⟨4100,0x38,0x2492,0x28,0x24aa,0,0,0⟩,⟨8200,0x1c0,0x4924,0xc0,0x48e4,0,0,0⟩,⟨16400,0x7000,0x1249,0x6000,0x6249,0,0,0⟩]
abbrev fn_1 (k : ℕ) (s : St) : Bool := !noptF 30750 18446 12304 0x7fff 0 k s.ls s.pz s.ws
abbrev rs_1 : List St := (inpw_1.sublists.filter (okRoot 0x7fff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_1 : checkNode 30750 18446 12304 0x7fff 0 0 4 [] inpw_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_1 : (rs_1).all (fn_1 4) = true := by decide +kernel
lemma sub_1 : SubRefute 30750 4 :=
  prove_submat chk_1 (ball_nil) ok_1
def inpw_2 : List W := [⟨18,0x7,0x1249,0x6,0x124e,0,0,0⟩,⟨576,0x38,0x2492,0x28,0x24aa,0,0,0⟩,⟨18432,0xfc0,0x0,0xfc0,0xfc0,0,0,0⟩,⟨589824,0x7000,0x4924,0x3000,0x3924,0,0,0⟩,⟨67650,0x1c7,0x6db6,0x41,0x6c71,0,0,0⟩,⟨541200,0x7e38,0x1249,0x6c30,0x6c71,0,0,0⟩]
abbrev fn_2 (k : ℕ) (s : St) : Bool := !noptF 608850 543234 65616 0x7fff 0 k s.ls s.pz s.ws
abbrev rs_2 : List St := (inpw_2.sublists.filter (okRoot 0x7fff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_2 : checkNode 608850 543234 65616 0x7fff 0 0 4 [] inpw_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_2 : (rs_2).all (fn_2 4) = true := by decide +kernel
lemma sub_2 : SubRefute 608850 4 :=
  prove_submat chk_2 (ball_nil) ok_2
def inpw_3 : List W := [⟨20,0x7,0x1249,0x6,0x124e,0,0,0⟩,⟨640,0x38,0x2492,0x28,0x24aa,0,0,0⟩,⟨20480,0x1c0,0x4924,0xc0,0x48e4,0,0,0⟩,⟨655360,0x7e00,0x0,0x7e00,0x7e00,0,0,0⟩,⟨135300,0xe07,0x6db6,0x201,0x63b1,0,0,0⟩,⟨541200,0x71f8,0x1249,0x61b0,0x63b1,0,0,0⟩]
abbrev fn_3 (k : ℕ) (s : St) : Bool := !noptF 676500 672260 4240 0x7fff 0 k s.ls s.pz s.ws
abbrev rs_3 : List St := (inpw_3.sublists.filter (okRoot 0x7fff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_3 : checkNode 676500 672260 4240 0x7fff 0 0 4 [] inpw_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_3 : (rs_3).all (fn_3 4) = true := by decide +kernel
lemma sub_3 : SubRefute 676500 4 :=
  prove_submat chk_3 (ball_nil) ok_3
def inpw_4 : List W := [⟨27,0x1ff,0x1249,0x1b6,0x13b6,0,0,0⟩,⟨884736,0x7e00,0x6db6,0x1200,0x13b6,0,0,0⟩,⟨32769,0xe07,0x0,0xe07,0xe07,0,0,0⟩,⟨65538,0x38,0x2492,0x28,0x24aa,0,0,0⟩,⟨262152,0x1c0,0x4924,0xc0,0x48e4,0,0,0⟩,⟨524304,0x7000,0x1249,0x6000,0x6249,0,0,0⟩]
abbrev fn_4 (k : ℕ) (s : St) : Bool := !noptF 884763 557067 327696 0x7fff 0 k s.ls s.pz s.ws
abbrev rs_4 : List St := (inpw_4.sublists.filter (okRoot 0x7fff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_4 : checkNode 884763 557067 327696 0x7fff 0 0 4 [] inpw_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_4 : (rs_4).all (fn_4 4) = true := by decide +kernel
lemma sub_4 : SubRefute 884763 4 :=
  prove_submat chk_4 (ball_nil) ok_4
def inpw_5 : List W := [⟨30,0x1ff,0x1249,0x1b6,0x13b6,0,0,0⟩,⟨983040,0x7e00,0x6db6,0x1200,0x13b6,0,0,0⟩,⟨65538,0x7,0x2492,0x5,0x2495,0,0,0⟩,⟨131076,0xe38,0x0,0xe38,0xe38,0,0,0⟩,⟨262152,0x1c0,0x4924,0xc0,0x48e4,0,0,0⟩,⟨524304,0x7000,0x1249,0x6000,0x6249,0,0,0⟩]
abbrev fn_5 (k : ℕ) (s : St) : Bool := !noptF 983070 655374 327696 0x7fff 0 k s.ls s.pz s.ws
abbrev rs_5 : List St := (inpw_5.sublists.filter (okRoot 0x7fff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_5 : checkNode 983070 655374 327696 0x7fff 0 0 4 [] inpw_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_5 : (rs_5).all (fn_5 4) = true := by decide +kernel
lemma sub_5 : SubRefute 983070 4 :=
  prove_submat chk_5 (ball_nil) ok_5
def inpw_6 : List W := [⟨17,0x7,0x1249,0x6,0x124e,0,0,0⟩,⟨544,0x38,0x2492,0x28,0x24aa,0,0,0⟩,⟨17408,0xfc0,0x0,0xfc0,0xfc0,0,0,0⟩,⟨17825792,0x7000,0x4924,0x3000,0x3924,0,0,0⟩,⟨1049633,0x1c7,0x6db6,0x41,0x6c71,0,0,0⟩,⟨16794128,0x7e38,0x1249,0x6c30,0x6c71,0,0,0⟩]
abbrev fn_6 (k : ℕ) (s : St) : Bool := !noptF 17843761 16795137 1048624 0x7fff 0 k s.ls s.pz s.ws
abbrev rs_6 : List St := (inpw_6.sublists.filter (okRoot 0x7fff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_6 : checkNode 17843761 16795137 1048624 0x7fff 0 0 4 [] inpw_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_6 : (rs_6).all (fn_6 4) = true := by decide +kernel
lemma sub_6 : SubRefute 17843761 4 :=
  prove_submat chk_6 (ball_nil) ok_6
def inpw_7 : List W := [⟨17,0x7,0x1249,0x6,0x124e,0,0,0⟩,⟨544,0x38,0x2492,0x28,0x24aa,0,0,0⟩,⟨557056,0xfc0,0x0,0xfc0,0xfc0,0,0,0⟩,⟨17825792,0x7000,0x4924,0x3000,0x3924,0,0,0⟩,⟨1081377,0x1c7,0x6db6,0x41,0x6c71,0,0,0⟩,⟨17302032,0x7e38,0x1249,0x6c30,0x6c71,0,0,0⟩]
abbrev fn_7 (k : ℕ) (s : St) : Bool := !noptF 18383409 17334785 1048624 0x7fff 0 k s.ls s.pz s.ws
abbrev rs_7 : List St := (inpw_7.sublists.filter (okRoot 0x7fff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_7 : checkNode 18383409 17334785 1048624 0x7fff 0 0 4 [] inpw_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_7 : (rs_7).all (fn_7 4) = true := by decide +kernel
lemma sub_7 : SubRefute 18383409 4 :=
  prove_submat chk_7 (ball_nil) ok_7
def inpw_8 : List W := [⟨18,0x7,0x1249,0x6,0x124e,0,0,0⟩,⟨576,0x38,0x2492,0x28,0x24aa,0,0,0⟩,⟨589824,0x1c0,0x4924,0xc0,0x48e4,0,0,0⟩,⟨18874368,0x7e00,0x0,0x7e00,0x7e00,0,0,0⟩,⟨2162754,0xe07,0x6db6,0x201,0x63b1,0,0,0⟩,⟨17302032,0x71f8,0x1249,0x61b0,0x63b1,0,0,0⟩]
abbrev fn_8 (k : ℕ) (s : St) : Bool := !noptF 19464786 19399170 65616 0x7fff 0 k s.ls s.pz s.ws
abbrev rs_8 : List St := (inpw_8.sublists.filter (okRoot 0x7fff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_8 : checkNode 19464786 19399170 65616 0x7fff 0 0 4 [] inpw_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_8 : (rs_8).all (fn_8 4) = true := by decide +kernel
lemma sub_8 : SubRefute 19464786 4 :=
  prove_submat chk_8 (ball_nil) ok_8
def inpw_9 : List W := [⟨20,0x7,0x1249,0x6,0x124e,0,0,0⟩,⟨640,0x38,0x2492,0x28,0x24aa,0,0,0⟩,⟨20480,0x1c0,0x4924,0xc0,0x48e4,0,0,0⟩,⟨20971520,0x7e00,0x0,0x7e00,0x7e00,0,0,0⟩,⟨4198532,0xe07,0x6db6,0x201,0x63b1,0,0,0⟩,⟨16794128,0x71f8,0x1249,0x61b0,0x63b1,0,0,0⟩]
abbrev fn_9 (k : ℕ) (s : St) : Bool := !noptF 20992660 20988420 4240 0x7fff 0 k s.ls s.pz s.ws
abbrev rs_9 : List St := (inpw_9.sublists.filter (okRoot 0x7fff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_9 : checkNode 20992660 20988420 4240 0x7fff 0 0 4 [] inpw_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_9 : (rs_9).all (fn_9 4) = true := by decide +kernel
lemma sub_9 : SubRefute 20992660 4 :=
  prove_submat chk_9 (ball_nil) ok_9
def inpw_10 : List W := [⟨27,0x1ff,0x1249,0x1b6,0x13b6,0,0,0⟩,⟨28311552,0x7e00,0x6db6,0x1200,0x13b6,0,0,0⟩,⟨1048577,0x7,0x2492,0x5,0x2495,0,0,0⟩,⟨2097154,0xe38,0x0,0xe38,0xe38,0,0,0⟩,⟨8388616,0x1c0,0x4924,0xc0,0x48e4,0,0,0⟩,⟨16777232,0x7000,0x1249,0x6000,0x6249,0,0,0⟩]
abbrev fn_10 (k : ℕ) (s : St) : Bool := !noptF 28311579 18874379 9437200 0x7fff 0 k s.ls s.pz s.ws
abbrev rs_10 : List St := (inpw_10.sublists.filter (okRoot 0x7fff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_10 : checkNode 28311579 18874379 9437200 0x7fff 0 0 4 [] inpw_10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_10 : (rs_10).all (fn_10 4) = true := by decide +kernel
lemma sub_10 : SubRefute 28311579 4 :=
  prove_submat chk_10 (ball_nil) ok_10
def inpw_11 : List W := [⟨29,0x1ff,0x1249,0x1b6,0x13b6,0,0,0⟩,⟨30408704,0x7e00,0x6db6,0x1200,0x13b6,0,0,0⟩,⟨1048577,0x7,0x2492,0x5,0x2495,0,0,0⟩,⟨4194308,0xe38,0x0,0xe38,0xe38,0,0,0⟩,⟨8388616,0x1c0,0x4924,0xc0,0x48e4,0,0,0⟩,⟨16777232,0x7000,0x1249,0x6000,0x6249,0,0,0⟩]
abbrev fn_11 (k : ℕ) (s : St) : Bool := !noptF 30408733 20971533 9437200 0x7fff 0 k s.ls s.pz s.ws
abbrev rs_11 : List St := (inpw_11.sublists.filter (okRoot 0x7fff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_11 : checkNode 30408733 20971533 9437200 0x7fff 0 0 4 [] inpw_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_11 : (rs_11).all (fn_11 4) = true := by decide +kernel
lemma sub_11 : SubRefute 30408733 4 :=
  prove_submat chk_11 (ball_nil) ok_11
def inpw_12 : List W := [⟨19,0x3f,0x9249,0x36,0x9276,0,0,0⟩,⟨608,0x1c0,0x36db6,0x40,0x36c76,0,0,0⟩,⟨19456,0x3fe00,0x0,0x3fe00,0x3fe00,0,0,0⟩,⟨1057,0xe07,0x12492,0xa05,0x12a95,0,0,0⟩,⟨2114,0x7038,0x24924,0x3018,0x2391c,0,0,0⟩,⟨16912,0x381c0,0x9249,0x30180,0x31389,0,0,0⟩]
abbrev fn_12 (k : ℕ) (s : St) : Bool := !noptF 20083 19971 112 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_12 : List St := (inpw_12.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_12 : checkNode 20083 19971 112 0x3ffff 0 0 4 [] inpw_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_12 : (rs_12).all (fn_12 4) = true := by decide +kernel
lemma sub_12 : SubRefute 20083 4 :=
  prove_submat chk_12 (ball_nil) ok_12
def inpw_13 : List W := [⟨21,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨672,0xf00,0x66666,0x900,0x66966,0,0,0⟩,⟨21504,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨1057,0xf00f,0x22222,0xd00d,0x2d22d,0,0,0⟩,⟨4228,0xf0,0xccccc,0x30,0xccc3c,0,0,0⟩,⟨16912,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩]
abbrev fn_13 (k : ℕ) (s : St) : Bool := !noptF 22197 17925 4272 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_13 : List St := (inpw_13.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_13 : checkNode 22197 17925 4272 0xfffff 0 0 5 [] inpw_13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_13 : (rs_13).all (fn_13 5) = true := by decide +kernel
lemma sub_13 : SubRefute 22197 5 :=
  prove_submat chk_13 (ball_nil) ok_13
def inpw_14 : List W := [⟨22,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨704,0xf00,0x66666,0x900,0x66966,0,0,0⟩,⟨22528,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨2114,0xf00f,0x22222,0xd00d,0x2d22d,0,0,0⟩,⟨4228,0xf0,0xccccc,0x30,0xccc3c,0,0,0⟩,⟨16912,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩]
abbrev fn_14 (k : ℕ) (s : St) : Bool := !noptF 23254 18950 4304 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_14 : List St := (inpw_14.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_14 : checkNode 23254 18950 4304 0xfffff 0 0 5 [] inpw_14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_14 : (rs_14).all (fn_14 5) = true := by decide +kernel
lemma sub_14 : SubRefute 23254 5 :=
  prove_submat chk_14 (ball_nil) ok_14
def inpw_15 : List W := [⟨25,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨800,0xf00,0x66666,0x900,0x66966,0,0,0⟩,⟨25600,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨1057,0xf00f,0x22222,0xd00d,0x2d22d,0,0,0⟩,⟨8456,0xf0,0xccccc,0x30,0xccc3c,0,0,0⟩,⟨16912,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩]
abbrev fn_15 (k : ℕ) (s : St) : Bool := !noptF 26425 17929 8496 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_15 : List St := (inpw_15.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_15 : checkNode 26425 17929 8496 0xfffff 0 0 5 [] inpw_15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_15 : (rs_15).all (fn_15 5) = true := by decide +kernel
lemma sub_15 : SubRefute 26425 5 :=
  prove_submat chk_15 (ball_nil) ok_15
def inpw_16 : List W := [⟨26,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨832,0xf00,0x66666,0x900,0x66966,0,0,0⟩,⟨26624,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨2114,0xf00f,0x22222,0xd00d,0x2d22d,0,0,0⟩,⟨8456,0xf0,0xccccc,0x30,0xccc3c,0,0,0⟩,⟨16912,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩]
abbrev fn_16 (k : ℕ) (s : St) : Bool := !noptF 27482 18954 8528 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_16 : List St := (inpw_16.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_16 : checkNode 27482 18954 8528 0xfffff 0 0 5 [] inpw_16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_16 : (rs_16).all (fn_16 5) = true := by decide +kernel
lemma sub_16 : SubRefute 27482 5 :=
  prove_submat chk_16 (ball_nil) ok_16
def inpw_17 : List W := [⟨224,0x0,0x39ce7,0x0,0x39ce7,0,0,0⟩,⟨7168,0x3ff,0x42108,0x2f7,0x422f7,0,0,0⟩,⟨229376,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨33824,0x7c1f,0x8421,0x781e,0xf83e,0,0,0⟩,⟨67648,0x3e0,0x94a52,0x1a0,0x949b2,0,0,0⟩,⟨135296,0xf8000,0x6318c,0x98000,0x9b18c,0,0,0⟩]
abbrev fn_17 (k : ℕ) (s : St) : Bool := !noptF 236768 166912 69856 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_17 : List St := (inpw_17.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_17 : checkNode 236768 166912 69856 0xfffff 0 0 4 [] inpw_17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_17 : (rs_17).all (fn_17 4) = true := by decide +kernel
lemma sub_17 : SubRefute 236768 4 :=
  prove_submat chk_17 (ball_nil) ok_17
def inpw_18 : List W := [⟨19,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨608,0xf00,0x66666,0x900,0x66966,0,0,0⟩,⟨622592,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨32801,0xf00f,0x22222,0xd00d,0x2d22d,0,0,0⟩,⟨65602,0xf0,0xccccc,0x30,0xccc3c,0,0,0⟩,⟨524816,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩]
abbrev fn_18 (k : ℕ) (s : St) : Bool := !noptF 623219 557571 65648 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_18 : List St := (inpw_18.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_18 : checkNode 623219 557571 65648 0xfffff 0 0 5 [] inpw_18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_18 : (rs_18).all (fn_18 5) = true := by decide +kernel
lemma sub_18 : SubRefute 623219 5 :=
  prove_submat chk_18 (ball_nil) ok_18
def inpw_19 : List W := [⟨21,0x3f,0x9249,0x36,0x9276,0,0,0⟩,⟨672,0x1c0,0x36db6,0x40,0x36c76,0,0,0⟩,⟨688128,0x3fe00,0x0,0x3fe00,0x3fe00,0,0,0⟩,⟨32801,0xe07,0x12492,0xa05,0x12a95,0,0,0⟩,⟨131204,0x7038,0x24924,0x3018,0x2391c,0,0,0⟩,⟨524816,0x381c0,0x9249,0x30180,0x31389,0,0,0⟩]
abbrev fn_19 (k : ℕ) (s : St) : Bool := !noptF 688821 688645 176 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_19 : List St := (inpw_19.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_19 : checkNode 688821 688645 176 0x3ffff 0 0 4 [] inpw_19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_19 : (rs_19).all (fn_19 4) = true := by decide +kernel
lemma sub_19 : SubRefute 688821 4 :=
  prove_submat chk_19 (ball_nil) ok_19
def inpw_20 : List W := [⟨22,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨704,0xf00,0x66666,0x900,0x66966,0,0,0⟩,⟨720896,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨65602,0xf,0xaaaaa,0x5,0xaaaa5,0,0,0⟩,⟨131204,0xf0f0,0x44444,0xb0b0,0x4b4b4,0,0,0⟩,⟨524816,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩]
abbrev fn_20 (k : ℕ) (s : St) : Bool := !noptF 721622 655878 65744 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_20 : List St := (inpw_20.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_20 : checkNode 721622 655878 65744 0xfffff 0 0 5 [] inpw_20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_20 : (rs_20).all (fn_20 5) = true := by decide +kernel
lemma sub_20 : SubRefute 721622 5 :=
  prove_submat chk_20 (ball_nil) ok_20
def inpw_21 : List W := [⟨22,0x3f,0x9249,0x36,0x9276,0,0,0⟩,⟨22528,0xfc0,0x12492,0xb40,0x12b52,0,0,0⟩,⟨720896,0x3f000,0x24924,0x1b000,0x1b924,0,0,0⟩,⟨67586,0x1c7,0x24924,0xc3,0x248e3,0,0,0⟩,⟨135172,0x7038,0x12492,0x5028,0x154aa,0,0,0⟩,⟨540688,0x38e00,0x9249,0x30c00,0x31c49,0,0,0⟩]
abbrev fn_21 (k : ℕ) (s : St) : Bool := !noptF 743446 673798 69648 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_21 : List St := (inpw_21.sublists.filter (okRoot 0x3ffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_21 : checkNode 743446 673798 69648 0x3ffff 0 0 5 [] inpw_21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_21 : (rs_21).all (fn_21 5) = true := by decide +kernel
lemma sub_21 : SubRefute 743446 5 :=
  prove_submat chk_21 (ball_nil) ok_21
def inpw_22 : List W := [⟨25,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨800,0xf00,0x66666,0x900,0x66966,0,0,0⟩,⟨819200,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨32801,0xf00f,0x22222,0xd00d,0x2d22d,0,0,0⟩,⟨262408,0xf0,0xccccc,0x30,0xccc3c,0,0,0⟩,⟨524816,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩]
abbrev fn_22 (k : ℕ) (s : St) : Bool := !noptF 820025 557577 262448 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_22 : List St := (inpw_22.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_22 : checkNode 820025 557577 262448 0xfffff 0 0 5 [] inpw_22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_22 : (rs_22).all (fn_22 5) = true := by decide +kernel
lemma sub_22 : SubRefute 820025 5 :=
  prove_submat chk_22 (ball_nil) ok_22
def inpw_23 : List W := [⟨25,0x3f,0x9249,0x36,0x9276,0,0,0⟩,⟨25600,0xfc0,0x12492,0xb40,0x12b52,0,0,0⟩,⟨819200,0x3f000,0x24924,0x1b000,0x1b924,0,0,0⟩,⟨33793,0x71c7,0x0,0x71c7,0x71c7,0,0,0⟩,⟨270344,0x38,0x36db6,0x8,0x36d8e,0,0,0⟩,⟨540688,0x38e00,0x9249,0x30c00,0x31c49,0,0,0⟩]
abbrev fn_23 (k : ℕ) (s : St) : Bool := !noptF 844825 574473 270352 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_23 : List St := (inpw_23.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_23 : checkNode 844825 574473 270352 0x3ffff 0 0 4 [] inpw_23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_23 : (rs_23).all (fn_23 4) = true := by decide +kernel
lemma sub_23 : SubRefute 844825 4 :=
  prove_submat chk_23 (ball_nil) ok_23
def inpw_24 : List W := [⟨26,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨26624,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨851968,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨67586,0xf0f,0x44444,0xb0b,0x44b4b,0,0,0⟩,⟨270344,0xf0,0xaaaaa,0x50,0xaaa5a,0,0,0⟩,⟨540688,0xff000,0x11111,0xee000,0xee111,0,0,0⟩]
abbrev fn_24 (k : ℕ) (s : St) : Bool := !noptF 878618 542730 335888 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_24 : List St := (inpw_24.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_24 : checkNode 878618 542730 335888 0xfffff 0 0 5 [] inpw_24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_24 : (rs_24).all (fn_24 5) = true := by decide +kernel
lemma sub_24 : SubRefute 878618 5 :=
  prove_submat chk_24 (ball_nil) ok_24
def inpw_25 : List W := [⟨28,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨896,0xf00,0x66666,0x900,0x66966,0,0,0⟩,⟨917504,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨131204,0xf00f,0x22222,0xd00d,0x2d22d,0,0,0⟩,⟨262408,0xf0,0xccccc,0x30,0xccc3c,0,0,0⟩,⟨524816,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩]
abbrev fn_25 (k : ℕ) (s : St) : Bool := !noptF 918428 655884 262544 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_25 : List St := (inpw_25.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_25 : checkNode 918428 655884 262544 0xfffff 0 0 5 [] inpw_25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_25 : (rs_25).all (fn_25 5) = true := by decide +kernel
lemma sub_25 : SubRefute 918428 5 :=
  prove_submat chk_25 (ball_nil) ok_25
def inpw_26 : List W := [⟨28,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨28672,0xf00,0x66666,0x900,0x66966,0,0,0⟩,⟨917504,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨135172,0xf00f,0x22222,0xd00d,0x2d22d,0,0,0⟩,⟨270344,0xf0,0xccccc,0x30,0xccc3c,0,0,0⟩,⟨540688,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩]
abbrev fn_26 (k : ℕ) (s : St) : Bool := !noptF 946204 671756 274448 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_26 : List St := (inpw_26.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_26 : checkNode 946204 671756 274448 0xfffff 0 0 5 [] inpw_26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_26 : (rs_26).all (fn_26 5) = true := by decide +kernel
lemma sub_26 : SubRefute 946204 5 :=
  prove_submat chk_26 (ball_nil) ok_26
def inpw_27 : List W := [⟨224,0x0,0x39ce7,0x0,0x39ce7,0,0,0⟩,⟨7168,0x3ff,0x42108,0x2f7,0x422f7,0,0,0⟩,⟨7340032,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨1049632,0x1f,0x8c631,0xe,0x8c62e,0,0,0⟩,⟨2099264,0x7fe0,0x10842,0x77a0,0x177a2,0,0,0⟩,⟨4198528,0xf8000,0x6318c,0x98000,0x9b18c,0,0,0⟩]
abbrev fn_27 (k : ℕ) (s : St) : Bool := !noptF 7347424 6294528 1052896 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_27 : List St := (inpw_27.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_27 : checkNode 7347424 6294528 1052896 0xfffff 0 0 4 [] inpw_27 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_27 : (rs_27).all (fn_27 4) = true := by decide +kernel
lemma sub_27 : SubRefute 7347424 4 :=
  prove_submat chk_27 (ball_nil) ok_27
def inpw_28 : List W := [⟨224,0x0,0x39ce7,0x0,0x39ce7,0,0,0⟩,⟨229376,0x3ff,0x42108,0x2f7,0x422f7,0,0,0⟩,⟨7340032,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨1081376,0x1f,0x8c631,0xe,0x8c62e,0,0,0⟩,⟨2162752,0x7c00,0x5294a,0x5400,0x5554a,0,0,0⟩,⟨4325504,0xf83e0,0x21084,0xd8360,0xd9364,0,0,0⟩]
abbrev fn_28 (k : ℕ) (s : St) : Bool := !noptF 7569632 6455296 1114336 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_28 : List St := (inpw_28.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_28 : checkNode 7569632 6455296 1114336 0xfffff 0 0 4 [] inpw_28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_28 : (rs_28).all (fn_28 4) = true := by decide +kernel
lemma sub_28 : SubRefute 7569632 4 :=
  prove_submat chk_28 (ball_nil) ok_28
def inpw_29 : List W := [⟨7168,0x3f,0x9249,0x36,0x9276,0,0,0⟩,⟨229376,0xfc0,0x12492,0xb40,0x12b52,0,0,0⟩,⟨7340032,0x3f000,0x24924,0x1b000,0x1b924,0,0,0⟩,⟨1082368,0x1c7,0x24924,0xc3,0x248e3,0,0,0⟩,⟨2164736,0x7038,0x12492,0x5028,0x154aa,0,0,0⟩,⟨4329472,0x38e00,0x9249,0x30c00,0x31c49,0,0,0⟩]
abbrev fn_29 (k : ℕ) (s : St) : Bool := !noptF 7576576 6458368 1118208 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_29 : List St := (inpw_29.sublists.filter (okRoot 0x3ffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_29 : checkNode 7576576 6458368 1118208 0x3ffff 0 0 5 [] inpw_29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29 : (rs_29).all (fn_29 5) = true := by decide +kernel
lemma sub_29 : SubRefute 7576576 5 :=
  prove_submat chk_29 (ball_nil) ok_29
def inpw_30 : List W := [⟨11264,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨360448,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨11534336,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨1082368,0x7c1f,0x42108,0x5c17,0x45d17,0,0,0⟩,⟨2164736,0xf83e0,0x10842,0xe83a0,0xe8ba2,0,0,0⟩,⟨8658944,0x0,0xad6b5,0x0,0xad6b5,0,0,0⟩]
abbrev fn_30 (k : ℕ) (s : St) : Bool := !noptF 11906048 2132992 9773056 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_30 : List St := (inpw_30.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_30 : checkNode 11906048 2132992 9773056 0xfffff 0 0 4 [] inpw_30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_30 : (rs_30).all (fn_30 4) = true := by decide +kernel
lemma sub_30 : SubRefute 11906048 4 :=
  prove_submat chk_30 (ball_nil) ok_30
def inpw_31 : List W := [⟨13312,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨425984,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨13631488,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨1082368,0x3ff,0x42108,0x2f7,0x422f7,0,0,0⟩,⟨4329472,0xffc00,0x8421,0xf7800,0xf7821,0,0,0⟩,⟨8658944,0x0,0xb5ad6,0x0,0xb5ad6,0,0,0⟩]
abbrev fn_31 (k : ℕ) (s : St) : Bool := !noptF 14070784 4359168 9711616 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_31 : List St := (inpw_31.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_31 : checkNode 14070784 4359168 9711616 0xfffff 0 0 4 [] inpw_31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_31 : (rs_31).all (fn_31 4) = true := by decide +kernel
lemma sub_31 : SubRefute 14070784 4 :=
  prove_submat chk_31 (ball_nil) ok_31
def inpw_32 : List W := [⟨14336,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨458752,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨14680064,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨2164736,0x7c1f,0x21084,0x6c1b,0x26c9b,0,0,0⟩,⟨4329472,0xf83e0,0x8421,0xf03c0,0xf07c1,0,0,0⟩,⟨8658944,0x0,0xd6b5a,0x0,0xd6b5a,0,0,0⟩]
abbrev fn_32 (k : ℕ) (s : St) : Bool := !noptF 15153152 6424576 8728576 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_32 : List St := (inpw_32.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_32 : checkNode 15153152 6424576 8728576 0xfffff 0 0 4 [] inpw_32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_32 : (rs_32).all (fn_32 4) = true := by decide +kernel
lemma sub_32 : SubRefute 15153152 4 :=
  prove_submat chk_32 (ball_nil) ok_32
def inpw_33 : List W := [⟨19,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨608,0xf00,0x66666,0x900,0x66966,0,0,0⟩,⟨19922944,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨1048609,0xf,0xaaaaa,0x5,0xaaaa5,0,0,0⟩,⟨2097218,0xf0f0,0x44444,0xb0b0,0x4b4b4,0,0,0⟩,⟨16777744,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩]
abbrev fn_33 (k : ℕ) (s : St) : Bool := !noptF 19923571 18874883 1048688 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_33 : List St := (inpw_33.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_33 : checkNode 19923571 18874883 1048688 0xfffff 0 0 5 [] inpw_33 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_33 : (rs_33).all (fn_33 5) = true := by decide +kernel
lemma sub_33 : SubRefute 19923571 5 :=
  prove_submat chk_33 (ball_nil) ok_33
def inpw_34 : List W := [⟨19,0x3f,0x9249,0x36,0x9276,0,0,0⟩,⟨622592,0xfc0,0x12492,0xb40,0x12b52,0,0,0⟩,⟨19922944,0x3f000,0x24924,0x1b000,0x1b924,0,0,0⟩,⟨1081345,0x1c7,0x24924,0xc3,0x248e3,0,0,0⟩,⟨2162690,0x7038,0x12492,0x5028,0x154aa,0,0,0⟩,⟨17301520,0x38e00,0x9249,0x30c00,0x31c49,0,0,0⟩]
abbrev fn_34 (k : ℕ) (s : St) : Bool := !noptF 20545555 19431427 1114128 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_34 : List St := (inpw_34.sublists.filter (okRoot 0x3ffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_34 : checkNode 20545555 19431427 1114128 0x3ffff 0 0 5 [] inpw_34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_34 : (rs_34).all (fn_34 5) = true := by decide +kernel
lemma sub_34 : SubRefute 20545555 5 :=
  prove_submat chk_34 (ball_nil) ok_34
def inpw_35 : List W := [⟨21,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨672,0xf00,0x66666,0x900,0x66966,0,0,0⟩,⟨22020096,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨1048609,0xf,0xaaaaa,0x5,0xaaaa5,0,0,0⟩,⟨4194436,0xf0f0,0x44444,0xb0b0,0x4b4b4,0,0,0⟩,⟨16777744,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩]
abbrev fn_35 (k : ℕ) (s : St) : Bool := !noptF 22020789 20972037 1048752 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_35 : List St := (inpw_35.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_35 : checkNode 22020789 20972037 1048752 0xfffff 0 0 5 [] inpw_35 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_35 : (rs_35).all (fn_35 5) = true := by decide +kernel
lemma sub_35 : SubRefute 22020789 5 :=
  prove_submat chk_35 (ball_nil) ok_35
def inpw_36 : List W := [⟨21,0x3f,0x9249,0x36,0x9276,0,0,0⟩,⟨21504,0xfc0,0x12492,0xb40,0x12b52,0,0,0⟩,⟨22020096,0x3f000,0x24924,0x1b000,0x1b924,0,0,0⟩,⟨1049601,0x1c7,0x24924,0xc3,0x248e3,0,0,0⟩,⟨4198404,0x7038,0x12492,0x5028,0x154aa,0,0,0⟩,⟨16793616,0x38e00,0x9249,0x30c00,0x31c49,0,0,0⟩]
abbrev fn_36 (k : ℕ) (s : St) : Bool := !noptF 22041621 20988933 1052688 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_36 : List St := (inpw_36.sublists.filter (okRoot 0x3ffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_36 : checkNode 22041621 20988933 1052688 0x3ffff 0 0 5 [] inpw_36 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_36 : (rs_36).all (fn_36 5) = true := by decide +kernel
lemma sub_36 : SubRefute 22041621 5 :=
  prove_submat chk_36 (ball_nil) ok_36
def inpw_37 : List W := [⟨22,0x3f,0x9249,0x36,0x9276,0,0,0⟩,⟨704,0x1c0,0x36db6,0x40,0x36c76,0,0,0⟩,⟨23068672,0x3fe00,0x0,0x3fe00,0x3fe00,0,0,0⟩,⟨2097218,0xe07,0x12492,0xa05,0x12a95,0,0,0⟩,⟨4194436,0x7038,0x24924,0x3018,0x2391c,0,0,0⟩,⟨16777744,0x381c0,0x9249,0x30180,0x31389,0,0,0⟩]
abbrev fn_37 (k : ℕ) (s : St) : Bool := !noptF 23069398 23069190 208 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_37 : List St := (inpw_37.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_37 : checkNode 23069398 23069190 208 0x3ffff 0 0 4 [] inpw_37 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_37 : (rs_37).all (fn_37 4) = true := by decide +kernel
lemma sub_37 : SubRefute 23069398 4 :=
  prove_submat chk_37 (ball_nil) ok_37
def inpw_38 : List W := [⟨25,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨25600,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨26214400,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨1049601,0xf0f,0x44444,0xb0b,0x44b4b,0,0,0⟩,⟨8396808,0xf0,0xaaaaa,0x50,0xaaa5a,0,0,0⟩,⟨16793616,0xff000,0x11111,0xee000,0xee111,0,0,0⟩]
abbrev fn_38 (k : ℕ) (s : St) : Bool := !noptF 26240025 16794633 9445392 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_38 : List St := (inpw_38.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_38 : checkNode 26240025 16794633 9445392 0xfffff 0 0 5 [] inpw_38 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_38 : (rs_38).all (fn_38 5) = true := by decide +kernel
lemma sub_38 : SubRefute 26240025 5 :=
  prove_submat chk_38 (ball_nil) ok_38
def inpw_39 : List W := [⟨25,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨819200,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨26214400,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨1081345,0xf0f,0x44444,0xb0b,0x44b4b,0,0,0⟩,⟨8650760,0xf0,0xaaaaa,0x50,0xaaa5a,0,0,0⟩,⟨17301520,0xff000,0x11111,0xee000,0xee111,0,0,0⟩]
abbrev fn_39 (k : ℕ) (s : St) : Bool := !noptF 27033625 17334281 9699344 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_39 : List St := (inpw_39.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_39 : checkNode 27033625 17334281 9699344 0xfffff 0 0 5 [] inpw_39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_39 : (rs_39).all (fn_39 5) = true := by decide +kernel
lemma sub_39 : SubRefute 27033625 5 :=
  prove_submat chk_39 (ball_nil) ok_39
def inpw_40 : List W := [⟨26,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨832,0xf00,0x66666,0x900,0x66966,0,0,0⟩,⟨27262976,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨2097218,0xf00f,0x22222,0xd00d,0x2d22d,0,0,0⟩,⟨8388872,0xf0,0xccccc,0x30,0xccc3c,0,0,0⟩,⟨16777744,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩]
abbrev fn_40 (k : ℕ) (s : St) : Bool := !noptF 27263834 18874890 8388944 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_40 : List St := (inpw_40.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_40 : checkNode 27263834 18874890 8388944 0xfffff 0 0 5 [] inpw_40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_40 : (rs_40).all (fn_40 5) = true := by decide +kernel
lemma sub_40 : SubRefute 27263834 5 :=
  prove_submat chk_40 (ball_nil) ok_40
def inpw_41 : List W := [⟨26,0x3f,0x9249,0x36,0x9276,0,0,0⟩,⟨26624,0xfc0,0x12492,0xb40,0x12b52,0,0,0⟩,⟨27262976,0x3f000,0x24924,0x1b000,0x1b924,0,0,0⟩,⟨2099202,0x71c7,0x0,0x71c7,0x71c7,0,0,0⟩,⟨8396808,0x38,0x36db6,0x8,0x36d8e,0,0,0⟩,⟨16793616,0x38e00,0x9249,0x30c00,0x31c49,0,0,0⟩]
abbrev fn_41 (k : ℕ) (s : St) : Bool := !noptF 27289626 18892810 8396816 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_41 : List St := (inpw_41.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_41 : checkNode 27289626 18892810 8396816 0x3ffff 0 0 4 [] inpw_41 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_41 : (rs_41).all (fn_41 4) = true := by decide +kernel
lemma sub_41 : SubRefute 27289626 4 :=
  prove_submat chk_41 (ball_nil) ok_41
def inpw_42 : List W := [⟨26,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨851968,0xf00,0x66666,0x900,0x66966,0,0,0⟩,⟨27262976,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨2162690,0xf00f,0x22222,0xd00d,0x2d22d,0,0,0⟩,⟨8650760,0xf0,0xccccc,0x30,0xccc3c,0,0,0⟩,⟨17301520,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩]
abbrev fn_42 (k : ℕ) (s : St) : Bool := !noptF 28114970 19398666 8716304 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_42 : List St := (inpw_42.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_42 : checkNode 28114970 19398666 8716304 0xfffff 0 0 5 [] inpw_42 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_42 : (rs_42).all (fn_42 5) = true := by decide +kernel
lemma sub_42 : SubRefute 28114970 5 :=
  prove_submat chk_42 (ball_nil) ok_42
def inpw_43 : List W := [⟨28,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨896,0xf00,0x66666,0x900,0x66966,0,0,0⟩,⟨29360128,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨4194436,0xf00f,0x22222,0xd00d,0x2d22d,0,0,0⟩,⟨8388872,0xf0,0xccccc,0x30,0xccc3c,0,0,0⟩,⟨16777744,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩]
abbrev fn_43 (k : ℕ) (s : St) : Bool := !noptF 29361052 20972044 8389008 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_43 : List St := (inpw_43.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_43 : checkNode 29361052 20972044 8389008 0xfffff 0 0 5 [] inpw_43 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_43 : (rs_43).all (fn_43 5) = true := by decide +kernel
lemma sub_43 : SubRefute 29361052 5 :=
  prove_submat chk_43 (ball_nil) ok_43
def inpw_44 : List W := [⟨28,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨28672,0xf00,0x66666,0x900,0x66966,0,0,0⟩,⟨29360128,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨4198404,0xf00f,0x22222,0xd00d,0x2d22d,0,0,0⟩,⟨8396808,0xf0,0xccccc,0x30,0xccc3c,0,0,0⟩,⟨16793616,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩]
abbrev fn_44 (k : ℕ) (s : St) : Bool := !noptF 29388828 20987916 8400912 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_44 : List St := (inpw_44.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_44 : checkNode 29388828 20987916 8400912 0xfffff 0 0 5 [] inpw_44 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_44 : (rs_44).all (fn_44 5) = true := by decide +kernel
lemma sub_44 : SubRefute 29388828 5 :=
  prove_submat chk_44 (ball_nil) ok_44
def inpw_45 : List W := [⟨28,0x3f,0x9249,0x36,0x9276,0,0,0⟩,⟨917504,0xfc0,0x12492,0xb40,0x12b52,0,0,0⟩,⟨29360128,0x3f000,0x24924,0x1b000,0x1b924,0,0,0⟩,⟨4325380,0x71c7,0x0,0x71c7,0x71c7,0,0,0⟩,⟨8650760,0x38,0x36db6,0x8,0x36d8e,0,0,0⟩,⟨17301520,0x38e00,0x9249,0x30c00,0x31c49,0,0,0⟩]
abbrev fn_45 (k : ℕ) (s : St) : Bool := !noptF 30277660 21626892 8650768 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_45 : List St := (inpw_45.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_45 : checkNode 30277660 21626892 8650768 0x3ffff 0 0 4 [] inpw_45 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_45 : (rs_45).all (fn_45 4) = true := by decide +kernel
lemma sub_45 : SubRefute 30277660 4 :=
  prove_submat chk_45 (ball_nil) ok_45
def inpw_46 : List W := [⟨31744,0xfff,0x333333,0xccc,0x333ccc,0,0,0⟩,⟨1015808,0xfff000,0xcccccc,0x333000,0x333ccc,0,0,0⟩,⟨33792,0xf00f,0x0,0xf00f,0xf00f,0,0,0⟩,⟨67584,0xf0,0x444444,0xb0,0x4444b4,0,0,0⟩,⟨135168,0xf0000,0x111111,0xe0000,0x1e1111,0,0,0⟩,⟨270336,0x0,0xaaaaaa,0x0,0xaaaaaa,0,0,0⟩,⟨540672,0xf00f00,0x0,0xf00f00,0xf00f00,0,0,0⟩]
abbrev fn_46 (k : ℕ) (s : St) : Bool := !noptF 1047552 707584 339968 0xffffff 0 k s.ls s.pz s.ws
abbrev rs_46 : List St := (inpw_46.sublists.filter (okRoot 0xffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_46 : checkNode 1047552 707584 339968 0xffffff 0 0 4 [] inpw_46 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_46 : (rs_46).all (fn_46 4) = true := by decide +kernel
lemma sub_46 : SubRefute 1047552 4 :=
  prove_submat chk_46 (ball_nil) ok_46
def inpw_47 : List W := [⟨3,0xff,0x0,0xff,0xff,0,0,0⟩,⟨96,0x0,0x333333,0x0,0x333333,0,0,0⟩,⟨3072,0xff00,0x0,0xff00,0xff00,0,0,0⟩,⟨98304,0xf0000,0x444444,0xb0000,0x4b4444,0,0,0⟩,⟨3145728,0xf00000,0x888888,0x700000,0x788888,0,0,0⟩,⟨1082401,0xf0f0f,0x999999,0x60606,0x969696,0,0,0⟩,⟨2164802,0xf0f0f0,0x666666,0x909090,0x969696,0,0,0⟩]
abbrev fn_47 (k : ℕ) (s : St) : Bool := !noptF 3247203 2132995 1114208 0xffffff 0 k s.ls s.pz s.ws
abbrev rs_47 : List St := (inpw_47.sublists.filter (okRoot 0xffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_47 : checkNode 3247203 2132995 1114208 0xffffff 0 0 4 [] inpw_47 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_47 : (rs_47).all (fn_47 4) = true := by decide +kernel
lemma sub_47 : SubRefute 3247203 4 :=
  prove_submat chk_47 (ball_nil) ok_47
def inpw_48 : List W := [⟨5,0xff,0x0,0xff,0xff,0,0,0⟩,⟨160,0x0,0x333333,0x0,0x333333,0,0,0⟩,⟨5120,0xf00,0x444444,0xb00,0x444b44,0,0,0⟩,⟨163840,0xff000,0x0,0xff000,0xff000,0,0,0⟩,⟨5242880,0xf00000,0x888888,0x700000,0x788888,0,0,0⟩,⟨1082401,0xff0f,0x999999,0x6606,0x996696,0,0,0⟩,⟨4329604,0xff00f0,0x666666,0x990090,0x996696,0,0,0⟩]
abbrev fn_48 (k : ℕ) (s : St) : Bool := !noptF 5412005 4359173 1052832 0xffffff 0 k s.ls s.pz s.ws
abbrev rs_48 : List St := (inpw_48.sublists.filter (okRoot 0xffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_48 : checkNode 5412005 4359173 1052832 0xffffff 0 0 4 [] inpw_48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_48 : (rs_48).all (fn_48 4) = true := by decide +kernel
lemma sub_48 : SubRefute 5412005 4 :=
  prove_submat chk_48 (ball_nil) ok_48
def inpw_49 : List W := [⟨6,0xff,0x0,0xff,0xff,0,0,0⟩,⟨192,0x0,0x333333,0x0,0x333333,0,0,0⟩,⟨6144,0xf00,0x444444,0xb00,0x444b44,0,0,0⟩,⟨196608,0xf000,0x888888,0x7000,0x887888,0,0,0⟩,⟨6291456,0xff0000,0x0,0xff0000,0xff0000,0,0,0⟩,⟨2164802,0xf0f0f,0x999999,0x60606,0x969696,0,0,0⟩,⟨4329604,0xf0f0f0,0x666666,0x909090,0x969696,0,0,0⟩]
abbrev fn_49 (k : ℕ) (s : St) : Bool := !noptF 6494406 6424582 69824 0xffffff 0 k s.ls s.pz s.ws
abbrev rs_49 : List St := (inpw_49.sublists.filter (okRoot 0xffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_49 : checkNode 6494406 6424582 69824 0xffffff 0 0 4 [] inpw_49 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_49 : (rs_49).all (fn_49 4) = true := by decide +kernel
lemma sub_49 : SubRefute 6494406 4 :=
  prove_submat chk_49 (ball_nil) ok_49
def inpw_50 : List W := [⟨31744,0xfff,0x333333,0xccc,0x333ccc,0,0,0⟩,⟨32505856,0xfff000,0xcccccc,0x333000,0x333ccc,0,0,0⟩,⟨1049600,0xf,0x444444,0xb,0x44444b,0,0,0⟩,⟨2099200,0xf0f0,0x0,0xf0f0,0xf0f0,0,0,0⟩,⟨4198400,0xf0000,0x111111,0xe0000,0x1e1111,0,0,0⟩,⟨8396800,0x0,0xaaaaaa,0x0,0xaaaaaa,0,0,0⟩,⟨16793600,0xf00f00,0x0,0xf00f00,0xf00f00,0,0,0⟩]
abbrev fn_50 (k : ℕ) (s : St) : Bool := !noptF 32537600 23088128 9449472 0xffffff 0 k s.ls s.pz s.ws
abbrev rs_50 : List St := (inpw_50.sublists.filter (okRoot 0xffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_50 : checkNode 32537600 23088128 9449472 0xffffff 0 0 4 [] inpw_50 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_50 : (rs_50).all (fn_50 4) = true := by decide +kernel
lemma sub_50 : SubRefute 32537600 4 :=
  prove_submat chk_50 (ball_nil) ok_50
def inpw_51 : List W := [⟨1015808,0xfff,0x333333,0xccc,0x333ccc,0,0,0⟩,⟨32505856,0xfff000,0xcccccc,0x333000,0x333ccc,0,0,0⟩,⟨1081344,0xf,0x444444,0xb,0x44444b,0,0,0⟩,⟨2162688,0xf000,0x111111,0xe000,0x11e111,0,0,0⟩,⟨4325376,0xf00f0,0x0,0xf00f0,0xf00f0,0,0,0⟩,⟨8650752,0x0,0xaaaaaa,0x0,0xaaaaaa,0,0,0⟩,⟨17301504,0xf00f00,0x0,0xf00f00,0xf00f00,0,0,0⟩]
abbrev fn_51 (k : ℕ) (s : St) : Bool := !noptF 33521664 23756800 9764864 0xffffff 0 k s.ls s.pz s.ws
abbrev rs_51 : List St := (inpw_51.sublists.filter (okRoot 0xffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_51 : checkNode 33521664 23756800 9764864 0xffffff 0 0 4 [] inpw_51 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_51 : (rs_51).all (fn_51 4) = true := by decide +kernel
lemma sub_51 : SubRefute 33521664 4 :=
  prove_submat chk_51 (ball_nil) ok_51
def inpw_52 : List W := [⟨11,0x3ffff,0x0,0x3ffff,0x3ffff,0,0,0⟩,⟨352,0x0,0x1c71c71c7,0x0,0x1c71c71c7,0,0,0⟩,⟨11264,0x3ffc0000,0x208208208,0x37dc0000,0x237dc8208,0,0,0⟩,⟨360448,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,0,0,0⟩,⟨33825,0xfc0fc003f,0x41041041,0xf80f8003e,0xf81f8107e,0,0,0⟩,⟨67650,0x3f000fc0,0x492492492,0x2d000b40,0x4ad492b52,0,0,0⟩,⟨270600,0x3f000,0xb2cb2cb2c,0x13000,0xb2cb13b2c,0,0,0⟩]
abbrev fn_52 (k : ℕ) (s : St) : Bool := !noptF 372075 35851 336224 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_52 : List St := (inpw_52.sublists.filter (okRoot 0xfffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_52 : checkNode 372075 35851 336224 0xfffffffff 0 0 4 [] inpw_52 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_52 : (rs_52).all (fn_52 4) = true := by decide +kernel
lemma sub_52 : SubRefute 372075 4 :=
  prove_submat chk_52 (ball_nil) ok_52
def inpw_53 : List W := [⟨13,0x3ffff,0x0,0x3ffff,0x3ffff,0,0,0⟩,⟨416,0x0,0x1c71c71c7,0x0,0x1c71c71c7,0,0,0⟩,⟨13312,0xfc0000,0x618618618,0x9c0000,0x6189d8618,0,0,0⟩,⟨425984,0xfff000000,0x820820820,0x7df000000,0x7df820820,0,0,0⟩,⟨33825,0x3ffc003f,0x41041041,0x3ef8003e,0x7ef8107e,0,0,0⟩,⟨135300,0xfc0000fc0,0x28a28a28a,0xd40000d40,0xd4a28ad4a,0,0,0⟩,⟨270600,0x3f000,0xd34d34d34,0xb000,0xd34d0bd34,0,0,0⟩]
abbrev fn_53 (k : ℕ) (s : St) : Bool := !noptF 439725 164877 274848 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_53 : List St := (inpw_53.sublists.filter (okRoot 0xfffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_53 : checkNode 439725 164877 274848 0xfffffffff 0 0 4 [] inpw_53 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_53 : (rs_53).all (fn_53 4) = true := by decide +kernel
lemma sub_53 : SubRefute 439725 4 :=
  prove_submat chk_53 (ball_nil) ok_53
def inpw_54 : List W := [⟨15,0xffff,0x0,0xffff,0xffff,0,0,0⟩,⟨15360,0xff0000,0x33333333,0xcc0000,0x33cc3333,0,0,0⟩,⟨491520,0xff000000,0xcccccccc,0x33000000,0x33cccccc,0,0,0⟩,⟨33793,0xf0f000f,0x0,0xf0f000f,0xf0f000f,0,0,0⟩,⟨67586,0xf000f0,0x44444444,0xb000b0,0x44b444b4,0,0,0⟩,⟨135172,0xf0000f00,0x11111111,0xe0000e00,0xe1111e11,0,0,0⟩,⟨270344,0xf000,0xaaaaaaaa,0x5000,0xaaaa5aaa,0,0,0⟩]
abbrev fn_54 (k : ℕ) (s : St) : Bool := !noptF 506895 166927 339968 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_54 : List St := (inpw_54.sublists.filter (okRoot 0xffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_54 : checkNode 506895 166927 339968 0xffffffff 0 0 4 [] inpw_54 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_54 : (rs_54).all (fn_54 4) = true := by decide +kernel
lemma sub_54 : SubRefute 506895 4 :=
  prove_submat chk_54 (ball_nil) ok_54
def inpw_55 : List W := [⟨19,0xff,0x11111111,0xee,0x111111ee,0,0,0⟩,⟨608,0xf00,0x66666666,0x900,0x66666966,0,0,0⟩,⟨19456,0xfff000,0x0,0xfff000,0xfff000,1,0,1⟩,⟨622592,0xff000000,0x88888888,0x77000000,0x77888888,4096,0,4096⟩,⟨33825,0xf00f00f,0x22222222,0xd00d00d,0x2d22d22d,64,0,64⟩,⟨67650,0xf00f0,0xcccccccc,0x30030,0xccc3cc3c,0,0,0⟩,⟨541200,0xf0f00f00,0x11111111,0xe0e00e00,0xe1e11e11,0,0,0⟩]
abbrev fn_55 (k : ℕ) (s : St) : Bool := !noptF 642675 577027 65648 0xffffffff 133152 k s.ls s.pz s.ws
abbrev rs_55 : List St := (inpw_55.sublists.filter (okRoot 0xffffffff 133152 137312 6)).map (fun l => ⟨0, Nat.sub 137312 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_55 : checkNode 642675 577027 65648 0xffffffff 133152 137312 6 [(623219,6),(608850,5),(20083,5)] inpw_55 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_55 : (rs_55).all (fn_55 6) = true := by decide +kernel
lemma sub_55 : SubRefute 642675 6 :=
  prove_submat chk_55 (ball_cons sub_18 (ball_cons sub_2 (ball_cons sub_12 (ball_nil)))) ok_55
def inpw_56 : List W := [⟨21,0xff,0x11111111,0xee,0x111111ee,0,0,0⟩,⟨672,0xf00,0x66666666,0x900,0x66666966,0,0,0⟩,⟨21504,0xff000,0x88888888,0x77000,0x88877888,4096,0,4096⟩,⟨688128,0xfff00000,0x0,0xfff00000,0xfff00000,1,0,1⟩,⟨33825,0xf0f00f,0x22222222,0xd0d00d,0x22d2d22d,64,0,64⟩,⟨135300,0xf0000f0,0xcccccccc,0x3000030,0xc3cccc3c,0,0,0⟩,⟨541200,0xf00f0f00,0x11111111,0xe00e0e00,0xe11e1e11,0,0,0⟩]
abbrev fn_56 (k : ℕ) (s : St) : Bool := !noptF 710325 706053 4272 0xffffffff 133152 k s.ls s.pz s.ws
abbrev rs_56 : List St := (inpw_56.sublists.filter (okRoot 0xffffffff 133152 137312 6)).map (fun l => ⟨0, Nat.sub 137312 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_56 : checkNode 710325 706053 4272 0xffffffff 133152 137312 6 [(22197,6),(676500,5),(688821,5)] inpw_56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_56 : (rs_56).all (fn_56 6) = true := by decide +kernel
lemma sub_56 : SubRefute 710325 6 :=
  prove_submat chk_56 (ball_cons sub_13 (ball_cons sub_3 (ball_cons sub_19 (ball_nil)))) ok_56
def inpw_57 : List W := [⟨22,0x3ff,0x42108421,0x3de,0x421087de,0,0,0⟩,⟨704,0x7c00,0x18c6318c6,0x6400,0x18c6364c6,4096,0,4096⟩,⟨22528,0x1ff8000,0x210842108,0x17b8000,0x2117ba108,64,0,64⟩,⟨720896,0x7fe000000,0x421084210,0x3de000000,0x3df084210,1,0,1⟩,⟨67650,0xf801f,0x4a5294a52,0x6800d,0x4a526ca4d,16777216,0,16777216⟩,⟨135300,0x3e0003e0,0x318c6318c,0x26000260,0x326c6326c,262144,0,262144⟩,⟨541200,0x7c1f07c00,0x42108421,0x781e07800,0x783e0f821,0,0,0⟩]
abbrev fn_57 (k : ℕ) (s : St) : Bool := !noptF 744150 674310 69840 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev rs_57 : List St := (inpw_57.sublists.filter (okRoot 0x7ffffffff 545392672 562432032 6)).map (fun l => ⟨0, Nat.sub 562432032 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_57 : checkNode 744150 674310 69840 0x7ffffffff 545392672 562432032 6 [(23254,6),(721622,6),(743446,6),(608850,5),(676500,5)] inpw_57 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_57 : (rs_57).all (fn_57 6) = true := by decide +kernel
lemma sub_57 : SubRefute 744150 6 :=
  prove_submat chk_57 (ball_cons sub_14 (ball_cons sub_20 (ball_cons sub_21 (ball_cons sub_2 (ball_cons sub_3 (ball_nil)))))) ok_57
def inpw_58 : List W := [⟨736,0x1f,0x1ce739ce7,0x18,0x1ce739cf8,0,0,0⟩,⟨23552,0xfffe0,0x210842108,0xbdee0,0x2108bdee8,0,0,0⟩,⟨753664,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0,0,0⟩,⟨33824,0x1f003e0,0x42108421,0x1e003c0,0x43e087c1,0,0,0⟩,⟨67648,0x7c00,0x4a5294a52,0x3400,0x4a5293652,0,0,0⟩,⟨135296,0x3e000000,0x318c6318c,0x26000000,0x326c6318c,0,0,0⟩,⟨541184,0x7c00f801f,0x0,0x7c00f801f,0x7c00f801f,1,0,1⟩]
abbrev fn_58 (k : ℕ) (s : St) : Bool := !noptF 777952 708096 69856 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_58 : List St := (inpw_58.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_58 : checkNode 777952 708096 69856 0x7ffffffff 32 32 5 [(236768,5)] inpw_58 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_58 : (rs_58).all (fn_58 5) = true := by decide +kernel
lemma sub_58 : SubRefute 777952 5 :=
  prove_submat chk_58 (ball_cons sub_17 (ball_nil)) ok_58
def inpw_59 : List W := [⟨27,0xfff,0x11111111,0xeee,0x11111eee,0,0,0⟩,⟨27648,0xfff000,0x22222222,0xddd000,0x22ddd222,64,0,64⟩,⟨884736,0xff000000,0xcccccccc,0x33000000,0x33cccccc,0,0,0⟩,⟨33793,0xf00f00f,0x0,0xf00f00f,0xf00f00f,1,0,1⟩,⟨67586,0xf00f0,0x44444444,0xb00b0,0x444b44b4,4096,0,4096⟩,⟨270344,0xf00,0xaaaaaaaa,0x500,0xaaaaa5aa,0,0,0⟩,⟨540688,0xf0f00000,0x11111111,0xe0e00000,0xe1e11111,0,0,0⟩]
abbrev fn_59 (k : ℕ) (s : St) : Bool := !noptF 912411 576523 335888 0xffffffff 133152 k s.ls s.pz s.ws
abbrev rs_59 : List St := (inpw_59.sublists.filter (okRoot 0xffffffff 133152 137312 6)).map (fun l => ⟨0, Nat.sub 137312 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_59 : checkNode 912411 576523 335888 0xffffffff 133152 137312 6 [(878618,6),(884763,5),(844825,5)] inpw_59 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_59 : (rs_59).all (fn_59 6) = true := by decide +kernel
lemma sub_59 : SubRefute 912411 6 :=
  prove_submat chk_59 (ball_cons sub_24 (ball_cons sub_4 (ball_cons sub_23 (ball_nil)))) ok_59
def inpw_60 : List W := [⟨864,0x3f,0x1c71c71c7,0x38,0x1c71c71f8,0,0,0⟩,⟨27648,0xffffc0,0x208208208,0xdf7dc0,0x208df7dc8,0,0,0⟩,⟨884736,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨33824,0x3f000fc0,0x41041041,0x3e000f80,0x7e041f81,0,0,0⟩,⟨67648,0x3f000,0x492492492,0x2d000,0x4924ad492,0,0,0⟩,⟨270592,0x0,0xb2cb2cb2c,0x0,0xb2cb2cb2c,0,0,0⟩,⟨541184,0xfc0fc003f,0x0,0xfc0fc003f,0xfc0fc003f,0,0,0⟩]
abbrev fn_60 (k : ℕ) (s : St) : Bool := !noptF 913248 577024 336224 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_60 : List St := (inpw_60.sublists.filter (okRoot 0xfffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_60 : checkNode 913248 577024 336224 0xfffffffff 0 0 4 [] inpw_60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_60 : (rs_60).all (fn_60 4) = true := by decide +kernel
lemma sub_60 : SubRefute 913248 4 :=
  prove_submat chk_60 (ball_nil) ok_60
def inpw_61 : List W := [⟨29,0xfff,0x11111111,0xeee,0x11111eee,0,0,0⟩,⟨29696,0xff000,0x66666666,0x99000,0x66699666,0,0,0⟩,⟨950272,0xfff00000,0x88888888,0x77700000,0x77788888,64,0,64⟩,⟨33793,0xf0f00f,0x0,0xf0f00f,0xf0f00f,1,0,1⟩,⟨135172,0xf0000f0,0x22222222,0xd0000d0,0x2d2222d2,4096,0,4096⟩,⟨270344,0xf00,0xcccccccc,0x300,0xccccc3cc,0,0,0⟩,⟨540688,0xf00f0000,0x11111111,0xe00e0000,0xe11e1111,0,0,0⟩]
abbrev fn_61 (k : ℕ) (s : St) : Bool := !noptF 979997 705549 274448 0xffffffff 133152 k s.ls s.pz s.ws
abbrev rs_61 : List St := (inpw_61.sublists.filter (okRoot 0xffffffff 133152 137312 6)).map (fun l => ⟨0, Nat.sub 137312 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_61 : checkNode 979997 705549 274448 0xffffffff 133152 137312 6 [(946204,6),(29725,5),(844825,5)] inpw_61 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_61 : (rs_61).all (fn_61 6) = true := by decide +kernel
lemma sub_61 : SubRefute 979997 6 :=
  prove_submat chk_61 (ball_cons sub_26 (ball_cons sub_0 (ball_cons sub_23 (ball_nil)))) ok_61
def inpw_62 : List W := [⟨928,0x3f,0x1c71c71c7,0x38,0x1c71c71f8,0,0,0⟩,⟨29696,0x3ffc0,0x618618618,0x279c0,0x6186279d8,0,0,0⟩,⟨950272,0xffffc0000,0x820820820,0x7df7c0000,0x7df7e0820,0,0,0⟩,⟨33824,0xfc0fc0,0x41041041,0xf80f80,0x41f81f81,0,0,0⟩,⟨135296,0x3f000000,0x28a28a28a,0x35000000,0x2b528a28a,0,0,0⟩,⟨270592,0x0,0xd34d34d34,0x0,0xd34d34d34,0,0,0⟩,⟨541184,0xfc003f03f,0x0,0xfc003f03f,0xfc003f03f,0,0,0⟩]
abbrev fn_62 (k : ℕ) (s : St) : Bool := !noptF 980896 706048 274848 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_62 : List St := (inpw_62.sublists.filter (okRoot 0xfffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_62 : checkNode 980896 706048 274848 0xfffffffff 0 0 4 [] inpw_62 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_62 : (rs_62).all (fn_62 4) = true := by decide +kernel
lemma sub_62 : SubRefute 980896 4 :=
  prove_submat chk_62 (ball_nil) ok_62
def inpw_63 : List W := [⟨30,0x7fff,0x42108421,0x7bde,0x4210fbde,0,0,0⟩,⟨30720,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,16777216,0,16777216⟩,⟨983040,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,262144,0,262144⟩,⟨67586,0xf801f,0x210842108,0xb8017,0x2108ba117,4096,0,4096⟩,⟨135172,0x3e0003e0,0x84210842,0x3a0003a0,0xba210ba2,64,0,64⟩,⟨270344,0x7c00,0x5294a5294,0x2c00,0x5294a2e94,1,0,1⟩,⟨540688,0x7c1f00000,0x42108421,0x781e00000,0x783e08421,0,0,0⟩]
abbrev fn_63 (k : ℕ) (s : St) : Bool := !noptF 1013790 673806 339984 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev rs_63 : List St := (inpw_63.sublists.filter (okRoot 0x7ffffffff 545392672 562432032 6)).map (fun l => ⟨0, Nat.sub 562432032 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_63 : checkNode 1013790 673806 339984 0x7ffffffff 545392672 562432032 6 [(743446,6),(878618,6),(946204,6),(30750,5),(983070,5)] inpw_63 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_63 : (rs_63).all (fn_63 6) = true := by decide +kernel
lemma sub_63 : SubRefute 1013790 6 :=
  prove_submat chk_63 (ball_cons sub_21 (ball_cons sub_24 (ball_cons sub_26 (ball_cons sub_1 (ball_cons sub_5 (ball_nil)))))) ok_63
def inpw_64 : List W := [⟨224,0x0,0x1c71c71c7,0x0,0x1c71c71c7,1,0,1⟩,⟨7168,0xfff,0x208208208,0xdf7,0x208208df7,262144,0,262144⟩,⟨229376,0xfff000,0x410410410,0xbef000,0x410bef410,4096,0,4096⟩,⟨7340032,0xfff000000,0x820820820,0x7df000000,0x7df820820,64,0,64⟩,⟨1082400,0x3f03f,0x861861861,0x1e01e,0x86185e85e,0,0,0⟩,⟨2164800,0x3f000fc0,0x492492492,0x2d000b40,0x4ad492b52,0,0,0⟩,⟨4329600,0xfc0fc0000,0x30c30c30c,0xcc0cc0000,0xcccccc30c,0,0,0⟩]
abbrev fn_64 (k : ℕ) (s : St) : Bool := !noptF 7576800 6458368 1118432 0xfffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_64 : List St := (inpw_64.sublists.filter (okRoot 0xfffffffff 8521760 8788064 6)).map (fun l => ⟨0, Nat.sub 8788064 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_64 : checkNode 7576800 6458368 1118432 0xfffffffff 8521760 8788064 6 [(7576576,6),(236768,5),(7347424,5),(7569632,5)] inpw_64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_64 : (rs_64).all (fn_64 6) = true := by decide +kernel
lemma sub_64 : SubRefute 7576800 6 :=
  prove_submat chk_64 (ball_cons sub_29 (ball_cons sub_17 (ball_cons sub_27 (ball_cons sub_28 (ball_nil))))) ok_64
def inpw_65 : List W := [⟨11,0x3ffff,0x0,0x3ffff,0x3ffff,0,0,0⟩,⟨352,0x0,0x1c71c71c7,0x0,0x1c71c71c7,0,0,0⟩,⟨11264,0x3ffc0000,0x208208208,0x37dc0000,0x237dc8208,0,0,0⟩,⟨11534336,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,0,0,0⟩,⟨1049633,0xfc003f,0x451451451,0xb8002e,0x451b9146e,0,0,0⟩,⟨2099266,0xfff000fc0,0x82082082,0xf7d000f40,0xf7d082f42,0,0,0⟩,⟨8397064,0x3f000,0xb2cb2cb2c,0x13000,0xb2cb13b2c,0,0,0⟩]
abbrev fn_65 (k : ℕ) (s : St) : Bool := !noptF 11545963 2100235 9445728 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_65 : List St := (inpw_65.sublists.filter (okRoot 0xfffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_65 : checkNode 11545963 2100235 9445728 0xfffffffff 0 0 4 [] inpw_65 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_65 : (rs_65).all (fn_65 4) = true := by decide +kernel
lemma sub_65 : SubRefute 11545963 4 :=
  prove_submat chk_65 (ball_nil) ok_65
def inpw_66 : List W := [⟨11,0x7fff,0x0,0x7fff,0x7fff,1,0,1⟩,⟨11264,0x1ff8000,0x42108421,0x1ef0000,0x43ef0421,0,0,0⟩,⟨360448,0x3e000000,0x18c6318c6,0x32000000,0x1b26318c6,0,0,0⟩,⟨11534336,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0,0,0⟩,⟨1082369,0x3e0f801f,0x210842108,0x2e0b8017,0x22e8ba117,0,0,0⟩,⟨2164738,0x7c1f003e0,0x84210842,0x741d003a0,0x745d10ba2,0,0,0⟩,⟨8658952,0x7c00,0x56b5ad6b5,0x2800,0x56b5aaab5,0,0,0⟩]
abbrev fn_66 (k : ℕ) (s : St) : Bool := !noptF 11906059 2133003 9773056 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_66 : List St := (inpw_66.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_66 : checkNode 11906059 2133003 9773056 0x7ffffffff 32 32 5 [(11906048,5)] inpw_66 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_66 : (rs_66).all (fn_66 5) = true := by decide +kernel
lemma sub_66 : SubRefute 11906059 5 :=
  prove_submat chk_66 (ball_cons sub_30 (ball_nil)) ok_66
def inpw_67 : List W := [⟨13,0x3ffff,0x0,0x3ffff,0x3ffff,0,0,0⟩,⟨416,0x0,0x1c71c71c7,0x0,0x1c71c71c7,0,0,0⟩,⟨425984,0x3ffc0000,0x208208208,0x37dc0000,0x237dc8208,0,0,0⟩,⟨13631488,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,0,0,0⟩,⟨1081377,0xfc003f,0x451451451,0xb8002e,0x451b9146e,0,0,0⟩,⟨4325508,0xfff000fc0,0x82082082,0xf7d000f40,0xf7d082f42,0,0,0⟩,⟨8651016,0x3f000,0xb2cb2cb2c,0x13000,0xb2cb13b2c,0,0,0⟩]
abbrev fn_67 (k : ℕ) (s : St) : Bool := !noptF 14057901 4358157 9699744 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_67 : List St := (inpw_67.sublists.filter (okRoot 0xfffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_67 : checkNode 14057901 4358157 9699744 0xfffffffff 0 0 4 [] inpw_67 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_67 : (rs_67).all (fn_67 4) = true := by decide +kernel
lemma sub_67 : SubRefute 14057901 4 :=
  prove_submat chk_67 (ball_nil) ok_67
def inpw_68 : List W := [⟨13,0x7fff,0x0,0x7fff,0x7fff,1,0,1⟩,⟨13312,0xf8000,0xc6318c63,0xe0000,0xc63e0c63,0,0,0⟩,⟨425984,0x3ff00000,0x108421084,0x37b00000,0x137b21084,0,0,0⟩,⟨13631488,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0,0,0⟩,⟨1082369,0x1ff801f,0x210842108,0x17b8017,0x2117ba117,0,0,0⟩,⟨4329476,0x7fe0003e0,0x42108421,0x7bc0003c0,0x7bc1087c1,0,0,0⟩,⟨8658952,0x7c00,0x5ad6b5ad6,0x2400,0x5ad6b26d6,0,0,0⟩]
abbrev fn_68 (k : ℕ) (s : St) : Bool := !noptF 14070797 4359181 9711616 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_68 : List St := (inpw_68.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_68 : checkNode 14070797 4359181 9711616 0x7ffffffff 32 32 5 [(14070784,5)] inpw_68 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_68 : (rs_68).all (fn_68 5) = true := by decide +kernel
lemma sub_68 : SubRefute 14070797 5 :=
  prove_submat chk_68 (ball_cons sub_31 (ball_nil)) ok_68
def inpw_69 : List W := [⟨14,0x3ffff,0x0,0x3ffff,0x3ffff,0,0,0⟩,⟨448,0x0,0x1c71c71c7,0x0,0x1c71c71c7,0,0,0⟩,⟨14336,0xfc0000,0x618618618,0x9c0000,0x6189d8618,0,0,0⟩,⟨14680064,0xfff000000,0x820820820,0x7df000000,0x7df820820,0,0,0⟩,⟨2099266,0x3ffc003f,0x41041041,0x3ef8003e,0x7ef8107e,0,0,0⟩,⟨4198532,0xfc0000fc0,0x28a28a28a,0xd40000d40,0xd4a28ad4a,0,0,0⟩,⟨8397064,0x3f000,0xd34d34d34,0xb000,0xd34d0bd34,0,0,0⟩]
abbrev fn_69 (k : ℕ) (s : St) : Bool := !noptF 14694862 6293518 8401344 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_69 : List St := (inpw_69.sublists.filter (okRoot 0xfffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_69 : checkNode 14694862 6293518 8401344 0xfffffffff 0 0 4 [] inpw_69 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_69 : (rs_69).all (fn_69 4) = true := by decide +kernel
lemma sub_69 : SubRefute 14694862 4 :=
  prove_submat chk_69 (ball_nil) ok_69
def inpw_70 : List W := [⟨14,0x3ffff,0x0,0x3ffff,0x3ffff,0,0,0⟩,⟨448,0x0,0x1c71c71c7,0x0,0x1c71c71c7,0,0,0⟩,⟨458752,0xfc0000,0x618618618,0x9c0000,0x6189d8618,0,0,0⟩,⟨14680064,0xfff000000,0x820820820,0x7df000000,0x7df820820,0,0,0⟩,⟨2162754,0x3f00003f,0x249249249,0x36000036,0x276249276,0,0,0⟩,⟨4325508,0xfc0fc0fc0,0x82082082,0xf40f40f40,0xf42f42f42,0,0,0⟩,⟨8651016,0x3f000,0xd34d34d34,0xb000,0xd34d0bd34,0,0,0⟩]
abbrev fn_70 (k : ℕ) (s : St) : Bool := !noptF 15139278 6422542 8716736 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_70 : List St := (inpw_70.sublists.filter (okRoot 0xfffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_70 : checkNode 15139278 6422542 8716736 0xfffffffff 0 0 4 [] inpw_70 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_70 : (rs_70).all (fn_70 4) = true := by decide +kernel
lemma sub_70 : SubRefute 15139278 4 :=
  prove_submat chk_70 (ball_nil) ok_70
def inpw_71 : List W := [⟨14,0x7fff,0x0,0x7fff,0x7fff,1,0,1⟩,⟨14336,0xf8000,0xc6318c63,0xe0000,0xc63e0c63,0,0,0⟩,⟨458752,0x1f00000,0x318c6318c,0x1300000,0x31936318c,0,0,0⟩,⟨14680064,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0,0,0⟩,⟨2164738,0x3e0f801f,0x108421084,0x360d801b,0x1364d909b,0,0,0⟩,⟨4329476,0x7c1f003e0,0x42108421,0x781e003c0,0x783e087c1,0,0,0⟩,⟨8658952,0x7c00,0x6b5ad6b5a,0x1400,0x6b5ad175a,0,0,0⟩]
abbrev fn_71 (k : ℕ) (s : St) : Bool := !noptF 15153166 6424590 8728576 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_71 : List St := (inpw_71.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_71 : checkNode 15153166 6424590 8728576 0x7ffffffff 32 32 5 [(15153152,5)] inpw_71 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_71 : (rs_71).all (fn_71 5) = true := by decide +kernel
lemma sub_71 : SubRefute 15153166 5 :=
  prove_submat chk_71 (ball_cons sub_32 (ball_nil)) ok_71
def inpw_72 : List W := [⟨15,0xffff,0x0,0xffff,0xffff,0,0,0⟩,⟨15360,0xff0000,0x33333333,0xcc0000,0x33cc3333,0,0,0⟩,⟨15728640,0xff000000,0xcccccccc,0x33000000,0x33cccccc,0,0,0⟩,⟨1049601,0xf000f,0x44444444,0xb000b,0x444b444b,0,0,0⟩,⟨2099202,0xff000f0,0x0,0xff000f0,0xff000f0,0,0,0⟩,⟨4198404,0xf0000f00,0x11111111,0xe0000e00,0xe1111e11,0,0,0⟩,⟨8396808,0xf000,0xaaaaaaaa,0x5000,0xaaaa5aaa,0,0,0⟩]
abbrev fn_72 (k : ℕ) (s : St) : Bool := !noptF 15744015 6294543 9449472 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_72 : List St := (inpw_72.sublists.filter (okRoot 0xffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_72 : checkNode 15744015 6294543 9449472 0xffffffff 0 0 4 [] inpw_72 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_72 : (rs_72).all (fn_72 4) = true := by decide +kernel
lemma sub_72 : SubRefute 15744015 4 :=
  prove_submat chk_72 (ball_nil) ok_72
def inpw_73 : List W := [⟨15,0xffff,0x0,0xffff,0xffff,0,0,0⟩,⟨491520,0xff0000,0x33333333,0xcc0000,0x33cc3333,0,0,0⟩,⟨15728640,0xff000000,0xcccccccc,0x33000000,0x33cccccc,0,0,0⟩,⟨1081345,0xf000f,0x44444444,0xb000b,0x444b444b,0,0,0⟩,⟨2162690,0xf0000f0,0x11111111,0xe0000e0,0x1e1111e1,0,0,0⟩,⟨4325380,0xf0f00f00,0x0,0xf0f00f00,0xf0f00f00,0,0,0⟩,⟨8650760,0xf000,0xaaaaaaaa,0x5000,0xaaaa5aaa,0,0,0⟩]
abbrev fn_73 (k : ℕ) (s : St) : Bool := !noptF 16220175 6455311 9764864 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_73 : List St := (inpw_73.sublists.filter (okRoot 0xffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_73 : checkNode 16220175 6455311 9764864 0xffffffff 0 0 4 [] inpw_73 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_73 : (rs_73).all (fn_73 4) = true := by decide +kernel
lemma sub_73 : SubRefute 16220175 4 :=
  prove_submat chk_73 (ball_nil) ok_73
def inpw_74 : List W := [⟨15360,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,⟨491520,0xfff000,0x30c30c30c,0xcf3000,0x30ccf330c,0,0,0⟩,⟨15728640,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨1082368,0x3f03f,0x410410410,0x2f02f,0x41042f42f,262144,0,262144⟩,⟨2164736,0x3f000fc0,0x104104104,0x3b000ec0,0x13b104ec4,4096,0,4096⟩,⟨4329472,0xfc0fc0000,0x41041041,0xf80f80000,0xf81f81041,64,0,64⟩,⟨8658944,0x0,0xaaaaaaaaa,0x0,0xaaaaaaaaa,1,0,1⟩]
abbrev fn_74 (k : ℕ) (s : St) : Bool := !noptF 16235520 6458368 9777152 0xfffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_74 : List St := (inpw_74.sublists.filter (okRoot 0xfffffffff 8521760 8788064 6)).map (fun l => ⟨0, Nat.sub 8788064 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_74 : checkNode 16235520 6458368 9777152 0xfffffffff 8521760 8788064 6 [(7576576,6),(11906048,5),(14070784,5),(15153152,5)] inpw_74 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_74 : (rs_74).all (fn_74 6) = true := by decide +kernel
lemma sub_74 : SubRefute 16235520 6 :=
  prove_submat chk_74 (ball_cons sub_29 (ball_cons sub_30 (ball_cons sub_31 (ball_cons sub_32 (ball_nil))))) ok_74
def inpw_75 : List W := [⟨19,0xff,0x11111111,0xee,0x111111ee,0,0,0⟩,⟨608,0xf00,0x66666666,0x900,0x66666966,0,0,0⟩,⟨19456,0xfff000,0x0,0xfff000,0xfff000,1,0,1⟩,⟨19922944,0xff000000,0x88888888,0x77000000,0x77888888,4096,0,4096⟩,⟨1049633,0xf00f,0xaaaaaaaa,0x5005,0xaaaa5aa5,0,0,0⟩,⟨2099266,0xf0f00f0,0x44444444,0xb0b00b0,0x4b4b44b4,64,0,64⟩,⟨16794128,0xf0f00f00,0x11111111,0xe0e00e00,0xe1e11e11,0,0,0⟩]
abbrev fn_75 (k : ℕ) (s : St) : Bool := !noptF 19943027 18894339 1048688 0xffffffff 133152 k s.ls s.pz s.ws
abbrev rs_75 : List St := (inpw_75.sublists.filter (okRoot 0xffffffff 133152 137312 6)).map (fun l => ⟨0, Nat.sub 137312 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_75 : checkNode 19943027 18894339 1048688 0xffffffff 133152 137312 6 [(19923571,6),(17843761,5),(20083,5)] inpw_75 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_75 : (rs_75).all (fn_75 6) = true := by decide +kernel
lemma sub_75 : SubRefute 19943027 6 :=
  prove_submat chk_75 (ball_cons sub_33 (ball_cons sub_6 (ball_cons sub_12 (ball_nil)))) ok_75
def inpw_76 : List W := [⟨19,0x3ff,0x42108421,0x3de,0x421087de,0,0,0⟩,⟨608,0x7c00,0x18c6318c6,0x6400,0x18c6364c6,4096,0,4096⟩,⟨622592,0x1ff8000,0x210842108,0x17b8000,0x2117ba108,64,0,64⟩,⟨19922944,0x7fe000000,0x421084210,0x3de000000,0x3df084210,1,0,1⟩,⟨1081377,0xf801f,0x4a5294a52,0x6800d,0x4a526ca4d,16777216,0,16777216⟩,⟨2162754,0x3e0003e0,0x318c6318c,0x26000260,0x326c6326c,262144,0,262144⟩,⟨17302032,0x7c1f07c00,0x42108421,0x781e07800,0x783e0f821,0,0,0⟩]
abbrev fn_76 (k : ℕ) (s : St) : Bool := !noptF 20546163 19431939 1114224 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev rs_76 : List St := (inpw_76.sublists.filter (okRoot 0x7ffffffff 545392672 562432032 6)).map (fun l => ⟨0, Nat.sub 562432032 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_76 : checkNode 20546163 19431939 1114224 0x7ffffffff 545392672 562432032 6 [(623219,6),(19923571,6),(20545555,6),(18383409,5),(19464786,5)] inpw_76 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_76 : (rs_76).all (fn_76 6) = true := by decide +kernel
lemma sub_76 : SubRefute 20546163 6 :=
  prove_submat chk_76 (ball_cons sub_18 (ball_cons sub_33 (ball_cons sub_34 (ball_cons sub_7 (ball_cons sub_8 (ball_nil)))))) ok_76
def inpw_77 : List W := [⟨608,0xf,0x33333333,0xc,0x3333333c,0,0,0⟩,⟨19456,0xfff0,0x0,0xfff0,0xfff0,0,0,0⟩,⟨622592,0xff0000,0x44444444,0xbb0000,0x44bb4444,0,0,0⟩,⟨19922944,0xff000000,0x88888888,0x77000000,0x77888888,0,0,0⟩,⟨1082400,0xf00f0,0x99999999,0x60060,0x99969969,0,0,0⟩,⟨2164800,0xf000f00,0x66666666,0x9000900,0x69666966,0,0,0⟩,⟨17318400,0xf0f0f00f,0x0,0xf0f0f00f,0xf0f0f00f,0,0,0⟩]
abbrev fn_77 (k : ℕ) (s : St) : Bool := !noptF 20565600 19451392 1114208 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_77 : List St := (inpw_77.sublists.filter (okRoot 0xffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_77 : checkNode 20565600 19451392 1114208 0xffffffff 0 0 4 [] inpw_77 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_77 : (rs_77).all (fn_77 4) = true := by decide +kernel
lemma sub_77 : SubRefute 20565600 4 :=
  prove_submat chk_77 (ball_nil) ok_77
def inpw_78 : List W := [⟨21,0x3ff,0x42108421,0x3de,0x421087de,0,0,0⟩,⟨672,0x7c00,0x18c6318c6,0x6400,0x18c6364c6,4096,0,4096⟩,⟨21504,0x1ff8000,0x210842108,0x17b8000,0x2117ba108,64,0,64⟩,⟨22020096,0x7fe000000,0x421084210,0x3de000000,0x3df084210,1,0,1⟩,⟨1049633,0xf801f,0x4a5294a52,0x6800d,0x4a526ca4d,16777216,0,16777216⟩,⟨4198532,0x3e0003e0,0x318c6318c,0x26000260,0x326c6326c,262144,0,262144⟩,⟨16794128,0x7c1f07c00,0x42108421,0x781e07800,0x783e0f821,0,0,0⟩]
abbrev fn_78 (k : ℕ) (s : St) : Bool := !noptF 22042293 20989445 1052848 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev rs_78 : List St := (inpw_78.sublists.filter (okRoot 0x7ffffffff 545392672 562432032 6)).map (fun l => ⟨0, Nat.sub 562432032 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_78 : checkNode 22042293 20989445 1052848 0x7ffffffff 545392672 562432032 6 [(22197,6),(22020789,6),(22041621,6),(17843761,5),(20992660,5)] inpw_78 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_78 : (rs_78).all (fn_78 6) = true := by decide +kernel
lemma sub_78 : SubRefute 22042293 6 :=
  prove_submat chk_78 (ball_cons sub_13 (ball_cons sub_35 (ball_cons sub_36 (ball_cons sub_6 (ball_cons sub_9 (ball_nil)))))) ok_78
def inpw_79 : List W := [⟨21,0xff,0x11111111,0xee,0x111111ee,0,0,0⟩,⟨672,0xf00,0x66666666,0x900,0x66666966,0,0,0⟩,⟨688128,0xfff000,0x0,0xfff000,0xfff000,1,0,1⟩,⟨22020096,0xff000000,0x88888888,0x77000000,0x77888888,4096,0,4096⟩,⟨1081377,0xf00f,0xaaaaaaaa,0x5005,0xaaaa5aa5,0,0,0⟩,⟨4325508,0xf0f00f0,0x44444444,0xb0b00b0,0x4b4b44b4,64,0,64⟩,⟨17302032,0xf0f00f00,0x11111111,0xe0e00e00,0xe1e11e11,0,0,0⟩]
abbrev fn_79 (k : ℕ) (s : St) : Bool := !noptF 22708917 21660165 1048752 0xffffffff 133152 k s.ls s.pz s.ws
abbrev rs_79 : List St := (inpw_79.sublists.filter (okRoot 0xffffffff 133152 137312 6)).map (fun l => ⟨0, Nat.sub 137312 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_79 : checkNode 22708917 21660165 1048752 0xffffffff 133152 137312 6 [(22020789,6),(18383409,5),(688821,5)] inpw_79 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_79 : (rs_79).all (fn_79 6) = true := by decide +kernel
lemma sub_79 : SubRefute 22708917 6 :=
  prove_submat chk_79 (ball_cons sub_35 (ball_cons sub_7 (ball_cons sub_19 (ball_nil)))) ok_79
def inpw_80 : List W := [⟨672,0xf,0x33333333,0xc,0x3333333c,0,0,0⟩,⟨21504,0xff0,0x44444444,0xbb0,0x44444bb4,0,0,0⟩,⟨688128,0xfff000,0x0,0xfff000,0xfff000,0,0,0⟩,⟨22020096,0xff000000,0x88888888,0x77000000,0x77888888,0,0,0⟩,⟨1082400,0xf0f0,0x99999999,0x6060,0x99996969,0,0,0⟩,⟨4329600,0xf0f0000,0x66666666,0x9090000,0x69696666,0,0,0⟩,⟨17318400,0xf0f00f0f,0x0,0xf0f00f0f,0xf0f00f0f,0,0,0⟩]
abbrev fn_80 (k : ℕ) (s : St) : Bool := !noptF 22730400 21677568 1052832 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_80 : List St := (inpw_80.sublists.filter (okRoot 0xffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_80 : checkNode 22730400 21677568 1052832 0xffffffff 0 0 4 [] inpw_80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_80 : (rs_80).all (fn_80 4) = true := by decide +kernel
lemma sub_80 : SubRefute 22730400 4 :=
  prove_submat chk_80 (ball_nil) ok_80
def inpw_81 : List W := [⟨22,0xff,0x11111111,0xee,0x111111ee,0,0,0⟩,⟨704,0xf00,0x66666666,0x900,0x66666966,0,0,0⟩,⟨22528,0xff000,0x88888888,0x77000,0x88877888,4096,0,4096⟩,⟨23068672,0xfff00000,0x0,0xfff00000,0xfff00000,1,0,1⟩,⟨2099266,0xf0f00f,0x22222222,0xd0d00d,0x22d2d22d,64,0,64⟩,⟨4198532,0xf0000f0,0xcccccccc,0x3000030,0xc3cccc3c,0,0,0⟩,⟨16794128,0xf00f0f00,0x11111111,0xe00e0e00,0xe11e1e11,0,0,0⟩]
abbrev fn_81 (k : ℕ) (s : St) : Bool := !noptF 23091926 23087622 4304 0xffffffff 133152 k s.ls s.pz s.ws
abbrev rs_81 : List St := (inpw_81.sublists.filter (okRoot 0xffffffff 133152 137312 6)).map (fun l => ⟨0, Nat.sub 137312 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_81 : checkNode 23091926 23087622 4304 0xffffffff 133152 137312 6 [(23254,6),(20992660,5),(23069398,5)] inpw_81 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_81 : (rs_81).all (fn_81 6) = true := by decide +kernel
lemma sub_81 : SubRefute 23091926 6 :=
  prove_submat chk_81 (ball_cons sub_14 (ball_cons sub_9 (ball_cons sub_37 (ball_nil)))) ok_81
def inpw_82 : List W := [⟨22,0xff,0x11111111,0xee,0x111111ee,0,0,0⟩,⟨704,0xf00,0x66666666,0x900,0x66666966,0,0,0⟩,⟨720896,0xff000,0x88888888,0x77000,0x88877888,4096,0,4096⟩,⟨23068672,0xfff00000,0x0,0xfff00000,0xfff00000,1,0,1⟩,⟨2162754,0xf0000f,0xaaaaaaaa,0x500005,0xaa5aaaa5,0,0,0⟩,⟨4325508,0xf00f0f0,0x44444444,0xb00b0b0,0x4b44b4b4,64,0,64⟩,⟨17302032,0xf00f0f00,0x11111111,0xe00e0e00,0xe11e1e11,0,0,0⟩]
abbrev fn_82 (k : ℕ) (s : St) : Bool := !noptF 23790294 23724550 65744 0xffffffff 133152 k s.ls s.pz s.ws
abbrev rs_82 : List St := (inpw_82.sublists.filter (okRoot 0xffffffff 133152 137312 6)).map (fun l => ⟨0, Nat.sub 137312 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_82 : checkNode 23790294 23724550 65744 0xffffffff 133152 137312 6 [(721622,6),(19464786,5),(23069398,5)] inpw_82 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_82 : (rs_82).all (fn_82 6) = true := by decide +kernel
lemma sub_82 : SubRefute 23790294 6 :=
  prove_submat chk_82 (ball_cons sub_20 (ball_cons sub_8 (ball_cons sub_37 (ball_nil)))) ok_82
def inpw_83 : List W := [⟨704,0xf,0x33333333,0xc,0x3333333c,0,0,0⟩,⟨22528,0xff0,0x44444444,0xbb0,0x44444bb4,0,0,0⟩,⟨720896,0xff000,0x88888888,0x77000,0x88877888,0,0,0⟩,⟨23068672,0xfff00000,0x0,0xfff00000,0xfff00000,0,0,0⟩,⟨2164800,0xf000f0,0x99999999,0x600060,0x99699969,0,0,0⟩,⟨4329600,0xf00f000,0x66666666,0x9009000,0x69669666,0,0,0⟩,⟨17318400,0xf00f0f0f,0x0,0xf00f0f0f,0xf00f0f0f,0,0,0⟩]
abbrev fn_83 (k : ℕ) (s : St) : Bool := !noptF 23812800 23742976 69824 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_83 : List St := (inpw_83.sublists.filter (okRoot 0xffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_83 : checkNode 23812800 23742976 69824 0xffffffff 0 0 4 [] inpw_83 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_83 : (rs_83).all (fn_83 4) = true := by decide +kernel
lemma sub_83 : SubRefute 23812800 4 :=
  prove_submat chk_83 (ball_nil) ok_83
def inpw_84 : List W := [⟨736,0x1f,0x1ce739ce7,0x18,0x1ce739cf8,0,0,0⟩,⟨23552,0xfffe0,0x210842108,0xbdee0,0x2108bdee8,0,0,0⟩,⟨24117248,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0,0,0⟩,⟨1049632,0x3e0,0x46318c631,0x1c0,0x46318c5d1,0,0,0⟩,⟨2099264,0x1f07c00,0x84210842,0x1d07400,0x85d17442,0,0,0⟩,⟨4198528,0x3e000000,0x318c6318c,0x26000000,0x326c6318c,0,0,0⟩,⟨16794112,0x7c00f801f,0x0,0x7c00f801f,0x7c00f801f,1,0,1⟩]
abbrev fn_84 (k : ℕ) (s : St) : Bool := !noptF 24141536 23088640 1052896 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_84 : List St := (inpw_84.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_84 : checkNode 24141536 23088640 1052896 0x7ffffffff 32 32 5 [(7347424,5)] inpw_84 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_84 : (rs_84).all (fn_84 5) = true := by decide +kernel
lemma sub_84 : SubRefute 24141536 5 :=
  prove_submat chk_84 (ball_cons sub_27 (ball_nil)) ok_84
def inpw_85 : List W := [⟨736,0x1f,0x1ce739ce7,0x18,0x1ce739cf8,0,0,0⟩,⟨753664,0xfffe0,0x210842108,0xbdee0,0x2108bdee8,0,0,0⟩,⟨24117248,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0,0,0⟩,⟨1081376,0x3e0,0x46318c631,0x1c0,0x46318c5d1,0,0,0⟩,⟨2162752,0x1f00000,0x294a5294a,0x1500000,0x29555294a,0,0,0⟩,⟨4325504,0x3e007c00,0x108421084,0x36006c00,0x136426c84,0,0,0⟩,⟨17302016,0x7c00f801f,0x0,0x7c00f801f,0x7c00f801f,1,0,1⟩]
abbrev fn_85 (k : ℕ) (s : St) : Bool := !noptF 24871648 23757312 1114336 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_85 : List St := (inpw_85.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_85 : checkNode 24871648 23757312 1114336 0x7ffffffff 32 32 5 [(7569632,5)] inpw_85 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_85 : (rs_85).all (fn_85 5) = true := by decide +kernel
lemma sub_85 : SubRefute 24871648 5 :=
  prove_submat chk_85 (ball_cons sub_28 (ball_nil)) ok_85
def inpw_86 : List W := [⟨27,0xfff,0x11111111,0xeee,0x11111eee,0,0,0⟩,⟨27648,0xfff000,0x22222222,0xddd000,0x22ddd222,64,0,64⟩,⟨28311552,0xff000000,0xcccccccc,0x33000000,0x33cccccc,0,0,0⟩,⟨1049601,0xf00f,0x44444444,0xb00b,0x4444b44b,4096,0,4096⟩,⟨2099202,0xf0f00f0,0x0,0xf0f00f0,0xf0f00f0,1,0,1⟩,⟨8396808,0xf00,0xaaaaaaaa,0x500,0xaaaaa5aa,0,0,0⟩,⟨16793616,0xf0f00000,0x11111111,0xe0e00000,0xe1e11111,0,0,0⟩]
abbrev fn_86 (k : ℕ) (s : St) : Bool := !noptF 28339227 18893835 9445392 0xffffffff 133152 k s.ls s.pz s.ws
abbrev rs_86 : List St := (inpw_86.sublists.filter (okRoot 0xffffffff 133152 137312 6)).map (fun l => ⟨0, Nat.sub 137312 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_86 : checkNode 28339227 18893835 9445392 0xffffffff 133152 137312 6 [(26240025,6),(28311579,5),(27289626,5)] inpw_86 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_86 : (rs_86).all (fn_86 6) = true := by decide +kernel
lemma sub_86 : SubRefute 28339227 6 :=
  prove_submat chk_86 (ball_cons sub_38 (ball_cons sub_10 (ball_cons sub_41 (ball_nil)))) ok_86
def inpw_87 : List W := [⟨864,0x3f,0x1c71c71c7,0x38,0x1c71c71f8,0,0,0⟩,⟨27648,0xffffc0,0x208208208,0xdf7dc0,0x208df7dc8,0,0,0⟩,⟨28311552,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨1049632,0xfc0,0x451451451,0xb80,0x451451b91,0,0,0⟩,⟨2099264,0x3f03f000,0x82082082,0x3d03d000,0xbd0bd082,0,0,0⟩,⟨8397056,0x0,0xb2cb2cb2c,0x0,0xb2cb2cb2c,0,0,0⟩,⟨16794112,0xfc0fc003f,0x0,0xfc0fc003f,0xfc0fc003f,0,0,0⟩]
abbrev fn_87 (k : ℕ) (s : St) : Bool := !noptF 28340064 18894336 9445728 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_87 : List St := (inpw_87.sublists.filter (okRoot 0xfffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_87 : checkNode 28340064 18894336 9445728 0xfffffffff 0 0 4 [] inpw_87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_87 : (rs_87).all (fn_87 4) = true := by decide +kernel
lemma sub_87 : SubRefute 28340064 4 :=
  prove_submat chk_87 (ball_nil) ok_87
def inpw_88 : List W := [⟨27,0x7fff,0x42108421,0x7bde,0x4210fbde,0,0,0⟩,⟨884736,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,16777216,0,16777216⟩,⟨28311552,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,262144,0,262144⟩,⟨1081345,0xf801f,0x210842108,0xb8017,0x2108ba117,4096,0,4096⟩,⟨2162690,0x3e0003e0,0x84210842,0x3a0003a0,0xba210ba2,64,0,64⟩,⟨8650760,0x7c00,0x5294a5294,0x2c00,0x5294a2e94,1,0,1⟩,⟨17301520,0x7c1f00000,0x42108421,0x781e00000,0x783e08421,0,0,0⟩]
abbrev fn_88 (k : ℕ) (s : St) : Bool := !noptF 29196315 19431435 9764880 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev rs_88 : List St := (inpw_88.sublists.filter (okRoot 0x7ffffffff 545392672 562432032 6)).map (fun l => ⟨0, Nat.sub 562432032 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_88 : checkNode 29196315 19431435 9764880 0x7ffffffff 545392672 562432032 6 [(20545555,6),(27033625,6),(28114970,6),(884763,5),(28311579,5)] inpw_88 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_88 : (rs_88).all (fn_88 6) = true := by decide +kernel
lemma sub_88 : SubRefute 29196315 6 :=
  prove_submat chk_88 (ball_cons sub_34 (ball_cons sub_39 (ball_cons sub_42 (ball_cons sub_4 (ball_cons sub_10 (ball_nil)))))) ok_88
def inpw_89 : List W := [⟨29,0x7fff,0x42108421,0x7bde,0x4210fbde,0,0,0⟩,⟨29696,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,16777216,0,16777216⟩,⟨30408704,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,262144,0,262144⟩,⟨1049601,0xf801f,0x210842108,0xb8017,0x2108ba117,4096,0,4096⟩,⟨4198404,0x3e0003e0,0x84210842,0x3a0003a0,0xba210ba2,64,0,64⟩,⟨8396808,0x7c00,0x5294a5294,0x2c00,0x5294a2e94,1,0,1⟩,⟨16793616,0x7c1f00000,0x42108421,0x781e00000,0x783e08421,0,0,0⟩]
abbrev fn_89 (k : ℕ) (s : St) : Bool := !noptF 30438429 20988941 9449488 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev rs_89 : List St := (inpw_89.sublists.filter (okRoot 0x7ffffffff 545392672 562432032 6)).map (fun l => ⟨0, Nat.sub 562432032 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_89 : checkNode 30438429 20988941 9449488 0x7ffffffff 545392672 562432032 6 [(22041621,6),(26240025,6),(29388828,6),(29725,5),(30408733,5)] inpw_89 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_89 : (rs_89).all (fn_89 6) = true := by decide +kernel
lemma sub_89 : SubRefute 30438429 6 :=
  prove_submat chk_89 (ball_cons sub_36 (ball_cons sub_38 (ball_cons sub_44 (ball_cons sub_0 (ball_cons sub_11 (ball_nil)))))) ok_89
def inpw_90 : List W := [⟨29,0xfff,0x11111111,0xeee,0x11111eee,0,0,0⟩,⟨950272,0xfff000,0x22222222,0xddd000,0x22ddd222,64,0,64⟩,⟨30408704,0xff000000,0xcccccccc,0x33000000,0x33cccccc,0,0,0⟩,⟨1081345,0xf00f,0x44444444,0xb00b,0x4444b44b,4096,0,4096⟩,⟨4325380,0xf0f00f0,0x0,0xf0f00f0,0xf0f00f0,1,0,1⟩,⟨8650760,0xf00,0xaaaaaaaa,0x500,0xaaaaa5aa,0,0,0⟩,⟨17301520,0xf0f00000,0x11111111,0xe0e00000,0xe1e11111,0,0,0⟩]
abbrev fn_90 (k : ℕ) (s : St) : Bool := !noptF 31359005 21659661 9699344 0xffffffff 133152 k s.ls s.pz s.ws
abbrev rs_90 : List St := (inpw_90.sublists.filter (okRoot 0xffffffff 133152 137312 6)).map (fun l => ⟨0, Nat.sub 137312 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_90 : checkNode 31359005 21659661 9699344 0xffffffff 133152 137312 6 [(27033625,6),(30408733,5),(30277660,5)] inpw_90 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_90 : (rs_90).all (fn_90 6) = true := by decide +kernel
lemma sub_90 : SubRefute 31359005 6 :=
  prove_submat chk_90 (ball_cons sub_39 (ball_cons sub_11 (ball_cons sub_45 (ball_nil)))) ok_90
def inpw_91 : List W := [⟨928,0x3f,0x1c71c71c7,0x38,0x1c71c71f8,0,0,0⟩,⟨950272,0xffffc0,0x208208208,0xdf7dc0,0x208df7dc8,0,0,0⟩,⟨30408704,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨1081376,0xfc0,0x451451451,0xb80,0x451451b91,0,0,0⟩,⟨4325504,0x3f03f000,0x82082082,0x3d03d000,0xbd0bd082,0,0,0⟩,⟨8651008,0x0,0xb2cb2cb2c,0x0,0xb2cb2cb2c,0,0,0⟩,⟨17302016,0xfc0fc003f,0x0,0xfc0fc003f,0xfc0fc003f,0,0,0⟩]
abbrev fn_91 (k : ℕ) (s : St) : Bool := !noptF 31359904 21660160 9699744 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_91 : List St := (inpw_91.sublists.filter (okRoot 0xfffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_91 : checkNode 31359904 21660160 9699744 0xfffffffff 0 0 4 [] inpw_91 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_91 : (rs_91).all (fn_91 4) = true := by decide +kernel
lemma sub_91 : SubRefute 31359904 4 :=
  prove_submat chk_91 (ball_nil) ok_91
def inpw_92 : List W := [⟨30,0xfff,0x11111111,0xeee,0x11111eee,0,0,0⟩,⟨30720,0xff000,0x66666666,0x99000,0x66699666,0,0,0⟩,⟨31457280,0xfff00000,0x88888888,0x77700000,0x77788888,64,0,64⟩,⟨2099202,0xf0f00f,0x0,0xf0f00f,0xf0f00f,1,0,1⟩,⟨4198404,0xf0000f0,0x22222222,0xd0000d0,0x2d2222d2,4096,0,4096⟩,⟨8396808,0xf00,0xcccccccc,0x300,0xccccc3cc,0,0,0⟩,⟨16793616,0xf00f0000,0x11111111,0xe00e0000,0xe11e1111,0,0,0⟩]
abbrev fn_92 (k : ℕ) (s : St) : Bool := !noptF 31488030 23087118 8400912 0xffffffff 133152 k s.ls s.pz s.ws
abbrev rs_92 : List St := (inpw_92.sublists.filter (okRoot 0xffffffff 133152 137312 6)).map (fun l => ⟨0, Nat.sub 137312 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_92 : checkNode 31488030 23087118 8400912 0xffffffff 133152 137312 6 [(29388828,6),(30750,5),(27289626,5)] inpw_92 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_92 : (rs_92).all (fn_92 6) = true := by decide +kernel
lemma sub_92 : SubRefute 31488030 6 :=
  prove_submat chk_92 (ball_cons sub_44 (ball_cons sub_1 (ball_cons sub_41 (ball_nil)))) ok_92
def inpw_93 : List W := [⟨960,0x3f,0x1c71c71c7,0x38,0x1c71c71f8,0,0,0⟩,⟨30720,0x3ffc0,0x618618618,0x279c0,0x6186279d8,0,0,0⟩,⟨31457280,0xffffc0000,0x820820820,0x7df7c0000,0x7df7e0820,0,0,0⟩,⟨2099264,0xfc0fc0,0x41041041,0xf80f80,0x41f81f81,0,0,0⟩,⟨4198528,0x3f000000,0x28a28a28a,0x35000000,0x2b528a28a,0,0,0⟩,⟨8397056,0x0,0xd34d34d34,0x0,0xd34d34d34,0,0,0⟩,⟨16794112,0xfc003f03f,0x0,0xfc003f03f,0xfc003f03f,0,0,0⟩]
abbrev fn_93 (k : ℕ) (s : St) : Bool := !noptF 31488960 23087616 8401344 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_93 : List St := (inpw_93.sublists.filter (okRoot 0xfffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_93 : checkNode 31488960 23087616 8401344 0xfffffffff 0 0 4 [] inpw_93 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_93 : (rs_93).all (fn_93 4) = true := by decide +kernel
lemma sub_93 : SubRefute 31488960 4 :=
  prove_submat chk_93 (ball_nil) ok_93
def inpw_94 : List W := [⟨30,0xfff,0x11111111,0xeee,0x11111eee,0,0,0⟩,⟨983040,0xff000,0x66666666,0x99000,0x66699666,0,0,0⟩,⟨31457280,0xfff00000,0x88888888,0x77700000,0x77788888,64,0,64⟩,⟨2162690,0xf0000f,0x22222222,0xd0000d,0x22d2222d,4096,0,4096⟩,⟨4325380,0xf00f0f0,0x0,0xf00f0f0,0xf00f0f0,1,0,1⟩,⟨8650760,0xf00,0xcccccccc,0x300,0xccccc3cc,0,0,0⟩,⟨17301520,0xf00f0000,0x11111111,0xe00e0000,0xe11e1111,0,0,0⟩]
abbrev fn_94 (k : ℕ) (s : St) : Bool := !noptF 32440350 23724046 8716304 0xffffffff 133152 k s.ls s.pz s.ws
abbrev rs_94 : List St := (inpw_94.sublists.filter (okRoot 0xffffffff 133152 137312 6)).map (fun l => ⟨0, Nat.sub 137312 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_94 : checkNode 32440350 23724046 8716304 0xffffffff 133152 137312 6 [(28114970,6),(983070,5),(30277660,5)] inpw_94 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_94 : (rs_94).all (fn_94 6) = true := by decide +kernel
lemma sub_94 : SubRefute 32440350 6 :=
  prove_submat chk_94 (ball_cons sub_42 (ball_cons sub_5 (ball_cons sub_45 (ball_nil)))) ok_94
def inpw_95 : List W := [⟨960,0x3f,0x1c71c71c7,0x38,0x1c71c71f8,0,0,0⟩,⟨983040,0x3ffc0,0x618618618,0x279c0,0x6186279d8,0,0,0⟩,⟨31457280,0xffffc0000,0x820820820,0x7df7c0000,0x7df7e0820,0,0,0⟩,⟨2162752,0xfc0000,0x249249249,0xd80000,0x249d89249,0,0,0⟩,⟨4325504,0x3f000fc0,0x82082082,0x3d000f40,0xbd082f42,0,0,0⟩,⟨8651008,0x0,0xd34d34d34,0x0,0xd34d34d34,0,0,0⟩,⟨17302016,0xfc003f03f,0x0,0xfc003f03f,0xfc003f03f,0,0,0⟩]
abbrev fn_95 (k : ℕ) (s : St) : Bool := !noptF 32441280 23724544 8716736 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_95 : List St := (inpw_95.sublists.filter (okRoot 0xfffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_95 : checkNode 32441280 23724544 8716736 0xfffffffff 0 0 4 [] inpw_95 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_95 : (rs_95).all (fn_95 4) = true := by decide +kernel
lemma sub_95 : SubRefute 32441280 4 :=
  prove_submat chk_95 (ball_nil) ok_95
def inpw_96 : List W := [⟨31,0xfffffff,0x2040810204081,0xfdfbf7e,0x204081fdfbf7e,0,0,0⟩,⟨992,0x7f0000000,0x3c78f1e3c78f1e,0x610000000,0x3c78f613c78f1e,1090519040,0,1090519040⟩,⟨31744,0xfffff800000000,0xc183060c183060,0x3e7cf800000000,0x3e7cfe0c183060,0,0,0⟩,⟨1057,0x3f80000007f,0x4081020408102,0x3e80000007d,0x40be82040817d,1074004032,0,1074004032⟩,⟨2114,0x1fc0000003f80,0x8102040810204,0x1ec0000003d80,0x9ec2040813d84,16781313,0,16781313⟩,⟨4228,0x1fc000,0x50a142850a1428,0x15c000,0x50a1428515d428,68719742976,0,68719742976⟩,⟨8456,0xfe00000,0xa142850a142850,0x5e00000,0xa1428505f42850,68719476801,0,68719476801⟩,⟨16912,0xfe0007f0000000,0x2040810204081,0xfc0007e0000000,0xfc040fe0204081,0,0,0⟩]
abbrev fn_96 (k : ℕ) (s : St) : Bool := !noptF 32767 19983 12784 0xffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev rs_96 : List St := (inpw_96.sublists.filter (okRoot 0xffffffffffffff 2233928386592 2303738382368 6)).map (fun l => ⟨0, Nat.sub 2303738382368 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_96 : checkNode 32767 19983 12784 0xffffffffffffff 2233928386592 2303738382368 6 [(22197,6),(23254,6),(26425,6),(27482,6),(29725,5),(30750,5),(20083,5)] inpw_96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_96 : (rs_96).all (fn_96 6) = true := by decide +kernel
lemma sub_96 : SubRefute 32767 6 :=
  prove_submat chk_96 (ball_cons sub_13 (ball_cons sub_14 (ball_cons sub_15 (ball_cons sub_16 (ball_cons sub_0 (ball_cons sub_1 (ball_cons sub_12 (ball_nil)))))))) ok_96
def inpw_97 : List W := [⟨31,0xfffffff,0x2040810204081,0xfdfbf7e,0x204081fdfbf7e,0,0,0⟩,⟨992,0x7f0000000,0x3c78f1e3c78f1e,0x610000000,0x3c78f613c78f1e,1090519040,0,1090519040⟩,⟨1015808,0xfffff800000000,0xc183060c183060,0x3e7cf800000000,0x3e7cfe0c183060,0,0,0⟩,⟨32801,0x3f80000007f,0x4081020408102,0x3e80000007d,0x40be82040817d,1074004032,0,1074004032⟩,⟨65602,0x3f80,0x48912244891224,0x2d80,0x48912244892da4,68719742976,0,68719742976⟩,⟨131204,0x1fc00001fc000,0x10204081020408,0x1dc00001dc000,0x11dc40811dc408,16781313,0,16781313⟩,⟨262408,0xfe00000,0xa142850a142850,0x5e00000,0xa1428505f42850,68719476801,0,68719476801⟩,⟨524816,0xfe0007f0000000,0x2040810204081,0xfc0007e0000000,0xfc040fe0204081,0,0,0⟩]
abbrev fn_97 (k : ℕ) (s : St) : Bool := !noptF 1016831 688655 328176 0xffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev rs_97 : List St := (inpw_97.sublists.filter (okRoot 0xffffffffffffff 2233928386592 2303738382368 6)).map (fun l => ⟨0, Nat.sub 2303738382368 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_97 : checkNode 1016831 688655 328176 0xffffffffffffff 2233928386592 2303738382368 6 [(623219,6),(721622,6),(820025,6),(918428,6),(884763,5),(983070,5),(688821,5)] inpw_97 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_97 : (rs_97).all (fn_97 6) = true := by decide +kernel
lemma sub_97 : SubRefute 1016831 6 :=
  prove_submat chk_97 (ball_cons sub_18 (ball_cons sub_20 (ball_cons sub_22 (ball_cons sub_25 (ball_cons sub_4 (ball_cons sub_5 (ball_cons sub_19 (ball_nil)))))))) ok_97
def inpw_98 : List W := [⟨31,0xfffff,0x210842108421,0xf7bde,0x2108421f7bde,73786976294838206464,0,73786976294838206464⟩,⟨31744,0x7fff00000,0xc6318c6318c6,0x673900000,0xc636739318c6,18295873486192640,0,18295873486192640⟩,⟨1015808,0x3fff800000000,0x318c6318c6318,0xe73800000000,0xe73e318c6318,4466765987840,0,4466765987840⟩,⟨33793,0xf801f0001f,0x0,0xf801f0001f,0xf801f0001f,18018797646778368,0,18018797646778368⟩,⟨67586,0x3e0003e0,0x1084210842108,0x2e0002e0,0x108422e8422e8,1152921574400065600,0,1152921574400065600⟩,⟨135172,0x1f0000007c00,0x421084210842,0x1d0000007400,0x5d1084217442,1153202979600334849,0,1153202979600334849⟩,⟨270344,0xf8000,0x294a5294a5294,0x58000,0x294a52945d294,262144,0,262144⟩,⟨540688,0x3e007c0000000,0x210842108421,0x3c00780000000,0x3c10f82108421,4722366482869645213696,0,4722366482869645213696⟩]
abbrev fn_98 (k : ℕ) (s : St) : Bool := !noptF 1047583 707599 339984 0x3ffffffffffff 153514389792333863454752 k s.ls s.pz s.ws
abbrev rs_98 : List St := (inpw_98.sublists.filter (okRoot 0x3ffffffffffff 153514389792333863454752 163109039154353639131168 7)).map (fun l => ⟨0, Nat.sub 163109039154353639131168 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_98 : checkNode 1047583 707599 339984 0x3ffffffffffff 153514389792333863454752 163109039154353639131168 7 [(912411,7),(979997,7),(1013790,7),(743446,6),(878618,6),(946204,6),(29725,5),(30750,5),(884763,5),(983070,5),(844825,5),(1047552,5),(506895,5)] inpw_98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_98 : (rs_98).all (fn_98 7) = true := by decide +kernel
lemma sub_98 : SubRefute 1047583 7 :=
  prove_submat chk_98 (ball_cons sub_59 (ball_cons sub_61 (ball_cons sub_63 (ball_cons sub_21 (ball_cons sub_24 (ball_cons sub_26 (ball_cons sub_0 (ball_cons sub_1 (ball_cons sub_4 (ball_cons sub_5 (ball_cons sub_23 (ball_cons sub_46 (ball_cons sub_54 (ball_nil)))))))))))))) ok_98
def inpw_99 : List W := [⟨19,0x3ff,0x210842108421,0x3de,0x2108421087de,4722366482869645213696,0,4722366482869645213696⟩,⟨608,0x7c00,0xc6318c6318c6,0x6400,0xc6318c6364c6,1073741824,0,1073741824⟩,⟨19456,0x3fff8000,0x0,0x3fff8000,0x3fff8000,18295874576977920,0,18295874576977920⟩,⟨622592,0xffc0000000,0x1084210842108,0xbdc0000000,0x108bdd0842108,1152925902670135360,0,1152925902670135360⟩,⟨19922944,0x3ff0000000000,0x2108421084210,0x1ef0000000000,0x1ef8421084210,1152921573326585857,0,1152921573326585857⟩,⟨1082401,0x7c00f801f,0x25294a5294a52,0x34006800d,0x252936526ca4d,18014467228958720,0,18014467228958720⟩,⟨2164802,0x1f0001f003e0,0x18c6318c6318c,0x130001300260,0x193631936326c,285873023221760,0,285873023221760⟩,⟨17318416,0x3e0f83e007c00,0x210842108421,0x3c0f03c007800,0x3c1f07c10f821,73786976294838206464,0,73786976294838206464⟩]
abbrev fn_99 (k : ℕ) (s : St) : Bool := !noptF 20565619 19451395 1114224 0x3ffffffffffff 153514389792333863454752 k s.ls s.pz s.ws
abbrev rs_99 : List St := (inpw_99.sublists.filter (okRoot 0x3ffffffffffff 153514389792333863454752 163109039154353639131168 7)).map (fun l => ⟨0, Nat.sub 163109039154353639131168 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_99 : checkNode 20565619 19451395 1114224 0x3ffffffffffff 153514389792333863454752 163109039154353639131168 7 [(642675,7),(19943027,7),(20546163,7),(623219,6),(19923571,6),(20545555,6),(608850,5),(17843761,5),(18383409,5),(19464786,5),(20083,5),(3247203,5),(20565600,5)] inpw_99 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_99 : (rs_99).all (fn_99 7) = true := by decide +kernel
lemma sub_99 : SubRefute 20565619 7 :=
  prove_submat chk_99 (ball_cons sub_55 (ball_cons sub_75 (ball_cons sub_76 (ball_cons sub_18 (ball_cons sub_33 (ball_cons sub_34 (ball_cons sub_2 (ball_cons sub_6 (ball_cons sub_7 (ball_cons sub_8 (ball_cons sub_12 (ball_cons sub_47 (ball_cons sub_77 (ball_nil)))))))))))))) ok_99
def inpw_100 : List W := [⟨21,0x3ff,0x210842108421,0x3de,0x2108421087de,4722366482869645213696,0,4722366482869645213696⟩,⟨672,0x7c00,0xc6318c6318c6,0x6400,0xc6318c6364c6,1073741824,0,1073741824⟩,⟨21504,0x1ff8000,0x1084210842108,0x17b8000,0x10842117ba108,1153202979600338944,0,1153202979600338944⟩,⟨688128,0xfffe000000,0x0,0xfffe000000,0xfffe000000,18018797646774336,0,18018797646774336⟩,⟨22020096,0x3ff0000000000,0x2108421084210,0x1ef0000000000,0x1ef8421084210,1152921573326585857,0,1152921573326585857⟩,⟨1082401,0x3e0f801f,0x25294a5294a52,0x1a06800d,0x252949b26ca4d,18014467228958720,0,18014467228958720⟩,⟨4329604,0x1f07c00003e0,0x18c6318c6318c,0x1304c0000260,0x19364d8c6326c,285873023221760,0,285873023221760⟩,⟨17318416,0x3e0f801f07c00,0x210842108421,0x3c0f001e07800,0x3c1f043e0f821,73786976294838206464,0,73786976294838206464⟩]
abbrev fn_100 (k : ℕ) (s : St) : Bool := !noptF 22730421 21677573 1052848 0x3ffffffffffff 153514389792333863454752 k s.ls s.pz s.ws
abbrev rs_100 : List St := (inpw_100.sublists.filter (okRoot 0x3ffffffffffff 153514389792333863454752 163109039154353639131168 7)).map (fun l => ⟨0, Nat.sub 163109039154353639131168 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_100 : checkNode 22730421 21677573 1052848 0x3ffffffffffff 153514389792333863454752 163109039154353639131168 7 [(710325,7),(22042293,7),(22708917,7),(22197,6),(22020789,6),(22041621,6),(676500,5),(17843761,5),(18383409,5),(20992660,5),(688821,5),(5412005,5),(22730400,5)] inpw_100 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_100 : (rs_100).all (fn_100 7) = true := by decide +kernel
lemma sub_100 : SubRefute 22730421 7 :=
  prove_submat chk_100 (ball_cons sub_56 (ball_cons sub_78 (ball_cons sub_79 (ball_cons sub_13 (ball_cons sub_35 (ball_cons sub_36 (ball_cons sub_3 (ball_cons sub_6 (ball_cons sub_7 (ball_cons sub_9 (ball_cons sub_19 (ball_cons sub_48 (ball_cons sub_80 (ball_nil)))))))))))))) ok_100
def inpw_101 : List W := [⟨22,0x3ff,0x210842108421,0x3de,0x2108421087de,4722366482869645213696,0,4722366482869645213696⟩,⟨704,0x7c00,0xc6318c6318c6,0x6400,0xc6318c6364c6,1073741824,0,1073741824⟩,⟨22528,0x1ff8000,0x1084210842108,0x17b8000,0x10842117ba108,1153202979600338944,0,1153202979600338944⟩,⟨720896,0x7fe000000,0x2108421084210,0x3de000000,0x21083df084210,1170935903116591168,0,1170935903116591168⟩,⟨23068672,0x3fff800000000,0x0,0x3fff800000000,0x3fff800000000,4467856769025,0,4467856769025⟩,⟨2164802,0xf8000f801f,0x25294a5294a52,0x680006800d,0x2526ca526ca4d,18018796555993088,0,18018796555993088⟩,⟨4329604,0x1f003e0003e0,0x18c6318c6318c,0x130026000260,0x1936326c6326c,281543696187392,0,281543696187392⟩,⟨17318416,0x3e007c1f07c00,0x210842108421,0x3c00781e07800,0x3c10f83e0f821,73786976294838206464,0,73786976294838206464⟩]
abbrev fn_101 (k : ℕ) (s : St) : Bool := !noptF 23812822 23742982 69840 0x3ffffffffffff 153514389792333863454752 k s.ls s.pz s.ws
abbrev rs_101 : List St := (inpw_101.sublists.filter (okRoot 0x3ffffffffffff 153514389792333863454752 163109039154353639131168 7)).map (fun l => ⟨0, Nat.sub 163109039154353639131168 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_101 : checkNode 23812822 23742982 69840 0x3ffffffffffff 153514389792333863454752 163109039154353639131168 7 [(744150,7),(23091926,7),(23790294,7),(23254,6),(721622,6),(743446,6),(608850,5),(676500,5),(19464786,5),(20992660,5),(23069398,5),(6494406,5),(23812800,5)] inpw_101 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_101 : (rs_101).all (fn_101 7) = true := by decide +kernel
lemma sub_101 : SubRefute 23812822 7 :=
  prove_submat chk_101 (ball_cons sub_57 (ball_cons sub_81 (ball_cons sub_82 (ball_cons sub_14 (ball_cons sub_20 (ball_cons sub_21 (ball_cons sub_2 (ball_cons sub_3 (ball_cons sub_8 (ball_cons sub_9 (ball_cons sub_37 (ball_cons sub_49 (ball_cons sub_83 (ball_nil)))))))))))))) ok_101
def inpw_102 : List W := [⟨25,0x3fff,0x2040810204081,0x3f7e,0x2040810207f7e,0,0,0⟩,⟨800,0x1fc000,0xc183060c18306,0x1e4000,0xc183060de4306,68719742976,0,68719742976⟩,⟨25600,0x7ffe00000,0x10204081020408,0x77ee00000,0x1020477ee20408,1074004032,0,1074004032⟩,⟨819200,0x1fff800000000,0x20408102040810,0x1bf7800000000,0x21bf7902040810,16781313,0,16781313⟩,⟨26214400,0xfe000000000000,0xc183060c183060,0x3e000000000000,0x3f83060c183060,68719476801,0,68719476801⟩,⟨1082401,0x3f80fe0007f,0x44891224489122,0x2e80ba0005d,0x448aea2ba8915d,0,0,0⟩,⟨8659208,0x3f80,0xb972e5cb972e5c,0x1180,0xb972e5cb9711dc,1090519040,0,1090519040⟩,⟨17318416,0xfffc07f01fc000,0x2040810204081,0xfdf807e01f8000,0xfdf80fe03f8081,0,0,0⟩]
abbrev fn_102 (k : ℕ) (s : St) : Bool := !noptF 27060025 17352201 9707824 0xffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev rs_102 : List St := (inpw_102.sublists.filter (okRoot 0xffffffffffffff 2233928386592 2303738382368 6)).map (fun l => ⟨0, Nat.sub 2303738382368 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_102 : checkNode 27060025 17352201 9707824 0xffffffffffffff 2233928386592 2303738382368 6 [(26425,6),(820025,6),(26240025,6),(27033625,6),(17843761,5),(18383409,5),(844825,5)] inpw_102 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_102 : (rs_102).all (fn_102 6) = true := by decide +kernel
lemma sub_102 : SubRefute 27060025 6 :=
  prove_submat chk_102 (ball_cons sub_15 (ball_cons sub_22 (ball_cons sub_38 (ball_cons sub_39 (ball_cons sub_6 (ball_cons sub_7 (ball_cons sub_23 (ball_nil)))))))) ok_102
def inpw_103 : List W := [⟨26,0x3fff,0x2040810204081,0x3f7e,0x2040810207f7e,0,0,0⟩,⟨832,0x1fc000,0xc183060c18306,0x1e4000,0xc183060de4306,68719738944,0,68719738944⟩,⟨26624,0x7ffe00000,0x10204081020408,0x77ee00000,0x1020477ee20408,1074008064,0,1074008064⟩,⟨851968,0x3f800000000,0x60c183060c1830,0x27800000000,0x60c27b060c1830,68719480833,0,68719480833⟩,⟨27262976,0xfffc0000000000,0x81020408102040,0x7efc0000000000,0x7efe0408102040,16777281,0,16777281⟩,⟨2164802,0x1fc000fe0007f,0x24489122448912,0x1b4000da0006d,0x25b4912da4896d,0,0,0⟩,⟨8659208,0x3f80,0xd9b366cd9b366c,0x980,0xd9b366cd9b09ec,1090519040,0,1090519040⟩,⟨17318416,0xfe03fff01fc000,0x2040810204081,0xfc03f7e01f8000,0xfc07f7e03f8081,0,0,0⟩]
abbrev fn_103 (k : ℕ) (s : St) : Bool := !noptF 28142426 19417610 8724816 0xffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev rs_103 : List St := (inpw_103.sublists.filter (okRoot 0xffffffffffffff 2233928386592 2303738382368 6)).map (fun l => ⟨0, Nat.sub 2303738382368 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_103 : checkNode 28142426 19417610 8724816 0xffffffffffffff 2233928386592 2303738382368 6 [(27482,6),(878618,6),(27263834,6),(28114970,6),(608850,5),(19464786,5),(27289626,5)] inpw_103 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_103 : (rs_103).all (fn_103 6) = true := by decide +kernel
lemma sub_103 : SubRefute 28142426 6 :=
  prove_submat chk_103 (ball_cons sub_16 (ball_cons sub_24 (ball_cons sub_40 (ball_cons sub_42 (ball_cons sub_2 (ball_cons sub_8 (ball_cons sub_41 (ball_nil)))))))) ok_103
def inpw_104 : List W := [⟨28,0x3fff,0x2040810204081,0x3f7e,0x2040810207f7e,0,0,0⟩,⟨896,0x1fc000,0xc183060c18306,0x1e4000,0xc183060de4306,68719738944,0,68719738944⟩,⟨28672,0xfe00000,0x3060c183060c18,0xce00000,0x3060c18ce60c18,68719480833,0,68719480833⟩,⟨917504,0x3fff0000000,0x40810204081020,0x2fdf0000000,0x4082fdf4081020,1074008064,0,1074008064⟩,⟨29360128,0xfffc0000000000,0x81020408102040,0x7efc0000000000,0x7efe0408102040,16777281,0,16777281⟩,⟨4329604,0x1fc07f000007f,0x142850a142850a,0x1d40750000075,0x15d45751428575,0,0,0⟩,⟨8659208,0x3f80,0xe9d3a74e9d3a74,0x580,0xe9d3a74e9d05f4,1090519040,0,1090519040⟩,⟨17318416,0xfe03f80fffc000,0x2040810204081,0xfc03f00fdf8000,0xfc07f01fdf8081,0,0,0⟩]
abbrev fn_104 (k : ℕ) (s : St) : Bool := !noptF 30307228 21643788 8663440 0xffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev rs_104 : List St := (inpw_104.sublists.filter (okRoot 0xffffffffffffff 2233928386592 2303738382368 6)).map (fun l => ⟨0, Nat.sub 2303738382368 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_104 : checkNode 30307228 21643788 8663440 0xffffffffffffff 2233928386592 2303738382368 6 [(918428,6),(946204,6),(29361052,6),(29388828,6),(676500,5),(20992660,5),(30277660,5)] inpw_104 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_104 : (rs_104).all (fn_104 6) = true := by decide +kernel
lemma sub_104 : SubRefute 30307228 6 :=
  prove_submat chk_104 (ball_cons sub_25 (ball_cons sub_26 (ball_cons sub_43 (ball_cons sub_44 (ball_cons sub_3 (ball_cons sub_9 (ball_cons sub_45 (ball_nil)))))))) ok_104
def inpw_105 : List W := [⟨31,0xfffffff,0x2040810204081,0xfdfbf7e,0x204081fdfbf7e,0,0,0⟩,⟨992,0x7f0000000,0x3c78f1e3c78f1e,0x610000000,0x3c78f613c78f1e,1090519040,0,1090519040⟩,⟨32505856,0xfffff800000000,0xc183060c183060,0x3e7cf800000000,0x3e7cfe0c183060,0,0,0⟩,⟨1048609,0x7f,0x44891224489122,0x5d,0x4489122448915d,68719742976,0,68719742976⟩,⟨2097218,0x3f800003f80,0x8102040810204,0x3d800003d80,0x813d840813d84,1074004032,0,1074004032⟩,⟨4194436,0x1fc00001fc000,0x10204081020408,0x1dc00001dc000,0x11dc40811dc408,16781313,0,16781313⟩,⟨8388872,0xfe00000,0xa142850a142850,0x5e00000,0xa1428505f42850,68719476801,0,68719476801⟩,⟨16777744,0xfe0007f0000000,0x2040810204081,0xfc0007e0000000,0xfc040fe0204081,0,0,0⟩]
abbrev fn_105 (k : ℕ) (s : St) : Bool := !noptF 32506879 23069199 9437680 0xffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev rs_105 : List St := (inpw_105.sublists.filter (okRoot 0xffffffffffffff 2233928386592 2303738382368 6)).map (fun l => ⟨0, Nat.sub 2303738382368 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_105 : checkNode 32506879 23069199 9437680 0xffffffffffffff 2233928386592 2303738382368 6 [(19923571,6),(22020789,6),(27263834,6),(29361052,6),(28311579,5),(30408733,5),(23069398,5)] inpw_105 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_105 : (rs_105).all (fn_105 6) = true := by decide +kernel
lemma sub_105 : SubRefute 32506879 6 :=
  prove_submat chk_105 (ball_cons sub_33 (ball_cons sub_35 (ball_cons sub_40 (ball_cons sub_43 (ball_cons sub_10 (ball_cons sub_11 (ball_cons sub_37 (ball_nil)))))))) ok_105
def inpw_106 : List W := [⟨31,0xfffff,0x210842108421,0xf7bde,0x2108421f7bde,73786976294838206464,0,73786976294838206464⟩,⟨31744,0x7fff00000,0xc6318c6318c6,0x673900000,0xc636739318c6,18295873486192640,0,18295873486192640⟩,⟨32505856,0x3fff800000000,0x318c6318c6318,0xe73800000000,0xe73e318c6318,4466765987840,0,4466765987840⟩,⟨1049601,0x1f0001f,0x1084210842108,0x1700017,0x1084211742117,1152925903727104000,0,1152925903727104000⟩,⟨2099202,0xf83e0003e0,0x0,0xf83e0003e0,0xf83e0003e0,18014468319739968,0,18014468319739968⟩,⟨4198404,0x1f0000007c00,0x421084210842,0x1d0000007400,0x5d1084217442,1153202979600334849,0,1153202979600334849⟩,⟨8396808,0xf8000,0x294a5294a5294,0x58000,0x294a52945d294,262144,0,262144⟩,⟨16793616,0x3e007c0000000,0x210842108421,0x3c00780000000,0x3c10f82108421,4722366482869645213696,0,4722366482869645213696⟩]
abbrev fn_106 (k : ℕ) (s : St) : Bool := !noptF 32537631 23088143 9449488 0x3ffffffffffff 153514389792333863454752 k s.ls s.pz s.ws
abbrev rs_106 : List St := (inpw_106.sublists.filter (okRoot 0x3ffffffffffff 153514389792333863454752 163109039154353639131168 7)).map (fun l => ⟨0, Nat.sub 163109039154353639131168 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_106 : checkNode 32537631 23088143 9449488 0x3ffffffffffff 153514389792333863454752 163109039154353639131168 7 [(28339227,7),(30438429,7),(31488030,7),(22041621,6),(26240025,6),(29388828,6),(29725,5),(30750,5),(28311579,5),(30408733,5),(27289626,5),(32537600,5),(15744015,5)] inpw_106 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_106 : (rs_106).all (fn_106 7) = true := by decide +kernel
lemma sub_106 : SubRefute 32537631 7 :=
  prove_submat chk_106 (ball_cons sub_86 (ball_cons sub_89 (ball_cons sub_92 (ball_cons sub_36 (ball_cons sub_38 (ball_cons sub_44 (ball_cons sub_0 (ball_cons sub_1 (ball_cons sub_10 (ball_cons sub_11 (ball_cons sub_41 (ball_cons sub_50 (ball_cons sub_72 (ball_nil)))))))))))))) ok_106
def inpw_107 : List W := [⟨31,0xfffff,0x210842108421,0xf7bde,0x2108421f7bde,73786976294838206464,0,73786976294838206464⟩,⟨1015808,0x7fff00000,0xc6318c6318c6,0x673900000,0xc636739318c6,18295873486192640,0,18295873486192640⟩,⟨32505856,0x3fff800000000,0x318c6318c6318,0xe73800000000,0xe73e318c6318,4466765987840,0,4466765987840⟩,⟨1081345,0x1f0001f,0x1084210842108,0x1700017,0x1084211742117,1152925903727104000,0,1152925903727104000⟩,⟨2162690,0xf8000003e0,0x421084210842,0xe8000003a0,0x42e884210ba2,1170935903133106240,0,1170935903133106240⟩,⟨4325380,0x1f003e007c00,0x0,0x1f003e007c00,0x1f003e007c00,281544786968577,0,281544786968577⟩,⟨8650760,0xf8000,0x294a5294a5294,0x58000,0x294a52945d294,262144,0,262144⟩,⟨17301520,0x3e007c0000000,0x210842108421,0x3c00780000000,0x3c10f82108421,4722366482869645213696,0,4722366482869645213696⟩]
abbrev fn_107 (k : ℕ) (s : St) : Bool := !noptF 33521695 23756815 9764880 0x3ffffffffffff 153514389792333863454752 k s.ls s.pz s.ws
abbrev rs_107 : List St := (inpw_107.sublists.filter (okRoot 0x3ffffffffffff 153514389792333863454752 163109039154353639131168 7)).map (fun l => ⟨0, Nat.sub 163109039154353639131168 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_107 : checkNode 33521695 23756815 9764880 0x3ffffffffffff 153514389792333863454752 163109039154353639131168 7 [(29196315,7),(31359005,7),(32440350,7),(20545555,6),(27033625,6),(28114970,6),(884763,5),(983070,5),(28311579,5),(30408733,5),(30277660,5),(33521664,5),(16220175,5)] inpw_107 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_107 : (rs_107).all (fn_107 7) = true := by decide +kernel
lemma sub_107 : SubRefute 33521695 7 :=
  prove_submat chk_107 (ball_cons sub_88 (ball_cons sub_90 (ball_cons sub_94 (ball_cons sub_34 (ball_cons sub_39 (ball_cons sub_42 (ball_cons sub_4 (ball_cons sub_5 (ball_cons sub_10 (ball_cons sub_11 (ball_cons sub_45 (ball_cons sub_51 (ball_cons sub_73 (ball_nil)))))))))))))) ok_107
def inpw_108 : List W := [⟨15,0xffffffff,0x0,0xffffffff,0xffffffff,1,0,1⟩,⟨480,0x0,0xf0f0f0f0f0f0f0f,0x0,0xf0f0f0f0f0f0f0f,262144,0,262144⟩,⟨15360,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,0,0,0⟩,⟨491520,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,0,0,0⟩,⟨33825,0xff00ff000000ff,0x101010101010101,0xfe00fe000000fe,0x1fe01fe010101fe,0,0,0⟩,⟨67650,0xff000000ff00,0x4242424242424242,0xbd000000bd00,0x4242bd424242bd42,4096,0,4096⟩,⟨135300,0xff00000000ff0000,0x1414141414141414,0xeb00000000eb0000,0xeb14141414eb1414,64,0,64⟩,⟨270600,0xff000000,0xa8a8a8a8a8a8a8a8,0x57000000,0xa8a8a8a857a8a8a8,1,0,1⟩]
abbrev fn_108 (k : ℕ) (s : St) : Bool := !noptF 507375 166927 340448 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_108 : List St := (inpw_108.sublists.filter (okRoot 0xffffffffffffffff 8521760 8521760 5)).map (fun l => ⟨0, Nat.sub 8521760 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_108 : checkNode 507375 166927 340448 0xffffffffffffffff 8521760 8521760 5 [(236768,5),(372075,5),(439725,5),(506895,5)] inpw_108 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_108 : (rs_108).all (fn_108 5) = true := by decide +kernel
lemma sub_108 : SubRefute 507375 5 :=
  prove_submat chk_108 (ball_cons sub_17 (ball_cons sub_52 (ball_cons sub_53 (ball_cons sub_54 (ball_nil))))) ok_108
def inpw_109 : List W := [⟨23,0x3ffff,0x41041041041041,0x3efbe,0x4104104107efbe,4722366764344621924352,0,4722366764344621924352⟩,⟨736,0xfc0000,0x38e38e38e38e38e,0xc40000,0x38e38e38ec4e38e,4398046511104,0,4398046511104⟩,⟨23552,0x3ffff000000,0x410410410410410,0x2fbef000000,0x41042fbef410410,302231454903727086895104,0,302231454903727086895104⟩,⟨753664,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,73786976294855245824,0,73786976294855245824⟩,⟨33825,0xfc003f00003f,0x82082082082082,0xf4003d00003d,0x82f420bd0820bd,1170940369899098112,0,1170940369899098112⟩,⟨67650,0xfc0000fc0,0x924924924924924,0x6c00006c0,0x9249246e49246e4,302232607825161900785728,0,302232607825161900785728⟩,⟨135300,0x3f00000003f000,0x618618618618618,0x27000000027000,0x627618618627618,73804990694421430273,0,73804990694421430273⟩,⟨541200,0xfc003f000fc0000,0x41041041041041,0xf8003e000f80000,0xf8107e041f81041,4722366482869645213696,0,4722366482869645213696⟩]
abbrev fn_109 (k : ℕ) (s : St) : Bool := !noptF 777975 708103 69872 0xfffffffffffffff 9824920946709367261104160 k s.ls s.pz s.ws
abbrev rs_109 : List St := (inpw_109.sublists.filter (okRoot 0xfffffffffffffff 9824920946709367261104160 10746007285177427608344673 8)).map (fun l => ⟨0, Nat.sub 10746007285177427608344673 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_109 : checkNode 777975 708103 69872 0xfffffffffffffff 9824920946709367261104160 10746007285177427608344673 8 [(642675,7),(710325,7),(744150,7),(22197,6),(23254,6),(623219,6),(721622,6),(743446,6),(777952,6),(608850,5),(676500,5),(20083,5),(236768,5),(688821,5)] inpw_109 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_109 : (rs_109).all (fn_109 8) = true := by decide +kernel
lemma sub_109 : SubRefute 777975 8 :=
  prove_submat chk_109 (ball_cons sub_55 (ball_cons sub_56 (ball_cons sub_57 (ball_cons sub_13 (ball_cons sub_14 (ball_cons sub_18 (ball_cons sub_20 (ball_cons sub_21 (ball_cons sub_58 (ball_cons sub_2 (ball_cons sub_3 (ball_cons sub_12 (ball_cons sub_17 (ball_cons sub_19 (ball_nil))))))))))))))) ok_109
def inpw_110 : List W := [⟨27,0x1fffff,0x102040810204081,0x1fbf7e,0x1020408103fbf7e,4722366482869645213696,0,4722366482869645213696⟩,⟨864,0xfe00000,0xe1c3870e1c3870e,0xe200000,0xe1c3870ee23870e,1153203048303034432,0,1153203048303034432⟩,⟨27648,0x1fffff0000000,0x1020408102040810,0x1bf7ef0000000,0x1021bf7ef2040810,281476067229696,0,281476067229696⟩,⟨884736,0x7ffe000000000000,0x60c183060c183060,0x1f3e000000000000,0x1f3f83060c183060,18014398509748224,0,18014398509748224⟩,⟨33825,0xfe0007f000007f,0x204081020408102,0xfa0007d000007d,0x2fa0817d040817d,4466766249984,0,4466766249984⟩,⟨67650,0x3f800003f80,0x2448912244891224,0x2d800002d80,0x244892da44892da4,1152921505680592896,0,1152921505680592896⟩,⟨270600,0x1fc000,0x58b162c58b162c58,0x9c000,0x58b162c58b09ec58,18018796572770305,0,18018796572770305⟩,⟨541200,0x7f01fc000fe00000,0x102040810204081,0x7e01f8000fc00000,0x7e03f8081fc04081,73786976294838206464,0,73786976294838206464⟩]
abbrev fn_110 (k : ℕ) (s : St) : Bool := !noptF 913275 577035 336240 0x7fffffffffffffff 153514389792333863454752 k s.ls s.pz s.ws
abbrev rs_110 : List St := (inpw_110.sublists.filter (okRoot 0x7fffffffffffffff 153514389792333863454752 163109039154284919658528 7)).map (fun l => ⟨0, Nat.sub 163109039154284919658528 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_110 : checkNode 913275 577035 336240 0x7fffffffffffffff 153514389792333863454752 163109039154284919658528 7 [(642675,7),(912411,7),(26425,6),(27482,6),(623219,6),(820025,6),(878618,6),(608850,5),(884763,5),(20083,5),(844825,5),(372075,5),(913248,5)] inpw_110 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_110 : (rs_110).all (fn_110 7) = true := by decide +kernel
lemma sub_110 : SubRefute 913275 7 :=
  prove_submat chk_110 (ball_cons sub_55 (ball_cons sub_59 (ball_cons sub_15 (ball_cons sub_16 (ball_cons sub_18 (ball_cons sub_22 (ball_cons sub_24 (ball_cons sub_2 (ball_cons sub_4 (ball_cons sub_12 (ball_cons sub_23 (ball_cons sub_52 (ball_cons sub_60 (ball_nil)))))))))))))) ok_110
def inpw_111 : List W := [⟨29,0x1fffff,0x102040810204081,0x1fbf7e,0x1020408103fbf7e,4722366482869645213696,0,4722366482869645213696⟩,⟨928,0xfe00000,0xe1c3870e1c3870e,0xe200000,0xe1c3870ee23870e,1152925971372834880,0,1152925971372834880⟩,⟨29696,0x3fff0000000,0x3060c183060c1830,0x27cf0000000,0x3060c27cf60c1830,18014399600001024,0,18014399600001024⟩,⟨950272,0x7ffffc0000000000,0x4081020408102040,0x3f7efc0000000000,0x3f7efe0408102040,4398046777344,0,4398046777344⟩,⟨33825,0x1fc07f000007f,0x204081020408102,0x1f407d000007d,0x205f417d040817d,281544769929216,0,281544769929216⟩,⟨135300,0xfe000000003f80,0x142850a142850a14,0xd6000000003580,0x14d650a142853594,1152921504623886336,0,1152921504623886336⟩,⟨270600,0x1fc000,0x68d1a3468d1a3468,0x5c000,0x68d1a3468d05f468,18295873486196737,0,18295873486196737⟩,⟨541200,0x7f0003f80fe00000,0x102040810204081,0x7e0003f00fc00000,0x7e0207f01fc04081,73786976294838206464,0,73786976294838206464⟩]
abbrev fn_111 (k : ℕ) (s : St) : Bool := !noptF 980925 706061 274864 0x7fffffffffffffff 153514389792333863454752 k s.ls s.pz s.ws
abbrev rs_111 : List St := (inpw_111.sublists.filter (okRoot 0x7fffffffffffffff 153514389792333863454752 163109039154284919658528 7)).map (fun l => ⟨0, Nat.sub 163109039154284919658528 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_111 : checkNode 980925 706061 274864 0x7fffffffffffffff 153514389792333863454752 163109039154284919658528 7 [(710325,7),(979997,7),(22197,6),(26425,6),(820025,6),(918428,6),(946204,6),(29725,5),(676500,5),(688821,5),(844825,5),(439725,5),(980896,5)] inpw_111 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_111 : (rs_111).all (fn_111 7) = true := by decide +kernel
lemma sub_111 : SubRefute 980925 7 :=
  prove_submat chk_111 (ball_cons sub_56 (ball_cons sub_61 (ball_cons sub_13 (ball_cons sub_15 (ball_cons sub_22 (ball_cons sub_25 (ball_cons sub_26 (ball_cons sub_0 (ball_cons sub_3 (ball_cons sub_19 (ball_cons sub_23 (ball_cons sub_53 (ball_cons sub_62 (ball_nil)))))))))))))) ok_111
def inpw_112 : List W := [⟨30,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,0,0,0⟩,⟨960,0xff000000,0xe0e0e0e0e0e0e0e,0xf1000000,0xe0e0e0ef10e0e0e,4722384778812924624960,0,4722384778812924624960⟩,⟨30720,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,4722366487267708502016,0,4722366487267708502016⟩,⟨983040,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,18014398509748224,0,18014398509748224⟩,⟨67650,0xff000000ff,0x4242424242424242,0xbd000000bd,0x424242bd424242bd,73787262167861428224,0,73787262167861428224⟩,⟨135300,0xff00000000ff00,0x1414141414141414,0xeb00000000eb00,0x14eb14141414eb14,1152921573326585856,0,1152921573326585856⟩,⟨270600,0xff0000,0xa8a8a8a8a8a8a8a8,0x570000,0xa8a8a8a8a857a8a8,74939897800535576577,0,74939897800535576577⟩,⟨541200,0xff00ff00ff000000,0x101010101010101,0xfe00fe00fe000000,0xfe01fe01fe010101,0,0,0⟩]
abbrev fn_112 (k : ℕ) (s : St) : Bool := !noptF 1014750 674318 340432 0xffffffffffffffff 153514389792333863454752 k s.ls s.pz s.ws
abbrev rs_112 : List St := (inpw_112.sublists.filter (okRoot 0xffffffffffffffff 153514389792333863454752 163109038868411896436768 7)).map (fun l => ⟨0, Nat.sub 163109038868411896436768 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_112 : checkNode 1014750 674318 340432 0xffffffffffffffff 153514389792333863454752 163109038868411896436768 7 [(744150,7),(1013790,7),(23254,6),(27482,6),(721622,6),(743446,6),(878618,6),(918428,6),(946204,6),(30750,5),(608850,5),(676500,5),(983070,5)] inpw_112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_112 : (rs_112).all (fn_112 7) = true := by decide +kernel
lemma sub_112 : SubRefute 1014750 7 :=
  prove_submat chk_112 (ball_cons sub_57 (ball_cons sub_63 (ball_cons sub_14 (ball_cons sub_16 (ball_cons sub_20 (ball_cons sub_21 (ball_cons sub_24 (ball_cons sub_25 (ball_cons sub_26 (ball_cons sub_1 (ball_cons sub_2 (ball_cons sub_3 (ball_cons sub_5 (ball_nil)))))))))))))) ok_112
def inpw_113 : List W := [⟨15,0xffffffff,0x0,0xffffffff,0xffffffff,1,0,1⟩,⟨480,0x0,0xf0f0f0f0f0f0f0f,0x0,0xf0f0f0f0f0f0f0f,262144,0,262144⟩,⟨15360,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,0,0,0⟩,⟨15728640,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,0,0,0⟩,⟨1049633,0xff000000ff,0x4141414141414141,0xbe000000be,0x414141be414141be,4096,0,4096⟩,⟨2099266,0xffff000000ff00,0x202020202020202,0xfdfd000000fd00,0x2fdfd020202fd02,0,0,0⟩,⟨4198532,0xff00000000ff0000,0x1414141414141414,0xeb00000000eb0000,0xeb14141414eb1414,64,0,64⟩,⟨8397064,0xff000000,0xa8a8a8a8a8a8a8a8,0x57000000,0xa8a8a8a857a8a8a8,1,0,1⟩]
abbrev fn_113 (k : ℕ) (s : St) : Bool := !noptF 15744495 6294543 9449952 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_113 : List St := (inpw_113.sublists.filter (okRoot 0xffffffffffffffff 8521760 8521760 5)).map (fun l => ⟨0, Nat.sub 8521760 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_113 : checkNode 15744495 6294543 9449952 0xffffffffffffffff 8521760 8521760 5 [(7347424,5),(11545963,5),(14694862,5),(15744015,5)] inpw_113 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_113 : (rs_113).all (fn_113 5) = true := by decide +kernel
lemma sub_113 : SubRefute 15744495 5 :=
  prove_submat chk_113 (ball_cons sub_27 (ball_cons sub_65 (ball_cons sub_69 (ball_cons sub_72 (ball_nil))))) ok_113
def inpw_114 : List W := [⟨15,0xffffffff,0x0,0xffffffff,0xffffffff,1,0,1⟩,⟨480,0x0,0xf0f0f0f0f0f0f0f,0x0,0xf0f0f0f0f0f0f0f,262144,0,262144⟩,⟨491520,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,0,0,0⟩,⟨15728640,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,0,0,0⟩,⟨1081377,0xff000000ff,0x4141414141414141,0xbe000000be,0x414141be414141be,4096,0,4096⟩,⟨2162754,0xff00000000ff00,0x1212121212121212,0xed00000000ed00,0x12ed12121212ed12,64,0,64⟩,⟨4325508,0xff00ff0000ff0000,0x404040404040404,0xfb00fb0000fb0000,0xfb04fb0404fb0404,0,0,0⟩,⟨8651016,0xff000000,0xa8a8a8a8a8a8a8a8,0x57000000,0xa8a8a8a857a8a8a8,1,0,1⟩]
abbrev fn_114 (k : ℕ) (s : St) : Bool := !noptF 16220655 6455311 9765344 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_114 : List St := (inpw_114.sublists.filter (okRoot 0xffffffffffffffff 8521760 8521760 5)).map (fun l => ⟨0, Nat.sub 8521760 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_114 : checkNode 16220655 6455311 9765344 0xffffffffffffffff 8521760 8521760 5 [(7569632,5),(14057901,5),(15139278,5),(16220175,5)] inpw_114 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_114 : (rs_114).all (fn_114 5) = true := by decide +kernel
lemma sub_114 : SubRefute 16220655 5 :=
  prove_submat chk_114 (ball_cons sub_28 (ball_cons sub_67 (ball_cons sub_70 (ball_cons sub_73 (ball_nil))))) ok_114
def inpw_115 : List W := [⟨15,0xffffff,0x0,0xffffff,0xffffff,4467839729729,0,4467839729729⟩,⟨15360,0xfff000000,0xc30c30c30c30c3,0xf3c000000,0xc30c3f3c0c30c3,1152921504606846976,0,1152921504606846976⟩,⟨491520,0xfff000000000,0x30c30c30c30c30c,0xcf3000000000,0x30ccf330c30c30c,18014398509481984,0,18014398509481984⟩,⟨15728640,0xfff000000000000,0xc30c30c30c30c30,0x3cf000000000000,0x3cfc30c30c30c30,281474976710656,0,281474976710656⟩,⟨1082369,0x3f03f00003f,0x410410410410410,0x2f02f00002f,0x41042f42f41042f,4398063288320,0,4398063288320⟩,⟨2164738,0x3f000fc0000fc0,0x104104104104104,0x3b000ec0000ec0,0x13b104ec4104ec4,68719738880,0,68719738880⟩,⟨4329476,0xfc0fc000003f000,0x41041041041041,0xf80f8000003e000,0xf81f8104107e041,1073745920,0,1073745920⟩,⟨8658952,0xfc0000,0xaaaaaaaaaaaaaaa,0x540000,0xaaaaaaaaa56aaaa,64,0,64⟩]
abbrev fn_115 (k : ℕ) (s : St) : Bool := !noptF 16235535 6458383 9777152 0xfffffffffffffff 37479099070394009632 k s.ls s.pz s.ws
abbrev rs_115 : List St := (inpw_115.sublists.filter (okRoot 0xfffffffffffffff 37479099070394009632 39821542762276591712 7)).map (fun l => ⟨0, Nat.sub 39821542762276591712 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_115 : checkNode 16235535 6458383 9777152 0xfffffffffffffff 37479099070394009632 39821542762276591712 7 [(16235520,7),(7576576,6),(11906059,6),(14070797,6),(15153166,6),(11906048,5),(14070784,5),(15153152,5),(506895,5),(15744015,5),(16220175,5)] inpw_115 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_115 : (rs_115).all (fn_115 7) = true := by decide +kernel
lemma sub_115 : SubRefute 16235535 7 :=
  prove_submat chk_115 (ball_cons sub_74 (ball_cons sub_29 (ball_cons sub_66 (ball_cons sub_68 (ball_cons sub_71 (ball_cons sub_30 (ball_cons sub_31 (ball_cons sub_32 (ball_cons sub_54 (ball_cons sub_72 (ball_cons sub_73 (ball_nil)))))))))))) ok_115
def inpw_116 : List W := [⟨23,0x3ffff,0x41041041041041,0x3efbe,0x4104104107efbe,4722366764344621924352,0,4722366764344621924352⟩,⟨736,0xfc0000,0x38e38e38e38e38e,0xc40000,0x38e38e38ec4e38e,4398046511104,0,4398046511104⟩,⟨23552,0x3ffff000000,0x410410410410410,0x2fbef000000,0x41042fbef410410,302231454903727086895104,0,302231454903727086895104⟩,⟨24117248,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,73786976294855245824,0,73786976294855245824⟩,⟨1049633,0x3f00003f,0x8a28a28a28a28a2,0x1d00001d,0x8a28a289d8a289d,302232607825161917304832,0,302232607825161917304832⟩,⟨2099266,0xfc0fc0000fc0,0x104104104104104,0xec0ec0000ec0,0x104ec4ec4104ec4,1170940369882579008,0,1170940369882579008⟩,⟨4198532,0x3f00000003f000,0x618618618618618,0x27000000027000,0x627618618627618,73804990694421430273,0,73804990694421430273⟩,⟨16794128,0xfc003f000fc0000,0x41041041041041,0xf8003e000f80000,0xf8107e041f81041,4722366482869645213696,0,4722366482869645213696⟩]
abbrev fn_116 (k : ℕ) (s : St) : Bool := !noptF 24141559 23088647 1052912 0xfffffffffffffff 9824920946709367261104160 k s.ls s.pz s.ws
abbrev rs_116 : List St := (inpw_116.sublists.filter (okRoot 0xfffffffffffffff 9824920946709367261104160 10746007285177427608344673 8)).map (fun l => ⟨0, Nat.sub 10746007285177427608344673 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_116 : checkNode 24141559 23088647 1052912 0xfffffffffffffff 9824920946709367261104160 10746007285177427608344673 8 [(19943027,7),(22042293,7),(23091926,7),(22197,6),(23254,6),(19923571,6),(22020789,6),(22041621,6),(24141536,6),(17843761,5),(20992660,5),(20083,5),(7347424,5),(23069398,5)] inpw_116 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_116 : (rs_116).all (fn_116 8) = true := by decide +kernel
lemma sub_116 : SubRefute 24141559 8 :=
  prove_submat chk_116 (ball_cons sub_75 (ball_cons sub_78 (ball_cons sub_81 (ball_cons sub_13 (ball_cons sub_14 (ball_cons sub_33 (ball_cons sub_35 (ball_cons sub_36 (ball_cons sub_84 (ball_cons sub_6 (ball_cons sub_9 (ball_cons sub_12 (ball_cons sub_27 (ball_cons sub_37 (ball_nil))))))))))))))) ok_116
def inpw_117 : List W := [⟨23,0x3ffff,0x41041041041041,0x3efbe,0x4104104107efbe,4722366764344621924352,0,4722366764344621924352⟩,⟨736,0xfc0000,0x38e38e38e38e38e,0xc40000,0x38e38e38ec4e38e,68719476736,0,68719476736⟩,⟨753664,0x3ffff000000,0x410410410410410,0x2fbef000000,0x41042fbef410410,302231454908056413929472,0,302231454908056413929472⟩,⟨24117248,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,73786976294855245824,0,73786976294855245824⟩,⟨1081377,0x3f00003f,0x8a28a28a28a28a2,0x1d00001d,0x8a28a289d8a289d,302232607825161917304832,0,302232607825161917304832⟩,⟨2162754,0xfc0000000fc0,0x514514514514514,0xac0000000ac0,0x514ad4514514ad4,73804995091394199616,0,73804995091394199616⟩,⟨4325508,0x3f000fc003f000,0x208208208208208,0x37000dc0037000,0x237208dc8237208,1170935972909809665,0,1170935972909809665⟩,⟨17302032,0xfc003f000fc0000,0x41041041041041,0xf8003e000f80000,0xf8107e041f81041,4722366482869645213696,0,4722366482869645213696⟩]
abbrev fn_117 (k : ℕ) (s : St) : Bool := !noptF 24871671 23757319 1114352 0xfffffffffffffff 9824920946709367261104160 k s.ls s.pz s.ws
abbrev rs_117 : List St := (inpw_117.sublists.filter (okRoot 0xfffffffffffffff 9824920946709367261104160 10746007285177427608344673 8)).map (fun l => ⟨0, Nat.sub 10746007285177427608344673 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_117 : checkNode 24871671 23757319 1114352 0xfffffffffffffff 9824920946709367261104160 10746007285177427608344673 8 [(20546163,7),(22708917,7),(23790294,7),(623219,6),(721622,6),(19923571,6),(20545555,6),(22020789,6),(24871648,6),(18383409,5),(19464786,5),(688821,5),(7569632,5),(23069398,5)] inpw_117 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117 : (rs_117).all (fn_117 8) = true := by decide +kernel
lemma sub_117 : SubRefute 24871671 8 :=
  prove_submat chk_117 (ball_cons sub_76 (ball_cons sub_79 (ball_cons sub_82 (ball_cons sub_18 (ball_cons sub_20 (ball_cons sub_33 (ball_cons sub_34 (ball_cons sub_35 (ball_cons sub_85 (ball_cons sub_7 (ball_cons sub_8 (ball_cons sub_19 (ball_cons sub_28 (ball_cons sub_37 (ball_nil))))))))))))))) ok_117
def inpw_118 : List W := [⟨23,0xfff,0x111111111111,0xeee,0x111111111eee,64,0,64⟩,⟨23552,0xfff000,0x222222222222,0xddd000,0x222222ddd222,4096,0,4096⟩,⟨753664,0xfff000000,0x444444444444,0xbbb000000,0x444bbb444444,262144,0,262144⟩,⟨24117248,0xfff000000000,0x888888888888,0x777000000000,0x777888888888,1,0,1⟩,⟨1082369,0xf00f00f,0x888888888888,0x7007007,0x888887887887,1,0,1⟩,⟨2164738,0xf0000f00f0,0x444444444444,0xb0000b00b0,0x44b4444b44b4,262144,0,262144⟩,⟨4329476,0xf00f0000f00,0x222222222222,0xd00d0000d00,0x2d22d2222d22,4096,0,4096⟩,⟨17317904,0xf00f00f00000,0x111111111111,0xe00e00e00000,0xe11e11e11111,64,0,64⟩]
abbrev fn_118 (k : ℕ) (s : St) : Bool := !noptF 24894487 23776263 1118224 0xffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_118 : List St := (inpw_118.sublists.filter (okRoot 0xffffffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_118 : checkNode 24894487 23776263 1118224 0xffffffffffff 8521760 8788065 7 [(743446,6),(7576576,6),(20545555,6),(22041621,6)] inpw_118 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_118 : (rs_118).all (fn_118 7) = true := by decide +kernel
lemma sub_118 : SubRefute 24894487 7 :=
  prove_submat chk_118 (ball_cons sub_21 (ball_cons sub_29 (ball_cons sub_34 (ball_cons sub_36 (ball_nil))))) ok_118
def inpw_119 : List W := [⟨736,0x3f,0x1c71c71c71c71c7,0x38,0x1c71c71c71c71f8,64,0,64⟩,⟨23552,0xffffc0,0x208208208208208,0xdf7dc0,0x208208208df7dc8,4398063288320,0,4398063288320⟩,⟨753664,0x3ffff000000,0x410410410410410,0x2fbef000000,0x41042fbef410410,68719738880,0,68719738880⟩,⟨24117248,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,1073745920,0,1073745920⟩,⟨1082400,0x3f000fc0,0x861861861861861,0x1e000780,0x86186185e8617a1,1152921504606846976,0,1152921504606846976⟩,⟨2164800,0xfc000003f000,0x492492492492492,0xb4000002d000,0x492b524924ad492,18014398509481984,0,18014398509481984⟩,⟨4329600,0x3f000fc0000000,0x30c30c30c30c30c,0x33000cc0000000,0x33330cccc30c30c,281474976710656,0,281474976710656⟩,⟨17318400,0xfc003f000fc003f,0x0,0xfc003f000fc003f,0xfc003f000fc003f,4467839729729,0,4467839729729⟩]
abbrev fn_119 (k : ℕ) (s : St) : Bool := !noptF 24895200 23776768 1118432 0xfffffffffffffff 37479099070394009632 k s.ls s.pz s.ws
abbrev rs_119 : List St := (inpw_119.sublists.filter (okRoot 0xfffffffffffffff 37479099070394009632 39821542762276591712 7)).map (fun l => ⟨0, Nat.sub 39821542762276591712 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_119 : checkNode 24895200 23776768 1118432 0xfffffffffffffff 37479099070394009632 39821542762276591712 7 [(7576800,7),(7576576,6),(777952,6),(24141536,6),(24871648,6),(236768,5),(7347424,5),(7569632,5),(20565600,5),(22730400,5),(23812800,5)] inpw_119 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_119 : (rs_119).all (fn_119 7) = true := by decide +kernel
lemma sub_119 : SubRefute 24895200 7 :=
  prove_submat chk_119 (ball_cons sub_64 (ball_cons sub_29 (ball_cons sub_58 (ball_cons sub_84 (ball_cons sub_85 (ball_cons sub_17 (ball_cons sub_27 (ball_cons sub_28 (ball_cons sub_77 (ball_cons sub_80 (ball_cons sub_83 (ball_nil)))))))))))) ok_119
def inpw_120 : List W := [⟨27,0x1fffff,0x102040810204081,0x1fbf7e,0x1020408103fbf7e,4722366482869645213696,0,4722366482869645213696⟩,⟨864,0xfe00000,0xe1c3870e1c3870e,0xe200000,0xe1c3870ee23870e,1153202980657299520,0,1153202980657299520⟩,⟨27648,0x1fffff0000000,0x1020408102040810,0x1bf7ef0000000,0x1021bf7ef2040810,281543712964608,0,281543712964608⟩,⟨28311552,0x7ffe000000000000,0x60c183060c183060,0x1f3e000000000000,0x1f3f83060c183060,18014398509748224,0,18014398509748224⟩,⟨1049633,0x7f000007f,0x2244891224489122,0x5d000005d,0x22448915d448915d,1152921573326585856,0,1152921573326585856⟩,⟨2099266,0xfe03f800003f80,0x408102040810204,0xf603d800003d80,0x4f613d840813d84,4399120257024,0,4399120257024⟩,⟨8397064,0x1fc000,0x58b162c58b162c58,0x9c000,0x58b162c58b09ec58,18018796572770305,0,18018796572770305⟩,⟨16794128,0x7f01fc000fe00000,0x102040810204081,0x7e01f8000fc00000,0x7e03f8081fc04081,73786976294838206464,0,73786976294838206464⟩]
abbrev fn_120 (k : ℕ) (s : St) : Bool := !noptF 28340091 18894347 9445744 0x7fffffffffffffff 153514389792333863454752 k s.ls s.pz s.ws
abbrev rs_120 : List St := (inpw_120.sublists.filter (okRoot 0x7fffffffffffffff 153514389792333863454752 163109039154284919658528 7)).map (fun l => ⟨0, Nat.sub 163109039154284919658528 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_120 : checkNode 28340091 18894347 9445744 0x7fffffffffffffff 153514389792333863454752 163109039154284919658528 7 [(19943027,7),(28339227,7),(26425,6),(27482,6),(19923571,6),(26240025,6),(27263834,6),(17843761,5),(28311579,5),(20083,5),(27289626,5),(11545963,5),(28340064,5)] inpw_120 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_120 : (rs_120).all (fn_120 7) = true := by decide +kernel
lemma sub_120 : SubRefute 28340091 7 :=
  prove_submat chk_120 (ball_cons sub_75 (ball_cons sub_86 (ball_cons sub_15 (ball_cons sub_16 (ball_cons sub_33 (ball_cons sub_38 (ball_cons sub_40 (ball_cons sub_6 (ball_cons sub_10 (ball_cons sub_12 (ball_cons sub_41 (ball_cons sub_65 (ball_cons sub_87 (ball_nil)))))))))))))) ok_120
def inpw_121 : List W := [⟨27,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,0,0,0⟩,⟨864,0xff000000,0xe0e0e0e0e0e0e0e,0xf1000000,0xe0e0e0ef10e0e0e,4722384778812924624960,0,4722384778812924624960⟩,⟨884736,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,4722366487267708502016,0,4722366487267708502016⟩,⟨28311552,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,18014398509748224,0,18014398509748224⟩,⟨1081377,0xff000000ff,0x4242424242424242,0xbd000000bd,0x424242bd424242bd,73787262167861428224,0,73787262167861428224⟩,⟨2162754,0xff00000000ff00,0x1414141414141414,0xeb00000000eb00,0x14eb14141414eb14,1152921573326585856,0,1152921573326585856⟩,⟨8651016,0xff0000,0xa8a8a8a8a8a8a8a8,0x570000,0xa8a8a8a8a857a8a8,74939897800535576577,0,74939897800535576577⟩,⟨17302032,0xff00ff00ff000000,0x101010101010101,0xfe00fe00fe000000,0xfe01fe01fe010101,0,0,0⟩]
abbrev fn_121 (k : ℕ) (s : St) : Bool := !noptF 29197179 19431947 9765232 0xffffffffffffffff 153514389792333863454752 k s.ls s.pz s.ws
abbrev rs_121 : List St := (inpw_121.sublists.filter (okRoot 0xffffffffffffffff 153514389792333863454752 163109038868411896436768 7)).map (fun l => ⟨0, Nat.sub 163109038868411896436768 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_121 : checkNode 29197179 19431947 9765232 0xffffffffffffffff 153514389792333863454752 163109038868411896436768 7 [(20546163,7),(29196315,7),(623219,6),(820025,6),(19923571,6),(20545555,6),(27033625,6),(27263834,6),(28114970,6),(884763,5),(18383409,5),(19464786,5),(28311579,5)] inpw_121 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_121 : (rs_121).all (fn_121 7) = true := by decide +kernel
lemma sub_121 : SubRefute 29197179 7 :=
  prove_submat chk_121 (ball_cons sub_76 (ball_cons sub_88 (ball_cons sub_18 (ball_cons sub_22 (ball_cons sub_33 (ball_cons sub_34 (ball_cons sub_39 (ball_cons sub_40 (ball_cons sub_42 (ball_cons sub_4 (ball_cons sub_7 (ball_cons sub_8 (ball_cons sub_10 (ball_nil)))))))))))))) ok_121
def inpw_122 : List W := [⟨27,0x3ffff,0x41041041041041,0x3efbe,0x4104104107efbe,4722366482869645213696,0,4722366482869645213696⟩,⟨27648,0xffffc0000,0x82082082082082,0xf7df40000,0x82082f7df42082,1170940369899098112,0,1170940369899098112⟩,⟨884736,0xfff000000000,0x30c30c30c30c30c,0xcf3000000000,0x30ccf330c30c30c,302232607825162974265408,0,302232607825162974265408⟩,⟨28311552,0xfff000000000000,0xc30c30c30c30c30,0x3cf000000000000,0x3cfc30c30c30c30,73804990693347950593,0,73804990693347950593⟩,⟨1082369,0x3f000fc003f,0x410410410410410,0x2f000bc002f,0x41042f410bd042f,302231454908055340449792,0,302231454908055340449792⟩,⟨2164738,0x3f00003f000fc0,0x104104104104104,0x3b00003b000ec0,0x13b10413b104ec4,73786976364631425024,0,73786976364631425024⟩,⟨8658952,0x3f000,0xaaaaaaaaaaaaaaa,0x15000,0xaaaaaaaaaa95aaa,16777216,0,16777216⟩,⟨17317904,0xfc0fc0fc0000000,0x41041041041041,0xf80f80f80000000,0xf81f81f81041041,4722366764344621924352,0,4722366764344621924352⟩]
abbrev fn_122 (k : ℕ) (s : St) : Bool := !noptF 29223963 19450891 9773072 0xfffffffffffffff 9824920946709367261104160 k s.ls s.pz s.ws
abbrev rs_122 : List St := (inpw_122.sublists.filter (okRoot 0xfffffffffffffff 9824920946709367261104160 10746007285177427608344673 8)).map (fun l => ⟨0, Nat.sub 10746007285177427608344673 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_122 : checkNode 29223963 19450891 9773072 0xfffffffffffffff 9824920946709367261104160 10746007285177427608344673 8 [(912411,7),(28339227,7),(29196315,7),(878618,6),(20545555,6),(26240025,6),(27033625,6),(28114970,6),(11906059,6),(884763,5),(28311579,5),(844825,5),(11906048,5),(27289626,5)] inpw_122 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_122 : (rs_122).all (fn_122 8) = true := by decide +kernel
lemma sub_122 : SubRefute 29223963 8 :=
  prove_submat chk_122 (ball_cons sub_59 (ball_cons sub_86 (ball_cons sub_88 (ball_cons sub_24 (ball_cons sub_34 (ball_cons sub_38 (ball_cons sub_39 (ball_cons sub_42 (ball_cons sub_66 (ball_cons sub_4 (ball_cons sub_10 (ball_cons sub_23 (ball_cons sub_30 (ball_cons sub_41 (ball_nil))))))))))))))) ok_122
def inpw_123 : List W := [⟨864,0xff,0x707070707070707,0xf8,0x7070707070707f8,1,0,1⟩,⟨27648,0xffffff00,0x808080808080808,0xf7f7f700,0x8080808f7f7f708,0,0,0⟩,⟨884736,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,262144,0,262144⟩,⟨28311552,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,64,0,64⟩,⟨1082400,0xff0000ff00,0x4141414141414141,0xbe0000be00,0x414141be4141be41,0,0,0⟩,⟨2164800,0xff000000ff0000,0x1212121212121212,0xed000000ed0000,0x12ed121212ed1212,0,0,0⟩,⟨8659200,0x0,0xacacacacacacacac,0x0,0xacacacacacacacac,4096,0,4096⟩,⟨17318400,0xff00ff00ff0000ff,0x0,0xff00ff00ff0000ff,0xff00ff00ff0000ff,1,0,1⟩]
abbrev fn_123 (k : ℕ) (s : St) : Bool := !noptF 29224800 19451392 9773408 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_123 : List St := (inpw_123.sublists.filter (okRoot 0xffffffffffffffff 8521760 8521760 5)).map (fun l => ⟨0, Nat.sub 8521760 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_123 : checkNode 29224800 19451392 9773408 0xffffffffffffffff 8521760 8521760 5 [(11906048,5),(913248,5),(20565600,5),(28340064,5)] inpw_123 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_123 : (rs_123).all (fn_123 5) = true := by decide +kernel
lemma sub_123 : SubRefute 29224800 5 :=
  prove_submat chk_123 (ball_cons sub_30 (ball_cons sub_60 (ball_cons sub_77 (ball_cons sub_87 (ball_nil))))) ok_123
def inpw_124 : List W := [⟨29,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,0,0,0⟩,⟨928,0xff000000,0xe0e0e0e0e0e0e0e,0xf1000000,0xe0e0e0ef10e0e0e,4722384778812924624960,0,4722384778812924624960⟩,⟨29696,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,4722366487267708502016,0,4722366487267708502016⟩,⟨30408704,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,18014398509748224,0,18014398509748224⟩,⟨1049633,0xff000000ff,0x4242424242424242,0xbd000000bd,0x424242bd424242bd,73787262167861428224,0,73787262167861428224⟩,⟨4198532,0xff00000000ff00,0x1414141414141414,0xeb00000000eb00,0x14eb14141414eb14,1152921573326585856,0,1152921573326585856⟩,⟨8397064,0xff0000,0xa8a8a8a8a8a8a8a8,0x570000,0xa8a8a8a8a857a8a8,74939897800535576577,0,74939897800535576577⟩,⟨16794128,0xff00ff00ff000000,0x101010101010101,0xfe00fe00fe000000,0xfe01fe01fe010101,0,0,0⟩]
abbrev fn_124 (k : ℕ) (s : St) : Bool := !noptF 30439357 20989453 9449904 0xffffffffffffffff 153514389792333863454752 k s.ls s.pz s.ws
abbrev rs_124 : List St := (inpw_124.sublists.filter (okRoot 0xffffffffffffffff 153514389792333863454752 163109038868411896436768 7)).map (fun l => ⟨0, Nat.sub 163109038868411896436768 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_124 : checkNode 30439357 20989453 9449904 0xffffffffffffffff 153514389792333863454752 163109038868411896436768 7 [(22042293,7),(30438429,7),(22197,6),(26425,6),(22020789,6),(22041621,6),(26240025,6),(29361052,6),(29388828,6),(29725,5),(17843761,5),(20992660,5),(30408733,5)] inpw_124 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_124 : (rs_124).all (fn_124 7) = true := by decide +kernel
lemma sub_124 : SubRefute 30439357 7 :=
  prove_submat chk_124 (ball_cons sub_78 (ball_cons sub_89 (ball_cons sub_13 (ball_cons sub_15 (ball_cons sub_35 (ball_cons sub_36 (ball_cons sub_38 (ball_cons sub_43 (ball_cons sub_44 (ball_cons sub_0 (ball_cons sub_6 (ball_cons sub_9 (ball_cons sub_11 (ball_nil)))))))))))))) ok_124
def inpw_125 : List W := [⟨29,0x1fffff,0x102040810204081,0x1fbf7e,0x1020408103fbf7e,4722366482869645213696,0,4722366482869645213696⟩,⟨928,0xfe00000,0xe1c3870e1c3870e,0xe200000,0xe1c3870ee23870e,1153202980657299520,0,1153202980657299520⟩,⟨950272,0x1fffff0000000,0x1020408102040810,0x1bf7ef0000000,0x1021bf7ef2040810,281543712964608,0,281543712964608⟩,⟨30408704,0x7ffe000000000000,0x60c183060c183060,0x1f3e000000000000,0x1f3f83060c183060,18014398509748224,0,18014398509748224⟩,⟨1081377,0x7f000007f,0x2244891224489122,0x5d000005d,0x22448915d448915d,1152921573326585856,0,1152921573326585856⟩,⟨4325508,0xfe03f800003f80,0x408102040810204,0xf603d800003d80,0x4f613d840813d84,4399120257024,0,4399120257024⟩,⟨8651016,0x1fc000,0x58b162c58b162c58,0x9c000,0x58b162c58b09ec58,18018796572770305,0,18018796572770305⟩,⟨17302032,0x7f01fc000fe00000,0x102040810204081,0x7e01f8000fc00000,0x7e03f8081fc04081,73786976294838206464,0,73786976294838206464⟩]
abbrev fn_125 (k : ℕ) (s : St) : Bool := !noptF 31359933 21660173 9699760 0x7fffffffffffffff 153514389792333863454752 k s.ls s.pz s.ws
abbrev rs_125 : List St := (inpw_125.sublists.filter (okRoot 0x7fffffffffffffff 153514389792333863454752 163109039154284919658528 7)).map (fun l => ⟨0, Nat.sub 163109039154284919658528 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_125 : checkNode 31359933 21660173 9699760 0x7fffffffffffffff 153514389792333863454752 163109039154284919658528 7 [(22708917,7),(31359005,7),(820025,6),(918428,6),(22020789,6),(27033625,6),(29361052,6),(18383409,5),(30408733,5),(688821,5),(30277660,5),(14057901,5),(31359904,5)] inpw_125 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_125 : (rs_125).all (fn_125 7) = true := by decide +kernel
lemma sub_125 : SubRefute 31359933 7 :=
  prove_submat chk_125 (ball_cons sub_79 (ball_cons sub_90 (ball_cons sub_22 (ball_cons sub_25 (ball_cons sub_35 (ball_cons sub_39 (ball_cons sub_43 (ball_cons sub_7 (ball_cons sub_11 (ball_cons sub_19 (ball_cons sub_45 (ball_cons sub_67 (ball_cons sub_91 (ball_nil)))))))))))))) ok_125
def inpw_126 : List W := [⟨29,0x3ffff,0x41041041041041,0x3efbe,0x4104104107efbe,4722366482869645213696,0,4722366482869645213696⟩,⟨29696,0x3ffc0000,0x186186186186186,0x39e40000,0x1861861b9e46186,302232607825230620004352,0,302232607825230620004352⟩,⟨950272,0xffffc0000000,0x208208208208208,0xdf7dc0000000,0x208df7dc8208208,1170940302253359168,0,1170940302253359168⟩,⟨30408704,0xfff000000000000,0xc30c30c30c30c30,0x3cf000000000000,0x3cfc30c30c30c30,73804990693347950593,0,73804990693347950593⟩,⟨1082369,0xfc0fc003f,0x410410410410410,0xbc0bc002f,0x410410bd0bd042f,302231454908055340449792,0,302231454908055340449792⟩,⟨4329476,0x3f03f000000fc0,0x82082082082082,0x3d03d000000f40,0xbd0bd082082f42,73786976364631425024,0,73786976364631425024⟩,⟨8658952,0x3f000,0xb2cb2cb2cb2cb2c,0x13000,0xb2cb2cb2cb13b2c,16777216,0,16777216⟩,⟨17317904,0xfc0fc003f000000,0x41041041041041,0xf80f8003e000000,0xf81f8107e041041,4722366764344621924352,0,4722366764344621924352⟩]
abbrev fn_126 (k : ℕ) (s : St) : Bool := !noptF 31388701 21677069 9711632 0xfffffffffffffff 9824920946709367261104160 k s.ls s.pz s.ws
abbrev rs_126 : List St := (inpw_126.sublists.filter (okRoot 0xfffffffffffffff 9824920946709367261104160 10746007285177427608344673 8)).map (fun l => ⟨0, Nat.sub 10746007285177427608344673 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_126 : checkNode 31388701 21677069 9711632 0xfffffffffffffff 9824920946709367261104160 10746007285177427608344673 8 [(979997,7),(30438429,7),(31359005,7),(946204,6),(22041621,6),(26240025,6),(27033625,6),(29388828,6),(14070797,6),(29725,5),(30408733,5),(844825,5),(14070784,5),(30277660,5)] inpw_126 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_126 : (rs_126).all (fn_126 8) = true := by decide +kernel
lemma sub_126 : SubRefute 31388701 8 :=
  prove_submat chk_126 (ball_cons sub_61 (ball_cons sub_89 (ball_cons sub_90 (ball_cons sub_26 (ball_cons sub_36 (ball_cons sub_38 (ball_cons sub_39 (ball_cons sub_44 (ball_cons sub_68 (ball_cons sub_0 (ball_cons sub_11 (ball_cons sub_23 (ball_cons sub_31 (ball_cons sub_45 (ball_nil))))))))))))))) ok_126
def inpw_127 : List W := [⟨928,0xff,0x707070707070707,0xf8,0x7070707070707f8,1,0,1⟩,⟨29696,0xffff00,0x1818181818181818,0xe7e700,0x1818181818e7e718,262144,0,262144⟩,⟨950272,0xffffff000000,0x2020202020202020,0xdfdfdf000000,0x2020dfdfdf202020,0,0,0⟩,⟨30408704,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,64,0,64⟩,⟨1082400,0xff00ff00,0x4141414141414141,0xbe00be00,0x41414141be41be41,0,0,0⟩,⟨4329600,0xff00ff00000000,0xa0a0a0a0a0a0a0a,0xf500f500000000,0xaf50af50a0a0a0a,0,0,0⟩,⟨8659200,0x0,0xb4b4b4b4b4b4b4b4,0x0,0xb4b4b4b4b4b4b4b4,4096,0,4096⟩,⟨17318400,0xff00ff0000ff00ff,0x0,0xff00ff0000ff00ff,0xff00ff0000ff00ff,1,0,1⟩]
abbrev fn_127 (k : ℕ) (s : St) : Bool := !noptF 31389600 21677568 9712032 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_127 : List St := (inpw_127.sublists.filter (okRoot 0xffffffffffffffff 8521760 8521760 5)).map (fun l => ⟨0, Nat.sub 8521760 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_127 : checkNode 31389600 21677568 9712032 0xffffffffffffffff 8521760 8521760 5 [(14070784,5),(980896,5),(22730400,5),(31359904,5)] inpw_127 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_127 : (rs_127).all (fn_127 5) = true := by decide +kernel
lemma sub_127 : SubRefute 31389600 5 :=
  prove_submat chk_127 (ball_cons sub_31 (ball_cons sub_62 (ball_cons sub_80 (ball_cons sub_91 (ball_nil))))) ok_127
def inpw_128 : List W := [⟨30,0x1fffff,0x102040810204081,0x1fbf7e,0x1020408103fbf7e,4722366482869645213696,0,4722366482869645213696⟩,⟨960,0xfe00000,0xe1c3870e1c3870e,0xe200000,0xe1c3870ee23870e,1152925971372834880,0,1152925971372834880⟩,⟨30720,0x3fff0000000,0x3060c183060c1830,0x27cf0000000,0x3060c27cf60c1830,18014399600001024,0,18014399600001024⟩,⟨31457280,0x7ffffc0000000000,0x4081020408102040,0x3f7efc0000000000,0x3f7efe0408102040,4398046777344,0,4398046777344⟩,⟨2099266,0x1fc07f000007f,0x204081020408102,0x1f407d000007d,0x205f417d040817d,281544769929216,0,281544769929216⟩,⟨4198532,0xfe000000003f80,0x142850a142850a14,0xd6000000003580,0x14d650a142853594,1152921504623886336,0,1152921504623886336⟩,⟨8397064,0x1fc000,0x68d1a3468d1a3468,0x5c000,0x68d1a3468d05f468,18295873486196737,0,18295873486196737⟩,⟨16794128,0x7f0003f80fe00000,0x102040810204081,0x7e0003f00fc00000,0x7e0207f01fc04081,73786976294838206464,0,73786976294838206464⟩]
abbrev fn_128 (k : ℕ) (s : St) : Bool := !noptF 31488990 23087630 8401360 0x7fffffffffffffff 153514389792333863454752 k s.ls s.pz s.ws
abbrev rs_128 : List St := (inpw_128.sublists.filter (okRoot 0x7fffffffffffffff 153514389792333863454752 163109039154284919658528 7)).map (fun l => ⟨0, Nat.sub 163109039154284919658528 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_128 : checkNode 31488990 23087630 8401360 0x7fffffffffffffff 153514389792333863454752 163109039154284919658528 7 [(23091926,7),(31488030,7),(23254,6),(27482,6),(27263834,6),(29361052,6),(29388828,6),(30750,5),(20992660,5),(23069398,5),(27289626,5),(14694862,5),(31488960,5)] inpw_128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_128 : (rs_128).all (fn_128 7) = true := by decide +kernel
lemma sub_128 : SubRefute 31488990 7 :=
  prove_submat chk_128 (ball_cons sub_81 (ball_cons sub_92 (ball_cons sub_14 (ball_cons sub_16 (ball_cons sub_40 (ball_cons sub_43 (ball_cons sub_44 (ball_cons sub_1 (ball_cons sub_9 (ball_cons sub_37 (ball_cons sub_41 (ball_cons sub_69 (ball_cons sub_93 (ball_nil)))))))))))))) ok_128
def inpw_129 : List W := [⟨30,0x1fffff,0x102040810204081,0x1fbf7e,0x1020408103fbf7e,4722366482869645213696,0,4722366482869645213696⟩,⟨960,0xfe00000,0xe1c3870e1c3870e,0xe200000,0xe1c3870ee23870e,1152925903727099968,0,1152925903727099968⟩,⟨983040,0x3fff0000000,0x3060c183060c1830,0x27cf0000000,0x3060c27cf60c1830,18014467245735936,0,18014467245735936⟩,⟨31457280,0x7ffffc0000000000,0x4081020408102040,0x3f7efc0000000000,0x3f7efe0408102040,4398046777344,0,4398046777344⟩,⟨2162754,0x1fc000000007f,0x1224489122448912,0x1b4000000006d,0x1225b4912244896d,1152921573326585856,0,1152921573326585856⟩,⟨4325508,0xfe0007f0003f80,0x408102040810204,0xf60007b0003d80,0x4f61027b0813d84,281476067229696,0,281476067229696⟩,⟨8651016,0x1fc000,0x68d1a3468d1a3468,0x5c000,0x68d1a3468d05f468,18295873486196737,0,18295873486196737⟩,⟨17302032,0x7f0003f80fe00000,0x102040810204081,0x7e0003f00fc00000,0x7e0207f01fc04081,73786976294838206464,0,73786976294838206464⟩]
abbrev fn_129 (k : ℕ) (s : St) : Bool := !noptF 32441310 23724558 8716752 0x7fffffffffffffff 153514389792333863454752 k s.ls s.pz s.ws
abbrev rs_129 : List St := (inpw_129.sublists.filter (okRoot 0x7fffffffffffffff 153514389792333863454752 163109039154284919658528 7)).map (fun l => ⟨0, Nat.sub 163109039154284919658528 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_129 : checkNode 32441310 23724558 8716752 0x7fffffffffffffff 153514389792333863454752 163109039154284919658528 7 [(23790294,7),(32440350,7),(721622,6),(918428,6),(27263834,6),(28114970,6),(29361052,6),(983070,5),(19464786,5),(23069398,5),(30277660,5),(15139278,5),(32441280,5)] inpw_129 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_129 : (rs_129).all (fn_129 7) = true := by decide +kernel
lemma sub_129 : SubRefute 32441310 7 :=
  prove_submat chk_129 (ball_cons sub_82 (ball_cons sub_94 (ball_cons sub_20 (ball_cons sub_25 (ball_cons sub_40 (ball_cons sub_42 (ball_cons sub_43 (ball_cons sub_5 (ball_cons sub_8 (ball_cons sub_37 (ball_cons sub_45 (ball_cons sub_70 (ball_cons sub_95 (ball_nil)))))))))))))) ok_129
def inpw_130 : List W := [⟨30,0x3ffff,0x41041041041041,0x3efbe,0x4104104107efbe,73786976294838206464,0,73786976294838206464⟩,⟨30720,0x3ffc0000,0x186186186186186,0x39e40000,0x1861861b9e46186,302232607825230620004352,0,302232607825230620004352⟩,⟨983040,0x3ffc0000000,0x618618618618618,0x279c0000000,0x6186279d8618618,4722384501666201206848,0,4722384501666201206848⟩,⟨31457280,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,1170935904207110145,0,1170935904207110145⟩,⟨2164738,0xfc0000fc003f,0x208208208208208,0xdc0000dc0037,0x208dc8208dc8237,302231454908056413929472,0,302231454908056413929472⟩,⟨4329476,0x3f000fc0000fc0,0x82082082082082,0x3d000f40000f40,0xbd082f42082f42,4722366482938381467648,0,4722366482938381467648⟩,⟨8658952,0x3f000,0xd34d34d34d34d34,0xb000,0xd34d34d34d0bd34,262144,0,262144⟩,⟨17317904,0xfc003f03f000000,0x41041041041041,0xf8003e03e000000,0xf8107e07e041041,73787257769814917120,0,73787257769814917120⟩]
abbrev fn_130 (k : ℕ) (s : St) : Bool := !noptF 32471070 23742478 8728592 0xfffffffffffffff 9824920946709367261104160 k s.ls s.pz s.ws
abbrev rs_130 : List St := (inpw_130.sublists.filter (okRoot 0xfffffffffffffff 9824920946709367261104160 10746007285177427608344673 8)).map (fun l => ⟨0, Nat.sub 10746007285177427608344673 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_130 : checkNode 32471070 23742478 8728592 0xfffffffffffffff 9824920946709367261104160 10746007285177427608344673 8 [(1013790,7),(31488030,7),(32440350,7),(743446,6),(878618,6),(946204,6),(28114970,6),(29388828,6),(15153166,6),(30750,5),(983070,5),(15153152,5),(27289626,5),(30277660,5)] inpw_130 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_130 : (rs_130).all (fn_130 8) = true := by decide +kernel
lemma sub_130 : SubRefute 32471070 8 :=
  prove_submat chk_130 (ball_cons sub_63 (ball_cons sub_92 (ball_cons sub_94 (ball_cons sub_21 (ball_cons sub_24 (ball_cons sub_26 (ball_cons sub_42 (ball_cons sub_44 (ball_cons sub_71 (ball_cons sub_1 (ball_cons sub_5 (ball_cons sub_32 (ball_cons sub_41 (ball_cons sub_45 (ball_nil))))))))))))))) ok_130
def inpw_131 : List W := [⟨960,0xff,0x707070707070707,0xf8,0x7070707070707f8,1,0,1⟩,⟨30720,0xffff00,0x1818181818181818,0xe7e700,0x1818181818e7e718,262144,0,262144⟩,⟨983040,0xffff000000,0x6060606060606060,0x9f9f000000,0x6060609f9f606060,4096,0,4096⟩,⟨31457280,0xffffff0000000000,0x8080808080808080,0x7f7f7f0000000000,0x7f7f7f8080808080,0,0,0⟩,⟨2164800,0xff000000ff00,0x2121212121212121,0xde000000de00,0x2121de212121de21,0,0,0⟩,⟨4329600,0xff0000ff000000,0xa0a0a0a0a0a0a0a,0xf50000f5000000,0xaf50a0af50a0a0a,0,0,0⟩,⟨8659200,0x0,0xd4d4d4d4d4d4d4d4,0x0,0xd4d4d4d4d4d4d4d4,64,0,64⟩,⟨17318400,0xff0000ff00ff00ff,0x0,0xff0000ff00ff00ff,0xff0000ff00ff00ff,1,0,1⟩]
abbrev fn_131 (k : ℕ) (s : St) : Bool := !noptF 32472000 23742976 8729024 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_131 : List St := (inpw_131.sublists.filter (okRoot 0xffffffffffffffff 8521760 8521760 5)).map (fun l => ⟨0, Nat.sub 8521760 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_131 : checkNode 32472000 23742976 8729024 0xffffffffffffffff 8521760 8521760 5 [(15153152,5),(23812800,5),(31488960,5),(32441280,5)] inpw_131 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_131 : (rs_131).all (fn_131 5) = true := by decide +kernel
lemma sub_131 : SubRefute 32472000 5 :=
  prove_submat chk_131 (ball_cons sub_32 (ball_cons sub_83 (ball_cons sub_93 (ball_cons sub_95 (ball_nil))))) ok_131
def inpw_132 : List W := [⟨31,0xfffffffff,0x40201008040201008040201,0xff7fbfdfe,0x40201008040201ff7fbfdfe,22300745198530623141535718272648361505980416,0,22300745198530623141535718272648361505980416⟩,⟨992,0x1ff000000000,0x783c1e0f0783c1e0f0783c1e,0x1e1000000000,0x783c1e0f0783de10f0783c1e,348534235087958655341673127001352000503872,0,348534235087958655341673127001352000503872⟩,⟨31744,0xffffffe00000000000,0x180c06030180c06030180c060,0xcfe7f3e00000000000,0x180c060cfe7f3e6030180c060,5445847428319956395348908397981050339328,0,5445847428319956395348908397981050339328⟩,⟨1015808,0x7ffffff000000000000000000,0x6030180c06030180c06030180,0x1fcfe7f000000000000000000,0x1fcfe7fc06030180c06030180,80485747671905431887370256384,0,80485747671905431887370256384⟩,⟨33825,0x1ff00003fe000000001ff,0x80402010080402010080402,0x1fd00003fa000000001fd,0x805fd0100bfa020100805fd,353978753283291471920841207383601228808192,0,353978753283291471920841207383601228808192⟩,⟨67650,0x7fc000000003fe00,0x2110884422110884422110884,0x5ec000000002f600,0x2110884425ed088442212f684,353894990825773025160053253834498642280448,0,353894990825773025160053253834498642280448⟩,⟨135300,0x3fe00000000000007fc0000,0xa05028140a05028140a05028,0x3ae000000000000075c0000,0xa3ae28140a050281475c5028,86399824877088035205215064249528750080,0,86399824877088035205215064249528750080⟩,⟨270600,0xff8000000,0x542a150a8542a150a8542a150,0x578000000,0x542a150a8542a15057d42a150,22300745219629399751379412999901681584963585,0,22300745219629399751379412999901681584963585⟩,⟨541200,0x7fc0000ff80001ff000000000,0x40201008040201008040201,0x7f80000ff00001fe000000000,0x7f80201ff00403fe008040201,1427247692705959881058285969449495136382746624,0,1427247692705959881058285969449495136382746624⟩]
abbrev fn_132 (k : ℕ) (s : St) : Bool := !noptF 1048575 708111 340464 0x7ffffffffffffffffffffffff 46396877375584219625513804213215333957331191840 k s.ls s.pz s.ws
abbrev rs_132 : List St := (inpw_132.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 46396877375584219625513804213215333957331191840 50746584629545240215405718560879590505380714592 9)).map (fun l => ⟨0, Nat.sub 50746584629545240215405718560879590505380714592 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_132 : checkNode 1048575 708111 340464 0x7ffffffffffffffffffffffff 46396877375584219625513804213215333957331191840 50746584629545240215405718560879590505380714592 9 [(777975,9),(1047583,8),(913275,8),(980925,8),(1014750,8),(642675,7),(710325,7),(744150,7),(912411,7),(979997,7),(1013790,7),(32767,7),(1016831,7),(22197,6),(23254,6),(26425,6),(27482,6),(623219,6),(721622,6),(743446,6),(820025,6),(878618,6),(918428,6),(946204,6),(777952,6),(507375,6)] inpw_132 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_132 : (rs_132).all (fn_132 9) = true := by decide +kernel
lemma sub_132 : SubRefute 1048575 9 :=
  prove_submat chk_132 (ball_cons sub_109 (ball_cons sub_98 (ball_cons sub_110 (ball_cons sub_111 (ball_cons sub_112 (ball_cons sub_55 (ball_cons sub_56 (ball_cons sub_57 (ball_cons sub_59 (ball_cons sub_61 (ball_cons sub_63 (ball_cons sub_96 (ball_cons sub_97 (ball_cons sub_13 (ball_cons sub_14 (ball_cons sub_15 (ball_cons sub_16 (ball_cons sub_18 (ball_cons sub_20 (ball_cons sub_21 (ball_cons sub_22 (ball_cons sub_24 (ball_cons sub_25 (ball_cons sub_26 (ball_cons sub_58 (ball_cons sub_108 (ball_nil))))))))))))))))))))))))))) ok_132
def inpw_133 : List W := [⟨23,0x1fffff,0x1020408102040810204081,0x1fbf7e,0x10204081020408103fbf7e,1556814928111423532060983383753294702450804663231971328,0,1556814928111423532060983383753294702450804663231971328⟩,⟨736,0xfe00000,0xe1c3870e1c3870e1c3870e,0xe200000,0xe1c3870e1c3870ee23870e,5847434150909979230471799618744173302867772309504,0,5847434150909979230471799618744173302867772309504⟩,⟨23552,0x1fffff0000000,0x10204081020408102040810,0x1bf7ef0000000,0x10204081021bf7ef2040810,1532495633659289715844094716940607838513920185796136960,0,1532495633659289715844094716940607838513920185796136960⟩,⟨753664,0x3ffffe000000000000,0x20408102040810204081020,0x2fdfbe000000000000,0x204082fdfbe810204081020,23951180198731915424578783145699996152018183837974592,0,23951180198731915424578783145699996152018183837974592⟩,⟨24117248,0x7ffffc00000000000000000,0x40810204081020408102040,0x3f7efc00000000000000000,0x3f7efe04081020408102040,374144419162242085844310339920259606332264675278849,0,374144419162242085844310339920259606332264675278849⟩,⟨1082401,0xfe0007f000007f,0x42850a142850a142850a142,0x7a0003d000003d,0x42850a1427b0a13d850a13d,5529609236802514734018686357837587677184,0,5529609236802514734018686357837587677184⟩,⟨2164802,0x1fc0000003f800003f80,0x24489122448912244891224,0x16c0000002d800002d80,0x24496d2244892da44892da4,5937350401656793429722280574189043779248467214336,0,5937350401656793429722280574189043779248467214336⟩,⟨4329604,0xfe0007f000000001fc000,0x183060c183060c183060c18,0xce000670000000019c000,0x18ce60c673060c18319cc18,1449548439233718499985044514447618560084934656,0,1449548439233718499985044514447618560084934656⟩,⟨17318416,0x7f0003f8001fc000fe00000,0x1020408102040810204081,0x7e0003f0001f8000fc00000,0x7e0207f0103f8081fc04081,348449143727040986586569384986425486737408,0,348449143727040986586569384986425486737408⟩]
abbrev fn_133 (k : ℕ) (s : St) : Bool := !noptF 24895223 23776775 1118448 0x7ffffffffffffffffffffff 49818267741164133046315789073076717588113932098920908832 k s.ls s.pz s.ws
abbrev rs_133 : List St := (inpw_133.sublists.filter (okRoot 0x7ffffffffffffffffffffff 49818267741164133046315789073076717588113932098920908832 54488730341898270519407889147589506553638866175559862304 9)).map (fun l => ⟨0, Nat.sub 54488730341898270519407889147589506553638866175559862304 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_133 : checkNode 24895223 23776775 1118448 0x7ffffffffffffffffffffff 49818267741164133046315789073076717588113932098920908832 54488730341898270519407889147589506553638866175559862304 9 [(777975,9),(24141559,9),(24871671,9),(20565619,8),(22730421,8),(23812822,8),(24894487,8),(24895200,8),(642675,7),(710325,7),(744150,7),(7576800,7),(19943027,7),(20546163,7),(22042293,7),(22708917,7),(23091926,7),(23790294,7),(22197,6),(23254,6),(623219,6),(721622,6),(743446,6),(7576576,6),(19923571,6),(20545555,6),(22020789,6),(22041621,6),(777952,6),(24141536,6),(24871648,6)] inpw_133 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_133 : (rs_133).all (fn_133 9) = true := by decide +kernel
lemma sub_133 : SubRefute 24895223 9 :=
  prove_submat chk_133 (ball_cons sub_109 (ball_cons sub_116 (ball_cons sub_117 (ball_cons sub_99 (ball_cons sub_100 (ball_cons sub_101 (ball_cons sub_118 (ball_cons sub_119 (ball_cons sub_55 (ball_cons sub_56 (ball_cons sub_57 (ball_cons sub_64 (ball_cons sub_75 (ball_cons sub_76 (ball_cons sub_78 (ball_cons sub_79 (ball_cons sub_81 (ball_cons sub_82 (ball_cons sub_13 (ball_cons sub_14 (ball_cons sub_18 (ball_cons sub_20 (ball_cons sub_21 (ball_cons sub_29 (ball_cons sub_33 (ball_cons sub_34 (ball_cons sub_35 (ball_cons sub_36 (ball_cons sub_58 (ball_cons sub_84 (ball_cons sub_85 (ball_nil)))))))))))))))))))))))))))))))) ok_133
def inpw_134 : List W := [⟨27,0x7ffffff,0x40201008040201008040201,0x7fbfdfe,0x4020100804020100ffbfdfe,1427247692705959881058285969449495136382746624,0,1427247692705959881058285969449495136382746624⟩,⟨864,0xff8000000,0x381c0e070381c0e070381c0e,0xf88000000,0x381c0e070381c0ef88381c0e,22649280762851648184194177220781354342416385,0,22649280762851648184194177220781354342416385⟩,⟨27648,0x7ffffff000000000,0x402010080402010080402010,0x7bfdfef000000000,0x402010087bfdfef080402010,353978753283292690518067379206886262833152,0,353978753283292690518067379206886262833152⟩,⟨884736,0x1ffff8000000000000000,0x180c06030180c06030180c060,0x19fcf8000000000000000,0x180c19fcf980c06030180c060,5445847423249373634758211065645237534720,0,5445847423249373634758211065645237534720⟩,⟨28311552,0x7fffe00000000000000000000,0x6030180c06030180c06030180,0x1fcfe00000000000000000000,0x1fcff80c06030180c06030180,5151088148511036061649138094080,0,5151088148511036061649138094080⟩,⟨1082401,0xff80001ff0000001ff,0x2090482412090482412090482,0xbe800017d00000017d,0x2090482bea09057d41209057d,353893661602846623750357989651962193248256,0,353893661602846623750357989651962193248256⟩,⟨2164802,0x3fe0000003fe0000003fe00,0x904824120904824120904824,0x3b60000003b60000003b600,0x93b62412093b62412093b624,86399819805247996558253676463898230784,0,86399819805247996558253676463898230784⟩,⟨8659208,0x7fc0000,0x562b158ac562b158ac562b158,0x29c0000,0x562b158ac562b158ac29eb158,21093707225737776526571290333544512,0,21093707225737776526571290333544512⟩,⟨17318416,0x7fc01ff007fc0000ff8000000,0x40201008040201008040201,0x7f801fe007f80000ff0000000,0x7f803fe00ff80201ff0040201,22300745198530623141535718272648361505980416,0,22300745198530623141535718272648361505980416⟩]
abbrev fn_134 (k : ℕ) (s : St) : Bool := !noptF 29224827 19451403 9773424 0x7ffffffffffffffffffffffff 46396877375584219625513804213215333957331191840 k s.ls s.pz s.ws
abbrev rs_134 : List St := (inpw_134.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 46396877375584219625513804213215333957331191840 50746584629545240215405718560879590505380714592 9)).map (fun l => ⟨0, Nat.sub 50746584629545240215405718560879590505380714592 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_134 : checkNode 29224827 19451403 9773424 0x7ffffffffffffffffffffffff 46396877375584219625513804213215333957331191840 50746584629545240215405718560879590505380714592 9 [(29223963,9),(20565619,8),(913275,8),(28340091,8),(29197179,8),(642675,7),(912411,7),(19943027,7),(20546163,7),(28339227,7),(29196315,7),(27060025,7),(28142426,7),(26425,6),(27482,6),(623219,6),(820025,6),(878618,6),(19923571,6),(20545555,6),(26240025,6),(27033625,6),(27263834,6),(28114970,6),(11906059,6),(29224800,6)] inpw_134 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_134 : (rs_134).all (fn_134 9) = true := by decide +kernel
lemma sub_134 : SubRefute 29224827 9 :=
  prove_submat chk_134 (ball_cons sub_122 (ball_cons sub_99 (ball_cons sub_110 (ball_cons sub_120 (ball_cons sub_121 (ball_cons sub_55 (ball_cons sub_59 (ball_cons sub_75 (ball_cons sub_76 (ball_cons sub_86 (ball_cons sub_88 (ball_cons sub_102 (ball_cons sub_103 (ball_cons sub_15 (ball_cons sub_16 (ball_cons sub_18 (ball_cons sub_22 (ball_cons sub_24 (ball_cons sub_33 (ball_cons sub_34 (ball_cons sub_38 (ball_cons sub_39 (ball_cons sub_40 (ball_cons sub_42 (ball_cons sub_66 (ball_cons sub_123 (ball_nil))))))))))))))))))))))))))) ok_134
def inpw_135 : List W := [⟨29,0x7ffffff,0x40201008040201008040201,0x7fbfdfe,0x4020100804020100ffbfdfe,1427247692705959881058285969449495136382746624,0,1427247692705959881058285969449495136382746624⟩,⟨928,0xff8000000,0x381c0e070381c0e070381c0e,0xf88000000,0x381c0e070381c0ef88381c0e,22649280762851648184194177220781354342416385,0,22649280762851648184194177220781354342416385⟩,⟨29696,0x3ffff000000000,0xc06030180c06030180c06030,0x39fcf000000000,0xc06030180c39fcf180c06030,5529588787064269792261267074770297421824,0,5529588787064269792261267074770297421824⟩,⟨950272,0x1ffffffc0000000000000,0x1008040201008040201008040,0x1bfdfefc0000000000000,0x10081bfdfefc8040201008040,353895011919477794360564323197761202946048,0,353895011919477794360564323197761202946048⟩,⟨30408704,0x7fffe00000000000000000000,0x6030180c06030180c06030180,0x1fcfe00000000000000000000,0x1fcff80c06030180c06030180,5151088148511036061649138094080,0,5151088148511036061649138094080⟩,⟨1082401,0x7fc01ff0000001ff,0x2090482412090482412090482,0x5f4017d00000017d,0x2090482415f5057d41209057d,353893661602925832570059140155488941899776,0,353893661602925832570059140155488941899776⟩,⟨4329604,0x3fe00ff800000000003fe00,0x5028140a05028140a0502814,0x3d600f5800000000003d600,0x53d614f585028140a053d614,86399819727276814664933649554755026944,0,86399819727276814664933649554755026944⟩,⟨8659208,0x7fc0000,0x5a2d168b45a2d168b45a2d168,0x25c0000,0x5a2d168b45a2d168b425ed168,21093705988099968696094672728096832,0,21093705988099968696094672728096832⟩,⟨17318416,0x7fc01ff00003fe00ff8000000,0x40201008040201008040201,0x7f801fe00003fc00ff0000000,0x7f803fe00807fc01ff0040201,22300745198530623141535718272648361505980416,0,22300745198530623141535718272648361505980416⟩]
abbrev fn_135 (k : ℕ) (s : St) : Bool := !noptF 31389629 21677581 9712048 0x7ffffffffffffffffffffffff 46396877375584219625513804213215333957331191840 k s.ls s.pz s.ws
abbrev rs_135 : List St := (inpw_135.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 46396877375584219625513804213215333957331191840 50746584629545240215405718560879590505380714592 9)).map (fun l => ⟨0, Nat.sub 50746584629545240215405718560879590505380714592 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_135 : checkNode 31389629 21677581 9712048 0x7ffffffffffffffffffffffff 46396877375584219625513804213215333957331191840 50746584629545240215405718560879590505380714592 9 [(31388701,9),(22730421,8),(980925,8),(30439357,8),(31359933,8),(710325,7),(979997,7),(22042293,7),(22708917,7),(30438429,7),(31359005,7),(27060025,7),(30307228,7),(22197,6),(26425,6),(820025,6),(918428,6),(946204,6),(22020789,6),(22041621,6),(26240025,6),(27033625,6),(29361052,6),(29388828,6),(14070797,6),(31389600,6)] inpw_135 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_135 : (rs_135).all (fn_135 9) = true := by decide +kernel
lemma sub_135 : SubRefute 31389629 9 :=
  prove_submat chk_135 (ball_cons sub_126 (ball_cons sub_100 (ball_cons sub_111 (ball_cons sub_124 (ball_cons sub_125 (ball_cons sub_56 (ball_cons sub_61 (ball_cons sub_78 (ball_cons sub_79 (ball_cons sub_89 (ball_cons sub_90 (ball_cons sub_102 (ball_cons sub_104 (ball_cons sub_13 (ball_cons sub_15 (ball_cons sub_22 (ball_cons sub_25 (ball_cons sub_26 (ball_cons sub_35 (ball_cons sub_36 (ball_cons sub_38 (ball_cons sub_39 (ball_cons sub_43 (ball_cons sub_44 (ball_cons sub_68 (ball_cons sub_127 (ball_nil))))))))))))))))))))))))))) ok_135
def inpw_136 : List W := [⟨30,0x7ffffff,0x40201008040201008040201,0x7fbfdfe,0x4020100804020100ffbfdfe,1427247692705959881058285969449495136382746624,0,1427247692705959881058285969449495136382746624⟩,⟨960,0xff8000000,0x381c0e070381c0e070381c0e,0xf88000000,0x381c0e070381c0ef88381c0e,22649279433623731627440818581311887606022145,0,22649279433623731627440818581311887606022145⟩,⟨30720,0x3ffff000000000,0xc06030180c06030180c06030,0x39fcf000000000,0xc06030180c39fcf180c06030,5530918014980826545619906544237033816064,0,5530918014980826545619906544237033816064⟩,⟨983040,0xffffc0000000000000,0x30180c06030180c06030180c0,0x9fcfc0000000000000,0x30180c09fcfd80c06030180c0,353894990825771806562827082292619865489408,0,353894990825771806562827082292619865489408⟩,⟨31457280,0x7ffffff000000000000000000,0x4020100804020100804020100,0x3fdfeff000000000000000000,0x3fdfeff804020100804020100,21098857075946248276966790475550720,0,21098857075946248276966790475550720⟩,⟨2164802,0x1ff0000001ff0000001ff,0x1088442211088442211088442,0x1bd0000001bd0000001bd,0x10885bd2110885bd2110885bd,353893682691481989804369199117049922584576,0,353893682691481989804369199117049922584576⟩,⟨4329604,0x3fe00007fc000000003fe00,0x5028140a05028140a0502814,0x3d600007ac000000003d600,0x53d6140a7ac28140a053d614,86399824796641275538565875266668724224,0,86399824796641275538565875266668724224⟩,⟨8659208,0x7fc0000,0x6a351a8d46a351a8d46a351a8,0x15c0000,0x6a351a8d46a351a8d415f51a8,80466404785004907399833714752,0,80466404785004907399833714752⟩,⟨17318416,0x7fc0000ff803fe00ff8000000,0x40201008040201008040201,0x7f80000ff003fc00ff0000000,0x7f80201ff007fc01ff0040201,22300745198530623141535718272648361505980416,0,22300745198530623141535718272648361505980416⟩]
abbrev fn_136 (k : ℕ) (s : St) : Bool := !noptF 32472030 23742990 8729040 0x7ffffffffffffffffffffffff 46396877375584219625513804213215333957331191840 k s.ls s.pz s.ws
abbrev rs_136 : List St := (inpw_136.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 46396877375584219625513804213215333957331191840 50746584629545240215405718560879590505380714592 9)).map (fun l => ⟨0, Nat.sub 50746584629545240215405718560879590505380714592 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_136 : checkNode 32472030 23742990 8729040 0x7ffffffffffffffffffffffff 46396877375584219625513804213215333957331191840 50746584629545240215405718560879590505380714592 9 [(32471070,9),(23812822,8),(1014750,8),(31488990,8),(32441310,8),(744150,7),(1013790,7),(23091926,7),(23790294,7),(31488030,7),(32440350,7),(28142426,7),(30307228,7),(23254,6),(27482,6),(721622,6),(743446,6),(878618,6),(918428,6),(946204,6),(27263834,6),(28114970,6),(29361052,6),(29388828,6),(15153166,6),(32472000,6)] inpw_136 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_136 : (rs_136).all (fn_136 9) = true := by decide +kernel
lemma sub_136 : SubRefute 32472030 9 :=
  prove_submat chk_136 (ball_cons sub_130 (ball_cons sub_101 (ball_cons sub_112 (ball_cons sub_128 (ball_cons sub_129 (ball_cons sub_57 (ball_cons sub_63 (ball_cons sub_81 (ball_cons sub_82 (ball_cons sub_92 (ball_cons sub_94 (ball_cons sub_103 (ball_cons sub_104 (ball_cons sub_14 (ball_cons sub_16 (ball_cons sub_20 (ball_cons sub_21 (ball_cons sub_24 (ball_cons sub_25 (ball_cons sub_26 (ball_cons sub_40 (ball_cons sub_42 (ball_cons sub_43 (ball_cons sub_44 (ball_cons sub_71 (ball_cons sub_131 (ball_nil))))))))))))))))))))))))))) ok_136
def inpw_137 : List W := [⟨31,0xfffffffff,0x40201008040201008040201,0xff7fbfdfe,0x40201008040201ff7fbfdfe,22300745198530623141535718272648361505980416,0,22300745198530623141535718272648361505980416⟩,⟨992,0x1ff000000000,0x783c1e0f0783c1e0f0783c1e,0x1e1000000000,0x783c1e0f0783de10f0783c1e,348450493724224205641680187156554338795584,0,348450493724224205641680187156554338795584⟩,⟨31744,0xffffffe00000000000,0x180c06030180c06030180c060,0xcfe7f3e00000000000,0x180c060cfe7f3e6030180c060,5529588792054406095341848242778712047616,0,5529588792054406095341848242778712047616⟩,⟨32505856,0x7ffffff000000000000000000,0x6030180c06030180c06030180,0x1fcfe7f000000000000000000,0x1fcfe7fc06030180c06030180,80485747671905431887370256384,0,80485747671905431887370256384⟩,⟨1049633,0x3fe000000001ff,0x2090482412090482412090482,0x2fa0000000017d,0x20904824120afa8241209057d,353978732189585484123103966478459891351552,0,353978732189585484123103966478459891351552⟩,⟨2099266,0x1ff007fc000000003fe00,0x100804020100804020100804,0x1fb007ec000000003f600,0x1009fb027ec080402013f604,353895011919479012957790494739639979737088,0,353895011919479012957790494739639979737088⟩,⟨4198532,0x3fe00000000000007fc0000,0xa05028140a05028140a05028,0x3ae000000000000075c0000,0xa3ae28140a050281475c5028,86399824877088035205215064249528750080,0,86399824877088035205215064249528750080⟩,⟨8397064,0xff8000000,0x542a150a8542a150a8542a150,0x578000000,0x542a150a8542a15057d42a150,22300745219629399751379412999901681584963585,0,22300745219629399751379412999901681584963585⟩,⟨16794128,0x7fc0000ff80001ff000000000,0x40201008040201008040201,0x7f80000ff00001fe000000000,0x7f80201ff00403fe008040201,1427247692705959881058285969449495136382746624,0,1427247692705959881058285969449495136382746624⟩]
abbrev fn_137 (k : ℕ) (s : St) : Bool := !noptF 32538623 23088655 9449968 0x7ffffffffffffffffffffffff 46396877375584219625513804213215333957331191840 k s.ls s.pz s.ws
abbrev rs_137 : List St := (inpw_137.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 46396877375584219625513804213215333957331191840 50746584629545240215405718560879590505380714592 9)).map (fun l => ⟨0, Nat.sub 50746584629545240215405718560879590505380714592 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_137 : checkNode 32538623 23088655 9449968 0x7ffffffffffffffffffffffff 46396877375584219625513804213215333957331191840 50746584629545240215405718560879590505380714592 9 [(24141559,9),(32537631,8),(28340091,8),(30439357,8),(31488990,8),(19943027,7),(22042293,7),(23091926,7),(28339227,7),(30438429,7),(31488030,7),(32767,7),(32506879,7),(22197,6),(23254,6),(26425,6),(27482,6),(19923571,6),(22020789,6),(22041621,6),(26240025,6),(27263834,6),(29361052,6),(29388828,6),(24141536,6),(15744495,6)] inpw_137 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_137 : (rs_137).all (fn_137 9) = true := by decide +kernel
lemma sub_137 : SubRefute 32538623 9 :=
  prove_submat chk_137 (ball_cons sub_116 (ball_cons sub_106 (ball_cons sub_120 (ball_cons sub_124 (ball_cons sub_128 (ball_cons sub_75 (ball_cons sub_78 (ball_cons sub_81 (ball_cons sub_86 (ball_cons sub_89 (ball_cons sub_92 (ball_cons sub_96 (ball_cons sub_105 (ball_cons sub_13 (ball_cons sub_14 (ball_cons sub_15 (ball_cons sub_16 (ball_cons sub_33 (ball_cons sub_35 (ball_cons sub_36 (ball_cons sub_38 (ball_cons sub_40 (ball_cons sub_43 (ball_cons sub_44 (ball_cons sub_84 (ball_cons sub_113 (ball_nil))))))))))))))))))))))))))) ok_137
def inpw_138 : List W := [⟨31,0xfffffffff,0x40201008040201008040201,0xff7fbfdfe,0x40201008040201ff7fbfdfe,22300745198530623141535718272648361505980416,0,22300745198530623141535718272648361505980416⟩,⟨992,0x1ff000000000,0x783c1e0f0783c1e0f0783c1e,0x1e1000000000,0x783c1e0f0783de10f0783c1e,5445847423249353989714795526502685343808,0,5445847423249353989714795526502685343808⟩,⟨1015808,0xffffffe00000000000,0x180c06030180c06030180c060,0xcfe7f3e00000000000,0x180c060cfe7f3e6030180c060,348534235093029257747307239872830365499392,0,348534235093029257747307239872830365499392⟩,⟨32505856,0x7ffffff000000000000000000,0x6030180c06030180c06030180,0x1fcfe7f000000000000000000,0x1fcfe7fc06030180c06030180,80485747671905431887370256384,0,80485747671905431887370256384⟩,⟨1081377,0x3fe000000001ff,0x2090482412090482412090482,0x2fa0000000017d,0x20904824120afa8241209057d,353978732189585484123103966478459891351552,0,353978732189585484123103966478459891351552⟩,⟨2162754,0x1ff00000000000003fe00,0x904824120904824120904824,0x1db00000000000003b600,0x9049db12090482412093b624,348450493724304671744232583671511918051328,0,348450493724304671744232583671511918051328⟩,⟨4325508,0x3fe00007fc0000007fc0000,0x201008040201008040201008,0x3ee00007dc0000007dc0000,0x23ee08047dc1008047dc1008,5530918020051429248763126132377590435840,0,5530918020051429248763126132377590435840⟩,⟨8651016,0xff8000000,0x542a150a8542a150a8542a150,0x578000000,0x542a150a8542a15057d42a150,22300745219629399751379412999901681584963585,0,22300745219629399751379412999901681584963585⟩,⟨17302032,0x7fc0000ff80001ff000000000,0x40201008040201008040201,0x7f80000ff00001fe000000000,0x7f80201ff00403fe008040201,1427247692705959881058285969449495136382746624,0,1427247692705959881058285969449495136382746624⟩]
abbrev fn_138 (k : ℕ) (s : St) : Bool := !noptF 33522687 23757327 9765360 0x7ffffffffffffffffffffffff 46396877375584219625513804213215333957331191840 k s.ls s.pz s.ws
abbrev rs_138 : List St := (inpw_138.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 46396877375584219625513804213215333957331191840 50746584629545240215405718560879590505380714592 9)).map (fun l => ⟨0, Nat.sub 50746584629545240215405718560879590505380714592 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_138 : checkNode 33522687 23757327 9765360 0x7ffffffffffffffffffffffff 46396877375584219625513804213215333957331191840 50746584629545240215405718560879590505380714592 9 [(24871671,9),(33521695,8),(29197179,8),(31359933,8),(32441310,8),(20546163,7),(22708917,7),(23790294,7),(29196315,7),(31359005,7),(32440350,7),(1016831,7),(32506879,7),(623219,6),(721622,6),(820025,6),(918428,6),(19923571,6),(20545555,6),(22020789,6),(27033625,6),(27263834,6),(28114970,6),(29361052,6),(24871648,6),(16220655,6)] inpw_138 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_138 : (rs_138).all (fn_138 9) = true := by decide +kernel
lemma sub_138 : SubRefute 33522687 9 :=
  prove_submat chk_138 (ball_cons sub_117 (ball_cons sub_107 (ball_cons sub_121 (ball_cons sub_125 (ball_cons sub_129 (ball_cons sub_76 (ball_cons sub_79 (ball_cons sub_82 (ball_cons sub_88 (ball_cons sub_90 (ball_cons sub_94 (ball_cons sub_97 (ball_cons sub_105 (ball_cons sub_18 (ball_cons sub_20 (ball_cons sub_22 (ball_cons sub_25 (ball_cons sub_33 (ball_cons sub_34 (ball_cons sub_35 (ball_cons sub_39 (ball_cons sub_40 (ball_cons sub_42 (ball_cons sub_43 (ball_cons sub_85 (ball_cons sub_114 (ball_nil))))))))))))))))))))))))))) ok_138
def inpw_139 : List W := [⟨31,0xfffffff,0x1020408102040810204081,0xfdfbf7e,0x102040810204081fdfbf7e,85070591730234615939630628152780259328,0,85070591730234615939630628152780259328⟩,⟨31744,0x1fffff0000000,0x60c183060c183060c18306,0x1e7cf90000000,0x60c183060de7cf90c18306,92771105470405268075644646611868792693249277952,0,92771105470405268075644646611868792693249277952⟩,⟨1015808,0x3ffffe000000000000,0x183060c183060c183060c18,0x33e7ce000000000000,0x1830633e7ce60c183060c18,5846029198517953930558114963128747391645885923328,0,5846029198517953930558114963128747391645885923328⟩,⟨32505856,0x7ffffc00000000000000000,0x60c183060c183060c183060,0x1f3e7c00000000000000000,0x1f3e7f060c183060c183060,1350321701772713611315929579711102976,0,1350321701772713611315929579711102976⟩,⟨1082369,0xfe0007f000007f,0x20408102040810204081020,0xbe0005f000005f,0x204081020be8105f408105f,1532501478216290516501779081223219131998083760990982144,0,1532501478216290516501779081223219131998083760990982144⟩,⟨2164738,0x1fc0000003f800003f80,0x8102040810204081020408,0x1dc0000003b800003b80,0x811dc4081023b881023b88,23951090282475725400967529267161354767310851535798336,0,23951090282475725400967529267161354767310851535798336⟩,⟨4329476,0xfe0007f000000001fc000,0x2040810204081020408102,0xfa0007d000000001f4000,0x2fa0817d040810205f4102,374237212562926771622957697160779272373040639377409,0,374237212562926771622957697160779272373040639377409⟩,⟨8658952,0xfe00000,0x54a952a54a952a54a952a54,0x5600000,0x54a952a54a952a545752a54,353978732514024790276202162168450949054464,0,353978732514024790276202162168450949054464⟩,⟨17317904,0x7f0003f8001fc0000000000,0x1020408102040810204081,0x7e0003f0001f80000000000,0x7e0207f0103f80810204081,1556814928111075167987848073001324072696442061198458880,0,1556814928111075167987848073001324072696442061198458880⟩]
abbrev fn_139 (k : ℕ) (s : St) : Bool := !noptF 33553439 23776271 9777168 0x7ffffffffffffffffffffff 49818267741164133046315789073076717588113932098920908832 k s.ls s.pz s.ws
abbrev rs_139 : List St := (inpw_139.sublists.filter (okRoot 0x7ffffffffffffffffffffff 49818267741164133046315789073076717588113932098920908832 54488730341898270519407889147589506553638866175559862304 9)).map (fun l => ⟨0, Nat.sub 54488730341898270519407889147589506553638866175559862304 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_139 : checkNode 33553439 23776271 9777168 0x7ffffffffffffffffffffff 49818267741164133046315789073076717588113932098920908832 54488730341898270519407889147589506553638866175559862304 9 [(29223963,9),(31388701,9),(32471070,9),(1047583,8),(32537631,8),(33521695,8),(16235535,8),(24894487,8),(912411,7),(979997,7),(1013790,7),(16235520,7),(28339227,7),(29196315,7),(30438429,7),(31359005,7),(31488030,7),(32440350,7),(743446,6),(878618,6),(946204,6),(7576576,6),(20545555,6),(22041621,6),(26240025,6),(27033625,6),(28114970,6),(29388828,6),(11906059,6),(14070797,6),(15153166,6)] inpw_139 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_139 : (rs_139).all (fn_139 9) = true := by decide +kernel
lemma sub_139 : SubRefute 33553439 9 :=
  prove_submat chk_139 (ball_cons sub_122 (ball_cons sub_126 (ball_cons sub_130 (ball_cons sub_98 (ball_cons sub_106 (ball_cons sub_107 (ball_cons sub_115 (ball_cons sub_118 (ball_cons sub_59 (ball_cons sub_61 (ball_cons sub_63 (ball_cons sub_74 (ball_cons sub_86 (ball_cons sub_88 (ball_cons sub_89 (ball_cons sub_90 (ball_cons sub_92 (ball_cons sub_94 (ball_cons sub_21 (ball_cons sub_24 (ball_cons sub_26 (ball_cons sub_29 (ball_cons sub_34 (ball_cons sub_36 (ball_cons sub_38 (ball_cons sub_39 (ball_cons sub_42 (ball_cons sub_44 (ball_cons sub_66 (ball_cons sub_68 (ball_cons sub_71 (ball_nil)))))))))))))))))))))))))))))))) ok_139
def inpw_140 : List W := [⟨31,0xfffffffffff,0x801002004008010020040080100200400801,0xffdffbff7fe,0x8010020040080100200400801ffdffbff7fe,1427247692705959881058285969449495136382746624,0,1427247692705959881058285969449495136382746624⟩,⟨992,0x7ff00000000000,0xf01e03c0780f01e03c0780f01e03c0780f01e,0x7e100000000000,0xf01e03c0780f01e03c0780f7e103c0780f01e,22649194363351370135569791833764920110874624,0,22649194363351370135569791833764920110874624⟩,⟨31744,0xffffffff80000000000000,0x300600c0180300600c0180300600c018030060,0xf3fe7fcf80000000000000,0x300600c018030060f3fe7fcf8600c018030060,98103665704249465771978500912092481509392468800908034048,0,98103665704249465771978500912092481509392468800908034048⟩,⟨1015808,0x1ffffffff0000000000000000000000,0xc0180300600c0180300600c0180300600c0180,0x19ff3fe7f0000000000000000000000,0xc01803019ff3fe7f300600c0180300600c0180,1532869776628897902687164076751445023584257325014188032,0,1532869776628897902687164076751445023584257325014188032⟩,⟨32505856,0x3fffffffe000000000000000000000000000000,0x300600c0180300600c0180300600c0180300600,0xff9ff3fe000000000000000000000000000000,0xff9ff3ff80300600c0180300600c0180300600,5530917690461054289965855293368285790209,0,5530917690461054289965855293368285790209⟩,⟨1082401,0x7ff000003ff800000000007ff,0x101202404809012024048090120240480901202,0x5fd000002fe800000000005fd,0x101202404809015fd40480afea02404809015fd,99612210156282781237810432570388215493584271494348800000,0,99612210156282781237810432570388215493584271494348800000⟩,⟨2164802,0xffe00000000001ffc00000000003ff800,0x42084108210420841082104208410821042084,0xef600000000001dec00000000003bd800,0x42084ef621042084109dec42084108213bd884,24319387245186309629501125079182051921547038646599680,0,24319387245186309629501125079182051921547038646599680⟩,⟨4329604,0x7ff000003ff80000000000000001ffc00000,0x140280500a0140280500a0140280500a014028,0x7d7000003eb80000000000000001f5c00000,0x147d70500a3eb8280500a014028051f5c14028,5937350401658122333199492488895875930982243635200,0,5937350401658122333199492488895875930982243635200⟩,⟨8659208,0xffe00000000,0x2a8550aa1542a8550aa1542a8550aa1542a8550,0x55e00000000,0x2a8550aa1542a8550aa1542a855055f542a8550,1449548437904495655268325155360684731237662784,0,1449548437904495655268325155360684731237662784⟩,⟨17318416,0x3ff800001ffc00000ffe000007ff00000000000,0x801002004008010020040080100200400801,0x3ff000001ff800000ffc000007fe00000000000,0x3ff001003ff800801ffc00400ffe00200400801,348449143727040986586495598010130648530944,0,348449143727040986586495598010130648530944⟩]
abbrev fn_140 (k : ℕ) (s : St) : Bool := !noptF 33554431 23776783 9777648 0x3ffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 k s.ls s.pz s.ws
abbrev rs_140 : List St := (inpw_140.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881489313242105235115369924139195657788879935585 11)).map (fun l => ⟨0, Nat.sub 3487278741881489313242105235115369924139195657788879935585 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_140 : checkNode 33554431 23776783 9777648 0x3ffffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881489313242105235115369924139195657788879935585 11 [(1048575,10),(24895223,10),(29224827,10),(31389629,10),(32472030,10),(32538623,10),(33522687,10),(33553439,10),(777975,9),(24141559,9),(24871671,9),(29223963,9),(31388701,9),(32471070,9),(1047583,8),(20565619,8),(22730421,8),(23812822,8),(32537631,8),(33521695,8),(913275,8),(980925,8),(1014750,8),(16235535,8),(24894487,8),(24895200,8),(28340091,8),(29197179,8),(30439357,8),(31359933,8),(31488990,8),(32441310,8)] inpw_140 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_140_p0 : ((rs_140).take 9).all (fn_140 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_140_p1 : (((rs_140).drop 9).take 1).all (fn_140 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_140_p2 : (((rs_140).drop 10).take 4).all (fn_140 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_140_p3 : (((rs_140).drop 14).take 4).all (fn_140 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_140_p4 : (((rs_140).drop 18).take 1).all (fn_140 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_140_p5 : (((rs_140).drop 19).take 1).all (fn_140 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_140_p6 : (((rs_140).drop 20).take 4).all (fn_140 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_140_p7 : (((rs_140).drop 24).take 2).all (fn_140 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_140_p8 : (((rs_140).drop 26).take 6).all (fn_140 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_140_p9 : ((rs_140).drop 32).all (fn_140 11) = true := by decide +kernel
lemma ok_140 : (rs_140).all (fn_140 11) = true :=
  all_first rs_140 (fn_140 11) 9 ok_140_p0 (all_next rs_140 (fn_140 11) 9 1 ok_140_p1 (all_next rs_140 (fn_140 11) 10 4 ok_140_p2 (all_next rs_140 (fn_140 11) 14 4 ok_140_p3 (all_next rs_140 (fn_140 11) 18 1 ok_140_p4 (all_next rs_140 (fn_140 11) 19 1 ok_140_p5 (all_next rs_140 (fn_140 11) 20 4 ok_140_p6 (all_next rs_140 (fn_140 11) 24 2 ok_140_p7 (all_next rs_140 (fn_140 11) 26 6 ok_140_p8 (ok_140_p9)))))))))
lemma main_refute : SubRefute CELL_FULL 11 :=
  prove_submat chk_140 (ball_cons sub_132 (ball_cons sub_133 (ball_cons sub_134 (ball_cons sub_135 (ball_cons sub_136 (ball_cons sub_137 (ball_cons sub_138 (ball_cons sub_139 (ball_cons sub_109 (ball_cons sub_116 (ball_cons sub_117 (ball_cons sub_122 (ball_cons sub_126 (ball_cons sub_130 (ball_cons sub_98 (ball_cons sub_99 (ball_cons sub_100 (ball_cons sub_101 (ball_cons sub_106 (ball_cons sub_107 (ball_cons sub_110 (ball_cons sub_111 (ball_cons sub_112 (ball_cons sub_115 (ball_cons sub_118 (ball_cons sub_119 (ball_cons sub_120 (ball_cons sub_121 (ball_cons sub_124 (ball_cons sub_125 (ball_cons sub_128 (ball_cons sub_129 (ball_nil))))))))))))))))))))))))))))))))) ok_140

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 5) (v : Fin 5) => (23776783 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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
end PEqualNP.Outside.V_meta_124003__k12_aux

namespace PEqualNP.Outside.V_meta_124003__k12.Wit
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.and, [4, 6]⟩,
      ⟨GateOp.and, [5, 3]⟩,
      ⟨GateOp.or, [9, 2]⟩,
      ⟨GateOp.or, [12, 11]⟩,
      ⟨GateOp.or, [0, 7]⟩,
      ⟨GateOp.or, [1, 13]⟩,
      ⟨GateOp.or, [14, 8]⟩,
      ⟨GateOp.or, [14, 13]⟩,
      ⟨GateOp.and, [16, 15]⟩,
      ⟨GateOp.or, [17, 10]⟩,
      ⟨GateOp.not, [18]⟩,
      ⟨GateOp.and, [19, 20]⟩], 21⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by decide

end PEqualNP.Outside.V_meta_124003__k12.Wit

open PEqualNP.Outside.V_meta_124003__k12.Wit in
theorem PEqualNP.Outside.V_meta_124003__k12 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776783 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776783 (5 * i.val + j.val)) C →
  12 ≤ C.size) := by
  refine ⟨⟨wit, legal, earlier, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124003__k12_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    (by omega) hr
