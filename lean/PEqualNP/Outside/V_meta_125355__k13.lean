import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125355__k13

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
def TARGET_FULL : ℕ := 13113017070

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
lemma hGOAL_eq : enc (allCells.map (fun p => (13113017070 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

theorem stageCons (m k : ℕ) {l : List (ℕ × ℕ)} (h : SubRefute m k)
    (tailProof : ∀ p ∈ l, SubRefute p.1 (p.2 - 1)) :
    ∀ p ∈ (m, k + 1) :: l, SubRefute p.1 (p.2 - 1) := by
  apply ball_cons
  · simpa using h
  · exact tailProof

def bank358 : List W := [
  ⟨320,7,73,6,78,0,0,0⟩,
  ⟨0x5000,56,146,40,170,0,0,0⟩,
  ⟨0x140000000,448,292,192,228,0,0,0⟩,
  ⟨0x40001040,7,438,1,433,0,0,0⟩,
  ⟨0x100004100,504,73,432,433,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage358 : SubRefute 0x140005140 3 :=
  prove_submat (M := 0x140005140) (target := 0x100004040) (ngoal := 0x40001100) (m60 := 511) (guard := 0) (binit := 0) (K := 3)
    (lanes := []) (inpw := bank358)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank422 : List W := [
  ⟨384,7,73,6,78,0,0,0⟩,
  ⟨0x6000,56,146,40,170,0,0,0⟩,
  ⟨0x180000000,448,292,192,228,0,0,0⟩,
  ⟨0x80002080,7,438,1,433,0,0,0⟩,
  ⟨0x100004100,504,73,432,433,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage422 : SubRefute 0x180006180 3 :=
  prove_submat (M := 0x180006180) (target := 0x100004080) (ngoal := 0x80002100) (m60 := 511) (guard := 0) (binit := 0) (K := 3)
    (lanes := []) (inpw := bank422)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank455 : List W := [
  ⟨7,255,0x11111,238,0x111ee,0,0,0⟩,
  ⟨448,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,
  ⟨0x7000,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,
  ⟨0x1041,0xf00,0x55555,0xa00,0x55a55,0,0,0⟩,
  ⟨0x2082,0xf00f,0x88888,0x7007,0x87887,0,0,0⟩,
  ⟨0x4104,0xf00f0,0x22222,0xd00d0,0xd22d2,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage455 : SubRefute 0x71c7 5 :=
  prove_submat (M := 0x71c7) (target := 0x40c6) (ngoal := 0x3101) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank455)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank462 : List W := [
  ⟨448,255,0x11111,238,0x111ee,0,0,0⟩,
  ⟨0x7000,0xf00,0x66666,0x900,0x66966,0,0,0⟩,
  ⟨0x1c0000,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,
  ⟨0x41040,15,0xaaaaa,5,0xaaaa5,0,0,0⟩,
  ⟨0x82080,0xf0f0,0x44444,0xb0b0,0x4b4b4,0,0,0⟩,
  ⟨0x104100,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage462 : SubRefute 0x1c71c0 5 :=
  prove_submat (M := 0x1c71c0) (target := 0x1840c0) (ngoal := 0x43100) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank462)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank467 : List W := [
  ⟨7,63,0x9249,54,0x9276,0,0,0⟩,
  ⟨448,0xfc0,0x12492,0xb40,0x12b52,0,0,0⟩,
  ⟨0x7000000,0x3f000,0x24924,0x1b000,0x1b924,0,0,0⟩,
  ⟨0x1000041,0x71c0,0x9249,0x6180,0xe389,0,0,0⟩,
  ⟨0x2000082,0xe07,0x24924,0x603,0x24723,0,0,0⟩,
  ⟨0x4000104,0x38038,0x12492,0x28028,0x2a4aa,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage467 : SubRefute 0x70001c7 5 :=
  prove_submat (M := 0x70001c7) (target := 0x50000c6) (ngoal := 0x2000101) (m60 := 0x3ffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank467)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank470 : List W := [
  ⟨448,255,0x11111,238,0x111ee,0,0,0⟩,
  ⟨0x7000,0xf00,0x66666,0x900,0x66966,0,0,0⟩,
  ⟨0x7000000,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,
  ⟨0x1001040,0xf00f,0x22222,0xd00d,0x2d22d,0,0,0⟩,
  ⟨0x2002080,240,0xccccc,48,0xccc3c,0,0,0⟩,
  ⟨0x4004100,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage470 : SubRefute 0x70071c0 5 :=
  prove_submat (M := 0x70071c0) (target := 0x50040c0) (ngoal := 0x2003100) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank470)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank474 : List W := [
  ⟨448,63,0x9249,54,0x9276,0,0,0⟩,
  ⟨0x1c0000,0xfc0,0x12492,0xb40,0x12b52,0,0,0⟩,
  ⟨0x7000000,0x3f000,0x24924,0x1b000,0x1b924,0,0,0⟩,
  ⟨0x1040040,0x7007,0x12492,0x5005,0x15495,0,0,0⟩,
  ⟨0x2080080,504,0x24924,216,0x248dc,0,0,0⟩,
  ⟨0x4100100,0x38e00,0x9249,0x30c00,0x31c49,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage474 : SubRefute 0x71c01c0 5 :=
  prove_submat (M := 0x71c01c0) (target := 0x51800c0) (ngoal := 0x2040100) (m60 := 0x3ffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank474)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank483 : List W := [
  ⟨7,255,0x11111,238,0x111ee,0,0,0⟩,
  ⟨448,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,
  ⟨0x1c0000000,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,
  ⟨0x40000041,0xf00,0x55555,0xa00,0x55a55,0,0,0⟩,
  ⟨0x80000082,0xf00f,0x88888,0x7007,0x87887,0,0,0⟩,
  ⟨0x100000104,0xf00f0,0x22222,0xd00d0,0xd22d2,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage483 : SubRefute 0x1c00001c7 5 :=
  prove_submat (M := 0x1c00001c7) (target := 0x1000000c6) (ngoal := 0xc0000101) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank483)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank498 : List W := [
  ⟨448,255,0x11111,238,0x111ee,0,0,0⟩,
  ⟨0x7000000,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,
  ⟨0x1c0000000,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,
  ⟨0x41000040,0xf0f,0x44444,0xb0b,0x44b4b,0,0,0⟩,
  ⟨0x82000080,240,0xaaaaa,80,0xaaa5a,0,0,0⟩,
  ⟨0x104000100,0xff000,0x11111,0xee000,0xee111,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage498 : SubRefute 0x1c70001c0 5 :=
  prove_submat (M := 0x1c70001c0) (target := 0x1050000c0) (ngoal := 0xc2000100) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank498)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank503 : List W := [
  ⟨7,0x3fff,0x2040810204081,0x3f7e,0x2040810207f7e,1,0,1⟩,
  ⟨448,0xfffc000,0x4081020408102,0xfbf4000,0x408102fbf4102,0,0,0⟩,
  ⟨0x7000,0x7f0000000,0x183060c183060c,0x730000000,0x1830673183060c,1,0,1⟩,
  ⟨0x7000000,0x1fff800000000,0x20408102040810,0x1bf7800000000,0x21bf7902040810,64,0,64⟩,
  ⟨0x1c0000000,0xfe000000000000,0xc183060c183060,0x3e000000000000,0x3f83060c183060,64,0,64⟩,
  ⟨0x41001041,0x3f8001fc000,0x4a952a54a952a5,0x2d000168000,0x4a96d254b692a5,0,0,0⟩,
  ⟨0x82002082,0xfe0007f,0xb162c58b162c58,0x4e00027,0xb162c584f62c27,0,0,0⟩,
  ⟨0x104004104,0xfffc07f0003f80,0x4081020408102,0xfbf407d0003e80,0xfbf417d040be82,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage503 : SubRefute 0x1c70071c7 7 :=
  prove_submat (M := 0x1c70071c7) (target := 0x1050040c6) (ngoal := 0xc2003101) (m60 := 0xffffffffffffff) (guard := 0x820) (binit := 0x861) (K := 7)
    (lanes := [(0x1c70001c0,6),(0x71c7,6)]) (inpw := bank503)
    (by decide +kernel) (stageCons 0x1c70001c0 5 stage498 (stageCons 0x71c7 5 stage455 (ball_nil))) (by decide +kernel)

def bank510 : List W := [
  ⟨448,0x3fff,0x2040810204081,0x3f7e,0x2040810207f7e,0,0,0⟩,
  ⟨0x7000,0x1fc000,0xc183060c18306,0x1e4000,0xc183060de4306,1,0,1⟩,
  ⟨0x1c0000,0x7ffe00000,0x10204081020408,0x77ee00000,0x1020477ee20408,1,0,1⟩,
  ⟨0x7000000,0x1fff800000000,0x20408102040810,0x1bf7800000000,0x21bf7902040810,64,0,64⟩,
  ⟨0x1c0000000,0xfe000000000000,0xc183060c183060,0x3e000000000000,0x3f83060c183060,64,0,64⟩,
  ⟨0x41041040,0x3f80000007f,0x54a952a54a952a,0x2a800000055,0x54aaaaa54a9555,0,0,0⟩,
  ⟨0x82082080,0xfe03f80,0xa952a54a952a54,0x5601580,0xa952a5457515d4,0,0,0⟩,
  ⟨0x104104100,0xfffc07f01fc000,0x2040810204081,0xfdf807e01f8000,0xfdf80fe03f8081,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage510 : SubRefute 0x1c71c71c0 7 :=
  prove_submat (M := 0x1c71c71c0) (target := 0x1051840c0) (ngoal := 0xc2043100) (m60 := 0xffffffffffffff) (guard := 0x820) (binit := 0x861) (K := 7)
    (lanes := [(0x1c70001c0,6),(0x1c71c0,6)]) (inpw := bank510)
    (by decide +kernel) (stageCons 0x1c70001c0 5 stage498 (stageCons 0x1c71c0 5 stage462 (ball_nil))) (by decide +kernel)

def bank684 : List W := [
  ⟨0xa000,7,73,6,78,0,0,0⟩,
  ⟨0x280000,56,146,40,170,0,0,0⟩,
  ⟨0x280000000,448,292,192,228,0,0,0⟩,
  ⟨0x80082000,56,365,16,341,0,0,0⟩,
  ⟨0x200208000,455,146,325,341,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage684 : SubRefute 0x28028a000 3 :=
  prove_submat (M := 0x28028a000) (target := 0x200088000) (ngoal := 0x80202000) (m60 := 511) (guard := 0) (binit := 0) (K := 3)
    (lanes := []) (inpw := bank684)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank717 : List W := [
  ⟨11,0x3ff,0x8421,990,0x87de,0,0,0⟩,
  ⟨0xb000,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,
  ⟨0x2c0000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,
  ⟨0x41001,0,0x5ad6b,0,0x5ad6b,0,0,0⟩,
  ⟨0x82002,0xf801f,0x21084,0xd801b,0xd909b,0,0,0⟩,
  ⟨0x208008,0x7fe0,0x84210,0x3de0,0x83df0,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage717 : SubRefute 0x2cb00b 4 :=
  prove_submat (M := 0x2cb00b) (target := 0x8800a) (ngoal := 0x243001) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 4)
    (lanes := []) (inpw := bank717)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank729 : List W := [
  ⟨11,255,0x11111,238,0x111ee,0,0,0⟩,
  ⟨0x2c0000,0xf00,0x66666,0x900,0x66966,0,0,0⟩,
  ⟨0xb000000,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,
  ⟨0x1040001,0xf000,0x33333,0xc000,0x3c333,0,0,0⟩,
  ⟨0x2080002,0xf0f,0x88888,0x707,0x88787,0,0,0⟩,
  ⟨0x8200008,0xf00f0,0x44444,0xb00b0,0xb44b4,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage729 : SubRefute 0xb2c000b 5 :=
  prove_submat (M := 0xb2c000b) (target := 0x908000a) (ngoal := 0x2240001) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank729)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank731 : List W := [
  ⟨11,255,0x11111111,238,0x111111ee,0,0,0⟩,
  ⟨704,0xfff00,0,0xfff00,0xfff00,1,0,1⟩,
  ⟨0x2c0000,0xf00000,0x66666666,0x900000,0x66966666,0,0,0⟩,
  ⟨0xb000000,0xff000000,0x88888888,0x77000000,0x77888888,0,0,0⟩,
  ⟨0x1040041,0xf000f00,0x33333333,0xc000c00,0x3c333c33,0,0,0⟩,
  ⟨0x2080082,0xf0f00f,0x88888888,0x707007,0x88787887,0,0,0⟩,
  ⟨0x8200208,0xf00f00f0,0x44444444,0xb00b00b0,0xb44b44b4,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage731 : SubRefute 0xb2c02cb 6 :=
  prove_submat (M := 0xb2c02cb) (target := 0x90802ca) (ngoal := 0x2240001) (m60 := 0xffffffff) (guard := 32) (binit := 32) (K := 6)
    (lanes := [(0xb2c000b,6)]) (inpw := bank731)
    (by decide +kernel) (stageCons 0xb2c000b 5 stage729 (ball_nil)) (by decide +kernel)

def bank732 : List W := [
  ⟨0xb000,31,0x18c63,28,0x18c7c,0,0,0⟩,
  ⟨0x2c0000,992,0x6318c,608,0x6326c,0,0,0⟩,
  ⟨0xb000000,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,
  ⟨0x1041000,0x7c00,0x294a5,0x6800,0x2e8a5,0,0,0⟩,
  ⟨0x2082000,992,0x94a52,416,0x949b2,0,0,0⟩,
  ⟨0x8208000,0xf801f,0x42108,0xb8017,0xba117,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage732 : SubRefute 0xb2cb000 5 :=
  prove_submat (M := 0xb2cb000) (target := 0x9088000) (ngoal := 0x2243000) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank732)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank760 : List W := [
  ⟨0x2c0000,31,0x18c63,28,0x18c7c,0,0,0⟩,
  ⟨0xb000000,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,
  ⟨0x2c0000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,
  ⟨0x41040000,992,0x4a529,704,0x4a6c9,0,0,0⟩,
  ⟨0x82080000,31,0xa5294,11,0xa528b,0,0,0⟩,
  ⟨0x208200000,0xffc00,0x10842,0xef400,0xef442,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage760 : SubRefute 0x2cb2c0000 5 :=
  prove_submat (M := 0x2cb2c0000) (target := 0x209080000) (ngoal := 0xc2240000) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank760)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank843 : List W := [
  ⟨13,255,0x11111,238,0x111ee,0,0,0⟩,
  ⟨832,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,
  ⟨0x340000,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,
  ⟨0x40041,0xf00,0x55555,0xa00,0x55a55,0,0,0⟩,
  ⟨0x100104,0xf000f,0x22222,0xd000d,0xd222d,0,0,0⟩,
  ⟨0x200208,0xf0f0,0x88888,0x7070,0x87878,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage843 : SubRefute 0x34034d 5 :=
  prove_submat (M := 0x34034d) (target := 0x10024c) (ngoal := 0x240101) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank843)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank846 : List W := [
  ⟨832,255,0x11111,238,0x111ee,0,0,0⟩,
  ⟨0xd000,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,
  ⟨0x340000,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,
  ⟨0x41040,15,0x66666,9,0x66669,0,0,0⟩,
  ⟨0x104100,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩,
  ⟨0x208200,0xf0f0,0x88888,0x7070,0x87878,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage846 : SubRefute 0x34d340 5 :=
  prove_submat (M := 0x34d340) (target := 0x10c240) (ngoal := 0x241100) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank846)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank862 : List W := [
  ⟨832,255,0x11111111,238,0x111111ee,0,0,0⟩,
  ⟨0xd000,0xff00,0x22222222,0xdd00,0x2222dd22,0,0,0⟩,
  ⟨0x340000,0xf0000,0xcccccccc,0x30000,0xccc3cccc,0,0,0⟩,
  ⟨0xd000000,0xfff00000,0,0xfff00000,0xfff00000,1,0,1⟩,
  ⟨0x1041040,0xf0000f,0x66666666,0x900009,0x66966669,0,0,0⟩,
  ⟨0x4104100,0xf0f0f00,0x11111111,0xe0e0e00,0x1e1e1e11,0,0,0⟩,
  ⟨0x8208200,0xf000f0f0,0x88888888,0x70007070,0x78887878,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage862 : SubRefute 0xd34d340 6 :=
  prove_submat (M := 0xd34d340) (target := 0xd10c240) (ngoal := 0x241100) (m60 := 0xffffffff) (guard := 32) (binit := 32) (K := 6)
    (lanes := [(0x34d340,6)]) (inpw := bank862)
    (by decide +kernel) (stageCons 0x34d340 5 stage846 (ball_nil)) (by decide +kernel)

def bank870 : List W := [
  ⟨832,63,0x9249,54,0x9276,0,0,0⟩,
  ⟨0xd000,0xfc0,0x12492,0xb40,0x12b52,0,0,0⟩,
  ⟨0x340000000,0x3f000,0x24924,0x1b000,0x1b924,0,0,0⟩,
  ⟨0x40001040,7,0x36db6,1,0x36db1,0,0,0⟩,
  ⟨0x100004100,0x71c0,0x9249,0x6180,0xe389,0,0,0⟩,
  ⟨0x200008200,0x38e38,0,0x38e38,0x38e38,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage870 : SubRefute 0x34000d340 4 :=
  prove_submat (M := 0x34000d340) (target := 0x30000c240) (ngoal := 0x40001100) (m60 := 0x3ffff) (guard := 0) (binit := 0) (K := 4)
    (lanes := []) (inpw := bank870)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank874 : List W := [
  ⟨832,255,0x11111,238,0x111ee,0,0,0⟩,
  ⟨0x340000,0xf00,0x66666,0x900,0x66966,0,0,0⟩,
  ⟨0x340000000,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,
  ⟨0x40040040,15,0xaaaaa,5,0xaaaa5,0,0,0⟩,
  ⟨0x100100100,0xff00,0x11111,0xee00,0x1ee11,0,0,0⟩,
  ⟨0x200200200,0xf00f0,0x44444,0xb00b0,0xb44b4,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage874 : SubRefute 0x340340340 5 :=
  prove_submat (M := 0x340340340) (target := 0x300100240) (ngoal := 0x40240100) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank874)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank890 : List W := [
  ⟨832,255,0x11111111,238,0x111111ee,0,0,0⟩,
  ⟨0x340000,0xf00,0x66666666,0x900,0x66666966,0,0,0⟩,
  ⟨0xd000000,0xfff000,0,0xfff000,0xfff000,1,0,1⟩,
  ⟨0x340000000,0xff000000,0x88888888,0x77000000,0x77888888,0,0,0⟩,
  ⟨0x41040040,0xf00f,0xaaaaaaaa,0x5005,0xaaaa5aa5,0,0,0⟩,
  ⟨0x104100100,0xf0f0f00,0x11111111,0xe0e0e00,0x1e1e1e11,0,0,0⟩,
  ⟨0x208200200,0xf0f000f0,0x44444444,0xb0b000b0,0xb4b444b4,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage890 : SubRefute 0x34d340340 6 :=
  prove_submat (M := 0x34d340340) (target := 0x30d100240) (ngoal := 0x40240100) (m60 := 0xffffffff) (guard := 32) (binit := 32) (K := 6)
    (lanes := [(0x340340340,6)]) (inpw := bank890)
    (by decide +kernel) (stageCons 0x340340340 5 stage874 (ball_nil)) (by decide +kernel)

def bank910 : List W := [
  ⟨896,63,0x9249,54,0x9276,0,0,0⟩,
  ⟨0xe000,0xfc0,0x12492,0xb40,0x12b52,0,0,0⟩,
  ⟨0x380000,0x3f000,0x24924,0x1b000,0x1b924,0,0,0⟩,
  ⟨0x82080,0x7007,0x12492,0x5005,0x15495,0,0,0⟩,
  ⟨0x104100,0x381c0,0x9249,0x30180,0x31389,0,0,0⟩,
  ⟨0x208200,0xe38,0x24924,0x618,0x2471c,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage910 : SubRefute 0x38e380 5 :=
  prove_submat (M := 0x38e380) (target := 0x18c280) (ngoal := 0x202100) (m60 := 0x3ffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank910)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank922 : List W := [
  ⟨896,63,0x9249,54,0x9276,0,0,0⟩,
  ⟨0x380000,0xfc0,0x12492,0xb40,0x12b52,0,0,0⟩,
  ⟨0xe000000,0x3f000,0x24924,0x1b000,0x1b924,0,0,0⟩,
  ⟨0x2080080,455,0x24924,195,0x248e3,0,0,0⟩,
  ⟨0x4100100,0x7e00,0x9249,0x6c00,0xec49,0,0,0⟩,
  ⟨0x8200200,0x38038,0x12492,0x28028,0x2a4aa,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage922 : SubRefute 0xe380380 5 :=
  prove_submat (M := 0xe380380) (target := 0xc180280) (ngoal := 0x2200100) (m60 := 0x3ffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank922)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank934 : List W := [
  ⟨896,63,0x9249,54,0x9276,0,0,0⟩,
  ⟨0xe000,0xfc0,0x12492,0xb40,0x12b52,0,0,0⟩,
  ⟨0x380000000,0x3f000,0x24924,0x1b000,0x1b924,0,0,0⟩,
  ⟨0x80002080,7,0x36db6,1,0x36db1,0,0,0⟩,
  ⟨0x100004100,0x71c0,0x9249,0x6180,0xe389,0,0,0⟩,
  ⟨0x200008200,0x38e38,0,0x38e38,0x38e38,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage934 : SubRefute 0x38000e380 4 :=
  prove_submat (M := 0x38000e380) (target := 0x30000c280) (ngoal := 0x80002100) (m60 := 0x3ffff) (guard := 0) (binit := 0) (K := 4)
    (lanes := []) (inpw := bank934)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank938 : List W := [
  ⟨896,63,0x9249,54,0x9276,0,0,0⟩,
  ⟨0x380000,0xfc0,0x12492,0xb40,0x12b52,0,0,0⟩,
  ⟨0x380000000,0x3f000,0x24924,0x1b000,0x1b924,0,0,0⟩,
  ⟨0x80080080,455,0x24924,195,0x248e3,0,0,0⟩,
  ⟨0x100100100,0x7e00,0x9249,0x6c00,0xec49,0,0,0⟩,
  ⟨0x200200200,0x38038,0x12492,0x28028,0x2a4aa,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage938 : SubRefute 0x380380380 5 :=
  prove_submat (M := 0x380380380) (target := 0x300180280) (ngoal := 0x80200100) (m60 := 0x3ffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank938)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank940 : List W := [
  ⟨0xe000,63,0x9249,54,0x9276,0,0,0⟩,
  ⟨0x380000,0xfc0,0x12492,0xb40,0x12b52,0,0,0⟩,
  ⟨0x380000000,0x3f000,0x24924,0x1b000,0x1b924,0,0,0⟩,
  ⟨0x80082000,448,0x2db6d,128,0x2daad,0,0,0⟩,
  ⟨0x100104000,0x7e07,0,0x7e07,0x7e07,0,0,0⟩,
  ⟨0x200208000,0x38038,0x12492,0x28028,0x2a4aa,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage940 : SubRefute 0x38038e000 4 :=
  prove_submat (M := 0x38038e000) (target := 0x30018c000) (ngoal := 0x80202000) (m60 := 0x3ffff) (guard := 0) (binit := 0) (K := 4)
    (lanes := []) (inpw := bank940)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank967 : List W := [
  ⟨15,0xfff,0x11111111,0xeee,0x11111eee,0,0,0⟩,
  ⟨960,0xfff000,0x22222222,0xddd000,0x22ddd222,0,0,0⟩,
  ⟨0xf000,0xff000000,0xcccccccc,0x33000000,0x33cccccc,0,0,0⟩,
  ⟨0x1041,0xf000,0x55555555,0xa000,0x5555a555,0,0,0⟩,
  ⟨0x2082,0xf000f,0x88888888,0x70007,0x88878887,0,0,0⟩,
  ⟨0x4104,0xf0000f0,0x22222222,0xd0000d0,0x2d2222d2,0,0,0⟩,
  ⟨0x8208,0xf0f00f00,0,0xf0f00f00,0xf0f00f00,1,0,1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage967 : SubRefute 0xf3cf 6 :=
  prove_submat (M := 0xf3cf) (target := 0xc2ce) (ngoal := 0x3101) (m60 := 0xffffffff) (guard := 32) (binit := 32) (K := 6)
    (lanes := [(0x71c7,6)]) (inpw := bank967)
    (by decide +kernel) (stageCons 0x71c7 5 stage455 (ball_nil)) (by decide +kernel)

def bank971 : List W := [
  ⟨15,0xfff,0x11111111,0xeee,0x11111eee,0,0,0⟩,
  ⟨960,0xfff000,0x22222222,0xddd000,0x22ddd222,0,0,0⟩,
  ⟨0x3c0000,0xff000000,0xcccccccc,0x33000000,0x33cccccc,0,0,0⟩,
  ⟨0x40041,0xf000,0x55555555,0xa000,0x5555a555,0,0,0⟩,
  ⟨0x80082,0xf0f000f,0,0xf0f000f,0xf0f000f,1,0,1⟩,
  ⟨0x100104,0xf00000f0,0x22222222,0xd00000d0,0xd22222d2,0,0,0⟩,
  ⟨0x200208,0xf00f00,0x88888888,0x700700,0x88788788,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage971 : SubRefute 0x3c03cf 6 :=
  prove_submat (M := 0x3c03cf) (target := 0x1802ce) (ngoal := 0x240101) (m60 := 0xffffffff) (guard := 32) (binit := 32) (K := 6)
    (lanes := [(0x34034d,6)]) (inpw := bank971)
    (by decide +kernel) (stageCons 0x34034d 5 stage843 (ball_nil)) (by decide +kernel)

def bank975 : List W := [
  ⟨15,0x3ffff,0x41041041041041,0x3efbe,0x4104104107efbe,0x40001000001,0,0x40001000001⟩,
  ⟨960,0xffffc0000,0x82082082082082,0xf7df40000,0x82082f7df42082,0x1000000000,0,0x1000000000⟩,
  ⟨0xf000,0xfff000000000,0x30c30c30c30c30c,0xcf3000000000,0x30ccf330c30c30c,0x40001000,0,0x40001000⟩,
  ⟨0x3c0000,0xfff000000000000,0xc30c30c30c30c30,0x3cf000000000000,0x3cfc30c30c30c30,0x40040,0,0x40040⟩,
  ⟨0x41041,0xfc0000,0x555555555555555,0xa80000,0x555555555a95555,1,0,1⟩,
  ⟨0x82082,0x3f00003f00003f,0x208208208208208,0x37000037000037,0x237208237208237,0x1001000,0,0x1001000⟩,
  ⟨0x104104,0xfc003f000000fc0,0x82082082082082,0xf4003d000000f40,0xf420bd082082f42,0x1000000000,0,0x1000000000⟩,
  ⟨0x208208,0xfc0fc003f000,0x820820820820820,0x7c07c001f000,0x8207e07e081f820,0x40000000040,0,0x40000000040⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage975 : SubRefute 0x3cf3cf 8 :=
  prove_submat (M := 0x3cf3cf) (target := 0x18c2ce) (ngoal := 0x243101) (m60 := 0xfffffffffffffff) (guard := 0x820820820820) (binit := 0x8a38628628a2) (K := 8)
    (lanes := [(0x38e380,6),(0x71c7,6),(0x34034d,6),(0xf3cf,7),(0x34d340,6),(0x3c03cf,7),(0x2cb00b,5),(0x1c71c0,6)]) (inpw := bank975)
    (by decide +kernel) (stageCons 0x38e380 5 stage910 (stageCons 0x71c7 5 stage455 (stageCons 0x34034d 5 stage843 (stageCons 0xf3cf 6 stage967 (stageCons 0x34d340 5 stage846 (stageCons 0x3c03cf 6 stage971 (stageCons 0x2cb00b 4 stage717 (stageCons 0x1c71c0 5 stage462 (ball_nil))))))))) (by decide +kernel)

def bank981 : List W := [
  ⟨15,0xfff,0x11111111,0xeee,0x11111eee,0,0,0⟩,
  ⟨0xf000,0xff000,0x66666666,0x99000,0x66699666,0,0,0⟩,
  ⟨0xf000000,0xfff00000,0x88888888,0x77700000,0x77788888,0,0,0⟩,
  ⟨0x1001001,0xf00000,0x33333333,0xc00000,0x33c33333,0,0,0⟩,
  ⟨0x2002002,15,0xcccccccc,3,0xccccccc3,0,0,0⟩,
  ⟨0x4004004,0xf00f0f0,0,0xf00f0f0,0xf00f0f0,0,0,0⟩,
  ⟨0x8008008,0xf00f0f00,0,0xf00f0f00,0xf00f0f00,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage981 : SubRefute 0xf00f00f 4 :=
  prove_submat (M := 0xf00f00f) (target := 0xd00c00e) (ngoal := 0x2003001) (m60 := 0xffffffff) (guard := 0) (binit := 0) (K := 4)
    (lanes := []) (inpw := bank981)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank982 : List W := [
  ⟨960,0xfff,0x11111111,0xeee,0x11111eee,0,0,0⟩,
  ⟨0xf000,0xff000,0x66666666,0x99000,0x66699666,0,0,0⟩,
  ⟨0xf000000,0xfff00000,0x88888888,0x77700000,0x77788888,0,0,0⟩,
  ⟨0x1001040,0xf0000f,0x22222222,0xd0000d,0x22d2222d,0,0,0⟩,
  ⟨0x2002080,240,0xcccccccc,48,0xcccccc3c,0,0,0⟩,
  ⟨0x4004100,0xf00f000,0x11111111,0xe00e000,0x1e11e111,0,0,0⟩,
  ⟨0x8008200,0xf00f0f00,0,0xf00f0f00,0xf00f0f00,1,0,1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage982 : SubRefute 0xf00f3c0 6 :=
  prove_submat (M := 0xf00f3c0) (target := 0xd00c2c0) (ngoal := 0x2003100) (m60 := 0xffffffff) (guard := 32) (binit := 32) (K := 6)
    (lanes := [(0x70071c0,6)]) (inpw := bank982)
    (by decide +kernel) (stageCons 0x70071c0 5 stage470 (ball_nil)) (by decide +kernel)

def bank990 : List W := [
  ⟨960,0x3ffff,0x41041041041041,0x3efbe,0x4104104107efbe,0x1000,0,0x1000⟩,
  ⟨0xf000,0x3ffc0000,0x186186186186186,0x39e40000,0x1861861b9e46186,0x1000001,0,0x1000001⟩,
  ⟨0x3c0000,0x3ffc0000000,0x618618618618618,0x279c0000000,0x6186279d8618618,0x1000040000,0,0x1000040000⟩,
  ⟨0xf000000,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,0x40000040,0,0x40000040⟩,
  ⟨0x1041040,0xfc000000003f,0x28a28a28a28a28a,0xd40000000035,0x28ad4a28a28a2b5,0x41000000,0,0x41000000⟩,
  ⟨0x2082080,0xfc0000fc0,0x924924924924924,0x6c00006c0,0x9249246e49246e4,0x40000000040,0,0x40000000040⟩,
  ⟨0x4104100,0x3f03f000fc0000,0x41041041041041,0x3e03e000f80000,0x7e07e041f81041,0x1000,0,0x1000⟩,
  ⟨0x8208200,0xfc000003f03f000,0x410410410410410,0xbc000002f02f000,0xbd041042f42f410,0x40001,0,0x40001⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage990 : SubRefute 0xf3cf3c0 8 :=
  prove_submat (M := 0xf3cf3c0) (target := 0xd18c2c0) (ngoal := 0x2243100) (m60 := 0xfffffffffffffff) (guard := 0x820820820820) (binit := 0x8618a28a28a2) (K := 8)
    (lanes := [(0x71c01c0,6),(0x34d340,6),(0xb2cb000,6),(0x70071c0,6),(0xe380380,6),(0x38e380,6),(0xf00f3c0,7),(0xd34d340,7)]) (inpw := bank990)
    (by decide +kernel) (stageCons 0x71c01c0 5 stage474 (stageCons 0x34d340 5 stage846 (stageCons 0xb2cb000 5 stage732 (stageCons 0x70071c0 5 stage470 (stageCons 0xe380380 5 stage922 (stageCons 0x38e380 5 stage910 (stageCons 0xf00f3c0 6 stage982 (stageCons 0xd34d340 6 stage862 (ball_nil))))))))) (by decide +kernel)

def bank1010 : List W := [
  ⟨960,0xfff,0x11111111,0xeee,0x11111eee,0,0,0⟩,
  ⟨0xf000000,0xfff000,0x22222222,0xddd000,0x22ddd222,0,0,0⟩,
  ⟨0x3c0000000,0xff000000,0xcccccccc,0x33000000,0x33cccccc,0,0,0⟩,
  ⟨0x41000040,0xf00f,0x44444444,0xb00b,0x4444b44b,0,0,0⟩,
  ⟨0x82000080,240,0xaaaaaaaa,80,0xaaaaaa5a,0,0,0⟩,
  ⟨0x104000100,0xf0f0000,0x11111111,0xe0e0000,0x1e1e1111,0,0,0⟩,
  ⟨0x208000200,0xf0f00f00,0,0xf0f00f00,0xf0f00f00,1,0,1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1010 : SubRefute 0x3cf0003c0 6 :=
  prove_submat (M := 0x3cf0003c0) (target := 0x30d0002c0) (ngoal := 0xc2000100) (m60 := 0xffffffff) (guard := 32) (binit := 32) (K := 6)
    (lanes := [(0x1c70001c0,6)]) (inpw := bank1010)
    (by decide +kernel) (stageCons 0x1c70001c0 5 stage498 (ball_nil)) (by decide +kernel)

def bank1015 : List W := [
  ⟨15,0x1fffff,0x1020408102040810204081,0x1fbf7e,0x10204081020408103fbf7e,0x40040041,0,0x40040041⟩,
  ⟨960,0x3ffffe00000,0x2040810204081020408102,0x3efdfa00000,0x20408102040befdfa08102,0x1000000,0,0x1000000⟩,
  ⟨0xf000,0xfffc0000000000,0xc183060c183060c183060c,0xe7cc0000000000,0xc183060ce7cc60c183060c,0x40040,0,0x40040⟩,
  ⟨0xf000000,0x1fffff00000000000000,0x10204081020408102040810,0x1bf7ef00000000000000,0x1021bf7ef20408102040810,0x40000001,0,0x40000001⟩,
  ⟨0x3c0000000,0x7ffe0000000000000000000,0x60c183060c183060c183060,0x1f3e0000000000000000000,0x1f3f83060c183060c183060,0x1000000,0,0x1000000⟩,
  ⟨0x41001041,0x7f0000000fe00000,0x254a952a54a952a54a952a5,0x5a0000000b400000,0x254a952da4a952a5b4952a5,0x40000000,0,0x40000000⟩,
  ⟨0x82002082,0x7f000007f,0x58b162c58b162c58b162c58,0x270000027,0x58b162c58b162c27b162c27,1,0,1⟩,
  ⟨0x104004104,0xfe03f8001fc0000003f80,0x2040810204081020408102,0xfa03e8001f40000003e80,0x2fa0be8205f4102040be82,0,0,0⟩,
  ⟨0x208008208,0x7f01fc000fe03f8001fc000,0,0x7f01fc000fe03f8001fc000,0x7f01fc000fe03f8001fc000,0x1040,0,0x1040⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1015 : SubRefute 0x3cf00f3cf 8 :=
  prove_submat (M := 0x3cf00f3cf) (target := 0x30d00c2ce) (ngoal := 0xc2003101) (m60 := 0x7ffffffffffffffffffffff) (guard := 0x820820820) (binit := 0x8e38608a3) (K := 8)
    (lanes := [(0x34000d340,5),(0x1c70001c0,6),(0x1c70071c7,8),(0x3cf0003c0,7),(0xf00f00f,5),(0x38000e380,5)]) (inpw := bank1015)
    (by decide +kernel) (stageCons 0x34000d340 4 stage870 (stageCons 0x1c70001c0 5 stage498 (stageCons 0x1c70071c7 7 stage503 (stageCons 0x3cf0003c0 6 stage1010 (stageCons 0xf00f00f 4 stage981 (stageCons 0x38000e380 4 stage934 (ball_nil))))))) (by decide +kernel)

def bank1018 : List W := [
  ⟨960,0x3ffff,0x41041041041041,0x3efbe,0x4104104107efbe,0x1000,0,0x1000⟩,
  ⟨0x3c0000,0x3ffc0000,0x186186186186186,0x39e40000,0x1861861b9e46186,0x1000000040,0,0x1000000040⟩,
  ⟨0xf000000,0xffffc0000000,0x208208208208208,0xdf7dc0000000,0x208df7dc8208208,0x40040000,0,0x40040000⟩,
  ⟨0x3c0000000,0xfff000000000000,0xc30c30c30c30c30,0x3cf000000000000,0x3cfc30c30c30c30,0x1000001,0,0x1000001⟩,
  ⟨0x41040040,0xfc000003f,0x492492492492492,0xb4000002d,0x492492b524924ad,0x40000001,0,0x40000001⟩,
  ⟨0x82080080,0xfc0fc0,0xa28a28a28a28a28,0x5c05c0,0xa28a28a285e85e8,0x40000040000,0,0x40000040000⟩,
  ⟨0x104100100,0x3f03f03f000000,0x41041041041041,0x3e03e03e000000,0x7e07e07e041041,0x1000,0,0x1000⟩,
  ⟨0x208200200,0xfc0fc000003f000,0x104104104104104,0xec0ec000003b000,0xec4ec410413b104,0x1000040,0,0x1000040⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1018 : SubRefute 0x3cf3c03c0 8 :=
  prove_submat (M := 0x3cf3c03c0) (target := 0x30d1802c0) (ngoal := 0xc2240100) (m60 := 0xfffffffffffffff) (guard := 0x820820820820) (binit := 0x8618a28a28a2) (K := 8)
    (lanes := [(0xe380380,6),(0x1c70001c0,6),(0x2cb2c0000,6),(0x340340340,6),(0x71c01c0,6),(0x380380380,6),(0x3cf0003c0,7),(0x34d340340,7)]) (inpw := bank1018)
    (by decide +kernel) (stageCons 0xe380380 5 stage922 (stageCons 0x1c70001c0 5 stage498 (stageCons 0x2cb2c0000 5 stage760 (stageCons 0x340340340 5 stage874 (stageCons 0x71c01c0 5 stage474 (stageCons 0x380380380 5 stage938 (stageCons 0x3cf0003c0 6 stage1010 (stageCons 0x34d340340 6 stage890 (ball_nil))))))))) (by decide +kernel)

def bank1023 : List W := [
  ⟨15,0x7ffffff,0x40201008040201008040201008040201,0x7fbfdfe,0x4020100804020100804020100ffbfdfe,0x41001001040040040001041040041,0,0x41001001040040040001041040041⟩,
  ⟨960,0x3ffffff8000000,0x80402010080402010080402010080402,0x3fbfdfe8000000,0x804020100804020100bfbfdfe8080402,0x1040001000000001000001,0,0x1040001000000001000001⟩,
  ⟨0xf000,0xffffc0000000000000,0x30180c06030180c06030180c06030180c,0xf9fcc0000000000000,0x30180c06030180cf9fcc180c06030180c,0x41040000001001000,0,0x41040000001001000⟩,
  ⟨0x3c0000,0x3ffff000000000000000000,0xc06030180c06030180c06030180c06030,0x39fcf000000000000000000,0xc06030180c39fcf180c06030180c06030,0x1041000001000041040040001040,0,0x1041000001000041040040001040⟩,
  ⟨0xf000000,0x1ffffffc0000000000000000000000,0x1008040201008040201008040201008040,0x1bfdfefc0000000000000000000000,0x10081bfdfefc8040201008040201008040,0x1001041001000001001040040041,0,0x1001041001000001001040040041⟩,
  ⟨0x3c0000000,0x7fffe00000000000000000000000000000,0x6030180c06030180c06030180c06030180,0x1fcfe00000000000000000000000000000,0x1fcff80c06030180c06030180c06030180,0x40041001001001000041000,0,0x40041001001001000041000⟩,
  ⟨0x41041041,0x7fc0000000000000ff8000000,0x2552a954aa552a954aa552a954aa552a95,0x5a80000000000000b50000000,0x2552a954ada92a954aa552a95b52552a95,0x1000001000000000000040040001,0,0x1000001000000000000040040001⟩,
  ⟨0x82082082,0x1ff0000001ff0000001ff,0x5229148a45229148a45229148a45229148,0xb70000000b70000000b7,0x5229148a452290b7a452290b7a452290b7,0x1000000000000001000000040,0,0x1000000000000001000000040⟩,
  ⟨0x104104104,0x3fe00ff803fe00007fc000000003fe00,0x80402010080402010080402010080402,0x3fa00fe803fa00007f4000000003fa00,0xbfa02fe80bfa02017f404020100bfa02,0x40001000000001000001,0,0x40001000000001000001⟩,
  ⟨0x208208208,0x7fc01ff000000000ff803fe00007fc0000,0x804020100804020100804020100804020,0x77c01df000000000ef803be000077c0000,0x77c41df100804020ef883be201077c4020,0x40000000000000041040040001040,0,0x40000000000000041040040001040⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1023 : SubRefute 0x3cf3cf3cf 10 :=
  prove_submat (M := 0x3cf3cf3cf) (target := 0x30d18c2ce) (ngoal := 0xc2243101) (m60 := 0x7fffffffffffffffffffffffffffffffff) (guard := 0x820820820820820820820820820820) (binit := 0x8a58658659238649248a49a49249a6) (K := 10)
    (lanes := [(0x28028a000,4),(0x140005140,4),(0x70001c7,6),(0x38e380,6),(0x2cb2c0000,6),(0x180006180,4),(0x34d340,6),(0x1c70071c7,8),(0x71c7,6),(0x1c70001c0,6),(0xb2c000b,6),(0x3cf3c03c0,9),(0xf3cf,7),(0xb2cb000,6),(0x38038e000,5),(0x3cf3cf,9),(0x34000d340,5),(0x3cf00f3cf,9),(0x38000e380,5),(0x1c71c71c0,8)]) (inpw := bank1023)
    (by decide +kernel) (stageCons 0x28028a000 3 stage684 (stageCons 0x140005140 3 stage358 (stageCons 0x70001c7 5 stage467 (stageCons 0x38e380 5 stage910 (stageCons 0x2cb2c0000 5 stage760 (stageCons 0x180006180 3 stage422 (stageCons 0x34d340 5 stage846 (stageCons 0x1c70071c7 7 stage503 (stageCons 0x71c7 5 stage455 (stageCons 0x1c70001c0 5 stage498 (stageCons 0xb2c000b 5 stage729 (stageCons 0x3cf3c03c0 8 stage1018 (stageCons 0xf3cf 6 stage967 (stageCons 0xb2cb000 5 stage732 (stageCons 0x38038e000 4 stage940 (stageCons 0x3cf3cf 8 stage975 (stageCons 0x34000d340 4 stage870 (stageCons 0x3cf00f3cf 8 stage1015 (stageCons 0x38000e380 4 stage934 (stageCons 0x1c71c71c0 7 stage510 (ball_nil))))))))))))))))))))) (by decide +kernel)

def bank1235 : List W := [
  ⟨19,31,0x18c63,28,0x18c7c,0,0,0⟩,
  ⟨0x4c0,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,
  ⟨0x13000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,
  ⟨0x1000041,0xf83e0,0x8421,0xf03c0,0xf07c1,0,0,0⟩,
  ⟨0x2000082,0x7c1f,0x42108,0x5c17,0x45d17,0,0,0⟩,
  ⟨0x10000410,0,0xb5ad6,0,0xb5ad6,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1235 : SubRefute 0x130004d3 4 :=
  prove_submat (M := 0x130004d3) (target := 0x10000c2) (ngoal := 0x12000411) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 4)
    (lanes := []) (inpw := bank1235)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank1238 : List W := [
  ⟨0x4c0,0xfff,0x1041,0xfbe,0x1fbe,0,0,0⟩,
  ⟨0x13000,0,0xe38e,0,0xe38e,0,0,0⟩,
  ⟨0x13000000,0x3f000,0x30c30,0xf000,0xfc30,0,0,0⟩,
  ⟨0x1001040,0x3f03f,0x2082,0x3d03d,0x3d0bd,0,0,0⟩,
  ⟨0x2002080,0xfc0,0x14514,0xac0,0x14ad4,0,0,0⟩,
  ⟨0x10010400,0,0x29a69,0,0x29a69,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1238 : SubRefute 0x130134c0 3 :=
  prove_submat (M := 0x130134c0) (target := 0x10000c0) (ngoal := 0x12013400) (m60 := 0x3ffff) (guard := 0) (binit := 0) (K := 3)
    (lanes := []) (inpw := bank1238)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank1242 : List W := [
  ⟨0x4c0,0x3ff,0x8421,990,0x87de,0,0,0⟩,
  ⟨0x4c0000,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,
  ⟨0x13000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,
  ⟨0x1040040,0xf801f,0x10842,0xe801d,0xe885d,0,0,0⟩,
  ⟨0x2080080,0x7fe0,0x42108,0x5ee0,0x45ee8,0,0,0⟩,
  ⟨0x10400400,0,0xad6b5,0,0xad6b5,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1242 : SubRefute 0x134c04c0 4 :=
  prove_submat (M := 0x134c04c0) (target := 0x10800c0) (ngoal := 0x12440400) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 4)
    (lanes := []) (inpw := bank1242)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank1366 : List W := [
  ⟨0x540,31,0x18c63,28,0x18c7c,0,0,0⟩,
  ⟨0x15000,992,0x6318c,608,0x6326c,0,0,0⟩,
  ⟨0x15000000,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,
  ⟨0x1001040,0x7c1f,0x21084,0x6c1b,0x26c9b,0,0,0⟩,
  ⟨0x4004100,0xf83e0,0x8421,0xf03c0,0xf07c1,0,0,0⟩,
  ⟨0x10010400,0,0xd6b5a,0,0xd6b5a,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1366 : SubRefute 0x15015540 4 :=
  prove_submat (M := 0x15015540) (target := 0x5004040) (ngoal := 0x10011500) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 4)
    (lanes := []) (inpw := bank1366)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank1394 : List W := [
  ⟨0x540,31,0x18c63,28,0x18c7c,0,0,0⟩,
  ⟨0x15000000,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,
  ⟨0x540000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,
  ⟨0x41000040,0x3ff,0x42108,759,0x422f7,0,0,0⟩,
  ⟨0x104000100,0xffc00,0x8421,0xf7800,0xf7821,0,0,0⟩,
  ⟨0x410000400,0,0xb5ad6,0,0xb5ad6,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1394 : SubRefute 0x555000540 4 :=
  prove_submat (M := 0x555000540) (target := 0x105000040) (ngoal := 0x450000500) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 4)
    (lanes := []) (inpw := bank1394)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank1415 : List W := [
  ⟨22,0x3ff,0x8421,990,0x87de,0,0,0⟩,
  ⟨0x580,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,
  ⟨0x16000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,
  ⟨0x2082,0x7c1f,0x42108,0x5c17,0x45d17,0,0,0⟩,
  ⟨0x4104,0xf83e0,0x10842,0xe83a0,0xe8ba2,0,0,0⟩,
  ⟨0x10410,0,0xad6b5,0,0xad6b5,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1415 : SubRefute 0x16596 4 :=
  prove_submat (M := 0x16596) (target := 0x4086) (ngoal := 0x12510) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 4)
    (lanes := []) (inpw := bank1415)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank1443 : List W := [
  ⟨22,0x3ff,0x8421,990,0x87de,0,0,0⟩,
  ⟨0x580,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,
  ⟨0x580000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,
  ⟨0x80000082,0x7c1f,0x42108,0x5c17,0x45d17,0,0,0⟩,
  ⟨0x100000104,0xf83e0,0x10842,0xe83a0,0xe8ba2,0,0,0⟩,
  ⟨0x400000410,0,0xad6b5,0,0xad6b5,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1443 : SubRefute 0x580000596 4 :=
  prove_submat (M := 0x580000596) (target := 0x100000086) (ngoal := 0x480000510) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 4)
    (lanes := []) (inpw := bank1443)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank1479 : List W := [
  ⟨23,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0,0,0⟩,
  ⟨0x5c0,0xfffc000,0xc183060c,0xe7cc000,0xce7cc60c,0,0,0⟩,
  ⟨0x17000,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0,0,0⟩,
  ⟨0x1041,0x1fc000,0x112244891,0x1b8000,0x1123b8891,64,0,64⟩,
  ⟨0x2082,0xfe0007f,0x204081020,0xbe0005f,0x20be8105f,0,0,0⟩,
  ⟨0x4104,0x7f0003f80,0x40810204,0x7b0003d80,0x7b0813d84,0,0,0⟩,
  ⟨0x10410,0,0x4a952a54a,0,0x4a952a54a,1,0,1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1479 : SubRefute 0x175d7 6 :=
  prove_submat (M := 0x175d7) (target := 0x40c6) (ngoal := 0x13511) (m60 := 0x7ffffffff) (guard := 0x820) (binit := 0x860) (K := 6)
    (lanes := [(0x71c7,6),(0x16596,5)]) (inpw := bank1479)
    (by decide +kernel) (stageCons 0x71c7 5 stage455 (stageCons 0x16596 4 stage1415 (ball_nil))) (by decide +kernel)

def bank1494 : List W := [
  ⟨0x5c0,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0,0,0⟩,
  ⟨0x17000,0x1fc000,0x1c3870e1c,0x18c000,0x1c398ce1c,0,0,0⟩,
  ⟨0x17000000,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,
  ⟨0x1001040,0xfe0007f,0x40810204,0xf60007b,0x4f61027b,0,0,0⟩,
  ⟨0x2002080,0x3f80,0x2850a1428,0x2b80,0x2850a2ba8,64,0,64⟩,
  ⟨0x4004100,0x7f01fc000,0x10204081,0x7e01f8000,0x7e03f8081,0,0,0⟩,
  ⟨0x10010400,0,0x52a54a952,0,0x52a54a952,1,0,1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1494 : SubRefute 0x170175c0 6 :=
  prove_submat (M := 0x170175c0) (target := 0x50040c0) (ngoal := 0x12013500) (m60 := 0x7ffffffff) (guard := 0x820) (binit := 0x860) (K := 6)
    (lanes := [(0x70071c0,6),(0x15015540,5)]) (inpw := bank1494)
    (by decide +kernel) (stageCons 0x70071c0 5 stage470 (stageCons 0x15015540 4 stage1366 (ball_nil))) (by decide +kernel)

def bank1507 : List W := [
  ⟨23,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0,0,0⟩,
  ⟨0x5c0,0xfffc000,0xc183060c,0xe7cc000,0xce7cc60c,0,0,0⟩,
  ⟨0x5c0000000,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0,0,0⟩,
  ⟨0x40000041,0x1fc000,0x112244891,0x1b8000,0x1123b8891,64,0,64⟩,
  ⟨0x80000082,0xfe0007f,0x204081020,0xbe0005f,0x20be8105f,0,0,0⟩,
  ⟨0x100000104,0x7f0003f80,0x40810204,0x7b0003d80,0x7b0813d84,0,0,0⟩,
  ⟨0x400000410,0,0x4a952a54a,0,0x4a952a54a,1,0,1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1507 : SubRefute 0x5c00005d7 6 :=
  prove_submat (M := 0x5c00005d7) (target := 0x1000000c6) (ngoal := 0x4c0000511) (m60 := 0x7ffffffff) (guard := 0x820) (binit := 0x860) (K := 6)
    (lanes := [(0x1c00001c7,6),(0x580000596,5)]) (inpw := bank1507)
    (by decide +kernel) (stageCons 0x1c00001c7 5 stage483 (stageCons 0x580000596 4 stage1443 (ball_nil))) (by decide +kernel)

def bank1522 : List W := [
  ⟨0x5c0,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0,0,0⟩,
  ⟨0x17000000,0xfffc000,0xc183060c,0xe7cc000,0xce7cc60c,0,0,0⟩,
  ⟨0x5c0000000,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0,0,0⟩,
  ⟨0x41000040,0x1fc07f,0x102040810,0x1bc06f,0x1021bc86f,0,0,0⟩,
  ⟨0x82000080,0x3f80,0x244891224,0x2d80,0x244892da4,64,0,64⟩,
  ⟨0x104000100,0x7ffe00000,0x10204081,0x7efc00000,0x7efc04081,0,0,0⟩,
  ⟨0x410000400,0,0x4a952a54a,0,0x4a952a54a,1,0,1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1522 : SubRefute 0x5d70005c0 6 :=
  prove_submat (M := 0x5d70005c0) (target := 0x1050000c0) (ngoal := 0x4d2000500) (m60 := 0x7ffffffff) (guard := 0x820) (binit := 0x860) (K := 6)
    (lanes := [(0x1c70001c0,6),(0x555000540,5)]) (inpw := bank1522)
    (by decide +kernel) (stageCons 0x1c70001c0 5 stage498 (stageCons 0x555000540 4 stage1394 (ball_nil))) (by decide +kernel)

def bank1614 : List W := [
  ⟨0x640,0xfff,0x1041,0xfbe,0x1fbe,0,0,0⟩,
  ⟨0x19000,0x3f000,0x6186,0x39000,0x39186,0,0,0⟩,
  ⟨0x640000,0,0x38e38,0,0x38e38,0,0,0⟩,
  ⟨0x41040,63,0xa28a,53,0xa2b5,0,0,0⟩,
  ⟨0x208200,0x3ffc0,0x10410,0x2fbc0,0x2fbd0,0,0,0⟩,
  ⟨0x410400,0,0x25965,0,0x25965,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1614 : SubRefute 0x659640 3 :=
  prove_submat (M := 0x659640) (target := 0x8240) (ngoal := 0x651400) (m60 := 0x3ffff) (guard := 0) (binit := 0) (K := 3)
    (lanes := []) (inpw := bank1614)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank1642 : List W := [
  ⟨0x640,0xfff,0x1041,0xfbe,0x1fbe,0,0,0⟩,
  ⟨0x640000,0,0xe38e,0,0xe38e,0,0,0⟩,
  ⟨0x640000000,0x3f000,0x30c30,0xf000,0xfc30,0,0,0⟩,
  ⟨0x40040040,63,0x12492,45,0x124ad,0,0,0⟩,
  ⟨0x200200200,0x3ffc0,0x4104,0x3bec0,0x3bec4,0,0,0⟩,
  ⟨0x400400400,0,0x29a69,0,0x29a69,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1642 : SubRefute 0x640640640 3 :=
  prove_submat (M := 0x640640640) (target := 0x200000240) (ngoal := 0x440640400) (m60 := 0x3ffff) (guard := 0) (binit := 0) (K := 3)
    (lanes := []) (inpw := bank1642)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank1678 : List W := [
  ⟨0x680,0x3ff,0x8421,990,0x87de,0,0,0⟩,
  ⟨0x1a000,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,
  ⟨0x680000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,
  ⟨0x82080,0xf801f,0x10842,0xe801d,0xe885d,0,0,0⟩,
  ⟨0x208200,0x7fe0,0x42108,0x5ee0,0x45ee8,0,0,0⟩,
  ⟨0x410400,0,0xad6b5,0,0xad6b5,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1678 : SubRefute 0x69a680 4 :=
  prove_submat (M := 0x69a680) (target := 0x88280) (ngoal := 0x612400) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 4)
    (lanes := []) (inpw := bank1678)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank1706 : List W := [
  ⟨0x680,0x3ff,0x8421,990,0x87de,0,0,0⟩,
  ⟨0x680000,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,
  ⟨0x680000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,
  ⟨0x80080080,0x7c1f,0x42108,0x5c17,0x45d17,0,0,0⟩,
  ⟨0x200200200,0xf83e0,0x10842,0xe83a0,0xe8ba2,0,0,0⟩,
  ⟨0x400400400,0,0xad6b5,0,0xad6b5,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1706 : SubRefute 0x680680680 4 :=
  prove_submat (M := 0x680680680) (target := 0x200080280) (ngoal := 0x480600400) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 4)
    (lanes := []) (inpw := bank1706)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank1758 : List W := [
  ⟨0x6c0,0x7ffffff,0x40201008040201,0x7fbfdfe,0x4020100ffbfdfe,64,0,64⟩,
  ⟨0x1b000,0xff8000000,0x381c0e070381c0e,0xf88000000,0x381c0ef88381c0e,1,0,1⟩,
  ⟨0x6c0000,0x1ff000000000,0x1c0e070381c0e070,0x18f000000000,0x1c0e18f381c0e070,0,0,0⟩,
  ⟨0x1b000000,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0x41000,0,0x41000⟩,
  ⟨0x1041040,0x3fe000000001ff,0x482412090482412,0x3da000000001ed,0x4bda120904825ed,0x1000,0,0x1000⟩,
  ⟨0x2082080,0x1ff00003fe00,0x2110884422110884,0x17b00002f600,0x211097b42212f684,0x40000,0,0x40000⟩,
  ⟨0x8208200,0x7fc0000ffffc0000,0x804020100804020,0x77c0000eff7c0000,0x77c4020eff7c4020,1,0,1⟩,
  ⟨0x10410400,0,0x5269349a4d269349,0,0x5269349a4d269349,64,0,64⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1758 : SubRefute 0x1b6db6c0 7 :=
  prove_submat (M := 0x1b6db6c0) (target := 0x90882c0) (ngoal := 0x12653400) (m60 := 0x7fffffffffffffff) (guard := 0x820820) (binit := 0x8e2862) (K := 7)
    (lanes := [(0x134c04c0,5),(0xb2cb000,6),(0x69a680,5),(0x659640,4)]) (inpw := bank1758)
    (by decide +kernel) (stageCons 0x134c04c0 4 stage1242 (stageCons 0xb2cb000 5 stage732 (stageCons 0x69a680 4 stage1678 (stageCons 0x659640 3 stage1614 (ball_nil))))) (by decide +kernel)

def bank1759 : List W := [
  ⟨27,0x3fffff,0x300600c0180300600c01803,0x3fe7fc,0x300600c0180300600ffe7fc,0x1040,0,0x1040⟩,
  ⟨0x6c0,0x7fffffffc00000,0x40080100200400801002004,0x7fbff7fec00000,0x4008010027fbff7fec02004,64,0,64⟩,
  ⟨0x1b000,0x3ff80000000000000,0x380700e01c0380700e01c038,0x3e380000000000000,0x380700e3e38380700e01c038,0x40001,0,0x40001⟩,
  ⟨0x6c0000,0x1ffc0000000000000000,0x1c0380700e01c0380700e01c0,0x18fc0000000000000000,0x1c03818fce01c0380700e01c0,1,0,1⟩,
  ⟨0x1b000000,0x7ffffe0000000000000000000,0x600c0180300600c0180300600,0x1ff3fe0000000000000000000,0x1ff3ff80300600c0180300600,0x1000,0,0x1000⟩,
  ⟨0x1041041,0xffe00000000001ffc00000,0x490921242484909212424849,0xf6c00000000001ed800000,0x49f6c12424849093ed824849,0x1000,0,0x1000⟩,
  ⟨0x2082082,0x1ffc00000ffe000007ff,0x2104208410821042084108210,0x17bc00000bde000005ef,0x2104217bd08210bde841085ef,0,0,0⟩,
  ⟨0x8208208,0x7ff000003fffff000003ff800,0x801002004008010020040080,0x77f000003bff7f000003bf800,0x77f100203bff7f100203bf880,1,0,1⟩,
  ⟨0x10410410,0,0x526a4d49a93526a4d49a93526,0,0x526a4d49a93526a4d49a93526,0x40040,0,0x40040⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1759 : SubRefute 0x1b6db6db 8 :=
  prove_submat (M := 0x1b6db6db) (target := 0x90882ca) (ngoal := 0x12653411) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x820820) (binit := 0x8638a3) (K := 8)
    (lanes := [(0x130004d3,5),(0xb2cb000,6),(0x69a680,5),(0xb2c02cb,7)]) (inpw := bank1759)
    (by decide +kernel) (stageCons 0x130004d3 4 stage1235 (stageCons 0xb2cb000 5 stage732 (stageCons 0x69a680 4 stage1678 (stageCons 0xb2c02cb 6 stage731 (ball_nil))))) (by decide +kernel)

def bank1786 : List W := [
  ⟨0x6c0,0x7ffffff,0x40201008040201,0x7fbfdfe,0x4020100ffbfdfe,64,0,64⟩,
  ⟨0x6c0000,0xff8000000,0x381c0e070381c0e,0xf88000000,0x381c0ef88381c0e,0,0,0⟩,
  ⟨0x1b000000,0x3ffff000000000,0xc06030180c06030,0x39fcf000000000,0xc39fcf180c06030,0x41000,0,0x41000⟩,
  ⟨0x6c0000000,0x7fc0000000000000,0x70381c0e070381c0,0xfc0000000000000,0xff81c0e070381c0,1,0,1⟩,
  ⟨0x41040040,0x1ff0000001ff,0x1088442211088442,0x1bd0000001bd,0x10885bd2110885bd,0x1000,0,0x1000⟩,
  ⟨0x82080080,0xff803fe00,0x2412090482412090,0xb7802de00,0x2412090b7a42de90,0x40000,0,0x40000⟩,
  ⟨0x208200200,0x7fffe00007fc0000,0x100804020100804,0x7eff600007ec0000,0x7eff604027ec0804,1,0,1⟩,
  ⟨0x410400400,0,0x4a6532994ca65329,0,0x4a6532994ca65329,64,0,64⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1786 : SubRefute 0x6db6c06c0 7 :=
  prove_submat (M := 0x6db6c06c0) (target := 0x2090802c0) (ngoal := 0x4d2640400) (m60 := 0x7fffffffffffffff) (guard := 0x820820) (binit := 0x8e2862) (K := 7)
    (lanes := [(0x134c04c0,5),(0x2cb2c0000,6),(0x680680680,5),(0x640640640,4)]) (inpw := bank1786)
    (by decide +kernel) (stageCons 0x134c04c0 4 stage1242 (stageCons 0x2cb2c0000 5 stage760 (stageCons 0x680680680 4 stage1706 (stageCons 0x640640640 3 stage1642 (ball_nil))))) (by decide +kernel)

def bank1803 : List W := [
  ⟨28,0x3ff,0x8421,990,0x87de,0,0,0⟩,
  ⟨0x700,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,
  ⟨0x700000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,
  ⟨0x100104,0xf801f,0x10842,0xe801d,0xe885d,0,0,0⟩,
  ⟨0x200208,0x7fe0,0x42108,0x5ee0,0x45ee8,0,0,0⟩,
  ⟨0x400410,0,0xad6b5,0,0xad6b5,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1803 : SubRefute 0x70071c 4 :=
  prove_submat (M := 0x70071c) (target := 0x10020c) (ngoal := 0x600510) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 4)
    (lanes := []) (inpw := bank1803)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank1806 : List W := [
  ⟨0x700,31,0x18c63,28,0x18c7c,0,0,0⟩,
  ⟨0x1c000,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,
  ⟨0x700000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,
  ⟨0x104100,0xf83e0,0x8421,0xf03c0,0xf07c1,0,0,0⟩,
  ⟨0x208200,0x7c1f,0x42108,0x5c17,0x45d17,0,0,0⟩,
  ⟨0x410400,0,0xb5ad6,0,0xb5ad6,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1806 : SubRefute 0x71c700 4 :=
  prove_submat (M := 0x71c700) (target := 0x10c200) (ngoal := 0x610500) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 4)
    (lanes := []) (inpw := bank1806)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank1818 : List W := [
  ⟨0x700,31,0x18c63,28,0x18c7c,0,0,0⟩,
  ⟨0x700000,992,0x6318c,608,0x6326c,0,0,0⟩,
  ⟨0x1c000000,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,
  ⟨0x4100100,0x7fe0,0x8421,0x7bc0,0xfbc1,0,0,0⟩,
  ⟨0x8200200,0xf801f,0x21084,0xd801b,0xd909b,0,0,0⟩,
  ⟨0x10400400,0,0xd6b5a,0,0xd6b5a,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1818 : SubRefute 0x1c700700 4 :=
  prove_submat (M := 0x1c700700) (target := 0xc100200) (ngoal := 0x10600500) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 4)
    (lanes := []) (inpw := bank1818)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank1834 : List W := [
  ⟨0x700,31,0x18c63,28,0x18c7c,0,0,0⟩,
  ⟨0x700000,992,0x6318c,608,0x6326c,0,0,0⟩,
  ⟨0x700000000,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,
  ⟨0x100100100,0x7fe0,0x8421,0x7bc0,0xfbc1,0,0,0⟩,
  ⟨0x200200200,0xf801f,0x21084,0xd801b,0xd909b,0,0,0⟩,
  ⟨0x400400400,0,0xd6b5a,0,0xd6b5a,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1834 : SubRefute 0x700700700 4 :=
  prove_submat (M := 0x700700700) (target := 0x300100200) (ngoal := 0x400600500) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 4)
    (lanes := []) (inpw := bank1834)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank1870 : List W := [
  ⟨0x740,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0,0,0⟩,
  ⟨0x1d000,0xfffc000,0xc183060c,0xe7cc000,0xce7cc60c,0,0,0⟩,
  ⟨0x740000,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0,0,0⟩,
  ⟨0x41040,127,0x142850a14,107,0x142850a6b,64,0,64⟩,
  ⟨0x104100,0x7f01fc000,0x10204081,0x7e01f8000,0x7e03f8081,0,0,0⟩,
  ⟨0x208200,0xfe03f80,0x204081020,0xbe02f80,0x20be82fa0,0,0,0⟩,
  ⟨0x410400,0,0x4a952a54a,0,0x4a952a54a,1,0,1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1870 : SubRefute 0x75d740 6 :=
  prove_submat (M := 0x75d740) (target := 0x10c240) (ngoal := 0x651500) (m60 := 0x7ffffffff) (guard := 0x820) (binit := 0x860) (K := 6)
    (lanes := [(0x34d340,6),(0x71c700,5)]) (inpw := bank1870)
    (by decide +kernel) (stageCons 0x34d340 5 stage846 (stageCons 0x71c700 4 stage1806 (ball_nil))) (by decide +kernel)

def bank1898 : List W := [
  ⟨0x740,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0,0,0⟩,
  ⟨0x740000,0x1fc000,0x1c3870e1c,0x18c000,0x1c398ce1c,0,0,0⟩,
  ⟨0x740000000,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,
  ⟨0x40040040,127,0x244891224,91,0x24489125b,64,0,64⟩,
  ⟨0x100100100,0xfffc000,0x10204081,0xfdf8000,0x1fdf8081,0,0,0⟩,
  ⟨0x200200200,0x7f0003f80,0x81020408,0x770003b80,0x771023b88,0,0,0⟩,
  ⟨0x400400400,0,0x52a54a952,0,0x52a54a952,1,0,1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1898 : SubRefute 0x740740740 6 :=
  prove_submat (M := 0x740740740) (target := 0x300100240) (ngoal := 0x440640500) (m60 := 0x7ffffffff) (guard := 0x820) (binit := 0x860) (K := 6)
    (lanes := [(0x340340340,6),(0x700700700,5)]) (inpw := bank1898)
    (by decide +kernel) (stageCons 0x340340340 5 stage874 (stageCons 0x700700700 4 stage1834 (ball_nil))) (by decide +kernel)

def bank1946 : List W := [
  ⟨0x780,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,
  ⟨0x780000,0xfff000,0x30c30c30c,0xcf3000,0x30ccf330c,0,0,0⟩,
  ⟨0x1e000000,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,
  ⟨0x2080080,0x3f03f,0x410410410,0x2f02f,0x41042f42f,0,0,0⟩,
  ⟨0x4100100,0x3ffc0000,0x41041041,0x3ef80000,0x7ef81041,0,0,0⟩,
  ⟨0x8200200,0xfc0000fc0,0x104104104,0xec0000ec0,0xec4104ec4,0,0,0⟩,
  ⟨0x10400400,0,0xaaaaaaaaa,0,0xaaaaaaaaa,1,0,1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1946 : SubRefute 0x1e780780 6 :=
  prove_submat (M := 0x1e780780) (target := 0xc180280) (ngoal := 0x12600500) (m60 := 0xfffffffff) (guard := 32) (binit := 32) (K := 6)
    (lanes := [(0xe380380,6)]) (inpw := bank1946)
    (by decide +kernel) (stageCons 0xe380380 5 stage922 (ball_nil)) (by decide +kernel)

def bank1962 : List W := [
  ⟨0x780,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,
  ⟨0x780000,0xfff000,0x30c30c30c,0xcf3000,0x30ccf330c,0,0,0⟩,
  ⟨0x780000000,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,
  ⟨0x80080080,0x3f03f,0x410410410,0x2f02f,0x41042f42f,0,0,0⟩,
  ⟨0x100100100,0x3ffc0000,0x41041041,0x3ef80000,0x7ef81041,0,0,0⟩,
  ⟨0x200200200,0xfc0000fc0,0x104104104,0xec0000ec0,0xec4104ec4,0,0,0⟩,
  ⟨0x400400400,0,0xaaaaaaaaa,0,0xaaaaaaaaa,1,0,1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage1962 : SubRefute 0x780780780 6 :=
  prove_submat (M := 0x780780780) (target := 0x300180280) (ngoal := 0x480600500) (m60 := 0xfffffffff) (guard := 32) (binit := 32) (K := 6)
    (lanes := [(0x380380380,6)]) (inpw := bank1962)
    (by decide +kernel) (stageCons 0x380380380 5 stage938 (ball_nil)) (by decide +kernel)

def bank2014 : List W := [
  ⟨0x7c0,0x3fffffff,0xc0300c0300c0300c0300c03,0x3fcff3fc,0xc0300c0300c0300ffcff3fc,0x1000000,0,0x1000000⟩,
  ⟨0x1f000,0x3ffffc0000000,0x701c0701c0701c0701c0701c,0x3e3f8c0000000,0x701c0701c073e3f8c1c0701c,0x40000000040001,0,0x40000000040001⟩,
  ⟨0x7c0000,0x3ffffc000000000000,0x380e0380e0380e0380e0380e0,0x31fc7c000000000000,0x380e03831fc7ce0380e0380e0,0x1000000040,0,0x1000000040⟩,
  ⟨0x1f000000,0xfffffffc00000000000000000,0xc0300c0300c0300c0300c0300,0x3fcff3fc00000000000000000,0x3fcff3ff00c0300c0300c0300,0x40001000,0,0x40001000⟩,
  ⟨0x1041040,0xffc000000000000003ff,0x902409024090240902409024,0xf6c000000000000003db,0x9024f6c240902409024093db,0x40000000040001,0,0x40000000040001⟩,
  ⟨0x2082080,0xffc0000000ffc00,0x4210842108421084210842108,0xbdc0000000bdc00,0x4210842108bdd0842108bdd08,0x40000040001000,0,0x40000040001000⟩,
  ⟨0x4104100,0x3ff003ff00000ffc0000000,0x40100401004010040100401,0x3fe003fe00000ff80000000,0x7fe007fe00401ff80100401,0x1000001000000,0,0x1000001000000⟩,
  ⟨0x8208200,0xffc0000000003ff003ff00000,0x1004010040100401004010040,0xefc0000000003bf003bf00000,0xefc4010040103bf103bf10040,0x1000000040,0,0x1000000040⟩,
  ⟨0x10410400,0,0xa4a92a4a92a4a92a4a92a4a92,0,0xa4a92a4a92a4a92a4a92a4a92,0x40001001041,0,0x40001001041⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2014 : SubRefute 0x1f7df7c0 9 :=
  prove_submat (M := 0x1f7df7c0) (target := 0xd18c2c0) (ngoal := 0x12653500) (m60 := 0xfffffffffffffffffffffffff) (guard := 0x820820820820820) (binit := 0x9218228a38a38e3) (K := 9)
    (lanes := [(0xe380380,6),(0x70071c0,6),(0x34d340,6),(0x1e780780,7),(0xb2cb000,6),(0x75d740,7),(0x170175c0,7),(0xf3cf3c0,9),(0x1b6db6c0,8),(0x1c700700,5)]) (inpw := bank2014)
    (by decide +kernel) (stageCons 0xe380380 5 stage922 (stageCons 0x70071c0 5 stage470 (stageCons 0x34d340 5 stage846 (stageCons 0x1e780780 6 stage1946 (stageCons 0xb2cb000 5 stage732 (stageCons 0x75d740 6 stage1870 (stageCons 0x170175c0 6 stage1494 (stageCons 0xf3cf3c0 8 stage990 (stageCons 0x1b6db6c0 7 stage1758 (stageCons 0x1c700700 4 stage1818 (ball_nil))))))))))) (by decide +kernel)

def bank2042 : List W := [
  ⟨0x7c0,0x3fffffff,0xc0300c0300c0300c0300c03,0x3fcff3fc,0xc0300c0300c0300ffcff3fc,0x1000,0,0x1000⟩,
  ⟨0x7c0000,0x3ffffc0000000,0x701c0701c0701c0701c0701c,0x3e3f8c0000000,0x701c0701c073e3f8c1c0701c,0x1000000001,0,0x1000000001⟩,
  ⟨0x1f000000,0xfffffffc000000000000,0x1806018060180601806018060,0xe7f9fe7c000000000000,0x18060e7f9fe7c601806018060,0x1000040,0,0x1000040⟩,
  ⟨0x7c0000000,0xfffff00000000000000000000,0xe0380e0380e0380e0380e0380,0x1fc7f00000000000000000000,0x1fc7fe0380e0380e0380e0380,0x40000040040000,0,0x40000040040000⟩,
  ⟨0x41040040,0xffc0000000003ff,0x2108421084210842108421084,0xdec00000000037b,0x2108421084dec84210842137b,0x40000040040040,0,0x40000040040040⟩,
  ⟨0x82080080,0xffc00ffc00,0x4812048120481204812048120,0xb7c00b7c00,0x481204812048120b7d20b7d20,0x40000001000040,0,0x40000001000040⟩,
  ⟨0x104100100,0x3ff003ff003ff0000000000,0x40100401004010040100401,0x3fe003fe003fe0000000000,0x7fe007fe007fe0040100401,0x1000000001000,0,0x1000000001000⟩,
  ⟨0x208200200,0xffc00ffc0000000003ff00000,0x200802008020080200802008,0xfdc00fdc0000000003f700000,0xfdc08fdc0802008023f702008,0x1000000001,0,0x1000000001⟩,
  ⟨0x410400400,0,0x94a5294a5294a5294a5294a52,0,0x94a5294a5294a5294a5294a52,0x40040001001,0,0x40040001001⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2042 : SubRefute 0x7df7c07c0 9 :=
  prove_submat (M := 0x7df7c07c0) (target := 0x30d1802c0) (ngoal := 0x4d2640500) (m60 := 0xfffffffffffffffffffffffff) (guard := 0x820820820820820) (binit := 0x9218228e28a3923) (K := 9)
    (lanes := [(0x1c70001c0,6),(0x700700700,5),(0x2cb2c0000,6),(0x1e780780,7),(0x740740740,7),(0xe380380,6),(0x5d70005c0,7),(0x3cf3c03c0,9),(0x6db6c06c0,8),(0x1c700700,5)]) (inpw := bank2042)
    (by decide +kernel) (stageCons 0x1c70001c0 5 stage498 (stageCons 0x700700700 4 stage1834 (stageCons 0x2cb2c0000 5 stage760 (stageCons 0x1e780780 6 stage1946 (stageCons 0x740740740 6 stage1898 (stageCons 0xe380380 5 stage922 (stageCons 0x5d70005c0 6 stage1522 (stageCons 0x3cf3c03c0 8 stage1018 (stageCons 0x6db6c06c0 7 stage1786 (stageCons 0x1c700700 4 stage1818 (ball_nil))))))))))) (by decide +kernel)

def bank2247 : List W := [
  ⟨35,0x3ff,0x8421,990,0x87de,0,0,0⟩,
  ⟨0x8c0,0xffc00,0x10842,0xef400,0xef442,0,0,0⟩,
  ⟨0x23000,0,0xe739c,0,0xe739c,0,0,0⟩,
  ⟨0x1041,0x7c00,0x294a5,0x6800,0x2e8a5,0,0,0⟩,
  ⟨0x2082,0xf801f,0x42108,0xb8017,0xba117,0,0,0⟩,
  ⟨0x20820,992,0x94a52,416,0x949b2,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2247 : SubRefute 0x238e3 4 :=
  prove_submat (M := 0x238e3) (target := 226) (ngoal := 0x23801) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 4)
    (lanes := []) (inpw := bank2247)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank2254 : List W := [
  ⟨0x8c0,0x3ff,0x8421,990,0x87de,0,0,0⟩,
  ⟨0x23000,0,0x739ce,0,0x739ce,0,0,0⟩,
  ⟨0x8c0000,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,
  ⟨0x41040,31,0x94a52,13,0x94a4d,0,0,0⟩,
  ⟨0x82080,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,
  ⟨0x820800,0xf8000,0x4a529,0xb0000,0xb2529,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2254 : SubRefute 0x8e38c0 4 :=
  prove_submat (M := 0x8e38c0) (target := 0x8800c0) (ngoal := 0x63800) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 4)
    (lanes := []) (inpw := bank2254)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank2259 : List W := [
  ⟨35,255,0x11111,238,0x111ee,0,0,0⟩,
  ⟨0x8c0,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,
  ⟨0x23000000,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,
  ⟨0x1000041,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩,
  ⟨0x2000082,0xf00f,0x44444,0xb00b,0x4b44b,0,0,0⟩,
  ⟨0x20000820,240,0xaaaaa,80,0xaaa5a,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2259 : SubRefute 0x230008e3 5 :=
  prove_submat (M := 0x230008e3) (target := 0x10000e2) (ngoal := 0x22000801) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank2259)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank2263 : List W := [
  ⟨35,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,
  ⟨0x8c0,0xfffc000,0x20408102,0xfbf4000,0x2fbf4102,0,0,0⟩,
  ⟨0x23000,0,0x1c3870e1c,0,0x1c3870e1c,1,0,1⟩,
  ⟨0x23000000,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,64,0,64⟩,
  ⟨0x1001041,0x7f01fc000,0x50a14285,0x7a01e8000,0x7a0be8285,0,0,0⟩,
  ⟨0x2002082,0xfe0007f,0x2850a1428,0xae00057,0x28aea1457,0,0,0⟩,
  ⟨0x20020820,0x3f80,0x52a54a952,0x1680,0x52a5496d2,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2263 : SubRefute 0x230238e3 6 :=
  prove_submat (M := 0x230238e3) (target := 0x10000e2) (ngoal := 0x22023801) (m60 := 0x7ffffffff) (guard := 0x820) (binit := 0x860) (K := 6)
    (lanes := [(0x230008e3,6),(0x238e3,5)]) (inpw := bank2263)
    (by decide +kernel) (stageCons 0x230008e3 5 stage2259 (stageCons 0x238e3 4 stage2247 (ball_nil))) (by decide +kernel)

def bank2266 : List W := [
  ⟨0x8c0,255,0x11111,238,0x111ee,0,0,0⟩,
  ⟨0x8c0000,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,
  ⟨0x23000000,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,
  ⟨0x1040040,0xf000f,0x22222,0xd000d,0xd222d,0,0,0⟩,
  ⟨0x2080080,0xff0,0x44444,0xbb0,0x44bb4,0,0,0⟩,
  ⟨0x20800800,0xf000,0x99999,0x6000,0x96999,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2266 : SubRefute 0x238c08c0 5 :=
  prove_submat (M := 0x238c08c0) (target := 0x18800c0) (ngoal := 0x22040800) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank2266)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank2270 : List W := [
  ⟨0x8c0,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,
  ⟨0x23000,0,0xe1c3870e,0,0xe1c3870e,1,0,1⟩,
  ⟨0x8c0000,0xfffc000,0x102040810,0xdfbc000,0x10dfbc810,0,0,0⟩,
  ⟨0x23000000,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,64,0,64⟩,
  ⟨0x1041040,0x7f000007f,0x122448912,0x6d000006d,0x6d244896d,0,0,0⟩,
  ⟨0x2082080,0x1fff80,0x244891224,0x16ed80,0x24496eda4,0,0,0⟩,
  ⟨0x20820800,0xfe00000,0x4993264c9,0x6c00000,0x496d264c9,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2270 : SubRefute 0x238e38c0 6 :=
  prove_submat (M := 0x238e38c0) (target := 0x18800c0) (ngoal := 0x22063800) (m60 := 0x7ffffffff) (guard := 0x820) (binit := 0x860) (K := 6)
    (lanes := [(0x238c08c0,6),(0x8e38c0,5)]) (inpw := bank2270)
    (by decide +kernel) (stageCons 0x238c08c0 5 stage2266 (stageCons 0x8e38c0 4 stage2254 (ball_nil))) (by decide +kernel)

def bank2275 : List W := [
  ⟨35,0x3ff,0x8421,990,0x87de,0,0,0⟩,
  ⟨0x8c0,0xffc00,0x10842,0xef400,0xef442,0,0,0⟩,
  ⟨0x8c0000000,0,0xe739c,0,0xe739c,0,0,0⟩,
  ⟨0x40000041,0x7c00,0x294a5,0x6800,0x2e8a5,0,0,0⟩,
  ⟨0x80000082,0xf801f,0x42108,0xb8017,0xba117,0,0,0⟩,
  ⟨0x800000820,992,0x94a52,416,0x949b2,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2275 : SubRefute 0x8c00008e3 4 :=
  prove_submat (M := 0x8c00008e3) (target := 226) (ngoal := 0x8c0000801) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 4)
    (lanes := []) (inpw := bank2275)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank2290 : List W := [
  ⟨0x8c0,0xfff,0x1041,0xfbe,0x1fbe,0,0,0⟩,
  ⟨0x23000000,0x3f000,0x6186,0x39000,0x39186,0,0,0⟩,
  ⟨0x8c0000000,0,0x38e38,0,0x38e38,0,0,0⟩,
  ⟨0x41000040,0x3f03f,0x8208,0x37037,0x37237,0,0,0⟩,
  ⟨0x82000080,0xfc0,0x12492,0xb40,0x12b52,0,0,0⟩,
  ⟨0x820000800,0,0x25965,0,0x25965,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2290 : SubRefute 0x8e30008c0 3 :=
  prove_submat (M := 0x8e30008c0) (target := 0x10000c0) (ngoal := 0x8e2000800) (m60 := 0x3ffff) (guard := 0) (binit := 0) (K := 3)
    (lanes := []) (inpw := bank2290)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank2291 : List W := [
  ⟨35,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,
  ⟨0x8c0,0xfffc000,0x20408102,0xfbf4000,0x2fbf4102,0,0,0⟩,
  ⟨0x23000000,0x7f0000000,0xc183060c,0x730000000,0x73183060c,64,0,64⟩,
  ⟨0x8c0000000,0,0x70e1c3870,0,0x70e1c3870,1,0,1⟩,
  ⟨0x41000041,0x7f01fc000,0x112244891,0x6e01b8000,0x6e23b8891,0,0,0⟩,
  ⟨0x82000082,0xfe0007f,0x244891224,0xb60005b,0x24b69125b,0,0,0⟩,
  ⟨0x820000820,0x3f80,0x4a952a54a,0x1a80,0x4a9529aca,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2291 : SubRefute 0x8e30008e3 6 :=
  prove_submat (M := 0x8e30008e3) (target := 0x10000e2) (ngoal := 0x8e2000801) (m60 := 0x7ffffffff) (guard := 0x820) (binit := 0x860) (K := 6)
    (lanes := [(0x230008e3,6),(0x8c00008e3,5)]) (inpw := bank2291)
    (by decide +kernel) (stageCons 0x230008e3 5 stage2259 (stageCons 0x8c00008e3 4 stage2275 (ball_nil))) (by decide +kernel)

def bank2382 : List W := [
  ⟨0x940,31,0x18c63,28,0x18c7c,0,0,0⟩,
  ⟨0x25000,992,0x6318c,608,0x6326c,0,0,0⟩,
  ⟨0x940000,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,
  ⟨0x41040,31,0xa5294,11,0xa528b,0,0,0⟩,
  ⟨0x104100,0x7fe0,0x8421,0x7bc0,0xfbc1,0,0,0⟩,
  ⟨0x820800,0xf8000,0x5294a,0xa8000,0xaa94a,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2382 : SubRefute 0x965940 5 :=
  prove_submat (M := 0x965940) (target := 0x904040) (ngoal := 0x61900) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank2382)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank2403 : List W := [
  ⟨37,0x3ff,0x8421,990,0x87de,0,0,0⟩,
  ⟨0x940,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,
  ⟨0x940000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,
  ⟨0x40000041,0x7c00,0x4a529,0x5800,0x4d929,0,0,0⟩,
  ⟨0x100000104,0xf801f,0x10842,0xe801d,0xe885d,0,0,0⟩,
  ⟨0x800000820,992,0xa5294,352,0xa5174,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2403 : SubRefute 0x940000965 5 :=
  prove_submat (M := 0x940000965) (target := 0x100000064) (ngoal := 0x840000901) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank2403)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank2410 : List W := [
  ⟨0x940,31,0x18c63,28,0x18c7c,0,0,0⟩,
  ⟨0x940000,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,
  ⟨0x940000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,
  ⟨0x40040040,31,0x6318c,19,0x63193,0,0,0⟩,
  ⟨0x100100100,0xf83e0,0x8421,0xf03c0,0xf07c1,0,0,0⟩,
  ⟨0x800800800,0x7c00,0x94a52,0x3400,0x93652,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2410 : SubRefute 0x940940940 5 :=
  prove_submat (M := 0x940940940) (target := 0x100900040) (ngoal := 0x840040900) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank2410)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank2551 : List W := [
  ⟨39,0x1ffffffff,0x10020040080100200400801,0x1ffbff7fe,0x100200400801003ffbff7fe,1,0,1⟩,
  ⟨0x9c0,0x7ffffe00000000,0x600c0180300600c01803006,0x7f9ff200000000,0x600c018037f9ff201803006,0,0,0⟩,
  ⟨0x27000,0x3ff80000000000000,0x380700e01c0380700e01c038,0x3e380000000000000,0x380700e3e38380700e01c038,0x1001,0,0x1001⟩,
  ⟨0x27000000,0xfffffc0000000000000000,0xc0180300600c0180300600c0,0xe7fcfc0000000000000000,0xc0e7fcfc600c0180300600c0,0x1000,0,0x1000⟩,
  ⟨0x9c0000000,0x7ff0000000000000000000000,0x700e01c0380700e01c0380700,0xff0000000000000000000000,0xffe01c0380700e01c0380700,0,0,0⟩,
  ⟨0x41001041,0x1ffc00000ffe00000000,0x1092124248490921242484909,0x1bd800000dec00000000,0x109213bd884909dec42484909,0,0,0⟩,
  ⟨0x82002082,0x7ff000000007ff,0x2504a0941282504a094128250,0x5af000000005af,0x2504a0941285af4a0941285af,0x1000,0,0x1000⟩,
  ⟨0x104004104,0x7ffffe003ff800000003ff800,0x20040080100200400801002,0x7fdffa003fe800000003fe800,0x7fdffa00bfe80200400bfe802,0,0,0⟩,
  ⟨0x820020820,0x1ffc00000,0x4a4949292524a4949292524a4,0xd6c00000,0x4a4949292524a4948d6e524a4,65,0,65⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2551 : SubRefute 0x9e70279e7 8 :=
  prove_submat (M := 0x9e70279e7) (target := 0x1050040e6) (ngoal := 0x8e2023901) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x20820) (binit := 0x22822) (K := 8)
    (lanes := [(0x1c70001c0,6),(0x1c70071c7,8),(0x940000965,6)]) (inpw := bank2551)
    (by decide +kernel) (stageCons 0x1c70001c0 5 stage498 (stageCons 0x1c70071c7 7 stage503 (stageCons 0x940000965 5 stage2403 (ball_nil)))) (by decide +kernel)

def bank2558 : List W := [
  ⟨0x9c0,0x3fffff,0x300600c0180300600c01803,0x3fe7fc,0x300600c0180300600ffe7fc,0,0,0⟩,
  ⟨0x27000,0x1ffc00000,0x1c0380700e01c0380700e01c,0x1f8c00000,0x1c0380700e01c039f8c0e01c,0x1001,0,0x1001⟩,
  ⟨0x9c0000,0x3fffffffe00000000,0x200400801002004008010020,0x3effdffbe00000000,0x20040083effdffbe08010020,1,0,1⟩,
  ⟨0x27000000,0xfffffc0000000000000000,0xc0180300600c0180300600c0,0xe7fcfc0000000000000000,0xc0e7fcfc600c0180300600c0,0x1000,0,0x1000⟩,
  ⟨0x9c0000000,0x7ff0000000000000000000000,0x700e01c0380700e01c0380700,0xff0000000000000000000000,0xffe01c0380700e01c0380700,0,0,0⟩,
  ⟨0x41041040,0x1ffc00000000000007ff,0x1242484909212424849092124,0x1b6c00000000000006db,0x124249b6c92124248490926db,0,0,0⟩,
  ⟨0x82082080,0xffe003ff800,0x2484909212424849092124248,0xb6e002db800,0x24849092124248b6e922dba48,0x1000,0,0x1000⟩,
  ⟨0x104104100,0x7ffffe000007ff001ffc00000,0x10020040080100200400801,0x7feffc000007fe001ff800000,0x7feffc00400ffe003ff800801,0,0,0⟩,
  ⟨0x820820800,0x3ff80000000000000,0x49292524a4949292524a49492,0x1b680000000000000,0x492925249b6c9292524a49492,65,0,65⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2558 : SubRefute 0x9e79e79c0 8 :=
  prove_submat (M := 0x9e79e79c0) (target := 0x1059840c0) (ngoal := 0x8e2063900) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x20820) (binit := 0x22822) (K := 8)
    (lanes := [(0x1c70001c0,6),(0x1c71c71c0,8),(0x940940940,6)]) (inpw := bank2558)
    (by decide +kernel) (stageCons 0x1c70001c0 5 stage498 (stageCons 0x1c71c71c0 7 stage510 (stageCons 0x940940940 5 stage2410 (ball_nil)))) (by decide +kernel)

def bank2604 : List W := [
  ⟨0x28000,7,73,6,78,0,0,0⟩,
  ⟨0xa00000,56,146,40,170,0,0,0⟩,
  ⟨0xa00000000,448,292,192,228,0,0,0⟩,
  ⟨0x200208000,455,146,325,341,0,0,0⟩,
  ⟨0x800820000,56,365,16,341,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2604 : SubRefute 0xa00a28000 3 :=
  prove_submat (M := 0xa00a28000) (target := 0x200808000) (ngoal := 0x800220000) (m60 := 511) (guard := 0) (binit := 0) (K := 3)
    (lanes := []) (inpw := bank2604)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank2635 : List W := [
  ⟨41,255,0x11111,238,0x111ee,0,0,0⟩,
  ⟨0xa40,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,
  ⟨0xa40000,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,
  ⟨0x40041,0xf00,0x55555,0xa00,0x55a55,0,0,0⟩,
  ⟨0x200208,0xf00f,0x88888,0x7007,0x87887,0,0,0⟩,
  ⟨0x800820,0xf00f0,0x22222,0xd00d0,0xd22d2,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2635 : SubRefute 0xa40a69 5 :=
  prove_submat (M := 0xa40a69) (target := 0x800268) (ngoal := 0x240801) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank2635)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank2649 : List W := [
  ⟨41,255,0x11111,238,0x111ee,0,0,0⟩,
  ⟨0xa40000,0xf00,0x66666,0x900,0x66966,0,0,0⟩,
  ⟨0x29000000,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,
  ⟨0x1040001,0xf000,0x33333,0xc000,0x3c333,0,0,0⟩,
  ⟨0x8200008,0xf000f,0x44444,0xb000b,0xb444b,0,0,0⟩,
  ⟨0x20800020,0xff0,0x88888,0x770,0x88778,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2649 : SubRefute 0x29a40029 5 :=
  prove_submat (M := 0x29a40029) (target := 0x9800028) (ngoal := 0x20240001) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank2649)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank2666 : List W := [
  ⟨0xa40,0x3ff,0x8421,990,0x87de,0,0,0⟩,
  ⟨0xa40000,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,
  ⟨0xa40000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,
  ⟨0x40040040,31,0x5294a,21,0x52955,0,0,0⟩,
  ⟨0x200200200,0xf83e0,0x21084,0xd8360,0xd9364,0,0,0⟩,
  ⟨0x800800800,0x7c00,0x8c631,0x3800,0x8ba31,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2666 : SubRefute 0xa40a40a40 5 :=
  prove_submat (M := 0xa40a40a40) (target := 0x200800240) (ngoal := 0x840240800) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank2666)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank2680 : List W := [
  ⟨0xa40000,31,0x18c63,28,0x18c7c,0,0,0⟩,
  ⟨0x29000000,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,
  ⟨0xa40000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,
  ⟨0x41040000,992,0x4a529,704,0x4a6c9,0,0,0⟩,
  ⟨0x208200000,0xffc00,0x10842,0xef400,0xef442,0,0,0⟩,
  ⟨0x820800000,31,0xa5294,11,0xa528b,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2680 : SubRefute 0xa69a40000 5 :=
  prove_submat (M := 0xa69a40000) (target := 0x209800000) (ngoal := 0x860240000) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank2680)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank2702 : List W := [
  ⟨0xa80,255,0x11111,238,0x111ee,0,0,0⟩,
  ⟨0x2a000,0xf00,0x66666,0x900,0x66966,0,0,0⟩,
  ⟨0xa80000,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,
  ⟨0x82080,0xf00f,0x22222,0xd00d,0x2d22d,0,0,0⟩,
  ⟨0x208200,0xff0,0x88888,0x770,0x88778,0,0,0⟩,
  ⟨0x820800,0xf0000,0x55555,0xa0000,0xa5555,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2702 : SubRefute 0xaaaa80 5 :=
  prove_submat (M := 0xaaaa80) (target := 0x888280) (ngoal := 0x222800) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank2702)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank2714 : List W := [
  ⟨0xa80,255,0x11111,238,0x111ee,0,0,0⟩,
  ⟨0xa80000,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,
  ⟨0x2a000000,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,
  ⟨0x2080080,0xf0f,0x44444,0xb0b,0x44b4b,0,0,0⟩,
  ⟨0x8200200,0xf00f0,0x22222,0xd00d0,0xd22d2,0,0,0⟩,
  ⟨0x20800800,0xf000,0x99999,0x6000,0x96999,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2714 : SubRefute 0x2aa80a80 5 :=
  prove_submat (M := 0x2aa80a80) (target := 0x8880280) (ngoal := 0x22200800) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank2714)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank2715 : List W := [
  ⟨42,0xfff,0,0xfff,0xfff,1,0,1⟩,
  ⟨0xa80,0xff000,0x11111111,0xee000,0x111ee111,0,0,0⟩,
  ⟨0xa80000,0xff00000,0x22222222,0xdd00000,0x2dd22222,0,0,0⟩,
  ⟨0x2a000000,0xf0000000,0xcccccccc,0x30000000,0x3ccccccc,0,0,0⟩,
  ⟨0x2080082,0xf0f00f,0x44444444,0xb0b00b,0x44b4b44b,0,0,0⟩,
  ⟨0x8200208,0xf00f00f0,0x22222222,0xd00d00d0,0xd22d22d2,0,0,0⟩,
  ⟨0x20800820,0xf000f00,0x99999999,0x6000600,0x96999699,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2715 : SubRefute 0x2aa80aaa 6 :=
  prove_submat (M := 0x2aa80aaa) (target := 0x88802aa) (ngoal := 0x22200800) (m60 := 0xffffffff) (guard := 32) (binit := 32) (K := 6)
    (lanes := [(0x2aa80a80,6)]) (inpw := bank2715)
    (by decide +kernel) (stageCons 0x2aa80a80 5 stage2714 (ball_nil)) (by decide +kernel)

def bank2730 : List W := [
  ⟨0xa80,255,0x11111,238,0x111ee,0,0,0⟩,
  ⟨0xa80000,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,
  ⟨0xa80000000,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,
  ⟨0x80080080,0xf0f,0x44444,0xb0b,0x44b4b,0,0,0⟩,
  ⟨0x200200200,0xf00f0,0x22222,0xd00d0,0xd22d2,0,0,0⟩,
  ⟨0x800800800,0xf000,0x99999,0x6000,0x96999,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2730 : SubRefute 0xa80a80a80 5 :=
  prove_submat (M := 0xa80a80a80) (target := 0x200880280) (ngoal := 0x880200800) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank2730)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank2763 : List W := [
  ⟨43,0xfff,0x11111111,0xeee,0x11111eee,0,0,0⟩,
  ⟨0xac0,0xfff000,0x22222222,0xddd000,0x22ddd222,0,0,0⟩,
  ⟨0xac0000,0xff000000,0xcccccccc,0x33000000,0x33cccccc,0,0,0⟩,
  ⟨0x40041,0xf000,0x55555555,0xa000,0x5555a555,0,0,0⟩,
  ⟨0x80082,0xf0f000f,0,0xf0f000f,0xf0f000f,1,0,1⟩,
  ⟨0x200208,0xf000f0,0x88888888,0x700070,0x88788878,0,0,0⟩,
  ⟨0x800820,0xf0000f00,0x22222222,0xd0000d00,0xd2222d22,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2763 : SubRefute 0xac0aeb 6 :=
  prove_submat (M := 0xac0aeb) (target := 0x8802ea) (ngoal := 0x240801) (m60 := 0xffffffff) (guard := 32) (binit := 32) (K := 6)
    (lanes := [(0xa40a69,6)]) (inpw := bank2763)
    (by decide +kernel) (stageCons 0xa40a69 5 stage2635 (ball_nil)) (by decide +kernel)

def bank2771 : List W := [
  ⟨43,0xfff,0x11111111,0xeee,0x11111eee,0,0,0⟩,
  ⟨0xac0,0xfff000,0x22222222,0xddd000,0x22ddd222,0,0,0⟩,
  ⟨0x2b000000,0xff000000,0xcccccccc,0x33000000,0x33cccccc,0,0,0⟩,
  ⟨0x1000041,0xf00f000,0x11111111,0xe00e000,0x1e11e111,0,0,0⟩,
  ⟨0x2000082,0xf000f,0x44444444,0xb000b,0x444b444b,0,0,0⟩,
  ⟨0x8000208,0xf0f000f0,0,0xf0f000f0,0xf0f000f0,1,0,1⟩,
  ⟨0x20000820,0xf00,0xaaaaaaaa,0x500,0xaaaaa5aa,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2771 : SubRefute 0x2b000aeb 6 :=
  prove_submat (M := 0x2b000aeb) (target := 0x90002ea) (ngoal := 0x22000801) (m60 := 0xffffffff) (guard := 32) (binit := 32) (K := 6)
    (lanes := [(0x230008e3,6)]) (inpw := bank2771)
    (by decide +kernel) (stageCons 0x230008e3 5 stage2259 (ball_nil)) (by decide +kernel)

def bank2779 : List W := [
  ⟨43,0x3ffff,0x41041041041041,0x3efbe,0x4104104107efbe,0x40000040,0,0x40000040⟩,
  ⟨0xac0,0xffffc0000,0x82082082082082,0xf7df40000,0x82082f7df42082,0x40001,0,0x40001⟩,
  ⟨0xac0000,0xfff000000000,0x30c30c30c30c30c,0xcf3000000000,0x30ccf330c30c30c,0x1000001000,0,0x1000001000⟩,
  ⟨0x2b000000,0xfff000000000000,0xc30c30c30c30c30,0x3cf000000000000,0x3cfc30c30c30c30,0x40001000000,0,0x40001000000⟩,
  ⟨0x1040041,0x3f000000fc0000,0x145145145145145,0x3a000000e80000,0x17a145145e85145,0x1000040000000,0,0x1000040000000⟩,
  ⟨0x2080082,0x3f03f00003f,0x410410410410410,0x2f02f00002f,0x41042f42f41042f,0x1000001,0,0x1000001⟩,
  ⟨0x8200208,0xfc0000fc0000fc0,0x208208208208208,0xdc0000dc0000dc0,0xdc8208dc8208dc8,0x1040,0,0x1040⟩,
  ⟨0x20800820,0xfc000003f000,0x8a28a28a28a28a2,0x74000001d000,0x8a27628a289d8a2,0x40000000040000,0,0x40000000040000⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2779 : SubRefute 0x2bac0aeb 8 :=
  prove_submat (M := 0x2bac0aeb) (target := 0x98802ea) (ngoal := 0x22240801) (m60 := 0xfffffffffffffff) (guard := 0x820820820820820) (binit := 0x8618618a28a28a2) (K := 8)
    (lanes := [(0x29a40029,6),(0x238c08c0,6),(0x230008e3,6),(0xb2c000b,6),(0xa40a69,6),(0x2aa80a80,6),(0x2b000aeb,7),(0xac0aeb,7),(0x2aa80aaa,7),(0xb2c02cb,7)]) (inpw := bank2779)
    (by decide +kernel) (stageCons 0x29a40029 5 stage2649 (stageCons 0x238c08c0 5 stage2266 (stageCons 0x230008e3 5 stage2259 (stageCons 0xb2c000b 5 stage729 (stageCons 0xa40a69 5 stage2635 (stageCons 0x2aa80a80 5 stage2714 (stageCons 0x2b000aeb 6 stage2771 (stageCons 0xac0aeb 6 stage2763 (stageCons 0x2aa80aaa 6 stage2715 (stageCons 0xb2c02cb 6 stage731 (ball_nil))))))))))) (by decide +kernel)

def bank2811 : List W := [
  ⟨43,0x7ffffff,0x40201008040201008040201,0x7fbfdfe,0x4020100804020100ffbfdfe,0x1040040,0,0x1040040⟩,
  ⟨0xac0,0x3ffffff8000000,0x80402010080402010080402,0x3fbfdfe8000000,0x804020100bfbfdfe8080402,0x40001,0,0x40001⟩,
  ⟨0xac0000,0xffffc0000000000000,0x30180c06030180c06030180c,0xf9fcc0000000000000,0x30180cf9fcc180c06030180c,0x1000001000,0,0x1000001000⟩,
  ⟨0x2b000000,0x3ffff000000000000000000,0xc06030180c06030180c06030,0x39fcf000000000000000000,0xc39fcf180c06030180c06030,0x1000040,0,0x1000040⟩,
  ⟨0xac0000000,0x7fc0000000000000000000000,0x70381c0e070381c0e070381c0,0xfc0000000000000000000000,0xff81c0e070381c0e070381c0,0x40001001,0,0x40001001⟩,
  ⟨0x41040041,0x1ff000000000ff8000000,0x1148a45229148a45229148a45,0x1ba000000000dd0000000,0x1148bba229148a45dd1148a45,64,0,64⟩,
  ⟨0x82080082,0x7fc01ff0000001ff,0x2412090482412090482412090,0x5bc016f00000016f,0x2412090485bd216f48241216f,0x1000001,0,0x1000001⟩,
  ⟨0x208200208,0x7fffe0000003fe0000003fe00,0x201008040201008040201008,0x7dfee0000003ee0000003ee00,0x7dfee0804023ee0804023ee08,0x1000001000,0,0x1000001000⟩,
  ⟨0x820800820,0xff8000000007fc0000,0x48a45229148a45229148a4522,0x6e8000000003740000,0x48a45226ec8a4522913764522,0x40000,0,0x40000⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2811 : SubRefute 0xaebac0aeb 9 :=
  prove_submat (M := 0xaebac0aeb) (target := 0x2098802ea) (ngoal := 0x8e2240801) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x20820820820) (binit := 0x228238e38e3) (K := 9)
    (lanes := [(0x29a40029,6),(0xa80a80a80,6),(0x230008e3,6),(0x2cb2c0000,6),(0xa40a40a40,6),(0x2bac0aeb,9),(0x8e30008e3,7)]) (inpw := bank2811)
    (by decide +kernel) (stageCons 0x29a40029 5 stage2649 (stageCons 0xa80a80a80 5 stage2730 (stageCons 0x230008e3 5 stage2259 (stageCons 0x2cb2c0000 5 stage760 (stageCons 0xa40a40a40 5 stage2666 (stageCons 0x2bac0aeb 8 stage2779 (stageCons 0x8e30008e3 6 stage2291 (ball_nil)))))))) (by decide +kernel)

def bank2830 : List W := [
  ⟨0xb00,15,0x33333,12,0x3333c,0,0,0⟩,
  ⟨0x2c000,0xff0,0x44444,0xbb0,0x44bb4,0,0,0⟩,
  ⟨0xb00000,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,
  ⟨0x104100,0xf0f0,0x11111,0xe0e0,0x1e1e1,0,0,0⟩,
  ⟨0x208200,0xf0f,0x88888,0x707,0x88787,0,0,0⟩,
  ⟨0x820800,0xf0000,0x66666,0x90000,0x96666,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2830 : SubRefute 0xb2cb00 5 :=
  prove_submat (M := 0xb2cb00) (target := 0x90c200) (ngoal := 0x220900) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 5)
    (lanes := []) (inpw := bank2830)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank2831 : List W := [
  ⟨44,0xfff,0,0xfff,0xfff,1,0,1⟩,
  ⟨0xb00,0xf000,0x33333333,0xc000,0x3333c333,0,0,0⟩,
  ⟨0x2c000,0xff0000,0x44444444,0xbb0000,0x44bb4444,0,0,0⟩,
  ⟨0xb00000,0xff000000,0x88888888,0x77000000,0x77888888,0,0,0⟩,
  ⟨0x104104,0xf0f000f,0x11111111,0xe0e000e,0x1e1e111e,0,0,0⟩,
  ⟨0x208208,0xf0f0f0,0x88888888,0x707070,0x88787878,0,0,0⟩,
  ⟨0x820820,0xf0000f00,0x66666666,0x90000900,0x96666966,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2831 : SubRefute 0xb2cb2c 6 :=
  prove_submat (M := 0xb2cb2c) (target := 0x90c22c) (ngoal := 0x220900) (m60 := 0xffffffff) (guard := 32) (binit := 32) (K := 6)
    (lanes := [(0xb2cb00,6)]) (inpw := bank2831)
    (by decide +kernel) (stageCons 0xb2cb00 5 stage2830 (ball_nil)) (by decide +kernel)

def bank2905 : List W := [
  ⟨45,0xfff,0x11111111,0xeee,0x11111eee,0,0,0⟩,
  ⟨0xb40000,0xff000,0x66666666,0x99000,0x66699666,0,0,0⟩,
  ⟨0x2d000000,0xfff00000,0x88888888,0x77700000,0x77788888,0,0,0⟩,
  ⟨0x1040001,0xf00000,0x33333333,0xc00000,0x33c33333,0,0,0⟩,
  ⟨0x4100004,0xf00f00f,0,0xf00f00f,0xf00f00f,1,0,1⟩,
  ⟨0x8200008,0xf00000f0,0x44444444,0xb00000b0,0xb44444b4,0,0,0⟩,
  ⟨0x20800020,0xf0f00,0x88888888,0x70700,0x88878788,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2905 : SubRefute 0x2db4002d 6 :=
  prove_submat (M := 0x2db4002d) (target := 0xd90002c) (ngoal := 0x20240001) (m60 := 0xffffffff) (guard := 32) (binit := 32) (K := 6)
    (lanes := [(0x29a40029,6)]) (inpw := bank2905)
    (by decide +kernel) (stageCons 0x29a40029 5 stage2649 (ball_nil)) (by decide +kernel)

def bank2909 : List W := [
  ⟨45,0x3ffff,0x41041041041041,0x3efbe,0x4104104107efbe,0,0,0⟩,
  ⟨0x2d000,0x3ffc0000,0x186186186186186,0x39e40000,0x1861861b9e46186,1,0,1⟩,
  ⟨0xb40000,0x3ffc0000000,0x618618618618618,0x279c0000000,0x6186279d8618618,0,0,0⟩,
  ⟨0x2d000000,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,0,0,0⟩,
  ⟨0x1041001,0xfc0000000000,0x2cb2cb2cb2cb2cb,0xd00000000000,0x2cbd0b2cb2cb2cb,0,0,0⟩,
  ⟨0x4104004,0x3f000fc0fc003f,0,0x3f000fc0fc003f,0x3f000fc0fc003f,0,0,0⟩,
  ⟨0x8208008,0xfc000003f000fc0,0x410410410410410,0xbc000002f000bc0,0xbd041042f410bd0,0,0,0⟩,
  ⟨0x20820020,0x3f00003f000,0x924924924924924,0x1b00001b000,0x92491b92491b924,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage2909 : SubRefute 0x2db6d02d 7 :=
  prove_submat (M := 0x2db6d02d) (target := 0xd90c02c) (ngoal := 0x20261001) (m60 := 0xfffffffffffffff) (guard := 32) (binit := 32) (K := 7)
    (lanes := [(0x2db4002d,7)]) (inpw := bank2909)
    (by decide +kernel) (stageCons 0x2db4002d 6 stage2905 (ball_nil)) (by decide +kernel)

def bank3575 : List W := [
  ⟨55,0xffffffffffff,0x300030003000300030003000300030003,0xfffcfffcfffc,0x300030003000300030003fffcfffcfffc,0x1000000,0,0x1000000⟩,
  ⟨0xdc0,0xffffffff000000000000,0x1c001c001c001c001c001c001c001c001c,0xffe3ffe3000000000000,0x1c001c001c001cffe3ffe3001c001c001c,0,0,0⟩,
  ⟨0x37000,0xffff00000000000000000000,0x1e001e001e001e001e001e001e001e001e0,0xfe1f00000000000000000000,0x1e001e001e0fe1f01e001e001e001e001e0,65,0,65⟩,
  ⟨0x37000000,0xffffffff000000000000000000000000,0xe000e000e000e000e000e000e000e000e00,0xf1fff1ff000000000000000000000000,0xe00f1fff1ff0e000e000e000e000e000e00,65,0,65⟩,
  ⟨0xdc0000000,0xffff00000000000000000000000000000000,0xf000f000f000f000f000f000f000f000f000,0xfff00000000000000000000000000000000,0xffff000f000f000f000f000f000f000f000,0x1001000,0,0x1001000⟩,
  ⟨0x41001041,0xffff00000000ffff000000000000,0x102110211021102110211021102110211021,0xefde00000000efde000000000000,0x10211021efde10211021efde102110211021,0,0,0⟩,
  ⟨0x82002082,0xffff000000000000ffff,0x224022402240224022402240224022402240,0xddbf000000000000ddbf,0x2240224022402240ddbf224022402240ddbf,0,0,0⟩,
  ⟨0x104004104,0xffffffff0000ffff000000000000ffff0000,0x400040004000400040004000400040004,0xfffbfffb0000fffb000000000000fffb0000,0xfffbfffb0004fffb000400040004fffb0004,0x1000,0,0x1000⟩,
  ⟨0x410010410,0,0x448a448a448a448a448a448a448a448a448a,0,0x448a448a448a448a448a448a448a448a448a,0x41001,0,0x41001⟩,
  ⟨0x820020820,0xffff00000000,0x891089108910891089108910891089108910,0x76ef00000000,0x89108910891089108910891076ef89108910,0x1000041,0,0x1000041⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage3575 : SubRefute 0xdf7037df7 9 :=
  prove_submat (M := 0xdf7037df7) (target := 0x1050040e6) (ngoal := 0xcf2033d11) (m60 := 0xffffffffffffffffffffffffffffffffffff) (guard := 0x20820820) (binit := 0x228228a3) (K := 9)
    (lanes := [(0x1c00001c7,6),(0x5c00005d7,7),(0x230238e3,7),(0x9e70279e7,9),(0x170175c0,7)]) (inpw := bank3575)
    (by decide +kernel) (stageCons 0x1c00001c7 5 stage483 (stageCons 0x5c00005d7 6 stage1507 (stageCons 0x230238e3 6 stage2263 (stageCons 0x9e70279e7 8 stage2551 (stageCons 0x170175c0 6 stage1494 (ball_nil)))))) (by decide +kernel)

def bank3597 : List W := [
  ⟨56,0x3ff,0x8421,990,0x87de,0,0,0⟩,
  ⟨0x38000,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,
  ⟨0xe00000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,
  ⟨0x208008,0x7c1f,0x42108,0x5c17,0x45d17,0,0,0⟩,
  ⟨0x410010,0,0x9ce73,0,0x9ce73,0,0,0⟩,
  ⟨0x820020,0xf83e0,0x21084,0xd8360,0xd9364,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage3597 : SubRefute 0xe38038 4 :=
  prove_submat (M := 0xe38038) (target := 0x808028) (ngoal := 0x630010) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 4)
    (lanes := []) (inpw := bank3597)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank3609 : List W := [
  ⟨56,0x3ff,0x8421,990,0x87de,0,0,0⟩,
  ⟨0xe00000,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,
  ⟨0x38000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,
  ⟨0x8200008,0xf801f,0x10842,0xe801d,0xe885d,0,0,0⟩,
  ⟨0x10400010,0,0x6b5ad,0,0x6b5ad,0,0,0⟩,
  ⟨0x20800020,0x7fe0,0x84210,0x3de0,0x83df0,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage3609 : SubRefute 0x38e00038 4 :=
  prove_submat (M := 0x38e00038) (target := 0x8800028) (ngoal := 0x30600010) (m60 := 0xfffff) (guard := 0) (binit := 0) (K := 4)
    (lanes := []) (inpw := bank3609)
    (by decide +kernel) (ball_nil) (by decide +kernel)

def bank3673 : List W := [
  ⟨57,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0,0,0⟩,
  ⟨0xe40000,0x1fc000,0x1c3870e1c,0x18c000,0x1c398ce1c,0,0,0⟩,
  ⟨0x39000000,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,
  ⟨0x1040001,0xfe00000,0x50a14285,0xf400000,0x5f414285,64,0,64⟩,
  ⟨0x8200008,0x7f000007f,0x81020408,0x770000077,0x771020477,0,0,0⟩,
  ⟨0x10400010,0,0x3264c9932,0,0x3264c9932,1,0,1⟩,
  ⟨0x20800020,0x1fff80,0x408102040,0xfdf80,0x4080fdfc0,0,0,0⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage3673 : SubRefute 0x39e40039 6 :=
  prove_submat (M := 0x39e40039) (target := 0x9800028) (ngoal := 0x30640011) (m60 := 0x7ffffffff) (guard := 0x820) (binit := 0x860) (K := 6)
    (lanes := [(0x29a40029,6),(0x38e00038,5)]) (inpw := bank3673)
    (by decide +kernel) (stageCons 0x29a40029 5 stage2649 (stageCons 0x38e00038 4 stage3609 (ball_nil))) (by decide +kernel)

def bank3726 : List W := [
  ⟨0xe80,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0,0,0⟩,
  ⟨0x3a000,0x1fc000,0x1c3870e1c,0x18c000,0x1c398ce1c,0,0,0⟩,
  ⟨0xe80000,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,
  ⟨0x82080,0xfe0007f,0x40810204,0xf60007b,0x4f61027b,0,0,0⟩,
  ⟨0x208200,0x1fff80,0x204081020,0x17ef80,0x20417efa0,0,0,0⟩,
  ⟨0x410400,0,0x4993264c9,0,0x4993264c9,1,0,1⟩,
  ⟨0x820800,0x7f0000000,0x122448912,0x6d0000000,0x6d2448912,64,0,64⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage3726 : SubRefute 0xebae80 6 :=
  prove_submat (M := 0xebae80) (target := 0x888280) (ngoal := 0x632c00) (m60 := 0x7ffffffff) (guard := 0x820) (binit := 0x860) (K := 6)
    (lanes := [(0xaaaa80,6),(0x69a680,5)]) (inpw := bank3726)
    (by decide +kernel) (stageCons 0xaaaa80 5 stage2702 (stageCons 0x69a680 4 stage1678 (ball_nil))) (by decide +kernel)

def bank3754 : List W := [
  ⟨0xe80,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0,0,0⟩,
  ⟨0xe80000,0xfffc000,0xc183060c,0xe7cc000,0xce7cc60c,0,0,0⟩,
  ⟨0xe80000000,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0,0,0⟩,
  ⟨0x80080080,0x1fc07f,0x102040810,0x1bc06f,0x1021bc86f,0,0,0⟩,
  ⟨0x200200200,0x7f0003f80,0x40810204,0x7b0003d80,0x7b0813d84,0,0,0⟩,
  ⟨0x400400400,0,0x2952a54a9,0,0x2952a54a9,1,0,1⟩,
  ⟨0x800800800,0xfe00000,0x42850a142,0x7a00000,0x427b0a142,64,0,64⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage3754 : SubRefute 0xe80e80e80 6 :=
  prove_submat (M := 0xe80e80e80) (target := 0x200880280) (ngoal := 0xc80600c00) (m60 := 0x7ffffffff) (guard := 0x820) (binit := 0x860) (K := 6)
    (lanes := [(0xa80a80a80,6),(0x680680680,5)]) (inpw := bank3754)
    (by decide +kernel) (stageCons 0xa80a80a80 5 stage2730 (stageCons 0x680680680 4 stage1706 (ball_nil))) (by decide +kernel)

def bank3838 : List W := [
  ⟨0xec0,0xffffffffffff,0x300030003000300030003000300030003,0xfffcfffcfffc,0x300030003000300030003fffcfffcfffc,0x1000000040,0,0x1000000040⟩,
  ⟨0x3b000,0xffff000000000000,0x3c003c003c003c003c003c003c003c003c,0xffc3000000000000,0x3c003c003c003c003cffc3003c003c003c,0x1040000041000,0,0x1040000041000⟩,
  ⟨0xec0000,0xffffffff0000000000000000,0x1c001c001c001c001c001c001c001c001c0,0xfe3ffe3f0000000000000000,0x1c001c001c0fe3ffe3f01c001c001c001c0,0x40000000001,0,0x40000000001⟩,
  ⟨0x3b000000,0xffffffff000000000000000000000000,0xe000e000e000e000e000e000e000e000e00,0xf1fff1ff000000000000000000000000,0xe00f1fff1ff0e000e000e000e000e000e00,0x1001000041000,0,0x1001000041000⟩,
  ⟨0xec0000000,0xffff00000000000000000000000000000000,0xf000f000f000f000f000f000f000f000f000,0xfff00000000000000000000000000000000,0xffff000f000f000f000f000f000f000f000,0x41000041,0,0x41000041⟩,
  ⟨0x41041040,0xffff00000000000000000000ffff,0x104410441044104410441044104410441044,0xefbb00000000000000000000efbb,0x10441044efbb10441044104410441044efbb,0x1001000040000,0,0x1001000040000⟩,
  ⟨0x82082080,0xffff00000000ffff0000,0x220822082208220822082208220822082208,0xddf700000000ddf70000,0x2208220822082208ddf722082208ddf72208,0x1000001000,0,0x1000001000⟩,
  ⟨0x208208200,0xffffffff000000000000ffffffff00000000,0x8000800080008000800080008000800080,0xff7fff7f000000000000ff7fff7f00000000,0xff7fff7f008000800080ff7fff7f00800080,0x40040000001,0,0x40040000001⟩,
  ⟨0x410410400,0,0x451145114511451145114511451145114511,0,0x451145114511451145114511451145114511,0x1041040001040,0,0x1041040001040⟩,
  ⟨0x820820800,0xffff00000000000000000000,0x882288228822882288228822882288228822,0x77dd00000000000000000000,0x88228822882277dd88228822882288228822,0x1000041,0,0x1000041⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage3838 : SubRefute 0xefbefbec0 9 :=
  prove_submat (M := 0xefbefbec0) (target := 0x2098882c0) (ngoal := 0xcf2673c00) (m60 := 0xffffffffffffffffffffffffffffffffffff) (guard := 0x20820820820820) (binit := 0x239658a18a38e5) (K := 9)
    (lanes := [(0x130134c0,4),(0xb2cb000,6),(0xa40a40a40,6),(0xe80e80e80,7),(0x1b6db6c0,8),(0x238e38c0,7),(0xa00a28000,4),(0x8e30008c0,4),(0xa80a80a80,6)]) (inpw := bank3838)
    (by decide +kernel) (stageCons 0x130134c0 3 stage1238 (stageCons 0xb2cb000 5 stage732 (stageCons 0xa40a40a40 5 stage2666 (stageCons 0xe80e80e80 6 stage3754 (stageCons 0x1b6db6c0 7 stage1758 (stageCons 0x238e38c0 6 stage2270 (stageCons 0xa00a28000 3 stage2604 (stageCons 0x8e30008c0 3 stage2290 (stageCons 0xa80a80a80 5 stage2730 (ball_nil)))))))))) (by decide +kernel)

def bank3855 : List W := [
  ⟨60,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,64,0,64⟩,
  ⟨0xf00,0xff000000,0xe0e0e0e0e0e0e0e,0xf1000000,0xe0e0e0ef10e0e0e,0x1000,0,0x1000⟩,
  ⟨0x3c000,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,0x40000,0,0x40000⟩,
  ⟨0xf00000,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,0,0,0⟩,
  ⟨0x104104,0xff00ff000000ff,0x202020202020202,0xfd00fd000000fd,0x2fd02fd020202fd,0x1000,0,0x1000⟩,
  ⟨0x208208,0xff00ff00ff00,0x4040404040404040,0xbf00bf00bf00,0x4040bf40bf40bf40,0,0,0⟩,
  ⟨0x410410,0,0x9595959595959595,0,0x9595959595959595,65,0,65⟩,
  ⟨0x820820,0xff00000000ff0000,0x2828282828282828,0xd700000000d70000,0xd728282828d72828,0x40000,0,0x40000⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage3855 : SubRefute 0xf3cf3c 7 :=
  prove_submat (M := 0xf3cf3c) (target := 0x90c22c) (ngoal := 0x630d10) (m60 := 0xffffffffffffffff) (guard := 0x820820) (binit := 0x8a2860) (K := 7)
    (lanes := [(0xb2cb2c,7),(0xb2cb00,6),(0xe38038,5),(0x70071c,5)]) (inpw := bank3855)
    (by decide +kernel) (stageCons 0xb2cb2c 6 stage2831 (stageCons 0xb2cb00 5 stage2830 (stageCons 0xe38038 4 stage3597 (stageCons 0x70071c 4 stage1803 (ball_nil))))) (by decide +kernel)

def bank3950 : List W := [
  ⟨0xf40,0xffffff,0x7007007007007007007007,0xff8ff8,0x7007007007007007ff8ff8,0x1000000,0,0x1000000⟩,
  ⟨0x3d000,0xffffff000000,0x38038038038038038038038,0xfc7fc7000000,0x38038038038fc7fc7038038,0x40001001,0,0x40001001⟩,
  ⟨0xf40000,0xffffff000000000000,0x1c01c01c01c01c01c01c01c0,0xe3fe3f000000000000,0x1c01c0e3fe3f1c01c01c01c0,0x40000,0,0x40000⟩,
  ⟨0xf40000000,0xffffff000000000000000000,0xe00e00e00e00e00e00e00e00,0x1ff1ff000000000000000000,0x1ff1ffe00e00e00e00e00e00,0x1000000040,0,0x1000000040⟩,
  ⟨0x40041040,0xfff,0x248248248248248248248248,0xdb7,0x248248248248248248248db7,0x1000040,0,0x1000040⟩,
  ⟨0x100104100,0xfff000fff000fff000000,0x1001001001001001001001,0xffe000ffe000ffe000000,0x1ffe001ffe001ffe001001,0x41000000,0,0x41000000⟩,
  ⟨0x200208200,0xfff000000000fff000fff000,0x80080080080080080080080,0xf7f000000000f7f000f7f000,0xf7f080080080f7f080f7f080,0x1000040000,0,0x1000040000⟩,
  ⟨0x400410400,0,0x512512512512512512512512,0,0x512512512512512512512512,0x1041040041,0,0x1041040041⟩,
  ⟨0x800820800,0xfff000000000000000,0x824824824824824824824824,0x7db000000000000000,0x8248247db824824824824824,0x41001,0,0x41001⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage3950 : SubRefute 0xf40f7df40 8 :=
  prove_submat (M := 0xf40f7df40) (target := 0x30090c240) (ngoal := 0xc40671d00) (m60 := 0xffffffffffffffffffffffff) (guard := 0x20820820820) (binit := 0x228a49218a2) (K := 8)
    (lanes := [(0x340340340,6),(0xb2cb00,6),(0x740740740,7),(0x140005140,4),(0xa00a28000,4),(0xa40a40a40,6),(0x965940,6)]) (inpw := bank3950)
    (by decide +kernel) (stageCons 0x340340340 5 stage874 (stageCons 0xb2cb00 5 stage2830 (stageCons 0x740740740 6 stage1898 (stageCons 0x140005140 3 stage358 (stageCons 0xa00a28000 3 stage2604 (stageCons 0xa40a40a40 5 stage2666 (stageCons 0x965940 5 stage2382 (ball_nil)))))))) (by decide +kernel)

def bank4095 : List W := [
  ⟨63,0xfffffffffffffffffff,0x3000060000c000180003000060000c000180003000060000c000180003000060000c000180003,0xffff9ffff3fffe7fffc,0x3000060000c000180003000060000c000180003000060000c000180003ffff9ffff3fffe7fffc,0x40040041000000001000040041000000040041041040001001041001,0,0x40040041000000001000040041000000040041041040001001041001⟩,
  ⟨0xfc0,0x1ffffffffffffff0000000000000000000,0x1c0003800070000e0001c0003800070000e0001c0003800070000e0001c0003800070000e0001c,0x1fff8ffff1fffe30000000000000000000,0x1c0003800070000e0001c0003800070000e0001c00039fff8ffff1fffe30003800070000e0001c,0x40001000000001000000000040000000001001001001000,0,0x40001000000001000000000040000000001001001001000⟩,
  ⟨0x3f000,0x7ffffffffe000000000000000000000000000000000,0x1e0003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0,0x7fe1fffc3e000000000000000000000000000000000,0x1e0003c00078000f0001e0003c00078000f07fe1fffc3e0078000f0001e0003c00078000f0001e0,0x40000000001001040000041000001041000041000001000000001041,0,0x40000000001001040000041000001041000041000001000000001041⟩,
  ⟨0xfc0000,0xffffffffffffff8000000000000000000000000000000000000000000,0xe0001c0003800070000e0001c0003800070000e0001c0003800070000e0001c0003800070000e00,0xfe3fffc7fff8ff8000000000000000000000000000000000000000000,0xe0001c0003800070000e00fe3fffc7fff8ff80e0001c0003800070000e0001c0003800070000e00,0x1000041040000041040000001040000000040040040040,0,0x1000041040000041040000001040000000040040040040⟩,
  ⟨0x3f000000,0x1ffffffffffffff000000000000000000000000000000000000000000000000000000000,0x70000e0001c0003800070000e0001c0003800070000e0001c0003800070000e0001c000380007000,0x1e3fffc7fff8fff000000000000000000000000000000000000000000000000000000000,0x70000e001e3fffc7fff8fff0e0001c0003800070000e0001c0003800070000e0001c000380007000,0x1000000000000041001040040000000040001041040000041000041,0,0x1000000000000041001040040000000040001041040000041000041⟩,
  ⟨0xfc0000000,0x7ffffffffe00000000000000000000000000000000000000000000000000000000000000000000000,0x78000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000,0x7fff0fffe00000000000000000000000000000000000000000000000000000000000000000000000,0x7fff0ffffe0003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000,0x1000001041041000041001001001001000000001041001040040000,0,0x1000001041041000041001001001001000000001041001040040000⟩,
  ⟨0x41041041,0x7ffff0000000000000000000000000000000007ffff0000000000000000000,0x82211044220884411088221104422088441108822110442208844110882211044220884411088221,0x77dde00000000000000000000000000000000077dde0000000000000000000,0x822110442208844110f7dde104422088441108822110442208844110f7dde1044220884411088221,0x1000000000000041001040040000001040000000040000001000001,0,0x1000000000000041001040040000001040000000040000001000001⟩,
  ⟨0x82082082,0x3ffff800000000000003ffff80000000000000000007ffff,0x110402208044100882011040220804410088201104022080441008820110402208044100882011040,0x377df80000000000000377df80000000000000000006efbf,0x110402208044100882011040220804410377df91040220804410377df91040220804410088206efbf,0x1000000040001000001001000000000000001041001000001001040,0,0x1000000040001000001001000000000000001041001000001001040⟩,
  ⟨0x104104104,0xffffe00003ffff8000000001ffffc000000000ffffe000000000000000000000003ffff80000,0x40000800010000200004000080001000020000400008000100002000040000800010000200004,0xffff600003fffd8000000001fffec000000000ffff6000000000000000000000003fffd80000,0x4ffff600013fffd8000400009fffec000200004ffff6000100002000040000800013fffd80004,0x40001041000040000000001041000000000041001001001000,0,0x40001041000040000000001041000000000041001001001000⟩,
  ⟨0x208208208,0x7ffff00001ffffc000000000000000000000007ffff00001ffffc00000000000001ffffc000000000,0x4000080001000020000400008000100002000040000800010000200004000080001000020000400,0x7fbff00001feffc000000000000000000000007fbff00001feffc00000000000001feffc000000000,0x7fbff00801feffc020000400008000100002007fbff00801feffc02000040000801feffc020000400,0x40000001000040040000041040000001040001000040040040040,0,0x40000001000040040000041040000001040001000040040040040⟩,
  ⟨0x410410410,0,0x2288a451148a22914452288a451148a22914452288a451148a22914452288a451148a22914452288a,0,0x2288a451148a22914452288a451148a22914452288a451148a22914452288a451148a22914452288a,0x41000040000001041001040001041041040001001041001041041,0,0x41000040000001041001040001041041040001001041001041041⟩,
  ⟨0x820820820,0xffffe000000000000000000000000000000000ffffe00000000000000,0x441108822110442208844110882211044220884411088221104422088441108822110442208844110,0x77dde00000000000000000000000000000000077dde00000000000000,0x44110882211044220884411077ddf10442208844110882211044220884411077ddf10442208844110,0x40001001001040041000040041000000040041000000041040040001,0,0x40001001001040041000040041000000040041000000041040040001⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage4095 : SubRefute 0xfffffffff 12 :=
  prove_submat (M := 0xfffffffff) (target := 0x30d98c2ee) (ngoal := 0xcf2673d11) (m60 := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 0x820820820820820820820820820820820820820820820820820820820) (binit := 0x8a48e18a29278e59e7965965a258a38a59e39a58e69669269689a69a6) (K := 12)
    (lanes := [(0x380380380,6),(0x940000965,6),(0xa69a40000,6),(0x70071c0,6),(0xa00a28000,4),(0x175d7,7),(0xb2cb000,6),(0x1c70071c7,8),(0x29a40029,6),(0xebae80,7),(0x965940,6),(0xf40f7df40,9),(0x740740740,7),(0x1c70001c0,6),(0x9e70279e7,9),(0x38038e000,5),(0x2aa80aaa,7),(0xaebac0aeb,10),(0x2bac0aeb,9),(0xdf7037df7,10),(0x170175c0,7),(0x180006180,4),(0x2db4002d,7),(0x780780780,7),(0xb2cb2c,7),(0x230238e3,7),(0x38000e380,5),(0x580000596,5),(0x39e40039,7),(0x1b6db6db,9),(0x130004d3,5),(0x2db6d02d,8),(0x1f7df7c0,10),(0xefbefbec0,10),(0x3cf3cf3cf,11),(0x9e79e79c0,9),(0xf3cf3c,8),(0x7df7c07c0,10)]) (inpw := bank4095)
    (by decide +kernel) (stageCons 0x380380380 5 stage938 (stageCons 0x940000965 5 stage2403 (stageCons 0xa69a40000 5 stage2680 (stageCons 0x70071c0 5 stage470 (stageCons 0xa00a28000 3 stage2604 (stageCons 0x175d7 6 stage1479 (stageCons 0xb2cb000 5 stage732 (stageCons 0x1c70071c7 7 stage503 (stageCons 0x29a40029 5 stage2649 (stageCons 0xebae80 6 stage3726 (stageCons 0x965940 5 stage2382 (stageCons 0xf40f7df40 8 stage3950 (stageCons 0x740740740 6 stage1898 (stageCons 0x1c70001c0 5 stage498 (stageCons 0x9e70279e7 8 stage2551 (stageCons 0x38038e000 4 stage940 (stageCons 0x2aa80aaa 6 stage2715 (stageCons 0xaebac0aeb 9 stage2811 (stageCons 0x2bac0aeb 8 stage2779 (stageCons 0xdf7037df7 9 stage3575 (stageCons 0x170175c0 6 stage1494 (stageCons 0x180006180 3 stage422 (stageCons 0x2db4002d 6 stage2905 (stageCons 0x780780780 6 stage1962 (stageCons 0xb2cb2c 6 stage2831 (stageCons 0x230238e3 6 stage2263 (stageCons 0x38000e380 4 stage934 (stageCons 0x580000596 4 stage1443 (stageCons 0x39e40039 6 stage3673 (stageCons 0x1b6db6db 8 stage1759 (stageCons 0x130004d3 4 stage1235 (stageCons 0x2db6d02d 7 stage2909 (stageCons 0x1f7df7c0 9 stage2014 (stageCons 0xefbefbec0 9 stage3838 (stageCons 0x3cf3cf3cf 10 stage1023 (stageCons 0x9e79e79c0 8 stage2558 (stageCons 0xf3cf3c 7 stage3855 (stageCons 0x7df7c07c0 9 stage2042 (ball_nil))))))))))))))))))))))))))))))))))))))) (by decide +kernel)

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 12)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (13113017070 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
  exact stage4095 hb

end CircP

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [15, 17]⟩,
    ⟨.and, [12, 6]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [16, 18]⟩,
    ⟨.not, [21]⟩,
    ⟨.and, [20, 22]⟩,
    ⟨.or, [19, 23]⟩], 24⟩

theorem witnessFan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.V_meta_125355__k13

namespace PEqualNP.Outside.V_meta_125355__k13.Carried
open PEqualNP.Outside.V_meta_125355__k13 in
theorem main : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 13113017070 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  True →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 13113017070 (6 * i.val + j.val)) C →
  13 ≤ C.size)) := by
  refine ⟨⟨witness, witnessFan, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩, ?_⟩
  intro C hf _ _ hr
  by_contra small
  exact refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125355__k13.Carried

theorem PEqualNP.Outside.V_meta_125355__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 13113017070 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 13113017070 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  refine ⟨?_, fun C hf hb hr => PEqualNP.Outside.V_meta_125355__k13.Carried.main.2 C hf hb trivial hr⟩
  obtain ⟨C, hf, hb, _, hs, hr⟩ := PEqualNP.Outside.V_meta_125355__k13.Carried.main.1
  exact ⟨C, hf, hb, hs, hr⟩
