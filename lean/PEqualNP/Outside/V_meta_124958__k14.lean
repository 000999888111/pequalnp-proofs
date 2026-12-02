import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124958__k14.Bounds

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
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 18 + K) :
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
def TARGET_FULL : ℕ := 18661201340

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
  Nat.ble K 13 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (18 + K)) &&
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
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 18 + K := by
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
lemma hGOAL_eq : enc (allCells.map (fun p => (18661201340 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

def inpw_0 : List W := [⟨0x740,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0,0,0⟩,⟨0x1d000,0x1fffc00,0x108421084,0x1bdec00,0x109bdec84,0,0,0⟩,⟨0x1d000000,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨0x1001040,0x7c00,0x25294a529,0x5800,0x25294d929,0,0,0⟩,⟨0x4004100,0xf801f,0x421084210,0x7800f,0x42107c20f,0,0,0⟩,⟨0x8008200,0x3e000000,0x18c6318c6,0x32000000,0x1b26318c6,0,0,0⟩,⟨0x10010400,0x7c1f003e0,0,0x7c1f003e0,0x7c1f003e0,0,0,0⟩]
abbrev fn_0 (k : ℕ) (s : St) : Bool := !noptF 486659904 402740480 83919424 0x7ffffffff 0 k s.ls s.pz s.ws
abbrev rs_0 : List St := (inpw_0.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_0 : checkNode 486659904 402740480 83919424 0x7ffffffff 0 0 6 [] inpw_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_0 : (rs_0).all (fn_0 6) = true := by decide +kernel
lemma sub_0 : SubRefute 486659904 6 :=
  prove_submat chk_0 ball_nil ok_0
def inpw_1 : List W := [⟨0xf00,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0,0,0⟩,⟨0x3c000,0x1fffc00,0x108421084,0x1bdec00,0x109bdec84,0,0,0⟩,⟨0x3c000000,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨0x4004100,0x7c1f,0x210842108,0x5c17,0x210845d17,0,0,0⟩,⟨0x8008200,0x3e000000,0x14a5294a5,0x34000000,0x1745294a5,0,0,0⟩,⟨0x10010400,0x7c00f83e0,0,0x7c00f83e0,0x7c00f83e0,0,0,0⟩,⟨0x20020800,0x1f00000,0x4a5294a52,0xd00000,0x4a4d94a52,0,0,0⟩]
abbrev fn_1 (k : ℕ) (s : St) : Bool := !noptF 1006882560 402867456 604015104 0x7ffffffff 0 k s.ls s.pz s.ws
abbrev rs_1 : List St := (inpw_1.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_1 : checkNode 1006882560 402867456 604015104 0x7ffffffff 0 0 6 [] inpw_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_1 : (rs_1).all (fn_1 6) = true := by decide +kernel
lemma sub_1 : SubRefute 1006882560 6 :=
  prove_submat chk_1 ball_nil ok_1
def inpw_2 : List W := [⟨13,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨0xd000,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨0xd000000,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨0x1001001,0xf00,0x55555,0xa00,0x55a55,0,0,0⟩,⟨0x4004004,0xf00f,0x88888,0x7007,0x87887,0,0,0⟩,⟨0x8008008,0xf00f0,0x22222,0xd00d0,0xd22d2,0,0,0⟩]
abbrev fn_2 (k : ℕ) (s : St) : Bool := !noptF 218157069 134238220 83918849 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_2 : List St := (inpw_2.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_2 : checkNode 218157069 134238220 83918849 0xfffff 0 0 5 [] inpw_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_2 : (rs_2).all (fn_2 5) = true := by decide +kernel
lemma sub_2 : SubRefute 218157069 5 :=
  prove_submat chk_2 ball_nil ok_2
def inpw_3 : List W := [⟨13,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨0xd000,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨0x340000000,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨0x40001001,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩,⟨0x100004004,0xf00f,0x44444,0xb00b,0x4b44b,0,0,0⟩,⟨0x200008008,0xf0,0xaaaaa,0x50,0xaaa5a,0,0,0⟩]
abbrev fn_3 (k : ℕ) (s : St) : Bool := !noptF 13958696973 1073762316 12884934657 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_3 : List St := (inpw_3.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_3 : checkNode 13958696973 1073762316 12884934657 0xfffff 0 0 5 [] inpw_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_3 : (rs_3).all (fn_3 5) = true := by decide +kernel
lemma sub_3 : SubRefute 13958696973 5 :=
  prove_submat chk_3 ball_nil ok_3
def inpw_4 : List W := [⟨0x340,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨0xd000,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨0xd000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨0x1001040,0x3e0,0x4a529,0x2c0,0x4a6c9,0,0,0⟩,⟨0x4004100,0x7c1f,0x84210,0x3c0f,0x83e0f,0,0,0⟩,⟨0x8008200,0xf8000,0x318c6,0xc8000,0xc98c6,0,0,0⟩]
abbrev fn_4 (k : ℕ) (s : St) : Bool := !noptF 218157888 134238464 83919424 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_4 : List St := (inpw_4.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_4 : checkNode 218157888 134238464 83919424 0xfffff 0 0 5 [] inpw_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_4 : (rs_4).all (fn_4 5) = true := by decide +kernel
lemma sub_4 : SubRefute 218157888 5 :=
  prove_submat chk_4 ball_nil ok_4
def inpw_5 : List W := [⟨0xb00,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨0x2c000,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨0x2c000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨0x4004100,0x3ff,0x42108,0x2f7,0x422f7,0,0,0⟩,⟨0x8008200,0xf8000,0x294a5,0xd0000,0xd14a5,0,0,0⟩,⟨0x20020800,0x7c00,0x94a52,0x3400,0x93652,0,0,0⟩]
abbrev fn_5 (k : ℕ) (s : St) : Bool := !noptF 738380544 134365440 604015104 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_5 : List St := (inpw_5.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_5 : checkNode 738380544 134365440 604015104 0xfffff 0 0 5 [] inpw_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_5 : (rs_5).all (fn_5 5) = true := by decide +kernel
lemma sub_5 : SubRefute 738380544 5 :=
  prove_submat chk_5 ball_nil ok_5
def inpw_6 : List W := [⟨13,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨0x340,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨0x340000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨0x40000041,0xf8000,0x18c63,0xe0000,0xe0c63,0,0,0⟩,⟨0x100000104,0x7c1f,0x42108,0x5c17,0x45d17,0,0,0⟩,⟨0x200000208,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_6 (k : ℕ) (s : St) : Bool := !noptF 13958644557 1073742092 12884902465 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_6 : List St := (inpw_6.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_6 : checkNode 13958644557 1073742092 12884902465 0xfffff 0 0 5 [] inpw_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_6 : (rs_6).all (fn_6 5) = true := by decide +kernel
lemma sub_6 : SubRefute 13958644557 5 :=
  prove_submat chk_6 ball_nil ok_6
def inpw_7 : List W := [⟨13,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨0xd000000,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨0x340000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨0x41000001,0xf8000,0x18c63,0xe0000,0xe0c63,0,0,0⟩,⟨0x104000004,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨0x208000008,0x7fe0,0x84210,0x3de0,0x83df0,0,0,0⟩]
abbrev fn_7 (k : ℕ) (s : St) : Bool := !noptF 14176747533 1207959564 12968787969 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_7 : List St := (inpw_7.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_7 : checkNode 14176747533 1207959564 12968787969 0xfffff 0 0 5 [] inpw_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_7 : (rs_7).all (fn_7 5) = true := by decide +kernel
lemma sub_7 : SubRefute 14176747533 5 :=
  prove_submat chk_7 ball_nil ok_7
def inpw_8 : List W := [⟨0xd000,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨0xd000000,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨0x340000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨0x41001000,0xf801f,0x10842,0xe801d,0xe885d,0,0,0⟩,⟨0x104004000,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨0x208008000,0x7c00,0x8c631,0x3800,0x8ba31,0,0,0⟩]
abbrev fn_8 (k : ℕ) (s : St) : Bool := !noptF 14176800768 1207980032 12968820736 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_8 : List St := (inpw_8.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_8 : checkNode 14176800768 1207980032 12968820736 0xfffff 0 0 5 [] inpw_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_8 : (rs_8).all (fn_8 5) = true := by decide +kernel
lemma sub_8 : SubRefute 14176800768 5 :=
  prove_submat chk_8 ball_nil ok_8
def inpw_9 : List W := [⟨0x25,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨0x940,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨0x940000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨0x40000041,0xf8000,0x18c63,0xe0000,0xe0c63,0,0,0⟩,⟨0x100000104,0x7c1f,0x42108,0x5c17,0x45d17,0,0,0⟩,⟨0x800000820,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_9 (k : ℕ) (s : St) : Bool := !noptF 39728449893 1073742116 38654707777 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_9 : List St := (inpw_9.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_9 : checkNode 39728449893 1073742116 38654707777 0xfffff 0 0 5 [] inpw_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_9 : (rs_9).all (fn_9 5) = true := by decide +kernel
lemma sub_9 : SubRefute 39728449893 5 :=
  prove_submat chk_9 ball_nil ok_9
def inpw_10 : List W := [⟨0x29,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨0x29000,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨0x29000000,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨0x1001001,0xf00,0x55555,0xa00,0x55a55,0,0,0⟩,⟨0x8008008,0xf000f,0x22222,0xd000d,0xd222d,0,0,0⟩,⟨0x20020020,0xf0f0,0x88888,0x7070,0x87878,0,0,0⟩]
abbrev fn_10 (k : ℕ) (s : St) : Bool := !noptF 688033833 134352936 553680897 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_10 : List St := (inpw_10.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_10 : checkNode 688033833 134352936 553680897 0xfffff 0 0 5 [] inpw_10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_10 : (rs_10).all (fn_10 5) = true := by decide +kernel
lemma sub_10 : SubRefute 688033833 5 :=
  prove_submat chk_10 ball_nil ok_10
def inpw_11 : List W := [⟨0x29,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨0x29000,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨0xa40000000,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨0x40001001,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩,⟨0x200008008,15,0x66666,9,0x66669,0,0,0⟩,⟨0x800020020,0xf0f0,0x88888,0x7070,0x87878,0,0,0⟩]
abbrev fn_11 (k : ℕ) (s : St) : Bool := !noptF 44023582761 1073877032 42949705729 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_11 : List St := (inpw_11.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_11 : checkNode 44023582761 1073877032 42949705729 0xfffff 0 0 5 [] inpw_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_11 : (rs_11).all (fn_11 5) = true := by decide +kernel
lemma sub_11 : SubRefute 44023582761 5 :=
  prove_submat chk_11 ball_nil ok_11
def inpw_12 : List W := [⟨0x29,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨0x29000000,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨0xa40000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨0x41000001,0xf8000,0x18c63,0xe0000,0xe0c63,0,0,0⟩,⟨0x208000008,0x7c1f,0x42108,0x5c17,0x45d17,0,0,0⟩,⟨0x820000020,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_12 (k : ℕ) (s : St) : Bool := !noptF 44711280681 1207959592 43503321089 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_12 : List St := (inpw_12.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_12 : checkNode 44711280681 1207959592 43503321089 0xfffff 0 0 5 [] inpw_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_12 : (rs_12).all (fn_12 5) = true := by decide +kernel
lemma sub_12 : SubRefute 44711280681 5 :=
  prove_submat chk_12 ball_nil ok_12
def inpw_13 : List W := [⟨0x29,0xfff,0x41041041,0xfbe,0x41041fbe,0,0,0⟩,⟨0x29000,0xfff000,0x82082082,0xf7d000,0x82f7d082,0x1000,0,0x1000⟩,⟨0x29000000,0x3f000000,0x30c30c30c,0x33000000,0x33330c30c,0x40,0,0x40⟩,⟨0xa40000000,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,1,0,1⟩,⟨0x41001001,0xfc003f000,0x145145145,0xe8003a000,0xe8517a145,0,0,0⟩,⟨0x208008008,0x3f00003f,0x492492492,0x2d00002d,0x4ad4924ad,0,0,0⟩,⟨0x820020020,0xfc0fc0,0xa28a28a28,0x5c05c0,0xa285e85e8,0,0,0⟩]
abbrev fn_13 (k : ℕ) (s : St) : Bool := !noptF 44711448617 1208094760 43503353857 0xfffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs_13 : List St := (inpw_13.sublists.filter (okRoot 0xfffffffff 0x20820 0x21861 7)).map (fun l => ⟨0, Nat.sub 0x21861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_13 : checkNode 44711448617 1208094760 43503353857 0xfffffffff 0x20820 0x21861 7 [(688033833,6),(44023582761,6),(44711280681,6)] inpw_13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_13 : (rs_13).all (fn_13 7) = true := by decide +kernel
lemma sub_13 : SubRefute 44711448617 7 :=
  prove_submat chk_13 (ball_cons sub_10 (ball_cons sub_11 (ball_cons sub_12 ball_nil))) ok_13
def inpw_14 : List W := [⟨0x2d,0x1ffffffff,0x10020040080100200400801,0x1ffbff7fe,0x100200400801003ffbff7fe,0x1000041000,0,0x1000041000⟩,⟨0xb40,0xffe00000000,0xe01c0380700e01c0380700e,0xfe200000000,0xe01c0380700efe20380700e,0x1001040000041,0,0x1001040000041⟩,⟨0x2d000,0x1ffffffff00000000000,0x100200400801002004008010,0x1fbff7fef00000000000,0x10021fbff7fef02004008010,0x40041000000,0,0x40041000000⟩,⟨0x2d000000,0xffe0000000000000000000,0xe01c0380700e01c0380700e0,0xe3e0000000000000000000,0xe0e3e380700e01c0380700e0,0x40001000040,0,0x40001000040⟩,⟨0xb40000000,0x7ff0000000000000000000000,0x700e01c0380700e01c0380700,0xff0000000000000000000000,0xffe01c0380700e01c0380700,0x41001,0,0x41001⟩,⟨0x41001041,0x7ff000000007ff00000000000,0x2304608c1182304608c11823,0x7dc000000007dc00000000000,0x7dc04608c11fdc04608c11823,0x40000,0,0x40000⟩,⟨0x104004104,0x3ff800ffe000007ff,0x140280500a0140280500a0140,0x35f800d7e000006bf,0x1402805035f940d7e500a06bf,0x1000000000000,0,0x1000000000000⟩,⟨0x208008208,0xffe00000000000003ff800,0x2144288510a2144288510a214,0xbd600000000000002f5800,0x214bd68510a214428852f5a14,0x40000000000,0,0x40000000000⟩,⟨0x820020820,0x1ffc00000001ffc00000,0x4889112224448891122244488,0xddc00000000ddc00000,0x488910dde44488910dde44488,0x1041001041,0,0x1041001041⟩]
abbrev fn_14 (k : ℕ) (s : St) : Bool := !noptF 49073544045 1208111404 47865432641 0x7ffffffffffffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev rs_14 : List St := (inpw_14.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x20820820820820 0x218e38e38e38e3 9)).map (fun l => ⟨0, Nat.sub 0x218e38e38e38e3 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_14 : checkNode 49073544045 1208111404 47865432641 0x7ffffffffffffffffffffffff 0x20820820820820 0x218e38e38e38e3 9 [(218157069,6),(13958696973,6),(218157888,6),(738380544,6),(13958644557,6),(14176747533,6),(14176800768,6),(39728449893,6),(44711448617,8)] inpw_14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_14 : (rs_14).all (fn_14 9) = true := by decide +kernel
lemma sub_14 : SubRefute 49073544045 9 :=
  prove_submat chk_14 (ball_cons sub_2 (ball_cons sub_3 (ball_cons sub_4 (ball_cons sub_5 (ball_cons sub_6 (ball_cons sub_7 (ball_cons sub_8 (ball_cons sub_9 (ball_cons sub_13 ball_nil))))))))) ok_14
def inpw_15 : List W := [⟨0x39,0x7fff,0x42108421,0x7bde,0x4210fbde,0,0,0⟩,⟨0x39000000,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0,0,0⟩,⟨0xe40000000,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨0x41000001,0x3e000000,0xc6318c63,0x38000000,0xf8318c63,0,0,0⟩,⟨0x208000008,0xf801f,0x210842108,0xb8017,0x2108ba117,0,0,0⟩,⟨0x410000010,0x7c1f003e0,0,0x7c1f003e0,0x7c1f003e0,0,0,0⟩,⟨0x820000020,0x7c00,0x5294a5294,0x2c00,0x5294a2e94,0,0,0⟩]
abbrev fn_15 (k : ℕ) (s : St) : Bool := !noptF 62159585337 18656264248 43503321089 0x7ffffffff 0 k s.ls s.pz s.ws
abbrev rs_15 : List St := (inpw_15.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_15 : checkNode 62159585337 18656264248 43503321089 0x7ffffffff 0 0 6 [] inpw_15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_15 : (rs_15).all (fn_15 6) = true := by decide +kernel
lemma sub_15 : SubRefute 62159585337 6 :=
  prove_submat chk_15 ball_nil ok_15
def inpw_16 : List W := [⟨0x39000,0x7fff,0x42108421,0x7bde,0x4210fbde,0,0,0⟩,⟨0x39000000,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0,0,0⟩,⟨0xe40000000,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨0x41001000,0x3e00001f,0x84210842,0x3a00001d,0xba21085d,0,0,0⟩,⟨0x208008000,0xf8000,0x25294a529,0xb0000,0x2529b2529,0,0,0⟩,⟨0x410010000,0x7c1f003e0,0,0x7c1f003e0,0x7c1f003e0,0,0,0⟩,⟨0x820020000,0x7c00,0x5294a5294,0x2c00,0x5294a2e94,0,0,0⟩]
abbrev fn_16 (k : ℕ) (s : St) : Bool := !noptF 62159818752 18656464896 43503353856 0x7ffffffff 0 k s.ls s.pz s.ws
abbrev rs_16 : List St := (inpw_16.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_16 : checkNode 62159818752 18656464896 43503353856 0x7ffffffff 0 0 6 [] inpw_16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_16 : (rs_16).all (fn_16 6) = true := by decide +kernel
lemma sub_16 : SubRefute 62159818752 6 :=
  prove_submat chk_16 ball_nil ok_16
def inpw_17 : List W := [⟨0x39,0xfff,0x11111111,0xeee,0x11111eee,0,0,0⟩,⟨0x39000,0xfff000,0x22222222,0xddd000,0x22ddd222,0,0,0⟩,⟨0x39000000,0xff000000,0xcccccccc,0x33000000,0x33cccccc,0,0,0⟩,⟨0x1001001,0xf000,0x55555555,0xa000,0x5555a555,0,0,0⟩,⟨0x8008008,0xf00000f,0x22222222,0xd00000d,0x2d22222d,0,0,0⟩,⟨0x10010010,0xf00f00f0,0,0xf00f00f0,0xf00f00f0,0,0,0⟩,⟨0x20020020,0xf00f00,0x88888888,0x700700,0x88788788,0,0,0⟩]
abbrev fn_17 (k : ℕ) (s : St) : Bool := !noptF 956534841 402853944 553680897 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_17 : List St := (inpw_17.sublists.filter (okRoot 0xffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_17 : checkNode 956534841 402853944 553680897 0xffffffff 0 0 6 [] inpw_17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_17 : (rs_17).all (fn_17 6) = true := by decide +kernel
lemma sub_17 : SubRefute 956534841 6 :=
  prove_submat chk_17 ball_nil ok_17
def inpw_18 : List W := [⟨0x39,0x3ffff,0x41041041041041,0x3efbe,0x4104104107efbe,0x40,0,0x40⟩,⟨0x39000,0xffffc0000,0x82082082082082,0xf7df40000,0x82082f7df42082,1,0,1⟩,⟨0x39000000,0xfff000000000,0x30c30c30c30c30c,0xcf3000000000,0x30ccf330c30c30c,0,0,0⟩,⟨0xe40000000,0xfff000000000000,0xc30c30c30c30c30,0x3cf000000000000,0x3cfc30c30c30c30,0x1000,0,0x1000⟩,⟨0x41001001,0x3f000000fc0000,0x145145145145145,0x3a000000e80000,0x17a145145e85145,0,0,0⟩,⟨0x208008008,0x3f00000003f,0x492492492492492,0x2d00000002d,0x4924ad4924924ad,0,0,0⟩,⟨0x410010010,0xfc0fc003f000fc0,0,0xfc0fc003f000fc0,0xfc0fc003f000fc0,0x40000,0,0x40000⟩,⟨0x820020020,0xfc003f000,0xa28a28a28a28a28,0x5c0017000,0xa28a285e8a17a28,0,0,0⟩]
abbrev fn_18 (k : ℕ) (s : St) : Bool := !noptF 62159818809 18656464952 43503353857 0xfffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_18 : List St := (inpw_18.sublists.filter (okRoot 0xfffffffffffffff 0x820820 0x821861 8)).map (fun l => ⟨0, Nat.sub 0x821861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_18 : checkNode 62159818809 18656464952 43503353857 0xfffffffffffffff 0x820820 0x821861 8 [(62159585337,7),(62159818752,7),(956534841,7),(44711448617,8)] inpw_18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_18 : (rs_18).all (fn_18 8) = true := by decide +kernel
lemma sub_18 : SubRefute 62159818809 8 :=
  prove_submat chk_18 (ball_cons sub_15 (ball_cons sub_16 (ball_cons sub_17 (ball_cons sub_13 ball_nil)))) ok_18
def inpw_19 : List W := [⟨0x3d,0xfffffffffff,0x801002004008010020040080100200400801,0xffdffbff7fe,0x8010020040080100200400801ffdffbff7fe,0x41,0,0x41⟩,⟨0xf40,0x3fffff00000000000,0x700e01c0380700e01c0380700e01c0380700e,0x3f8ff100000000000,0x700e01c0380700e01c03bf8ff101c0380700e,0x40000,0,0x40000⟩,⟨0x3d000,0x3ffffffffffc0000000000000000,0x8010020040080100200400801002004008010,0x3f7feffdffbc0000000000000000,0x8010020043f7feffdffbc0801002004008010,0,0,0⟩,⟨0x3d000000,0xfffffc000000000000000000000000000,0x700e01c0380700e01c0380700e01c0380700e0,0xe3fc7c000000000000000000000000000,0x700e0e3fc7c700e01c0380700e01c0380700e0,0,0,0⟩,⟨0xf40000000,0x3fffff000000000000000000000000000000000,0x380700e01c0380700e01c0380700e01c0380700,0x7f8ff000000000000000000000000000000000,0x7f8ffe01c0380700e01c0380700e01c0380700,0x41,0,0x41⟩,⟨0x41001041,0x7ff00000000000001ffc0000000000000000,0x1182304608c1182304608c1182304608c11823,0x7dc00000000000001f700000000000000000,0x11fdc04608c11823047f701182304608c11823,0x40,0,0x40⟩,⟨0x104004104,0xffe000007ff000000007ff,0xa0140280500a0140280500a0140280500a0140,0xd7e000006bf000000006bf,0xa0140280500a0140d7e500a06bf280500a06bf,0x40000,0,0x40000⟩,⟨0x208008208,0x1ffc0000000000000000000003ff800,0x10a2144288510a2144288510a2144288510a214,0x17ac0000000000000000000002f5800,0x10a2144297ad0a2144288510a214428852f5a14,0,0,0⟩,⟨0x410010410,0x3ff800ffe000007ff000003ff800001ffc00000,0,0x3ff800ffe000007ff000003ff800001ffc00000,0x3ff800ffe000007ff000003ff800001ffc00000,0x1000,0,0x1000⟩,⟨0x820020820,0x3ff80000000000000ffe00000000,0x244488911222444889112224448891122244488,0x1bb800000000000006ee00000000,0x244488911221bbc88911222444886ef22244488,1,0,1⟩]
abbrev fn_19 (k : ℕ) (s : St) : Bool := !noptF 66521915261 18656482620 47865432641 0x3ffffffffffffffffffffffffffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_19 : List St := (inpw_19.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 0x820820 0x8608e3 10)).map (fun l => ⟨0, Nat.sub 0x8608e3 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_19 : checkNode 66521915261 18656482620 47865432641 0x3ffffffffffffffffffffffffffffffffffffff 0x820820 0x8608e3 10 [(486659904,7),(1006882560,7),(49073544045,10),(62159818809,9)] inpw_19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_19 : (rs_19).all (fn_19 10) = true := by decide +kernel
lemma sub_19 : SubRefute 66521915261 10 :=
  prove_submat chk_19 (ball_cons sub_0 (ball_cons sub_1 (ball_cons sub_14 (ball_cons sub_18 ball_nil)))) ok_19
def inpw_20 : List W := [⟨0x33,0x3fff,0x3060c183060c183,0x3e7c,0x3060c183060fe7c,0,0,0⟩,⟨0x33000,0x7ffffc000,0x408102040810204,0x7bf7ec000,0x4081027bf7ec204,0,0,0⟩,⟨0xcc0000,0x1fff800000000,0x183060c183060c18,0x19f3800000000,0x18319f3983060c18,0,0,0⟩,⟨0xcc0000000,0x7ffe000000000000,0x60c183060c183060,0x1f3e000000000000,0x1f3f83060c183060,0,0,0⟩,⟨0x40041001,0xfe0000001fc000,0x912244891224489,0xec0000001d8000,0x9ec2448913d8489,0,0,0⟩,⟨0x80082002,0x3f800000000,0x264c993264c99326,0x2c800000000,0x264c9aca64c99326,0,0,0⟩,⟨0x400410010,0x7f01fc000fe0007f,0,0x7f01fc000fe0007f,0x7f01fc000fe0007f,0,0,0⟩,⟨0x800820020,0x7f0003f80,0x50a142850a142850,0x2f0001780,0x50a14282fa1417d0,0,0,0⟩]
abbrev fn_20 (k : ℕ) (s : St) : Bool := !noptF 54774411315 18258530352 36515880963 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_20 : List St := (inpw_20.sublists.filter (okRoot 0x7fffffffffffffff 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_20 : checkNode 54774411315 18258530352 36515880963 0x7fffffffffffffff 0 0 7 [] inpw_20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_20 : (rs_20).all (fn_20 7) = true := by decide +kernel
lemma sub_20 : SubRefute 54774411315 7 :=
  prove_submat chk_20 ball_nil ok_20
def inpw_21 : List W := [⟨0x26,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,⟨0x980,0xfffc000,0x20408102,0xfbf4000,0x2fbf4102,0,0,0⟩,⟨0x980000,0x7f0000000,0xc183060c,0x730000000,0x73183060c,0,0,0⟩,⟨0x980000000,0,0x70e1c3870,0,0x70e1c3870,0,0,0⟩,⟨0x80080082,0x7f01fc000,0x112244891,0x6e01b8000,0x6e23b8891,0,0,0⟩,⟨0x100100104,0xfe0007f,0x244891224,0xb60005b,0x24b69125b,0,0,0⟩,⟨0x800800820,0x3f80,0x4a952a54a,0x1a80,0x4a9529aca,0,0,0⟩]
abbrev fn_21 (k : ℕ) (s : St) : Bool := !noptF 40812153254 524708 40811628546 0x7ffffffff 0 k s.ls s.pz s.ws
abbrev rs_21 : List St := (inpw_21.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_21 : checkNode 40812153254 524708 40811628546 0x7ffffffff 0 0 6 [] inpw_21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_21 : (rs_21).all (fn_21 6) = true := by decide +kernel
lemma sub_21 : SubRefute 40812153254 6 :=
  prove_submat chk_21 ball_nil ok_21
def inpw_22 : List W := [⟨0x36,0x1fffff,0x102040810204081,0x1fbf7e,0x1020408103fbf7e,0,0,0⟩,⟨0xd80,0x3ffffe00000,0x204081020408102,0x3efdfa00000,0x2040befdfa08102,0,0,0⟩,⟨0xd80000,0xfffc0000000000,0xc183060c183060c,0xe7cc0000000000,0xce7cc60c183060c,0,0,0⟩,⟨0xd80000000,0x7f00000000000000,0x70e1c3870e1c3870,0xf00000000000000,0xfe1c3870e1c3870,0,0,0⟩,⟨0x80080082,0x1fc000fe00000,0x1122448912244891,0x1b8000dc00000,0x1123b8891dc44891,0,0,0⟩,⟨0x100100104,0x7f000007f,0x2448912244891224,0x5b000005b,0x24489125b489125b,0,0,0⟩,⟨0x400400410,0x7ffe03f800003f80,0,0x7ffe03f800003f80,0x7ffe03f800003f80,1,0,1⟩,⟨0x800800820,0x1fc000,0x4a952a54a952a54a,0xd4000,0x4a952a54a94d654a,0,0,0⟩]
abbrev fn_22 (k : ℕ) (s : St) : Bool := !noptF 57996217782 17184589236 40811628546 0x7fffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs_22 : List St := (inpw_22.sublists.filter (okRoot 0x7fffffffffffffff 0x20 0x20 7)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_22 : checkNode 57996217782 17184589236 40811628546 0x7fffffffffffffff 0x20 0x20 7 [(40812153254,7)] inpw_22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_22 : (rs_22).all (fn_22 7) = true := by decide +kernel
lemma sub_22 : SubRefute 57996217782 7 :=
  prove_submat chk_22 (ball_cons sub_21 ball_nil) ok_22
def inpw_23 : List W := [⟨0x35,0x7fff,0x4210842108421,0x7bde,0x421084210fbde,0,0,0⟩,⟨0xd40,0x1ff8000,0x18c6318c6318c6,0x19c8000,0x18c6318d9c98c6,0,0,0⟩,⟨0x35000,0x1ffffe000000,0,0x1ffffe000000,0x1ffffe000000,1,0,1⟩,⟨0xd40000000,0x7fe00000000000,0x6318c6318c6318,0x1ce00000000000,0x1cf8c6318c6318,0,0,0⟩,⟨0x40001041,0x3e0003e000000,0xc6318c6318c63,0x3800038000000,0xf8318f8318c63,0,0,0⟩,⟨0x100004104,0x7c00f801f,0x21084210842108,0x5c00b8017,0x210845d08ba117,0,0,0⟩,⟨0x400010410,0x7c00f801f003e0,0,0x7c00f801f003e0,0x7c00f801f003e0,1,0,1⟩,⟨0x800020820,0x1f0000007c00,0x5294a5294a5294,0xb0000002c00,0x528ba5294a2e94,0,0,0⟩]
abbrev fn_23 (k : ℕ) (s : St) : Bool := !noptF 56908537205 18253829428 38654707777 0x7fffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs_23 : List St := (inpw_23.sublists.filter (okRoot 0x7fffffffffffff 0x20 0x21 7)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_23 : checkNode 56908537205 18253829428 38654707777 0x7fffffffffffff 0x20 0x21 7 [(39728449893,6)] inpw_23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_23 : (rs_23).all (fn_23 7) = true := by decide +kernel
lemma sub_23 : SubRefute 56908537205 7 :=
  prove_submat chk_23 (ball_cons sub_9 ball_nil) ok_23
def inpw_24 : List W := [⟨0x1c0,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨0x7000,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨0x1c0000,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨0x41040,0xf00,0x55555,0xa00,0x55a55,0,0,0⟩,⟨0x82080,0xf000f,0x22222,0xd000d,0xd222d,0,0,0⟩,⟨0x104100,0xf0f0,0x88888,0x7070,0x87878,0,0,0⟩]
abbrev fn_24 (k : ℕ) (s : St) : Bool := !noptF 1864128 545152 1318976 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_24 : List St := (inpw_24.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_24 : checkNode 1864128 545152 1318976 0xfffff 0 0 5 [] inpw_24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_24 : (rs_24).all (fn_24 5) = true := by decide +kernel
lemma sub_24 : SubRefute 1864128 5 :=
  prove_submat chk_24 ball_nil ok_24
def inpw_25 : List W := [⟨0x26,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨0x980,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨0x980000,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨0x80082,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩,⟨0x100104,0xf00f,0x44444,0xb00b,0x4b44b,0,0,0⟩,⟨0x800820,0xf0,0xaaaaa,0x50,0xaaa5a,0,0,0⟩]
abbrev fn_25 (k : ℕ) (s : St) : Bool := !noptF 9963942 524708 9439234 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_25 : List St := (inpw_25.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_25 : checkNode 9963942 524708 9439234 0xfffff 0 0 5 [] inpw_25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_25 : (rs_25).all (fn_25 5) = true := by decide +kernel
lemma sub_25 : SubRefute 9963942 5 :=
  prove_submat chk_25 ball_nil ok_25
def inpw_26 : List W := [⟨0x980,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨0x26000,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨0x980000,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨0x82080,0xf000f,0x22222,0xd000d,0xd222d,0,0,0⟩,⟨0x104100,0xff0,0x44444,0xbb0,0x44bb4,0,0,0⟩,⟨0x820800,0xf000,0x99999,0x6000,0x96999,0,0,0⟩]
abbrev fn_26 (k : ℕ) (s : St) : Bool := !noptF 10119552 672128 9447424 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_26 : List St := (inpw_26.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_26 : checkNode 10119552 672128 9447424 0xfffff 0 0 5 [] inpw_26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_26 : (rs_26).all (fn_26 5) = true := by decide +kernel
lemma sub_26 : SubRefute 10119552 5 :=
  prove_submat chk_26 ball_nil ok_26
def inpw_27 : List W := [⟨0x23,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨0x8c0,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨0x23000,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨0x1041,0x7c00,0x294a5,0x6800,0x2e8a5,0,0,0⟩,⟨0x2082,0x3e0,0x94a52,0x1a0,0x949b2,0,0,0⟩,⟨0x20820,0xf801f,0x42108,0xb8017,0xba117,0,0,0⟩]
abbrev fn_27 (k : ℕ) (s : St) : Bool := !noptF 145635 135328 10307 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_27 : List St := (inpw_27.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_27 : checkNode 145635 135328 10307 0xfffff 0 0 5 [] inpw_27 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_27 : (rs_27).all (fn_27 5) = true := by decide +kernel
lemma sub_27 : SubRefute 145635 5 :=
  prove_submat chk_27 ball_nil ok_27
def inpw_28 : List W := [⟨7,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨0x7000,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨0x1c0000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨0x41001,0x3e0,0x4a529,0x2c0,0x4a6c9,0,0,0⟩,⟨0x82002,0xf8000,0x318c6,0xc8000,0xc98c6,0,0,0⟩,⟨0x104004,0x7c1f,0x84210,0x3c0f,0x83e0f,0,0,0⟩]
abbrev fn_28 (k : ℕ) (s : St) : Bool := !noptF 1863687 544772 1318915 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_28 : List St := (inpw_28.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_28 : checkNode 1863687 544772 1318915 0xfffff 0 0 5 [] inpw_28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_28 : (rs_28).all (fn_28 5) = true := by decide +kernel
lemma sub_28 : SubRefute 1863687 5 :=
  prove_submat chk_28 ball_nil ok_28
def inpw_29 : List W := [⟨0x23,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨0x23000,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨0x8c0000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨0x41001,0x3e0,0x4a529,0x2c0,0x4a6c9,0,0,0⟩,⟨0x82002,0xf8000,0x318c6,0xc8000,0xc98c6,0,0,0⟩,⟨0x820020,0x7c1f,0x84210,0x3c0f,0x83e0f,0,0,0⟩]
abbrev fn_29 (k : ℕ) (s : St) : Bool := !noptF 9318435 659488 8658947 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_29 : List St := (inpw_29.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_29 : checkNode 9318435 659488 8658947 0xfffff 0 0 5 [] inpw_29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29 : (rs_29).all (fn_29 5) = true := by decide +kernel
lemma sub_29 : SubRefute 9318435 5 :=
  prove_submat chk_29 ball_nil ok_29
def inpw_30 : List W := [⟨0x27,0xffff,0x303030303030303,0xfcfc,0x30303030303fcfc,0x1001,0,0x1001⟩,⟨0x9c0,0xffff0000,0xc0c0c0c0c0c0c0c,0xf3f30000,0xc0c0c0cf3f30c0c,0x41000000,0,0x41000000⟩,⟨0x27000,0xffffff00000000,0x1010101010101010,0xefefef00000000,0x10efefef10101010,0x40,0,0x40⟩,⟨0x9c0000,0xff00000000000000,0xe0e0e0e0e0e0e0e0,0x1f00000000000000,0x1fe0e0e0e0e0e0e0,0x40000,0,0x40000⟩,⟨0x41041,0xff00000000,0x2525252525252525,0xda00000000,0x252525da25252525,0x1040,0,0x1040⟩,⟨0x82082,0xff00000000ff0000,0x1212121212121212,0xed00000000ed0000,0xed12121212ed1212,0,0,0⟩,⟨0x104104,0xff00ff0000ff,0x4040404040404040,0xbf00bf0000bf,0x4040bf40bf4040bf,0x40040000,0,0x40040000⟩,⟨0x820820,0xff00000000ff00,0x8888888888888888,0x77000000007700,0x8877888888887788,0x1000001,0,0x1000001⟩]
abbrev fn_30 (k : ℕ) (s : St) : Bool := !noptF 10385895 676260 9709635 0xffffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs_30 : List St := (inpw_30.sublists.filter (okRoot 0xffffffffffffffff 0x820820820 0x8a28a28a2 8)).map (fun l => ⟨0, Nat.sub 0x8a28a28a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_30 : checkNode 10385895 676260 9709635 0xffffffffffffffff 0x820820820 0x8a28a28a2 8 [(1864128,6),(9963942,6),(10119552,6),(145635,6),(1863687,6),(9318435,6)] inpw_30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_30 : (rs_30).all (fn_30 8) = true := by decide +kernel
lemma sub_30 : SubRefute 10385895 8 :=
  prove_submat chk_30 (ball_cons sub_24 (ball_cons sub_25 (ball_cons sub_26 (ball_cons sub_27 (ball_cons sub_28 (ball_cons sub_29 ball_nil)))))) ok_30
def inpw_31 : List W := [⟨0x5c0,0x7fff,0x42108421,0x7bde,0x4210fbde,0,0,0⟩,⟨0x5c0000,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0,0,0⟩,⟨0x5c0000000,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨0x40040040,0x3e000000,0xc6318c63,0x38000000,0xf8318c63,0,0,0⟩,⟨0x80080080,0xf801f,0x210842108,0xb8017,0x2108ba117,0,0,0⟩,⟨0x100100100,0x3e0,0x5294a5294,0x160,0x5294a5174,0,0,0⟩,⟨0x400400400,0x7c1f07c00,0,0x7c1f07c00,0x7c1f07c00,0,0,0⟩]
abbrev fn_31 (k : ℕ) (s : St) : Bool := !noptF 24702092736 18258331008 6443761728 0x7ffffffff 0 k s.ls s.pz s.ws
abbrev rs_31 : List St := (inpw_31.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_31 : checkNode 24702092736 18258331008 6443761728 0x7ffffffff 0 0 6 [] inpw_31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_31 : (rs_31).all (fn_31 6) = true := by decide +kernel
lemma sub_31 : SubRefute 24702092736 6 :=
  prove_submat chk_31 ball_nil ok_31
def inpw_32 : List W := [⟨0x17000,0x7fff,0x42108421,0x7bde,0x4210fbde,0,0,0⟩,⟨0x5c0000,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0,0,0⟩,⟨0x5c0000000,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨0x40041000,0x3e00001f,0x84210842,0x3a00001d,0xba21085d,0,0,0⟩,⟨0x80082000,0xf8000,0x25294a529,0xb0000,0x2529b2529,0,0,0⟩,⟨0x100104000,0x3e0,0x5294a5294,0x160,0x5294a5174,0,0,0⟩,⟨0x400410000,0x7c1f07c00,0,0x7c1f07c00,0x7c1f07c00,0,0,0⟩]
abbrev fn_32 (k : ℕ) (s : St) : Bool := !noptF 24702185472 18258415616 6443769856 0x7ffffffff 0 k s.ls s.pz s.ws
abbrev rs_32 : List St := (inpw_32.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_32 : checkNode 24702185472 18258415616 6443769856 0x7ffffffff 0 0 6 [] inpw_32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_32 : (rs_32).all (fn_32 6) = true := by decide +kernel
lemma sub_32 : SubRefute 24702185472 6 :=
  prove_submat chk_32 ball_nil ok_32
def inpw_33 : List W := [⟨0x5c0,0xfff,0x11111111,0xeee,0x11111eee,0,0,0⟩,⟨0x17000,0xfff000,0x22222222,0xddd000,0x22ddd222,0,0,0⟩,⟨0x5c0000,0xff000000,0xcccccccc,0x33000000,0x33cccccc,0,0,0⟩,⟨0x41040,0xf000,0x55555555,0xa000,0x5555a555,0,0,0⟩,⟨0x82080,0xf00000f,0x22222222,0xd00000d,0x2d22222d,0,0,0⟩,⟨0x104100,0xf00f0,0x88888888,0x70070,0x88878878,0,0,0⟩,⟨0x410400,0xf0f00f00,0,0xf0f00f00,0xf0f00f00,0,0,0⟩]
abbrev fn_33 (k : ℕ) (s : St) : Bool := !noptF 6124992 4806016 1318976 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_33 : List St := (inpw_33.sublists.filter (okRoot 0xffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_33 : checkNode 6124992 4806016 1318976 0xffffffff 0 0 6 [] inpw_33 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_33 : (rs_33).all (fn_33 6) = true := by decide +kernel
lemma sub_33 : SubRefute 6124992 6 :=
  prove_submat chk_33 ball_nil ok_33
def inpw_34 : List W := [⟨0x1c0,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨0x7000,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨0x1c0000000,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨0x40001040,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩,⟨0x80002080,15,0x66666,9,0x66669,0,0,0⟩,⟨0x100004100,0xf0f0,0x88888,0x7070,0x87878,0,0,0⟩]
abbrev fn_34 (k : ℕ) (s : St) : Bool := !noptF 7516221888 1073762688 6442459200 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_34 : List St := (inpw_34.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_34 : checkNode 7516221888 1073762688 6442459200 0xfffff 0 0 5 [] inpw_34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_34 : (rs_34).all (fn_34 5) = true := by decide +kernel
lemma sub_34 : SubRefute 7516221888 5 :=
  prove_submat chk_34 ball_nil ok_34
def inpw_35 : List W := [⟨0x1c0,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨0x1c0000,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨0x1c0000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨0x40040040,0xf8000,0x18c63,0xe0000,0xe0c63,0,0,0⟩,⟨0x80080080,0x7c1f,0x42108,0x5c17,0x45d17,0,0,0⟩,⟨0x100100100,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_35 (k : ℕ) (s : St) : Bool := !noptF 7518028224 1074266496 6443761728 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_35 : List St := (inpw_35.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_35 : checkNode 7518028224 1074266496 6443761728 0xfffff 0 0 5 [] inpw_35 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_35 : (rs_35).all (fn_35 5) = true := by decide +kernel
lemma sub_35 : SubRefute 7518028224 5 :=
  prove_submat chk_35 ball_nil ok_35
def inpw_36 : List W := [⟨0x1c0,0xfff,0x41041041,0xfbe,0x41041fbe,0,0,0⟩,⟨0x7000,0xfff000,0x82082082,0xf7d000,0x82f7d082,0x1000,0,0x1000⟩,⟨0x1c0000,0x3f000000,0x30c30c30c,0x33000000,0x33330c30c,0x40,0,0x40⟩,⟨0x1c0000000,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,1,0,1⟩,⟨0x40041040,0xfc003f000,0x145145145,0xe8003a000,0xe8517a145,0,0,0⟩,⟨0x80082080,0x3f00003f,0x492492492,0x2d00002d,0x4ad4924ad,0,0,0⟩,⟨0x100104100,0xfc0fc0,0xa28a28a28,0x5c05c0,0xa285e85e8,0,0,0⟩]
abbrev fn_36 (k : ℕ) (s : St) : Bool := !noptF 7518056896 1074286976 6443769920 0xfffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs_36 : List St := (inpw_36.sublists.filter (okRoot 0xfffffffff 0x20820 0x21861 7)).map (fun l => ⟨0, Nat.sub 0x21861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_36 : checkNode 7518056896 1074286976 6443769920 0xfffffffff 0x20820 0x21861 7 [(1864128,6),(7516221888,6),(7518028224,6)] inpw_36 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_36 : (rs_36).all (fn_36 7) = true := by decide +kernel
lemma sub_36 : SubRefute 7518056896 7 :=
  prove_submat chk_36 (ball_cons sub_24 (ball_cons sub_34 (ball_cons sub_35 ball_nil))) ok_36
def inpw_37 : List W := [⟨0x5c0,0x3ffff,0x41041041041041,0x3efbe,0x4104104107efbe,0x40,0,0x40⟩,⟨0x17000,0xffffc0000,0x82082082082082,0xf7df40000,0x82082f7df42082,1,0,1⟩,⟨0x5c0000,0xfff000000000,0x30c30c30c30c30c,0xcf3000000000,0x30ccf330c30c30c,0,0,0⟩,⟨0x5c0000000,0xfff000000000000,0xc30c30c30c30c30,0x3cf000000000000,0x3cfc30c30c30c30,0x1000,0,0x1000⟩,⟨0x40041040,0x3f000000fc0000,0x145145145145145,0x3a000000e80000,0x17a145145e85145,0,0,0⟩,⟨0x80082080,0x3f00000003f,0x492492492492492,0x2d00000002d,0x4924ad4924924ad,0,0,0⟩,⟨0x100104100,0x3f000fc0,0xa28a28a28a28a28,0x170005c0,0xa28a28a17a285e8,0,0,0⟩,⟨0x400410400,0xfc0fc0fc003f000,0,0xfc0fc0fc003f000,0xfc0fc0fc003f000,0x40000,0,0x40000⟩]
abbrev fn_37 (k : ℕ) (s : St) : Bool := !noptF 24702186944 18258417024 6443769920 0xfffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_37 : List St := (inpw_37.sublists.filter (okRoot 0xfffffffffffffff 0x820820 0x821861 8)).map (fun l => ⟨0, Nat.sub 0x821861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_37 : checkNode 24702186944 18258417024 6443769920 0xfffffffffffffff 0x820820 0x821861 8 [(24702092736,7),(24702185472,7),(6124992,7),(7518056896,8)] inpw_37 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_37 : (rs_37).all (fn_37 8) = true := by decide +kernel
lemma sub_37 : SubRefute 24702186944 8 :=
  prove_submat chk_37 (ball_cons sub_31 (ball_cons sub_32 (ball_cons sub_33 (ball_cons sub_36 ball_nil)))) ok_37
def inpw_38 : List W := [⟨0x37,0x1ffffffff,0x180300600c0180300600c0180300600c01803,0x1ff3fe7fc,0x180300600c0180300600c01803007ff3fe7fc,0x1000000,0,0x1000000⟩,⟨0xdc0,0x3fffffffe00000000,0x600c0180300600c0180300600c0180300600c,0x3f9ff3fe600000000,0x600c0180300600c018033f9ff3fe60300600c,1,0,1⟩,⟨0x37000,0x3ffffffffffc0000000000000000,0x8010020040080100200400801002004008010,0x3f7feffdffbc0000000000000000,0x8010020043f7feffdffbc0801002004008010,0x40,0,0x40⟩,⟨0xdc0000,0xfffffc000000000000000000000000000,0x700e01c0380700e01c0380700e01c0380700e0,0xe3fc7c000000000000000000000000000,0x700e0e3fc7c700e01c0380700e01c0380700e0,0x1000,0,0x1000⟩,⟨0xdc0000000,0x3fffff000000000000000000000000000000000,0x380700e01c0380700e01c0380700e01c0380700,0x7f8ff000000000000000000000000000000000,0x7f8ffe01c0380700e01c0380700e01c0380700,0x40000,0,0x40000⟩,⟨0x40041041,0x7ff00000000000001ffc0000000000000000,0x1282504a0941282504a0941282504a09412825,0x7da00000000000001f680000000000000000,0x12fda04a0941282504bf681282504a09412825,0x40,0,0x40⟩,⟨0x80082082,0x1ffc0000000000000000ffe00000000,0x89112224448891122244488911222444889112,0x1bb40000000000000000dda00000000,0x89112225bb48911222444889112dda44889112,0x1000,0,0x1000⟩,⟨0x100104104,0xffe000007ff000000007ff,0x120240480901202404809012024048090120240,0xb7e000005bf000000005bf,0x12024048090120240b7e901205bf480901205bf,1,0,1⟩,⟨0x400410410,0x3ff800ffe000007ff000003ff800000003ff800,0,0x3ff800ffe000007ff000003ff800000003ff800,0x3ff800ffe000007ff000003ff800000003ff800,0x40000,0,0x40000⟩,⟨0x800820820,0x3ff80000000000000001ffc00000,0x244488911222444889112224448891122244488,0x1bb80000000000000000ddc00000,0x244488911221bbc8891122244488910dde44488,0x1000000,0,0x1000000⟩]
abbrev fn_38 (k : ℕ) (s : St) : Bool := !noptF 59070447095 18258548148 40811898947 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs_38 : List St := (inpw_38.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820 0x218628a2 10)).map (fun l => ⟨0, Nat.sub 0x218628a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_38 : checkNode 59070447095 18258548148 40811898947 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820 0x218628a2 10 [(54774411315,8),(57996217782,8),(56908537205,8),(10385895,9),(24702186944,9)] inpw_38 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_38 : (rs_38).all (fn_38 10) = true := by decide +kernel
lemma sub_38 : SubRefute 59070447095 10 :=
  prove_submat chk_38 (ball_cons sub_20 (ball_cons sub_22 (ball_cons sub_23 (ball_cons sub_30 (ball_cons sub_37 ball_nil))))) ok_38
def inpw_39 : List W := [⟨0xf80,0x1fffff,0x60c183060c183,0x1f3e7c,0x60c18307f3e7c,0,0,0⟩,⟨0x3e000,0x3ffffe00000,0x183060c183060c,0x39f3e600000,0x18339f3e63060c,0,0,0⟩,⟨0x3e000000,0xfffc0000000000,0xe1c3870e1c3870,0x1e3c0000000000,0x1e3f870e1c3870,0,0,0⟩,⟨0x2002080,0x7f,0x2850a142850a14,0x6b,0x2850a142850a6b,0,0,0⟩,⟨0x4004100,0xfe03f80,0x40810204081020,0xbe02f80,0x4081020be82fa0,0,0,0⟩,⟨0x8008200,0x1fc0000000000,0x12244891224489,0x1d80000000000,0x13d84891224489,0,0,0⟩,⟨0x10010400,0xfe0007f01fc000,0,0xfe0007f01fc000,0xfe0007f01fc000,0,0,0⟩,⟨0x20020800,0x3f800000000,0x850a142850a142,0x1e800000000,0x8509ec2850a142,0,0,0⟩]
abbrev fn_39 (k : ℕ) (s : St) : Bool := !noptF 1040445312 402867584 637577728 0xffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_39 : List St := (inpw_39.sublists.filter (okRoot 0xffffffffffffff 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_39 : checkNode 1040445312 402867584 637577728 0xffffffffffffff 0 0 7 [] inpw_39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_39 : (rs_39).all (fn_39 7) = true := by decide +kernel
lemma sub_39 : SubRefute 1040445312 7 :=
  prove_submat chk_39 ball_nil ok_39
def inpw_40 : List W := [⟨0x3a,0x1fffff,0x102040810204081,0x1fbf7e,0x1020408103fbf7e,0,0,0⟩,⟨0x3a000,0x7ffe00000,0x60c183060c18306,0x79f200000,0x60c18379f218306,0,0,0⟩,⟨0xe80000,0x1fff800000000,0x183060c183060c18,0x19f3800000000,0x18319f3983060c18,0,0,0⟩,⟨0x3a000000,0x7ffe000000000000,0x60c183060c183060,0x1f3e000000000000,0x1f3f83060c183060,0,0,0⟩,⟨0x2082002,0x3f800000000,0x23468d1a3468d1a3,0x2e000000000,0x23468ee23468d1a3,0,0,0⟩,⟨0x8208008,0xfe00000000007f,0xc183060c183060c,0xe6000000000073,0xce63060c1830673,0,0,0⟩,⟨0x10410010,0x7f01fc000fe03f80,0,0x7f01fc000fe03f80,0x7f01fc000fe03f80,0,0,0⟩,⟨0x20820020,0x7f01fc000,0x50a142850a142850,0x2f00bc000,0x50a14282fa0be850,0,0,0⟩]
abbrev fn_40 (k : ℕ) (s : St) : Bool := !noptF 988520506 407568440 580952066 0x7fffffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_40 : List St := (inpw_40.sublists.filter (okRoot 0x7fffffffffffffff 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_40 : checkNode 988520506 407568440 580952066 0x7fffffffffffffff 0 0 7 [] inpw_40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_40 : (rs_40).all (fn_40 7) = true := by decide +kernel
lemma sub_40 : SubRefute 988520506 7 :=
  prove_submat chk_40 ball_nil ok_40
def inpw_41 : List W := [⟨0x26,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨0x26000,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨0x980000,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨0x82002,0xf0000,0x33333,0xc0000,0xc3333,0,0,0⟩,⟨0x104004,0xf0f,0x44444,0xb0b,0x44b4b,0,0,0⟩,⟨0x820020,0xf0f0,0x88888,0x7070,0x87878,0,0,0⟩]
abbrev fn_41 (k : ℕ) (s : St) : Bool := !noptF 10117158 671780 9445378 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_41 : List St := (inpw_41.sublists.filter (okRoot 0xfffff 0 0 3)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_41 : checkNode 10117158 671780 9445378 0xfffff 0 0 3 [] inpw_41 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_41 : (rs_41).all (fn_41 3) = true := by decide +kernel
lemma sub_41 : SubRefute 10117158 3 :=
  prove_submat chk_41 ball_nil ok_41
def inpw_42 : List W := [⟨0x26,0x3f,0x9249,0x36,0x9276,0,0,0⟩,⟨0x980,0xfc0,0x12492,0xb40,0x12b52,0,0,0⟩,⟨0x26000,0x3f000,0x24924,0x1b000,0x1b924,0,0,0⟩,⟨0x2082,0x1c0,0x2db6d,0x80,0x2daad,0,0,0⟩,⟨0x4104,0x7e07,0,0x7e07,0x7e07,0,0,0⟩,⟨0x20820,0x38038,0x12492,0x28028,0x2a4aa,0,0,0⟩]
abbrev fn_42 (k : ℕ) (s : St) : Bool := !noptF 158118 147876 10242 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_42 : List St := (inpw_42.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_42 : checkNode 158118 147876 10242 0x3ffff 0 0 4 [] inpw_42 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_42 : (rs_42).all (fn_42 4) = true := by decide +kernel
lemma sub_42 : SubRefute 158118 4 :=
  prove_submat chk_42 ball_nil ok_42
def inpw_43 : List W := [⟨0x32,0x3f,0x9249,0x36,0x9276,0,0,0⟩,⟨0xc80,0xfc0,0x12492,0xb40,0x12b52,0,0,0⟩,⟨0x32000,0x3f000,0x24924,0x1b000,0x1b924,0,0,0⟩,⟨0x2082,0x1c0,0x2db6d,0x80,0x2daad,0,0,0⟩,⟨0x10410,0x7e07,0,0x7e07,0x7e07,0,0,0⟩,⟨0x20820,0x38038,0x12492,0x28028,0x2a4aa,0,0,0⟩]
abbrev fn_43 (k : ℕ) (s : St) : Bool := !noptF 208050 197808 10242 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_43 : List St := (inpw_43.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_43 : checkNode 208050 197808 10242 0x3ffff 0 0 4 [] inpw_43 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_43 : (rs_43).all (fn_43 4) = true := by decide +kernel
lemma sub_43 : SubRefute 208050 4 :=
  prove_submat chk_43 ball_nil ok_43
def inpw_44 : List W := [⟨0x36,0xfff,0x11111111,0xeee,0x11111eee,0,0,0⟩,⟨0xd80,0xfff000,0x22222222,0xddd000,0x22ddd222,0,0,0⟩,⟨0xd80000,0xff000000,0xcccccccc,0x33000000,0x33cccccc,0,0,0⟩,⟨0x80082,0xf00f000,0x11111111,0xe00e000,0x1e11e111,0,0,0⟩,⟨0x100104,0xf000f,0x44444444,0xb000b,0x444b444b,0,0,0⟩,⟨0x400410,0xf0f000f0,0,0xf0f000f0,0xf0f000f0,0,0,0⟩,⟨0x800820,0xf00,0xaaaaaaaa,0x500,0xaaaaa5aa,0,0,0⟩]
abbrev fn_44 (k : ℕ) (s : St) : Bool := !noptF 14159286 4720052 9439234 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_44 : List St := (inpw_44.sublists.filter (okRoot 0xffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_44 : checkNode 14159286 4720052 9439234 0xffffffff 0 0 6 [] inpw_44 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_44 : (rs_44).all (fn_44 6) = true := by decide +kernel
lemma sub_44 : SubRefute 14159286 6 :=
  prove_submat chk_44 ball_nil ok_44
def inpw_45 : List W := [⟨0x36,0x7fff,0x4210842108421,0x7bde,0x421084210fbde,0,0,0⟩,⟨0xd80,0x3fff8000,0x8421084210842,0x3bde8000,0x84210bbde8842,1,0,1⟩,⟨0x36000,0x1fffc0000000,0x10842108421084,0x1bdec0000000,0x109bdec8421084,0x40000,0,0x40000⟩,⟨0xd80000,0x7fe00000000000,0x6318c6318c6318,0x1ce00000000000,0x1cf8c6318c6318,0x1040,0,0x1040⟩,⟨0x82082,0x3e000000f8000,0x14a5294a5294a5,0x34000000d0000,0x1745294a5d14a5,0,0,0⟩,⟨0x104104,0x7c1f0001f,0x21084210842108,0x5c1700017,0x210845d1742117,0x1000,0,0x1000⟩,⟨0x410410,0x7c00f83e0003e0,0,0x7c00f83e0003e0,0x7c00f83e0003e0,0x41,0,0x41⟩,⟨0x820820,0x1f0000007c00,0x4a5294a5294a52,0xd0000003400,0x4a4d94a5293652,0,0,0⟩]
abbrev fn_45 (k : ℕ) (s : St) : Bool := !noptF 14380470 4933044 9447426 0x7fffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_45 : List St := (inpw_45.sublists.filter (okRoot 0x7fffffffffffff 0x820820 0x8228a3 7)).map (fun l => ⟨0, Nat.sub 0x8228a3 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_45 : checkNode 14380470 4933044 9447426 0x7fffffffffffff 0x820820 0x8228a3 7 [(10117158,4),(158118,5),(208050,5),(14159286,7)] inpw_45 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_45 : (rs_45).all (fn_45 7) = true := by decide +kernel
lemma sub_45 : SubRefute 14380470 7 :=
  prove_submat chk_45 (ball_cons sub_41 (ball_cons sub_42 (ball_cons sub_43 (ball_cons sub_44 ball_nil)))) ok_45
def inpw_46 : List W := [⟨0x26,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,⟨0x980,0xfffc000,0x20408102,0xfbf4000,0x2fbf4102,0,0,0⟩,⟨0x980000,0x7f0000000,0xc183060c,0x730000000,0x73183060c,0,0,0⟩,⟨0x26000000,0,0x70e1c3870,0,0x70e1c3870,0,0,0⟩,⟨0x2080082,0x7f01fc000,0x112244891,0x6e01b8000,0x6e23b8891,0,0,0⟩,⟨0x4100104,0xfe0007f,0x244891224,0xb60005b,0x24b69125b,0,0,0⟩,⟨0x20800820,0x3f80,0x4a952a54a,0x1a80,0x4a9529aca,0,0,0⟩]
abbrev fn_46 (k : ℕ) (s : St) : Bool := !noptF 647498150 524708 646973442 0x7ffffffff 0 k s.ls s.pz s.ws
abbrev rs_46 : List St := (inpw_46.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_46 : checkNode 647498150 524708 646973442 0x7ffffffff 0 0 6 [] inpw_46 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_46 : (rs_46).all (fn_46 6) = true := by decide +kernel
lemma sub_46 : SubRefute 647498150 6 :=
  prove_submat chk_46 ball_nil ok_46
def inpw_47 : List W := [⟨0x36,0x1fffff,0x102040810204081,0x1fbf7e,0x1020408103fbf7e,0,0,0⟩,⟨0xd80,0x3ffffe00000,0x204081020408102,0x3efdfa00000,0x2040befdfa08102,0,0,0⟩,⟨0xd80000,0xfffc0000000000,0xc183060c183060c,0xe7cc0000000000,0xce7cc60c183060c,0,0,0⟩,⟨0x36000000,0x7f00000000000000,0x70e1c3870e1c3870,0xf00000000000000,0xfe1c3870e1c3870,0,0,0⟩,⟨0x2080082,0x1fc000fe00000,0x1122448912244891,0x1b8000dc00000,0x1123b8891dc44891,0,0,0⟩,⟨0x4100104,0x7f000007f,0x2448912244891224,0x5b000005b,0x24489125b489125b,0,0,0⟩,⟨0x10400410,0x7ffe03f800003f80,0,0x7ffe03f800003f80,0x7ffe03f800003f80,1,0,1⟩,⟨0x20800820,0x1fc000,0x4a952a54a952a54a,0xd4000,0x4a952a54a94d654a,0,0,0⟩]
abbrev fn_47 (k : ℕ) (s : St) : Bool := !noptF 920128950 273155508 646973442 0x7fffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs_47 : List St := (inpw_47.sublists.filter (okRoot 0x7fffffffffffffff 0x20 0x20 7)).map (fun l => ⟨0, Nat.sub 0x20 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_47 : checkNode 920128950 273155508 646973442 0x7fffffffffffffff 0x20 0x20 7 [(647498150,7)] inpw_47 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_47 : (rs_47).all (fn_47 7) = true := by decide +kernel
lemma sub_47 : SubRefute 920128950 7 :=
  prove_submat chk_47 (ball_cons sub_46 ball_nil) ok_47
def inpw_48 : List W := [⟨0x3c,0xfffff,0,0xfffff,0xfffff,1,0,1⟩,⟨0xf00,0x3ff00000,0xc6318c6318c63,0x39c00000,0xc6318f9c18c63,0,0,0⟩,⟨0x3c000,0x1fffc0000000,0x10842108421084,0x1bdec0000000,0x109bdec8421084,0,0,0⟩,⟨0x3c000000,0x7fe00000000000,0x6318c6318c6318,0x1ce00000000000,0x1cf8c6318c6318,0,0,0⟩,⟨0x4004104,0x7c1f0001f,0x21084210842108,0x5c1700017,0x210845d1742117,0,0,0⟩,⟨0x8008208,0x3e000000003e0,0x14a5294a5294a5,0x3400000000340,0x1745294a529745,0,0,0⟩,⟨0x10010410,0x7c00f83e007c00,0,0x7c00f83e007c00,0x7c00f83e007c00,1,0,1⟩,⟨0x20020820,0x1f00000f8000,0x4a5294a5294a52,0xd0000068000,0x4a4d94a526ca52,0,0,0⟩]
abbrev fn_48 (k : ℕ) (s : St) : Bool := !noptF 1006882620 402867516 604015104 0x7fffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs_48 : List St := (inpw_48.sublists.filter (okRoot 0x7fffffffffffff 0x20 0x21 7)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_48 : checkNode 1006882620 402867516 604015104 0x7fffffffffffff 0x20 0x21 7 [(738380544,6)] inpw_48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_48 : (rs_48).all (fn_48 7) = true := by decide +kernel
lemma sub_48 : SubRefute 1006882620 7 :=
  prove_submat chk_48 (ball_cons sub_5 ball_nil) ok_48
def inpw_49 : List W := [⟨14,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨0x380,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨0x380000,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨0x80082,0xf0f00,0x11111,0xe0e00,0xe1e11,0,0,0⟩,⟨0x100104,0xf00f,0x44444,0xb00b,0x4b44b,0,0,0⟩,⟨0x200208,0xf0,0xaaaaa,0x50,0xaaa5a,0,0,0⟩]
abbrev fn_49 (k : ℕ) (s : St) : Bool := !noptF 3670926 524684 3146242 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_49 : List St := (inpw_49.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_49 : checkNode 3670926 524684 3146242 0xfffff 0 0 5 [] inpw_49 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_49 : (rs_49).all (fn_49 5) = true := by decide +kernel
lemma sub_49 : SubRefute 3670926 5 :=
  prove_submat chk_49 ball_nil ok_49
def inpw_50 : List W := [⟨0x2a,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨0xa80,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨0x2a000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨0x2082,0x7c00,0x4a529,0x5800,0x4d929,0,0,0⟩,⟨0x8208,0x1f,0x94a52,13,0x94a4d,0,0,0⟩,⟨0x20820,0xf83e0,0x21084,0xd8360,0xd9364,0,0,0⟩]
abbrev fn_50 (k : ℕ) (s : St) : Bool := !noptF 174762 131240 43522 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_50 : List St := (inpw_50.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_50 : checkNode 174762 131240 43522 0xfffff 0 0 5 [] inpw_50 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_50 : (rs_50).all (fn_50 5) = true := by decide +kernel
lemma sub_50 : SubRefute 174762 5 :=
  prove_submat chk_50 ball_nil ok_50
def inpw_51 : List W := [⟨14,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨0xe000,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨0x380000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨0x82002,0xf8000,0x18c63,0xe0000,0xe0c63,0,0,0⟩,⟨0x104004,0x7c1f,0x42108,0x5c17,0x45d17,0,0,0⟩,⟨0x208008,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_51 (k : ℕ) (s : St) : Bool := !noptF 3727374 540684 3186690 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_51 : List St := (inpw_51.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_51 : checkNode 3727374 540684 3186690 0xfffff 0 0 5 [] inpw_51 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_51 : (rs_51).all (fn_51 5) = true := by decide +kernel
lemma sub_51 : SubRefute 3727374 5 :=
  prove_submat chk_51 ball_nil ok_51
def inpw_52 : List W := [⟨0x2a,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨0x2a000,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨0xa80000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨0x82002,0xf8000,0x18c63,0xe0000,0xe0c63,0,0,0⟩,⟨0x208008,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨0x820020,0x7fe0,0x84210,0x3de0,0x83df0,0,0,0⟩]
abbrev fn_52 (k : ℕ) (s : St) : Bool := !noptF 11182122 655400 10526722 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_52 : List St := (inpw_52.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_52 : checkNode 11182122 655400 10526722 0xfffff 0 0 5 [] inpw_52 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_52 : (rs_52).all (fn_52 5) = true := by decide +kernel
lemma sub_52 : SubRefute 11182122 5 :=
  prove_submat chk_52 ball_nil ok_52
def inpw_53 : List W := [⟨0x2e,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,0x1000,0,0x1000⟩,⟨0xb80,0xffff000000,0x606060606060606,0xf9f9000000,0x60606f9f9060606,0x41000000,0,0x41000000⟩,⟨0x2e000,0xffff0000000000,0x1818181818181818,0xe7e70000000000,0x18e7e71818181818,0x41,0,0x41⟩,⟨0xb80000,0xff00000000000000,0xe0e0e0e0e0e0e0e0,0x1f00000000000000,0x1fe0e0e0e0e0e0e0,0x40000,0,0x40000⟩,⟨0x82082,0xff000000ff000000,0x909090909090909,0xf6000000f6000000,0xf6090909f6090909,0,0,0⟩,⟨0x104104,0xffff000000ff,0x2020202020202020,0xdfdf000000df,0x2020dfdf202020df,0x40040000,0,0x40040000⟩,⟨0x208208,0xff00,0x5252525252525252,0xad00,0x525252525252ad52,0x1040,0,0x1040⟩,⟨0x820820,0xff000000ff0000,0x8484848484848484,0x7b0000007b0000,0x847b8484847b8484,0x1000001,0,0x1000001⟩]
abbrev fn_53 (k : ℕ) (s : St) : Bool := !noptF 12250030 672172 11577858 0xffffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs_53 : List St := (inpw_53.sublists.filter (okRoot 0xffffffffffffffff 0x820820820 0x8a28a28a2 8)).map (fun l => ⟨0, Nat.sub 0x8a28a28a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_53 : checkNode 12250030 672172 11577858 0xffffffffffffffff 0x820820820 0x8a28a28a2 8 [(3670926,6),(9963942,6),(10119552,6),(174762,6),(3727374,6),(11182122,6)] inpw_53 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_53 : (rs_53).all (fn_53 8) = true := by decide +kernel
lemma sub_53 : SubRefute 12250030 8 :=
  prove_submat chk_53 (ball_cons sub_49 (ball_cons sub_25 (ball_cons sub_26 (ball_cons sub_50 (ball_cons sub_51 (ball_cons sub_52 ball_nil)))))) ok_53
def inpw_54 : List W := [⟨0x1e,0x7fff,0x42108421,0x7bde,0x4210fbde,0,0,0⟩,⟨0x780000,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0,0,0⟩,⟨0x1e000000,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨0x2080002,0xf8000,0x25294a529,0xb0000,0x2529b2529,0,0,0⟩,⟨0x4100004,0x1f,0x4a5294a52,13,0x4a5294a4d,0,0,0⟩,⟨0x8200008,0x3e0003e0,0x108421084,0x36000360,0x136421364,0,0,0⟩,⟨0x10400010,0x7c1f07c00,0,0x7c1f07c00,0x7c1f07c00,0,0,0⟩]
abbrev fn_54 (k : ℕ) (s : St) : Bool := !noptF 511180830 407371804 103809026 0x7ffffffff 0 k s.ls s.pz s.ws
abbrev rs_54 : List St := (inpw_54.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_54 : checkNode 511180830 407371804 103809026 0x7ffffffff 0 0 6 [] inpw_54 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_54 : (rs_54).all (fn_54 6) = true := by decide +kernel
lemma sub_54 : SubRefute 511180830 6 :=
  prove_submat chk_54 ball_nil ok_54
def inpw_55 : List W := [⟨0x780,0x7fff,0x42108421,0x7bde,0x4210fbde,0,0,0⟩,⟨0x780000,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0,0,0⟩,⟨0x1e000000,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨0x2080080,0xf801f,0x210842108,0xb8017,0x2108ba117,0,0,0⟩,⟨0x4100100,0x3e0,0x4a5294a52,0x1a0,0x4a52949b2,0,0,0⟩,⟨0x8200200,0x3e000000,0x14a5294a5,0x34000000,0x1745294a5,0,0,0⟩,⟨0x10400400,0x7c1f07c00,0,0x7c1f07c00,0x7c1f07c00,0,0,0⟩]
abbrev fn_55 (k : ℕ) (s : St) : Bool := !noptF 511182720 407373184 103809536 0x7ffffffff 0 k s.ls s.pz s.ws
abbrev rs_55 : List St := (inpw_55.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_55 : checkNode 511182720 407373184 103809536 0x7ffffffff 0 0 6 [] inpw_55 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_55 : (rs_55).all (fn_55 6) = true := by decide +kernel
lemma sub_55 : SubRefute 511182720 6 :=
  prove_submat chk_55 ball_nil ok_55
def inpw_56 : List W := [⟨0x1e,0xfff,0x11111111,0xeee,0x11111eee,0,0,0⟩,⟨0x780,0xfff000,0x22222222,0xddd000,0x22ddd222,0,0,0⟩,⟨0x780000,0xff000000,0xcccccccc,0x33000000,0x33cccccc,0,0,0⟩,⟨0x80082,0xf00f000,0x11111111,0xe00e000,0x1e11e111,0,0,0⟩,⟨0x100104,0xf000f,0x44444444,0xb000b,0x444b444b,0,0,0⟩,⟨0x200208,0xf0,0xaaaaaaaa,0x50,0xaaaaaa5a,0,0,0⟩,⟨0x400410,0xf0f00f00,0,0xf0f00f00,0xf0f00f00,0,0,0⟩]
abbrev fn_56 (k : ℕ) (s : St) : Bool := !noptF 7866270 4720028 3146242 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_56 : List St := (inpw_56.sublists.filter (okRoot 0xffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_56 : checkNode 7866270 4720028 3146242 0xffffffff 0 0 6 [] inpw_56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_56 : (rs_56).all (fn_56 6) = true := by decide +kernel
lemma sub_56 : SubRefute 7866270 6 :=
  prove_submat chk_56 ball_nil ok_56
def inpw_57 : List W := [⟨14,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨0x380,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨0xe000000,0xf0000,0xccccc,0x30000,0x3cccc,0,0,0⟩,⟨0x2000082,0xf00,0x55555,0xa00,0x55a55,0,0,0⟩,⟨0x4000104,0xf00f,0x88888,0x7007,0x87887,0,0,0⟩,⟨0x8000208,0xf00f0,0x22222,0xd00d0,0xd22d2,0,0,0⟩]
abbrev fn_57 (k : ℕ) (s : St) : Bool := !noptF 234881934 134218124 100663810 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_57 : List St := (inpw_57.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_57 : checkNode 234881934 134218124 100663810 0xfffff 0 0 5 [] inpw_57 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_57 : (rs_57).all (fn_57 5) = true := by decide +kernel
lemma sub_57 : SubRefute 234881934 5 :=
  prove_submat chk_57 ball_nil ok_57
def inpw_58 : List W := [⟨14,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨0x380000,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨0xe000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨0x2080002,0x7c00,0x4a529,0x5800,0x4d929,0,0,0⟩,⟨0x4100004,0x1f,0x94a52,13,0x94a4d,0,0,0⟩,⟨0x8200008,0xf83e0,0x21084,0xd8360,0xd9364,0,0,0⟩]
abbrev fn_58 (k : ℕ) (s : St) : Bool := !noptF 238551054 134742028 103809026 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_58 : List St := (inpw_58.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_58 : checkNode 238551054 134742028 103809026 0xfffff 0 0 5 [] inpw_58 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_58 : (rs_58).all (fn_58 5) = true := by decide +kernel
lemma sub_58 : SubRefute 238551054 5 :=
  prove_submat chk_58 ball_nil ok_58
def inpw_59 : List W := [⟨14,0xfff,0x41041041,0xfbe,0x41041fbe,0,0,0⟩,⟨0x380,0xfff000,0x82082082,0xf7d000,0x82f7d082,0x1000,0,0x1000⟩,⟨0x380000,0x3f000000,0x30c30c30c,0x33000000,0x33330c30c,0x40,0,0x40⟩,⟨0xe000000,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,1,0,1⟩,⟨0x2080082,0x3f03f000,0x451451451,0x2e02e000,0x46e46e451,0,0,0⟩,⟨0x4100104,0xfc003f,0x924924924,0x6c001b,0x9246e491b,0,0,0⟩,⟨0x8200208,0xfc0000fc0,0x28a28a28a,0xd40000d40,0xd4a28ad4a,0,0,0⟩]
abbrev fn_59 (k : ℕ) (s : St) : Bool := !noptF 238551950 134742412 103809538 0xfffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs_59 : List St := (inpw_59.sublists.filter (okRoot 0xfffffffff 0x20820 0x21861 7)).map (fun l => ⟨0, Nat.sub 0x21861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_59 : checkNode 238551950 134742412 103809538 0xfffffffff 0x20820 0x21861 7 [(3670926,6),(234881934,6),(238551054,6)] inpw_59 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_59 : (rs_59).all (fn_59 7) = true := by decide +kernel
lemma sub_59 : SubRefute 238551950 7 :=
  prove_submat chk_59 (ball_cons sub_49 (ball_cons sub_57 (ball_cons sub_58 ball_nil))) ok_59
def inpw_60 : List W := [⟨0x1e,0x3ffff,0x41041041041041,0x3efbe,0x4104104107efbe,0x40,0,0x40⟩,⟨0x780,0xffffc0000,0x82082082082082,0xf7df40000,0x82082f7df42082,1,0,1⟩,⟨0x780000,0xfff000000000,0x30c30c30c30c30c,0xcf3000000000,0x30ccf330c30c30c,0,0,0⟩,⟨0x1e000000,0xfff000000000000,0xc30c30c30c30c30,0x3cf000000000000,0x3cfc30c30c30c30,0x1000,0,0x1000⟩,⟨0x2080082,0x3f000fc0000,0x451451451451451,0x2e000b80000,0x45146e451b91451,0,0,0⟩,⟨0x4100104,0x3f00003f,0x924924924924924,0x1b00001b,0x92492491b92491b,0,0,0⟩,⟨0x8200208,0x3f000000000fc0,0x28a28a28a28a28a,0x35000000000d40,0x2b528a28a28ad4a,0,0,0⟩,⟨0x10400410,0xfc0fc0fc003f000,0,0xfc0fc0fc003f000,0xfc0fc0fc003f000,0x40000,0,0x40000⟩]
abbrev fn_60 (k : ℕ) (s : St) : Bool := !noptF 511182750 407373212 103809538 0xfffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_60 : List St := (inpw_60.sublists.filter (okRoot 0xfffffffffffffff 0x820820 0x821861 8)).map (fun l => ⟨0, Nat.sub 0x821861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_60 : checkNode 511182750 407373212 103809538 0xfffffffffffffff 0x820820 0x821861 8 [(511180830,7),(511182720,7),(7866270,7),(238551950,8)] inpw_60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_60 : (rs_60).all (fn_60 8) = true := by decide +kernel
lemma sub_60 : SubRefute 511182750 8 :=
  prove_submat chk_60 (ball_cons sub_54 (ball_cons sub_55 (ball_cons sub_56 (ball_cons sub_59 ball_nil)))) ok_60
def inpw_61 : List W := [⟨0x3e,0xfffffffffff,0x801002004008010020040080100200400801,0xffdffbff7fe,0x8010020040080100200400801ffdffbff7fe,1,0,1⟩,⟨0xf80,0x1ffffffff00000000000,0x300600c0180300600c0180300600c01803006,0x1fe7fcff900000000000,0x300600c0180300600dfe7fcff900c01803006,0x40,0,0x40⟩,⟨0x3e000,0x3fffffffe0000000000000000000,0xc0180300600c0180300600c0180300600c018,0x3f3fe7fce0000000000000000000,0xc018030063f3fe7fce0600c0180300600c018,0x1000040000,0,0x1000040000⟩,⟨0xf80000,0xfffffc000000000000000000000000000,0x700e01c0380700e01c0380700e01c0380700e0,0xe3fc7c000000000000000000000000000,0x700e0e3fc7c700e01c0380700e01c0380700e0,0x1000001,0,0x1000001⟩,⟨0x3e000000,0x3fffff000000000000000000000000000000000,0x380700e01c0380700e01c0380700e01c0380700,0x7f8ff000000000000000000000000000000000,0x7f8ffe01c0380700e01c0380700e01c0380700,0x40001000,0,0x40001000⟩,⟨0x2082082,0x1ffc00000000000007ff00000000000,0x84909212424849092124248490921242484909,0x1bd800000000000006f600000000000,0x84909213bd88490921242484ef621242484909,0x1000000,0,0x1000000⟩,⟨0x4104104,0xffe003ff800000000007ff,0x110220440881102204408811022044088110220,0xbbe002ef800000000005df,0x11022044088110220bbe882efa20440881105df,0x40,0,0x40⟩,⟨0x8208208,0x7ff0000000000000000000000000003ff800,0x290520a4148290520a4148290520a414829052,0x7ad0000000000000000000000000003d6800,0x297ad0a4148290520a4148290520a414bd6852,0x41000,0,0x41000⟩,⟨0x10410410,0x3ff800ffe000007ff001ffc00000001ffc00000,0,0x3ff800ffe000007ff001ffc00000001ffc00000,0x3ff800ffe000007ff001ffc00000001ffc00000,0x40000000,0,0x40000000⟩,⟨0x20820820,0x3ff80000000000000ffe00000000,0x242484909212424849092124248490921242484,0x1bd800000000000006f600000000,0x242484909211bdc84909212424846f721242484,0x1000000000,0,0x1000000000⟩]
abbrev fn_61 (k : ℕ) (s : St) : Bool := !noptF 1056698302 407586236 649112066 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs_61 : List St := (inpw_61.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820 0x218628a28a2 10)).map (fun l => ⟨0, Nat.sub 0x218628a28a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_61 : checkNode 1056698302 407586236 649112066 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820 0x218628a28a2 10 [(1040445312,8),(988520506,8),(14380470,8),(920128950,8),(1006882620,8),(12250030,9),(511182750,9)] inpw_61 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_61 : (rs_61).all (fn_61 10) = true := by decide +kernel
lemma sub_61 : SubRefute 1056698302 10 :=
  prove_submat chk_61 (ball_cons sub_39 (ball_cons sub_40 (ball_cons sub_45 (ball_cons sub_47 (ball_cons sub_48 (ball_cons sub_53 (ball_cons sub_60 ball_nil))))))) ok_61
def inpw_62 : List W := [⟨11,0xff,0x3030303,0xfc,0x30303fc,0,0,0⟩,⟨0x2c0,0xff00,0xc0c0c0c,0xf300,0xc0cf30c,0,0,0⟩,⟨0xb000,0xff0000,0x30303030,0xcf0000,0x30cf3030,0,0,0⟩,⟨0xb000000,0xff000000,0xc0c0c0c0,0x3f000000,0x3fc0c0c0,0,0,0⟩,⟨0x1001041,0xff0000,0x45454545,0xba0000,0x45ba4545,0,0,0⟩,⟨0x2002082,0xff00,0x92929292,0x6d00,0x92926d92,0,0,0⟩,⟨0x8008208,0xff0000ff,0x28282828,0xd70000d7,0xd72828d7,0,0,0⟩]
abbrev fn_62 (k : ℕ) (s : St) : Bool := !noptF 184595147 134221960 50373187 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_62 : List St := (inpw_62.sublists.filter (okRoot 0xffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_62 : checkNode 184595147 134221960 50373187 0xffffffff 0 0 5 [] inpw_62 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_62 : (rs_62).all (fn_62 5) = true := by decide +kernel
lemma sub_62 : SubRefute 184595147 5 :=
  prove_submat chk_62 ball_nil ok_62
def inpw_63 : List W := [⟨0x2a,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨0xa80,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨0x2a000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨0x2000082,0x7c00,0x4a529,0x5800,0x4d929,0,0,0⟩,⟨0x8000208,0xf801f,0x10842,0xe801d,0xe885d,0,0,0⟩,⟨0x20000820,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_63 (k : ℕ) (s : St) : Bool := !noptF 704645802 134217896 570427906 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_63 : List St := (inpw_63.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_63 : checkNode 704645802 134217896 570427906 0xfffff 0 0 5 [] inpw_63 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_63 : (rs_63).all (fn_63 5) = true := by decide +kernel
lemma sub_63 : SubRefute 704645802 5 :=
  prove_submat chk_63 ball_nil ok_63
def inpw_64 : List W := [⟨0x2b,0xfffff,0xc0300c0300c03,0xff3fc,0xc0300c03ff3fc,0,0,0⟩,⟨0xac0,0x3ff00000,0x701c0701c0701c,0x3e300000,0x701c073e30701c,0x40,0,0x40⟩,⟨0x2b000,0x3ffffc0000000,0x180601806018060,0x39fe7c0000000,0x1839fe7c6018060,0x40000,0,0x40000⟩,⟨0x2b000000,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0x1000,0,0x1000⟩,⟨0x1001041,0xffc0000000,0x214852148521485,0xde80000000,0x21485de88521485,0x40000,0,0x40000⟩,⟨0x2002082,0x3ff00000,0x489224892248922,0x2dd00000,0x4892248add48922,0x40,0,0x40⟩,⟨0x8008208,0xffc0000000003ff,0x120481204812048,0xedc0000000003b7,0xedc4812048123b7,0x1000,0,0x1000⟩,⟨0x20020820,0x3ff00000ffc00,0x842108421084210,0x1ef000007bc00,0x841ef842107be10,1,0,1⟩]
abbrev fn_64 (k : ℕ) (s : St) : Bool := !noptF 721599211 134353064 587246147 0xfffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_64 : List St := (inpw_64.sublists.filter (okRoot 0xfffffffffffffff 0x820820 0x8a28a2 8)).map (fun l => ⟨0, Nat.sub 0x8a28a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_64 : checkNode 721599211 134353064 587246147 0xfffffffffffffff 0x820820 0x8a28a2 8 [(184595147,6),(688033833,6),(145635,6),(704645802,6)] inpw_64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_64 : (rs_64).all (fn_64 8) = true := by decide +kernel
lemma sub_64 : SubRefute 721599211 8 :=
  prove_submat chk_64 (ball_cons sub_62 (ball_cons sub_10 (ball_cons sub_27 (ball_cons sub_63 ball_nil)))) ok_64
def inpw_65 : List W := [⟨11,0xff,0x3030303,0xfc,0x30303fc,0,0,0⟩,⟨0x2c0,0xff00,0xc0c0c0c,0xf300,0xc0cf30c,0,0,0⟩,⟨0xb000,0xff0000,0x30303030,0xcf0000,0x30cf3030,0,0,0⟩,⟨0x2c0000000,0xff000000,0xc0c0c0c0,0x3f000000,0x3fc0c0c0,0,0,0⟩,⟨0x40001041,0xffff0000,0x5050505,0xfafa0000,0xfafa0505,0,0,0⟩,⟨0x80002082,0xff00,0x52525252,0xad00,0x5252ad52,0,0,0⟩,⟨0x200008208,0xff,0xa8a8a8a8,0x57,0xa8a8a857,0,0,0⟩]
abbrev fn_65 (k : ℕ) (s : St) : Bool := !noptF 11811205835 1073746056 10737459779 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_65 : List St := (inpw_65.sublists.filter (okRoot 0xffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_65 : checkNode 11811205835 1073746056 10737459779 0xffffffff 0 0 5 [] inpw_65 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_65 : (rs_65).all (fn_65 5) = true := by decide +kernel
lemma sub_65 : SubRefute 11811205835 5 :=
  prove_submat chk_65 ball_nil ok_65
def inpw_66 : List W := [⟨0x8c0,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨0x23000,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨0x8c0000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨0x40001040,0xf83e0,0x8421,0xf03c0,0xf07c1,0,0,0⟩,⟨0x80002080,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨0x800020800,0x7c00,0x94a52,0x3400,0x93652,0,0,0⟩]
abbrev fn_66 (k : ℕ) (s : St) : Bool := !noptF 37581109440 1073877120 36507232320 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_66 : List St := (inpw_66.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_66 : checkNode 37581109440 1073877120 36507232320 0xfffff 0 0 5 [] inpw_66 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_66 : (rs_66).all (fn_66 5) = true := by decide +kernel
lemma sub_66 : SubRefute 37581109440 5 :=
  prove_submat chk_66 ball_nil ok_66
def inpw_67 : List W := [⟨0x2b,0xfffff,0xc0300c0300c03,0xff3fc,0xc0300c03ff3fc,0x40000,0,0x40000⟩,⟨0xac0,0x3ff00000,0x701c0701c0701c,0x3e300000,0x701c073e30701c,0x40,0,0x40⟩,⟨0x2b000,0x3ffffc0000000,0x180601806018060,0x39fe7c0000000,0x1839fe7c6018060,0,0,0⟩,⟨0xac0000000,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0x1000,0,0x1000⟩,⟨0x40001041,0xffc00ffc0000000,0x14050140501405,0xfe800fe80000000,0xfe805fe80501405,0x1000,0,0x1000⟩,⟨0x80002082,0x3ff00000,0x288a2288a2288a2,0x35d00000,0x288a228b5d288a2,0x40,0,0x40⟩,⟨0x200008208,0x3ff,0x521485214852148,0x2b7,0x5214852148522b7,0x40000,0,0x40000⟩,⟨0x800020820,0x3ff00000ffc00,0x842108421084210,0x1ef000007bc00,0x841ef842107be10,1,0,1⟩]
abbrev fn_67 (k : ℕ) (s : St) : Bool := !noptF 46171077355 1073877160 45097200195 0xfffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_67 : List St := (inpw_67.sublists.filter (okRoot 0xfffffffffffffff 0x820820 0x8a28a2 8)).map (fun l => ⟨0, Nat.sub 0x8a28a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_67 : checkNode 46171077355 1073877160 45097200195 0xfffffffffffffff 0x820820 0x8a28a2 8 [(11811205835,6),(44023582761,6),(174762,6),(37581109440,6)] inpw_67 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_67 : (rs_67).all (fn_67 8) = true := by decide +kernel
lemma sub_67 : SubRefute 46171077355 8 :=
  prove_submat chk_67 (ball_cons sub_65 (ball_cons sub_11 (ball_cons sub_50 (ball_cons sub_66 ball_nil)))) ok_67
def inpw_68 : List W := [⟨0x3b,0x7fffffffff,0x1800c006003001800c006003001800c006003,0x7ff3ff9ffc,0x1800c006003001800c006003001fff3ff9ffc,0,0,0⟩,⟨0xec0,0x1ffffff8000000000,0xe007003801c00e007003801c00e007003801c,0x1fe3ff18000000000,0xe007003801c00e0070039fe3ff1807003801c,1,0,1⟩,⟨0x3b000,0xfffffffffe0000000000000000,0x3001800c006003001800c006003001800c0060,0xfcffe7ff3e0000000000000000,0x3001800c0060fcffe7ff3e06003001800c0060,0,0,0⟩,⟨0x3b000000,0x3ffffff00000000000000000000000000,0x1c00e007003801c00e007003801c00e00700380,0x38ffc7f00000000000000000000000000,0x1c00e038ffc7f1c00e007003801c00e00700380,0x1000,0,0x1000⟩,⟨0xec0000000,0xffffffc00000000000000000000000000000000,0xe007003801c00e007003801c00e007003801c00,0x1ff8ffc00000000000000000000000000000000,0x1ff8fff801c00e007003801c00e007003801c00,0x40,0,0x40⟩,⟨0x41001041,0x7ffc0000000000003ffe0000000000000000,0x42821410a085042821410a085042821410a085,0x7de80000000000003ef40000000000000000,0x42fde810a0850428217ef4085042821410a085,0,0,0⟩,⟨0x82002082,0xfff8000000000,0x2911488a445222911488a445222911488a44522,0xd6e8000000000,0x2911488a445222911488a44522d6e9488a44522,1,0,1⟩,⟨0x208008208,0x1fff00000000000000000000001fff,0x424212109084842421210908484242121090848,0x17b7000000000000000000000017b7,0x42421210917b7424212109084842421210917b7,0,0,0⟩,⟨0x410010410,0xfff8003ffe0000007ffc001fff0000003ffe000,0,0xfff8003ffe0000007ffc001fff0000003ffe000,0xfff8003ffe0000007ffc001fff0000003ffe000,0x1040,0,0x1040⟩,⟨0x820020820,0xfff80000000000007ffc000000,0x908484242121090848424212109084842421210,0x6f7800000000000037bc000000,0x90848424212106f7c84242121090837be421210,0,0,0⟩]
abbrev fn_68 (k : ℕ) (s : St) : Bool := !noptF 64340868859 18656466104 45684402755 0xfffffffffffffffffffffffffffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs_68 : List St := (inpw_68.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 0x20820 0x21861 10)).map (fun l => ⟨0, Nat.sub 0x21861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_68 : checkNode 64340868859 18656466104 45684402755 0xfffffffffffffffffffffffffffffffffffffff 0x20820 0x21861 10 [(62159818809,9),(721599211,9),(46171077355,9)] inpw_68 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_68 : (rs_68).all (fn_68 10) = true := by decide +kernel
lemma sub_68 : SubRefute 64340868859 10 :=
  prove_submat chk_68 (ball_cons sub_18 (ball_cons sub_64 (ball_cons sub_67 ball_nil))) ok_68
def inpw_69 : List W := [⟨11,0xff,0x3030303,0xfc,0x30303fc,0,0,0⟩,⟨0xb000,0xff00,0xc0c0c0c,0xf300,0xc0cf30c,0,0,0⟩,⟨0x2c0000,0xff0000,0x30303030,0xcf0000,0x30cf3030,0,0,0⟩,⟨0xb000000,0xff000000,0xc0c0c0c0,0x3f000000,0x3fc0c0c0,0,0,0⟩,⟨0x1041001,0xff00,0x51515151,0xae00,0x5151ae51,0,0,0⟩,⟨0x2082002,0xff0000,0x86868686,0x790000,0x86798686,0,0,0⟩,⟨0x8208008,0xff0000ff,0x28282828,0xd70000d7,0xd72828d7,0,0,0⟩]
abbrev fn_69 (k : ℕ) (s : St) : Bool := !noptF 187478027 134746120 52731907 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_69 : List St := (inpw_69.sublists.filter (okRoot 0xffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_69 : checkNode 187478027 134746120 52731907 0xffffffff 0 0 5 [] inpw_69 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_69 : (rs_69).all (fn_69 5) = true := by decide +kernel
lemma sub_69 : SubRefute 187478027 5 :=
  prove_submat chk_69 ball_nil ok_69
def inpw_70 : List W := [⟨0x2a,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨0xa80000,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨0x2a000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨0x2080002,0x7c00,0x4a529,0x5800,0x4d929,0,0,0⟩,⟨0x8200008,0xf801f,0x10842,0xe801d,0xe885d,0,0,0⟩,⟨0x20800020,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_70 (k : ℕ) (s : St) : Bool := !noptF 715653162 134742056 580911106 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_70 : List St := (inpw_70.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_70 : checkNode 715653162 134742056 580911106 0xfffff 0 0 5 [] inpw_70 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_70 : (rs_70).all (fn_70 5) = true := by decide +kernel
lemma sub_70 : SubRefute 715653162 5 :=
  prove_submat chk_70 ball_nil ok_70
def inpw_71 : List W := [⟨0x2b,0xfffff,0xc0300c0300c03,0xff3fc,0xc0300c03ff3fc,0,0,0⟩,⟨0x2b000,0xfffff00000,0x300c0300c0300c,0xfcff300000,0x300cfcff30300c,0x40000,0,0x40000⟩,⟨0xac0000,0x3ff0000000000,0x1c0701c0701c070,0x38f0000000000,0x1c38f1c0701c070,0x40,0,0x40⟩,⟨0x2b000000,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0x1000,0,0x1000⟩,⟨0x1041001,0x3ff00000,0x244912449124491,0x36e00000,0x244912476e24491,0x40000,0,0x40000⟩,⟨0x2082002,0x3ff0000000000,0x419064190641906,0x2f90000000000,0x41af94190641906,0x40,0,0x40⟩,⟨0x8208008,0xffc0000000003ff,0xa0280a0280a028,0xf5c0000000003d7,0xf5c280a0280a3d7,0x1000,0,0x1000⟩,⟨0x20820020,0xffc00ffc00,0x902409024090240,0x6fc006fc00,0x902406fe406fe40,1,0,1⟩]
abbrev fn_71 (k : ℕ) (s : St) : Bool := !noptF 732868651 134877224 597991427 0xfffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_71 : List St := (inpw_71.sublists.filter (okRoot 0xfffffffffffffff 0x820820 0x8a28a2 8)).map (fun l => ⟨0, Nat.sub 0x8a28a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_71 : checkNode 732868651 134877224 597991427 0xfffffffffffffff 0x820820 0x8a28a2 8 [(187478027,6),(688033833,6),(9318435,6),(715653162,6)] inpw_71 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_71 : (rs_71).all (fn_71 8) = true := by decide +kernel
lemma sub_71 : SubRefute 732868651 8 :=
  prove_submat chk_71 (ball_cons sub_69 (ball_cons sub_10 (ball_cons sub_29 (ball_cons sub_70 ball_nil)))) ok_71
def inpw_72 : List W := [⟨11,0xff,0x3030303,0xfc,0x30303fc,0,0,0⟩,⟨0xb000,0xff00,0xc0c0c0c,0xf300,0xc0cf30c,0,0,0⟩,⟨0x2c0000,0xff0000,0x30303030,0xcf0000,0x30cf3030,0,0,0⟩,⟨0x2c0000000,0xff000000,0xc0c0c0c0,0x3f000000,0x3fc0c0c0,0,0,0⟩,⟨0x40041001,0xff00ff00,0x11111111,0xee00ee00,0xee11ee11,0,0,0⟩,⟨0x80082002,0xff0000,0x46464646,0xb90000,0x46b94646,0,0,0⟩,⟨0x200208008,0xff,0xa8a8a8a8,0x57,0xa8a8a857,0,0,0⟩]
abbrev fn_72 (k : ℕ) (s : St) : Bool := !noptF 11814088715 1074270216 10739818499 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_72 : List St := (inpw_72.sublists.filter (okRoot 0xffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_72 : checkNode 11814088715 1074270216 10739818499 0xffffffff 0 0 5 [] inpw_72 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_72 : (rs_72).all (fn_72 5) = true := by decide +kernel
lemma sub_72 : SubRefute 11814088715 5 :=
  prove_submat chk_72 ball_nil ok_72
def inpw_73 : List W := [⟨0x23000,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨0x8c0000,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨0x8c0000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨0x40041000,0xf801f,0x10842,0xe801d,0xe885d,0,0,0⟩,⟨0x80082000,0x7c00,0x4a529,0x5800,0x4d929,0,0,0⟩,⟨0x800820000,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_73 (k : ℕ) (s : St) : Bool := !noptF 37590282240 1074401280 36515880960 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_73 : List St := (inpw_73.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_73 : checkNode 37590282240 1074401280 36515880960 0xfffff 0 0 5 [] inpw_73 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_73 : (rs_73).all (fn_73 5) = true := by decide +kernel
lemma sub_73 : SubRefute 37590282240 5 :=
  prove_submat chk_73 ball_nil ok_73
def inpw_74 : List W := [⟨0x2b,0xfffff,0xc0300c0300c03,0xff3fc,0xc0300c03ff3fc,0x40000,0,0x40000⟩,⟨0x2b000,0xfffff00000,0x300c0300c0300c,0xfcff300000,0x300cfcff30300c,0,0,0⟩,⟨0xac0000,0x3ff0000000000,0x1c0701c0701c070,0x38f0000000000,0x1c38f1c0701c070,0x40,0,0x40⟩,⟨0xac0000000,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0x1000,0,0x1000⟩,⟨0x40041001,0xffc00003ff00000,0x44110441104411,0xfb800003ee00000,0xfb811047ee04411,0x1000,0,0x1000⟩,⟨0x80082002,0x3ff0000000000,0x218862188621886,0x3790000000000,0x21b792188621886,0x40,0,0x40⟩,⟨0x200208008,0x3ff,0x4a1284a1284a128,0x2d7,0x4a1284a1284a2d7,0x40000,0,0x40000⟩,⟨0x800820020,0xffc00ffc00,0x902409024090240,0x6fc006fc00,0x902406fe406fe40,1,0,1⟩]
abbrev fn_74 (k : ℕ) (s : St) : Bool := !noptF 46182346795 1074401320 45107945475 0xfffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_74 : List St := (inpw_74.sublists.filter (okRoot 0xfffffffffffffff 0x820820 0x8a28a2 8)).map (fun l => ⟨0, Nat.sub 0x8a28a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_74 : checkNode 46182346795 1074401320 45107945475 0xfffffffffffffff 0x820820 0x8a28a2 8 [(11814088715,6),(44023582761,6),(11182122,6),(37590282240,6)] inpw_74 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_74 : (rs_74).all (fn_74 8) = true := by decide +kernel
lemma sub_74 : SubRefute 46182346795 8 :=
  prove_submat chk_74 (ball_cons sub_72 (ball_cons sub_11 (ball_cons sub_52 (ball_cons sub_73 ball_nil)))) ok_74
def inpw_75 : List W := [⟨0x3b,0x7fffffffff,0x1800c006003001800c006003001800c006003,0x7ff3ff9ffc,0x1800c006003001800c006003001fff3ff9ffc,0,0,0⟩,⟨0x3b000,0x3fffffffff8000000000,0x6003001800c006003001800c006003001800c,0x3fe7ff3ff98000000000,0x6003001800c0060033fe7ff3ff9803001800c,0,0,0⟩,⟨0xec0000,0xffffffc0000000000000000000,0x3801c00e007003801c00e007003801c00e0070,0xfc7fe3c0000000000000000000,0x3801c00e0070fc7fe3c0e007003801c00e0070,1,0,1⟩,⟨0x3b000000,0x3ffffff00000000000000000000000000,0x1c00e007003801c00e007003801c00e00700380,0x38ffc7f00000000000000000000000000,0x1c00e038ffc7f1c00e007003801c00e00700380,0x1000,0,0x1000⟩,⟨0xec0000000,0xffffffc00000000000000000000000000000000,0xe007003801c00e007003801c00e007003801c00,0x1ff8ffc00000000000000000000000000000000,0x1ff8fff801c00e007003801c00e007003801c00,0x40,0,0x40⟩,⟨0x41041001,0x7ffc0000000000000000000fff8000000000,0x48824412209104882441220910488244122091,0x7db80000000000000000000fb70000000000,0x48fdb81220910488244122091fb70244122091,0,0,0⟩,⟨0x82082002,0x7ffc0000000000000000000,0x2831418a0c5062831418a0c5062831418a0c506,0x6be40000000000000000000,0x2831418a0c5062836be4a0c5062831418a0c506,1,0,1⟩,⟨0x208208008,0x1fff00000000000000000000001fff,0x41420a105082841420a105082841420a1050828,0x17d7000000000000000000000017d7,0x41420a10517d741420a105082841420a10517d7,0,0,0⟩,⟨0x410410010,0xfff8003ffe000fff8000001fff0000003ffe000,0,0xfff8003ffe000fff8000001fff0000003ffe000,0xfff8003ffe000fff8000001fff0000003ffe000,0x1040,0,0x1040⟩,⟨0x820820020,0x3ffe0000007ffc000000,0x920490248124092049024812409204902481240,0x1b7e00000036fc000000,0x92049024812409204901b7f24092036fe481240,0,0,0⟩]
abbrev fn_75 (k : ℕ) (s : St) : Bool := !noptF 64356331579 18661183544 45695148035 0xfffffffffffffffffffffffffffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs_75 : List St := (inpw_75.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 0x20820 0x21861 10)).map (fun l => ⟨0, Nat.sub 0x21861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_75 : checkNode 64356331579 18661183544 45695148035 0xfffffffffffffffffffffffffffffffffffffff 0x20820 0x21861 10 [(62159818809,9),(732868651,9),(46182346795,9)] inpw_75 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_75 : (rs_75).all (fn_75 10) = true := by decide +kernel
lemma sub_75 : SubRefute 64356331579 10 :=
  prove_submat chk_75 (ball_cons sub_18 (ball_cons sub_71 (ball_cons sub_74 ball_nil))) ok_75
def inpw_76 : List W := [⟨0x2c0,0xff,0x3030303,0xfc,0x30303fc,0,0,0⟩,⟨0xb000,0xff00,0xc0c0c0c,0xf300,0xc0cf30c,0,0,0⟩,⟨0xb000000,0xff0000,0x30303030,0xcf0000,0x30cf3030,0,0,0⟩,⟨0x2c0000000,0xff000000,0xc0c0c0c0,0x3f000000,0x3fc0c0c0,0,0,0⟩,⟨0x41001040,0xff00ff00,0x11111111,0xee00ee00,0xee11ee11,0,0,0⟩,⟨0x82002080,0xff,0x64646464,0x9b,0x6464649b,0,0,0⟩,⟨0x208008200,0xff0000,0x8a8a8a8a,0x750000,0x8a758a8a,0,0,0⟩]
abbrev fn_76 (k : ℕ) (s : St) : Bool := !noptF 11995755200 1207963776 10787791424 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_76 : List St := (inpw_76.sublists.filter (okRoot 0xffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_76 : checkNode 11995755200 1207963776 10787791424 0xffffffff 0 0 5 [] inpw_76 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_76 : (rs_76).all (fn_76 5) = true := by decide +kernel
lemma sub_76 : SubRefute 11995755200 5 :=
  prove_submat chk_76 ball_nil ok_76
def inpw_77 : List W := [⟨0x380,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨0xe000,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨0xe000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨0x2002080,0x1f,0x5294a,0x15,0x52955,0,0,0⟩,⟨0x4004100,0x7fe0,0x84210,0x3de0,0x83df0,0,0,0⟩,⟨0x8008200,0xf8000,0x294a5,0xd0000,0xd14a5,0,0,0⟩]
abbrev fn_77 (k : ℕ) (s : St) : Bool := !noptF 234939264 134234496 100704768 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_77 : List St := (inpw_77.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_77 : checkNode 234939264 134234496 100704768 0xfffff 0 0 5 [] inpw_77 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_77 : (rs_77).all (fn_77 5) = true := by decide +kernel
lemma sub_77 : SubRefute 234939264 5 :=
  prove_submat chk_77 ball_nil ok_77
def inpw_78 : List W := [⟨0x3c0,0xfffff,0xc0300c0300c03,0xff3fc,0xc0300c03ff3fc,0x40000,0,0x40000⟩,⟨0xf000,0xfffff00000,0x300c0300c0300c,0xfcff300000,0x300cfcff30300c,0,0,0⟩,⟨0xf000000,0x3ff0000000000,0x1c0701c0701c070,0x38f0000000000,0x1c38f1c0701c070,0x40,0,0x40⟩,⟨0x3c0000000,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0x1000,0,0x1000⟩,⟨0x41001040,0xffc00003ff00000,0x44110441104411,0xfb800003ee00000,0xfb811047ee04411,0x1000,0,0x1000⟩,⟨0x82002080,0x3ff,0x290a4290a4290a4,0x35b,0x290a4290a42935b,0x40000,0,0x40000⟩,⟨0x104004100,0xffc00ffc00,0x501405014050140,0xafc00afc00,0x50140afd40afd40,1,0,1⟩,⟨0x208008200,0x3ff0000000000,0x82a0a82a0a82a0a,0x1f50000000000,0x829f582a0a82a0a,0x40,0,0x40⟩]
abbrev fn_78 (k : ℕ) (s : St) : Bool := !noptF 16357848000 1207980416 15149867584 0xfffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_78 : List St := (inpw_78.sublists.filter (okRoot 0xfffffffffffffff 0x820820 0x8a28a2 8)).map (fun l => ⟨0, Nat.sub 0x8a28a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_78 : checkNode 16357848000 1207980416 15149867584 0xfffffffffffffff 0x820820 0x8a28a2 8 [(11995755200,6),(7516221888,6),(234939264,6),(14176800768,6)] inpw_78 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_78 : (rs_78).all (fn_78 8) = true := by decide +kernel
lemma sub_78 : SubRefute 16357848000 8 :=
  prove_submat chk_78 (ball_cons sub_76 (ball_cons sub_34 (ball_cons sub_77 (ball_cons sub_8 ball_nil)))) ok_78
def inpw_79 : List W := [⟨0x2c0,0xff,0x3030303,0xfc,0x30303fc,0,0,0⟩,⟨0xb000,0xff00,0xc0c0c0c,0xf300,0xc0cf30c,0,0,0⟩,⟨0x2c0000,0xff0000,0x30303030,0xcf0000,0x30cf3030,0,0,0⟩,⟨0xb000000,0xff000000,0xc0c0c0c0,0x3f000000,0x3fc0c0c0,0,0,0⟩,⟨0x1041040,0xff00,0x51515151,0xae00,0x5151ae51,0,0,0⟩,⟨0x2082080,0xff00ff,0x84848484,0x7b007b,0x847b847b,0,0,0⟩,⟨0x8208200,0xff000000,0x2a2a2a2a,0xd5000000,0xd52a2a2a,0,0,0⟩]
abbrev fn_79 (k : ℕ) (s : St) : Bool := !noptF 187478720 134746240 52732480 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_79 : List St := (inpw_79.sublists.filter (okRoot 0xffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_79 : checkNode 187478720 134746240 52732480 0xffffffff 0 0 5 [] inpw_79 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_79 : (rs_79).all (fn_79 5) = true := by decide +kernel
lemma sub_79 : SubRefute 187478720 5 :=
  prove_submat chk_79 ball_nil ok_79
def inpw_80 : List W := [⟨0x380,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨0x380000,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨0xe000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨0x2080080,0x7c1f,0x42108,0x5c17,0x45d17,0,0,0⟩,⟨0x4100100,0x3e0,0x94a52,0x1a0,0x949b2,0,0,0⟩,⟨0x8200200,0xf8000,0x294a5,0xd0000,0xd14a5,0,0,0⟩]
abbrev fn_80 (k : ℕ) (s : St) : Bool := !noptF 238551936 134742400 103809536 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_80 : List St := (inpw_80.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_80 : checkNode 238551936 134742400 103809536 0xfffff 0 0 5 [] inpw_80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_80 : (rs_80).all (fn_80 5) = true := by decide +kernel
lemma sub_80 : SubRefute 238551936 5 :=
  prove_submat chk_80 ball_nil ok_80
def inpw_81 : List W := [⟨0x3c0,0xfffff,0xc0300c0300c03,0xff3fc,0xc0300c03ff3fc,0,0,0⟩,⟨0xf000,0xfffff00000,0x300c0300c0300c,0xfcff300000,0x300cfcff30300c,0x40000,0,0x40000⟩,⟨0x3c0000,0x3ff0000000000,0x1c0701c0701c070,0x38f0000000000,0x1c38f1c0701c070,0x1000,0,0x1000⟩,⟨0xf000000,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0x40,0,0x40⟩,⟨0x1041040,0x3ff00000,0x244912449124491,0x36e00000,0x244912476e24491,0x40000,0,0x40000⟩,⟨0x2082080,0x3ff00000003ff,0x411044110441104,0x2fb00000002fb,0x412fb41104412fb,0x1000,0,0x1000⟩,⟨0x4104100,0xffc00ffc00,0x882208822088220,0x77c0077c00,0x8822077e2077e20,1,0,1⟩,⟨0x8208200,0xffc000000000000,0x1284a1284a1284a,0xed4000000000000,0xed44a1284a1284a,0x40,0,0x40⟩]
abbrev fn_81 (k : ℕ) (s : St) : Bool := !noptF 255652800 134762880 120889920 0xfffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_81 : List St := (inpw_81.sublists.filter (okRoot 0xfffffffffffffff 0x820820 0x8a28a2 8)).map (fun l => ⟨0, Nat.sub 0x8a28a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_81 : checkNode 255652800 134762880 120889920 0xfffffffffffffff 0x820820 0x8a28a2 8 [(187478720,6),(1864128,6),(218157888,6),(238551936,6)] inpw_81 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_81 : (rs_81).all (fn_81 8) = true := by decide +kernel
lemma sub_81 : SubRefute 255652800 8 :=
  prove_submat chk_81 (ball_cons sub_79 (ball_cons sub_24 (ball_cons sub_4 (ball_cons sub_80 ball_nil)))) ok_81
def inpw_82 : List W := [⟨0x7c0,0x7fffffffff,0x1800c006003001800c006003001800c006003,0x7ff3ff9ffc,0x1800c006003001800c006003001fff3ff9ffc,0,0,0⟩,⟨0x1f000,0x3fffffffff8000000000,0x6003001800c006003001800c006003001800c,0x3fe7ff3ff98000000000,0x6003001800c0060033fe7ff3ff9803001800c,0,0,0⟩,⟨0x7c0000,0xffffffc0000000000000000000,0x3801c00e007003801c00e007003801c00e0070,0xfc7fe3c0000000000000000000,0x3801c00e0070fc7fe3c0e007003801c00e0070,0x40,0,0x40⟩,⟨0x1f000000,0x3ffffff00000000000000000000000000,0x1c00e007003801c00e007003801c00e00700380,0x38ffc7f00000000000000000000000000,0x1c00e038ffc7f1c00e007003801c00e00700380,1,0,1⟩,⟨0x7c0000000,0xffffffc00000000000000000000000000000000,0xe007003801c00e007003801c00e007003801c00,0x1ff8ffc00000000000000000000000000000000,0x1ff8fff801c00e007003801c00e007003801c00,0x1000,0,0x1000⟩,⟨0x41041040,0x7ffc0000000000000000000fff8000000000,0x48824412209104882441220910488244122091,0x7db80000000000000000000fb70000000000,0x48fdb81220910488244122091fb70244122091,0,0,0⟩,⟨0x82082080,0x7ffc0000000000000001fff,0x2821410a085042821410a085042821410a08504,0x6bec0000000000000001afb,0x2821410a085042826beca085042821410a09afb,0,0,0⟩,⟨0x104104100,0x1fff0000003ffe000,0x5102881440a205102881440a205102881440a20,0x15df0000002bbe000,0x5102881440a2051028814415df5102882bbea20,0,0,0⟩,⟨0x208208200,0x1fff00000000000000000000000000,0x825412a09504a825412a09504a825412a09504a,0xfb500000000000000000000000000,0x825412a094fb5825412a09504a825412a09504a,1,0,1⟩,⟨0x410410400,0xfff8003ffe000fff8003ffe0000007ffc000000,0,0xfff8003ffe000fff8003ffe0000007ffc000000,0xfff8003ffe000fff8003ffe0000007ffc000000,0x1040,0,0x1040⟩]
abbrev fn_82 (k : ℕ) (s : St) : Bool := !noptF 33814345664 18661070208 15153275456 0xfffffffffffffffffffffffffffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs_82 : List St := (inpw_82.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 0x20820 0x21861 10)).map (fun l => ⟨0, Nat.sub 0x21861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_82 : checkNode 33814345664 18661070208 15153275456 0xfffffffffffffffffffffffffffffffffffffff 0x20820 0x21861 10 [(24702186944,9),(16357848000,9),(255652800,9)] inpw_82 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_82 : (rs_82).all (fn_82 10) = true := by decide +kernel
lemma sub_82 : SubRefute 33814345664 10 :=
  prove_submat chk_82 (ball_cons sub_37 (ball_cons sub_78 (ball_cons sub_81 ball_nil))) ok_82
def inpw_83 : List W := [⟨11,0xff,0x3030303,0xfc,0x30303fc,0,0,0⟩,⟨0x2c0,0xff00,0xc0c0c0c,0xf300,0xc0cf30c,0,0,0⟩,⟨0x2c0000,0xff0000,0x30303030,0xcf0000,0x30cf3030,0,0,0⟩,⟨0x2c0000000,0xff000000,0xc0c0c0c0,0x3f000000,0x3fc0c0c0,0,0,0⟩,⟨0x40040041,0xff000000,0x15151515,0xea000000,0xea151515,0,0,0⟩,⟨0x80080082,0xffff00,0x42424242,0xbdbd00,0x42bdbd42,0,0,0⟩,⟨0x200200208,0xff,0xa8a8a8a8,0x57,0xa8a8a857,0,0,0⟩]
abbrev fn_83 (k : ℕ) (s : St) : Bool := !noptF 11814044363 1074266248 10739778115 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_83 : List St := (inpw_83.sublists.filter (okRoot 0xffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_83 : checkNode 11814044363 1074266248 10739778115 0xffffffff 0 0 5 [] inpw_83 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_83 : (rs_83).all (fn_83 5) = true := by decide +kernel
lemma sub_83 : SubRefute 11814044363 5 :=
  prove_submat chk_83 ball_nil ok_83
def inpw_84 : List W := [⟨15,0xfffff,0xc0300c0300c03,0xff3fc,0xc0300c03ff3fc,0x1000,0,0x1000⟩,⟨0x3c0,0xfffff00000,0x300c0300c0300c,0xfcff300000,0x300cfcff30300c,0,0,0⟩,⟨0x3c0000,0x3ff0000000000,0x1c0701c0701c070,0x38f0000000000,0x1c38f1c0701c070,0x40000,0,0x40000⟩,⟨0x3c0000000,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0x40,0,0x40⟩,⟨0x40040041,0xffc000000000000,0x54150541505415,0xfa8000000000000,0xfa8150541505415,0x40,0,0x40⟩,⟨0x80080082,0x3ff003ff00000,0x208822088220882,0x37d0037d00000,0x20b7d20b7d20882,0x40000,0,0x40000⟩,⟨0x100100104,0xffc00003ff,0x481204812048120,0xb7c00002df,0x48120b7d20482df,1,0,1⟩,⟨0x200200208,0xffc00,0x922489224892248,0x6dc00,0x92248922486de48,0x1000,0,0x1000⟩]
abbrev fn_84 (k : ℕ) (s : St) : Bool := !noptF 16110060495 1074266508 15035793987 0xfffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_84 : List St := (inpw_84.sublists.filter (okRoot 0xfffffffffffffff 0x820820 0x8a28a2 8)).map (fun l => ⟨0, Nat.sub 0x8a28a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_84 : checkNode 16110060495 1074266508 15035793987 0xfffffffffffffff 0x820820 0x8a28a2 8 [(11814044363,6),(3670926,6),(7518028224,6),(13958644557,6)] inpw_84 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_84 : (rs_84).all (fn_84 8) = true := by decide +kernel
lemma sub_84 : SubRefute 16110060495 8 :=
  prove_submat chk_84 (ball_cons sub_83 (ball_cons sub_49 (ball_cons sub_35 (ball_cons sub_6 ball_nil)))) ok_84
def inpw_85 : List W := [⟨11,0xff,0x3030303,0xfc,0x30303fc,0,0,0⟩,⟨0x2c0,0xff00,0xc0c0c0c,0xf300,0xc0cf30c,0,0,0⟩,⟨0xb000000,0xff0000,0x30303030,0xcf0000,0x30cf3030,0,0,0⟩,⟨0x2c0000000,0xff000000,0xc0c0c0c0,0x3f000000,0x3fc0c0c0,0,0,0⟩,⟨0x41000041,0xff000000,0x15151515,0xea000000,0xea151515,0,0,0⟩,⟨0x82000082,0xff00,0x62626262,0x9d00,0x62629d62,0,0,0⟩,⟨0x208000208,0xff00ff,0x88888888,0x770077,0x88778877,0,0,0⟩]
abbrev fn_85 (k : ℕ) (s : St) : Bool := !noptF 11995710155 1207959688 10787750467 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_85 : List St := (inpw_85.sublists.filter (okRoot 0xffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_85 : checkNode 11995710155 1207959688 10787750467 0xffffffff 0 0 5 [] inpw_85 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_85 : (rs_85).all (fn_85 5) = true := by decide +kernel
lemma sub_85 : SubRefute 11995710155 5 :=
  prove_submat chk_85 ball_nil ok_85
def inpw_86 : List W := [⟨7,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨0x1c0,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨0x1c0000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨0x40000041,0xf8000,0x294a5,0xd0000,0xd14a5,0,0,0⟩,⟨0x80000082,0x3e0,0x5294a,0x2a0,0x52aaa,0,0,0⟩,⟨0x100000104,0x7c1f,0x84210,0x3c0f,0x83e0f,0,0,0⟩]
abbrev fn_86 (k : ℕ) (s : St) : Bool := !noptF 7516193223 1073742212 6442451011 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_86 : List St := (inpw_86.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_86 : checkNode 7516193223 1073742212 6442451011 0xfffff 0 0 5 [] inpw_86 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_86 : (rs_86).all (fn_86 5) = true := by decide +kernel
lemma sub_86 : SubRefute 7516193223 5 :=
  prove_submat chk_86 ball_nil ok_86
def inpw_87 : List W := [⟨15,0xfffff,0xc0300c0300c03,0xff3fc,0xc0300c03ff3fc,0,0,0⟩,⟨0x3c0,0xfffff00000,0x300c0300c0300c,0xfcff300000,0x300cfcff30300c,0x40000,0,0x40000⟩,⟨0xf000000,0x3ff0000000000,0x1c0701c0701c070,0x38f0000000000,0x1c38f1c0701c070,0x1000,0,0x1000⟩,⟨0x3c0000000,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0x40,0,0x40⟩,⟨0x41000041,0xffc000000000000,0x54150541505415,0xfa8000000000000,0xfa8150541505415,0x40,0,0x40⟩,⟨0x82000082,0x3ff00000,0x288a2288a2288a2,0x35d00000,0x288a228b5d288a2,0x40000,0,0x40000⟩,⟨0x104000104,0xffc00003ff,0x501405014050140,0xafc00002bf,0x50140afd40502bf,1,0,1⟩,⟨0x208000208,0x3ff00000ffc00,0x822088220882208,0x1f7000007dc00,0x821f7822087de08,0x1000,0,0x1000⟩]
abbrev fn_87 (k : ℕ) (s : St) : Bool := !noptF 16357786575 1207959948 15149826627 0xfffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_87 : List St := (inpw_87.sublists.filter (okRoot 0xfffffffffffffff 0x820820 0x8a28a2 8)).map (fun l => ⟨0, Nat.sub 0x8a28a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_87 : checkNode 16357786575 1207959948 15149826627 0xfffffffffffffff 0x820820 0x8a28a2 8 [(11995710155,6),(234881934,6),(7516193223,6),(14176747533,6)] inpw_87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_87 : (rs_87).all (fn_87 8) = true := by decide +kernel
lemma sub_87 : SubRefute 16357786575 8 :=
  prove_submat chk_87 (ball_cons sub_85 (ball_cons sub_57 (ball_cons sub_86 (ball_cons sub_7 ball_nil)))) ok_87
def inpw_88 : List W := [⟨0x1f,0x7fffffffff,0x1800c006003001800c006003001800c006003,0x7ff3ff9ffc,0x1800c006003001800c006003001fff3ff9ffc,0,0,0⟩,⟨0x7c0,0x3fffffffff8000000000,0x6003001800c006003001800c006003001800c,0x3fe7ff3ff98000000000,0x6003001800c0060033fe7ff3ff9803001800c,0,0,0⟩,⟨0x7c0000,0xffffffc0000000000000000000,0x3801c00e007003801c00e007003801c00e0070,0xfc7fe3c0000000000000000000,0x3801c00e0070fc7fe3c0e007003801c00e0070,0x1000,0,0x1000⟩,⟨0x1f000000,0x3ffffff00000000000000000000000000,0x1c00e007003801c00e007003801c00e00700380,0x38ffc7f00000000000000000000000000,0x1c00e038ffc7f1c00e007003801c00e00700380,0x40,0,0x40⟩,⟨0x7c0000000,0xffffffc00000000000000000000000000000000,0xe007003801c00e007003801c00e007003801c00,0x1ff8ffc00000000000000000000000000000000,0x1ff8fff801c00e007003801c00e007003801c00,1,0,1⟩,⟨0x41040041,0x7ffc00000000000000000000000000000000,0x4a825412a09504a825412a09504a825412a095,0x7da800000000000000000000000000000000,0x4afda812a09504a825412a09504a825412a095,1,0,1⟩,⟨0x82080082,0x7ffc000000fff8000000000,0x2811408a045022811408a045022811408a04502,0x6bf4000000d7e8000000000,0x2811408a045022816bf4a04502d7e9408a04502,0,0,0⟩,⟨0x104100104,0x1fff0000000001fff,0x5102881440a205102881440a205102881440a20,0x15df00000000015df,0x5102881440a2051028814415df51028814415df,0,0,0⟩,⟨0x208200208,0x1fff00000000000000000003ffe000,0x824412209104882441220910488244122091048,0xfb700000000000000000001f6e000,0x8244122090fb782441220910488244121f6f048,0,0,0⟩,⟨0x410400410,0xfff8003ffe000fff8003ffe0000007ffc000000,0,0xfff8003ffe000fff8003ffe0000007ffc000000,0xfff8003ffe000fff8003ffe0000007ffc000000,0x1040,0,0x1040⟩]
abbrev fn_88 (k : ℕ) (s : St) : Bool := !noptF 33814218719 18660984220 15153234499 0xfffffffffffffffffffffffffffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs_88 : List St := (inpw_88.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 0x20820 0x21861 10)).map (fun l => ⟨0, Nat.sub 0x21861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_88 : checkNode 33814218719 18660984220 15153234499 0xfffffffffffffffffffffffffffffffffffffff 0x20820 0x21861 10 [(511182750,9),(16110060495,9),(16357786575,9)] inpw_88 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_88 : (rs_88).all (fn_88 10) = true := by decide +kernel
lemma sub_88 : SubRefute 33814218719 10 :=
  prove_submat chk_88 (ball_cons sub_60 (ball_cons sub_84 (ball_cons sub_87 ball_nil))) ok_88
def inpw_89 : List W := [⟨0x2e,0x7ffffff,0x40201008040201,0x7fbfdfe,0x4020100ffbfdfe,0,0,0⟩,⟨0xb80,0x1ffff8000000,0x180c06030180c06,0x1f9fc8000000,0x180df9fc8180c06,0x1000,0,0x1000⟩,⟨0xb80000,0x3fe00000000000,0xe070381c0e07038,0x38e00000000000,0xe38e381c0e07038,0x40,0,0x40⟩,⟨0x2e000000,0x7fc0000000000000,0x70381c0e070381c0,0xfc0000000000000,0xff81c0e070381c0,1,0,1⟩,⟨0x2080082,0x3fe00ff8000000,0x1048241209048241,0x37c00df0000000,0x1077c41df1048241,0,0,0⟩,⟨0x4100104,0x1ff0000001ff,0x2211088442211088,0x177000000177,0x2211177442211177,0x1040,0,0x1040⟩,⟨0x8200208,0x7fc000000003fe00,0x482412090482412,0x7b4000000003da00,0x7b424120904bda12,1,0,1⟩,⟨0x20800820,0x7fc0000,0x4924924924924924,0x36c0000,0x49249249236e4924,0x40000,0,0x40000⟩]
abbrev fn_89 (k : ℕ) (s : St) : Bool := !noptF 783813550 134742444 649071106 0x7fffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_89 : List St := (inpw_89.sublists.filter (okRoot 0x7fffffffffffffff 0x820820 0x8228a2 8)).map (fun l => ⟨0, Nat.sub 0x8228a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_89 : checkNode 783813550 134742444 649071106 0x7fffffffffffffff 0x820820 0x8228a2 8 [(9963942,6),(704645802,6),(715653162,6),(238551950,8)] inpw_89 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_89 : (rs_89).all (fn_89 8) = true := by decide +kernel
lemma sub_89 : SubRefute 783813550 8 :=
  prove_submat chk_89 (ball_cons sub_25 (ball_cons sub_63 (ball_cons sub_70 (ball_cons sub_59 ball_nil)))) ok_89
def inpw_90 : List W := [⟨0x9c0,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0x1000,0,0x1000⟩,⟨0x27000,0x1ffffffc0000,0x100804020100804,0x1fbfdfec0000,0x1009fbfdfec0804,0,0,0⟩,⟨0x9c0000,0x3fe00000000000,0xe070381c0e07038,0x38e00000000000,0xe38e381c0e07038,0x40,0,0x40⟩,⟨0x9c0000000,0x7fc0000000000000,0x70381c0e070381c0,0xfc0000000000000,0xff81c0e070381c0,1,0,1⟩,⟨0x40041040,0x7fc0000007fc0000,0x241209048241209,0x7d80000007d80000,0x7d8120904fd81209,1,0,1⟩,⟨0x80082080,0x3fe000000001ff,0x1108844221108844,0x376000000001bb,0x11376442211089bb,0,0,0⟩,⟨0x100104100,0xff803fe00,0x2412090482412090,0xb7802de00,0x2412090b7a42de90,0x1040,0,0x1040⟩,⟨0x800820800,0x1ff000000000,0x48a45229148a4522,0xdd000000000,0x48a44dd9148a4522,0x40000,0,0x40000⟩]
abbrev fn_90 (k : ℕ) (s : St) : Bool := !noptF 41886316992 1074418048 40811898944 0x7fffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_90 : List St := (inpw_90.sublists.filter (okRoot 0x7fffffffffffffff 0x820820 0x8228a2 8)).map (fun l => ⟨0, Nat.sub 0x8228a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_90 : checkNode 41886316992 1074418048 40811898944 0x7fffffffffffffff 0x820820 0x8228a2 8 [(10119552,6),(37581109440,6),(37590282240,6),(7518056896,8)] inpw_90 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_90 : (rs_90).all (fn_90 8) = true := by decide +kernel
lemma sub_90 : SubRefute 41886316992 8 :=
  prove_submat chk_90 (ball_cons sub_26 (ball_cons sub_66 (ball_cons sub_73 (ball_cons sub_36 ball_nil)))) ok_90
def inpw_91 : List W := [⟨15,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,1,0,1⟩,⟨0x3c0,0xffffc0000,0x30180c06030180c,0xf9fcc0000,0x30180cf9fcc180c,0x1000,0,0x1000⟩,⟨0xf000,0x3ffff000000000,0xc06030180c06030,0x39fcf000000000,0xc39fcf180c06030,0x40,0,0x40⟩,⟨0x3c0000,0x7fc0000000000000,0x70381c0e070381c0,0xfc0000000000000,0xff81c0e070381c0,0,0,0⟩,⟨0x41041,0x1ff000000000,0x1148a45229148a45,0x1ba000000000,0x1148bba229148a45,0x40,0,0x40⟩,⟨0x82082,0x7fc0000007fc0000,0x482412090482412,0x7b40000007b40000,0x7b42412097b42412,0,0,0⟩,⟨0x104104,0x3fe00ff80001ff,0x2010080402010080,0x2fe00bf800017f,0x202fe80bfa01017f,0,0,0⟩,⟨0x208208,0x3fe00,0x4a25128944a25128,0x1ae00,0x4a25128944a1af28,0x1001,0,0x1001⟩]
abbrev fn_91 (k : ℕ) (s : St) : Bool := !noptF 3994575 545164 3449411 0x7fffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs_91 : List St := (inpw_91.sublists.filter (okRoot 0x7fffffffffffffff 0x20820 0x228a2 8)).map (fun l => ⟨0, Nat.sub 0x228a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_91 : checkNode 3994575 545164 3449411 0x7fffffffffffffff 0x20820 0x228a2 8 [(1864128,6),(3670926,6),(1863687,6)] inpw_91 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_91 : (rs_91).all (fn_91 8) = true := by decide +kernel
lemma sub_91 : SubRefute 3994575 8 :=
  prove_submat chk_91 (ball_cons sub_24 (ball_cons sub_49 (ball_cons sub_28 ball_nil))) ok_91
def inpw_92 : List W := [⟨15,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0x1000,0,0x1000⟩,⟨0x3c0,0xffffc0000,0x30180c06030180c,0xf9fcc0000,0x30180cf9fcc180c,1,0,1⟩,⟨0xf000,0x3ffff000000000,0xc06030180c06030,0x39fcf000000000,0xc39fcf180c06030,0x40,0,0x40⟩,⟨0xf000000,0x7fc0000000000000,0x70381c0e070381c0,0xfc0000000000000,0xff81c0e070381c0,0,0,0⟩,⟨0x1001041,0x1ff000000000,0x1148a45229148a45,0x1ba000000000,0x1148bba229148a45,0x40,0,0x40⟩,⟨0x2002082,0x7fc0000,0x2492492492492492,0x5b40000,0x2492492495b52492,0x1001,0,0x1001⟩,⟨0x4004104,0x3fe00ff80001ff,0x4020100804020100,0x1fe007f80000ff,0x401ff007fc0200ff,0,0,0⟩,⟨0x8008208,0x7fc000000003fe00,0xa05028140a05028,0x75c000000003ae00,0x75c5028140a3ae28,0,0,0⟩]
abbrev fn_92 (k : ℕ) (s : St) : Bool := !noptF 251720655 134238604 117482051 0x7fffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs_92 : List St := (inpw_92.sublists.filter (okRoot 0x7fffffffffffffff 0x20820 0x228a2 8)).map (fun l => ⟨0, Nat.sub 0x228a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_92 : checkNode 251720655 134238604 117482051 0x7fffffffffffffff 0x20820 0x228a2 8 [(218157069,6),(234881934,6),(218157888,6)] inpw_92 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_92 : (rs_92).all (fn_92 8) = true := by decide +kernel
lemma sub_92 : SubRefute 251720655 8 :=
  prove_submat chk_92 (ball_cons sub_2 (ball_cons sub_57 (ball_cons sub_4 ball_nil))) ok_92
def inpw_93 : List W := [⟨15,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,1,0,1⟩,⟨0x3c0,0xffffc0000,0x30180c06030180c,0xf9fcc0000,0x30180cf9fcc180c,0x40,0,0x40⟩,⟨0xf000,0x3ffff000000000,0xc06030180c06030,0x39fcf000000000,0xc39fcf180c06030,0x1000,0,0x1000⟩,⟨0x3c0000000,0x7fc0000000000000,0x70381c0e070381c0,0xfc0000000000000,0xff81c0e070381c0,0,0,0⟩,⟨0x40001041,0x7fc01ff000000000,0x140a05028140a05,0x7e801fa000000000,0x7e80bfa028140a05,0,0,0⟩,⟨0x80002082,0x7fc0000,0x148a45229148a452,0x6b40000,0x148a452296b4a452,0x40,0,0x40⟩,⟨0x100004104,0x3fe00ff80001ff,0x2010080402010080,0x2fe00bf800017f,0x202fe80bfa01017f,0,0,0⟩,⟨0x200008208,0x3fe00,0x4a25128944a25128,0x1ae00,0x4a25128944a1af28,0x1001,0,0x1001⟩]
abbrev fn_93 (k : ℕ) (s : St) : Bool := !noptF 16106189775 1073762700 15032427075 0x7fffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs_93 : List St := (inpw_93.sublists.filter (okRoot 0x7fffffffffffffff 0x20820 0x228a2 8)).map (fun l => ⟨0, Nat.sub 0x228a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_93 : checkNode 16106189775 1073762700 15032427075 0x7fffffffffffffff 0x20820 0x228a2 8 [(7516221888,6),(13958696973,6),(7516193223,6)] inpw_93 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_93 : (rs_93).all (fn_93 8) = true := by decide +kernel
lemma sub_93 : SubRefute 16106189775 8 :=
  prove_submat chk_93 (ball_cons sub_34 (ball_cons sub_3 (ball_cons sub_86 ball_nil))) ok_93
def inpw_94 : List W := [⟨0x7000,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨0x1c0000,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨0x1c0000000,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨0x40041000,0xf801f,0x10842,0xe801d,0xe885d,0,0,0⟩,⟨0x80082000,0x7c00,0x4a529,0x5800,0x4d929,0,0,0⟩,⟨0x100104000,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_94 (k : ℕ) (s : St) : Bool := !noptF 7518056448 1074286592 6443769856 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_94 : List St := (inpw_94.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_94 : checkNode 7518056448 1074286592 6443769856 0xfffff 0 0 5 [] inpw_94 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_94 : (rs_94).all (fn_94 5) = true := by decide +kernel
lemma sub_94 : SubRefute 7518056448 5 :=
  prove_submat chk_94 ball_nil ok_94
def inpw_95 : List W := [⟨13,0xfff,0x41041041,0xfbe,0x41041fbe,0,0,0⟩,⟨0xd000,0xfff000,0x82082082,0xf7d000,0x82f7d082,0x1000,0,0x1000⟩,⟨0xd000000,0x3f000000,0x30c30c30c,0x33000000,0x33330c30c,0x40,0,0x40⟩,⟨0x340000000,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,1,0,1⟩,⟨0x41001001,0xfc003f000,0x145145145,0xe8003a000,0xe8517a145,0,0,0⟩,⟨0x104004004,0xfc003f,0x618618618,0x9c0027,0x6189d8627,0,0,0⟩,⟨0x208008008,0x3f000fc0,0x8a28a28a2,0x1d000740,0x89d8a2762,0,0,0⟩]
abbrev fn_95 (k : ℕ) (s : St) : Bool := !noptF 14176800781 1207980044 12968820737 0xfffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs_95 : List St := (inpw_95.sublists.filter (okRoot 0xfffffffff 0x20820 0x21861 7)).map (fun l => ⟨0, Nat.sub 0x21861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_95 : checkNode 14176800781 1207980044 12968820737 0xfffffffff 0x20820 0x21861 7 [(218157069,6),(13958696973,6),(14176747533,6)] inpw_95 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_95 : (rs_95).all (fn_95 7) = true := by decide +kernel
lemma sub_95 : SubRefute 14176800781 7 :=
  prove_submat chk_95 (ball_cons sub_2 (ball_cons sub_3 (ball_cons sub_7 ball_nil))) ok_95
def inpw_96 : List W := [⟨15,0xfffff,0xc0300c0300c03,0xff3fc,0xc0300c03ff3fc,0,0,0⟩,⟨0xf000,0xfffff00000,0x300c0300c0300c,0xfcff300000,0x300cfcff30300c,0x40000,0,0x40000⟩,⟨0x3c0000,0x3ff0000000000,0x1c0701c0701c070,0x38f0000000000,0x1c38f1c0701c070,0x40,0,0x40⟩,⟨0xf000000,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0x1000,0,0x1000⟩,⟨0x1041001,0x3ff00000,0x244912449124491,0x36e00000,0x244912476e24491,0x40000,0,0x40000⟩,⟨0x2082002,0x3ff0000000000,0x419064190641906,0x2f90000000000,0x41af94190641906,0x40,0,0x40⟩,⟨0x4104004,0xffc00003ff,0x882208822088220,0x77c00001df,0x8822077e20881df,1,0,1⟩,⟨0x8208008,0xffc0000000ffc00,0x120481204812048,0xedc0000000edc00,0xedc4812048edc48,0x1000,0,0x1000⟩]
abbrev fn_96 (k : ℕ) (s : St) : Bool := !noptF 255651855 134762508 120889347 0xfffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_96 : List St := (inpw_96.sublists.filter (okRoot 0xfffffffffffffff 0x820820 0x8a28a2 8)).map (fun l => ⟨0, Nat.sub 0x8a28a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_96 : checkNode 255651855 134762508 120889347 0xfffffffffffffff 0x820820 0x8a28a2 8 [(187478027,6),(218157069,6),(1863687,6),(238551054,6)] inpw_96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_96 : (rs_96).all (fn_96 8) = true := by decide +kernel
lemma sub_96 : SubRefute 255651855 8 :=
  prove_submat chk_96 (ball_cons sub_69 (ball_cons sub_2 (ball_cons sub_28 (ball_cons sub_58 ball_nil)))) ok_96
def inpw_97 : List W := [⟨15,0x3ffffff,0xc006003001800c006003,0x3ff9ffc,0xc006003001800fff9ffc,1,0,1⟩,⟨0xf000,0xffffffc000000,0x3001800c006003001800c,0xff9ffcc000000,0x3001800cff9ffcc01800c,0,0,0⟩,⟨0x3c0000,0x1fff0000000000000,0x1c00e007003801c00e0070,0x1f8f0000000000000,0x1c00e1f8f03801c00e0070,0x40,0,0x40⟩,⟨0xf000000,0x3ffe0000000000000000,0xe007003801c00e00700380,0x38fe0000000000000000,0xe038fe3801c00e00700380,1,0,1⟩,⟨0x3c0000000,0x7ffc0000000000000000000,0x7003801c00e007003801c00,0xffc0000000000000000000,0xfff801c00e007003801c00,0x1000,0,0x1000⟩,⟨0x41041001,0x7ffc0000000007ffc000000,0x2441220910488244122091,0x7db80000000007db8000000,0x7db8122091048fdb8122091,0,0,0⟩,⟨0x82082002,0x1fff0000000000000,0x1418a0c5062831418a0c506,0x1af90000000000000,0x1418a0daf92831418a0c506,0x40,0,0x40⟩,⟨0x104104004,0xfff8000001fff,0x2881440a205102881440a20,0xaef80000015df,0x2881440a20aefa8814415df,0,0,0⟩,⟨0x208208008,0x3ffe0000000003ffe000,0x41220910488244122091048,0x1f6e0000000001f6e000,0x4121f6f0488244121f6f048,1,0,1⟩]
abbrev fn_97 (k : ℕ) (s : St) : Bool := !noptF 16361779215 1208504332 15153274883 0x7ffffffffffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs_97 : List St := (inpw_97.sublists.filter (okRoot 0x7ffffffffffffffffffffff 0x20820 0x20863 9)).map (fun l => ⟨0, Nat.sub 0x20863 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_97 : checkNode 16361779215 1208504332 15153274883 0x7ffffffffffffffffffffff 0x20820 0x20863 9 [(7518056448,6),(14176800781,8),(255651855,9)] inpw_97 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_97 : (rs_97).all (fn_97 9) = true := by decide +kernel
lemma sub_97 : SubRefute 16361779215 9 :=
  prove_submat chk_97 (ball_cons sub_94 (ball_cons sub_95 (ball_cons sub_96 ball_nil))) ok_97
def inpw_98 : List W := [⟨0x2b,0x3ffffff,0xc006003001800c006003,0x3ff9ffc,0xc006003001800fff9ffc,1,0,1⟩,⟨0xac0,0x7ffc000000,0x7003801c00e007003801c,0x7f8c000000,0x7003801c00e7f8c03801c,0x40,0,0x40⟩,⟨0x2b000,0x1ffffff8000000000,0x1800c006003001800c0060,0x1f9ffcf8000000000,0x1800c1f9ffcf81800c0060,0,0,0⟩,⟨0x2b000000,0x3ffe0000000000000000,0xe007003801c00e00700380,0x38fe0000000000000000,0xe038fe3801c00e00700380,1,0,1⟩,⟨0xac0000000,0x7ffc0000000000000000000,0x7003801c00e007003801c00,0xffc0000000000000000000,0xfff801c00e007003801c00,0x1000,0,0x1000⟩,⟨0x41001041,0x7ffc000000fff8000000000,0x21410a085042821410a085,0x7de8000000fbd0000000000,0x7de810a085fbd021410a085,0,0,0⟩,⟨0x82002082,0x7ffc000000,0x1488a445222911488a44522,0x6b74000000,0x1488a445222916b74a44522,0x40,0,0x40⟩,⟨0x208008208,0x3ffe0000000000001fff,0x21210908484242121090848,0x2f6e00000000000017b7,0x2122f6e84842421210917b7,1,0,1⟩,⟨0x820020820,0x1fff0000003ffe000,0x48424212109084842421210,0xdef0000001bde000,0x4842420def9084841bdf210,0,0,0⟩]
abbrev fn_98 (k : ℕ) (s : St) : Bool := !noptF 46892497643 1208094888 45684402755 0x7ffffffffffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs_98 : List St := (inpw_98.sublists.filter (okRoot 0x7ffffffffffffffffffffff 0x20820 0x20863 9)).map (fun l => ⟨0, Nat.sub 0x20863 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_98 : checkNode 46892497643 1208094888 45684402755 0x7ffffffffffffffffffffff 0x20820 0x20863 9 [(37581109440,6),(44711448617,8),(721599211,9)] inpw_98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_98 : (rs_98).all (fn_98 9) = true := by decide +kernel
lemma sub_98 : SubRefute 46892497643 9 :=
  prove_submat chk_98 (ball_cons sub_66 (ball_cons sub_13 (ball_cons sub_64 ball_nil))) ok_98
def inpw_99 : List W := [⟨0x2b,0x3ffffff,0xc006003001800c006003,0x3ff9ffc,0xc006003001800fff9ffc,1,0,1⟩,⟨0x2b000,0xffffffc000000,0x3001800c006003001800c,0xff9ffcc000000,0x3001800cff9ffcc01800c,0,0,0⟩,⟨0xac0000,0x1fff0000000000000,0x1c00e007003801c00e0070,0x1f8f0000000000000,0x1c00e1f8f03801c00e0070,0x40,0,0x40⟩,⟨0x2b000000,0x3ffe0000000000000000,0xe007003801c00e00700380,0x38fe0000000000000000,0xe038fe3801c00e00700380,1,0,1⟩,⟨0xac0000000,0x7ffc0000000000000000000,0x7003801c00e007003801c00,0xffc0000000000000000000,0xfff801c00e007003801c00,0x1000,0,0x1000⟩,⟨0x41041001,0x7ffc0000000007ffc000000,0x2441220910488244122091,0x7db80000000007db8000000,0x7db8122091048fdb8122091,0,0,0⟩,⟨0x82082002,0x1fff0000000000000,0x1418a0c5062831418a0c506,0x1af90000000000000,0x1418a0daf92831418a0c506,0x40,0,0x40⟩,⟨0x208208008,0x3ffe0000000000001fff,0x20a105082841420a1050828,0x2fae00000000000017d7,0x20a2fae82841420a10517d7,1,0,1⟩,⟨0x820820020,0xfff8003ffe000,0x49024812409204902481240,0x6df8001b7e000,0x49024812406dfc901b7f240,0,0,0⟩]
abbrev fn_99 (k : ℕ) (s : St) : Bool := !noptF 46903767083 1208619048 45695148035 0x7ffffffffffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs_99 : List St := (inpw_99.sublists.filter (okRoot 0x7ffffffffffffffffffffff 0x20820 0x20863 9)).map (fun l => ⟨0, Nat.sub 0x20863 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_99 : checkNode 46903767083 1208619048 45695148035 0x7ffffffffffffffffffffff 0x20820 0x20863 9 [(37590282240,6),(44711448617,8),(732868651,9)] inpw_99 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_99 : (rs_99).all (fn_99 9) = true := by decide +kernel
lemma sub_99 : SubRefute 46903767083 9 :=
  prove_submat chk_99 (ball_cons sub_73 (ball_cons sub_13 (ball_cons sub_71 ball_nil))) ok_99
def inpw_100 : List W := [⟨13,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,⟨0x340,0x1fc000,0x60c18306,0x1e4000,0x60de4306,0,0,0⟩,⟨0xd000000,0xfe00000,0x183060c18,0xce00000,0x18ce60c18,0,0,0⟩,⟨0x340000000,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0,0,0⟩,⟨0x41000041,0x7f0000000,0xb162c58b,0x740000000,0x74162c58b,0,0,0⟩,⟨0x104000104,0x1fc07f,0x3060c1830,0x13c04f,0x30613d84f,0,0,0⟩,⟨0x208000208,0xfe03f80,0x448912244,0x7601d80,0x447711dc4,0,0,0⟩]
abbrev fn_100 (k : ℕ) (s : St) : Bool := !noptF 14176748365 1207959820 12968788545 0x7ffffffff 0 k s.ls s.pz s.ws
abbrev rs_100 : List St := (inpw_100.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_100 : checkNode 14176748365 1207959820 12968788545 0x7ffffffff 0 0 6 [] inpw_100 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_100 : (rs_100).all (fn_100 6) = true := by decide +kernel
lemma sub_100 : SubRefute 14176748365 6 :=
  prove_submat chk_100 ball_nil ok_100
def inpw_101 : List W := [⟨15,0x3fffff,0x300600c01803,0x3fe7fc,0x300600ffe7fc,0,0,0⟩,⟨0x3c0000,0x1ffc00000,0x1c0380700e01c,0x1f8c00000,0x1c039f8c0e01c,0,0,0⟩,⟨0xf000000,0xffe00000000,0xe01c0380700e0,0xe3e00000000,0xe0e3e380700e0,0,0,0⟩,⟨0x3c0000000,0x7ff00000000000,0x700e01c0380700,0xff00000000000,0xffe01c0380700,1,0,1⟩,⟨0x41040001,0x7ff00000000000,0x2504a09412825,0x7da00000000000,0x7da04a09412825,1,0,1⟩,⟨0x82080002,0x1ffc00000,0x142284508a1142,0x1af400000,0x142285af4a1142,0,0,0⟩,⟨0x104100004,0x7ff,0x288510a2144288,0x577,0x288510a2144577,0,0,0⟩,⟨0x208200008,0xffe003ff800,0x41082104208410,0x7de001f7800,0x4107df041f7c10,0,0,0⟩]
abbrev fn_101 (k : ℕ) (s : St) : Bool := !noptF 16361717775 1208483852 15153233923 0x7fffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs_101 : List St := (inpw_101.sublists.filter (okRoot 0x7fffffffffffff 0x20 0x21 7)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_101 : checkNode 16361717775 1208483852 15153233923 0x7fffffffffffff 0x20 0x21 7 [(238551054,6)] inpw_101 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_101 : (rs_101).all (fn_101 7) = true := by decide +kernel
lemma sub_101 : SubRefute 16361717775 7 :=
  prove_submat chk_101 (ball_cons sub_58 ball_nil) ok_101
def inpw_102 : List W := [⟨0x2b,0x3fffff,0x300600c01803,0x3fe7fc,0x300600ffe7fc,0,0,0⟩,⟨0xac0,0x1ffc00000,0x1c0380700e01c,0x1f8c00000,0x1c039f8c0e01c,0,0,0⟩,⟨0x2b000000,0xffe00000000,0xe01c0380700e0,0xe3e00000000,0xe0e3e380700e0,0,0,0⟩,⟨0xac0000000,0x7ff00000000000,0x700e01c0380700,0xff00000000000,0xffe01c0380700,1,0,1⟩,⟨0x41000041,0x7ff00000000000,0x2504a09412825,0x7da00000000000,0x7da04a09412825,1,0,1⟩,⟨0x82000082,0x1ffc00000,0x142284508a1142,0x1af400000,0x142285af4a1142,0,0,0⟩,⟨0x208000208,0xffe000007ff,0x20841082104208,0xbee000005f7,0x208bee821045f7,0,0,0⟩,⟨0x820000820,0x3ff800,0x49092124248490,0x1b7800,0x490921241b7c90,0,0,0⟩]
abbrev fn_102 (k : ℕ) (s : St) : Bool := !noptF 46892321515 1207959720 45684361795 0x7fffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs_102 : List St := (inpw_102.sublists.filter (okRoot 0x7fffffffffffff 0x20 0x21 7)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_102 : checkNode 46892321515 1207959720 45684361795 0x7fffffffffffff 0x20 0x21 7 [(704645802,6)] inpw_102 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_102 : (rs_102).all (fn_102 7) = true := by decide +kernel
lemma sub_102 : SubRefute 46892321515 7 :=
  prove_submat chk_102 (ball_cons sub_63 ball_nil) ok_102
def inpw_103 : List W := [⟨0x23,0xff,0x3030303,0xfc,0x30303fc,0,0,0⟩,⟨0x8c0,0xff00,0xc0c0c0c,0xf300,0xc0cf30c,0,0,0⟩,⟨0x8c0000,0xff0000,0x30303030,0xcf0000,0x30cf3030,0,0,0⟩,⟨0x8c0000000,0xff000000,0xc0c0c0c0,0x3f000000,0x3fc0c0c0,0,0,0⟩,⟨0x40040041,0xff000000,0x15151515,0xea000000,0xea151515,0,0,0⟩,⟨0x80080082,0xffff00,0x42424242,0xbdbd00,0x42bdbd42,0,0,0⟩,⟨0x800800820,0xff,0xa8a8a8a8,0x57,0xa8a8a857,0,0,0⟩]
abbrev fn_103 (k : ℕ) (s : St) : Bool := !noptF 37590141155 1074266272 36515874883 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_103 : List St := (inpw_103.sublists.filter (okRoot 0xffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_103 : checkNode 37590141155 1074266272 36515874883 0xffffffff 0 0 5 [] inpw_103 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_103 : (rs_103).all (fn_103 5) = true := by decide +kernel
lemma sub_103 : SubRefute 37590141155 5 :=
  prove_submat chk_103 ball_nil ok_103
def inpw_104 : List W := [⟨0x27,0xfffff,0xc0300c0300c03,0xff3fc,0xc0300c03ff3fc,0x1000,0,0x1000⟩,⟨0x9c0,0xfffff00000,0x300c0300c0300c,0xfcff300000,0x300cfcff30300c,0,0,0⟩,⟨0x9c0000,0x3ff0000000000,0x1c0701c0701c070,0x38f0000000000,0x1c38f1c0701c070,0x40000,0,0x40000⟩,⟨0x9c0000000,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0x40,0,0x40⟩,⟨0x40040041,0xffc000000000000,0x54150541505415,0xfa8000000000000,0xfa8150541505415,0x40,0,0x40⟩,⟨0x80080082,0x3ff003ff00000,0x208822088220882,0x37d0037d00000,0x20b7d20b7d20882,0x40000,0,0x40000⟩,⟨0x100100104,0xffc00003ff,0x481204812048120,0xb7c00002df,0x48120b7d20482df,1,0,1⟩,⟨0x800800820,0xffc00,0x922489224892248,0x6dc00,0x92248922486de48,0x1000,0,0x1000⟩]
abbrev fn_104 (k : ℕ) (s : St) : Bool := !noptF 41886157287 1074266532 40811890755 0xfffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_104 : List St := (inpw_104.sublists.filter (okRoot 0xfffffffffffffff 0x820820 0x8a28a2 8)).map (fun l => ⟨0, Nat.sub 0x8a28a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_104 : checkNode 41886157287 1074266532 40811890755 0xfffffffffffffff 0x820820 0x8a28a2 8 [(37590141155,6),(9963942,6),(7518028224,6),(39728449893,6)] inpw_104 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_104 : (rs_104).all (fn_104 8) = true := by decide +kernel
lemma sub_104 : SubRefute 41886157287 8 :=
  prove_submat chk_104 (ball_cons sub_103 (ball_cons sub_25 (ball_cons sub_35 (ball_cons sub_9 ball_nil)))) ok_104
def inpw_105 : List W := [⟨0x2f,0x7ffffffffffff,0x18000c0006000300018000c00060003,0x7fff3fff9fffc,0x18000c000600030001ffff3fff9fffc,0,0,0⟩,⟨0xbc0,0x1ffffffff8000000000000,0xe000700038001c000e000700038001c,0x1ffe3fff18000000000000,0xe000700039ffe3fff1800700038001c,0x40,0,0x40⟩,⟨0xbc0000,0x3fffe000000000000000000000,0xf00078003c001e000f00078003c001e0,0x3fc3e000000000000000000000,0xf000783fc3e01e000f00078003c001e0,0x1001,0,0x1001⟩,⟨0x2f000000,0x7fffc0000000000000000000000000,0xf00078003c001e000f00078003c001e00,0x787fc0000000000000000000000000,0xf00787fc3c001e000f00078003c001e00,0x1000000,0,0x1000000⟩,⟨0xbc0000000,0xffff800000000000000000000000000000,0xf00078003c001e000f00078003c001e000,0xfff800000000000000000000000000000,0xffff8003c001e000f00078003c001e000,0x40000,0,0x40000⟩,⟨0x41040041,0xffff800000000000000000000000000000,0x11280894044a0225011280894044a0225,0xfeed000000000000000000000000000000,0xfeed00894044a0225011280894044a0225,0x40000,0,0x40000⟩,⟨0x82080082,0x3fffe0000ffff8000000000000,0x1201090084804240212010900848042402,0x3b7fa0000edfe8000000000000,0x12010900bb7fa2402edfe8900848042402,1,0,1⟩,⟨0x104100104,0x1ffff0000000000001ffff,0x2420121009080484024201210090804840,0x1b7bf0000000000001b7bf,0x2420121009081b7bf2420121009081b7bf,0x1000,0,0x1000⟩,⟨0x208200208,0x7fffc00000000000000003fffe0000,0x4044202210110808840442022101108088,0x5fddc00000000000000002feee0000,0x40445fddd01108088404420222feee8088,0x1000000,0,0x1000000⟩,⟨0x820800820,0x7fffc00000000,0x8888444422221111088884444222211110,0x3bbbc00000000,0x8888444422221111088883bbbe22211110,0x41,0,0x41⟩]
abbrev fn_105 (k : ℕ) (s : St) : Bool := !noptF 51266718703 1208484268 50058234435 0xffffffffffffffffffffffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs_105 : List St := (inpw_105.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffff 0x20820820 0x218628a3 10)).map (fun l => ⟨0, Nat.sub 0x218628a3 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_105 : checkNode 51266718703 1208484268 50058234435 0xffffffffffffffffffffffffffffffffff 0x20820820 0x218628a3 10 [(14176748365,7),(16361717775,8),(46892321515,8),(783813550,9),(41886157287,9)] inpw_105 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_105 : (rs_105).all (fn_105 10) = true := by decide +kernel
lemma sub_105 : SubRefute 51266718703 10 :=
  prove_submat chk_105 (ball_cons sub_100 (ball_cons sub_101 (ball_cons sub_102 (ball_cons sub_89 (ball_cons sub_104 ball_nil))))) ok_105
def inpw_106 : List W := [⟨0x340,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨0xd000,0x1fff80,0x40810204,0x1efd80,0x409efd84,0,0,0⟩,⟨0xd000000,0xfe00000,0x183060c18,0xce00000,0x18ce60c18,0,0,0⟩,⟨0x340000000,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0,0,0⟩,⟨0x41001040,0x7f0003f80,0x91224489,0x760003b00,0x761227b09,0,0,0⟩,⟨0x104004100,0x1fc07f,0x3060c1830,0x13c04f,0x30613d84f,0,0,0⟩,⟨0x208008200,0xfe00000,0x468d1a346,0x7200000,0x46731a346,0,0,0⟩]
abbrev fn_106 (k : ℕ) (s : St) : Bool := !noptF 14176801600 1207980288 12968821312 0x7ffffffff 0 k s.ls s.pz s.ws
abbrev rs_106 : List St := (inpw_106.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_106 : checkNode 14176801600 1207980288 12968821312 0x7ffffffff 0 0 6 [] inpw_106 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_106 : (rs_106).all (fn_106 6) = true := by decide +kernel
lemma sub_106 : SubRefute 14176801600 6 :=
  prove_submat chk_106 ball_nil ok_106
def inpw_107 : List W := [⟨0xf000,0x3fffff,0x300600c01803,0x3fe7fc,0x300600ffe7fc,0,0,0⟩,⟨0x3c0000,0x1ffc00000,0x1c0380700e01c,0x1f8c00000,0x1c039f8c0e01c,0,0,0⟩,⟨0xf000000,0xffe00000000,0xe01c0380700e0,0xe3e00000000,0xe0e3e380700e0,1,0,1⟩,⟨0x3c0000000,0x7ff00000000000,0x700e01c0380700,0xff00000000000,0xffe01c0380700,0,0,0⟩,⟨0x41041000,0x7ff000000007ff,0x2404809012024,0x7db000000007db,0x7db048090127db,0,0,0⟩,⟨0x82082000,0x1ffc00000,0x141282504a0941,0x1af800000,0x141283af8a0941,0,0,0⟩,⟨0x104104000,0x3ff800,0x288510a2144288,0x2bb800,0x288510a22bba88,0,0,0⟩,⟨0x208208000,0xffe00000000,0x41282504a09412,0x7da00000000,0x4127db04a09412,1,0,1⟩]
abbrev fn_107 (k : ℕ) (s : St) : Bool := !noptF 16361779200 1208504320 15153274880 0x7fffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs_107 : List St := (inpw_107.sublists.filter (okRoot 0x7fffffffffffff 0x20 0x21 7)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_107 : checkNode 16361779200 1208504320 15153274880 0x7fffffffffffff 0x20 0x21 7 [(7518056448,6)] inpw_107 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_107 : (rs_107).all (fn_107 7) = true := by decide +kernel
lemma sub_107 : SubRefute 16361779200 7 :=
  prove_submat chk_107 (ball_cons sub_94 ball_nil) ok_107
def inpw_108 : List W := [⟨0xac0,0x7ff,0x700e01c03807,0x7f8,0x700e01c03ff8,0,0,0⟩,⟨0x2b000,0x1fffff800,0x180300600c018,0x1f9ff3800,0x18031f9ff3818,0,0,0⟩,⟨0x2b000000,0xffe00000000,0xe01c0380700e0,0xe3e00000000,0xe0e3e380700e0,1,0,1⟩,⟨0xac0000000,0x7ff00000000000,0x700e01c0380700,0xff00000000000,0xffe01c0380700,0,0,0⟩,⟨0x41001040,0x7ff000003ff800,0x2104208410821,0x7de000003ef000,0x7de042087ef021,0,0,0⟩,⟨0x82002080,0x7ff,0x148290520a4148,0x6b7,0x148290520a46b7,0,0,0⟩,⟨0x208008200,0xffe00000000,0x21242484909212,0xbda00000000,0x212bda84909212,1,0,1⟩,⟨0x820020800,0x1ffc00000,0x48490921242484,0xdec00000,0x484908dee42484,0,0,0⟩]
abbrev fn_108 (k : ℕ) (s : St) : Bool := !noptF 46892497600 1208094848 45684402752 0x7fffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs_108 : List St := (inpw_108.sublists.filter (okRoot 0x7fffffffffffff 0x20 0x21 7)).map (fun l => ⟨0, Nat.sub 0x21 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_108 : checkNode 46892497600 1208094848 45684402752 0x7fffffffffffff 0x20 0x21 7 [(37581109440,6)] inpw_108 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_108 : (rs_108).all (fn_108 7) = true := by decide +kernel
lemma sub_108 : SubRefute 46892497600 7 :=
  prove_submat chk_108 (ball_cons sub_66 ball_nil) ok_108
def inpw_109 : List W := [⟨0xa80,0xff,0x3030303,0xfc,0x30303fc,0,0,0⟩,⟨0x2a000,0xff00,0xc0c0c0c,0xf300,0xc0cf30c,0,0,0⟩,⟨0xa80000,0xff0000,0x30303030,0xcf0000,0x30cf3030,0,0,0⟩,⟨0x2a000000,0xff000000,0xc0c0c0c0,0x3f000000,0x3fc0c0c0,0,0,0⟩,⟨0x2082080,0xff00ff,0x44444444,0xbb00bb,0x44bb44bb,0,0,0⟩,⟨0x8208200,0xff000000,0x19191919,0xe6000000,0xe6191919,0,0,0⟩,⟨0x20820800,0xff00,0xa2a2a2a2,0x5d00,0xa2a25da2,0,0,0⟩]
abbrev fn_109 (k : ℕ) (s : St) : Bool := !noptF 715827840 134873216 580954624 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_109 : List St := (inpw_109.sublists.filter (okRoot 0xffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_109 : checkNode 715827840 134873216 580954624 0xffffffff 0 0 5 [] inpw_109 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_109 : (rs_109).all (fn_109 5) = true := by decide +kernel
lemma sub_109 : SubRefute 715827840 5 :=
  prove_submat chk_109 ball_nil ok_109
def inpw_110 : List W := [⟨0xb80,0xfffff,0xc0300c0300c03,0xff3fc,0xc0300c03ff3fc,0,0,0⟩,⟨0x2e000,0xfffff00000,0x300c0300c0300c,0xfcff300000,0x300cfcff30300c,0x1000,0,0x1000⟩,⟨0xb80000,0x3ff0000000000,0x1c0701c0701c070,0x38f0000000000,0x1c38f1c0701c070,0x40000,0,0x40000⟩,⟨0x2e000000,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0x40,0,0x40⟩,⟨0x2082080,0x3ff00000003ff,0x210842108421084,0x37b000000037b,0x2137b210842137b,0x40000,0,0x40000⟩,⟨0x4104100,0x3ffffc00,0x441104411044110,0x2efbbc00,0x44110442efbbd10,1,0,1⟩,⟨0x8208200,0xffc000000000000,0xa4290a4290a429,0xf58000000000000,0xf58290a4290a429,0x40,0,0x40⟩,⟨0x20820800,0xffc0000000,0x90a4290a4290a42,0x6f40000000,0x90a426f64290a42,0x1000,0,0x1000⟩]
abbrev fn_110 (k : ℕ) (s : St) : Bool := !noptF 784001920 134889856 649112064 0xfffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs_110 : List St := (inpw_110.sublists.filter (okRoot 0xfffffffffffffff 0x820820 0x8a28a2 8)).map (fun l => ⟨0, Nat.sub 0x8a28a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_110 : checkNode 784001920 134889856 649112064 0xfffffffffffffff 0x820820 0x8a28a2 8 [(715827840,6),(10119552,6),(238551936,6),(738380544,6)] inpw_110 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_110 : (rs_110).all (fn_110 8) = true := by decide +kernel
lemma sub_110 : SubRefute 784001920 8 :=
  prove_submat chk_110 (ball_cons sub_109 (ball_cons sub_26 (ball_cons sub_80 (ball_cons sub_5 ball_nil)))) ok_110
def inpw_111 : List W := [⟨0xbc0,0x3ffffffff,0x38001c000e000700038001c000e0007,0x3fff1fff8,0x38001c000e000700038001ffff1fff8,0x40,0,0x40⟩,⟨0x2f000,0x1ffffffffffffc00000000,0xc0006000300018000c0006000300018,0x1ffe7fff3fff9c00000000,0xc000600031ffe7fff3fff9c00300018,0,0,0⟩,⟨0xbc0000,0x3fffe000000000000000000000,0xf00078003c001e000f00078003c001e0,0x3fc3e000000000000000000000,0xf000783fc3e01e000f00078003c001e0,0x1001,0,0x1001⟩,⟨0x2f000000,0x7fffc0000000000000000000000000,0xf00078003c001e000f00078003c001e00,0x787fc0000000000000000000000000,0xf00787fc3c001e000f00078003c001e00,0x40000,0,0x40000⟩,⟨0xbc0000000,0xffff800000000000000000000000000000,0xf00078003c001e000f00078003c001e000,0xfff800000000000000000000000000000,0xffff8003c001e000f00078003c001e000,0x1000000,0,0x1000000⟩,⟨0x41041040,0xffff800000000000000007fffc00000000,0x110808840442022101108088404420221,0xfeef000000000000000007f77800000000,0xfeef00884044202210110ff77804420221,0x1000000,0,0x1000000⟩,⟨0x82082080,0x3fffe00000000000000001ffff,0x1204090204810240812040902048102408,0x3b7ee00000000000000001dbf7,0x120409023b7ee24081204090204811dbf7,1,0,1⟩,⟨0x104104100,0xffff80003fffe0000,0x2420121009080484024201210090804840,0xdbdf800036f7e0000,0x24201210090804840dbdf921036f7e4840,0x1000,0,0x1000⟩,⟨0x208208200,0x7fffc0000000000000000000000000,0x4049202490124809240492024901248092,0x5fdb40000000000000000000000000,0x40495fdb50124809240492024901248092,0x40000,0,0x40000⟩,⟨0x820820800,0x1ffff00000000000000000,0x8882444122209110488824441222091104,0xeefb00000000000000000,0x8882444122208eefb88824441222091104,0x41,0,0x41⟩]
abbrev fn_111 (k : ℕ) (s : St) : Bool := !noptF 51266911168 1208635776 50058275392 0xffffffffffffffffffffffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs_111 : List St := (inpw_111.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffff 0x20820820 0x218628a3 10)).map (fun l => ⟨0, Nat.sub 0x218628a3 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_111 : checkNode 51266911168 1208635776 50058275392 0xffffffffffffffffffffffffffffffffff 0x20820820 0x218628a3 10 [(14176801600,7),(16361779200,8),(46892497600,8),(41886316992,9),(784001920,9)] inpw_111 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_111 : (rs_111).all (fn_111 10) = true := by decide +kernel
lemma sub_111 : SubRefute 51266911168 10 :=
  prove_submat chk_111 (ball_cons sub_106 (ball_cons sub_107 (ball_cons sub_108 (ball_cons sub_90 (ball_cons sub_110 ball_nil))))) ok_111
def inpw_112 : List W := [⟨11,0xff,0x3030303,0xfc,0x30303fc,0,0,0⟩,⟨0x2c0,0xff00,0xc0c0c0c,0xf300,0xc0cf30c,0,0,0⟩,⟨0xb000,0xff0000,0x30303030,0xcf0000,0x30cf3030,0,0,0⟩,⟨0x2c0000,0xff000000,0xc0c0c0c0,0x3f000000,0x3fc0c0c0,0,0,0⟩,⟨0x41041,0xff0000,0x45454545,0xba0000,0x45ba4545,0,0,0⟩,⟨0x82082,0xff00ff00,0x12121212,0xed00ed00,0xed12ed12,0,0,0⟩,⟨0x208208,0xff,0xa8a8a8a8,0x57,0xa8a8a857,0,0,0⟩]
abbrev fn_112 (k : ℕ) (s : St) : Bool := !noptF 2929355 528520 2400835 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs_112 : List St := (inpw_112.sublists.filter (okRoot 0xffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_112 : checkNode 2929355 528520 2400835 0xffffffff 0 0 5 [] inpw_112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_112 : (rs_112).all (fn_112 5) = true := by decide +kernel
lemma sub_112 : SubRefute 2929355 5 :=
  prove_submat chk_112 ball_nil ok_112
def inpw_113 : List W := [⟨0xac0,0x7ff,0x700e01c03807,0x7f8,0x700e01c03ff8,0,0,0⟩,⟨0x2b000,0x1fffff800,0x180300600c018,0x1f9ff3800,0x18031f9ff3818,0,0,0⟩,⟨0xac0000,0xffe00000000,0xe01c0380700e0,0xe3e00000000,0xe0e3e380700e0,0,0,0⟩,⟨0x2b000000,0x7ff00000000000,0x700e01c0380700,0xff00000000000,0xffe01c0380700,0,0,0⟩,⟨0x1041040,0x3ff800,0x12124248490921,0x36f000,0x1212424876f121,0,0,0⟩,⟨0x2082080,0xffe000007ff,0x20841082104208,0xbee000005f7,0x208bee821045f7,0,0,0⟩,⟨0x8208200,0x7ff00000000000,0x520a414829052,0x7ad00000000000,0x7ad0a414829052,0,0,0⟩,⟨0x20820800,0x1ffc00000,0x48490921242484,0xdec00000,0x484908dee42484,0,0,0⟩]
abbrev fn_113 (k : ℕ) (s : St) : Bool := !noptF 732871360 134877312 597994048 0x7fffffffffffff 0 k s.ls s.pz s.ws
abbrev rs_113 : List St := (inpw_113.sublists.filter (okRoot 0x7fffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_113 : checkNode 732871360 134877312 597994048 0x7fffffffffffff 0 0 6 [] inpw_113 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_113 : (rs_113).all (fn_113 6) = true := by decide +kernel
lemma sub_113 : SubRefute 732871360 6 :=
  prove_submat chk_113 ball_nil ok_113
def inpw_114 : List W := [⟨0x23,0x7f,0x3060c183,0x7c,0x3060c1fc,0,0,0⟩,⟨0x8c0,0x3f80,0xc183060c,0x3980,0xc183398c,0,0,0⟩,⟨0x23000,0xfffc000,0x102040810,0xdfbc000,0x10dfbc810,0,0,0⟩,⟨0x8c0000,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0,0,0⟩,⟨0x41041,0x1fc000,0x254a952a5,0x168000,0x254b692a5,0,0,0⟩,⟨0x82082,0x7f0003f80,0x122448912,0x6d0003680,0x6d244b692,0,0,0⟩,⟨0x820820,0xfe0007f,0x489122448,0x6e00037,0x486f22437,0,0,0⟩]
abbrev fn_114 (k : ℕ) (s : St) : Bool := !noptF 9320675 659616 8661059 0x7ffffffff 0 k s.ls s.pz s.ws
abbrev rs_114 : List St := (inpw_114.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_114 : checkNode 9320675 659616 8661059 0x7ffffffff 0 0 6 [] inpw_114 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_114 : (rs_114).all (fn_114 6) = true := by decide +kernel
lemma sub_114 : SubRefute 9320675 6 :=
  prove_submat chk_114 ball_nil ok_114
def inpw_115 : List W := [⟨0x2a,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,⟨0xa80,0x1fc000,0x60c18306,0x1e4000,0x60de4306,0,0,0⟩,⟨0xa80000,0xfe00000,0x183060c18,0xce00000,0x18ce60c18,0,0,0⟩,⟨0x2a000000,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0,0,0⟩,⟨0x2080082,0xfffc000,0x2142850a1,0xbd78000,0x21bd790a1,0,0,0⟩,⟨0x8200208,0x7f000007f,0xa142850a,0x750000075,0x751428575,0,0,0⟩,⟨0x20800820,0x3f80,0x54a952a54,0x1580,0x54a9515d4,0,0,0⟩]
abbrev fn_115 (k : ℕ) (s : St) : Bool := !noptF 715655850 134742184 580913666 0x7ffffffff 0 k s.ls s.pz s.ws
abbrev rs_115 : List St := (inpw_115.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_115 : checkNode 715655850 134742184 580913666 0x7ffffffff 0 0 6 [] inpw_115 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_115 : (rs_115).all (fn_115 6) = true := by decide +kernel
lemma sub_115 : SubRefute 715655850 6 :=
  prove_submat chk_115 ball_nil ok_115
def inpw_116 : List W := [⟨0x2b,0x3ffffff,0xc006003001800c006003,0x3ff9ffc,0xc006003001800fff9ffc,0x41040,0,0x41040⟩,⟨0xac0,0x7ffc000000,0x7003801c00e007003801c,0x7f8c000000,0x7003801c00e7f8c03801c,0x40000000000,0,0x40000000000⟩,⟨0x2b000,0x1ffffff8000000000,0x1800c006003001800c0060,0x1f9ffcf8000000000,0x1800c1f9ffcf81800c0060,0x40000000,0,0x40000000⟩,⟨0xac0000,0x3ffe0000000000000000,0xe007003801c00e00700380,0x38fe0000000000000000,0xe038fe3801c00e00700380,0x1000000000,0,0x1000000000⟩,⟨0x2b000000,0x7ffc0000000000000000000,0x7003801c00e007003801c00,0xffc0000000000000000000,0xfff801c00e007003801c00,0x1000001,0,0x1000001⟩,⟨0x1041041,0xfff8000000000,0x121490a485242921490a485,0xdbd0000000000,0x121490a485dbd121490a485,0x40001000,0,0x40001000⟩,⟨0x2082082,0x3ffe0000007ffc000000,0x20890448224112089044822,0x2fba0000005f74000000,0x208afba8224115f75044822,0,0,0⟩,⟨0x8208208,0x7ffc0000000000000001fff,0x5202901480a40520290148,0x7adc0000000000000001eb7,0x7adc2901480a40520291eb7,0x1000000,0,0x1000000⟩,⟨0x20820820,0x1fff0000003ffe000,0x48424212109084842421210,0xdef0000001bde000,0x4842420def9084841bdf210,0x41,0,0x41⟩]
abbrev fn_116 (k : ℕ) (s : St) : Bool := !noptF 732871403 134877352 597994051 0x7ffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs_116 : List St := (inpw_116.sublists.filter (okRoot 0x7ffffffffffffffffffffff 0x820820820820 0x8208a28a38e3 9)).map (fun l => ⟨0, Nat.sub 0x8208a28a38e3 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_116 : checkNode 732871403 134877352 597994051 0x7ffffffffffffffffffffff 0x820820820820 0x8208a28a38e3 9 [(2929355,6),(187478720,6),(715827840,6),(732871360,7),(9320675,7),(715655850,7),(721599211,9),(732868651,9)] inpw_116 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_116 : (rs_116).all (fn_116 9) = true := by decide +kernel
lemma sub_116 : SubRefute 732871403 9 :=
  prove_submat chk_116 (ball_cons sub_112 (ball_cons sub_79 (ball_cons sub_109 (ball_cons sub_113 (ball_cons sub_114 (ball_cons sub_115 (ball_cons sub_64 (ball_cons sub_71 ball_nil)))))))) ok_116
def inpw_117 : List W := [⟨0x2f,0x1ffffffffffffff,0xc000180003000060000c000180003000060000c000180003,0x1ffff3fffe7fffc,0xc000180003000060000c00018000300007ffff3fffe7fffc,0x1000000000001000000,0,0x1000000000001000000⟩,⟨0xbc0,0x7ffffffffe00000000000000,0x70000e0001c0003800070000e0001c0003800070000e0001c,0x7ffe3fffc600000000000000,0x70000e0001c0003800070000e7ffe3fffc600070000e0001c,0x1001000000000000,0,0x1001000000000000⟩,⟨0x2f000,0xffffffffffffff800000000000000000000000,0x180003000060000c000180003000060000c000180003000060,0xfff3fffe7fffcf800000000000000000000000,0x180003000060fff3fffe7fffcf80060000c000180003000060,0x40000000000000040,0,0x40000000000000040⟩,⟨0xbc0000,0x7ffff00000000000000000000000000000000000000,0x1e0003c00078000f0001e0003c00078000f0001e0003c000780,0x7f87f00000000000000000000000000000000000000,0x1e0003c07f87f00f0001e0003c00078000f0001e0003c000780,0x40041000000001,0,0x40041000000001⟩,⟨0x2f000000,0x3ffff8000000000000000000000000000000000000000000,0x1e0003c00078000f0001e0003c00078000f0001e0003c0007800,0x3c3ff8000000000000000000000000000000000000000000,0x1e003c3ff878000f0001e0003c00078000f0001e0003c0007800,0x40041041000,0,0x40041041000⟩,⟨0xbc0000000,0x1ffffc00000000000000000000000000000000000000000000000,0x1e0003c00078000f0001e0003c00078000f0001e0003c00078000,0x1fffc00000000000000000000000000000000000000000000000,0x1ffffc00078000f0001e0003c00078000f0001e0003c00078000,0x40000000001040041040,0,0x40000000001040041040⟩,⟨0x41041041,0x1ffffc0000000000000000003ffff800000000000000000000000,0x22140442808850110a022140442808850110a02214044280885,0x1fdde80000000000000000003fbbd000000000000000000000000,0x1fdde80442808850110a02217fbbd008850110a02214044280885,0x40040,0,0x40040⟩,⟨0x82082082,0x7ffff0000000000000000000ffffe00000000000000,0x2408848110902212044240884811090221204424088481109022,0x76fdd0000000000000000000edfba00000000000000,0x24088481176fdd1204424088481109022edfba24088481109022,1,0,1⟩,⟨0x104104104,0x1ffffc00007ffff000000000000007ffff,0x4840090801210024200484009080121002420048400908012100,0x1b7bfc00006deff000000000000006deff,0x4840090801210024201b7bfc90806deff242004840090806deff,0x40001040000000000000,0,0x40001040000000000000⟩,⟨0x208208208,0x3ffff8000000000000000000000000000000003ffff80000,0x8092101242024840490809210124202484049080921012420248,0x2fedb8000000000000000000000000000000002fedb80000,0x80922fedba024840490809210124202484049080922fedba0248,0x1001000,0,0x1001000⟩,⟨0x820820820,0xffffe0000000000000000001ffffc000000000,0x11104222084441088821110422208444108882111042220844410,0x777de0000000000000000000eefbc000000000,0x111042220844410777df1104222084441088820eefbe220844410,0x1041040000000,0,0x1041040000000⟩]
abbrev fn_117 (k : ℕ) (s : St) : Bool := !noptF 51266911215 1208635820 50058275395 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 k s.ls s.pz s.ws
abbrev rs_117 : List St := (inpw_117.sublists.filter (okRoot 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 0x8a18628a28e38e38e38e2 12)).map (fun l => ⟨0, Nat.sub 0x8a18628a28e38e38e38e2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_117 : checkNode 51266911215 1208635820 50058275395 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 0x8a18628a28e38e38e38e2 12 [(49073544045,10),(783813550,9),(10385895,9),(12250030,9),(41886316992,9),(3994575,9),(251720655,9),(16106189775,9),(16361779215,10),(46892497643,10),(46903767083,10),(51266718703,11),(51266911168,11),(732871403,10)] inpw_117 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117_p0 : ((rs_117).take 3).all (fn_117 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117_p1 : (((rs_117).drop 3).take 1).all (fn_117 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117_p2 : (((rs_117).drop 4).take 1).all (fn_117 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117_p3 : (((rs_117).drop 5).take 5).all (fn_117 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117_p4 : (((rs_117).drop 10).take 4).all (fn_117 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117_p5 : (((rs_117).drop 14).take 2).all (fn_117 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117_p6 : (((rs_117).drop 16).take 1).all (fn_117 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117_p7 : (((rs_117).drop 17).take 3).all (fn_117 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117_p8 : (((rs_117).drop 20).take 3).all (fn_117 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117_p9 : (((rs_117).drop 23).take 3).all (fn_117 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117_p10 : (((rs_117).drop 26).take 1).all (fn_117 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117_p11 : (((rs_117).drop 27).take 1).all (fn_117 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117_p12 : (((rs_117).drop 28).take 1).all (fn_117 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117_p13 : (((rs_117).drop 29).take 1).all (fn_117 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117_p14 : (((rs_117).drop 30).take 2).all (fn_117 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117_p15 : (((rs_117).drop 32).take 2).all (fn_117 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117_p16 : (((rs_117).drop 34).take 1).all (fn_117 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117_p17 : (((rs_117).drop 35).take 3).all (fn_117 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117_p18 : (((rs_117).drop 38).take 2).all (fn_117 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117_p19 : (((rs_117).drop 40).take 1).all (fn_117 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117_p20 : ((rs_117).drop 41).all (fn_117 12) = true := by decide +kernel
lemma ok_117 : (rs_117).all (fn_117 12) = true :=
  all_first rs_117 (fn_117 12) 3 ok_117_p0 (all_next rs_117 (fn_117 12) 3 1 ok_117_p1 (all_next rs_117 (fn_117 12) 4 1 ok_117_p2 (all_next rs_117 (fn_117 12) 5 5 ok_117_p3 (all_next rs_117 (fn_117 12) 10 4 ok_117_p4 (all_next rs_117 (fn_117 12) 14 2 ok_117_p5 (all_next rs_117 (fn_117 12) 16 1 ok_117_p6 (all_next rs_117 (fn_117 12) 17 3 ok_117_p7 (all_next rs_117 (fn_117 12) 20 3 ok_117_p8 (all_next rs_117 (fn_117 12) 23 3 ok_117_p9 (all_next rs_117 (fn_117 12) 26 1 ok_117_p10 (all_next rs_117 (fn_117 12) 27 1 ok_117_p11 (all_next rs_117 (fn_117 12) 28 1 ok_117_p12 (all_next rs_117 (fn_117 12) 29 1 ok_117_p13 (all_next rs_117 (fn_117 12) 30 2 ok_117_p14 (all_next rs_117 (fn_117 12) 32 2 ok_117_p15 (all_next rs_117 (fn_117 12) 34 1 ok_117_p16 (all_next rs_117 (fn_117 12) 35 3 ok_117_p17 (all_next rs_117 (fn_117 12) 38 2 ok_117_p18 (all_next rs_117 (fn_117 12) 40 1 ok_117_p19 ok_117_p20)))))))))))))))))))
lemma sub_117 : SubRefute 51266911215 12 :=
  prove_submat chk_117 (ball_cons sub_14 (ball_cons sub_89 (ball_cons sub_30 (ball_cons sub_53 (ball_cons sub_90 (ball_cons sub_91 (ball_cons sub_92 (ball_cons sub_93 (ball_cons sub_97 (ball_cons sub_98 (ball_cons sub_99 (ball_cons sub_105 (ball_cons sub_111 (ball_cons sub_116 ball_nil)))))))))))))) ok_117
def inpw_118 : List W := [⟨0x3f,0xfffffffffffffffffff,0x3000060000c000180003000060000c000180003000060000c000180003000060000c000180003,0xffff9ffff3fffe7fffc,0x3000060000c000180003000060000c000180003000060000c000180003ffff9ffff3fffe7fffc,0x40000000,0,0x40000000⟩,⟨0xfc0,0x1ffffffffffffff0000000000000000000,0x1c0003800070000e0001c0003800070000e0001c0003800070000e0001c0003800070000e0001c,0x1fff8ffff1fffe30000000000000000000,0x1c0003800070000e0001c0003800070000e0001c00039fff8ffff1fffe30003800070000e0001c,0x1000000,0,0x1000000⟩,⟨0x3f000,0x1ffffffffffffffffffe000000000000000000000000000000000,0x60000c000180003000060000c000180003000060000c000180003000060000c000180003000060,0x1ffe7fffcffff9ffff3e000000000000000000000000000000000,0x60000c000180003000060000c1ffe7fffcffff9ffff3e00180003000060000c000180003000060,0x1000000000,0,0x1000000000⟩,⟨0xfc0000,0x7ffffffffe0000000000000000000000000000000000000000000000000000,0x78000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c000780,0x7f87fff0fe0000000000000000000000000000000000000000000000000000,0x78000f0001e0003c07f87fff0fe01e0003c00078000f0001e0003c00078000f0001e0003c000780,0x40001,0,0x40001⟩,⟨0x3f000000,0x1fffffffff80000000000000000000000000000000000000000000000000000000000000,0x78000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c0007800,0x1e1fffc3ff80000000000000000000000000000000000000000000000000000000000000,0x78000f001e1fffc3ff878000f0001e0003c00078000f0001e0003c00078000f0001e0003c0007800,0x40,0,0x40⟩,⟨0xfc0000000,0x7ffffffffe00000000000000000000000000000000000000000000000000000000000000000000000,0x78000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000,0x7fff0fffe00000000000000000000000000000000000000000000000000000000000000000000000,0x7fff0ffffe0003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000,0x1000,0,0x1000⟩,⟨0x41041041,0xffffe000000000000000000000000000000000ffffe000000000000000000000000000000000,0x8850110a022140442808850110a022140442808850110a022140442808850110a02214044280885,0xfeef4000000000000000000000000000000000feef4000000000000000000000000000000000,0x885feef4022140442808850110a02214044280885feef4022140442808850110a02214044280885,0x1000,0,0x1000⟩,⟨0x82082082,0xffffe00000000000000000000000000007ffff0000000000000000000,0x90221204424088481109022120442408848110902212044240884811090221204424088481109022,0xedfba000000000000000000000000000076fdd0000000000000000000,0x90221204424088481109022edfba240884811090221204424088481176fdd1204424088481109022,1,0,1⟩,⟨0x104104104,0x7ffff0000000003ffff80000000000000000007ffff,0x121002420048400908012100242004840090801210024200484009080121002420048400908012100,0x6deff00000000036f7f80000000000000000006deff,0x121002420048400908012100242004840090806deff24200484036f7f92100242004840090806deff,0x1040000,0,0x1040000⟩,⟨0x208208208,0x3ffff80000000000000000000000000000000000000000000000000003ffff80000,0x202484049080921012420248404908092101242024840490809210124202484049080921012420248,0x2fedb80000000000000000000000000000000000000000000000000002fedb80000,0x202484049080922fedba0248404908092101242024840490809210124202484049080922fedba0248,0x40,0,0x40⟩,⟨0x410410410,0x7ffff00001ffffc00007ffff0000000003ffff8000000001ffffc00000000000001ffffc000000000,0,0x7ffff00001ffffc00007ffff0000000003ffff8000000001ffffc00000000000001ffffc000000000,0x7ffff00001ffffc00007ffff0000000003ffff8000000001ffffc00000000000001ffffc000000000,0x40000000000,0,0x40000000000⟩,⟨0x820820820,0x1ffffc0000000000000000000000000000ffffe00000000000000,0x444108882111042220844410888211104222084441088821110422208444108882111042220844410,0xeefbc0000000000000000000000000000777de00000000000000,0x44410888211104222084441088820eefbe2208444108882111042220844410777df11042220844410,0x1040000000,0,0x1040000000⟩]
abbrev fn_118 (k : ℕ) (s : St) : Bool := !noptF 68719476735 18661201340 50058275395 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs_118 : List St := (inpw_118.sublists.filter (okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 0x8228a28a28a2 13)).map (fun l => ⟨0, Nat.sub 0x8228a28a28a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_118 : checkNode 68719476735 18661201340 50058275395 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 0x8228a28a28a2 13 [(66521915261,11),(59070447095,11),(1056698302,11),(64340868859,11),(64356331579,11),(33814345664,11),(33814218719,11),(51266911215,13)] inpw_118 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_118 : (rs_118).all (fn_118 13) = true := by decide +kernel
lemma sub_118 : SubRefute 68719476735 13 :=
  prove_submat chk_118 (ball_cons sub_19 (ball_cons sub_38 (ball_cons sub_61 (ball_cons sub_68 (ball_cons sub_75 (ball_cons sub_82 (ball_cons sub_88 (ball_cons sub_117 ball_nil)))))))) ok_118
lemma main_refute : SubRefute CELL_FULL 13 := sub_118

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (18661201340 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
end PEqualNP.Outside.V_meta_124958__k14.Bounds

namespace PEqualNP.Outside.V_meta_124958__k14.Wit
open PEqualNP.CircuitLowerBounds
def wit : Circuit := ⟨[⟨GateOp.or, [9, 1]⟩,
    ⟨GateOp.or, [7, 0]⟩,
    ⟨GateOp.or, [8, 13]⟩,
    ⟨GateOp.or, [14, 4]⟩,
    ⟨GateOp.or, [8, 3]⟩,
    ⟨GateOp.and, [12, 15]⟩,
    ⟨GateOp.or, [13, 2]⟩,
    ⟨GateOp.or, [10, 17]⟩,
    ⟨GateOp.or, [11, 16]⟩,
    ⟨GateOp.and, [20, 18]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [21, 19]⟩,
    ⟨GateOp.and, [6, 22]⟩,
    ⟨GateOp.or, [23, 24]⟩], 25⟩
lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide
end PEqualNP.Outside.V_meta_124958__k14.Wit

open PEqualNP.Outside.V_meta_124958__k14.Wit in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.V_meta_124958__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 18661201340 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 18661201340 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  constructor
  · exact ⟨wit, legal, earlier, by decide, by decide, by decide +kernel⟩
  · intro C hfan hback _ hrep
    by_contra hlt
    exact PEqualNP.Outside.V_meta_124958__k14.Bounds.refute_core C
      (fun g hg => ⟨(hfan g hg).1, (hfan g hg).2⟩) (by omega) hrep
