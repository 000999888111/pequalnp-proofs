import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123933__k12_aux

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
def TARGET_FULL : ℕ := 21612014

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
lemma hGOAL_eq : enc (allCells.map (fun p => (21612014 : ℕ).testBit (5 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

abbrev fnN (M t ng m60 g k : ℕ) (s : St) : Bool := !noptF M t ng m60 g k s.ls s.pz s.ws
abbrev rsN (m60 g bi k : ℕ) (iw : List W) : List St := (iw.sublists.filter (okRoot m60 g bi k)).map (fun l => ⟨0, Nat.sub bi (sumC l), l⟩)

def m0 : ℕ := 0xfffff
def w0 : List W := [⟨19,0xf,0x33333,0xc,0x3333c,0x0,0x0,0x0⟩,⟨608,0xff0,0x44444,0xbb0,0x44bb4,0x0,0x0,0x0⟩,⟨19456,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨1057,0xf0f0,0x11111,0xe0e0,0x1e1e1,0x0,0x0,0x0⟩,⟨2114,0xf0f,0x88888,0x707,0x88787,0x0,0x0,0x0⟩,⟨16912,0xf0000,0x66666,0x90000,0x96666,0x0,0x0,0x0⟩]
abbrev f0 := fnN 20083 17506 2577 m0 0
abbrev r0 := rsN m0 0 0 5 w0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c0 : checkNode 20083 17506 2577 m0 0 0 5 [] w0 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o0 : (r0).all (f0 5) = true := by decide +kernel
lemma s0 : SubRefute 20083 5 := prove_submat c0 ball_nil o0
def m1 : ℕ := 0xfffff
def w1 : List W := [⟨21,0xf,0x33333,0xc,0x3333c,0x0,0x0,0x0⟩,⟨672,0xff0,0x44444,0xbb0,0x44bb4,0x0,0x0,0x0⟩,⟨21504,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨1057,0xf0f0,0x11111,0xe0e0,0x1e1e1,0x0,0x0,0x0⟩,⟨4228,0xf0f,0x88888,0x707,0x88787,0x0,0x0,0x0⟩,⟨16912,0xf0000,0x66666,0x90000,0x96666,0x0,0x0,0x0⟩]
abbrev f1 := fnN 22197 17572 4625 m1 0
abbrev r1 := rsN m1 0 0 5 w1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c1 : checkNode 22197 17572 4625 m1 0 0 5 [] w1 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o1 : (r1).all (f1 5) = true := by decide +kernel
lemma s1 : SubRefute 22197 5 := prove_submat c1 ball_nil o1
def m2 : ℕ := 0xfffff
def w2 : List W := [⟨25,0xf,0x33333,0xc,0x3333c,0x0,0x0,0x0⟩,⟨800,0xff0,0x44444,0xbb0,0x44bb4,0x0,0x0,0x0⟩,⟨25600,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨1057,0xf0f0,0x11111,0xe0e0,0x1e1e1,0x0,0x0,0x0⟩,⟨8456,0xf0f,0x88888,0x707,0x88787,0x0,0x0,0x0⟩,⟨16912,0xf0000,0x66666,0x90000,0x96666,0x0,0x0,0x0⟩]
abbrev f2 := fnN 26425 17704 8721 m2 0
abbrev r2 := rsN m2 0 0 5 w2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c2 : checkNode 26425 17704 8721 m2 0 0 5 [] w2 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o2 : (r2).all (f2 5) = true := by decide +kernel
lemma s2 : SubRefute 26425 5 := prove_submat c2 ball_nil o2
def m3 : ℕ := 0xfffff
def w3 : List W := [⟨21,0xf,0x33333,0xc,0x3333c,0x0,0x0,0x0⟩,⟨672,0xff0,0x44444,0xbb0,0x44bb4,0x0,0x0,0x0⟩,⟨688128,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨32801,0xf0f0,0x11111,0xe0e0,0x1e1e1,0x0,0x0,0x0⟩,⟨131204,0xf0f,0x88888,0x707,0x88787,0x0,0x0,0x0⟩,⟨524816,0xf0000,0x66666,0x90000,0x96666,0x0,0x0,0x0⟩]
abbrev f3 := fnN 688821 557220 131601 m3 0
abbrev r3 := rsN m3 0 0 5 w3
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c3 : checkNode 688821 557220 131601 m3 0 0 5 [] w3 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o3 : (r3).all (f3 5) = true := by decide +kernel
lemma s3 : SubRefute 688821 5 := prove_submat c3 ball_nil o3
def m4 : ℕ := 0xfffff
def w4 : List W := [⟨25,0xf,0x33333,0xc,0x3333c,0x0,0x0,0x0⟩,⟨800,0xff0,0x44444,0xbb0,0x44bb4,0x0,0x0,0x0⟩,⟨819200,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨32801,0xf0f0,0x11111,0xe0e0,0x1e1e1,0x0,0x0,0x0⟩,⟨262408,0xf0f,0x88888,0x707,0x88787,0x0,0x0,0x0⟩,⟨524816,0xf0000,0x66666,0x90000,0x96666,0x0,0x0,0x0⟩]
abbrev f4 := fnN 820025 557352 262673 m4 0
abbrev r4 := rsN m4 0 0 5 w4
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c4 : checkNode 820025 557352 262673 m4 0 0 5 [] w4 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o4 : (r4).all (f4 5) = true := by decide +kernel
lemma s4 : SubRefute 820025 5 := prove_submat c4 ball_nil o4
def m5 : ℕ := 0xfffff
def w5 : List W := [⟨7,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨7168,0xf00,0x66666,0x900,0x66966,0x0,0x0,0x0⟩,⟨229376,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨33793,0xff00,0x11111,0xee00,0x1ee11,0x0,0x0,0x0⟩,⟨67586,0xf000f,0x22222,0xd000d,0xd222d,0x0,0x0,0x0⟩,⟨135172,0xf0,0xccccc,0x30,0xccc3c,0x0,0x0,0x0⟩]
abbrev f5 := fnN 236551 99334 137217 m5 0
abbrev r5 := rsN m5 0 0 5 w5
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c5 : checkNode 236551 99334 137217 m5 0 0 5 [] w5 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o5 : (r5).all (f5 5) = true := by decide +kernel
lemma s5 : SubRefute 236551 5 := prove_submat c5 ball_nil o5
def m6 : ℕ := 0xfffff
def w6 : List W := [⟨11,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨11264,0xf00,0x66666,0x900,0x66966,0x0,0x0,0x0⟩,⟨360448,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨33793,0xff00,0x11111,0xee00,0x1ee11,0x0,0x0,0x0⟩,⟨67586,0xf000f,0x22222,0xd000d,0xd222d,0x0,0x0,0x0⟩,⟨270344,0xf0,0xccccc,0x30,0xccc3c,0x0,0x0,0x0⟩]
abbrev f6 := fnN 371723 99338 272385 m6 0
abbrev r6 := rsN m6 0 0 5 w6
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c6 : checkNode 371723 99338 272385 m6 0 0 5 [] w6 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o6 : (r6).all (f6 5) = true := by decide +kernel
lemma s6 : SubRefute 371723 5 := prove_submat c6 ball_nil o6
def m7 : ℕ := 0xfffff
def w7 : List W := [⟨22,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨22528,0xf00,0x66666,0x900,0x66966,0x0,0x0,0x0⟩,⟨720896,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨67586,0xf00f,0x22222,0xd00d,0x2d22d,0x0,0x0,0x0⟩,⟨135172,0xf0,0xccccc,0x30,0xccc3c,0x0,0x0,0x0⟩,⟨540688,0xf0f00,0x11111,0xe0e00,0xe1e11,0x0,0x0,0x0⟩]
abbrev f7 := fnN 743446 606214 137232 m7 0
abbrev r7 := rsN m7 0 0 5 w7
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c7 : checkNode 743446 606214 137232 m7 0 0 5 [] w7 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o7 : (r7).all (f7 5) = true := by decide +kernel
lemma s7 : SubRefute 743446 5 := prove_submat c7 ball_nil o7
def m8 : ℕ := 0xfffff
def w8 : List W := [⟨26,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨26624,0xf00,0x66666,0x900,0x66966,0x0,0x0,0x0⟩,⟨851968,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨67586,0xf00f,0x22222,0xd00d,0x2d22d,0x0,0x0,0x0⟩,⟨270344,0xf0,0xccccc,0x30,0xccc3c,0x0,0x0,0x0⟩,⟨540688,0xf0f00,0x11111,0xe0e00,0xe1e11,0x0,0x0,0x0⟩]
abbrev f8 := fnN 878618 606218 272400 m8 0
abbrev r8 := rsN m8 0 0 5 w8
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c8 : checkNode 878618 606218 272400 m8 0 0 5 [] w8 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o8 : (r8).all (f8 5) = true := by decide +kernel
lemma s8 : SubRefute 878618 5 := prove_submat c8 ball_nil o8
def m9 : ℕ := 0xfffff
def w9 : List W := [⟨704,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨22528,0xf00,0x66666,0x900,0x66966,0x0,0x0,0x0⟩,⟨720896,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨67648,0xf00f,0x22222,0xd00d,0x2d22d,0x0,0x0,0x0⟩,⟨135296,0xf0,0xccccc,0x30,0xccc3c,0x0,0x0,0x0⟩,⟨541184,0xf0f00,0x11111,0xe0e00,0xe1e11,0x0,0x0,0x0⟩]
abbrev f9 := fnN 744128 606400 137728 m9 0
abbrev r9 := rsN m9 0 0 5 w9
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c9 : checkNode 744128 606400 137728 m9 0 0 5 [] w9 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o9 : (r9).all (f9 5) = true := by decide +kernel
lemma s9 : SubRefute 744128 5 := prove_submat c9 ball_nil o9
def m10 : ℕ := 0xfffff
def w10 : List W := [⟨832,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨26624,0xf00,0x66666,0x900,0x66966,0x0,0x0,0x0⟩,⟨851968,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨67648,0xf00f,0x22222,0xd00d,0x2d22d,0x0,0x0,0x0⟩,⟨270592,0xf0,0xccccc,0x30,0xccc3c,0x0,0x0,0x0⟩,⟨541184,0xf0f00,0x11111,0xe0e00,0xe1e11,0x0,0x0,0x0⟩]
abbrev f10 := fnN 879424 606528 272896 m10 0
abbrev r10 := rsN m10 0 0 5 w10
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c10 : checkNode 879424 606528 272896 m10 0 0 5 [] w10 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o10 : (r10).all (f10 5) = true := by decide +kernel
lemma s10 : SubRefute 879424 5 := prove_submat c10 ball_nil o10
def m11 : ℕ := 0xfffff
def w11 : List W := [⟨19,0x1f,0x18c63,0x1c,0x18c7c,0x0,0x0,0x0⟩,⟨608,0x7fe0,0x21084,0x6f60,0x26f64,0x0,0x0,0x0⟩,⟨19922944,0xf8000,0xc6318,0x38000,0x3e318,0x0,0x0,0x0⟩,⟨1048609,0x3e0,0x4a529,0x2c0,0x4a6c9,0x0,0x0,0x0⟩,⟨2097218,0x7c1f,0x84210,0x3c0f,0x83e0f,0x0,0x0,0x0⟩,⟨16777744,0xf8000,0x318c6,0xc8000,0xc98c6,0x0,0x0,0x0⟩]
abbrev f11 := fnN 19923571 16777314 3146257 m11 0
abbrev r11 := rsN m11 0 0 5 w11
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c11 : checkNode 19923571 16777314 3146257 m11 0 0 5 [] w11 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o11 : (r11).all (f11 5) = true := by decide +kernel
lemma s11 : SubRefute 19923571 5 := prove_submat c11 ball_nil o11
def m12 : ℕ := 0xfffff
def w12 : List W := [⟨25,0x1f,0x18c63,0x1c,0x18c7c,0x0,0x0,0x0⟩,⟨800,0x7fe0,0x21084,0x6f60,0x26f64,0x0,0x0,0x0⟩,⟨26214400,0xf8000,0xc6318,0x38000,0x3e318,0x0,0x0,0x0⟩,⟨1048609,0x3e0,0x4a529,0x2c0,0x4a6c9,0x0,0x0,0x0⟩,⟨8388872,0x7c1f,0x84210,0x3c0f,0x83e0f,0x0,0x0,0x0⟩,⟨16777744,0xf8000,0x318c6,0xc8000,0xc98c6,0x0,0x0,0x0⟩]
abbrev f12 := fnN 26215225 16777512 9437713 m12 0
abbrev r12 := rsN m12 0 0 5 w12
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c12 : checkNode 26215225 16777512 9437713 m12 0 0 5 [] w12 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o12 : (r12).all (f12 5) = true := by decide +kernel
lemma s12 : SubRefute 26215225 5 := prove_submat c12 ball_nil o12
def m13 : ℕ := 0xfffff
def w13 : List W := [⟨7,0x3ff,0x8421,0x3de,0x87de,0x0,0x0,0x0⟩,⟨7168,0x7c00,0x318c6,0x6400,0x364c6,0x0,0x0,0x0⟩,⟨7340032,0xf8000,0xc6318,0x38000,0x3e318,0x0,0x0,0x0⟩,⟨1049601,0x7c00,0x4a529,0x5800,0x4d929,0x0,0x0,0x0⟩,⟨2099202,0x1f,0x94a52,0xd,0x94a4d,0x0,0x0,0x0⟩,⟨4198404,0xf83e0,0x21084,0xd8360,0xd9364,0x0,0x0,0x0⟩]
abbrev f13 := fnN 7347207 4195334 3151873 m13 0
abbrev r13 := rsN m13 0 0 5 w13
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c13 : checkNode 7347207 4195334 3151873 m13 0 0 5 [] w13 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o13 : (r13).all (f13 5) = true := by decide +kernel
lemma s13 : SubRefute 7347207 5 := prove_submat c13 ball_nil o13
def m14 : ℕ := 0xfffff
def w14 : List W := [⟨13,0x3ff,0x8421,0x3de,0x87de,0x0,0x0,0x0⟩,⟨13312,0x7c00,0x318c6,0x6400,0x364c6,0x0,0x0,0x0⟩,⟨13631488,0xf8000,0xc6318,0x38000,0x3e318,0x0,0x0,0x0⟩,⟨1049601,0x7c00,0x4a529,0x5800,0x4d929,0x0,0x0,0x0⟩,⟨4198404,0xf801f,0x10842,0xe801d,0xe885d,0x0,0x0,0x0⟩,⟨8396808,0x3e0,0xa5294,0x160,0xa5174,0x0,0x0,0x0⟩]
abbrev f14 := fnN 13644813 4195340 9449473 m14 0
abbrev r14 := rsN m14 0 0 5 w14
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c14 : checkNode 13644813 4195340 9449473 m14 0 0 5 [] w14 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o14 : (r14).all (f14 5) = true := by decide +kernel
lemma s14 : SubRefute 13644813 5 := prove_submat c14 ball_nil o14
def m15 : ℕ := 0xfffff
def w15 : List W := [⟨19,0x1f,0x18c63,0x1c,0x18c7c,0x0,0x0,0x0⟩,⟨19456,0x7fe0,0x21084,0x6f60,0x26f64,0x0,0x0,0x0⟩,⟨19922944,0xf8000,0xc6318,0x38000,0x3e318,0x0,0x0,0x0⟩,⟨1049601,0x3e0,0x4a529,0x2c0,0x4a6c9,0x0,0x0,0x0⟩,⟨2099202,0x1f,0xa5294,0xb,0xa528b,0x0,0x0,0x0⟩,⟨16793616,0xffc00,0x10842,0xef400,0xef442,0x0,0x0,0x0⟩]
abbrev f15 := fnN 19942419 16794626 3147793 m15 0
abbrev r15 := rsN m15 0 0 5 w15
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c15 : checkNode 19942419 16794626 3147793 m15 0 0 5 [] w15 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o15 : (r15).all (f15 5) = true := by decide +kernel
lemma s15 : SubRefute 19942419 5 := prove_submat c15 ball_nil o15
def m16 : ℕ := 0xfffff
def w16 : List W := [⟨21,0xf,0x33333,0xc,0x3333c,0x0,0x0,0x0⟩,⟨21504,0xff0,0x44444,0xbb0,0x44bb4,0x0,0x0,0x0⟩,⟨22020096,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨1049601,0xf0,0x99999,0x60,0x99969,0x0,0x0,0x0⟩,⟨4198404,0xf00f,0x44444,0xb00b,0x4b44b,0x0,0x0,0x0⟩,⟨16793616,0xf0f00,0x22222,0xd0d00,0xd2d22,0x0,0x0,0x0⟩]
abbrev f16 := fnN 22041621 20988932 1052689 m16 0
abbrev r16 := rsN m16 0 0 5 w16
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c16 : checkNode 22041621 20988932 1052689 m16 0 0 5 [] w16 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o16 : (r16).all (f16 5) = true := by decide +kernel
lemma s16 : SubRefute 22041621 5 := prove_submat c16 ball_nil o16
def m17 : ℕ := 0xfffff
def w17 : List W := [⟨22,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨22528,0xf00,0x66666,0x900,0x66966,0x0,0x0,0x0⟩,⟨23068672,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨2099202,0xf,0xaaaaa,0x5,0xaaaa5,0x0,0x0,0x0⟩,⟨4198404,0xf0f0,0x44444,0xb0b0,0x4b4b4,0x0,0x0,0x0⟩,⟨16793616,0xf0f00,0x11111,0xe0e00,0xe1e11,0x0,0x0,0x0⟩]
abbrev f17 := fnN 23091222 20987910 2103312 m17 0
abbrev r17 := rsN m17 0 0 5 w17
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c17 : checkNode 23091222 20987910 2103312 m17 0 0 5 [] w17 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o17 : (r17).all (f17 5) = true := by decide +kernel
lemma s17 : SubRefute 23091222 5 := prove_submat c17 ball_nil o17
def m18 : ℕ := 0xfffff
def w18 : List W := [⟨25,0x1f,0x18c63,0x1c,0x18c7c,0x0,0x0,0x0⟩,⟨25600,0x7fe0,0x21084,0x6f60,0x26f64,0x0,0x0,0x0⟩,⟨26214400,0xf8000,0xc6318,0x38000,0x3e318,0x0,0x0,0x0⟩,⟨1049601,0x3e0,0x4a529,0x2c0,0x4a6c9,0x0,0x0,0x0⟩,⟨8396808,0x1f,0xa5294,0xb,0xa528b,0x0,0x0,0x0⟩,⟨16793616,0xffc00,0x10842,0xef400,0xef442,0x0,0x0,0x0⟩]
abbrev f18 := fnN 26240025 16794632 9445393 m18 0
abbrev r18 := rsN m18 0 0 5 w18
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c18 : checkNode 26240025 16794632 9445393 m18 0 0 5 [] w18 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o18 : (r18).all (f18 5) = true := by decide +kernel
lemma s18 : SubRefute 26240025 5 := prove_submat c18 ball_nil o18
def m19 : ℕ := 0xfffff
def w19 : List W := [⟨28,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨28672,0xf00,0x66666,0x900,0x66966,0x0,0x0,0x0⟩,⟨29360128,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨4198404,0xf00f,0x22222,0xd00d,0x2d22d,0x0,0x0,0x0⟩,⟨8396808,0xf0,0xccccc,0x30,0xccc3c,0x0,0x0,0x0⟩,⟨16793616,0xf0f00,0x11111,0xe0e00,0xe1e11,0x0,0x0,0x0⟩]
abbrev f19 := fnN 29388828 20987916 8400912 m19 0
abbrev r19 := rsN m19 0 0 5 w19
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c19 : checkNode 29388828 20987916 8400912 m19 0 0 5 [] w19 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o19 : (r19).all (f19 5) = true := by decide +kernel
lemma s19 : SubRefute 29388828 5 := prove_submat c19 ball_nil o19
def m20 : ℕ := 0xfffff
def w20 : List W := [⟨608,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨19456,0xff00,0x22222,0xdd00,0x2dd22,0x0,0x0,0x0⟩,⟨19922944,0xf0000,0xccccc,0x30000,0x3cccc,0x0,0x0,0x0⟩,⟨1049632,0xf0f,0x44444,0xb0b,0x44b4b,0x0,0x0,0x0⟩,⟨2099264,0xf0,0xaaaaa,0x50,0xaaa5a,0x0,0x0,0x0⟩,⟨16794112,0xff000,0x11111,0xee000,0xee111,0x0,0x0,0x0⟩]
abbrev f20 := fnN 19943008 16794720 3148288 m20 0
abbrev r20 := rsN m20 0 0 5 w20
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c20 : checkNode 19943008 16794720 3148288 m20 0 0 5 [] w20 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o20 : (r20).all (f20 5) = true := by decide +kernel
lemma s20 : SubRefute 19943008 5 := prove_submat c20 ball_nil o20
def m21 : ℕ := 0x3ffff
def w21 : List W := [⟨672,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨21504,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨22020096,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨1049632,0x1c7,0x24924,0xc3,0x248e3,0x0,0x0,0x0⟩,⟨4198528,0x7038,0x12492,0x5028,0x154aa,0x0,0x0,0x0⟩,⟨16794112,0x38e00,0x9249,0x30c00,0x31c49,0x0,0x0,0x0⟩]
abbrev f21 := fnN 22042272 20989088 1053184 m21 0
abbrev r21 := rsN m21 0 0 5 w21
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c21 : checkNode 22042272 20989088 1053184 m21 0 0 5 [] w21 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o21 : (r21).all (f21 5) = true := by decide +kernel
lemma s21 : SubRefute 22042272 5 := prove_submat c21 ball_nil o21
def m22 : ℕ := 0xfffff
def w22 : List W := [⟨704,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨22528,0xf00,0x66666,0x900,0x66966,0x0,0x0,0x0⟩,⟨23068672,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨2099264,0xf,0xaaaaa,0x5,0xaaaa5,0x0,0x0,0x0⟩,⟨4198528,0xf0f0,0x44444,0xb0b0,0x4b4b4,0x0,0x0,0x0⟩,⟨16794112,0xf0f00,0x11111,0xe0e00,0xe1e11,0x0,0x0,0x0⟩]
abbrev f22 := fnN 23091904 20988096 2103808 m22 0
abbrev r22 := rsN m22 0 0 5 w22
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c22 : checkNode 23091904 20988096 2103808 m22 0 0 5 [] w22 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o22 : (r22).all (f22 5) = true := by decide +kernel
lemma s22 : SubRefute 23091904 5 := prove_submat c22 ball_nil o22
def m23 : ℕ := 0xfffff
def w23 : List W := [⟨800,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨25600,0xff00,0x22222,0xdd00,0x2dd22,0x0,0x0,0x0⟩,⟨26214400,0xf0000,0xccccc,0x30000,0x3cccc,0x0,0x0,0x0⟩,⟨1049632,0xf0f,0x44444,0xb0b,0x44b4b,0x0,0x0,0x0⟩,⟨8397056,0xf0,0xaaaaa,0x50,0xaaa5a,0x0,0x0,0x0⟩,⟨16794112,0xff000,0x11111,0xee000,0xee111,0x0,0x0,0x0⟩]
abbrev f23 := fnN 26240800 16794912 9445888 m23 0
abbrev r23 := rsN m23 0 0 5 w23
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c23 : checkNode 26240800 16794912 9445888 m23 0 0 5 [] w23 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o23 : (r23).all (f23 5) = true := by decide +kernel
lemma s23 : SubRefute 26240800 5 := prove_submat c23 ball_nil o23
def m24 : ℕ := 0xfffff
def w24 : List W := [⟨896,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨28672,0xf00,0x66666,0x900,0x66966,0x0,0x0,0x0⟩,⟨29360128,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨4198528,0xf00f,0x22222,0xd00d,0x2d22d,0x0,0x0,0x0⟩,⟨8397056,0xf0,0xccccc,0x30,0xccc3c,0x0,0x0,0x0⟩,⟨16794112,0xf0f00,0x11111,0xe0e00,0xe1e11,0x0,0x0,0x0⟩]
abbrev f24 := fnN 29389696 20988288 8401408 m24 0
abbrev r24 := rsN m24 0 0 5 w24
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c24 : checkNode 29389696 20988288 8401408 m24 0 0 5 [] w24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o24 : (r24).all (f24 5) = true := by decide +kernel
lemma s24 : SubRefute 29389696 5 := prove_submat c24 ball_nil o24
def m25 : ℕ := 0xfffff
def w25 : List W := [⟨7,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨229376,0xff00,0x22222,0xdd00,0x2dd22,0x0,0x0,0x0⟩,⟨7340032,0xf0000,0xccccc,0x30000,0x3cccc,0x0,0x0,0x0⟩,⟨1081345,0xf00,0x55555,0xa00,0x55a55,0x0,0x0,0x0⟩,⟨2162690,0xf00f,0x88888,0x7007,0x87887,0x0,0x0,0x0⟩,⟨4325380,0xf00f0,0x22222,0xd00d0,0xd22d2,0x0,0x0,0x0⟩]
abbrev f25 := fnN 7569415 4292614 3276801 m25 0
abbrev r25 := rsN m25 0 0 5 w25
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c25 : checkNode 7569415 4292614 3276801 m25 0 0 5 [] w25 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o25 : (r25).all (f25 5) = true := by decide +kernel
lemma s25 : SubRefute 7569415 5 := prove_submat c25 ball_nil o25
def m26 : ℕ := 0xfffff
def w26 : List W := [⟨13,0x3ff,0x8421,0x3de,0x87de,0x0,0x0,0x0⟩,⟨425984,0x7c00,0x318c6,0x6400,0x364c6,0x0,0x0,0x0⟩,⟨13631488,0xf8000,0xc6318,0x38000,0x3e318,0x0,0x0,0x0⟩,⟨1081345,0x7c00,0x4a529,0x5800,0x4d929,0x0,0x0,0x0⟩,⟨4325380,0xf801f,0x10842,0xe801d,0xe885d,0x0,0x0,0x0⟩,⟨8650760,0x3e0,0xa5294,0x160,0xa5174,0x0,0x0,0x0⟩]
abbrev f26 := fnN 14057485 4227084 9830401 m26 0
abbrev r26 := rsN m26 0 0 5 w26
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c26 : checkNode 14057485 4227084 9830401 m26 0 0 5 [] w26 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o26 : (r26).all (f26 5) = true := by decide +kernel
lemma s26 : SubRefute 14057485 5 := prove_submat c26 ball_nil o26
def m27 : ℕ := 0xfffff
def w27 : List W := [⟨21,0xf,0x33333,0xc,0x3333c,0x0,0x0,0x0⟩,⟨688128,0xff0,0x44444,0xbb0,0x44bb4,0x0,0x0,0x0⟩,⟨22020096,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨1081345,0xf0,0x99999,0x60,0x99969,0x0,0x0,0x0⟩,⟨4325380,0xf00f,0x44444,0xb00b,0x4b44b,0x0,0x0,0x0⟩,⟨17301520,0xf0f00,0x22222,0xd0d00,0xd2d22,0x0,0x0,0x0⟩]
abbrev f27 := fnN 22708245 21528580 1179665 m27 0
abbrev r27 := rsN m27 0 0 5 w27
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c27 : checkNode 22708245 21528580 1179665 m27 0 0 5 [] w27 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o27 : (r27).all (f27 5) = true := by decide +kernel
lemma s27 : SubRefute 22708245 5 := prove_submat c27 ball_nil o27
def m28 : ℕ := 0x3ffff
def w28 : List W := [⟨22,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨720896,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨23068672,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨2162690,0x1c7,0x24924,0xc3,0x248e3,0x0,0x0,0x0⟩,⟨4325380,0x7038,0x12492,0x5028,0x154aa,0x0,0x0,0x0⟩,⟨17301520,0x38e00,0x9249,0x30c00,0x31c49,0x0,0x0,0x0⟩]
abbrev f28 := fnN 23789590 21561350 2228240 m28 0
abbrev r28 := rsN m28 0 0 5 w28
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c28 : checkNode 23789590 21561350 2228240 m28 0 0 5 [] w28 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o28 : (r28).all (f28 5) = true := by decide +kernel
lemma s28 : SubRefute 23789590 5 := prove_submat c28 ball_nil o28
def m29 : ℕ := 0xfffff
def w29 : List W := [⟨25,0x1f,0x18c63,0x1c,0x18c7c,0x0,0x0,0x0⟩,⟨819200,0x7fe0,0x21084,0x6f60,0x26f64,0x0,0x0,0x0⟩,⟨26214400,0xf8000,0xc6318,0x38000,0x3e318,0x0,0x0,0x0⟩,⟨1081345,0x3e0,0x4a529,0x2c0,0x4a6c9,0x0,0x0,0x0⟩,⟨8650760,0x1f,0xa5294,0xb,0xa528b,0x0,0x0,0x0⟩,⟨17301520,0xffc00,0x10842,0xef400,0xef442,0x0,0x0,0x0⟩]
abbrev f29 := fnN 27033625 17334280 9699345 m29 0
abbrev r29 := rsN m29 0 0 5 w29
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c29 : checkNode 27033625 17334280 9699345 m29 0 0 5 [] w29 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o29 : (r29).all (f29 5) = true := by decide +kernel
lemma s29 : SubRefute 27033625 5 := prove_submat c29 ball_nil o29
def m30 : ℕ := 0xfffff
def w30 : List W := [⟨26,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨851968,0xff00,0x22222,0xdd00,0x2dd22,0x0,0x0,0x0⟩,⟨27262976,0xf0000,0xccccc,0x30000,0x3cccc,0x0,0x0,0x0⟩,⟨2162690,0xf0f,0x44444,0xb0b,0x44b4b,0x0,0x0,0x0⟩,⟨8650760,0xf0,0xaaaaa,0x50,0xaaa5a,0x0,0x0,0x0⟩,⟨17301520,0xff000,0x11111,0xee000,0xee111,0x0,0x0,0x0⟩]
abbrev f30 := fnN 28114970 17367050 10747920 m30 0
abbrev r30 := rsN m30 0 0 5 w30
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c30 : checkNode 28114970 17367050 10747920 m30 0 0 5 [] w30 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o30 : (r30).all (f30 5) = true := by decide +kernel
lemma s30 : SubRefute 28114970 5 := prove_submat c30 ball_nil o30
def m31 : ℕ := 0xfffff
def w31 : List W := [⟨28,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨917504,0xf00,0x66666,0x900,0x66966,0x0,0x0,0x0⟩,⟨29360128,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨4325380,0xf00f,0x22222,0xd00d,0x2d22d,0x0,0x0,0x0⟩,⟨8650760,0xf0,0xccccc,0x30,0xccc3c,0x0,0x0,0x0⟩,⟨17301520,0xf0f00,0x11111,0xe0e00,0xe1e11,0x0,0x0,0x0⟩]
abbrev f31 := fnN 30277660 21495820 8781840 m31 0
abbrev r31 := rsN m31 0 0 5 w31
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c31 : checkNode 30277660 21495820 8781840 m31 0 0 5 [] w31 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o31 : (r31).all (f31 5) = true := by decide +kernel
lemma s31 : SubRefute 30277660 5 := prove_submat c31 ball_nil o31
def m32 : ℕ := 0x3ffff
def w32 : List W := [⟨672,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨688128,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨22020096,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨1081376,0x1c7,0x24924,0xc3,0x248e3,0x0,0x0,0x0⟩,⟨4325504,0x7038,0x12492,0x5028,0x154aa,0x0,0x0,0x0⟩,⟨17302016,0x38e00,0x9249,0x30c00,0x31c49,0x0,0x0,0x0⟩]
abbrev f32 := fnN 22708896 21528736 1180160 m32 0
abbrev r32 := rsN m32 0 0 5 w32
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c32 : checkNode 22708896 21528736 1180160 m32 0 0 5 [] w32 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o32 : (r32).all (f32 5) = true := by decide +kernel
lemma s32 : SubRefute 22708896 5 := prove_submat c32 ball_nil o32
def m33 : ℕ := 0x3ffff
def w33 : List W := [⟨704,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨720896,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨23068672,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨2162752,0x1c7,0x24924,0xc3,0x248e3,0x0,0x0,0x0⟩,⟨4325504,0x7038,0x12492,0x5028,0x154aa,0x0,0x0,0x0⟩,⟨17302016,0x38e00,0x9249,0x30c00,0x31c49,0x0,0x0,0x0⟩]
abbrev f33 := fnN 23790272 21561536 2228736 m33 0
abbrev r33 := rsN m33 0 0 5 w33
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c33 : checkNode 23790272 21561536 2228736 m33 0 0 5 [] w33 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o33 : (r33).all (f33 5) = true := by decide +kernel
lemma s33 : SubRefute 23790272 5 := prove_submat c33 ball_nil o33
def m34 : ℕ := 0xfffff
def w34 : List W := [⟨800,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨819200,0xff00,0x22222,0xdd00,0x2dd22,0x0,0x0,0x0⟩,⟨26214400,0xf0000,0xccccc,0x30000,0x3cccc,0x0,0x0,0x0⟩,⟨1081376,0xf0f,0x44444,0xb0b,0x44b4b,0x0,0x0,0x0⟩,⟨8651008,0xf0,0xaaaaa,0x50,0xaaa5a,0x0,0x0,0x0⟩,⟨17302016,0xff000,0x11111,0xee000,0xee111,0x0,0x0,0x0⟩]
abbrev f34 := fnN 27034400 17334560 9699840 m34 0
abbrev r34 := rsN m34 0 0 5 w34
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c34 : checkNode 27034400 17334560 9699840 m34 0 0 5 [] w34 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o34 : (r34).all (f34 5) = true := by decide +kernel
lemma s34 : SubRefute 27034400 5 := prove_submat c34 ball_nil o34
def m35 : ℕ := 0xfffff
def w35 : List W := [⟨832,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨851968,0xff00,0x22222,0xdd00,0x2dd22,0x0,0x0,0x0⟩,⟨27262976,0xf0000,0xccccc,0x30000,0x3cccc,0x0,0x0,0x0⟩,⟨2162752,0xf0f,0x44444,0xb0b,0x44b4b,0x0,0x0,0x0⟩,⟨8651008,0xf0,0xaaaaa,0x50,0xaaa5a,0x0,0x0,0x0⟩,⟨17302016,0xff000,0x11111,0xee000,0xee111,0x0,0x0,0x0⟩]
abbrev f35 := fnN 28115776 17367360 10748416 m35 0
abbrev r35 := rsN m35 0 0 5 w35
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c35 : checkNode 28115776 17367360 10748416 m35 0 0 5 [] w35 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o35 : (r35).all (f35 5) = true := by decide +kernel
lemma s35 : SubRefute 28115776 5 := prove_submat c35 ball_nil o35
def m36 : ℕ := 0xfffff
def w36 : List W := [⟨896,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨917504,0xf00,0x66666,0x900,0x66966,0x0,0x0,0x0⟩,⟨29360128,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨4325504,0xf00f,0x22222,0xd00d,0x2d22d,0x0,0x0,0x0⟩,⟨8651008,0xf0,0xccccc,0x30,0xccc3c,0x0,0x0,0x0⟩,⟨17302016,0xf0f00,0x11111,0xe0e00,0xe1e11,0x0,0x0,0x0⟩]
abbrev f36 := fnN 30278528 21496192 8782336 m36 0
abbrev r36 := rsN m36 0 0 5 w36
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c36 : checkNode 30278528 21496192 8782336 m36 0 0 5 [] w36 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o36 : (r36).all (f36 5) = true := by decide +kernel
lemma s36 : SubRefute 30278528 5 := prove_submat c36 ball_nil o36
def m37 : ℕ := 0xfffff
def w37 : List W := [⟨7168,0x1f,0x18c63,0x1c,0x18c7c,0x0,0x0,0x0⟩,⟨229376,0x7fe0,0x21084,0x6f60,0x26f64,0x0,0x0,0x0⟩,⟨7340032,0xf8000,0xc6318,0x38000,0x3e318,0x0,0x0,0x0⟩,⟨1082368,0x3ff,0x42108,0x2f7,0x422f7,0x0,0x0,0x0⟩,⟨2164736,0x7c00,0x8c631,0x3800,0x8ba31,0x0,0x0,0x0⟩,⟨4329472,0xf8000,0x318c6,0xc8000,0xc98c6,0x0,0x0,0x0⟩]
abbrev f37 := fnN 7576576 4293632 3282944 m37 0
abbrev r37 := rsN m37 0 0 5 w37
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c37 : checkNode 7576576 4293632 3282944 m37 0 0 5 [] w37 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o37 : (r37).all (f37 5) = true := by decide +kernel
lemma s37 : SubRefute 7576576 5 := prove_submat c37 ball_nil o37
def l38 : List (ℕ × ℕ) := [(22197,6),(26425,6)]
def g38 : ℕ := 0x820
def b38 : ℕ := 0x820
def m38 : ℕ := 0x7ffffffff
def w38 : List W := [⟨29,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0x0,0x0,0x0⟩,⟨928,0x1fffc00,0x108421084,0x1bdec00,0x109bdec84,0x0,0x0,0x0⟩,⟨29696,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0x0,0x0,0x0⟩,⟨1057,0x3e007c00,0x42108421,0x3c007800,0x7c10f821,0x0,0x0,0x0⟩,⟨4228,0xf801f,0x210842108,0xb8017,0x2108ba117,0x40,0x0,0x40⟩,⟨8456,0x1f003e0,0x421084210,0xf001e0,0x420f841f0,0x1,0x0,0x1⟩,⟨16912,0x7c0000000,0x18c6318c6,0x640000000,0x64c6318c6,0x0,0x0,0x0⟩]
abbrev f38 := fnN 30653 17836 12817 m38 g38
abbrev r38 := rsN m38 g38 b38 6 w38
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c38 : checkNode 30653 17836 12817 m38 g38 b38 6 l38 w38 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o38 : (r38).all (f38 6) = true := by decide +kernel
lemma s38 : SubRefute 30653 6 := prove_submat c38 (ball_cons s1 (ball_cons s2 ball_nil)) o38
def l39 : List (ℕ × ℕ) := [(688821,6)]
def g39 : ℕ := 0x20
def b39 : ℕ := 0x20
def m39 : ℕ := 0xffffffff
def w39 : List W := [⟨23,0xff,0x33333333,0xcc,0x333333cc,0x0,0x0,0x0⟩,⟨736,0xfff00,0x44444444,0xbbb00,0x444bbb44,0x0,0x0,0x0⟩,⟨753664,0xfff00000,0x88888888,0x77700000,0x77788888,0x0,0x0,0x0⟩,⟨32801,0xf00f00,0x11111111,0xe00e00,0x11e11e11,0x0,0x0,0x0⟩,⟨65602,0xf00f00f,0x0,0xf00f00f,0xf00f00f,0x1,0x0,0x1⟩,⟨131204,0xf00f0,0x88888888,0x70070,0x88878878,0x0,0x0,0x0⟩,⟨524816,0xf0000000,0x66666666,0x90000000,0x96666666,0x0,0x0,0x0⟩]
abbrev f39 := fnN 754423 622822 131601 m39 g39
abbrev r39 := rsN m39 g39 b39 6 w39
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c39 : checkNode 754423 622822 131601 m39 g39 b39 6 l39 w39 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o39 : (r39).all (f39 6) = true := by decide +kernel
lemma s39 : SubRefute 754423 6 := prove_submat c39 (ball_cons s3 ball_nil) o39
def l40 : List (ℕ × ℕ) := [(820025,6)]
def g40 : ℕ := 0x20
def b40 : ℕ := 0x20
def m40 : ℕ := 0xffffffff
def w40 : List W := [⟨27,0xff,0x33333333,0xcc,0x333333cc,0x0,0x0,0x0⟩,⟨864,0xfff00,0x44444444,0xbbb00,0x444bbb44,0x0,0x0,0x0⟩,⟨884736,0xfff00000,0x88888888,0x77700000,0x77788888,0x0,0x0,0x0⟩,⟨32801,0xf00f00,0x11111111,0xe00e00,0x11e11e11,0x0,0x0,0x0⟩,⟨65602,0xf00f00f,0x0,0xf00f00f,0xf00f00f,0x1,0x0,0x1⟩,⟨262408,0xf00f0,0x88888888,0x70070,0x88878878,0x0,0x0,0x0⟩,⟨524816,0xf0000000,0x66666666,0x90000000,0x96666666,0x0,0x0,0x0⟩]
abbrev f40 := fnN 885627 622954 262673 m40 g40
abbrev r40 := rsN m40 g40 b40 6 w40
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c40 : checkNode 885627 622954 262673 m40 g40 b40 6 l40 w40 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o40 : (r40).all (f40 6) = true := by decide +kernel
lemma s40 : SubRefute 885627 6 := prove_submat c40 (ball_cons s4 ball_nil) o40
def l41 : List (ℕ × ℕ) := [(688821,6),(820025,6)]
def g41 : ℕ := 0x820
def b41 : ℕ := 0x820
def m41 : ℕ := 0x7ffffffff
def w41 : List W := [⟨29,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0x0,0x0,0x0⟩,⟨928,0x1fffc00,0x108421084,0x1bdec00,0x109bdec84,0x0,0x0,0x0⟩,⟨950272,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0x0,0x0,0x0⟩,⟨32801,0x3e007c00,0x42108421,0x3c007800,0x7c10f821,0x0,0x0,0x0⟩,⟨131204,0xf801f,0x210842108,0xb8017,0x2108ba117,0x40,0x0,0x40⟩,⟨262408,0x1f003e0,0x421084210,0xf001e0,0x420f841f0,0x1,0x0,0x1⟩,⟨524816,0x7c0000000,0x18c6318c6,0x640000000,0x64c6318c6,0x0,0x0,0x0⟩]
abbrev f41 := fnN 951229 557484 393745 m41 g41
abbrev r41 := rsN m41 g41 b41 6 w41
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c41 : checkNode 951229 557484 393745 m41 g41 b41 6 l41 w41 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o41 : (r41).all (f41 6) = true := by decide +kernel
lemma s41 : SubRefute 951229 6 := prove_submat c41 (ball_cons s3 (ball_cons s4 ball_nil)) o41
def l42 : List (ℕ × ℕ) := [(371723,6),(878618,6)]
def g42 : ℕ := 0x820
def b42 : ℕ := 0x820
def m42 : ℕ := 0x7ffffffff
def w42 : List W := [⟨27,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0x0,0x0,0x0⟩,⟨27648,0xffc00,0x318c6318c,0x9cc00,0x318c9cd8c,0x0,0x0,0x0⟩,⟨884736,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0x0,0x0,0x0⟩,⟨33793,0x1f07c00,0x42108421,0x1e07800,0x43e0f821,0x40,0x0,0x40⟩,⟨67586,0x3e00001f,0x108421084,0x3600001b,0x13642109b,0x0,0x0,0x0⟩,⟨270344,0x3e0,0x6318c6318,0xe0,0x6318c60f8,0x0,0x0,0x0⟩,⟨540688,0x7c00f8000,0x84210842,0x7400e8000,0x7442e8842,0x1,0x0,0x1⟩]
abbrev f42 := fnN 912411 640010 272401 m42 g42
abbrev r42 := rsN m42 g42 b42 6 w42
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c42 : checkNode 912411 640010 272401 m42 g42 b42 6 l42 w42 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o42 : (r42).all (f42 6) = true := by decide +kernel
lemma s42 : SubRefute 912411 6 := prove_submat c42 (ball_cons s6 (ball_cons s8 ball_nil)) o42
def l43 : List (ℕ × ℕ) := [(744128,6)]
def g43 : ℕ := 0x20
def b43 : ℕ := 0x20
def m43 : ℕ := 0xffffffff
def w43 : List W := [⟨736,0xfff,0x11111111,0xeee,0x11111eee,0x0,0x0,0x0⟩,⟨23552,0xff000,0x66666666,0x99000,0x66699666,0x0,0x0,0x0⟩,⟨753664,0xfff00000,0x88888888,0x77700000,0x77788888,0x0,0x0,0x0⟩,⟨33824,0xf0f00f,0x0,0xf0f00f,0xf0f00f,0x1,0x0,0x1⟩,⟨67648,0xf0000f0,0x22222222,0xd0000d0,0x2d2222d2,0x0,0x0,0x0⟩,⟨135296,0xf00,0xcccccccc,0x300,0xccccc3cc,0x0,0x0,0x0⟩,⟨541184,0xf00f0000,0x11111111,0xe00e0000,0xe11e1111,0x0,0x0,0x0⟩]
abbrev f43 := fnN 777952 640224 137728 m43 g43
abbrev r43 := rsN m43 g43 b43 6 w43
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c43 : checkNode 777952 640224 137728 m43 g43 b43 6 l43 w43 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o43 : (r43).all (f43 6) = true := by decide +kernel
lemma s43 : SubRefute 777952 6 := prove_submat c43 (ball_cons s9 ball_nil) o43
def l44 : List (ℕ × ℕ) := [(879424,6)]
def g44 : ℕ := 0x20
def b44 : ℕ := 0x20
def m44 : ℕ := 0xffffffff
def w44 : List W := [⟨864,0xfff,0x11111111,0xeee,0x11111eee,0x0,0x0,0x0⟩,⟨27648,0xff000,0x66666666,0x99000,0x66699666,0x0,0x0,0x0⟩,⟨884736,0xfff00000,0x88888888,0x77700000,0x77788888,0x0,0x0,0x0⟩,⟨33824,0xf0f00f,0x0,0xf0f00f,0xf0f00f,0x1,0x0,0x1⟩,⟨67648,0xf0000f0,0x22222222,0xd0000d0,0x2d2222d2,0x0,0x0,0x0⟩,⟨270592,0xf00,0xcccccccc,0x300,0xccccc3cc,0x0,0x0,0x0⟩,⟨541184,0xf00f0000,0x11111111,0xe00e0000,0xe11e1111,0x0,0x0,0x0⟩]
abbrev f44 := fnN 913248 640352 272896 m44 g44
abbrev r44 := rsN m44 g44 b44 6 w44
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c44 : checkNode 913248 640352 272896 m44 g44 b44 6 l44 w44 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o44 : (r44).all (f44 6) = true := by decide +kernel
lemma s44 : SubRefute 913248 6 := prove_submat c44 (ball_cons s10 ball_nil) o44
def l45 : List (ℕ × ℕ) := [(236551,6)]
def g45 : ℕ := 0x20
def b45 : ℕ := 0x20
def m45 : ℕ := 0xffffffff
def w45 : List W := [⟨7,0xff,0x11111111,0xee,0x111111ee,0x0,0x0,0x0⟩,⟨224,0xfff00,0x0,0xfff00,0xfff00,0x1,0x0,0x1⟩,⟨7168,0xf00000,0x66666666,0x900000,0x66966666,0x0,0x0,0x0⟩,⟨229376,0xff000000,0x88888888,0x77000000,0x77888888,0x0,0x0,0x0⟩,⟨33825,0xff00f00,0x11111111,0xee00e00,0x1ee11e11,0x0,0x0,0x0⟩,⟨67650,0xf000f00f,0x22222222,0xd000d00d,0xd222d22d,0x0,0x0,0x0⟩,⟨135300,0xf00f0,0xcccccccc,0x30030,0xccc3cc3c,0x0,0x0,0x0⟩]
abbrev f45 := fnN 236775 99558 137217 m45 g45
abbrev r45 := rsN m45 g45 b45 6 w45
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c45 : checkNode 236775 99558 137217 m45 g45 b45 6 l45 w45 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o45 : (r45).all (f45 6) = true := by decide +kernel
lemma s45 : SubRefute 236775 6 := prove_submat c45 (ball_cons s5 ball_nil) o45
def l46 : List (ℕ × ℕ) := [(371723,6)]
def g46 : ℕ := 0x20
def b46 : ℕ := 0x20
def m46 : ℕ := 0xffffffff
def w46 : List W := [⟨11,0xff,0x11111111,0xee,0x111111ee,0x0,0x0,0x0⟩,⟨352,0xfff00,0x0,0xfff00,0xfff00,0x1,0x0,0x1⟩,⟨11264,0xf00000,0x66666666,0x900000,0x66966666,0x0,0x0,0x0⟩,⟨360448,0xff000000,0x88888888,0x77000000,0x77888888,0x0,0x0,0x0⟩,⟨33825,0xff00f00,0x11111111,0xee00e00,0x1ee11e11,0x0,0x0,0x0⟩,⟨67650,0xf000f00f,0x22222222,0xd000d00d,0xd222d22d,0x0,0x0,0x0⟩,⟨270600,0xf00f0,0xcccccccc,0x30030,0xccc3cc3c,0x0,0x0,0x0⟩]
abbrev f46 := fnN 372075 99690 272385 m46 g46
abbrev r46 := rsN m46 g46 b46 6 w46
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c46 : checkNode 372075 99690 272385 m46 g46 b46 6 l46 w46 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o46 : (r46).all (f46 6) = true := by decide +kernel
lemma s46 : SubRefute 372075 6 := prove_submat c46 (ball_cons s6 ball_nil) o46
def l47 : List (ℕ × ℕ) := [(20083,6)]
def g47 : ℕ := 0x20
def b47 : ℕ := 0x20
def m47 : ℕ := 0xffffffff
def w47 : List W := [⟨19,0xf,0x33333333,0xc,0x3333333c,0x0,0x0,0x0⟩,⟨608,0xff0,0x44444444,0xbb0,0x44444bb4,0x0,0x0,0x0⟩,⟨19456,0xff000,0x88888888,0x77000,0x88877888,0x0,0x0,0x0⟩,⟨622592,0xfff00000,0x0,0xfff00000,0xfff00000,0x1,0x0,0x1⟩,⟨33825,0xf0f0f0,0x11111111,0xe0e0e0,0x11e1e1e1,0x0,0x0,0x0⟩,⟨67650,0xf000f0f,0x88888888,0x7000707,0x87888787,0x0,0x0,0x0⟩,⟨541200,0xf00f0000,0x66666666,0x90090000,0x96696666,0x0,0x0,0x0⟩]
abbrev f47 := fnN 642675 640098 2577 m47 g47
abbrev r47 := rsN m47 g47 b47 6 w47
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c47 : checkNode 642675 640098 2577 m47 g47 b47 6 l47 w47 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o47 : (r47).all (f47 6) = true := by decide +kernel
lemma s47 : SubRefute 642675 6 := prove_submat c47 (ball_cons s0 ball_nil) o47
def l48 : List (ℕ × ℕ) := [(22197,6),(688821,6)]
def g48 : ℕ := 0x820
def b48 : ℕ := 0x820
def m48 : ℕ := 0x7ffffffff
def w48 : List W := [⟨21,0x1f,0xc6318c63,0x1c,0xc6318c7c,0x0,0x0,0x0⟩,⟨672,0x7fe0,0x108421084,0x6f60,0x108426f64,0x0,0x0,0x0⟩,⟨21504,0x1ff8000,0x210842108,0x17b8000,0x2117ba108,0x40,0x0,0x40⟩,⟨688128,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0x1,0x0,0x1⟩,⟨33825,0x3e0f83e0,0x42108421,0x3c0f03c0,0x7c1f07c1,0x0,0x0,0x0⟩,⟨135300,0x7c1f,0x6318c6318,0x1c07,0x6318c1f07,0x0,0x0,0x0⟩,⟨541200,0x7c1f00000,0x18c6318c6,0x641900000,0x64d9318c6,0x0,0x0,0x0⟩]
abbrev f48 := fnN 710325 574628 135697 m48 g48
abbrev r48 := rsN m48 g48 b48 6 w48
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c48 : checkNode 710325 574628 135697 m48 g48 b48 6 l48 w48 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o48 : (r48).all (f48 6) = true := by decide +kernel
lemma s48 : SubRefute 710325 6 := prove_submat c48 (ball_cons s1 (ball_cons s3 ball_nil)) o48
def l49 : List (ℕ × ℕ) := [(743446,6),(744128,6)]
def g49 : ℕ := 0x820
def b49 : ℕ := 0x820
def m49 : ℕ := 0x7ffffffff
def w49 : List W := [⟨22,0x3ff,0x42108421,0x3de,0x421087de,0x40,0x0,0x40⟩,⟨704,0xffc00,0x84210842,0xef400,0x842ef442,0x1,0x0,0x1⟩,⟨22528,0x1f00000,0x318c6318c,0x1300000,0x31936318c,0x0,0x0,0x0⟩,⟨720896,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0x0,0x0,0x0⟩,⟨67650,0x3e007c1f,0x108421084,0x36006c1b,0x136426c9b,0x0,0x0,0x0⟩,⟨135300,0xf83e0,0x6318c6318,0x380e0,0x63183e0f8,0x0,0x0,0x0⟩,⟨541200,0x7c1f00000,0xc6318c63,0x701c00000,0x707c18c63,0x0,0x0,0x0⟩]
abbrev f49 := fnN 744150 606406 137744 m49 g49
abbrev r49 := rsN m49 g49 b49 6 w49
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c49 : checkNode 744150 606406 137744 m49 g49 b49 6 l49 w49 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o49 : (r49).all (f49 6) = true := by decide +kernel
lemma s49 : SubRefute 744150 6 := prove_submat c49 (ball_cons s7 (ball_cons s9 ball_nil)) o49
def l50 : List (ℕ × ℕ) := [(26425,6),(820025,6)]
def g50 : ℕ := 0x820
def b50 : ℕ := 0x820
def m50 : ℕ := 0x7ffffffff
def w50 : List W := [⟨25,0x1f,0xc6318c63,0x1c,0xc6318c7c,0x0,0x0,0x0⟩,⟨800,0x7fe0,0x108421084,0x6f60,0x108426f64,0x0,0x0,0x0⟩,⟨25600,0x1ff8000,0x210842108,0x17b8000,0x2117ba108,0x40,0x0,0x40⟩,⟨819200,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0x1,0x0,0x1⟩,⟨33825,0x3e0f83e0,0x42108421,0x3c0f03c0,0x7c1f07c1,0x0,0x0,0x0⟩,⟨270600,0x7c1f,0x6318c6318,0x1c07,0x6318c1f07,0x0,0x0,0x0⟩,⟨541200,0x7c1f00000,0x18c6318c6,0x641900000,0x64d9318c6,0x0,0x0,0x0⟩]
abbrev f50 := fnN 845625 574760 270865 m50 g50
abbrev r50 := rsN m50 g50 b50 6 w50
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c50 : checkNode 845625 574760 270865 m50 g50 b50 6 l50 w50 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o50 : (r50).all (f50 6) = true := by decide +kernel
lemma s50 : SubRefute 845625 6 := prove_submat c50 (ball_cons s2 (ball_cons s4 ball_nil)) o50
def l51 : List (ℕ × ℕ) := [(19923571,6)]
def g51 : ℕ := 0x20
def b51 : ℕ := 0x20
def m51 : ℕ := 0x7ffffffff
def w51 : List W := [⟨23,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0x0,0x0,0x0⟩,⟨736,0x1fffc00,0x108421084,0x1bdec00,0x109bdec84,0x0,0x0,0x0⟩,⟨24117248,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0x0,0x0,0x0⟩,⟨1048609,0x7c00,0x25294a529,0x5800,0x25294d929,0x0,0x0,0x0⟩,⟨2097218,0xf801f,0x421084210,0x7800f,0x42107c20f,0x0,0x0,0x0⟩,⟨4194436,0x3ff003e0,0x0,0x3ff003e0,0x3ff003e0,0x1,0x0,0x1⟩,⟨16777744,0x7c0000000,0x18c6318c6,0x640000000,0x64c6318c6,0x0,0x0,0x0⟩]
abbrev f51 := fnN 24118007 20971750 3146257 m51 g51
abbrev r51 := rsN m51 g51 b51 6 w51
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c51 : checkNode 24118007 20971750 3146257 m51 g51 b51 6 l51 w51 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o51 : (r51).all (f51 6) = true := by decide +kernel
lemma s51 : SubRefute 24118007 6 := prove_submat c51 (ball_cons s11 ball_nil) o51
def l52 : List (ℕ × ℕ) := [(26215225,6)]
def g52 : ℕ := 0x20
def b52 : ℕ := 0x20
def m52 : ℕ := 0x7ffffffff
def w52 : List W := [⟨29,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0x0,0x0,0x0⟩,⟨928,0x1fffc00,0x108421084,0x1bdec00,0x109bdec84,0x0,0x0,0x0⟩,⟨30408704,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0x0,0x0,0x0⟩,⟨1048609,0x7c00,0x25294a529,0x5800,0x25294d929,0x0,0x0,0x0⟩,⟨4194436,0x3e0f801f,0x0,0x3e0f801f,0x3e0f801f,0x1,0x0,0x1⟩,⟨8388872,0x1f003e0,0x421084210,0xf001e0,0x420f841f0,0x0,0x0,0x0⟩,⟨16777744,0x7c0000000,0x18c6318c6,0x640000000,0x64c6318c6,0x0,0x0,0x0⟩]
abbrev f52 := fnN 30409661 20971948 9437713 m52 g52
abbrev r52 := rsN m52 g52 b52 6 w52
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c52 : checkNode 30409661 20971948 9437713 m52 g52 b52 6 l52 w52 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o52 : (r52).all (f52 6) = true := by decide +kernel
lemma s52 : SubRefute 30409661 6 := prove_submat c52 (ball_cons s12 ball_nil) o52
def l53 : List (ℕ × ℕ) := [(22041621,6),(23091222,6),(7347207,6),(19942419,6)]
def g53 : ℕ := 0x820820
def b53 : ℕ := 0x861861
def m53 : ℕ := 0xfffffffff
def w53 : List W := [⟨23,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0x0,0x0,0x0⟩,⟨23552,0xfff000,0x30c30c30c,0xcf3000,0x30ccf330c,0x0,0x0,0x0⟩,⟨24117248,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0x0,0x0,0x0⟩,⟨1049601,0x3f000,0x451451451,0x2e000,0x45146e451,0x40,0x0,0x40⟩,⟨2099202,0x3f,0x924924924,0x1b,0x92492491b,0x1,0x0,0x1⟩,⟨4198404,0x3f000fc0,0x208208208,0x37000dc0,0x237208dc8,0x40000,0x0,0x40000⟩,⟨16793616,0xfc0fc0000,0x82082082,0xf40f40000,0xf42f42082,0x1000,0x0,0x1000⟩]
abbrev f53 := fnN 24140823 20988934 3151889 m53 g53
abbrev r53 := rsN m53 g53 b53 7 w53
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c53 : checkNode 24140823 20988934 3151889 m53 g53 b53 7 l53 w53 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o53 : (r53).all (f53 7) = true := by decide +kernel
lemma s53 : SubRefute 24140823 7 := prove_submat c53 (ball_cons s16 (ball_cons s17 (ball_cons s13 (ball_cons s15 ball_nil)))) o53
def l54 : List (ℕ × ℕ) := [(19942419,6),(26240025,6)]
def g54 : ℕ := 0x820
def b54 : ℕ := 0x820
def m54 : ℕ := 0x7ffffffff
def w54 : List W := [⟨27,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0x0,0x0,0x0⟩,⟨27648,0xfffc000,0xc183060c,0xe7cc000,0xce7cc60c,0x0,0x0,0x0⟩,⟨28311552,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0x0,0x0,0x0⟩,⟨1049601,0x1fc000,0x112244891,0x1b8000,0x1123b8891,0x0,0x0,0x0⟩,⟨2099202,0x7f,0x244891224,0x5b,0x24489125b,0x40,0x0,0x40⟩,⟨8396808,0x3f80,0x489122448,0x1b80,0x489121bc8,0x1,0x0,0x1⟩,⟨16793616,0x7ffe00000,0x20408102,0x7dfa00000,0x7dfa08102,0x0,0x0,0x0⟩]
abbrev f54 := fnN 28339227 16794634 11544593 m54 g54
abbrev r54 := rsN m54 g54 b54 6 w54
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c54 : checkNode 28339227 16794634 11544593 m54 g54 b54 6 l54 w54 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o54 : (r54).all (f54 6) = true := by decide +kernel
lemma s54 : SubRefute 28339227 6 := prove_submat c54 (ball_cons s15 (ball_cons s18 ball_nil)) o54
def l55 : List (ℕ × ℕ) := [(22041621,6),(29388828,6),(13644813,6),(26240025,6)]
def g55 : ℕ := 0x820820
def b55 : ℕ := 0x861861
def m55 : ℕ := 0xfffffffff
def w55 : List W := [⟨29,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0x0,0x0,0x0⟩,⟨29696,0xfff000,0x30c30c30c,0xcf3000,0x30ccf330c,0x0,0x0,0x0⟩,⟨30408704,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0x0,0x0,0x0⟩,⟨1049601,0x3f000,0x451451451,0x2e000,0x45146e451,0x40,0x0,0x40⟩,⟨4198404,0x3f00003f,0x104104104,0x3b00003b,0x13b10413b,0x40000,0x0,0x40000⟩,⟨8396808,0xfc0,0xa28a28a28,0x5c0,0xa28a285e8,0x1,0x0,0x1⟩,⟨16793616,0xfc0fc0000,0x82082082,0xf40f40000,0xf42f42082,0x1000,0x0,0x1000⟩]
abbrev f55 := fnN 30438429 20988940 9449489 m55 g55
abbrev r55 := rsN m55 g55 b55 7 w55
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c55 : checkNode 30438429 20988940 9449489 m55 g55 b55 7 l55 w55 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o55 : (r55).all (f55 7) = true := by decide +kernel
lemma s55 : SubRefute 30438429 7 := prove_submat c55 (ball_cons s16 (ball_cons s19 (ball_cons s14 (ball_cons s18 ball_nil)))) o55
def l56 : List (ℕ × ℕ) := [(19943008,6),(23091904,6),(22042272,6)]
def g56 : ℕ := 0x20820
def b56 : ℕ := 0x20820
def m56 : ℕ := 0x7ffffffff
def w56 : List W := [⟨736,0x7fff,0x42108421,0x7bde,0x4210fbde,0x0,0x0,0x0⟩,⟨23552,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0x0,0x0,0x0⟩,⟨24117248,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0x0,0x0,0x0⟩,⟨1049632,0xf801f,0x210842108,0xb8017,0x2108ba117,0x40,0x0,0x40⟩,⟨2099264,0x3e0,0x4a5294a52,0x1a0,0x4a52949b2,0x1000,0x0,0x1000⟩,⟨4198528,0x3e007c00,0x108421084,0x36006c00,0x136426c84,0x1,0x0,0x1⟩,⟨16794112,0x7c1f00000,0x42108421,0x781e00000,0x783e08421,0x0,0x0,0x0⟩]
abbrev f56 := fnN 24141536 20989152 3152384 m56 g56
abbrev r56 := rsN m56 g56 b56 6 w56
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c56 : checkNode 24141536 20989152 3152384 m56 g56 b56 6 l56 w56 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o56 : (r56).all (f56 6) = true := by decide +kernel
lemma s56 : SubRefute 24141536 6 := prove_submat c56 (ball_cons s20 (ball_cons s22 (ball_cons s21 ball_nil))) o56
def l57 : List (ℕ × ℕ) := [(26240800,6),(29389696,6),(22042272,6)]
def g57 : ℕ := 0x20820
def b57 : ℕ := 0x20820
def m57 : ℕ := 0x7ffffffff
def w57 : List W := [⟨928,0x7fff,0x42108421,0x7bde,0x4210fbde,0x0,0x0,0x0⟩,⟨29696,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0x0,0x0,0x0⟩,⟨30408704,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0x0,0x0,0x0⟩,⟨1049632,0xf801f,0x210842108,0xb8017,0x2108ba117,0x40,0x0,0x40⟩,⟨4198528,0x3e0003e0,0x84210842,0x3a0003a0,0xba210ba2,0x1,0x0,0x1⟩,⟨8397056,0x7c00,0x5294a5294,0x2c00,0x5294a2e94,0x1000,0x0,0x1000⟩,⟨16794112,0x7c1f00000,0x42108421,0x781e00000,0x783e08421,0x0,0x0,0x0⟩]
abbrev f57 := fnN 30439328 20989344 9449984 m57 g57
abbrev r57 := rsN m57 g57 b57 6 w57
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c57 : checkNode 30439328 20989344 9449984 m57 g57 b57 6 l57 w57 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o57 : (r57).all (f57 6) = true := by decide +kernel
lemma s57 : SubRefute 30439328 6 := prove_submat c57 (ball_cons s23 (ball_cons s24 (ball_cons s21 ball_nil))) o57
def l58 : List (ℕ × ℕ) := [(7347207,6)]
def g58 : ℕ := 0x20
def b58 : ℕ := 0x20
def m58 : ℕ := 0x7ffffffff
def w58 : List W := [⟨7,0x3ff,0x42108421,0x3de,0x421087de,0x0,0x0,0x0⟩,⟨224,0x1fffc00,0x0,0x1fffc00,0x1fffc00,0x1,0x0,0x1⟩,⟨7168,0x3e000000,0x18c6318c6,0x32000000,0x1b26318c6,0x0,0x0,0x0⟩,⟨7340032,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0x0,0x0,0x0⟩,⟨1049633,0x3e007c00,0x25294a529,0x2c005800,0x26c94d929,0x0,0x0,0x0⟩,⟨2099266,0xf801f,0x4a5294a52,0x6800d,0x4a526ca4d,0x0,0x0,0x0⟩,⟨4198532,0x7c1f003e0,0x108421084,0x6c1b00360,0x6c9b21364,0x0,0x0,0x0⟩]
abbrev f58 := fnN 7347431 4195558 3151873 m58 g58
abbrev r58 := rsN m58 g58 b58 6 w58
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c58 : checkNode 7347431 4195558 3151873 m58 g58 b58 6 l58 w58 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o58 : (r58).all (f58 6) = true := by decide +kernel
lemma s58 : SubRefute 7347431 6 := prove_submat c58 (ball_cons s13 ball_nil) o58
def l59 : List (ℕ × ℕ) := [(13644813,6)]
def g59 : ℕ := 0x20
def b59 : ℕ := 0x20
def m59 : ℕ := 0x7ffffffff
def w59 : List W := [⟨13,0x3ff,0x42108421,0x3de,0x421087de,0x0,0x0,0x0⟩,⟨416,0x1fffc00,0x0,0x1fffc00,0x1fffc00,0x1,0x0,0x1⟩,⟨13312,0x3e000000,0x18c6318c6,0x32000000,0x1b26318c6,0x0,0x0,0x0⟩,⟨13631488,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0x0,0x0,0x0⟩,⟨1049633,0x3e007c00,0x25294a529,0x2c005800,0x26c94d929,0x0,0x0,0x0⟩,⟨4198532,0x7c00f801f,0x84210842,0x7400e801d,0x7442e885d,0x0,0x0,0x0⟩,⟨8397064,0x1f003e0,0x5294a5294,0xb00160,0x528ba5174,0x0,0x0,0x0⟩]
abbrev f59 := fnN 13645229 4195756 9449473 m59 g59
abbrev r59 := rsN m59 g59 b59 6 w59
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c59 : checkNode 13645229 4195756 9449473 m59 g59 b59 6 l59 w59 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o59 : (r59).all (f59 6) = true := by decide +kernel
lemma s59 : SubRefute 13645229 6 := prove_submat c59 (ball_cons s14 ball_nil) o59
def l60 : List (ℕ × ℕ) := [(20083,6),(19943008,6),(19923571,6),(19942419,6)]
def g60 : ℕ := 0x820820
def b60 : ℕ := 0x861861
def m60 : ℕ := 0xfffffffff
def w60 : List W := [⟨19,0x3f,0xc30c30c3,0x3c,0xc30c30fc,0x40,0x0,0x40⟩,⟨608,0x3ffc0,0x104104104,0x3bec0,0x10413bec4,0x40000,0x0,0x40000⟩,⟨19456,0x3ffc0000,0x208208208,0x37dc0000,0x237dc8208,0x1000,0x0,0x1000⟩,⟨19922944,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,0x1,0x0,0x1⟩,⟨1049633,0xfc0fc0,0x451451451,0xb80b80,0x451b91b91,0x0,0x0,0x0⟩,⟨2099266,0x3f03f,0xa28a28a28,0x17017,0xa28a17a17,0x0,0x0,0x0⟩,⟨16794128,0xfff000000,0x186186186,0xe79000000,0xe79186186,0x0,0x0,0x0⟩]
abbrev f60 := fnN 19943027 16794722 3148305 m60 g60
abbrev r60 := rsN m60 g60 b60 7 w60
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c60 : checkNode 19943027 16794722 3148305 m60 g60 b60 7 l60 w60 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o60 : (r60).all (f60 7) = true := by decide +kernel
lemma s60 : SubRefute 19943027 7 := prove_submat c60 (ball_cons s0 (ball_cons s20 (ball_cons s11 (ball_cons s15 ball_nil)))) o60
def l61 : List (ℕ × ℕ) := [(22197,6),(22041621,6),(22042272,6)]
def g61 : ℕ := 0x20820
def b61 : ℕ := 0x20820
def m61 : ℕ := 0x7ffffffff
def w61 : List W := [⟨21,0x1f,0xc6318c63,0x1c,0xc6318c7c,0x1000,0x0,0x1000⟩,⟨672,0x7fe0,0x108421084,0x6f60,0x108426f64,0x40,0x0,0x40⟩,⟨21504,0x1ff8000,0x210842108,0x17b8000,0x2117ba108,0x0,0x0,0x0⟩,⟨22020096,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0x1,0x0,0x1⟩,⟨1049633,0xf83e0,0x46318c631,0x701c0,0x4631745d1,0x0,0x0,0x0⟩,⟨4198532,0x3e007c1f,0x210842108,0x2e005c17,0x22e845d17,0x0,0x0,0x0⟩,⟨16794128,0x7c1f00000,0x18c6318c6,0x641900000,0x64d9318c6,0x0,0x0,0x0⟩]
abbrev f61 := fnN 22042293 20989092 1053201 m61 g61
abbrev r61 := rsN m61 g61 b61 6 w61
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c61 : checkNode 22042293 20989092 1053201 m61 g61 b61 6 l61 w61 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o61 : (r61).all (f61 6) = true := by decide +kernel
lemma s61 : SubRefute 22042293 6 := prove_submat c61 (ball_cons s1 (ball_cons s16 (ball_cons s21 ball_nil))) o61
def l62 : List (ℕ × ℕ) := [(23091222,6),(23091904,6)]
def g62 : ℕ := 0x820
def b62 : ℕ := 0x820
def m62 : ℕ := 0x7ffffffff
def w62 : List W := [⟨22,0x3ff,0x42108421,0x3de,0x421087de,0x40,0x0,0x40⟩,⟨704,0xffc00,0x84210842,0xef400,0x842ef442,0x1,0x0,0x1⟩,⟨22528,0x1f00000,0x318c6318c,0x1300000,0x31936318c,0x0,0x0,0x0⟩,⟨23068672,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0x0,0x0,0x0⟩,⟨2099266,0x7c1f,0x5294a5294,0x2c0b,0x5294a2e8b,0x0,0x0,0x0⟩,⟨4198532,0x3e0f83e0,0x210842108,0x2e0b82e0,0x22e8ba2e8,0x0,0x0,0x0⟩,⟨16794128,0x7c1f00000,0xc6318c63,0x701c00000,0x707c18c63,0x0,0x0,0x0⟩]
abbrev f62 := fnN 23091926 20988102 2103824 m62 g62
abbrev r62 := rsN m62 g62 b62 6 w62
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c62 : checkNode 23091926 20988102 2103824 m62 g62 b62 6 l62 w62 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o62 : (r62).all (f62 6) = true := by decide +kernel
lemma s62 : SubRefute 23091926 6 := prove_submat c62 (ball_cons s17 (ball_cons s22 ball_nil)) o62
def l63 : List (ℕ × ℕ) := [(26425,6),(26240800,6),(26215225,6),(26240025,6)]
def g63 : ℕ := 0x820820
def b63 : ℕ := 0x861861
def m63 : ℕ := 0xfffffffff
def w63 : List W := [⟨25,0x3f,0xc30c30c3,0x3c,0xc30c30fc,0x40,0x0,0x40⟩,⟨800,0x3ffc0,0x104104104,0x3bec0,0x10413bec4,0x40000,0x0,0x40000⟩,⟨25600,0x3ffc0000,0x208208208,0x37dc0000,0x237dc8208,0x1000,0x0,0x1000⟩,⟨26214400,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,0x1,0x0,0x1⟩,⟨1049633,0xfc0fc0,0x451451451,0xb80b80,0x451b91b91,0x0,0x0,0x0⟩,⟨8397064,0x3f03f,0xa28a28a28,0x17017,0xa28a17a17,0x0,0x0,0x0⟩,⟨16794128,0xfff000000,0x186186186,0xe79000000,0xe79186186,0x0,0x0,0x0⟩]
abbrev f63 := fnN 26240825 16794920 9445905 m63 g63
abbrev r63 := rsN m63 g63 b63 7 w63
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c63 : checkNode 26240825 16794920 9445905 m63 g63 b63 7 l63 w63 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o63 : (r63).all (f63 7) = true := by decide +kernel
lemma s63 : SubRefute 26240825 7 := prove_submat c63 (ball_cons s2 (ball_cons s23 (ball_cons s12 (ball_cons s18 ball_nil)))) o63
def l64 : List (ℕ × ℕ) := [(7569415,6),(14057485,6)]
def g64 : ℕ := 0x820
def b64 : ℕ := 0x820
def m64 : ℕ := 0xfffffffff
def w64 : List W := [⟨15,0x3ffff,0x41041041,0x3efbe,0x4107efbe,0x0,0x0,0x0⟩,⟨491520,0x3ffc0000,0x186186186,0x39e40000,0x1b9e46186,0x0,0x0,0x0⟩,⟨15728640,0xfc0000000,0xe38e38e38,0x1c0000000,0x1f8e38e38,0x0,0x0,0x0⟩,⟨1081345,0xfc0000,0x249249249,0xd80000,0x249d89249,0x0,0x0,0x0⟩,⟨2162690,0x3f00003f,0x410410410,0x2f00002f,0x42f41042f,0x40,0x0,0x40⟩,⟨4325380,0xfc0000fc0,0x82082082,0xf40000f40,0xf42082f42,0x0,0x0,0x0⟩,⟨8650760,0x3f000,0x924924924,0x1b000,0x92491b924,0x1,0x0,0x1⟩]
abbrev f64 := fnN 16220175 4292622 11927553 m64 g64
abbrev r64 := rsN m64 g64 b64 6 w64
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c64 : checkNode 16220175 4292622 11927553 m64 g64 b64 6 l64 w64 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o64 : (r64).all (f64 6) = true := by decide +kernel
lemma s64 : SubRefute 16220175 6 := prove_submat c64 (ball_cons s25 (ball_cons s26 ball_nil)) o64
def l65 : List (ℕ × ℕ) := [(7569415,6),(22708245,6),(23789590,6)]
def g65 : ℕ := 0x20820
def b65 : ℕ := 0x20820
def m65 : ℕ := 0x7ffffffff
def w65 : List W := [⟨23,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0x0,0x0,0x0⟩,⟨753664,0x1fffc00,0x108421084,0x1bdec00,0x109bdec84,0x0,0x0,0x0⟩,⟨24117248,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0x0,0x0,0x0⟩,⟨1081345,0x7c00,0x25294a529,0x5800,0x25294d929,0x1000,0x0,0x1000⟩,⟨2162690,0xf801f,0x421084210,0x7800f,0x42107c20f,0x40,0x0,0x40⟩,⟨4325380,0x3e0003e0,0x108421084,0x36000360,0x136421364,0x0,0x0,0x0⟩,⟨17301520,0x7c1f00000,0x84210842,0x741d00000,0x745d10842,0x1,0x0,0x1⟩]
abbrev f65 := fnN 24870935 21594118 3276817 m65 g65
abbrev r65 := rsN m65 g65 b65 6 w65
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c65 : checkNode 24870935 21594118 3276817 m65 g65 b65 6 l65 w65 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o65 : (r65).all (f65 6) = true := by decide +kernel
lemma s65 : SubRefute 24870935 6 := prove_submat c65 (ball_cons s25 (ball_cons s27 (ball_cons s28 ball_nil))) o65
def l66 : List (ℕ × ℕ) := [(28114970,6),(27033625,6)]
def g66 : ℕ := 0x820
def b66 : ℕ := 0x820
def m66 : ℕ := 0xfffffffff
def w66 : List W := [⟨27,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0x0,0x0,0x0⟩,⟨884736,0x3ffff000,0x104104104,0x3befb000,0x13befb104,0x0,0x0,0x0⟩,⟨28311552,0xfc0000000,0xe38e38e38,0x1c0000000,0x1f8e38e38,0x0,0x0,0x0⟩,⟨1081345,0x3f000,0x249249249,0x36000,0x249276249,0x1,0x0,0x1⟩,⟨2162690,0xfc003f,0x410410410,0xbc002f,0x410bd042f,0x40,0x0,0x40⟩,⟨8650760,0xfc0,0x924924924,0x6c0,0x9249246e4,0x0,0x0,0x0⟩,⟨17301520,0xfff000000,0x82082082,0xf7d000000,0xf7d082082,0x0,0x0,0x0⟩]
abbrev f66 := fnN 29196315 17399818 11796497 m66 g66
abbrev r66 := rsN m66 g66 b66 6 w66
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c66 : checkNode 29196315 17399818 11796497 m66 g66 b66 6 l66 w66 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o66 : (r66).all (f66 6) = true := by decide +kernel
lemma s66 : SubRefute 29196315 6 := prove_submat c66 (ball_cons s30 (ball_cons s29 ball_nil)) o66
def l67 : List (ℕ × ℕ) := [(22708245,6),(30277660,6),(14057485,6),(27033625,6)]
def g67 : ℕ := 0x820820
def b67 : ℕ := 0x861861
def m67 : ℕ := 0xfffffffff
def w67 : List W := [⟨29,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0x0,0x0,0x0⟩,⟨950272,0xfff000,0x30c30c30c,0xcf3000,0x30ccf330c,0x0,0x0,0x0⟩,⟨30408704,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0x0,0x0,0x0⟩,⟨1081345,0x3f000,0x451451451,0x2e000,0x45146e451,0x40,0x0,0x40⟩,⟨4325380,0x3f00003f,0x104104104,0x3b00003b,0x13b10413b,0x40000,0x0,0x40000⟩,⟨8650760,0xfc0,0xa28a28a28,0x5c0,0xa28a285e8,0x1,0x0,0x1⟩,⟨17301520,0xfc0fc0000,0x82082082,0xf40f40000,0xf42f42082,0x1000,0x0,0x1000⟩]
abbrev f67 := fnN 31359005 21528588 9830417 m67 g67
abbrev r67 := rsN m67 g67 b67 7 w67
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c67 : checkNode 31359005 21528588 9830417 m67 g67 b67 7 l67 w67 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o67 : (r67).all (f67 7) = true := by decide +kernel
lemma s67 : SubRefute 31359005 7 := prove_submat c67 (ball_cons s27 (ball_cons s31 (ball_cons s26 (ball_cons s29 ball_nil)))) o67
def l68 : List (ℕ × ℕ) := [(28114970,6),(30277660,6),(23789590,6)]
def g68 : ℕ := 0x20820
def b68 : ℕ := 0x20820
def m68 : ℕ := 0x7ffffffff
def w68 : List W := [⟨30,0x7fff,0x42108421,0x7bde,0x4210fbde,0x0,0x0,0x0⟩,⟨983040,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0x0,0x0,0x0⟩,⟨31457280,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0x0,0x0,0x0⟩,⟨2162690,0xf801f,0x210842108,0xb8017,0x2108ba117,0x40,0x0,0x40⟩,⟨4325380,0x3e0003e0,0x84210842,0x3a0003a0,0xba210ba2,0x1,0x0,0x1⟩,⟨8650760,0x7c00,0x5294a5294,0x2c00,0x5294a2e94,0x1000,0x0,0x1000⟩,⟨17301520,0x7c1f00000,0x42108421,0x781e00000,0x783e08421,0x0,0x0,0x0⟩]
abbrev f68 := fnN 32440350 21561358 10878992 m68 g68
abbrev r68 := rsN m68 g68 b68 6 w68
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c68 : checkNode 32440350 21561358 10878992 m68 g68 b68 6 l68 w68 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o68 : (r68).all (f68 6) = true := by decide +kernel
lemma s68 : SubRefute 32440350 6 := prove_submat c68 (ball_cons s30 (ball_cons s31 (ball_cons s28 ball_nil))) o68
def l69 : List (ℕ × ℕ) := [(27034400,6),(30278528,6),(22708896,6)]
def g69 : ℕ := 0x20820
def b69 : ℕ := 0x20820
def m69 : ℕ := 0x7ffffffff
def w69 : List W := [⟨928,0x7fff,0x42108421,0x7bde,0x4210fbde,0x0,0x0,0x0⟩,⟨950272,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0x0,0x0,0x0⟩,⟨30408704,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0x0,0x0,0x0⟩,⟨1081376,0xf801f,0x210842108,0xb8017,0x2108ba117,0x40,0x0,0x40⟩,⟨4325504,0x3e0003e0,0x84210842,0x3a0003a0,0xba210ba2,0x1,0x0,0x1⟩,⟨8651008,0x7c00,0x5294a5294,0x2c00,0x5294a2e94,0x1000,0x0,0x1000⟩,⟨17302016,0x7c1f00000,0x42108421,0x781e00000,0x783e08421,0x0,0x0,0x0⟩]
abbrev f69 := fnN 31359904 21528992 9830912 m69 g69
abbrev r69 := rsN m69 g69 b69 6 w69
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c69 : checkNode 31359904 21528992 9830912 m69 g69 b69 6 l69 w69 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o69 : (r69).all (f69 6) = true := by decide +kernel
lemma s69 : SubRefute 31359904 6 := prove_submat c69 (ball_cons s34 (ball_cons s36 (ball_cons s32 ball_nil))) o69
def l70 : List (ℕ × ℕ) := [(28115776,6),(30278528,6),(23790272,6)]
def g70 : ℕ := 0x20820
def b70 : ℕ := 0x20820
def m70 : ℕ := 0x7ffffffff
def w70 : List W := [⟨960,0x7fff,0x42108421,0x7bde,0x4210fbde,0x0,0x0,0x0⟩,⟨983040,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0x0,0x0,0x0⟩,⟨31457280,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0x0,0x0,0x0⟩,⟨2162752,0xf801f,0x210842108,0xb8017,0x2108ba117,0x40,0x0,0x40⟩,⟨4325504,0x3e0003e0,0x84210842,0x3a0003a0,0xba210ba2,0x1,0x0,0x1⟩,⟨8651008,0x7c00,0x5294a5294,0x2c00,0x5294a2e94,0x1000,0x0,0x1000⟩,⟨17302016,0x7c1f00000,0x42108421,0x781e00000,0x783e08421,0x0,0x0,0x0⟩]
abbrev f70 := fnN 32441280 21561792 10879488 m70 g70
abbrev r70 := rsN m70 g70 b70 6 w70
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c70 : checkNode 32441280 21561792 10879488 m70 g70 b70 6 l70 w70 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o70 : (r70).all (f70 6) = true := by decide +kernel
lemma s70 : SubRefute 32441280 6 := prove_submat c70 (ball_cons s35 (ball_cons s36 (ball_cons s33 ball_nil))) o70
def l71 : List (ℕ × ℕ) := [(7569415,6)]
def g71 : ℕ := 0x20
def b71 : ℕ := 0x20
def m71 : ℕ := 0xffffffff
def w71 : List W := [⟨7,0xff,0x11111111,0xee,0x111111ee,0x0,0x0,0x0⟩,⟨224,0xfff00,0x0,0xfff00,0xfff00,0x1,0x0,0x1⟩,⟨229376,0xff00000,0x22222222,0xdd00000,0x2dd22222,0x0,0x0,0x0⟩,⟨7340032,0xf0000000,0xcccccccc,0x30000000,0x3ccccccc,0x0,0x0,0x0⟩,⟨1081377,0xf00f00,0x55555555,0xa00a00,0x55a55a55,0x0,0x0,0x0⟩,⟨2162754,0xf00f00f,0x88888888,0x7007007,0x87887887,0x0,0x0,0x0⟩,⟨4325508,0xf00f00f0,0x22222222,0xd00d00d0,0xd22d22d2,0x0,0x0,0x0⟩]
abbrev f71 := fnN 7569639 4292838 3276801 m71 g71
abbrev r71 := rsN m71 g71 b71 6 w71
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c71 : checkNode 7569639 4292838 3276801 m71 g71 b71 6 l71 w71 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o71 : (r71).all (f71 6) = true := by decide +kernel
lemma s71 : SubRefute 7569639 6 := prove_submat c71 (ball_cons s25 ball_nil) o71
def l72 : List (ℕ × ℕ) := [(14057485,6)]
def g72 : ℕ := 0x20
def b72 : ℕ := 0x20
def m72 : ℕ := 0x7ffffffff
def w72 : List W := [⟨13,0x3ff,0x42108421,0x3de,0x421087de,0x0,0x0,0x0⟩,⟨416,0x1fffc00,0x0,0x1fffc00,0x1fffc00,0x1,0x0,0x1⟩,⟨425984,0x3e000000,0x18c6318c6,0x32000000,0x1b26318c6,0x0,0x0,0x0⟩,⟨13631488,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0x0,0x0,0x0⟩,⟨1081377,0x3e007c00,0x25294a529,0x2c005800,0x26c94d929,0x0,0x0,0x0⟩,⟨4325508,0x7c00f801f,0x84210842,0x7400e801d,0x7442e885d,0x0,0x0,0x0⟩,⟨8651016,0x1f003e0,0x5294a5294,0xb00160,0x528ba5174,0x0,0x0,0x0⟩]
abbrev f72 := fnN 14057901 4227500 9830401 m72 g72
abbrev r72 := rsN m72 g72 b72 6 w72
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c72 : checkNode 14057901 4227500 9830401 m72 g72 b72 6 l72 w72 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o72 : (r72).all (f72 6) = true := by decide +kernel
lemma s72 : SubRefute 14057901 6 := prove_submat c72 (ball_cons s26 ball_nil) o72
def l73 : List (ℕ × ℕ) := [(19923571,6)]
def g73 : ℕ := 0x20
def b73 : ℕ := 0x20
def m73 : ℕ := 0x7ffffffff
def w73 : List W := [⟨19,0x1f,0xc6318c63,0x1c,0xc6318c7c,0x0,0x0,0x0⟩,⟨608,0x7fe0,0x108421084,0x6f60,0x108426f64,0x0,0x0,0x0⟩,⟨622592,0x3fff8000,0x0,0x3fff8000,0x3fff8000,0x1,0x0,0x1⟩,⟨19922944,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0x0,0x0,0x0⟩,⟨1081377,0xf83e0,0x25294a529,0xb02c0,0x2529b26c9,0x0,0x0,0x0⟩,⟨2162754,0x1f07c1f,0x421084210,0xf03c0f,0x420f83e0f,0x0,0x0,0x0⟩,⟨17302032,0x7fe000000,0x18c6318c6,0x672000000,0x6726318c6,0x0,0x0,0x0⟩]
abbrev f73 := fnN 20546163 17399906 3146257 m73 g73
abbrev r73 := rsN m73 g73 b73 6 w73
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c73 : checkNode 20546163 17399906 3146257 m73 g73 b73 6 l73 w73 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o73 : (r73).all (f73 6) = true := by decide +kernel
lemma s73 : SubRefute 20546163 6 := prove_submat c73 (ball_cons s11 ball_nil) o73
def l74 : List (ℕ × ℕ) := [(688821,6),(22708245,6),(22708896,6)]
def g74 : ℕ := 0x20820
def b74 : ℕ := 0x20820
def m74 : ℕ := 0x7ffffffff
def w74 : List W := [⟨21,0x1f,0xc6318c63,0x1c,0xc6318c7c,0x1000,0x0,0x1000⟩,⟨672,0x7fe0,0x108421084,0x6f60,0x108426f64,0x40,0x0,0x40⟩,⟨688128,0x1ff8000,0x210842108,0x17b8000,0x2117ba108,0x0,0x0,0x0⟩,⟨22020096,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0x1,0x0,0x1⟩,⟨1081377,0xf83e0,0x46318c631,0x701c0,0x4631745d1,0x0,0x0,0x0⟩,⟨4325508,0x3e007c1f,0x210842108,0x2e005c17,0x22e845d17,0x0,0x0,0x0⟩,⟨17302032,0x7c1f00000,0x18c6318c6,0x641900000,0x64d9318c6,0x0,0x0,0x0⟩]
abbrev f74 := fnN 22708917 21528740 1180177 m74 g74
abbrev r74 := rsN m74 g74 b74 6 w74
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c74 : checkNode 22708917 21528740 1180177 m74 g74 b74 6 l74 w74 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o74 : (r74).all (f74 6) = true := by decide +kernel
lemma s74 : SubRefute 22708917 6 := prove_submat c74 (ball_cons s3 (ball_cons s27 (ball_cons s32 ball_nil))) o74
def l75 : List (ℕ × ℕ) := [(820025,6),(27034400,6),(26215225,6),(27033625,6)]
def g75 : ℕ := 0x820820
def b75 : ℕ := 0x861861
def m75 : ℕ := 0xfffffffff
def w75 : List W := [⟨25,0x3f,0xc30c30c3,0x3c,0xc30c30fc,0x40,0x0,0x40⟩,⟨800,0x3ffc0,0x104104104,0x3bec0,0x10413bec4,0x40000,0x0,0x40000⟩,⟨819200,0x3ffc0000,0x208208208,0x37dc0000,0x237dc8208,0x1000,0x0,0x1000⟩,⟨26214400,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,0x1,0x0,0x1⟩,⟨1081377,0xfc0fc0,0x451451451,0xb80b80,0x451b91b91,0x0,0x0,0x0⟩,⟨8651016,0x3f03f,0xa28a28a28,0x17017,0xa28a17a17,0x0,0x0,0x0⟩,⟨17302032,0xfff000000,0x186186186,0xe79000000,0xe79186186,0x0,0x0,0x0⟩]
abbrev f75 := fnN 27034425 17334568 9699857 m75 g75
abbrev r75 := rsN m75 g75 b75 7 w75
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c75 : checkNode 27034425 17334568 9699857 m75 g75 b75 7 l75 w75 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o75 : (r75).all (f75 7) = true := by decide +kernel
lemma s75 : SubRefute 27034425 7 := prove_submat c75 (ball_cons s4 (ball_cons s34 (ball_cons s12 (ball_cons s29 ball_nil)))) o75
def l76 : List (ℕ × ℕ) := [(28114970,6),(28115776,6)]
def g76 : ℕ := 0x820
def b76 : ℕ := 0x820
def m76 : ℕ := 0x7ffffffff
def w76 : List W := [⟨26,0x3ff,0x42108421,0x3de,0x421087de,0x40,0x0,0x40⟩,⟨832,0xffc00,0x84210842,0xef400,0x842ef442,0x1,0x0,0x1⟩,⟨851968,0x3ff00000,0x108421084,0x37b00000,0x137b21084,0x0,0x0,0x0⟩,⟨27262976,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0x0,0x0,0x0⟩,⟨2162754,0x1f07c1f,0x210842108,0x1705c17,0x211745d17,0x0,0x0,0x0⟩,⟨8651016,0xf83e0,0x5294a5294,0x58160,0x52945d174,0x0,0x0,0x0⟩,⟨17302032,0x7fe000000,0xc6318c63,0x738000000,0x738318c63,0x0,0x0,0x0⟩]
abbrev f76 := fnN 28115802 17367370 10748432 m76 g76
abbrev r76 := rsN m76 g76 b76 6 w76
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c76 : checkNode 28115802 17367370 10748432 m76 g76 b76 6 l76 w76 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o76 : (r76).all (f76 6) = true := by decide +kernel
lemma s76 : SubRefute 28115802 6 := prove_submat c76 (ball_cons s30 (ball_cons s35 ball_nil)) o76
def l77 : List (ℕ × ℕ) := [(7576576,6)]
def g77 : ℕ := 0x20
def b77 : ℕ := 0x20
def m77 : ℕ := 0x7ffffffff
def w77 : List W := [⟨23552,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0x0,0x0,0x0⟩,⟨753664,0x1fffc00,0x108421084,0x1bdec00,0x109bdec84,0x0,0x0,0x0⟩,⟨24117248,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0x0,0x0,0x0⟩,⟨1082368,0x7c1f,0x210842108,0x5c17,0x210845d17,0x0,0x0,0x0⟩,⟨2164736,0xf8000,0x46318c631,0x70000,0x463174631,0x0,0x0,0x0⟩,⟨4329472,0x3e000000,0x18c6318c6,0x32000000,0x1b26318c6,0x0,0x0,0x0⟩,⟨17317888,0x7c1f003e0,0x0,0x7c1f003e0,0x7c1f003e0,0x1,0x0,0x1⟩]
abbrev f77 := fnN 24894464 21611520 3282944 m77 g77
abbrev r77 := rsN m77 g77 b77 6 w77
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c77 : checkNode 24894464 21611520 3282944 m77 g77 b77 6 l77 w77 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o77 : (r77).all (f77 6) = true := by decide +kernel
lemma s77 : SubRefute 24894464 6 := prove_submat c77 (ball_cons s37 ball_nil) o77
def l78 : List (ℕ × ℕ) := [(236551,6),(7569415,6),(7347207,6),(7576576,6)]
def g78 : ℕ := 0x820820
def b78 : ℕ := 0x861861
def m78 : ℕ := 0xfffffffff
def w78 : List W := [⟨7,0xfff,0x41041041,0xfbe,0x41041fbe,0x40000,0x0,0x40000⟩,⟨7168,0x3f000,0x186186186,0x39000,0x1861b9186,0x40,0x0,0x40⟩,⟨229376,0x3ffc0000,0x208208208,0x37dc0000,0x237dc8208,0x1000,0x0,0x1000⟩,⟨7340032,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,0x1,0x0,0x1⟩,⟨1082369,0xfff000,0x451451451,0xbae000,0x451bae451,0x0,0x0,0x0⟩,⟨2164738,0x3f00003f,0x8a28a28a2,0x1d00001d,0x89d8a289d,0x0,0x0,0x0⟩,⟨4329476,0xfc0000fc0,0x30c30c30c,0xcc0000cc0,0xccc30cccc,0x0,0x0,0x0⟩]
abbrev f78 := fnN 7576583 4293638 3282945 m78 g78
abbrev r78 := rsN m78 g78 b78 7 w78
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c78 : checkNode 7576583 4293638 3282945 m78 g78 b78 7 l78 w78 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o78 : (r78).all (f78 7) = true := by decide +kernel
lemma s78 : SubRefute 7576583 7 := prove_submat c78 (ball_cons s5 (ball_cons s25 (ball_cons s13 (ball_cons s37 ball_nil)))) o78
def l79 : List (ℕ × ℕ) := [(371723,6)]
def g79 : ℕ := 0x20
def b79 : ℕ := 0x20
def m79 : ℕ := 0x7ffffffff
def w79 : List W := [⟨11,0x3fff,0x10204081,0x3f7e,0x10207f7e,0x0,0x0,0x0⟩,⟨11264,0x1fc000,0x60c18306,0x1e4000,0x60de4306,0x0,0x0,0x0⟩,⟨360448,0x7ffe00000,0x81020408,0x77ee00000,0x77ee20408,0x0,0x0,0x0⟩,⟨11534336,0x0,0x70e1c3870,0x0,0x70e1c3870,0x1,0x0,0x1⟩,⟨1082369,0xfffc000,0x112244891,0xddb8000,0x11ddb8891,0x0,0x0,0x0⟩,⟨2164738,0x7f000007f,0x224489122,0x5d000005d,0x5d448915d,0x0,0x0,0x0⟩,⟨8658952,0x3f80,0x4c993264c,0x1980,0x4c99319cc,0x0,0x0,0x0⟩]
abbrev f79 := fnN 11906059 99338 11806721 m79 g79
abbrev r79 := rsN m79 g79 b79 6 w79
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c79 : checkNode 11906059 99338 11806721 m79 g79 b79 6 l79 w79 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o79 : (r79).all (f79 6) = true := by decide +kernel
lemma s79 : SubRefute 11906059 6 := prove_submat c79 (ball_cons s6 ball_nil) o79
def l80 : List (ℕ × ℕ) := [(13644813,6),(14057485,6)]
def g80 : ℕ := 0x820
def b80 : ℕ := 0x820
def m80 : ℕ := 0x7ffffffff
def w80 : List W := [⟨13,0x3fff,0x10204081,0x3f7e,0x10207f7e,0x0,0x0,0x0⟩,⟨13312,0x1fc000,0x60c18306,0x1e4000,0x60de4306,0x40,0x0,0x40⟩,⟨425984,0xfe00000,0x183060c18,0xce00000,0x18ce60c18,0x1,0x0,0x1⟩,⟨13631488,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0x0,0x0,0x0⟩,⟨1082369,0xfffc000,0x2142850a1,0xbd78000,0x21bd790a1,0x0,0x0,0x0⟩,⟨4329476,0x7f000007f,0xa142850a,0x750000075,0x751428575,0x0,0x0,0x0⟩,⟨8658952,0x3f80,0x54a952a54,0x1580,0x54a9515d4,0x0,0x0,0x0⟩]
abbrev f80 := fnN 14070797 4228108 9842689 m80 g80
abbrev r80 := rsN m80 g80 b80 6 w80
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c80 : checkNode 14070797 4228108 9842689 m80 g80 b80 6 l80 w80 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o80 : (r80).all (f80 6) = true := by decide +kernel
lemma s80 : SubRefute 14070797 6 := prove_submat c80 (ball_cons s14 (ball_cons s26 ball_nil)) o80
def l81 : List (ℕ × ℕ) := [(19942419,6)]
def g81 : ℕ := 0x20
def b81 : ℕ := 0x20
def m81 : ℕ := 0x7ffffffff
def w81 : List W := [⟨19,0x1f,0xc6318c63,0x1c,0xc6318c7c,0x0,0x0,0x0⟩,⟨19456,0x7fe0,0x108421084,0x6f60,0x108426f64,0x0,0x0,0x0⟩,⟨622592,0x3fff8000,0x0,0x3fff8000,0x3fff8000,0x1,0x0,0x1⟩,⟨19922944,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0x0,0x0,0x0⟩,⟨1082369,0xf83e0,0x25294a529,0xb02c0,0x2529b26c9,0x0,0x0,0x0⟩,⟨2164738,0x1f0001f,0x5294a5294,0xb0000b,0x528ba528b,0x0,0x0,0x0⟩,⟨17317904,0x7fe007c00,0x84210842,0x77a007400,0x77a217442,0x0,0x0,0x0⟩]
abbrev f81 := fnN 20565011 17417218 3147793 m81 g81
abbrev r81 := rsN m81 g81 b81 6 w81
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c81 : checkNode 20565011 17417218 3147793 m81 g81 b81 6 l81 w81 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o81 : (r81).all (f81 6) = true := by decide +kernel
lemma s81 : SubRefute 20565011 6 := prove_submat c81 (ball_cons s15 ball_nil) o81
def l82 : List (ℕ × ℕ) := [(22041621,6),(22708245,6)]
def g82 : ℕ := 0x820
def b82 : ℕ := 0x820
def m82 : ℕ := 0x7ffffffff
def w82 : List W := [⟨21,0x1f,0xc6318c63,0x1c,0xc6318c7c,0x0,0x0,0x0⟩,⟨21504,0x7fe0,0x108421084,0x6f60,0x108426f64,0x40,0x0,0x40⟩,⟨688128,0x1ff8000,0x210842108,0x17b8000,0x2117ba108,0x1,0x0,0x1⟩,⟨22020096,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0x0,0x0,0x0⟩,⟨1082369,0xf83e0,0x46318c631,0x701c0,0x4631745d1,0x0,0x0,0x0⟩,⟨4329476,0x3e00001f,0x318c6318c,0x26000013,0x326c63193,0x0,0x0,0x0⟩,⟨17317904,0x7c1f07c00,0x84210842,0x741d07400,0x745d17442,0x0,0x0,0x0⟩]
abbrev f82 := fnN 22729749 21545988 1183761 m82 g82
abbrev r82 := rsN m82 g82 b82 6 w82
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c82 : checkNode 22729749 21545988 1183761 m82 g82 b82 6 l82 w82 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o82 : (r82).all (f82 6) = true := by decide +kernel
lemma s82 : SubRefute 22729749 6 := prove_submat c82 (ball_cons s16 (ball_cons s27 ball_nil)) o82
def l83 : List (ℕ × ℕ) := [(743446,6),(23091222,6),(23789590,6)]
def g83 : ℕ := 0x20820
def b83 : ℕ := 0x20820
def m83 : ℕ := 0x7ffffffff
def w83 : List W := [⟨22,0x3ff,0x42108421,0x3de,0x421087de,0x0,0x0,0x0⟩,⟨22528,0x7c00,0x18c6318c6,0x6400,0x18c6364c6,0x1000,0x0,0x1000⟩,⟨720896,0x1ff8000,0x210842108,0x17b8000,0x2117ba108,0x40,0x0,0x40⟩,⟨23068672,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0x1,0x0,0x1⟩,⟨2164738,0xf801f,0x4a5294a52,0x6800d,0x4a526ca4d,0x0,0x0,0x0⟩,⟨4329476,0x3e0003e0,0x318c6318c,0x26000260,0x326c6326c,0x0,0x0,0x0⟩,⟨17317904,0x7c1f07c00,0x42108421,0x781e07800,0x783e0f821,0x0,0x0,0x0⟩]
abbrev f83 := fnN 23812118 21577734 2234384 m83 g83
abbrev r83 := rsN m83 g83 b83 6 w83
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c83 : checkNode 23812118 21577734 2234384 m83 g83 b83 6 l83 w83 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o83 : (r83).all (f83 6) = true := by decide +kernel
lemma s83 : SubRefute 23812118 6 := prove_submat c83 (ball_cons s7 (ball_cons s17 (ball_cons s28 ball_nil))) o83
def l84 : List (ℕ × ℕ) := [(7576576,6)]
def g84 : ℕ := 0x20
def b84 : ℕ := 0x20
def m84 : ℕ := 0x7ffffffff
def w84 : List W := [⟨224,0x7fff,0x0,0x7fff,0x7fff,0x1,0x0,0x1⟩,⟨7168,0xf8000,0xc6318c63,0xe0000,0xc63e0c63,0x0,0x0,0x0⟩,⟨229376,0x3ff00000,0x108421084,0x37b00000,0x137b21084,0x0,0x0,0x0⟩,⟨7340032,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0x0,0x0,0x0⟩,⟨1082400,0x1ff801f,0x210842108,0x17b8017,0x2117ba117,0x0,0x0,0x0⟩,⟨2164800,0x3e0003e0,0x46318c631,0x1c0001c0,0x45d18c5d1,0x0,0x0,0x0⟩,⟨4329600,0x7c0007c00,0x18c6318c6,0x640006400,0x64c6364c6,0x0,0x0,0x0⟩]
abbrev f84 := fnN 7576800 4293856 3282944 m84 g84
abbrev r84 := rsN m84 g84 b84 6 w84
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c84 : checkNode 7576800 4293856 3282944 m84 g84 b84 6 l84 w84 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84 : (r84).all (f84 6) = true := by decide +kernel
lemma s84 : SubRefute 7576800 6 := prove_submat c84 (ball_cons s37 ball_nil) o84
def l85 : List (ℕ × ℕ) := [(19943008,6)]
def g85 : ℕ := 0x20
def b85 : ℕ := 0x20
def m85 : ℕ := 0xffffffff
def w85 : List W := [⟨608,0xff,0x11111111,0xee,0x111111ee,0x0,0x0,0x0⟩,⟨19456,0xff00,0x22222222,0xdd00,0x2222dd22,0x0,0x0,0x0⟩,⟨622592,0xfff0000,0x0,0xfff0000,0xfff0000,0x1,0x0,0x1⟩,⟨19922944,0xf0000000,0xcccccccc,0x30000000,0x3ccccccc,0x0,0x0,0x0⟩,⟨1082400,0xf0f0f,0x44444444,0xb0b0b,0x444b4b4b,0x0,0x0,0x0⟩,⟨2164800,0xf000f0,0xaaaaaaaa,0x500050,0xaa5aaa5a,0x0,0x0,0x0⟩,⟨17318400,0xff00f000,0x11111111,0xee00e000,0xee11e111,0x0,0x0,0x0⟩]
abbrev f85 := fnN 20565600 17417312 3148288 m85 g85
abbrev r85 := rsN m85 g85 b85 6 w85
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c85 : checkNode 20565600 17417312 3148288 m85 g85 b85 6 l85 w85 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o85 : (r85).all (f85 6) = true := by decide +kernel
lemma s85 : SubRefute 20565600 6 := prove_submat c85 (ball_cons s20 ball_nil) o85
def l86 : List (ℕ × ℕ) := [(744128,6),(23091904,6),(23790272,6)]
def g86 : ℕ := 0x20820
def b86 : ℕ := 0x20820
def m86 : ℕ := 0x7ffffffff
def w86 : List W := [⟨704,0x3ff,0x42108421,0x3de,0x421087de,0x0,0x0,0x0⟩,⟨22528,0x7c00,0x18c6318c6,0x6400,0x18c6364c6,0x1000,0x0,0x1000⟩,⟨720896,0x1ff8000,0x210842108,0x17b8000,0x2117ba108,0x40,0x0,0x40⟩,⟨23068672,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0x1,0x0,0x1⟩,⟨2164800,0xf801f,0x4a5294a52,0x6800d,0x4a526ca4d,0x0,0x0,0x0⟩,⟨4329600,0x3e0003e0,0x318c6318c,0x26000260,0x326c6326c,0x0,0x0,0x0⟩,⟨17318400,0x7c1f07c00,0x42108421,0x781e07800,0x783e0f821,0x0,0x0,0x0⟩]
abbrev f86 := fnN 23812800 21577920 2234880 m86 g86
abbrev r86 := rsN m86 g86 b86 6 w86
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c86 : checkNode 23812800 21577920 2234880 m86 g86 b86 6 l86 w86 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o86 : (r86).all (f86 6) = true := by decide +kernel
lemma s86 : SubRefute 23812800 6 := prove_submat c86 (ball_cons s9 (ball_cons s22 (ball_cons s33 ball_nil))) o86
def l87 : List (ℕ × ℕ) := [(754423,7),(777952,7),(236775,7),(642675,7),(710325,7),(744150,7),(20083,6),(22197,6),(688821,6),(236551,6),(743446,6),(744128,6)]
def g87 : ℕ := 0x820820820820820820
def b87 : ℕ := 0x8a28a28a2861861861
def m87 : ℕ := 0xfffffffffffffff
def w87 : List W := [⟨23,0xfff,0xc30c30c30c30c3,0xf3c,0xc30c30c30c3f3c,0x40000000000000040,0x0,0x40000000000000040⟩,⟨736,0x3ffff000,0x104104104104104,0x3befb000,0x10410413befb104,0x1040000000000000,0x0,0x1040000000000000⟩,⟨23552,0x3ffc0000000,0x618618618618618,0x279c0000000,0x6186279d8618618,0x1000000000001,0x0,0x1000000000001⟩,⟨753664,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,0x41000000000,0x0,0x41000000000⟩,⟨33825,0xfc0fc003f000,0x41041041041041,0xf80f8003e000,0x41f81f8107e041,0x41000000040000000,0x0,0x41000000040000000⟩,⟨67650,0x3f000000fc003f,0x208208208208208,0x37000000dc0037,0x237208208dc8237,0x1040001000000,0x0,0x1040001000000⟩,⟨135300,0x3f000fc0,0xc30c30c30c30c30,0xf0003c0,0xc30c30c0fc303f0,0x1000040000,0x0,0x1000040000⟩,⟨541200,0xfc003f000000000,0x186186186186186,0xe40039000000000,0xe461b9186186186,0x40000000001000,0x0,0x40000000001000⟩]
abbrev f87 := fnN 777975 640230 137745 m87 g87
abbrev r87 := rsN m87 g87 b87 8 w87
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c87 : checkNode 777975 640230 137745 m87 g87 b87 8 l87 w87 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o87 : (r87).all (f87 8) = true := by decide +kernel
lemma s87 : SubRefute 777975 8 := prove_submat c87 (ball_cons s39 (ball_cons s43 (ball_cons s45 (ball_cons s47 (ball_cons s48 (ball_cons s49 (ball_cons s0 (ball_cons s1 (ball_cons s3 (ball_cons s5 (ball_cons s7 (ball_cons s9 ball_nil)))))))))))) o87
def l88 : List (ℕ × ℕ) := [(885627,7),(913248,7),(372075,7),(642675,7),(912411,7),(845625,7),(20083,6),(26425,6),(820025,6),(371723,6),(878618,6),(879424,6)]
def g88 : ℕ := 0x820820820820820820
def b88 : ℕ := 0x8a28a28a2861861861
def m88 : ℕ := 0xfffffffffffffff
def w88 : List W := [⟨27,0xfff,0xc30c30c30c30c3,0xf3c,0xc30c30c30c3f3c,0x40000000000000040,0x0,0x40000000000000040⟩,⟨864,0x3ffff000,0x104104104104104,0x3befb000,0x10410413befb104,0x1040000001000000,0x0,0x1040000001000000⟩,⟨27648,0x3ffc0000000,0x618618618618618,0x279c0000000,0x6186279d8618618,0x1000000000001,0x0,0x1000000000001⟩,⟨884736,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,0x41000000000,0x0,0x41000000000⟩,⟨33825,0xfc0fc003f000,0x41041041041041,0xf80f8003e000,0x41f81f8107e041,0x41000000000000000,0x0,0x41000000000000000⟩,⟨67650,0x3f000000fc003f,0x208208208208208,0x37000000dc0037,0x237208208dc8237,0x1040040000000,0x0,0x1040040000000⟩,⟨270600,0x3f000fc0,0xc30c30c30c30c30,0xf0003c0,0xc30c30c0fc303f0,0x1000040000,0x0,0x1000040000⟩,⟨541200,0xfc003f000000000,0x186186186186186,0xe40039000000000,0xe461b9186186186,0x40000000001000,0x0,0x40000000001000⟩]
abbrev f88 := fnN 913275 640362 272913 m88 g88
abbrev r88 := rsN m88 g88 b88 8 w88
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c88 : checkNode 913275 640362 272913 m88 g88 b88 8 l88 w88 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o88 : (r88).all (f88 8) = true := by decide +kernel
lemma s88 : SubRefute 913275 8 := prove_submat c88 (ball_cons s40 (ball_cons s44 (ball_cons s46 (ball_cons s47 (ball_cons s42 (ball_cons s50 (ball_cons s0 (ball_cons s2 (ball_cons s4 (ball_cons s6 (ball_cons s8 (ball_cons s10 ball_nil)))))))))))) o88
def l89 : List (ℕ × ℕ) := [(30653,7),(951229,7),(710325,7),(845625,7)]
def g89 : ℕ := 0x820820
def b89 : ℕ := 0x820820
def m89 : ℕ := 0x7fffffffffffffff
def w89 : List W := [⟨29,0x3fff,0x3060c183060c183,0x3e7c,0x3060c183060fe7c,0x0,0x0,0x0⟩,⟨928,0x7ffffc000,0x408102040810204,0x7bf7ec000,0x4081027bf7ec204,0x0,0x0,0x0⟩,⟨29696,0x1fff800000000,0x183060c183060c18,0x19f3800000000,0x18319f3983060c18,0x40,0x0,0x40⟩,⟨950272,0x7ffe000000000000,0x60c183060c183060,0x1f3e000000000000,0x1f3f83060c183060,0x1,0x0,0x1⟩,⟨33825,0xfe03f8001fc000,0x102040810204081,0xfc03f0001f8000,0x1fc07f0103f8081,0x0,0x0,0x0⟩,⟨135300,0xfe0007f,0x2850a142850a1428,0xae00057,0x2850a1428aea1457,0x40000,0x0,0x40000⟩,⟨270600,0x7f0003f80,0x50a142850a142850,0x2f0001780,0x50a14282fa1417d0,0x1000,0x0,0x1000⟩,⟨541200,0x7f01fc0000000000,0x60c183060c18306,0x7901e40000000000,0x790de43060c18306,0x0,0x0,0x0⟩]
abbrev f89 := fnN 980925 574892 406033 m89 g89
abbrev r89 := rsN m89 g89 b89 7 w89
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c89 : checkNode 980925 574892 406033 m89 g89 b89 7 l89 w89 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89 : (r89).all (f89 7) = true := by decide +kernel
lemma s89 : SubRefute 980925 7 := prove_submat c89 (ball_cons s38 (ball_cons s41 (ball_cons s48 (ball_cons s50 ball_nil)))) o89
def l90 : List (ℕ × ℕ) := [(24141536,7),(30439328,7),(19943008,6),(23091904,6)]
def g90 : ℕ := 0x820820
def b90 : ℕ := 0x861820
def m90 : ℕ := 0xffffffffffffff
def w90 : List W := [⟨992,0xfffffff,0x2040810204081,0xfdfbf7e,0x204081fdfbf7e,0x0,0x0,0x0⟩,⟨31744,0x3fff0000000,0x1c3870e1c3870e,0x38f10000000,0x1c3b8f11c3870e,0x0,0x0,0x0⟩,⟨32505856,0xfffc0000000000,0xe1c3870e1c3870,0x1e3c0000000000,0x1e3f870e1c3870,0x0,0x0,0x0⟩,⟨1049632,0x7f000007f,0x20408102040810,0x6f000006f,0x204086f204086f,0x40000,0x0,0x40000⟩,⟨2099264,0x3f80,0x44891224489122,0x2e80,0x4489122448aea2,0x40,0x0,0x40⟩,⟨4198528,0x1fc00001fc000,0x8102040810204,0x1ec00001ec000,0x9ec20409ec204,0x1000,0x0,0x1000⟩,⟨8397056,0xfe00000,0x91224489122448,0x6e00000,0x91224486f22448,0x41001,0x0,0x41001⟩,⟨16794112,0xfe03f800000000,0x2040810204081,0xfc03f000000000,0xfc07f010204081,0x0,0x0,0x0⟩]
abbrev f90 := fnN 32538592 20989408 11549184 m90 g90
abbrev r90 := rsN m90 g90 b90 7 w90
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c90 : checkNode 32538592 20989408 11549184 m90 g90 b90 7 l90 w90 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o90 : (r90).all (f90 7) = true := by decide +kernel
lemma s90 : SubRefute 32538592 7 := prove_submat c90 (ball_cons s56 (ball_cons s57 (ball_cons s20 (ball_cons s22 ball_nil)))) o90
def l91 : List (ℕ × ℕ) := [(19943027,8),(24140823,8),(7347431,7),(24118007,7),(23091904,6),(22197,6),(22042272,6)]
def g91 : ℕ := 0x20820820820
def b91 : ℕ := 0x228a2861820
def m91 : ℕ := 0x7fffffffffffffff
def w91 : List W := [⟨23,0x3fff,0x3060c183060c183,0x3e7c,0x3060c183060fe7c,0x1001000000,0x0,0x1001000000⟩,⟨736,0x7ffffc000,0x408102040810204,0x7bf7ec000,0x4081027bf7ec204,0x40,0x0,0x40⟩,⟨23552,0x1fff800000000,0x183060c183060c18,0x19f3800000000,0x18319f3983060c18,0x40000,0x0,0x40000⟩,⟨24117248,0x7ffe000000000000,0x60c183060c183060,0x1f3e000000000000,0x1f3f83060c183060,0x40000000,0x0,0x40000000⟩,⟨1049633,0x3f8001fc000,0x2142850a142850a1,0x2f000178000,0x214286f2143790a1,0x1000000,0x0,0x1000000⟩,⟨2099266,0xfe0007f,0x4891224489122448,0x6e00037,0x4891224486f22437,0x1040000000,0x0,0x1040000000⟩,⟨4198532,0xfe0007f0003f80,0x1020408102040810,0xde0006f0003780,0x10de4086f2043790,0x1,0x0,0x1⟩,⟨16794128,0x7f01fc0000000000,0x60c183060c18306,0x7901e40000000000,0x790de43060c18306,0x1000,0x0,0x1000⟩]
abbrev f91 := fnN 24141559 20989158 3152401 m91 g91
abbrev r91 := rsN m91 g91 b91 8 w91
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c91 : checkNode 24141559 20989158 3152401 m91 g91 b91 8 l91 w91 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o91 : (r91).all (f91 8) = true := by decide +kernel
lemma s91 : SubRefute 24141559 8 := prove_submat c91 (ball_cons s60 (ball_cons s53 (ball_cons s58 (ball_cons s51 (ball_cons s22 (ball_cons s1 (ball_cons s21 ball_nil))))))) o91
def l92 : List (ℕ × ℕ) := [(26240825,8),(30438429,8),(30439328,7),(13645229,7),(30409661,7),(29389696,6),(22197,6),(22042272,6)]
def g92 : ℕ := 0x820820820820
def b92 : ℕ := 0x8a28a1861820
def m92 : ℕ := 0x7fffffffffffffff
def w92 : List W := [⟨29,0x3fff,0x3060c183060c183,0x3e7c,0x3060c183060fe7c,0x40040001000,0x0,0x40040001000⟩,⟨928,0x7ffffc000,0x408102040810204,0x7bf7ec000,0x4081027bf7ec204,0x40,0x0,0x40⟩,⟨29696,0x1fff800000000,0x183060c183060c18,0x19f3800000000,0x18319f3983060c18,0x1000000,0x0,0x1000000⟩,⟨30408704,0x7ffe000000000000,0x60c183060c183060,0x1f3e000000000000,0x1f3f83060c183060,0x1000000000,0x0,0x1000000000⟩,⟨1049633,0x3f8001fc000,0x2142850a142850a1,0x2f000178000,0x214286f2143790a1,0x40000000,0x0,0x40000000⟩,⟨4198532,0xfe00000fe0007f,0x810204081020408,0xee00000ee00077,0x8ee20408ee20477,0x1,0x0,0x1⟩,⟨8397064,0x7f0003f80,0x50a142850a142850,0x2f0001780,0x50a14282fa1417d0,0x41000000000,0x0,0x41000000000⟩,⟨16794128,0x7f01fc0000000000,0x60c183060c18306,0x7901e40000000000,0x790de43060c18306,0x40000,0x0,0x40000⟩]
abbrev f92 := fnN 30439357 20989356 9450001 m92 g92
abbrev r92 := rsN m92 g92 b92 8 w92
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c92 : checkNode 30439357 20989356 9450001 m92 g92 b92 8 l92 w92 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o92 : (r92).all (f92 8) = true := by decide +kernel
lemma s92 : SubRefute 30439357 8 := prove_submat c92 (ball_cons s63 (ball_cons s55 (ball_cons s57 (ball_cons s59 (ball_cons s52 (ball_cons s24 (ball_cons s1 (ball_cons s21 ball_nil)))))))) o92
def l93 : List (ℕ × ℕ) := [(16220175,7),(14057901,7),(7569639,7)]
def g93 : ℕ := 0x20820
def b93 : ℕ := 0x20820
def m93 : ℕ := 0xfffffffffffffff
def w93 : List W := [⟨15,0x3ffff,0x41041041041041,0x3efbe,0x4104104107efbe,0x0,0x0,0x0⟩,⟨480,0x3fffffc0000,0x0,0x3fffffc0000,0x3fffffc0000,0x1,0x0,0x1⟩,⟨491520,0x3ffc0000000000,0x186186186186186,0x39e40000000000,0x1b9e46186186186,0x0,0x0,0x0⟩,⟨15728640,0xfc0000000000000,0xe38e38e38e38e38,0x1c0000000000000,0x1f8e38e38e38e38,0x0,0x0,0x0⟩,⟨1081377,0xfc0000fc0000,0x249249249249249,0xd80000d80000,0x249d89249d89249,0x0,0x0,0x0⟩,⟨2162754,0x3f00003f00003f,0x410410410410410,0x2f00002f00002f,0x42f41042f41042f,0x40,0x0,0x40⟩,⟨4325508,0xfc0000fc0000fc0,0x82082082082082,0xf40000f40000f40,0xf42082f42082f42,0x0,0x0,0x0⟩,⟨8651016,0x3f00003f000,0x924924924924924,0x1b00001b000,0x92491b92491b924,0x1000,0x0,0x1000⟩]
abbrev f93 := fnN 16220655 4293102 11927553 m93 g93
abbrev r93 := rsN m93 g93 b93 7 w93
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c93 : checkNode 16220655 4293102 11927553 m93 g93 b93 7 l93 w93 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o93 : (r93).all (f93 7) = true := by decide +kernel
lemma s93 : SubRefute 16220655 7 := prove_submat c93 (ball_cons s64 (ball_cons s72 (ball_cons s71 ball_nil))) o93
def l94 : List (ℕ × ℕ) := [(24870935,7),(22708917,7),(24118007,7),(20546163,7),(754423,7),(7569639,7),(688821,6),(7569415,6),(22708245,6),(23789590,6),(22708896,6),(23790272,6),(19923571,6)]
def g94 : ℕ := 0x20820820820820820820
def b94 : ℕ := 0x228a28a28a2861861861
def m94 : ℕ := 0xfffffffffffffff
def w94 : List W := [⟨23,0xfff,0xc30c30c30c30c3,0xf3c,0xc30c30c30c3f3c,0x41000000000000000,0x0,0x41000000000000000⟩,⟨736,0x3ffff000,0x104104104104104,0x3befb000,0x10410413befb104,0x41040000000001,0x0,0x41040000000001⟩,⟨753664,0xffffc0000000,0x208208208208208,0xdf7dc0000000,0x208df7dc8208208,0x1000000000000001000,0x0,0x1000000000000001000⟩,⟨24117248,0xfff000000000000,0xc30c30c30c30c30,0x3cf000000000000,0x3cfc30c30c30c30,0x1001000000,0x0,0x1001000000⟩,⟨1081377,0xfc003f000,0x451451451451451,0xb8002e000,0x451451b9146e451,0x40040000000000000,0x0,0x40040000000000000⟩,⟨2162754,0x3f000fc003f,0x820820820820820,0x1f0007c001f,0x82081f8207e081f,0x1001001000000040,0x0,0x1001001000000040⟩,⟨4325508,0x3f00003f000fc0,0x208208208208208,0x37000037000dc0,0x237208237208dc8,0x1000000000000040000,0x0,0x1000000000000040000⟩,⟨17302032,0xfc0fc0000000000,0x186186186186186,0xe40e40000000000,0xe46e46186186186,0x40040000000,0x0,0x40040000000⟩]
abbrev f94 := fnN 24871671 21594342 3277329 m94 g94
abbrev r94 := rsN m94 g94 b94 8 w94
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c94 : checkNode 24871671 21594342 3277329 m94 g94 b94 8 l94 w94 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o94_0 : ((r94).take 23).all (f94 8) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o94_1 : ((r94).drop 23).all (f94 8) = true := by decide +kernel
lemma o94 : (r94).all (f94 8) = true :=
  all_first r94 (f94 8) 23 o94_0 o94_1
lemma s94 : SubRefute 24871671 8 := prove_submat c94 (ball_cons s65 (ball_cons s74 (ball_cons s51 (ball_cons s73 (ball_cons s39 (ball_cons s71 (ball_cons s3 (ball_cons s25 (ball_cons s27 (ball_cons s28 (ball_cons s32 (ball_cons s33 (ball_cons s11 ball_nil))))))))))))) o94
def l95 : List (ℕ × ℕ) := [(27034425,8),(29196315,7),(20546163,7),(885627,7),(28115802,7),(28114970,6),(28115776,6),(19923571,6)]
def g95 : ℕ := 0x820820820820
def b95 : ℕ := 0x8a28a1861860
def m95 : ℕ := 0x7fffffffffffffff
def w95 : List W := [⟨27,0x3fff,0x3060c183060c183,0x3e7c,0x3060c183060fe7c,0x1000000000,0x0,0x1000000000⟩,⟨864,0x7ffffc000,0x408102040810204,0x7bf7ec000,0x4081027bf7ec204,0x40000040,0x0,0x40000040⟩,⟨884736,0xfffff800000000,0x810204081020408,0xefdfb800000000,0x8efdfb881020408,0x40000000000,0x0,0x40000000000⟩,⟨28311552,0x7f00000000000000,0x70e1c3870e1c3870,0xf00000000000000,0xfe1c3870e1c3870,0x40000,0x0,0x40000⟩,⟨1081377,0x3f8001fc000,0x1122448912244891,0x370001b8000,0x11224771123b8891,0x1041000000,0x0,0x1041000000⟩,⟨2162754,0x1fc000fe0007f,0x2040810204081020,0x17c000be0005f,0x20417d020be8105f,0x1,0x0,0x1⟩,⟨8651016,0x7f0003f80,0x4891224489122448,0x370001b80,0x4891224379121bc8,0x40000001000,0x0,0x40000001000⟩,⟨17302032,0x7ffe000000000000,0x60c183060c18306,0x79f2000000000000,0x79f2183060c18306,0x0,0x0,0x0⟩]
abbrev f95 := fnN 29197179 17400170 11797009 m95 g95
abbrev r95 := rsN m95 g95 b95 8 w95
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c95 : checkNode 29197179 17400170 11797009 m95 g95 b95 8 l95 w95 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o95 : (r95).all (f95 8) = true := by decide +kernel
lemma s95 : SubRefute 29197179 8 := prove_submat c95 (ball_cons s75 (ball_cons s66 (ball_cons s73 (ball_cons s40 (ball_cons s76 (ball_cons s30 (ball_cons s35 (ball_cons s11 ball_nil)))))))) o95
def l96 : List (ℕ × ℕ) := [(27034425,8),(31359005,8),(31359904,7),(14057901,7),(30409661,7),(30278528,6),(688821,6),(22708896,6)]
def g96 : ℕ := 0x820820820820
def b96 : ℕ := 0x8a28a1861820
def m96 : ℕ := 0x7fffffffffffffff
def w96 : List W := [⟨29,0x3fff,0x3060c183060c183,0x3e7c,0x3060c183060fe7c,0x40040001000,0x0,0x40040001000⟩,⟨928,0x7ffffc000,0x408102040810204,0x7bf7ec000,0x4081027bf7ec204,0x40,0x0,0x40⟩,⟨950272,0x1fff800000000,0x183060c183060c18,0x19f3800000000,0x18319f3983060c18,0x1000000,0x0,0x1000000⟩,⟨30408704,0x7ffe000000000000,0x60c183060c183060,0x1f3e000000000000,0x1f3f83060c183060,0x1000000000,0x0,0x1000000000⟩,⟨1081377,0x3f8001fc000,0x2142850a142850a1,0x2f000178000,0x214286f2143790a1,0x40000000,0x0,0x40000000⟩,⟨4325508,0xfe00000fe0007f,0x810204081020408,0xee00000ee00077,0x8ee20408ee20477,0x1,0x0,0x1⟩,⟨8651016,0x7f0003f80,0x50a142850a142850,0x2f0001780,0x50a14282fa1417d0,0x41000000000,0x0,0x41000000000⟩,⟨17302032,0x7f01fc0000000000,0x60c183060c18306,0x7901e40000000000,0x790de43060c18306,0x40000,0x0,0x40000⟩]
abbrev f96 := fnN 31359933 21529004 9830929 m96 g96
abbrev r96 := rsN m96 g96 b96 8 w96
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c96 : checkNode 31359933 21529004 9830929 m96 g96 b96 8 l96 w96 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o96 : (r96).all (f96 8) = true := by decide +kernel
lemma s96 : SubRefute 31359933 8 := prove_submat c96 (ball_cons s75 (ball_cons s67 (ball_cons s69 (ball_cons s72 (ball_cons s52 (ball_cons s36 (ball_cons s3 (ball_cons s32 ball_nil)))))))) o96
def l97 : List (ℕ × ℕ) := [(7576583,8),(16220175,7),(14070797,7),(11906059,7),(371723,6),(13644813,6),(14057485,6),(7576576,6)]
def g97 : ℕ := 0x820820820820
def b97 : ℕ := 0x8a28a2861860
def m97 : ℕ := 0x7fffffffffffffff
def w97 : List W := [⟨15,0x7ffffff,0x40201008040201,0x7fbfdfe,0x4020100ffbfdfe,0x40000000000,0x0,0x40000000000⟩,⟨15360,0xff8000000,0x381c0e070381c0e,0xf88000000,0x381c0ef88381c0e,0x1000000040,0x0,0x1000000040⟩,⟨491520,0x3ffff000000000,0xc06030180c06030,0x39fcf000000000,0xc39fcf180c06030,0x40000000,0x0,0x40000000⟩,⟨15728640,0x7fc0000000000000,0x70381c0e070381c0,0xfc0000000000000,0xff81c0e070381c0,0x1000000,0x0,0x1000000⟩,⟨1082369,0x1ffff8000000,0x1048241209048241,0x1bedf0000000,0x10483bedf1048241,0x0,0x0,0x0⟩,⟨2164738,0x3fe000000001ff,0x2090482412090482,0x2fa0000000017d,0x20afa8241209057d,0x1040001000,0x0,0x1040001000⟩,⟨4329476,0x7fc000000003fe00,0x5028140a0502814,0x7ac000000003d600,0x7ac28140a053d614,0x1040000,0x0,0x1040000⟩,⟨8658952,0x7fc0000,0x4a25128944a25128,0x35c0000,0x4a251289435e5128,0x40000000001,0x0,0x40000000001⟩]
abbrev f97 := fnN 16235535 4293646 11941889 m97 g97
abbrev r97 := rsN m97 g97 b97 8 w97
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c97 : checkNode 16235535 4293646 11941889 m97 g97 b97 8 l97 w97 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o97_0 : ((r97).take 4).all (f97 8) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o97_1 : ((r97).drop 4).all (f97 8) = true := by decide +kernel
lemma o97 : (r97).all (f97 8) = true :=
  all_first r97 (f97 8) 4 o97_0 o97_1
lemma s97 : SubRefute 16235535 8 := prove_submat c97 (ball_cons s78 (ball_cons s64 (ball_cons s80 (ball_cons s79 (ball_cons s6 (ball_cons s14 (ball_cons s26 (ball_cons s37 ball_nil)))))))) o97
def l98 : List (ℕ × ℕ) := [(7576583,8),(24140823,8),(20565011,7),(24894464,7),(22729749,7),(743446,6),(23789590,6)]
def g98 : ℕ := 0x20820820820
def b98 : ℕ := 0x228a1861820
def m98 : ℕ := 0x7fffffffffffffff
def w98 : List W := [⟨23,0x3fff,0x3060c183060c183,0x3e7c,0x3060c183060fe7c,0x40000,0x0,0x40000⟩,⟨23552,0xfffc000,0xc183060c183060c,0xe7cc000,0xc183060ce7cc60c,0x1000000000,0x0,0x1000000000⟩,⟨753664,0x1fffff0000000,0x1020408102040810,0x1bf7ef0000000,0x1021bf7ef2040810,0x40,0x0,0x40⟩,⟨24117248,0x7ffe000000000000,0x60c183060c183060,0x1f3e000000000000,0x1f3f83060c183060,0x40000000,0x0,0x40000000⟩,⟨1082369,0x7f01fc000,0x2142850a142850a1,0x5e0178000,0x2142850de43790a1,0x1040000000,0x0,0x1040000000⟩,⟨2164738,0x3f80000007f,0x4489122448912244,0x1d80000003b,0x448911dc4891223b,0x1000000,0x0,0x1000000⟩,⟨4329476,0xfe000000003f80,0x183060c183060c18,0xce000000003380,0x18ce60c183063398,0x1000,0x0,0x1000⟩,⟨17317904,0x7f01fc000fe00000,0x204081020408102,0x7d01f4000fa00000,0x7d05f4102fa08102,0x1,0x0,0x1⟩]
abbrev f98 := fnN 24894487 21611526 3282961 m98 g98
abbrev r98 := rsN m98 g98 b98 8 w98
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c98 : checkNode 24894487 21611526 3282961 m98 g98 b98 8 l98 w98 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o98 : (r98).all (f98 8) = true := by decide +kernel
lemma s98 : SubRefute 24894487 8 := prove_submat c98 (ball_cons s78 (ball_cons s53 (ball_cons s81 (ball_cons s77 (ball_cons s82 (ball_cons s7 (ball_cons s28 ball_nil))))))) o98
def l99 : List (ℕ × ℕ) := [(29196315,7),(20565011,7),(912411,7),(28339227,7),(11906059,7),(371723,6),(878618,6),(28114970,6),(19942419,6),(26240025,6),(27033625,6)]
def g99 : ℕ := 0x20820820820820820
def b99 : ℕ := 0x228a28a28a1861861
def m99 : ℕ := 0xffffffffffffffff
def w99 : List W := [⟨27,0xffff,0x303030303030303,0xfcfc,0x30303030303fcfc,0x0,0x0,0x0⟩,⟨27648,0xffff0000,0xc0c0c0c0c0c0c0c,0xf3f30000,0xc0c0c0cf3f30c0c,0x1000040000000001,0x0,0x1000040000000001⟩,⟨884736,0xffffff00000000,0x1010101010101010,0xefefef00000000,0x10efefef10101010,0x41000000040000,0x0,0x41000000040000⟩,⟨28311552,0xff00000000000000,0xe0e0e0e0e0e0e0e0,0x1f00000000000000,0x1fe0e0e0e0e0e0e0,0x1040001000,0x0,0x1040001000⟩,⟨1082369,0xff00ff0000,0x2121212121212121,0xde00de0000,0x212121de21de2121,0x41000000000,0x0,0x41000000000⟩,⟨2164738,0xff00000000ff,0x4444444444444444,0xbb00000000bb,0x4444bb44444444bb,0x1040000000000000,0x0,0x1040000000000000⟩,⟨8658952,0xff00,0x9898989898989898,0x6700,0x9898989898986798,0x1000000000040,0x0,0x1000000000040⟩,⟨17317904,0xffff0000ff000000,0x202020202020202,0xfdfd0000fd000000,0xfdfd0202fd020202,0x41000000,0x0,0x41000000⟩]
abbrev f99 := fnN 29223963 17417226 11806737 m99 g99
abbrev r99 := rsN m99 g99 b99 8 w99
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c99 : checkNode 29223963 17417226 11806737 m99 g99 b99 8 l99 w99 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o99_0 : ((r99).take 16).all (f99 8) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o99_1 : (((r99).drop 16).take 8).all (f99 8) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o99_2 : ((r99).drop 24).all (f99 8) = true := by decide +kernel
lemma o99 : (r99).all (f99 8) = true :=
  all_first r99 (f99 8) 16 o99_0 (all_next r99 (f99 8) 16 8 o99_1 o99_2)
lemma s99 : SubRefute 29223963 8 := prove_submat c99 (ball_cons s66 (ball_cons s81 (ball_cons s42 (ball_cons s54 (ball_cons s79 (ball_cons s6 (ball_cons s8 (ball_cons s30 (ball_cons s15 (ball_cons s18 (ball_cons s29 ball_nil))))))))))) o99
def l100 : List (ℕ × ℕ) := [(23812800,7),(24894464,7),(7576800,7),(777952,7),(20565600,7),(744128,6),(19943008,6),(23091904,6),(22042272,6),(22708896,6),(23790272,6),(7576576,6)]
def g100 : ℕ := 0x820820820820820820
def b100 : ℕ := 0x8a28a28a28a1861861
def m100 : ℕ := 0xfffffffffffffff
def w100 : List W := [⟨736,0x3ffff,0x41041041041041,0x3efbe,0x4104104107efbe,0x40000000000000040,0x0,0x40000000000000040⟩,⟨23552,0x3ffc0000,0x186186186186186,0x39e40000,0x1861861b9e46186,0x1040000000000000,0x0,0x1040000000000000⟩,⟨753664,0xffffc0000000,0x208208208208208,0xdf7dc0000000,0x208df7dc8208208,0x1041000000000,0x0,0x1041000000000⟩,⟨24117248,0xfff000000000000,0xc30c30c30c30c30,0x3cf000000000000,0x3cfc30c30c30c30,0x40040000,0x0,0x40040000⟩,⟨1082400,0xfc0fc003f,0x410410410410410,0xbc0bc002f,0x410410bd0bd042f,0x1000040040000001,0x0,0x1000040040000001⟩,⟨2164800,0x3f000000fc0,0x8a28a28a28a28a2,0x1d000000740,0x8a289d8a28a2762,0x41000000000000,0x0,0x41000000000000⟩,⟨4329600,0x3f00000003f000,0x30c30c30c30c30c,0x33000000033000,0x33330c30c33330c,0x1001000000,0x0,0x1001000000⟩,⟨17318400,0xfc0fc003f000000,0x41041041041041,0xf80f8003e000000,0xf81f8107e041041,0x40000000000001000,0x0,0x40000000000001000⟩]
abbrev f100 := fnN 24895200 21611744 3283456 m100 g100
abbrev r100 := rsN m100 g100 b100 8 w100
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c100 : checkNode 24895200 21611744 3283456 m100 g100 b100 8 l100 w100 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o100_0 : ((r100).take 23).all (f100 8) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o100_1 : ((r100).drop 23).all (f100 8) = true := by decide +kernel
lemma o100 : (r100).all (f100 8) = true :=
  all_first r100 (f100 8) 23 o100_0 o100_1
lemma s100 : SubRefute 24895200 8 := prove_submat c100 (ball_cons s86 (ball_cons s77 (ball_cons s84 (ball_cons s43 (ball_cons s85 (ball_cons s9 (ball_cons s20 (ball_cons s22 (ball_cons s21 (ball_cons s32 (ball_cons s33 (ball_cons s37 ball_nil)))))))))))) o100
def l101 : List (ℕ × ℕ) := [(913248,7),(20565600,7),(26240800,6),(27034400,6),(28115776,6)]
def g101 : ℕ := 0x20820820
def b101 : ℕ := 0x21861820
def m101 : ℕ := 0x7fffffffffffffff
def w101 : List W := [⟨864,0x1fffff,0x102040810204081,0x1fbf7e,0x1020408103fbf7e,0x0,0x0,0x0⟩,⟨27648,0x7ffe00000,0x60c183060c18306,0x79f200000,0x60c18379f218306,0x1040000,0x0,0x1040000⟩,⟨884736,0xfffff800000000,0x810204081020408,0xefdfb800000000,0x8efdfb881020408,0x1000,0x0,0x1000⟩,⟨28311552,0x7f00000000000000,0x70e1c3870e1c3870,0xf00000000000000,0xfe1c3870e1c3870,0x1,0x0,0x1⟩,⟨1082400,0x3f80fe0007f,0x1020408102040810,0x3780de0006f,0x102043790de4086f,0x1000000,0x0,0x1000000⟩,⟨2164800,0x1fc0000003f80,0x2244891224489122,0x1740000002e80,0x224575122448aea2,0x41000,0x0,0x41000⟩,⟨8659200,0x1fc000,0x4c993264c993264c,0xcc000,0x4c993264c98ce64c,0x40,0x0,0x40⟩,⟨17318400,0x7ffe0007f0000000,0x102040810204081,0x7efc0007e0000000,0x7efc040fe0204081,0x0,0x0,0x0⟩]
abbrev f101 := fnN 29224800 17417568 11807232 m101 g101
abbrev r101 := rsN m101 g101 b101 7 w101
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c101 : checkNode 29224800 17417568 11807232 m101 g101 b101 7 l101 w101 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o101 : (r101).all (f101 7) = true := by decide +kernel
lemma s101 : SubRefute 29224800 7 := prove_submat c101 (ball_cons s44 (ball_cons s85 (ball_cons s23 (ball_cons s34 (ball_cons s35 ball_nil))))) o101
def l102 : List (ℕ × ℕ) := [(32441280,7),(23812800,7),(879424,6),(29389696,6)]
def g102 : ℕ := 0x820820
def b102 : ℕ := 0x861820
def m102 : ℕ := 0xffffffffffffffff
def w102 : List W := [⟨960,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,0x0,0x0,0x0⟩,⟨30720,0xff000000,0xe0e0e0e0e0e0e0e,0xf1000000,0xe0e0e0ef10e0e0e,0x1,0x0,0x1⟩,⟨983040,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,0x40000,0x0,0x40000⟩,⟨31457280,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,0x1000,0x0,0x1000⟩,⟨2164800,0xff000000ff,0x4242424242424242,0xbd000000bd,0x424242bd424242bd,0x40000,0x0,0x40000⟩,⟨4329600,0xff00000000ff00,0x1414141414141414,0xeb00000000eb00,0x14eb14141414eb14,0x1000,0x0,0x1000⟩,⟨8659200,0xff0000,0xa8a8a8a8a8a8a8a8,0x570000,0xa8a8a8a8a857a8a8,0x40,0x0,0x40⟩,⟨17318400,0xff00ff00ff000000,0x101010101010101,0xfe00fe00fe000000,0xfe01fe01fe010101,0x0,0x0,0x0⟩]
abbrev f102 := fnN 32472000 21578176 10893824 m102 g102
abbrev r102 := rsN m102 g102 b102 7 w102
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c102 : checkNode 32472000 21578176 10893824 m102 g102 b102 7 l102 w102 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o102 : (r102).all (f102 7) = true := by decide +kernel
lemma s102 : SubRefute 32472000 7 := prove_submat c102 (ball_cons s70 (ball_cons s86 (ball_cons s10 (ball_cons s24 ball_nil)))) o102
def l103 : List (ℕ × ℕ) := [(7576583,8),(7347431,7),(7576800,7),(236775,7),(7569639,7)]
def g103 : ℕ := 0x20820820
def b103 : ℕ := 0x21861860
def m103 : ℕ := 0x3fffffffffffff
def w103 : List W := [⟨7,0xfff,0x1041041041041,0xfbe,0x1041041041fbe,0x1000,0x0,0x1000⟩,⟨224,0x3ffff000,0x0,0x3ffff000,0x3ffff000,0x1,0x0,0x1⟩,⟨7168,0xfc0000000,0x6186186186186,0xe40000000,0x6186e46186186,0x1000000,0x0,0x1000000⟩,⟨229376,0xfff000000000,0x8208208208208,0xdf7000000000,0x8df7208208208,0x40,0x0,0x40⟩,⟨7340032,0x3f000000000000,0x30c30c30c30c30,0xf000000000000,0xfc30c30c30c30,0x40000,0x0,0x40000⟩,⟨1082401,0x3ffc003f000,0x11451451451451,0x2eb8002e000,0x1146eb9146e451,0x0,0x0,0x0⟩,⟨2164802,0xfc0000fc003f,0x228a28a28a28a2,0x74000074001d,0x227628a276289d,0x0,0x0,0x0⟩,⟨4329604,0x3f00003f000fc0,0xc30c30c30c30c,0x33000033000cc0,0x3330c33330cccc,0x0,0x0,0x0⟩]
abbrev f103 := fnN 7576807 4293862 3282945 m103 g103
abbrev r103 := rsN m103 g103 b103 8 w103
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c103 : checkNode 7576807 4293862 3282945 m103 g103 b103 8 l103 w103 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o103_0 : ((r103).take 3).all (f103 8) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o103_1 : ((r103).drop 3).all (f103 8) = true := by decide +kernel
lemma o103 : (r103).all (f103 8) = true :=
  all_first r103 (f103 8) 3 o103_0 o103_1
lemma s103 : SubRefute 7576807 8 := prove_submat c103 (ball_cons s78 (ball_cons s58 (ball_cons s84 (ball_cons s45 (ball_cons s71 ball_nil))))) o103
def l104 : List (ℕ × ℕ) := [(372075,7),(11906059,7)]
def g104 : ℕ := 0x820
def b104 : ℕ := 0x820
def m104 : ℕ := 0xffffffffffffff
def w104 : List W := [⟨11,0x3fff,0x2040810204081,0x3f7e,0x2040810207f7e,0x0,0x0,0x0⟩,⟨352,0x7ffffc000,0x0,0x7ffffc000,0x7ffffc000,0x40,0x0,0x40⟩,⟨11264,0x3f800000000,0xc183060c18306,0x3c800000000,0xc1bc860c18306,0x0,0x0,0x0⟩,⟨360448,0xfffc0000000000,0x10204081020408,0xefdc0000000000,0xefdc4081020408,0x0,0x0,0x0⟩,⟨11534336,0x0,0xe1c3870e1c3870,0x0,0xe1c3870e1c3870,0x1,0x0,0x1⟩,⟨1082401,0x1fff8001fc000,0x22448912244891,0x1bb70001b8000,0x23bb71123b8891,0x0,0x0,0x0⟩,⟨2164802,0xfe00000fe0007f,0x44891224489122,0xba00000ba0005d,0xba89122ba8915d,0x0,0x0,0x0⟩,⟨8659208,0x7f0003f80,0x993264c993264c,0x330001980,0x993263399319cc,0x0,0x0,0x0⟩]
abbrev f104 := fnN 11906411 99690 11806721 m104 g104
abbrev r104 := rsN m104 g104 b104 7 w104
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c104 : checkNode 11906411 99690 11806721 m104 g104 b104 7 l104 w104 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o104 : (r104).all (f104 7) = true := by decide +kernel
lemma s104 : SubRefute 11906411 7 := prove_submat c104 (ball_cons s46 (ball_cons s79 ball_nil)) o104
def l105 : List (ℕ × ℕ) := [(13645229,7),(14057901,7),(14070797,7)]
def g105 : ℕ := 0x20820
def b105 : ℕ := 0x20820
def m105 : ℕ := 0xffffffffffffff
def w105 : List W := [⟨13,0x3fff,0x2040810204081,0x3f7e,0x2040810207f7e,0x0,0x0,0x0⟩,⟨416,0x7ffffc000,0x0,0x7ffffc000,0x7ffffc000,0x1000,0x0,0x1000⟩,⟨13312,0x3f800000000,0xc183060c18306,0x3c800000000,0xc1bc860c18306,0x40,0x0,0x40⟩,⟨425984,0x1fc0000000000,0x3060c183060c18,0x19c0000000000,0x319cc183060c18,0x1,0x0,0x1⟩,⟨13631488,0xfe000000000000,0xc183060c183060,0x3e000000000000,0x3f83060c183060,0x0,0x0,0x0⟩,⟨1082401,0x1fff8001fc000,0x42850a142850a1,0x17af000178000,0x437af2143790a1,0x0,0x0,0x0⟩,⟨4329604,0xfe00000fe0007f,0x142850a142850a,0xea00000ea00075,0xea2850aea28575,0x0,0x0,0x0⟩,⟨8659208,0x7f0003f80,0xa952a54a952a54,0x2b0001580,0xa952a2ba9515d4,0x0,0x0,0x0⟩]
abbrev f105 := fnN 14071213 4228524 9842689 m105 g105
abbrev r105 := rsN m105 g105 b105 7 w105
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c105 : checkNode 14071213 4228524 9842689 m105 g105 b105 7 l105 w105 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o105 : (r105).all (f105 7) = true := by decide +kernel
lemma s105 : SubRefute 14071213 7 := prove_submat c105 (ball_cons s59 (ball_cons s72 (ball_cons s80 ball_nil))) o105
def l106 : List (ℕ × ℕ) := [(19943027,8),(20546163,7),(20565011,7),(642675,7),(20565600,7)]
def g106 : ℕ := 0x20820820
def b106 : ℕ := 0x21861860
def m106 : ℕ := 0x3fffffffffffff
def w106 : List W := [⟨19,0x3f,0x30c30c30c30c3,0x3c,0x30c30c30c30fc,0x1000000,0x0,0x1000000⟩,⟨608,0x3ffc0,0x4104104104104,0x3bec0,0x410410413bec4,0x1000,0x0,0x1000⟩,⟨19456,0x3ffc0000,0x8208208208208,0x37dc0000,0x8208237dc8208,0x40,0x0,0x40⟩,⟨622592,0xffffc0000000,0x0,0xffffc0000000,0xffffc0000000,0x1,0x0,0x1⟩,⟨19922944,0x3f000000000000,0x30c30c30c30c30,0xf000000000000,0xfc30c30c30c30,0x40000,0x0,0x40000⟩,⟨1082401,0xfc0fc0fc0,0x11451451451451,0xb80b80b80,0x11451b91b91b91,0x0,0x0,0x0⟩,⟨2164802,0x3f00003f03f,0x28a28a28a28a28,0x17000017017,0x28a17a28a17a17,0x0,0x0,0x0⟩,⟨17318416,0x3ffc003f000000,0x6186186186186,0x39e40039000000,0x39e461b9186186,0x0,0x0,0x0⟩]
abbrev f106 := fnN 20565619 17417314 3148305 m106 g106
abbrev r106 := rsN m106 g106 b106 8 w106
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c106 : checkNode 20565619 17417314 3148305 m106 g106 b106 8 l106 w106 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o106_0 : ((r106).take 3).all (f106 8) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o106_1 : ((r106).drop 3).all (f106 8) = true := by decide +kernel
lemma o106 : (r106).all (f106 8) = true :=
  all_first r106 (f106 8) 3 o106_0 o106_1
lemma s106 : SubRefute 20565619 8 := prove_submat c106 (ball_cons s60 (ball_cons s73 (ball_cons s81 (ball_cons s47 (ball_cons s85 ball_nil))))) o106
def l107 : List (ℕ × ℕ) := [(22042293,7),(22708917,7),(710325,7),(22729749,7)]
def g107 : ℕ := 0x820820
def b107 : ℕ := 0x820820
def m107 : ℕ := 0x3fffffffffffff
def w107 : List W := [⟨21,0x3f,0x30c30c30c30c3,0x3c,0x30c30c30c30fc,0x0,0x0,0x0⟩,⟨672,0x3ffc0,0x4104104104104,0x3bec0,0x410410413bec4,0x40000,0x0,0x40000⟩,⟨21504,0x3ffc0000,0x8208208208208,0x37dc0000,0x8208237dc8208,0x40,0x0,0x40⟩,⟨688128,0x3ffc0000000,0x10410410410410,0x2fbc0000000,0x1042fbd0410410,0x1,0x0,0x1⟩,⟨22020096,0x3ffc0000000000,0x20820820820820,0x1f7c0000000000,0x1f7e0820820820,0x1000,0x0,0x1000⟩,⟨1082401,0xfc0fc0fc0,0x21861861861861,0x780780780,0x218617a17a17a1,0x0,0x0,0x0⟩,⟨4329604,0xfc000003f03f,0x18618618618618,0x9c0000027027,0x189d8618627627,0x0,0x0,0x0⟩,⟨17318416,0x3f03f03f000000,0x6186186186186,0x39039039000000,0x391b91b9186186,0x0,0x0,0x0⟩]
abbrev f107 := fnN 22730421 21546148 1184273 m107 g107
abbrev r107 := rsN m107 g107 b107 7 w107
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c107 : checkNode 22730421 21546148 1184273 m107 g107 b107 7 l107 w107 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o107 : (r107).all (f107 7) = true := by decide +kernel
lemma s107 : SubRefute 22730421 7 := prove_submat c107 (ball_cons s61 (ball_cons s74 (ball_cons s48 (ball_cons s82 ball_nil)))) o107
def l108 : List (ℕ × ℕ) := [(23812118,7),(23812800,7),(744150,7),(23091926,7)]
def g108 : ℕ := 0x820820
def b108 : ℕ := 0x820820
def m108 : ℕ := 0x3fffffffffffff
def w108 : List W := [⟨22,0xfff,0x1041041041041,0xfbe,0x1041041041fbe,0x40,0x0,0x40⟩,⟨704,0xfff000,0x2082082082082,0xf7d000,0x2082082f7d082,0x1,0x0,0x1⟩,⟨22528,0x3f000000,0xc30c30c30c30c,0x33000000,0xc30c33330c30c,0x0,0x0,0x0⟩,⟨720896,0x3ffc0000000,0x10410410410410,0x2fbc0000000,0x1042fbd0410410,0x40000,0x0,0x40000⟩,⟨23068672,0x3ffc0000000000,0x20820820820820,0x1f7c0000000000,0x1f7e0820820820,0x1000,0x0,0x1000⟩,⟨2164802,0xfc003f03f,0x24924924924924,0x6c001b01b,0x249246e491b91b,0x0,0x0,0x0⟩,⟨4329604,0xfc0000fc0fc0,0x18618618618618,0x9c00009c09c0,0x189d86189d89d8,0x0,0x0,0x0⟩,⟨17318416,0x3f03f03f000000,0x30c30c30c30c3,0x3c03c03c000000,0x3c0fc0fc0c30c3,0x0,0x0,0x0⟩]
abbrev f108 := fnN 23812822 21577926 2234896 m108 g108
abbrev r108 := rsN m108 g108 b108 7 w108
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c108 : checkNode 23812822 21577926 2234896 m108 g108 b108 7 l108 w108 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o108 : (r108).all (f108 7) = true := by decide +kernel
lemma s108 : SubRefute 23812822 7 := prove_submat c108 (ball_cons s83 (ball_cons s86 (ball_cons s49 (ball_cons s62 ball_nil)))) o108
def l109 : List (ℕ × ℕ) := [(31359933,9),(29197179,9),(24871671,9)]
def g109 : ℕ := 0x20820
def b109 : ℕ := 0x20820
def m109 : ℕ := 0xffffffffffffffffffffffff
def w109 : List W := [⟨31,0xffffff,0x30303030303030303030303,0xfcfcfc,0x30303030303030303fcfcfc,0x0,0x0,0x0⟩,⟨992,0xffffffff000000,0x40404040404040404040404,0xfbfbfbfb000000,0x404040404fbfbfbfb040404,0x0,0x0,0x0⟩,⟨1015808,0xffffff00000000000000,0x181818181818181818181818,0xe7e7e700000000000000,0x1818e7e7e718181818181818,0x0,0x0,0x0⟩,⟨32505856,0xffff00000000000000000000,0xe0e0e0e0e0e0e0e0e0e0e0e0,0x1f1f00000000000000000000,0x1f1fe0e0e0e0e0e0e0e0e0e0,0x0,0x0,0x0⟩,⟨1081377,0xff000000ff000000,0x212121212121212121212121,0xde000000de000000,0x21212121de212121de212121,0x0,0x0,0x0⟩,⟨2162754,0xff000000ff000000ff,0x404040404040404040404040,0xbf000000bf000000bf,0x404040bf404040bf404040bf,0x1,0x0,0x1⟩,⟨4325508,0xff00000000ff000000ff00,0x80808080808080808080808,0xf700000000f7000000f700,0x8f708080808f7080808f708,0x40,0x0,0x40⟩,⟨8651016,0xff000000ff0000,0x909090909090909090909090,0x6f0000006f0000,0x90909090906f9090906f9090,0x1000,0x0,0x1000⟩,⟨17302032,0xff00ff000000000000000000,0x60606060606060606060606,0xf900f9000000000000000000,0xf906f9060606060606060606,0x0,0x0,0x0⟩]
abbrev f109 := fnN 33522687 21594606 11928081 m109 g109
abbrev r109 := rsN m109 g109 b109 9 w109
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c109 : checkNode 33522687 21594606 11928081 m109 g109 b109 9 l109 w109 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o109 : (r109).all (f109 9) = true := by decide +kernel
lemma s109 : SubRefute 33522687 9 := prove_submat c109 (ball_cons s96 (ball_cons s95 (ball_cons s94 ball_nil))) o109
def l110 : List (ℕ × ℕ) := [(24894487,9),(16235535,9),(29223963,9),(30438429,8),(31359005,8)]
def g110 : ℕ := 0x20820820
def b110 : ℕ := 0x21860820
def m110 : ℕ := 0xfffffffffffffffffffffffff
def w110 : List W := [⟨31,0x3fffffff,0xc0300c0300c0300c0300c03,0x3fcff3fc,0xc0300c0300c0300ffcff3fc,0x0,0x0,0x0⟩,⟨31744,0x3ffffc0000000,0x701c0701c0701c0701c0701c,0x3e3f8c0000000,0x701c0701c073e3f8c1c0701c,0x1000000,0x0,0x1000000⟩,⟨1015808,0xfffffffc000000000000,0x1806018060180601806018060,0xe7f9fe7c000000000000,0x18060e7f9fe7c601806018060,0x40000,0x0,0x40000⟩,⟨32505856,0xfffff00000000000000000000,0xe0380e0380e0380e0380e0380,0x1fc7f00000000000000000000,0x1fc7fe0380e0380e0380e0380,0x0,0x0,0x0⟩,⟨1082369,0xffc00ffc0000000,0x2048120481204812048120481,0xdf800df80000000,0x2048120481df881df88120481,0x0,0x0,0x0⟩,⟨2164738,0x3ff0000000000003ff,0x4110441104411044110441104,0x2fb0000000000002fb,0x41104412fb4110441104412fb,0x1040000,0x0,0x1040000⟩,⟨4329476,0x3ff000000000000000ffc00,0xa0280a0280a0280a0280a028,0x3d7000000000000000f5c00,0xa3d70a0280a0280a028f5c28,0x1000,0x0,0x1000⟩,⟨8658952,0x3ff00000,0x9425094250942509425094250,0x1af00000,0x942509425094250941af94250,0x1,0x0,0x1⟩,⟨17317904,0xffc00ffc00003ff0000000000,0x80200802008020080200802,0xff400ff400003fd0000000000,0xff402ff40200bfd0080200802,0x40,0x0,0x40⟩]
abbrev f110 := fnN 33553439 21611534 11941905 m110 g110
abbrev r110 := rsN m110 g110 b110 9 w110
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c110 : checkNode 33553439 21611534 11941905 m110 g110 b110 9 l110 w110 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o110 : (r110).all (f110 9) = true := by decide +kernel
lemma s110 : SubRefute 33553439 9 := prove_submat c110 (ball_cons s98 (ball_cons s97 (ball_cons s99 (ball_cons s55 (ball_cons s67 ball_nil))))) o110
def l111 : List (ℕ × ℕ) := [(24895200,9),(32472000,8),(29224800,8),(32538592,8),(32441280,7),(31359904,7),(30439328,7),(7576800,7),(24894464,7),(28115776,6),(26240800,6),(879424,6),(7576576,6)]
def g111 : ℕ := 0x20820820820820820820
def b111 : ℕ := 0x238e38e28a28a2861860
def m111 : ℕ := 0x7ffffffffffffffffffffffff
def w111 : List W := [⟨992,0xfffffffff,0x40201008040201008040201,0xff7fbfdfe,0x40201008040201ff7fbfdfe,0x1000001000000000000,0x0,0x1000001000000000000⟩,⟨31744,0x3ffff000000000,0x381c0e070381c0e070381c0e,0x3e3f1000000000,0x381c0e0703be3f1070381c0e,0x40000041000000,0x0,0x40000041000000⟩,⟨1015808,0x1ffffffc0000000000000,0xc06030180c06030180c06030,0x1cfe7f3c0000000000000,0xc061cfe7f3c6030180c06030,0x1000001000040000,0x0,0x1000001000040000⟩,⟨32505856,0x7fffe00000000000000000000,0x70381c0e070381c0e070381c0,0xfc7e00000000000000000000,0xfc7fc0e070381c0e070381c0,0x40000000000000000,0x0,0x40000000000000000⟩,⟨1082400,0x7fc01ff0000001ff,0x1008040201008040201008040,0x6fc01bf0000001bf,0x1008040206fc81bf2010081bf,0x40040000001000040,0x0,0x40040000001000040⟩,⟨2164800,0xff800000000003fe00,0x2090482412090482412090482,0xbe800000000002fa00,0x2090482bea0904824120afa82,0x1000001040000000,0x0,0x1000001040000000⟩,⟨4329600,0x3fe00000000000007fc0000,0x5028140a05028140a0502814,0x3d600000000000007ac0000,0x53d6140a05028140a7ac2814,0x41040000000001000,0x0,0x41040000000001000⟩,⟨8659200,0xff8000000,0x4a25128944a25128944a25128,0x6b8000000,0x4a25128944a251286bca25128,0x1000001040000000001,0x0,0x1000001040000000001⟩,⟨17318400,0x7fc01ff00003fe00000000000,0x40201008040201008040201,0x7f801fe00003fc00000000000,0x7f803fe00807fc01008040201,0x1000000040000000000,0x0,0x1000000040000000000⟩]
abbrev f111 := fnN 33554400 21612000 11942400 m111 g111
abbrev r111 := rsN m111 g111 b111 9 w111
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c111 : checkNode 33554400 21612000 11942400 m111 g111 b111 9 l111 w111 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o111_0 : ((r111).take 2).all (f111 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o111_1 : ((r111).drop 2).all (f111 9) = true := by decide +kernel
lemma o111 : (r111).all (f111 9) = true :=
  all_first r111 (f111 9) 2 o111_0 o111_1
lemma s111 : SubRefute 33554400 9 := prove_submat c111 (ball_cons s100 (ball_cons s102 (ball_cons s101 (ball_cons s90 (ball_cons s70 (ball_cons s69 (ball_cons s57 (ball_cons s84 (ball_cons s77 (ball_cons s35 (ball_cons s23 (ball_cons s10 (ball_cons s37 ball_nil))))))))))))) o111
def l112 : List (ℕ × ℕ) := [(7576807,9),(16235535,9),(14071213,8),(11906411,8),(16220655,8),(13645229,7),(7576800,7),(372075,7)]
def g112 : ℕ := 0x820820820820
def b112 : ℕ := 0x8a28a1861820
def m112 : ℕ := 0x7ffffffffffffffffffffffff
def w112 : List W := [⟨15,0x7ffffff,0x40201008040201008040201,0x7fbfdfe,0x4020100804020100ffbfdfe,0x1000000000,0x0,0x1000000000⟩,⟨480,0x7ffffffff8000000,0x0,0x7ffffffff8000000,0x7ffffffff8000000,0x40,0x0,0x40⟩,⟨15360,0xff8000000000000000,0x381c0e070381c0e070381c0e,0xf88000000000000000,0x381c0ef88381c0e070381c0e,0x1000000,0x0,0x1000000⟩,⟨491520,0x3ffff000000000000000000,0xc06030180c06030180c06030,0x39fcf000000000000000000,0xc39fcf180c06030180c06030,0x40000000,0x0,0x40000000⟩,⟨15728640,0x7fc0000000000000000000000,0x70381c0e070381c0e070381c0,0xfc0000000000000000000000,0xff81c0e070381c0e070381c0,0x40000000000,0x0,0x40000000000⟩,⟨1082401,0x1ffff8000000ff8000000,0x1048241209048241209048241,0x1bedf0000000df0000000,0x10483bedf1048241df1048241,0x0,0x0,0x0⟩,⟨2164802,0x3fe000000001ff0000001ff,0x2090482412090482412090482,0x2fa0000000017d00000017d,0x20afa8241209057d41209057d,0x40001000,0x0,0x40001000⟩,⟨4329604,0x7fc000000003fe0000003fe00,0x5028140a05028140a0502814,0x7ac000000003d60000003d600,0x7ac28140a053d6140a053d614,0x40000040000,0x0,0x40000040000⟩,⟨8659208,0x7fc0000007fc0000,0x4a25128944a25128944a25128,0x35c00000035c0000,0x4a251289435e51289435e5128,0x1000000001,0x0,0x1000000001⟩]
abbrev f112 := fnN 16236015 4294126 11941889 m112 g112
abbrev r112 := rsN m112 g112 b112 9 w112
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c112 : checkNode 16236015 4294126 11941889 m112 g112 b112 9 l112 w112 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o112 : (r112).all (f112 9) = true := by decide +kernel
lemma s112 : SubRefute 16236015 9 := prove_submat c112 (ball_cons s103 (ball_cons s97 (ball_cons s105 (ball_cons s104 (ball_cons s93 (ball_cons s59 (ball_cons s84 (ball_cons s46 ball_nil)))))))) o112
def l113 : List (ℕ × ℕ) := [(24894487,9),(24141559,9),(777975,9),(20565619,9),(7576807,9),(24895200,9),(24871671,9),(19943027,8),(7576583,8),(23812822,8),(22730421,8),(23812118,7),(23812800,7),(22708917,7),(22042293,7),(7576800,7),(20565011,7),(20546163,7),(7347431,7),(642675,7),(20565600,7),(236775,7),(7569639,7),(23091926,7),(22729749,7),(744150,7),(710325,7),(688821,6),(236551,6),(743446,6),(744128,6),(22041621,6),(23091222,6),(19943008,6),(23091904,6),(7569415,6),(20083,6),(22042272,6),(23789590,6)]
def g113 : ℕ := 0x20820820820820820820820820820820820820820820820820820820820
def b113 : ℕ := 0x249249249249249249238e38e38e38e38e38e38e38e28a28a1861861861
def m113 : ℕ := 0xffffffffffffffffffffffff
def w113 : List W := [⟨23,0xffff,0x30303030303030303030303,0xfcfc,0x3030303030303030303fcfc,0x40001040001000000000000001000000040001000000000040000000,0x0,0x40001040001000000000000001000000040001000000000040000000⟩,⟨736,0xffffff0000,0x40404040404040404040404,0xfbfbfb0000,0x4040404040404fbfbfb0404,0x1000040001040041000001000000000001000000040001000000000001,0x0,0x1000040001040041000001000000000001000000040001000000000001⟩,⟨23552,0xffff0000000000,0x181818181818181818181818,0xe7e70000000000,0x1818181818e7e71818181818,0x1000040000000000040000001000000040000040000000001000000000,0x0,0x1000040000000000040000001000000040000040000000001000000000⟩,⟨753664,0xffffff00000000000000,0x202020202020202020202020,0xdfdfdf00000000000000,0x2020dfdfdf20202020202020,0x41001041040000000000040000001000001000000000040000000040,0x0,0x41001041040000000000040000001000001000000000040000000040⟩,⟨24117248,0xffff00000000000000000000,0xc0c0c0c0c0c0c0c0c0c0c0c0,0x3f3f00000000000000000000,0x3f3fc0c0c0c0c0c0c0c0c0c0,0x1000000001041041040000040040000000000000000000000001000,0x0,0x1000000001041041040000040040000000000000000000000001000⟩,⟨1082401,0xff00ff0000ff0000,0x414141414141414141414141,0xbe00be0000be0000,0x41414141be41be4141be4141,0x1000001001001040000040040000000000000001040040000000000000,0x0,0x1000001001001040000040040000000000000001040040000000000000⟩,⟨2164802,0xff00000000ff0000ff,0x888888888888888888888888,0x770000000077000077,0x888888778888888877888877,0x40000000040000041001000000000000001040001000000000000000,0x0,0x40000000040000041001000000000000001040001000000000000000⟩,⟨4329604,0xff0000000000ff0000ff00,0x303030303030303030303030,0xcf0000000000cf0000cf00,0x30cf3030303030cf3030cf30,0x1000040000000000000000001040041000000000000040000040000,0x0,0x1000040000000000000000001040041000000000000040000040000⟩,⟨17318416,0xff00ff0000ff000000000000,0x60606060606060606060606,0xf900f90000f9000000000000,0xf906f90606f9060606060606,0x40000000001000000001040001000040000000001000001000000,0x0,0x40000000001000000001040001000040000000001000001000000⟩]
abbrev f113 := fnN 24895223 21611750 3283473 m113 g113
abbrev r113 := rsN m113 g113 b113 10 w113
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c113 : checkNode 24895223 21611750 3283473 m113 g113 b113 10 l113 w113 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113_0 : ((r113).take 2).all (f113 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113_1 : (((r113).drop 2).take 1).all (f113 10) = true := by decide +kernel
def o113k2 : List St := (((r113).drop 3).take 1).flatMap (kidsL 24895223 m113 g113 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s2_0 : ((o113k2).take 3).all (f113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s2_1 : (((o113k2).drop 3).take 4).all (f113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s2_2 : ((o113k2).drop 7).all (f113 9) = true := by decide +kernel
lemma o113s2 : (o113k2).all (f113 9) = true :=
  all_first o113k2 (f113 9) 3 o113s2_0 (all_next o113k2 (f113 9) 3 4 o113s2_1 o113s2_2)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113_2 : (((r113).drop 3).take 1).all (f113 10) = true :=
  expand_refute 24895223 21611750 3283473 m113 g113 7 (((r113).drop 3).take 1) (by decide +kernel) o113s2
def o113k3 : List St := (((r113).drop 4).take 1).flatMap (kidsL 24895223 m113 g113 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s3_0 : ((o113k3).take 4).all (f113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s3_1 : ((o113k3).drop 4).all (f113 9) = true := by decide +kernel
lemma o113s3 : (o113k3).all (f113 9) = true :=
  all_first o113k3 (f113 9) 4 o113s3_0 o113s3_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113_3 : (((r113).drop 4).take 1).all (f113 10) = true :=
  expand_refute 24895223 21611750 3283473 m113 g113 7 (((r113).drop 4).take 1) (by decide +kernel) o113s3
def o113k4 : List St := (((r113).drop 5).take 1).flatMap (kidsL 24895223 m113 g113 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s4_0 : ((o113k4).take 15).all (f113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s4_1 : ((o113k4).drop 15).all (f113 9) = true := by decide +kernel
lemma o113s4 : (o113k4).all (f113 9) = true :=
  all_first o113k4 (f113 9) 15 o113s4_0 o113s4_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113_4 : (((r113).drop 5).take 1).all (f113 10) = true :=
  expand_refute 24895223 21611750 3283473 m113 g113 7 (((r113).drop 5).take 1) (by decide +kernel) o113s4
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113_5 : (((r113).drop 6).take 1).all (f113 10) = true := by decide +kernel
def o113k6 : List St := (((r113).drop 7).take 1).flatMap (kidsL 24895223 m113 g113 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s6_0 : ((o113k6).take 4).all (f113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s6_1 : (((o113k6).drop 4).take 5).all (f113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s6_2 : ((o113k6).drop 9).all (f113 9) = true := by decide +kernel
lemma o113s6 : (o113k6).all (f113 9) = true :=
  all_first o113k6 (f113 9) 4 o113s6_0 (all_next o113k6 (f113 9) 4 5 o113s6_1 o113s6_2)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113_6 : (((r113).drop 7).take 1).all (f113 10) = true :=
  expand_refute 24895223 21611750 3283473 m113 g113 7 (((r113).drop 7).take 1) (by decide +kernel) o113s6
def o113k7 : List St := (((r113).drop 8).take 1).flatMap (kidsL 24895223 m113 g113 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s7_0 : ((o113k7).take 4).all (f113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s7_1 : ((o113k7).drop 4).all (f113 9) = true := by decide +kernel
lemma o113s7 : (o113k7).all (f113 9) = true :=
  all_first o113k7 (f113 9) 4 o113s7_0 o113s7_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113_7 : (((r113).drop 8).take 1).all (f113 10) = true :=
  expand_refute 24895223 21611750 3283473 m113 g113 7 (((r113).drop 8).take 1) (by decide +kernel) o113s7
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113_8 : (((r113).drop 9).take 1).all (f113 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113_9 : (((r113).drop 10).take 1).all (f113 10) = true := by decide +kernel
def o113k10 : List St := (((r113).drop 11).take 1).flatMap (kidsL 24895223 m113 g113 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s10_0 : ((o113k10).take 15).all (f113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s10_1 : ((o113k10).drop 15).all (f113 9) = true := by decide +kernel
lemma o113s10 : (o113k10).all (f113 9) = true :=
  all_first o113k10 (f113 9) 15 o113s10_0 o113s10_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113_10 : (((r113).drop 11).take 1).all (f113 10) = true :=
  expand_refute 24895223 21611750 3283473 m113 g113 7 (((r113).drop 11).take 1) (by decide +kernel) o113s10
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113_11 : (((r113).drop 12).take 1).all (f113 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113_12 : (((r113).drop 13).take 2).all (f113 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113_13 : (((r113).drop 15).take 2).all (f113 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113_14 : (((r113).drop 17).take 1).all (f113 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113_15 : (((r113).drop 18).take 1).all (f113 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113_16 : (((r113).drop 19).take 2).all (f113 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113_17 : (((r113).drop 21).take 2).all (f113 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113_18 : (((r113).drop 23).take 1).all (f113 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113_19 : (((r113).drop 24).take 1).all (f113 10) = true := by decide +kernel
def o113k20 : List St := (((r113).drop 25).take 1).flatMap (kidsL 24895223 m113 g113 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s20_0 : ((o113k20).take 6).all (f113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s20_1 : ((o113k20).drop 6).all (f113 9) = true := by decide +kernel
lemma o113s20 : (o113k20).all (f113 9) = true :=
  all_first o113k20 (f113 9) 6 o113s20_0 o113s20_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113_20 : (((r113).drop 25).take 1).all (f113 10) = true :=
  expand_refute 24895223 21611750 3283473 m113 g113 7 (((r113).drop 25).take 1) (by decide +kernel) o113s20
def o113k21 : List St := (((r113).drop 26).take 1).flatMap (kidsL 24895223 m113 g113 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s21_0 : ((o113k21).take 9).all (f113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s21_1 : ((o113k21).drop 9).all (f113 9) = true := by decide +kernel
lemma o113s21 : (o113k21).all (f113 9) = true :=
  all_first o113k21 (f113 9) 9 o113s21_0 o113s21_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113_21 : (((r113).drop 26).take 1).all (f113 10) = true :=
  expand_refute 24895223 21611750 3283473 m113 g113 7 (((r113).drop 26).take 1) (by decide +kernel) o113s21
def o113k22 : List St := (((r113).drop 27).take 1).flatMap (kidsL 24895223 m113 g113 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s22_0 : ((o113k22).take 8).all (f113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s22_1 : ((o113k22).drop 8).all (f113 9) = true := by decide +kernel
lemma o113s22 : (o113k22).all (f113 9) = true :=
  all_first o113k22 (f113 9) 8 o113s22_0 o113s22_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113_22 : (((r113).drop 27).take 1).all (f113 10) = true :=
  expand_refute 24895223 21611750 3283473 m113 g113 7 (((r113).drop 27).take 1) (by decide +kernel) o113s22
def o113k23 : List St := (((r113).drop 28).take 1).flatMap (kidsL 24895223 m113 g113 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s23_0 : ((o113k23).take 9).all (f113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s23_1 : ((o113k23).drop 9).all (f113 9) = true := by decide +kernel
lemma o113s23 : (o113k23).all (f113 9) = true :=
  all_first o113k23 (f113 9) 9 o113s23_0 o113s23_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113_23 : (((r113).drop 28).take 1).all (f113 10) = true :=
  expand_refute 24895223 21611750 3283473 m113 g113 7 (((r113).drop 28).take 1) (by decide +kernel) o113s23
def o113k24 : List St := ((r113).drop 29).flatMap (kidsL 24895223 m113 g113 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s24_0 : ((o113k24).take 8).all (f113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s24_1 : (((o113k24).drop 8).take 8).all (f113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s24_2 : (((o113k24).drop 16).take 14).all (f113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113s24_3 : ((o113k24).drop 30).all (f113 9) = true := by decide +kernel
lemma o113s24 : (o113k24).all (f113 9) = true :=
  all_first o113k24 (f113 9) 8 o113s24_0 (all_next o113k24 (f113 9) 8 8 o113s24_1 (all_next o113k24 (f113 9) 16 14 o113s24_2 o113s24_3))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o113_24 : ((r113).drop 29).all (f113 10) = true :=
  expand_refute 24895223 21611750 3283473 m113 g113 7 ((r113).drop 29) (by decide +kernel) o113s24
lemma o113 : (r113).all (f113 10) = true :=
  all_first r113 (f113 10) 2 o113_0 (all_next r113 (f113 10) 2 1 o113_1 (all_next r113 (f113 10) 3 1 o113_2 (all_next r113 (f113 10) 4 1 o113_3 (all_next r113 (f113 10) 5 1 o113_4 (all_next r113 (f113 10) 6 1 o113_5 (all_next r113 (f113 10) 7 1 o113_6 (all_next r113 (f113 10) 8 1 o113_7 (all_next r113 (f113 10) 9 1 o113_8 (all_next r113 (f113 10) 10 1 o113_9 (all_next r113 (f113 10) 11 1 o113_10 (all_next r113 (f113 10) 12 1 o113_11 (all_next r113 (f113 10) 13 2 o113_12 (all_next r113 (f113 10) 15 2 o113_13 (all_next r113 (f113 10) 17 1 o113_14 (all_next r113 (f113 10) 18 1 o113_15 (all_next r113 (f113 10) 19 2 o113_16 (all_next r113 (f113 10) 21 2 o113_17 (all_next r113 (f113 10) 23 1 o113_18 (all_next r113 (f113 10) 24 1 o113_19 (all_next r113 (f113 10) 25 1 o113_20 (all_next r113 (f113 10) 26 1 o113_21 (all_next r113 (f113 10) 27 1 o113_22 (all_next r113 (f113 10) 28 1 o113_23 o113_24)))))))))))))))))))))))
lemma s113 : SubRefute 24895223 10 := prove_submat c113 (ball_cons s98 (ball_cons s91 (ball_cons s87 (ball_cons s106 (ball_cons s103 (ball_cons s100 (ball_cons s94 (ball_cons s60 (ball_cons s78 (ball_cons s108 (ball_cons s107 (ball_cons s83 (ball_cons s86 (ball_cons s74 (ball_cons s61 (ball_cons s84 (ball_cons s81 (ball_cons s73 (ball_cons s58 (ball_cons s47 (ball_cons s85 (ball_cons s45 (ball_cons s71 (ball_cons s62 (ball_cons s82 (ball_cons s49 (ball_cons s48 (ball_cons s3 (ball_cons s5 (ball_cons s7 (ball_cons s9 (ball_cons s16 (ball_cons s17 (ball_cons s20 (ball_cons s22 (ball_cons s25 (ball_cons s0 (ball_cons s21 (ball_cons s28 ball_nil))))))))))))))))))))))))))))))))))))))) o113
def l114 : List (ℕ × ℕ) := [(29197179,9),(913275,9),(20565619,9),(29223963,9),(26240825,8)]
def g114 : ℕ := 0x20820820
def b114 : ℕ := 0x21820820
def m114 : ℕ := 0x7ffffffffffffffffffffffff
def w114 : List W := [⟨27,0x3ffff,0xc06030180c06030180c0603,0x3f9fc,0xc06030180c06030180ff9fc,0x0,0x0,0x0⟩,⟨864,0x1ffffffc0000,0x100804020100804020100804,0x1fbfdfec0000,0x1008040201009fbfdfec0804,0x40000,0x0,0x40000⟩,⟨27648,0x7fffe00000000000,0x6030180c06030180c0603018,0x79fce00000000000,0x6030180c79fce180c0603018,0x1,0x0,0x1⟩,⟨884736,0x3ffffff8000000000000000,0x804020100804020100804020,0x3bfdfef8000000000000000,0x83bfdfef8804020100804020,0x1000000,0x0,0x1000000⟩,⟨28311552,0x7fc0000000000000000000000,0x70381c0e070381c0e070381c0,0xfc0000000000000000000000,0xff81c0e070381c0e070381c0,0x40,0x0,0x40⟩,⟨1082401,0xff803fe00007fc0000,0x1048241209048241209048241,0xdf0037c00006f80000,0x1048241df1077c4120ef88241,0x0,0x0,0x0⟩,⟨2164802,0x1ff000000000ff80001ff,0x2211088442211088442211088,0x177000000000bb8000177,0x2211177442211088bba211177,0x1000000,0x0,0x1000000⟩,⟨8659208,0x1ff00003fe00,0x4c26130984c26130984c26130,0xcf000019e00,0x4c26130984c260cf984c19f30,0x1000,0x0,0x1000⟩,⟨17318416,0x7fffe00007fc0000000000000,0x180c06030180c06030180c06,0x7e7f200007e40000000000000,0x7e7f206037e40c06030180c06,0x0,0x0,0x0⟩]
abbrev f114 := fnN 29224827 17417578 11807249 m114 g114
abbrev r114 := rsN m114 g114 b114 9 w114
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c114 : checkNode 29224827 17417578 11807249 m114 g114 b114 9 l114 w114 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o114 : (r114).all (f114 9) = true := by decide +kernel
lemma s114 : SubRefute 29224827 9 := prove_submat c114 (ball_cons s95 (ball_cons s88 (ball_cons s106 (ball_cons s99 (ball_cons s63 ball_nil))))) o114
def l115 : List (ℕ × ℕ) := [(31359933,9),(30439357,9),(22730421,8),(14071213,8),(980925,8),(30439328,7),(710325,7),(14070797,7),(22729749,7),(845625,7),(29388828,6),(26240800,6),(29389696,6),(22042272,6)]
def g115 : ℕ := 0x820820820820820820820
def b115 : ℕ := 0x8e38e38a28a28a1861820
def m115 : ℕ := 0x7ffffffffffffffffffffffff
def w115 : List W := [⟨29,0x3ffff,0xc06030180c06030180c0603,0x3f9fc,0xc06030180c06030180ff9fc,0x41040000000040000000,0x0,0x41040000000040000000⟩,⟨928,0x1ffffffc0000,0x100804020100804020100804,0x1fbfdfec0000,0x1008040201009fbfdfec0804,0x1001040000000000,0x0,0x1001040000000000⟩,⟨29696,0x7fffe00000000000,0x6030180c06030180c0603018,0x79fce00000000000,0x6030180c79fce180c0603018,0x1,0x0,0x1⟩,⟨950272,0x1ffff8000000000000000,0x180c06030180c06030180c060,0x19fcf8000000000000000,0x180c19fcf980c06030180c060,0x41041000000040000040,0x0,0x41041000000040000040⟩,⟨30408704,0x7fffe00000000000000000000,0x6030180c06030180c06030180,0x1fcfe00000000000000000000,0x1fcff80c06030180c06030180,0x40001001000000,0x0,0x40001001000000⟩,⟨1082401,0xff803fe00007fc0000,0x205028140a05028140a050281,0xbf002fc00005f80000,0x2050281bf206fc8140df90281,0x1001000000000000000,0x0,0x1001000000000000000⟩,⟨4329604,0x3fe00000000000ff80001ff,0xa05028140a05028140a05028,0x3ae00000000000eb80001d7,0xa3ae28140a05028eb8a051d7,0x40040000000000000,0x0,0x40040000000000000⟩,⟨8659208,0x1ff00003fe00,0x542a150a8542a150a8542a150,0xaf000015e00,0x542a150a8542a0afa85415f50,0x40000001001000001000,0x0,0x40000001001000001000⟩,⟨17318416,0x7fc01ff007fc0000000000000,0x180c06030180c06030180c06,0x7e401f9007e40000000000000,0x7e40df9037e40c06030180c06,0x40000040000,0x0,0x40000040000⟩]
abbrev f115 := fnN 31389629 21546412 9843217 m115 g115
abbrev r115 := rsN m115 g115 b115 9 w115
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c115 : checkNode 31389629 21546412 9843217 m115 g115 b115 9 l115 w115 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o115_0 : ((r115).take 2).all (f115 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o115_1 : (((r115).drop 2).take 2).all (f115 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o115_2 : ((r115).drop 4).all (f115 9) = true := by decide +kernel
lemma o115 : (r115).all (f115 9) = true :=
  all_first r115 (f115 9) 2 o115_0 (all_next r115 (f115 9) 2 2 o115_1 o115_2)
lemma s115 : SubRefute 31389629 9 := prove_submat c115 (ball_cons s96 (ball_cons s92 (ball_cons s107 (ball_cons s105 (ball_cons s89 (ball_cons s57 (ball_cons s48 (ball_cons s80 (ball_cons s82 (ball_cons s50 (ball_cons s19 (ball_cons s23 (ball_cons s24 (ball_cons s21 ball_nil)))))))))))))) o115
def l116 : List (ℕ × ℕ) := [(24895223,11),(29224827,10),(33553439,10),(33522687,10),(16236015,10),(33554400,10),(31389629,10),(30439357,9),(913275,9),(32472000,8),(980925,8),(32440350,7)]
def g116 : ℕ := 0x820820820820820820
def b116 : ℕ := 0x9238e28a1861861860
def m116 : ℕ := 0x3ffffffffffffffffffffffffffffffffffffff
def w116 : List W := [⟨31,0x1ffffffff,0x180300600c0180300600c0180300600c01803,0x1ff3fe7fc,0x180300600c0180300600c01803007ff3fe7fc,0x40000040000000,0x0,0x40000040000000⟩,⟨992,0x1ffffffffffe00000000,0x2004008010020040080100200400801002004,0x1feffdffbff600000000,0x200400801002004009feffdffbff601002004,0x40000000000001000,0x0,0x40000000000001000⟩,⟨31744,0x7ffffe0000000000000000000,0x1c0380700e01c0380700e01c0380700e01c038,0x7c7f8e0000000000000000000,0x1c0380700e01c7c7f8e0e01c0380700e01c038,0x40000000000040000,0x0,0x40000000000040000⟩,⟨1015808,0xffffffff8000000000000000000000000,0x600c0180300600c0180300600c0180300600c0,0xe7fcff9f8000000000000000000000000,0x600c0e7fcff9f8c0180300600c0180300600c0,0x40000000000,0x0,0x40000000000⟩,⟨32505856,0x3fffff000000000000000000000000000000000,0x380700e01c0380700e01c0380700e01c0380700,0x7f8ff000000000000000000000000000000000,0x7f8ffe01c0380700e01c0380700e01c0380700,0x1001000000000000,0x0,0x1001000000000000⟩,⟨1082401,0x3ff800ffe00000000ffe00000000,0x80901202404809012024048090120240480901,0x37f000dfc00000000dfc00000000,0x809012024077f101dfc40480901dfc40480901,0x40040000000000000,0x0,0x40040000000000000⟩,⟨2164802,0x1ffc00000000000007ff000000007ff,0x104208410821042084108210420841082104208,0x17dc00000000000005f7000000005f7,0x1042084117dd04208410821045f7410821045f7,0x1000041000000000,0x0,0x1000041000000000⟩,⟨4329604,0x7ff00000000000000003ff800000003ff800,0x280500a0140280500a0140280500a014028050,0x7af00000000000000003d7800000003d7800,0x287af0a0140280500a0143d78500a0143d7850,0x1000000000040,0x0,0x1000000000040⟩,⟨8659208,0x1ffc00000001ffc00000,0x2504a0941282504a0941282504a0941282504a0,0xd7c00000000d7c00000,0x2504a0941282504a0940d7e504a0940d7e504a0,0x1,0x0,0x1⟩,⟨17318416,0x3ff800ffe000007ff0000000000000000000000,0x300600c0180300600c0180300600c01803006,0x3fc800ff2000007f90000000000000000000000,0x3fc806ff2018037f900c0180300600c01803006,0x1000000,0x0,0x1000000⟩]
abbrev f116 := fnN 33554431 21612014 11942417 m116 g116
abbrev r116 := rsN m116 g116 b116 11 w116
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c116 : checkNode 33554431 21612014 11942417 m116 g116 b116 11 l116 w116 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o116_0 : ((r116).take 1).all (f116 11) = true := by decide +kernel
def o116k1 : List St := (((r116).drop 1).take 1).flatMap (kidsL 33554431 m116 g116 10)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o116s1_0 : ((o116k1).take 3).all (f116 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o116s1_1 : ((o116k1).drop 3).all (f116 10) = true := by decide +kernel
lemma o116s1 : (o116k1).all (f116 10) = true :=
  all_first o116k1 (f116 10) 3 o116s1_0 o116s1_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o116_1 : (((r116).drop 1).take 1).all (f116 11) = true :=
  expand_refute 33554431 21612014 11942417 m116 g116 8 (((r116).drop 1).take 1) (by decide +kernel) o116s1
def o116k2 : List St := (((r116).drop 2).take 1).flatMap (kidsL 33554431 m116 g116 10)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o116s2_0 : ((o116k2).take 1).all (f116 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o116s2_1 : (((o116k2).drop 1).take 1).all (f116 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o116s2_2 : (((o116k2).drop 2).take 3).all (f116 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o116s2_3 : ((o116k2).drop 5).all (f116 10) = true := by decide +kernel
lemma o116s2 : (o116k2).all (f116 10) = true :=
  all_first o116k2 (f116 10) 1 o116s2_0 (all_next o116k2 (f116 10) 1 1 o116s2_1 (all_next o116k2 (f116 10) 2 3 o116s2_2 o116s2_3))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o116_2 : (((r116).drop 2).take 1).all (f116 11) = true :=
  expand_refute 33554431 21612014 11942417 m116 g116 8 (((r116).drop 2).take 1) (by decide +kernel) o116s2
def o116k3 : List St := (((r116).drop 3).take 1).flatMap (kidsL 33554431 m116 g116 10)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o116s3_0 : ((o116k3).take 3).all (f116 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o116s3_1 : ((o116k3).drop 3).all (f116 10) = true := by decide +kernel
lemma o116s3 : (o116k3).all (f116 10) = true :=
  all_first o116k3 (f116 10) 3 o116s3_0 o116s3_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o116_3 : (((r116).drop 3).take 1).all (f116 11) = true :=
  expand_refute 33554431 21612014 11942417 m116 g116 8 (((r116).drop 3).take 1) (by decide +kernel) o116s3
def o116k4 : List St := (((r116).drop 4).take 1).flatMap (kidsL 33554431 m116 g116 10)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o116s4_0 : ((o116k4).take 2).all (f116 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o116s4_1 : ((o116k4).drop 2).all (f116 10) = true := by decide +kernel
lemma o116s4 : (o116k4).all (f116 10) = true :=
  all_first o116k4 (f116 10) 2 o116s4_0 o116s4_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o116_4 : (((r116).drop 4).take 1).all (f116 11) = true :=
  expand_refute 33554431 21612014 11942417 m116 g116 8 (((r116).drop 4).take 1) (by decide +kernel) o116s4
def o116k5 : List St := ((r116).drop 5).flatMap (kidsL 33554431 m116 g116 10)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o116s5_0 : ((o116k5).take 3).all (f116 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o116s5_1 : (((o116k5).drop 3).take 3).all (f116 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o116s5_2 : (((o116k5).drop 6).take 5).all (f116 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o116s5_3 : ((o116k5).drop 11).all (f116 10) = true := by decide +kernel
lemma o116s5 : (o116k5).all (f116 10) = true :=
  all_first o116k5 (f116 10) 3 o116s5_0 (all_next o116k5 (f116 10) 3 3 o116s5_1 (all_next o116k5 (f116 10) 6 5 o116s5_2 o116s5_3))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o116_5 : ((r116).drop 5).all (f116 11) = true :=
  expand_refute 33554431 21612014 11942417 m116 g116 8 ((r116).drop 5) (by decide +kernel) o116s5
lemma o116 : (r116).all (f116 11) = true :=
  all_first r116 (f116 11) 1 o116_0 (all_next r116 (f116 11) 1 1 o116_1 (all_next r116 (f116 11) 2 1 o116_2 (all_next r116 (f116 11) 3 1 o116_3 (all_next r116 (f116 11) 4 1 o116_4 o116_5))))
lemma main_refute : SubRefute CELL_FULL 11 := prove_submat c116 (ball_cons s113 (ball_cons s114 (ball_cons s110 (ball_cons s109 (ball_cons s112 (ball_cons s111 (ball_cons s115 (ball_cons s92 (ball_cons s88 (ball_cons s102 (ball_cons s89 (ball_cons s68 ball_nil)))))))))))) o116

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 5) (v : Fin 5) => (21612014 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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
end PEqualNP.Outside.V_meta_123933__k12_aux

namespace PEqualNP.Outside.V_meta_123933__k12.Wit
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.or, [1, 5]⟩,
      ⟨GateOp.and, [3, 6]⟩,
      ⟨GateOp.or, [0, 11]⟩,
      ⟨GateOp.or, [10, 7]⟩,
      ⟨GateOp.or, [10, 9]⟩,
      ⟨GateOp.or, [9, 4]⟩,
      ⟨GateOp.and, [13, 15]⟩,
      ⟨GateOp.or, [12, 16]⟩,
      ⟨GateOp.and, [17, 14]⟩,
      ⟨GateOp.or, [17, 14]⟩,
      ⟨GateOp.not, [18]⟩,
      ⟨GateOp.and, [20, 19]⟩], 21⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by decide

end PEqualNP.Outside.V_meta_123933__k12.Wit

open PEqualNP.Outside.V_meta_123933__k12.Wit in
theorem PEqualNP.Outside.V_meta_123933__k12 : (
(∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21612014 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21612014 (5 * i.val + j.val)) C →
  12 ≤ C.size)
    ) := by
  refine ⟨⟨wit, legal, earlier, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_123933__k12_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    (by omega) hr
