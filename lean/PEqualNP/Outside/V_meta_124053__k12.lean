import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124053__k12_aux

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
def TARGET_FULL : ℕ := 26983875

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
lemma hGOAL_eq : enc (allCells.map (fun p => (26983875 : ℕ).testBit (5 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

abbrev fnN (M t ng m60 g k : ℕ) (s : St) : Bool := !noptF M t ng m60 g k s.ls s.pz s.ws
abbrev rsN (m60 g bi k : ℕ) (iw : List W) : List St := (iw.sublists.filter (okRoot m60 g bi k)).map (fun l => ⟨0, Nat.sub bi (sumC l), l⟩)

def m0 : ℕ := 0xfffff
def w0 : List W := [⟨13,0xf,0x33333,0xc,0x3333c,0x0,0x0,0x0⟩,⟨416,0xff0,0x44444,0xbb0,0x44bb4,0x0,0x0,0x0⟩,⟨425984,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨32801,0xf00f,0x44444,0xb00b,0x4b44b,0x0,0x0,0x0⟩,⟨131204,0xf00f0,0x11111,0xe00e0,0xe11e1,0x0,0x0,0x0⟩,⟨262408,0xf00,0xaaaaa,0x500,0xaa5aa,0x0,0x0,0x0⟩]
abbrev f0 := fnN 426413 164225 262188 m0 0
abbrev r0 := rsN m0 0 0 5 w0
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c0 : checkNode 426413 164225 262188 m0 0 0 5 [] w0 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o0 : (r0).all (f0 5) = true := by decide +kernel
lemma s0 : SubRefute 426413 5 := prove_submat c0 ball_nil o0
def m1 : ℕ := 0xfffff
def w1 : List W := [⟨25,0x1f,0x18c63,0x1c,0x18c7c,0x0,0x0,0x0⟩,⟨800,0x3e0,0x6318c,0x260,0x6326c,0x0,0x0,0x0⟩,⟨819200,0xffc00,0x84210,0x7bc00,0x7be10,0x0,0x0,0x0⟩,⟨32801,0x7c1f,0x21084,0x6c1b,0x26c9b,0x0,0x0,0x0⟩,⟨262408,0x3e0,0x8c631,0x1c0,0x8c5d1,0x0,0x0,0x0⟩,⟨524816,0xf8000,0x5294a,0xa8000,0xaa94a,0x0,0x0,0x0⟩]
abbrev f1 := fnN 820025 557313 262712 m1 0
abbrev r1 := rsN m1 0 0 5 w1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c1 : checkNode 820025 557313 262712 m1 0 0 5 [] w1 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o1 : (r1).all (f1 5) = true := by decide +kernel
lemma s1 : SubRefute 820025 5 := prove_submat c1 ball_nil o1
def m2 : ℕ := 0xfffff
def w2 : List W := [⟨800,0xf,0x33333,0xc,0x3333c,0x0,0x0,0x0⟩,⟨25600,0xff0,0x44444,0xbb0,0x44bb4,0x0,0x0,0x0⟩,⟨819200,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨33824,0xf0f0,0x11111,0xe0e0,0x1e1e1,0x0,0x0,0x0⟩,⟨270592,0xf0f,0x88888,0x707,0x88787,0x0,0x0,0x0⟩,⟨541184,0xf0000,0x66666,0x90000,0x96666,0x0,0x0,0x0⟩]
abbrev f2 := fnN 845600 566528 279072 m2 0
abbrev r2 := rsN m2 0 0 5 w2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c2 : checkNode 845600 566528 279072 m2 0 0 5 [] w2 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o2 : (r2).all (f2 5) = true := by decide +kernel
lemma s2 : SubRefute 845600 5 := prove_submat c2 ball_nil o2
def m3 : ℕ := 0xfffff
def w3 : List W := [⟨7,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨224,0xff00,0x22222,0xdd00,0x2dd22,0x0,0x0,0x0⟩,⟨7340032,0xf0000,0xccccc,0x30000,0x3cccc,0x0,0x0,0x0⟩,⟨1048609,0xf000f,0x22222,0xd000d,0xd222d,0x0,0x0,0x0⟩,⟨2097218,0xff0,0x44444,0xbb0,0x44bb4,0x0,0x0,0x0⟩,⟨4194436,0xf000,0x99999,0x6000,0x96999,0x0,0x0,0x0⟩]
abbrev f3 := fnN 7340263 1048771 6291492 m3 0
abbrev r3 := rsN m3 0 0 5 w3
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c3 : checkNode 7340263 1048771 6291492 m3 0 0 5 [] w3 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o3 : (r3).all (f3 5) = true := by decide +kernel
lemma s3 : SubRefute 7340263 5 := prove_submat c3 ball_nil o3
def m4 : ℕ := 0x3ffff
def w4 : List W := [⟨11,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨352,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨11534336,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨1048609,0x7007,0x12492,0x5005,0x15495,0x0,0x0,0x0⟩,⟨2097218,0x1f8,0x24924,0xd8,0x248dc,0x0,0x0,0x0⟩,⟨8388872,0x38e00,0x9249,0x30c00,0x31c49,0x0,0x0,0x0⟩]
abbrev f4 := fnN 11534699 9437507 2097192 m4 0
abbrev r4 := rsN m4 0 0 5 w4
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c4 : checkNode 11534699 9437507 2097192 m4 0 0 5 [] w4 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o4 : (r4).all (f4 5) = true := by decide +kernel
lemma s4 : SubRefute 11534699 5 := prove_submat c4 ball_nil o4
def m5 : ℕ := 0xfffff
def w5 : List W := [⟨13,0xf,0x33333,0xc,0x3333c,0x0,0x0,0x0⟩,⟨416,0xff0,0x44444,0xbb0,0x44bb4,0x0,0x0,0x0⟩,⟨13631488,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨1048609,0xf00f,0x44444,0xb00b,0x4b44b,0x0,0x0,0x0⟩,⟨4194436,0xf0,0x99999,0x60,0x99969,0x0,0x0,0x0⟩,⟨8388872,0xf0f00,0x22222,0xd0d00,0xd2d22,0x0,0x0,0x0⟩]
abbrev f5 := fnN 13631917 9437569 4194348 m5 0
abbrev r5 := rsN m5 0 0 5 w5
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c5 : checkNode 13631917 9437569 4194348 m5 0 0 5 [] w5 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o5 : (r5).all (f5 5) = true := by decide +kernel
lemma s5 : SubRefute 13631917 5 := prove_submat c5 ball_nil o5
def m6 : ℕ := 0xfffff
def w6 : List W := [⟨19,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨608,0xf00,0x66666,0x900,0x66966,0x0,0x0,0x0⟩,⟨19922944,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨1048609,0xf00f,0x22222,0xd00d,0x2d22d,0x0,0x0,0x0⟩,⟨2097218,0xff0,0x88888,0x770,0x88778,0x0,0x0,0x0⟩,⟨16777744,0xf0000,0x55555,0xa0000,0xa5555,0x0,0x0,0x0⟩]
abbrev f6 := fnN 19923571 17825859 2097712 m6 0
abbrev r6 := rsN m6 0 0 5 w6
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c6 : checkNode 19923571 17825859 2097712 m6 0 0 5 [] w6 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o6 : (r6).all (f6 5) = true := by decide +kernel
lemma s6 : SubRefute 19923571 5 := prove_submat c6 ball_nil o6
def m7 : ℕ := 0xfffff
def w7 : List W := [⟨21,0x1f,0x18c63,0x1c,0x18c7c,0x0,0x0,0x0⟩,⟨672,0x3e0,0x6318c,0x260,0x6326c,0x0,0x0,0x0⟩,⟨22020096,0xffc00,0x84210,0x7bc00,0x7be10,0x0,0x0,0x0⟩,⟨1048609,0x7c1f,0x21084,0x6c1b,0x26c9b,0x0,0x0,0x0⟩,⟨4194436,0x3e0,0x8c631,0x1c0,0x8c5d1,0x0,0x0,0x0⟩,⟨16777744,0xf8000,0x5294a,0xa8000,0xaa94a,0x0,0x0,0x0⟩]
abbrev f7 := fnN 22020789 17825921 4194868 m7 0
abbrev r7 := rsN m7 0 0 5 w7
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c7 : checkNode 22020789 17825921 4194868 m7 0 0 5 [] w7 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o7 : (r7).all (f7 5) = true := by decide +kernel
lemma s7 : SubRefute 22020789 5 := prove_submat c7 ball_nil o7
def m8 : ℕ := 0xfffff
def w8 : List W := [⟨22,0x1f,0x18c63,0x1c,0x18c7c,0x0,0x0,0x0⟩,⟨704,0x7fe0,0x21084,0x6f60,0x26f64,0x0,0x0,0x0⟩,⟨23068672,0xf8000,0xc6318,0x38000,0x3e318,0x0,0x0,0x0⟩,⟨2097218,0x3ff,0x42108,0x2f7,0x422f7,0x0,0x0,0x0⟩,⟨4194436,0x7c00,0x8c631,0x3800,0x8ba31,0x0,0x0,0x0⟩,⟨16777744,0xf8000,0x318c6,0xc8000,0xc98c6,0x0,0x0,0x0⟩]
abbrev f8 := fnN 23069398 16777410 6291988 m8 0
abbrev r8 := rsN m8 0 0 5 w8
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c8 : checkNode 23069398 16777410 6291988 m8 0 0 5 [] w8 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o8 : (r8).all (f8 5) = true := by decide +kernel
lemma s8 : SubRefute 23069398 5 := prove_submat c8 ball_nil o8
def m9 : ℕ := 0xfffff
def w9 : List W := [⟨26,0xf,0x33333,0xc,0x3333c,0x0,0x0,0x0⟩,⟨832,0xff0,0x44444,0xbb0,0x44bb4,0x0,0x0,0x0⟩,⟨27262976,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨2097218,0xff,0x88888,0x77,0x88877,0x0,0x0,0x0⟩,⟨8388872,0xff00,0x11111,0xee00,0x1ee11,0x0,0x0,0x0⟩,⟨16777744,0xf0000,0x66666,0x90000,0x96666,0x0,0x0,0x0⟩]
abbrev f9 := fnN 27263834 25166146 2097688 m9 0
abbrev r9 := rsN m9 0 0 5 w9
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c9 : checkNode 27263834 25166146 2097688 m9 0 0 5 [] w9 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o9 : (r9).all (f9 5) = true := by decide +kernel
lemma s9 : SubRefute 27263834 5 := prove_submat c9 ball_nil o9
def m10 : ℕ := 0xfffff
def w10 : List W := [⟨22,0x1f,0x18c63,0x1c,0x18c7c,0x0,0x0,0x0⟩,⟨22528,0x7fe0,0x21084,0x6f60,0x26f64,0x0,0x0,0x0⟩,⟨23068672,0xf8000,0xc6318,0x38000,0x3e318,0x0,0x0,0x0⟩,⟨2099202,0x3ff,0x42108,0x2f7,0x422f7,0x0,0x0,0x0⟩,⟨4198404,0x7c00,0x8c631,0x3800,0x8ba31,0x0,0x0,0x0⟩,⟨16793616,0xf8000,0x318c6,0xc8000,0xc98c6,0x0,0x0,0x0⟩]
abbrev f10 := fnN 23091222 16783362 6307860 m10 0
abbrev r10 := rsN m10 0 0 5 w10
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c10 : checkNode 23091222 16783362 6307860 m10 0 0 5 [] w10 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o10 : (r10).all (f10 5) = true := by decide +kernel
lemma s10 : SubRefute 23091222 5 := prove_submat c10 ball_nil o10
def m11 : ℕ := 0xfffff
def w11 : List W := [⟨26,0xf,0x33333,0xc,0x3333c,0x0,0x0,0x0⟩,⟨26624,0xff0,0x44444,0xbb0,0x44bb4,0x0,0x0,0x0⟩,⟨27262976,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨2099202,0xff,0x88888,0x77,0x88877,0x0,0x0,0x0⟩,⟨8396808,0xff00,0x11111,0xee00,0x1ee11,0x0,0x0,0x0⟩,⟨16793616,0xf0000,0x66666,0x90000,0x96666,0x0,0x0,0x0⟩]
abbrev f11 := fnN 27289626 25176066 2113560 m11 0
abbrev r11 := rsN m11 0 0 5 w11
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c11 : checkNode 27289626 25176066 2113560 m11 0 0 5 [] w11 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o11 : (r11).all (f11 5) = true := by decide +kernel
lemma s11 : SubRefute 27289626 5 := prove_submat c11 ball_nil o11
def m12 : ℕ := 0xfffff
def w12 : List W := [⟨608,0xf,0x33333,0xc,0x3333c,0x0,0x0,0x0⟩,⟨19456,0xff0,0x44444,0xbb0,0x44bb4,0x0,0x0,0x0⟩,⟨19922944,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨1049632,0xf0f0,0x11111,0xe0e0,0x1e1e1,0x0,0x0,0x0⟩,⟨2099264,0xf0f,0x88888,0x707,0x88787,0x0,0x0,0x0⟩,⟨16794112,0xf0000,0x66666,0x90000,0x96666,0x0,0x0,0x0⟩]
abbrev f12 := fnN 19943008 17828928 2114080 m12 0
abbrev r12 := rsN m12 0 0 5 w12
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c12 : checkNode 19943008 17828928 2114080 m12 0 0 5 [] w12 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o12 : (r12).all (f12 5) = true := by decide +kernel
lemma s12 : SubRefute 19943008 5 := prove_submat c12 ball_nil o12
def m13 : ℕ := 0xfffff
def w13 : List W := [⟨672,0xf,0x33333,0xc,0x3333c,0x0,0x0,0x0⟩,⟨21504,0xff0,0x44444,0xbb0,0x44bb4,0x0,0x0,0x0⟩,⟨22020096,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨1049632,0xf0f0,0x11111,0xe0e0,0x1e1e1,0x0,0x0,0x0⟩,⟨4198528,0xf0f,0x88888,0x707,0x88787,0x0,0x0,0x0⟩,⟨16794112,0xf0000,0x66666,0x90000,0x96666,0x0,0x0,0x0⟩]
abbrev f13 := fnN 22042272 17831040 4211232 m13 0
abbrev r13 := rsN m13 0 0 5 w13
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c13 : checkNode 22042272 17831040 4211232 m13 0 0 5 [] w13 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o13 : (r13).all (f13 5) = true := by decide +kernel
lemma s13 : SubRefute 22042272 5 := prove_submat c13 ball_nil o13
def m14 : ℕ := 0xfffff
def w14 : List W := [⟨14,0x1f,0x18c63,0x1c,0x18c7c,0x0,0x0,0x0⟩,⟨458752,0x7fe0,0x21084,0x6f60,0x26f64,0x0,0x0,0x0⟩,⟨14680064,0xf8000,0xc6318,0x38000,0x3e318,0x0,0x0,0x0⟩,⟨2162690,0x3ff,0x42108,0x2f7,0x422f7,0x0,0x0,0x0⟩,⟨4325380,0x7c00,0x8c631,0x3800,0x8ba31,0x0,0x0,0x0⟩,⟨8650760,0xf8000,0x318c6,0xc8000,0xc98c6,0x0,0x0,0x0⟩]
abbrev f14 := fnN 15138830 8585218 6553612 m14 0
abbrev r14 := rsN m14 0 0 5 w14
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c14 : checkNode 15138830 8585218 6553612 m14 0 0 5 [] w14 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o14 : (r14).all (f14 5) = true := by decide +kernel
lemma s14 : SubRefute 15138830 5 := prove_submat c14 ball_nil o14
def m15 : ℕ := 0xfffff
def w15 : List W := [⟨26,0xf,0x33333,0xc,0x3333c,0x0,0x0,0x0⟩,⟨851968,0xff0,0x44444,0xbb0,0x44bb4,0x0,0x0,0x0⟩,⟨27262976,0xff000,0x88888,0x77000,0x77888,0x0,0x0,0x0⟩,⟨2162690,0xff,0x88888,0x77,0x88877,0x0,0x0,0x0⟩,⟨8650760,0xf000,0x55555,0xa000,0x5a555,0x0,0x0,0x0⟩,⟨17301520,0xf0f00,0x22222,0xd0d00,0xd2d22,0x0,0x0,0x0⟩]
abbrev f15 := fnN 28114970 25755650 2359320 m15 0
abbrev r15 := rsN m15 0 0 5 w15
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c15 : checkNode 28114970 25755650 2359320 m15 0 0 5 [] w15 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o15 : (r15).all (f15 5) = true := by decide +kernel
lemma s15 : SubRefute 28114970 5 := prove_submat c15 ball_nil o15
def m16 : ℕ := 0x3ffff
def w16 : List W := [⟨352,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨360448,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨11534336,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨1081376,0x71c0,0x9249,0x6180,0xe389,0x0,0x0,0x0⟩,⟨2162752,0xe07,0x24924,0x603,0x24723,0x0,0x0,0x0⟩,⟨8651008,0x38038,0x12492,0x28028,0x2a4aa,0x0,0x0,0x0⟩]
abbrev f16 := fnN 11895136 9535808 2359328 m16 0
abbrev r16 := rsN m16 0 0 5 w16
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c16 : checkNode 11895136 9535808 2359328 m16 0 0 5 [] w16 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o16 : (r16).all (f16 5) = true := by decide +kernel
lemma s16 : SubRefute 11895136 5 := prove_submat c16 ball_nil o16
def m17 : ℕ := 0x3ffff
def w17 : List W := [⟨416,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨425984,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨13631488,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨1081376,0x71c0,0x9249,0x6180,0xe389,0x0,0x0,0x0⟩,⟨4325504,0xe07,0x24924,0x603,0x24723,0x0,0x0,0x0⟩,⟨8651008,0x38038,0x12492,0x28028,0x2a4aa,0x0,0x0,0x0⟩]
abbrev f17 := fnN 14057888 9601408 4456480 m17 0
abbrev r17 := rsN m17 0 0 5 w17
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c17 : checkNode 14057888 9601408 4456480 m17 0 0 5 [] w17 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o17 : (r17).all (f17 5) = true := by decide +kernel
lemma s17 : SubRefute 14057888 5 := prove_submat c17 ball_nil o17
def m18 : ℕ := 0x3ffff
def w18 : List W := [⟨832,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨851968,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨27262976,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨2162752,0x1c7,0x24924,0xc3,0x248e3,0x0,0x0,0x0⟩,⟨8651008,0x7038,0x12492,0x5028,0x154aa,0x0,0x0,0x0⟩,⟨17302016,0x38e00,0x9249,0x30c00,0x31c49,0x0,0x0,0x0⟩]
abbrev f18 := fnN 28115776 25755968 2359808 m18 0
abbrev r18 := rsN m18 0 0 5 w18
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c18 : checkNode 28115776 25755968 2359808 m18 0 0 5 [] w18 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o18 : (r18).all (f18 5) = true := by decide +kernel
lemma s18 : SubRefute 28115776 5 := prove_submat c18 ball_nil o18
def m19 : ℕ := 0x3ffff
def w19 : List W := [⟨896,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨917504,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨29360128,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨4325504,0x1c7,0x24924,0xc3,0x248e3,0x0,0x0,0x0⟩,⟨8651008,0x7038,0x12492,0x5028,0x154aa,0x0,0x0,0x0⟩,⟨17302016,0x38e00,0x9249,0x30c00,0x31c49,0x0,0x0,0x0⟩]
abbrev f19 := fnN 30278528 25821568 4456960 m19 0
abbrev r19 := rsN m19 0 0 5 w19
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c19 : checkNode 30278528 25821568 4456960 m19 0 0 5 [] w19 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o19 : (r19).all (f19 5) = true := by decide +kernel
lemma s19 : SubRefute 30278528 5 := prove_submat c19 ball_nil o19
def m20 : ℕ := 0x3ffff
def w20 : List W := [⟨26624,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨851968,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨27262976,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨2164736,0x1c7,0x24924,0xc3,0x248e3,0x0,0x0,0x0⟩,⟨8658944,0x7038,0x12492,0x5028,0x154aa,0x0,0x0,0x0⟩,⟨17317888,0x38e00,0x9249,0x30c00,0x31c49,0x0,0x0,0x0⟩]
abbrev f20 := fnN 28141568 25765888 2375680 m20 0
abbrev r20 := rsN m20 0 0 5 w20
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c20 : checkNode 28141568 25765888 2375680 m20 0 0 5 [] w20 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o20 : (r20).all (f20 5) = true := by decide +kernel
lemma s20 : SubRefute 28141568 5 := prove_submat c20 ball_nil o20
def m21 : ℕ := 0x3ffff
def w21 : List W := [⟨28672,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨917504,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨29360128,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨4329472,0x1c7,0x24924,0xc3,0x248e3,0x0,0x0,0x0⟩,⟨8658944,0x7038,0x12492,0x5028,0x154aa,0x0,0x0,0x0⟩,⟨17317888,0x38e00,0x9249,0x30c00,0x31c49,0x0,0x0,0x0⟩]
abbrev f21 := fnN 30306304 25833472 4472832 m21 0
abbrev r21 := rsN m21 0 0 5 w21
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c21 : checkNode 30306304 25833472 4472832 m21 0 0 5 [] w21 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o21 : (r21).all (f21 5) = true := by decide +kernel
lemma s21 : SubRefute 30306304 5 := prove_submat c21 ball_nil o21
def l22 : List (ℕ × ℕ) := [(426413,6)]
def g22 : ℕ := 0x20
def b22 : ℕ := 0x20
def m22 : ℕ := 0xffffffff
def w22 : List W := [⟨15,0xff,0x33333333,0xcc,0x333333cc,0x0,0x0,0x0⟩,⟨480,0xfff00,0x44444444,0xbbb00,0x444bbb44,0x0,0x0,0x0⟩,⟨491520,0xfff00000,0x88888888,0x77700000,0x77788888,0x0,0x0,0x0⟩,⟨32801,0xf0000f,0x44444444,0xb0000b,0x44b4444b,0x0,0x0,0x0⟩,⟨65602,0xf000ff0,0x0,0xf000ff0,0xf000ff0,0x1,0x0,0x1⟩,⟨131204,0xf000f000,0x11111111,0xe000e000,0xe111e111,0x0,0x0,0x0⟩,⟨262408,0xf0000,0xaaaaaaaa,0x50000,0xaaa5aaaa,0x0,0x0,0x0⟩]
abbrev f22 := fnN 492015 229827 262188 m22 g22
abbrev r22 := rsN m22 g22 b22 6 w22
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c22 : checkNode 492015 229827 262188 m22 g22 b22 6 l22 w22 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o22 : (r22).all (f22 6) = true := by decide +kernel
lemma s22 : SubRefute 492015 6 := prove_submat c22 (ball_cons s0 ball_nil) o22
def l23 : List (ℕ × ℕ) := [(820025,6)]
def g23 : ℕ := 0x20
def b23 : ℕ := 0x20
def m23 : ℕ := 0x7ffffffff
def w23 : List W := [⟨27,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0x0,0x0,0x0⟩,⟨864,0xffc00,0x318c6318c,0x9cc00,0x318c9cd8c,0x0,0x0,0x0⟩,⟨884736,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0x0,0x0,0x0⟩,⟨32801,0x1f0001f,0x108421084,0x1b0001b,0x109b2109b,0x0,0x0,0x0⟩,⟨65602,0x3e007fe0,0x0,0x3e007fe0,0x3e007fe0,0x1,0x0,0x1⟩,⟨262408,0xf8000,0x46318c631,0x70000,0x463174631,0x0,0x0,0x0⟩,⟨524816,0x7c0000000,0x294a5294a,0x540000000,0x554a5294a,0x0,0x0,0x0⟩]
abbrev f23 := fnN 885627 622915 262712 m23 g23
abbrev r23 := rsN m23 g23 b23 6 w23
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c23 : checkNode 885627 622915 262712 m23 g23 b23 6 l23 w23 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o23 : (r23).all (f23 6) = true := by decide +kernel
lemma s23 : SubRefute 885627 6 := prove_submat c23 (ball_cons s1 ball_nil) o23
def l24 : List (ℕ × ℕ) := [(426413,6),(820025,6)]
def g24 : ℕ := 0x820
def b24 : ℕ := 0x820
def m24 : ℕ := 0xfffffffff
def w24 : List W := [⟨29,0x3f,0x1c71c71c7,0x38,0x1c71c71f8,0x0,0x0,0x0⟩,⟨928,0x3ffc0,0x618618618,0x279c0,0x6186279d8,0x0,0x0,0x0⟩,⟨950272,0xffffc0000,0x820820820,0x7df7c0000,0x7df7e0820,0x0,0x0,0x0⟩,⟨32801,0xfc003f,0x208208208,0xdc0037,0x208dc8237,0x0,0x0,0x0⟩,⟨131204,0x3f000fc0,0x41041041,0x3e000f80,0x7e041f81,0x40,0x0,0x40⟩,⟨262408,0x3f000,0x8a28a28a2,0x1d000,0x8a289d8a2,0x0,0x0,0x0⟩,⟨524816,0xfc0000000,0x514514514,0xac0000000,0xad4514514,0x1,0x0,0x1⟩]
abbrev f24 := fnN 951229 688513 262716 m24 g24
abbrev r24 := rsN m24 g24 b24 6 w24
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c24 : checkNode 951229 688513 262716 m24 g24 b24 6 l24 w24 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o24 : (r24).all (f24 6) = true := by decide +kernel
lemma s24 : SubRefute 951229 6 := prove_submat c24 (ball_cons s0 (ball_cons s1 ball_nil)) o24
def l25 : List (ℕ × ℕ) := [(845600,6)]
def g25 : ℕ := 0x20
def b25 : ℕ := 0x20
def m25 : ℕ := 0xffffffff
def w25 : List W := [⟨864,0xff,0x33333333,0xcc,0x333333cc,0x0,0x0,0x0⟩,⟨27648,0xfff00,0x44444444,0xbbb00,0x444bbb44,0x0,0x0,0x0⟩,⟨884736,0xfff00000,0x88888888,0x77700000,0x77788888,0x0,0x0,0x0⟩,⟨33824,0xf00f00,0x11111111,0xe00e00,0x11e11e11,0x0,0x0,0x0⟩,⟨67648,0xf00f00f,0x0,0xf00f00f,0xf00f00f,0x1,0x0,0x1⟩,⟨270592,0xf00f0,0x88888888,0x70070,0x88878878,0x0,0x0,0x0⟩,⟨541184,0xf0000000,0x66666666,0x90000000,0x96666666,0x0,0x0,0x0⟩]
abbrev f25 := fnN 913248 634176 279072 m25 g25
abbrev r25 := rsN m25 g25 b25 6 w25
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c25 : checkNode 913248 634176 279072 m25 g25 b25 6 l25 w25 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o25 : (r25).all (f25 6) = true := by decide +kernel
lemma s25 : SubRefute 913248 6 := prove_submat c25 (ball_cons s2 ball_nil) o25
def l26 : List (ℕ × ℕ) := [(845600,6)]
def g26 : ℕ := 0x20
def b26 : ℕ := 0x20
def m26 : ℕ := 0xffffffff
def w26 : List W := [⟨928,0xff,0x33333333,0xcc,0x333333cc,0x0,0x0,0x0⟩,⟨29696,0xfff00,0x44444444,0xbbb00,0x444bbb44,0x0,0x0,0x0⟩,⟨950272,0xfff00000,0x88888888,0x77700000,0x77788888,0x0,0x0,0x0⟩,⟨33824,0xf00f00,0x11111111,0xe00e00,0x11e11e11,0x0,0x0,0x0⟩,⟨135296,0xf00f00f,0x0,0xf00f00f,0xf00f00f,0x1,0x0,0x1⟩,⟨270592,0xf00f0,0x88888888,0x70070,0x88878878,0x0,0x0,0x0⟩,⟨541184,0xf0000000,0x66666666,0x90000000,0x96666666,0x0,0x0,0x0⟩]
abbrev f26 := fnN 980896 701824 279072 m26 g26
abbrev r26 := rsN m26 g26 b26 6 w26
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c26 : checkNode 980896 701824 279072 m26 g26 b26 6 l26 w26 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o26 : (r26).all (f26 6) = true := by decide +kernel
lemma s26 : SubRefute 980896 6 := prove_submat c26 (ball_cons s2 ball_nil) o26
def l27 : List (ℕ × ℕ) := [(426413,6)]
def g27 : ℕ := 0x20
def b27 : ℕ := 0x20
def m27 : ℕ := 0xffffffff
def w27 : List W := [⟨13,0xf,0x33333333,0xc,0x3333333c,0x0,0x0,0x0⟩,⟨416,0xff0,0x44444444,0xbb0,0x44444bb4,0x0,0x0,0x0⟩,⟨13312,0xfff000,0x0,0xfff000,0xfff000,0x1,0x0,0x1⟩,⟨425984,0xff000000,0x88888888,0x77000000,0x77888888,0x0,0x0,0x0⟩,⟨33825,0xf00f00f,0x44444444,0xb00b00b,0x4b44b44b,0x0,0x0,0x0⟩,⟨135300,0xf00f00f0,0x11111111,0xe00e00e0,0xe11e11e1,0x0,0x0,0x0⟩,⟨270600,0xf00f00,0xaaaaaaaa,0x500500,0xaa5aa5aa,0x0,0x0,0x0⟩]
abbrev f27 := fnN 439725 177537 262188 m27 g27
abbrev r27 := rsN m27 g27 b27 6 w27
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c27 : checkNode 439725 177537 262188 m27 g27 b27 6 l27 w27 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o27 : (r27).all (f27 6) = true := by decide +kernel
lemma s27 : SubRefute 439725 6 := prove_submat c27 (ball_cons s0 ball_nil) o27
def l28 : List (ℕ × ℕ) := [(845600,6),(820025,6)]
def g28 : ℕ := 0x820
def b28 : ℕ := 0x820
def m28 : ℕ := 0xfffffffff
def w28 : List W := [⟨25,0x3f,0xc30c30c3,0x3c,0xc30c30fc,0x1,0x0,0x1⟩,⟨800,0xfc0,0x30c30c30c,0xcc0,0x30c30cccc,0x0,0x0,0x0⟩,⟨25600,0xfff000,0x410410410,0xbef000,0x410bef410,0x40,0x0,0x40⟩,⟨819200,0xfff000000,0x820820820,0x7df000000,0x7df820820,0x0,0x0,0x0⟩,⟨33825,0x3f03f03f,0x104104104,0x3b03b03b,0x13b13b13b,0x0,0x0,0x0⟩,⟨270600,0xfc0fc0,0x861861861,0x780780,0x8617a17a1,0x0,0x0,0x0⟩,⟨541200,0xfc0000000,0x69a69a69a,0x940000000,0x95a69a69a,0x0,0x0,0x0⟩]
abbrev f28 := fnN 845625 566529 279096 m28 g28
abbrev r28 := rsN m28 g28 b28 6 w28
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c28 : checkNode 845625 566529 279096 m28 g28 b28 6 l28 w28 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o28 : (r28).all (f28 6) = true := by decide +kernel
lemma s28 : SubRefute 845625 6 := prove_submat c28 (ball_cons s2 (ball_cons s1 ball_nil)) o28
def l29 : List (ℕ × ℕ) := [(7340263,6),(13631917,6),(11534699,6)]
def g29 : ℕ := 0x20820
def b29 : ℕ := 0x20820
def m29 : ℕ := 0x7ffffffff
def w29 : List W := [⟨15,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0x0,0x0,0x0⟩,⟨480,0x1fffc00,0x108421084,0x1bdec00,0x109bdec84,0x0,0x0,0x0⟩,⟨15728640,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0x0,0x0,0x0⟩,⟨1048609,0x3e00001f,0x108421084,0x3600001b,0x13642109b,0x0,0x0,0x0⟩,⟨2097218,0x7fe0,0x210842108,0x5ee0,0x210845ee8,0x40,0x0,0x40⟩,⟨4194436,0xf8000,0x46318c631,0x70000,0x463174631,0x1000,0x0,0x1000⟩,⟨8388872,0x7c1f00000,0x84210842,0x741d00000,0x745d10842,0x1,0x0,0x1⟩]
abbrev f29 := fnN 15729135 9437635 6291500 m29 g29
abbrev r29 := rsN m29 g29 b29 6 w29
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c29 : checkNode 15729135 9437635 6291500 m29 g29 b29 6 l29 w29 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o29 : (r29).all (f29 6) = true := by decide +kernel
lemma s29 : SubRefute 15729135 6 := prove_submat c29 (ball_cons s3 (ball_cons s5 (ball_cons s4 ball_nil))) o29
def l30 : List (ℕ × ℕ) := [(7340263,6),(19923571,6),(22020789,6),(23069398,6)]
def g30 : ℕ := 0x820820
def b30 : ℕ := 0x861861
def m30 : ℕ := 0xfffffffff
def w30 : List W := [⟨23,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0x0,0x0,0x0⟩,⟨736,0xfff000,0x30c30c30c,0xcf3000,0x30ccf330c,0x0,0x0,0x0⟩,⟨24117248,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0x0,0x0,0x0⟩,⟨1048609,0x3f00003f,0x104104104,0x3b00003b,0x13b10413b,0x40000,0x0,0x40000⟩,⟨2097218,0x3ffc0,0x410410410,0x2fbc0,0x41042fbd0,0x1000,0x0,0x1000⟩,⟨4194436,0xfc0000,0x861861861,0x780000,0x8617a1861,0x40,0x0,0x40⟩,⟨16777744,0xfc0000000,0x28a28a28a,0xd40000000,0xd4a28a28a,0x1,0x0,0x1⟩]
abbrev f30 := fnN 24118007 17825987 6292020 m30 g30
abbrev r30 := rsN m30 g30 b30 7 w30
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c30 : checkNode 24118007 17825987 6292020 m30 g30 b30 7 l30 w30 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o30 : (r30).all (f30 7) = true := by decide +kernel
lemma s30 : SubRefute 24118007 7 := prove_submat c30 (ball_cons s3 (ball_cons s6 (ball_cons s7 (ball_cons s8 ball_nil)))) o30
def l31 : List (ℕ × ℕ) := [(19923571,6),(27263834,6),(11534699,6)]
def g31 : ℕ := 0x20820
def b31 : ℕ := 0x20820
def m31 : ℕ := 0x7ffffffff
def w31 : List W := [⟨27,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0x0,0x0,0x0⟩,⟨864,0xffc00,0x318c6318c,0x9cc00,0x318c9cd8c,0x0,0x0,0x0⟩,⟨28311552,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0x0,0x0,0x0⟩,⟨1048609,0x1f0001f,0x108421084,0x1b0001b,0x109b2109b,0x40,0x0,0x40⟩,⟨2097218,0x7fe0,0x421084210,0x3de0,0x421083df0,0x0,0x0,0x0⟩,⟨8388872,0x3e0f8000,0x42108421,0x3c0f0000,0x7c1f0421,0x1,0x0,0x1⟩,⟨16777744,0x7c0000000,0x294a5294a,0x540000000,0x554a5294a,0x1000,0x0,0x1000⟩]
abbrev f31 := fnN 28312443 26214723 2097720 m31 g31
abbrev r31 := rsN m31 g31 b31 6 w31
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c31 : checkNode 28312443 26214723 2097720 m31 g31 b31 6 l31 w31 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o31 : (r31).all (f31 6) = true := by decide +kernel
lemma s31 : SubRefute 28312443 6 := prove_submat c31 (ball_cons s6 (ball_cons s9 (ball_cons s4 ball_nil))) o31
def l32 : List (ℕ × ℕ) := [(13631917,6),(22020789,6)]
def g32 : ℕ := 0x820
def b32 : ℕ := 0x820
def m32 : ℕ := 0xfffffffff
def w32 : List W := [⟨29,0x3f,0x1c71c71c7,0x38,0x1c71c71f8,0x0,0x0,0x0⟩,⟨928,0x3ffc0,0x618618618,0x279c0,0x6186279d8,0x0,0x0,0x0⟩,⟨30408704,0xffffc0000,0x820820820,0x7df7c0000,0x7df7e0820,0x0,0x0,0x0⟩,⟨1048609,0xfc003f,0x208208208,0xdc0037,0x208dc8237,0x0,0x0,0x0⟩,⟨4194436,0xfc0,0x861861861,0x780,0x8618617a1,0x0,0x0,0x0⟩,⟨8388872,0x3f03f000,0x82082082,0x3d03d000,0xbd0bd082,0x40,0x0,0x40⟩,⟨16777744,0xfc0000000,0x514514514,0xac0000000,0xad4514514,0x1,0x0,0x1⟩]
abbrev f32 := fnN 30409661 26214785 4194876 m32 g32
abbrev r32 := rsN m32 g32 b32 6 w32
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c32 : checkNode 30409661 26214785 4194876 m32 g32 b32 6 l32 w32 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o32 : (r32).all (f32 6) = true := by decide +kernel
lemma s32 : SubRefute 30409661 6 := prove_submat c32 (ball_cons s5 (ball_cons s7 ball_nil)) o32
def l33 : List (ℕ × ℕ) := [(27263834,6),(23069398,6)]
def g33 : ℕ := 0x820
def b33 : ℕ := 0x820
def m33 : ℕ := 0xfffffffff
def w33 : List W := [⟨30,0x3f,0x1c71c71c7,0x38,0x1c71c71f8,0x0,0x0,0x0⟩,⟨960,0xffffc0,0x208208208,0xdf7dc0,0x208df7dc8,0x0,0x0,0x0⟩,⟨31457280,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0x0,0x0,0x0⟩,⟨2097218,0xfff,0x410410410,0xbef,0x410410bef,0x0,0x0,0x0⟩,⟨4194436,0x3f000,0x861861861,0x1e000,0x86185e861,0x1,0x0,0x1⟩,⟨8388872,0x3ffc0000,0x82082082,0x3df40000,0xbdf42082,0x40,0x0,0x40⟩,⟨16777744,0xfc0000000,0x30c30c30c,0xcc0000000,0xccc30c30c,0x0,0x0,0x0⟩]
abbrev f33 := fnN 31458270 25166274 6291996 m33 g33
abbrev r33 := rsN m33 g33 b33 6 w33
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c33 : checkNode 31458270 25166274 6291996 m33 g33 b33 6 l33 w33 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o33 : (r33).all (f33 6) = true := by decide +kernel
lemma s33 : SubRefute 31458270 6 := prove_submat c33 (ball_cons s9 (ball_cons s8 ball_nil)) o33
def l34 : List (ℕ × ℕ) := [(23091222,6)]
def g34 : ℕ := 0x20
def b34 : ℕ := 0x20
def m34 : ℕ := 0x7ffffffff
def w34 : List W := [⟨23,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0x0,0x0,0x0⟩,⟨23552,0x1fffc00,0x108421084,0x1bdec00,0x109bdec84,0x0,0x0,0x0⟩,⟨24117248,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0x0,0x0,0x0⟩,⟨1049601,0x3e007c1f,0x0,0x3e007c1f,0x3e007c1f,0x1,0x0,0x1⟩,⟨2099202,0xf83e0,0x210842108,0xb82e0,0x2108ba2e8,0x0,0x0,0x0⟩,⟨4198404,0x1f00000,0x46318c631,0xe00000,0x462e8c631,0x0,0x0,0x0⟩,⟨16793616,0x7c0000000,0x18c6318c6,0x640000000,0x64c6318c6,0x0,0x0,0x0⟩]
abbrev f34 := fnN 24140823 17832963 6307860 m34 g34
abbrev r34 := rsN m34 g34 b34 6 w34
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c34 : checkNode 24140823 17832963 6307860 m34 g34 b34 6 l34 w34 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o34 : (r34).all (f34 6) = true := by decide +kernel
lemma s34 : SubRefute 24140823 6 := prove_submat c34 (ball_cons s10 ball_nil) o34
def l35 : List (ℕ × ℕ) := [(27289626,6)]
def g35 : ℕ := 0x20
def b35 : ℕ := 0x20
def m35 : ℕ := 0xffffffff
def w35 : List W := [⟨27,0xff,0x33333333,0xcc,0x333333cc,0x0,0x0,0x0⟩,⟨27648,0xfff00,0x44444444,0xbbb00,0x444bbb44,0x0,0x0,0x0⟩,⟨28311552,0xfff00000,0x88888888,0x77700000,0x77788888,0x0,0x0,0x0⟩,⟨1049601,0xf00f0f,0x0,0xf00f0f,0xf00f0f,0x1,0x0,0x1⟩,⟨2099202,0xf0f0,0x88888888,0x7070,0x88887878,0x0,0x0,0x0⟩,⟨8396808,0xf0f0000,0x11111111,0xe0e0000,0x1e1e1111,0x0,0x0,0x0⟩,⟨16793616,0xf0000000,0x66666666,0x90000000,0x96666666,0x0,0x0,0x0⟩]
abbrev f35 := fnN 28339227 26225667 2113560 m35 g35
abbrev r35 := rsN m35 g35 b35 6 w35
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c35 : checkNode 28339227 26225667 2113560 m35 g35 b35 6 l35 w35 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o35 : (r35).all (f35 6) = true := by decide +kernel
lemma s35 : SubRefute 28339227 6 := prove_submat c35 (ball_cons s11 ball_nil) o35
def l36 : List (ℕ × ℕ) := [(27289626,6),(23091222,6)]
def g36 : ℕ := 0x820
def b36 : ℕ := 0x820
def m36 : ℕ := 0xfffffffff
def w36 : List W := [⟨30,0x3f,0x1c71c71c7,0x38,0x1c71c71f8,0x0,0x0,0x0⟩,⟨30720,0xffffc0,0x208208208,0xdf7dc0,0x208df7dc8,0x0,0x0,0x0⟩,⟨31457280,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0x0,0x0,0x0⟩,⟨2099202,0xfff,0x410410410,0xbef,0x410410bef,0x0,0x0,0x0⟩,⟨4198404,0x3f000,0x861861861,0x1e000,0x86185e861,0x1,0x0,0x1⟩,⟨8396808,0x3ffc0000,0x82082082,0x3df40000,0xbdf42082,0x40,0x0,0x40⟩,⟨16793616,0xfc0000000,0x30c30c30c,0xcc0000000,0xccc30c30c,0x0,0x0,0x0⟩]
abbrev f36 := fnN 31488030 25180162 6307868 m36 g36
abbrev r36 := rsN m36 g36 b36 6 w36
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c36 : checkNode 31488030 25180162 6307868 m36 g36 b36 6 l36 w36 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o36 : (r36).all (f36 6) = true := by decide +kernel
lemma s36 : SubRefute 31488030 6 := prove_submat c36 (ball_cons s11 (ball_cons s10 ball_nil)) o36
def l37 : List (ℕ × ℕ) := [(19943008,6),(22042272,6)]
def g37 : ℕ := 0x820
def b37 : ℕ := 0x820
def m37 : ℕ := 0x7ffffffff
def w37 : List W := [⟨736,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0x0,0x0,0x0⟩,⟨23552,0x1fffc00,0x108421084,0x1bdec00,0x109bdec84,0x0,0x0,0x0⟩,⟨24117248,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0x0,0x0,0x0⟩,⟨1049632,0x3e007c00,0x42108421,0x3c007800,0x7c10f821,0x0,0x0,0x0⟩,⟨2099264,0xf801f,0x210842108,0xb8017,0x2108ba117,0x40,0x0,0x40⟩,⟨4198528,0x1f003e0,0x421084210,0xf001e0,0x420f841f0,0x1,0x0,0x1⟩,⟨16794112,0x7c0000000,0x18c6318c6,0x640000000,0x64c6318c6,0x0,0x0,0x0⟩]
abbrev f37 := fnN 24141536 17833152 6308384 m37 g37
abbrev r37 := rsN m37 g37 b37 6 w37
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c37 : checkNode 24141536 17833152 6308384 m37 g37 b37 6 l37 w37 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o37 : (r37).all (f37 6) = true := by decide +kernel
lemma s37 : SubRefute 24141536 6 := prove_submat c37 (ball_cons s12 (ball_cons s13 ball_nil)) o37
def l38 : List (ℕ × ℕ) := [(19943008,6)]
def g38 : ℕ := 0x20
def b38 : ℕ := 0x20
def m38 : ℕ := 0xffffffff
def w38 : List W := [⟨864,0xff,0x33333333,0xcc,0x333333cc,0x0,0x0,0x0⟩,⟨27648,0xfff00,0x44444444,0xbbb00,0x444bbb44,0x0,0x0,0x0⟩,⟨28311552,0xfff00000,0x88888888,0x77700000,0x77788888,0x0,0x0,0x0⟩,⟨1049632,0xf00f00,0x11111111,0xe00e00,0x11e11e11,0x0,0x0,0x0⟩,⟨2099264,0xf00f,0x88888888,0x7007,0x88887887,0x0,0x0,0x0⟩,⟨8397056,0xf0f00f0,0x0,0xf0f00f0,0xf0f00f0,0x1,0x0,0x1⟩,⟨16794112,0xf0000000,0x66666666,0x90000000,0x96666666,0x0,0x0,0x0⟩]
abbrev f38 := fnN 28340064 26225984 2114080 m38 g38
abbrev r38 := rsN m38 g38 b38 6 w38
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c38 : checkNode 28340064 26225984 2114080 m38 g38 b38 6 l38 w38 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o38 : (r38).all (f38 6) = true := by decide +kernel
lemma s38 : SubRefute 28340064 6 := prove_submat c38 (ball_cons s12 ball_nil) o38
def l39 : List (ℕ × ℕ) := [(22042272,6)]
def g39 : ℕ := 0x20
def b39 : ℕ := 0x20
def m39 : ℕ := 0xffffffff
def w39 : List W := [⟨928,0xff,0x33333333,0xcc,0x333333cc,0x0,0x0,0x0⟩,⟨29696,0xfff00,0x44444444,0xbbb00,0x444bbb44,0x0,0x0,0x0⟩,⟨30408704,0xfff00000,0x88888888,0x77700000,0x77788888,0x0,0x0,0x0⟩,⟨1049632,0xf00f00,0x11111111,0xe00e00,0x11e11e11,0x0,0x0,0x0⟩,⟨4198528,0xf00f,0x88888888,0x7007,0x88887887,0x0,0x0,0x0⟩,⟨8397056,0xf0f00f0,0x0,0xf0f00f0,0xf0f00f0,0x1,0x0,0x1⟩,⟨16794112,0xf0000000,0x66666666,0x90000000,0x96666666,0x0,0x0,0x0⟩]
abbrev f39 := fnN 30439328 26228096 4211232 m39 g39
abbrev r39 := rsN m39 g39 b39 6 w39
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c39 : checkNode 30439328 26228096 4211232 m39 g39 b39 6 l39 w39 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o39 : (r39).all (f39 6) = true := by decide +kernel
lemma s39 : SubRefute 30439328 6 := prove_submat c39 (ball_cons s13 ball_nil) o39
def l40 : List (ℕ × ℕ) := [(7340263,6)]
def g40 : ℕ := 0x20
def b40 : ℕ := 0x20
def m40 : ℕ := 0xffffffff
def w40 : List W := [⟨7,0xff,0x11111111,0xee,0x111111ee,0x0,0x0,0x0⟩,⟨224,0xff00,0x22222222,0xdd00,0x2222dd22,0x0,0x0,0x0⟩,⟨7168,0xfff0000,0x0,0xfff0000,0xfff0000,0x1,0x0,0x1⟩,⟨7340032,0xf0000000,0xcccccccc,0x30000000,0x3ccccccc,0x0,0x0,0x0⟩,⟨1049633,0xf00f000f,0x22222222,0xd00d000d,0xd22d222d,0x0,0x0,0x0⟩,⟨2099266,0xf00ff0,0x44444444,0xb00bb0,0x44b44bb4,0x0,0x0,0x0⟩,⟨4198532,0xf00f000,0x99999999,0x6006000,0x96996999,0x0,0x0,0x0⟩]
abbrev f40 := fnN 7347431 1055939 6291492 m40 g40
abbrev r40 := rsN m40 g40 b40 6 w40
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c40 : checkNode 7347431 1055939 6291492 m40 g40 b40 6 l40 w40 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o40 : (r40).all (f40 6) = true := by decide +kernel
lemma s40 : SubRefute 7347431 6 := prove_submat c40 (ball_cons s3 ball_nil) o40
def l41 : List (ℕ × ℕ) := [(13631917,6)]
def g41 : ℕ := 0x20
def b41 : ℕ := 0x20
def m41 : ℕ := 0xffffffff
def w41 : List W := [⟨13,0xf,0x33333333,0xc,0x3333333c,0x0,0x0,0x0⟩,⟨416,0xff0,0x44444444,0xbb0,0x44444bb4,0x0,0x0,0x0⟩,⟨13312,0xfff000,0x0,0xfff000,0xfff000,0x1,0x0,0x1⟩,⟨13631488,0xff000000,0x88888888,0x77000000,0x77888888,0x0,0x0,0x0⟩,⟨1049633,0xf00f00f,0x44444444,0xb00b00b,0x4b44b44b,0x0,0x0,0x0⟩,⟨4198532,0xf00f0,0x99999999,0x60060,0x99969969,0x0,0x0,0x0⟩,⟨8397064,0xf0f00f00,0x22222222,0xd0d00d00,0xd2d22d22,0x0,0x0,0x0⟩]
abbrev f41 := fnN 13645229 9450881 4194348 m41 g41
abbrev r41 := rsN m41 g41 b41 6 w41
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c41 : checkNode 13645229 9450881 4194348 m41 g41 b41 6 l41 w41 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o41 : (r41).all (f41 6) = true := by decide +kernel
lemma s41 : SubRefute 13645229 6 := prove_submat c41 (ball_cons s5 ball_nil) o41
def l42 : List (ℕ × ℕ) := [(22042272,6),(22020789,6)]
def g42 : ℕ := 0x820
def b42 : ℕ := 0x820
def m42 : ℕ := 0xfffffffff
def w42 : List W := [⟨21,0x3f,0xc30c30c3,0x3c,0xc30c30fc,0x1,0x0,0x1⟩,⟨672,0xfc0,0x30c30c30c,0xcc0,0x30c30cccc,0x0,0x0,0x0⟩,⟨21504,0xfff000,0x410410410,0xbef000,0x410bef410,0x40,0x0,0x40⟩,⟨22020096,0xfff000000,0x820820820,0x7df000000,0x7df820820,0x0,0x0,0x0⟩,⟨1049633,0x3f03f03f,0x104104104,0x3b03b03b,0x13b13b13b,0x0,0x0,0x0⟩,⟨4198532,0xfc0fc0,0x861861861,0x780780,0x8617a17a1,0x0,0x0,0x0⟩,⟨16794128,0xfc0000000,0x69a69a69a,0x940000000,0x95a69a69a,0x0,0x0,0x0⟩]
abbrev f42 := fnN 22042293 17831041 4211252 m42 g42
abbrev r42 := rsN m42 g42 b42 6 w42
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c42 : checkNode 22042293 17831041 4211252 m42 g42 b42 6 l42 w42 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o42 : (r42).all (f42 6) = true := by decide +kernel
lemma s42 : SubRefute 22042293 6 := prove_submat c42 (ball_cons s13 (ball_cons s7 ball_nil)) o42
def l43 : List (ℕ × ℕ) := [(15138830,6)]
def g43 : ℕ := 0x20
def b43 : ℕ := 0x20
def m43 : ℕ := 0x7ffffffff
def w43 : List W := [⟨15,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0x0,0x0,0x0⟩,⟨491520,0x1fffc00,0x108421084,0x1bdec00,0x109bdec84,0x0,0x0,0x0⟩,⟨15728640,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0x0,0x0,0x0⟩,⟨1081345,0x3e007c1f,0x0,0x3e007c1f,0x3e007c1f,0x1,0x0,0x1⟩,⟨2162690,0xf83e0,0x210842108,0xb82e0,0x2108ba2e8,0x0,0x0,0x0⟩,⟨4325380,0x1f00000,0x46318c631,0xe00000,0x462e8c631,0x0,0x0,0x0⟩,⟨8650760,0x7c0000000,0x18c6318c6,0x640000000,0x64c6318c6,0x0,0x0,0x0⟩]
abbrev f43 := fnN 16220175 9666563 6553612 m43 g43
abbrev r43 := rsN m43 g43 b43 6 w43
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c43 : checkNode 16220175 9666563 6553612 m43 g43 b43 6 l43 w43 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o43 : (r43).all (f43 6) = true := by decide +kernel
lemma s43 : SubRefute 16220175 6 := prove_submat c43 (ball_cons s14 ball_nil) o43
def l44 : List (ℕ × ℕ) := [(28114970,6)]
def g44 : ℕ := 0x20
def b44 : ℕ := 0x20
def m44 : ℕ := 0xffffffff
def w44 : List W := [⟨27,0xff,0x33333333,0xcc,0x333333cc,0x0,0x0,0x0⟩,⟨884736,0xfff00,0x44444444,0xbbb00,0x444bbb44,0x0,0x0,0x0⟩,⟨28311552,0xfff00000,0x88888888,0x77700000,0x77788888,0x0,0x0,0x0⟩,⟨1081345,0xf00f0f,0x0,0xf00f0f,0xf00f0f,0x1,0x0,0x1⟩,⟨2162690,0xf0f0,0x88888888,0x7070,0x88887878,0x0,0x0,0x0⟩,⟨8650760,0xf000000,0x55555555,0xa000000,0x5a555555,0x0,0x0,0x0⟩,⟨17301520,0xf00f0000,0x22222222,0xd00d0000,0xd22d2222,0x0,0x0,0x0⟩]
abbrev f44 := fnN 29196315 26836995 2359320 m44 g44
abbrev r44 := rsN m44 g44 b44 6 w44
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c44 : checkNode 29196315 26836995 2359320 m44 g44 b44 6 l44 w44 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o44 : (r44).all (f44 6) = true := by decide +kernel
lemma s44 : SubRefute 29196315 6 := prove_submat c44 (ball_cons s15 ball_nil) o44
def l45 : List (ℕ × ℕ) := [(28114970,6),(15138830,6)]
def g45 : ℕ := 0x820
def b45 : ℕ := 0x820
def m45 : ℕ := 0xfffffffff
def w45 : List W := [⟨30,0x3f,0x1c71c71c7,0x38,0x1c71c71f8,0x0,0x0,0x0⟩,⟨983040,0xffffc0,0x208208208,0xdf7dc0,0x208df7dc8,0x0,0x0,0x0⟩,⟨31457280,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0x0,0x0,0x0⟩,⟨2162690,0xfff,0x410410410,0xbef,0x410410bef,0x0,0x0,0x0⟩,⟨4325380,0x3f000,0x861861861,0x1e000,0x86185e861,0x1,0x0,0x1⟩,⟨8650760,0x3f000000,0x28a28a28a,0x35000000,0x2b528a28a,0x0,0x0,0x0⟩,⟨17301520,0xfc0fc0000,0x104104104,0xec0ec0000,0xec4ec4104,0x40,0x0,0x40⟩]
abbrev f45 := fnN 32440350 25886722 6553628 m45 g45
abbrev r45 := rsN m45 g45 b45 6 w45
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c45 : checkNode 32440350 25886722 6553628 m45 g45 b45 6 l45 w45 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o45 : (r45).all (f45 6) = true := by decide +kernel
lemma s45 : SubRefute 32440350 6 := prove_submat c45 (ball_cons s15 (ball_cons s14 ball_nil)) o45
def l46 : List (ℕ × ℕ) := [(7340263,6)]
def g46 : ℕ := 0x20
def b46 : ℕ := 0x20
def m46 : ℕ := 0xffffffff
def w46 : List W := [⟨7,0xff,0x11111111,0xee,0x111111ee,0x0,0x0,0x0⟩,⟨224,0xff00,0x22222222,0xdd00,0x2222dd22,0x0,0x0,0x0⟩,⟨229376,0xfff0000,0x0,0xfff0000,0xfff0000,0x1,0x0,0x1⟩,⟨7340032,0xf0000000,0xcccccccc,0x30000000,0x3ccccccc,0x0,0x0,0x0⟩,⟨1081377,0xf00f000f,0x22222222,0xd00d000d,0xd22d222d,0x0,0x0,0x0⟩,⟨2162754,0xf00ff0,0x44444444,0xb00bb0,0x44b44bb4,0x0,0x0,0x0⟩,⟨4325508,0xf00f000,0x99999999,0x6006000,0x96996999,0x0,0x0,0x0⟩]
abbrev f46 := fnN 7569639 1278147 6291492 m46 g46
abbrev r46 := rsN m46 g46 b46 6 w46
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c46 : checkNode 7569639 1278147 6291492 m46 g46 b46 6 l46 w46 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o46 : (r46).all (f46 6) = true := by decide +kernel
lemma s46 : SubRefute 7569639 6 := prove_submat c46 (ball_cons s3 ball_nil) o46
def l47 : List (ℕ × ℕ) := [(426413,6),(13631917,6),(14057888,6)]
def g47 : ℕ := 0x20820
def b47 : ℕ := 0x20820
def m47 : ℕ := 0x7ffffffff
def w47 : List W := [⟨13,0x1f,0xc6318c63,0x1c,0xc6318c7c,0x1000,0x0,0x1000⟩,⟨416,0x7fe0,0x108421084,0x6f60,0x108426f64,0x0,0x0,0x0⟩,⟨425984,0x1ff8000,0x210842108,0x17b8000,0x2117ba108,0x40,0x0,0x40⟩,⟨13631488,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0x1,0x0,0x1⟩,⟨1081377,0x3e0f801f,0x108421084,0x360d801b,0x1364d909b,0x0,0x0,0x0⟩,⟨4325508,0x1f003e0,0x46318c631,0xe001c0,0x462e8c5d1,0x0,0x0,0x0⟩,⟨8651016,0x7c0007c00,0x294a5294a,0x540005400,0x554a5554a,0x0,0x0,0x0⟩]
abbrev f47 := fnN 14057901 9601409 4456492 m47 g47
abbrev r47 := rsN m47 g47 b47 6 w47
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c47 : checkNode 14057901 9601409 4456492 m47 g47 b47 6 l47 w47 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o47 : (r47).all (f47 6) = true := by decide +kernel
lemma s47 : SubRefute 14057901 6 := prove_submat c47 (ball_cons s0 (ball_cons s5 (ball_cons s17 ball_nil))) o47
def l48 : List (ℕ × ℕ) := [(15138830,6)]
def g48 : ℕ := 0x20
def b48 : ℕ := 0x20
def m48 : ℕ := 0x7ffffffff
def w48 : List W := [⟨14,0x1f,0xc6318c63,0x1c,0xc6318c7c,0x0,0x0,0x0⟩,⟨448,0xfffe0,0x0,0xfffe0,0xfffe0,0x1,0x0,0x1⟩,⟨458752,0x3ff00000,0x108421084,0x37b00000,0x137b21084,0x0,0x0,0x0⟩,⟨14680064,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0x0,0x0,0x0⟩,⟨2162754,0x1f003ff,0x210842108,0x17002f7,0x2117422f7,0x0,0x0,0x0⟩,⟨4325508,0x3e007c00,0x46318c631,0x1c003800,0x45d18ba31,0x0,0x0,0x0⟩,⟨8651016,0x7c00f8000,0x18c6318c6,0x6400c8000,0x64c6c98c6,0x0,0x0,0x0⟩]
abbrev f48 := fnN 15139278 8585666 6553612 m48 g48
abbrev r48 := rsN m48 g48 b48 6 w48
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c48 : checkNode 15139278 8585666 6553612 m48 g48 b48 6 l48 w48 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o48 : (r48).all (f48 6) = true := by decide +kernel
lemma s48 : SubRefute 15139278 6 := prove_submat c48 (ball_cons s14 ball_nil) o48
def l49 : List (ℕ × ℕ) := [(19923571,6)]
def g49 : ℕ := 0x20
def b49 : ℕ := 0x20
def m49 : ℕ := 0xffffffff
def w49 : List W := [⟨19,0xff,0x11111111,0xee,0x111111ee,0x0,0x0,0x0⟩,⟨608,0xf00,0x66666666,0x900,0x66666966,0x0,0x0,0x0⟩,⟨622592,0xfff000,0x0,0xfff000,0xfff000,0x1,0x0,0x1⟩,⟨19922944,0xff000000,0x88888888,0x77000000,0x77888888,0x0,0x0,0x0⟩,⟨1081377,0xf00f00f,0x22222222,0xd00d00d,0x2d22d22d,0x0,0x0,0x0⟩,⟨2162754,0xf0ff0,0x88888888,0x70770,0x88878778,0x0,0x0,0x0⟩,⟨17302032,0xf0f00000,0x55555555,0xa0a00000,0xa5a55555,0x0,0x0,0x0⟩]
abbrev f49 := fnN 20546163 18448451 2097712 m49 g49
abbrev r49 := rsN m49 g49 b49 6 w49
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c49 : checkNode 20546163 18448451 2097712 m49 g49 b49 6 l49 w49 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o49 : (r49).all (f49 6) = true := by decide +kernel
lemma s49 : SubRefute 20546163 6 := prove_submat c49 (ball_cons s6 ball_nil) o49
def l50 : List (ℕ × ℕ) := [(22020789,6)]
def g50 : ℕ := 0x20
def b50 : ℕ := 0x20
def m50 : ℕ := 0x7ffffffff
def w50 : List W := [⟨21,0x1f,0xc6318c63,0x1c,0xc6318c7c,0x0,0x0,0x0⟩,⟨672,0x3e0,0x318c6318c,0x260,0x318c6326c,0x0,0x0,0x0⟩,⟨688128,0x1fffc00,0x0,0x1fffc00,0x1fffc00,0x1,0x0,0x1⟩,⟨22020096,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0x0,0x0,0x0⟩,⟨1081377,0x3e007c1f,0x108421084,0x36006c1b,0x136426c9b,0x0,0x0,0x0⟩,⟨4325508,0xf83e0,0x46318c631,0x701c0,0x4631745d1,0x0,0x0,0x0⟩,⟨17302032,0x7c1f00000,0x294a5294a,0x541500000,0x55555294a,0x0,0x0,0x0⟩]
abbrev f50 := fnN 22708917 18514049 4194868 m50 g50
abbrev r50 := rsN m50 g50 b50 6 w50
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c50 : checkNode 22708917 18514049 4194868 m50 g50 b50 6 l50 w50 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o50 : (r50).all (f50 6) = true := by decide +kernel
lemma s50 : SubRefute 22708917 6 := prove_submat c50 (ball_cons s7 ball_nil) o50
def l51 : List (ℕ × ℕ) := [(23069398,6)]
def g51 : ℕ := 0x20
def b51 : ℕ := 0x20
def m51 : ℕ := 0x7ffffffff
def w51 : List W := [⟨22,0x1f,0xc6318c63,0x1c,0xc6318c7c,0x0,0x0,0x0⟩,⟨704,0x7fe0,0x108421084,0x6f60,0x108426f64,0x0,0x0,0x0⟩,⟨720896,0x3fff8000,0x0,0x3fff8000,0x3fff8000,0x1,0x0,0x1⟩,⟨23068672,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0x0,0x0,0x0⟩,⟨2162754,0xf83ff,0x210842108,0xb82f7,0x2108ba2f7,0x0,0x0,0x0⟩,⟨4325508,0x1f07c00,0x46318c631,0xe03800,0x462e8ba31,0x0,0x0,0x0⟩,⟨17302032,0x7fe000000,0x18c6318c6,0x672000000,0x6726318c6,0x0,0x0,0x0⟩]
abbrev f51 := fnN 23790294 17498306 6291988 m51 g51
abbrev r51 := rsN m51 g51 b51 6 w51
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c51 : checkNode 23790294 17498306 6291988 m51 g51 b51 6 l51 w51 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o51 : (r51).all (f51 6) = true := by decide +kernel
lemma s51 : SubRefute 23790294 6 := prove_submat c51 (ball_cons s8 ball_nil) o51
def l52 : List (ℕ × ℕ) := [(820025,6)]
def g52 : ℕ := 0x20
def b52 : ℕ := 0x20
def m52 : ℕ := 0x7ffffffff
def w52 : List W := [⟨25,0x1f,0xc6318c63,0x1c,0xc6318c7c,0x0,0x0,0x0⟩,⟨800,0x3e0,0x318c6318c,0x260,0x318c6326c,0x0,0x0,0x0⟩,⟨819200,0xffc00,0x421084210,0x7bc00,0x42107be10,0x0,0x0,0x0⟩,⟨26214400,0x7fff00000,0x0,0x7fff00000,0x7fff00000,0x1,0x0,0x1⟩,⟨1081377,0x1f07c1f,0x108421084,0x1b06c1b,0x109b26c9b,0x0,0x0,0x0⟩,⟨8651016,0x3e0003e0,0x46318c631,0x1c0001c0,0x45d18c5d1,0x0,0x0,0x0⟩,⟨17302032,0x7c00f8000,0x294a5294a,0x5400a8000,0x554aaa94a,0x0,0x0,0x0⟩]
abbrev f52 := fnN 27034425 26771713 262712 m52 g52
abbrev r52 := rsN m52 g52 b52 6 w52
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c52 : checkNode 27034425 26771713 262712 m52 g52 b52 6 l52 w52 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o52 : (r52).all (f52 6) = true := by decide +kernel
lemma s52 : SubRefute 27034425 6 := prove_submat c52 (ball_cons s1 ball_nil) o52
def l53 : List (ℕ × ℕ) := [(30278528,6)]
def g53 : ℕ := 0x20
def b53 : ℕ := 0x20
def m53 : ℕ := 0xfffffffff
def w53 : List W := [⟨28,0x0,0x1c71c71c7,0x0,0x1c71c71c7,0x1,0x0,0x1⟩,⟨896,0xfff,0x208208208,0xdf7,0x208208df7,0x0,0x0,0x0⟩,⟨917504,0xfff000,0x410410410,0xbef000,0x410bef410,0x0,0x0,0x0⟩,⟨29360128,0xfff000000,0x820820820,0x7df000000,0x7df820820,0x0,0x0,0x0⟩,⟨4325508,0x3f03f,0x861861861,0x1e01e,0x86185e85e,0x0,0x0,0x0⟩,⟨8651016,0x3f000fc0,0x492492492,0x2d000b40,0x4ad492b52,0x0,0x0,0x0⟩,⟨17302032,0xfc0fc0000,0x30c30c30c,0xcc0cc0000,0xcccccc30c,0x0,0x0,0x0⟩]
abbrev f53 := fnN 30278556 25821568 4456988 m53 g53
abbrev r53 := rsN m53 g53 b53 6 w53
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c53 : checkNode 30278556 25821568 4456988 m53 g53 b53 6 l53 w53 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o53 : (r53).all (f53 6) = true := by decide +kernel
lemma s53 : SubRefute 30278556 6 := prove_submat c53 (ball_cons s19 ball_nil) o53
def l54 : List (ℕ × ℕ) := [(15138830,6)]
def g54 : ℕ := 0x20
def b54 : ℕ := 0x20
def m54 : ℕ := 0x7ffffffff
def w54 : List W := [⟨14,0x1f,0xc6318c63,0x1c,0xc6318c7c,0x0,0x0,0x0⟩,⟨14336,0xfffe0,0x0,0xfffe0,0xfffe0,0x1,0x0,0x1⟩,⟨458752,0x3ff00000,0x108421084,0x37b00000,0x137b21084,0x0,0x0,0x0⟩,⟨14680064,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0x0,0x0,0x0⟩,⟨2164738,0x1f003ff,0x210842108,0x17002f7,0x2117422f7,0x0,0x0,0x0⟩,⟨4329476,0x3e007c00,0x46318c631,0x1c003800,0x45d18ba31,0x0,0x0,0x0⟩,⟨8658952,0x7c00f8000,0x18c6318c6,0x6400c8000,0x64c6c98c6,0x0,0x0,0x0⟩]
abbrev f54 := fnN 15153166 8599554 6553612 m54 g54
abbrev r54 := rsN m54 g54 b54 6 w54
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c54 : checkNode 15153166 8599554 6553612 m54 g54 b54 6 l54 w54 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o54 : (r54).all (f54 6) = true := by decide +kernel
lemma s54 : SubRefute 15153166 6 := prove_submat c54 (ball_cons s14 ball_nil) o54
def l55 : List (ℕ × ℕ) := [(23091222,6)]
def g55 : ℕ := 0x20
def b55 : ℕ := 0x20
def m55 : ℕ := 0x7ffffffff
def w55 : List W := [⟨22,0x1f,0xc6318c63,0x1c,0xc6318c7c,0x0,0x0,0x0⟩,⟨22528,0x7fe0,0x108421084,0x6f60,0x108426f64,0x0,0x0,0x0⟩,⟨720896,0x3fff8000,0x0,0x3fff8000,0x3fff8000,0x1,0x0,0x1⟩,⟨23068672,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0x0,0x0,0x0⟩,⟨2164738,0xf83ff,0x210842108,0xb82f7,0x2108ba2f7,0x0,0x0,0x0⟩,⟨4329476,0x1f07c00,0x46318c631,0xe03800,0x462e8ba31,0x0,0x0,0x0⟩,⟨17317904,0x7fe000000,0x18c6318c6,0x672000000,0x6726318c6,0x0,0x0,0x0⟩]
abbrev f55 := fnN 23812118 17504258 6307860 m55 g55
abbrev r55 := rsN m55 g55 b55 6 w55
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c55 : checkNode 23812118 17504258 6307860 m55 g55 b55 6 l55 w55 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o55 : (r55).all (f55 6) = true := by decide +kernel
lemma s55 : SubRefute 23812118 6 := prove_submat c55 (ball_cons s10 ball_nil) o55
def l56 : List (ℕ × ℕ) := [(27289626,6),(28114970,6),(28141568,6)]
def g56 : ℕ := 0x20820
def b56 : ℕ := 0x20820
def m56 : ℕ := 0x7ffffffff
def w56 : List W := [⟨26,0x1f,0xc6318c63,0x1c,0xc6318c7c,0x1000,0x0,0x1000⟩,⟨26624,0x7fe0,0x108421084,0x6f60,0x108426f64,0x40,0x0,0x40⟩,⟨851968,0x1ff8000,0x210842108,0x17b8000,0x2117ba108,0x1,0x0,0x1⟩,⟨27262976,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0x0,0x0,0x0⟩,⟨2164738,0xf83ff,0x421084210,0x781ef,0x42107c1ef,0x0,0x0,0x0⟩,⟨8658952,0x3e007c00,0x25294a529,0x2c005800,0x26c94d929,0x0,0x0,0x0⟩,⟨17317904,0x7c1f00000,0x18c6318c6,0x641900000,0x64d9318c6,0x0,0x0,0x0⟩]
abbrev f56 := fnN 28141594 25765890 2375704 m56 g56
abbrev r56 := rsN m56 g56 b56 6 w56
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c56 : checkNode 28141594 25765890 2375704 m56 g56 b56 6 l56 w56 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o56 : (r56).all (f56 6) = true := by decide +kernel
lemma s56 : SubRefute 28141594 6 := prove_submat c56 (ball_cons s11 (ball_cons s15 (ball_cons s20 ball_nil))) o56
def l57 : List (ℕ × ℕ) := [(30306304,6)]
def g57 : ℕ := 0x20
def b57 : ℕ := 0x20
def m57 : ℕ := 0xfffffffff
def w57 : List W := [⟨28,0x0,0x1c71c71c7,0x0,0x1c71c71c7,0x1,0x0,0x1⟩,⟨28672,0xfff,0x208208208,0xdf7,0x208208df7,0x0,0x0,0x0⟩,⟨917504,0xfff000,0x410410410,0xbef000,0x410bef410,0x0,0x0,0x0⟩,⟨29360128,0xfff000000,0x820820820,0x7df000000,0x7df820820,0x0,0x0,0x0⟩,⟨4329476,0x3f03f,0x861861861,0x1e01e,0x86185e85e,0x0,0x0,0x0⟩,⟨8658952,0x3f000fc0,0x492492492,0x2d000b40,0x4ad492b52,0x0,0x0,0x0⟩,⟨17317904,0xfc0fc0000,0x30c30c30c,0xcc0cc0000,0xcccccc30c,0x0,0x0,0x0⟩]
abbrev f57 := fnN 30306332 25833472 4472860 m57 g57
abbrev r57 := rsN m57 g57 b57 6 w57
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c57 : checkNode 30306332 25833472 4472860 m57 g57 b57 6 l57 w57 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o57 : (r57).all (f57 6) = true := by decide +kernel
lemma s57 : SubRefute 30306332 6 := prove_submat c57 (ball_cons s21 ball_nil) o57
def l58 : List (ℕ × ℕ) := [(22042272,6)]
def g58 : ℕ := 0x20
def b58 : ℕ := 0x20
def m58 : ℕ := 0xffffffff
def w58 : List W := [⟨672,0xf,0x33333333,0xc,0x3333333c,0x0,0x0,0x0⟩,⟨21504,0xff0,0x44444444,0xbb0,0x44444bb4,0x0,0x0,0x0⟩,⟨688128,0xfff000,0x0,0xfff000,0xfff000,0x1,0x0,0x1⟩,⟨22020096,0xff000000,0x88888888,0x77000000,0x77888888,0x0,0x0,0x0⟩,⟨1082400,0xf00f0f0,0x11111111,0xe00e0e0,0x1e11e1e1,0x0,0x0,0x0⟩,⟨4329600,0xf0f0f,0x88888888,0x70707,0x88878787,0x0,0x0,0x0⟩,⟨17318400,0xf0f00000,0x66666666,0x90900000,0x96966666,0x0,0x0,0x0⟩]
abbrev f58 := fnN 22730400 18519168 4211232 m58 g58
abbrev r58 := rsN m58 g58 b58 6 w58
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c58 : checkNode 22730400 18519168 4211232 m58 g58 b58 6 l58 w58 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o58 : (r58).all (f58 6) = true := by decide +kernel
lemma s58 : SubRefute 22730400 6 := prove_submat c58 (ball_cons s13 ball_nil) o58
def l59 : List (ℕ × ℕ) := [(845600,6)]
def g59 : ℕ := 0x20
def b59 : ℕ := 0x20
def m59 : ℕ := 0xffffffff
def w59 : List W := [⟨800,0xf,0x33333333,0xc,0x3333333c,0x0,0x0,0x0⟩,⟨25600,0xff0,0x44444444,0xbb0,0x44444bb4,0x0,0x0,0x0⟩,⟨819200,0xff000,0x88888888,0x77000,0x88877888,0x0,0x0,0x0⟩,⟨26214400,0xfff00000,0x0,0xfff00000,0xfff00000,0x1,0x0,0x1⟩,⟨1082400,0xf0f0f0,0x11111111,0xe0e0e0,0x11e1e1e1,0x0,0x0,0x0⟩,⟨8659200,0xf000f0f,0x88888888,0x7000707,0x87888787,0x0,0x0,0x0⟩,⟨17318400,0xf00f0000,0x66666666,0x90090000,0x96696666,0x0,0x0,0x0⟩]
abbrev f59 := fnN 27060000 26780928 279072 m59 g59
abbrev r59 := rsN m59 g59 b59 6 w59
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c59 : checkNode 27060000 26780928 279072 m59 g59 b59 6 l59 w59 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o59 : (r59).all (f59 6) = true := by decide +kernel
lemma s59 : SubRefute 27060000 6 := prove_submat c59 (ball_cons s2 ball_nil) o59
def l60 : List (ℕ × ℕ) := [(951229,7),(885627,7),(492015,7)]
def g60 : ℕ := 0x20820
def b60 : ℕ := 0x20820
def m60 : ℕ := 0x3fffffffffffff
def w60 : List W := [⟨31,0xfff,0x71c71c71c71c7,0xe38,0x71c71c71c7e38,0x0,0x0,0x0⟩,⟨992,0x3ffff000,0x18618618618618,0x279e7000,0x186186279e7618,0x0,0x0,0x0⟩,⟨1015808,0x3fffffc0000000,0x20820820820820,0x1f7df7c0000000,0x1f7df7e0820820,0x0,0x0,0x0⟩,⟨32801,0xfc000003f,0x8208208208208,0xdc0000037,0x8208dc8208237,0x0,0x0,0x0⟩,⟨65602,0x3f00003ffc0,0x0,0x3f00003ffc0,0x3f00003ffc0,0x1,0x0,0x1⟩,⟨131204,0xfc0000fc0000,0x1041041041041,0xf80000f80000,0x1f81041f81041,0x40,0x0,0x40⟩,⟨262408,0x3f000000,0x228a28a28a28a2,0x1d000000,0x228a289d8a28a2,0x0,0x0,0x0⟩,⟨524816,0x3f000000000000,0x14514514514514,0x2b000000000000,0x2b514514514514,0x1000,0x0,0x1000⟩]
abbrev f60 := fnN 1016831 754115 262716 m60 g60
abbrev r60 := rsN m60 g60 b60 7 w60
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c60 : checkNode 1016831 754115 262716 m60 g60 b60 7 l60 w60 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o60 : (r60).all (f60 7) = true := by decide +kernel
lemma s60 : SubRefute 1016831 7 := prove_submat c60 (ball_cons s24 (ball_cons s23 (ball_cons s22 ball_nil))) o60
def l61 : List (ℕ × ℕ) := [(845625,7),(885627,7),(913248,7)]
def g61 : ℕ := 0x20820
def b61 : ℕ := 0x20820
def m61 : ℕ := 0xfffffffffffffff
def w61 : List W := [⟨27,0xfff,0xc30c30c30c30c3,0xf3c,0xc30c30c30c3f3c,0x1000,0x0,0x1000⟩,⟨864,0xfff000,0x30c30c30c30c30c,0xcf3000,0x30c30c30ccf330c,0x0,0x0,0x0⟩,⟨27648,0x3ffff000000,0x410410410410410,0x2fbef000000,0x41042fbef410410,0x40,0x0,0x40⟩,⟨884736,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,0x0,0x0,0x0⟩,⟨33825,0xfc003f00003f,0x104104104104104,0xec003b00003b,0x104ec413b10413b,0x0,0x0,0x0⟩,⟨67650,0x3f000fc003ffc0,0x0,0x3f000fc003ffc0,0x3f000fc003ffc0,0x1,0x0,0x1⟩,⟨270600,0x3f000fc0000,0x861861861861861,0x1e000780000,0x86185e8617a1861,0x0,0x0,0x0⟩,⟨541200,0xfc0000000000000,0x69a69a69a69a69a,0x940000000000000,0x95a69a69a69a69a,0x0,0x0,0x0⟩]
abbrev f61 := fnN 913275 634179 279096 m61 g61
abbrev r61 := rsN m61 g61 b61 7 w61
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c61 : checkNode 913275 634179 279096 m61 g61 b61 7 l61 w61 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o61 : (r61).all (f61 7) = true := by decide +kernel
lemma s61 : SubRefute 913275 7 := prove_submat c61 (ball_cons s28 (ball_cons s23 (ball_cons s25 ball_nil))) o61
def l62 : List (ℕ × ℕ) := [(951229,7),(845625,7),(980896,7),(439725,7)]
def g62 : ℕ := 0x820820
def b62 : ℕ := 0x820820
def m62 : ℕ := 0x7fffffffffffffff
def w62 : List W := [⟨29,0x7f,0x70e1c3870e1c387,0x78,0x70e1c3870e1c3f8,0x1000,0x0,0x1000⟩,⟨928,0x1fff80,0x183060c183060c18,0x19f380,0x183060c18319f398,0x0,0x0,0x0⟩,⟨29696,0x3ffffe00000,0x2040810204081020,0x2fdfbe00000,0x204082fdfbe81020,0x1,0x0,0x1⟩,⟨950272,0x7ffffc0000000000,0x4081020408102040,0x3f7efc0000000000,0x3f7efe0408102040,0x0,0x0,0x0⟩,⟨33825,0x1fc000fe0007f,0x810204081020408,0x1dc000ee00077,0x811dc408ee20477,0x0,0x0,0x0⟩,⟨135300,0xfe0007f0003f80,0x102040810204081,0xfc0007e0003f00,0x1fc040fe0207f01,0x40,0x0,0x40⟩,⟨270600,0x3f8001fc000,0x42850a142850a142,0x1e8000f4000,0x428509ec284f6142,0x0,0x0,0x0⟩,⟨541200,0x7f00000000000000,0x3468d1a3468d1a34,0x4b00000000000000,0x4b68d1a3468d1a34,0x40000,0x0,0x40000⟩]
abbrev f62 := fnN 980925 701825 279100 m62 g62
abbrev r62 := rsN m62 g62 b62 7 w62
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c62 : checkNode 980925 701825 279100 m62 g62 b62 7 l62 w62 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o62 : (r62).all (f62 7) = true := by decide +kernel
lemma s62 : SubRefute 980925 7 := prove_submat c62 (ball_cons s24 (ball_cons s28 (ball_cons s26 (ball_cons s27 ball_nil)))) o62
def l63 : List (ℕ × ℕ) := [(31488030,7),(24140823,7),(28339227,7)]
def g63 : ℕ := 0x20820
def b63 : ℕ := 0x20820
def m63 : ℕ := 0x3fffffffffffff
def w63 : List W := [⟨31,0xfff,0x71c71c71c71c7,0xe38,0x71c71c71c7e38,0x0,0x0,0x0⟩,⟨31744,0xffffff000,0x8208208208208,0xdf7df7000,0x8208df7df7208,0x0,0x0,0x0⟩,⟨32505856,0x3ffff000000000,0x30c30c30c30c30,0xf3cf000000000,0xf3cfc30c30c30,0x0,0x0,0x0⟩,⟨1049601,0x3f00003f03f,0x0,0x3f00003f03f,0x3f00003f03f,0x1,0x0,0x1⟩,⟨2099202,0xfc0fc0,0x10410410410410,0xbc0bc0,0x10410410bd0bd0,0x0,0x0,0x0⟩,⟨4198404,0x3f000000,0x21861861861861,0x1e000000,0x2186185e861861,0x1000,0x0,0x1000⟩,⟨8396808,0xfc0fc0000000,0x2082082082082,0xf40f40000000,0x2f42f42082082,0x40,0x0,0x40⟩,⟨16793616,0x3f000000000000,0xc30c30c30c30c,0x33000000000000,0x3330c30c30c30c,0x0,0x0,0x0⟩]
abbrev f63 := fnN 32537631 26229763 6307868 m63 g63
abbrev r63 := rsN m63 g63 b63 7 w63
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c63 : checkNode 32537631 26229763 6307868 m63 g63 b63 7 l63 w63 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o63 : (r63).all (f63 7) = true := by decide +kernel
lemma s63 : SubRefute 32537631 7 := prove_submat c63 (ball_cons s36 (ball_cons s34 (ball_cons s35 ball_nil))) o63
def l64 : List (ℕ × ℕ) := [(28340064,7),(30439328,7),(24141536,7)]
def g64 : ℕ := 0x20820
def b64 : ℕ := 0x20820
def m64 : ℕ := 0x3ffffffffffff
def w64 : List W := [⟨992,0x7fff,0x6318c6318c63,0x739c,0x6318c631f39c,0x0,0x0,0x0⟩,⟨31744,0x7ffff8000,0x842108421084,0x6f7bd8000,0x8426f7bd9084,0x0,0x0,0x0⟩,⟨32505856,0x3fff800000000,0x318c6318c6318,0xe73800000000,0xe73e318c6318,0x0,0x0,0x0⟩,⟨1049632,0xf8000f8000,0x210842108421,0xf0000f0000,0x21f0421f0421,0x0,0x0,0x0⟩,⟨2099264,0x1f0001f,0x1084210842108,0x1700017,0x1084211742117,0x40,0x0,0x40⟩,⟨4198528,0x3e0003e0,0x2108421084210,0x1e0001e0,0x210841f0841f0,0x1,0x0,0x1⟩,⟨8397056,0x1f07c0007c00,0x0,0x1f07c0007c00,0x1f07c0007c00,0x1000,0x0,0x1000⟩,⟨16794112,0x3e00000000000,0xc6318c6318c6,0x3200000000000,0x326318c6318c6,0x0,0x0,0x0⟩]
abbrev f64 := fnN 32538592 26230208 6308384 m64 g64
abbrev r64 := rsN m64 g64 b64 7 w64
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c64 : checkNode 32538592 26230208 6308384 m64 g64 b64 7 l64 w64 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o64 : (r64).all (f64 7) = true := by decide +kernel
lemma s64 : SubRefute 32538592 7 := prove_submat c64 (ball_cons s38 (ball_cons s39 (ball_cons s37 ball_nil))) o64
def l65 : List (ℕ × ℕ) := [(15729135,7),(7347431,7),(13645229,7)]
def g65 : ℕ := 0x20820
def b65 : ℕ := 0x20820
def m65 : ℕ := 0x7fffffffffffff
def w65 : List W := [⟨15,0x3ff,0xc6318c6318c63,0x39c,0xc6318c6318f9c,0x0,0x0,0x0⟩,⟨480,0x1fffc00,0x10842108421084,0x1bdec00,0x10842109bdec84,0x0,0x0,0x0⟩,⟨15360,0x1ffffe000000,0x0,0x1ffffe000000,0x1ffffe000000,0x1,0x0,0x1⟩,⟨15728640,0x7fe00000000000,0x6318c6318c6318,0x1ce00000000000,0x1cf8c6318c6318,0x0,0x0,0x0⟩,⟨1049633,0x3e0003e00001f,0x10842108421084,0x360003600001b,0x1364213642109b,0x0,0x0,0x0⟩,⟨2099266,0x7c0007fe0,0x21084210842108,0x5c0005ee0,0x210845d0845ee8,0x1000,0x0,0x1000⟩,⟨4198532,0xf8000f8000,0x46318c6318c631,0x7000070000,0x46317463174631,0x0,0x0,0x0⟩,⟨8397064,0x7c1f0001f00000,0x8421084210842,0x741d0001d00000,0x745d1085d10842,0x40,0x0,0x40⟩]
abbrev f65 := fnN 15744495 9452995 6291500 m65 g65
abbrev r65 := rsN m65 g65 b65 7 w65
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c65 : checkNode 15744495 9452995 6291500 m65 g65 b65 7 l65 w65 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o65 : (r65).all (f65 7) = true := by decide +kernel
lemma s65 : SubRefute 15744495 7 := prove_submat c65 (ball_cons s29 (ball_cons s40 (ball_cons s41 ball_nil))) o65
def l66 : List (ℕ × ℕ) := [(24118007,8),(22042293,7),(24140823,7),(7347431,7),(24141536,7),(19943008,6),(22042272,6),(23091222,6)]
def g66 : ℕ := 0x820820820820
def b66 : ℕ := 0x8a28a1861860
def m66 : ℕ := 0x7fffffffffffffff
def w66 : List W := [⟨23,0x3fff,0x3060c183060c183,0x3e7c,0x3060c183060fe7c,0x1041000000,0x0,0x1041000000⟩,⟨736,0xfffc000,0xc183060c183060c,0xe7cc000,0xc183060ce7cc60c,0x40000001000,0x0,0x40000001000⟩,⟨23552,0x1fffff0000000,0x1020408102040810,0x1bf7ef0000000,0x1021bf7ef2040810,0x1,0x0,0x1⟩,⟨24117248,0x7ffe000000000000,0x60c183060c183060,0x1f3e000000000000,0x1f3f83060c183060,0x0,0x0,0x0⟩,⟨1049633,0xfe0007f000007f,0x408102040810204,0xf60007b000007b,0x4f61027b081027b,0x40000000000,0x0,0x40000000000⟩,⟨2099266,0x3f8001fff80,0x2040810204081020,0x2f80017ef80,0x204082fa0417efa0,0x1000000040,0x0,0x1000000040⟩,⟨4198532,0x1fc000fe00000,0x4183060c183060c1,0xf80007c00000,0x4182fa0c17d060c1,0x40000000,0x0,0x40000000⟩,⟨16794128,0x7f00000000000000,0x1a3468d1a3468d1a,0x6500000000000000,0x653468d1a3468d1a,0x40000,0x0,0x40000⟩]
abbrev f66 := fnN 24141559 17833155 6308404 m66 g66
abbrev r66 := rsN m66 g66 b66 8 w66
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c66 : checkNode 24141559 17833155 6308404 m66 g66 b66 8 l66 w66 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o66 : (r66).all (f66 8) = true := by decide +kernel
lemma s66 : SubRefute 24141559 8 := prove_submat c66 (ball_cons s30 (ball_cons s42 (ball_cons s34 (ball_cons s40 (ball_cons s37 (ball_cons s12 (ball_cons s13 (ball_cons s10 ball_nil)))))))) o66
def l67 : List (ℕ × ℕ) := [(28312443,7),(28339227,7),(28340064,7),(19923571,6),(27263834,6),(27289626,6),(19943008,6),(11534699,6)]
def g67 : ℕ := 0x820820820820
def b67 : ℕ := 0x8a28a28a1861
def m67 : ℕ := 0xfffffffffffffff
def w67 : List W := [⟨27,0xfff,0xc30c30c30c30c3,0xf3c,0xc30c30c30c3f3c,0x1000001000,0x0,0x1000001000⟩,⟨864,0xfff000,0x30c30c30c30c30c,0xcf3000,0x30c30c30ccf330c,0x40000040,0x0,0x40000040⟩,⟨27648,0x3ffff000000,0x410410410410410,0x2fbef000000,0x41042fbef410410,0x40001040001,0x0,0x40001040001⟩,⟨28311552,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,0x0,0x0,0x0⟩,⟨1049633,0xfc003f00003f,0x104104104104104,0xec003b00003b,0x104ec413b10413b,0x41000000,0x0,0x41000000⟩,⟨2099266,0xfc003ffc0,0x820820820820820,0x7c001f7c0,0x8208207e081f7e0,0x0,0x0,0x0⟩,⟨8397064,0x3f03f000fc0000,0x41041041041041,0x3e03e000f80000,0x7e07e041f81041,0x1000040000,0x0,0x1000040000⟩,⟨16794128,0xfc0000000000000,0x69a69a69a69a69a,0x940000000000000,0x95a69a69a69a69a,0x40000000000,0x0,0x40000000000⟩]
abbrev f67 := fnN 28340091 26225987 2114104 m67 g67
abbrev r67 := rsN m67 g67 b67 8 w67
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c67 : checkNode 28340091 26225987 2114104 m67 g67 b67 8 l67 w67 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o67_0 : ((r67).take 6).all (f67 8) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o67_1 : (((r67).drop 6).take 3).all (f67 8) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o67_2 : (((r67).drop 9).take 8).all (f67 8) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o67_3 : (((r67).drop 17).take 7).all (f67 8) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o67_4 : ((r67).drop 24).all (f67 8) = true := by decide +kernel
lemma o67 : (r67).all (f67 8) = true :=
  all_first r67 (f67 8) 6 o67_0 (all_next r67 (f67 8) 6 3 o67_1 (all_next r67 (f67 8) 9 8 o67_2 (all_next r67 (f67 8) 17 7 o67_3 o67_4)))
lemma s67 : SubRefute 28340091 8 := prove_submat c67 (ball_cons s31 (ball_cons s35 (ball_cons s38 (ball_cons s6 (ball_cons s9 (ball_cons s11 (ball_cons s12 (ball_cons s4 ball_nil)))))))) o67
def l68 : List (ℕ × ℕ) := [(30409661,7),(22042293,7),(30439328,7),(13645229,7)]
def g68 : ℕ := 0x820820
def b68 : ℕ := 0x820820
def m68 : ℕ := 0x7fffffffffffffff
def w68 : List W := [⟨29,0x7f,0x70e1c3870e1c387,0x78,0x70e1c3870e1c3f8,0x1000,0x0,0x1000⟩,⟨928,0x1fff80,0x183060c183060c18,0x19f380,0x183060c18319f398,0x0,0x0,0x0⟩,⟨29696,0x3ffffe00000,0x2040810204081020,0x2fdfbe00000,0x204082fdfbe81020,0x1,0x0,0x1⟩,⟨30408704,0x7ffffc0000000000,0x4081020408102040,0x3f7efc0000000000,0x3f7efe0408102040,0x0,0x0,0x0⟩,⟨1049633,0x1fc000fe0007f,0x810204081020408,0x1dc000ee00077,0x811dc408ee20477,0x0,0x0,0x0⟩,⟨4198532,0x7f0003f80,0x4183060c183060c1,0x3e0001f00,0x4183060be8305f41,0x0,0x0,0x0⟩,⟨8397064,0xfe03f8001fc000,0x204081020408102,0xfa03e8001f4000,0x2fa0be8205f4102,0x40,0x0,0x40⟩,⟨16794128,0x7f00000000000000,0x3468d1a3468d1a34,0x4b00000000000000,0x4b68d1a3468d1a34,0x40000,0x0,0x40000⟩]
abbrev f68 := fnN 30439357 26228097 4211260 m68 g68
abbrev r68 := rsN m68 g68 b68 7 w68
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c68 : checkNode 30439357 26228097 4211260 m68 g68 b68 7 l68 w68 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o68 : (r68).all (f68 7) = true := by decide +kernel
lemma s68 : SubRefute 30439357 7 := prove_submat c68 (ball_cons s32 (ball_cons s42 (ball_cons s39 (ball_cons s41 ball_nil)))) o68
def l69 : List (ℕ × ℕ) := [(32440350,7),(16220175,7),(29196315,7)]
def g69 : ℕ := 0x20820
def b69 : ℕ := 0x20820
def m69 : ℕ := 0x3fffffffffffff
def w69 : List W := [⟨31,0xfff,0x71c71c71c71c7,0xe38,0x71c71c71c7e38,0x0,0x0,0x0⟩,⟨1015808,0xffffff000,0x8208208208208,0xdf7df7000,0x8208df7df7208,0x0,0x0,0x0⟩,⟨32505856,0x3ffff000000000,0x30c30c30c30c30,0xf3cf000000000,0xf3cfc30c30c30,0x0,0x0,0x0⟩,⟨1081345,0x3f00003f03f,0x0,0x3f00003f03f,0x3f00003f03f,0x1,0x0,0x1⟩,⟨2162690,0xfc0fc0,0x10410410410410,0xbc0bc0,0x10410410bd0bd0,0x0,0x0,0x0⟩,⟨4325380,0x3f000000,0x21861861861861,0x1e000000,0x2186185e861861,0x1000,0x0,0x1000⟩,⟨8650760,0xfc0000000000,0xa28a28a28a28a,0xd40000000000,0xad4a28a28a28a,0x0,0x0,0x0⟩,⟨17301520,0x3f000fc0000000,0x4104104104104,0x3b000ec0000000,0x3b104ec4104104,0x40,0x0,0x40⟩]
abbrev f69 := fnN 33521695 26968067 6553628 m69 g69
abbrev r69 := rsN m69 g69 b69 7 w69
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c69 : checkNode 33521695 26968067 6553628 m69 g69 b69 7 l69 w69 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o69 : (r69).all (f69 7) = true := by decide +kernel
lemma s69 : SubRefute 33521695 7 := prove_submat c69 (ball_cons s45 (ball_cons s43 (ball_cons s44 ball_nil))) o69
def l70 : List (ℕ × ℕ) := [(15729135,7),(14057901,7),(16220175,7),(15139278,7),(492015,7),(7569639,7),(426413,6),(7340263,6),(13631917,6),(11534699,6),(11895136,6),(14057888,6),(15138830,6)]
def g70 : ℕ := 0x20820820820820820820
def b70 : ℕ := 0x228a28a28a2861861861
def m70 : ℕ := 0xfffffffffffffff
def w70 : List W := [⟨15,0xfff,0xc30c30c30c30c3,0xf3c,0xc30c30c30c3f3c,0x41000000000000000,0x0,0x41000000000000000⟩,⟨480,0x3ffff000,0x104104104104104,0x3befb000,0x10410413befb104,0x1000000000000001000,0x0,0x1000000000000001000⟩,⟨491520,0xffffc0000000,0x208208208208208,0xdf7dc0000000,0x208df7dc8208208,0x41040000000001,0x0,0x41040000000001⟩,⟨15728640,0xfff000000000000,0xc30c30c30c30c30,0x3cf000000000000,0x3cfc30c30c30c30,0x1001000000,0x0,0x1001000000⟩,⟨1081377,0x3f000fc000003f,0x104104104104104,0x3b000ec000003b,0x13b104ec410413b,0x1000000000000040000,0x0,0x1000000000000040000⟩,⟨2162754,0x3f00003ffc0,0x410410410410410,0x2f00002fbc0,0x41042f41042fbd0,0x40001001000000040,0x0,0x40001001000000040⟩,⟨4325508,0xfc0000fc0000,0x861861861861861,0x780000780000,0x8617a18617a1861,0x1040000000000000,0x0,0x1040000000000000⟩,⟨8651016,0xfc000003f000000,0x28a28a28a28a28a,0xd40000035000000,0xd4a28a2b528a28a,0x40040000000,0x0,0x40040000000⟩]
abbrev f70 := fnN 16220655 9667011 6553644 m70 g70
abbrev r70 := rsN m70 g70 b70 8 w70
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c70 : checkNode 16220655 9667011 6553644 m70 g70 b70 8 l70 w70 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o70_0 : ((r70).take 23).all (f70 8) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o70_1 : ((r70).drop 23).all (f70 8) = true := by decide +kernel
lemma o70 : (r70).all (f70 8) = true :=
  all_first r70 (f70 8) 23 o70_0 o70_1
lemma s70 : SubRefute 16220655 8 := prove_submat c70 (ball_cons s29 (ball_cons s47 (ball_cons s43 (ball_cons s48 (ball_cons s22 (ball_cons s46 (ball_cons s0 (ball_cons s3 (ball_cons s5 (ball_cons s4 (ball_cons s16 (ball_cons s17 (ball_cons s14 ball_nil))))))))))))) o70
def l71 : List (ℕ × ℕ) := [(24118007,8),(22708917,7),(23790294,7),(7569639,7),(20546163,7)]
def g71 : ℕ := 0x20820820
def b71 : ℕ := 0x21861860
def m71 : ℕ := 0xfffffffffffffff
def w71 : List W := [⟨23,0xfff,0xc30c30c30c30c3,0xf3c,0xc30c30c30c3f3c,0x0,0x0,0x0⟩,⟨736,0xfff000,0x30c30c30c30c30c,0xcf3000,0x30c30c30ccf330c,0x0,0x0,0x0⟩,⟨753664,0xffffff000000,0x0,0xffffff000000,0xffffff000000,0x1,0x0,0x1⟩,⟨24117248,0xfff000000000000,0xc30c30c30c30c30,0x3cf000000000000,0x3cfc30c30c30c30,0x0,0x0,0x0⟩,⟨1081377,0x3f00003f00003f,0x104104104104104,0x3b00003b00003b,0x13b10413b10413b,0x1000,0x0,0x1000⟩,⟨2162754,0xfc003ffc0,0x410410410410410,0xbc002fbc0,0x410410bd042fbd0,0x40,0x0,0x40⟩,⟨4325508,0x3f000fc0000,0x861861861861861,0x1e000780000,0x86185e8617a1861,0x1000000,0x0,0x1000000⟩,⟨17302032,0xfc0fc0000000000,0x28a28a28a28a28a,0xd40d40000000000,0xd4ad4a28a28a28a,0x40000,0x0,0x40000⟩]
abbrev f71 := fnN 24871671 18579651 6292020 m71 g71
abbrev r71 := rsN m71 g71 b71 8 w71
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c71 : checkNode 24871671 18579651 6292020 m71 g71 b71 8 l71 w71 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o71_0 : ((r71).take 4).all (f71 8) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o71_1 : ((r71).drop 4).all (f71 8) = true := by decide +kernel
lemma o71 : (r71).all (f71 8) = true :=
  all_first r71 (f71 8) 4 o71_0 o71_1
lemma s71 : SubRefute 24871671 8 := prove_submat c71 (ball_cons s30 (ball_cons s50 (ball_cons s51 (ball_cons s46 (ball_cons s49 ball_nil))))) o71
def l72 : List (ℕ × ℕ) := [(28312443,7),(885627,7),(27034425,7),(29196315,7),(20546163,7),(19923571,6),(27263834,6),(28114970,6),(11534699,6),(11895136,6),(28115776,6),(820025,6)]
def g72 : ℕ := 0x820820820820820820
def b72 : ℕ := 0x8a28a28a28a1861861
def m72 : ℕ := 0xfffffffffffffff
def w72 : List W := [⟨27,0xfff,0xc30c30c30c30c3,0xf3c,0xc30c30c30c3f3c,0x1040000000000000,0x0,0x1040000000000000⟩,⟨864,0xfff000,0x30c30c30c30c30c,0xcf3000,0x30c30c30ccf330c,0x40000040000,0x0,0x40000040000⟩,⟨884736,0x3ffff000000,0x410410410410410,0x2fbef000000,0x41042fbef410410,0x1001040000001,0x0,0x1001040000001⟩,⟨28311552,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,0x40000000000000040,0x0,0x40000000000000040⟩,⟨1081377,0xfc003f00003f,0x104104104104104,0xec003b00003b,0x104ec413b10413b,0x1000041000000000,0x0,0x1000041000000000⟩,⟨2162754,0xfc003ffc0,0x820820820820820,0x7c001f7c0,0x8208207e081f7e0,0x40000000000001000,0x0,0x40000000000001000⟩,⟨8651016,0x3f000000fc0000,0x451451451451451,0x2e000000b80000,0x46e451451b91451,0x41000000,0x0,0x41000000⟩,⟨17302032,0xfc003f000000000,0x28a28a28a28a28a,0xd40035000000000,0xd4a2b528a28a28a,0x41000000000000,0x0,0x41000000000000⟩]
abbrev f72 := fnN 29197179 26837315 2359864 m72 g72
abbrev r72 := rsN m72 g72 b72 8 w72
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c72 : checkNode 29197179 26837315 2359864 m72 g72 b72 8 l72 w72 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o72_0 : ((r72).take 23).all (f72 8) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o72_1 : ((r72).drop 23).all (f72 8) = true := by decide +kernel
lemma o72 : (r72).all (f72 8) = true :=
  all_first r72 (f72 8) 23 o72_0 o72_1
lemma s72 : SubRefute 29197179 8 := prove_submat c72 (ball_cons s31 (ball_cons s23 (ball_cons s52 (ball_cons s44 (ball_cons s49 (ball_cons s6 (ball_cons s9 (ball_cons s15 (ball_cons s4 (ball_cons s16 (ball_cons s18 (ball_cons s1 ball_nil)))))))))))) o72
def l73 : List (ℕ × ℕ) := [(951229,7),(30409661,7),(14057901,7),(22708917,7),(27034425,7),(30278556,7),(426413,6),(13631917,6),(14057888,6),(30278528,6),(820025,6),(22020789,6)]
def g73 : ℕ := 0x820820820820820820
def b73 : ℕ := 0x8a28a28a2861861861
def m73 : ℕ := 0x7fffffffffffffff
def w73 : List W := [⟨29,0x7f,0x70e1c3870e1c387,0x78,0x70e1c3870e1c3f8,0x41000000000000,0x0,0x41000000000000⟩,⟨928,0x1fff80,0x183060c183060c18,0x19f380,0x183060c18319f398,0x0,0x0,0x0⟩,⟨950272,0x3ffffe00000,0x2040810204081020,0x2fdfbe00000,0x204082fdfbe81020,0x40000040000000040,0x0,0x40000040000000040⟩,⟨30408704,0x7ffffc0000000000,0x4081020408102040,0x3f7efc0000000000,0x3f7efe0408102040,0x1000001000000001,0x0,0x1000001000000001⟩,⟨1081377,0x1fc000fe0007f,0x810204081020408,0x1dc000ee00077,0x811dc408ee20477,0x40000040000000,0x0,0x40000040000000⟩,⟨4325508,0x7f0003f80,0x4183060c183060c1,0x3e0001f00,0x4183060be8305f41,0x1000000001000000,0x0,0x1000000001000000⟩,⟨8651016,0xfe0000001fc000,0x2244891224489122,0xba000000174000,0x22ba891224575122,0x40000000000040000,0x0,0x40000000000040000⟩,⟨17302032,0x7f0003f800000000,0x142850a142850a14,0x6b00035800000000,0x6b28535942850a14,0x1041000001000,0x0,0x1041000001000⟩]
abbrev f73 := fnN 31359933 26902913 4457020 m73 g73
abbrev r73 := rsN m73 g73 b73 8 w73
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c73 : checkNode 31359933 26902913 4457020 m73 g73 b73 8 l73 w73 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o73_0 : ((r73).take 13).all (f73 8) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o73_1 : ((r73).drop 13).all (f73 8) = true := by decide +kernel
lemma o73 : (r73).all (f73 8) = true :=
  all_first r73 (f73 8) 13 o73_0 o73_1
lemma s73 : SubRefute 31359933 8 := prove_submat c73 (ball_cons s24 (ball_cons s32 (ball_cons s47 (ball_cons s50 (ball_cons s52 (ball_cons s53 (ball_cons s0 (ball_cons s5 (ball_cons s17 (ball_cons s19 (ball_cons s1 (ball_cons s7 ball_nil)))))))))))) o73
def l74 : List (ℕ × ℕ) := [(31458270,7),(32440350,7),(15139278,7),(23790294,7),(30278556,7),(27263834,6),(28114970,6),(28115776,6),(30278528,6),(23069398,6),(15138830,6)]
def g74 : ℕ := 0x20820820820820820
def b74 : ℕ := 0x228a28a28a1861861
def m74 : ℕ := 0x7fffffffffffffff
def w74 : List W := [⟨30,0x7f,0x70e1c3870e1c387,0x78,0x70e1c3870e1c3f8,0x1040000000000,0x0,0x1040000000000⟩,⟨960,0xfffff80,0x810204081020408,0xefdfb80,0x81020408efdfb88,0x1000001000000040,0x0,0x1000001000000040⟩,⟨983040,0x1fffff0000000,0x1020408102040810,0x1bf7ef0000000,0x1021bf7ef2040810,0x40000040000001,0x0,0x40000040000001⟩,⟨31457280,0x7ffe000000000000,0x60c183060c183060,0x1f3e000000000000,0x1f3f83060c183060,0x0,0x0,0x0⟩,⟨2162754,0x7f0003fff,0x2040810204081020,0x5f0002fdf,0x20408105f4082fdf,0x1000001000000,0x0,0x1000001000000⟩,⟨4325508,0x3f8001fc000,0x4183060c183060c1,0x1f0000f8000,0x418305f4182fa0c1,0x41040000000,0x0,0x41040000000⟩,⟨8651016,0xfe00000fe00000,0x1224489122448912,0xda00000da00000,0x12da48912da48912,0x40000000040000,0x0,0x40000000040000⟩,⟨17302032,0x7f01fc0000000000,0xc183060c183060c,0x7301cc0000000000,0x7319cc60c183060c,0x1000000000001000,0x0,0x1000000000001000⟩]
abbrev f74 := fnN 32441310 25887170 6554140 m74 g74
abbrev r74 := rsN m74 g74 b74 8 w74
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c74 : checkNode 32441310 25887170 6554140 m74 g74 b74 8 l74 w74 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o74_0 : ((r74).take 13).all (f74 8) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o74_1 : ((r74).drop 13).all (f74 8) = true := by decide +kernel
lemma o74 : (r74).all (f74 8) = true :=
  all_first r74 (f74 8) 13 o74_0 o74_1
lemma s74 : SubRefute 32441310 8 := prove_submat c74 (ball_cons s33 (ball_cons s45 (ball_cons s48 (ball_cons s51 (ball_cons s53 (ball_cons s9 (ball_cons s15 (ball_cons s18 (ball_cons s19 (ball_cons s8 (ball_cons s14 ball_nil))))))))))) o74
def l75 : List (ℕ × ℕ) := [(16220175,7),(15153166,7)]
def g75 : ℕ := 0x820
def b75 : ℕ := 0x820
def m75 : ℕ := 0x7fffffffffffff
def w75 : List W := [⟨15,0x3ff,0xc6318c6318c63,0x39c,0xc6318c6318f9c,0x0,0x0,0x0⟩,⟨15360,0x3ffffc00,0x0,0x3ffffc00,0x3ffffc00,0x1,0x0,0x1⟩,⟨491520,0x1fffc0000000,0x10842108421084,0x1bdec0000000,0x109bdec8421084,0x0,0x0,0x0⟩,⟨15728640,0x7fe00000000000,0x6318c6318c6318,0x1ce00000000000,0x1cf8c6318c6318,0x0,0x0,0x0⟩,⟨1082369,0x3e007c0007c1f,0x0,0x3e007c0007c1f,0x3e007c0007c1f,0x40,0x0,0x40⟩,⟨2164738,0xf8000f83e0,0x21084210842108,0xb8000b82e0,0x2108ba108ba2e8,0x0,0x0,0x0⟩,⟨4329476,0x1f0001f00000,0x46318c6318c631,0xe0000e00000,0x462e8c62e8c631,0x0,0x0,0x0⟩,⟨8658952,0x7c00003e000000,0x18c6318c6318c6,0x64000032000000,0x64c631b26318c6,0x0,0x0,0x0⟩]
abbrev f75 := fnN 16235535 9681923 6553612 m75 g75
abbrev r75 := rsN m75 g75 b75 7 w75
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c75 : checkNode 16235535 9681923 6553612 m75 g75 b75 7 l75 w75 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o75 : (r75).all (f75 7) = true := by decide +kernel
lemma s75 : SubRefute 16235535 7 := prove_submat c75 (ball_cons s43 (ball_cons s54 ball_nil)) o75
def l76 : List (ℕ × ℕ) := [(24140823,7),(23812118,7)]
def g76 : ℕ := 0x820
def b76 : ℕ := 0x820
def m76 : ℕ := 0x7fffffffffffff
def w76 : List W := [⟨23,0x3ff,0xc6318c6318c63,0x39c,0xc6318c6318f9c,0x0,0x0,0x0⟩,⟨23552,0x1fffc00,0x10842108421084,0x1bdec00,0x10842109bdec84,0x0,0x0,0x0⟩,⟨753664,0x1ffffe000000,0x0,0x1ffffe000000,0x1ffffe000000,0x1,0x0,0x1⟩,⟨24117248,0x7fe00000000000,0x6318c6318c6318,0x1ce00000000000,0x1cf8c6318c6318,0x0,0x0,0x0⟩,⟨1082369,0x3e0003e007c1f,0x0,0x3e0003e007c1f,0x3e0003e007c1f,0x40,0x0,0x40⟩,⟨2164738,0x7c00f83e0,0x21084210842108,0x5c00b82e0,0x210845d08ba2e8,0x0,0x0,0x0⟩,⟨4329476,0xf801f00000,0x46318c6318c631,0x7000e00000,0x46317462e8c631,0x0,0x0,0x0⟩,⟨17317904,0x7c1f0000000000,0x18c6318c6318c6,0x64190000000000,0x64d9318c6318c6,0x0,0x0,0x0⟩]
abbrev f76 := fnN 24894487 18586627 6307860 m76 g76
abbrev r76 := rsN m76 g76 b76 7 w76
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c76 : checkNode 24894487 18586627 6307860 m76 g76 b76 7 l76 w76 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o76 : (r76).all (f76 7) = true := by decide +kernel
lemma s76 : SubRefute 24894487 7 := prove_submat c76 (ball_cons s34 (ball_cons s55 ball_nil)) o76
def l77 : List (ℕ × ℕ) := [(28141594,7),(28339227,7),(29196315,7)]
def g77 : ℕ := 0x20820
def b77 : ℕ := 0x20820
def m77 : ℕ := 0x7fffffffffffff
def w77 : List W := [⟨27,0x3ff,0xc6318c6318c63,0x39c,0xc6318c6318f9c,0x0,0x0,0x0⟩,⟨27648,0x1fffc00,0x10842108421084,0x1bdec00,0x10842109bdec84,0x1000,0x0,0x1000⟩,⟨884736,0xfffe000000,0x21084210842108,0xbdee000000,0x2108bdee842108,0x40,0x0,0x40⟩,⟨28311552,0x7fff0000000000,0x42108421084210,0x3def0000000000,0x3def8421084210,0x0,0x0,0x0⟩,⟨1082369,0x1f003e007c1f,0x0,0x1f003e007c1f,0x1f003e007c1f,0x1,0x0,0x1⟩,⟨2164738,0x7c00f83e0,0x42108421084210,0x3c00781e0,0x421083e107c1f0,0x0,0x0,0x0⟩,⟨8658952,0x3e00001f00000,0x25294a5294a529,0x2c00001600000,0x26c94a5364a529,0x0,0x0,0x0⟩,⟨17317904,0x7c00f800000000,0x18c6318c6318c6,0x6400c800000000,0x64c6c98c6318c6,0x0,0x0,0x0⟩]
abbrev f77 := fnN 29223963 26848259 2375704 m77 g77
abbrev r77 := rsN m77 g77 b77 7 w77
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c77 : checkNode 29223963 26848259 2375704 m77 g77 b77 7 l77 w77 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o77 : (r77).all (f77 7) = true := by decide +kernel
lemma s77 : SubRefute 29223963 7 := prove_submat c77 (ball_cons s56 (ball_cons s35 (ball_cons s44 ball_nil))) o77
def l78 : List (ℕ × ℕ) := [(30306332,7),(30306304,6)]
def g78 : ℕ := 0x820
def b78 : ℕ := 0x860
def m78 : ℕ := 0xfffffffffffffff
def w78 : List W := [⟨29,0x3f,0x1c71c71c71c71c7,0x38,0x1c71c71c71c71f8,0x40,0x0,0x40⟩,⟨29696,0xffffc0,0x208208208208208,0xdf7dc0,0x208208208df7dc8,0x0,0x0,0x0⟩,⟨950272,0x3ffff000000,0x410410410410410,0x2fbef000000,0x41042fbef410410,0x0,0x0,0x0⟩,⟨30408704,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,0x0,0x0,0x0⟩,⟨1082369,0xfc003f000fff,0x0,0xfc003f000fff,0xfc003f000fff,0x41,0x0,0x41⟩,⟨4329476,0xfc003f000,0x861861861861861,0x78001e000,0x8618617a185e861,0x0,0x0,0x0⟩,⟨8658952,0x3f000000fc0000,0x492492492492492,0x2d000000b40000,0x4ad492492b52492,0x0,0x0,0x0⟩,⟨17317904,0xfc003f000000000,0x30c30c30c30c30c,0xcc0033000000000,0xccc33330c30c30c,0x0,0x0,0x0⟩]
abbrev f78 := fnN 31388701 26915841 4472860 m78 g78
abbrev r78 := rsN m78 g78 b78 7 w78
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c78 : checkNode 31388701 26915841 4472860 m78 g78 b78 7 l78 w78 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o78 : (r78).all (f78 7) = true := by decide +kernel
lemma s78 : SubRefute 31388701 7 := prove_submat c78 (ball_cons s57 (ball_cons s21 ball_nil)) o78
def l79 : List (ℕ × ℕ) := [(31488030,7),(32440350,7),(15153166,7),(23812118,7),(30306332,7),(27289626,6),(28114970,6),(28141568,6),(30306304,6),(23091222,6),(15138830,6)]
def g79 : ℕ := 0x20820820820820820
def b79 : ℕ := 0x228a28a28a1861861
def m79 : ℕ := 0x7fffffffffffffff
def w79 : List W := [⟨30,0x7f,0x70e1c3870e1c387,0x78,0x70e1c3870e1c3f8,0x1040000000000,0x0,0x1040000000000⟩,⟨30720,0xfffff80,0x810204081020408,0xefdfb80,0x81020408efdfb88,0x1000001000000040,0x0,0x1000001000000040⟩,⟨983040,0x1fffff0000000,0x1020408102040810,0x1bf7ef0000000,0x1021bf7ef2040810,0x40000040000001,0x0,0x40000040000001⟩,⟨31457280,0x7ffe000000000000,0x60c183060c183060,0x1f3e000000000000,0x1f3f83060c183060,0x0,0x0,0x0⟩,⟨2164738,0x7f0003fff,0x2040810204081020,0x5f0002fdf,0x20408105f4082fdf,0x1000001000000,0x0,0x1000001000000⟩,⟨4329476,0x3f8001fc000,0x4183060c183060c1,0x1f0000f8000,0x418305f4182fa0c1,0x41040000000,0x0,0x41040000000⟩,⟨8658952,0xfe00000fe00000,0x1224489122448912,0xda00000da00000,0x12da48912da48912,0x40000000040000,0x0,0x40000000040000⟩,⟨17317904,0x7f01fc0000000000,0xc183060c183060c,0x7301cc0000000000,0x7319cc60c183060c,0x1000000000001000,0x0,0x1000000000001000⟩]
abbrev f79 := fnN 32471070 25901058 6570012 m79 g79
abbrev r79 := rsN m79 g79 b79 8 w79
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c79 : checkNode 32471070 25901058 6570012 m79 g79 b79 8 l79 w79 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o79_0 : ((r79).take 13).all (f79 8) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o79_1 : ((r79).drop 13).all (f79 8) = true := by decide +kernel
lemma o79 : (r79).all (f79 8) = true :=
  all_first r79 (f79 8) 13 o79_0 o79_1
lemma s79 : SubRefute 32471070 8 := prove_submat c79 (ball_cons s36 (ball_cons s45 (ball_cons s54 (ball_cons s55 (ball_cons s57 (ball_cons s11 (ball_cons s15 (ball_cons s20 (ball_cons s21 (ball_cons s10 (ball_cons s14 ball_nil))))))))))) o79
def l80 : List (ℕ × ℕ) := [(980896,7),(30439328,7),(22730400,7),(27060000,7),(14057888,6),(30278528,6),(30306304,6)]
def g80 : ℕ := 0x20820820820
def b80 : ℕ := 0x21861820820
def m80 : ℕ := 0x7fffffffffffff
def w80 : List W := [⟨928,0x3ff,0xc6318c6318c63,0x39c,0xc6318c6318f9c,0x1000000000,0x0,0x1000000000⟩,⟨29696,0x1fffc00,0x10842108421084,0x1bdec00,0x10842109bdec84,0x41000000,0x0,0x41000000⟩,⟨950272,0xfffe000000,0x21084210842108,0xbdee000000,0x2108bdee842108,0x40,0x0,0x40⟩,⟨30408704,0x7fff0000000000,0x42108421084210,0x3def0000000000,0x3def8421084210,0x1,0x0,0x1⟩,⟨1082400,0x1f003e007c00,0x4210842108421,0x1e003c007800,0x43e087c10f821,0x1040000000,0x0,0x1040000000⟩,⟨4329600,0x7c00f801f,0x42108421084210,0x3c007800f,0x421083e107c20f,0x40000,0x0,0x40000⟩,⟨8659200,0x3e00001f003e0,0x21084210842108,0x2e000017002e0,0x22e842117422e8,0x1000,0x0,0x1000⟩,⟨17318400,0x7c00f800000000,0x18c6318c6318c6,0x6400c800000000,0x64c6c98c6318c6,0x1000000,0x0,0x1000000⟩]
abbrev f80 := fnN 31389600 26916224 4473376 m80 g80
abbrev r80 := rsN m80 g80 b80 7 w80
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c80 : checkNode 31389600 26916224 4473376 m80 g80 b80 7 l80 w80 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o80 : (r80).all (f80 7) = true := by decide +kernel
lemma s80 : SubRefute 31389600 7 := prove_submat c80 (ball_cons s26 (ball_cons s39 (ball_cons s58 (ball_cons s59 (ball_cons s17 (ball_cons s19 (ball_cons s21 ball_nil))))))) o80
def l81 : List (ℕ × ℕ) := [(14057901,7),(439725,7),(13645229,7)]
def g81 : ℕ := 0x20820
def b81 : ℕ := 0x20820
def m81 : ℕ := 0x3ffffffffffff
def w81 : List W := [⟨13,0x1f,0x6318c6318c63,0x1c,0x6318c6318c7c,0x0,0x0,0x0⟩,⟨416,0x7fe0,0x842108421084,0x6f60,0x842108426f64,0x0,0x0,0x0⟩,⟨13312,0x3fff8000,0x0,0x3fff8000,0x3fff8000,0x1,0x0,0x1⟩,⟨425984,0xffc0000000,0x1084210842108,0xbdc0000000,0x108bdd0842108,0x1000,0x0,0x1000⟩,⟨13631488,0x3ff0000000000,0x2108421084210,0x1ef0000000000,0x1ef8421084210,0x40,0x0,0x40⟩,⟨1082401,0x1f07c00f801f,0x842108421084,0x1b06c00d801b,0x9b26c84d909b,0x0,0x0,0x0⟩,⟨4329604,0xf801f003e0,0x2318c6318c631,0x7000e001c0,0x2317462e8c5d1,0x0,0x0,0x0⟩,⟨8659208,0x3e0003e007c00,0x14a5294a5294a,0x2a0002a005400,0x2aa52aaa5554a,0x0,0x0,0x0⟩]
abbrev f81 := fnN 14071213 9614721 4456492 m81 g81
abbrev r81 := rsN m81 g81 b81 7 w81
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c81 : checkNode 14071213 9614721 4456492 m81 g81 b81 7 l81 w81 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o81 : (r81).all (f81 7) = true := by decide +kernel
lemma s81 : SubRefute 14071213 7 := prove_submat c81 (ball_cons s47 (ball_cons s27 (ball_cons s41 ball_nil))) o81
def l82 : List (ℕ × ℕ) := [(845625,7),(27034425,7),(27060000,7)]
def g82 : ℕ := 0x20820
def b82 : ℕ := 0x20820
def m82 : ℕ := 0x3fffffffffffff
def w82 : List W := [⟨25,0x3f,0x30c30c30c30c3,0x3c,0x30c30c30c30fc,0x1000,0x0,0x1000⟩,⟨800,0xfc0,0xc30c30c30c30c,0xcc0,0xc30c30c30cccc,0x0,0x0,0x0⟩,⟨25600,0xfff000,0x10410410410410,0xbef000,0x10410410bef410,0x40,0x0,0x40⟩,⟨819200,0xfff000000,0x20820820820820,0x7df000000,0x208207df820820,0x0,0x0,0x0⟩,⟨26214400,0x3ffff000000000,0x0,0x3ffff000000000,0x3ffff000000000,0x1,0x0,0x1⟩,⟨1082401,0x3f03f03f03f,0x4104104104104,0x3b03b03b03b,0x413b13b13b13b,0x0,0x0,0x0⟩,⟨8659208,0xfc0000fc0fc0,0x21861861861861,0x780000780780,0x217a18617a17a1,0x0,0x0,0x0⟩,⟨17318416,0x3f000fc0000000,0x1a69a69a69a69a,0x25000940000000,0x2569a95a69a69a,0x0,0x0,0x0⟩]
abbrev f82 := fnN 27060025 26780929 279096 m82 g82
abbrev r82 := rsN m82 g82 b82 7 w82
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c82 : checkNode 27060025 26780929 279096 m82 g82 b82 7 l82 w82 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o82 : (r82).all (f82 7) = true := by decide +kernel
lemma s82 : SubRefute 27060025 7 := prove_submat c82 (ball_cons s28 (ball_cons s52 (ball_cons s59 ball_nil))) o82
def l83 : List (ℕ × ℕ) := [(24141559,9),(28340091,9)]
def g83 : ℕ := 0x820
def b83 : ℕ := 0x820
def m83 : ℕ := 0xffffffffffffffffffffffff
def w83 : List W := [⟨31,0xffff,0x70707070707070707070707,0xf8f8,0x7070707070707070707f8f8,0x0,0x0,0x0⟩,⟨992,0xffffff0000,0x181818181818181818181818,0xe7e7e70000,0x18181818181818e7e7e71818,0x0,0x0,0x0⟩,⟨31744,0xffffffff0000000000,0x202020202020202020202020,0xdfdfdfdf0000000000,0x202020dfdfdfdf2020202020,0x0,0x0,0x0⟩,⟨32505856,0xffffff000000000000000000,0xc0c0c0c0c0c0c0c0c0c0c0c0,0x3f3f3f000000000000000000,0x3f3f3fc0c0c0c0c0c0c0c0c0,0x0,0x0,0x0⟩,⟨1049633,0xff000000ff00000000ff,0x80808080808080808080808,0xf7000000f700000000f7,0x808f7080808f708080808f7,0x0,0x0,0x0⟩,⟨2099266,0xff000000ffff00,0x404040404040404040404040,0xbf000000bfbf00,0x4040404040bf404040bfbf40,0x0,0x0,0x0⟩,⟨4198532,0xff000000ff000000,0x818181818181818181818181,0x7e0000007e000000,0x818181817e8181817e818181,0x40,0x0,0x40⟩,⟨8397064,0xff00ff000000ff00000000,0x20202020202020202020202,0xfd00fd000000fd00000000,0x2fd02fd020202fd02020202,0x1,0x0,0x1⟩,⟨16794128,0xff0000000000000000000000,0x343434343434343434343434,0xcb0000000000000000000000,0xcb3434343434343434343434,0x0,0x0,0x0⟩]
abbrev f83 := fnN 32538623 26230211 6308412 m83 g83
abbrev r83 := rsN m83 g83 b83 9 w83
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c83 : checkNode 32538623 26230211 6308412 m83 g83 b83 9 l83 w83 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o83 : (r83).all (f83 9) = true := by decide +kernel
lemma s83 : SubRefute 32538623 9 := prove_submat c83 (ball_cons s66 (ball_cons s67 ball_nil)) o83
def l84 : List (ℕ × ℕ) := [(24871671,9),(16220655,9),(29197179,9),(31359933,9),(32441310,9),(24118007,8),(33521695,8),(1016831,8),(30409661,7),(32440350,7),(31458270,7),(28312443,7),(15729135,7),(951229,7),(885627,7),(16220175,7),(492015,7),(29196315,7),(426413,6),(27263834,6),(13631917,6),(11895136,6),(14057888,6),(28115776,6),(30278528,6),(11534699,6),(15138830,6),(820025,6)]
def g84 : ℕ := 0x820820820820820820820820820820820820820820
def b84 : ℕ := 0x9249249249249248e38e38e38e38e38a28a1861861
def m84 : ℕ := 0xffffffffffffffffffffffff
def w84 : List W := [⟨31,0xffff,0x70707070707070707070707,0xf8f8,0x7070707070707070707f8f8,0x1041040000000000000000000000000000000,0x0,0x1041040000000000000000000000000000000⟩,⟨992,0xffffff0000,0x181818181818181818181818,0xe7e7e70000,0x18181818181818e7e7e71818,0x1000000000000040040000000040001000000000,0x0,0x1000000000000040040000000040001000000000⟩,⟨1015808,0xffffffff0000000000,0x202020202020202020202020,0xdfdfdfdf0000000000,0x202020dfdfdfdf2020202020,0x40000001040000000001041001000040000000,0x0,0x40000001040000000001041001000040000000⟩,⟨32505856,0xffffff000000000000000000,0xc0c0c0c0c0c0c0c0c0c0c0c0,0x3f3f3f000000000000000000,0x3f3f3fc0c0c0c0c0c0c0c0c0,0x40000000000001001001040000000040000000000,0x0,0x40000000000001001001040000000040000000000⟩,⟨1081377,0xff000000ff00000000ff,0x80808080808080808080808,0xf7000000f700000000f7,0x808f7080808f708080808f7,0x1001040000040000000000001040000001000000,0x0,0x1001040000040000000000001040000001000000⟩,⟨2162754,0xff000000ffff00,0x404040404040404040404040,0xbf000000bfbf00,0x4040404040bf404040bfbf40,0x40001001001001000000040000001000000040000,0x0,0x40001001001001000000040000001000000040000⟩,⟨4325508,0xff000000ff000000,0x818181818181818181818181,0x7e0000007e000000,0x818181817e8181817e818181,0x40040040040040040001000040000000000001000,0x0,0x40040040040040040001000040000000000001000⟩,⟨8651016,0xff0000000000ff00000000,0x222222222222222222222222,0xdd0000000000dd00000000,0x22dd2222222222dd22222222,0x40000001,0x0,0x40000001⟩,⟨17302032,0xff0000ff0000000000000000,0x141414141414141414141414,0xeb0000eb0000000000000000,0xeb1414eb1414141414141414,0x1040001041001001040001000000000000000040,0x0,0x1040001041001001040001000000000000000040⟩]
abbrev f84 := fnN 33522687 26968515 6554172 m84 g84
abbrev r84 := rsN m84 g84 b84 10 w84
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c84 : checkNode 33522687 26968515 6554172 m84 g84 b84 10 l84 w84 = true := by decide +kernel
def o84k0 : List St := ((r84).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s0_0 : ((o84k0).take 9).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s0_1 : ((o84k0).drop 9).all (f84 9) = true := by decide +kernel
lemma o84s0 : (o84k0).all (f84 9) = true :=
  all_first o84k0 (f84 9) 9 o84s0_0 o84s0_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_0 : ((r84).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 ((r84).take 1) (by decide +kernel) o84s0
def o84k1 : List St := (((r84).drop 1).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s1_0 : ((o84k1).take 7).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s1_1 : (((o84k1).drop 7).take 5).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s1_2 : ((o84k1).drop 12).all (f84 9) = true := by decide +kernel
lemma o84s1 : (o84k1).all (f84 9) = true :=
  all_first o84k1 (f84 9) 7 o84s1_0 (all_next o84k1 (f84 9) 7 5 o84s1_1 o84s1_2)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_1 : (((r84).drop 1).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 1).take 1) (by decide +kernel) o84s1
def o84k2 : List St := (((r84).drop 2).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s2_0 : ((o84k2).take 5).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s2_1 : (((o84k2).drop 5).take 2).all (f84 9) = true := by decide +kernel
def o84s2k2 : List St := (((o84k2).drop 7).take 1).flatMap (kidsL 33522687 m84 g84 8)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s2s2_0 : ((o84s2k2).take 11).all (f84 8) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s2s2_1 : ((o84s2k2).drop 11).all (f84 8) = true := by decide +kernel
lemma o84s2s2 : (o84s2k2).all (f84 8) = true :=
  all_first o84s2k2 (f84 8) 11 o84s2s2_0 o84s2s2_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s2_2 : (((o84k2).drop 7).take 1).all (f84 9) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 6 (((o84k2).drop 7).take 1) (by decide +kernel) o84s2s2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s2_3 : (((o84k2).drop 8).take 2).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s2_4 : ((o84k2).drop 10).all (f84 9) = true := by decide +kernel
lemma o84s2 : (o84k2).all (f84 9) = true :=
  all_first o84k2 (f84 9) 5 o84s2_0 (all_next o84k2 (f84 9) 5 2 o84s2_1 (all_next o84k2 (f84 9) 7 1 o84s2_2 (all_next o84k2 (f84 9) 8 2 o84s2_3 o84s2_4)))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_2 : (((r84).drop 2).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 2).take 1) (by decide +kernel) o84s2
def o84k3 : List St := (((r84).drop 3).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s3_0 : ((o84k3).take 7).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s3_1 : ((o84k3).drop 7).all (f84 9) = true := by decide +kernel
lemma o84s3 : (o84k3).all (f84 9) = true :=
  all_first o84k3 (f84 9) 7 o84s3_0 o84s3_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_3 : (((r84).drop 3).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 3).take 1) (by decide +kernel) o84s3
def o84k4 : List St := (((r84).drop 4).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s4_0 : ((o84k4).take 12).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s4_1 : (((o84k4).drop 12).take 3).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s4_2 : (((o84k4).drop 15).take 2).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s4_3 : ((o84k4).drop 17).all (f84 9) = true := by decide +kernel
lemma o84s4 : (o84k4).all (f84 9) = true :=
  all_first o84k4 (f84 9) 12 o84s4_0 (all_next o84k4 (f84 9) 12 3 o84s4_1 (all_next o84k4 (f84 9) 15 2 o84s4_2 o84s4_3))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_4 : (((r84).drop 4).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 4).take 1) (by decide +kernel) o84s4
def o84k5 : List St := (((r84).drop 5).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s5_0 : ((o84k5).take 15).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s5_1 : ((o84k5).drop 15).all (f84 9) = true := by decide +kernel
lemma o84s5 : (o84k5).all (f84 9) = true :=
  all_first o84k5 (f84 9) 15 o84s5_0 o84s5_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_5 : (((r84).drop 5).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 5).take 1) (by decide +kernel) o84s5
def o84k6 : List St := (((r84).drop 6).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s6_0 : ((o84k6).take 4).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s6_1 : (((o84k6).drop 4).take 7).all (f84 9) = true := by decide +kernel
def o84s6k2 : List St := (((o84k6).drop 11).take 1).flatMap (kidsL 33522687 m84 g84 8)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s6s2_0 : ((o84s6k2).take 13).all (f84 8) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s6s2_1 : ((o84s6k2).drop 13).all (f84 8) = true := by decide +kernel
lemma o84s6s2 : (o84s6k2).all (f84 8) = true :=
  all_first o84s6k2 (f84 8) 13 o84s6s2_0 o84s6s2_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s6_2 : (((o84k6).drop 11).take 1).all (f84 9) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 6 (((o84k6).drop 11).take 1) (by decide +kernel) o84s6s2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s6_3 : (((o84k6).drop 12).take 1).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s6_4 : (((o84k6).drop 13).take 1).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s6_5 : ((o84k6).drop 14).all (f84 9) = true := by decide +kernel
lemma o84s6 : (o84k6).all (f84 9) = true :=
  all_first o84k6 (f84 9) 4 o84s6_0 (all_next o84k6 (f84 9) 4 7 o84s6_1 (all_next o84k6 (f84 9) 11 1 o84s6_2 (all_next o84k6 (f84 9) 12 1 o84s6_3 (all_next o84k6 (f84 9) 13 1 o84s6_4 o84s6_5))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_6 : (((r84).drop 6).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 6).take 1) (by decide +kernel) o84s6
def o84k7 : List St := (((r84).drop 7).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s7_0 : ((o84k7).take 12).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s7_1 : ((o84k7).drop 12).all (f84 9) = true := by decide +kernel
lemma o84s7 : (o84k7).all (f84 9) = true :=
  all_first o84k7 (f84 9) 12 o84s7_0 o84s7_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_7 : (((r84).drop 7).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 7).take 1) (by decide +kernel) o84s7
def o84k8 : List St := (((r84).drop 8).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s8_0 : ((o84k8).take 6).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s8_1 : (((o84k8).drop 6).take 2).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s8_2 : ((o84k8).drop 8).all (f84 9) = true := by decide +kernel
lemma o84s8 : (o84k8).all (f84 9) = true :=
  all_first o84k8 (f84 9) 6 o84s8_0 (all_next o84k8 (f84 9) 6 2 o84s8_1 o84s8_2)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_8 : (((r84).drop 8).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 8).take 1) (by decide +kernel) o84s8
def o84k9 : List St := (((r84).drop 9).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s9_0 : ((o84k9).take 14).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s9_1 : (((o84k9).drop 14).take 2).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s9_2 : ((o84k9).drop 16).all (f84 9) = true := by decide +kernel
lemma o84s9 : (o84k9).all (f84 9) = true :=
  all_first o84k9 (f84 9) 14 o84s9_0 (all_next o84k9 (f84 9) 14 2 o84s9_1 o84s9_2)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_9 : (((r84).drop 9).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 9).take 1) (by decide +kernel) o84s9
def o84k10 : List St := (((r84).drop 10).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s10_0 : ((o84k10).take 3).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s10_1 : (((o84k10).drop 3).take 5).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s10_2 : (((o84k10).drop 8).take 2).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s10_3 : (((o84k10).drop 10).take 3).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s10_4 : ((o84k10).drop 13).all (f84 9) = true := by decide +kernel
lemma o84s10 : (o84k10).all (f84 9) = true :=
  all_first o84k10 (f84 9) 3 o84s10_0 (all_next o84k10 (f84 9) 3 5 o84s10_1 (all_next o84k10 (f84 9) 8 2 o84s10_2 (all_next o84k10 (f84 9) 10 3 o84s10_3 o84s10_4)))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_10 : (((r84).drop 10).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 10).take 1) (by decide +kernel) o84s10
def o84k11 : List St := (((r84).drop 11).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s11_0 : ((o84k11).take 9).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s11_1 : (((o84k11).drop 9).take 5).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s11_2 : ((o84k11).drop 14).all (f84 9) = true := by decide +kernel
lemma o84s11 : (o84k11).all (f84 9) = true :=
  all_first o84k11 (f84 9) 9 o84s11_0 (all_next o84k11 (f84 9) 9 5 o84s11_1 o84s11_2)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_11 : (((r84).drop 11).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 11).take 1) (by decide +kernel) o84s11
def o84k12 : List St := (((r84).drop 12).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s12_0 : ((o84k12).take 9).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s12_1 : ((o84k12).drop 9).all (f84 9) = true := by decide +kernel
lemma o84s12 : (o84k12).all (f84 9) = true :=
  all_first o84k12 (f84 9) 9 o84s12_0 o84s12_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_12 : (((r84).drop 12).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 12).take 1) (by decide +kernel) o84s12
def o84k13 : List St := (((r84).drop 13).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s13_0 : ((o84k13).take 8).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s13_1 : ((o84k13).drop 8).all (f84 9) = true := by decide +kernel
lemma o84s13 : (o84k13).all (f84 9) = true :=
  all_first o84k13 (f84 9) 8 o84s13_0 o84s13_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_13 : (((r84).drop 13).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 13).take 1) (by decide +kernel) o84s13
def o84k14 : List St := (((r84).drop 14).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s14_0 : ((o84k14).take 7).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s14_1 : (((o84k14).drop 7).take 7).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s14_2 : (((o84k14).drop 14).take 3).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s14_3 : (((o84k14).drop 17).take 1).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s14_4 : ((o84k14).drop 18).all (f84 9) = true := by decide +kernel
lemma o84s14 : (o84k14).all (f84 9) = true :=
  all_first o84k14 (f84 9) 7 o84s14_0 (all_next o84k14 (f84 9) 7 7 o84s14_1 (all_next o84k14 (f84 9) 14 3 o84s14_2 (all_next o84k14 (f84 9) 17 1 o84s14_3 o84s14_4)))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_14 : (((r84).drop 14).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 14).take 1) (by decide +kernel) o84s14
def o84k15 : List St := (((r84).drop 15).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s15_0 : ((o84k15).take 7).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s15_1 : (((o84k15).drop 7).take 4).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s15_2 : ((o84k15).drop 11).all (f84 9) = true := by decide +kernel
lemma o84s15 : (o84k15).all (f84 9) = true :=
  all_first o84k15 (f84 9) 7 o84s15_0 (all_next o84k15 (f84 9) 7 4 o84s15_1 o84s15_2)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_15 : (((r84).drop 15).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 15).take 1) (by decide +kernel) o84s15
def o84k16 : List St := (((r84).drop 16).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s16_0 : ((o84k16).take 11).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s16_1 : ((o84k16).drop 11).all (f84 9) = true := by decide +kernel
lemma o84s16 : (o84k16).all (f84 9) = true :=
  all_first o84k16 (f84 9) 11 o84s16_0 o84s16_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_16 : (((r84).drop 16).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 16).take 1) (by decide +kernel) o84s16
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_17 : (((r84).drop 17).take 1).all (f84 10) = true := by decide +kernel
def o84k18 : List St := (((r84).drop 18).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s18_0 : ((o84k18).take 7).all (f84 9) = true := by decide +kernel
def o84s18k1 : List St := (((o84k18).drop 7).take 1).flatMap (kidsL 33522687 m84 g84 8)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s18s1_0 : ((o84s18k1).take 10).all (f84 8) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s18s1_1 : ((o84s18k1).drop 10).all (f84 8) = true := by decide +kernel
lemma o84s18s1 : (o84s18k1).all (f84 8) = true :=
  all_first o84s18k1 (f84 8) 10 o84s18s1_0 o84s18s1_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s18_1 : (((o84k18).drop 7).take 1).all (f84 9) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 6 (((o84k18).drop 7).take 1) (by decide +kernel) o84s18s1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s18_2 : ((o84k18).drop 8).all (f84 9) = true := by decide +kernel
lemma o84s18 : (o84k18).all (f84 9) = true :=
  all_first o84k18 (f84 9) 7 o84s18_0 (all_next o84k18 (f84 9) 7 1 o84s18_1 o84s18_2)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_18 : (((r84).drop 18).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 18).take 1) (by decide +kernel) o84s18
def o84k19 : List St := (((r84).drop 19).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s19_0 : ((o84k19).take 15).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s19_1 : ((o84k19).drop 15).all (f84 9) = true := by decide +kernel
lemma o84s19 : (o84k19).all (f84 9) = true :=
  all_first o84k19 (f84 9) 15 o84s19_0 o84s19_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_19 : (((r84).drop 19).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 19).take 1) (by decide +kernel) o84s19
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_20 : (((r84).drop 20).take 1).all (f84 10) = true := by decide +kernel
def o84k21 : List St := (((r84).drop 21).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s21_0 : ((o84k21).take 9).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s21_1 : ((o84k21).drop 9).all (f84 9) = true := by decide +kernel
lemma o84s21 : (o84k21).all (f84 9) = true :=
  all_first o84k21 (f84 9) 9 o84s21_0 o84s21_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_21 : (((r84).drop 21).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 21).take 1) (by decide +kernel) o84s21
def o84k22 : List St := (((r84).drop 22).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s22_0 : ((o84k22).take 7).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s22_1 : (((o84k22).drop 7).take 1).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s22_2 : ((o84k22).drop 8).all (f84 9) = true := by decide +kernel
lemma o84s22 : (o84k22).all (f84 9) = true :=
  all_first o84k22 (f84 9) 7 o84s22_0 (all_next o84k22 (f84 9) 7 1 o84s22_1 o84s22_2)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_22 : (((r84).drop 22).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 22).take 1) (by decide +kernel) o84s22
def o84k23 : List St := (((r84).drop 23).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s23_0 : ((o84k23).take 7).all (f84 9) = true := by decide +kernel
def o84s23k1 : List St := (((o84k23).drop 7).take 1).flatMap (kidsL 33522687 m84 g84 8)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s23s1_0 : ((o84s23k1).take 12).all (f84 8) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s23s1_1 : ((o84s23k1).drop 12).all (f84 8) = true := by decide +kernel
lemma o84s23s1 : (o84s23k1).all (f84 8) = true :=
  all_first o84s23k1 (f84 8) 12 o84s23s1_0 o84s23s1_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s23_1 : (((o84k23).drop 7).take 1).all (f84 9) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 6 (((o84k23).drop 7).take 1) (by decide +kernel) o84s23s1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s23_2 : ((o84k23).drop 8).all (f84 9) = true := by decide +kernel
lemma o84s23 : (o84k23).all (f84 9) = true :=
  all_first o84k23 (f84 9) 7 o84s23_0 (all_next o84k23 (f84 9) 7 1 o84s23_1 o84s23_2)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_23 : (((r84).drop 23).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 23).take 1) (by decide +kernel) o84s23
def o84k24 : List St := (((r84).drop 24).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s24_0 : ((o84k24).take 13).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s24_1 : (((o84k24).drop 13).take 5).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s24_2 : ((o84k24).drop 18).all (f84 9) = true := by decide +kernel
lemma o84s24 : (o84k24).all (f84 9) = true :=
  all_first o84k24 (f84 9) 13 o84s24_0 (all_next o84k24 (f84 9) 13 5 o84s24_1 o84s24_2)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_24 : (((r84).drop 24).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 24).take 1) (by decide +kernel) o84s24
def o84k25 : List St := (((r84).drop 25).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s25_0 : ((o84k25).take 17).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s25_1 : ((o84k25).drop 17).all (f84 9) = true := by decide +kernel
lemma o84s25 : (o84k25).all (f84 9) = true :=
  all_first o84k25 (f84 9) 17 o84s25_0 o84s25_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_25 : (((r84).drop 25).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 25).take 1) (by decide +kernel) o84s25
def o84k26 : List St := (((r84).drop 26).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s26_0 : ((o84k26).take 9).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s26_1 : (((o84k26).drop 9).take 9).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s26_2 : ((o84k26).drop 18).all (f84 9) = true := by decide +kernel
lemma o84s26 : (o84k26).all (f84 9) = true :=
  all_first o84k26 (f84 9) 9 o84s26_0 (all_next o84k26 (f84 9) 9 9 o84s26_1 o84s26_2)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_26 : (((r84).drop 26).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 26).take 1) (by decide +kernel) o84s26
def o84k27 : List St := (((r84).drop 27).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s27_0 : ((o84k27).take 12).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s27_1 : ((o84k27).drop 12).all (f84 9) = true := by decide +kernel
lemma o84s27 : (o84k27).all (f84 9) = true :=
  all_first o84k27 (f84 9) 12 o84s27_0 o84s27_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_27 : (((r84).drop 27).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 27).take 1) (by decide +kernel) o84s27
def o84k28 : List St := (((r84).drop 28).take 1).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s28_0 : ((o84k28).take 7).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s28_1 : (((o84k28).drop 7).take 5).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s28_2 : (((o84k28).drop 12).take 3).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s28_3 : ((o84k28).drop 15).all (f84 9) = true := by decide +kernel
lemma o84s28 : (o84k28).all (f84 9) = true :=
  all_first o84k28 (f84 9) 7 o84s28_0 (all_next o84k28 (f84 9) 7 5 o84s28_1 (all_next o84k28 (f84 9) 12 3 o84s28_2 o84s28_3))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_28 : (((r84).drop 28).take 1).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 (((r84).drop 28).take 1) (by decide +kernel) o84s28
def o84k29 : List St := ((r84).drop 29).flatMap (kidsL 33522687 m84 g84 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s29_0 : ((o84k29).take 8).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s29_1 : (((o84k29).drop 8).take 6).all (f84 9) = true := by decide +kernel
def o84s29k2 : List St := (((o84k29).drop 14).take 1).flatMap (kidsL 33522687 m84 g84 8)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s29s2_0 : ((o84s29k2).take 13).all (f84 8) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s29s2_1 : ((o84s29k2).drop 13).all (f84 8) = true := by decide +kernel
lemma o84s29s2 : (o84s29k2).all (f84 8) = true :=
  all_first o84s29k2 (f84 8) 13 o84s29s2_0 o84s29s2_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s29_2 : (((o84k29).drop 14).take 1).all (f84 9) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 6 (((o84k29).drop 14).take 1) (by decide +kernel) o84s29s2
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s29_3 : (((o84k29).drop 15).take 7).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s29_4 : (((o84k29).drop 22).take 5).all (f84 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84s29_5 : ((o84k29).drop 27).all (f84 9) = true := by decide +kernel
lemma o84s29 : (o84k29).all (f84 9) = true :=
  all_first o84k29 (f84 9) 8 o84s29_0 (all_next o84k29 (f84 9) 8 6 o84s29_1 (all_next o84k29 (f84 9) 14 1 o84s29_2 (all_next o84k29 (f84 9) 15 7 o84s29_3 (all_next o84k29 (f84 9) 22 5 o84s29_4 o84s29_5))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o84_29 : ((r84).drop 29).all (f84 10) = true :=
  expand_refute 33522687 26968515 6554172 m84 g84 7 ((r84).drop 29) (by decide +kernel) o84s29
lemma o84 : (r84).all (f84 10) = true :=
  all_first r84 (f84 10) 1 o84_0 (all_next r84 (f84 10) 1 1 o84_1 (all_next r84 (f84 10) 2 1 o84_2 (all_next r84 (f84 10) 3 1 o84_3 (all_next r84 (f84 10) 4 1 o84_4 (all_next r84 (f84 10) 5 1 o84_5 (all_next r84 (f84 10) 6 1 o84_6 (all_next r84 (f84 10) 7 1 o84_7 (all_next r84 (f84 10) 8 1 o84_8 (all_next r84 (f84 10) 9 1 o84_9 (all_next r84 (f84 10) 10 1 o84_10 (all_next r84 (f84 10) 11 1 o84_11 (all_next r84 (f84 10) 12 1 o84_12 (all_next r84 (f84 10) 13 1 o84_13 (all_next r84 (f84 10) 14 1 o84_14 (all_next r84 (f84 10) 15 1 o84_15 (all_next r84 (f84 10) 16 1 o84_16 (all_next r84 (f84 10) 17 1 o84_17 (all_next r84 (f84 10) 18 1 o84_18 (all_next r84 (f84 10) 19 1 o84_19 (all_next r84 (f84 10) 20 1 o84_20 (all_next r84 (f84 10) 21 1 o84_21 (all_next r84 (f84 10) 22 1 o84_22 (all_next r84 (f84 10) 23 1 o84_23 (all_next r84 (f84 10) 24 1 o84_24 (all_next r84 (f84 10) 25 1 o84_25 (all_next r84 (f84 10) 26 1 o84_26 (all_next r84 (f84 10) 27 1 o84_27 (all_next r84 (f84 10) 28 1 o84_28 o84_29))))))))))))))))))))))))))))
lemma s84 : SubRefute 33522687 10 := prove_submat c84 (ball_cons s71 (ball_cons s70 (ball_cons s72 (ball_cons s73 (ball_cons s74 (ball_cons s30 (ball_cons s69 (ball_cons s60 (ball_cons s32 (ball_cons s45 (ball_cons s33 (ball_cons s31 (ball_cons s29 (ball_cons s24 (ball_cons s23 (ball_cons s43 (ball_cons s22 (ball_cons s44 (ball_cons s0 (ball_cons s9 (ball_cons s5 (ball_cons s16 (ball_cons s17 (ball_cons s18 (ball_cons s19 (ball_cons s4 (ball_cons s14 (ball_cons s1 ball_nil)))))))))))))))))))))))))))) o84
def l85 : List (ℕ × ℕ) := [(32471070,9),(29223963,8),(33521695,8),(32537631,8),(31388701,8),(24894487,8),(16235535,8),(24140823,7),(29196315,7),(28339227,7),(30306304,6),(28141568,6)]
def g85 : ℕ := 0x820820820820820820
def b85 : ℕ := 0x8e38a28a1861861860
def m85 : ℕ := 0x7ffffffffffffffffffffff
def w85 : List W := [⟨31,0x3fff,0x70e1c3870e1c3870e1c387,0x3c78,0x70e1c3870e1c3870e1fc78,0x41000000000000000,0x0,0x41000000000000000⟩,⟨31744,0x3ffffffc000,0x8102040810204081020408,0x3bf7efdc000,0x810204081023bf7efdc408,0x1000000001000,0x0,0x1000000001000⟩,⟨1015808,0x3ffffffc0000000000,0x10204081020408102040810,0x37efdfbc0000000000,0x1020437efdfbc8102040810,0x40040000040000,0x0,0x40040000040000⟩,⟨32505856,0x7ffffc00000000000000000,0x60c183060c183060c183060,0x1f3e7c00000000000000000,0x1f3e7f060c183060c183060,0x0,0x0,0x0⟩,⟨1082369,0x1fc00001fc00001fc07f,0x0,0x1fc00001fc00001fc07f,0x1fc00001fc00001fc07f,0x41000000000000001,0x0,0x41000000000000001⟩,⟨2164738,0xfe00000fe03f80,0x20408102040810204081020,0xbe00000be02f80,0x204081020be81020be82fa0,0x1000000001000000,0x0,0x1000000001000000⟩,⟨4329476,0x7f000007f0000000,0x4183060c183060c183060c1,0x3e000003e0000000,0x4183060be83060be83060c1,0x40041000000000040,0x0,0x40041000000000040⟩,⟨8658952,0xfe000000003f800000000,0x12244891224489122448912,0xda0000000036800000000,0x12da48912244b6922448912,0x40040000000,0x0,0x40040000000⟩,⟨17317904,0x7f0003f8000000000000000,0xc183060c183060c183060c,0x73000398000000000000000,0x73183398c183060c183060c,0x1000000000,0x0,0x1000000000⟩]
abbrev f85 := fnN 33553439 26983427 6570012 m85 g85
abbrev r85 := rsN m85 g85 b85 9 w85
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c85 : checkNode 33553439 26983427 6570012 m85 g85 b85 9 l85 w85 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o85_0 : ((r85).take 3).all (f85 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o85_1 : (((r85).drop 3).take 1).all (f85 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o85_2 : ((r85).drop 4).all (f85 9) = true := by decide +kernel
lemma o85 : (r85).all (f85 9) = true :=
  all_first r85 (f85 9) 3 o85_0 (all_next r85 (f85 9) 3 1 o85_1 o85_2)
lemma s85 : SubRefute 33553439 9 := prove_submat c85 (ball_cons s79 (ball_cons s77 (ball_cons s69 (ball_cons s63 (ball_cons s78 (ball_cons s76 (ball_cons s75 (ball_cons s34 (ball_cons s44 (ball_cons s35 (ball_cons s21 (ball_cons s20 ball_nil)))))))))))) o85
def l86 : List (ℕ × ℕ) := [(16220655,9),(14071213,8),(15744495,8),(16235535,8),(15153166,7),(7347431,7),(13645229,7),(439725,7),(14057888,6),(11895136,6),(11534699,6)]
def g86 : ℕ := 0x20820820820820820
def b86 : ℕ := 0x238e38a28a2861860
def m86 : ℕ := 0xfffffffffffffffffffff
def w86 : List W := [⟨15,0xfff,0xc30c30c30c30c30c30c3,0xf3c,0xc30c30c30c30c30c3f3c,0x41000000000000,0x0,0x41000000000000⟩,⟨480,0x3ffff000,0x104104104104104104104,0x3befb000,0x10410410410413befb104,0x1040000,0x0,0x1040000⟩,⟨15360,0x3fffffc0000000,0x0,0x3fffffc0000000,0x3fffffc0000000,0x1041000000000001,0x0,0x1041000000000001⟩,⟨491520,0xffffc0000000000000,0x208208208208208208208,0xdf7dc0000000000000,0x208df7dc8208208208208,0x1000001040001000,0x0,0x1000001040001000⟩,⟨15728640,0xfff000000000000000000,0xc30c30c30c30c30c30c30,0x3cf000000000000000000,0x3cfc30c30c30c30c30c30,0x40000000000,0x0,0x40000000000⟩,⟨1082401,0x3f000fc0000fc000003f,0x104104104104104104104,0x3b000ec0000ec000003b,0x13b104ec4104ec410413b,0x1000000,0x0,0x1000000⟩,⟨2164802,0x3f00003f00003ffc0,0x410410410410410410410,0x2f00002f00002fbc0,0x41042f41042f41042fbd0,0x1041000000040,0x0,0x1041000000040⟩,⟨4329604,0xfc0000fc0000fc0000,0x861861861861861861861,0x780000780000780000,0x8617a18617a18617a1861,0x1040000000000000,0x0,0x1040000000000000⟩,⟨8659208,0xfc000003f00003f000000,0x28a28a28a28a28a28a28a,0xd40000035000035000000,0xd4a28a2b528a2b528a28a,0x40000000,0x0,0x40000000⟩]
abbrev f86 := fnN 16236015 9682371 6553644 m86 g86
abbrev r86 := rsN m86 g86 b86 9 w86
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c86 : checkNode 16236015 9682371 6553644 m86 g86 b86 9 l86 w86 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o86_0 : ((r86).take 2).all (f86 9) = true := by decide +kernel
def o86k1 : List St := (((r86).drop 2).take 1).flatMap (kidsL 16236015 m86 g86 8)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o86s1_0 : ((o86k1).take 13).all (f86 8) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o86s1_1 : ((o86k1).drop 13).all (f86 8) = true := by decide +kernel
lemma o86s1 : (o86k1).all (f86 8) = true :=
  all_first o86k1 (f86 8) 13 o86s1_0 o86s1_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o86_1 : (((r86).drop 2).take 1).all (f86 9) = true :=
  expand_refute 16236015 9682371 6553644 m86 g86 6 (((r86).drop 2).take 1) (by decide +kernel) o86s1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o86_2 : (((r86).drop 3).take 1).all (f86 9) = true := by decide +kernel
def o86k3 : List St := ((r86).drop 4).flatMap (kidsL 16236015 m86 g86 8)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o86s3_0 : ((o86k3).take 15).all (f86 8) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o86s3_1 : ((o86k3).drop 15).all (f86 8) = true := by decide +kernel
lemma o86s3 : (o86k3).all (f86 8) = true :=
  all_first o86k3 (f86 8) 15 o86s3_0 o86s3_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o86_3 : ((r86).drop 4).all (f86 9) = true :=
  expand_refute 16236015 9682371 6553644 m86 g86 6 ((r86).drop 4) (by decide +kernel) o86s3
lemma o86 : (r86).all (f86 9) = true :=
  all_first r86 (f86 9) 2 o86_0 (all_next r86 (f86 9) 2 1 o86_1 (all_next r86 (f86 9) 3 1 o86_2 o86_3))
lemma s86 : SubRefute 16236015 9 := prove_submat c86 (ball_cons s70 (ball_cons s81 (ball_cons s65 (ball_cons s75 (ball_cons s54 (ball_cons s40 (ball_cons s41 (ball_cons s27 (ball_cons s17 (ball_cons s16 (ball_cons s4 ball_nil))))))))))) o86
def l87 : List (ℕ × ℕ) := [(24141559,9),(24871671,9)]
def g87 : ℕ := 0x820
def b87 : ℕ := 0x820
def m87 : ℕ := 0x7ffffffffffffffffffffff
def w87 : List W := [⟨23,0x3fff,0x3060c183060c183060c183,0x3e7c,0x3060c183060c183060fe7c,0x0,0x0,0x0⟩,⟨736,0xfffc000,0xc183060c183060c183060c,0xe7cc000,0xc183060c183060ce7cc60c,0x0,0x0,0x0⟩,⟨23552,0x1fffff0000000,0x10204081020408102040810,0x1bf7ef0000000,0x10204081021bf7ef2040810,0x40,0x0,0x40⟩,⟨753664,0x1ffffffe000000000000,0x0,0x1ffffffe000000000000,0x1ffffffe000000000000,0x1,0x0,0x1⟩,⟨24117248,0x7ffe0000000000000000000,0x60c183060c183060c183060,0x1f3e0000000000000000000,0x1f3f83060c183060c183060,0x0,0x0,0x0⟩,⟨1082401,0xfe00000fe0007f000007f,0x4081020408102040810204,0xf600000f60007b000007b,0x4f610204f61027b081027b,0x0,0x0,0x0⟩,⟨2164802,0x7f0003f8001fff80,0x20408102040810204081020,0x5f0002f80017ef80,0x20408105f4082fa0417efa0,0x0,0x0,0x0⟩,⟨4329604,0x3f8001fc000fe00000,0x4183060c183060c183060c1,0x1f0000f80007c00000,0x418305f4182fa0c17d060c1,0x0,0x0,0x0⟩,⟨17318416,0x7f01fc00000000000000000,0x1a3468d1a3468d1a3468d1a,0x65019400000000000000000,0x653594d1a3468d1a3468d1a,0x0,0x0,0x0⟩]
abbrev f87 := fnN 24895223 18586819 6308404 m87 g87
abbrev r87 := rsN m87 g87 b87 9 w87
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c87 : checkNode 24895223 18586819 6308404 m87 g87 b87 9 l87 w87 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o87 : (r87).all (f87 9) = true := by decide +kernel
lemma s87 : SubRefute 24895223 9 := prove_submat c87 (ball_cons s66 (ball_cons s71 ball_nil)) o87
def l88 : List (ℕ × ℕ) := [(31359933,9),(27060025,8),(14071213,8),(31389600,8),(30439357,8),(980925,8),(31388701,8),(22042272,6),(30306304,6),(14057888,6)]
def g88 : ℕ := 0x820820820820820
def b88 : ℕ := 0x8e38e1861861860
def m88 : ℕ := 0xffffffffffffffffffffffff
def w88 : List W := [⟨29,0xff,0x70707070707070707070707,0xf8,0x707070707070707070707f8,0x41040000040000,0x0,0x41040000040000⟩,⟨928,0xffff00,0x181818181818181818181818,0xe7e700,0x181818181818181818e7e718,0x1001000000000,0x0,0x1001000000000⟩,⟨29696,0xffffff000000,0x202020202020202020202020,0xdfdfdf000000,0x202020202020dfdfdf202020,0x40000000000001,0x0,0x40000000000001⟩,⟨950272,0xffffff000000000000,0x404040404040404040404040,0xbfbfbf000000000000,0x404040bfbfbf404040404040,0x40001000000,0x0,0x40001000000⟩,⟨30408704,0xffffff000000000000000000,0x808080808080808080808080,0x7f7f7f000000000000000000,0x7f7f7f808080808080808080,0x40000000,0x0,0x40000000⟩,⟨1082401,0xff0000ff0000ff0000ff,0x80808080808080808080808,0xf70000f70000f70000f7,0x808f70808f70808f70808f7,0x1000000000000,0x0,0x1000000000000⟩,⟨4329604,0xff0000ff0000ff00,0x818181818181818181818181,0x7e00007e00007e00,0x818181817e81817e81817e81,0x40,0x0,0x40⟩,⟨8659208,0xff00000000ff0000ff0000,0x424242424242424242424242,0xbd00000000bd0000bd0000,0x42bd42424242bd4242bd4242,0x40000000000,0x0,0x40000000000⟩,⟨17318416,0xff0000ff0000000000000000,0x343434343434343434343434,0xcb0000cb0000000000000000,0xcb3434cb3434343434343434,0x40000000001000,0x0,0x40000000001000⟩]
abbrev f88 := fnN 31389629 26916225 4473404 m88 g88
abbrev r88 := rsN m88 g88 b88 9 w88
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c88 : checkNode 31389629 26916225 4473404 m88 g88 b88 9 l88 w88 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o88 : (r88).all (f88 9) = true := by decide +kernel
lemma s88 : SubRefute 31389629 9 := prove_submat c88 (ball_cons s73 (ball_cons s82 (ball_cons s81 (ball_cons s80 (ball_cons s68 (ball_cons s62 (ball_cons s78 (ball_cons s13 (ball_cons s21 (ball_cons s17 ball_nil)))))))))) o88
def l89 : List (ℕ × ℕ) := [(32471070,9),(980925,8),(24895223,10),(32538592,8),(16236015,10),(32538623,10),(31389600,8),(28340091,9),(31488030,7),(31389629,10),(30439357,8),(913275,8),(29223963,8),(33553439,10),(33522687,11),(913248,7),(980896,7),(22042272,6)]
def g89 : ℕ := 0x820820820820820820820820820
def b89 : ℕ := 0x9649208638e38648a38618e18e2
def m89 : ℕ := 0xffffffffffffffffffffffffffffffffffff
def w89 : List W := [⟨31,0x3ffff,0x381c0e070381c0e070381c0e070381c0e07,0x3f1f8,0x381c0e070381c0e070381c0e070381ff1f8,0x41040000000000001000040000,0x0,0x41040000000000001000040000⟩,⟨992,0x1ffffffc0000,0xc06030180c06030180c06030180c0603018,0x1e7f3f9c0000,0xc06030180c06030180c06031e7f3f9c3018,0x41000001000000000001,0x0,0x41000001000000000001⟩,⟨31744,0x1ffffffffe00000000000,0x100804020100804020100804020100804020,0x1dfeff7fbe00000000000,0x1008040201008041dfeff7fbe20100804020,0x1000000000000000000000,0x0,0x1000000000000000000000⟩,⟨1015808,0x1ffffffffe00000000000000000000,0x201008040201008040201008040201008040,0x1bfdfeff7e00000000000000000000,0x2010081bfdfeff7e40201008040201008040,0x40000000001001040040040000,0x0,0x40000000001001040040040000⟩,⟨32505856,0xffffffe00000000000000000000000000000,0xc06030180c06030180c06030180c06030180,0x3f9fcfe00000000000000000000000000000,0x3f9fcff80c06030180c06030180c06030180,0x1040000040000000000000040,0x0,0x1040000040000000000000040⟩,⟨1082401,0x3fe0000003fe0000003fe000000001ff,0x40201008040201008040201008040201008,0x3ee0000003ee0000003ee000000001f7,0x4023ee0804023ee0804023ee080402011f7,0x1000000000001,0x0,0x1000000000001⟩,⟨2164802,0x7fc0000007fc0000007fffe00,0x402010080402010080402010080402010080,0x5fc0000005fc0000005fefe00,0x402010080405fd0080405fd0080405fefe80,0x41000000001040001000000040,0x0,0x41000000001040001000000040⟩,⟨4329604,0xff8000000ff8000000ff8000000,0x80c06030180c06030180c06030180c060301,0x7f00000007f00000007f0000000,0x80c0603017f40603017f40603017f4060301,0x40001040000040000000000,0x0,0x40001040000040000000000⟩,⟨8659208,0x7fc00000000001ff0000001ff000000000,0x211088442211088442211088442211088442,0x6f400000000001bd0000001bd000000000,0x216f484422110885bd2110885bd211088442,0x40000000000000000000001000,0x0,0x40000000000000000000001000⟩,⟨17318416,0xff80001ff000000000000000000000000000,0x1a0d068341a0d068341a0d068341a0d06834,0xe580001cb000000000000000000000000000,0xe58d069cb1a0d068341a0d068341a0d06834,0x1000000,0x0,0x1000000⟩]
abbrev f89 := fnN 33554431 26983875 6570556 m89 g89
abbrev r89 := rsN m89 g89 b89 11 w89
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma c89 : checkNode 33554431 26983875 6570556 m89 g89 b89 11 l89 w89 = true := by decide +kernel
def o89k0 : List St := ((r89).take 1).flatMap (kidsL 33554431 m89 g89 10)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s0_0 : ((o89k0).take 4).all (f89 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s0_1 : (((o89k0).drop 4).take 4).all (f89 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s0_2 : (((o89k0).drop 8).take 1).all (f89 10) = true := by decide +kernel
def o89s0k3 : List St := (((o89k0).drop 9).take 1).flatMap (kidsL 33554431 m89 g89 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s0s3_0 : ((o89s0k3).take 10).all (f89 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s0s3_1 : ((o89s0k3).drop 10).all (f89 9) = true := by decide +kernel
lemma o89s0s3 : (o89s0k3).all (f89 9) = true :=
  all_first o89s0k3 (f89 9) 10 o89s0s3_0 o89s0s3_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s0_3 : (((o89k0).drop 9).take 1).all (f89 10) = true :=
  expand_refute 33554431 26983875 6570556 m89 g89 7 (((o89k0).drop 9).take 1) (by decide +kernel) o89s0s3
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s0_4 : (((o89k0).drop 10).take 3).all (f89 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s0_5 : ((o89k0).drop 13).all (f89 10) = true := by decide +kernel
lemma o89s0 : (o89k0).all (f89 10) = true :=
  all_first o89k0 (f89 10) 4 o89s0_0 (all_next o89k0 (f89 10) 4 4 o89s0_1 (all_next o89k0 (f89 10) 8 1 o89s0_2 (all_next o89k0 (f89 10) 9 1 o89s0_3 (all_next o89k0 (f89 10) 10 3 o89s0_4 o89s0_5))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89_0 : ((r89).take 1).all (f89 11) = true :=
  expand_refute 33554431 26983875 6570556 m89 g89 8 ((r89).take 1) (by decide +kernel) o89s0
def o89k1 : List St := (((r89).drop 1).take 1).flatMap (kidsL 33554431 m89 g89 10)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s1_0 : ((o89k1).take 5).all (f89 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s1_1 : (((o89k1).drop 5).take 2).all (f89 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s1_2 : (((o89k1).drop 7).take 1).all (f89 10) = true := by decide +kernel
def o89s1k3 : List St := (((o89k1).drop 8).take 1).flatMap (kidsL 33554431 m89 g89 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s1s3_0 : ((o89s1k3).take 9).all (f89 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s1s3_1 : ((o89s1k3).drop 9).all (f89 9) = true := by decide +kernel
lemma o89s1s3 : (o89s1k3).all (f89 9) = true :=
  all_first o89s1k3 (f89 9) 9 o89s1s3_0 o89s1s3_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s1_3 : (((o89k1).drop 8).take 1).all (f89 10) = true :=
  expand_refute 33554431 26983875 6570556 m89 g89 7 (((o89k1).drop 8).take 1) (by decide +kernel) o89s1s3
def o89s1k4 : List St := (((o89k1).drop 9).take 1).flatMap (kidsL 33554431 m89 g89 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s1s4_0 : ((o89s1k4).take 4).all (f89 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s1s4_1 : (((o89s1k4).drop 4).take 3).all (f89 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s1s4_2 : (((o89s1k4).drop 7).take 3).all (f89 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s1s4_3 : (((o89s1k4).drop 10).take 3).all (f89 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s1s4_4 : ((o89s1k4).drop 13).all (f89 9) = true := by decide +kernel
lemma o89s1s4 : (o89s1k4).all (f89 9) = true :=
  all_first o89s1k4 (f89 9) 4 o89s1s4_0 (all_next o89s1k4 (f89 9) 4 3 o89s1s4_1 (all_next o89s1k4 (f89 9) 7 3 o89s1s4_2 (all_next o89s1k4 (f89 9) 10 3 o89s1s4_3 o89s1s4_4)))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s1_4 : (((o89k1).drop 9).take 1).all (f89 10) = true :=
  expand_refute 33554431 26983875 6570556 m89 g89 7 (((o89k1).drop 9).take 1) (by decide +kernel) o89s1s4
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s1_5 : (((o89k1).drop 10).take 1).all (f89 10) = true := by decide +kernel
def o89s1k6 : List St := (((o89k1).drop 11).take 1).flatMap (kidsL 33554431 m89 g89 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s1s6_0 : ((o89s1k6).take 5).all (f89 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s1s6_1 : ((o89s1k6).drop 5).all (f89 9) = true := by decide +kernel
lemma o89s1s6 : (o89s1k6).all (f89 9) = true :=
  all_first o89s1k6 (f89 9) 5 o89s1s6_0 o89s1s6_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s1_6 : (((o89k1).drop 11).take 1).all (f89 10) = true :=
  expand_refute 33554431 26983875 6570556 m89 g89 7 (((o89k1).drop 11).take 1) (by decide +kernel) o89s1s6
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s1_7 : ((o89k1).drop 12).all (f89 10) = true := by decide +kernel
lemma o89s1 : (o89k1).all (f89 10) = true :=
  all_first o89k1 (f89 10) 5 o89s1_0 (all_next o89k1 (f89 10) 5 2 o89s1_1 (all_next o89k1 (f89 10) 7 1 o89s1_2 (all_next o89k1 (f89 10) 8 1 o89s1_3 (all_next o89k1 (f89 10) 9 1 o89s1_4 (all_next o89k1 (f89 10) 10 1 o89s1_5 (all_next o89k1 (f89 10) 11 1 o89s1_6 o89s1_7))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89_1 : (((r89).drop 1).take 1).all (f89 11) = true :=
  expand_refute 33554431 26983875 6570556 m89 g89 8 (((r89).drop 1).take 1) (by decide +kernel) o89s1
def o89k2 : List St := (((r89).drop 2).take 1).flatMap (kidsL 33554431 m89 g89 10)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s2_0 : ((o89k2).take 5).all (f89 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s2_1 : (((o89k2).drop 5).take 3).all (f89 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s2_2 : (((o89k2).drop 8).take 1).all (f89 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s2_3 : (((o89k2).drop 9).take 2).all (f89 10) = true := by decide +kernel
def o89s2k4 : List St := (((o89k2).drop 11).take 1).flatMap (kidsL 33554431 m89 g89 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s2s4_0 : ((o89s2k4).take 4).all (f89 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s2s4_1 : (((o89s2k4).drop 4).take 5).all (f89 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s2s4_2 : (((o89s2k4).drop 9).take 3).all (f89 9) = true := by decide +kernel
def o89s2s4k3 : List St := (((o89s2k4).drop 12).take 1).flatMap (kidsL 33554431 m89 g89 8)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s2s4s3_0 : ((o89s2s4k3).take 11).all (f89 8) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s2s4s3_1 : ((o89s2s4k3).drop 11).all (f89 8) = true := by decide +kernel
lemma o89s2s4s3 : (o89s2s4k3).all (f89 8) = true :=
  all_first o89s2s4k3 (f89 8) 11 o89s2s4s3_0 o89s2s4s3_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s2s4_3 : (((o89s2k4).drop 12).take 1).all (f89 9) = true :=
  expand_refute 33554431 26983875 6570556 m89 g89 6 (((o89s2k4).drop 12).take 1) (by decide +kernel) o89s2s4s3
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s2s4_4 : ((o89s2k4).drop 13).all (f89 9) = true := by decide +kernel
lemma o89s2s4 : (o89s2k4).all (f89 9) = true :=
  all_first o89s2k4 (f89 9) 4 o89s2s4_0 (all_next o89s2k4 (f89 9) 4 5 o89s2s4_1 (all_next o89s2k4 (f89 9) 9 3 o89s2s4_2 (all_next o89s2k4 (f89 9) 12 1 o89s2s4_3 o89s2s4_4)))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s2_4 : (((o89k2).drop 11).take 1).all (f89 10) = true :=
  expand_refute 33554431 26983875 6570556 m89 g89 7 (((o89k2).drop 11).take 1) (by decide +kernel) o89s2s4
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s2_5 : (((o89k2).drop 12).take 3).all (f89 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s2_6 : ((o89k2).drop 15).all (f89 10) = true := by decide +kernel
lemma o89s2 : (o89k2).all (f89 10) = true :=
  all_first o89k2 (f89 10) 5 o89s2_0 (all_next o89k2 (f89 10) 5 3 o89s2_1 (all_next o89k2 (f89 10) 8 1 o89s2_2 (all_next o89k2 (f89 10) 9 2 o89s2_3 (all_next o89k2 (f89 10) 11 1 o89s2_4 (all_next o89k2 (f89 10) 12 3 o89s2_5 o89s2_6)))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89_2 : (((r89).drop 2).take 1).all (f89 11) = true :=
  expand_refute 33554431 26983875 6570556 m89 g89 8 (((r89).drop 2).take 1) (by decide +kernel) o89s2
def o89k3 : List St := (((r89).drop 3).take 1).flatMap (kidsL 33554431 m89 g89 10)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s3_0 : ((o89k3).take 4).all (f89 10) = true := by decide +kernel
def o89s3k1 : List St := (((o89k3).drop 4).take 1).flatMap (kidsL 33554431 m89 g89 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s3s1_0 : ((o89s3k1).take 5).all (f89 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s3s1_1 : ((o89s3k1).drop 5).all (f89 9) = true := by decide +kernel
lemma o89s3s1 : (o89s3k1).all (f89 9) = true :=
  all_first o89s3k1 (f89 9) 5 o89s3s1_0 o89s3s1_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s3_1 : (((o89k3).drop 4).take 1).all (f89 10) = true :=
  expand_refute 33554431 26983875 6570556 m89 g89 7 (((o89k3).drop 4).take 1) (by decide +kernel) o89s3s1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s3_2 : (((o89k3).drop 5).take 3).all (f89 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s3_3 : (((o89k3).drop 8).take 2).all (f89 10) = true := by decide +kernel
def o89s3k4 : List St := (((o89k3).drop 10).take 1).flatMap (kidsL 33554431 m89 g89 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s3s4_0 : ((o89s3k4).take 10).all (f89 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s3s4_1 : ((o89s3k4).drop 10).all (f89 9) = true := by decide +kernel
lemma o89s3s4 : (o89s3k4).all (f89 9) = true :=
  all_first o89s3k4 (f89 9) 10 o89s3s4_0 o89s3s4_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s3_4 : (((o89k3).drop 10).take 1).all (f89 10) = true :=
  expand_refute 33554431 26983875 6570556 m89 g89 7 (((o89k3).drop 10).take 1) (by decide +kernel) o89s3s4
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s3_5 : ((o89k3).drop 11).all (f89 10) = true := by decide +kernel
lemma o89s3 : (o89k3).all (f89 10) = true :=
  all_first o89k3 (f89 10) 4 o89s3_0 (all_next o89k3 (f89 10) 4 1 o89s3_1 (all_next o89k3 (f89 10) 5 3 o89s3_2 (all_next o89k3 (f89 10) 8 2 o89s3_3 (all_next o89k3 (f89 10) 10 1 o89s3_4 o89s3_5))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89_3 : (((r89).drop 3).take 1).all (f89 11) = true :=
  expand_refute 33554431 26983875 6570556 m89 g89 8 (((r89).drop 3).take 1) (by decide +kernel) o89s3
def o89k4 : List St := (((r89).drop 4).take 1).flatMap (kidsL 33554431 m89 g89 10)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s4_0 : ((o89k4).take 4).all (f89 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s4_1 : (((o89k4).drop 4).take 3).all (f89 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s4_2 : (((o89k4).drop 7).take 2).all (f89 10) = true := by decide +kernel
def o89s4k3 : List St := (((o89k4).drop 9).take 1).flatMap (kidsL 33554431 m89 g89 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s4s3_0 : ((o89s4k3).take 4).all (f89 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s4s3_1 : (((o89s4k3).drop 4).take 5).all (f89 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s4s3_2 : (((o89s4k3).drop 9).take 3).all (f89 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s4s3_3 : ((o89s4k3).drop 12).all (f89 9) = true := by decide +kernel
lemma o89s4s3 : (o89s4k3).all (f89 9) = true :=
  all_first o89s4k3 (f89 9) 4 o89s4s3_0 (all_next o89s4k3 (f89 9) 4 5 o89s4s3_1 (all_next o89s4k3 (f89 9) 9 3 o89s4s3_2 o89s4s3_3))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s4_3 : (((o89k4).drop 9).take 1).all (f89 10) = true :=
  expand_refute 33554431 26983875 6570556 m89 g89 7 (((o89k4).drop 9).take 1) (by decide +kernel) o89s4s3
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s4_4 : (((o89k4).drop 10).take 1).all (f89 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s4_5 : (((o89k4).drop 11).take 4).all (f89 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s4_6 : ((o89k4).drop 15).all (f89 10) = true := by decide +kernel
lemma o89s4 : (o89k4).all (f89 10) = true :=
  all_first o89k4 (f89 10) 4 o89s4_0 (all_next o89k4 (f89 10) 4 3 o89s4_1 (all_next o89k4 (f89 10) 7 2 o89s4_2 (all_next o89k4 (f89 10) 9 1 o89s4_3 (all_next o89k4 (f89 10) 10 1 o89s4_4 (all_next o89k4 (f89 10) 11 4 o89s4_5 o89s4_6)))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89_4 : (((r89).drop 4).take 1).all (f89 11) = true :=
  expand_refute 33554431 26983875 6570556 m89 g89 8 (((r89).drop 4).take 1) (by decide +kernel) o89s4
def o89k5 : List St := ((r89).drop 5).flatMap (kidsL 33554431 m89 g89 10)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s5_0 : ((o89k5).take 4).all (f89 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s5_1 : (((o89k5).drop 4).take 1).all (f89 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s5_2 : (((o89k5).drop 5).take 8).all (f89 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s5_3 : (((o89k5).drop 13).take 2).all (f89 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s5_4 : (((o89k5).drop 15).take 3).all (f89 10) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s5_5 : (((o89k5).drop 18).take 1).all (f89 10) = true := by decide +kernel
def o89s5k6 : List St := (((o89k5).drop 19).take 1).flatMap (kidsL 33554431 m89 g89 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s5s6_0 : ((o89s5k6).take 19).all (f89 9) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s5s6_1 : ((o89s5k6).drop 19).all (f89 9) = true := by decide +kernel
lemma o89s5s6 : (o89s5k6).all (f89 9) = true :=
  all_first o89s5k6 (f89 9) 19 o89s5s6_0 o89s5s6_1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s5_6 : (((o89k5).drop 19).take 1).all (f89 10) = true :=
  expand_refute 33554431 26983875 6570556 m89 g89 7 (((o89k5).drop 19).take 1) (by decide +kernel) o89s5s6
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89s5_7 : ((o89k5).drop 20).all (f89 10) = true := by decide +kernel
lemma o89s5 : (o89k5).all (f89 10) = true :=
  all_first o89k5 (f89 10) 4 o89s5_0 (all_next o89k5 (f89 10) 4 1 o89s5_1 (all_next o89k5 (f89 10) 5 8 o89s5_2 (all_next o89k5 (f89 10) 13 2 o89s5_3 (all_next o89k5 (f89 10) 15 3 o89s5_4 (all_next o89k5 (f89 10) 18 1 o89s5_5 (all_next o89k5 (f89 10) 19 1 o89s5_6 o89s5_7))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in lemma o89_5 : ((r89).drop 5).all (f89 11) = true :=
  expand_refute 33554431 26983875 6570556 m89 g89 8 ((r89).drop 5) (by decide +kernel) o89s5
lemma o89 : (r89).all (f89 11) = true :=
  all_first r89 (f89 11) 1 o89_0 (all_next r89 (f89 11) 1 1 o89_1 (all_next r89 (f89 11) 2 1 o89_2 (all_next r89 (f89 11) 3 1 o89_3 (all_next r89 (f89 11) 4 1 o89_4 o89_5))))
lemma main_refute : SubRefute CELL_FULL 11 := prove_submat c89 (ball_cons s79 (ball_cons s62 (ball_cons s87 (ball_cons s64 (ball_cons s86 (ball_cons s83 (ball_cons s80 (ball_cons s67 (ball_cons s36 (ball_cons s88 (ball_cons s68 (ball_cons s61 (ball_cons s77 (ball_cons s85 (ball_cons s84 (ball_cons s25 (ball_cons s26 (ball_cons s13 ball_nil)))))))))))))))))) o89

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 5) (v : Fin 5) => (26983875 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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
end PEqualNP.Outside.V_meta_124053__k12_aux

namespace PEqualNP.Outside.V_meta_124053__k12.Wit
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 9]⟩,
      ⟨GateOp.or, [1, 8]⟩,
      ⟨GateOp.or, [3, 5]⟩,
      ⟨GateOp.not, [11]⟩,
      ⟨GateOp.or, [12, 10]⟩,
      ⟨GateOp.or, [12, 4]⟩,
      ⟨GateOp.and, [13, 15]⟩,
      ⟨GateOp.or, [6, 16]⟩,
      ⟨GateOp.or, [14, 16]⟩,
      ⟨GateOp.and, [14, 17]⟩,
      ⟨GateOp.not, [18]⟩,
      ⟨GateOp.or, [19, 20]⟩], 21⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by decide

end PEqualNP.Outside.V_meta_124053__k12.Wit

open PEqualNP.Outside.V_meta_124053__k12.Wit in
theorem PEqualNP.Outside.V_meta_124053__k12 : (
(∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983875 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983875 (5 * i.val + j.val)) C →
  12 ≤ C.size)
    ) := by
  refine ⟨⟨wit, legal, earlier, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124053__k12_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    (by omega) hr
