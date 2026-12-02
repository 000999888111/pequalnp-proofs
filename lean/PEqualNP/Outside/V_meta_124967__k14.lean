import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124967__k14_aux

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

abbrev W := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev W.tt (w : W) : ℕ := w.1
abbrev W.lo (w : W) : ℕ := w.2.1
abbrev W.hi (w : W) : ℕ := w.2.2.1
abbrev W.s0 (w : W) : ℕ := w.2.2.2.1
abbrev W.s1 (w : W) : ℕ := w.2.2.2.2.1
abbrev W.a (w : W) : ℕ := w.2.2.2.2.2.1
abbrev W.b (w : W) : ℕ := w.2.2.2.2.2.2.1
abbrev W.c (w : W) : ℕ := w.2.2.2.2.2.2.2

abbrev St := ℕ × ℕ × List W
abbrev St.ls (w : St) : ℕ := w.1
abbrev St.pz (w : St) : ℕ := w.2.1
abbrev St.ws (w : St) : List W := w.2.2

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

def bOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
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

def uOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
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
  unfold bOne bOneL bOneG kidsBOne rOfW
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
  unfold uOne uOneL uOneG kidsUOne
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
  (w.tt &&& M = w.tt) ∧
  (w.lo = loOf pairs w.tt) ∧
  (w.hi = hiOf pairs w.tt) ∧
  (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  (bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)) ∧
  (bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)) ∧
  (w.c = w.a ||| w.b)
lemma WWF.sub {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.tt &&& M = w.tt := h.1
lemma WWF.hlo {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.lo = loOf pairs w.tt := h.2.1
lemma WWF.hhi {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.hi = hiOf pairs w.tt := h.2.2.1
lemma WWF.hs1 {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.s1 = w.lo ^^^ w.hi := h.2.2.2.1
lemma WWF.hs0 {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.s0 = w.lo &&& w.s1 := h.2.2.2.2.1
lemma WWF.ha {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) := h.2.2.2.2.2.1
lemma WWF.hb {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := h.2.2.2.2.2.2.1
lemma WWF.hc {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.c = w.a ||| w.b := h.2.2.2.2.2.2.2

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
  · change (M ^^^ a.tt) &&& M = M ^^^ a.tt
    apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · change a.s1 = ((2 ^ pairs.length - 1) ^^^ a.lo) ^^^ ((2 ^ pairs.length - 1) ^^^ a.hi)
    rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · change a.hi &&& a.s1 = ((2 ^ pairs.length - 1) ^^^ a.lo) &&& a.s1
    rw [ha.hs1, ha.hlo, ha.hhi]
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
    exact ⟨Nat.pow_pos (by decide : 0 < 64), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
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
def TARGET_FULL : ℕ := 19115221260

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
lemma hGOAL_eq : enc (allCells.map (fun p => (19115221260 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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

theorem subRefuteFrom_all {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M INP_ALL k := h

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

theorem ball_full (am : ℕ) {lanes : List (ℕ × ℕ)} (h : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1)) :
    ∀ p ∈ lanes, SubRefuteFrom p.1 (inpA am) (p.2 - 1) :=
  fun p hp => subRefuteFrom_of_full am (h p hp)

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
  Nat.ble K 13 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (18 + K)) &&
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
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 18 + K := by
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

theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) hchk hL hRoots

def checkNodeS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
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
    Nat.ble 1 p.2 && Nat.ble p.2 (18 + K))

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

theorem prove_submatS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes INP_ALL).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) (checkNodeA_mk hchk) hL hRoots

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

abbrev L0 : List (ℕ × ℕ) := []
abbrev I0 : List W := mkInpwA 13844532 5439492 L0 (inpA 4091)
abbrev f0 (k : ℕ) (s : St) : Bool := !noptF 13844532 5439492 8405040 1048575 0 k s.ls s.pz s.ws
abbrev r0 : List St := (I0.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0 : checkNodeS 13844532 5439492 8405040 1048575 0 0 6 L0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o0 : r0.all (f0 6) = true := by decide +kernel
lemma s0 : SubRefuteFrom 13844532 (inpA 4091) 6 := prove_submatAS c0 ball_nil o0
abbrev L1 : List (ℕ × ℕ) := [(13844532,7)]
abbrev I1 : List W := mkInpwA 55848419380 17185308676 L1 (inpA 4091)
abbrev f1 (k : ℕ) (s : St) : Bool := !noptF 55848419380 17185308676 38663110704 68719476735 32 k s.ls s.pz s.ws
abbrev r1 : List St := (I1.sublists.filter (okRoot 68719476735 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1 : checkNodeS 55848419380 17185308676 38663110704 68719476735 32 32 7 L1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1 : r1.all (f1 7) = true := by decide +kernel
lemma s1 : SubRefuteFrom 55848419380 (inpA 4091) 7 := prove_submatAS c1 (bc s0 ball_nil) o1
abbrev L2 : List (ℕ × ℕ) := [(13844532,7)]
abbrev I2 : List W := mkInpwA 14110773 5439492 L2 (inpA 4091)
abbrev f2 (k : ℕ) (s : St) : Bool := !noptF 14110773 5439492 8671281 34359738367 32 k s.ls s.pz s.ws
abbrev r2 : List St := (I2.sublists.filter (okRoot 34359738367 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2 : checkNodeS 14110773 5439492 8671281 34359738367 32 32 7 L2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o2 : r2.all (f2 7) = true := by decide +kernel
lemma s2 : SubRefuteFrom 14110773 (inpA 4091) 7 := prove_submatAS c2 (bc s0 ball_nil) o2
abbrev L3 : List (ℕ × ℕ) := []
abbrev I3 : List W := mkInpwA 10649640 131080 L3 (inpA 4091)
abbrev f3 (k : ℕ) (s : St) : Bool := !noptF 10649640 131080 10518560 255 0 k s.ls s.pz s.ws
abbrev r3 : List St := (I3.sublists.filter (okRoot 255 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c3 : checkNodeS 10649640 131080 10518560 255 0 0 4 L3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o3 : r3.all (f3 4) = true := by decide +kernel
lemma s3 : SubRefuteFrom 10649640 (inpA 4091) 4 := prove_submatAS c3 ball_nil o3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s4 : SubRefuteFrom 35433615393 (inpA 4091) 4 := transportA [(34,35),(33,35),(32,35),(31,35),(29,35),(28,30),(27,35),(26,30),(25,35),(24,30),(23,35),(22,30),(21,30),(14,15),(13,14),(12,13),(5,35),(3,30),(2,3),(1,2),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s3
abbrev L5 : List (ℕ × ℕ) := [(35433615393,5)]
abbrev I5 : List W := mkInpwA 35442266145 1073872896 L5 (inpA 4091)
abbrev f5 (k : ℕ) (s : St) : Bool := !noptF 35442266145 1073872896 34368393249 4095 32 k s.ls s.pz s.ws
abbrev r5 : List St := (I5.sublists.filter (okRoot 4095 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5 : checkNodeS 35442266145 1073872896 34368393249 4095 32 32 5 L5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o5 : r5.all (f5 5) = true := by decide +kernel
lemma s5 : SubRefuteFrom 35442266145 (inpA 4091) 5 := prove_submatAS c5 (bc s4 ball_nil) o5
abbrev L6 : List (ℕ × ℕ) := []
abbrev I6 : List W := mkInpwA 58254 8460 L6 INP_ALL
abbrev f6 (k : ℕ) (s : St) : Bool := !noptF 58254 8460 49794 1048575 0 k s.ls s.pz s.ws
abbrev r6 : List St := (I6.sublists.filter (okRoot 1048575 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6 : checkNodeS 58254 8460 49794 1048575 0 0 5 L6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o6 : r6.all (f6 5) = true := by decide +kernel
lemma s6 : SubRefuteFrom 58254 INP_ALL 5 := prove_submatAS c6 ball_nil o6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s7 : SubRefuteFrom 22548664341 INP_ALL 5 := transportA [(33,34),(32,34),(31,32),(30,34),(29,30),(28,32),(27,34),(26,30),(25,32),(24,34),(23,30),(22,32),(21,34),(20,30),(19,32),(18,34),(17,30),(16,30),(15,32),(14,30),(13,34),(11,16),(10,14),(9,12),(8,16),(7,14),(4,30),(3,30),(2,34),(1,32),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s6
abbrev L8 : List (ℕ × ℕ) := []
abbrev I8 : List W := mkInpwA 39728599077 1073872900 L8 (inpA 4091)
abbrev f8 (k : ℕ) (s : St) : Bool := !noptF 39728599077 1073872900 38654726177 262143 0 k s.ls s.pz s.ws
abbrev r8 : List St := (I8.sublists.filter (okRoot 262143 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8 : checkNodeS 39728599077 1073872900 38654726177 262143 0 0 5 L8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o8 : r8.all (f8 5) = true := by decide +kernel
lemma s8 : SubRefuteFrom 39728599077 (inpA 4091) 5 := prove_submatAS c8 ball_nil o8
abbrev L9 : List (ℕ × ℕ) := []
abbrev I9 : List W := mkInpwA 39738298368 1074921472 L9 (inpA 4091)
abbrev f9 (k : ℕ) (s : St) : Bool := !noptF 39738298368 1074921472 38663376896 262143 0 k s.ls s.pz s.ws
abbrev r9 : List St := (I9.sublists.filter (okRoot 262143 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c9 : checkNodeS 39738298368 1074921472 38663376896 262143 0 0 5 L9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o9 : r9.all (f9 5) = true := by decide +kernel
lemma s9 : SubRefuteFrom 39738298368 (inpA 4091) 5 := prove_submatAS c9 ball_nil o9
abbrev L10 : List (ℕ × ℕ) := []
abbrev I10 : List W := mkInpwA 13844480 5439488 L10 (inpA 4091)
abbrev f10 (k : ℕ) (s : St) : Bool := !noptF 13844480 5439488 8404992 255 0 k s.ls s.pz s.ws
abbrev r10 : List St := (I10.sublists.filter (okRoot 255 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c10 : checkNodeS 13844480 5439488 8404992 255 0 0 4 L10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o10 : r10.all (f10 4) = true := by decide +kernel
lemma s10 : SubRefuteFrom 13844480 (inpA 4091) 4 := prove_submatAS c10 ball_nil o10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s11 : SubRefuteFrom 52613550080 (inpA 4091) 4 := transportA [(34,35),(33,34),(32,35),(31,34),(29,35),(28,34),(27,30),(26,35),(25,34),(24,30),(23,35),(22,34),(21,30),(20,30),(13,14),(12,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10
abbrev L12 : List (ℕ × ℕ) := [(55848419380,8),(14110773,8),(35442266145,6),(22548664341,6),(39728599077,6),(39738298368,6),(52613550080,5)]
abbrev I12 : List W := mkInpwA 56922427445 18259050500 L12 (inpA 4091)
abbrev f12 (k : ℕ) (s : St) : Bool := !noptF 56922427445 18259050500 38663376945 0x7fffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev r12 : List St := (I12.sublists.filter (okRoot 0x7fffffffffffffff 0x20820820820 0x248e38e3861 9)).map (fun l => ⟨0, Nat.sub 0x248e38e3861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c12 : checkNodeS 56922427445 18259050500 38663376945 0x7fffffffffffffff 0x20820820820 0x248e38e3861 9 L12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j12_0 : (r12.take 1).all (f12 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j12_1 : ((r12.drop 1).take 2).all (f12 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j12_2 : ((r12.drop 3).take 1).all (f12 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j12_3 : (r12.drop 4).all (f12 9) = true := by decide +kernel
lemma o12 : r12.all (f12 9) = true :=
  all_first r12 (f12 9) 1 j12_0 (all_next r12 (f12 9) 1 2 j12_1 (all_next r12 (f12 9) 3 1 j12_2 j12_3))
lemma s12 : SubRefuteFrom 56922427445 (inpA 4091) 9 := prove_submatAS c12 (bc s1 (bc s2 (bc s5 (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s7)) (bc s8 (bc s9 (bc s11 ball_nil))))))) o12
abbrev L13 : List (ℕ × ℕ) := []
abbrev I13 : List W := mkInpwA 3727374 1581068 L13 INP_ALL
abbrev f13 (k : ℕ) (s : St) : Bool := !noptF 3727374 1581068 2146306 1048575 0 k s.ls s.pz s.ws
abbrev r13 : List St := (I13.sublists.filter (okRoot 1048575 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c13 : checkNodeS 3727374 1581068 2146306 1048575 0 0 5 L13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o13 : r13.all (f13 5) = true := by decide +kernel
lemma s13 : SubRefuteFrom 3727374 INP_ALL 5 := prove_submatAS c13 ball_nil o13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s14 : SubRefuteFrom 10117158 INP_ALL 5 := transportA [(22,23),(21,23),(19,20),(16,17),(15,17),(5,17),(4,17),(3,17),(2,13),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s15 : SubRefuteFrom 11182122 INP_ALL 5 := transportA [(22,23),(21,23),(20,21),(18,23),(17,19),(16,21),(15,17),(14,15),(13,17),(12,23),(11,19),(10,21),(9,23),(8,19),(7,21),(5,13),(4,13),(3,17),(2,13),(1,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s16 : SubRefuteFrom 11714604 INP_ALL 5 := transportA [(22,23),(20,23),(19,20),(18,21),(17,20),(16,23),(13,17),(12,21),(11,20),(10,23),(9,21),(8,20),(7,23),(4,5),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s6
abbrev L17 : List (ℕ × ℕ) := [(10117158,6),(11182122,6),(11714604,6),(3727374,6)]
abbrev I17 : List W := mkInpwA 12247086 1712140 L17 INP_ALL
abbrev f17 (k : ℕ) (s : St) : Bool := !noptF 12247086 1712140 10534946 68719476735 8521760 k s.ls s.pz s.ws
abbrev r17 : List St := (I17.sublists.filter (okRoot 68719476735 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c17 : checkNodeS 12247086 1712140 10534946 68719476735 8521760 8788065 7 L17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o17 : r17.all (f17 7) = true := by decide +kernel
lemma s17 : SubRefuteFrom 12247086 INP_ALL 7 := prove_submatAS c17 (bc s14 (bc s15 (bc s16 (bc s13 ball_nil)))) o17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s18 : SubRefuteFrom 15974460 INP_ALL 7 := transportA [(19,22),(13,16),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s17
abbrev L19 : List (ℕ × ℕ) := []
abbrev I19 : List W := mkInpwA 11714604 1179660 L19 (inpA 4091)
abbrev f19 (k : ℕ) (s : St) : Bool := !noptF 11714604 1179660 10534944 1048575 0 k s.ls s.pz s.ws
abbrev r19 : List St := (I19.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c19 : checkNodeS 11714604 1179660 10534944 1048575 0 0 6 L19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o19 : r19.all (f19 6) = true := by decide +kernel
lemma s19 : SubRefuteFrom 11714604 (inpA 4091) 6 := prove_submatAS c19 ball_nil o19
abbrev L20 : List (ℕ × ℕ) := [(11714604,7)]
abbrev I20 : List W := mkInpwA 47256354860 1179660 L20 (inpA 4091)
abbrev f20 (k : ℕ) (s : St) : Bool := !noptF 47256354860 1179660 47255175200 4294967295 32 k s.ls s.pz s.ws
abbrev r20 : List St := (I20.sublists.filter (okRoot 4294967295 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c20 : checkNodeS 47256354860 1179660 47255175200 4294967295 32 32 7 L20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o20 : r20.all (f20 7) = true := by decide +kernel
lemma s20 : SubRefuteFrom 47256354860 (inpA 4091) 7 := prove_submatAS c20 (bc s19 ball_nil) o20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s21 : SubRefuteFrom 116508 INP_ALL 5 := transportA [(13,16),(7,10),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s6
abbrev L22 : List (ℕ × ℕ) := [(116508,6)]
abbrev I22 : List W := mkInpwA 124830 73996 L22 INP_ALL
abbrev f22 (k : ℕ) (s : St) : Bool := !noptF 124830 73996 50834 34359738367 32 k s.ls s.pz s.ws
abbrev r22 : List St := (I22.sublists.filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c22 : checkNodeS 124830 73996 50834 34359738367 32 32 6 L22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o22 : r22.all (f22 6) = true := by decide +kernel
lemma s22 : SubRefuteFrom 124830 INP_ALL 6 := prove_submatAS c22 (bc s21 ball_nil) o22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s23 : SubRefuteFrom 64424755260 INP_ALL 6 := transportA [(34,35),(33,35),(32,34),(31,32),(30,33),(29,35),(28,34),(27,32),(26,33),(25,35),(24,34),(23,32),(22,33),(21,35),(20,34),(19,32),(18,33),(17,35),(16,17),(14,15),(13,16),(12,34),(11,32),(10,33),(9,35),(8,34),(7,32),(5,14),(4,15),(3,17),(2,16),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s24 : SubRefuteFrom 7454748 INP_ALL 5 := transportA [(19,22),(13,16),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s13
abbrev L25 : List (ℕ × ℕ) := [(52613550080,5)]
abbrev I25 : List W := mkInpwA 52626395136 18258001920 L25 (inpA 4091)
abbrev f25 (k : ℕ) (s : St) : Bool := !noptF 52626395136 18258001920 34368393216 1048575 32 k s.ls s.pz s.ws
abbrev r25 : List St := (I25.sublists.filter (okRoot 1048575 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c25 : checkNodeS 52626395136 18258001920 34368393216 1048575 32 32 5 L25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o25 : r25.all (f25 5) = true := by decide +kernel
lemma s25 : SubRefuteFrom 52626395136 (inpA 4091) 5 := prove_submatAS c25 (bc s11 ball_nil) o25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s26 : SubRefuteFrom 55848419328 (inpA 4091) 5 := transportA [(31,32),(30,32),(23,35),(22,34),(20,32),(19,32),(18,32),(13,14),(12,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s27 : SubRefuteFrom 60129771576 INP_ALL 5 := transportA [(33,35),(32,33),(31,34),(30,35),(29,33),(28,34),(27,35),(26,33),(25,34),(24,35),(23,33),(22,34),(21,35),(20,33),(19,34),(18,35),(17,34),(16,33),(15,16),(14,15),(13,17),(12,35),(11,34),(10,33),(9,35),(8,34),(7,33),(5,16),(4,15),(3,17),(2,16),(1,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s6
abbrev L28 : List (ℕ × ℕ) := [(15974460,8),(47256354860,8),(13844532,7),(64424755260,7),(7454748,6),(55848419328,6),(60129771576,6)]
abbrev I28 : List W := mkInpwA 64440483900 17185308684 L28 (inpA 4091)
abbrev f28 (k : ℕ) (s : St) : Bool := !noptF 64440483900 17185308684 47255175216 0x7fffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev r28 : List St := (I28.sublists.filter (okRoot 0x7fffffffffffffff 0x20820820820 0x238e38a2861 9)).map (fun l => ⟨0, Nat.sub 0x238e38a2861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c28 : checkNodeS 64440483900 17185308684 47255175216 0x7fffffffffffffff 0x20820820820 0x238e38a2861 9 L28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j28_0 : (r28.take 1).all (f28 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j28_1 : ((r28.drop 1).take 1).all (f28 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j28_2 : ((r28.drop 2).take 1).all (f28 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j28_3 : ((r28.drop 3).take 1).all (f28 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j28_4 : (r28.drop 4).all (f28 9) = true := by decide +kernel
lemma o28 : r28.all (f28 9) = true :=
  all_first r28 (f28 9) 1 j28_0 (all_next r28 (f28 9) 1 1 j28_1 (all_next r28 (f28 9) 2 1 j28_2 (all_next r28 (f28 9) 3 1 j28_3 j28_4)))
lemma s28 : SubRefuteFrom 64440483900 (inpA 4091) 9 := prove_submatAS c28 (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s18)) (bc s20 (bc s0 (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s23)) (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s24)) (bc s26 (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s27)) ball_nil))))))) o28
abbrev L29 : List (ℕ × ℕ) := [(56922427445,10),(64440483900,10)]
abbrev I29 : List W := mkInpwA 65514491965 18259050508 L29 (inpA 4091)
abbrev f29 (k : ℕ) (s : St) : Bool := !noptF 65514491965 18259050508 47255441457 0xffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev r29 : List St := (I29.sublists.filter (okRoot 0xffffffffffffffffffffffff 2080 2080 10)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c29 : checkNodeS 65514491965 18259050508 47255441457 0xffffffffffffffffffffffff 2080 2080 10 L29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o29 : r29.all (f29 10) = true := by decide +kernel
lemma s29 : SubRefuteFrom 65514491965 (inpA 4091) 10 := prove_submatAS c29 (bc s12 (bc s28 ball_nil)) o29
abbrev L30 : List (ℕ × ℕ) := [(65514491965,11)]
abbrev I30 : List W := mkInpwA 66537902141 19081134092 L30 (inpA 4091)
abbrev f30 (k : ℕ) (s : St) : Bool := !noptF 66537902141 19081134092 47456768049 0x3ffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev r30 : List St := (I30.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 32 32 11)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30 : checkNodeS 66537902141 19081134092 47456768049 0x3ffffffffffffffffffffffffffffffffffffff 32 32 11 L30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o30 : r30.all (f30 11) = true := by decide +kernel
lemma s30 : SubRefuteFrom 66537902141 (inpA 4091) 11 := prove_submatAS c30 (bc s29 ball_nil) o30
abbrev L31 : List (ℕ × ℕ) := [(66537902141,12)]
abbrev I31 : List W := mkInpwA 68719476735 19115221260 L31 (inpA 2043)
abbrev f31 (k : ℕ) (s : St) : Bool := !noptF 68719476735 19115221260 49604255475 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev r31 : List St := (I31.sublists.filter (okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c31 : checkNodeS 68719476735 19115221260 49604255475 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 L31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o31 : r31.all (f31 13) = true := by decide +kernel
lemma s31 : SubRefuteFrom 68719476735 (inpA 2043) 13 := prove_submatAS c31 (bc (subRefuteFrom_mono (by decide +kernel) s30) ball_nil) o31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s32 : SubRefuteFrom 15032443790 (inpA 4091) 7 := transportA [(34,35),(31,34),(22,23),(20,22),(19,22),(18,21),(17,19),(16,20),(13,19),(12,18),(11,17),(10,16),(9,12),(8,11),(7,10),(4,5),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s33 : SubRefuteFrom 58254 (inpA 4091) 6 := transportA [(22,23),(20,22),(19,22),(18,21),(17,19),(16,20),(13,19),(12,18),(11,17),(10,16),(9,12),(8,11),(7,10),(4,5),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s34 : SubRefuteFrom 116508 (inpA 4091) 6 := transportA [(22,23),(19,22),(18,21),(17,20),(16,20),(13,19),(12,18),(11,17),(10,13),(9,12),(8,11),(4,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s19
abbrev L35 : List (ℕ × ℕ) := []
abbrev I35 : List W := mkInpwA 9584676 1179652 L35 (inpA 4091)
abbrev f35 (k : ℕ) (s : St) : Bool := !noptF 9584676 1179652 8405024 511 0 k s.ls s.pz s.ws
abbrev r35 : List St := (I35.sublists.filter (okRoot 511 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35 : checkNodeS 9584676 1179652 8405024 511 0 0 4 L35 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o35 : r35.all (f35 4) = true := by decide +kernel
lemma s35 : SubRefuteFrom 9584676 (inpA 4091) 4 := prove_submatAS c35 ball_nil o35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s36 : SubRefuteFrom 24966 (inpA 4091) 4 := transportA [(22,23),(21,22),(20,21),(19,21),(18,20),(16,19),(15,18),(13,17),(12,16),(11,15),(10,12),(9,11),(8,10),(7,9),(4,5),(3,4),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s37 : SubRefuteFrom 99864 (inpA 4091) 4 := transportA [(22,23),(20,22),(19,21),(18,20),(17,19),(16,19),(14,18),(13,17),(12,14),(11,13),(10,12),(9,11),(4,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s3
abbrev L38 : List (ℕ × ℕ) := [(58254,7),(116508,7),(24966,5),(99864,5)]
abbrev I38 : List W := mkInpwA 124830 73996 L38 (inpA 4091)
abbrev f38 (k : ℕ) (s : St) : Bool := !noptF 124830 73996 50834 34359738367 8521760 k s.ls s.pz s.ws
abbrev r38 : List St := (I38.sublists.filter (okRoot 34359738367 8521760 9054240 7)).map (fun l => ⟨0, Nat.sub 9054240 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c38 : checkNodeS 124830 73996 50834 34359738367 8521760 9054240 7 L38 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o38 : r38.all (f38 7) = true := by decide +kernel
lemma s38 : SubRefuteFrom 124830 (inpA 4091) 7 := prove_submatAS c38 (bc s33 (bc s34 (bc s36 (bc s37 ball_nil)))) o38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s39 : SubRefuteFrom 23622410262 INP_ALL 5 := transportA [(33,34),(32,34),(31,32),(30,31),(29,34),(28,32),(27,31),(26,34),(25,32),(24,31),(23,34),(22,32),(21,31),(20,34),(19,32),(18,31),(17,34),(16,32),(15,16),(14,16),(13,16),(12,31),(11,34),(10,32),(9,31),(8,34),(7,32),(4,13),(3,13),(2,16),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s40 : SubRefuteFrom 23622411648 INP_ALL 5 := transportA [(33,34),(31,32),(30,34),(29,31),(28,32),(27,34),(26,31),(25,32),(24,34),(23,31),(22,32),(21,34),(20,31),(19,32),(18,34),(17,31),(16,31),(15,32),(13,34),(12,13),(11,16),(10,14),(9,31),(8,34),(7,32),(6,13),(5,16),(4,14),(3,13),(2,16),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s41 : SubRefuteFrom 27917393946 INP_ALL 5 := transportA [(32,34),(31,33),(30,31),(29,34),(28,33),(27,31),(26,34),(25,33),(24,31),(23,34),(22,33),(21,31),(20,34),(19,33),(18,31),(17,34),(16,33),(14,16),(12,31),(11,34),(10,33),(9,31),(8,34),(7,33),(4,16),(3,13),(2,16),(1,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s6
abbrev L42 : List (ℕ × ℕ) := [(15032443790,8),(124830,8),(116508,7),(23622410262,6),(23622411648,6),(27917393946,6),(24966,5),(99864,5)]
abbrev I42 : List W := mkInpwA 32212379550 17179943180 L42 (inpA 4091)
abbrev f42 (k : ℕ) (s : St) : Bool := !noptF 32212379550 17179943180 15032436370 0xfffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev r42 : List St := (I42.sublists.filter (okRoot 0xfffffffffffffff 0x820820820820 0x9248e38e2861 9)).map (fun l => ⟨0, Nat.sub 0x9248e38e2861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c42 : checkNodeS 32212379550 17179943180 15032436370 0xfffffffffffffff 0x820820820820 0x9248e38e2861 9 L42 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j42_0 : (r42.take 1).all (f42 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j42_1 : ((r42.drop 1).take 1).all (f42 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j42_2 : ((r42.drop 2).take 1).all (f42 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j42_3 : ((r42.drop 3).take 1).all (f42 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j42_4 : (r42.drop 4).all (f42 9) = true := by decide +kernel
lemma o42 : r42.all (f42 9) = true :=
  all_first r42 (f42 9) 1 j42_0 (all_next r42 (f42 9) 1 1 j42_1 (all_next r42 (f42 9) 2 1 j42_2 (all_next r42 (f42 9) 3 1 j42_3 j42_4)))
lemma s42 : SubRefuteFrom 32212379550 (inpA 4091) 9 := prove_submatAS c42 (bc s32 (bc s38 (bc s34 (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s39)) (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s40)) (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s41)) (bc s36 (bc s37 ball_nil)))))))) o42
abbrev L43 : List (ℕ × ℕ) := [(47256354860,8)]
abbrev I43 : List W := mkInpwA 48330362925 1074921484 L43 (inpA 4091)
abbrev f43 (k : ℕ) (s : St) : Bool := !noptF 48330362925 1074921484 47255441441 0x7fffffffffffff 32 k s.ls s.pz s.ws
abbrev r43 : List St := (I43.sublists.filter (okRoot 0x7fffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c43 : checkNodeS 48330362925 1074921484 47255441441 0x7fffffffffffff 32 32 8 L43 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o43 : r43.all (f43 8) = true := by decide +kernel
lemma s43 : SubRefuteFrom 48330362925 (inpA 4091) 8 := prove_submatAS c43 (bc s20 ball_nil) o43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s44 : SubRefuteFrom 16106189775 (inpA 4091) 8 := transportA [(34,35),(31,34),(22,23),(20,21),(19,22),(17,20),(16,21),(13,20),(11,19),(10,18),(9,17),(8,16),(7,11),(6,10),(4,5),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s45 : SubRefuteFrom 251719695 INP_ALL 6 := transportA [(26,27),(23,26),(22,27),(21,25),(20,24),(19,26),(18,27),(17,25),(16,24),(15,27),(14,26),(13,25),(12,13),(11,14),(10,15),(9,12),(8,13),(7,14),(4,27),(3,24),(2,25),(1,26),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s46 : SubRefuteFrom 688033833 INP_ALL 5 := transportA [(28,29),(27,29),(26,27),(25,29),(23,27),(22,29),(21,24),(20,27),(19,29),(18,24),(16,27),(15,27),(14,29),(13,24),(11,17),(10,15),(9,12),(8,17),(7,15),(5,29),(4,29),(3,24),(2,29),(1,27),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s6
abbrev L47 : List (ℕ × ℕ) := [(688033833,6)]
abbrev I47 : List W := mkInpwA 698781737 553779208 L47 (inpA 4091)
abbrev f47 (k : ℕ) (s : St) : Bool := !noptF 698781737 553779208 145002529 4294967295 32 k s.ls s.pz s.ws
abbrev r47 : List St := (I47.sublists.filter (okRoot 4294967295 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c47 : checkNodeS 698781737 553779208 145002529 4294967295 32 32 6 L47 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o47 : r47.all (f47 6) = true := by decide +kernel
lemma s47 : SubRefuteFrom 698781737 (inpA 4091) 6 := prove_submatAS c47 (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s46)) ball_nil) o47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s48 : SubRefuteFrom 184595147 (inpA 4091) 6 := transportA [(28,29),(26,28),(25,26),(22,23),(20,22),(19,21),(17,18),(16,20),(14,19),(13,18),(11,17),(10,16),(9,14),(8,11),(7,10),(6,8),(4,5),(2,4),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s49 : SubRefuteFrom 117469632 INP_ALL 5 := transportA [(25,26),(23,25),(22,26),(21,24),(20,25),(19,26),(18,24),(17,25),(16,26),(15,24),(11,25),(10,26),(9,12),(8,13),(7,14),(6,24),(5,25),(4,26),(3,24),(2,25),(1,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s6
abbrev L50 : List (ℕ × ℕ) := [(58254,7),(251719695,7),(184595147,7),(117469632,6)]
abbrev I50 : List W := mkInpwA 251720655 50340108 L50 (inpA 4091)
abbrev f50 (k : ℕ) (s : St) : Bool := !noptF 251720655 50340108 201380547 0xfffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev r50 : List St := (I50.sublists.filter (okRoot 0xfffffffffffffff 8521760 9050209 8)).map (fun l => ⟨0, Nat.sub 9050209 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c50 : checkNodeS 251720655 50340108 201380547 0xfffffffffffffff 8521760 9050209 8 L50 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o50 : r50.all (f50 8) = true := by decide +kernel
lemma s50 : SubRefuteFrom 251720655 (inpA 4091) 8 := prove_submatAS c50 (bc s33 (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s45)) (bc s48 (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s49)) ball_nil)))) o50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s51 : SubRefuteFrom 31138633565 (inpA 4091) 8 := transportA [(33,34),(31,33),(30,32),(29,34),(28,30),(27,33),(26,32),(25,34),(24,30),(13,16),(7,10),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s52 : SubRefuteFrom 7518027783 INP_ALL 5 := transportA [(30,31),(29,32),(28,30),(27,31),(26,32),(25,30),(24,31),(23,32),(22,30),(21,31),(20,32),(19,30),(17,20),(16,19),(15,31),(14,32),(13,30),(12,18),(11,20),(10,19),(9,18),(8,20),(7,19),(3,19),(2,20),(1,18),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s6
abbrev L53 : List (ℕ × ℕ) := [(7518027783,6)]
abbrev I53 : List W := mkInpwA 16110059535 1075314700 L53 INP_ALL
abbrev f53 (k : ℕ) (s : St) : Bool := !noptF 16110059535 1075314700 15034744835 34359738367 32 k s.ls s.pz s.ws
abbrev r53 : List St := (I53.sublists.filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c53 : checkNodeS 16110059535 1075314700 15034744835 34359738367 32 32 6 L53 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o53 : r53.all (f53 6) = true := by decide +kernel
lemma s53 : SubRefuteFrom 16110059535 INP_ALL 6 := prove_submatAS c53 (bc s52 ball_nil) o53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s54 : SubRefuteFrom 24696156183 INP_ALL 6 := transportA [(33,34),(31,32),(30,34),(21,31),(20,34),(19,30),(18,32),(17,21),(16,20),(15,19),(14,18),(13,17),(12,15),(4,13),(3,13),(2,16),(1,12),(0,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s55 : SubRefuteFrom 24696157632 INP_ALL 6 := transportA [(33,34),(31,34),(30,32),(21,31),(20,34),(19,30),(18,32),(17,21),(16,20),(15,19),(14,18),(13,17),(12,15),(10,12),(9,12),(8,14),(7,13),(6,16),(5,12),(4,14),(3,13),(2,16),(1,12),(0,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s56 : SubRefuteFrom 28991139867 INP_ALL 6 := transportA [(32,34),(30,31),(21,31),(20,34),(19,30),(18,33),(17,21),(16,20),(15,19),(14,18),(13,17),(12,14),(4,16),(3,13),(2,16),(1,12),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s53
abbrev L57 : List (ℕ × ℕ) := [(52613550080,5)]
abbrev I57 : List W := mkInpwA 52613550129 18253807616 L57 (inpA 4091)
abbrev f57 (k : ℕ) (s : St) : Bool := !noptF 52613550129 18253807616 34359742513 1048575 32 k s.ls s.pz s.ws
abbrev r57 : List St := (I57.sublists.filter (okRoot 1048575 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c57 : checkNodeS 52613550129 18253807616 34359742513 1048575 32 32 5 L57 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o57 : r57.all (f57 5) = true := by decide +kernel
lemma s57 : SubRefuteFrom 52613550129 (inpA 4091) 5 := prove_submatAS c57 (bc s11 ball_nil) o57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s58 : SubRefuteFrom 20401172499 (inpA 4091) 5 := transportA [(33,35),(32,33),(31,32),(15,17),(14,15),(13,14),(3,5),(2,3),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s57
abbrev L59 : List (ℕ × ℕ) := [(20401172499,6)]
abbrev I59 : List W := mkInpwA 20401173715 18253684736 L59 (inpA 4091)
abbrev f59 (k : ℕ) (s : St) : Bool := !noptF 20401173715 18253684736 2147488979 4294967295 32 k s.ls s.pz s.ws
abbrev r59 : List St := (I59.sublists.filter (okRoot 4294967295 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c59 : checkNodeS 20401173715 18253684736 2147488979 4294967295 32 32 6 L59 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o59 : r59.all (f59 6) = true := by decide +kernel
lemma s59 : SubRefuteFrom 20401173715 (inpA 4091) 6 := prove_submatAS c59 (bc s58 ball_nil) o59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s60 : SubRefuteFrom 20401173696 (inpA 4091) 5 := transportA [(33,35),(32,33),(31,32),(15,17),(14,15),(13,14),(9,10),(8,10),(7,10),(5,7),(4,10),(3,6),(2,6),(1,6),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s57
abbrev L61 : List (ℕ × ℕ) := [(20401173696,6)]
abbrev I61 : List W := mkInpwA 28991141568 18253684736 L61 (inpA 4091)
abbrev f61 (k : ℕ) (s : St) : Bool := !noptF 28991141568 18253684736 10737456832 4294967295 32 k s.ls s.pz s.ws
abbrev r61 : List St := (I61.sublists.filter (okRoot 4294967295 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c61 : checkNodeS 28991141568 18253684736 10737456832 4294967295 32 32 6 L61 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o61 : r61.all (f61 6) = true := by decide +kernel
lemma s61 : SubRefuteFrom 28991141568 (inpA 4091) 6 := prove_submatAS c61 (bc s60 ball_nil) o61
abbrev L62 : List (ℕ × ℕ) := [(32212379550,10),(16106189775,9),(31138633565,9),(24696156183,7),(24696157632,7),(28991139867,7),(20401173715,7),(28991141568,7)]
abbrev I62 : List W := mkInpwA 33286125535 18253685004 L62 (inpA 4091)
abbrev f62 (k : ℕ) (s : St) : Bool := !noptF 33286125535 18253685004 15032440531 0x7ffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev r62 : List St := (I62.sublists.filter (okRoot 0x7ffffffffffffffffffffff 0x820820820820 0x8e38e38e1860 10)).map (fun l => ⟨0, Nat.sub 0x8e38e38e1860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c62 : checkNodeS 33286125535 18253685004 15032440531 0x7ffffffffffffffffffffff 0x820820820820 0x8e38e38e1860 10 L62 = true := by decide +kernel
abbrev el62_0 : List St := r62
abbrev ek62_0 : List St := el62_0.flatMap (kidsL 33286125535 0x7ffffffffffffffffffffff 0x820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ng62_0 : el62_0.all (fun s => !isGoalW 18253685004 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j62_0e_0 : (ek62_0.take 7).all (f62 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j62_0e_1 : ((ek62_0.drop 7).take 6).all (f62 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j62_0e_2 : ((ek62_0.drop 13).take 12).all (f62 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j62_0e_3 : (ek62_0.drop 25).all (f62 9) = true := by decide +kernel
lemma o62_0e : ek62_0.all (f62 9) = true :=
  all_first ek62_0 (f62 9) 7 j62_0e_0 (all_next ek62_0 (f62 9) 7 6 j62_0e_1 (all_next ek62_0 (f62 9) 13 12 j62_0e_2 j62_0e_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o62 : r62.all (f62 10) = true :=
  expand_refute 33286125535 18253685004 15032440531 0x7ffffffffffffffffffffff 0x820820820820 7 el62_0 ng62_0 o62_0e
lemma s62 : SubRefuteFrom 33286125535 (inpA 4091) 10 := prove_submatAS c62 (bc s42 (bc s44 (bc s51 (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s54)) (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s55)) (bc (subRefuteFrom_of_full 4091 (subRefute_of_all s56)) (bc s59 (bc s61 ball_nil)))))))) o62
abbrev L63 : List (ℕ × ℕ) := [(33286125535,11)]
abbrev I63 : List W := mkInpwA 33294251999 18259452172 L63 (inpA 4091)
abbrev f63 (k : ℕ) (s : St) : Bool := !noptF 33294251999 18259452172 15034799827 0x3fffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev r63 : List St := (I63.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 32 32 11)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c63 : checkNodeS 33294251999 18259452172 15034799827 0x3fffffffffffffffffffffffffffffffffffff 32 32 11 L63 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o63 : r63.all (f63 11) = true := by decide +kernel
lemma s63 : SubRefuteFrom 33294251999 (inpA 4091) 11 := prove_submatAS c63 (bc s62 ball_nil) o63
abbrev L64 : List (ℕ × ℕ) := [(33294251999,12)]
abbrev I64 : List W := mkInpwA 68719476735 19115221260 L64 (inpA 4091)
abbrev f64 (k : ℕ) (s : St) : Bool := !noptF 68719476735 19115221260 49604255475 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev r64 : List St := (I64.sublists.filter (fun l => reqIn 68719476735 [34905131040] l && okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 l)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c64 : checkNodeS 68719476735 19115221260 49604255475 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 L64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o64 : r64.all (f64 13) = true := by decide +kernel
lemma s64 : RootFree 68719476735 (inpA 4091) 13 [34905131040] := prove_rootFreeS c64 (bc s63 ball_nil) o64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s65 : RootFree 68719476735 (inpA 4091) 13 [] := rootFree_split 34905131040 (by decide +kernel) (rootFree_of_subRefuteFrom [] s31) s64
abbrev L66 : List (ℕ × ℕ) := []
abbrev I66 : List W := mkInpwA 56706993408 17985175808 L66 (inpA 2045)
abbrev f66 (k : ℕ) (s : St) : Bool := !noptF 56706993408 17985175808 38721817600 1048575 0 k s.ls s.pz s.ws
abbrev r66 : List St := (I66.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c66 : checkNodeS 56706993408 17985175808 38721817600 1048575 0 0 6 L66 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o66 : r66.all (f66 6) = true := by decide +kernel
lemma s66 : SubRefuteFrom 56706993408 (inpA 2045) 6 := prove_submatAS c66 ball_nil o66
abbrev L67 : List (ℕ × ℕ) := []
abbrev I67 : List W := mkInpwA 1863687 1581060 L67 INP_ALL
abbrev f67 (k : ℕ) (s : St) : Bool := !noptF 1863687 1581060 282627 1048575 0 k s.ls s.pz s.ws
abbrev r67 : List St := (I67.sublists.filter (okRoot 1048575 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c67 : checkNodeS 1863687 1581060 282627 1048575 0 0 4 L67 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o67 : r67.all (f67 4) = true := by decide +kernel
lemma s67 : SubRefuteFrom 1863687 INP_ALL 4 := prove_submatAS c67 ball_nil o67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s68 : SubRefuteFrom 55848206388 INP_ALL 4 := transportA [(33,35),(32,35),(31,34),(30,32),(29,35),(28,34),(27,32),(26,35),(25,34),(24,32),(23,32),(22,34),(21,35),(19,22),(18,23),(17,32),(16,34),(15,35),(14,32),(13,34),(12,35),(3,5),(1,4),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s67
abbrev L69 : List (ℕ × ℕ) := []
abbrev I69 : List W := mkInpwA 54093 268 L69 INP_ALL
abbrev f69 (k : ℕ) (s : St) : Bool := !noptF 54093 268 53825 262143 0 k s.ls s.pz s.ws
abbrev r69 : List St := (I69.sublists.filter (okRoot 262143 0 0 3)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c69 : checkNodeS 54093 268 53825 262143 0 0 3 L69 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o69 : r69.all (f69 3) = true := by decide +kernel
lemma s69 : SubRefuteFrom 54093 INP_ALL 3 := prove_submatAS c69 ball_nil o69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s70 : SubRefuteFrom 40812150822 INP_ALL 3 := transportA [(34,35),(33,35),(30,35),(29,32),(28,31),(27,35),(26,32),(25,31),(24,35),(23,32),(22,23),(21,31),(20,32),(19,23),(18,35),(17,20),(16,19),(15,31),(14,32),(13,23),(12,35),(11,20),(10,19),(9,23),(8,20),(7,19),(6,19),(5,19),(4,19),(3,19),(2,20),(1,23),(0,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s71 : SubRefuteFrom 53700198450 INP_ALL 3 := transportA [(33,35),(32,34),(31,35),(30,31),(29,34),(28,35),(27,31),(26,34),(25,35),(24,31),(23,34),(22,35),(21,23),(20,22),(19,31),(18,19),(17,34),(16,35),(15,23),(14,22),(13,31),(12,19),(11,34),(10,35),(9,31),(8,34),(7,35),(6,35),(5,19),(4,22),(3,19),(2,22),(1,23),(0,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s69
abbrev L72 : List (ℕ × ℕ) := [(55848206388,5),(40812150822,4),(53700198450,4)]
abbrev I72 : List W := mkInpwA 57996214326 17185636356 L72 (inpA 2047)
abbrev f72 (k : ℕ) (s : St) : Bool := !noptF 57996214326 17185636356 40810577970 34359738367 133152 k s.ls s.pz s.ws
abbrev r72 : List St := (I72.sublists.filter (okRoot 34359738367 133152 141473 6)).map (fun l => ⟨0, Nat.sub 141473 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c72 : checkNodeS 57996214326 17185636356 40810577970 34359738367 133152 141473 6 L72 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o72 : r72.all (f72 6) = true := by decide +kernel
lemma s72 : SubRefuteFrom 57996214326 (inpA 2047) 6 := prove_submatAS c72 (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s68)) (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s70)) (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s71)) ball_nil))) o72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s73 : SubRefuteFrom 57996217728 (inpA 2047) 6 := transportA [(9,11),(8,10),(6,8),(5,11),(4,10),(3,7),(2,8),(1,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s74 : SubRefuteFrom 647498112 INP_ALL 5 := transportA [(28,29),(27,29),(25,26),(24,29),(23,26),(22,25),(21,23),(19,20),(18,29),(17,26),(16,25),(15,29),(14,26),(13,25),(11,29),(10,29),(9,29),(8,25),(7,26),(6,29),(5,25),(4,26),(3,29),(2,25),(1,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s13
abbrev L75 : List (ℕ × ℕ) := [(56706993408,7),(57996217728,7),(647498112,6)]
abbrev I75 : List W := mkInpwA 58902187392 18024497408 L75 (inpA 2045)
abbrev f75 (k : ℕ) (s : St) : Bool := !noptF 58902187392 18024497408 40877689984 0xffffffffffffffff 133152 k s.ls s.pz s.ws
abbrev r75 : List St := (I75.sublists.filter (okRoot 0xffffffffffffffff 133152 145570 9)).map (fun l => ⟨0, Nat.sub 145570 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c75 : checkNodeS 58902187392 18024497408 40877689984 0xffffffffffffffff 133152 145570 9 L75 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o75 : r75.all (f75 9) = true := by decide +kernel
lemma s75 : SubRefuteFrom 58902187392 (inpA 2045) 9 := prove_submatAS c75 (bc s66 (bc (subRefuteFrom_mono (by decide +kernel) s73) (bc (subRefuteFrom_of_full 2045 (subRefute_of_all s74)) ball_nil))) o75
abbrev L76 : List (ℕ × ℕ) := [(58902187392,10)]
abbrev I76 : List W := mkInpwA 67628437376 18024497408 L76 (inpA 2045)
abbrev f76 (k : ℕ) (s : St) : Bool := !noptF 67628437376 18024497408 49603939968 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev r76 : List St := (I76.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 10)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c76 : checkNodeS 67628437376 18024497408 49603939968 0xffffffffffffffffffffffff 32 32 10 L76 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o76 : r76.all (f76 10) = true := by decide +kernel
lemma s76 : SubRefuteFrom 67628437376 (inpA 2045) 10 := prove_submatAS c76 (bc s75 ball_nil) o76
abbrev L77 : List (ℕ × ℕ) := [(67628437376,11)]
abbrev I77 : List W := mkInpwA 67628437438 18024497420 L77 (inpA 2045)
abbrev f77 (k : ℕ) (s : St) : Bool := !noptF 67628437438 18024497420 49603940018 0x3fffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev r77 : List St := (I77.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 32 32 11)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c77 : checkNodeS 67628437438 18024497420 49603940018 0x3fffffffffffffffffffffffffffffffffffff 32 32 11 L77 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o77 : r77.all (f77 11) = true := by decide +kernel
lemma s77 : SubRefuteFrom 67628437438 (inpA 2045) 11 := prove_submatAS c77 (bc s76 ball_nil) o77
abbrev L78 : List (ℕ × ℕ) := [(15974460,8)]
abbrev I78 : List W := mkInpwA 16506942 5971980 L78 (inpA 2047)
abbrev f78 (k : ℕ) (s : St) : Bool := !noptF 16506942 5971980 10534962 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev r78 : List St := (I78.sublists.filter (okRoot 0xffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c78 : checkNodeS 16506942 5971980 10534962 0xffffffffffffff 32 32 8 L78 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o78 : r78.all (f78 8) = true := by decide +kernel
lemma s78 : SubRefuteFrom 16506942 (inpA 2047) 8 := prove_submatAS c78 (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s18)) ball_nil) o78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s79 : SubRefuteFrom 1056440382 (inpA 2047) 8 := transportA [(28,29),(27,29),(26,28),(25,27),(24,26),(18,25),(17,29),(16,28),(15,27),(14,26),(13,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s78
abbrev L80 : List (ℕ × ℕ) := [(3727374,6),(1863687,5)]
abbrev I80 : List W := mkInpwA 3993615 1581068 L80 INP_ALL
abbrev f80 (k : ℕ) (s : St) : Bool := !noptF 3993615 1581068 2412547 34359738367 2080 k s.ls s.pz s.ws
abbrev r80 : List St := (I80.sublists.filter (okRoot 34359738367 2080 2144 6)).map (fun l => ⟨0, Nat.sub 2144 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c80 : checkNodeS 3993615 1581068 2412547 34359738367 2080 2144 6 L80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o80 : r80.all (f80 6) = true := by decide +kernel
lemma s80 : SubRefuteFrom 3993615 INP_ALL 6 := prove_submatAS c80 (bc s13 (bc s67 ball_nil)) o80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s81 : SubRefuteFrom 40812306470 INP_ALL 6 := transportA [(34,35),(33,35),(32,35),(31,32),(30,31),(29,35),(28,32),(27,31),(26,35),(25,32),(24,31),(23,32),(22,35),(21,23),(20,35),(19,35),(18,31),(17,35),(16,32),(15,20),(14,23),(13,17),(12,35),(11,32),(10,32),(9,32),(8,32),(7,32),(6,32),(5,20),(4,32),(3,20),(2,20),(1,14),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s80
abbrev L82 : List (ℕ × ℕ) := []
abbrev I82 : List W := mkInpwA 13844480 5439488 L82 (inpA 2047)
abbrev f82 (k : ℕ) (s : St) : Bool := !noptF 13844480 5439488 8404992 255 0 k s.ls s.pz s.ws
abbrev r82 : List St := (I82.sublists.filter (okRoot 255 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c82 : checkNodeS 13844480 5439488 8404992 255 0 0 4 L82 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o82 : r82.all (f82 4) = true := by decide +kernel
lemma s82 : SubRefuteFrom 13844480 (inpA 2047) 4 := prove_submatAS c82 ball_nil o82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s83 : SubRefuteFrom 10117120 (inpA 2047) 4 := transportA [(21,22),(19,21),(15,16),(13,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s82
abbrev L84 : List (ℕ × ℕ) := [(10117120,5)]
abbrev I84 : List W := mkInpwA 14376960 5971968 L84 (inpA 2047)
abbrev f84 (k : ℕ) (s : St) : Bool := !noptF 14376960 5971968 8404992 4095 32 k s.ls s.pz s.ws
abbrev r84 : List St := (I84.sublists.filter (okRoot 4095 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c84 : checkNodeS 14376960 5971968 8404992 4095 32 32 5 L84 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o84 : r84.all (f84 5) = true := by decide +kernel
lemma s84 : SubRefuteFrom 14376960 (inpA 2047) 5 := prove_submatAS c84 (bc s83 ball_nil) o84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s85 : SubRefuteFrom 55834787892 INP_ALL 5 := transportA [(33,35),(32,34),(31,32),(30,35),(29,34),(28,32),(27,35),(26,34),(25,32),(24,35),(23,34),(22,32),(21,35),(20,34),(19,32),(18,35),(17,34),(16,32),(15,17),(13,16),(12,35),(11,34),(10,32),(9,35),(8,34),(7,32),(5,17),(4,14),(3,17),(2,16),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s6
abbrev L86 : List (ℕ × ℕ) := [(40812306470,7),(57996214326,7),(14376960,6),(55834787892,6)]
abbrev I86 : List W := mkInpwA 57996435510 17185841156 L86 (inpA 2047)
abbrev f86 (k : ℕ) (s : St) : Bool := !noptF 57996435510 17185841156 40810594354 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev r86 : List St := (I86.sublists.filter (okRoot 0xffffffffffffffff 8521760 9054305 8)).map (fun l => ⟨0, Nat.sub 9054305 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c86 : checkNodeS 57996435510 17185841156 40810594354 0xffffffffffffffff 8521760 9054305 8 L86 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o86 : r86.all (f86 8) = true := by decide +kernel
lemma s86 : SubRefuteFrom 57996435510 (inpA 2047) 8 := prove_submatAS c86 (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s81)) (bc s72 (bc s84 (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s85)) ball_nil)))) o86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s87 : SubRefuteFrom 58902183990 (inpA 2047) 8 := transportA [(27,29),(25,29),(24,28),(21,25),(18,26),(17,29),(16,28),(15,25),(14,26),(13,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s88 : SubRefuteFrom 191406 INP_ALL 6 := transportA [(16,17),(10,11),(4,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s89 : SubRefuteFrom 12249984 INP_ALL 6 := transportA [(22,23),(21,23),(19,20),(18,21),(16,17),(14,17),(13,15),(12,14),(11,13),(10,13),(9,14),(8,15),(7,17),(6,13),(5,14),(4,15),(3,17),(2,13),(1,14),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s80
abbrev L90 : List (ℕ × ℕ) := [(7518027783,6)]
abbrev I90 : List W := mkInpwA 24702091287 18259378180 L90 INP_ALL
abbrev f90 (k : ℕ) (s : St) : Bool := !noptF 24702091287 18259378180 6442713107 68719476735 32 k s.ls s.pz s.ws
abbrev r90 : List St := (I90.sublists.filter (okRoot 68719476735 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c90 : checkNodeS 24702091287 18259378180 6442713107 68719476735 32 32 6 L90 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o90 : r90.all (f90 6) = true := by decide +kernel
lemma s90 : SubRefuteFrom 24702091287 INP_ALL 6 := prove_submatAS c90 (bc s52 ball_nil) o90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s91 : SubRefuteFrom 3728270 INP_ALL 6 := transportA [(33,34),(30,31),(29,33),(28,32),(27,31),(26,30),(25,29),(24,28),(23,27),(22,23),(21,26),(20,23),(19,25),(18,22),(17,25),(16,24),(15,23),(14,22),(13,18),(12,17),(11,16),(10,12),(9,11),(8,10),(7,21),(6,21),(5,21),(4,21),(3,15),(2,3),(1,9),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s92 : SubRefuteFrom 183084 INP_ALL 5 := transportA [(16,17),(13,17),(10,11),(7,11),(4,5),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s93 : SubRefuteFrom 10119552 INP_ALL 5 := transportA [(22,23),(21,23),(19,20),(16,17),(15,17),(11,17),(10,17),(9,17),(8,13),(7,14),(6,17),(5,13),(4,14),(3,17),(2,13),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s13
abbrev L94 : List (ℕ × ℕ) := [(12247086,8),(191406,7),(12249984,7),(3728270,7),(183084,6),(10119552,6)]
abbrev I94 : List W := mkInpwA 12250030 1712396 L94 INP_ALL
abbrev f94 (k : ℕ) (s : St) : Bool := !noptF 12250030 1712396 10537634 0x7fffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev r94 : List St := (I94.sublists.filter (okRoot 0x7fffffffffffffff 34905131040 37086435424 8)).map (fun l => ⟨0, Nat.sub 37086435424 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c94 : checkNodeS 12250030 1712396 10537634 0x7fffffffffffffff 34905131040 37086435424 8 L94 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o94 : r94.all (f94 8) = true := by decide +kernel
lemma s94 : SubRefuteFrom 12250030 INP_ALL 8 := prove_submatAS c94 (bc s17 (bc s88 (bc s89 (bc s91 (bc s92 (bc s93 ball_nil)))))) o94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s95 : SubRefuteFrom 65446871100 INP_ALL 8 := transportA [(33,35),(32,34),(31,33),(30,32),(28,35),(25,28),(24,34),(22,33),(21,23),(20,22),(19,20),(18,32),(17,29),(16,35),(15,27),(14,26),(13,28),(12,34),(11,33),(10,32),(9,35),(8,34),(7,32),(5,27),(4,26),(3,29),(2,28),(1,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s96 : SubRefuteFrom 57996438912 (inpA 2047) 8 := transportA [(9,11),(8,10),(6,8),(5,11),(4,10),(3,7),(2,8),(1,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s86
abbrev L97 : List (ℕ × ℕ) := [(57996438912,9)]
abbrev I97 : List W := mkInpwA 66588503936 17185841408 L97 (inpA 2047)
abbrev f97 (k : ℕ) (s : St) : Bool := !noptF 66588503936 17185841408 49402662528 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev r97 : List St := (I97.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c97 : checkNodeS 66588503936 17185841408 49402662528 0xffffffffffffffffffffffff 32 32 9 L97 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o97 : r97.all (f97 9) = true := by decide +kernel
lemma s97 : SubRefuteFrom 66588503936 (inpA 2047) 9 := prove_submatAS c97 (bc s96 ball_nil) o97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s98 : SubRefuteFrom 67628437376 (inpA 2047) 9 := transportA [(28,29),(27,29),(26,28),(25,27),(24,26),(18,25),(17,29),(16,28),(15,27),(14,26),(13,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s99 : SubRefuteFrom 40812308864 INP_ALL 6 := transportA [(34,35),(33,35),(32,35),(31,32),(30,31),(29,35),(28,32),(27,31),(26,35),(25,32),(24,31),(23,35),(22,23),(21,32),(20,35),(19,35),(18,31),(17,35),(16,20),(15,23),(14,23),(13,17),(12,35),(11,14),(10,20),(9,14),(8,32),(7,8),(6,20),(5,14),(4,32),(3,8),(2,20),(1,14),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s80
abbrev L100 : List (ℕ × ℕ) := [(40812308864,7)]
abbrev I100 : List W := mkInpwA 49404373888 1712384 L100 (inpA 2047)
abbrev f100 (k : ℕ) (s : St) : Bool := !noptF 49404373888 1712384 49402661504 0x7fffffffffffff 32 k s.ls s.pz s.ws
abbrev r100 : List St := (I100.sublists.filter (okRoot 0x7fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c100 : checkNodeS 49404373888 1712384 49402661504 0x7fffffffffffff 32 32 7 L100 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o100 : r100.all (f100 7) = true := by decide +kernel
lemma s100 : SubRefuteFrom 49404373888 (inpA 2047) 7 := prove_submatAS c100 (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s99)) ball_nil) o100
abbrev L101 : List (ℕ × ℕ) := []
abbrev I101 : List W := mkInpwA 11714604 1179660 L101 (inpA 2047)
abbrev f101 (k : ℕ) (s : St) : Bool := !noptF 11714604 1179660 10534944 1048575 0 k s.ls s.pz s.ws
abbrev r101 : List St := (I101.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c101 : checkNodeS 11714604 1179660 10534944 1048575 0 0 6 L101 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o101 : r101.all (f101 6) = true := by decide +kernel
lemma s101 : SubRefuteFrom 11714604 (inpA 2047) 6 := prove_submatAS c101 ball_nil o101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s102 : SubRefuteFrom 183084 (inpA 2047) 6 := transportA [(22,23),(20,22),(19,22),(18,21),(16,20),(13,19),(12,18),(11,16),(10,13),(9,12),(8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s101
abbrev L103 : List (ℕ × ℕ) := [(12250030,9),(49404373888,8),(183084,7),(40812306470,7)]
abbrev I103 : List W := mkInpwA 49404373934 1712396 L103 (inpA 2047)
abbrev f103 (k : ℕ) (s : St) : Bool := !noptF 49404373934 1712396 49402661538 0x7ffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev r103 : List St := (I103.sublists.filter (okRoot 0x7ffffffffffffffffffffff 8521760 9054304 9)).map (fun l => ⟨0, Nat.sub 9054304 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c103 : checkNodeS 49404373934 1712396 49402661538 0x7ffffffffffffffffffffff 8521760 9054304 9 L103 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o103 : r103.all (f103 9) = true := by decide +kernel
lemma s103 : SubRefuteFrom 49404373934 (inpA 2047) 9 := prove_submatAS c103 (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s94)) (bc s100 (bc s102 (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s81)) ball_nil)))) o103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s104 : SubRefuteFrom 50175937454 (inpA 2047) 9 := transportA [(28,29),(25,29),(24,25),(22,27),(18,26),(17,29),(16,25),(15,27),(14,26),(13,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s105 : SubRefuteFrom 31146116928 INP_ALL 6 := transportA [(31,34),(29,33),(28,32),(27,34),(26,30),(25,33),(24,32),(23,34),(22,30),(20,22),(19,20),(18,21),(17,33),(16,32),(15,34),(14,30),(13,33),(12,32),(10,30),(9,32),(8,33),(7,30),(6,34),(5,32),(4,33),(3,30),(2,34),(1,32),(0,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s80
abbrev L106 : List (ℕ × ℕ) := [(31146116928,7)]
abbrev I106 : List W := mkInpwA 33294124992 18259378432 L106 INP_ALL
abbrev f106 (k : ℕ) (s : St) : Bool := !noptF 33294124992 18259378432 15034746560 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev r106 : List St := (I106.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c106 : checkNodeS 33294124992 18259378432 15034746560 0x3fffffffffffff 32 32 7 L106 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o106 : r106.all (f106 7) = true := by decide +kernel
lemma s106 : SubRefuteFrom 33294124992 INP_ALL 7 := prove_submatAS c106 (bc s105 ball_nil) o106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s107 : SubRefuteFrom 66588246078 INP_ALL 7 := transportA [(34,35),(33,35),(32,35),(31,33),(30,34),(21,23),(20,22),(18,21),(10,32),(9,35),(8,34),(7,31),(6,33),(5,10),(4,9),(3,8),(2,7),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s106
abbrev L108 : List (ℕ × ℕ) := [(11182122,6)]
abbrev I108 : List W := mkInpwA 732868651 587866120 L108 INP_ALL
abbrev f108 (k : ℕ) (s : St) : Bool := !noptF 732868651 587866120 145002531 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev r108 : List St := (I108.sublists.filter (okRoot 0x7fffffffffffffff 32 33 7)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c108 : checkNodeS 732868651 587866120 145002531 0x7fffffffffffffff 32 33 7 L108 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o108 : r108.all (f108 7) = true := by decide +kernel
lemma s108 : SubRefuteFrom 732868651 INP_ALL 7 := prove_submatAS c108 (bc s15 ball_nil) o108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s109 : SubRefuteFrom 63265308730 INP_ALL 7 := transportA [(34,35),(32,34),(30,35),(29,34),(28,34),(26,33),(25,28),(24,29),(23,31),(22,33),(21,33),(20,23),(19,34),(18,35),(17,19),(16,22),(15,21),(14,23),(13,22),(12,23),(4,5),(2,5),(1,4),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s110 : SubRefuteFrom 749731884 (inpA 2047) 6 := transportA [(28,29),(26,29),(25,26),(24,27),(22,29),(19,26),(18,27),(17,29),(16,26),(15,27),(14,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s111 : SubRefuteFrom 14909496 INP_ALL 5 := transportA [(21,23),(20,21),(19,22),(18,23),(17,22),(16,21),(15,16),(14,15),(13,17),(12,23),(11,22),(10,21),(9,23),(8,22),(7,21),(5,16),(4,15),(3,17),(2,16),(1,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s6
abbrev L112 : List (ℕ × ℕ) := [(14909496,6)]
abbrev I112 : List W := mkInpwA 15175737 4390920 L112 (inpA 2047)
abbrev f112 (k : ℕ) (s : St) : Bool := !noptF 15175737 4390920 10784817 4294967295 32 k s.ls s.pz s.ws
abbrev r112 : List St := (I112.sublists.filter (okRoot 4294967295 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c112 : checkNodeS 15175737 4390920 10784817 4294967295 32 32 6 L112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o112 : r112.all (f112 6) = true := by decide +kernel
lemma s112 : SubRefuteFrom 15175737 (inpA 2047) 6 := prove_submatAS c112 (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s111)) ball_nil) o112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s113 : SubRefuteFrom 49085153280 (inpA 2047) 6 := transportA [(34,35),(33,35),(32,33),(31,32),(30,32),(28,35),(27,35),(26,35),(25,33),(24,27),(23,35),(22,30),(21,32),(19,21),(18,33),(17,29),(16,24),(15,26),(14,23),(13,18),(12,27),(11,20),(10,21),(9,23),(8,18),(7,20),(6,21),(5,23),(4,18),(3,20),(2,21),(1,21),(0,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s114 : SubRefuteFrom 40358903845 INP_ALL 6 := transportA [(34,35),(33,35),(32,35),(31,32),(30,35),(29,32),(28,30),(27,29),(26,29),(25,35),(24,32),(23,26),(22,24),(21,30),(20,35),(19,23),(18,35),(17,29),(16,20),(15,32),(14,26),(13,24),(12,30),(11,18),(10,23),(9,35),(8,29),(7,30),(6,18),(5,30),(4,18),(3,30),(2,24),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s115 : SubRefuteFrom 44711280681 INP_ALL 5 := transportA [(34,35),(33,35),(32,33),(31,35),(29,30),(28,33),(27,35),(26,27),(25,29),(24,35),(23,30),(22,33),(21,24),(20,27),(19,29),(18,35),(17,30),(16,33),(15,24),(14,27),(13,29),(12,35),(11,30),(10,33),(9,35),(8,30),(7,33),(5,24),(4,24),(3,29),(2,24),(1,27),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s6
abbrev L116 : List (ℕ × ℕ) := [(749731884,7),(49085153280,7),(40358903845,7),(44711280681,6)]
abbrev I116 : List W := mkInpwA 49085153325 1628438540 L116 (inpA 2047)
abbrev f116 (k : ℕ) (s : St) : Bool := !noptF 49085153325 1628438540 47456714785 0xfffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev r116 : List St := (I116.sublists.filter (okRoot 0xfffffffffffffff 8521760 9050209 8)).map (fun l => ⟨0, Nat.sub 9050209 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c116 : checkNodeS 49085153325 1628438540 47456714785 0xfffffffffffffff 8521760 9050209 8 L116 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o116 : r116.all (f116 8) = true := by decide +kernel
lemma s116 : SubRefuteFrom 49085153325 (inpA 2047) 8 := prove_submatAS c116 (bc s110 (bc s113 (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s114)) (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s115)) ball_nil)))) o116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s117 : SubRefuteFrom 65431146300 (inpA 2047) 8 := transportA [(31,34),(30,34),(25,28),(24,28),(22,23),(19,22),(17,21),(16,20),(15,19),(14,18),(13,17),(12,16),(11,15),(10,14),(9,13),(8,12),(1,4),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s116
abbrev L118 : List (ℕ × ℕ) := [(1056440382,9),(58902183990,9),(65446871100,9),(67628437376,10),(50175937454,10),(66588246078,8),(63265308730,8),(65431146300,9)]
abbrev I118 : List W := mkInpwA 67628437438 18024497420 L118 (inpA 2047)
abbrev f118 (k : ℕ) (s : St) : Bool := !noptF 67628437438 18024497420 49603940018 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev r118 : List St := (I118.sublists.filter (fun l => reqIn 67628437438 [4032] l && okRoot 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 0x8a38e18628a2 11 l)).map (fun l => ⟨0, Nat.sub 0x8a38e18628a2 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c118 : checkNodeS 67628437438 18024497420 49603940018 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 0x8a38e18628a2 11 L118 = true := by decide +kernel
abbrev el118_0 : List St := (r118.take 1)
abbrev ek118_0 : List St := el118_0.flatMap (kidsL 67628437438 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ng118_0 : el118_0.all (fun s => !isGoalW 18024497420 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j118_0e_0 : (ek118_0.take 2).all (f118 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j118_0e_1 : ((ek118_0.drop 2).take 5).all (f118 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j118_0e_2 : (ek118_0.drop 7).all (f118 10) = true := by decide +kernel
lemma o118_0e : ek118_0.all (f118 10) = true :=
  all_first ek118_0 (f118 10) 2 j118_0e_0 (all_next ek118_0 (f118 10) 2 5 j118_0e_1 j118_0e_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j118_0 : (r118.take 1).all (f118 11) = true :=
  expand_refute 67628437438 18024497420 49603940018 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 8 el118_0 ng118_0 o118_0e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j118_1 : ((r118.drop 1).take 1).all (f118 11) = true := by decide +kernel
abbrev el118_2 : List St := ((r118.drop 2).take 1)
abbrev ek118_2 : List St := el118_2.flatMap (kidsL 67628437438 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ng118_2 : el118_2.all (fun s => !isGoalW 18024497420 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j118_2e_0 : (ek118_2.take 3).all (f118 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j118_2e_1 : ((ek118_2.drop 3).take 4).all (f118 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j118_2e_2 : ((ek118_2.drop 7).take 5).all (f118 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j118_2e_3 : (ek118_2.drop 12).all (f118 10) = true := by decide +kernel
lemma o118_2e : ek118_2.all (f118 10) = true :=
  all_first ek118_2 (f118 10) 3 j118_2e_0 (all_next ek118_2 (f118 10) 3 4 j118_2e_1 (all_next ek118_2 (f118 10) 7 5 j118_2e_2 j118_2e_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j118_2 : ((r118.drop 2).take 1).all (f118 11) = true :=
  expand_refute 67628437438 18024497420 49603940018 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 8 el118_2 ng118_2 o118_2e
abbrev el118_3 : List St := ((r118.drop 3).take 1)
abbrev ek118_3 : List St := el118_3.flatMap (kidsL 67628437438 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ng118_3 : el118_3.all (fun s => !isGoalW 18024497420 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j118_3e_0 : (ek118_3.take 3).all (f118 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j118_3e_1 : ((ek118_3.drop 3).take 2).all (f118 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j118_3e_2 : ((ek118_3.drop 5).take 4).all (f118 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j118_3e_3 : (ek118_3.drop 9).all (f118 10) = true := by decide +kernel
lemma o118_3e : ek118_3.all (f118 10) = true :=
  all_first ek118_3 (f118 10) 3 j118_3e_0 (all_next ek118_3 (f118 10) 3 2 j118_3e_1 (all_next ek118_3 (f118 10) 5 4 j118_3e_2 j118_3e_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j118_3 : ((r118.drop 3).take 1).all (f118 11) = true :=
  expand_refute 67628437438 18024497420 49603940018 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 8 el118_3 ng118_3 o118_3e
abbrev el118_4 : List St := (r118.drop 4)
abbrev ek118_4 : List St := el118_4.flatMap (kidsL 67628437438 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ng118_4 : el118_4.all (fun s => !isGoalW 18024497420 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j118_4e_0 : (ek118_4.take 4).all (f118 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j118_4e_1 : ((ek118_4.drop 4).take 5).all (f118 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j118_4e_2 : ((ek118_4.drop 9).take 6).all (f118 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j118_4e_3 : ((ek118_4.drop 15).take 7).all (f118 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j118_4e_4 : (ek118_4.drop 22).all (f118 10) = true := by decide +kernel
lemma o118_4e : ek118_4.all (f118 10) = true :=
  all_first ek118_4 (f118 10) 4 j118_4e_0 (all_next ek118_4 (f118 10) 4 5 j118_4e_1 (all_next ek118_4 (f118 10) 9 6 j118_4e_2 (all_next ek118_4 (f118 10) 15 7 j118_4e_3 j118_4e_4)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j118_4 : (r118.drop 4).all (f118 11) = true :=
  expand_refute 67628437438 18024497420 49603940018 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 8 el118_4 ng118_4 o118_4e
lemma o118 : r118.all (f118 11) = true :=
  all_first r118 (f118 11) 1 j118_0 (all_next r118 (f118 11) 1 1 j118_1 (all_next r118 (f118 11) 2 1 j118_2 (all_next r118 (f118 11) 3 1 j118_3 j118_4)))
lemma s118 : RootFree 67628437438 (inpA 2047) 11 [4032] := prove_rootFreeS c118 (bc s79 (bc s87 (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s95)) (bc s98 (bc s104 (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s107)) (bc (subRefuteFrom_of_full 2047 (subRefute_of_all s109)) (bc s117 ball_nil)))))))) o118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s119 : RootFree 67628437438 (inpA 2047) 11 [] := rootFree_split 4032 (by decide +kernel) (rootFree_of_subRefuteFrom [] s77) s118
abbrev L120 : List (ℕ × ℕ) := [(67628437438,12)]
abbrev I120 : List W := mkInpwA 68719476735 19115221260 L120 (inpA 2047)
abbrev f120 (k : ℕ) (s : St) : Bool := !noptF 68719476735 19115221260 49604255475 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev r120 : List St := (I120.sublists.filter (fun l => reqIn 68719476735 [258048] l && okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 l)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c120 : checkNodeS 68719476735 19115221260 49604255475 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 L120 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o120 : r120.all (f120 13) = true := by decide +kernel
lemma s120 : RootFree 68719476735 (inpA 2047) 13 [258048] := prove_rootFreeS c120 (bc (subRefuteFrom_of_rootFree s119) ball_nil) o120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s121 : SubRefuteFrom 255590415 INP_ALL 7 := transportA [(26,27),(24,25),(23,26),(22,27),(21,26),(19,20),(18,26),(17,24),(16,25),(15,27),(14,26),(13,25),(5,27),(4,5),(3,24),(2,25),(1,26),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s122 : SubRefuteFrom 7635468295 INP_ALL 7 := transportA [(31,32),(29,31),(28,32),(27,30),(26,30),(25,32),(24,25),(23,31),(22,24),(21,26),(20,25),(19,25),(18,24),(17,30),(16,32),(15,20),(14,18),(13,24),(12,32),(11,32),(10,32),(9,32),(8,32),(7,32),(6,32),(5,32),(3,20),(2,20),(1,26),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s17
abbrev L123 : List (ℕ × ℕ) := []
abbrev I123 : List W := mkInpwA 238551054 35127308 L123 (inpA 3967)
abbrev f123 (k : ℕ) (s : St) : Bool := !noptF 238551054 35127308 203423746 1048575 0 k s.ls s.pz s.ws
abbrev r123 : List St := (I123.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c123 : checkNodeS 238551054 35127308 203423746 1048575 0 0 6 L123 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o123 : r123.all (f123 6) = true := by decide +kernel
lemma s123 : SubRefuteFrom 238551054 (inpA 3967) 6 := prove_submatAS c123 ball_nil o123
abbrev L124 : List (ℕ × ℕ) := [(238551054,7)]
abbrev I124 : List W := mkInpwA 15270936590 35127308 L124 (inpA 3967)
abbrev f124 (k : ℕ) (s : St) : Bool := !noptF 15270936590 35127308 15235809282 34359738367 32 k s.ls s.pz s.ws
abbrev r124 : List St := (I124.sublists.filter (okRoot 34359738367 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c124 : checkNodeS 15270936590 35127308 15235809282 34359738367 32 32 7 L124 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o124 : r124.all (f124 7) = true := by decide +kernel
lemma s124 : SubRefuteFrom 15270936590 (inpA 3967) 7 := prove_submatAS c124 (bc s123 ball_nil) o124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s125 : SubRefuteFrom 11995709451 INP_ALL 5 := transportA [(32,33),(31,33),(30,31),(29,30),(28,33),(26,31),(24,31),(23,30),(22,33),(21,27),(20,24),(19,25),(18,31),(17,30),(16,33),(15,27),(14,24),(13,25),(12,31),(11,30),(10,33),(9,31),(8,30),(7,33),(3,25),(2,24),(1,27),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s6
abbrev L126 : List (ℕ × ℕ) := []
abbrev I126 : List W := mkInpwA 3272343552 1124597760 L126 (inpA 3967)
abbrev f126 (k : ℕ) (s : St) : Bool := !noptF 3272343552 1124597760 2147745792 255 0 k s.ls s.pz s.ws
abbrev r126 : List St := (I126.sublists.filter (okRoot 255 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c126 : checkNodeS 3272343552 1124597760 2147745792 255 0 0 4 L126 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o126 : r126.all (f126 4) = true := by decide +kernel
lemma s126 : SubRefuteFrom 3272343552 (inpA 3967) 4 := prove_submatAS c126 ball_nil o126
abbrev L127 : List (ℕ × ℕ) := [(3272343552,5)]
abbrev I127 : List W := mkInpwA 11998593024 1124597760 L127 (inpA 3967)
abbrev f127 (k : ℕ) (s : St) : Bool := !noptF 11998593024 1124597760 10873995264 1048575 32 k s.ls s.pz s.ws
abbrev r127 : List St := (I127.sublists.filter (okRoot 1048575 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c127 : checkNodeS 11998593024 1124597760 10873995264 1048575 32 32 5 L127 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o127 : r127.all (f127 5) = true := by decide +kernel
lemma s127 : SubRefuteFrom 11998593024 (inpA 3967) 5 := prove_submatAS c127 (bc s126 ball_nil) o127
abbrev L128 : List (ℕ × ℕ) := []
abbrev I128 : List W := mkInpwA 11814043648 1074266112 L128 (inpA 3967)
abbrev f128 (k : ℕ) (s : St) : Bool := !noptF 11814043648 1074266112 10739777536 255 0 k s.ls s.pz s.ws
abbrev r128 : List St := (I128.sublists.filter (okRoot 255 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c128 : checkNodeS 11814043648 1074266112 10739777536 255 0 0 4 L128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o128 : r128.all (f128 4) = true := by decide +kernel
lemma s128 : SubRefuteFrom 11814043648 (inpA 3967) 4 := prove_submatAS c128 ball_nil o128
abbrev L129 : List (ℕ × ℕ) := [(255590415,8),(7635468295,8),(15270936590,8),(11995709451,6),(11998593024,6),(11814043648,5)]
abbrev I129 : List W := mkInpwA 16361717775 1125646348 L129 (inpA 3967)
abbrev f129 (k : ℕ) (s : St) : Bool := !noptF 16361717775 1125646348 15236071427 0x7fffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev r129 : List St := (I129.sublists.filter (okRoot 0x7fffffffffffffff 34905131040 39251220577 9)).map (fun l => ⟨0, Nat.sub 39251220577 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c129 : checkNodeS 16361717775 1125646348 15236071427 0x7fffffffffffffff 34905131040 39251220577 9 L129 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j129_0 : (r129.take 2).all (f129 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j129_1 : ((r129.drop 2).take 1).all (f129 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j129_2 : ((r129.drop 3).take 1).all (f129 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j129_3 : (r129.drop 4).all (f129 9) = true := by decide +kernel
lemma o129 : r129.all (f129 9) = true :=
  all_first r129 (f129 9) 2 j129_0 (all_next r129 (f129 9) 2 1 j129_1 (all_next r129 (f129 9) 3 1 j129_2 j129_3))
lemma s129 : SubRefuteFrom 16361717775 (inpA 3967) 9 := prove_submatAS c129 (bc (subRefuteFrom_of_full 3967 (subRefute_of_all s121)) (bc (subRefuteFrom_of_full 3967 (subRefute_of_all s122)) (bc s124 (bc (subRefuteFrom_of_full 3967 (subRefute_of_all s125)) (bc s127 (bc s128 ball_nil)))))) o129
abbrev L130 : List (ℕ × ℕ) := []
abbrev I130 : List W := mkInpwA 234881934 33554700 L130 (inpA 3967)
abbrev f130 (k : ℕ) (s : St) : Bool := !noptF 234881934 33554700 201327234 1048575 0 k s.ls s.pz s.ws
abbrev r130 : List St := (I130.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c130 : checkNodeS 234881934 33554700 201327234 1048575 0 0 6 L130 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o130 : r130.all (f130 6) = true := by decide +kernel
lemma s130 : SubRefuteFrom 234881934 (inpA 3967) 6 := prove_submatAS c130 ball_nil o130
abbrev L131 : List (ℕ × ℕ) := [(238551054,7),(234881934,7)]
abbrev I131 : List W := mkInpwA 238551950 35127564 L131 (inpA 3967)
abbrev f131 (k : ℕ) (s : St) : Bool := !noptF 238551950 35127564 203424386 68719476735 2080 k s.ls s.pz s.ws
abbrev r131 : List St := (I131.sublists.filter (okRoot 68719476735 2080 2080 7)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c131 : checkNodeS 238551950 35127564 203424386 68719476735 2080 2080 7 L131 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o131 : r131.all (f131 7) = true := by decide +kernel
lemma s131 : SubRefuteFrom 238551950 (inpA 3967) 7 := prove_submatAS c131 (bc s123 (bc s130 ball_nil)) o131
abbrev L132 : List (ℕ × ℕ) := [(238551950,8),(15270936590,8)]
abbrev I132 : List W := mkInpwA 15270937486 35127564 L132 (inpA 3967)
abbrev f132 (k : ℕ) (s : St) : Bool := !noptF 15270937486 35127564 15235809922 0x3fffffffffffff 2080 k s.ls s.pz s.ws
abbrev r132 : List St := (I132.sublists.filter (okRoot 0x3fffffffffffff 2080 2080 8)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c132 : checkNodeS 15270937486 35127564 15235809922 0x3fffffffffffff 2080 2080 8 L132 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o132 : r132.all (f132 8) = true := by decide +kernel
lemma s132 : SubRefuteFrom 15270937486 (inpA 3967) 8 := prove_submatAS c132 (bc s131 (bc s124 ball_nil)) o132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s133 : SubRefuteFrom 255591375 INP_ALL 8 := transportA [(26,27),(24,25),(23,26),(22,27),(18,26),(17,24),(16,25),(15,27),(14,26),(13,25),(10,11),(6,10),(4,5),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s134 : SubRefuteFrom 7635468736 INP_ALL 7 := transportA [(31,32),(29,31),(28,32),(27,30),(26,30),(25,32),(24,25),(23,31),(22,24),(21,26),(20,25),(19,25),(18,24),(17,30),(16,32),(15,20),(14,18),(13,24),(12,32),(11,32),(10,32),(9,32),(8,26),(7,8),(6,20),(5,32),(4,26),(3,8),(2,20),(1,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s17
abbrev L135 : List (ℕ × ℕ) := [(7635468736,8)]
abbrev I135 : List W := mkInpwA 16361718720 1125646592 L135 (inpA 3967)
abbrev f135 (k : ℕ) (s : St) : Bool := !noptF 16361718720 1125646592 15236072128 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev r135 : List St := (I135.sublists.filter (okRoot 0xfffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c135 : checkNodeS 16361718720 1125646592 15236072128 0xfffffffffffffff 32 32 8 L135 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o135 : r135.all (f135 8) = true := by decide +kernel
lemma s135 : SubRefuteFrom 16361718720 (inpA 3967) 8 := prove_submatAS c135 (bc (subRefuteFrom_of_full 3967 (subRefute_of_all s134)) ball_nil) o135
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s136 : SubRefuteFrom 7518028224 INP_ALL 5 := transportA [(30,31),(29,32),(28,30),(27,31),(26,32),(25,30),(24,31),(23,32),(22,30),(21,31),(20,32),(19,30),(18,19),(17,20),(16,18),(15,31),(14,32),(13,30),(12,19),(11,20),(10,18),(9,19),(7,19),(6,19),(5,20),(4,18),(3,19),(2,20),(1,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s6
abbrev L137 : List (ℕ × ℕ) := [(7518028224,6)]
abbrev I137 : List W := mkInpwA 16110060480 1075314944 L137 (inpA 3967)
abbrev f137 (k : ℕ) (s : St) : Bool := !noptF 16110060480 1075314944 15034745536 4294967295 32 k s.ls s.pz s.ws
abbrev r137 : List St := (I137.sublists.filter (okRoot 4294967295 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c137 : checkNodeS 16110060480 1075314944 15034745536 4294967295 32 32 6 L137 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o137 : r137.all (f137 6) = true := by decide +kernel
lemma s137 : SubRefuteFrom 16110060480 (inpA 3967) 6 := prove_submatAS c137 (bc (subRefuteFrom_of_full 3967 (subRefute_of_all s136)) ball_nil) o137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s138 : SubRefuteFrom 16357786560 (inpA 3967) 6 := transportA [(25,27),(23,25),(22,26),(21,27),(20,24),(19,25),(18,26),(9,33),(8,30),(7,31),(6,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s139 : SubRefuteFrom 7633633735 INP_ALL 6 := transportA [(31,32),(30,32),(29,31),(28,30),(27,32),(25,30),(24,30),(23,31),(22,25),(21,32),(20,26),(19,24),(18,30),(17,31),(16,25),(15,32),(14,26),(13,24),(12,30),(11,31),(10,30),(9,31),(8,25),(7,30),(5,6),(4,6),(3,30),(2,24),(1,3),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
abbrev L140 : List (ℕ × ℕ) := [(234881934,7),(16357786560,7),(7633633735,7),(11995709451,6)]
abbrev I140 : List W := mkInpwA 16357786575 1124073740 L140 (inpA 3967)
abbrev f140 (k : ℕ) (s : St) : Bool := !noptF 16357786575 1124073740 15233712835 0xfffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev r140 : List St := (I140.sublists.filter (okRoot 0xfffffffffffffff 8521760 9050209 8)).map (fun l => ⟨0, Nat.sub 9050209 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c140 : checkNodeS 16357786575 1124073740 15233712835 0xfffffffffffffff 8521760 9050209 8 L140 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o140 : r140.all (f140 8) = true := by decide +kernel
lemma s140 : SubRefuteFrom 16357786575 (inpA 3967) 8 := prove_submatAS c140 (bc s130 (bc s138 (bc (subRefuteFrom_of_full 3967 (subRefute_of_all s139)) (bc (subRefuteFrom_of_full 3967 (subRefute_of_all s125)) ball_nil)))) o140
abbrev L141 : List (ℕ × ℕ) := []
abbrev I141 : List W := mkInpwA 102236166 35127300 L141 (inpA 3967)
abbrev f141 (k : ℕ) (s : St) : Bool := !noptF 102236166 35127300 67108866 255 0 k s.ls s.pz s.ws
abbrev r141 : List St := (I141.sublists.filter (okRoot 255 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c141 : checkNodeS 102236166 35127300 67108866 255 0 0 4 L141 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o141 : r141.all (f141 4) = true := by decide +kernel
lemma s141 : SubRefuteFrom 102236166 (inpA 3967) 4 := prove_submatAS c141 ball_nil o141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s142 : SubRefuteFrom 102236544 (inpA 3967) 4 := transportA [(6,8),(5,7),(4,8),(3,7),(2,8),(1,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s141
abbrev L143 : List (ℕ × ℕ) := [(7635468295,8),(7635468736,8),(7633633735,7),(7518027783,6),(102236544,5)]
abbrev I143 : List W := mkInpwA 7635468743 1125646596 L143 (inpA 3967)
abbrev f143 (k : ℕ) (s : St) : Bool := !noptF 7635468743 1125646596 6509822147 0xffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev r143 : List St := (I143.sublists.filter (okRoot 0xffffffffffffff 545392672 596252704 8)).map (fun l => ⟨0, Nat.sub 596252704 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c143 : checkNodeS 7635468743 1125646596 6509822147 0xffffffffffffff 545392672 596252704 8 L143 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o143 : r143.all (f143 8) = true := by decide +kernel
lemma s143 : SubRefuteFrom 7635468743 (inpA 3967) 8 := prove_submatAS c143 (bc (subRefuteFrom_of_full 3967 (subRefute_of_all s122)) (bc (subRefuteFrom_of_full 3967 (subRefute_of_all s134)) (bc (subRefuteFrom_of_full 3967 (subRefute_of_all s139)) (bc (subRefuteFrom_of_full 3967 (subRefute_of_all s52)) (bc s142 ball_nil))))) o143
abbrev L144 : List (ℕ × ℕ) := []
abbrev I144 : List W := mkInpwA 11814044363 1074266120 L144 (inpA 3967)
abbrev f144 (k : ℕ) (s : St) : Bool := !noptF 11814044363 1074266120 10739778243 134217727 0 k s.ls s.pz s.ws
abbrev r144 : List St := (I144.sublists.filter (okRoot 134217727 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c144 : checkNodeS 11814044363 1074266120 10739778243 134217727 0 0 6 L144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o144 : r144.all (f144 6) = true := by decide +kernel
lemma s144 : SubRefuteFrom 11814044363 (inpA 3967) 6 := prove_submatAS c144 ball_nil o144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s145 : SubRefuteFrom 119275968 INP_ALL 5 := transportA [(23,26),(22,25),(21,24),(19,20),(18,24),(17,26),(16,25),(15,24),(14,26),(13,25),(8,25),(7,26),(6,24),(5,25),(4,26),(3,24),(2,25),(1,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s13
abbrev L146 : List (ℕ × ℕ) := [(16361717775,10),(15270937486,9),(255591375,9),(16361718720,9),(16357786575,9),(7635468743,9),(11814044363,7),(119275968,6)]
abbrev I146 : List W := mkInpwA 16361718735 1125646604 L146 (inpA 3967)
abbrev f146 (k : ℕ) (s : St) : Bool := !noptF 16361718735 1125646604 15236072131 0xffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev r146 : List St := (I146.sublists.filter (okRoot 0xffffffffffffffffffffffff 0x820820820820 0x923861861860 10)).map (fun l => ⟨0, Nat.sub 0x923861861860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c146 : checkNodeS 16361718735 1125646604 15236072131 0xffffffffffffffffffffffff 0x820820820820 0x923861861860 10 L146 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o146 : r146.all (f146 10) = true := by decide +kernel
lemma s146 : SubRefuteFrom 16361718735 (inpA 3967) 10 := prove_submatAS c146 (bc s129 (bc s132 (bc (subRefuteFrom_of_full 3967 (subRefute_of_all s133)) (bc s135 (bc s140 (bc s143 (bc s144 (bc (subRefuteFrom_of_full 3967 (subRefute_of_all s145)) ball_nil)))))))) o146
abbrev L147 : List (ℕ × ℕ) := [(16361718735,11)]
abbrev I147 : List W := mkInpwA 33814218719 18578145548 L147 (inpA 3967)
abbrev f147 (k : ℕ) (s : St) : Bool := !noptF 33814218719 18578145548 15236073171 0x3ffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev r147 : List St := (I147.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 32 32 11)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c147 : checkNodeS 33814218719 18578145548 15236073171 0x3ffffffffffffffffffffffffffffffffffffff 32 32 11 L147 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o147 : r147.all (f147 11) = true := by decide +kernel
lemma s147 : SubRefuteFrom 33814218719 (inpA 3967) 11 := prove_submatAS c147 (bc s146 ball_nil) o147
abbrev L148 : List (ℕ × ℕ) := []
abbrev I148 : List W := mkInpwA 469763868 268435724 L148 (inpA 3071)
abbrev f148 (k : ℕ) (s : St) : Bool := !noptF 469763868 268435724 201328144 1048575 0 k s.ls s.pz s.ws
abbrev r148 : List St := (I148.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c148 : checkNodeS 469763868 268435724 201328144 1048575 0 0 6 L148 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o148 : r148.all (f148 6) = true := by decide +kernel
lemma s148 : SubRefuteFrom 469763868 (inpA 3071) 6 := prove_submatAS c148 ball_nil o148
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s149 : SubRefuteFrom 30064772892 (inpA 3071) 6 := transportA [(31,34),(30,33),(29,32),(28,34),(27,33),(26,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s148
abbrev L150 : List (ℕ × ℕ) := [(30064772892,7)]
abbrev I150 : List W := mkInpwA 32212256670 17179869452 L150 (inpA 3071)
abbrev f150 (k : ℕ) (s : St) : Bool := !noptF 32212256670 17179869452 15032387218 4294967295 32 k s.ls s.pz s.ws
abbrev r150 : List St := (I150.sublists.filter (okRoot 4294967295 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c150 : checkNodeS 32212256670 17179869452 15032387218 4294967295 32 32 7 L150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o150 : r150.all (f150 7) = true := by decide +kernel
lemma s150 : SubRefuteFrom 32212256670 (inpA 3071) 7 := prove_submatAS c150 (bc s149 ball_nil) o150
abbrev L151 : List (ℕ × ℕ) := []
abbrev I151 : List W := mkInpwA 114716 65548 L151 (inpA 3071)
abbrev f151 (k : ℕ) (s : St) : Bool := !noptF 114716 65548 49168 511 0 k s.ls s.pz s.ws
abbrev r151 : List St := (I151.sublists.filter (okRoot 511 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c151 : checkNodeS 114716 65548 49168 511 0 0 4 L151 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o151 : r151.all (f151 4) = true := by decide +kernel
lemma s151 : SubRefuteFrom 114716 (inpA 3071) 4 := prove_submatAS c151 ball_nil o151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s152 : SubRefuteFrom 469762076 (inpA 3071) 4 := transportA [(25,28),(24,27),(23,26),(22,28),(21,27),(20,26),(19,28),(18,27),(17,26),(16,28),(15,27),(14,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s151
abbrev L153 : List (ℕ × ℕ) := []
abbrev I153 : List W := mkInpwA 86037 65540 L153 (inpA 3071)
abbrev f153 (k : ℕ) (s : St) : Bool := !noptF 86037 65540 20497 255 0 k s.ls s.pz s.ws
abbrev r153 : List St := (I153.sublists.filter (okRoot 255 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c153 : checkNodeS 86037 65540 20497 255 0 0 4 L153 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o153 : r153.all (f153 4) = true := by decide +kernel
lemma s153 : SubRefuteFrom 86037 (inpA 3071) 4 := prove_submatAS c153 ball_nil o153
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s154 : SubRefuteFrom 469763840 (inpA 3071) 4 := transportA [(25,28),(24,27),(23,26),(22,28),(21,27),(20,26),(19,28),(18,27),(17,26),(16,28),(15,27),(14,26),(13,27),(12,27),(7,10),(6,9),(5,8),(4,10),(3,9),(2,8),(1,9),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s153
abbrev L155 : List (ℕ × ℕ) := [(30064772892,7),(469762076,5),(469763840,5)]
abbrev I155 : List W := mkInpwA 30534534940 17448304908 L155 (inpA 3071)
abbrev f155 (k : ℕ) (s : St) : Bool := !noptF 30534534940 17448304908 13086230032 34359738367 133152 k s.ls s.pz s.ws
abbrev r155 : List St := (I155.sublists.filter (okRoot 34359738367 133152 141472 7)).map (fun l => ⟨0, Nat.sub 141472 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c155 : checkNodeS 30534534940 17448304908 13086230032 34359738367 133152 141472 7 L155 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o155 : r155.all (f155 7) = true := by decide +kernel
lemma s155 : SubRefuteFrom 30534534940 (inpA 3071) 7 := prove_submatAS c155 (bc s149 (bc s152 (bc s154 ball_nil))) o155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s156 : SubRefuteFrom 23991418902 INP_ALL 5 := transportA [(33,34),(32,34),(31,32),(30,31),(29,34),(28,32),(27,28),(26,28),(25,28),(24,31),(23,34),(22,32),(21,26),(20,25),(19,28),(18,31),(17,34),(16,32),(15,26),(14,25),(13,28),(12,31),(11,34),(10,32),(9,31),(8,34),(7,32),(4,25),(3,25),(2,28),(1,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s157 : SubRefuteFrom 23991420288 INP_ALL 5 := transportA [(33,34),(31,32),(30,34),(29,31),(28,31),(27,32),(25,34),(24,25),(23,28),(22,31),(21,32),(20,26),(19,34),(18,25),(17,28),(16,31),(15,32),(14,26),(13,34),(12,25),(11,28),(10,26),(9,31),(8,34),(7,32),(6,25),(5,28),(4,26),(3,25),(2,28),(1,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s158 : SubRefuteFrom 28353495066 INP_ALL 5 := transportA [(32,34),(31,33),(30,31),(29,34),(28,33),(26,28),(24,31),(23,34),(22,33),(21,27),(20,28),(19,25),(18,31),(17,34),(16,33),(15,27),(14,28),(13,25),(12,31),(11,34),(10,33),(9,31),(8,34),(7,33),(4,28),(3,25),(2,28),(1,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s6
abbrev L159 : List (ℕ × ℕ) := [(32212256670,8),(30534534940,8),(469763868,7),(23991418902,6),(23991420288,6),(28353495066,6),(469762076,5),(469763840,5)]
abbrev I159 : List W := mkInpwA 32715573150 17481859340 L159 (inpA 3071)
abbrev f159 (k : ℕ) (s : St) : Bool := !noptF 32715573150 17481859340 15233713810 0xfffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev r159 : List St := (I159.sublists.filter (okRoot 0xfffffffffffffff 0x820820820820 0x9248e38e2861 9)).map (fun l => ⟨0, Nat.sub 0x9248e38e2861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c159 : checkNodeS 32715573150 17481859340 15233713810 0xfffffffffffffff 0x820820820820 0x9248e38e2861 9 L159 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j159_0 : (r159.take 1).all (f159 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j159_1 : ((r159.drop 1).take 1).all (f159 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j159_2 : ((r159.drop 2).take 1).all (f159 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j159_3 : ((r159.drop 3).take 1).all (f159 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j159_4 : (r159.drop 4).all (f159 9) = true := by decide +kernel
lemma o159 : r159.all (f159 9) = true :=
  all_first r159 (f159 9) 1 j159_0 (all_next r159 (f159 9) 1 1 j159_1 (all_next r159 (f159 9) 2 1 j159_2 (all_next r159 (f159 9) 3 1 j159_3 j159_4)))
lemma s159 : SubRefuteFrom 32715573150 (inpA 3071) 9 := prove_submatAS c159 (bc s150 (bc s155 (bc s148 (bc (subRefuteFrom_of_full 3071 (subRefute_of_all s156)) (bc (subRefuteFrom_of_full 3071 (subRefute_of_all s157)) (bc (subRefuteFrom_of_full 3071 (subRefute_of_all s158)) (bc s152 (bc s154 ball_nil)))))))) o159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s160 : SubRefuteFrom 10383399 INP_ALL 6 := transportA [(22,23),(21,23),(19,20),(16,17),(15,17),(5,17),(4,17),(3,17),(2,13),(1,14),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s161 : SubRefuteFrom 630607909 INP_ALL 6 := transportA [(28,29),(27,29),(25,29),(22,26),(21,29),(20,23),(19,24),(18,24),(17,24),(16,20),(15,26),(14,26),(13,29),(12,17),(11,23),(10,18),(9,12),(8,24),(7,17),(6,23),(5,17),(4,23),(3,17),(2,29),(1,5),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
abbrev L162 : List (ℕ × ℕ) := [(7454748,6)]
abbrev I162 : List W := mkInpwA 7987230 5840908 L162 INP_ALL
abbrev f162 (k : ℕ) (s : St) : Bool := !noptF 7987230 5840908 2146322 34359738367 32 k s.ls s.pz s.ws
abbrev r162 : List St := (I162.sublists.filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c162 : checkNodeS 7987230 5840908 2146322 34359738367 32 32 6 L162 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o162 : r162.all (f162 6) = true := by decide +kernel
lemma s162 : SubRefuteFrom 7987230 INP_ALL 6 := prove_submatAS c162 (bc s24 ball_nil) o162
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s163 : SubRefuteFrom 647651366 INP_ALL 6 := transportA [(28,29),(27,29),(26,29),(25,29),(24,26),(23,29),(22,25),(21,23),(20,26),(19,26),(18,20),(17,26),(16,29),(15,20),(14,23),(13,17),(12,26),(11,26),(10,26),(9,26),(8,26),(7,26),(6,26),(5,20),(4,26),(3,20),(2,20),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s162
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s164 : SubRefuteFrom 630607872 INP_ALL 5 := transportA [(28,29),(27,29),(25,29),(24,26),(22,24),(21,29),(20,29),(19,26),(18,24),(16,23),(15,18),(14,23),(13,20),(12,24),(11,29),(10,26),(9,12),(8,17),(7,14),(6,24),(5,29),(4,26),(3,24),(2,29),(1,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s6
abbrev L165 : List (ℕ × ℕ) := [(630607872,6)]
abbrev I165 : List W := mkInpwA 664694784 588914688 L165 INP_ALL
abbrev f165 (k : ℕ) (s : St) : Bool := !noptF 664694784 588914688 75780096 34359738367 32 k s.ls s.pz s.ws
abbrev r165 : List St := (I165.sublists.filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c165 : checkNodeS 664694784 588914688 75780096 34359738367 32 32 6 L165 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o165 : r165.all (f165 6) = true := by decide +kernel
lemma s165 : SubRefuteFrom 664694784 INP_ALL 6 := prove_submatAS c165 (bc s164 ball_nil) o165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s166 : SubRefuteFrom 117469191 INP_ALL 5 := transportA [(25,26),(23,25),(22,26),(21,24),(20,25),(19,26),(18,24),(17,25),(16,26),(15,24),(14,26),(13,25),(11,13),(10,14),(9,12),(8,13),(7,14),(3,24),(2,25),(1,26),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s167 : SubRefuteFrom 119275527 INP_ALL 5 := transportA [(23,26),(22,25),(21,24),(19,20),(18,24),(17,26),(16,25),(15,24),(14,26),(13,25),(3,24),(2,25),(1,26),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s168 : SubRefuteFrom 620908581 INP_ALL 5 := transportA [(28,29),(27,29),(26,29),(25,26),(24,29),(23,24),(22,26),(21,29),(20,24),(19,26),(18,29),(16,24),(15,26),(14,24),(13,29),(11,17),(10,14),(9,12),(8,17),(7,14),(5,24),(4,24),(3,24),(2,29),(1,26),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s169 : SubRefuteFrom 647495718 INP_ALL 5 := transportA [(28,29),(27,29),(25,26),(24,29),(23,26),(22,25),(21,23),(19,20),(18,29),(17,26),(16,25),(15,29),(14,26),(13,25),(5,29),(4,29),(3,29),(2,25),(1,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s13
abbrev L170 : List (ℕ × ℕ) := [(10383399,7),(630607909,7),(647651366,7),(664694784,7),(117469191,6),(119275527,6),(620908581,6),(647495718,6)]
abbrev I170 : List W := mkInpwA 664694823 588914692 L170 INP_ALL
abbrev f170 (k : ℕ) (s : St) : Bool := !noptF 664694823 588914692 75780131 0xffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev r170 : List St := (I170.sublists.filter (okRoot 0xffffffffffffffff 0x820820820820 0x8a28a2861861 8)).map (fun l => ⟨0, Nat.sub 0x8a28a2861861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c170 : checkNodeS 664694823 588914692 75780131 0xffffffffffffffff 0x820820820820 0x8a28a2861861 8 L170 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j170_0 : (r170.take 24).all (f170 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j170_1 : (r170.drop 24).all (f170 8) = true := by decide +kernel
lemma o170 : r170.all (f170 8) = true :=
  all_first r170 (f170 8) 24 j170_0 j170_1
lemma s170 : SubRefuteFrom 664694823 INP_ALL 8 := prove_submatAS c170 (bc s160 (bc s161 (bc s163 (bc s165 (bc s166 (bc s167 (bc s168 (bc s169 ball_nil)))))))) o170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s171 : SubRefuteFrom 32723435550 INP_ALL 8 := transportA [(32,34),(31,33),(30,32),(29,31),(28,31),(27,33),(26,27),(25,31),(24,34),(23,26),(22,31),(20,33),(19,20),(18,32),(17,25),(16,19),(15,31),(14,21),(13,19),(12,31),(5,27),(4,5),(3,33),(2,3),(1,21),(0,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s170
abbrev L172 : List (ℕ × ℕ) := []
abbrev I172 : List W := mkInpwA 7454748 5308428 L172 (inpA 3071)
abbrev f172 (k : ℕ) (s : St) : Bool := !noptF 7454748 5308428 2146320 1048575 0 k s.ls s.pz s.ws
abbrev r172 : List St := (I172.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c172 : checkNodeS 7454748 5308428 2146320 1048575 0 0 6 L172 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o172 : r172.all (f172 6) = true := by decide +kernel
lemma s172 : SubRefuteFrom 7454748 (inpA 3071) 6 := prove_submatAS c172 ball_nil o172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s173 : SubRefuteFrom 477102108 (inpA 3071) 6 := transportA [(25,28),(24,27),(23,26),(19,28),(18,27),(17,26),(16,28),(15,27),(14,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s172
abbrev L174 : List (ℕ × ℕ) := [(477102108,7),(469763868,7)]
abbrev I174 : List W := mkInpwA 477103900 273678604 L174 (inpA 3071)
abbrev f174 (k : ℕ) (s : St) : Bool := !noptF 477103900 273678604 203425296 68719476735 2080 k s.ls s.pz s.ws
abbrev r174 : List St := (I174.sublists.filter (okRoot 68719476735 2080 2080 7)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c174 : checkNodeS 477103900 273678604 203425296 68719476735 2080 2080 7 L174 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o174 : r174.all (f174 7) = true := by decide +kernel
lemma s174 : SubRefuteFrom 477103900 (inpA 3071) 7 := prove_submatAS c174 (bc s173 (bc s148 ball_nil)) o174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s175 : SubRefuteFrom 30072112924 (inpA 3071) 7 := transportA [(31,34),(30,33),(29,32),(28,34),(27,33),(26,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s176 : SubRefuteFrom 23997186070 INP_ALL 6 := transportA [(33,34),(31,32),(30,34),(29,31),(28,31),(27,32),(26,31),(25,32),(24,34),(23,26),(22,32),(21,25),(20,31),(19,20),(18,32),(17,25),(14,31),(13,19),(12,31),(11,14),(10,13),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s177 : SubRefuteFrom 23997187456 INP_ALL 6 := transportA [(33,34),(31,32),(30,34),(29,31),(28,31),(27,32),(26,31),(25,32),(24,34),(23,26),(22,32),(21,25),(20,31),(19,20),(18,32),(17,25),(14,31),(13,19),(12,31),(11,14),(10,13),(9,12),(8,11),(7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s165
abbrev L178 : List (ℕ × ℕ) := []
abbrev I178 : List W := mkInpwA 425985625 289406984 L178 (inpA 3071)
abbrev f178 (k : ℕ) (s : St) : Bool := !noptF 425985625 289406984 136578641 4294967295 0 k s.ls s.pz s.ws
abbrev r178 : List St := (I178.sublists.filter (okRoot 4294967295 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c178 : checkNodeS 425985625 289406984 136578641 4294967295 0 0 6 L178 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o178 : r178.all (f178 6) = true := by decide +kernel
lemma s178 : SubRefuteFrom 425985625 (inpA 3071) 6 := prove_submatAS c178 ball_nil o178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s179 : SubRefuteFrom 27924104858 (inpA 3071) 6 := transportA [(32,34),(31,34),(30,33),(29,31),(28,34),(27,33),(26,31),(25,31),(24,31),(22,34),(21,33),(19,31),(18,31),(6,7),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s178
abbrev L180 : List (ℕ × ℕ) := []
abbrev I180 : List W := mkInpwA 5324820 5308420 L180 (inpA 3071)
abbrev f180 (k : ℕ) (s : St) : Bool := !noptF 5324820 5308420 16400 255 0 k s.ls s.pz s.ws
abbrev r180 : List St := (I180.sublists.filter (okRoot 255 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c180 : checkNodeS 5324820 5308420 16400 255 0 0 4 L180 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o180 : r180.all (f180 4) = true := by decide +kernel
lemma s180 : SubRefuteFrom 5324820 (inpA 3071) 4 := prove_submatAS c180 ball_nil o180
abbrev L181 : List (ℕ × ℕ) := [(5324820,5)]
abbrev I181 : List W := mkInpwA 5591061 5308420 L181 (inpA 3071)
abbrev f181 (k : ℕ) (s : St) : Bool := !noptF 5591061 5308420 282641 1048575 32 k s.ls s.pz s.ws
abbrev r181 : List St := (I181.sublists.filter (okRoot 1048575 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c181 : checkNodeS 5591061 5308420 282641 1048575 32 32 5 L181 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o181 : r181.all (f181 5) = true := by decide +kernel
lemma s181 : SubRefuteFrom 5591061 (inpA 3071) 5 := prove_submatAS c181 (bc s180 ball_nil) o181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s182 : SubRefuteFrom 477103872 (inpA 3071) 5 := transportA [(27,28),(25,27),(24,28),(23,26),(21,28),(19,27),(18,21),(17,26),(16,28),(15,27),(14,26),(13,27),(12,27),(7,10),(6,9),(5,8),(4,10),(3,9),(2,8),(1,9),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s181
abbrev L183 : List (ℕ × ℕ) := [(32715573150,10),(32723435550,9),(477103900,8),(30072112924,8),(23997186070,7),(23997187456,7),(27924104858,7),(477103872,6)]
abbrev I183 : List W := mkInpwA 32723437470 17487626508 L183 (inpA 3071)
abbrev f183 (k : ℕ) (s : St) : Bool := !noptF 32723437470 17487626508 15235810962 0x7ffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev r183 : List St := (I183.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x820820820820 0x9238e38a2860 10)).map (fun l => ⟨0, Nat.sub 0x9238e38a2860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c183 : checkNodeS 32723437470 17487626508 15235810962 0x7ffffffffffffffffffffffff 0x820820820820 0x9238e38a2860 10 L183 = true := by decide +kernel
abbrev el183_0 : List St := r183
abbrev ek183_0 : List St := el183_0.flatMap (kidsL 32723437470 0x7ffffffffffffffffffffffff 0x820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ng183_0 : el183_0.all (fun s => !isGoalW 17487626508 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j183_0e_0 : (ek183_0.take 6).all (f183 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j183_0e_1 : ((ek183_0.drop 6).take 3).all (f183 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j183_0e_2 : ((ek183_0.drop 9).take 6).all (f183 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j183_0e_3 : (ek183_0.drop 15).all (f183 9) = true := by decide +kernel
lemma o183_0e : ek183_0.all (f183 9) = true :=
  all_first ek183_0 (f183 9) 6 j183_0e_0 (all_next ek183_0 (f183 9) 6 3 j183_0e_1 (all_next ek183_0 (f183 9) 9 6 j183_0e_2 j183_0e_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o183 : r183.all (f183 10) = true :=
  expand_refute 32723437470 17487626508 15235810962 0x7ffffffffffffffffffffffff 0x820820820820 7 el183_0 ng183_0 o183_0e
lemma s183 : SubRefuteFrom 32723437470 (inpA 3071) 10 := prove_submatAS c183 (bc s159 (bc (subRefuteFrom_of_full 3071 (subRefute_of_all s171)) (bc s174 (bc s175 (bc (subRefuteFrom_of_full 3071 (subRefute_of_all s176)) (bc (subRefuteFrom_of_full 3071 (subRefute_of_all s177)) (bc s179 (bc s182 ball_nil)))))))) o183
abbrev L184 : List (ℕ × ℕ) := [(32723437470,11)]
abbrev I184 : List W := mkInpwA 33814218719 18578145548 L184 (inpA 3071)
abbrev f184 (k : ℕ) (s : St) : Bool := !noptF 33814218719 18578145548 15236073171 0x3ffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev r184 : List St := (I184.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 32 32 11)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c184 : checkNodeS 33814218719 18578145548 15236073171 0x3ffffffffffffffffffffffffffffffffffffff 32 32 11 L184 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o184 : r184.all (f184 11) = true := by decide +kernel
lemma s184 : SubRefuteFrom 33814218719 (inpA 3071) 11 := prove_submatAS c184 (bc s183 ball_nil) o184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s185 : SubRefuteFrom 783810606 INP_ALL 7 := transportA [(28,29),(25,29),(24,25),(22,27),(18,26),(17,29),(16,25),(15,27),(14,26),(13,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s186 : SubRefuteFrom 117469639 INP_ALL 6 := transportA [(25,26),(24,26),(23,25),(22,24),(21,26),(20,25),(19,24),(18,26),(17,25),(16,24),(15,26),(14,26),(13,25),(12,13),(11,12),(10,13),(9,12),(8,24),(7,13),(6,7),(5,7),(4,7),(3,13),(2,25),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
abbrev L187 : List (ℕ × ℕ) := [(117469639,7)]
abbrev I187 : List W := mkInpwA 119304647 51912964 L187 INP_ALL
abbrev f187 (k : ℕ) (s : St) : Bool := !noptF 119304647 51912964 67391683 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev r187 : List St := (I187.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c187 : checkNodeS 119304647 51912964 67391683 0xffffffffffffff 32 32 7 L187 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o187 : r187.all (f187 7) = true := by decide +kernel
lemma s187 : SubRefuteFrom 119304647 INP_ALL 7 := prove_submatAS c187 (bc s186 ball_nil) o187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s188 : SubRefuteFrom 238609294 INP_ALL 7 := transportA [(24,27),(19,20),(18,21),(15,27),(14,26),(13,25),(12,27),(9,27),(8,25),(7,26),(6,27),(3,15),(2,13),(1,14),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s189 : SubRefuteFrom 503318430 INP_ALL 6 := transportA [(24,28),(23,27),(22,26),(21,25),(20,28),(19,27),(18,26),(17,25),(16,28),(15,27),(14,26),(13,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s190 : SubRefuteFrom 234939278 INP_ALL 6 := transportA [(24,27),(23,26),(22,25),(21,27),(20,26),(19,25),(18,27),(17,26),(16,25),(12,27),(11,26),(10,27),(7,15),(6,26),(5,26),(4,26),(3,8),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s191 : SubRefuteFrom 469878556 INP_ALL 6 := transportA [(25,28),(24,27),(23,26),(22,28),(21,27),(20,26),(19,28),(18,27),(17,26),(16,28),(15,27),(14,26),(13,16),(12,15),(11,14),(10,27),(7,15),(6,14),(5,14),(4,26),(3,8),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
abbrev L192 : List (ℕ × ℕ) := []
abbrev I192 : List W := mkInpwA 122910 73740 L192 INP_ALL
abbrev f192 (k : ℕ) (s : St) : Bool := !noptF 122910 73740 49170 65535 0 k s.ls s.pz s.ws
abbrev r192 : List St := (I192.sublists.filter (okRoot 65535 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c192 : checkNodeS 122910 73740 49170 65535 0 0 4 L192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o192 : r192.all (f192 4) = true := by decide +kernel
lemma s192 : SubRefuteFrom 122910 INP_ALL 4 := prove_submatAS c192 ball_nil o192
abbrev L193 : List (ℕ × ℕ) := []
abbrev I193 : List W := mkInpwA 57358 8204 L193 INP_ALL
abbrev f193 (k : ℕ) (s : St) : Bool := !noptF 57358 8204 49154 511 0 k s.ls s.pz s.ws
abbrev r193 : List St := (I193.sublists.filter (okRoot 511 0 0 3)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c193 : checkNodeS 57358 8204 49154 511 0 0 3 L193 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o193 : r193.all (f193 3) = true := by decide +kernel
lemma s193 : SubRefuteFrom 57358 INP_ALL 3 := prove_submatAS c193 ball_nil o193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s194 : SubRefuteFrom 91520 INP_ALL 3 := transportA [(15,16),(10,16),(9,16),(8,13),(7,14),(6,16),(5,13),(4,14),(3,16),(2,13),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s193
abbrev L195 : List (ℕ × ℕ) := [(503318430,7),(234939278,7),(469878556,7),(122910,5),(91520,4)]
abbrev I195 : List W := mkInpwA 503441310 302063884 L195 INP_ALL
abbrev f195 (k : ℕ) (s : St) : Bool := !noptF 503441310 302063884 201377426 0x7fffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev r195 : List St := (I195.sublists.filter (okRoot 0x7fffffffffffffff 545392672 596248608 7)).map (fun l => ⟨0, Nat.sub 596248608 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c195 : checkNodeS 503441310 302063884 201377426 0x7fffffffffffffff 545392672 596248608 7 L195 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o195 : r195.all (f195 7) = true := by decide +kernel
lemma s195 : SubRefuteFrom 503441310 INP_ALL 7 := prove_submatAS c195 (bc s189 (bc s190 (bc s191 (bc s192 (bc s194 ball_nil))))) o195
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s196 : SubRefuteFrom 771943342 INP_ALL 7 := transportA [(28,29),(16,17),(10,11),(4,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s195
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s197 : SubRefuteFrom 647653760 INP_ALL 6 := transportA [(28,29),(27,29),(25,26),(24,29),(23,29),(22,25),(21,26),(19,20),(18,23),(17,20),(16,29),(15,23),(14,23),(13,17),(12,20),(11,14),(10,20),(9,14),(8,26),(7,8),(6,20),(5,14),(4,26),(3,8),(2,20),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s162
abbrev L198 : List (ℕ × ℕ) := [(12249984,7),(647653760,7)]
abbrev I198 : List W := mkInpwA 784001920 572137728 L198 INP_ALL
abbrev f198 (k : ℕ) (s : St) : Bool := !noptF 784001920 572137728 211864192 0x7fffffffffffffff 2080 k s.ls s.pz s.ws
abbrev r198 : List St := (I198.sublists.filter (okRoot 0x7fffffffffffffff 2080 2080 7)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c198 : checkNodeS 784001920 572137728 211864192 0x7fffffffffffffff 2080 2080 7 L198 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o198 : r198.all (f198 7) = true := by decide +kernel
lemma s198 : SubRefuteFrom 784001920 INP_ALL 7 := prove_submatAS c198 (bc s89 (bc s197 ball_nil)) o198
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s199 : SubRefuteFrom 738380588 INP_ALL 6 := transportA [(28,29),(27,29),(26,29),(25,27),(24,26),(23,29),(22,27),(21,26),(20,29),(19,27),(18,26),(17,27),(16,29),(15,26),(13,17),(12,15),(11,26),(10,27),(7,15),(6,26),(5,14),(4,26),(3,8),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
abbrev L200 : List (ℕ × ℕ) := [(11182122,6)]
abbrev I200 : List W := mkInpwA 15708219 4923400 L200 INP_ALL
abbrev f200 (k : ℕ) (s : St) : Bool := !noptF 15708219 4923400 10784819 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev r200 : List St := (I200.sublists.filter (okRoot 0x3fffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c200 : checkNodeS 15708219 4923400 10784819 0x3fffffffffffff 32 32 6 L200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o200 : r200.all (f200 6) = true := by decide +kernel
lemma s200 : SubRefuteFrom 15708219 INP_ALL 6 := prove_submatAS c200 (bc s15 ball_nil) o200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s201 : SubRefuteFrom 715827882 INP_ALL 6 := transportA [(28,29),(26,29),(24,27),(22,29),(20,25),(18,27),(17,19),(16,25),(12,27),(11,12),(8,9),(7,27),(6,9),(5,21),(4,27),(2,9),(1,15),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s200
abbrev L202 : List (ℕ × ℕ) := [(12250030,9),(783810606,8),(238609294,8),(771943342,8),(784001920,8),(647651366,7),(738380588,7),(715827882,7)]
abbrev I202 : List W := mkInpwA 784001966 572137740 L202 INP_ALL
abbrev f202 (k : ℕ) (s : St) : Bool := !noptF 784001966 572137740 211864226 0x7ffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev r202 : List St := (I202.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x820820820820 0x8a28a1861860 9)).map (fun l => ⟨0, Nat.sub 0x8a28a1861860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c202 : checkNodeS 784001966 572137740 211864226 0x7ffffffffffffffffffffffff 0x820820820820 0x8a28a1861860 9 L202 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o202 : r202.all (f202 9) = true := by decide +kernel
lemma s202 : SubRefuteFrom 784001966 INP_ALL 9 := prove_submatAS c202 (bc s94 (bc s185 (bc s188 (bc s196 (bc s198 (bc s163 (bc s199 (bc s201 ball_nil)))))))) o202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s203 : SubRefuteFrom 31632656221 INP_ALL 9 := transportA [(32,34),(31,32),(30,33),(29,30),(27,33),(26,32),(25,34),(24,28),(23,26),(22,27),(19,22),(18,26),(17,24),(16,28),(15,27),(14,26),(13,28),(10,11),(7,10),(6,7),(4,5),(1,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s204 : SubRefuteFrom 31146116957 INP_ALL 8 := transportA [(32,34),(31,32),(30,33),(29,30),(28,34),(27,32),(26,33),(25,30),(24,34),(23,32),(22,33),(19,22),(18,32),(17,30),(16,34),(15,33),(14,32),(13,34),(10,11),(7,10),(6,7),(4,5),(1,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s94
abbrev L205 : List (ℕ × ℕ) := [(255590415,8),(7635468295,8)]
abbrev I205 : List W := mkInpwA 16361717775 1125646348 L205 INP_ALL
abbrev f205 (k : ℕ) (s : St) : Bool := !noptF 16361717775 1125646348 15236071427 0x7fffffffffffffff 2080 k s.ls s.pz s.ws
abbrev r205 : List St := (I205.sublists.filter (okRoot 0x7fffffffffffffff 2080 2080 8)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c205 : checkNodeS 16361717775 1125646348 15236071427 0x7fffffffffffffff 2080 2080 8 L205 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o205 : r205.all (f205 8) = true := by decide +kernel
lemma s205 : SubRefuteFrom 16361717775 INP_ALL 8 := prove_submatAS c205 (bc s121 (bc s122 ball_nil)) o205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s206 : SubRefuteFrom 32220241950 INP_ALL 8 := transportA [(31,34),(30,31),(29,33),(28,32),(27,34),(26,31),(25,32),(24,34),(23,32),(22,23),(21,32),(20,33),(19,20),(18,32),(17,19),(16,17),(15,31),(14,21),(13,19),(12,31),(5,15),(4,5),(3,33),(2,3),(1,21),(0,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s207 : SubRefuteFrom 15036113806 INP_ALL 7 := transportA [(31,33),(29,34),(28,30),(27,29),(26,28),(25,27),(24,26),(23,25),(22,23),(21,32),(20,23),(19,22),(17,24),(16,23),(15,22),(14,18),(13,17),(12,16),(11,12),(10,21),(9,33),(8,15),(7,9),(6,15),(5,11),(4,10),(3,6),(2,5),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s208 : SubRefuteFrom 23622411670 INP_ALL 6 := transportA [(33,34),(32,34),(31,32),(30,31),(29,34),(28,32),(27,31),(26,34),(25,32),(24,31),(23,34),(22,32),(21,31),(20,34),(19,32),(18,31),(17,34),(15,32),(13,16),(12,31),(11,34),(9,31),(8,13),(7,10),(6,34),(5,34),(4,10),(3,34),(2,16),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s209 : SubRefuteFrom 23628177430 INP_ALL 6 := transportA [(33,34),(31,32),(30,34),(29,31),(28,32),(27,34),(26,32),(25,34),(24,34),(23,31),(22,24),(21,23),(19,20),(18,32),(17,19),(16,21),(15,18),(14,31),(13,19),(12,31),(11,17),(10,15),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s165
abbrev L210 : List (ℕ × ℕ) := [(23622411670,7),(23628177430,7)]
abbrev I210 : List W := mkInpwA 23628178838 17185710340 L210 INP_ALL
abbrev f210 (k : ℕ) (s : St) : Bool := !noptF 23628178838 17185710340 6442468498 0xffffffffffffff 2080 k s.ls s.pz s.ws
abbrev r210 : List St := (I210.sublists.filter (okRoot 0xffffffffffffff 2080 2080 7)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c210 : checkNodeS 23628178838 17185710340 6442468498 0xffffffffffffff 2080 2080 7 L210 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o210 : r210.all (f210 7) = true := by decide +kernel
lemma s210 : SubRefuteFrom 23628178838 INP_ALL 7 := prove_submatAS c210 (bc s208 (bc s209 ball_nil)) o210
abbrev L211 : List (ℕ × ℕ) := [(7987230,7),(124830,7)]
abbrev I211 : List W := mkInpwA 7989150 5841164 L211 INP_ALL
abbrev f211 (k : ℕ) (s : St) : Bool := !noptF 7989150 5841164 2147986 0xffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev r211 : List St := (I211.sublists.filter (okRoot 0xffffffffffffffff 2080 2080 7)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c211 : checkNodeS 7989150 5841164 2147986 0xffffffffffffffff 2080 2080 7 L211 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o211 : r211.all (f211 7) = true := by decide +kernel
lemma s211 : SubRefuteFrom 7989150 INP_ALL 7 := prove_submatAS c211 (bc s162 (bc s22 ball_nil)) o211
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s212 : SubRefuteFrom 251659215 INP_ALL 6 := transportA [(24,25),(23,27),(22,26),(21,24),(20,25),(19,27),(18,26),(17,24),(16,25),(15,27),(14,26),(13,24),(7,10),(6,10),(1,4),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
abbrev L213 : List (ℕ × ℕ) := [(251659215,7)]
abbrev I213 : List W := mkInpwA 251720655 50340108 L213 INP_ALL
abbrev f213 (k : ℕ) (s : St) : Bool := !noptF 251720655 50340108 201380547 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev r213 : List St := (I213.sublists.filter (okRoot 0xfffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c213 : checkNodeS 251720655 50340108 201380547 0xfffffffffffffff 32 32 7 L213 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o213 : r213.all (f213 7) = true := by decide +kernel
lemma s213 : SubRefuteFrom 251720655 INP_ALL 7 := prove_submatAS c213 (bc s212 ball_nil) o213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s214 : SubRefuteFrom 32212379550 INP_ALL 7 := transportA [(32,34),(31,33),(30,32),(29,31),(28,34),(27,33),(26,32),(25,31),(24,34),(16,31),(15,33),(14,32),(13,34),(12,31),(7,10),(6,7),(1,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s215 : SubRefuteFrom 23628178816 INP_ALL 6 := transportA [(33,34),(31,32),(30,34),(29,31),(28,32),(27,34),(26,32),(25,34),(24,34),(23,31),(22,24),(21,23),(19,20),(18,32),(17,19),(16,21),(15,18),(14,31),(13,19),(12,31),(11,17),(10,15),(9,12),(8,11),(7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s165
abbrev L216 : List (ℕ × ℕ) := []
abbrev I216 : List W := mkInpwA 6123543 5840900 L216 INP_ALL
abbrev f216 (k : ℕ) (s : St) : Bool := !noptF 6123543 5840900 282643 68719476735 0 k s.ls s.pz s.ws
abbrev r216 : List St := (I216.sublists.filter (okRoot 68719476735 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c216 : checkNodeS 6123543 5840900 282643 68719476735 0 0 5 L216 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o216 : r216.all (f216 5) = true := by decide +kernel
lemma s216 : SubRefuteFrom 6123543 INP_ALL 5 := prove_submatAS c216 ball_nil o216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s217 : SubRefuteFrom 7989120 INP_ALL 5 := transportA [(18,21),(12,15),(8,10),(7,9),(6,8),(5,7),(4,10),(3,9),(2,8),(1,7),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s216
abbrev L218 : List (ℕ × ℕ) := []
abbrev I218 : List W := mkInpwA 32220120960 17185636608 L218 INP_ALL
abbrev f218 (k : ℕ) (s : St) : Bool := !noptF 32220120960 17185636608 15034484352 34359738367 0 k s.ls s.pz s.ws
abbrev r218 : List St := (I218.sublists.filter (okRoot 34359738367 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c218 : checkNodeS 32220120960 17185636608 15034484352 34359738367 0 0 5 L218 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o218 : r218.all (f218 5) = true := by decide +kernel
lemma s218 : SubRefuteFrom 32220120960 INP_ALL 5 := prove_submatAS c218 ball_nil o218
abbrev L219 : List (ℕ × ℕ) := [(23628178816,7),(23622411648,6),(7989120,6),(32220120960,6)]
abbrev I219 : List W := mkInpwA 32220243840 17185710336 L219 INP_ALL
abbrev f219 (k : ℕ) (s : St) : Bool := !noptF 32220243840 17185710336 15034533504 0x7fffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev r219 : List St := (I219.sublists.filter (okRoot 0x7fffffffffffffff 8521760 8788064 7)).map (fun l => ⟨0, Nat.sub 8788064 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c219 : checkNodeS 32220243840 17185710336 15034533504 0x7fffffffffffffff 8521760 8788064 7 L219 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o219 : r219.all (f219 7) = true := by decide +kernel
lemma s219 : SubRefuteFrom 32220243840 INP_ALL 7 := prove_submatAS c219 (bc s215 (bc s40 (bc s217 (bc s218 ball_nil)))) o219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s220 : SubRefuteFrom 30072112924 INP_ALL 6 := transportA [(33,34),(32,34),(31,32),(30,34),(29,30),(28,29),(27,28),(26,27),(25,26),(24,25),(23,24),(22,33),(21,23),(20,33),(18,32),(17,19),(16,18),(15,17),(14,16),(13,15),(12,14),(11,13),(10,12),(9,11),(8,9),(7,9),(6,9),(5,9),(4,21),(3,33),(2,3),(1,9),(0,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s90
abbrev L221 : List (ℕ × ℕ) := [(32220241950,9),(15036113806,8),(23628178838,8),(7989150,8),(32212379550,8),(32220243840,8),(30072112924,7)]
abbrev I221 : List W := mkInpwA 32220243870 17185710348 L221 INP_ALL
abbrev f221 (k : ℕ) (s : St) : Bool := !noptF 32220243870 17185710348 15034533522 0x7ffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev r221 : List St := (I221.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x20820820820 0x22861861860 9)).map (fun l => ⟨0, Nat.sub 0x22861861860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c221 : checkNodeS 32220243870 17185710348 15034533522 0x7ffffffffffffffffffffffff 0x20820820820 0x22861861860 9 L221 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o221 : r221.all (f221 9) = true := by decide +kernel
lemma s221 : SubRefuteFrom 32220243870 INP_ALL 9 := prove_submatAS c221 (bc s206 (bc s207 (bc s210 (bc s211 (bc s214 (bc s219 (bc s220 ball_nil))))))) o221
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s222 : SubRefuteFrom 32723437470 INP_ALL 9 := transportA [(24,28),(23,27),(18,26),(17,25),(16,28),(15,27),(14,26),(13,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s221
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s223 : SubRefuteFrom 22906404885 INP_ALL 6 := transportA [(33,34),(32,34),(31,32),(29,34),(28,32),(27,28),(26,34),(25,30),(24,26),(23,24),(22,34),(21,32),(20,22),(19,28),(18,24),(17,20),(16,30),(15,26),(14,18),(13,24),(12,20),(11,20),(10,20),(9,20),(8,20),(7,20),(6,20),(5,20),(4,32),(3,20),(2,20),(1,26),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s162
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s224 : SubRefuteFrom 7635468288 INP_ALL 5 := transportA [(31,32),(30,32),(29,31),(28,30),(27,32),(26,32),(24,32),(23,31),(22,30),(21,26),(20,25),(19,24),(18,20),(17,19),(16,18),(15,32),(14,31),(13,30),(12,20),(11,19),(10,18),(9,20),(8,19),(7,18),(6,20),(5,19),(4,18),(3,20),(2,19),(1,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s13
abbrev L225 : List (ℕ × ℕ) := [(7635468288,6)]
abbrev I225 : List W := mkInpwA 25087967232 18578145280 L225 INP_ALL
abbrev f225 (k : ℕ) (s : St) : Bool := !noptF 25087967232 18578145280 6509821952 4294967295 32 k s.ls s.pz s.ws
abbrev r225 : List St := (I225.sublists.filter (okRoot 4294967295 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c225 : checkNodeS 25087967232 18578145280 6509821952 4294967295 32 32 6 L225 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o225 : r225.all (f225 6) = true := by decide +kernel
lemma s225 : SubRefuteFrom 25087967232 INP_ALL 6 := prove_submatAS c225 (bc s224 ball_nil) o225
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s226 : SubRefuteFrom 357826581 INP_ALL 5 := transportA [(27,28),(26,28),(25,26),(24,28),(23,24),(22,28),(21,26),(20,22),(19,20),(18,26),(17,24),(16,28),(15,26),(14,24),(13,28),(4,24),(3,24),(2,28),(1,26),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s13
abbrev L227 : List (ℕ × ℕ) := [(7635468295,8),(24702091287,7),(22906404885,7),(23997186070,7),(25087967232,7),(357826581,6),(23991418902,6)]
abbrev I227 : List W := mkInpwA 25087967255 18578145284 L227 INP_ALL
abbrev f227 (k : ℕ) (s : St) : Bool := !noptF 25087967255 18578145284 6509821971 0x7fffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev r227 : List St := (I227.sublists.filter (okRoot 0x7fffffffffffffff 0x20820820820 0x228a1861860 8)).map (fun l => ⟨0, Nat.sub 0x228a1861860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c227 : checkNodeS 25087967255 18578145284 6509821971 0x7fffffffffffffff 0x20820820820 0x228a1861860 8 L227 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o227 : r227.all (f227 8) = true := by decide +kernel
lemma s227 : SubRefuteFrom 25087967255 INP_ALL 8 := prove_submatAS c227 (bc s122 (bc s90 (bc s223 (bc s176 (bc s225 (bc s226 (bc s156 ball_nil))))))) o227
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s228 : SubRefuteFrom 25087968704 INP_ALL 8 := transportA [(9,10),(8,10),(7,8),(6,8),(5,7),(4,10),(3,6),(2,8),(1,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s227
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s229 : SubRefuteFrom 31632656192 INP_ALL 7 := transportA [(32,34),(31,32),(30,33),(29,30),(27,33),(26,32),(25,34),(24,28),(23,26),(22,27),(19,22),(18,26),(17,24),(16,28),(15,27),(14,26),(13,28),(10,11),(7,10),(6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s198
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s230 : SubRefuteFrom 32723437440 INP_ALL 7 := transportA [(24,28),(23,27),(18,26),(17,25),(16,28),(15,27),(14,26),(13,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s231 : SubRefuteFrom 255591360 INP_ALL 6 := transportA [(25,27),(24,26),(23,25),(22,24),(19,20),(18,21),(17,27),(16,26),(15,25),(14,24),(13,27),(12,26),(9,26),(8,27),(7,24),(6,25),(5,26),(4,27),(3,24),(2,25),(1,26),(0,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s232 : SubRefuteFrom 16361717760 INP_ALL 6 := transportA [(32,33),(31,33),(30,33),(29,32),(28,31),(27,32),(26,31),(25,30),(24,33),(23,25),(22,24),(21,26),(20,25),(19,24),(18,27),(17,18),(16,21),(15,32),(14,31),(13,30),(12,33),(11,20),(10,19),(9,18),(8,21),(7,20),(6,19),(5,18),(4,21),(3,20),(2,19),(1,18),(0,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s80
abbrev L233 : List (ℕ × ℕ) := [(25087968704,9),(33294124992,8),(31632656192,8),(32723437440,8),(255591360,7),(16361717760,7),(23991420288,6)]
abbrev I233 : List W := mkInpwA 33814218688 18578145536 L233 INP_ALL
abbrev f233 (k : ℕ) (s : St) : Bool := !noptF 33814218688 18578145536 15236073152 0x7ffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev r233 : List St := (I233.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 0x20820820820 0x238a2861860 9)).map (fun l => ⟨0, Nat.sub 0x238a2861860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c233 : checkNodeS 33814218688 18578145536 15236073152 0x7ffffffffffffffffffffffff 0x20820820820 0x238a2861860 9 L233 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j233_0 : (r233.take 4).all (f233 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j233_1 : (r233.drop 4).all (f233 9) = true := by decide +kernel
lemma o233 : r233.all (f233 9) = true :=
  all_first r233 (f233 9) 4 j233_0 j233_1
lemma s233 : SubRefuteFrom 33814218688 INP_ALL 9 := prove_submatAS c233 (bc s228 (bc s106 (bc s229 (bc s230 (bc s231 (bc s232 (bc s157 ball_nil))))))) o233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s234 : SubRefuteFrom 14176748365 INP_ALL 6 := transportA [(31,33),(30,33),(29,32),(28,30),(27,32),(25,33),(24,33),(23,27),(22,30),(21,32),(20,26),(19,24),(18,33),(17,27),(16,30),(15,32),(14,26),(13,24),(12,33),(11,27),(10,33),(7,27),(6,32),(5,32),(4,32),(3,8),(1,26),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
abbrev L235 : List (ℕ × ℕ) := [(24696156183,7)]
abbrev I235 : List W := mkInpwA 25082032151 18572451844 L235 INP_ALL
abbrev f235 (k : ℕ) (s : St) : Bool := !noptF 25082032151 18572451844 6509580307 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev r235 : List St := (I235.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c235 : checkNodeS 25082032151 18572451844 6509580307 0xffffffffffffffff 32 32 7 L235 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o235 : r235.all (f235 7) = true := by decide +kernel
lemma s235 : SubRefuteFrom 25082032151 INP_ALL 7 := prove_submatAS c235 (bc s54 ball_nil) o235
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s236 : SubRefuteFrom 25082033600 INP_ALL 7 := transportA [(9,10),(8,10),(7,8),(6,8),(5,7),(4,10),(3,6),(2,8),(1,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s235
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s237 : SubRefuteFrom 11995754496 INP_ALL 4 := transportA [(32,33),(31,33),(30,31),(29,30),(28,33),(27,31),(26,27),(25,27),(24,27),(23,30),(22,33),(21,31),(20,25),(19,24),(18,27),(17,30),(16,33),(14,31),(13,30),(12,33),(11,13),(10,12),(9,15),(8,13),(7,12),(6,15),(5,13),(4,12),(3,15),(2,13),(1,12),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s67
abbrev L238 : List (ℕ × ℕ) := [(25082033600,8),(24696157632,7),(11995754496,5)]
abbrev I238 : List W := mkInpwA 33806219200 18572452096 L238 INP_ALL
abbrev f238 (k : ℕ) (s : St) : Bool := !noptF 33806219200 18572452096 15233767104 0xffffffffffffffffffffffff 133152 k s.ls s.pz s.ws
abbrev r238 : List St := (I238.sublists.filter (okRoot 0xffffffffffffffffffffffff 133152 145504 8)).map (fun l => ⟨0, Nat.sub 145504 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c238 : checkNodeS 33806219200 18572452096 15233767104 0xffffffffffffffffffffffff 133152 145504 8 L238 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o238 : r238.all (f238 8) = true := by decide +kernel
lemma s238 : SubRefuteFrom 33806219200 INP_ALL 8 := prove_submatAS c238 (bc s236 (bc s55 (bc s237 ball_nil))) o238
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s239 : SubRefuteFrom 29451093723 INP_ALL 8 := transportA [(30,32),(29,32),(25,34),(24,26),(23,29),(22,26),(21,23),(19,21),(18,24),(17,21),(16,24),(15,21),(13,30),(12,18),(11,14),(10,27),(8,11),(7,33),(6,21),(5,13),(4,12),(3,11),(2,8),(1,5),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s238
abbrev L240 : List (ℕ × ℕ) := [(31632656221,10),(255591375,9),(31146116957,9),(16361717775,9),(32723437470,10),(33814218688,10),(14176748365,7),(7635468295,8),(7635468736,8),(29451093723,9)]
abbrev I240 : List W := mkInpwA 33814218719 18578145548 L240 INP_ALL
abbrev f240 (k : ℕ) (s : St) : Bool := !noptF 33814218719 18578145548 15236073171 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 k s.ls s.pz s.ws
abbrev r240 : List St := (I240.sublists.filter (fun l => reqIn 33814218719 [17452565520,2181570690] l && okRoot 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x8a38e48618a28a1 11 l)).map (fun l => ⟨0, Nat.sub 0x8a38e48618a28a1 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c240 : checkNodeS 33814218719 18578145548 15236073171 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x8a38e48618a28a1 11 L240 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_0 : (r240.take 1).all (f240 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_1 : ((r240.drop 1).take 1).all (f240 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_2 : ((r240.drop 2).take 1).all (f240 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_3 : ((r240.drop 3).take 1).all (f240 11) = true := by decide +kernel
abbrev el240_4 : List St := ((r240.drop 4).take 1)
abbrev ek240_4 : List St := el240_4.flatMap (kidsL 33814218719 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ng240_4 : el240_4.all (fun s => !isGoalW 18578145548 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_4e_0 : (ek240_4.take 2).all (f240 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_4e_1 : ((ek240_4.drop 2).take 5).all (f240 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_4e_2 : ((ek240_4.drop 7).take 4).all (f240 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_4e_3 : (ek240_4.drop 11).all (f240 10) = true := by decide +kernel
lemma o240_4e : ek240_4.all (f240 10) = true :=
  all_first ek240_4 (f240 10) 2 j240_4e_0 (all_next ek240_4 (f240 10) 2 5 j240_4e_1 (all_next ek240_4 (f240 10) 7 4 j240_4e_2 j240_4e_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_4 : ((r240.drop 4).take 1).all (f240 11) = true :=
  expand_refute 33814218719 18578145548 15236073171 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 8 el240_4 ng240_4 o240_4e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_5 : ((r240.drop 5).take 1).all (f240 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_6 : ((r240.drop 6).take 3).all (f240 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_7 : ((r240.drop 9).take 1).all (f240 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_8 : ((r240.drop 10).take 2).all (f240 11) = true := by decide +kernel
abbrev el240_9 : List St := ((r240.drop 12).take 1)
abbrev ek240_9 : List St := el240_9.flatMap (kidsL 33814218719 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ng240_9 : el240_9.all (fun s => !isGoalW 18578145548 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_9e_0 : (ek240_9.take 1).all (f240 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_9e_1 : ((ek240_9.drop 1).take 1).all (f240 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_9e_2 : ((ek240_9.drop 2).take 2).all (f240 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_9e_3 : ((ek240_9.drop 4).take 6).all (f240 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_9e_4 : (ek240_9.drop 10).all (f240 10) = true := by decide +kernel
lemma o240_9e : ek240_9.all (f240 10) = true :=
  all_first ek240_9 (f240 10) 1 j240_9e_0 (all_next ek240_9 (f240 10) 1 1 j240_9e_1 (all_next ek240_9 (f240 10) 2 2 j240_9e_2 (all_next ek240_9 (f240 10) 4 6 j240_9e_3 j240_9e_4)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_9 : ((r240.drop 12).take 1).all (f240 11) = true :=
  expand_refute 33814218719 18578145548 15236073171 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 8 el240_9 ng240_9 o240_9e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_10 : ((r240.drop 13).take 1).all (f240 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_11 : ((r240.drop 14).take 1).all (f240 11) = true := by decide +kernel
abbrev el240_12 : List St := ((r240.drop 15).take 1)
abbrev ek240_12 : List St := el240_12.flatMap (kidsL 33814218719 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ng240_12 : el240_12.all (fun s => !isGoalW 18578145548 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_12e_0 : (ek240_12.take 1).all (f240 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_12e_1 : ((ek240_12.drop 1).take 1).all (f240 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_12e_2 : ((ek240_12.drop 2).take 4).all (f240 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_12e_3 : ((ek240_12.drop 6).take 4).all (f240 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_12e_4 : (ek240_12.drop 10).all (f240 10) = true := by decide +kernel
lemma o240_12e : ek240_12.all (f240 10) = true :=
  all_first ek240_12 (f240 10) 1 j240_12e_0 (all_next ek240_12 (f240 10) 1 1 j240_12e_1 (all_next ek240_12 (f240 10) 2 4 j240_12e_2 (all_next ek240_12 (f240 10) 6 4 j240_12e_3 j240_12e_4)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_12 : ((r240.drop 15).take 1).all (f240 11) = true :=
  expand_refute 33814218719 18578145548 15236073171 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 8 el240_12 ng240_12 o240_12e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_13 : ((r240.drop 16).take 1).all (f240 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_14 : ((r240.drop 17).take 1).all (f240 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_15 : ((r240.drop 18).take 1).all (f240 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_16 : ((r240.drop 19).take 1).all (f240 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_17 : ((r240.drop 20).take 1).all (f240 11) = true := by decide +kernel
abbrev el240_18 : List St := ((r240.drop 21).take 1)
abbrev ek240_18 : List St := el240_18.flatMap (kidsL 33814218719 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ng240_18 : el240_18.all (fun s => !isGoalW 18578145548 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_18e_0 : (ek240_18.take 5).all (f240 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_18e_1 : ((ek240_18.drop 5).take 12).all (f240 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_18e_2 : (ek240_18.drop 17).all (f240 10) = true := by decide +kernel
lemma o240_18e : ek240_18.all (f240 10) = true :=
  all_first ek240_18 (f240 10) 5 j240_18e_0 (all_next ek240_18 (f240 10) 5 12 j240_18e_1 j240_18e_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_18 : ((r240.drop 21).take 1).all (f240 11) = true :=
  expand_refute 33814218719 18578145548 15236073171 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 8 el240_18 ng240_18 o240_18e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_19 : ((r240.drop 22).take 1).all (f240 11) = true := by decide +kernel
abbrev el240_20 : List St := (r240.drop 23)
abbrev ek240_20 : List St := el240_20.flatMap (kidsL 33814218719 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ng240_20 : el240_20.all (fun s => !isGoalW 18578145548 s.ws) = true := by decide +kernel
abbrev el240_20e_0 : List St := (ek240_20.take 1)
abbrev ek240_20e_0 : List St := el240_20e_0.flatMap (kidsL 33814218719 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ng240_20e_0 : el240_20e_0.all (fun s => !isGoalW 18578145548 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_20e_0e_0 : (ek240_20e_0.take 4).all (f240 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_20e_0e_1 : ((ek240_20e_0.drop 4).take 6).all (f240 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_20e_0e_2 : ((ek240_20e_0.drop 10).take 5).all (f240 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_20e_0e_3 : (ek240_20e_0.drop 15).all (f240 9) = true := by decide +kernel
lemma o240_20e_0e : ek240_20e_0.all (f240 9) = true :=
  all_first ek240_20e_0 (f240 9) 4 j240_20e_0e_0 (all_next ek240_20e_0 (f240 9) 4 6 j240_20e_0e_1 (all_next ek240_20e_0 (f240 9) 10 5 j240_20e_0e_2 j240_20e_0e_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_20e_0 : (ek240_20.take 1).all (f240 10) = true :=
  expand_refute 33814218719 18578145548 15236073171 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 7 el240_20e_0 ng240_20e_0 o240_20e_0e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_20e_1 : ((ek240_20.drop 1).take 1).all (f240 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_20e_2 : ((ek240_20.drop 2).take 4).all (f240 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_20e_3 : ((ek240_20.drop 6).take 1).all (f240 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_20e_4 : ((ek240_20.drop 7).take 1).all (f240 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_20e_5 : ((ek240_20.drop 8).take 1).all (f240 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_20e_6 : ((ek240_20.drop 9).take 5).all (f240 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_20e_7 : ((ek240_20.drop 14).take 1).all (f240 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_20e_8 : ((ek240_20.drop 15).take 12).all (f240 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_20e_9 : ((ek240_20.drop 27).take 4).all (f240 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_20e_10 : (ek240_20.drop 31).all (f240 10) = true := by decide +kernel
lemma o240_20e : ek240_20.all (f240 10) = true :=
  all_first ek240_20 (f240 10) 1 j240_20e_0 (all_next ek240_20 (f240 10) 1 1 j240_20e_1 (all_next ek240_20 (f240 10) 2 4 j240_20e_2 (all_next ek240_20 (f240 10) 6 1 j240_20e_3 (all_next ek240_20 (f240 10) 7 1 j240_20e_4 (all_next ek240_20 (f240 10) 8 1 j240_20e_5 (all_next ek240_20 (f240 10) 9 5 j240_20e_6 (all_next ek240_20 (f240 10) 14 1 j240_20e_7 (all_next ek240_20 (f240 10) 15 12 j240_20e_8 (all_next ek240_20 (f240 10) 27 4 j240_20e_9 j240_20e_10)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma j240_20 : (r240.drop 23).all (f240 11) = true :=
  expand_refute 33814218719 18578145548 15236073171 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820 8 el240_20 ng240_20 o240_20e
lemma o240 : r240.all (f240 11) = true :=
  all_first r240 (f240 11) 1 j240_0 (all_next r240 (f240 11) 1 1 j240_1 (all_next r240 (f240 11) 2 1 j240_2 (all_next r240 (f240 11) 3 1 j240_3 (all_next r240 (f240 11) 4 1 j240_4 (all_next r240 (f240 11) 5 1 j240_5 (all_next r240 (f240 11) 6 3 j240_6 (all_next r240 (f240 11) 9 1 j240_7 (all_next r240 (f240 11) 10 2 j240_8 (all_next r240 (f240 11) 12 1 j240_9 (all_next r240 (f240 11) 13 1 j240_10 (all_next r240 (f240 11) 14 1 j240_11 (all_next r240 (f240 11) 15 1 j240_12 (all_next r240 (f240 11) 16 1 j240_13 (all_next r240 (f240 11) 17 1 j240_14 (all_next r240 (f240 11) 18 1 j240_15 (all_next r240 (f240 11) 19 1 j240_16 (all_next r240 (f240 11) 20 1 j240_17 (all_next r240 (f240 11) 21 1 j240_18 (all_next r240 (f240 11) 22 1 j240_19 j240_20)))))))))))))))))))
lemma s240 : RootFree 33814218719 INP_ALL 11 [17452565520,2181570690] := prove_rootFreeS c240 (bc s203 (bc s133 (bc s204 (bc s205 (bc s222 (bc s233 (bc s234 (bc s122 (bc s134 (bc s239 ball_nil)))))))))) o240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s241 : RootFree 33814218719 INP_ALL 11 [2181570690] := rootFree_split 17452565520 (by decide +kernel) (rootFree_of_subRefuteFrom [2181570690] s184) s240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s242 : RootFree 33814218719 INP_ALL 11 [] := rootFree_split 2181570690 (by decide +kernel) (rootFree_of_subRefuteFrom [] s147) s241
abbrev L243 : List (ℕ × ℕ) := [(33814218719,12)]
abbrev I243 : List W := mkInpwA 68719476735 19115221260 L243 INP_ALL
abbrev f243 (k : ℕ) (s : St) : Bool := !noptF 68719476735 19115221260 49604255475 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev r243 : List St := (I243.sublists.filter (fun l => reqIn 68719476735 [34905131040,258048] l && okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 l)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c243 : checkNodeS 68719476735 19115221260 49604255475 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 33 13 L243 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o243 : r243.all (f243 13) = true := by decide +kernel
lemma s243 : RootFree 68719476735 INP_ALL 13 [34905131040,258048] := prove_rootFreeS c243 (bc (subRefuteFrom_of_rootFree s242) ball_nil) o243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s244 : RootFree 68719476735 INP_ALL 13 [258048] := rootFree_split 34905131040 (by decide +kernel) s120 s243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s245 : RootFree 68719476735 INP_ALL 13 [] := rootFree_split 258048 (by decide +kernel) s65 s244
lemma main_refute : SubRefute 68719476735 13 := subRefute_of_all (subRefuteFrom_of_rootFree s245)

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (19115221260 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
      (19115221260 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_124967__k14_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 6]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [12, 18]⟩, ⟨.or, [1, 19]⟩, ⟨.or, [15, 20]⟩, ⟨.not, [21]⟩, ⟨.or, [4, 15]⟩, ⟨.and, [19, 23]⟩, ⟨.or, [22, 24]⟩], 25⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124967__k14_aux

open PEqualNP.Outside.V_meta_124967__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124967__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19115221260 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19115221260 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_, ?_⟩, fun C fan back _ rep => lower C fan back rep⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
