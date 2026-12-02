import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127465__k13_aux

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

def NM : ℕ := 64
def CELL_FULL : ℕ := 18446744073709551615
def TARGET_FULL : ℕ := 12250011777831913679

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 → Bool) := List.ofFn (fun r : Fin 64 => fun i : Fin 6 => r.val.testBit i.val)
def oneRow (p : Fin 6 → Bool) : List Bool := List.ofFn p
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]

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
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 6 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 6).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (12250011777831913679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex p))) = TARGET_FULL := by decide +kernel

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


end CircP

abbrev m0 : Nat := 0x303030303030303
abbrev t0 : Nat := 0x200000300010003
abbrev u0 : Nat := 0x103030003020300
abbrev h0 : Nat := 0xfffffffffffffff
abbrev g0 : Nat := 0
abbrev b0 : Nat := 0
abbrev l0 : List (Nat × Nat) := []
abbrev w0 := mkInpwA m0 t0 l0 INP_ALL
abbrev s0 : List St := (w0.sublists.filter (okRoot h0 g0 b0 7)).map (fun l => ⟨0,Nat.sub b0 (sumC l),l⟩)
abbrev f0 (k : Nat) (s : St) : Bool := !noptF m0 t0 u0 h0 g0 k s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n0 : checkNodeS m0 t0 u0 h0 g0 b0 7 l0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0 : s0.all (f0 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e0 : SubRefuteFrom m0 INP_ALL 7 := prove_submatAS n0 ball_nil c0

abbrev m1 : Nat := 0xc0c0c0c0c0c0c0c
abbrev t1 : Nat := 0x800080c0004080c
abbrev u1 : Nat := 0x40c04000c080400
abbrev h1 : Nat := 0xffffffffffffffff
abbrev g1 : Nat := 0
abbrev b1 : Nat := 0
abbrev l1 : List (Nat × Nat) := []
abbrev w1 := mkInpwA m1 t1 l1 INP_ALL
abbrev s1 : List St := (w1.sublists.filter (okRoot h1 g1 b1 7)).map (fun l => ⟨0,Nat.sub b1 (sumC l),l⟩)
abbrev f1 (k : Nat) (s : St) : Bool := !noptF m1 t1 u1 h1 g1 k s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n1 : checkNodeS m1 t1 u1 h1 g1 b1 7 l1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1 : s1.all (f1 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e1 : SubRefuteFrom m1 INP_ALL 7 := prove_submatAS n1 ball_nil c1

abbrev m2 : Nat := 0xf0f0f0f0f0f0f0f
abbrev t2 : Nat := 0xa00080f0005080f
abbrev u2 : Nat := 0x50f07000f0a0700
abbrev h2 : Nat := (2 ^ 252 - 1)
abbrev g2 : Nat := 2080
abbrev b2 : Nat := 2145
abbrev l2 : List (Nat × Nat) := [(m0,8),(m1,8)]
abbrev w2 := mkInpwA m2 t2 l2 INP_ALL
abbrev s2 : List St := (w2.sublists.filter (okRoot h2 g2 b2 9)).map (fun l => ⟨0,Nat.sub b2 (sumC l),l⟩)
abbrev f2 (k : Nat) (s : St) : Bool := !noptF m2 t2 u2 h2 g2 k s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n2 : checkNodeS m2 t2 u2 h2 g2 b2 9 l2 = true := by decide +kernel
abbrev ai2z2 := s2.flatMap (kidsL m2 h2 g2 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai2z3 : s2.all (fun s => !isGoalW t2 s.ws) = true := by decide +kernel
abbrev ai2z5 := (ai2z2.take 18)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai2z6 : ai2z5.all (f2 8) = true := by decide +kernel
abbrev ai2z7 := (ai2z2.drop 18)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai2z8 : ai2z7.all (f2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai2z4 : ai2z2.all (f2 8) = true := (all_first ai2z2 (f2 8) 18 ai2z6 ai2z8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai2z1 : s2.all (f2 9) = true := expand_refute m2 t2 u2 h2 g2 6 s2 ai2z3 ai2z4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2 : s2.all (f2 9) = true := ai2z1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e2 : SubRefuteFrom m2 INP_ALL 9 := prove_submatAS n2 (bc e0 (bc e1 ball_nil)) c2

abbrev m3 : Nat := 0xcccc0000cccc0000
abbrev t3 : Nat := 0x8800000000040000
abbrev u3 : Nat := 0x44cc0000ccc80000
abbrev h3 : Nat := 549755813887
abbrev g3 : Nat := 0
abbrev b3 : Nat := 0
abbrev l3 : List (Nat × Nat) := []
abbrev w3 := mkInpwA m3 t3 l3 INP_ALL
abbrev s3 : List St := (w3.sublists.filter (okRoot h3 g3 b3 6)).map (fun l => ⟨0,Nat.sub b3 (sumC l),l⟩)
abbrev f3 (k : Nat) (s : St) : Bool := !noptF m3 t3 u3 h3 g3 k s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n3 : checkNodeS m3 t3 u3 h3 g3 b3 6 l3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c3 : s3.all (f3 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e3 : SubRefuteFrom m3 INP_ALL 6 := prove_submatAS n3 ball_nil c3

abbrev m4 : Nat := 3435973836
abbrev t4 : Nat := 313548
abbrev u4 : Nat := 3435660288
abbrev h4 : Nat := 0xffffffffffffffff
abbrev g4 : Nat := 0
abbrev b4 : Nat := 0
abbrev l4 : List (Nat × Nat) := []
abbrev w4 := mkInpwA m4 t4 l4 INP_ALL
abbrev s4 : List St := (w4.sublists.filter (okRoot h4 g4 b4 5)).map (fun l => ⟨0,Nat.sub b4 (sumC l),l⟩)
abbrev f4 (k : Nat) (s : St) : Bool := !noptF m4 t4 u4 h4 g4 k s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n4 : checkNodeS m4 t4 u4 h4 g4 b4 5 l4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4 : s4.all (f4 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e4 : SubRefuteFrom m4 INP_ALL 5 := prove_submatAS n4 ball_nil c4

abbrev m5 : Nat := 0x4444444444444444
abbrev t5 : Nat := 0x404400044044
abbrev u5 : Nat := 0x4444040044400400
abbrev h5 : Nat := 0x7fffffffffffffff
abbrev g5 : Nat := 0
abbrev b5 : Nat := 0
abbrev l5 : List (Nat × Nat) := []
abbrev w5 := mkInpwA m5 t5 l5 INP_ALL
abbrev s5 : List St := (w5.sublists.filter (okRoot h5 g5 b5 5)).map (fun l => ⟨0,Nat.sub b5 (sumC l),l⟩)
abbrev f5 (k : Nat) (s : St) : Bool := !noptF m5 t5 u5 h5 g5 k s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n5 : checkNodeS m5 t5 u5 h5 g5 b5 5 l5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5 : s5.all (f5 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e5 : SubRefuteFrom m5 INP_ALL 5 := prove_submatAS n5 ball_nil c5

abbrev m6 : Nat := 0xcccccccccccccccc
abbrev t6 : Nat := 0x8800c8cc0004c8cc
abbrev u6 : Nat := 0x44cc0400ccc80400
abbrev h6 : Nat := (2 ^ 255 - 1)
abbrev g6 : Nat := 8521760
abbrev b6 : Nat := 9320609
abbrev l6 : List (Nat × Nat) := [(m1,8),(m3,7),(m4,6),(m5,6)]
abbrev w6 := mkInpwA m6 t6 l6 INP_ALL
abbrev s6 : List St := (w6.sublists.filter (okRoot h6 g6 b6 9)).map (fun l => ⟨0,Nat.sub b6 (sumC l),l⟩)
abbrev f6 (k : Nat) (s : St) : Bool := !noptF m6 t6 u6 h6 g6 k s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n6 : checkNodeS m6 t6 u6 h6 g6 b6 9 l6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6 : s6.all (f6 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e6 : SubRefuteFrom m6 INP_ALL 9 := prove_submatAS n6 (bc e1 (bc e3 (bc e4 (bc e5 ball_nil)))) c6

abbrev m7 : Nat := 0xaaaaaaaa00000000
abbrev t7 : Nat := 0xaa00888a00000000
abbrev u7 : Nat := 0xaa222000000000
abbrev h7 : Nat := 0x7fffffffffffffff
abbrev g7 : Nat := 0
abbrev b7 : Nat := 0
abbrev l7 : List (Nat × Nat) := []
abbrev w7 := mkInpwA m7 t7 l7 INP_ALL
abbrev s7 : List St := (w7.sublists.filter (okRoot h7 g7 b7 6)).map (fun l => ⟨0,Nat.sub b7 (sumC l),l⟩)
abbrev f7 (k : Nat) (s : St) : Bool := !noptF m7 t7 u7 h7 g7 k s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n7 : checkNodeS m7 t7 u7 h7 g7 b7 6 l7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c7 : s7.all (f7 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e7 : SubRefuteFrom m7 INP_ALL 6 := prove_submatAS n7 ball_nil c7

abbrev m8 : Nat := 0xffffffff00000000
abbrev t8 : Nat := 0xaa00c8cf00000000
abbrev u8 : Nat := 0x55ff373000000000
abbrev h8 : Nat := (2 ^ 247 - 1)
abbrev g8 : Nat := 32
abbrev b8 : Nat := 34
abbrev l8 : List (Nat × Nat) := [(m7,7)]
abbrev w8 := mkInpwA m8 t8 l8 INP_ALL
abbrev s8 : List St := (w8.sublists.filter (okRoot h8 g8 b8 9)).map (fun l => ⟨0,Nat.sub b8 (sumC l),l⟩)
abbrev f8 (k : Nat) (s : St) : Bool := !noptF m8 t8 u8 h8 g8 k s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n8 : checkNodeS m8 t8 u8 h8 g8 b8 9 l8 = true := by decide +kernel
abbrev ai8z2 := s8.flatMap (kidsL m8 h8 g8 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai8z3 : s8.all (fun s => !isGoalW t8 s.ws) = true := by decide +kernel
abbrev ai8z5 := (ai8z2.take 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai8z6 : ai8z5.all (f8 8) = true := by decide +kernel
abbrev ai8z7 := ((ai8z2.drop 9).take 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai8z8 : ai8z7.all (f8 8) = true := by decide +kernel
abbrev ai8z9 := ((ai8z2.drop 20).take 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai8z10 : ai8z9.all (f8 8) = true := by decide +kernel
abbrev ai8z11 := (ai8z2.drop 26)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai8z12 : ai8z11.all (f8 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai8z4 : ai8z2.all (f8 8) = true := (all_first ai8z2 (f8 8) 9 ai8z6 (all_next ai8z2 (f8 8) 9 11 ai8z8 (all_next ai8z2 (f8 8) 20 6 ai8z10 ai8z12)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai8z1 : s8.all (f8 9) = true := expand_refute m8 t8 u8 h8 g8 6 s8 ai8z3 ai8z4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8 : s8.all (f8 9) = true := ai8z1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e8 : SubRefuteFrom m8 INP_ALL 9 := prove_submatAS n8 (bc e7 ball_nil) c8

abbrev m9 : Nat := 4294967295
abbrev t9 : Nat := 379087
abbrev u9 : Nat := 4294588208
abbrev h9 : Nat := (2 ^ 231 - 1)
abbrev g9 : Nat := 0
abbrev b9 : Nat := 0
abbrev l9 : List (Nat × Nat) := []
abbrev w9 := mkInpwA m9 t9 l9 INP_ALL
abbrev s9 : List St := (w9.sublists.filter (okRoot h9 g9 b9 7)).map (fun l => ⟨0,Nat.sub b9 (sumC l),l⟩)
abbrev f9 (k : Nat) (s : St) : Bool := !noptF m9 t9 u9 h9 g9 k s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n9 : checkNodeS m9 t9 u9 h9 g9 b9 7 l9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c9 : s9.all (f9 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e9 : SubRefuteFrom m9 INP_ALL 7 := prove_submatAS n9 ball_nil c9

abbrev m10 : Nat := 0x5555555555555555
abbrev t10 : Nat := 0x404500054045
abbrev u10 : Nat := 0x5555151055501510
abbrev h10 : Nat := (2 ^ 220 - 1)
abbrev g10 : Nat := 0
abbrev b10 : Nat := 0
abbrev l10 : List (Nat × Nat) := []
abbrev w10 := mkInpwA m10 t10 l10 INP_ALL
abbrev s10 : List St := (w10.sublists.filter (okRoot h10 g10 b10 7)).map (fun l => ⟨0,Nat.sub b10 (sumC l),l⟩)
abbrev f10 (k : Nat) (s : St) : Bool := !noptF m10 t10 u10 h10 g10 k s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n10 : checkNodeS m10 t10 u10 h10 g10 b10 7 l10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c10 : s10.all (f10 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e10 : SubRefuteFrom m10 INP_ALL 7 := prove_submatAS n10 ball_nil c10

abbrev m11 : Nat := 0x303000003030000
abbrev t11 : Nat := 0x200000000010000
abbrev u11 : Nat := 0x103000003020000
abbrev h11 : Nat := 4095
abbrev g11 : Nat := 0
abbrev b11 : Nat := 0
abbrev l11 : List (Nat × Nat) := []
abbrev w11 := mkInpwA m11 t11 l11 INP_ALL
abbrev s11 : List St := (w11.sublists.filter (okRoot h11 g11 b11 5)).map (fun l => ⟨0,Nat.sub b11 (sumC l),l⟩)
abbrev f11 (k : Nat) (s : St) : Bool := !noptF m11 t11 u11 h11 g11 k s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n11 : checkNodeS m11 t11 u11 h11 g11 b11 5 l11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c11 : s11.all (f11 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e11 : SubRefuteFrom m11 INP_ALL 5 := prove_submatAS n11 ball_nil c11

abbrev m12 : Nat := 0xff00ff00ff00ff00
abbrev t12 : Nat := 0xaa00c8000000c800
abbrev u12 : Nat := 0x55003700ff003700
abbrev h12 : Nat := (2 ^ 220 - 1)
abbrev g12 : Nat := 0
abbrev b12 : Nat := 0
abbrev l12 : List (Nat × Nat) := []
abbrev w12 := mkInpwA m12 t12 l12 INP_ALL
abbrev s12 : List St := (w12.sublists.filter (okRoot h12 g12 b12 6)).map (fun l => ⟨0,Nat.sub b12 (sumC l),l⟩)
abbrev f12 (k : Nat) (s : St) : Bool := !noptF m12 t12 u12 h12 g12 k s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n12 : checkNodeS m12 t12 u12 h12 g12 b12 6 l12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c12 : s12.all (f12 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e12 : SubRefuteFrom m12 INP_ALL 6 := prove_submatAS n12 ball_nil c12

abbrev m13 : Nat := 16711935
abbrev t13 : Nat := 327887
abbrev u13 : Nat := 16384048
abbrev h13 : Nat := 0xffffffffffffffff
abbrev g13 : Nat := 0
abbrev b13 : Nat := 0
abbrev l13 : List (Nat × Nat) := []
abbrev w13 := mkInpwA m13 t13 l13 INP_ALL
abbrev s13 : List St := (w13.sublists.filter (okRoot h13 g13 b13 5)).map (fun l => ⟨0,Nat.sub b13 (sumC l),l⟩)
abbrev f13 (k : Nat) (s : St) : Bool := !noptF m13 t13 u13 h13 g13 k s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n13 : checkNodeS m13 t13 u13 h13 g13 b13 5 l13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c13 : s13.all (f13 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e13 : SubRefuteFrom m13 INP_ALL 5 := prove_submatAS n13 ball_nil c13

abbrev m14 : Nat := 1431655765
abbrev t14 : Nat := 344133
abbrev u14 : Nat := 1431311632
abbrev h14 : Nat := 0xfffffffffffffff
abbrev g14 : Nat := 0
abbrev b14 : Nat := 0
abbrev l14 : List (Nat × Nat) := []
abbrev w14 := mkInpwA m14 t14 l14 INP_ALL
abbrev s14 : List St := (w14.sublists.filter (okRoot h14 g14 b14 5)).map (fun l => ⟨0,Nat.sub b14 (sumC l),l⟩)
abbrev f14 (k : Nat) (s : St) : Bool := !noptF m14 t14 u14 h14 g14 k s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n14 : checkNodeS m14 t14 u14 h14 g14 b14 5 l14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c14 : s14.all (f14 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e14 : SubRefuteFrom m14 INP_ALL 5 := prove_submatAS n14 ball_nil c14

abbrev m15 : Nat := 0x55005500550055
abbrev t15 : Nat := 296353071173
abbrev u15 : Nat := 0x55001000500010
abbrev h15 : Nat := 0xffffffffffffffff
abbrev g15 : Nat := 0
abbrev b15 : Nat := 0
abbrev l15 : List (Nat × Nat) := []
abbrev w15 := mkInpwA m15 t15 l15 INP_ALL
abbrev s15 : List St := (w15.sublists.filter (okRoot h15 g15 b15 5)).map (fun l => ⟨0,Nat.sub b15 (sumC l),l⟩)
abbrev f15 (k : Nat) (s : St) : Bool := !noptF m15 t15 u15 h15 g15 k s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n15 : checkNodeS m15 t15 u15 h15 g15 b15 5 l15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c15 : s15.all (f15 5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e15 : SubRefuteFrom m15 INP_ALL 5 := prove_submatAS n15 ball_nil c15

def packedWord (w lo hi x y : Nat) : W := ⟨w,lo,hi,lo &&& (lo ^^^ hi),lo ^^^ hi,x,y,x ||| y⟩
abbrev sw16z0 : W := packedWord 0xaaaaaaaaaaaaaaaa (Nat.shiftLeft 0xffffffffffffffff 896 + (Nat.shiftLeft 0xffffffffffffffff 832 + (Nat.shiftLeft 0xffffffffffffffff 768 + (Nat.shiftLeft 0xff0000000000ffff 704 + (Nat.shiftLeft 0xffffffffffffffff 640 + (Nat.shiftLeft 16777215 576 + (Nat.shiftLeft 0xffff0000000000ff 512 + (Nat.shiftLeft 0xffffffff00000000 448 + (Nat.shiftLeft 0xffffffffff 320 + (Nat.shiftLeft 16777215 256 + (Nat.shiftLeft 0xffffffffffffff00 192 + (Nat.shiftLeft 4294967295 128 + (Nat.shiftLeft 0xff0000000000ffff 64 + 0xffffff0000000000))))))))))))) (Nat.shiftLeft 0xaa95555ca0aa955 896 + (Nat.shiftLeft 0x55ca0aa95555ca0a 832 + (Nat.shiftLeft 0xa95555ca0aa95555 768 + (Nat.shiftLeft 0xca0aa95555ca0aa9 704 + (Nat.shiftLeft 0x5555ca0aa95555ca 640 + (Nat.shiftLeft 0xaa95555ca0aa955 576 + (Nat.shiftLeft 0x55ca0aa95555ca0a 512 + (Nat.shiftLeft 0xa95555ca0aa95555 448 + (Nat.shiftLeft 0xca0aa95555ca0aa9 384 + (Nat.shiftLeft 0x5555ca0aa95555ca 320 + (Nat.shiftLeft 0xaa95555ca0aa955 256 + (Nat.shiftLeft 0x55ca0aa95555ca0a 192 + (Nat.shiftLeft 0xa95555ca0aa95555 128 + (Nat.shiftLeft 0xca0aa95555ca0aa9 64 + 0x5555ca0aa95555ca)))))))))))))) 0x41000000040000000 68719476736
abbrev sw16z1 : W := packedWord 0xcccccccccccccccc (Nat.shiftLeft 0xffffffffff000000 896 + (Nat.shiftLeft 0xffffffffff00 832 + (Nat.shiftLeft 4294967295 768 + (Nat.shiftLeft 0xffffffffffffffff 704 + (Nat.shiftLeft 0xffffffffffffffff 640 + (Nat.shiftLeft 0xffffffffffffffff 576 + (Nat.shiftLeft 0xffffffffffffff00 512 + (Nat.shiftLeft 0xffffffffff0000 384 + (Nat.shiftLeft 0xffffffffff 320 + (Nat.shiftLeft 0xffffffffffffffff 256 + (Nat.shiftLeft 0xffffffffffffffff 192 + (Nat.shiftLeft 0xffffffffffffffff 128 + (Nat.shiftLeft 0xffffffffffff0000 64))))))))))))) (Nat.shiftLeft 0xacc2199910acc219 896 + (Nat.shiftLeft 0x9910acc2199910ac 832 + (Nat.shiftLeft 0xc2199910acc21999 768 + (Nat.shiftLeft 0x10acc2199910acc2 704 + (Nat.shiftLeft 0x199910acc2199910 640 + (Nat.shiftLeft 0xacc2199910acc219 576 + (Nat.shiftLeft 0x9910acc2199910ac 512 + (Nat.shiftLeft 0xc2199910acc21999 448 + (Nat.shiftLeft 0x10acc2199910acc2 384 + (Nat.shiftLeft 0x199910acc2199910 320 + (Nat.shiftLeft 0xacc2199910acc219 256 + (Nat.shiftLeft 0x9910acc2199910ac 192 + (Nat.shiftLeft 0xc2199910acc21999 128 + (Nat.shiftLeft 0x10acc2199910acc2 64 + 0x199910acc2199910)))))))))))))) 4398046773248 64
abbrev sw16z2 : W := packedWord 0xf0f0f0f0f0f0f0f0 (Nat.shiftLeft 0xffffffffffffffff 896 + (Nat.shiftLeft 0xffff000000000000 832 + (Nat.shiftLeft 4294967295 768 + (Nat.shiftLeft 0xffffffffffff0000 704 + (Nat.shiftLeft 0xffffffffff 640 + (Nat.shiftLeft 0xffffffffff000000 576 + (Nat.shiftLeft 0xffffffffff 320 + (Nat.shiftLeft 0xffffffffff000000 256 + (Nat.shiftLeft 0xffffffffffff 192 + (Nat.shiftLeft 0xffffffff00000000 128)))))))))) (Nat.shiftLeft 0xcf0c7e1e63cf0c7e 896 + (Nat.shiftLeft 0x1e63cf0c7e1e63cf 832 + (Nat.shiftLeft 0xc7e1e63cf0c7e1e 768 + (Nat.shiftLeft 0x63cf0c7e1e63cf0c 704 + (Nat.shiftLeft 0x7e1e63cf0c7e1e63 640 + (Nat.shiftLeft 0xcf0c7e1e63cf0c7e 576 + (Nat.shiftLeft 0x1e63cf0c7e1e63cf 512 + (Nat.shiftLeft 0xc7e1e63cf0c7e1e 448 + (Nat.shiftLeft 0x63cf0c7e1e63cf0c 384 + (Nat.shiftLeft 0x7e1e63cf0c7e1e63 320 + (Nat.shiftLeft 0xcf0c7e1e63cf0c7e 256 + (Nat.shiftLeft 0x1e63cf0c7e1e63cf 192 + (Nat.shiftLeft 0xc7e1e63cf0c7e1e 128 + (Nat.shiftLeft 0x63cf0c7e1e63cf0c 64 + 0x7e1e63cf0c7e1e63)))))))))))))) 4398046773249 0
abbrev sw16z3 : W := packedWord 0xff00ff00ff00ff00 (Nat.shiftLeft 0xffffffffffffffff 896 + (Nat.shiftLeft 0xffffffffffffffff 832 + (Nat.shiftLeft 0xffffffffffffffff 768 + (Nat.shiftLeft 0xffffffffffffffff 704 + (Nat.shiftLeft 0xffffff0000000000 640 + (Nat.shiftLeft 0xffffffffff 320 + (Nat.shiftLeft 0xffffffffffffffff 256 + (Nat.shiftLeft 0xffff000000000000 192)))))))) (Nat.shiftLeft 0xf00f9fe07cf00f9f 896 + (Nat.shiftLeft 0xe07cf00f9fe07cf0 832 + (Nat.shiftLeft 0xf9fe07cf00f9fe0 768 + (Nat.shiftLeft 0x7cf00f9fe07cf00f 704 + (Nat.shiftLeft 0x9fe07cf00f9fe07c 640 + (Nat.shiftLeft 0xf00f9fe07cf00f9f 576 + (Nat.shiftLeft 0xe07cf00f9fe07cf0 512 + (Nat.shiftLeft 0xf9fe07cf00f9fe0 448 + (Nat.shiftLeft 0x7cf00f9fe07cf00f 384 + (Nat.shiftLeft 0x9fe07cf00f9fe07c 320 + (Nat.shiftLeft 0xf00f9fe07cf00f9f 256 + (Nat.shiftLeft 0xe07cf00f9fe07cf0 192 + (Nat.shiftLeft 0xf9fe07cf00f9fe0 128 + (Nat.shiftLeft 0x7cf00f9fe07cf00f 64 + 0x9fe07cf00f9fe07c)))))))))))))) 0x40040000000000000 0x1000000000000
abbrev sw16z4 : W := packedWord 0xffff0000ffff0000 (Nat.shiftLeft 0xffffffffffffffff 896 + (Nat.shiftLeft 0xffffffffffffffff 832 + (Nat.shiftLeft 0xffffffff00000000 768 + (Nat.shiftLeft 0xffffffffffffff 384 + (Nat.shiftLeft 0xffffff0000000000 320))))) (Nat.shiftLeft 0xfff01fff80fff01f 896 + (Nat.shiftLeft 0xff80fff01fff80ff 832 + (Nat.shiftLeft 0xf01fff80fff01fff 768 + (Nat.shiftLeft 0x80fff01fff80fff0 704 + (Nat.shiftLeft 0x1fff80fff01fff80 640 + (Nat.shiftLeft 0xfff01fff80fff01f 576 + (Nat.shiftLeft 0xff80fff01fff80ff 512 + (Nat.shiftLeft 0xf01fff80fff01fff 448 + (Nat.shiftLeft 0x80fff01fff80fff0 384 + (Nat.shiftLeft 0x1fff80fff01fff80 320 + (Nat.shiftLeft 0xfff01fff80fff01f 256 + (Nat.shiftLeft 0xff80fff01fff80ff 192 + (Nat.shiftLeft 0xf01fff80fff01fff 128 + (Nat.shiftLeft 0x80fff01fff80fff0 64 + 0x1fff80fff01fff80)))))))))))))) 0 4398046511104
abbrev sw16z5 : W := packedWord 0xffffffff00000000 (Nat.shiftLeft 0xffffffffffffffff 896 + (Nat.shiftLeft 0xffffffffffffffff 832 + (Nat.shiftLeft 0xffffffffffffffff 768 + (Nat.shiftLeft 0xffffffffffffffff 704 + (Nat.shiftLeft 0xffffffffffffffff 640 + (Nat.shiftLeft 0xffffffffffffffff 576 + (Nat.shiftLeft 0xffffffffffffffff 512 + (Nat.shiftLeft 0xffffffffffffffff 448 + (Nat.shiftLeft 0xff00000000000000 384))))))))) (Nat.shiftLeft 0xffffe00000ffffe0 896 + (Nat.shiftLeft 0xffffe00000ff 832 + (Nat.shiftLeft 0xffe00000ffffe000 768 + (Nat.shiftLeft 0xffffe00000ffff 704 + (Nat.shiftLeft 0xe00000ffffe00000 640 + (Nat.shiftLeft 0xffffe00000ffffe0 576 + (Nat.shiftLeft 0xffffe00000ff 512 + (Nat.shiftLeft 0xffe00000ffffe000 448 + (Nat.shiftLeft 0xffffe00000ffff 384 + (Nat.shiftLeft 0xe00000ffffe00000 320 + (Nat.shiftLeft 0xffffe00000ffffe0 256 + (Nat.shiftLeft 0xffffe00000ff 192 + (Nat.shiftLeft 0xffe00000ffffe000 128 + (Nat.shiftLeft 0xffffe00000ffff 64 + 0xe00000ffffe00000)))))))))))))) 0x1040000001000000 68719480832
abbrev sw16z6 : W := packedWord 0xfafafafafafafafa (Nat.shiftLeft 0xffffffffffffffff 896 + (Nat.shiftLeft 0xffffffffffffffff 832 + (Nat.shiftLeft 0xffffffffffffffff 768 + (Nat.shiftLeft 0xffffffffffffffff 704 + (Nat.shiftLeft 0xffffffffffffffff 640 + (Nat.shiftLeft 0xffffffffffffffff 576 + (Nat.shiftLeft 0xffff0000000000ff 512 + (Nat.shiftLeft 0xffffffff00000000 448 + (Nat.shiftLeft 0xffffffffff 320 + (Nat.shiftLeft 0xffffffffffffffff 256 + (Nat.shiftLeft 0xffffffffffffffff 192 + (Nat.shiftLeft 0xffffffffffffffff 128 + (Nat.shiftLeft 0xff0000000000ffff 64 + 0xffffff0000000000))))))))))))) (Nat.shiftLeft 0xcfad7f5febcfad7f 896 + (Nat.shiftLeft 0x5febcfad7f5febcf 832 + (Nat.shiftLeft 0xad7f5febcfad7f5f 768 + (Nat.shiftLeft 0xebcfad7f5febcfad 704 + (Nat.shiftLeft 0x7f5febcfad7f5feb 640 + (Nat.shiftLeft 0xcfad7f5febcfad7f 576 + (Nat.shiftLeft 0x5febcfad7f5febcf 512 + (Nat.shiftLeft 0xad7f5febcfad7f5f 448 + (Nat.shiftLeft 0xebcfad7f5febcfad 384 + (Nat.shiftLeft 0x7f5febcfad7f5feb 320 + (Nat.shiftLeft 0xcfad7f5febcfad7f 256 + (Nat.shiftLeft 0x5febcfad7f5febcf 192 + (Nat.shiftLeft 0xad7f5febcfad7f5f 128 + (Nat.shiftLeft 0xebcfad7f5febcfad 64 + 0x7f5febcfad7f5feb)))))))))))))) 0 68719476736
abbrev sw16z7 : W := packedWord 0xaa00aa00aa00aa00 (Nat.shiftLeft 0xffffffffffffffff 896 + (Nat.shiftLeft 0xffffffffffffffff 832 + (Nat.shiftLeft 0xffffffffffffffff 768 + (Nat.shiftLeft 0xff0000000000ffff 704 + (Nat.shiftLeft 0xffffff0000000000 640 + (Nat.shiftLeft 0xffffffffff 320 + (Nat.shiftLeft 16777215 256 + (Nat.shiftLeft 0xffff000000000000 192)))))))) (Nat.shiftLeft 0x9154048000915 896 + (Nat.shiftLeft 0x4048000915404800 832 + (Nat.shiftLeft 0x915404800091540 768 + (Nat.shiftLeft 0x4800091540480009 704 + (Nat.shiftLeft 0x1540480009154048 640 + (Nat.shiftLeft 0x9154048000915 576 + (Nat.shiftLeft 0x4048000915404800 512 + (Nat.shiftLeft 0x915404800091540 448 + (Nat.shiftLeft 0x4800091540480009 384 + (Nat.shiftLeft 0x1540480009154048 320 + (Nat.shiftLeft 0x9154048000915 256 + (Nat.shiftLeft 0x4048000915404800 192 + (Nat.shiftLeft 0x915404800091540 128 + (Nat.shiftLeft 0x4800091540480009 64 + 0x1540480009154048)))))))))))))) 0x41040000040000000 0
abbrev sw16z8 : W := packedWord 0xfaf0faf0faf0faf0 (Nat.shiftLeft 0xffffffffffffffff 896 + (Nat.shiftLeft 0xffffffffffffffff 832 + (Nat.shiftLeft 0xffffffffffffffff 768 + (Nat.shiftLeft 0xffffffffffffffff 704 + (Nat.shiftLeft 0xffffffffffffffff 640 + (Nat.shiftLeft 0xffffffffff000000 576 + (Nat.shiftLeft 0xffffffffff 320 + (Nat.shiftLeft 0xffffffffffffffff 256 + (Nat.shiftLeft 0xffffffffffffffff 192 + (Nat.shiftLeft 0xffffffff00000000 128)))))))))) (Nat.shiftLeft 0xcf0d7f5e6bcf0d7f 896 + (Nat.shiftLeft 0x5e6bcf0d7f5e6bcf 832 + (Nat.shiftLeft 0xd7f5e6bcf0d7f5e 768 + (Nat.shiftLeft 0x6bcf0d7f5e6bcf0d 704 + (Nat.shiftLeft 0x7f5e6bcf0d7f5e6b 640 + (Nat.shiftLeft 0xcf0d7f5e6bcf0d7f 576 + (Nat.shiftLeft 0x5e6bcf0d7f5e6bcf 512 + (Nat.shiftLeft 0xd7f5e6bcf0d7f5e 448 + (Nat.shiftLeft 0x6bcf0d7f5e6bcf0d 384 + (Nat.shiftLeft 0x7f5e6bcf0d7f5e6b 320 + (Nat.shiftLeft 0xcf0d7f5e6bcf0d7f 256 + (Nat.shiftLeft 0x5e6bcf0d7f5e6bcf 192 + (Nat.shiftLeft 0xd7f5e6bcf0d7f5e 128 + (Nat.shiftLeft 0x6bcf0d7f5e6bcf0d 64 + 0x7f5e6bcf0d7f5e6b)))))))))))))) 0 0
abbrev sw16z9 : W := packedWord 0xffaaffaaffaaffaa (Nat.shiftLeft 0xffffffffffffffff 896 + (Nat.shiftLeft 0xffffffffffffffff 832 + (Nat.shiftLeft 0xffffffffffffffff 768 + (Nat.shiftLeft 0xffffffffffffffff 704 + (Nat.shiftLeft 0xffffffffffffffff 640 + (Nat.shiftLeft 16777215 576 + (Nat.shiftLeft 0xffff0000000000ff 512 + (Nat.shiftLeft 0xffffffff00000000 448 + (Nat.shiftLeft 0xffffffffff 320 + (Nat.shiftLeft 0xffffffffffffffff 256 + (Nat.shiftLeft 0xffffffffffffff00 192 + (Nat.shiftLeft 4294967295 128 + (Nat.shiftLeft 0xff0000000000ffff 64 + 0xffffff0000000000))))))))))))) (Nat.shiftLeft 0xfaafdff5fefaafdf 896 + (Nat.shiftLeft 0xf5fefaafdff5fefa 832 + (Nat.shiftLeft 0xafdff5fefaafdff5 768 + (Nat.shiftLeft 0xfefaafdff5fefaaf 704 + (Nat.shiftLeft 0xdff5fefaafdff5fe 640 + (Nat.shiftLeft 0xfaafdff5fefaafdf 576 + (Nat.shiftLeft 0xf5fefaafdff5fefa 512 + (Nat.shiftLeft 0xafdff5fefaafdff5 448 + (Nat.shiftLeft 0xfefaafdff5fefaaf 384 + (Nat.shiftLeft 0xdff5fefaafdff5fe 320 + (Nat.shiftLeft 0xfaafdff5fefaafdf 256 + (Nat.shiftLeft 0xf5fefaafdff5fefa 192 + (Nat.shiftLeft 0xafdff5fefaafdff5 128 + (Nat.shiftLeft 0xfefaafdff5fefaaf 64 + 0xdff5fefaafdff5fe)))))))))))))) 0x40000000000000000 0x1001000000000
abbrev sw16z10 : W := packedWord 0xaaaa0000aaaa0000 (Nat.shiftLeft 0xffffffffffffffff 896 + (Nat.shiftLeft 0xffffffffffffffff 832 + (Nat.shiftLeft 0xffffffff00000000 768))) (Nat.shiftLeft 0xaa01555800aa015 896 + (Nat.shiftLeft 0x55800aa01555800a 832 + (Nat.shiftLeft 0xa01555800aa01555 768 + (Nat.shiftLeft 0x800aa01555800aa0 704 + (Nat.shiftLeft 0x1555800aa0155580 640 + (Nat.shiftLeft 0xaa01555800aa015 576 + (Nat.shiftLeft 0x55800aa01555800a 512 + (Nat.shiftLeft 0xa01555800aa01555 448 + (Nat.shiftLeft 0x800aa01555800aa0 384 + (Nat.shiftLeft 0x1555800aa0155580 320 + (Nat.shiftLeft 0xaa01555800aa015 256 + (Nat.shiftLeft 0x55800aa01555800a 192 + (Nat.shiftLeft 0xa01555800aa01555 128 + (Nat.shiftLeft 0x800aa01555800aa0 64 + 0x1555800aa0155580)))))))))))))) 0x41000000040000000 0
abbrev sw16z11 : W := packedWord 0xaaaaaaaa00000000 (Nat.shiftLeft 0xffffffffffffffff 896 + (Nat.shiftLeft 0xffffffffffffffff 832 + (Nat.shiftLeft 0xffffffffffffffff 768 + (Nat.shiftLeft 0xff0000000000ffff 704 + (Nat.shiftLeft 0xffffffffffffffff 640 + (Nat.shiftLeft 16777215 576 + (Nat.shiftLeft 0xffff0000000000ff 512 + (Nat.shiftLeft 0xffffffff00000000 448)))))))) (Nat.shiftLeft 0xaa94000000aa940 896 + (Nat.shiftLeft 0xaa94000000a 832 + (Nat.shiftLeft 0xa94000000aa94000 768 + (Nat.shiftLeft 0xaa94000000aa9 704 + (Nat.shiftLeft 0x4000000aa9400000 640 + (Nat.shiftLeft 0xaa94000000aa940 576 + (Nat.shiftLeft 0xaa94000000a 512 + (Nat.shiftLeft 0xa94000000aa94000 448 + (Nat.shiftLeft 0xaa94000000aa9 384 + (Nat.shiftLeft 0x4000000aa9400000 320 + (Nat.shiftLeft 0xaa94000000aa940 256 + (Nat.shiftLeft 0xaa94000000a 192 + (Nat.shiftLeft 0xa94000000aa94000 128 + (Nat.shiftLeft 0xaa94000000aa9 64 + 0x4000000aa9400000)))))))))))))) 0x41040000041000000 68719476736
abbrev sw16z12 : W := packedWord 0xfff0fff0fff0fff0 (Nat.shiftLeft 0xffffffffffffffff 896 + (Nat.shiftLeft 0xffffffffffffffff 832 + (Nat.shiftLeft 0xffffffffffffffff 768 + (Nat.shiftLeft 0xffffffffffffffff 704 + (Nat.shiftLeft 0xffffffffffffffff 640 + (Nat.shiftLeft 0xffffffffff000000 576 + (Nat.shiftLeft 0xffffffffff 320 + (Nat.shiftLeft 0xffffffffffffffff 256 + (Nat.shiftLeft 0xffffffffffffffff 192 + (Nat.shiftLeft 0xffffffff00000000 128)))))))))) (Nat.shiftLeft 0xff0ffffe7fff0fff 896 + (Nat.shiftLeft 0xfe7fff0ffffe7fff 832 + (Nat.shiftLeft 0xffffe7fff0ffffe 768 + (Nat.shiftLeft 0x7fff0ffffe7fff0f 704 + (Nat.shiftLeft 0xfffe7fff0ffffe7f 640 + (Nat.shiftLeft 0xff0ffffe7fff0fff 576 + (Nat.shiftLeft 0xfe7fff0ffffe7fff 512 + (Nat.shiftLeft 0xffffe7fff0ffffe 448 + (Nat.shiftLeft 0x7fff0ffffe7fff0f 384 + (Nat.shiftLeft 0xfffe7fff0ffffe7f 320 + (Nat.shiftLeft 0xff0ffffe7fff0fff 256 + (Nat.shiftLeft 0xfe7fff0ffffe7fff 192 + (Nat.shiftLeft 0xffffe7fff0ffffe 128 + (Nat.shiftLeft 0x7fff0ffffe7fff0f 64 + 0xfffe7fff0ffffe7f)))))))))))))) 0 0x1000000000000
abbrev sw16z13 : W := packedWord 0xf000f000f000f (Nat.shiftLeft 16777215 576 + (Nat.shiftLeft 0xffffffffffffffff 512 + (Nat.shiftLeft 0xffffffffffffffff 448 + (Nat.shiftLeft 0xffffffffffffffff 384 + (Nat.shiftLeft 0xffffff0000000000 320 + (2 ^ 160 - 1)))))) (Nat.shiftLeft 0xf000018000f000 896 + (Nat.shiftLeft 0x18000f000018000 832 + (Nat.shiftLeft 0xf000018000f00001 768 + (Nat.shiftLeft 0x8000f000018000f0 704 + (Nat.shiftLeft 0x18000f0000180 640 + (Nat.shiftLeft 0xf000018000f000 576 + (Nat.shiftLeft 0x18000f000018000 512 + (Nat.shiftLeft 0xf000018000f00001 448 + (Nat.shiftLeft 0x8000f000018000f0 384 + (Nat.shiftLeft 0x18000f0000180 320 + (Nat.shiftLeft 0xf000018000f000 256 + (Nat.shiftLeft 0x18000f000018000 192 + (Nat.shiftLeft 0xf000018000f00001 128 + (Nat.shiftLeft 0x8000f000018000f0 64 + 0x18000f0000180)))))))))))))) 0x1000000000000 0
abbrev sw16z14 : W := packedWord 0xfffff0f0fffff0f0 (Nat.shiftLeft 0xffffffffffffffff 896 + (Nat.shiftLeft 0xffffffffffffffff 832 + (Nat.shiftLeft 0xffffffffffffffff 768 + (Nat.shiftLeft 0xffffffffffff0000 704 + (Nat.shiftLeft 0xffffffffff 640 + (Nat.shiftLeft 0xffffffffff000000 576 + (Nat.shiftLeft 0xffffffffffffff 384 + (Nat.shiftLeft 0xffffffffffffffff 320 + (Nat.shiftLeft 0xffffffffff000000 256 + (Nat.shiftLeft 0xffffffffffff 192 + (Nat.shiftLeft 0xffffffff00000000 128))))))))))) (Nat.shiftLeft 0xfffc7fffe3fffc7f 896 + (Nat.shiftLeft 0xffe3fffc7fffe3ff 832 + (Nat.shiftLeft 0xfc7fffe3fffc7fff 768 + (Nat.shiftLeft 0xe3fffc7fffe3fffc 704 + (Nat.shiftLeft 0x7fffe3fffc7fffe3 640 + (Nat.shiftLeft 0xfffc7fffe3fffc7f 576 + (Nat.shiftLeft 0xffe3fffc7fffe3ff 512 + (Nat.shiftLeft 0xfc7fffe3fffc7fff 448 + (Nat.shiftLeft 0xe3fffc7fffe3fffc 384 + (Nat.shiftLeft 0x7fffe3fffc7fffe3 320 + (Nat.shiftLeft 0xfffc7fffe3fffc7f 256 + (Nat.shiftLeft 0xffe3fffc7fffe3ff 192 + (Nat.shiftLeft 0xfc7fffe3fffc7fff 128 + (Nat.shiftLeft 0xe3fffc7fffe3fffc 64 + 0x7fffe3fffc7fffe3)))))))))))))) 0 4398046511104
abbrev sw16z15 : W := packedWord 0xff000000ff000000 (Nat.shiftLeft 0xffffffffffffffff 896 + (Nat.shiftLeft 0xffffffffffffffff 832 + (Nat.shiftLeft 0xffffffff00000000 768))) (Nat.shiftLeft 0xf0001fe000f0001f 896 + (Nat.shiftLeft 0xe000f0001fe000f0 832 + (Nat.shiftLeft 0x1fe000f0001fe0 768 + (Nat.shiftLeft 0xf0001fe000f000 704 + (Nat.shiftLeft 0x1fe000f0001fe000 640 + (Nat.shiftLeft 0xf0001fe000f0001f 576 + (Nat.shiftLeft 0xe000f0001fe000f0 512 + (Nat.shiftLeft 0x1fe000f0001fe0 448 + (Nat.shiftLeft 0xf0001fe000f000 384 + (Nat.shiftLeft 0x1fe000f0001fe000 320 + (Nat.shiftLeft 0xf0001fe000f0001f 256 + (Nat.shiftLeft 0xe000f0001fe000f0 192 + (Nat.shiftLeft 0x1fe000f0001fe0 128 + (Nat.shiftLeft 0xf0001fe000f000 64 + 0x1fe000f0001fe000)))))))))))))) 0x40040000000000000 0
abbrev sw16z16 : W := packedWord 0xffffff00ffffff00 (Nat.shiftLeft 0xffffffffffffffff 896 + (Nat.shiftLeft 0xffffffffffffffff 832 + (Nat.shiftLeft 0xffffffffffffffff 768 + (Nat.shiftLeft 0xffffffffffffffff 704 + (Nat.shiftLeft 0xffffff0000000000 640 + (Nat.shiftLeft 0xffffffffffffff 384 + (Nat.shiftLeft 0xffffffffffffffff 320 + (Nat.shiftLeft 0xffffffffffffffff 256 + (Nat.shiftLeft 0xffff000000000000 192))))))))) (Nat.shiftLeft 0xffff9ffffcffff9f 896 + (Nat.shiftLeft 0xfffcffff9ffffcff 832 + (Nat.shiftLeft 0xff9ffffcffff9fff 768 + (Nat.shiftLeft 0xfcffff9ffffcffff 704 + (Nat.shiftLeft 0x9ffffcffff9ffffc 640 + (Nat.shiftLeft 0xffff9ffffcffff9f 576 + (Nat.shiftLeft 0xfffcffff9ffffcff 512 + (Nat.shiftLeft 0xff9ffffcffff9fff 448 + (Nat.shiftLeft 0xfcffff9ffffcffff 384 + (Nat.shiftLeft 0x9ffffcffff9ffffc 320 + (Nat.shiftLeft 0xffff9ffffcffff9f 256 + (Nat.shiftLeft 0xfffcffff9ffffcff 192 + (Nat.shiftLeft 0xff9ffffcffff9fff 128 + (Nat.shiftLeft 0xfcffff9ffffcffff 64 + 0x9ffffcffff9ffffc)))))))))))))) 0 0x1040000000000
abbrev sw16z17 : W := packedWord 0xff00ff0000000000 (Nat.shiftLeft 0xffffffffffffffff 896 + (Nat.shiftLeft 0xffffffffffffffff 832 + (Nat.shiftLeft 0xffffffffffffffff 768 + (Nat.shiftLeft 0xffffffffffffffff 704 + (Nat.shiftLeft 0xffffff0000000000 640))))) (Nat.shiftLeft 0xf00f800000f00f80 896 + (Nat.shiftLeft 0xf00f800000f0 832 + (Nat.shiftLeft 0xf800000f00f8000 768 + (Nat.shiftLeft 0xf00f800000f00f 704 + (Nat.shiftLeft 0x800000f00f800000 640 + (Nat.shiftLeft 0xf00f800000f00f80 576 + (Nat.shiftLeft 0xf00f800000f0 512 + (Nat.shiftLeft 0xf800000f00f8000 448 + (Nat.shiftLeft 0xf00f800000f00f 384 + (Nat.shiftLeft 0x800000f00f800000 320 + (Nat.shiftLeft 0xf00f800000f00f80 256 + (Nat.shiftLeft 0xf00f800000f0 192 + (Nat.shiftLeft 0xf800000f00f8000 128 + (Nat.shiftLeft 0xf00f800000f00f 64 + 0x800000f00f800000)))))))))))))) 0x41040000001000000 0
abbrev sw16z18 : W := packedWord 0xffff000000000000 (Nat.shiftLeft 0xffffffffffffffff 896 + (Nat.shiftLeft 0xffffffffffffffff 832 + (Nat.shiftLeft 0xffffffff00000000 768))) (Nat.shiftLeft 0xfff0000000fff000 896 + (Nat.shiftLeft 0xfff0000000ff 832 + (Nat.shiftLeft 0xf0000000fff00000 768 + (Nat.shiftLeft 0xfff0000000fff0 704 + (Nat.shiftLeft 0xfff0000000 640 + (Nat.shiftLeft 0xfff0000000fff000 576 + (Nat.shiftLeft 0xfff0000000ff 512 + (Nat.shiftLeft 0xf0000000fff00000 448 + (Nat.shiftLeft 0xfff0000000fff0 384 + (Nat.shiftLeft 0xfff0000000 320 + (Nat.shiftLeft 0xfff0000000fff000 256 + (Nat.shiftLeft 0xfff0000000ff 192 + (Nat.shiftLeft 0xf0000000fff00000 128 + (Nat.shiftLeft 0xfff0000000fff0 64 + 0xfff0000000)))))))))))))) 0x1040000001000000 0
abbrev sw16z19 : W := packedWord 0xfffff0f0f0f0f0f0 (Nat.shiftLeft 0xffffffffffffffff 896 + (Nat.shiftLeft 0xffffffffffffffff 832 + (Nat.shiftLeft 0xffffffffffffffff 768 + (Nat.shiftLeft 0xffffffffffff0000 704 + (Nat.shiftLeft 0xffffffffff 640 + (Nat.shiftLeft 0xffffffffff000000 576 + (Nat.shiftLeft 0xffffffffff 320 + (Nat.shiftLeft 0xffffffffff000000 256 + (Nat.shiftLeft 0xffffffffffff 192 + (Nat.shiftLeft 0xffffffff00000000 128)))))))))) (Nat.shiftLeft 0xfffc7e1e63fffc7e 896 + (Nat.shiftLeft 0x1e63fffc7e1e63ff 832 + (Nat.shiftLeft 0xfc7e1e63fffc7e1e 768 + (Nat.shiftLeft 0x63fffc7e1e63fffc 704 + (Nat.shiftLeft 0x7e1e63fffc7e1e63 640 + (Nat.shiftLeft 0xfffc7e1e63fffc7e 576 + (Nat.shiftLeft 0x1e63fffc7e1e63ff 512 + (Nat.shiftLeft 0xfc7e1e63fffc7e1e 448 + (Nat.shiftLeft 0x63fffc7e1e63fffc 384 + (Nat.shiftLeft 0x7e1e63fffc7e1e63 320 + (Nat.shiftLeft 0xfffc7e1e63fffc7e 256 + (Nat.shiftLeft 0x1e63fffc7e1e63ff 192 + (Nat.shiftLeft 0xfc7e1e63fffc7e1e 128 + (Nat.shiftLeft 0x63fffc7e1e63fffc 64 + 0x7e1e63fffc7e1e63)))))))))))))) 0 0
abbrev sw16z20 : W := packedWord 0xffffffffffff (2 ^ 800 - 1) (Nat.shiftLeft 0xfffffff000fff 896 + (Nat.shiftLeft 0xffff000fffffff00 832 + (Nat.shiftLeft 0xfffffff000fffff 768 + (Nat.shiftLeft 0xff000fffffff000f 704 + (Nat.shiftLeft 0xffffff000fffffff 640 + (Nat.shiftLeft 0xfffffff000fff 576 + (Nat.shiftLeft 0xffff000fffffff00 512 + (Nat.shiftLeft 0xfffffff000fffff 448 + (Nat.shiftLeft 0xff000fffffff000f 384 + (Nat.shiftLeft 0xffffff000fffffff 320 + (Nat.shiftLeft 0xfffffff000fff 256 + (Nat.shiftLeft 0xffff000fffffff00 192 + (Nat.shiftLeft 0xfffffff000fffff 128 + (Nat.shiftLeft 0xff000fffffff000f 64 + 0xffffff000fffffff)))))))))))))) 0 0x1040000001000000
abbrev sw16z21 : W := packedWord 0x5555555555555555 (Nat.shiftLeft 0xffffffffff0000 704 + (Nat.shiftLeft 0xffffffffff000000 576 + (Nat.shiftLeft 0xffffffffff00 512 + (Nat.shiftLeft 4294967295 448 + (Nat.shiftLeft 0xffffffffffffffff 384 + (Nat.shiftLeft 0xffffff0000000000 320 + (Nat.shiftLeft 0xffffffffff000000 256 + (Nat.shiftLeft 255 192 + (Nat.shiftLeft 0xffffffff00000000 128 + (Nat.shiftLeft 0xffffffffff0000 64 + 0xffffffffff)))))))))) (Nat.shiftLeft 0xf556aaaa35f556aa 896 + (Nat.shiftLeft 0xaa35f556aaaa35f5 832 + (Nat.shiftLeft 0x56aaaa35f556aaaa 768 + (Nat.shiftLeft 0x35f556aaaa35f556 704 + (Nat.shiftLeft 0xaaaa35f556aaaa35 640 + (Nat.shiftLeft 0xf556aaaa35f556aa 576 + (Nat.shiftLeft 0xaa35f556aaaa35f5 512 + (Nat.shiftLeft 0x56aaaa35f556aaaa 448 + (Nat.shiftLeft 0x35f556aaaa35f556 384 + (Nat.shiftLeft 0xaaaa35f556aaaa35 320 + (Nat.shiftLeft 0xf556aaaa35f556aa 256 + (Nat.shiftLeft 0xaa35f556aaaa35f5 192 + (Nat.shiftLeft 0x56aaaa35f556aaaa 128 + (Nat.shiftLeft 0x35f556aaaa35f556 64 + 0xaaaa35f556aaaa35)))))))))))))) 68719476736 0x41000000040000000
abbrev sw16z22 : W := packedWord 0x3333333333333333 (Nat.shiftLeft 16777215 896 + (Nat.shiftLeft 0xffff0000000000ff 832 + (Nat.shiftLeft 0xffffffff00000000 768 + (Nat.shiftLeft 255 512 + (Nat.shiftLeft 0xffffffffffffffff 448 + (Nat.shiftLeft 0xff0000000000ffff 384 + (Nat.shiftLeft 0xffffff0000000000 320 + (2 ^ 80 - 1)))))))) (Nat.shiftLeft 0x533de666ef533de6 896 + (Nat.shiftLeft 0x66ef533de666ef53 832 + (Nat.shiftLeft 0x3de666ef533de666 768 + (Nat.shiftLeft 0xef533de666ef533d 704 + (Nat.shiftLeft 0xe666ef533de666ef 640 + (Nat.shiftLeft 0x533de666ef533de6 576 + (Nat.shiftLeft 0x66ef533de666ef53 512 + (Nat.shiftLeft 0x3de666ef533de666 448 + (Nat.shiftLeft 0xef533de666ef533d 384 + (Nat.shiftLeft 0xe666ef533de666ef 320 + (Nat.shiftLeft 0x533de666ef533de6 256 + (Nat.shiftLeft 0x66ef533de666ef53 192 + (Nat.shiftLeft 0x3de666ef533de666 128 + (Nat.shiftLeft 0xef533de666ef533d 64 + 0xe666ef533de666ef)))))))))))))) 64 4398046773248
abbrev sw16z23 : W := packedWord 0xf0f0f0f0f0f0f0f (Nat.shiftLeft 0xffffffffffff 832 + (Nat.shiftLeft 0xffffffff00000000 768 + (Nat.shiftLeft 65535 704 + (Nat.shiftLeft 0xffffff0000000000 640 + (Nat.shiftLeft 16777215 576 + (Nat.shiftLeft 0xffffffffffffffff 512 + (Nat.shiftLeft 0xffffffffffffffff 448 + (Nat.shiftLeft 0xffffffffffffffff 384 + (Nat.shiftLeft 0xffffff0000000000 320 + (Nat.shiftLeft 16777215 256 + (Nat.shiftLeft 0xffff000000000000 192 + (2 ^ 160 - 1)))))))))))) (Nat.shiftLeft 0x30f381e19c30f381 896 + (Nat.shiftLeft 0xe19c30f381e19c30 832 + (Nat.shiftLeft 0xf381e19c30f381e1 768 + (Nat.shiftLeft 0x9c30f381e19c30f3 704 + (Nat.shiftLeft 0x81e19c30f381e19c 640 + (Nat.shiftLeft 0x30f381e19c30f381 576 + (Nat.shiftLeft 0xe19c30f381e19c30 512 + (Nat.shiftLeft 0xf381e19c30f381e1 448 + (Nat.shiftLeft 0x9c30f381e19c30f3 384 + (Nat.shiftLeft 0x81e19c30f381e19c 320 + (Nat.shiftLeft 0x30f381e19c30f381 256 + (Nat.shiftLeft 0xe19c30f381e19c30 192 + (Nat.shiftLeft 0xf381e19c30f381e1 128 + (Nat.shiftLeft 0x9c30f381e19c30f3 64 + 0x81e19c30f381e19c)))))))))))))) 0 4398046773249
abbrev sw16z24 : W := packedWord 0xff00ff00ff00ff (Nat.shiftLeft 0xffffffffff 640 + (Nat.shiftLeft 0xffffffffffffffff 576 + (Nat.shiftLeft 0xffffffffffffffff 512 + (Nat.shiftLeft 0xffffffffffffffff 448 + (Nat.shiftLeft 0xffffffffffffffff 384 + (Nat.shiftLeft 0xffffff0000000000 320 + (2 ^ 240 - 1))))))) (Nat.shiftLeft 0xff0601f830ff060 896 + (Nat.shiftLeft 0x1f830ff0601f830f 832 + (Nat.shiftLeft 0xf0601f830ff0601f 768 + (Nat.shiftLeft 0x830ff0601f830ff0 704 + (Nat.shiftLeft 0x601f830ff0601f83 640 + (Nat.shiftLeft 0xff0601f830ff060 576 + (Nat.shiftLeft 0x1f830ff0601f830f 512 + (Nat.shiftLeft 0xf0601f830ff0601f 448 + (Nat.shiftLeft 0x830ff0601f830ff0 384 + (Nat.shiftLeft 0x601f830ff0601f83 320 + (Nat.shiftLeft 0xff0601f830ff060 256 + (Nat.shiftLeft 0x1f830ff0601f830f 192 + (Nat.shiftLeft 0xf0601f830ff0601f 128 + (Nat.shiftLeft 0x830ff0601f830ff0 64 + 0x601f830ff0601f83)))))))))))))) 0x1000000000000 0x40040000000000000
abbrev sw16z25 : W := packedWord 0xffff0000ffff (Nat.shiftLeft 4294967295 768 + (Nat.shiftLeft 0xffffffffffffffff 704 + (Nat.shiftLeft 0xffffffffffffffff 640 + (Nat.shiftLeft 0xffffffffffffffff 576 + (Nat.shiftLeft 0xffffffffffffffff 512 + (Nat.shiftLeft 0xffffffffffffffff 448 + (Nat.shiftLeft 0xff00000000000000 384 + (2 ^ 360 - 1)))))))) (Nat.shiftLeft 0xfe0007f000fe0 896 + (Nat.shiftLeft 0x7f000fe0007f00 832 + (Nat.shiftLeft 0xfe0007f000fe000 768 + (Nat.shiftLeft 0x7f000fe0007f000f 704 + (Nat.shiftLeft 0xe0007f000fe0007f 640 + (Nat.shiftLeft 0xfe0007f000fe0 576 + (Nat.shiftLeft 0x7f000fe0007f00 512 + (Nat.shiftLeft 0xfe0007f000fe000 448 + (Nat.shiftLeft 0x7f000fe0007f000f 384 + (Nat.shiftLeft 0xe0007f000fe0007f 320 + (Nat.shiftLeft 0xfe0007f000fe0 256 + (Nat.shiftLeft 0x7f000fe0007f00 192 + (Nat.shiftLeft 0xfe0007f000fe000 128 + (Nat.shiftLeft 0x7f000fe0007f000f 64 + 0xe0007f000fe0007f)))))))))))))) 4398046511104 0
abbrev sw16z26 : W := packedWord 0xcccc0000cccc (Nat.shiftLeft 4294967295 768 + (Nat.shiftLeft 0xffffffffffffffff 704 + (Nat.shiftLeft 0xffffffffffffffff 640 + (Nat.shiftLeft 0xffffffffffffffff 576 + (Nat.shiftLeft 0xffffffffffffff00 512 + (Nat.shiftLeft 0xffffffffff 320 + (Nat.shiftLeft 0xffffffffffffffff 256 + (Nat.shiftLeft 0xffffffffffffffff 192 + (Nat.shiftLeft 0xffffffffffffffff 128 + (Nat.shiftLeft 0xffffffffffff0000 64)))))))))) (Nat.shiftLeft 0x2000010000200 896 + (Nat.shiftLeft 0x10000200001000 832 + (Nat.shiftLeft 0x200001000020000 768 + (Nat.shiftLeft 0x1000020000100002 704 + (Nat.shiftLeft 0x100002000010 640 + (Nat.shiftLeft 0x2000010000200 576 + (Nat.shiftLeft 0x10000200001000 512 + (Nat.shiftLeft 0x200001000020000 448 + (Nat.shiftLeft 0x1000020000100002 384 + (Nat.shiftLeft 0x100002000010 320 + (Nat.shiftLeft 0x2000010000200 256 + (Nat.shiftLeft 0x10000200001000 192 + (Nat.shiftLeft 0x200001000020000 128 + (Nat.shiftLeft 0x1000020000100002 64 + 0x100002000010)))))))))))))) 4398046773248 0
abbrev sw16z27 : W := packedWord 4294967295 (2 ^ 440 - 1) (Nat.shiftLeft 0x1fffff00001f 896 + (Nat.shiftLeft 0xffff00001fffff00 832 + (Nat.shiftLeft 0x1fffff00001fff 768 + (Nat.shiftLeft 0xff00001fffff0000 704 + (Nat.shiftLeft 0x1fffff00001fffff 640 + (Nat.shiftLeft 0x1fffff00001f 576 + (Nat.shiftLeft 0xffff00001fffff00 512 + (Nat.shiftLeft 0x1fffff00001fff 448 + (Nat.shiftLeft 0xff00001fffff0000 384 + (Nat.shiftLeft 0x1fffff00001fffff 320 + (Nat.shiftLeft 0x1fffff00001f 256 + (Nat.shiftLeft 0xffff00001fffff00 192 + (Nat.shiftLeft 0x1fffff00001fff 128 + (Nat.shiftLeft 0xff00001fffff0000 64 + 0x1fffff00001fffff)))))))))))))) 68719480832 0x1040000001000000
abbrev m16 : Nat := 0xffffffffffffffff
abbrev t16 : Nat := 0xaa00c8cf0005c8cf
abbrev u16 : Nat := 0x55ff3730fffa3730
abbrev h16 : Nat := (2 ^ 960 - 1)
abbrev g16 : Nat := 0x820820820820820820
abbrev b16 : Nat := 0x9a69a59a59249228a2
abbrev l16 : List (Nat × Nat) := [(m2,10),(m6,10),(m8,10),(m0,8),(m9,8),(m10,8),(m7,7),(m11,6),(m12,7),(m13,6),(m14,6),(m15,6)]
abbrev w16 := mkInpwA m16 t16 l16 INP_ALL
abbrev s16 : List St := (w16.sublists.filter (okRoot h16 g16 b16 12)).map (fun l => ⟨0,Nat.sub b16 (sumC l),l⟩)
abbrev f16 (k : Nat) (s : St) : Bool := !noptF m16 t16 u16 h16 g16 k s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n16 : checkNodeS m16 t16 u16 h16 g16 b16 12 l16 = true := by decide +kernel
abbrev ai16z2 : List St := [⟨0,0x9249248e38e38a1861,[sw16z0,sw16z1,sw16z2,sw16z3,sw16z4,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z3 : s16 = ai16z2 := by decide +kernel
abbrev ai16z4 := ai16z2.flatMap (kidsL m16 h16 g16 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z5 : ai16z2.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z7 := (ai16z4.take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z8 : ai16z7.all (f16 11) = true := by decide +kernel
abbrev ai16z9 := ((ai16z4.drop 1).take 1)
abbrev ai16z11 : List St := [⟨0xfafafafafafafafa,0x8e39248a18a3861860,[sw16z6,sw16z0,sw16z2,sw16z1,sw16z3,sw16z4,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z12 : ai16z9 = ai16z11 := by decide +kernel
abbrev ai16z13 := ai16z11.flatMap (kidsL m16 h16 g16 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z14 : ai16z11.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z16 := (ai16z13.take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z17 : ai16z16.all (f16 10) = true := by decide +kernel
abbrev ai16z18 := ((ai16z13.drop 2).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z19 : ai16z18.all (f16 10) = true := by decide +kernel
abbrev ai16z20 := ((ai16z13.drop 5).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z21 : ai16z20.all (f16 10) = true := by decide +kernel
abbrev ai16z22 := ((ai16z13.drop 6).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z23 : ai16z22.all (f16 10) = true := by decide +kernel
abbrev ai16z24 := ((ai16z13.drop 9).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z25 : ai16z24.all (f16 10) = true := by decide +kernel
abbrev ai16z26 := ((ai16z13.drop 10).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z27 : ai16z26.all (f16 10) = true := by decide +kernel
abbrev ai16z28 := ((ai16z13.drop 12).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z29 : ai16z28.all (f16 10) = true := by decide +kernel
abbrev ai16z30 := ((ai16z13.drop 15).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z31 : ai16z30.all (f16 10) = true := by decide +kernel
abbrev ai16z32 := (ai16z13.drop 17)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z33 : ai16z32.all (f16 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z15 : ai16z13.all (f16 10) = true := (all_first ai16z13 (f16 10) 2 ai16z17 (all_next ai16z13 (f16 10) 2 3 ai16z19 (all_next ai16z13 (f16 10) 5 1 ai16z21 (all_next ai16z13 (f16 10) 6 3 ai16z23 (all_next ai16z13 (f16 10) 9 1 ai16z25 (all_next ai16z13 (f16 10) 10 2 ai16z27 (all_next ai16z13 (f16 10) 12 3 ai16z29 (all_next ai16z13 (f16 10) 15 2 ai16z31 ai16z33))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z10 : ai16z9.all (f16 11) = true := by rw [ai16z12]; exact expand_refute m16 t16 u16 h16 g16 8 ai16z11 ai16z14 ai16z15
abbrev ai16z34 := ((ai16z4.drop 2).take 1)
abbrev ai16z36 : List St := [⟨0xaa00aa00aa00aa00,0x8a28a38e28638a1861,[sw16z7,sw16z0,sw16z3,sw16z1,sw16z2,sw16z4,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z37 : ai16z34 = ai16z36 := by decide +kernel
abbrev ai16z38 := ai16z36.flatMap (kidsL m16 h16 g16 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z39 : ai16z36.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z41 := (ai16z38.take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z42 : ai16z41.all (f16 10) = true := by decide +kernel
abbrev ai16z43 := ((ai16z38.drop 1).take 1)
abbrev ai16z45 : List St := [⟨0xfaf0faf0faf0faf0,0x8a28a38e28638a1861,[sw16z8,sw16z0,sw16z3,sw16z1,sw16z4,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z46 : ai16z43 = ai16z45 := by decide +kernel
abbrev ai16z47 := ai16z45.flatMap (kidsL m16 h16 g16 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z48 : ai16z45.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z50 := (ai16z47.take 17)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z51 : ai16z50.all (f16 9) = true := by decide +kernel
abbrev ai16z52 := (ai16z47.drop 17)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z53 : ai16z52.all (f16 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z49 : ai16z47.all (f16 9) = true := (all_first ai16z47 (f16 9) 17 ai16z51 ai16z53)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z44 : ai16z43.all (f16 10) = true := by rw [ai16z46]; exact expand_refute m16 t16 u16 h16 g16 7 ai16z45 ai16z48 ai16z49
abbrev ai16z54 := ((ai16z38.drop 2).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z55 : ai16z54.all (f16 10) = true := by decide +kernel
abbrev ai16z56 := ((ai16z38.drop 3).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z57 : ai16z56.all (f16 10) = true := by decide +kernel
abbrev ai16z58 := ((ai16z38.drop 4).take 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z59 : ai16z58.all (f16 10) = true := by decide +kernel
abbrev ai16z60 := ((ai16z38.drop 8).take 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z61 : ai16z60.all (f16 10) = true := by decide +kernel
abbrev ai16z62 := ((ai16z38.drop 12).take 1)
abbrev ai16z64 : List St := [⟨0xfafafafafafafafa,0x8a28a38a1863861860,[sw16z6,sw16z2,sw16z7,sw16z3,sw16z1,sw16z4,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z65 : ai16z62 = ai16z64 := by decide +kernel
abbrev ai16z66 := ai16z64.flatMap (kidsL m16 h16 g16 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z67 : ai16z64.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z69 := (ai16z66.take 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z70 : ai16z69.all (f16 9) = true := by decide +kernel
abbrev ai16z71 := (ai16z66.drop 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z72 : ai16z71.all (f16 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z68 : ai16z66.all (f16 9) = true := (all_first ai16z66 (f16 9) 13 ai16z70 ai16z72)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z63 : ai16z62.all (f16 10) = true := by rw [ai16z65]; exact expand_refute m16 t16 u16 h16 g16 7 ai16z64 ai16z67 ai16z68
abbrev ai16z73 := ((ai16z38.drop 13).take 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z74 : ai16z73.all (f16 10) = true := by decide +kernel
abbrev ai16z75 := ((ai16z38.drop 17).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z76 : ai16z75.all (f16 10) = true := by decide +kernel
abbrev ai16z77 := ((ai16z38.drop 20).take 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z78 : ai16z77.all (f16 10) = true := by decide +kernel
abbrev ai16z79 := (ai16z38.drop 26)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z80 : ai16z79.all (f16 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z40 : ai16z38.all (f16 10) = true := (all_first ai16z38 (f16 10) 1 ai16z42 (all_next ai16z38 (f16 10) 1 1 ai16z44 (all_next ai16z38 (f16 10) 2 1 ai16z55 (all_next ai16z38 (f16 10) 3 1 ai16z57 (all_next ai16z38 (f16 10) 4 4 ai16z59 (all_next ai16z38 (f16 10) 8 4 ai16z61 (all_next ai16z38 (f16 10) 12 1 ai16z63 (all_next ai16z38 (f16 10) 13 4 ai16z74 (all_next ai16z38 (f16 10) 17 3 ai16z76 (all_next ai16z38 (f16 10) 20 6 ai16z78 ai16z80))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z35 : ai16z34.all (f16 11) = true := by rw [ai16z37]; exact expand_refute m16 t16 u16 h16 g16 8 ai16z36 ai16z39 ai16z40
abbrev ai16z81 := ((ai16z4.drop 3).take 1)
abbrev ai16z83 : List St := [⟨0xffaaffaaffaaffaa,0x8a38e28e18a38a1861,[sw16z9,sw16z0,sw16z3,sw16z1,sw16z2,sw16z4,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z84 : ai16z81 = ai16z83 := by decide +kernel
abbrev ai16z85 := ai16z83.flatMap (kidsL m16 h16 g16 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z86 : ai16z83.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z88 := (ai16z85.take 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z89 : ai16z88.all (f16 10) = true := by decide +kernel
abbrev ai16z90 := (ai16z85.drop 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z91 : ai16z90.all (f16 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z87 : ai16z85.all (f16 10) = true := (all_first ai16z85 (f16 10) 9 ai16z89 ai16z91)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z82 : ai16z81.all (f16 11) = true := by rw [ai16z84]; exact expand_refute m16 t16 u16 h16 g16 8 ai16z83 ai16z86 ai16z87
abbrev ai16z92 := ((ai16z4.drop 4).take 1)
abbrev ai16z94 : List St := [⟨0xaaaa0000aaaa0000,0x8a29248a28638a1861,[sw16z10,sw16z0,sw16z4,sw16z1,sw16z2,sw16z3,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z95 : ai16z92 = ai16z94 := by decide +kernel
abbrev ai16z96 := ai16z94.flatMap (kidsL m16 h16 g16 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z97 : ai16z94.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z99 := (ai16z96.take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z100 : ai16z99.all (f16 10) = true := by decide +kernel
abbrev ai16z101 := ((ai16z96.drop 3).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z102 : ai16z101.all (f16 10) = true := by decide +kernel
abbrev ai16z103 := ((ai16z96.drop 5).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z104 : ai16z103.all (f16 10) = true := by decide +kernel
abbrev ai16z105 := ((ai16z96.drop 8).take 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z106 : ai16z105.all (f16 10) = true := by decide +kernel
abbrev ai16z107 := ((ai16z96.drop 17).take 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z108 : ai16z107.all (f16 10) = true := by decide +kernel
abbrev ai16z109 := (ai16z96.drop 26)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z110 : ai16z109.all (f16 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z98 : ai16z96.all (f16 10) = true := (all_first ai16z96 (f16 10) 3 ai16z100 (all_next ai16z96 (f16 10) 3 2 ai16z102 (all_next ai16z96 (f16 10) 5 3 ai16z104 (all_next ai16z96 (f16 10) 8 9 ai16z106 (all_next ai16z96 (f16 10) 17 9 ai16z108 ai16z110)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z93 : ai16z92.all (f16 11) = true := by rw [ai16z95]; exact expand_refute m16 t16 u16 h16 g16 8 ai16z94 ai16z97 ai16z98
abbrev ai16z111 := ((ai16z4.drop 5).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z112 : ai16z111.all (f16 11) = true := by decide +kernel
abbrev ai16z113 := ((ai16z4.drop 6).take 1)
abbrev ai16z115 : List St := [⟨0xaaaaaaaa00000000,0x8a28a48e18618a0861,[sw16z11,sw16z0,sw16z5,sw16z1,sw16z2,sw16z3,sw16z4]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z116 : ai16z113 = ai16z115 := by decide +kernel
abbrev ai16z117 := ai16z115.flatMap (kidsL m16 h16 g16 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z118 : ai16z115.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z120 := (ai16z117.take 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z121 : ai16z120.all (f16 10) = true := by decide +kernel
abbrev ai16z122 := (ai16z117.drop 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z123 : ai16z122.all (f16 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z119 : ai16z117.all (f16 10) = true := (all_first ai16z117 (f16 10) 9 ai16z121 ai16z123)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z114 : ai16z113.all (f16 11) = true := by rw [ai16z116]; exact expand_refute m16 t16 u16 h16 g16 8 ai16z115 ai16z118 ai16z119
abbrev ai16z124 := ((ai16z4.drop 7).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z125 : ai16z124.all (f16 11) = true := by decide +kernel
abbrev ai16z126 := ((ai16z4.drop 8).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z127 : ai16z126.all (f16 11) = true := by decide +kernel
abbrev ai16z128 := ((ai16z4.drop 9).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z129 : ai16z128.all (f16 11) = true := by decide +kernel
abbrev ai16z130 := ((ai16z4.drop 11).take 1)
abbrev ai16z132 : List St := [⟨0xfff0fff0fff0fff0,0x8e48e28a38e3861860,[sw16z12,sw16z2,sw16z3,sw16z0,sw16z1,sw16z4,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z133 : ai16z130 = ai16z132 := by decide +kernel
abbrev ai16z134 := ai16z132.flatMap (kidsL m16 h16 g16 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z135 : ai16z132.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z137 := (ai16z134.take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z138 : ai16z137.all (f16 10) = true := by decide +kernel
abbrev ai16z139 := ((ai16z134.drop 2).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z140 : ai16z139.all (f16 10) = true := by decide +kernel
abbrev ai16z141 := ((ai16z134.drop 5).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z142 : ai16z141.all (f16 10) = true := by decide +kernel
abbrev ai16z143 := ((ai16z134.drop 7).take 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z144 : ai16z143.all (f16 10) = true := by decide +kernel
abbrev ai16z145 := ((ai16z134.drop 12).take 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z146 : ai16z145.all (f16 10) = true := by decide +kernel
abbrev ai16z147 := ((ai16z134.drop 16).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z148 : ai16z147.all (f16 10) = true := by decide +kernel
abbrev ai16z149 := ((ai16z134.drop 17).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z150 : ai16z149.all (f16 10) = true := by decide +kernel
abbrev ai16z151 := ((ai16z134.drop 18).take 1)
abbrev ai16z153 : List St := [⟨0xf000f000f000f,0x8e48e18a38e3861860,[sw16z13,sw16z2,sw16z3,sw16z0,sw16z1,sw16z4,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z154 : ai16z151 = ai16z153 := by decide +kernel
abbrev ai16z155 := ai16z153.flatMap (kidsL m16 h16 g16 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z156 : ai16z153.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z158 := (ai16z155.take 24)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z159 : ai16z158.all (f16 9) = true := by decide +kernel
abbrev ai16z160 := (ai16z155.drop 24)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z161 : ai16z160.all (f16 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z157 : ai16z155.all (f16 9) = true := (all_first ai16z155 (f16 9) 24 ai16z159 ai16z161)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z152 : ai16z151.all (f16 10) = true := by rw [ai16z154]; exact expand_refute m16 t16 u16 h16 g16 7 ai16z153 ai16z156 ai16z157
abbrev ai16z162 := (ai16z134.drop 19)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z163 : ai16z162.all (f16 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z136 : ai16z134.all (f16 10) = true := (all_first ai16z134 (f16 10) 2 ai16z138 (all_next ai16z134 (f16 10) 2 3 ai16z140 (all_next ai16z134 (f16 10) 5 2 ai16z142 (all_next ai16z134 (f16 10) 7 5 ai16z144 (all_next ai16z134 (f16 10) 12 4 ai16z146 (all_next ai16z134 (f16 10) 16 1 ai16z148 (all_next ai16z134 (f16 10) 17 1 ai16z150 (all_next ai16z134 (f16 10) 18 1 ai16z152 ai16z163))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z131 : ai16z130.all (f16 11) = true := by rw [ai16z133]; exact expand_refute m16 t16 u16 h16 g16 8 ai16z132 ai16z135 ai16z136
abbrev ai16z164 := ((ai16z4.drop 12).take 1)
abbrev ai16z166 : List St := [⟨0xfffff0f0fffff0f0,0x9249248638e3861860,[sw16z14,sw16z2,sw16z4,sw16z0,sw16z1,sw16z3,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z167 : ai16z164 = ai16z166 := by decide +kernel
abbrev ai16z168 := ai16z166.flatMap (kidsL m16 h16 g16 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z169 : ai16z166.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z171 := (ai16z168.take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z172 : ai16z171.all (f16 10) = true := by decide +kernel
abbrev ai16z173 := ((ai16z168.drop 3).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z174 : ai16z173.all (f16 10) = true := by decide +kernel
abbrev ai16z175 := ((ai16z168.drop 6).take 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z176 : ai16z175.all (f16 10) = true := by decide +kernel
abbrev ai16z177 := (ai16z168.drop 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z178 : ai16z177.all (f16 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z170 : ai16z168.all (f16 10) = true := (all_first ai16z168 (f16 10) 3 ai16z172 (all_next ai16z168 (f16 10) 3 3 ai16z174 (all_next ai16z168 (f16 10) 6 4 ai16z176 ai16z178)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z165 : ai16z164.all (f16 11) = true := by rw [ai16z167]; exact expand_refute m16 t16 u16 h16 g16 8 ai16z166 ai16z169 ai16z170
abbrev ai16z179 := ((ai16z4.drop 13).take 1)
abbrev ai16z181 : List St := [⟨0xff000000ff000000,0x8a48a38a38e38a1861,[sw16z15,sw16z3,sw16z4,sw16z0,sw16z1,sw16z2,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z182 : ai16z179 = ai16z181 := by decide +kernel
abbrev ai16z183 := ai16z181.flatMap (kidsL m16 h16 g16 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z184 : ai16z181.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z186 := (ai16z183.take 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z187 : ai16z186.all (f16 10) = true := by decide +kernel
abbrev ai16z188 := ((ai16z183.drop 7).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z189 : ai16z188.all (f16 10) = true := by decide +kernel
abbrev ai16z190 := ((ai16z183.drop 9).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z191 : ai16z190.all (f16 10) = true := by decide +kernel
abbrev ai16z192 := ((ai16z183.drop 12).take 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z193 : ai16z192.all (f16 10) = true := by decide +kernel
abbrev ai16z194 := ((ai16z183.drop 21).take 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z195 : ai16z194.all (f16 10) = true := by decide +kernel
abbrev ai16z196 := ((ai16z183.drop 26).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z197 : ai16z196.all (f16 10) = true := by decide +kernel
abbrev ai16z198 := (ai16z183.drop 27)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z199 : ai16z198.all (f16 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z185 : ai16z183.all (f16 10) = true := (all_first ai16z183 (f16 10) 7 ai16z187 (all_next ai16z183 (f16 10) 7 2 ai16z189 (all_next ai16z183 (f16 10) 9 3 ai16z191 (all_next ai16z183 (f16 10) 12 9 ai16z193 (all_next ai16z183 (f16 10) 21 5 ai16z195 (all_next ai16z183 (f16 10) 26 1 ai16z197 ai16z199))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z180 : ai16z179.all (f16 11) = true := by rw [ai16z182]; exact expand_refute m16 t16 u16 h16 g16 8 ai16z181 ai16z184 ai16z185
abbrev ai16z200 := ((ai16z4.drop 14).take 1)
abbrev ai16z202 : List St := [⟨0xffffff00ffffff00,0x8e48e28638e38a1861,[sw16z16,sw16z3,sw16z4,sw16z0,sw16z1,sw16z2,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z203 : ai16z200 = ai16z202 := by decide +kernel
abbrev ai16z204 := ai16z202.flatMap (kidsL m16 h16 g16 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z205 : ai16z202.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z207 := (ai16z204.take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z208 : ai16z207.all (f16 10) = true := by decide +kernel
abbrev ai16z209 := ((ai16z204.drop 2).take 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z210 : ai16z209.all (f16 10) = true := by decide +kernel
abbrev ai16z211 := (ai16z204.drop 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z212 : ai16z211.all (f16 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z206 : ai16z204.all (f16 10) = true := (all_first ai16z204 (f16 10) 2 ai16z208 (all_next ai16z204 (f16 10) 2 5 ai16z210 ai16z212))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z201 : ai16z200.all (f16 11) = true := by rw [ai16z203]; exact expand_refute m16 t16 u16 h16 g16 8 ai16z202 ai16z205 ai16z206
abbrev ai16z213 := ((ai16z4.drop 15).take 1)
abbrev ai16z215 : List St := [⟨0xff00ff0000000000,0x8a28a38e28e18a0861,[sw16z17,sw16z3,sw16z5,sw16z0,sw16z1,sw16z2,sw16z4]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z216 : ai16z213 = ai16z215 := by decide +kernel
abbrev ai16z217 := ai16z215.flatMap (kidsL m16 h16 g16 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z218 : ai16z215.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z220 := (ai16z217.take 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z221 : ai16z220.all (f16 10) = true := by decide +kernel
abbrev ai16z222 := ((ai16z217.drop 9).take 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z223 : ai16z222.all (f16 10) = true := by decide +kernel
abbrev ai16z224 := (ai16z217.drop 17)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z225 : ai16z224.all (f16 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z219 : ai16z217.all (f16 10) = true := (all_first ai16z217 (f16 10) 9 ai16z221 (all_next ai16z217 (f16 10) 9 8 ai16z223 ai16z225))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z214 : ai16z213.all (f16 11) = true := by rw [ai16z216]; exact expand_refute m16 t16 u16 h16 g16 8 ai16z215 ai16z218 ai16z219
abbrev ai16z226 := ((ai16z4.drop 16).take 1)
abbrev ai16z228 : List St := [⟨0xffff000000000000,0x9238e48a38e28a1861,[sw16z18,sw16z4,sw16z0,sw16z1,sw16z2,sw16z3]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z229 : ai16z226 = ai16z228 := by decide +kernel
abbrev ai16z230 := ai16z228.flatMap (kidsL m16 h16 g16 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z231 : ai16z228.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z233 := (ai16z230.take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z234 : ai16z233.all (f16 10) = true := by decide +kernel
abbrev ai16z235 := ((ai16z230.drop 3).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z236 : ai16z235.all (f16 10) = true := by decide +kernel
abbrev ai16z237 := ((ai16z230.drop 4).take 1)
abbrev ai16z239 : List St := [⟨0xfffff0f0f0f0f0f0,0x9228a48a38e18a1861,[sw16z19,sw16z18,sw16z4,sw16z0,sw16z1,sw16z3]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z240 : ai16z237 = ai16z239 := by decide +kernel
abbrev ai16z241 := ai16z239.flatMap (kidsL m16 h16 g16 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z242 : ai16z239.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z244 := (ai16z241.take 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z245 : ai16z244.all (f16 9) = true := by decide +kernel
abbrev ai16z246 := (ai16z241.drop 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z247 : ai16z246.all (f16 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z243 : ai16z241.all (f16 9) = true := (all_first ai16z241 (f16 9) 10 ai16z245 ai16z247)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z238 : ai16z237.all (f16 10) = true := by rw [ai16z240]; exact expand_refute m16 t16 u16 h16 g16 7 ai16z239 ai16z242 ai16z243
abbrev ai16z248 := ((ai16z230.drop 5).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z249 : ai16z248.all (f16 10) = true := by decide +kernel
abbrev ai16z250 := ((ai16z230.drop 6).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z251 : ai16z250.all (f16 10) = true := by decide +kernel
abbrev ai16z252 := ((ai16z230.drop 9).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z253 : ai16z252.all (f16 10) = true := by decide +kernel
abbrev ai16z254 := ((ai16z230.drop 12).take 1)
abbrev ai16z256 : List St := [⟨0xffffffffffff,0x9228a48a38e18a1861,[sw16z20,sw16z4,sw16z0,sw16z1,sw16z2,sw16z3]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z257 : ai16z254 = ai16z256 := by decide +kernel
abbrev ai16z258 := ai16z256.flatMap (kidsL m16 h16 g16 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z259 : ai16z256.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z261 := (ai16z258.take 15)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z262 : ai16z261.all (f16 9) = true := by decide +kernel
abbrev ai16z263 := (ai16z258.drop 15)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z264 : ai16z263.all (f16 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z260 : ai16z258.all (f16 9) = true := (all_first ai16z258 (f16 9) 15 ai16z262 ai16z264)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z255 : ai16z254.all (f16 10) = true := by rw [ai16z257]; exact expand_refute m16 t16 u16 h16 g16 7 ai16z256 ai16z259 ai16z260
abbrev ai16z265 := (ai16z230.drop 13)
abbrev ai16z267 : List St := [⟨0xffffffffffff,0x9218648a38e08a1861,[sw16z20,sw16z18,sw16z4,sw16z0,sw16z1,sw16z2,sw16z3]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z268 : ai16z265 = ai16z267 := by decide +kernel
abbrev ai16z269 := ai16z267.flatMap (kidsL m16 h16 g16 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z270 : ai16z267.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z272 := (ai16z269.take 21)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z273 : ai16z272.all (f16 9) = true := by decide +kernel
abbrev ai16z274 := (ai16z269.drop 21)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z275 : ai16z274.all (f16 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z271 : ai16z269.all (f16 9) = true := (all_first ai16z269 (f16 9) 21 ai16z273 ai16z275)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z266 : ai16z265.all (f16 10) = true := by rw [ai16z268]; exact expand_refute m16 t16 u16 h16 g16 7 ai16z267 ai16z270 ai16z271
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z232 : ai16z230.all (f16 10) = true := (all_first ai16z230 (f16 10) 3 ai16z234 (all_next ai16z230 (f16 10) 3 1 ai16z236 (all_next ai16z230 (f16 10) 4 1 ai16z238 (all_next ai16z230 (f16 10) 5 1 ai16z249 (all_next ai16z230 (f16 10) 6 3 ai16z251 (all_next ai16z230 (f16 10) 9 3 ai16z253 (all_next ai16z230 (f16 10) 12 1 ai16z255 ai16z266)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z227 : ai16z226.all (f16 11) = true := by rw [ai16z229]; exact expand_refute m16 t16 u16 h16 g16 8 ai16z228 ai16z231 ai16z232
abbrev ai16z276 := ((ai16z4.drop 17).take 1)
abbrev ai16z278 : List St := [⟨0xffff000000000000,0x9228a48a28e18a0861,[sw16z18,sw16z4,sw16z5,sw16z0,sw16z1,sw16z2,sw16z3]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z279 : ai16z276 = ai16z278 := by decide +kernel
abbrev ai16z280 := ai16z278.flatMap (kidsL m16 h16 g16 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z281 : ai16z278.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z283 := (ai16z280.take 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z284 : ai16z283.all (f16 10) = true := by decide +kernel
abbrev ai16z285 := ((ai16z280.drop 6).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z286 : ai16z285.all (f16 10) = true := by decide +kernel
abbrev ai16z287 := ((ai16z280.drop 8).take 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z288 : ai16z287.all (f16 10) = true := by decide +kernel
abbrev ai16z289 := (ai16z280.drop 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z290 : ai16z289.all (f16 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z282 : ai16z280.all (f16 10) = true := (all_first ai16z280 (f16 10) 6 ai16z284 (all_next ai16z280 (f16 10) 6 2 ai16z286 (all_next ai16z280 (f16 10) 8 5 ai16z288 ai16z290)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z277 : ai16z276.all (f16 11) = true := by rw [ai16z279]; exact expand_refute m16 t16 u16 h16 g16 8 ai16z278 ai16z281 ai16z282
abbrev ai16z291 := ((ai16z4.drop 18).take 1)
abbrev ai16z293 : List St := [⟨0x5555555555555555,0x8e39248e28a38a1861,[sw16z21,sw16z1,sw16z2,sw16z3,sw16z4,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z294 : ai16z291 = ai16z293 := by decide +kernel
abbrev ai16z295 := ai16z293.flatMap (kidsL m16 h16 g16 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z296 : ai16z293.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z298 := (ai16z295.take 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z299 : ai16z298.all (f16 10) = true := by decide +kernel
abbrev ai16z300 := ((ai16z295.drop 6).take 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z301 : ai16z300.all (f16 10) = true := by decide +kernel
abbrev ai16z302 := ((ai16z295.drop 11).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z303 : ai16z302.all (f16 10) = true := by decide +kernel
abbrev ai16z304 := ((ai16z295.drop 13).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z305 : ai16z304.all (f16 10) = true := by decide +kernel
abbrev ai16z306 := ((ai16z295.drop 15).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z307 : ai16z306.all (f16 10) = true := by decide +kernel
abbrev ai16z308 := (ai16z295.drop 17)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z309 : ai16z308.all (f16 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z297 : ai16z295.all (f16 10) = true := (all_first ai16z295 (f16 10) 6 ai16z299 (all_next ai16z295 (f16 10) 6 5 ai16z301 (all_next ai16z295 (f16 10) 11 2 ai16z303 (all_next ai16z295 (f16 10) 13 2 ai16z305 (all_next ai16z295 (f16 10) 15 2 ai16z307 ai16z309)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z292 : ai16z291.all (f16 11) = true := by rw [ai16z294]; exact expand_refute m16 t16 u16 h16 g16 8 ai16z293 ai16z296 ai16z297
abbrev ai16z310 := ((ai16z4.drop 19).take 1)
abbrev ai16z312 : List St := [⟨0x5555555555555555,0x8a29248e18638a1861,[sw16z21,sw16z0,sw16z1,sw16z2,sw16z3,sw16z4,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z313 : ai16z310 = ai16z312 := by decide +kernel
abbrev ai16z314 := ai16z312.flatMap (kidsL m16 h16 g16 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z315 : ai16z312.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z317 := (ai16z314.take 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z318 : ai16z317.all (f16 10) = true := by decide +kernel
abbrev ai16z319 := ((ai16z314.drop 6).take 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z320 : ai16z319.all (f16 10) = true := by decide +kernel
abbrev ai16z321 := ((ai16z314.drop 11).take 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z322 : ai16z321.all (f16 10) = true := by decide +kernel
abbrev ai16z323 := (ai16z314.drop 19)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z324 : ai16z323.all (f16 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z316 : ai16z314.all (f16 10) = true := (all_first ai16z314 (f16 10) 6 ai16z318 (all_next ai16z314 (f16 10) 6 5 ai16z320 (all_next ai16z314 (f16 10) 11 8 ai16z322 ai16z324)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z311 : ai16z310.all (f16 11) = true := by rw [ai16z313]; exact expand_refute m16 t16 u16 h16 g16 8 ai16z312 ai16z315 ai16z316
abbrev ai16z325 := ((ai16z4.drop 20).take 1)
abbrev ai16z327 : List St := [⟨0x3333333333333333,0x9249248a38e3861821,[sw16z22,sw16z0,sw16z2,sw16z3,sw16z4,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z328 : ai16z325 = ai16z327 := by decide +kernel
abbrev ai16z329 := ai16z327.flatMap (kidsL m16 h16 g16 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z330 : ai16z327.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z332 := (ai16z329.take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z333 : ai16z332.all (f16 10) = true := by decide +kernel
abbrev ai16z334 := ((ai16z329.drop 2).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z335 : ai16z334.all (f16 10) = true := by decide +kernel
abbrev ai16z336 := ((ai16z329.drop 4).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z337 : ai16z336.all (f16 10) = true := by decide +kernel
abbrev ai16z338 := ((ai16z329.drop 7).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z339 : ai16z338.all (f16 10) = true := by decide +kernel
abbrev ai16z340 := ((ai16z329.drop 10).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z341 : ai16z340.all (f16 10) = true := by decide +kernel
abbrev ai16z342 := ((ai16z329.drop 13).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z343 : ai16z342.all (f16 10) = true := by decide +kernel
abbrev ai16z344 := (ai16z329.drop 15)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z345 : ai16z344.all (f16 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z331 : ai16z329.all (f16 10) = true := (all_first ai16z329 (f16 10) 2 ai16z333 (all_next ai16z329 (f16 10) 2 2 ai16z335 (all_next ai16z329 (f16 10) 4 3 ai16z337 (all_next ai16z329 (f16 10) 7 3 ai16z339 (all_next ai16z329 (f16 10) 10 3 ai16z341 (all_next ai16z329 (f16 10) 13 2 ai16z343 ai16z345))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z326 : ai16z325.all (f16 11) = true := by rw [ai16z328]; exact expand_refute m16 t16 u16 h16 g16 8 ai16z327 ai16z330 ai16z331
abbrev ai16z346 := ((ai16z4.drop 21).take 1)
abbrev ai16z348 : List St := [⟨0xf0f0f0f0f0f0f0f,0x9249248a38e3861860,[sw16z23,sw16z0,sw16z1,sw16z3,sw16z4,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z349 : ai16z346 = ai16z348 := by decide +kernel
abbrev ai16z350 := ai16z348.flatMap (kidsL m16 h16 g16 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z351 : ai16z348.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z353 := (ai16z350.take 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z354 : ai16z353.all (f16 10) = true := by decide +kernel
abbrev ai16z355 := ((ai16z350.drop 6).take 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z356 : ai16z355.all (f16 10) = true := by decide +kernel
abbrev ai16z357 := ((ai16z350.drop 10).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z358 : ai16z357.all (f16 10) = true := by decide +kernel
abbrev ai16z359 := (ai16z350.drop 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z360 : ai16z359.all (f16 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z352 : ai16z350.all (f16 10) = true := (all_first ai16z350 (f16 10) 6 ai16z354 (all_next ai16z350 (f16 10) 6 4 ai16z356 (all_next ai16z350 (f16 10) 10 3 ai16z358 ai16z360)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z347 : ai16z346.all (f16 11) = true := by rw [ai16z349]; exact expand_refute m16 t16 u16 h16 g16 8 ai16z348 ai16z351 ai16z352
abbrev ai16z361 := ((ai16z4.drop 22).take 1)
abbrev ai16z363 : List St := [⟨0xff00ff00ff00ff,0x8e48e38e38e38a1861,[sw16z24,sw16z0,sw16z1,sw16z2,sw16z4,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z364 : ai16z361 = ai16z363 := by decide +kernel
abbrev ai16z365 := ai16z363.flatMap (kidsL m16 h16 g16 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z366 : ai16z363.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z368 := (ai16z365.take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z369 : ai16z368.all (f16 10) = true := by decide +kernel
abbrev ai16z370 := ((ai16z365.drop 2).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z371 : ai16z370.all (f16 10) = true := by decide +kernel
abbrev ai16z372 := ((ai16z365.drop 5).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z373 : ai16z372.all (f16 10) = true := by decide +kernel
abbrev ai16z374 := ((ai16z365.drop 8).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z375 : ai16z374.all (f16 10) = true := by decide +kernel
abbrev ai16z376 := ((ai16z365.drop 9).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z377 : ai16z376.all (f16 10) = true := by decide +kernel
abbrev ai16z378 := ((ai16z365.drop 12).take 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z379 : ai16z378.all (f16 10) = true := by decide +kernel
abbrev ai16z380 := ((ai16z365.drop 16).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z381 : ai16z380.all (f16 10) = true := by decide +kernel
abbrev ai16z382 := ((ai16z365.drop 17).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z383 : ai16z382.all (f16 10) = true := by decide +kernel
abbrev ai16z384 := ((ai16z365.drop 20).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z385 : ai16z384.all (f16 10) = true := by decide +kernel
abbrev ai16z386 := ((ai16z365.drop 22).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z387 : ai16z386.all (f16 10) = true := by decide +kernel
abbrev ai16z388 := (ai16z365.drop 23)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z389 : ai16z388.all (f16 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z367 : ai16z365.all (f16 10) = true := (all_first ai16z365 (f16 10) 2 ai16z369 (all_next ai16z365 (f16 10) 2 3 ai16z371 (all_next ai16z365 (f16 10) 5 3 ai16z373 (all_next ai16z365 (f16 10) 8 1 ai16z375 (all_next ai16z365 (f16 10) 9 3 ai16z377 (all_next ai16z365 (f16 10) 12 4 ai16z379 (all_next ai16z365 (f16 10) 16 1 ai16z381 (all_next ai16z365 (f16 10) 17 3 ai16z383 (all_next ai16z365 (f16 10) 20 2 ai16z385 (all_next ai16z365 (f16 10) 22 1 ai16z387 ai16z389))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z362 : ai16z361.all (f16 11) = true := by rw [ai16z364]; exact expand_refute m16 t16 u16 h16 g16 8 ai16z363 ai16z366 ai16z367
abbrev ai16z390 := ((ai16z4.drop 23).take 1)
abbrev ai16z392 : List St := [⟨0xff00ff00ff00ff,0x8a48a28e38e38a1861,[sw16z24,sw16z3,sw16z0,sw16z1,sw16z2,sw16z4,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z393 : ai16z390 = ai16z392 := by decide +kernel
abbrev ai16z394 := ai16z392.flatMap (kidsL m16 h16 g16 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z395 : ai16z392.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z397 := (ai16z394.take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z398 : ai16z397.all (f16 10) = true := by decide +kernel
abbrev ai16z399 := ((ai16z394.drop 2).take 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z400 : ai16z399.all (f16 10) = true := by decide +kernel
abbrev ai16z401 := ((ai16z394.drop 8).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z402 : ai16z401.all (f16 10) = true := by decide +kernel
abbrev ai16z403 := ((ai16z394.drop 9).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z404 : ai16z403.all (f16 10) = true := by decide +kernel
abbrev ai16z405 := ((ai16z394.drop 12).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z406 : ai16z405.all (f16 10) = true := by decide +kernel
abbrev ai16z407 := ((ai16z394.drop 14).take 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z408 : ai16z407.all (f16 10) = true := by decide +kernel
abbrev ai16z409 := ((ai16z394.drop 20).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z410 : ai16z409.all (f16 10) = true := by decide +kernel
abbrev ai16z411 := ((ai16z394.drop 22).take 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z412 : ai16z411.all (f16 10) = true := by decide +kernel
abbrev ai16z413 := ((ai16z394.drop 27).take 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z414 : ai16z413.all (f16 10) = true := by decide +kernel
abbrev ai16z415 := ((ai16z394.drop 31).take 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z416 : ai16z415.all (f16 10) = true := by decide +kernel
abbrev ai16z417 := ((ai16z394.drop 37).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z418 : ai16z417.all (f16 10) = true := by decide +kernel
abbrev ai16z419 := ((ai16z394.drop 39).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z420 : ai16z419.all (f16 10) = true := by decide +kernel
abbrev ai16z421 := ((ai16z394.drop 41).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z422 : ai16z421.all (f16 10) = true := by decide +kernel
abbrev ai16z423 := (ai16z394.drop 42)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z424 : ai16z423.all (f16 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z396 : ai16z394.all (f16 10) = true := (all_first ai16z394 (f16 10) 2 ai16z398 (all_next ai16z394 (f16 10) 2 6 ai16z400 (all_next ai16z394 (f16 10) 8 1 ai16z402 (all_next ai16z394 (f16 10) 9 3 ai16z404 (all_next ai16z394 (f16 10) 12 2 ai16z406 (all_next ai16z394 (f16 10) 14 6 ai16z408 (all_next ai16z394 (f16 10) 20 2 ai16z410 (all_next ai16z394 (f16 10) 22 5 ai16z412 (all_next ai16z394 (f16 10) 27 4 ai16z414 (all_next ai16z394 (f16 10) 31 6 ai16z416 (all_next ai16z394 (f16 10) 37 2 ai16z418 (all_next ai16z394 (f16 10) 39 2 ai16z420 (all_next ai16z394 (f16 10) 41 1 ai16z422 ai16z424)))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z391 : ai16z390.all (f16 11) = true := by rw [ai16z393]; exact expand_refute m16 t16 u16 h16 g16 8 ai16z392 ai16z395 ai16z396
abbrev ai16z425 := ((ai16z4.drop 24).take 1)
abbrev ai16z427 : List St := [⟨0xffff0000ffff,0x9249248a38e38a1861,[sw16z25,sw16z0,sw16z1,sw16z2,sw16z3,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z428 : ai16z425 = ai16z427 := by decide +kernel
abbrev ai16z429 := ai16z427.flatMap (kidsL m16 h16 g16 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z430 : ai16z427.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z432 := (ai16z429.take 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z433 : ai16z432.all (f16 10) = true := by decide +kernel
abbrev ai16z434 := ((ai16z429.drop 4).take 7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z435 : ai16z434.all (f16 10) = true := by decide +kernel
abbrev ai16z436 := ((ai16z429.drop 11).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z437 : ai16z436.all (f16 10) = true := by decide +kernel
abbrev ai16z438 := ((ai16z429.drop 13).take 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z439 : ai16z438.all (f16 10) = true := by decide +kernel
abbrev ai16z440 := ((ai16z429.drop 18).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z441 : ai16z440.all (f16 10) = true := by decide +kernel
abbrev ai16z442 := ((ai16z429.drop 21).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z443 : ai16z442.all (f16 10) = true := by decide +kernel
abbrev ai16z444 := ((ai16z429.drop 24).take 1)
abbrev ai16z446 : List St := [⟨0xff00ff00ff00ff,0x8e48e38a38e38a1861,[sw16z24,sw16z25,sw16z0,sw16z1,sw16z2,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z447 : ai16z444 = ai16z446 := by decide +kernel
abbrev ai16z448 := ai16z446.flatMap (kidsL m16 h16 g16 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z449 : ai16z446.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z451 := (ai16z448.take 21)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z452 : ai16z451.all (f16 9) = true := by decide +kernel
abbrev ai16z453 := (ai16z448.drop 21)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z454 : ai16z453.all (f16 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z450 : ai16z448.all (f16 9) = true := (all_first ai16z448 (f16 9) 21 ai16z452 ai16z454)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z445 : ai16z444.all (f16 10) = true := by rw [ai16z447]; exact expand_refute m16 t16 u16 h16 g16 7 ai16z446 ai16z449 ai16z450
abbrev ai16z455 := (ai16z429.drop 25)
abbrev ai16z457 : List St := [⟨0xff00ff00ff00ff,0x8a48a28a38e38a1861,[sw16z24,sw16z3,sw16z25,sw16z0,sw16z1,sw16z2,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z458 : ai16z455 = ai16z457 := by decide +kernel
abbrev ai16z459 := ai16z457.flatMap (kidsL m16 h16 g16 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z460 : ai16z457.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z462 := (ai16z459.take 33)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z463 : ai16z462.all (f16 9) = true := by decide +kernel
abbrev ai16z464 := (ai16z459.drop 33)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z465 : ai16z464.all (f16 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z461 : ai16z459.all (f16 9) = true := (all_first ai16z459 (f16 9) 33 ai16z463 ai16z465)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z456 : ai16z455.all (f16 10) = true := by rw [ai16z458]; exact expand_refute m16 t16 u16 h16 g16 7 ai16z457 ai16z460 ai16z461
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z431 : ai16z429.all (f16 10) = true := (all_first ai16z429 (f16 10) 4 ai16z433 (all_next ai16z429 (f16 10) 4 7 ai16z435 (all_next ai16z429 (f16 10) 11 2 ai16z437 (all_next ai16z429 (f16 10) 13 5 ai16z439 (all_next ai16z429 (f16 10) 18 3 ai16z441 (all_next ai16z429 (f16 10) 21 3 ai16z443 (all_next ai16z429 (f16 10) 24 1 ai16z445 ai16z456)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z426 : ai16z425.all (f16 11) = true := by rw [ai16z428]; exact expand_refute m16 t16 u16 h16 g16 8 ai16z427 ai16z430 ai16z431
abbrev ai16z466 := ((ai16z4.drop 25).take 1)
abbrev ai16z468 : List St := [⟨0xffff0000ffff,0x9249248638e38a1861,[sw16z25,sw16z4,sw16z0,sw16z1,sw16z2,sw16z3,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z469 : ai16z466 = ai16z468 := by decide +kernel
abbrev ai16z470 := ai16z468.flatMap (kidsL m16 h16 g16 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z471 : ai16z468.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z473 := (ai16z470.take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z474 : ai16z473.all (f16 10) = true := by decide +kernel
abbrev ai16z475 := ((ai16z470.drop 3).take 1)
abbrev ai16z477 : List St := [⟨0xcccc0000cccc,0x9249248638e3861861,[sw16z26,sw16z4,sw16z0,sw16z2,sw16z3,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z478 : ai16z475 = ai16z477 := by decide +kernel
abbrev ai16z479 := ai16z477.flatMap (kidsL m16 h16 g16 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z480 : ai16z477.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z482 := (ai16z479.take 20)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z483 : ai16z482.all (f16 9) = true := by decide +kernel
abbrev ai16z484 := (ai16z479.drop 20)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z485 : ai16z484.all (f16 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z481 : ai16z479.all (f16 9) = true := (all_first ai16z479 (f16 9) 20 ai16z483 ai16z485)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z476 : ai16z475.all (f16 10) = true := by rw [ai16z478]; exact expand_refute m16 t16 u16 h16 g16 7 ai16z477 ai16z480 ai16z481
abbrev ai16z486 := ((ai16z470.drop 4).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z487 : ai16z486.all (f16 10) = true := by decide +kernel
abbrev ai16z488 := ((ai16z470.drop 7).take 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z489 : ai16z488.all (f16 10) = true := by decide +kernel
abbrev ai16z490 := ((ai16z470.drop 12).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z491 : ai16z490.all (f16 10) = true := by decide +kernel
abbrev ai16z492 := ((ai16z470.drop 15).take 6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z493 : ai16z492.all (f16 10) = true := by decide +kernel
abbrev ai16z494 := ((ai16z470.drop 21).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z495 : ai16z494.all (f16 10) = true := by decide +kernel
abbrev ai16z496 := ((ai16z470.drop 23).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z497 : ai16z496.all (f16 10) = true := by decide +kernel
abbrev ai16z498 := ((ai16z470.drop 24).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z499 : ai16z498.all (f16 10) = true := by decide +kernel
abbrev ai16z500 := ((ai16z470.drop 26).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z501 : ai16z500.all (f16 10) = true := by decide +kernel
abbrev ai16z502 := ((ai16z470.drop 28).take 1)
abbrev ai16z504 : List St := [⟨0xaa00aa00aa00aa00,0x8a28a38628638a1861,[sw16z7,sw16z0,sw16z3,sw16z25,sw16z4,sw16z1,sw16z2,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z505 : ai16z502 = ai16z504 := by decide +kernel
abbrev ai16z506 := ai16z504.flatMap (kidsL m16 h16 g16 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z507 : ai16z504.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z509 := (ai16z506.take 32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z510 : ai16z509.all (f16 9) = true := by decide +kernel
abbrev ai16z511 := (ai16z506.drop 32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z512 : ai16z511.all (f16 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z508 : ai16z506.all (f16 9) = true := (all_first ai16z506 (f16 9) 32 ai16z510 ai16z512)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z503 : ai16z502.all (f16 10) = true := by rw [ai16z505]; exact expand_refute m16 t16 u16 h16 g16 7 ai16z504 ai16z507 ai16z508
abbrev ai16z513 := ((ai16z470.drop 29).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z514 : ai16z513.all (f16 10) = true := by decide +kernel
abbrev ai16z515 := ((ai16z470.drop 31).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z516 : ai16z515.all (f16 10) = true := by decide +kernel
abbrev ai16z517 := ((ai16z470.drop 33).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z518 : ai16z517.all (f16 10) = true := by decide +kernel
abbrev ai16z519 := ((ai16z470.drop 34).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z520 : ai16z519.all (f16 10) = true := by decide +kernel
abbrev ai16z521 := ((ai16z470.drop 35).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z522 : ai16z521.all (f16 10) = true := by decide +kernel
abbrev ai16z523 := ((ai16z470.drop 37).take 1)
abbrev ai16z525 : List St := [⟨0xff00ff00ff00ff,0x8e48e38638e38a1861,[sw16z24,sw16z25,sw16z4,sw16z0,sw16z1,sw16z2,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z526 : ai16z523 = ai16z525 := by decide +kernel
abbrev ai16z527 := ai16z525.flatMap (kidsL m16 h16 g16 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z528 : ai16z525.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z530 := (ai16z527.take 24)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z531 : ai16z530.all (f16 9) = true := by decide +kernel
abbrev ai16z532 := (ai16z527.drop 24)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z533 : ai16z532.all (f16 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z529 : ai16z527.all (f16 9) = true := (all_first ai16z527 (f16 9) 24 ai16z531 ai16z533)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z524 : ai16z523.all (f16 10) = true := by rw [ai16z526]; exact expand_refute m16 t16 u16 h16 g16 7 ai16z525 ai16z528 ai16z529
abbrev ai16z534 := (ai16z470.drop 38)
abbrev ai16z536 : List St := [⟨0xff00ff00ff00ff,0x8a48a28638e38a1861,[sw16z24,sw16z3,sw16z25,sw16z4,sw16z0,sw16z1,sw16z2,sw16z5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z537 : ai16z534 = ai16z536 := by decide +kernel
abbrev ai16z538 := ai16z536.flatMap (kidsL m16 h16 g16 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z539 : ai16z536.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z541 := (ai16z538.take 26)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z542 : ai16z541.all (f16 9) = true := by decide +kernel
abbrev ai16z543 := (ai16z538.drop 26)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z544 : ai16z543.all (f16 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z540 : ai16z538.all (f16 9) = true := (all_first ai16z538 (f16 9) 26 ai16z542 ai16z544)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z535 : ai16z534.all (f16 10) = true := by rw [ai16z537]; exact expand_refute m16 t16 u16 h16 g16 7 ai16z536 ai16z539 ai16z540
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z472 : ai16z470.all (f16 10) = true := (all_first ai16z470 (f16 10) 3 ai16z474 (all_next ai16z470 (f16 10) 3 1 ai16z476 (all_next ai16z470 (f16 10) 4 3 ai16z487 (all_next ai16z470 (f16 10) 7 5 ai16z489 (all_next ai16z470 (f16 10) 12 3 ai16z491 (all_next ai16z470 (f16 10) 15 6 ai16z493 (all_next ai16z470 (f16 10) 21 2 ai16z495 (all_next ai16z470 (f16 10) 23 1 ai16z497 (all_next ai16z470 (f16 10) 24 2 ai16z499 (all_next ai16z470 (f16 10) 26 2 ai16z501 (all_next ai16z470 (f16 10) 28 1 ai16z503 (all_next ai16z470 (f16 10) 29 2 ai16z514 (all_next ai16z470 (f16 10) 31 2 ai16z516 (all_next ai16z470 (f16 10) 33 1 ai16z518 (all_next ai16z470 (f16 10) 34 1 ai16z520 (all_next ai16z470 (f16 10) 35 2 ai16z522 (all_next ai16z470 (f16 10) 37 1 ai16z524 ai16z535)))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z467 : ai16z466.all (f16 11) = true := by rw [ai16z469]; exact expand_refute m16 t16 u16 h16 g16 8 ai16z468 ai16z471 ai16z472
abbrev ai16z545 := (ai16z4.drop 26)
abbrev ai16z547 : List St := [⟨4294967295,0x9238e48e28e28a0861,[sw16z27,sw16z0,sw16z1,sw16z2,sw16z3,sw16z4]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z548 : ai16z545 = ai16z547 := by decide +kernel
abbrev ai16z549 := ai16z547.flatMap (kidsL m16 h16 g16 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z550 : ai16z547.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z552 := (ai16z549.take 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z553 : ai16z552.all (f16 10) = true := by decide +kernel
abbrev ai16z554 := ((ai16z549.drop 4).take 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z555 : ai16z554.all (f16 10) = true := by decide +kernel
abbrev ai16z556 := ((ai16z549.drop 9).take 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z557 : ai16z556.all (f16 10) = true := by decide +kernel
abbrev ai16z558 := ((ai16z549.drop 12).take 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z559 : ai16z558.all (f16 10) = true := by decide +kernel
abbrev ai16z560 := ((ai16z549.drop 16).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z561 : ai16z560.all (f16 10) = true := by decide +kernel
abbrev ai16z562 := ((ai16z549.drop 18).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z563 : ai16z562.all (f16 10) = true := by decide +kernel
abbrev ai16z564 := ((ai16z549.drop 19).take 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z565 : ai16z564.all (f16 10) = true := by decide +kernel
abbrev ai16z566 := (ai16z549.drop 20)
abbrev ai16z568 : List St := [⟨0xffff0000ffff,0x9238e48628e28a0861,[sw16z25,sw16z4,sw16z27,sw16z0,sw16z1,sw16z2,sw16z3]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma ai16z569 : ai16z566 = ai16z568 := by decide +kernel
abbrev ai16z570 := ai16z568.flatMap (kidsL m16 h16 g16 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z571 : ai16z568.all (fun s => !isGoalW t16 s.ws) = true := by decide +kernel
abbrev ai16z573 := (ai16z570.take 27)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z574 : ai16z573.all (f16 9) = true := by decide +kernel
abbrev ai16z575 := (ai16z570.drop 27)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z576 : ai16z575.all (f16 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z572 : ai16z570.all (f16 9) = true := (all_first ai16z570 (f16 9) 27 ai16z574 ai16z576)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z567 : ai16z566.all (f16 10) = true := by rw [ai16z569]; exact expand_refute m16 t16 u16 h16 g16 7 ai16z568 ai16z571 ai16z572
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z551 : ai16z549.all (f16 10) = true := (all_first ai16z549 (f16 10) 4 ai16z553 (all_next ai16z549 (f16 10) 4 5 ai16z555 (all_next ai16z549 (f16 10) 9 3 ai16z557 (all_next ai16z549 (f16 10) 12 4 ai16z559 (all_next ai16z549 (f16 10) 16 2 ai16z561 (all_next ai16z549 (f16 10) 18 1 ai16z563 (all_next ai16z549 (f16 10) 19 1 ai16z565 ai16z567)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z546 : ai16z545.all (f16 11) = true := by rw [ai16z548]; exact expand_refute m16 t16 u16 h16 g16 8 ai16z547 ai16z550 ai16z551
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z6 : ai16z4.all (f16 11) = true := (all_first ai16z4 (f16 11) 1 ai16z8 (all_next ai16z4 (f16 11) 1 1 ai16z10 (all_next ai16z4 (f16 11) 2 1 ai16z35 (all_next ai16z4 (f16 11) 3 1 ai16z82 (all_next ai16z4 (f16 11) 4 1 ai16z93 (all_next ai16z4 (f16 11) 5 1 ai16z112 (all_next ai16z4 (f16 11) 6 1 ai16z114 (all_next ai16z4 (f16 11) 7 1 ai16z125 (all_next ai16z4 (f16 11) 8 1 ai16z127 (all_next ai16z4 (f16 11) 9 2 ai16z129 (all_next ai16z4 (f16 11) 11 1 ai16z131 (all_next ai16z4 (f16 11) 12 1 ai16z165 (all_next ai16z4 (f16 11) 13 1 ai16z180 (all_next ai16z4 (f16 11) 14 1 ai16z201 (all_next ai16z4 (f16 11) 15 1 ai16z214 (all_next ai16z4 (f16 11) 16 1 ai16z227 (all_next ai16z4 (f16 11) 17 1 ai16z277 (all_next ai16z4 (f16 11) 18 1 ai16z292 (all_next ai16z4 (f16 11) 19 1 ai16z311 (all_next ai16z4 (f16 11) 20 1 ai16z326 (all_next ai16z4 (f16 11) 21 1 ai16z347 (all_next ai16z4 (f16 11) 22 1 ai16z362 (all_next ai16z4 (f16 11) 23 1 ai16z391 (all_next ai16z4 (f16 11) 24 1 ai16z426 (all_next ai16z4 (f16 11) 25 1 ai16z467 ai16z546)))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai16z1 : s16.all (f16 12) = true := by rw [ai16z3]; exact expand_refute m16 t16 u16 h16 g16 9 ai16z2 ai16z5 ai16z6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16 : s16.all (f16 12) = true := ai16z1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma e16 : SubRefuteFrom m16 INP_ALL 12 := prove_submatAS n16 (bc e2 (bc e6 (bc e8 (bc e0 (bc e9 (bc e10 (bc e7 (bc e11 (bc e12 (bc e13 (bc e14 (bc e15 ball_nil)))))))))))) c16

lemma main_refute : SubRefute 18446744073709551615 12 := subRefute_of_all e16
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 12)
    (hrep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (12250011777831913679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 6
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
    apply List.map_congr_left; intro p _; exact hrep p
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 6 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb



open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower {t : Nat} (h : HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250011777831913679 : ℕ).testBit (tableIndex x)) t) : 13 ≤ t := by
  obtain ⟨C, hf, hs, hr⟩ := h
  by_contra hlt
  exact refute_core C (fun g hg => ⟨(hf g hg).1,(hf g hg).2⟩) (by omega) hr
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def fOf (T : Nat) (x : Fin 6 → Bool) := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def witness127465 : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [4, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [13, 17]⟩], 18⟩
theorem legal127465 : FanInTwo witness127465 := by simp [FanInTwo, witness127465]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem upper127465 : HasCircuitSize 6 (fOf 12250011777831913679) 13 :=
  ⟨witness127465, legal127465, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127465__k13_aux

theorem PEqualNP.Outside.V_meta_127465__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250011777831913679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250011777831913679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_127465__k13_aux.upper127465, fun _ h => PEqualNP.Outside.V_meta_127465__k13_aux.lower h⟩
