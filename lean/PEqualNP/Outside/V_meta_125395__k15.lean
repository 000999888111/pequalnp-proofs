import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125395__k15_aux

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
            (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: b :: r))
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
            (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: a :: r))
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
def TARGET_FULL : ℕ := 11172692135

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
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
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
lemma hGOAL_eq : enc (allCells.map (fun p => (11172692135 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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

theorem N {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ} (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true) (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1)) (hRoots : (((mkInpwA M target lanes A).sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) : RootFree M A K req:=prove_rootFreeS hchk hL hRoots
theorem O {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true) (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1)) (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) : SubRefuteFrom M A K:=prove_submatAS hchk hL hRoots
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
abbrev Rt (M t:ℕ) (L:List (ℕ×ℕ)) (A:List ℕ) (m g b K:ℕ):List St:=((mkInpwA M t L A).sublists.filter (okRoot m g b K)).map (fun l=>⟨0,Nat.sub b (sumC l),l⟩)
abbrev Rq (M t:ℕ) (L:List (ℕ×ℕ)) (A q:List ℕ) (m g b K:ℕ):List St:=((mkInpwA M t L A).sublists.filter (fun l=>reqIn M q l && okRoot m g b K l)).map (fun l=>⟨0,Nat.sub b (sumC l),l⟩)
abbrev Fn (M t n m g K:ℕ) (s:St):Bool:=!noptF M t n m g K s.ls s.pz s.ws
abbrev g0:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev g3:=34905131040
abbrev g5:=33814216735
abbrev gP:=0xfffffffffffffffffffffffff
abbrev gQ:=0x7fffffffffffffff
abbrev gR:=68719476735
abbrev gS:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev gT:=16361717775
abbrev gU:=391906775
abbrev gV:=66521911357
abbrev gW:=920350134
abbrev gX:=31632654365
abbrev gY:=63366479611
abbrev gZ:=0xffffffffffffffff
abbrev h5:=664697280
abbrev h6:=0x7ffffffffffffffffffffffff
abbrev h8:=16515072
abbrev hB:=2181570690
abbrev hC:=4363141380
abbrev hE:=1090785345
abbrev hI:=17452565520
abbrev hV:=16361718720
abbrev hW:=62292471424
abbrev hY:=0x820820820820
abbrev i0:=14380470
abbrev i2:=20719939584
abbrev i5:=290455687
abbrev i6:=101451088
abbrev i7:=9016705029
abbrev i8:=5767190
abbrev iA:=5768598
abbrev iC:=0x5551230600e10a201f1642a31e026222119f2e44233603e13a231f4646db
abbrev iD:=1056964608
abbrev iE:=8726282760
abbrev iH:=9009479717
abbrev iI:=47244820524
abbrev iJ:=67645734912
abbrev iK:=10752196771
abbrev iL:=52614282840
abbrev iR:=22615949336
abbrev iS:=0x59610428a4108a271c
abbrev iT:=31625170973
abbrev ib:=0x2a31e026222119f2e44233603e23a131f464
abbrev ic:=25082032128
abbrev ig:=0xffffffffffffffffffffffff
abbrev il:=34359738367
abbrev im:=26843648025
abbrev io:=57512431640
abbrev iq:=937393600
abbrev ix:=4981971
abbrev iy:=282149030
abbrev iz:=638201104
abbrev j2:=119275968
abbrev j3:=391906752
abbrev j4:=62292467712
abbrev j5:=49392312366
abbrev j6:=28998108891
abbrev j7:=0x58854252048e5da10a0a201015c2231912dd4233603e23a132145b81f8d9699
abbrev j8:=920346678
abbrev jP:=15032385550
abbrev jQ:=15036055552
abbrev jR:=26850099225
abbrev jS:=11995710144
abbrev jY:=0x59651849810408600628a20c18c4223603e33a432145f89c7da85d81e79b8d971c
abbrev jZ:=8521760
abbrev jb:=117469632
abbrev jc:=369190294
abbrev jd:=0x5864c45455034825c11120500d108f00e14d2a41e22632211a02df40e3523cd31289f7df8647a471e65c6de61e
abbrev je:=1573254
abbrev jf:=28998107163
abbrev jg:=13315250
abbrev jh:=0x59d4da55c51949b5de08120738d81f
abbrev ji:=63366475835
abbrev jj:=48330362925
abbrev jk:=0x5914ce55050f48d5d2
abbrev jm:=0x59c4c450a4905e211a08800e1602991ce25020718d2df41d35a3dc39931d46389b7da85c81d7998dd71e699
abbrev jn:=0x20820820820820820
abbrev jo:=9150170671482912
abbrev jq:=0x7fffffffffffff
abbrev jr:=0x410c534d3d181b7d985d8de79a89c1c724b4d3557
abbrev js:=15032442880
abbrev jt:=62292467770
abbrev ju:=49404370990
abbrev jx:=2233928386592
abbrev k0:=61083746360
abbrev k3:=62174527545
abbrev k4:=0x5894e154349b5cf10a06201c1501e319d2d136431e79a
abbrev k5:=0x58854e5024a05da1090cf02115b2511a32dd32245c8d9
abbrev k6:=0x4c555152348b5dd0ce0a000815a24d21f2d93a245c8db
abbrev k7:=64356089915
abbrev k8:=49392315264
abbrev k9:=62292471482
abbrev kA:=33814218688
abbrev kH:=817889328
abbrev kI:=238551936
abbrev kJ:=221511693
abbrev kK:=374867328
abbrev kL:=889409589
abbrev kN:=51118272
abbrev kO:=5470158856
abbrev kP:=0x5551230600e10a201f1642494233603e23a131f4648616db
abbrev kQ:=0x65435469339981f50d08120760d3136d63d6758458717417
abbrev kT:=27924103168
abbrev kU:=10905191040
abbrev kV:=40802344960
abbrev kW:=10740040320
abbrev kX:=15270937472
abbrev kY:=54525952000
abbrev kZ:=44034162729
abbrev ka:=0x59d4da55c51949b5de08120741d35a3dc39b31945e89d7da85c81979b8de
abbrev kb:=0x75a5ce4542c81428e050f5916da5543ce2480c286061a48e3141880027a0
abbrev kc:=0xfffffffffffffff
abbrev kd:=258048
abbrev ke:=0x5914ce55050f4925cd00618c7a461e
abbrev kh:=117440960
abbrev kk:=869219520
abbrev kn:=18258067473
abbrev ko:=10119552
abbrev kp:=60129771576
abbrev kq:=12888047628
abbrev kr:=0x8097c888b78784a8cc
abbrev ks:=30534533148
abbrev kt:=10891558919
abbrev ku:=32220119070
abbrev kv:=15036056462
abbrev kw:=0x3133543953d6417458
abbrev kx:=0x820820820820820820
abbrev ky:=47244823340
abbrev kz:=50478379055
abbrev l3:=28998108864
abbrev l5:=54774411315
abbrev l6:=0x5914ce55050f48d5d22911ce25020f18d2d2
abbrev l7:=10915881
abbrev l8:=0x31f3603a13e242346461f6606a16e2723764
abbrev l9:=50176122926
abbrev lA:=638466368
abbrev lB:=920350080
abbrev lC:=13581555
abbrev lD:=0x5964d310404128a1c741034d89c7d985d81b79a8de
abbrev lF:=1048575
abbrev lG:=4457553
abbrev lH:=5470159680
abbrev lJ:=11998593035
abbrev lK:=11164188679
abbrev lL:=22650028056
abbrev lM:=22649253888
abbrev lN:=0x75b5d544f2c91438e1
abbrev lO:=25087967255
abbrev lP:=0x51882420c69e392086
abbrev lQ:=61069066296
abbrev lR:=32723435550
abbrev lS:=0x71c59641028a1048a2
abbrev lT:=0x51808620c39282469e
abbrev lU:=13962051597
abbrev lV:=30541873180
abbrev lW:=60129542200
abbrev lX:=0x48d55050f5915d24ce
abbrev lY:=15267323918
abbrev lZ:=0x5964d610404428a1ca4103508a27e271c65c
abbrev la:=61218459705
abbrev lc:=10891559040
abbrev ld:=0x8cd7d981388184735e3984063cc6947026c80970cb216
abbrev le:=10752196736
abbrev lf:=49404373888
abbrev lg:=28991141595
abbrev lj:=0x9006215c00a11636145b3094158da78889460c718293
abbrev lq:=357826560
abbrev lr:=357827925
abbrev lu:=851971250
abbrev lv:=755159085
abbrev lx:=822284337
abbrev ly:=13315200
abbrev lz:=937390135
abbrev m0:=218157069
abbrev m1:=213044
abbrev m2:=630610240
abbrev m3:=0x318931b35a3993dc41d45e4957a1
abbrev m4:=16361717760
abbrev m5:=19332071442
abbrev m6:=19629342738
abbrev m7:=45108166698
abbrev m8:=63265308730
abbrev m9:=42960158760
abbrev mA:=2432778240
abbrev mB:=133152
abbrev mC:=7635468288
abbrev mD:=4294967295
abbrev mE:=6444024192
abbrev mJ:=10119590
abbrev mK:=0x60f6d068d64e7527111894957a1003
abbrev mL:=0x7a145e35a31b39941d3dc003189495
abbrev mM:=0x19f2636dd3d184b0c55572212e41e0
abbrev mN:=0x65f34d7d94d30411c76a16e2764723
abbrev mO:=0x75b1438e12c94174553133d6398354
abbrev mQ:=0x75b5cf4552c91438e159155048d4ce
abbrev mR:=13713574
abbrev mS:=0x51882420c69239e0866d064e60d711
abbrev mT:=0x50f4ce5914927a418c31861e006550
abbrev mV:=187433664
abbrev mW:=262143
abbrev mX:=187432971
abbrev mY:=234881934
abbrev mZ:=218157888
abbrev ma:=26230912
abbrev mb:=32723437440
abbrev md:=29451093696
abbrev me:=11172692135
abbrev mf:=57546784600
abbrev mg:=15032442894
abbrev mh:=0x2a31e026222119f2e4
abbrev mi:=16357848000
abbrev mj:=51540274688
abbrev mk:=14176800781
abbrev ml:=822083633
abbrev mm:=221511680
abbrev mn:=545392672
abbrev mo:=374867350
abbrev mq:=323749056
abbrev mr:=357826581
abbrev ms:=630607872
abbrev mt:=298926208
abbrev mu:=638467392
abbrev mv:=369190272
abbrev mw:=4032
abbrev mz:=2080
abbrev n0:=738377772
abbrev n1:=102236544
abbrev n2:=251720655
abbrev n3:=906194358
abbrev n7:=6815770
abbrev n8:=208050
abbrev n9:=9853248
abbrev nA:=62159818809
abbrev nB:=65431388220
abbrev nD:=0x20820820820820820820820820
abbrev nG:=1597824
abbrev nH:=102425
abbrev nI:=7633661952
abbrev nJ:=7633633280
abbrev nK:=11451115
abbrev nT:=218103821
abbrev nU:=369100182
abbrev nV:=187433675
abbrev nW:=204472332
abbrev nX:=391905303
abbrev nY:=119275520
abbrev nZ:=596379840
abbrev nc:=53700403200
abbrev nd:=15036055566
abbrev nf:=22900985856
abbrev ng:=23991418902
abbrev nh:=32715571230
abbrev ni:=15036056448
abbrev nj:=27924104832
abbrev nl:=28991139867
abbrev nm:=10905190410
abbrev nn:=13958696973
abbrev np:=40812306470
abbrev nq:=51254587439
abbrev nr:=38168166400
abbrev ns:=28353496704
abbrev nt:=15032443790
abbrev nu:=13962052416
abbrev nv:=53435633713
abbrev nx:=14176748365
abbrev ny:=62277267072
abbrev nz:=16357786560
abbrev o0:=59993190400
abbrev o1:=13962052429
abbrev o2:=13048945
abbrev o3:=14377014
abbrev o4:=47256174636
abbrev o5:=11184768
abbrev o6:=47244823296
abbrev o7:=0x48d5504ce50f5d2591
abbrev o8:=29444126400
abbrev o9:=46182173376
abbrev oA:=50344128
abbrev oB:=85196805
abbrev oC:=0x82339169d08520b517
abbrev oD:=14176747533
abbrev oE:=53435433009
abbrev oF:=22900985877
abbrev oG:=22906404885
abbrev oH:=45108338688
abbrev oI:=15267266574
abbrev oJ:=53687296050
abbrev oK:=23997186048
abbrev oL:=50331843
abbrev oM:=0x8a241071c10428a596
abbrev oN:=22906404864
abbrev oO:=10752196642
abbrev oP:=51540271128
abbrev oQ:=49404370944
abbrev oR:=10752196643
abbrev oS:=52614279192
abbrev oT:=0x81b7da85c8de79989d
abbrev oU:=13045809
abbrev oV:=39728844808
abbrev oW:=50164064302
abbrev oX:=33806217247
abbrev oY:=33806219200
abbrev oZ:=29444126427
abbrev oa:=666896
abbrev pH:=0xc524b3d15576dd863
abbrev pa:=63366479552
abbrev pb:=64340868859
abbrev pc:=51266911168
abbrev pd:=10749001766
abbrev pe:=38655369224
abbrev pf:=27269529625
abbrev qj:=8601518117
abbrev rB:=9054336
abbrev rC:=1835456
abbrev rD:=5505045
abbrev rE:=4981952
abbrev rF:=5506389
abbrev rG:=2884299
abbrev rH:=9963942
abbrev rI:=91542
abbrev uA:=119275975
abbrev uB:=170394240
abbrev uC:=469762076
abbrev uD:=869010624
abbrev uE:=939524152
abbrev uF:=352407573
abbrev uG:=187432960
abbrev uH:=872628276
abbrev uI:=221512512
abbrev uJ:=903303168
abbrev uK:=766955520
abbrev uL:=801045440
abbrev uM:=732695275
abbrev uN:=251659215
abbrev uO:=889412928
abbrev a1:=inpA 680
abbrev a2:=inpA 1121
abbrev a3:=inpA 713
abbrev a4:=inpA 212
abbrev a5:=inpA 1541
abbrev a6:=inpA 1636
abbrev a7:=inpA 216
abbrev a8:=inpA 553
abbrev a9:=inpA 3567
abbrev aA:=inpA 2039
abbrev aB:=inpA 3823
abbrev aC:=inpA 3575
abbrev aD:=inpA 3838
abbrev aE:=inpA 4023
abbrev aF:=inpA 3999
abbrev aG:=inpA 3935
abbrev aH:=inpA 3069
abbrev aI:=inpA 1219
abbrev aJ:=inpA 3965
abbrev aK:=inpA 3063
abbrev aL:=inpA 2046
abbrev aM:=inpA 3835
abbrev aN:=inpA 2045
abbrev aO:=inpA 900
abbrev aP:=inpA 4027
abbrev aQ:=inpA 402
abbrev aR:=inpA 3807
abbrev aS:=inpA 2031
abbrev aT:=inpA 2043
abbrev aU:=inpA 3959
abbrev aV:=inpA 1091
abbrev aW:=inpA 1049
abbrev aX:=inpA 3581
abbrev aY:=inpA 2224
abbrev aZ:=inpA 3551
abbrev ac:=inpA 4087
abbrev ad:=inpA 3839
abbrev ae:=inpA 4093
abbrev af:=inpA 4094
abbrev ag:=inpA 4063
abbrev ah:=inpA 3967
abbrev ai:=inpA 4031
abbrev aj:=inpA 3071
abbrev ak:=inpA 2047
abbrev al:=inpA 4079
abbrev an:=inpA 4091
abbrev ao:=inpA 3583
abbrev ap:=inpA 3831
abbrev aq:=inpA 3837
abbrev ar:=inpA 3039
abbrev au:=inpA 4029
abbrev aw:=inpA 1409
abbrev ax:=inpA 387
abbrev ay:=inpA 1411
abbrev az:=inpA 4015
abbrev b2:=inpA 3724
abbrev b3:=[(mC,8)]
abbrev b4:=[(mo,9)]
abbrev b5:=inpA 2978
abbrev b6:=inpA 2924
abbrev b7:=inpA 3548
abbrev b8:=inpA 1370
abbrev b9:=inpA 3692
abbrev bA:=inpA 753
abbrev bB:=inpA 1236
abbrev bC:=inpA 337
abbrev bD:=inpA 1569
abbrev bE:=inpA 1785
abbrev bF:=inpA 1763
abbrev bG:=inpA 1573
abbrev bH:=inpA 2980
abbrev bI:=inpA 3963
abbrev bJ:=inpA 1163
abbrev bK:=[(iT,10)]
abbrev bL:=inpA 1227
abbrev bM:=inpA 853
abbrev bN:=inpA 3157
abbrev bO:=[(jg,9)]
abbrev bP:=inpA 1419
abbrev bQ:=inpA 922
abbrev bR:=inpA 404
abbrev bS:=inpA 754
abbrev bT:=inpA 440
abbrev bU:=inpA 396
abbrev bV:=inpA 368
abbrev bW:=inpA 1492
abbrev bX:=inpA 2188
abbrev bY:=inpA 1553
abbrev bZ:=inpA 651
abbrev bd:=inpA 1953
abbrev bf:=inpA 931
abbrev bg:=inpA 2636
abbrev bh:=inpA 2853
abbrev bi:=inpA 3137
abbrev bj:=inpA 2212
abbrev bk:=inpA 1185
abbrev bl:=inpA 2444
abbrev bn:=inpA 1009
abbrev bo:=inpA 1171
abbrev bp:=inpA 195
abbrev bq:=inpA 2389
abbrev br:=inpA 2015
abbrev bs:=inpA 1585
abbrev bt:=inpA 3067
abbrev bu:=inpA 4030
abbrev bv:=inpA 688
abbrev bw:=inpA 1010
abbrev bx:=inpA 928
abbrev bz:=inpA 1112
abbrev c0:=inpA 1499
abbrev c1:=inpA 3756
abbrev c2:=inpA 3641
abbrev c3:=inpA 3725
abbrev c4:=inpA 1762
abbrev c5:=inpA 2343
abbrev c6:=inpA 2765
abbrev c7:=inpA 902
abbrev c8:=inpA 408
abbrev c9:=inpA 3228
abbrev cA:=[(nI,8)]
abbrev cB:=inpA 3288
abbrev cC:=inpA 345
abbrev cD:=inpA 1241
abbrev cE:=inpA 1720
abbrev cF:=inpA 649
abbrev cG:=inpA 1649
abbrev cH:=inpA 937
abbrev cI:=inpA 1396
abbrev cJ:=inpA 432
abbrev cK:=inpA 208
abbrev cL:=[(m4,9)]
abbrev cM:=inpA 466
abbrev cN:=inpA 2724
abbrev cO:=inpA 1637
abbrev cP:=inpA 1268
abbrev cQ:=inpA 1969
abbrev cR:=inpA 1769
abbrev cS:=inpA 1457
abbrev cT:=inpA 1243
abbrev cU:=inpA 1108
abbrev cV:=inpA 948
abbrev cW:=inpA 2469
abbrev cX:=[(j3,9)]
abbrev cY:=inpA 1491
abbrev cZ:=inpA 1355
abbrev ca:=inpA 1905
abbrev cb:=inpA 3279
abbrev cc:=[(jc,9)]
abbrev cd:=inpA 1285
abbrev ce:=inpA 3484
abbrev cf:=inpA 730
abbrev cg:=inpA 854
abbrev ch:=[(nX,9)]
abbrev ci:=inpA 3215
abbrev cj:=inpA 3227
abbrev ck:=inpA 1365
abbrev cl:=inpA 3055
abbrev cm:=inpA 3070
abbrev cn:=inpA 3579
abbrev co:=inpA 3582
abbrev cp:=inpA 1673
abbrev cq:=inpA 3951
abbrev cr:=inpA 3966
abbrev cs:=inpA 2382
abbrev ct:=inpA 1657
abbrev cu:=inpA 1475
abbrev cv:=inpA 1641
abbrev cw:=inpA 2447
abbrev cx:=inpA 217
abbrev cy:=inpA 664
abbrev cz:=inpA 3620
abbrev d0:=[(ix,7),(iA,7)]
abbrev d1:=[(ko,6)]
abbrev d2:=[(j2,8)]
abbrev d3:=[(153354249,5),(10740039690,5),(11814043659,6),(mX,6)]
abbrev d4:=[(kU,5),(234881920,5),(kW,5),(uB,5),(kI,7)]
abbrev d5:=[(nT,5),(238551054,6),(mm,5),(352321557,5),(23997186070,9),(25081937943,8),(32723435520,7),(m4,9),(16357785615,8),(31625052189,9),(uC,5)]
abbrev d6:=[(23991508992,7),(20401172480,5),(i2,7)]
abbrev d7:=[(19629416448,5),(3271569408,5)]
abbrev d8:=[(i2,8)]
abbrev d9:=[(i2,7),(23991508992,7)]
abbrev dA:=inpA 3477
abbrev dB:=inpA 899
abbrev dC:=inpA 1893
abbrev dD:=inpA 3758
abbrev dE:=inpA 3701
abbrev dF:=inpA 3151
abbrev dG:=inpA 3789
abbrev dH:=[(ji,11)]
abbrev dI:=inpA 3820
abbrev dJ:=inpA 2318
abbrev dK:=[(j6,10)]
abbrev dL:=[(lg,10)]
abbrev dM:=inpA 2285
abbrev dN:=inpA 2255
abbrev dO:=inpA 1767
abbrev dP:=inpA 1593
abbrev dQ:=inpA 3410
abbrev dR:=inpA 940
abbrev dS:=inpA 1845
abbrev dT:=[(49073541165,10)]
abbrev dU:=[(16110059535,9)]
abbrev dV:=inpA 1016
abbrev dW:=inpA 761
abbrev dX:=[(lG,5)]
abbrev dY:=[(kT,5),(jR,6),(20406075411,7),(20406075392,5)]
abbrev dZ:=[(je,5),(i8,5)]
abbrev da:=inpA 2852
abbrev db:=inpA 3404
abbrev dc:=inpA 3004
abbrev dd:=inpA 2541
abbrev de:=inpA 2996
abbrev df:=inpA 1577
abbrev dg:=[(h5,11)]
abbrev dh:=[(kk,11)]
abbrev di:=[(ms,8)]
abbrev dj:=[(jb,8)]
abbrev dk:=inpA 2462
abbrev dl:=inpA 1850
abbrev dm:=inpA 626
abbrev dn:=inpA 1914
abbrev dp:=inpA 1707
abbrev dq:=inpA 773
abbrev dr:=[(mr,8)]
abbrev ds:=inpA 983
abbrev dt:=inpA 874
abbrev du:=inpA 3189
abbrev dv:=inpA 2855
abbrev dw:=inpA 883
abbrev dx:=inpA 2443
abbrev dy:=inpA 3469
abbrev dz:=inpA 2917
abbrev e0:=[(318846144,7),(mq,7),(318768320,4),(kN,5),(nZ,8),(ly,7),(587204800,5)]
abbrev e1:=[(rD,5),(86037,5),(m1,5),(oU,7)]
abbrev e2:=[(42949836840,5),(kZ,7),(nn,7),(iI,7),(lU,7),(11980845,8)]
abbrev e3:=[(nm,5),(nW,5),(45801799722,7),(n0,7),(15270936590,9),(j5,9),(45812809770,9),(lY,9),(783999022,10),(671252520,5),(np,7)]
abbrev e4:=[(uD,9),(mq,7),(851971200,7),(208000,5),(838864000,5),(302064768,5),(4793472,5),(318846144,7),(ly,7),(rE,5),(79040,5)]
abbrev e5:=[(j5,9)]
abbrev e6:=[(49073541165,10),(lv,9),(46892318763,9),(j5,9),(lY,9),(11995754507,9)]
abbrev e7:=[(jb,8),(ko,7),(nZ,8),(j2,8),(ms,7)]
abbrev e8:=[(mv,8),(ly,8),(ko,8),(kK,8)]
abbrev e9:=[(lB,11)]
abbrev eA:=inpA 1464
abbrev eB:=[(lr,7),(j2,6),(352321557,5),(lq,5),(1835463,6),(340787220,5),(oB,5),(mo,8),(kK,6)]
abbrev eC:=[(kK,8)]
abbrev eD:=[(kh,5),(369100160,5),(rC,5),(rE,5),(mq,7),(kK,7)]
abbrev eE:=[(oL,5),(je,5),(318768339,7),(iA,7),(j3,9)]
abbrev eF:=[(je,5),(jQ,5),(6444023814,5),(kW,5),(10740039690,5),(3670030,5),(ni,7),(3670926,7)]
abbrev eG:=[(lr,7),(nU,7),(ix,7),(nX,9)]
abbrev eH:=[(iA,7),(ix,7),(j2,6),(i8,5),(je,5),(289669137,5),(rD,5),(oB,5),(lq,5),(mq,6)]
abbrev eI:=[(mo,8),(lr,7),(kK,6),(je,5),(lq,5),(oB,5),(340787220,5),(j2,6)]
abbrev eJ:=inpA 857
abbrev eK:=inpA 839
abbrev eL:=inpA 881
abbrev eM:=inpA 3349
abbrev eN:=inpA 858
abbrev eO:=inpA 1400
abbrev eP:=[(ix,6),(mo,8),(mr,6),(lr,7),(rF,5),(374865942,6),(kK,6),(nU,6),(357827904,5),(352322901,5),(323747859,6),(323749075,8)]
abbrev eQ:=[(45108338730,9)]
abbrev eR:=[(62292230202,9)]
abbrev eS:=inpA 3420
abbrev eT:=inpA 2908
abbrev eU:=inpA 2988
abbrev eV:=[(nc,7),(45097156650,5),(45108166656,5),(m9,5),(36516134946,5),(kT,5),(60144451640,7),(62277263418,8),(oJ,6)]
abbrev eW:=[(gX,10),(gT,10),(16357785615,8),(nT,5),(mm,5),(352321557,5),(lq,5),(340787220,5),(30064771100,5),(kq,5),(238551054,6),(lO,10),(uC,5),(jQ,5),(jP,5),(nY,5),(lR,10),(oK,6),(ng,6)]
abbrev eX:=[(nj,7)]
abbrev eY:=[(27924103194,7),(ix,7),(jf,8),(lG,5),(2359881,5),(rG,7),(l3,8)]
abbrev eZ:=[(jf,9),(l5,10),(jt,10),(nc,7),(20406075411,7),(nl,9),(20401172480,5),(20406075392,5),(20401172499,7),(jR,6),(60144451640,7),(52626395185,8)]
abbrev ea:=[(j3,9),(uA,9),(rC,5),(je,5),(nU,6),(lr,8),(mo,9)]
abbrev eb:=[(lO,11)]
abbrev ec:=[(234881920,5),(201327372,5)]
abbrev ed:=[(kN,5),(184550091,7),(mX,7)]
abbrev ee:=[(uE,5),(lQ,8),(m7,8),(54539059250,9)]
abbrev ef:=[(lR,11)]
abbrev eg:=[(681574440,5),(m9,5),(kH,5)]
abbrev eh:=[(10747945,5),(kH,5),(698613801,8),(834928689,8),(kZ,7),(k0,9),(698613760,5),(681574440,5)]
abbrev ei:=[(gX,11)]
abbrev ej:=[(31625052189,9)]
abbrev ek:=[(oB,5),(340787220,5),(nW,5),(nT,5),(ks,7),(lU,7),(rD,5)]
abbrev el:=[(nc,7),(45108166656,5),(27917393920,5)]
abbrev em:=[(lq,5),(oB,5),(340787220,5),(kq,5),(nW,5),(mm,5),(lV,8),(rD,5)]
abbrev en:=inpA 3185
abbrev eo:=[(uF,6),(nf,5),(22900899861,5),(22548664341,5)]
abbrev ep:=inpA 1397
abbrev er:=[(352321557,5),(oD,6),(oG,7),(kq,5),(30064771100,5),(nW,5),(mm,5),(ks,7)]
abbrev es:=[(jQ,5),(mm,5),(11814043648,4)]
abbrev et:=[(3670030,5),(oB,5),(jQ,5),(6444023814,5),(mm,5),(3407885,5),(5453905920,5),(lJ,8)]
abbrev eu:=[(jQ,5),(6444023814,5),(10740039690,5),(3670030,5),(i8,5),(kT,5),(23628087318,7),(27924103194,7)]
abbrev ev:=inpA 1401
abbrev ew:=[(36516274176,5)]
abbrev ex:=inpA 945
abbrev ey:=inpA 3237
abbrev ez:=[(28353495066,6),(oI,6),(ks,6),(ng,6)]
abbrev f0:=inpA 2854
abbrev f1:=[(45108169344,6),(nc,6),(27917395584,6),(o5,6),(j4,7),(ny,7),(60129775104,4)]
abbrev f2:=inpA 2990
abbrev f3:=inpA 1786
abbrev f4:=inpA 1782
abbrev f5:=inpA 2779
abbrev f6:=inpA 2639
abbrev f7:=[(ku,9),(kv,9),(la,9),(55629840435,10),(hV,10),(gX,10),(gW,11),(iA,7),(46903593664,10),(44034165353,7),(o1,7)]
abbrev f8:=[(jf,8),(la,9),(nc,7),(nl,8),(l5,9),(46182170667,8)]
abbrev f9:=[(jt,10)]
abbrev fA:=[(ko,6),(iA,6),(o3,7),(mJ,7),(jg,8),(nG,4),(rI,6),(5857302,5)]
abbrev fB:=[(kZ,7)]
abbrev fC:=[(10747945,5),(3407885,5),(o4,5)]
abbrev fD:=[(47256354860,7),(3407885,5),(10747945,5),(48330178605,7)]
abbrev fE:=[(mo,8),(335626260,5),(24966,5),(je,5),(mv,6),(i0,9),(j8,9),(jc,8)]
abbrev fF:=[(jg,8),(90134,5),(i8,5),(91520,5),(iA,7),(ly,7),(rI,7),(mJ,8)]
abbrev fG:=[(i0,10),(lB,10)]
abbrev fH:=[(n3,10),(j8,10)]
abbrev fI:=[(n8,8)]
abbrev fJ:=[(184550091,7),(kh,5),(nT,5),(184549387,5),(oL,5)]
abbrev fK:=[(224694,9)]
abbrev fL:=[(ly,6),(90134,5),(24966,5),(m1,5),(n8,7),(rI,7)]
abbrev fM:=[(i0,10)]
abbrev fN:=[(lB,10)]
abbrev fO:=[(j8,10)]
abbrev fP:=[(lu,8),(jg,8),(kK,6),(ko,6),(ly,6),(n1,5),(mo,8),(j8,9)]
abbrev fQ:=[(mo,8),(jg,8),(lu,8),(kK,6),(374865942,6),(ko,6),(rI,6),(mJ,7),(216372,5),(uH,6),(851968050,6),(647651328,4),(872631604,7),(jc,8)]
abbrev fR:=inpA 3487
abbrev fS:=[(n1,5),(204473088,4),(jQ,5),(6544687104,5),(mE,5),(ni,7)]
abbrev fT:=[(kX,9)]
abbrev fU:=[(mm,5),(mV,6),(kI,6),(jQ,5),(n1,5),(mE,5),(ni,7)]
abbrev fV:=[(iT,10),(uM,10),(gU,10),(58902405174,11),(25082032151,10),(mi,10),(ns,7),(k3,10)]
abbrev fW:=[(ny,8)]
abbrev fX:=[(j4,8)]
abbrev fY:=[(ly,7),(o5,7)]
abbrev fZ:=[(nc,6),(o5,6),(nj,7)]
abbrev fa:=[(ms,6)]
abbrev fb:=[(ko,7),(29120,5),(jb,8),(j2,8),(rC,5),(100688256,5),(n1,5),(nG,5),(m2,7)]
abbrev fc:=[(nZ,8)]
abbrev fd:=[(596377600,5),(587204800,5)]
abbrev fe:=[(117469184,5),(596377600,5),(nY,5),(620908544,5),(630456320,5),(ms,7),(596523200,7)]
abbrev ff:=[(kK,7),(ly,7),(851971200,7),(mv,7),(ko,7),(nG,5)]
abbrev fg:=[(h5,10),(lB,10),(uD,9),(j3,9),(385971648,9),(ko,7),(kK,7),(ly,7),(851971200,7),(mv,7),(nG,5),(4793472,5)]
abbrev fh:=[(kZ,7),(oU,7),(l7,7),(jR,7),(im,7),(kp,7)]
abbrev fj:=[(3271557312,4),(mE,4),(nJ,5),(kU,5),(7518027776,5),(kW,5),(ni,7),(jS,7),(255591360,9)]
abbrev fk:=[(j3,9),(369100160,5),(rE,5),(kT,5),(28353495040,5),(ns,7),(nj,7),(25087967232,9),(md,10),(mb,10),(hV,10)]
abbrev fl:=[(j3,9),(62292230202,9),(hW,10),(nt,9)]
abbrev fm:=[(jP,5),(js,5),(6442475526,5)]
abbrev fn:=[(rD,5)]
abbrev fo:=[(31146115101,9)]
abbrev fp:=[(kJ,8)]
abbrev fq:=[(rD,5),(lq,5),(jR,6),(lU,6),(289669137,5),(mm,5)]
abbrev fr:=[(lu,9)]
abbrev fs:=inpA 3150
abbrev ft:=[(lx,6),(oE,5),(53435633664,4)]
abbrev fu:=inpA 875
abbrev fv:=[(oU,6),(ix,6),(o2,7),(jg,8),(77843,4),(79059,6)]
abbrev fw:=[(n8,6),(ly,6),(jg,8),(kH,5),(12779568,5),(8915106,5),(lu,8),(n3,9),(872631604,7)]
abbrev fx:=[(9963904,4)]
abbrev fy:=[(13312050,6),(5857302,5)]
abbrev fz:=inpA 426
abbrev g1:=[hB,hC,hI,g3]
abbrev g2:=[hE,hB,hC,hI]
abbrev g4:=[63,kd,iD,iJ,hE,hC,hI,g3]
abbrev g6:=[hE,hB,hC,iE]
abbrev g7:=[hE,hB]
abbrev g8:=[hE,hC,hI]
abbrev g9:=[hE,hB,hI]
abbrev gA:=[(kJ,6),(mr,6),(jR,6),(oD,6),(ks,6),(oN,5),(oG,7),(pf,7)]
abbrev gB:=[(352407552,5)]
abbrev gC:=[(687865897,5),(57797726208,7),(lQ,7),(kL,8),(lv,8)]
abbrev gD:=[(ko,7),(45108169344,6),(k8,7),(o5,7),(o6,4)]
abbrev gE:=[(nB,10)]
abbrev gF:=inpA 1913
abbrev gG:=[(nA,9),(iT,9),(nB,9),(kL,9),(kp,6),(ks,6)]
abbrev gH:=[(nA,9),(nB,9),(mk,8),(nv,7),(kp,6),(oD,6),(ks,6),(nn,6),(nf,5)]
abbrev gI:=[(mk,9),(kL,9)]
abbrev gJ:=[(n0,6),(kp,7),(229432,5),(lQ,7),(kL,8),(lv,8)]
abbrev gK:=[(kL,9)]
abbrev gL:=[(oD,6),(nB,9),(nf,5),(nA,9),(oF,7),(uH,6),(ks,6),(m0,6),(im,6),(22900899861,5),(uF,6),(688033833,6),(n0,6),(lx,6),(nn,6),(22548664341,5),(iT,9)]
abbrev gM:=inpA 2638
abbrev gN:=[(lU,6),(kJ,6),(oD,6),(nd,6),(238551054,6),(11995709451,6),(mX,6),(11814043659,6),(oI,6)]
abbrev gO:=[(903303221,9),(gX,9),(mb,9),(lf,9),(la,9),(pb,12),(gY,12),(uM,10),(55629840435,10),(n2,10),(25082032151,10),(58902405174,11),(gW,11),(gV,11),(ms,6),(15032443776,6),(lU,6),(357827904,5),(oK,6),(uI,5),(kI,6),(oN,5),(67612438462,12),(j6,9),(32715573150,9),(ju,9),(53700403250,8),(mJ,7),(10918464,4),(52626395136,4),(md,9),(gT,10),(hW,9),(o8,9),(lC,9)]
abbrev ga:=[(k9,11)]
abbrev gb:=[(rG,6),(o9,7),(46182170667,8),(44034165353,7)]
abbrev gc:=[(o9,7),(o5,7),(ly,7),(28991141568,7)]
abbrev ge:=[(lC,9),(ix,6),(46182173419,9),(61218463353,10),(pa,10),(lg,9)]
abbrev gf:=[(26850100825,9)]
abbrev gg:=inpA 2794
abbrev gh:=[(l5,9),(28991141568,7),(rG,6),(im,7),(jR,7),(46182170667,8),(nK,9),(l3,7)]
abbrev gi:=[(45108338730,9),(nK,10)]
abbrev gj:=[(62292230202,9),(hW,10)]
abbrev gk:=[(lC,10),(l5,10)]
abbrev gl:=inpA 1771
abbrev gm:=inpA 873
abbrev gn:=[(j6,9),(hW,9),(la,9),(62277267130,9),(jg,8),(nl,8),(11184810,8),(53700403250,8),(o2,7),(10918505,7),(kp,6),(m7,6),(kZ,6),(nc,6),(ly,6),(45108169344,6),(79059,6)]
abbrev gp:=[(n2,10),(iT,10),(25082032151,10),(la,9),(o8,9),(i0,10),(58902405174,11),(pb,12),(nt,9),(ny,8),(mi,10)]
abbrev gq:=[(uL,12)]
abbrev gr:=[(np,8)]
abbrev gt:=[(m7,6),(mg,6),(47256354860,7),(40812306432,7)]
abbrev gu:=inpA 2857
abbrev gv:=[(iI,6),(45097328682,6),(11182122,6),(3727374,5),(o4,5),(nd,6),(m7,6),(mg,6),(12247086,7),(47256354860,7),(np,7),(oQ,7)]
abbrev gw:=inpA 2989
abbrev gx:=[(kJ,6),(mr,6),(jR,6),(lU,6),(lV,7),(5453905920,5),(kn,5)]
abbrev gy:=[(lV,8)]
abbrev gz:=[(oD,6),(oG,7),(jR,7),(mm,5)]
abbrev h7:=[iD]
abbrev h9:=[kd,iJ,hE,hB,iE,hI,g3]
abbrev hG:=[63,mw,h8,iD,hE,hB,hI]
abbrev hH:=[63,kd,iD,iJ,hE,hC,iE,hI,g3]
abbrev hJ:=[hE,hB,iE,hI,g3]
abbrev hO:=[kd,h8,iJ,hE,hB,iE,hI,g3]
abbrev hQ:=[iD,hE,hC,iE,g3]
abbrev hU:=[63,kd,iD,iJ,hE,g3]
abbrev hX:=[hE,hB,iE]
abbrev hZ:=[iD,iJ]
abbrev hk:=[63,kd,iD,iJ,hE,hC,g3]
abbrev i1:=[hB,hI,g3]
abbrev i3:=[hE,iE,g3]
abbrev i4:=[iD,hE,g3]
abbrev i9:=[63,mw,kd,h8,iJ,g3]
abbrev iB:=[63,iD,iJ]
abbrev iF:=[63,mw,kd,hB,hC,hI,g3]
abbrev iG:=[63,mw,h8,iJ,g3]
abbrev iM:=[mw,kd,hB,hC,hI,g3]
abbrev iN:=[63,mw,kd,h8,iD,iJ,hE,hB,hC,iE,hI,g3]
abbrev iO:=[hE,hB,hC,hI,g3]
abbrev iP:=[63,iD,iJ,g3]
abbrev iQ:=[hE]
abbrev iU:=[63,mw,h8,iD,iJ,hE,hB,hC,iE,hI,g3]
abbrev iV:=[63,mw,kd,iD,iJ,hE,hB,hC,iE,hI,g3]
abbrev iW:=[kd,hB,hC,hI,g3]
abbrev iX:=[63,mw,kd,h8,iD,iJ,hE,hC,iE,hI,g3]
abbrev iY:=[63,mw,kd,h8,iJ,hE,hB,hC,iE,hI,g3]
abbrev iZ:=[mw,kd,iD,g3]
abbrev ia:=[h8,iD,iJ,hE,hB,hC,iE]
abbrev ie:=[63,mw,h8,iD,hE,hB,hC,hI]
abbrev ii:=[g3]
abbrev ij:=[63,mw,kd,h8,hB,hC,hI,g3]
abbrev ik:=[iJ,hE,hB,iE,hI,g3]
abbrev ip:=[iD,hE,hC,iE,hI,g3]
abbrev ir:=[iD,g3]
abbrev it:=[hE,hB,iE,g3]
abbrev iu:=[iD,hE,hC,g3]
abbrev iv:=[63,kd,iD,iJ,g3]
abbrev iw:=[iD,iJ,hE,hB,hC,iE]
abbrev j0:=[mw,kd,h8,iJ]
abbrev j1:=[hE,hC,iE]
abbrev j9:=[63,mw,iJ,g3]
abbrev jT:=[63,h8,iD,iJ]
abbrev jU:=[63,mw,kd,h8,iD]
abbrev jV:=[hB,hC,hI]
abbrev jW:=[mw,kd,iD]
abbrev jX:=[hB,hC,g3]
abbrev ja:=[63,mw,kd,h8,iD,g3]
abbrev jl:=[hE,hC,iE,hI]
abbrev jp:=[hB,iE]
abbrev jv:=[kd,h8,iD]
abbrev jw:=[63,h8,iD,iJ,hE,hB,hC,iE]
abbrev jz:=[63,mw,kd,iD,g3]
abbrev kB:=[mw,iD,g3]
abbrev kC:=[kd,iJ]
abbrev kD:=[iD,hE,hB,hC,iE]
abbrev kE:=[63,mw,iD,hE,hB,hI]
abbrev kF:=[iE]
abbrev kG:=[63,mw,kd,iD]
abbrev kM:=[mw,iD,hE,hB,hI]
abbrev kR:=[mw,kd,iJ]
abbrev kS:=[iJ,g3]
abbrev kf:=[h8,hE,hC]
abbrev kg:=[h8,hC]
abbrev kl:=[mw,iJ,g3]
abbrev km:=[hI]
abbrev lE:=[hE,hC]
abbrev lI:=[mw,h8]
abbrev lh:=[hE,hI]
abbrev li:=[63,h8,iD]
abbrev lk:=[iD,hE,hB,hI]
abbrev ll:=[hC,hI]
abbrev lm:=[hC,g3]
abbrev ln:=[hB,g3]
abbrev lp:=[hE,g3]
abbrev lt:=[hB,hE]
abbrev lw:=[hB,hC]
abbrev mI:=[mw,kd,h8,iD]
abbrev mP:=[mw,iD]
abbrev mx:=[kd,iD]
abbrev my:=[hI,hE,hB]
abbrev n6:=[hC]
abbrev nC:=[63,iD]
abbrev nN:=[iJ,iD]
abbrev nO:=[iJ,hB]
abbrev ob:=[hB]
abbrev qh:=[mw]
abbrev qi:=[63,mw,h8]
abbrev qk:=[h8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jB:((((((((((checkNodeS jP 10737418246 4294967304 255 0 0 4 [])&&(chkTr (unpackSw 0xa006216401f0e112380e7d08d278d84f89168f64e75260d6d071138e3505144d62081ca) js jP ag bx))&&(bx.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x8d87d77938148968554463453013824043c37586566136977156d40440852d81d5193216294257) i8 js ac aO))&&((((aO.all (fun a=>ag.contains a))&&(chkTr (unpackSw 0x5864de54c5184925e405d0cb08601116329d1da25a21e18e2e041d35c3da3a031a4627db85e82479b65969e) kH i8 ak aw))&&(aw.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x5d945b2dc15d8da6995133932160978145814012848826d954d3d32530c184e4877884c8348) ml kH al aW)))&&((((aW.all (fun a=>ak.contains a))&&(chkTr (unpackSw 0x71c75b1041438a28e128a2c941044f5965d5) nT ml al bi))&&(bi.all (fun a=>al.contains a)))&&(checkNodeS iA 5243014 525584 lF 0 0 5 [])))&&((((chkTr (unpackSw jd) iI iA INP_ALL bP)&&(chkTr (unpackSw 0x52181b68f56285c6d05e08da2c874e4541424da7ce49f79960d5a389d711) 238551054 iI INP_ALL bh))&&(checkNodeS je 1048710 524544 255 0 0 4 []))&&(chkTr (unpackSw 0x5834e154948f5db1040620ca08901015c2a21e026022118e2da4203633e23a132045d8a27df8d971c6596d9) jQ je ad ax)))&&(((((((ax.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0x81b21b55785d2636cb3d10c55d78cb2dd7634511454d37d91df64734d0414977a318b61d31100588b29d) lq jQ ad a1))&&(a1.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x5968a228a41071c104) mm lq ad bz))&&((((bz.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x5038032033834c27c21c234258189329f40771910d48d78118d3015448442443c45c68c62c6446) 352321557 lq ad bz))&&(chkTr (unpackSw 0x5a04e356152249f5e41230600e20a101f1642a01e326122219f2e44233603e23a131f4648a086171a6db) kT i8 ag aw))&&(checkNodeS ix 4194435 787536 lF 0 0 5 [])))&&((((chkTr (unpackSw 0x5814c45425034855c629f1e22602211a32e44233603e23a131f46489f7e271965c) jR ix INP_ALL bL)&&(checkNodeS lG 4194305 263248 255 0 0 4 []))&&(checkNodeS ix 4194435 787536 lF 32 33 6 dX))&&(chkTr (unpackSw 0x4c554b5114a35dd0c808e02015a2a31e024720d19f2d94233603df39f32245c81f8db6d9699) 20406075411 ix aj aI)))&&((((aI.all (fun a=>ac.contains a))&&(chkTr (unpackSw ib) kn lG ac aV))&&(aV.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x5c54dd4a350b5518c17d980784d14211d05a0190880ce75a68c6d22c824f44e) 20406075392 kn aj a2))))&&(((((((a2.all (fun a=>ac.contains a))&&(checkNodeS jf 10743709699 18254397464 gR jZ 9312419 8 dY))&&(ar.all (fun a=>ag.contains a)))&&(ar.all (fun a=>aj.contains a)))&&((((chkTr (unpackSw 0x50b80920738a68c0884c57c81c134464659d88c29941c71e10648c78732262455e86424c3de6d80c68cc45e) 23997186070 jf aB a3)&&(a3.all (fun a=>ar.contains a)))&&(checkNodeS iA 5243014 525584 lF mz 2145 6 dZ))&&(checkNodeS 6030807 5243015 787792 gR mz mz 7 d0)))&&((((chkTr (unpackSw 0x59d4da55c51949b5de0812a31e026221f1a12e441d35a3dc39b31945e699) 25081937943 6030807 al cu)&&(cu.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x49a30e00818279462055c0ca85c51b08981b5a040e10228889a7145d444e1482c28e075a4da7da) mV jR INP_ALL cv))&&(chkTr (unpackSw 0x1896156d66546937587177a130f003) kI mV INP_ALL cf)))&&((((chkTr (unpackSw 0x51882420c69239e08655886424c6de3d20c675264e60d711) ko kI INP_ALL bQ)&&(checkNodeS mJ 9453734 665856 il 32 32 6 d1))&&(chkTr (unpackSw 0x5854e354b5054915dd1040620ca08b01015c2a21e026022318e2da4223613e33a032045b7df8618d971c6596d9699) 32723435520 mJ INP_ALL cw))&&(checkNodeS jb 16793728 100675904 mW 0 0 7 []))))&&(((((((chkTr (unpackSw 0x3073ca51438808220e82069a40b44c) jb jb au aQ)&&(aQ.all (fun a=>aP.contains a)))&&(chkTr (unpackSw mK) jb jb aq bR))&&(bR.all (fun a=>au.contains a)))&&((((chkTr (unpackSw 0x3953544583133d6417) j2 jb aq a4)&&(a4.all (fun a=>aq.contains a)))&&(checkNodeS uA 17825927 101450048 gR 32 32 8 d2))&&(chkTr (unpackSw 0x5814d354751949f5cd1040470ca09c02215029c1d924921b1a12cf41b3623dc39d32345b89c7dc85d81e7a48db71e65b6d9) m4 uA aB cx)))&&((((cx.all (fun a=>aq.contains a))&&(chkTr (unpackSw 0x4d355351311d0590da09c01b15e29d1db25921a19c2de41d35c3db39931a45e89d7da85c81b7998de6596d9699) 153354249 je ac ax))&&(chkTr (unpackSw iC) 10740039690 je ac ax))&&(chkTr (unpackSw 0x51680a2106843a209c55484824e6c23e00da5d38c72cd74145f15964278d18d88b291705) jS iI INP_ALL bh)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma ql:X jP af 4:=O (G (G (G jB))) J (by decide +kernel)
lemma nP:X js ag 4:=U _ (H (G (G jB))) (Z (F (G (G jB))) ql)
lemma mF:X i8 ac 4:=U _ (I (G (G jB))) (Z (G (H (G jB))) nP)
lemma nQ:X kH ak 4:=U _ (H (H (G jB))) (Z (F (H (G jB))) mF)
lemma pI:X ml al 4:=U _ (I (H (G jB))) (Z (G (F (G jB))) nQ)
lemma rU:X nT al 4:=U _ (H (F (G jB))) (Z (F (F (G jB))) pI)
lemma pg:X iA INP_ALL 5:=O (I (F (G jB))) J (by decide +kernel)
lemma nL:X iI INP_ALL 5:=U _ (G (I (G jB))) (Y 1419 pg)
lemma qo:X 238551054 INP_ALL 5:=U _ (H (I (G jB))) (Y 2853 nL)
lemma mU:X je ac 4:=O (F (I (G jB))) J (by decide +kernel)
lemma oc:X jQ ad 4:=U _ (I (I (G jB))) (Z (G (G (H jB))) mU)
lemma od:X lq ad 4:=U _ (H (G (H jB))) (Z (F (G (H jB))) oc)
lemma pR:X mm ad 4:=U _ (I (G (H jB))) (Z (G (H (H jB))) od)
lemma pS:X 352321557 ad 4:=U _ (H (H (H jB))) (Z (G (H (H jB))) od)
lemma rJ:X kT ag 4:=U _ (F (H (H jB))) (Z (F (H (G jB))) mF)
lemma n4:X ix INP_ALL 5:=O (I (H (H jB))) J (by decide +kernel)
lemma oe:X jR INP_ALL 5:=U _ (G (F (H jB))) (Y 1227 n4)
lemma nR:X lG ac 4:=O (H (F (H jB))) J (by decide +kernel)
lemma nE:X ix ac 6:=O (F (F (H jB))) (E nR J) (by decide +kernel)
lemma rK:X 20406075411 aj 6:=U _ (I (F (H jB))) (Z (G (I (H jB))) nE)
lemma oj:X kn ac 4:=U _ (H (I (H jB))) (Z (F (I (H jB))) nR)
lemma rL:X 20406075392 aj 4:=U _ (I (I (H jB))) (Z (G (G (F jB))) oj)
lemma ol:X jf ar 8:=O (H (G (F jB))) (E (Z (F (G (F jB))) rJ) (E (Y 3039 oe) (E (Z (I (G (F jB))) rK) (E (Z (I (G (F jB))) rL) J)))) (by decide +kernel)
lemma uU:X 23997186070 aB 8:=U _ (G (H (F jB))) (Z (H (H (F jB))) ol)
lemma mG:X iA ac 6:=O (F (H (F jB))) (E mU (E mF J)) (by decide +kernel)
lemma uQ:X 6030807 ac 7:=O (I (H (F jB))) (E nE (E mG J)) (by decide +kernel)
lemma uV:X 25081937943 al 7:=U _ (G (F (F jB))) (Z (H (F (F jB))) uQ)
lemma pJ:X mV INP_ALL 5:=U _ (F (F (F jB))) (Y 1641 oe)
lemma om:X kI INP_ALL 5:=U _ (I (F (F jB))) (Y 730 pJ)
lemma pK:X ko INP_ALL 5:=U _ (G (I (F jB))) (Y 922 om)
lemma ph:X mJ INP_ALL 6:=O (H (I (F jB))) (E pK J) (by decide +kernel)
lemma uW:X 32723435520 INP_ALL 6:=U _ (F (I (F jB))) (Y 2447 ph)
lemma pL:X jb aP 7:=O (I (I (F jB))) J (by decide +kernel)
lemma pM:X jb au 7:=U _ (G (G (I jB))) (Z (H (G (I jB))) pL)
lemma pN:X jb aq 7:=U _ (F (G (I jB))) (Z (I (G (I jB))) pM)
lemma rM:X j2 aq 7:=U _ (G (H (I jB))) (Z (H (H (I jB))) pN)
lemma rN:X uA aq 8:=O (F (H (I jB))) (E rM J) (by decide +kernel)
lemma uX:X m4 aB 8:=U _ (I (H (I jB))) (Z (G (F (I jB))) rN)
lemma uR:X 153354249 ac 4:=U _ (H (F (I jB))) (Z (G (G (H jB))) mU)
lemma qm:X 10740039690 ac 4:=U _ (F (F (I jB))) (Z (G (G (H jB))) mU)
lemma pO:X jS INP_ALL 5:=U _ (I (F (I jB))) (Y 2853 nL)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jC:((((((((((chkTr (unpackSw 0x1932541d62152d82976016c26446837467058603013c43423834464050c2) 11814043659 jS INP_ALL bS)&&(chkTr (unpackSw 0x51f81320768d3990815626d05e08d42c874e45a1424d37df1c765934d0415a3711) mX iI INP_ALL bh))&&(checkNodeS lJ 10890510339 1108082696 il jZ 8788130 7 d3))&&(chkTr (unpackSw 0x5954e154350949b5cf10306208a01c1502891e319d2d140f36431e8a179a71b) 16357785615 lJ ad bA))&&((((bA.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0x50880a68c38708b5606e43df0e35d48e02c87544531574da35905d49901159d) kU jQ ae a1))&&(chkTr (unpackSw 0x5d558f4c34a151b5498db8927c679b81e84c14310e00309a0c874f71164e6126916cb2cf28d1ce19121225141030f) kV kn ad a2))&&(chkTr (unpackSw 0x51680a22269039c08455884c2646d23de0c68cc7527c864e78760d88b711) 234881920 kV ao bj)))&&((((bj.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x50880a68c38708b5606e43df0e35da45915d353057011) kW jQ ae a1))&&(checkNodeS m5 2151677954 17180393488 511 0 0 4 []))&&(chkTr (unpackSw 0x5d35814cd49f5195478c18857d178581d84b14710405000b09c0ca74a70765260b68a6cc2cd2901ce19121224e45040d34f) nH m5 ai bk)))&&((((bk.all (fun a=>ac.contains a))&&(chkTr (unpackSw 0x830a48960b78c3444c36457c608420a3905106918123d66d785841789e458) uB nH ae a5))&&(a5.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x5814c45425034855c610d0500ce08f01115229f1e22602211a32e440d35071965c) im ix af aI)))&&(((((((chkTr (unpackSw 0x804708b0ca10914c3143533973d641545862065f6a36e2721764) kI im ae a6)&&(a6.all (fun a=>af.contains a)))&&(checkNodeS kX 10874781824 4396155648 gR mn 562968803 8 d4))&&(aX.all (fun a=>ae.contains a)))&&((((aX.all (fun a=>ao.contains a))&&(chkTr (unpackSw 0x52281f21f3a06a30a44c47c11e43426450465968932a240471611848a78732462200c55c3d80de446) 31625052189 kX aB bT))&&(bT.all (fun a=>aX.contains a)))&&(chkTr (unpackSw 0x2496136d565469675871748d54f4ce5105d259178d84f7ce8108d28910c3) nG uB ae cy)))&&((((cy.all (fun a=>ae.contains a))&&(chkTr (unpackSw 0x21b1c325b28f1952e139c3443db41b31646209a0da11a01416051d4da55c59b49b5e36996dd75f81f85f89f) uC nG ad bU))&&(bU.all (fun a=>ae.contains a)))&&(checkNodeS g5 lK lL h6 jn 0x268a38a48e29a6966 11 d5)))&&((((aB.all (fun a=>al.contains a))&&(aB.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x604608618c1cc20c3123523924984d851861e65e69e7a47e4824) kp im af a6))&&(chkTr (unpackSw 0xa10620e316002411f39b35c3dd45a31e41981b7dd8598dc79a89e65e6de75961d1ca24b2cb18b4d65575d7497) i2 kp ag cz))))&&(((((((cz.all (fun a=>af.contains a))&&(chkTr (unpackSw mL) 23991508992 i2 ag bB))&&(bB.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x51782320b69d39108555786324b6dd3d10c55d38df2c775944d1414977a318b61d311005) 20401172480 kV aj bj))&&((((checkNodeS ic mA lM il mB 137441 8 d6)&&(chkTr (unpackSw 0x8139935a3dc45e31b41d8077c884a8cc78988b513) nI jb aF a4))&&(checkNodeS ic mA lM il 32 32 8 cA))&&(chkTr (unpackSw 0x8097c884a8cc78788b) nI jb aR a4)))&&((((checkNodeS m6 2415919106 17213423632 511 0 0 4 [])&&(chkTr (unpackSw 0x72076461f6e26a166312316401f0e20a106088e8d278d85080f7d12912d218d25020f1ce40e594) 19629416448 m6 ag bk))&&(bk.all (fun a=>al.contains a)))&&(chkTr (unpackSw 0x5d759d4c54a350b5518dd89e7c679d80c85214511a01a0880ce7196876cd2cb28724f45140d) kY kn aj a2)))&&((((chkTr (unpackSw 0x72089a28840e10259461a7a018830e0024947618db2c944f1435d56606e2) nJ kY ah aY)&&(aY.all (fun a=>aj.contains a)))&&(chkTr (unpackSw 0x65f3614e20641e368d51009221149c01e19d0d82572c5) 3271569408 nJ ag bV))&&(bV.all (fun a=>ah.contains a)))))&&(((((((checkNodeS i2 2432761856 18287177728 lF mz 2210 7 d7)&&(aG.all (fun a=>ag.contains a)))&&(checkNodeS ic mA lM il 32 32 8 d8))&&(checkNodeS ic mA lM il mz 2145 8 d9))&&((((ag.all (fun a=>a==hB||aG.contains a))&&(g2.all (fun r=>[hB,hE,hC,hI].contains r)))&&(ag.all (fun a=>a==hC||aR.contains a)))&&(g8.all (fun r=>[hC,hE,hI].contains r))))&&((((ag.all (fun a=>a==hE||aF.contains a))&&(ag.all (fun a=>a==hI||ar.contains a)))&&(chkTr (unpackSw 0x8c97c878c80788b84a45b35a31e39941d3dc7556546186937176d614704800908c10b0ca2d81d4193215297256) uD ic ae bW))&&(bW.all (fun a=>ag.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma rO:X 11814043659 INP_ALL 5:=U _ (G (G (G jC))) (Y 754 pO)
lemma rP:X mX INP_ALL 5:=U _ (H (G (G jC))) (Y 2853 nL)
lemma pP:X lJ ac 7:=O (F (G (G jC))) (E uR (E qm (E (Y 4087 rO) (E (Y 4087 rP) J)))) (by decide +kernel)
lemma rV:X 16357785615 ad 7:=U _ (I (G (G jC))) (Z (G (H (G jC))) pP)
lemma qn:X kU ae 4:=U _ (H (H (G jC))) (Z (F (G (H jB))) oc)
lemma pQ:X kV ad 4:=U _ (F (H (G jC))) (Z (G (G (F jB))) oj)
lemma rR:X 234881920 ao 4:=U _ (I (H (G jC))) (Z (G (F (G jC))) pQ)
lemma uS:X kW ae 4:=U _ (H (F (G jC))) (Z (F (G (H jB))) oc)
lemma rQ:X m5 ac 4:=O (F (F (G jC))) J (by decide +kernel)
lemma pj:X nH ai 4:=U _ (I (F (G jC))) (Z (G (I (G jC))) rQ)
lemma rS:X uB ae 4:=U _ (H (I (G jC))) (Z (F (I (G jC))) pj)
lemma on:X im af 6:=U _ (I (I (G jC))) (Z (G (I (H jB))) nE)
lemma uT:X kI ae 6:=U _ (G (G (H jC))) (Z (H (G (H jC))) on)
lemma rT:X kX aX 8:=O (F (G (H jC))) (E (Z (I (G (H jC))) qn) (E (Z (G (H (H jC))) rR) (E (Z (I (G (H jC))) uS) (E (Z (I (G (H jC))) rS) (E (Z (I (G (H jC))) uT) J))))) (by decide +kernel)
lemma rW:X 31625052189 aB 8:=U _ (H (H (H jC))) (Z (F (H (H jC))) rT)
lemma pk:X nG ae 4:=U _ (I (H (H jC))) (Z (G (F (H jC))) rS)
lemma qp:X uC ad 4:=U _ (H (F (H jC))) (Z (F (F (H jC))) pk)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xl:T g5 aB 11 []:=N (I (F (H jC))) (E (Z (G (I (H jC))) rU) (E (Y 3823 qo) (E (Z (H (I (H jC))) pR) (E (Z (H (I (H jC))) pS) (E uU (E (Z (G (I (H jC))) uV) (E (Y 3823 uW) (E uX (E (Z (H (I (H jC))) rV) (E rW (E (Z (H (I (H jC))) qp) J))))))))))) (by decide +kernel)
lemma rX:X kp af 6:=U _ (F (I (H jC))) (Z (H (G (H jC))) on)
lemma pl:X i2 ag 6:=U _ (I (I (H jC))) (Z (G (G (F jC))) rX)
lemma rY:X 23991508992 ag 6:=U _ (H (G (F jC))) (Z (F (G (F jC))) pl)
lemma rZ:X 20401172480 aj 4:=U _ (I (G (F jC))) (Z (G (F (G jC))) pQ)
lemma u9:T ic ar 8 []:=N (G (H (F jC))) (E (Z (F (G (F jB))) rY) (E (Z (I (G (F jB))) rZ) (E (Z (F (G (F jB))) pl) J))) (by decide +kernel)
lemma uY:X nI aF 7:=U _ (H (H (F jC))) (Z (H (H (I jB))) pN)
lemma u7:T ic aF 8 km:=N (F (H (F jC))) (E uY J) (by decide +kernel)
lemma uZ:X nI aR 7:=U _ (I (H (F jC))) (Z (H (H (I jB))) pN)
lemma u5:T ic aR 8 lh:=N (F (H (F jC))) (E uZ J) (by decide +kernel)
lemma r3:X m6 al 4:=O (G (F (F jC))) J (by decide +kernel)
lemma u0:X 19629416448 ag 4:=U _ (H (F (F jC))) (Z (F (F (F jC))) r3)
lemma pT:X kY aj 4:=U _ (I (F (F jC))) (Z (G (G (F jB))) oj)
lemma qq:X nJ ah 4:=U _ (G (I (F jC))) (Z (H (I (F jC))) pT)
lemma u2:X 3271569408 ag 4:=U _ (F (I (F jC))) (Z (I (I (F jC))) qq)
lemma r4:X i2 aG 7:=O (G (G (I jC))) (E (Z (H (G (I jC))) u0) (E (Z (H (G (I jC))) u2) J)) (by decide +kernel)
lemma u3:T ic aG 8 g8:=N (F (G (I jC))) (E r4 J) (by decide +kernel)
lemma u4:T ic ag 8 g2:=N (I (G (I jC))) (E pl (E rY J)) (by decide +kernel)
lemma u6:T ic ag 8 g8:=B hB (G (H (I jC))) u3 (rootFree_reqMono (H (H (I jC))) u4)
lemma u8:T ic ag 8 lh:=B hC (F (H (I jC))) u5 (rootFree_reqMono (I (H (I jC))) u6)
lemma va:T ic ag 8 km:=B hE (G (F (I jC))) u7 u8
lemma vb:T ic ag 8 []:=B hI (H (F (I jC))) u9 va
lemma r5:X ic ag 8:=subRefuteFrom_of_rootFree vb
lemma qr:X uD ae 8:=U _ (F (F (I jC))) (Z (I (F (I jC))) r5)
abbrev qs:List St:=(Rt gU i5 ea aq gZ jx 2304863787105 10).flatMap (kidsL gU gZ jx 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vf:(Rt gU i5 ea aq gZ jx 2304863787105 10).all (fun s=>!isGoalW i5 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ve:(qs.take 15).all (Fn gU i5 i6 gZ jx 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vd:(qs.drop 15).all (Fn gU i5 i6 gZ jx 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jA:((((((((((chkTr (unpackSw lN) j3 uD ae cB)&&(cB.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x5884cb54a50948c5c710b0480ca08900714c28e1d125020f1922cd8a07a471a61e) rB lG ae aV))&&(chkTr (unpackSw 0x18c31200651b4da55c59d49e5d97a4) oA rB ae bX))&&((((bX.all (fun a=>ae.contains a))&&(chkTr (unpackSw 0x3d63543134583954178567d47938d88158970d6054013158095117) kN oA ae a4))&&(a4.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x2531d921f2cd2816d46a074e70249f5554e05215cf5838618d08843cf4060c3) kh kN ai a7)))&&((((a7.all (fun a=>ae.contains a))&&(chkTr (unpackSw 0x318930f49b6157a14da55c59d5de) rC kh ad aQ))&&(aQ.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x7615d545b2cf1438c96893a172259641c29010488a6ca3e261f31f19f6603601e0) kq kH ad aW)))&&((((chkTr (unpackSw 0x5038095428482606da3ce0d45d48e02c875a44e1424c27c848178758588b) je kq ad a8)&&(a8.all (fun a=>ad.contains a)))&&(chkTr (unpackSw ka) nU ix INP_ALL bL))&&(checkNodeS lr 290455557 67372368 gR 0 0 7 [])))&&(((((((chkTr (unpackSw 0x59511b05a0dc09d01915e28940f8a1) lr lr aq cC)&&(cC.all (fun a=>aH.contains a)))&&(chkTr (unpackSw 0x58854250e49a5e010b0480cb09101d16328a21019c2e241c35a3dd38d31945f89d7da85c81979b8d971c61e) mo jf aq a3))&&(checkNodeS gU i5 i6 gZ jx 2304863787105 10 ea))&&((((aq.all (fun a=>ae.contains a))&&(aq.all (fun a=>ad.contains a)))&&(chkTr (unpackSw kr) lO gU aR cD))&&(cD.all (fun a=>aq.contains a))))&&((((checkNodeS g5 lK lL h6 32 32 11 eb)&&(chkTr (unpackSw lP) uE uC ak bY))&&(bY.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x59c4dd55a51949b5de10404408128a1ca20741a35c3dd39b31945e89d7da85c81979b8de71c65c) 201327372 lG al aV)))&&((((checkNodeS mY 134217862 100664072 lF mz 2210 7 ec)&&(a9.all (fun a=>ao.contains a)))&&(a9.all (fun a=>al.contains a)))&&(chkTr (unpackSw 0x51780b22339168509d4d67ca1e235064405c4967a218a31061c00455884c2643d26c60de) lQ mY aL ax))))&&(((((((ax.all (fun a=>a9.contains a))&&(checkNodeS kJ 154140677 67371016 mW 0 0 7 []))&&(chkTr (unpackSw 0x65535b7cf4c30611c968339580350361631c79048402218a6d83de8525460e424c7644468d85c6717417897585) m7 kJ aL bC))&&(bC.all (fun a=>aC.contains a)))&&((((chkTr (unpackSw 0x19a25c1d921b2de29d4947a030e002) kN kN al a7)&&(chkTr (unpackSw 0x59c4da55d51949b5de10408128a20741d35a3dc39b31945e89c7da85d81979b8de) 184550091 iA al ay))&&(ay.all (fun a=>ac.contains a)))&&(checkNodeS mX 153092099 34340872 lF 0 0 6 [])))&&((((checkNodeS nV 153092227 34341448 gR mB 137315 8 ed)&&(az.all (fun a=>al.contains a)))&&(chkTr (unpackSw 0x5a24e35605214a45df1200620e30a101f16429c1dd25a21b19e2d941a35c3dd39b31945e89d7da85c81b79e8d9) 54539059250 nV aL bZ))&&(bZ.all (fun a=>az.contains a))))&&((((checkNodeS m8 11154751522 52110557208 gQ jZ 8792229 10 ee)&&(aL.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x51349808100620718c38d31281f7a469961e) lR m8 aD cE))&&(cE.all (fun a=>aL.contains a)))))&&(((((((checkNodeS g5 lK lL h6 32 32 11 ef)&&(chkTr (unpackSw 0x5964d351810404108628a1c720c41034d3928a27df82471c65969e) 10747945 i8 ac aw))&&(chkTr (unpackSw 0x64268439082251609c20a6016c63d28645580de24c746705) 698613801 kJ aA bC))&&(chkTr (unpackSw 0x64268539182351709d20b6016c63d28645580de24c75d4518e35d71452cb) 834928689 kJ aA bC))&&((((chkTr (unpackSw 0x5a34df5625204a45e10410810061c720718c34d38d31289d7d985c81a79e8db65b69e61e) kZ mX aA cF)&&(cF.all (fun a=>az.contains a)))&&(chkTr (unpackSw lS) 681574440 kH ak aW))&&(chkTr (unpackSw 0x7644642e46a13a122172259641c29010488a6ca3e261f31f19f6603601e0) m9 kH ak aW)))&&((((checkNodeS k0 9007267872 52076478488 il mB 145635 8 eg)&&(aA.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x51681321669439709855c8592546da3dd0de5d98df2d376046315f7c71da34b05349d78d19760b311023405) 698613760 kq ac a8))&&(checkNodeS k3 9024045089 53150482456 gQ hY 0x9658638a2965 10 eh)))&&((((aA.all (fun a=>ac.contains a))&&true)&&true)&&true)))=true:=by decide +kernel
lemma qt:X j3 ae 8:=U _ (G (G (G jA))) (Z (H (G (G jA))) qr)
lemma r6:X rB ae 4:=U _ (F (G (G jA))) (Z (F (I (H jB))) nR)
lemma r7:X oA ae 4:=U _ (I (G (G jA))) (Z (G (H (G jA))) r6)
lemma oo:X kN ae 4:=U _ (H (H (G jA))) (Z (F (H (G jA))) r7)
lemma oq:X kh ai 4:=U _ (I (H (G jA))) (Z (G (F (G jA))) oo)
lemma r8:X rC ad 4:=U _ (H (F (G jA))) (Z (F (F (G jA))) oq)
lemma n5:X kq ad 4:=U _ (I (F (G jA))) (Z (G (F (G jB))) nQ)
lemma qu:X je ad 4:=U _ (G (I (G jA))) (Z (H (I (G jA))) n5)
lemma r9:X nU INP_ALL 5:=U _ (F (I (G jA))) (Y 1227 n4)
lemma vc:X lr aH 7:=O (I (I (G jA))) J (by decide +kernel)
lemma vg:X lr aq 7:=U _ (G (G (H jA))) (Z (H (G (H jA))) vc)
lemma sc:X mo aq 8:=U _ (F (G (H jA))) (Z (H (H (F jB))) ol)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sd:X gU aq 10:=O (I (G (H jA))) (E (Z (G (H (H jA))) qt) (E rN (E (Z (H (H (H jA))) r8) (E (Z (H (H (H jA))) qu) (E (Y 3837 r9) (E vg (E sc J))))))) (expandR gU i5 i6 gZ jx 7 (Rt gU i5 ea aq gZ jx 2304863787105 10) vf (all_first qs (Fn gU i5 i6 gZ jx 9) 15 ve vd))
lemma se:X lO aR 10:=U _ (F (H (H jA))) (Z (I (H (H jA))) sd)
lemma xj:T g5 aR 11 h7:=N (G (F (H jA))) (E se J) (by decide +kernel)
lemma si:X uE ak 4:=U _ (H (F (H jA))) (Z (F (F (H jA))) qp)
lemma vh:X 201327372 al 4:=U _ (I (F (H jA))) (Z (F (I (H jB))) nR)
lemma qv:X mY a9 7:=O (G (I (H jA))) (E (Z (H (I (H jA))) rR) (E (Z (F (I (H jA))) vh) J)) (by decide +kernel)
lemma vj:X lQ aL 7:=U _ (I (I (H jA))) (Z (G (G (F jA))) qv)
lemma pU:X kJ aC 7:=O (H (G (F jA))) J (by decide +kernel)
lemma vk:X m7 aL 7:=U _ (F (G (F jA))) (Z (I (G (F jA))) pU)
lemma vi:X kN al 4:=U _ (G (H (F jA))) (Z (G (F (G jA))) oo)
lemma sf:X 184550091 al 6:=U _ (H (H (F jA))) (Z (F (H (F jA))) mG)
lemma sg:X mX az 6:=O (I (H (F jA))) J (by decide +kernel)
lemma sh:X nV az 8:=O (G (F (F jA))) (E (Z (H (F (F jA))) vi) (E (Z (H (F (F jA))) sf) (E sg J))) (by decide +kernel)
lemma vl:X 54539059250 aL 8:=U _ (F (F (F jA))) (Z (I (F (F jA))) sh)
lemma sj:X m8 aL 10:=O (G (I (F jA))) (E (Z (H (I (F jA))) si) (E vj (E vk (E vl J)))) (by decide +kernel)
lemma sk:X lR aD 10:=U _ (F (I (F jA))) (Z (I (I (F jA))) sj)
lemma xh:T g5 aD 11 hZ:=N (G (G (I jA))) (E sk J) (by decide +kernel)
lemma qw:X 10747945 ac 4:=U _ (H (G (I jA))) (Z (F (H (G jB))) mF)
lemma vn:X 698613801 aA 7:=U _ (F (G (I jA))) (Z (I (G (F jA))) pU)
lemma vo:X 834928689 aA 7:=U _ (I (G (I jA))) (Z (I (G (F jA))) pU)
lemma sn:X kZ aA 6:=U _ (G (H (I jA))) (Z (H (H (I jA))) sg)
lemma sl:X 681574440 ak 4:=U _ (F (H (I jA))) (Z (G (F (G jB))) nQ)
lemma vm:X m9 ak 4:=U _ (I (H (I jA))) (Z (G (F (G jB))) nQ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vp:X k0 aA 8:=O (G (F (I jA))) (E (Z (H (F (I jA))) sl) (E (Z (H (F (I jA))) vm) (E (Z (H (F (I jA))) nQ) J))) (by decide +kernel)
lemma vq:X 698613760 ac 4:=U _ (F (F (I jA))) (Z (H (I (G jA))) n5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma so:X k3 aA 10:=O (I (F (I jA))) (E (Z (G (I (I jA))) qw) (E (Z (H (F (I jA))) nQ) (E vn (E vo (E sn (E vp (E (Z (G (I (I jA))) vq) (E (Z (H (F (I jA))) sl) J)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jD:((((((((((chkTr (unpackSw lT) gX k3 ap cG)&&(cG.all (fun a=>aA.contains a)))&&(checkNodeS g5 lK lL h6 32 32 11 ei))&&(checkNodeS gX i7 iR gQ 32 32 9 ej))&&((((chkTr (unpackSw 0x50381b21b54185925f6c73cd0d35d38c72d975f44d1414c17df1c765934d05379919958589d29d) oB kq ad a8)&&(chkTr (unpackSw 0x8e17c378f81b88985544934531139d40b3d775b64660970c6d81430051080d418b2535d5497) 340787220 js ad aO))&&(chkTr (unpackSw 0x81b21b85c25c8de2de7da1da79919989d29d) nW kq ad a8))&&(chkTr (unpackSw 0x50381b2033835418592536df3c70cd5c68de2c64464cd7df1c165935304748779918d30158589d285405) nT jQ ad a1)))&&((((chkTr (unpackSw 0x804708a0c910c14b3143533963d541845749a4d951c55b59e5dd62065f6a26e1724763) ko im ae a6)&&(chkTr (unpackSw 0x21b1c325b28f1952e139d3453dd31746309a0da01416051c4da55b59d49b5e269975f81f85f) ks ko ad bl))&&(bl.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x5814c45455034825c61020c129f1e22632211a02e44203633df3a13224648a27df85f71965c6d9) lU iA af ay)))&&((((chkTr (unpackSw 0x7017456036c66846421131570150d80960548968d57988538177d42982d61972552131d44174583133d63953545935d3495555) rD ml af bi)&&(checkNodeS gX i7 iR gQ jx 2510988396836 9 ek))&&(aD.all (fun a=>ad.contains a)))&&(aD.all (fun a=>af.contains a))))&&(((((((chkTr (unpackSw 0x8df44d7536546186957176d61580540130951170d62d31d4198215297256) nc i2 ag bB)&&(chkTr (unpackSw 0x8df7a14533543153984173d67556546186937176d61580540130951170d62d31d41952182972565d5495) 45108166656 js ag aO))&&(chkTr (unpackSw oC) 27917393920 js ag aO))&&(checkNodeS j4 10752196608 51540271104 il mB 141472 7 el))&&((((chkTr (unpackSw jm) lV j4 ad b2)&&(b2.all (fun a=>ag.contains a)))&&(chkTr (unpackSw 0x4d35530410c11c724734d3cd7df85f6596d9) rD i8 ac aw))&&(checkNodeS gX i7 iR gQ hY 0x921924924924 9 em)))&&((((ap.all (fun a=>ad.contains a))&&(ap.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x8114139935a3dc45b31e41d81f8df69e7592072c75135d3) oD iI INP_ALL bh))&&(checkNodeS nd 10740563974 4295491592 mW 0 0 5 [])))&&((((chkTr (unpackSw 0x5824c55435014845c611a05d0db09901c15e29a1dd25c21b1992de41d35a3db39931c45e89a7dd85981c79b8de) uF nd INP_ALL cH)&&(checkNodeS mZ 151044096 67113792 lF 0 0 4 []))&&(chkTr (unpackSw mM) nf mZ INP_ALL cg))&&(chkTr (unpackSw 0x8e07e17a182345a35b31e39d4193dc7426436066857016c41450410030852c81c918920b5d44d5495517) oE nf INP_ALL cI))))&&(((((((chkTr (unpackSw 0x75b8e12c944f1435d565b7e11c934f0434d5) 22900899861 oE INP_ALL en)&&(chkTr (unpackSw 0x8233917466426016857036c420b517) 22548664341 nf INP_ALL cI))&&(checkNodeS oF 285294597 22615691280 gR jZ 8788064 6 eo))&&(chkTr (unpackSw 0x4174583133d6395354) oG oF INP_ALL ep))&&((((chkTr (unpackSw 0x5864de4a450c5528c68857dd78580b85115210405c01108a0d071c61c6886ce2d22911ce19021024d40d390) lW kn ak a2)&&(chkTr (unpackSw lN) 30064771100 lW ad bD))&&(bD.all (fun a=>ak.contains a)))&&(checkNodeS gX i7 iR gQ hY 0x8a49249228e4 9 er)))&&((((ad.all (fun a=>a==h8||ap.contains a))&&(li.all (fun r=>[h8,63,iD].contains r)))&&(ad.all (fun a=>a==63||aD.contains a)))&&(ad.all (fun a=>a==iD||aB.contains a))))&&((((chkTr (unpackSw 0x48d19f55026250f2215912a35d22e44ce1e0) mC jb aE aQ)&&(checkNodeS gT kt kO gQ 32 33 9 b3))&&(chkTr (unpackSw mN) mC mC aU cJ))&&(cJ.all (fun a=>aE.contains a)))))&&(((((((chkTr (unpackSw 0x5955551210600e30a201f1642a21e026122319f2e44233603e23a131f4648a186171b6db) jQ i8 ac aw)&&(chkTr (unpackSw 0x5954d355511b0590dd09c01a15e29c1da25b21d1992de41d3593dc39b31a45e89b7da85d81c7998de71c6596db) mm i8 ac aw))&&(checkNodeS uG 153092096 34340864 511 0 0 3 []))&&(chkTr (unpackSw 0x65f3597cd4d30411c76a13a160d31f6e23e2764464723423) 11814043648 uG aC cK))&&((((cK.all (fun a=>aC.contains a))&&(checkNodeS m4 10891558912 5470158848 gR mB 149731 8 es))&&(aC.all (fun a=>ac.contains a)))&&(checkNodeS gT kt kO gQ 32 32 9 cL)))&&((((chkTr (unpackSw iS) 3670030 i8 ac aw)&&(chkTr (unpackSw 0x4d35530410c129d1d925a21b19c2de41d35c3d939b31a45e89d7da85c81b7998de6596d9) oB je ac ax))&&(chkTr (unpackSw ib) 6444023814 je ac ax))&&(chkTr (unpackSw 0x5964d310404128a1c741034d8a27df71c659) 3407885 i8 ac aw)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma sp:X gX ap 10:=U _ (G (G (G jD))) (Z (H (G (G jD))) so)
lemma xf:T g5 ap 11 iB:=N (F (G (G jD))) (E sp J) (by decide +kernel)
lemma vw:T gX aB 9 []:=N (I (G (G jD))) (E rW J) (by decide +kernel)
lemma pV:X oB ad 4:=U _ (G (H (G jD))) (Z (H (I (G jA))) n5)
lemma pm:X 340787220 ad 4:=U _ (H (H (G jD))) (Z (G (H (G jB))) nP)
lemma qx:X nW ad 4:=U _ (F (H (G jD))) (Z (H (I (G jA))) n5)
lemma sq:X nT ad 4:=U _ (I (H (G jD))) (Z (F (G (H jB))) oc)
lemma nS:X ko ae 6:=U _ (G (F (G jD))) (Z (H (G (H jC))) on)
lemma pn:X ks ad 6:=U _ (H (F (G jD))) (Z (F (F (G jD))) nS)
lemma sr:X lU af 6:=U _ (I (F (G jD))) (Z (F (H (F jA))) mG)
lemma ss:X rD af 4:=U _ (G (I (G jD))) (Z (F (F (G jB))) pI)
lemma vu:T gX aD 9 h7:=N (H (I (G jD))) (E (Z (F (I (G jD))) pV) (E (Z (F (I (G jD))) pm) (E (Z (F (I (G jD))) qx) (E (Z (F (I (G jD))) sq) (E (Z (F (I (G jD))) pn) (E (Z (I (I (G jD))) sr) (E (Z (I (I (G jD))) ss) J))))))) (by decide +kernel)
lemma pW:X nc ag 6:=U _ (G (G (H jD))) (Z (F (G (F jC))) pl)
lemma su:X 45108166656 ag 4:=U _ (H (G (H jD))) (Z (G (H (G jB))) nP)
lemma vr:X 27917393920 ag 4:=U _ (F (G (H jD))) (Z (G (H (G jB))) nP)
lemma qy:X j4 ag 7:=O (I (G (H jD))) (E pW (E su (E vr J))) (by decide +kernel)
lemma qz:X lV ad 7:=U _ (G (H (H jD))) (Z (H (H (H jD))) qy)
lemma pX:X rD ac 4:=U _ (F (H (H jD))) (Z (F (H (G jB))) mF)
lemma vs:T gX ap 9 nC:=N (I (H (H jD))) (E (Z (G (F (H jD))) od) (E (Z (G (F (H jD))) pV) (E (Z (G (F (H jD))) pm) (E (Z (G (F (H jD))) n5) (E (Z (G (F (H jD))) qx) (E (Z (G (F (H jD))) pR) (E (Z (G (F (H jD))) qz) (E (Z (H (F (H jD))) pX) J)))))))) (by decide +kernel)
lemma og:X oD INP_ALL 5:=U _ (F (F (H jD))) (Y 2853 nL)
lemma pY:X nd INP_ALL 5:=O (I (F (H jD))) J (by decide +kernel)
lemma qB:X uF INP_ALL 5:=U _ (G (I (H jD))) (Y 937 pY)
lemma qA:X mZ INP_ALL 4:=O (H (I (H jD))) J (by decide +kernel)
lemma po:X nf INP_ALL 4:=U _ (F (I (H jD))) (Y 854 qA)
lemma sv:X oE INP_ALL 4:=U _ (I (I (H jD))) (Y 1396 po)
lemma sw:X 22900899861 INP_ALL 4:=U _ (G (G (F jD))) (Y 3185 sv)
lemma sx:X 22548664341 INP_ALL 4:=U _ (H (G (F jD))) (Y 1396 po)
lemma sy:X oF INP_ALL 6:=O (F (G (F jD))) (E qB (E po (E sw (E sx J)))) (by decide +kernel)
lemma pZ:X oG INP_ALL 6:=U _ (I (G (F jD))) (Y 1397 sy)
lemma qC:X lW ak 4:=U _ (G (H (F jD))) (Z (G (G (F jB))) oj)
lemma sB:X 30064771100 ad 4:=U _ (H (H (F jD))) (Z (F (H (F jD))) qC)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vt:T gX ad 9 li:=N (I (H (F jD))) (E pS (E (Y 3839 og) (E (Y 3839 pZ) (E n5 (E sB (E qx (E pR (E pn J)))))))) (by decide +kernel)
lemma vv:T gX ad 9 nC:=B h8 (G (F (F jD))) vs (rootFree_reqMono (H (F (F jD))) vt)
lemma vx:T gX ad 9 h7:=B 63 (F (F (F jD))) vu vv
lemma vy:T gX ad 9 []:=B iD (I (F (F jD))) vw vx
lemma s7:X gX ad 9:=subRefuteFrom_of_rootFree vy
lemma qD:X mC aE 7:=U _ (G (I (F jD))) (Z (H (G (I jB))) pL)
lemma vF:T gT aE 9 []:=N (H (I (F jD))) (E qD J) (by decide +kernel)
lemma sC:X mC aU 7:=U _ (F (I (F jD))) (Z (I (I (F jD))) qD)
lemma vD:T gT aU 9 iQ:=N (H (I (F jD))) (E sC J) (by decide +kernel)
lemma pp:X jQ ac 4:=U _ (G (G (I jD))) (Z (F (H (G jB))) mF)
lemma p0:X mm ac 4:=U _ (H (G (I jD))) (Z (F (H (G jB))) mF)
lemma vz:X uG aC 3:=O (F (G (I jD))) J (by decide +kernel)
lemma vA:X 11814043648 aC 3:=U _ (I (G (I jD))) (Z (G (H (I jD))) vz)
lemma sD:X m4 aC 8:=O (H (H (I jD))) (E (Z (F (H (I jD))) pp) (E (Z (F (H (I jD))) p0) (E vA J))) (by decide +kernel)
lemma vB:T gT aC 9 g7:=N (I (H (I jD))) (E sD J) (by decide +kernel)
lemma qE:X 3670030 ac 4:=U _ (G (F (I jD))) (Z (F (H (G jB))) mF)
lemma sE:X oB ac 4:=U _ (H (F (I jD))) (Z (G (G (H jB))) mU)
lemma qF:X 6444023814 ac 4:=U _ (F (F (I jD))) (Z (G (G (H jB))) mU)
lemma qG:X 3407885 ac 4:=U _ (I (F (I jD))) (Z (F (H (G jB))) mF)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jE:((((((((((chkTr (unpackSw 0x5954d555511b05d0da09c01915e2a11e326022219f2e441c35b3dd39a31945e8a27e171a65c6db) 5453905920 lG ac aV)&&(checkNodeS gT kt kO gQ hY 0x864924924924 9 et))&&(ac.all (fun a=>a==iE||aC.contains a)))&&(hX.all (fun r=>[iE,hE,hB].contains r)))&&((((ac.all (fun a=>a==hB||aU.contains a))&&(g7.all (fun r=>lt.contains r)))&&(ac.all (fun a=>a==hE||aE.contains a)))&&(chkTr (unpackSw k4) gT gT ad bn)))&&((((bn.all (fun a=>ac.contains a))&&(checkNodeS gU i5 i6 gZ 32 32 9 b4))&&(chkTr (unpackSw 0x59c4da55d51949b5de10408128a20741d35a3dc39b31945e8a281f71c699) jc nV aM bZ))&&(chkTr (unpackSw 0x5d250f59155048d4ce) mo jc ap bo)))&&((((bo.all (fun a=>aM.contains a))&&(chkTr (unpackSw iC) kT i8 ac aw))&&(chkTr (unpackSw ib) 23628087318 iA ac ay))&&(chkTr (unpackSw iC) 27924103194 iA ac ay)))&&(((((((checkNodeS ku 10744758278 21475360792 il hY 0x8618e38e38e3 8 eu)&&(chkTr (unpackSw 0x5824c55435014845c611a05d0db09901c15e28824920740e3cf38d89a7dd85c81b7998de6db699) nX ku af bd))&&(bd.all (fun a=>ac.contains a)))&&(checkNodeS gU i5 i6 gZ 32 32 9 ch))&&((((chkTr (unpackSw kr) lr oG INP_ALL ev)&&(checkNodeS j2 17825920 101450048 mW 0 0 5 []))&&(chkTr (unpackSw 0x5834c954f49b5e104b0d101d16324e19a2e031c46279e) j2 j2 ad cM))&&(cM.all (fun a=>ac.contains a))))&&((((chkTr (unpackSw 0x5984d84981240630e20a102015f2921d125020f18e2cd41f3643e23a132346071e65e61e) 36516274176 lG ac aV)&&(checkNodeS oH 10747936768 34360401920 lF 32 32 5 ew))&&(chkTr (unpackSw 0x58f4c954352149b5e111104b0d10a301d14f2901ca25122219c2e340d35c3dd39f31945b89c7d985d81979a8dd71b65c61e) 1835463 oH ad cN))&&(cN.all (fun a=>ac.contains a))))&&((((chkTr (unpackSw 0x820463a03643e246131f42381a7de85c8db79989d2081cc5144d8) oI iI INP_ALL bh)&&(chkTr (unpackSw 0x9d05c15b01e0da1198237e28e37a369975d3913504513115174d65d749720b1ca2cb18b) 28353495066 oI INP_ALL ex))&&(chkTr (unpackSw lX) im jR INP_ALL cv))&&(chkTr (unpackSw 0x18960f31b7a10034956d071175264e) ks im INP_ALL cO))))&&(((((((chkTr (unpackSw 0x19f2631e02222e12a46dd69d75d48d5514ce5105cf5928648233d23910c5085145) i2 mV INP_ALL cf)&&(chkTr (unpackSw 0x8cd7d179280f88e8507416456066837026c42c71cb5d34d7) oJ i2 INP_ALL cP))&&(chkTr (unpackSw 0x840c639c35a3de45b31941d82286469e6de20a24c516558) ng oJ INP_ALL ey))&&(checkNodeS nh 11140071430 21575499800 gR jZ 8788065 7 ez))&&((((chkTr (unpackSw 0x8114181f8df6936547556186d67173983544533153d64172072c7) jf nh INP_ALL cQ)&&(chkTr (unpackSw 0x5e35914c548b51d5518927c678c81e85210e00809a0ce74c70d6486076876cb28f18924d410) jg jf INP_ALL cR))&&(chkTr (unpackSw 0x41d35a3dc39b31945e89d7da85c81b7998de) lu jg INP_ALL ci))&&(chkTr (unpackSw lN) mo lu INP_ALL cj)))&&((((chkTr (unpackSw 0x950571580130d611481b7dd8de79985c89a3953544583133d64174d71cb) oK ng INP_ALL cS)&&(chkTr (unpackSw kr) kK oK INP_ALL eA))&&(checkNodeS gU i5 i6 gZ jo 9999272872397026 9 eB))&&(lI.all (fun r=>[h8,mw].contains r))))&&((((ad.all (fun a=>a==mw||aq.contains a))&&(chkTr (unpackSw jh) gU gU ai cT))&&(cT.all (fun a=>ad.contains a)))&&(chkTr (unpackSw 0x75a5c24542ce1488e069a50838221408e82071958141328d10789f6da54e3c82420d4860487301) oL kH ah aW))))&&(((((((chkTr (unpackSw k5) je i8 ah aw)&&(chkTr (unpackSw 0x5884da55a50248e5e01070590ce08100d15f1dd25d2071912e341d35c3da39c31a46289d7db85981a79c8da65e6db) 318768339 iA ah ay))&&(chkTr (unpackSw k5) iA iA ah ay))&&(chkTr (unpackSw 0xd05108f0d010e1521991dd21b25c29a2de31935a39b3dc41d45e49f4e35215625a05e4) ix i2 aK cU))&&((((cU.all (fun a=>aG.contains a))&&(chkTr (unpackSw 0x19b60f32178301548924f6e13c38550c955b29a70e4208821145882216833952de7524648c61581ce6603427d4) kK ix aJ bp))&&(bp.all (fun a=>aK.contains a)))&&(checkNodeS j3 290455680 101451072 il 32 32 8 eC)))&&((((chkTr (unpackSw 0x219a30e4946087a021b25c29d2de) kh kh ah aQ)&&(chkTr (unpackSw 0x20e2422941a02da3c341532145b11602215c4a35dd6a16606e272361f75f7a4) 369100160 rB ah bX))&&(chkTr (unpackSw 0x19425a2202ce2826156db6606a174f70355551f5cd5818618d08843cf4060c3) rC kN ah a7))&&(chkTr (unpackSw 0x70889429a42010e58260c79819e3240124868c64587c23546898153950956ca8563d60d6) rE kY ah aY)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma sF:X 5453905920 ac 4:=U _ (G (G (G jE))) (Z (F (I (H jB))) nR)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vC:T gT ac 9 hX:=N (H (G (G jE))) (E qE (E sE (E pp (E qF (E p0 (E qG (E sF (E pP J)))))))) (by decide +kernel)
lemma vE:T gT ac 9 g7:=B iE (F (G (G jE))) vB (rootFree_reqMono (I (G (G jE))) vC)
lemma vG:T gT ac 9 iQ:=B hB (G (H (G jE))) vD (rootFree_reqMono (H (H (G jE))) vE)
lemma vH:T gT ac 9 []:=B hE (F (H (G jE))) vF vG
lemma ps:X gT ac 9:=subRefuteFrom_of_rootFree vH
lemma qV:X gT ad 9:=U _ (I (H (G jE))) (Z (G (F (G jE))) ps)
lemma vT:T gU aq 9 []:=N (H (F (G jE))) (E sc J) (by decide +kernel)
lemma pt:X jc aM 8:=U _ (F (F (G jE))) (Z (I (F (F jA))) sh)
lemma qH:X mo ap 8:=U _ (I (F (G jE))) (Z (G (I (G jE))) pt)
lemma vR:T gU ap 9 qh:=N (H (F (G jE))) (E qH J) (by decide +kernel)
lemma vI:X kT ac 4:=U _ (H (I (G jE))) (Z (F (H (G jB))) mF)
lemma vJ:X 23628087318 ac 6:=U _ (F (I (G jE))) (Z (F (H (F jA))) mG)
lemma sG:X 27924103194 ac 6:=U _ (I (I (G jE))) (Z (F (H (F jA))) mG)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os:X ku ac 8:=O (G (G (H jE))) (E pp (E qF (E qm (E qE (E mF (E vI (E vJ (E sG J)))))))) (by decide +kernel)
lemma sH:X nX af 8:=U _ (H (G (H jE))) (Z (F (G (H jE))) os)
lemma vO:T gU aD 9 lI:=N (I (G (H jE))) (E (Z (I (I (G jD))) sH) J) (by decide +kernel)
lemma p5:X lr INP_ALL 6:=U _ (G (H (H jE))) (Y 1401 pZ)
lemma sI:X j2 ac 5:=O (H (H (H jE))) J (by decide +kernel)
lemma sM:X j2 ad 5:=U _ (F (H (H jE))) (Z (I (H (H jE))) sI)
lemma vK:X 36516274176 ac 4:=U _ (G (F (H jE))) (Z (F (I (H jB))) nR)
lemma vL:X oH ac 5:=O (H (F (H jE))) (E vK J) (by decide +kernel)
lemma vN:X 1835463 ad 5:=U _ (F (F (H jE))) (Z (I (F (H jE))) vL)
lemma qI:X oI INP_ALL 5:=U _ (G (I (H jE))) (Y 2853 nL)
lemma vM:X 28353495066 INP_ALL 5:=U _ (H (I (H jE))) (Y 945 qI)
lemma qJ:X im INP_ALL 5:=U _ (F (I (H jE))) (Y 1641 oe)
lemma pu:X ks INP_ALL 5:=U _ (I (I (H jE))) (Y 1637 qJ)
lemma sJ:X i2 INP_ALL 5:=U _ (G (G (F jE))) (Y 730 pJ)
lemma sK:X oJ INP_ALL 5:=U _ (H (G (F jE))) (Y 1268 sJ)
lemma p3:X ng INP_ALL 5:=U _ (F (G (F jE))) (Y 3237 sK)
lemma sL:X nh INP_ALL 7:=O (I (G (F jE))) (E vM (E qI (E pu (E p3 J)))) (by decide +kernel)
lemma p4:X jf INP_ALL 7:=U _ (G (H (F jE))) (Y 1969 sL)
lemma nM:X jg INP_ALL 7:=U _ (H (H (F jE))) (Y 1769 p4)
lemma ot:X lu INP_ALL 7:=U _ (F (H (F jE))) (Y 3215 nM)
lemma ou:X mo INP_ALL 7:=U _ (I (H (F jE))) (Y 3227 ot)
lemma qK:X oK INP_ALL 5:=U _ (G (F (F jE))) (Y 1457 p3)
lemma pv:X kK INP_ALL 5:=U _ (H (F (F jE))) (Y 1464 qK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vQ:T gU ad 9 qi:=N (F (F (F jE))) (E (Y 3839 p5) (E sM (E pS (E od (E vN (E pm (E pV (E (Y 3839 ou) (E (Y 3839 pv) J))))))))) (by decide +kernel)
lemma vS:T gU ad 9 lI:=B 63 (F (F (F jD))) vO vQ
lemma vU:T gU ad 9 qh:=B h8 (G (F (F jD))) vR (rootFree_reqMono (I (F (F jE))) vS)
lemma vV:T gU ad 9 []:=B mw (G (I (F jE))) vT vU
lemma vW:X gU ad 9:=subRefuteFrom_of_rootFree vV
lemma vX:X gU ai 9:=U _ (H (I (F jE))) (Z (F (I (F jE))) vW)
lemma wM:T gU ai 9 []:=rootFree_of_subRefuteFrom _ vX
lemma v6:X oL ah 4:=U _ (I (I (F jE))) (Z (G (F (G jB))) nQ)
lemma v7:X je ah 4:=U _ (G (G (I jE))) (Z (F (H (G jB))) mF)
lemma v8:X 318768339 ah 6:=U _ (H (G (I jE))) (Z (F (H (F jA))) mG)
lemma sQ:X iA ah 6:=U _ (F (G (I jE))) (Z (F (H (F jA))) mG)
lemma p6:X ix aK 7:=U _ (I (G (I jE))) (Z (G (H (I jE))) r4)
lemma sN:X kK aJ 7:=U _ (H (H (I jE))) (Z (F (H (I jE))) p6)
lemma v3:T j3 aJ 8 []:=N (I (H (I jE))) (E sN J) (by decide +kernel)
lemma vY:X kh ah 4:=U _ (G (F (I jE))) (Z (F (F (G jA))) oq)
lemma sO:X 369100160 ah 4:=U _ (H (F (I jE))) (Z (G (H (G jA))) r6)
lemma vZ:X rC ah 4:=U _ (F (F (I jE))) (Z (G (F (G jA))) oo)
lemma sP:X rE ah 4:=U _ (I (F (I jE))) (Z (H (I (F jC))) pT)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jF:((((((((((chkTr (unpackSw 0x5884da54250e49a5e010b05d0cb0910081632871d925920d19a2df41935c3da39a31d46289d7db85981a79c8da71c65e699) mq ix ah aI)&&(chkTr (unpackSw 0x58854250e49a5e010b0480cb09101d1632891ce25120f19b2e13cf31c46289b7da85d81c7998d971c6db61e) kK ix ah aI))&&(checkNodeS j3 290455680 101451072 il g3 35996448995 8 eD))&&(ah.all (fun a=>a==mw||aJ.contains a)))&&((((checkNodeS gU i5 i6 gZ mn 545925412 9 eE)&&(chkTr (unpackSw 0x59d4c555d51148b5e311a0da08e00816029b1ce25120f18f2e141c35a3dd39d31c4628997da85b81c79d8dd71e6d9) nU ix aj aI))&&(chkTr (unpackSw k6) ix ix aj aI))&&(chkTr (unpackSw kP) kW je ac ax)))&&((((chkTr (unpackSw 0x5955551210600e30a201f1642892494223603e13a331f46471b6db) ni iA ac ay)&&(chkTr (unpackSw iS) 3670926 iA ac ay))&&(checkNodeS kv 10740564102 4295492360 il hY 0x8618e38e38e3 8 eF))&&(chkTr (unpackSw 0x5854c45425034815c61110500ce08f00d15229d1dc25a21b1992de3507e2) lY kv af bf)))&&((((bf.all (fun a=>ac.contains a))&&(chkTr (unpackSw lj) j5 lY ao cV))&&(cV.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x81b21b85c25c8de2de4d37d91df64734d04178719989d29d) lv j5 ao cW)))&&(((((((cW.all (fun a=>ao.contains a))&&(chkTr (unpackSw 0x24b6dd3d18630c5557) kL lv aj bq))&&(bq.all (fun a=>ao.contains a)))&&(chkTr (unpackSw 0x75a5ce4542c81428e050f5916da5543ce2480c286048d4ce) nX kL aj bq))&&((((bq.all (fun a=>aj.contains a))&&(checkNodeS gU i5 i6 gZ jZ 8530082 9 eG))&&(checkNodeS gU i5 i6 gZ 32 32 9 cX))&&(aU.all (fun a=>ah.contains a))))&&((((aK.all (fun a=>aj.contains a))&&(chkTr (unpackSw 0x51781321769639809455d85925d3de0da5e38df2d375945f1604c57c11c534148b78719761d30b00559188b) 289669137 jQ ac a1))&&(chkTr (unpackSw 0x5954d355311b0590da09d01c15e29d1dc25921b19a2de41b35a3dc39d31945e89d7d985a81b79c8de71b65c6d9) lq i8 ac aw))&&(chkTr (unpackSw 0x24b20b2cb6dd69d75d5575175d78638238e33d13914510c5085145) mq mV INP_ALL cf)))&&((((checkNodeS gU i5 i6 gZ 0x820820820820820 0x8e49249249238a2 9 eH)&&(ac.all (fun a=>a==hI||aK.contains a)))&&(jV.all (fun r=>[hI,hB,hC].contains r)))&&(ac.all (fun a=>a==hC||ap.contains a)))))&&(((((((chkTr (unpackSw jh) gU gU al cY)&&(cY.all (fun a=>ac.contains a)))&&(checkNodeS gU i5 i6 gZ hY 0x8e49249238a1 9 eI))&&(chkTr (unpackSw oM) m0 uF INP_ALL ck))&&((((chkTr (unpackSw kw) kJ m0 INP_ALL bM)&&(chkTr (unpackSw 0x5573d10c524b8636dd) mr kJ INP_ALL eJ))&&(chkTr (unpackSw 0x6016c36846427467053cf2494815445034c25c65857818438047c28c6885) 54093 mZ INP_ALL cg))&&(chkTr (unpackSw 0x3133543950c524b3d75516dd863458) rF 54093 INP_ALL eK)))&&((((chkTr (unpackSw 0x31f24b6dd3e38510c555720c69e3a4812086518360) lx oD INP_ALL eL)&&(chkTr (unpackSw mL) uH lx INP_ALL bN))&&(chkTr (unpackSw kb) 374865942 uH INP_ALL eM))&&(chkTr (unpackSw 0x3547d43958153137933d68564588d8417897) uI mZ INP_ALL cg)))&&((((chkTr (unpackSw 0x19f2631e22212e02a46dd65d75d5574d75d78647e33d13514510c5045145) oN uI INP_ALL eN)&&(chkTr (unpackSw kr) 357827904 oN INP_ALL eO))&&(chkTr (unpackSw ka) 352322901 rF INP_ALL cZ))&&(chkTr (unpackSw 0x41731375a8e02c84541425ce3953d6) 323747859 lx INP_ALL bN))))&&(((((((chkTr (unpackSw 0x59d4da55c51b49e5d900618c41d35a3dc39b31945e89d7da85c81b79e8d9) 323749075 jg INP_ALL ci)&&(checkNodeS gU i5 i6 gZ kx 0x8639248e38e48a3863 9 eP))&&(INP_ALL.all (fun a=>a==hC||ad.contains a)))&&(ie.all (fun r=>[hC,63,mw,h8,iD,hE,hB,hI].contains r)))&&((((INP_ALL.all (fun a=>a==h8||ac.contains a))&&(hG.all (fun r=>[h8,63,mw,iD,hE,hB,hI].contains r)))&&(INP_ALL.all (fun a=>a==63||af.contains a)))&&(INP_ALL.all (fun a=>a==mw||ae.contains a))))&&((((INP_ALL.all (fun a=>a==iD||al.contains a))&&(INP_ALL.all (fun a=>a==hI||aj.contains a)))&&(g9.all (fun r=>my.contains r)))&&(INP_ALL.all (fun a=>a==hB||ah.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma v0:X mq ah 6:=U _ (G (G (G jF))) (Z (G (I (H jB))) nE)
lemma v2:X kK ah 6:=U _ (H (G (G jF))) (Z (G (I (H jB))) nE)
lemma v4:T j3 ah 8 qh:=N (F (G (G jF))) (E vY (E sO (E vZ (E sP (E v0 (E v2 J)))))) (by decide +kernel)
lemma v5:T j3 ah 8 []:=B mw (I (G (G jF))) v3 v4
lemma ov:X j3 ah 8:=subRefuteFrom_of_rootFree v5
lemma v9:X gU ah 9:=O (G (H (G jF))) (E v6 (E v7 (E v8 (E sQ (E ov J))))) (by decide +kernel)
lemma wK:T gU ah 9 iQ:=rootFree_of_subRefuteFrom _ v9
lemma we:X nU aj 6:=U _ (H (H (G jF))) (Z (G (I (H jB))) nE)
lemma wf:X ix aj 6:=U _ (F (H (G jF))) (Z (G (I (H jB))) nE)
lemma wc:X kW ac 4:=U _ (I (H (G jF))) (Z (G (G (H jB))) mU)
lemma qL:X ni ac 6:=U _ (G (F (G jF))) (Z (F (H (F jA))) mG)
lemma wd:X 3670926 ac 6:=U _ (H (F (G jF))) (Z (F (H (F jA))) mG)
lemma ow:X kv ac 8:=O (F (F (G jF))) (E mU (E pp (E qF (E wc (E qm (E qE (E qL (E wd J)))))))) (by decide +kernel)
lemma sR:X lY af 8:=U _ (I (F (G jF))) (Z (G (I (G jF))) ow)
lemma sS:X j5 ao 8:=U _ (H (I (G jF))) (Z (F (I (G jF))) sR)
lemma p7:X lv ao 8:=U _ (I (I (G jF))) (Z (G (G (H jF))) sS)
lemma qM:X kL aj 8:=U _ (H (G (H jF))) (Z (F (G (H jF))) p7)
lemma sT:X nX aj 8:=U _ (I (G (H jF))) (Z (G (H (H jF))) qM)
lemma wg:X gU aj 9:=O (H (H (H jF))) (E (Y 3071 p5) (E we (E wf (E sT J)))) (by decide +kernel)
lemma wI:T gU aj 9 g7:=rootFree_of_subRefuteFrom _ wg
lemma wm:T gU ap 9 []:=N (H (F (G jE))) (E qH J) (by decide +kernel)
lemma wk:T gU aU 9 n6:=N (F (H (H jF))) (E (Z (I (H (H jF))) ov) J) (by decide +kernel)
lemma wi:T gU aK 9 lw:=N (I (G (H jE))) (E (Z (G (F (H jF))) sT) J) (by decide +kernel)
lemma sU:X 289669137 ac 4:=U _ (H (F (H jF))) (Z (F (G (H jB))) oc)
lemma sV:X lq ac 4:=U _ (F (F (H jF))) (Z (F (H (G jB))) mF)
lemma wh:X mq INP_ALL 5:=U _ (I (F (H jF))) (Y 730 pJ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wj:T gU ac 9 jV:=N (G (I (H jF))) (E mG (E nE (E sI (E mF (E mU (E sU (E pX (E sE (E sV (E (Y 4087 wh) J)))))))))) (by decide +kernel)
lemma wl:T gU ac 9 lw:=B hI (H (I (H jF))) wi (rootFree_reqMono (F (I (H jF))) wj)
lemma wn:T gU ac 9 n6:=B hB (G (H (G jE))) wk wl
lemma wo:T gU ac 9 []:=B hC (I (I (H jF))) wm wn
lemma sW:X gU ac 9:=subRefuteFrom_of_rootFree wo
lemma wp:X gU al 9:=U _ (G (G (F jF))) (Z (H (G (F jF))) sW)
lemma wG:T gU al 9 g9:=rootFree_of_subRefuteFrom _ wp
lemma wq:X gU ae 9:=O (F (H (H jF))) (E qt J) (by decide +kernel)
lemma wE:T gU ae 9 lk:=rootFree_of_subRefuteFrom _ wq
lemma wr:X gU af 9:=O (I (G (H jE))) (E sH J) (by decide +kernel)
lemma wC:T gU af 9 kM:=rootFree_of_subRefuteFrom _ wr
lemma wz:T gU ac 9 kE:=rootFree_of_subRefuteFrom _ sW
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wx:T gU ad 9 hG:=N (F (G (F jF))) (E (Y 3839 ou) (E (Y 3839 p5) (E (Y 3839 pv) (E qu (E od (E pV (E pm (E sM J)))))))) (by decide +kernel)
lemma p8:X m0 INP_ALL 5:=U _ (I (G (F jF))) (Y 1365 qB)
lemma p9:X kJ INP_ALL 5:=U _ (G (H (F jF))) (Y 853 p8)
lemma qQ:X mr INP_ALL 5:=U _ (H (H (F jF))) (Y 857 p9)
lemma wt:X 54093 INP_ALL 4:=U _ (F (H (F jF))) (Y 854 qA)
lemma qP:X rF INP_ALL 4:=U _ (I (H (F jF))) (Y 839 wt)
lemma oh:X lx INP_ALL 5:=U _ (G (F (F jF))) (Y 881 og)
lemma qN:X uH INP_ALL 5:=U _ (H (F (F jF))) (Y 3157 oh)
lemma sY:X 374865942 INP_ALL 5:=U _ (F (F (F jF))) (Y 3349 qN)
lemma sX:X uI INP_ALL 4:=U _ (I (F (F jF))) (Y 854 qA)
lemma qO:X oN INP_ALL 4:=U _ (G (I (F jF))) (Y 858 sX)
lemma sZ:X 357827904 INP_ALL 4:=U _ (H (I (F jF))) (Y 1400 qO)
lemma wu:X 352322901 INP_ALL 4:=U _ (F (I (F jF))) (Y 1355 qP)
lemma wv:X 323747859 INP_ALL 5:=U _ (I (I (F jF))) (Y 3157 oh)
lemma ww:X 323749075 INP_ALL 7:=U _ (G (G (I jF))) (Y 3215 nM)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wy:T gU INP_ALL 9 ie:=N (H (G (I jF))) (E n4 (E ou (E qQ (E p5 (E qP (E sY (E pv (E r9 (E sZ (E wu (E wv (E ww J)))))))))))) (by decide +kernel)
lemma wB:T gU INP_ALL 9 hG:=B hC (F (G (I jF))) wx (rootFree_reqMono (I (G (I jF))) wy)
lemma wD:T gU INP_ALL 9 kE:=B h8 (G (H (I jF))) wz (rootFree_reqMono (H (H (I jF))) wB)
lemma wF:T gU INP_ALL 9 kM:=B 63 (F (H (I jF))) wC wD
lemma wH:T gU INP_ALL 9 lk:=B mw (I (H (I jF))) wE wF
lemma wJ:T gU INP_ALL 9 g9:=B iD (G (F (I jF))) wG wH
lemma wL:T gU INP_ALL 9 g7:=B hI (H (F (I jF))) wI (rootFree_reqMono (F (F (I jF))) wJ)
lemma wN:T gU INP_ALL 9 iQ:=B hB (I (F (I jF))) wK (rootFree_reqMono (H (H (G jE))) wL)
abbrev nF:List St:=(Rq g5 lK eW ad jT h6 0x20820820820820820820820820820 0x259619a69a68659a69a69a69a3861 11).flatMap (kidsL g5 h6 0x20820820820820820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma w8:(Rq g5 lK eW ad jT h6 0x20820820820820820820820820820 0x259619a69a68659a69a69a69a3861 11).all (fun s=>!isGoalW lK s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma w7:(nF.take 9).all (Fn g5 lK lL h6 0x20820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma w6:((nF.drop 9).take 1).all (Fn g5 lK lL h6 0x20820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma w5:((nF.drop 10).take 2).all (Fn g5 lK lL h6 0x20820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma w4:((nF.drop 12).take 7).all (Fn g5 lK lL h6 0x20820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma w3:((nF.drop 19).take 7).all (Fn g5 lK lL h6 0x20820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma w2:((nF.drop 26).take 4).all (Fn g5 lK lL h6 0x20820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma w1:(nF.drop 30).all (Fn g5 lK lL h6 0x20820820820820820820820820820 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jG:((((((((((INP_ALL.all (fun a=>a==hE||ai.contains a))&&(chkTr (unpackSw ib) lO gU INP_ALL c0))&&(chkTr (unpackSw 0x5038036834c57d71cb35166305d59d88548479618a31062201c55c8445c68c6746) jP lq ad bz))&&(chkTr (unpackSw 0x52181b68f56285c6d05e08da2c874e4541424df7d91c764d35304148d78d60d5a389d711) nY kV ad bj))&&((((chkTr (unpackSw 0x5904c452248a5dc10e0a000815a2911ce2502231912dd40f3603e23a132345b89b7da85c82479d8de71b61e) 45108338730 ku ao bd)&&(checkNodeS jt oO oP gQ 32 32 9 eQ))&&(aZ.all (fun a=>ao.contains a)))&&(chkTr (unpackSw 0x58854252048e5da10a0a201015c2231912dd4233603e23a132145b89d7da85c82479b8de61e) 62292230202 kv ah bf)))&&((((checkNodeS jt oO oP gQ 32 32 9 eR)&&(aG.all (fun a=>ah.contains a)))&&(chkTr (unpackSw 0x5a24e45635204a15df1040460860062a31df2622241a02e14223613e339f32446071c65e69e61e) 45097156650 i8 ag aw))&&(chkTr (unpackSw 0x5a34e45605224a15df12305f0e40a00221612a31e125f2241a02e24233623e139f32446065e6de69e61e) m9 je ag ax)))&&((((chkTr (unpackSw 0x5a34e45625204a15df0460860062a31df2622241a02e14233613e239f32446065e69e61e) 36516134946 je ag ax)&&(chkTr (unpackSw 0x2131d924728119f2cd39835e3cd40632409705d0c10234db5534a16d962085f) uJ mJ INP_ALL cw))&&(chkTr (unpackSw 0x71c8a228a41010459665c7e21ca3500444d6) uK uJ INP_ALL eS))&&(chkTr (unpackSw mN) oQ uK INP_ALL eT)))&&(((((((chkTr (unpackSw 0x51782320b69d3910854977a318b61d311005) j4 oQ INP_ALL eU)&&(chkTr (unpackSw 0x31179249019100e60f3d78582570d46d53457c61c56434632e376141d8a159528f10371b21b) k0 j4 INP_ALL c1))&&(chkTr (unpackSw 0x75271164e60d68f6d02d22911ce18d20f250) 60144451640 k0 INP_ALL c2))&&(chkTr (unpackSw 0x8682469264e74f60d6d071151820c) 62277263418 nh INP_ALL cQ))&&((((checkNodeS jt oO oP gQ jo 9999135450220834 9 eV)&&(ag.all (fun a=>a==iE||aZ.contains a)))&&(chkTr (unpackSw jm) lR jt ad c3))&&(c3.all (fun a=>ag.contains a))))&&((((checkNodeS g5 lK lL h6 0x20820820820820820820820820820 0x259619a69a68659a69a69a69a3861 11 eW)&&(jT.all (fun r=>[h8,63,iD,iJ].contains r)))&&(ad.all (fun a=>a==iJ||aR.contains a)))&&(hZ.all (fun r=>nN.contains r))))&&((((chkTr (unpackSw lT) k7 g5 ak bE)&&(bE.all (fun a=>ad.contains a)))&&(chkKill k7 11 14 br))&&(br.all (fun a=>ak.contains a)))))&&(((((((chkKill k7 11 14 aS)&&(aS.all (fun a=>ak.contains a)))&&(chkKill k3 10 14 aA))&&(chkTr (unpackSw lZ) 2359881 lG ac aV))&&((((chkTr (unpackSw iS) rG ix ac aI)&&(chkTr (unpackSw kP) nj iA ac ay))&&(checkNodeS l3 10743709824 18254399040 il 32 32 7 eX))&&(checkNodeS j6 10743709827 18254399064 gQ jx 2304863508642 9 eY)))&&((((chkTr (unpackSw 0x5914c555150b4a35dd10e0ce08802015a28d1e026320719f2d94103a332245c89c7da85d8197a48de71c69e) l5 j6 aj bF)&&(bF.all (fun a=>ac.contains a)))&&(chkTr (unpackSw l6) nl jf ar a3))&&(chkTr (unpackSw 0x51782320b39d6850914d77e31cb34565105d59389f28741970110d4967a218a31c6040103c46c445e746) 20401172499 ks aj bs)))&&((((bs.all (fun a=>ad.contains a))&&(chkTr (unpackSw 0x5a24c455051048a5dc1230630d10a200b15d2a41dd25221c18c2de4203633e33a031d45a8a17e279c8db71c65b61e) ky l3 ao c4))&&(c4.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x51f2246a33a20a054d2526d10ce5c774b1484d37df1c765734d0534997a318b61d311017705) k8 ky an c5))))&&(((((((c5.all (fun a=>ao.contains a))&&(chkTr (unpackSw 0x7c679e81288c85844c34531d39140b3d77466426026857086d414c04300508b1090d51c918b2534d5495517) 52626395185 k8 aj b5))&&(b5.all (fun a=>an.contains a)))&&(checkNodeS ji oR oS gP kx 0x8e49649a68a4921862 11 eZ))&&((((chkTr (unpackSw 0x48a30b00878c6093d70d48586d539d09a81e10e892160) k9 ji aT c6)&&(c6.all (fun a=>ar.contains a)))&&(chkKill k9 11 14 aT))&&(chkTr (unpackSw 0x8cc7c878780988b84a14c04800708910b0ca) 318846144 i2 ae bB)))&&((((chkTr (unpackSw 0x5884cb54a5094875cc11a05d0dc09b01915e41d35a3dc39b31945e89a7dd85c81b7998de) mq ix ae aI)&&(checkNodeS 58240 49280 8960 511 0 0 3 []))&&(chkTr (unpackSw 0x24720b3d935a31c45e39d41b85f8230c1085553517) 318768320 58240 INP_ALL c7))&&(chkTr (unpackSw 0x3133d6395354458417) j2 jb au bR)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma wO:T gU INP_ALL 9 []:=B hE (G (G (G jG))) wM wN
lemma qR:X gU INP_ALL 9:=subRefuteFrom_of_rootFree wO
lemma w9:X lO INP_ALL 9:=U _ (H (G (G jG))) (Y 1499 qR)
lemma xc:X jP ad 4:=U _ (F (G (G jG))) (Z (G (H (H jB))) od)
lemma xd:X nY ad 4:=U _ (I (G (G jG))) (Z (G (F (G jC))) pQ)
lemma s3:X 45108338730 ao 8:=U _ (G (H (G jG))) (Z (F (G (H jE))) os)
lemma wX:T jt aZ 9 []:=N (H (H (G jG))) (E (Z (F (H (G jG))) s3) J) (by decide +kernel)
lemma qS:X 62292230202 ah 8:=U _ (I (H (G jG))) (Z (G (I (G jF))) ow)
lemma wV:T jt aG 9 kF:=N (G (F (G jG))) (E (Z (H (F (G jG))) qS) J) (by decide +kernel)
lemma wR:X 45097156650 ag 4:=U _ (F (F (G jG))) (Z (F (H (G jB))) mF)
lemma wS:X m9 ag 4:=U _ (I (F (G jG))) (Z (G (G (H jB))) mU)
lemma wT:X 36516134946 ag 4:=U _ (G (I (G jG))) (Z (G (G (H jB))) mU)
lemma wP:X uJ INP_ALL 6:=U _ (H (I (G jG))) (Y 2447 ph)
lemma wQ:X uK INP_ALL 6:=U _ (F (I (G jG))) (Y 3420 wP)
lemma s4:X oQ INP_ALL 6:=U _ (I (I (G jG))) (Y 2908 wQ)
lemma qT:X j4 INP_ALL 6:=U _ (G (G (H jG))) (Y 2988 s4)
lemma s5:X k0 INP_ALL 6:=U _ (H (G (H jG))) (Y 3756 qT)
lemma s6:X 60144451640 INP_ALL 6:=U _ (F (G (H jG))) (Y 3641 s5)
lemma wU:X 62277263418 INP_ALL 7:=U _ (I (G (H jG))) (Y 1969 sL)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wW:T jt ag 9 jp:=N (G (H (H jG))) (E pW (E wR (E su (E wS (E wT (E rJ (E (Y 4063 s6) (E (Y 4063 wU) (E (Y 4063 sK) J))))))))) (by decide +kernel)
lemma wY:T jt ag 9 kF:=B hB (G (H (I jC))) wV wW
lemma wZ:T jt ag 9 []:=B iE (H (H (H jG))) wX wY
lemma qU:X jt ag 9:=subRefuteFrom_of_rootFree wZ
lemma xe:X lR ad 9:=U _ (F (H (H jG))) (Z (I (H (H jG))) qU)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xg:T g5 ad 11 jT:=N (G (F (H jG))) (E s7 (E qV (E rV (E sq (E pR (E pS (E od (E pm (E sB (E n5 (E (Y 3839 qo) (E (Y 3839 w9) (E qp (E oc (E xc (E xd (E xe (E (Y 3839 qK) (E (Y 3839 p3) J))))))))))))))))))) (expandR g5 lK lL h6 0x20820820820820820820820820820 8 (Rq g5 lK eW ad jT h6 0x20820820820820820820820820820 0x259619a69a68659a69a69a69a3861 11) w8 (all_first nF (Fn g5 lK lL h6 0x20820820820820820820820820820 10) 9 w7 (all_next nF (Fn g5 lK lL h6 0x20820820820820820820820820820 10) 9 1 w6 (all_next nF (Fn g5 lK lL h6 0x20820820820820820820820820820 10) 10 2 w5 (all_next nF (Fn g5 lK lL h6 0x20820820820820820820820820820 10) 12 7 w4 (all_next nF (Fn g5 lK lL h6 0x20820820820820820820820820820 10) 19 7 w3 (all_next nF (Fn g5 lK lL h6 0x20820820820820820820820820820 10) 26 4 w2 w1)))))))
lemma xi:T g5 ad 11 iB:=B h8 (G (F (F jD))) xf (rootFree_reqMono (H (F (H jG))) xg)
lemma xk:T g5 ad 11 hZ:=B 63 (F (F (F jD))) xh xi
lemma xm:T g5 ad 11 h7:=B iJ (F (F (H jG))) xj (rootFree_reqMono (I (F (H jG))) xk)
lemma xn:T g5 ad 11 []:=B iD (I (F (F jD))) xl xm
lemma qa:X g5 ad 11:=subRefuteFrom_of_rootFree xn
lemma qb:X k7 ak 11:=U _ (G (I (H jG))) (Z (H (I (H jG))) qa)
lemma DZ:T gR br 14 [63,mw,kd,h8,iD,hE,hB,hC,iE,hI]:=killP (F (I (H jG))) (Z (I (I (H jG))) qb)
lemma D0:T gR aS 14 [63,mw,kd,h8,iJ,hE,hB,hC,iE,hI]:=killP (G (G (F jG))) (Z (H (G (F jG))) qb)
lemma D1:T gR aA 14 [63,mw,kd,iD,iJ,hE,hB,hC,iE,hI]:=killP (F (G (F jG))) so
lemma xo:X 2359881 ac 4:=U _ (I (G (F jG))) (Z (F (I (H jB))) nR)
lemma xp:X rG ac 6:=U _ (G (H (F jG))) (Z (G (I (H jB))) nE)
lemma s8:X nj ac 6:=U _ (H (H (F jG))) (Z (F (H (F jA))) mG)
lemma s9:X l3 ac 7:=O (F (H (F jG))) (E s8 J) (by decide +kernel)
lemma pw:X j6 ac 9:=O (I (H (F jG))) (E sG (E nE (E (Y 4087 p4) (E nR (E xo (E xp (E s9 J))))))) (by decide +kernel)
lemma qW:X l5 aj 9:=U _ (G (F (F jG))) (Z (H (F (F jG))) pw)
lemma xr:X nl ar 8:=U _ (F (F (F jG))) (Z (H (H (F jB))) ol)
lemma xt:X 20401172499 aj 6:=U _ (I (F (F jG))) (Z (G (I (F jG))) pn)
lemma xq:X ky ao 7:=U _ (H (I (F jG))) (Z (F (I (F jG))) s9)
lemma ta:X k8 an 7:=U _ (I (I (F jG))) (Z (G (G (I jG))) xq)
lemma xu:X 52626395185 aj 7:=U _ (H (G (I jG))) (Z (F (G (I jG))) ta)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tb:X ji ar 11:=O (I (G (I jG))) (E ol (E (Z (I (G (F jB))) qW) (E (Z (F (G (F jB))) qU) (E (Z (F (G (F jB))) pW) (E (Z (I (G (F jB))) rK) (E xr (E (Z (I (G (F jB))) rZ) (E (Z (I (G (F jB))) rL) (E (Z (I (G (F jB))) xt) (E (Y 3039 oe) (E (Y 3039 s6) (E (Z (I (G (F jB))) xu) J)))))))))))) (by decide +kernel)
lemma tc:X k9 aT 11:=U _ (G (H (I jG))) (Z (H (H (I jG))) tb)
lemma D2:T gR aT 14 [63,mw,h8,iD,iJ,hE,hB,hC,iE,hI]:=killP (F (H (I jG))) tc
lemma tf:X 318846144 ae 6:=U _ (I (H (I jG))) (Z (F (G (F jC))) pl)
lemma tg:X mq ae 6:=U _ (G (F (I jG))) (Z (G (I (H jB))) nE)
lemma td:X 58240 INP_ALL 3:=O (H (F (I jG))) J (by decide +kernel)
lemma xy:X 318768320 INP_ALL 3:=U _ (F (F (I jG))) (Y 902 td)
lemma te:X j2 au 7:=U _ (I (F (I jG))) (Z (I (G (I jB))) pM)
abbrev qX:List St:=(Rt kk 297861248 e0 au kc jx 2580781885667 10).flatMap (kidsL kk kc jx 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xx:(Rt kk 297861248 e0 au kc jx 2580781885667 10).all (fun s=>!isGoalW 297861248 s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xw:(qX.take 11).all (Fn kk 297861248 571358272 kc jx 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xv:(qX.drop 11).all (Fn kk 297861248 571358272 kc jx 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jy:((((((((((chkTr (unpackSw 0x20c69e518824392086) nZ j2 au c8)&&(c8.all (fun a=>au.contains a)))&&(chkTr (unpackSw 0x470930cd11f15921424e2a02da39642245c5a15db724) im im ai a6))&&(chkTr (unpackSw 0x830b48960a78c3454c36447c608420a39d51b69c81e3d755c85859d8925de) ly im ae bG))&&((((bG.all (fun a=>ai.contains a))&&(chkTr (unpackSw 0x71988729f40d1015938cc7c880984a) 587204800 kY ai aY))&&(checkNodeS kk 297861248 571358272 kc jx 2580781885667 10 e0))&&(au.all (fun a=>ae.contains a))))&&((((au.all (fun a=>ai.contains a))&&(chkTr (unpackSw 0x7535d944d2c71418df6957176d6654) kk kk aN c9))&&(c9.all (fun a=>au.contains a)))&&(chkKill kk 10 14 aN)))&&((((chkKill m8 10 14 aL)&&(chkKill k7 11 14 ak))&&(chkKill ji 11 14 ar))&&(chkTr (unpackSw 0x5854c45435024815c61230620e10a001f16429d1dc25b21a1992de4233603e23a131f46489d7db85a81c7998de) nm je af ax)))&&(((((((chkTr (unpackSw 0x5854c45425034815c629d1dc25a21b1992de41d35a3dc39b31945e89d7dc85a81b7998de) nW je af ax)&&(chkTr (unpackSw 0x5864c45455024835c11240620e30a002115f29e1dc25d21a19b2d94213643df3a33224608997dd85e81c79a8db) 45801799722 iA af ay))&&(chkTr (unpackSw jd) iI iA af ay))&&(chkTr (unpackSw oT) n0 iI af da))&&((((da.all (fun a=>af.contains a))&&(chkTr (unpackSw 0x5854c45425034815c629d1dc25a21b1992de41d35a3dc39b31945e7e265c) 15270936590 kv af bf))&&(chkTr (unpackSw 0x5864c45425034855c11120500ce08f01114d2911d024e20f18d2d24123128a47e27a471e65c61e) j5 ku af bd))&&(chkTr (unpackSw 0x5854c45425064835c108100629d1dc25a21e19b2d941d35a3dc39931e45b7e28247a465c) 45812809770 kv af bf)))&&((((chkTr (unpackSw 0x1816053047830064822446d184f0d254e28372340f8a11245a020668339280608c5082e47465da1c26607c2) 42949836840 nH af a5)&&(chkTr (unpackSw 0x5814c45455064825c31020c128d1d025121218e2cf40e3cd89f7e285f82471965c6d969e) l7 iA af ay))&&(chkTr (unpackSw l8) kZ l7 af bg))&&(bg.all (fun a=>af.contains a))))&&((((chkTr (unpackSw 0x8510620b28c31f3603a33e242446149f4e05245625a15e361f6606a16e27237648238a4) nn l7 af bg)&&(chkTr (unpackSw 0x7017456036c668464210d15100f0d209004e8908cf79284d8117ce2922d019124f20d1ce5935d3495555) 86037 ml af bi))&&(chkTr (unpackSw 0x8c27c678180588484344e3914107466426016847036c51422c820b28a5d4517596) m1 js af aO))&&(chkTr (unpackSw pH) oU l7 af bg))))&&(((((((checkNodeS 14110773 13713445 397328 mD jZ 8530082 7 e1)&&(chkTr (unpackSw 0x71c1048a228a410596) 11980845 14110773 af db))&&(db.all (fun a=>af.contains a)))&&(checkNodeS jj qj oV gQ g3 36012959908 9 e2))&&((((chkTr (unpackSw 0x4d30411c734d89d7d985c81b79a8de) 783999022 jj af b6)&&(b6.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x2041c62432821852c139035241231204110651c4de55b59a49d5d965971e8227e48a47a4) 671252520 nG af bU))&&(chkTr (unpackSw 0x30c78848900a60b3c68425436c53644e16635cf75140f8a159528910371551b) np j4 INP_ALL c1)))&&((((checkNodeS l9 10883219494 39292903432 h6 jn 0x249a18a28a29249a6 11 e3)&&(chkTr (unpackSw k4) kz l9 ao dc))&&(dc.all (fun a=>af.contains a)))&&(chkTr (unpackSw jr) lz kz aj dd)))&&((((dd.all (fun a=>ao.contains a))&&(chkKill lz 11 14 cl))&&(cl.all (fun a=>aj.contains a)))&&(chkKill lz 11 14 aK))))&&(((((((chkKill lz 11 14 bt)&&(bt.all (fun a=>aj.contains a)))&&(chkTr (unpackSw lP) lQ ks ak bs))&&(chkTr (unpackSw 0x74b5c944a2c71488c769150f39020d08e80a59141c29911a8995502530d484d61a48e3141810027884ce060) 851971200 lQ ae bs))&&((((bs.all (fun a=>ak.contains a))&&(chkTr (unpackSw 0x51780b22369d39108555786324b6dd3d10c58cc7c849778b1a361d311005) 208000 kV aj bj))&&(chkTr (unpackSw 0x7575d14452e315d8cb69550f3832217115856d454e3c22600da84860e48231a1880147a06424c23421e0) 838864000 lW aj bD))&&(chkTr (unpackSw 0x70874c6076ca68964b10b14c0070ca08904888e8d278d85080f7d1288594) 302064768 m6 ae bk)))&&((((chkTr (unpackSw 0x5cc5884cb48750954a8cc88b7c878780984a15210e05100d08f0d074c70864b6076896ca2d22911ce18d20f250) 4793472 m5 ae bk)&&(chkTr (unpackSw k6) rE lG aj aV))&&(chkTr (unpackSw 0x75d5d74452e31518cb69d51739120b08582371959340129f10d8876da5543c22600ce848) 79040 lW aj bD))&&(checkNodeS kk 297861248 571358272 kc jn 0x259638e59659638e1 10 e4)))&&((((aH.all (fun a=>ae.contains a))&&(aH.all (fun a=>aj.contains a)))&&true)&&true)))=true:=by decide +kernel
lemma th:X nZ au 7:=U _ (G (G (G jy))) (Z (H (G (G jy))) te)
lemma qc:X im ai 6:=U _ (F (G (G jy))) (Z (H (G (H jC))) on)
lemma ox:X ly ae 6:=U _ (I (G (G jy))) (Z (G (H (G jy))) qc)
lemma ti:X 587204800 ai 4:=U _ (H (H (G jy))) (Z (H (I (F jC))) pT)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xz:X kk au 10:=O (F (H (G jy))) (E (Z (I (H (G jy))) tf) (E (Z (I (H (G jy))) tg) (E (Y 4029 xy) (E (Z (I (H (G jy))) oo) (E th (E (Z (I (H (G jy))) ox) (E (Z (G (F (G jy))) ti) J))))))) (expandR kk 297861248 571358272 kc jx 7 (Rt kk 297861248 e0 au kc jx 2580781885667 10) xx (all_first qX (Fn kk 297861248 571358272 kc jx 9) 11 xw xv))
lemma tj:X kk aN 10:=U _ (H (F (G jy))) (Z (F (F (G jy))) xz)
lemma D3:T gR aN 14 [63,kd,h8,iD,iJ,hE,hB,hC,iE,hI]:=killP (I (F (G jy))) tj
lemma D4:T gR aL 14 [mw,kd,h8,iD,iJ,hE,hB,hC,iE,hI]:=killP (G (I (G jy))) sj
lemma D5:T gR ak 14 [63,mw,kd,h8,iD,iJ,hE,hB,hC,iE,hI]:=killP (H (I (G jy))) qb
lemma D6:T gR ar 14 [63,mw,kd,h8,iD,hE,hB,hC,iE,g3]:=killP (F (I (G jy))) tb
lemma qY:X nm af 4:=U _ (I (I (G jy))) (Z (G (G (H jB))) mU)
lemma xG:X nW af 4:=U _ (G (G (H jy))) (Z (G (G (H jB))) mU)
lemma xH:X 45801799722 af 6:=U _ (H (G (H jy))) (Z (F (H (F jA))) mG)
lemma tk:X iI af 6:=U _ (F (G (H jy))) (Z (F (H (F jA))) mG)
lemma xI:X n0 af 6:=U _ (I (G (H jy))) (Z (G (H (H jy))) tk)
lemma xJ:X 15270936590 af 8:=U _ (H (H (H jy))) (Z (G (I (G jF))) ow)
lemma px:X j5 af 8:=U _ (F (H (H jy))) (Z (F (G (H jE))) os)
lemma xK:X 45812809770 af 8:=U _ (I (H (H jy))) (Z (G (I (G jF))) ow)
lemma xD:X 42949836840 af 4:=U _ (G (F (H jy))) (Z (F (I (G jC))) pj)
lemma oy:X l7 af 6:=U _ (H (F (H jy))) (Z (F (H (F jA))) mG)
lemma tn:X kZ af 6:=U _ (F (F (H jy))) (Z (I (F (H jy))) oy)
lemma xE:X nn af 6:=U _ (G (I (H jy))) (Z (I (F (H jy))) oy)
lemma xA:X 86037 af 4:=U _ (H (I (H jy))) (Z (F (F (G jB))) pI)
lemma xB:X m1 af 4:=U _ (F (I (H jy))) (Z (G (H (G jB))) nP)
lemma tm:X oU af 6:=U _ (I (I (H jy))) (Z (I (F (H jy))) oy)
lemma xC:X 14110773 af 7:=O (G (G (F jy))) (E ss (E xA (E xB (E tm J)))) (by decide +kernel)
lemma xF:X 11980845 af 7:=U _ (H (G (F jy))) (Z (F (G (F jy))) xC)
lemma tp:X jj af 9:=O (I (G (F jy))) (E xD (E tn (E xE (E tk (E sr (E xF J)))))) (by decide +kernel)
lemma xL:X 783999022 af 9:=U _ (G (H (F jy))) (Z (H (H (F jy))) tp)
lemma xM:X 671252520 af 4:=U _ (F (H (F jy))) (Z (F (F (H jC))) pk)
lemma tq:X np INP_ALL 6:=U _ (I (H (F jy))) (Y 3756 qT)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qZ:X l9 af 11:=O (G (F (F jy))) (E qY (E xG (E xH (E xI (E xJ (E px (E xK (E sR (E xL (E xM (E (Y 4094 tq) J))))))))))) (by decide +kernel)
lemma py:X kz ao 11:=U _ (H (F (F jy))) (Z (F (F (F jy))) qZ)
lemma pA:X lz aj 11:=U _ (I (F (F jy))) (Z (G (I (F jy))) py)
lemma D7:T gR cl 14 [63,mw,kd,h8,iJ,hE,hB,hC,iE,g3]:=killP (H (I (F jy))) (Z (F (I (F jy))) pA)
lemma D8:T gR aK 14 [63,mw,kd,iD,iJ,hE,hB,hC,iE,g3]:=killP (I (I (F jy))) (Z (G (F (H jF))) pA)
lemma D9:T gR bt 14 [63,mw,h8,iD,iJ,hE,hB,hC,iE,g3]:=killP (G (G (I jy))) (Z (H (G (I jy))) pA)
lemma q0:X lQ ak 6:=U _ (F (G (I jy))) (Z (G (I (F jG))) pn)
lemma q1:X 851971200 ae 6:=U _ (I (G (I jy))) (Z (G (H (I jy))) q0)
lemma xN:X 208000 aj 4:=U _ (H (H (I jy))) (Z (G (F (G jC))) pQ)
lemma xO:X 838864000 aj 4:=U _ (F (H (I jy))) (Z (F (H (F jD))) qC)
lemma xP:X 302064768 ae 4:=U _ (I (H (I jy))) (Z (F (F (F jC))) r3)
lemma tr:X 4793472 ae 4:=U _ (G (F (I jy))) (Z (G (I (G jC))) rQ)
lemma xQ:X rE aj 4:=U _ (H (F (I jy))) (Z (F (I (H jB))) nR)
lemma xR:X 79040 aj 4:=U _ (F (F (I jy))) (Z (F (H (F jD))) qC)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ts:X kk aH 10:=O (I (F (I jy))) (E (Z (G (I (I jy))) qr) (E (Z (G (I (I jy))) tg) (E (Z (G (I (I jy))) q1) (E (Z (H (I (I jy))) xN) (E (Z (H (I (I jy))) xO) (E (Z (G (I (I jy))) xP) (E (Z (G (I (I jy))) tr) (E (Z (G (I (I jy))) tf) (E (Z (G (I (I jy))) ox) (E (Z (H (I (I jy))) xQ) (E (Z (H (I (I jy))) xR) J))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jH:((((((((((chkKill kk 10 14 aH)&&(chkKill lz 11 14 cm))&&(cm.all (fun a=>aj.contains a)))&&(chkKill lz 11 14 aj))&&((((chkKill kz 11 14 aZ)&&(checkNodeS oW 10871685158 39292379144 gZ 32 32 9 e5))&&(chkTr (unpackSw 0x9005c16200a11635b4613094158097d984a8df78789368965e6ca74760c7181c72944d85d3) 49073541165 oW ao de))&&(de.all (fun a=>af.contains a))))&&((((chkTr (unpackSw 0x31f3e242320869a3a080e082514464) 46892318763 lv ao bq)&&(chkTr (unpackSw lj) lY j5 ao bH))&&(bH.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0xa205c15000a1163a035a3dc45a30841481f7d984a8c87878936876476ca7596097152082c72985134d35d3) 11995754507 j5 ao bH)))&&((((checkNodeS nq 10888462375 40366125064 gP g3 37086701729 11 e6)&&(chkKill nq 11 14 a9))&&(chkKill kz 11 14 aC))&&(aC.all (fun a=>ao.contains a))))&&(((((((chkKill kz 11 14 cn)&&(cn.all (fun a=>ao.contains a)))&&(chkTr (unpackSw kw) jR im ai bG))&&(chkTr (unpackSw 0x3010197995553c30db24984f6e139b0a159840611e28c89272445e16434205a7da) ms jR ai df))&&((((df.all (fun a=>ai.contains a))&&(checkNodeS h5 ma lA jq mn 596256994 10 e7))&&(checkNodeS iq mt mu ig 32 32 11 dg))&&(chkTr (unpackSw 0x19b62130379500f4892616d53cf8490c355b29a72040289410e5882156953838152de7644468d81e0654) mv ix aJ bp)))&&((((chkTr (unpackSw 0x19261e32478601848c2646de3c68580cc55228e71a42088211458820669e39880c0925242d84588d81581e03427d4054) ly ix aJ bp)&&(chkTr (unpackSw 0x19261e32478601848c2646de3c68580cc55228e71a42088211458820669e39880c0925242e075a4428d41485ce1ce3607c2054) ko ix aJ bp))&&(checkNodeS lB 282148992 638201088 gQ jZ 9054370 10 e8))&&(checkNodeS iq mt mu ig 32 32 11 e9)))&&((((checkNodeS iq mt mu ig 32 32 11 dh)&&(chkTr (unpackSw 0x18925b1cf2152e128360f6da64e69476070249554f4cd5df58178d84e7d080f8ce88430f3524060030c2046) 29120 kN ad a7))&&(chkTr (unpackSw 0x1892c93dc35a31b45939e41d61e75b7a18e10031434955d5) 100688256 oA ae a4))&&(chkTr (unpackSw 0x1892496156d36546967587174965557a186130f3cf0030c3) n1 kN ae a7))))&&(((((((chkTr (unpackSw 0x51882421e69238c0865588642526cc3de0c64d37df1d964d34704118d60d29d711) ms kI INP_ALL bQ)&&(checkNodeS m2 26230784 604379456 mD 32 32 6 fa))&&(checkNodeS h5 ma lA jq jo 0x239659658a2963 10 fb))&&(chkTr (unpackSw 0x5854c35415064825c40460c60860062911cf24d21218e2d03523d23923127e185f8247a465b6d969e61e) ms mY az ax))&&((((checkNodeS h5 ma lA jq 32 33 9 di)&&(checkNodeS h5 ma lA jq 32 33 9 dj))&&(chkTr (unpackSw 0x48d55051239808620c82469e59841210628c8a471e5d24ce) nZ jb aE aQ))&&(checkNodeS h5 ma lA jq 32 33 9 fc)))&&((((chkTr (unpackSw 0x18d0431cf3494d565b7e12502912d2) 117469184 kh ai aQ)&&(chkTr (unpackSw 0x71989f28740d101593) nr kY ai aY))&&(chkTr (unpackSw 0x7938563527d84e41cc04665e897815) 596377600 nr ai aY))&&(aY.all (fun a=>ai.contains a))))&&((((chkTr (unpackSw 0x1933130431d53494cf65b7e120f3952563d62974172d8458) nY kh ai aQ)&&(chkTr (unpackSw 0x31f3e23617cf4d51c904365b46440f8a159528910371b3a1) 620908544 nr ai aY))&&(chkTr (unpackSw 0x60d3130132496cf3d58610db54328c7124188a411e58669538375844664e354054) 630456320 nH ai a5))&&(checkNodeS 596523200 25165952 571357248 134217727 mz 2145 6 fd))))&&(((((((checkNodeS h5 ma lA jq jx 2373582997796 9 fe)&&(ai.all (fun a=>a==mw||au.contains a)))&&(ai.all (fun a=>a==h8||aE.contains a)))&&(jv.all (fun r=>[h8,kd,iD].contains r)))&&((((ai.all (fun a=>a==kd||aP.contains a))&&(ai.all (fun a=>a==iD||az.contains a)))&&(chkTr (unpackSw 0x74e5cf2cd1518d06942130978167022818846e025f608) h5 h5 ae dk))&&(dk.all (fun a=>ai.contains a))))&&((((chkTr (unpackSw 0x5884cb54a5074895cc10b0480ca08900714c29a1dd25c21919b2de41d35a3dc39b31945e89a7dd85c81979b8de) kK ix ae aI)&&(chkTr (unpackSw 0x20b28718c39d35a3dc41931e45b0851010065194da55c59e49b5dd69e71e61e82389f7a4) mv ko ae bl))&&(checkNodeS lB 282148992 638201088 gQ g3 39234185378 9 ff))&&(chkTr (unpackSw 0x88b8cc78784a8097c8) 385971648 ic ae bW)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Ea:T gR aH 14 [63,kd,h8,iD,iJ,hE,hB,hC,iE,g3]:=killP (G (G (G jH))) ts
lemma Eb:T gR cm 14 [mw,kd,h8,iD,iJ,hE,hB,hC,iE,g3]:=killP (H (G (G jH))) (Z (F (G (G jH))) pA)
lemma Ec:T gR aj 14 [63,mw,kd,h8,iD,iJ,hE,hB,hC,iE,g3]:=killP (I (G (G jH))) pA
lemma Ed:T gR aZ 14 [63,mw,kd,h8,iD,hE,hB,hC,hI,g3]:=killP (G (H (G jH))) (Z (F (H (G jG))) py)
lemma xS:X oW af 9:=O (H (H (G jH))) (E px J) (by decide +kernel)
lemma q2:X 49073541165 ao 9:=U _ (F (H (G jH))) (Z (I (H (G jH))) xS)
lemma xT:X 46892318763 ao 8:=U _ (G (F (G jH))) (Z (F (G (H jF))) p7)
lemma xU:X lY ao 8:=U _ (H (F (G jH))) (Z (F (F (G jH))) px)
lemma xV:X 11995754507 ao 8:=U _ (I (F (G jH))) (Z (F (F (G jH))) px)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tu:X nq ao 11:=O (G (I (G jH))) (E q2 (E p7 (E xT (E sS (E xU (E xV J)))))) (by decide +kernel)
lemma Ee:T gR a9 14 [63,mw,kd,h8,iJ,hE,hB,hC,hI,g3]:=killP (H (I (G jH))) (Z (H (I (H jA))) tu)
lemma Ef:T gR aC 14 [63,mw,kd,iD,iJ,hE,hB,hC,hI,g3]:=killP (F (I (G jH))) (Z (I (I (G jH))) py)
lemma Eg:T gR cn 14 [63,mw,h8,iD,iJ,hE,hB,hC,hI,g3]:=killP (G (G (H jH))) (Z (H (G (H jH))) py)
lemma q3:X jR ai 6:=U _ (F (G (H jH))) (Z (G (H (G jy))) qc)
lemma tv:X ms ai 6:=U _ (I (G (H jH))) (Z (G (H (H jH))) q3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tw:X h5 au 10:=O (H (H (H jH))) (E pM (E (Z (I (H (G jy))) nS) (E th (E te (E (Z (G (F (G jy))) tv) J))))) (by decide +kernel)
lemma yF:T iq au 11 []:=N (F (H (H jH))) (E tw J) (by decide +kernel)
lemma xW:X mv aJ 7:=U _ (I (H (H jH))) (Z (F (H (I jE))) p6)
lemma xX:X ly aJ 7:=U _ (G (F (H jH))) (Z (F (H (I jE))) p6)
lemma xY:X ko aJ 7:=U _ (H (F (H jH))) (Z (F (H (I jE))) p6)
lemma xZ:X lB aJ 10:=O (F (F (H jH))) (E xW (E xX (E xY (E sN J)))) (by decide +kernel)
lemma yD:T iq aJ 11 iQ:=N (I (F (H jH))) (E xZ J) (by decide +kernel)
lemma yB:T iq aH 11 g7:=N (G (I (H jH))) (E ts J) (by decide +kernel)
lemma x8:X 29120 ad 4:=U _ (H (I (H jH))) (Z (G (F (G jA))) oo)
lemma x9:X 100688256 ae 4:=U _ (F (I (H jH))) (Z (F (H (G jA))) r7)
lemma ya:X n1 ae 4:=U _ (I (I (H jH))) (Z (G (F (G jA))) oo)
lemma tx:X ms INP_ALL 5:=U _ (G (G (F jH))) (Y 922 om)
lemma yb:X m2 ad 6:=O (H (G (F jH))) (E (Y 3839 tx) J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yc:X h5 aq 10:=O (F (G (F jH))) (E (Z (G (H (H jA))) nS) (E (Z (H (H (H jA))) x8) (E pN (E rM (E (Z (H (H (H jA))) r8) (E (Z (G (H (H jA))) x9) (E (Z (G (H (H jA))) ya) (E (Z (G (H (H jA))) pk) (E (Z (H (H (H jA))) yb) J))))))))) (by decide +kernel)
lemma yz:T iq aq 11 g9:=N (F (H (H jH))) (E yc J) (by decide +kernel)
lemma yx:T iq aN 11 g2:=N (G (I (H jH))) (E tj J) (by decide +kernel)
lemma ty:X ms az 7:=U _ (I (G (F jH))) (Z (G (G (F jA))) qv)
lemma yp:T h5 az 9 []:=N (G (H (F jH))) (E ty J) (by decide +kernel)
lemma yn:T h5 aP 9 h7:=N (H (H (F jH))) (E pL J) (by decide +kernel)
lemma yd:X nZ aE 7:=U _ (F (H (F jH))) (Z (H (G (I jB))) pL)
lemma yl:T h5 aE 9 mx:=N (I (H (F jH))) (E yd J) (by decide +kernel)
lemma yj:T h5 au 9 jv:=N (H (H (F jH))) (E pM J) (by decide +kernel)
lemma ye:X 117469184 ai 4:=U _ (G (F (F jH))) (Z (F (F (G jA))) oq)
lemma tz:X nr ai 4:=U _ (H (F (F jH))) (Z (H (I (F jC))) pT)
lemma tA:X 596377600 ai 4:=U _ (F (F (F jH))) (Z (I (F (F jH))) tz)
lemma yf:X nY ai 4:=U _ (G (I (F jH))) (Z (F (F (G jA))) oq)
lemma yg:X 620908544 ai 4:=U _ (H (I (F jH))) (Z (I (F (F jH))) tz)
lemma yh:X 630456320 ai 4:=U _ (F (I (F jH))) (Z (F (I (G jC))) pj)
lemma yi:X 596523200 ai 6:=O (I (I (F jH))) (E tA (E ti J)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yk:T h5 ai 9 mI:=N (G (G (I jH))) (E ye (E tA (E yf (E yg (E yh (E tv (E yi J))))))) (by decide +kernel)
lemma ym:T h5 ai 9 jv:=B mw (H (G (I jH))) yj yk
lemma yo:T h5 ai 9 mx:=B h8 (F (G (I jH))) yl (rootFree_reqMono (I (G (I jH))) ym)
lemma yq:T h5 ai 9 h7:=B kd (G (H (I jH))) yn yo
lemma yr:T h5 ai 9 []:=B iD (H (H (I jH))) yp yq
lemma yu:X h5 ai 9:=subRefuteFrom_of_rootFree yr
lemma yv:X h5 ae 9:=U _ (F (H (I jH))) (Z (I (H (I jH))) yu)
lemma tB:X kK ae 6:=U _ (G (F (I jH))) (Z (G (I (H jB))) nE)
lemma tC:X mv ae 6:=U _ (H (F (I jH))) (Z (F (F (G jD))) nS)
lemma q4:X lB ae 9:=O (F (F (I jH))) (E tB (E ox (E q1 (E tC (E nS (E pk J)))))) (by decide +kernel)
lemma yw:X 385971648 ae 8:=U _ (I (F (I jH))) (Z (I (F (I jC))) r5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jI:((((((((((checkNodeS iq mt mu ig kx 0x9a69249249228a2861 11 fg)&&(ae.all (fun a=>a==g3||aN.contains a)))&&(iO.all (fun r=>[g3,hE,hB,hC,hI].contains r)))&&(ae.all (fun a=>a==hC||aq.contains a)))&&((((g2.all (fun r=>[hC,hE,hB,hI].contains r))&&(ae.all (fun a=>a==hI||aH.contains a)))&&(ae.all (fun a=>a==hB||aJ.contains a)))&&(ae.all (fun a=>a==hE||au.contains a))))&&((((chkTr (unpackSw lS) uL iq ae b7)&&(b7.all (fun a=>ae.contains a)))&&(chkKill uL 11 14 aX))&&(chkKill kz 11 14 co)))&&((((co.all (fun a=>ao.contains a))&&(chkKill nq 11 14 ao))&&(chkKill lO 10 14 aR))&&(chkKill g5 11 14 aB)))&&(((((((chkKill gX 10 14 ap)&&(chkTr (unpackSw mO) oX k7 ad bE))&&(bE.all (fun a=>ak.contains a)))&&(chkKill oX 11 14 aM))&&((((aM.all (fun a=>ad.contains a))&&(chkKill gU 10 14 aq))&&(chkKill lR 10 14 aD))&&(chkKill g5 11 14 ad)))&&((((chkTr (unpackSw 0x58254852048e5da1040480ca0a201015c28a2231912dd4223603e33a132145b81f8d971c699) kT je ah ax)&&(chkTr (unpackSw 0x5944da5425204885ce10205c0a200a15029a1dd25c22319a2d142035b3e23a132346189d7d985c81f79a8dd71b65e) 28353495040 je ah ax))&&(chkTr (unpackSw 0x808e0da11416020d2592932df3133543913dd4174634994da51d55c59c5e269c761823863) ns l7 ah bg))&&(chkTr (unpackSw j7) nj iA ah ay)))&&((((chkTr (unpackSw ib) 25087967232 j3 ah b8)&&(b8.all (fun a=>ah.contains a)))&&(chkTr (unpackSw kw) jR im af a6))&&(checkNodeS la 8604712993 52613746712 gZ g3 37086701730 9 fh))))&&(((((((chkTr (unpackSw 0x59c4c451048a5e211a08e00816029920d2df41d35a3dc39d31946389b7da85c81d7998dd71e) mb la ah b9)&&(b9.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x51981f20738d6930814da59d55c5de) md mb ah dl))&&(dl.all (fun a=>ah.contains a)))&&((((chkTr (unpackSw 0x2071d925f28d1812d339935a3e041a30245408105b0e111915551f4dc5625a04a15e265d6e3760864) 3271557312 58240 INP_ALL c7)&&(checkNodeS n7 6291458 524312 511 0 0 3 []))&&(chkTr (unpackSw 0x58856050248e5da1090e100f15b2631912dd4233603e23a132245c85f8d96d9) mE n7 INP_ALL cp))&&(chkTr (unpackSw 0x8ce7c878281a89484845034a30439c4163c874864c6066887186ca1440470841130c72ca1c92955d64d5516) kU js ah aO)))&&((((chkTr (unpackSw kQ) 7518027776 nJ ah bV)&&(chkTr (unpackSw j7) kW i8 ah aw))&&(chkTr (unpackSw 0x808e0da1141601891ce20f25b2952e130f3d941345f49b4da51955c59c5e26dd7637a1863) jS l7 ah bg))&&(chkTr (unpackSw kQ) ni jS ah dm)))&&((((dm.all (fun a=>ah.contains a))&&(chkTr (unpackSw iS) 255591360 j3 ah b8))&&(checkNodeS hV lc lH gQ jo 9159108566600037 9 fj))&&(checkNodeS kA 11164188800 22650029888 h6 jn 0x218618a49269a69a2 11 fk))))&&(((((((chkKill kA 11 14 aG)&&(chkKill kA 11 14 cq))&&(cq.all (fun a=>ah.contains a)))&&(chkKill kA 11 14 aU))&&((((chkTr (unpackSw 0x5914ce55050f48d5d211104e0d008f00d152) oY kA ah dn)&&(dn.all (fun a=>ah.contains a)))&&(chkKill oY 11 14 bI))&&(bI.all (fun a=>ah.contains a))))&&((((chkKill kA 11 14 aJ)&&(aJ.all (fun a=>ah.contains a)))&&(chkKill l9 11 14 cr))&&(cr.all (fun a=>af.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yy:T iq ae 11 iO:=N (G (G (G jI))) (E yv (E q4 (E qr (E qt (E yw (E nS (E tB (E ox (E q1 (E tC (E pk (E tr J)))))))))))) (by decide +kernel)
lemma yA:T iq ae 11 g2:=B g3 (H (G (G jI))) yx (rootFree_reqMono (F (G (G jI))) yy)
lemma yC:T iq ae 11 g9:=B hC (I (G (G jI))) yz (rootFree_reqMono (G (H (G jI))) yA)
lemma yE:T iq ae 11 g7:=B hI (H (H (G jI))) yB (rootFree_reqMono (F (F (I jF))) yC)
lemma yG:T iq ae 11 iQ:=B hB (F (H (G jI))) yD (rootFree_reqMono (H (H (G jE))) yE)
lemma yH:T iq ae 11 []:=B hE (I (H (G jI))) yF yG
lemma tD:X iq ae 11:=subRefuteFrom_of_rootFree yH
lemma tE:X uL ae 11:=U _ (G (F (G jI))) (Z (H (F (G jI))) tD)
lemma Eh:T gR aX 14 [63,kd,h8,iD,iJ,hE,hB,hC,hI,g3]:=killP (F (F (G jI))) (Z (I (G (H jC))) tE)
lemma Ei:T gR co 14 [mw,kd,h8,iD,iJ,hE,hB,hC,hI,g3]:=killP (I (F (G jI))) (Z (G (I (G jI))) py)
lemma Ej:T gR ao 14 [63,mw,kd,h8,iD,iJ,hE,hB,hC,hI,g3]:=killP (H (I (G jI))) tu
lemma Ek:T gR aR 14 [63,mw,kd,h8,iD,hE,hB,iE,hI,g3]:=killP (F (I (G jI))) se
lemma El:T gR aB 14 [63,mw,kd,h8,iJ,hE,hB,iE,hI,g3]:=killP (I (I (G jI))) (Z (H (I (H jC))) qa)
lemma Em:T gR ap 14 [63,mw,kd,iD,iJ,hE,hB,iE,hI,g3]:=killP (G (G (H jI))) sp
lemma yI:X oX ad 11:=U _ (H (G (H jI))) (Z (F (G (H jI))) qb)
lemma En:T gR aM 14 [63,mw,h8,iD,iJ,hE,hB,iE,hI,g3]:=killP (I (G (H jI))) (Z (G (H (H jI))) yI)
lemma Eo:T gR aq 14 [63,kd,h8,iD,iJ,hE,hB,iE,hI,g3]:=killP (H (H (H jI))) sd
lemma Ep:T gR aD 14 [mw,kd,h8,iD,iJ,hE,hB,iE,hI,g3]:=killP (F (H (H jI))) sk
lemma Er:T gR ad 14 [63,mw,kd,h8,iD,iJ,hE,hB,iE,hI,g3]:=killP (I (H (H jI))) qa
lemma yQ:X kT ah 4:=U _ (G (F (H jI))) (Z (G (G (H jB))) mU)
lemma yR:X 28353495040 ah 4:=U _ (H (F (H jI))) (Z (G (G (H jB))) mU)
lemma yS:X ns ah 6:=U _ (F (F (H jI))) (Z (I (F (H jy))) oy)
lemma yT:X nj ah 6:=U _ (I (F (H jI))) (Z (F (H (F jA))) mG)
lemma yU:X 25087967232 ah 8:=U _ (G (I (H jI))) (Z (H (I (H jI))) ov)
lemma yJ:X jR af 6:=U _ (F (I (H jI))) (Z (H (G (H jC))) on)
lemma tF:X la af 9:=O (I (I (H jI))) (E tn (E tm (E oy (E yJ (E on (E rX J)))))) (by decide +kernel)
lemma tG:X mb ah 9:=U _ (G (G (F jI))) (Z (H (G (F jI))) tF)
lemma yV:X md ah 9:=U _ (F (G (F jI))) (Z (I (G (F jI))) tG)
lemma yK:X 3271557312 INP_ALL 3:=U _ (G (H (F jI))) (Y 902 td)
lemma q5:X n7 INP_ALL 3:=O (H (H (F jI))) J (by decide +kernel)
lemma tI:X mE INP_ALL 3:=U _ (F (H (F jI))) (Y 1673 q5)
lemma yL:X kU ah 4:=U _ (I (H (F jI))) (Z (G (H (G jB))) nP)
lemma yM:X 7518027776 ah 4:=U _ (G (F (F jI))) (Z (I (I (F jC))) qq)
lemma yN:X kW ah 4:=U _ (H (F (F jI))) (Z (F (H (G jB))) mF)
lemma tH:X jS ah 6:=U _ (F (F (F jI))) (Z (I (F (H jy))) oy)
lemma yO:X ni ah 6:=U _ (I (F (F jI))) (Z (G (I (F jI))) tH)
lemma yP:X 255591360 ah 8:=U _ (H (I (F jI))) (Z (H (I (H jI))) ov)
lemma yW:X hV ah 9:=O (F (I (F jI))) (E (Y 3967 yK) (E (Y 3967 tI) (E qq (E yL (E yM (E yN (E yO (E tH (E yP J))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pB:X kA ah 11:=O (I (I (F jI))) (E ov (E sO (E sP (E yQ (E yR (E yS (E yT (E yU (E yV (E tG (E yW J))))))))))) (by decide +kernel)
lemma Es:T gR aG 14 [63,mw,kd,h8,iD,hE,hC,iE,hI,g3]:=killP (G (G (I jI))) (Z (H (F (G jG))) pB)
lemma Et:T gR cq 14 [63,mw,kd,h8,iJ,hE,hC,iE,hI,g3]:=killP (H (G (I jI))) (Z (F (G (I jI))) pB)
lemma Eu:T gR aU 14 [63,mw,kd,iD,iJ,hE,hC,iE,hI,g3]:=killP (I (G (I jI))) (Z (I (H (H jF))) pB)
lemma yX:X oY ah 11:=U _ (G (H (I jI))) (Z (H (H (I jI))) pB)
lemma Ev:T gR bI 14 [63,mw,h8,iD,iJ,hE,hC,iE,hI,g3]:=killP (F (H (I jI))) (Z (I (H (I jI))) yX)
lemma Ew:T gR aJ 14 [63,kd,h8,iD,iJ,hE,hC,iE,hI,g3]:=killP (G (F (I jI))) (Z (H (F (I jI))) pB)
lemma Ex:T gR cr 14 [mw,kd,h8,iD,iJ,hE,hC,iE,hI,g3]:=killP (F (F (I jI))) (Z (I (F (I jI))) qZ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jJ:((((((((((chkTr (unpackSw 0x5904c451c48a5e210e09a00816028f1da25c21b19b2e139d31d46381e79e699) hW la ah b9)&&(chkTr (unpackSw 0x5884ce54252048e5da10a0500a201015c1d12231912dd34d39f4597df8db659) nt ku ah bd))&&(checkNodeS gR me mf g0 jZ 9849189 14 fl))&&(chkTr (unpackSw jh) g5 g5 ai bE))&&((((chkKill g5 11 14 aF)&&(aF.all (fun a=>ai.contains a)))&&(chkKill g5 11 14 az))&&(az.all (fun a=>ai.contains a))))&&((((chkKill g5 11 14 aE)&&(aE.all (fun a=>ai.contains a)))&&(chkTr (unpackSw 0x51b55c5d98df2c775344d1414da59d) oZ k9 aP dp))&&(dp.all (fun a=>aT.contains a))))&&((((chkKill oZ 11 14 aP)&&(chkKill h5 10 14 au))&&(chkKill g5 11 14 bu))&&(bu.all (fun a=>ai.contains a))))&&(((((((chkKill g5 11 14 ai)&&(chkTr (unpackSw 0x2e41642210a12a31232620e219f01f1e0060) o0 iq ag b7))&&(chkKill o0 11 14 ag))&&(chkTr (unpackSw 0xa206016401f0e112369c39051620a) jP jP ag bx))&&((((chkTr (unpackSw 0xa406015f0220e112381f8e269264e74d6106cf71138d4505185d349620c2c718a) 6442475526 nm ag bv)&&(bv.all (fun a=>af.contains a)))&&(checkNodeS mg 10737467398 4294975496 mW mB 141474 7 fm))&&(chkTr (unpackSw 0x2071cb2473813453c340230444609905d0db11a01c15e51b4dd55c59a4995de69f6636e17206227648227e385f) mr mg aK dq)))&&((((dq.all (fun a=>aG.contains a))&&(checkNodeS gX i7 iR gQ 32 33 9 dr))&&(checkNodeS mr 290455557 67371024 mW 32 34 7 fn))&&(chkTr (unpackSw 0x52221f3a06a30a44c47e41c134264504658a89f28740170710c4907a418d3066010122503c46c40d82d2746) 31146115101 kX aE bT)))&&((((checkNodeS gX i7 iR gQ 32 32 9 fo)&&(checkNodeS gX i7 iR gQ 32 33 9 fp))&&(chkTr (unpackSw 0x19f2611e22202e42a36016c364468274670549f5604e15225e45a33013c2343384446405) lU jS INP_ALL bS))&&(checkNodeS gX i7 iR gQ g3 39268006180 9 fq))))&&(((((((jl.all (fun r=>[iE,hE,hC,hI].contains r))&&(chkTr (unpackSw lX) iT gX an ca))&&(ca.all (fun a=>ac.contains a)))&&(chkTr (unpackSw m3) iT iT al ca))&&((((ca.all (fun a=>an.contains a))&&(chkTr (unpackSw 0x5904ce55150f48d5d210428a8a271c) n2 gU INP_ALL c0))&&(chkTr (unpackSw 0x69e3133d639835445541720c824086) uM n2 INP_ALL ds))&&(chkTr (unpackSw 0x5914c555152348b5dd10e0ce0a000815a2901ce2512221912dc40f3603e33a132245b89b7da85d82479c8de6db61e) jg jf aT a3)))&&((((chkTr (unpackSw 0x75268f7116d060d64e) lu jg aS bJ)&&(bJ.all (fun a=>aT.contains a)))&&(checkNodeS gW iy iz gP 32 33 10 fr))&&(chkTr (unpackSw 0x58854252048e5da10b0480cb0a301115d28a2221902dc4223603e33a132145b89c7da85d82479b8de71c61e) jg jf aN a3)))&&((((checkNodeS gW iy iz gP 32 33 10 bO)&&(chkTr (unpackSw 0x7495db4432cf1558e168f50938920370859a40228e1148a06ca54a3c424460748730118164e4c83481c2) jg jc aL bo))&&(chkTr (unpackSw 0x74f5db4552c91438e169550f7115916d055060d48d64e4ce) jg jc aA bo))&&(chkTr (unpackSw ke) n8 ix INP_ALL bL))))&&(((((((chkTr (unpackSw 0x51882420c69239e08655786324b6d13dd0c564e4977a318b61d311005711) ly kI INP_ALL bQ)&&(chkTr (unpackSw 0x7c679e81288c85844c34531d39140b3d77466426026857086d40410881070d320b2554d3517) 12779568 js ak aO))&&(chkTr (unpackSw 0x50680c22469e3920985428482606da3ce0d448178758588b) 8915106 kq ak a8))&&(chkTr (unpackSw 0x8df44d7536546186957176d61412d81d41932152972565d3) oU lx INP_ALL bN))&&((((checkNodeS 13048896 12648448 400448 mW 0 0 3 [])&&(chkTr (unpackSw 0x5964d651810404408628a1ca20c4223633e03a431f4618a07e271c65c69e) nu 13048896 INP_ALL fs))&&(chkTr (unpackSw 0x51881220c3a469e0867ce89178d55886424c3d26de0c68d2) n9 nu INP_ALL dt))&&(chkTr (unpackSw 0x60850c51a41e02232612a22df3123913d149e4da51d55b59c5d961f6606a26e3721764823863) 53435633664 n9 INP_ALL cs)))&&((((checkNodeS nv 285278241 53150355472 il mB 141408 6 ft)&&(chkTr (unpackSw 0x8cc7c878980788a84b44c34830738940b3ca74c64860968770a6cb003104495596) ky nv INP_ALL du))&&(chkTr (unpackSw 0x51381f20768d3990816d05d38df2c775944d1414d37df1c764d359041711) nx ky INP_ALL dv))&&(chkTr (unpackSw 0x18961531b7a100348f6d63d671741768f395758458654354) o1 nx INP_ALL dw)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma tJ:X hW ah 9:=U _ (G (G (G jJ))) (Z (H (G (F jI))) tF)
lemma yY:X nt ah 8:=U _ (H (G (G jJ))) (Z (F (G (H jE))) os)
lemma Ey:T gR ah 14 iX:=N (F (G (G jJ))) (E ov (E qS (E tJ (E yY J)))) (by decide +kernel)
lemma pC:X g5 ai 11:=U _ (I (G (G jJ))) (Z (H (I (H jG))) qa)
lemma Ez:T gR aF 14 [63,mw,kd,h8,iD,hB,hC,iE,hI,g3]:=killP (G (H (G jJ))) (Z (H (H (G jJ))) pC)
lemma EA:T gR az 14 [63,mw,kd,h8,iJ,hB,hC,iE,hI,g3]:=killP (F (H (G jJ))) (Z (I (H (G jJ))) pC)
lemma EB:T gR aE 14 [63,mw,kd,iD,iJ,hB,hC,iE,hI,g3]:=killP (G (F (G jJ))) (Z (H (F (G jJ))) pC)
lemma yZ:X oZ aP 11:=U _ (F (F (G jJ))) (Z (I (F (G jJ))) tc)
lemma EC:T gR aP 14 [63,mw,h8,iD,iJ,hB,hC,iE,hI,g3]:=killP (G (I (G jJ))) yZ
lemma ED:T gR au 14 [63,kd,h8,iD,iJ,hB,hC,iE,hI,g3]:=killP (H (I (G jJ))) tw
lemma EE:T gR bu 14 [mw,kd,h8,iD,iJ,hB,hC,iE,hI,g3]:=killP (F (I (G jJ))) (Z (I (I (G jJ))) pC)
lemma EF:T gR ai 14 [63,mw,kd,h8,iD,iJ,hB,hC,iE,hI,g3]:=killP (G (G (H jJ))) pC
lemma y0:X o0 ag 11:=U _ (H (G (H jJ))) (Z (H (F (G jI))) tD)
lemma EG:T gR ag 14 [63,mw,kd,h8,iD,hE,hB,hC,iE,hI,g3]:=killP (F (G (H jJ))) y0
lemma y1:X jP ag 4:=U _ (I (G (H jJ))) (Z (F (G (G jB))) ql)
lemma y2:X 6442475526 ag 4:=U _ (G (H (H jJ))) (Z (H (H (H jJ))) qY)
lemma y3:X mg aG 7:=O (F (H (H jJ))) (E (Z (H (G (I jC))) y1) (E (Z (H (G (I jC))) nP) (E (Z (H (G (I jC))) y2) J))) (by decide +kernel)
lemma y4:X mr aK 7:=U _ (I (H (H jJ))) (Z (G (F (H jJ))) y3)
lemma zg:T gX aK 9 []:=N (H (F (H jJ))) (E y4 J) (by decide +kernel)
lemma y5:X mr ap 7:=O (F (F (H jJ))) (E (Z (H (F (H jD))) pX) J) (by decide +kernel)
lemma ze:T gX ap 9 km:=N (H (F (H jJ))) (E y5 J) (by decide +kernel)
lemma y6:X 31146115101 aE 8:=U _ (I (F (H jJ))) (Z (F (H (H jC))) rT)
lemma y9:T gX aE 9 ll:=N (G (I (H jJ))) (E y6 J) (by decide +kernel)
lemma y7:T gX aC 9 g8:=N (H (I (H jJ))) (E pU J) (by decide +kernel)
lemma pD:X lU INP_ALL 5:=U _ (F (I (H jJ))) (Y 754 pO)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y8:T gX ac 9 jl:=N (I (I (H jJ))) (E pX (E sV (E (Y 4087 oe) (E (Y 4087 pD) (E sU (E p0 J)))))) (by decide +kernel)
lemma zd:T gX ac 9 g8:=B iE (F (G (G jE))) y7 (rootFree_reqMono (G (G (F jJ))) y8)
lemma zf:T gX ac 9 ll:=B hE (F (H (G jE))) y9 zd
lemma zh:T gX ac 9 km:=B hC (I (I (H jF))) ze zf
lemma zi:T gX ac 9 []:=B hI (H (I (H jF))) zg zh
lemma tK:X gX ac 9:=subRefuteFrom_of_rootFree zi
lemma q6:X iT an 9:=U _ (H (G (F jJ))) (Z (F (G (F jJ))) tK)
lemma rg:X iT al 9:=U _ (I (G (F jJ))) (Z (G (H (F jJ))) q6)
lemma qd:X n2 INP_ALL 9:=U _ (H (H (F jJ))) (Y 1499 qR)
lemma rh:X uM INP_ALL 9:=U _ (F (H (F jJ))) (Y 983 qd)
lemma pE:X jg aT 8:=U _ (I (H (F jJ))) (Z (H (H (F jB))) ol)
lemma zj:X lu aS 8:=U _ (G (F (F jJ))) (Z (H (F (F jJ))) pE)
lemma zE:T gW aS 10 []:=N (F (F (F jJ))) (E zj J) (by decide +kernel)
lemma zk:X jg aN 8:=U _ (I (F (F jJ))) (Z (H (H (F jB))) ol)
lemma zC:T gW aN 10 h7:=N (G (I (F jJ))) (E zk J) (by decide +kernel)
lemma zA:T gW aT 10 mP:=N (G (I (F jJ))) (E pE J) (by decide +kernel)
lemma zl:X jg aL 8:=U _ (H (I (F jJ))) (Z (G (I (G jE))) pt)
lemma zy:T gW aL 10 jW:=N (G (I (F jJ))) (E zl J) (by decide +kernel)
lemma zm:X jg aA 8:=U _ (F (I (F jJ))) (Z (G (I (G jE))) pt)
lemma zw:T gW aA 10 kG:=N (G (I (F jJ))) (E zm J) (by decide +kernel)
lemma zr:X n8 INP_ALL 5:=U _ (I (I (F jJ))) (Y 1227 n4)
lemma qf:X ly INP_ALL 5:=U _ (G (G (I jJ))) (Y 922 om)
lemma zt:X 12779568 ak 4:=U _ (H (G (I jJ))) (Z (G (H (G jB))) nP)
lemma zu:X 8915106 ak 4:=U _ (F (G (I jJ))) (Z (H (I (G jA))) n5)
lemma zp:X oU INP_ALL 5:=U _ (I (G (I jJ))) (Y 3157 oh)
lemma zn:X 13048896 INP_ALL 3:=O (G (H (I jJ))) J (by decide +kernel)
lemma tL:X nu INP_ALL 3:=U _ (H (H (I jJ))) (Y 3150 zn)
lemma q7:X n9 INP_ALL 3:=U _ (F (H (I jJ))) (Y 874 tL)
lemma zo:X 53435633664 INP_ALL 3:=U _ (I (H (I jJ))) (Y 2382 q7)
lemma q8:X nv INP_ALL 6:=O (G (F (I jJ))) (E oh (E sv (E zo J))) (by decide +kernel)
lemma tM:X ky INP_ALL 6:=U _ (H (F (I jJ))) (Y 3189 q8)
lemma tN:X nx INP_ALL 6:=U _ (F (F (I jJ))) (Y 2855 tM)
lemma tO:X o1 INP_ALL 6:=U _ (I (F (I jJ))) (Y 883 tN)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK:((((((((((chkTr (unpackSw 0x31f5573e30c524b8516dd5183a408620c81269e360) o2 o1 INP_ALL fu)&&(chkTr (unpackSw 0x5824c55415044835c610e0510cd09000f15228e1d125020f18d2d23cd38d8a085f81f71a6d9699) 77843 n7 INP_ALL cp))&&(chkTr (unpackSw jk) 79059 ix INP_ALL bL))&&(checkNodeS lC 12648611 932944 gQ g3 37119727778 8 fv))&&((((chkTr (unpackSw 0x5914ce55050d4925cf08100620718c41d35a3dc39931e45b89d7da85c81b7998de69961e) n3 lC INP_ALL cb)&&(chkTr (unpackSw 0x8cc7c878980788b84a45e35a31b39941d3dc003495) 872631604 nv INP_ALL du))&&(checkNodeS gW iy iz gP jo 9999136540993828 10 fw))&&(ak.all (fun a=>a==h8||aA.contains a))))&&((((jU.all (fun r=>[h8,63,mw,kd,iD].contains r))&&(ak.all (fun a=>a==63||aL.contains a)))&&(ak.all (fun a=>a==kd||aT.contains a)))&&(jW.all (fun r=>[kd,mw,iD].contains r))))&&((((ak.all (fun a=>a==mw||aN.contains a))&&(ak.all (fun a=>a==iD||aS.contains a)))&&(chkTr (unpackSw 0x7555cf45b2c91438e168f50f7175916d655061348d6544ce) jc jg aB bJ))&&(checkNodeS gW iy iz gP 32 33 10 cc)))&&(((((((chkTr (unpackSw 0x7555c34492db14f8e168350f38320371458240829a10e8a06d65443ca2446134813071816424ce3421c2) jc jg aq bJ)&&(chkTr (unpackSw 0x74c44668938370859440229a10e8a06ca3c4607301) jc jc aD bo))&&(checkNodeS gW iy iz gP 32 33 10 b4))&&(chkTr (unpackSw mQ) 335626260 kH ad aW))&&((((chkTr (unpackSw 0x58f4c95555034a15db10e0480c908802015a2911d124f20e1a32dd41034f32245c8a27e28618d971c65c6db) 24966 i8 ad aw)&&(chkTr (unpackSw 0x8f05115200d0d010e81b7dd8de79985c89a68964b74c6076ca7085094cb5cc48754a588) mv ng INP_ALL cS))&&(chkTr (unpackSw 0x5824c55445064835c108100628e1d125021218f2cd38d3128a08247a471a69e61e) 13312050 iA INP_ALL bP))&&(chkTr (unpackSw 0x5955584981090480cc08b00a14724718c40f3d23128a18647a471b6de61e) 9963904 n7 INP_ALL cp)))&&((((checkNodeS rH 9437350 526592 mW 32 32 4 fx)&&(chkTr (unpackSw 0x58b4c556350b49d5d11090430e108b01b14f28826019a2ce4203613e23a331c46289a7db85f81d7998dc61e) 5857302 rH INP_ALL dx))&&(checkNodeS o3 13713446 663568 mD mz 2144 6 fy))&&(chkTr (unpackSw 0x50881420e3a069a0824ce7c858b88b29148778718d54a84a2505cc8cc2d2) nG mE INP_ALL fz)))&&((((chkTr (unpackSw jk) rI iA INP_ALL bP)&&(checkNodeS i0 mR oa gQ hY 0x8e29208618a2 8 fA))&&(checkNodeS jj qj oV gQ 32 33 8 fB))&&(chkTr (unpackSw 0x5834e154949b5cf1040620ca08901c15028a1e319d2d141036431e8a279a71c) 47256354860 o3 INP_ALL dy))))&&(((((((chkTr (unpackSw 0x5854c45425034815c62a31e226022119f2e44233603e23a131f4647e265c) o4 rH INP_ALL dx)&&(checkNodeS 48330178605 8601468965 39728709640 il mB 137313 6 fC))&&(checkNodeS jj qj oV gQ jZ 8796385 8 fD))&&(ac.all (fun a=>a==g3||aA.contains a)))&&((((chkTr (unpackSw lD) j8 jj ac dz)&&(dz.all (fun a=>ac.contains a)))&&(chkTr (unpackSw ld) j8 j8 ad dA))&&(dA.all (fun a=>ac.contains a))))&&((((chkTr (unpackSw mQ) jc lu INP_ALL cj)&&(checkNodeS gW iy iz gP hY 0x8a1864965962 10 fE))&&(ja.all (fun r=>[h8,63,mw,kd,iD,g3].contains r)))&&(ad.all (fun a=>a==kd||aM.contains a))))&&((((iZ.all (fun r=>[kd,mw,iD,g3].contains r))&&(chkTr (unpackSw 0xa404615e0180d210c7e48db79584f88968964c75d6176d170b38934b44c3143cb4084d85d75575871cc24b) m1 nm ak bv))&&(chkTr (unpackSw 0x75a5d444e2c81428e06da5543ce2480c286061a49430e1880027a0) 90134 m1 ah cd))&&(cd.all (fun a=>ak.contains a)))))&&(((((((chkTr (unpackSw kb) i8 m1 ah cd)&&(chkTr (unpackSw 0x74e5da4542c21488e069450e39a20808282071a59440e2821088a06ce55a3d42480c286061448e31a1820087a0) 91520 uE ah bY))&&(bY.all (fun a=>ak.contains a)))&&(chkTr (unpackSw 0x31478e4a018200861a3d78515632450cb6dd3607d44638d75d12cb14575d285395815203) ly im ah bG))&&((((chkTr (unpackSw 0x5884ce54e5024a05da10904f0cf02115b1d12511a32dd35032245c7e28d965c) rI iA ah ay)&&(chkTr (unpackSw 0x5954c954352149b5cf12104b0e10a301d1512a31ca26122219c2d040f3503cf3a431e8a27e179a71b65c6db) mJ j4 ah b2))&&(checkNodeS i0 mR oa gQ hY 0x8628a2924921 9 fF))&&(chkTr (unpackSw 0x4cb5455114a35dd04a09002215c20e1a02da32145b8d9) lB lB ah ce)))&&((((ce.all (fun a=>ae.contains a))&&(checkNodeS gW iy iz gP mz mz 10 fG))&&(chkTr (unpackSw 0x59d4c555151d48b5e311a0ce09a00816029e1e025222318c2e441c39c31246289b7da85c81d79b8dd71969e) n3 j6 aj bF))&&(chkTr (unpackSw lD) j8 jj af b6)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma qe:X o2 INP_ALL 6:=U _ (G (G (G jK))) (Y 875 tO)
lemma zq:X 77843 INP_ALL 3:=U _ (H (G (G jK))) (Y 1673 q5)
lemma tP:X 79059 INP_ALL 5:=U _ (F (G (G jK))) (Y 1227 n4)
lemma oz:X lC INP_ALL 8:=O (I (G (G jK))) (E zp (E n4 (E qe (E nM (E zq (E tP J)))))) (by decide +kernel)
lemma zv:X n3 INP_ALL 8:=U _ (G (H (G jK))) (Y 3279 oz)
lemma tQ:X 872631604 INP_ALL 6:=U _ (H (H (G jK))) (Y 3189 q8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zx:T gW ak 10 jU:=N (F (H (G jK))) (E (Y 2047 zr) (E (Y 2047 qf) (E (Y 2047 nM) (E nQ (E zt (E zu (E (Y 2047 ot) (E (Y 2047 zv) (E (Y 2047 tQ) J))))))))) (by decide +kernel)
lemma zz:T gW ak 10 kG:=B h8 (I (H (G jK))) zw (rootFree_reqMono (G (F (G jK))) zx)
lemma zB:T gW ak 10 jW:=B 63 (H (F (G jK))) zy zz
lemma zD:T gW ak 10 mP:=B kd (F (F (G jK))) zA (rootFree_reqMono (I (F (G jK))) zB)
lemma zF:T gW ak 10 h7:=B mw (G (I (G jK))) zC zD
lemma AV:T gW ak 10 []:=B iD (H (I (G jK))) zE zF
lemma zG:X jc aB 8:=U _ (F (I (G jK))) (Z (H (F (F jJ))) pE)
lemma z7:T gW aB 10 ii:=N (I (I (G jK))) (E zG J) (by decide +kernel)
lemma zH:X jc aq 8:=U _ (G (G (H jK))) (Z (H (F (F jJ))) pE)
lemma z5:T gW aq 10 ir:=N (I (I (G jK))) (E zH J) (by decide +kernel)
lemma z3:T gW aM 10 kB:=N (I (I (G jK))) (E pt J) (by decide +kernel)
lemma zI:X jc aD 8:=U _ (H (G (H jK))) (Z (G (I (G jE))) pt)
lemma zY:T gW aD 10 iZ:=N (I (I (G jK))) (E zI J) (by decide +kernel)
lemma zW:T gW ap 10 jz:=N (F (G (H jK))) (E qH J) (by decide +kernel)
lemma zR:X 335626260 ad 4:=U _ (I (G (H jK))) (Z (G (F (G jB))) nQ)
lemma zS:X 24966 ad 4:=U _ (G (H (H jK))) (Z (F (H (G jB))) mF)
lemma zT:X mv INP_ALL 5:=U _ (H (H (H jK))) (Y 1457 p3)
lemma zK:X 13312050 INP_ALL 5:=U _ (F (H (H jK))) (Y 1419 pg)
lemma zJ:X 9963904 INP_ALL 3:=U _ (I (H (H jK))) (Y 1673 q5)
lemma tR:X rH INP_ALL 4:=O (G (F (H jK))) (E zJ J) (by decide +kernel)
lemma tS:X 5857302 INP_ALL 4:=U _ (H (F (H jK))) (Y 2443 tR)
lemma q9:X o3 INP_ALL 6:=O (F (F (H jK))) (E zK (E tS J)) (by decide +kernel)
lemma zL:X nG INP_ALL 3:=U _ (I (F (H jK))) (Y 426 tI)
lemma tT:X rI INP_ALL 5:=U _ (G (I (H jK))) (Y 1419 pg)
lemma zU:X i0 INP_ALL 8:=O (H (I (H jK))) (E pK (E pg (E q9 (E ph (E nM (E zL (E tT (E tS J)))))))) (by decide +kernel)
lemma zN:T jj aA 8 []:=N (F (I (H jK))) (E sn J) (by decide +kernel)
lemma rb:X 47256354860 INP_ALL 6:=U _ (I (I (H jK))) (Y 3469 q9)
lemma ra:X o4 INP_ALL 4:=U _ (G (G (F jK))) (Y 2443 tR)
lemma zM:X 48330178605 ac 6:=O (H (G (F jK))) (E qw (E qG (E (Y 4087 ra) J))) (by decide +kernel)
lemma zO:T jj ac 8 ii:=N (F (G (F jK))) (E (Y 4087 rb) (E qG (E qw (E zM J)))) (by decide +kernel)
lemma zP:T jj ac 8 []:=B g3 (I (G (F jK))) zN zO
lemma zQ:X jj ac 8:=subRefuteFrom_of_rootFree zP
lemma tU:X j8 ac 8:=U _ (G (H (F jK))) (Z (H (H (F jK))) zQ)
lemma zV:X j8 ad 8:=U _ (F (H (F jK))) (Z (I (H (F jK))) tU)
lemma tV:X jc INP_ALL 7:=U _ (G (F (F jK))) (Y 3227 ot)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zX:T gW ad 10 ja:=N (H (F (F jK))) (E (Y 3839 ou) (E zR (E zS (E qu (E (Y 3839 zT) (E (Y 3839 zU) (E zV (E (Y 3839 tV) J)))))))) (by decide +kernel)
lemma zZ:T gW ad 10 jz:=B h8 (G (F (F jD))) zW (rootFree_reqMono (F (F (F jK))) zX)
lemma z4:T gW ad 10 iZ:=B 63 (F (F (F jD))) zY zZ
lemma z6:T gW ad 10 kB:=B kd (I (F (F jK))) z3 (rootFree_reqMono (G (I (F jK))) z4)
lemma z8:T gW ad 10 ir:=B mw (G (I (F jE))) z5 z6
lemma AT:T gW ad 10 ii:=B iD (I (F (F jD))) z7 z8
lemma tW:X m1 ak 4:=U _ (H (I (F jK))) (Z (H (H (H jJ))) qY)
lemma z9:X 90134 ah 4:=U _ (F (I (F jK))) (Z (I (I (F jK))) tW)
lemma Aa:X i8 ah 4:=U _ (G (G (I jK))) (Z (I (I (F jK))) tW)
lemma Ab:X 91520 ah 4:=U _ (H (G (I jK))) (Z (F (G (I jK))) si)
lemma Ac:X ly ah 6:=U _ (I (G (I jK))) (Z (G (H (G jy))) qc)
lemma Ad:X rI ah 6:=U _ (G (H (I jK))) (Z (F (H (F jA))) mG)
lemma Ae:X mJ ah 7:=U _ (H (H (I jK))) (Z (H (H (H jD))) qy)
lemma tX:X i0 ah 9:=O (F (H (I jK))) (E (Y 3967 nM) (E z9 (E Aa (E Ab (E sQ (E Ac (E Ad (E Ae J)))))))) (by decide +kernel)
lemma Af:X lB ah 9:=U _ (I (H (I jK))) (Z (G (F (I jK))) q4)
lemma AR:T gW ah 10 lm:=N (H (F (I jK))) (E tX (E Af J)) (by decide +kernel)
lemma Ag:X n3 aj 9:=U _ (F (F (I jK))) (Z (H (F (F jG))) pw)
lemma tY:X j8 af 9:=U _ (I (F (I jK))) (Z (H (H (F jy))) tp)
abbrev rd:List St:=(Rq gW iy fQ INP_ALL ij gP 0x820820820820820820820 0x8a39a49258e49249228a2 10).flatMap (kidsL gW gP 0x820820820820820820820 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AD:(Rq gW iy fQ INP_ALL ij gP 0x820820820820820820820 0x8a39a49258e49249228a2 10).all (fun s=>!isGoalW iy s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AC:(rd.take 36).all (Fn gW iy iz gP 0x820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AB:(rd.drop 36).all (Fn gW iy iz gP 0x820820820820820820820 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jL:((((((((((chkTr (unpackSw ld) j8 j8 aj ce)&&(ce.all (fun a=>af.contains a)))&&(checkNodeS gW iy iz gP mz mz 10 fH))&&(checkNodeS i0 mR oa gQ 32 32 9 bO))&&((((chkTr (unpackSw jY) n8 mY bt ax)&&(checkNodeS i0 mR oa gQ 32 33 9 fI))&&(chkTr (unpackSw 0x71c75a69a1041420828a28e082028a2c820841044e38e5965d4514) 184549387 ml al bi))&&(chkTr (unpackSw 0x19c25a1d921b2de29d61a6da4965547848427c18038c68853023c1344383446405) oL kU al bv)))&&((((bv.all (fun a=>ae.contains a))&&(checkNodeS uN 150995079 100664136 gR mn 596523233 8 fJ))&&(chkTr (unpackSw jY) 224694 uN aM dB))&&(dB.all (fun a=>az.contains a))))&&((((checkNodeS i0 mR oa gQ 32 32 9 fK)&&(chkTr (unpackSw l6) 90134 i8 an aw))&&(chkTr (unpackSw jk) 24966 je an ax))&&(chkTr (unpackSw 0x5914d254e50f4905cd0460c60062911cd25220f18e2d03503cd3127e48647a465e6de61e) m1 i8 an aw)))&&(((((((chkTr (unpackSw ke) n8 ix an aI)&&(chkTr (unpackSw jk) rI iA an ay))&&(checkNodeS i0 mR oa gQ g3 37087234339 9 fL))&&(an.all (fun a=>a==hC||aM.contains a)))&&((((g1.all (fun r=>[hC,hB,hI,g3].contains r))&&(an.all (fun a=>a==hI||bt.contains a)))&&(i1.all (fun r=>[hI,hB,g3].contains r)))&&(an.all (fun a=>a==hB||bI.contains a))))&&((((an.all (fun a=>a==g3||aT.contains a))&&(checkNodeS gW iy iz gP 32 32 10 fM))&&(checkNodeS gW iy iz gP 32 32 10 fN))&&(checkNodeS gW iy iz gP 32 32 10 fO)))&&((((chkTr (unpackSw 0x1319431649761579805434a4cb6497cc09539c51d81e0d724b3d75456dd846417892158458) n1 kh ac aQ)&&(checkNodeS gW iy iz gP hY 0x8629649248a2 10 fP))&&(chkTr (unpackSw ke) 216372 rF INP_ALL cZ))&&(chkTr (unpackSw 0x7174176187a418c31e0064927548e02c845a1425ce6953956d63d6) 851968050 lx INP_ALL bN))))&&(((((((chkTr (unpackSw 0x219a1d921b25c29d2de30e4947a0) 647651328 n9 INP_ALL cs)&&(checkNodeS gW iy iz gP 0x820820820820820820820 0x8a39a49258e49249228a2 10 fQ))&&(ij.all (fun r=>[h8,63,mw,kd,hB,hC,hI,g3].contains r)))&&(INP_ALL.all (fun a=>a==kd||an.contains a)))&&((((g1.all (fun r=>[hI,hB,hC,g3].contains r))&&(INP_ALL.all (fun a=>a==g3||ak.contains a)))&&(chkTr (unpackSw mh) 58902405174 gW INP_ALL fR))&&(chkTr (unpackSw mM) 25082032151 n2 INP_ALL ds)))&&((((checkNodeS hV lc lH gQ 32 32 9 cL)&&(checkNodeS hV lc lH gQ 32 33 9 b3))&&(checkNodeS 204473088 137363456 67109632 511 0 0 3 []))&&(chkTr (unpackSw 0x5954d54958de89b7dd79a81985c15e11905b01d09a0dc71a65961b2891c918940f34f30f) 6544687104 kn ac a2)))&&((((chkTr (unpackSw 0x151933144966177980431d53434c46457c608f2045106918122566cb84c11229840658c7238a4764) mE nH ac a5)&&(checkNodeS kX 10874781824 4396155648 gR g3 36030003491 8 fS))&&(checkNodeS hV lc lH gQ 32 32 9 fT))&&(checkNodeS hV lc lH gQ jx 2375730477284 9 fU))))&&(((((((g6.all (fun r=>[hC,hE,hB,iE].contains r))&&(chkTr (unpackSw lX) mi hV an bw))&&(bw.all (fun a=>ac.contains a)))&&(chkTr (unpackSw 0x31b7a149518900360f3dc35a45e41d) mi mi al bw))&&((((bw.all (fun a=>an.contains a))&&(chkTr (unpackSw 0x59d4da55b51c4995de1230600e10a201f16424941d35a3dc39b31945e6db) ns iA al ay))&&(chkTr (unpackSw mO) k3 iT al dC))&&(dC.all (fun a=>al.contains a))))&&((((checkNodeS gR me mf g0 hY 0x9279248e4924 14 fV)&&(chkTr (unpackSw oC) ny k8 an b5))&&(checkNodeS hW le mj gZ 32 32 8 fW))&&(checkNodeS hW le mj gZ 32 32 8 fX)))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Ah:X j8 aj 9:=U _ (G (G (G jL))) (Z (H (G (G jL))) tY)
lemma AP:T gW aj 10 jX:=N (F (G (G jL))) (E Ag (E Ah J)) (by decide +kernel)
lemma Ay:T i0 aT 9 []:=N (I (G (G jL))) (E pE J) (by decide +kernel)
lemma Aw:T i0 bI 9 ii:=rootFree_of_subRefuteFrom _ (Z (I (H (I jI))) tX)
lemma Ai:X n8 bt 7:=U _ (G (H (G jL))) (Z (G (G (F jA))) qv)
lemma Au:T i0 bt 9 ln:=N (H (H (G jL))) (E Ai J) (by decide +kernel)
lemma Aj:X 184549387 al 4:=U _ (F (H (G jL))) (Z (F (F (G jB))) pI)
lemma Ak:X oL al 4:=U _ (I (H (G jL))) (Z (G (F (G jL))) qn)
lemma Al:X uN az 8:=O (H (F (G jL))) (E (Z (H (F (F jA))) sf) (E (Z (I (H (G jJ))) oq) (E (Z (H (F (F jA))) rU) (E (Z (H (F (F jA))) Aj) (E (Z (H (F (F jA))) Ak) J))))) (by decide +kernel)
lemma Am:X 224694 aM 8:=U _ (F (F (G jL))) (Z (I (F (G jL))) Al)
lemma As:T i0 aM 9 i1:=N (G (I (G jL))) (E Am J) (by decide +kernel)
lemma An:X 90134 an 4:=U _ (H (I (G jL))) (Z (F (H (G jB))) mF)
lemma Ao:X 24966 an 4:=U _ (F (I (G jL))) (Z (G (G (H jB))) mU)
lemma Ap:X m1 an 4:=U _ (I (I (G jL))) (Z (F (H (G jB))) mF)
lemma Aq:X n8 an 6:=U _ (G (G (H jL))) (Z (G (I (H jB))) nE)
lemma Ar:X rI an 6:=U _ (H (G (H jL))) (Z (F (H (F jA))) mG)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma At:T i0 an 9 g1:=N (F (G (H jL))) (E (Y 4091 qf) (E An (E Ao (E Ap (E Aq (E Ar J)))))) (by decide +kernel)
lemma Av:T i0 an 9 i1:=B hC (I (G (H jL))) As (rootFree_reqMono (G (H (H jL))) At)
lemma Ax:T i0 an 9 ln:=B hI (H (H (H jL))) Au (rootFree_reqMono (F (H (H jL))) Av)
lemma Az:T i0 an 9 ii:=B hB (I (H (H jL))) Aw Ax
lemma AA:T i0 an 9 []:=B g3 (G (F (H jL))) Ay Az
lemma tZ:X i0 an 9:=subRefuteFrom_of_rootFree AA
lemma AN:T gW an 10 g1:=N (H (F (H jL))) (E tZ J) (by decide +kernel)
lemma AL:T gW ae 10 iW:=N (F (F (H jL))) (E q4 J) (by decide +kernel)
lemma AJ:T gW af 10 iM:=N (I (F (H jL))) (E tY J) (by decide +kernel)
lemma rc:X n1 ac 4:=U _ (G (I (H jL))) (Z (F (F (G jA))) oq)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AH:T gW ac 10 iF:=N (H (I (H jL))) (E (Y 4087 ot) (E (Y 4087 nM) (E (Y 4087 pv) (E (Y 4087 pK) (E (Y 4087 qf) (E rc (E (Y 4087 ou) (E tU J)))))))) (by decide +kernel)
lemma AE:X 216372 INP_ALL 4:=U _ (F (I (H jL))) (Y 1355 qP)
lemma AF:X 851968050 INP_ALL 5:=U _ (I (I (H jL))) (Y 3157 oh)
lemma AG:X 647651328 INP_ALL 3:=U _ (G (G (F jL))) (Y 2382 q7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AI:T gW INP_ALL 10 ij:=N (H (G (F jL))) (E ou (E nM (E ot (E pv (E sY (E pK (E tT (E ph (E AE (E qN (E AF (E AG (E tQ (E tV J)))))))))))))) (expandR gW iy iz gP 0x820820820820820820820 7 (Rq gW iy fQ INP_ALL ij gP 0x820820820820820820820 0x8a39a49258e49249228a2 10) AD (all_first rd (Fn gW iy iz gP 0x820820820820820820820 9) 36 AC AB))
lemma AK:T gW INP_ALL 10 iF:=B h8 (G (H (I jF))) AH (rootFree_reqMono (F (G (F jL))) AI)
lemma AM:T gW INP_ALL 10 iM:=B 63 (F (H (I jF))) AJ AK
lemma AO:T gW INP_ALL 10 iW:=B mw (I (H (I jF))) AL AM
lemma AQ:T gW INP_ALL 10 g1:=B kd (I (G (F jL))) AN AO
lemma AS:T gW INP_ALL 10 jX:=B hI (H (F (I jF))) AP (rootFree_reqMono (G (H (F jL))) AQ)
lemma AU:T gW INP_ALL 10 lm:=B hB (I (F (I jF))) AR AS
lemma AW:T gW INP_ALL 10 ii:=B hC (F (G (I jF))) AT AU
lemma AX:T gW INP_ALL 10 []:=B g3 (H (H (F jL))) AV AW
lemma re:X gW INP_ALL 10:=subRefuteFrom_of_rootFree AX
lemma ri:X 58902405174 INP_ALL 10:=U _ (F (H (F jL))) (Y 3487 re)
lemma rj:X 25082032151 INP_ALL 9:=U _ (I (H (F jL))) (Y 983 qd)
lemma A9:T hV aC 9 []:=N (G (F (F jL))) (E sD J) (by decide +kernel)
lemma A7:T hV aU 9 kF:=N (H (F (F jL))) (E sC J) (by decide +kernel)
lemma A5:T hV aE 9 jp:=N (H (F (F jL))) (E qD J) (by decide +kernel)
lemma AY:X 204473088 ap 3:=O (F (F (F jL))) J (by decide +kernel)
lemma AZ:X 6544687104 ac 4:=U _ (I (F (F jL))) (Z (G (G (F jB))) oj)
lemma t0:X mE ac 4:=U _ (G (I (F jL))) (Z (F (I (G jC))) pj)
lemma A0:X kX ap 8:=O (H (I (F jL))) (E (Z (H (F (H jD))) rc) (E AY (E (Z (G (F (H jD))) oc) (E (Z (H (F (H jD))) AZ) (E (Z (H (F (H jD))) t0) (E (Z (H (F (H jD))) qL) J)))))) (by decide +kernel)
lemma A3:T hV ap 9 hX:=N (F (I (F jL))) (E A0 J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma A4:T hV ac 9 g6:=N (I (I (F jL))) (E p0 (E (Y 4087 pJ) (E (Y 4087 om) (E pp (E rc (E t0 (E qL J))))))) (by decide +kernel)
lemma A6:T hV ac 9 hX:=B hC (I (I (H jF))) A3 (rootFree_reqMono (G (G (I jL))) A4)
lemma A8:T hV ac 9 jp:=B hE (F (H (G jE))) A5 A6
lemma Ba:T hV ac 9 kF:=B hB (G (H (G jE))) A7 A8
lemma Bb:T hV ac 9 []:=B iE (F (G (G jE))) A9 Ba
lemma rf:X hV ac 9:=subRefuteFrom_of_rootFree Bb
lemma t1:X mi an 9:=U _ (H (G (I jL))) (Z (F (G (I jL))) rf)
lemma Bc:X mi al 9:=U _ (I (G (I jL))) (Z (G (H (I jL))) t1)
lemma Bd:X ns al 6:=U _ (H (H (I jL))) (Z (F (H (F jA))) mG)
lemma Be:X k3 al 9:=U _ (F (H (I jL))) (Z (I (H (I jL))) rg)
lemma EH:T gR al 14 iY:=N (G (F (I jL))) (E rg (E (Y 4079 rh) (E (Y 4079 qR) (E (Y 4079 ri) (E (Y 4079 rj) (E Bc (E Bd (E Be J)))))))) (by decide +kernel)
lemma t4:X ny an 7:=U _ (H (F (I jL))) (Z (F (G (I jG))) ta)
lemma Bo:T hW an 8 []:=N (F (F (I jL))) (E t4 J) (by decide +kernel)
lemma Bm:T hW ag 8 [kd]:=N (I (F (I jL))) (E qy J) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM:((((((((((chkTr (unpackSw 0x20a39008451669c822) o5 ko ae bl)&&(checkNodeS hW le mj gZ mz 2145 8 fY))&&(chkTr (unpackSw 0x7172971176187a419e31200c4867462d86541d40546952150956d62560d6) nc i2 INP_ALL cP))&&(chkTr (unpackSw mS) o5 kI INP_ALL bQ))&&((((checkNodeS hW le mj gZ mB 137378 8 fZ)&&(chkTr (unpackSw 0x6186d66936547557173153d639835445341718c20c7a4824006086) 45108169344 jS INP_ALL bS))&&(chkTr (unpackSw 0x5914ce54f51048d5d21230600e10a201f1642496db) 27917395584 iA INP_ALL bP))&&(chkTr (unpackSw 0x1a16223230204a425b3dd0da55e28f10e59208850c2c875a44e8e01425c2054) nz nx INP_ALL dw)))&&((((chkTr (unpackSw 0x64e69239e82451808620c61131d7a349700518b6d0) ny nz INP_ALL bw)&&(chkTr (unpackSw mT) o6 nu INP_ALL dt))&&(chkTr (unpackSw 0x51782320b69d3910854d77e31cb65d3510454977a318b61d311005) 60129775104 o6 INP_ALL f0))&&(checkNodeS hW le mj gZ jx 2509897345186 8 f1)))&&((((j0.all (fun r=>[h8,mw,kd,iJ].contains r))&&(INP_ALL.all (fun a=>a==iJ||ag.contains a)))&&(kC.all (fun r=>[iJ,kd].contains r)))&&(chkTr (unpackSw 0x59510328940f8a171b) lf hW INP_ALL dD)))&&(((((((chkTr (unpackSw 0x64e35469139782351d08520b61731d7a349100518b6d03d675d4518e35d71452cb711417) md lf INP_ALL f2)&&(chkTr (unpackSw o7) o8 md INP_ALL f3))&&(chkTr (unpackSw 0x71088d29210e58f6221a40204a174a1485c96444c3696) nA o8 INP_ALL f4))&&(chkTr (unpackSw 0x18c6183127a400649e6d6717695654) la nA INP_ALL dE))&&((((chkTr (unpackSw 0x7873d184b5572630c56dd7c88cc809) 55629840435 uM INP_ALL f5)&&(chkTr (unpackSw lT) 46903593664 hV ac bw))&&(chkTr (unpackSw lZ) 10918505 o2 INP_ALL dF))&&(chkTr (unpackSw l8) 44034165353 10918505 INP_ALL f6)))&&((((checkNodeS gR me mf g0 jn 0x279e49e3924925965 14 f7)&&(chkTr (unpackSw 0x5d25914ce48d50f55075271164e60d68f6d02d22911ce18d20f250) nl jf INP_ALL cR))&&(chkTr (unpackSw mh) l5 lC INP_ALL cb))&&(chkTr (unpackSw 0x5874df54150d5d910a06209015c1e32112dd36145b8da) 46182170667 lJ ai bA)))&&((((checkNodeS ji oR oS gP g3 37069928546 10 f8)&&(aF.all (fun a=>ag.contains a)))&&(checkNodeS ji oR oS gP 32 32 10 f9))&&(chkTr (unpackSw 0x809a0d410e16021925328d2df39d3d746351c5e2761) k9 ji ak dG))))&&(((((((dG.all (fun a=>ag.contains a))&&(checkNodeS gY iK iL gS 32 32 11 ga))&&(checkNodeS gY iK iL gS 32 32 11 dH))&&(chkTr (unpackSw iS) rG ix INP_ALL bL))&&((((chkTr (unpackSw 0x52182421f6a33a20a05648582536d73e40d45df8cc2c774b4531484e37cb1d965d35705d49f18d61101758b891705) o9 ky INP_ALL dv)&&(checkNodeS 46182173419 10747904163 35434269256 gZ jZ 8783970 8 gb))&&(chkTr (unpackSw 0x5904d654451c48a5e210e04409a00816028d1ca2192df35039d46389d7dc85a81b7998db69e) 28991141568 o2 INP_ALL dF))&&(checkNodeS pa le 52614282816 ig jZ 9054370 9 gc)))&&((((chkTr (unpackSw 0x5904c451c48a5e210e09a00816028d2192df39d46381e) 61218463353 pa ai dI)&&(dI.all (fun a=>ae.contains a)))&&(chkTr (unpackSw 0x5904c451c48a5e210e09a00816028d2192df39d46389d7da85c81b7998db69e) lg lC INP_ALL cb))&&(checkNodeS gY iK iL gS g3 37069662562 11 ge)))&&((((checkNodeS m2 26230784 604379456 mD 32 32 8 di)&&(chkTr (unpackSw 0x5944d555851810e04f0d209000d1512881c924c20c4203613e43a231f46389a7db85e81c7998dd71e65e6db69e) 26850100825 m2 bu dJ))&&(dJ.all (fun a=>az.contains a)))&&(checkNodeS gY iK iL gS 32 34 11 gf))))&&(((((((checkNodeS gY iK iL gS 32 33 11 dK)&&(aE.all (fun a=>ac.contains a)))&&(chkTr (unpackSw jk) lg j6 an bF))&&(checkNodeS gY iK iL gS 32 33 11 dL))&&((((aP.all (fun a=>an.contains a))&&(chkTr (unpackSw iS) nK lC INP_ALL cb))&&(chkTr (unpackSw 0x4518e35d72cb14575d) l3 o9 INP_ALL gg))&&(checkNodeS gY iK iL gS hY 0x9228e4925922 11 gh)))&&((((i9.all (fun r=>[kd,63,mw,h8,iJ,g3].contains r))&&(iG.all (fun r=>[h8,63,mw,iJ,g3].contains r)))&&(ai.all (fun a=>a==63||bu.contains a)))&&(ai.all (fun a=>a==iJ||aF.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma rk:X o5 ae 6:=U _ (G (G (G jM))) (Z (F (F (G jD))) nS)
lemma Bk:T hW ae 8 kC:=N (H (G (G jM))) (E ox (E rk J)) (by decide +kernel)
lemma rl:X nc INP_ALL 5:=U _ (F (G (G jM))) (Y 1268 sJ)
lemma t5:X o5 INP_ALL 5:=U _ (I (G (G jM))) (Y 922 om)
lemma Bi:T hW ac 8 kR:=N (G (H (G jM))) (E (Y 4087 rl) (E (Y 4087 t5) (E s8 J))) (by decide +kernel)
lemma rm:X 45108169344 INP_ALL 5:=U _ (H (H (G jM))) (Y 754 pO)
lemma Bf:X 27917395584 INP_ALL 5:=U _ (F (H (G jM))) (Y 1419 pg)
lemma t6:X nz INP_ALL 6:=U _ (I (H (G jM))) (Y 883 tN)
lemma Bg:X ny INP_ALL 6:=U _ (G (F (G jM))) (Y 1010 t6)
lemma t7:X o6 INP_ALL 3:=U _ (H (F (G jM))) (Y 874 tL)
lemma Bh:X 60129775104 INP_ALL 3:=U _ (F (F (G jM))) (Y 2854 t7)
lemma Bj:T hW INP_ALL 8 j0:=N (I (F (G jM))) (E rm (E rl (E Bf (E t5 (E qT (E Bg (E Bh J))))))) (by decide +kernel)
lemma Bl:T hW INP_ALL 8 kR:=B h8 (G (H (I jF))) Bi (rootFree_reqMono (G (I (G jM))) Bj)
lemma Bn:T hW INP_ALL 8 kC:=B mw (I (H (I jF))) Bk Bl
lemma Bp:T hW INP_ALL 8 [kd]:=B iJ (H (I (G jM))) Bm (rootFree_reqMono (F (I (G jM))) Bn)
lemma Bq:T hW INP_ALL 8 []:=B kd (I (G (F jL))) Bo Bp
lemma qg:X hW INP_ALL 8:=subRefuteFrom_of_rootFree Bq
lemma t8:X lf INP_ALL 8:=U _ (I (I (G jM))) (Y 3758 qg)
lemma t9:X md INP_ALL 8:=U _ (G (G (H jM))) (Y 2990 t8)
lemma rn:X o8 INP_ALL 8:=U _ (H (G (H jM))) (Y 1786 t9)
lemma pF:X nA INP_ALL 8:=U _ (F (G (H jM))) (Y 1782 rn)
lemma pG:X la INP_ALL 8:=U _ (I (G (H jM))) (Y 3701 pF)
lemma ub:X 55629840435 INP_ALL 9:=U _ (G (H (H jM))) (Y 2779 rh)
lemma Br:X 46903593664 ac 9:=U _ (H (H (H jM))) (Z (F (G (I jL))) rf)
lemma ua:X 10918505 INP_ALL 6:=U _ (F (H (H jM))) (Y 3151 qe)
lemma uc:X 44034165353 INP_ALL 6:=U _ (I (H (H jM))) (Y 2639 ua)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EI:T gR ac 14 iV:=N (G (F (H jM))) (E os (E ow (E (Y 4087 pG) (E (Y 4087 ub) (E rf (E tK (E (Y 4087 re) (E mG (E Br (E (Y 4087 uc) (E (Y 4087 tO) J))))))))))) (by decide +kernel)
lemma ud:X nl INP_ALL 7:=U _ (H (F (H jM))) (Y 1769 p4)
lemma ue:X l5 INP_ALL 8:=U _ (F (F (H jM))) (Y 3279 oz)
lemma ro:X 46182170667 ai 7:=U _ (I (F (H jM))) (Z (G (H (G jC))) pP)
lemma Bs:T ji aF 10 []:=N (G (I (H jM))) (E (Y 3999 p4) (E (Y 3999 pG) (E (Z (H (I (H jM))) pW) (E (Y 3999 ud) (E (Y 3999 ue) (E (Z (H (H (G jJ))) ro) J)))))) (by decide +kernel)
lemma Bt:T ji ag 10 iQ:=N (F (I (H jM))) (E qU J) (by decide +kernel)
lemma Bu:T ji ag 10 []:=B hE (G (F (I jC))) Bs Bt
lemma rp:X ji ag 10:=subRefuteFrom_of_rootFree Bu
lemma Bv:X k9 ak 10:=U _ (I (I (H jM))) (Z (G (G (F jM))) rp)
lemma B4:T gY ak 11 []:=N (H (G (F jM))) (E Bv J) (by decide +kernel)
lemma BK:T gY aF 11 ii:=N (F (G (F jM))) (E (Z (H (I (H jM))) rp) J) (by decide +kernel)
lemma uf:X rG INP_ALL 5:=U _ (I (G (F jM))) (Y 1227 n4)
lemma rq:X o9 INP_ALL 6:=U _ (G (H (F jM))) (Y 2855 tM)
lemma Bw:X 46182173419 ai 8:=O (H (H (F jM))) (E (Y 4031 uf) (E (Y 4031 rq) (E ro (E (Y 4031 uc) J)))) (by decide +kernel)
lemma ug:X 28991141568 INP_ALL 6:=U _ (F (H (F jM))) (Y 3151 qe)
lemma uh:X pa ae 9:=O (I (H (F jM))) (E (Y 4093 rq) (E rk (E ox (E (Y 4093 ug) J)))) (by decide +kernel)
lemma Bx:X 61218463353 ai 9:=U _ (G (F (F jM))) (Z (H (F (F jM))) uh)
lemma rr:X lg INP_ALL 8:=U _ (F (F (F jM))) (Y 3279 oz)
lemma BI:T gY au 11 kS:=N (I (F (F jM))) (E (Y 4029 oz) (E (Y 4029 n4) (E (Z (G (F (G jy))) Bw) (E (Z (G (F (G jy))) Bx) (E (Z (I (H (G jy))) uh) (E (Y 4029 rr) J)))))) (by decide +kernel)
lemma By:X m2 az 8:=O (G (I (F jM))) (E ty J) (by decide +kernel)
lemma Bz:X 26850100825 bu 8:=U _ (H (I (F jM))) (Z (F (I (F jM))) By)
lemma BG:T gY bu 11 kl:=N (I (I (F jM))) (E Bz J) (by decide +kernel)
lemma BE:T gY aE 11 j9:=N (G (G (I jM))) (E (Z (H (G (I jM))) pw) J) (by decide +kernel)
lemma ui:X lg an 9:=U _ (F (G (I jM))) (Z (H (F (F jG))) pw)
lemma BC:T gY aP 11 iG:=N (I (G (I jM))) (E (Z (G (H (I jM))) ui) J) (by decide +kernel)
lemma BA:X nK INP_ALL 8:=U _ (H (H (I jM))) (Y 3279 oz)
lemma BB:X l3 INP_ALL 6:=U _ (F (H (I jM))) (Y 2794 rq)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BD:T gY ai 11 i9:=N (I (H (I jM))) (E (Y 4031 ue) (E (Y 4031 ug) (E (Y 4031 uf) (E qc (E q3 (E ro (E (Y 4031 BA) (E (Y 4031 BB) J)))))))) (by decide +kernel)
lemma BF:T gY ai 11 iG:=B kd (G (H (I jH))) BC (rootFree_reqMono (G (F (I jM))) BD)
lemma BH:T gY ai 11 j9:=B h8 (F (G (I jH))) BE (rootFree_reqMono (H (F (I jM))) BF)
lemma BJ:T gY ai 11 kl:=B 63 (F (F (I jM))) BG BH
lemma BL:T gY ai 11 kS:=B mw (H (G (I jH))) BI BJ
lemma B2:T gY ai 11 ii:=B iJ (I (F (I jM))) BK BL
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jN:((((((((((chkTr (unpackSw 0x8097c859688a2a241071c1047878cc) nK l5 ao dM)&&(dM.all (fun a=>aj.contains a)))&&(checkNodeS gY iK iL gS mz 2146 11 gi))&&(checkNodeS gY iK iL gS mz 2146 11 gj))&&((((chkTr (unpackSw pH) lC nK aj dN)&&(dN.all (fun a=>ao.contains a)))&&(checkNodeS gY iK iL gS mz 2145 11 gk))&&(chkTr (unpackSw kw) j6 lg INP_ALL dO)))&&((((chkTr (unpackSw mT) 62277267130 j6 INP_ALL gl)&&(chkTr (unpackSw 0x75268f71059641c28a1048a260d64e) 11184810 lu INP_ALL cj))&&(chkTr (unpackSw mh) 53700403250 jg INP_ALL ci))&&(chkTr (unpackSw 0x18c61e3127a400649820c69e392824086518) kp im INP_ALL cO)))&&((((chkTr (unpackSw lP) m7 nd INP_ALL cH)&&(chkTr (unpackSw 0x51839208620c82469e59841210628c8a471e) kZ lU INP_ALL gm))&&(checkNodeS gY iK iL gS nD 0x259659659659248e38e38a28a2 11 gn))&&(hO.all (fun r=>[h8,kd,iJ,hE,hB,iE,hI,g3].contains r))))&&(((((((hJ.all (fun r=>[hI,hE,hB,iE,g3].contains r))&&(it.all (fun r=>[hB,hE,iE,g3].contains r)))&&(INP_ALL.all (fun a=>a==iE||ao.contains a)))&&(i3.all (fun r=>[iE,hE,g3].contains r)))&&((((chkTr (unpackSw 0x59d4da55c51b49e5d900618c3127a4) pb gY INP_ALL aB)&&(chkTr (unpackSw jk) nt kv an bf))&&(checkNodeS gR me mf g0 jn 0x249a58a3925964924 14 gp))&&(checkNodeS pc 10899996800 40366914368 0x3fffffffffffffffffffffffffffffffffffff 32 32 12 gq)))&&((((chkKill pc 12 14 ae)&&(chkKill l9 11 14 af))&&(chkTr (unpackSw 0x50280e20839a6940a04c57d11cb35d65706358689228c41e71812448178d31960155e84624c3e46d20d8) np lV ah dP))&&(dP.all (fun a=>ad.contains a))))&&((((checkNodeS ju pd pe kc 32 32 8 gr)&&(chkTr (unpackSw 0x218830e49462065f6a16e2723764) mg m0 INP_ALL bM))&&(chkTr (unpackSw 0x2211e02622a319f2e40a10600e212301f1646a16606e272361f764) 40812306432 ko ag bl))&&(checkNodeS ju pd pe kc jZ 8788130 8 gt))))&&(((((((chkTr (unpackSw 0x51480e20869a3a00828508d278d891) 45097328682 iI INP_ALL bh)&&(chkTr (unpackSw 0x52481220c69e3980865628505e08ce2c875a45414249f78d5a3891) 11182122 iI INP_ALL bh))&&(chkTr (unpackSw 0x8142186933970968422466c13c55d78ce2d274d4511451ce65f3634977a319161130b005711) 3727374 o4 INP_ALL gu))&&(chkTr (unpackSw iS) 12247086 o3 INP_ALL dy))&&((((checkNodeS ju pd pe kc kx 0x8618618a28a38e28a2 8 gv)&&(chkTr (unpackSw jr) 903303221 ju INP_ALL gw))&&(chkTr (unpackSw 0x7535d944d2c71418df69951338d20708181f7176d6613654) pf k0 INP_ALL c2))&&(chkTr (unpackSw 0x49b30f0031897a161555c59d5de4da) lV pf INP_ALL ct)))&&((((checkNodeS gX i7 iR gQ jx 2443325352098 8 gx)&&(checkNodeS gX i7 iR gQ 32 32 8 gy))&&(chkTr (unpackSw 0x2531d921f2cd28161f6d565b6a174f70349f5544e15205ce5828618d08843ce34f4060c2043) mm kU ai bv))&&(checkNodeS gX i7 iR gQ jZ 9312354 8 gz)))&&((((checkNodeS gX i7 iR gQ hY 0x8618e28a28a2 8 gA)&&(kf.all (fun r=>[hE,h8,hC].contains r)))&&(kg.all (fun r=>[hC,h8].contains r)))&&(chkTr (unpackSw 0x51349808100620718c41d35a3dc39931e45b81f7a469e61e) mb hW INP_ALL dD))))&&(((((((chkTr (unpackSw 0x9c05915b01a0de11d81e7da8dc79985b89d65939034d4505164d35d620a1c72ca) 687865897 jP al bx)&&(chkTr (unpackSw 0x8d27cf78e80d89085145e35b31a39941c3dd71c0430031041c918928a4d5495596) 352407552 js an aO))&&(checkNodeS uO 285294592 604118336 mD 32 33 6 gB))&&(chkTr (unpackSw 0x5130812a31e026221f1a12e441d35a3dc39931b45e) 57797726208 uO al dQ))&&((((dQ.all (fun a=>an.contains a))&&(chkTr (unpackSw 0x5a34e156252049f5e40432a31e026222119f2e44233613e23a031f46465b) mk lJ ag bA))&&(chkTr (unpackSw 0x7cc79281e8988463473994133c16497156c315804b0130951170d7294254596) kL mk ak bM))&&(bM.all (fun a=>ag.contains a))))&&((((chkTr (unpackSw lS) lv kL ak ck)&&(ck.all (fun a=>ak.contains a)))&&(checkNodeS gV iH io gP mn 579483877 10 gC))&&(aS.all (fun a=>al.contains a))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma uj:X nK ao 9:=U _ (G (G (G jN))) (Z (H (G (G jN))) qW)
lemma B0:T gY ao 11 lp:=N (F (G (G jN))) (E s3 (E uj J)) (by decide +kernel)
lemma BY:T gY ah 11 i3:=N (I (G (G jN))) (E qS (E tJ J)) (by decide +kernel)
lemma BM:X lC aj 9:=U _ (G (H (G jN))) (Z (H (H (G jN))) uj)
lemma BW:T gY aj 11 it:=N (F (H (G jN))) (E BM (E qW J)) (by decide +kernel)
lemma BU:T gY ag 11 hJ:=N (F (G (F jM))) (E rp J) (by decide +kernel)
lemma BS:T gY an 11 ik:=N (I (G (I jM))) (E ui J) (by decide +kernel)
lemma BQ:T gY ac 11 h9:=N (G (G (I jM))) (E pw J) (by decide +kernel)
lemma rs:X j6 INP_ALL 8:=U _ (I (H (G jN))) (Y 1767 rr)
lemma BN:X 62277267130 INP_ALL 8:=U _ (G (F (G jN))) (Y 1771 rs)
lemma BO:X 11184810 INP_ALL 7:=U _ (H (F (G jN))) (Y 3227 ot)
lemma uk:X 53700403250 INP_ALL 7:=U _ (F (F (G jN))) (Y 3215 nM)
lemma rt:X kp INP_ALL 5:=U _ (I (F (G jN))) (Y 1637 qJ)
lemma ru:X m7 INP_ALL 5:=U _ (G (I (G jN))) (Y 937 pY)
lemma BP:X kZ INP_ALL 5:=U _ (H (I (G jN))) (Y 873 pD)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma BR:T gY INP_ALL 11 hO:=N (F (I (G jN))) (E rs (E qg (E pG (E BN (E nM (E ud (E BO (E uk (E qe (E ua (E rt (E ru (E BP (E rl (E qf (E rm (E tP J))))))))))))))))) (by decide +kernel)
lemma BT:T gY INP_ALL 11 h9:=B h8 (G (H (I jF))) BQ (rootFree_reqMono (I (I (G jN))) BR)
lemma BV:T gY INP_ALL 11 ik:=B kd (I (G (F jL))) BS BT
lemma BX:T gY INP_ALL 11 hJ:=B iJ (H (I (G jM))) BU BV
lemma BZ:T gY INP_ALL 11 it:=B hI (H (F (I jF))) BW (rootFree_reqMono (G (G (H jN))) BX)
lemma B1:T gY INP_ALL 11 i3:=B hB (I (F (I jF))) BY (rootFree_reqMono (H (G (H jN))) BZ)
lemma B3:T gY INP_ALL 11 lp:=B iE (F (G (H jN))) B0 (rootFree_reqMono (I (G (H jN))) B1)
lemma B5:T gY INP_ALL 11 ii:=B hE (G (G (G jG))) B2 B3
lemma B6:T gY INP_ALL 11 []:=B g3 (H (H (F jL))) B4 B5
lemma ul:X gY INP_ALL 11:=subRefuteFrom_of_rootFree B6
lemma rv:X pb INP_ALL 11:=U _ (G (H (H jN))) (Y 3823 ul)
lemma B7:X nt an 8:=U _ (H (H (H jN))) (Z (G (I (G jF))) ow)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EJ:T gR an 14 iU:=N (F (H (H jN))) (E (Y 4091 qd) (E q6 (E (Y 4091 rj) (E (Y 4091 pG) (E (Y 4091 rn) (E tZ (E (Y 4091 ri) (E (Y 4091 rv) (E B7 (E t4 (E t1 J))))))))))) (by decide +kernel)
lemma B8:X pc ae 12:=O (I (H (H jN))) (E tE J) (by decide +kernel)
lemma EK:T gR ae 14 [63,kd,h8,iD,iJ,hE,hB,hC,iE,hI,g3]:=killP (G (F (H jN))) B8
lemma EL:T gR af 14 [mw,kd,h8,iD,iJ,hE,hB,hC,iE,hI,g3]:=killP (H (F (H jN))) qZ
lemma B9:X np ah 7:=U _ (F (F (H jN))) (Z (I (F (H jN))) qz)
lemma Ch:T ju ah 8 []:=N (G (I (H jN))) (E B9 J) (by decide +kernel)
lemma um:X mg INP_ALL 5:=U _ (H (I (H jN))) (Y 853 p8)
lemma Ca:X 40812306432 ag 6:=U _ (F (I (H jN))) (Z (F (F (G jD))) nS)
lemma Cf:T ju ag 8 ob:=N (I (I (H jN))) (E (Y 4063 ru) (E (Y 4063 um) (E (Y 4063 rb) (E Ca J)))) (by decide +kernel)
lemma Cb:X 45097328682 INP_ALL 5:=U _ (G (G (F jN))) (Y 2853 nL)
lemma Cc:X 11182122 INP_ALL 5:=U _ (H (G (F jN))) (Y 2853 nL)
lemma Cd:X 3727374 INP_ALL 4:=U _ (F (G (F jN))) (Y 2857 ra)
lemma Ce:X 12247086 INP_ALL 6:=U _ (I (G (F jN))) (Y 3469 q9)
lemma Cg:T ju INP_ALL 8 nO:=N (G (H (F jN))) (E nL (E Cb (E Cc (E Cd (E ra (E pY (E ru (E um (E Ce (E rb (E tq (E s4 J)))))))))))) (by decide +kernel)
lemma Ci:T ju INP_ALL 8 ob:=B iJ (H (I (G jM))) Cf Cg
lemma Cj:T ju INP_ALL 8 []:=B hB (I (F (I jF))) Ch Ci
lemma un:X ju INP_ALL 8:=subRefuteFrom_of_rootFree Cj
lemma DR:X 903303221 INP_ALL 8:=U _ (H (H (F jN))) (Y 2989 un)
lemma uo:X pf INP_ALL 6:=U _ (F (H (F jN))) (Y 3641 s5)
lemma Ck:X lV INP_ALL 6:=U _ (I (H (F jN))) (Y 1657 uo)
lemma Cq:T gX ac 8 []:=N (G (F (F jN))) (E (Y 4087 p9) (E (Y 4087 qQ) (E (Y 4087 oe) (E (Y 4087 pD) (E (Y 4087 Ck) (E sF (E oj J))))))) (by decide +kernel)
lemma Co:T gX ad 8 qk:=N (H (F (F jN))) (E qz J) (by decide +kernel)
lemma Cl:X mm ai 4:=U _ (F (F (F jN))) (Z (G (F (G jL))) qn)
lemma Cm:T gX ai 8 kg:=N (I (F (F jN))) (E (Y 4031 og) (E (Y 4031 pZ) (E q3 (E Cl J)))) (by decide +kernel)
lemma Cn:T gX INP_ALL 8 kf:=N (G (I (F jN))) (E p9 (E qQ (E oe (E og (E pu (E qO (E pZ (E uo J)))))))) (by decide +kernel)
lemma Cp:T gX INP_ALL 8 kg:=B hE (G (G (G jG))) Cm (rootFree_reqMono (H (I (F jN))) Cn)
lemma Cr:T gX INP_ALL 8 qk:=B hC (F (G (I jF))) Co (rootFree_reqMono (F (I (F jN))) Cp)
lemma Cs:T gX INP_ALL 8 []:=B h8 (G (H (I jF))) Cq Cr
lemma ut:X gX INP_ALL 8:=subRefuteFrom_of_rootFree Cs
lemma DS:X mb INP_ALL 8:=U _ (I (I (F jN))) (Y 3758 qg)
lemma Cv:X 687865897 al 4:=U _ (G (G (I jN))) (Z (F (G (G jB))) ql)
lemma Ct:X 352407552 an 4:=U _ (H (G (I jN))) (Z (G (H (G jB))) nP)
lemma Cu:X uO an 6:=O (F (G (I jN))) (E Ct J) (by decide +kernel)
lemma Cw:X 57797726208 al 6:=U _ (I (G (I jN))) (Z (G (H (I jN))) Cu)
lemma up:X mk ag 7:=U _ (H (H (I jN))) (Z (G (H (G jC))) pP)
lemma rx:X kL ak 7:=U _ (F (H (I jN))) (Z (I (H (I jN))) up)
lemma uq:X lv ak 7:=U _ (G (F (I jN))) (Z (H (F (I jN))) rx)
lemma Cx:T gV aS 10 []:=N (F (F (I jN))) (E (Z (I (F (I jN))) Cv) (E (Z (I (F (I jN))) Cw) (E (Z (H (G (F jG))) q0) (E (Z (H (G (F jG))) rx) (E (Z (H (G (F jG))) uq) J))))) (by decide +kernel)
abbrev oi:List St:=(Rq gV iH gL INP_ALL hH gP nD 0x21964924924964924923865864 10).flatMap (kidsL gV gP nD 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CU:(Rq gV iH gL INP_ALL hH gP nD 0x21964924924964924923865864 10).all (fun s=>!isGoalW iH s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CT:(oi.take 20).all (Fn gV iH io gP nD 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CS:((oi.drop 20).take 5).all (Fn gV iH io gP nD 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CR:((oi.drop 25).take 22).all (Fn gV iH io gP nD 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CQ:(oi.drop 47).all (Fn gV iH io gP nD 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jO:((((((((((checkNodeS gV iH io gP 32 32 10 bK)&&(al.all (fun a=>a==g3||aS.contains a)))&&(chkTr (unpackSw 0x64e69239e82451808620c61e3127a449800618c6d0752711) k8 nz INP_ALL bw))&&(checkNodeS lf 10749001856 38655372032 gZ mn 629811426 9 gD))&&((((aN.all (fun a=>ae.contains a))&&(chkTr (unpackSw 0x9a0ce16000811439d3543d146330b41781b7da85d8db7898956996486cb7496077132552c72985185575d3) nB lf br dR))&&(dR.all (fun a=>aN.contains a)))&&(checkNodeS gV iH io gP 32 32 10 gE)))&&((((chkTr (unpackSw 0x59d4da55c51949b5de08129d1da25c21b1992de41d35a3dc39931b45e81f) iT gX ai ct)&&(ct.all (fun a=>ad.contains a)))&&(chkTr (unpackSw m3) iT iT ad dS))&&(dS.all (fun a=>ai.contains a))))&&((((aR.all (fun a=>ad.contains a))&&(checkNodeS gV iH io gP 32 32 10 dT))&&(chkTr (unpackSw o7) iT gX INP_ALL gF))&&(chkTr (unpackSw 0x71175260f6d068d64e0037a1189495) nB nA INP_ALL dE)))&&(((((((checkNodeS gV iH io gP g3 39267473505 10 gG)&&(chkTr (unpackSw 0x14144d8df7592c75d3) nn iI INP_ALL bh))&&(checkNodeS gV iH io gP jo 0x259249248e2861 10 gH))&&(ip.all (fun r=>[hI,iD,hE,hC,iE,g3].contains r)))&&((((hQ.all (fun r=>[iE,iD,hE,hC,g3].contains r))&&(iu.all (fun r=>[hC,iD,hE,g3].contains r)))&&(i4.all (fun r=>[hE,iD,g3].contains r)))&&(ag.all (fun a=>a==g3||br.contains a))))&&((((ir.all (fun r=>[g3,iD].contains r))&&(chkTr (unpackSw 0x19d31b79e01c49a2453c384654240988c58881250e5e0) mk lv af bq))&&(chkTr (unpackSw jr) kL j5 af bH))&&(checkNodeS gV iH io gP mz 2145 10 gI)))&&((((chkTr (unpackSw oT) n0 iI INP_ALL bh)&&(chkTr (unpackSw mS) kp ks ak bs))&&(chkTr (unpackSw 0x3127a449818c00661e3527e44d81cc04665e) 229432 nH ak a5))&&(checkNodeS gV iH io gP g3 37086976228 10 gJ))))&&(((((((checkNodeS gV iH io gP 32 33 10 gK)&&(chkTr (unpackSw oM) 688033833 lx INP_ALL bN))&&(checkNodeS gV iH io gP nD 0x21964924924964924923865864 10 gL))&&(hH.all (fun r=>[iE,63,kd,iD,iJ,hE,hC,hI,g3].contains r)))&&((((g4.all (fun r=>[hI,63,kd,iD,iJ,hE,hC,g3].contains r))&&(hk.all (fun r=>[hC,63,kd,iD,iJ,hE,g3].contains r)))&&(hU.all (fun r=>[hE,63,kd,iD,iJ,g3].contains r)))&&(iv.all (fun r=>[kd,63,iD,iJ,g3].contains r))))&&((((iP.all (fun r=>[g3,63,iD,iJ].contains r))&&(chkTr (unpackSw mK) 15032443776 jS INP_ALL bS))&&(chkTr (unpackSw 0x1893dc35a31b45e39941d7a1003495) 67612438462 pb INP_ALL ap))&&(chkTr (unpackSw 0x318931b48f6157a135a4da39551b3dc55c41d59d45e5de) 32715573150 lg INP_ALL dO)))&&((((chkTr (unpackSw 0x8420a39051669c822) 10918464 n9 INP_ALL cs)&&(chkTr (unpackSw 0x7873d184b5572630c56dd3517e34d71cb04565d8cc88b809) 52626395136 10918464 INP_ALL gM))&&(chkTr (unpackSw 0x5874df5415195cd10a06209c1501e321d2d136439e81a) gT gT ai bn))&&(chkTr (unpackSw 0x5814c45425034855c62871ca40d35089f7e271965c) 16110059535 ku af bd))))&&(((((((checkNodeS gT kt kO gQ 32 32 9 dU)&&(chkTr (unpackSw 0x58854252049a5ce10a0a201c15022319d2d13a431e79b) gT gT ao dV))&&(dV.all (fun a=>af.contains a)))&&(chkTr (unpackSw 0x52081420869a38e0825625e449f5a3) gT gT ah dW))&&((((dW.all (fun a=>ad.contains a))&&(chkTr (unpackSw jh) gT gT al bn))&&(chkTr (unpackSw 0x5a34e156252049f5e40431c934f65b) gT gT ag bn))&&(chkTr (unpackSw 0x65b3617cf4d50431c931f3e2464423) 11995709451 m0 INP_ALL bM)))&&((((checkNodeS gT kt kO gQ jo 0x238e38e38e38e3 9 gN)&&(iw.all (fun r=>[iJ,iD,hE,hB,hC,iE].contains r)))&&(g6.all (fun r=>[hB,hE,hC,iE].contains r)))&&(j1.all (fun r=>[iE,hE,hC].contains r))))&&(((true&&true)&&true)&&true)))=true:=by decide +kernel
lemma Cy:T gV al 10 ii:=N (G (G (G jO))) (E rg J) (by decide +kernel)
lemma Dc:T gV al 10 []:=B g3 (H (G (G jO))) Cx Cy
lemma Cz:X k8 INP_ALL 6:=U _ (F (G (G jO))) (Y 1010 t6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CA:X lf aN 9:=O (I (G (G jO))) (E (Z (G (H (G jO))) nS) (E (Y 2045 rm) (E (Y 2045 Cz) (E (Z (G (H (G jO))) rk) (E (Y 2045 t7) J))))) (by decide +kernel)
lemma CB:X nB br 9:=U _ (H (H (G jO))) (Z (F (H (G jO))) CA)
lemma CK:T gV br 10 h7:=N (I (H (G jO))) (E CB J) (by decide +kernel)
lemma ry:X iT ai 9:=U _ (G (F (G jO))) (Z (H (F (G jO))) s7)
lemma CI:T gV aF 10 ir:=N (G (G (G jO))) (E (Z (H (H (G jJ))) ry) J) (by decide +kernel)
lemma ur:X iT ad 9:=U _ (F (F (G jO))) (Z (I (F (G jO))) ry)
lemma CG:T gV aR 10 i4:=N (G (G (G jO))) (E (Z (G (I (G jO))) ur) J) (by decide +kernel)
lemma CE:T gV aZ 10 iu:=N (H (I (G jO))) (E (Z (F (H (G jG))) q2) J) (by decide +kernel)
lemma uu:X iT INP_ALL 8:=U _ (F (I (G jO))) (Y 1913 ut)
lemma rz:X nB INP_ALL 8:=U _ (I (I (G jO))) (Y 3701 pF)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CC:T gV ar 10 hQ:=N (G (G (H jO))) (E (Y 3039 pF) (E (Y 3039 uu) (E (Y 3039 rz) (E (Z (I (G (F jB))) qM) (E (Y 3039 rt) (E (Y 3039 pu) J)))))) (by decide +kernel)
lemma uv:X nn INP_ALL 5:=U _ (H (G (H jO))) (Y 2853 nL)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CD:T gV ag 10 ip:=N (F (G (H jO))) (E (Y 4063 pF) (E (Y 4063 rz) (E up (E (Y 4063 q8) (E (Y 4063 rt) (E (Y 4063 og) (E (Y 4063 pu) (E (Y 4063 uv) (E (Y 4063 po) J))))))))) (by decide +kernel)
lemma CF:T gV ag 10 hQ:=B hI (H (F (I jC))) CC (rootFree_reqMono (I (G (H jO))) CD)
lemma CH:T gV ag 10 iu:=B iE (H (H (H jG))) CE (rootFree_reqMono (G (H (H jO))) CF)
lemma CJ:T gV ag 10 i4:=B hC (F (H (I jC))) CG (rootFree_reqMono (H (H (H jO))) CH)
lemma CL:T gV ag 10 ir:=B hE (G (F (I jC))) CI (rootFree_reqMono (F (H (H jO))) CJ)
lemma Da:T gV ag 10 h7:=B g3 (I (H (H jO))) CK (rootFree_reqMono (G (F (H jO))) CL)
lemma CM:X mk af 8:=U _ (H (F (H jO))) (Z (F (G (H jF))) p7)
lemma CN:X kL af 8:=U _ (F (F (H jO))) (Z (F (F (G jH))) px)
lemma C8:T gV af 10 hZ:=N (I (F (H jO))) (E CM (E CN J)) (by decide +kernel)
lemma uw:X n0 INP_ALL 5:=U _ (G (I (H jO))) (Y 2853 nL)
lemma CO:X kp ak 6:=U _ (H (I (H jO))) (Z (G (I (F jG))) pn)
lemma CP:X 229432 ak 4:=U _ (F (I (H jO))) (Z (F (I (G jC))) pj)
lemma C6:T gV ak 10 iB:=N (I (I (H jO))) (E (Y 2047 uw) (E CO (E CP (E q0 (E rx (E uq J)))))) (by decide +kernel)
lemma C4:T gV an 10 iP:=N (G (G (G jO))) (E q6 J) (by decide +kernel)
lemma C2:T gV ai 10 iv:=N (G (G (G jO))) (E ry J) (by decide +kernel)
lemma C0:T gV ad 10 hU:=N (G (G (G jO))) (E ur J) (by decide +kernel)
lemma CY:T gV aj 10 hk:=N (G (G (F jO))) (E qM J) (by decide +kernel)
lemma CW:T gV ao 10 g4:=N (H (I (G jO))) (E q2 J) (by decide +kernel)
lemma CV:X 688033833 INP_ALL 5:=U _ (H (G (F jO))) (Y 3157 oh)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma CX:T gV INP_ALL 10 hH:=N (F (G (F jO))) (E og (E rz (E po (E pF (E sy (E qN (E pu (E p8 (E qJ (E sw (E qB (E CV (E uw (E oh (E uv (E sx (E uu J))))))))))))))))) (expandR gV iH io gP nD 7 (Rq gV iH gL INP_ALL hH gP nD 0x21964924924964924923865864 10) CU (all_first oi (Fn gV iH io gP nD 9) 20 CT (all_next oi (Fn gV iH io gP nD 9) 20 5 CS (all_next oi (Fn gV iH io gP nD 9) 25 22 CR CQ))))
lemma CZ:T gV INP_ALL 10 g4:=B iE (F (G (H jN))) CW (rootFree_reqMono (I (G (F jO))) CX)
lemma C1:T gV INP_ALL 10 hk:=B hI (H (F (I jF))) CY (rootFree_reqMono (G (H (F jO))) CZ)
lemma C3:T gV INP_ALL 10 hU:=B hC (F (G (I jF))) C0 (rootFree_reqMono (H (H (F jO))) C1)
lemma C5:T gV INP_ALL 10 iv:=B hE (G (G (G jG))) C2 (rootFree_reqMono (F (H (F jO))) C3)
lemma C7:T gV INP_ALL 10 iP:=B kd (I (G (F jL))) C4 (rootFree_reqMono (I (H (F jO))) C5)
lemma C9:T gV INP_ALL 10 iB:=B g3 (H (H (F jL))) C6 (rootFree_reqMono (G (F (F jO))) C7)
lemma Db:T gV INP_ALL 10 hZ:=B 63 (F (H (I jF))) C8 C9
lemma Dd:T gV INP_ALL 10 h7:=B iJ (H (I (G jM))) Da (rootFree_reqMono (I (F (H jG))) Db)
lemma De:T gV INP_ALL 10 []:=B iD (G (F (I jF))) Dc Dd
lemma DT:X gV INP_ALL 10:=subRefuteFrom_of_rootFree De
lemma DU:X 15032443776 INP_ALL 5:=U _ (H (F (F jO))) (Y 754 pO)
lemma DV:X 67612438462 INP_ALL 11:=U _ (F (F (F jO))) (Y 3831 rv)
lemma DW:X 32715573150 INP_ALL 8:=U _ (I (F (F jO))) (Y 1767 rr)
lemma ux:X 10918464 INP_ALL 3:=U _ (G (I (F jO))) (Y 2382 q7)
lemma DX:X 52626395136 INP_ALL 3:=U _ (H (I (F jO))) (Y 2638 ux)
lemma Df:X gT ai 9:=U _ (F (I (F jO))) (Z (G (F (G jE))) ps)
lemma DA:T gT ai 9 []:=rootFree_of_subRefuteFrom _ Df
lemma Dy:T gT ad 9 iQ:=rootFree_of_subRefuteFrom _ qV
lemma uy:X 16110059535 af 8:=U _ (I (I (F jO))) (Z (F (G (H jE))) os)
lemma Dg:X gT af 9:=O (G (G (I jO))) (E uy J) (by decide +kernel)
lemma Dh:X gT ao 9:=U _ (H (G (I jO))) (Z (F (G (I jO))) Dg)
lemma Dw:T gT ao 9 lE:=rootFree_of_subRefuteFrom _ Dh
lemma Di:X gT ah 9:=U _ (I (G (I jO))) (Z (G (H (I jO))) qV)
lemma Du:T gT ah 9 j1:=rootFree_of_subRefuteFrom _ Di
lemma Dj:X gT al 9:=U _ (H (H (I jO))) (Z (G (F (G jE))) ps)
lemma Ds:T gT al 9 g6:=rootFree_of_subRefuteFrom _ Dj
lemma Dk:X gT ag 9:=U _ (F (H (I jO))) (Z (G (F (G jE))) ps)
lemma Dq:T gT ag 9 kD:=rootFree_of_subRefuteFrom _ Dk
lemma Do:T gT ac 9 iw:=rootFree_of_subRefuteFrom _ ps
lemma Dm:T gT af 9 ia:=N (G (G (I jO))) (E uy J) (by decide +kernel)
lemma Dl:X 11995709451 INP_ALL 5:=U _ (I (H (I jO))) (Y 853 p8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dn:T gT INP_ALL 9 jw:=N (G (F (I jO))) (E pD (E p9 (E og (E pY (E qo (E Dl (E rP (E rO (E qI J))))))))) (by decide +kernel)
lemma Dp:T gT INP_ALL 9 ia:=B 63 (F (H (I jF))) Dm Dn
lemma Dr:T gT INP_ALL 9 iw:=B h8 (G (H (I jF))) Do Dp
lemma Dt:T gT INP_ALL 9 kD:=B iJ (H (I (G jM))) Dq (rootFree_reqMono (H (F (I jO))) Dr)
lemma Dv:T gT INP_ALL 9 g6:=B iD (G (F (I jF))) Ds Dt
lemma Dx:T gT INP_ALL 9 j1:=B hB (I (F (I jF))) Du (rootFree_reqMono (F (F (I jO))) Dv)
lemma Dz:T gT INP_ALL 9 lE:=B iE (F (G (H jN))) Dw (rootFree_reqMono (I (F (I jO))) Dx)
abbrev mH:List St:=(Rq gR me gO INP_ALL iN g0 0x20820820820820820820820820820820820820820820820820820 0x25965925aaa9e6965962a68a68a68a288e38e49249228a5965965 14).flatMap (kidsL gR g0 0x20820820820820820820820820820820820820820820820820820 13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DQ:(Rq gR me gO INP_ALL iN g0 0x20820820820820820820820820820820820820820820820820820 0x25965925aaa9e6965962a68a68a68a288e38e49249228a5965965 14).all (fun s=>!isGoalW me s.ws)=true:=by decide +kernel
abbrev rA:List St:=(mH.take 1).flatMap (kidsL gR g0 0x20820820820820820820820820820820820820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DF:(mH.take 1).all (fun s=>!isGoalW me s.ws)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DE:(rA.take 30).all (Fn gR me mf g0 0x20820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DD:(rA.drop 30).all (Fn gR me mf g0 0x20820820820820820820820820820820820820820820820820820 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DP:(mH.take 1).all (Fn gR me mf g0 0x20820820820820820820820820820820820820820820820820820 13)=true:=(expandR gR me mf g0 0x20820820820820820820820820820820820820820820820820820 10 (mH.take 1) DF (all_first rA (Fn gR me mf g0 0x20820820820820820820820820820820820820820820820820820 12) 30 DE DD))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DO:((mH.drop 1).take 2).all (Fn gR me mf g0 0x20820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DN:((mH.drop 3).take 4).all (Fn gR me mf g0 0x20820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DM:((mH.drop 7).take 3).all (Fn gR me mf g0 0x20820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DL:((mH.drop 10).take 8).all (Fn gR me mf g0 0x20820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DK:((mH.drop 18).take 6).all (Fn gR me mf g0 0x20820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DJ:((mH.drop 24).take 5).all (Fn gR me mf g0 0x20820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DI:((mH.drop 29).take 6).all (Fn gR me mf g0 0x20820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DH:((mH.drop 35).take 1).all (Fn gR me mf g0 0x20820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma DG:(mH.drop 36).all (Fn gR me mf g0 0x20820820820820820820820820820820820820820820820820820 13)=true:=by decide +kernel
abbrev EN:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uz:((((lE.all (fun r=>[hC,hE].contains r))&&(checkNodeS gR me mf g0 0x20820820820820820820820820820820820820820820820820820 0x25965925aaa9e6965962a68a68a68a288e38e49249228a5965965 14 gO))&&true)&&true)=true:=by decide +kernel
lemma DB:T gT INP_ALL 9 iQ:=B hC (F (G (I jF))) Dy (rootFree_reqMono (G uz) Dz)
lemma DC:T gT INP_ALL 9 []:=B hE (G (G (G jG))) DA DB
lemma DY:X gT INP_ALL 9:=subRefuteFrom_of_rootFree DC
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EM:T gR INP_ALL 14 iN:=N (H uz) (E DR (E ut (E DS (E t8 (E pG (E rv (E ul (E rh (E ub (E qd (E rj (E ri (E re (E DT (E tx (E DU (E pD (E sZ (E qK (E sX (E om (E qO (E DV (E rs (E DW (E un (E uk (E ph (E ux (E DX (E t9 (E DY (E qg (E rn (E oz J))))))))))))))))))))))))))))))))))) (expandR gR me mf g0 0x20820820820820820820820820820820820820820820820820820 11 (Rq gR me gO INP_ALL iN g0 0x20820820820820820820820820820820820820820820820820820 0x25965925aaa9e6965962a68a68a68a288e38e49249228a5965965 14) DQ (all_first mH (Fn gR me mf g0 0x20820820820820820820820820820820820820820820820820820 13) 1 DP (all_next mH (Fn gR me mf g0 0x20820820820820820820820820820820820820820820820820820 13) 1 2 DO (all_next mH (Fn gR me mf g0 0x20820820820820820820820820820820820820820820820820820 13) 3 4 DN (all_next mH (Fn gR me mf g0 0x20820820820820820820820820820820820820820820820820820 13) 7 3 DM (all_next mH (Fn gR me mf g0 0x20820820820820820820820820820820820820820820820820820 13) 10 8 DL (all_next mH (Fn gR me mf g0 0x20820820820820820820820820820820820820820820820820820 13) 18 6 DK (all_next mH (Fn gR me mf g0 0x20820820820820820820820820820820820820820820820820820 13) 24 5 DJ (all_next mH (Fn gR me mf g0 0x20820820820820820820820820820820820820820820820820820 13) 29 6 DI (all_next mH (Fn gR me mf g0 0x20820820820820820820820820820820820820820820820820820 13) 35 1 DH DG))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EO:X 68719476735 INP_ALL 14:=coverTop (masks:=EN) (by decide +kernel) (E DZ (E D0 (E D1 (E D2 (E D3 (E D4 (E D5 (E D6 (E D7 (E D8 (E D9 (E Ea (E Eb (E Ec (E Ed (E Ee (E Ef (E Eg (E Eh (E Ei (E Ej (E Ek (E El (E Em (E En (E Eo (E Ep (E Er (E Es (E Et (E Eu (E Ev (E Ew (E Ex (E Ey (E Ez (E EA (E EB (E EC (E ED (E EE (E EF (E EG (E EH (E EI (E EJ (E EK (E EL (E EM J)))))))))))))))))))))))))))))))))))))))))))))))))

lemma main_refute : SubRefute 68719476735 14 := subRefute_of_all EO

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (11172692135 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
      (11172692135 : ℕ).testBit (6 * u.val + v.val)) C) : 15 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125395__k15_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [12, 20]⟩, ⟨.or, [7, 17]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [21, 22]⟩, ⟨.not, [24]⟩, ⟨.or, [23, 25]⟩], 26⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125395__k15_aux

open PEqualNP.Outside.V_meta_125395__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125395__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11172692135 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11172692135 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_⟩, fun C hb hrb hr => lower C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
