import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130107__k13.Coach007_V_meta_127671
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

def originalPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

lemma valid_originalPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ originalPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [originalPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩

def sampleMask : List ℕ := [73014510338, 0, 19140934071813410, 34364197890, 68724719648, 0, 824637916192, 549755815970, 0, 0, 0, 0, 69524791552, 0, 274877916160, 9345848846336, 0, 0, 0, 19703282731976704, 0, 0, 0, 584122105856, 0, 0, 0, 432349962375007232, 0, 0, 339738624, 536870912, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1168231104512, 9011194111205376, 14018773255168, 13743895347200, 0, 0, 0, 10704879572221952, 0, 0, 0, 315252798549655552, 0, 0, 0, 522994284983484416, 508906758698172416, 175640386004328448, 306244774728302592, 0]

def basePairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  let all := originalPairs M target cells
  if M = 18446744073709551615 then
    (all.filter fun pq => (sampleMask.getD pq.1 0).testBit pq.2) ++ all.take 1
  else all

lemma valid_basePairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ basePairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hp
  apply valid_originalPairs M target cells pq
  unfold basePairs at hp
  split at hp
  · rcases List.mem_append.mp hp with hf | ht
    · exact (List.mem_filter.mp hf).1
    · exact (List.take_sublist _ _).subset ht
  · exact hp

lemma positive_basePairs {M target : ℕ} {cells : List ℕ}
    (h : 0 < (originalPairs M target cells).length) : 0 < (basePairs M target cells).length := by
  unfold basePairs
  split
  · simp only [List.length_append, List.length_take]
    omega
  · exact h

def hintEdges (M : ℕ) : List (ℕ × ℕ) :=
  if M = 4294967295 then [(0,1), (3,11), (12,28), (0,8), (0,8), (0,8), (4,5), (4,5), (4,28), (6,22), (4,5), (3,1), (27,11), (30,28), (12,8), (12,8), (12,8), (3,5), (15,5), (30,28), (30,22), (7,5), (3,11), (27,26), (30,22), (12,29), (12,28), (12,13), (3,11), (15,11), (30,26), (30,26), (7,11)] else
  if M = 17361641481138401520 then [(12,28), (6,22), (7,39), (6,22), (6,39), (6,22), (6,22), (12,13), (4,5), (12,28), (12,28), (12,5), (7,39), (6,22), (6,22), (60,28), (30,22), (55,39), (23,22), (55,39), (23,22), (55,22), (45,13), (7,5), (30,28), (30,28), (7,5), (55,39), (23,22), (30,22), (60,54), (30,28), (55,54), (23,29), (55,53), (23,21), (55,53), (45,39), (7,39), (30,22), (30,54), (7,39), (55,53), (23,53), (30,29)] else
  if M = 18446744073709551615 then [(2,22), (12,28), (0,1), (4,5), (3,43), (0,8), (0,8), (3,39), (0,5), (12,13), (12,28), (0,1), (12,13), (0,1), (12,28), (12,28), (3,35), (3,35), (4,5), (7,39), (44,36), (6,22), (19,18), (12,13), (45,53), (62,54), (4,5), (27,26), (30,28), (7,39), (12,13), (15,11), (23,22), (23,22), (30,28), (3,1), (3,5), (59,43), (12,8), (12,8), (55,39), (7,5), (47,13), (61,28), (3,1), (47,13), (3,1), (60,28), (60,28), (51,35), (51,35), (7,5), (47,39), (4,36), (23,22), (2,18), (45,13), (55,53), (55,54), (7,5), (30,26), (12,28), (55,39), (15,13), (3,11), (6,22), (23,21), (30,22), (3,11), (3,11), (59,57), (12,13), (12,28), (55,54), (7,39), (47,39), (61,57), (3,43), (47,43), (3,35), (60,56), (60,52), (51,50), (51,49), (7,39), (47,43), (4,5), (23,21), (2,10), (45,37), (55,54), (55,39), (7,22), (30,28), (12,13), (55,54), (15,39), (3,35), (6,38)] else
    []

abbrev pairValid (M target : ℕ) (pq : ℕ × ℕ) : Prop :=
  M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
  M.testBit pq.2 = true ∧ target.testBit pq.2 = false

def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  ((hintEdges M).filter (fun pq => decide (pairValid M target pq))) ++ basePairs M target cells

lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells, pairValid M target pq := by
  intro pq hp
  rcases List.mem_append.mp hp with hf | hb
  · exact of_decide_eq_true (List.mem_filter.mp hf).2
  · exact valid_basePairs M target cells pq hb

lemma positive_mkPairs {M target : ℕ} {cells : List ℕ}
    (h : 0 < (originalPairs M target cells).length) : 0 < (mkPairs M target cells).length := by
  have hb := positive_basePairs h
  simp only [mkPairs,List.length_append]
  omega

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

def splitTest (m : ℕ) (w : W) (ws : List W) : Bool :=
  st (ncuts true ws) fun suf =>
    orB (Nat.beq (w.s0 ||| suf) m) (Nat.beq ((w.hi &&& w.s1) ||| suf) m)

def directedOne (m : Nat) : List W → Nat → Bool
  | [], _ => true
  | w :: rest, pre =>
    st (pre ||| ncuts true rest) fun suf =>
    Bool.rec (motive := fun _ => Bool) false
      (st (pre ||| w.s1) (directedOne m rest))
      (orB (Nat.beq (suf ||| w.s0) m) (Nat.beq (suf ||| (w.hi &&& w.s1)) m))
def disjPair (m : Nat) (ws : List W) : Bool := Bool.rec (motive := fun _ => Bool) (orB (Nat.beq 0 m) (directedOne m ws 0)) true (Nat.beq (ncuts false ws) m)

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

def lazyNat (v : ℕ) (f : ℕ → Bool) : Bool := f v

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  lazyNat (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (lazyNat (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
       lazyNat (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
       lazyNat (Nat.lor x y) fun zc =>
       lazyNat (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
         Bool.rec (motive := fun _ => Bool) false
           (Bool.rec (motive := fun _ => Bool) false
             (lazyNat (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
              lazyNat (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
              lazyNat (Nat.xor zlo zhi) fun zs1 =>
              lazyNat (Nat.land zlo zs1) fun zs0 =>
              lazyNat (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
               revK mid post fun m => revK pre m fun r =>
                 orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (Bool.rec (motive := fun _ => Bool) false
                       (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
                       (Nat.beq baseZ m60))
                     (Nat.ble (Nat.sub sz 1) maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (lazyNat (Nat.sub pz0 a.c) fun pza =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                           (Nat.beq (Nat.lor baseZ sa) m60))
                         (Nat.beq (Nat.land pza guard) guard))
                     (Nat.ble sz maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (lazyNat (Nat.sub pz0 b.c) fun pzb =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                           (Nat.beq (Nat.lor baseZ sb) m60))
                         (Nat.beq (Nat.land pzb guard) guard))
                     (Nat.ble sz maxNext))
                   (Bool.rec (motive := fun _ => Bool) false
                     (lazyNat (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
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
      lazyNat (wsep d b) fun sb =>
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
      lazyNat (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  lazyNat (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (lazyNat (Nat.sub pz a.c) fun pz0 =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (lazyNat (Nat.xor m60 a.lo) fun zlo =>
             lazyNat (Nat.xor m60 a.hi) fun zhi =>
             lazyNat (Nat.land a.hi a.s1) fun zs0 =>
             lazyNat (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
              revK pre post fun r =>
                orB
                  (Bool.rec (motive := fun _ => Bool) false
                    (Bool.rec (motive := fun _ => Bool) false
                      (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
                      (Nat.beq baseZ m60))
                    (Nat.ble sz maxNext))
                  (Bool.rec (motive := fun _ => Bool) false
                    (lazyNat (Nat.sub pz0 a.c) fun pza =>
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
  lazyNat (lenW ws) fun sz =>
    lazyNat (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

structure FourRows where
  p : ℕ
  q : ℕ
  r : ℕ
  s : ℕ

def goodWire (c : FourRows) (w : W) : Bool :=
  ((!w.tt.testBit c.p || w.tt.testBit c.q) &&
  (!w.tt.testBit c.q || w.tt.testBit c.r)) &&
  (!w.tt.testBit c.r || w.tt.testBit c.s)

abbrev rowValid (M target : ℕ) (c : FourRows) : Prop := ((M : ℕ).testBit c.p=true ∧ M.testBit c.q=true ∧ M.testBit c.r=true ∧ M.testBit c.s=true) ∧
    (target.testBit c.p=true ∧ target.testBit c.q=false ∧ target.testBit c.r=true ∧ target.testBit c.s=false)

structure ChainLayout where
  width : ℕ
  mask : ℕ
  rows : List FourRows

def selectBits (h : ChainLayout) (fw bw : ℕ) : List FourRows :=
  let bad := Nat.lor fw (Nat.lor (Nat.shiftRight bw h.width) (Nat.shiftRight fw (2*h.width)))
  let good := Nat.xor h.mask (Nat.land bad h.mask)
  if good = 0 then [] else (h.rows[good.log2]?).toList

def gatherBits (h : ChainLayout) : List W → ℕ → ℕ → List FourRows
  | [], fw, bw => selectBits h fw bw
  | w :: ws, fw, bw => gatherBits h ws (Nat.lor fw w.s0) (Nat.lor bw (Nat.xor w.s1 w.s0))

def layout4294967295 : ChainLayout := ⟨11, 2047, [⟨0, 1, 3, 11⟩, ⟨3, 11, 27, 26⟩, ⟨12, 28, 30, 22⟩, ⟨0, 8, 12, 29⟩, ⟨0, 8, 12, 28⟩, ⟨0, 8, 12, 13⟩, ⟨4, 5, 3, 11⟩, ⟨4, 5, 15, 11⟩, ⟨4, 28, 30, 26⟩, ⟨6, 22, 30, 26⟩, ⟨4, 5, 7, 11⟩]⟩

def layout17361641481138401520 : ChainLayout := ⟨15, 32767, [⟨12, 28, 60, 54⟩, ⟨6, 22, 30, 28⟩, ⟨7, 39, 55, 54⟩, ⟨6, 22, 23, 29⟩, ⟨6, 39, 55, 53⟩, ⟨6, 22, 23, 21⟩, ⟨6, 22, 55, 53⟩, ⟨12, 13, 45, 39⟩, ⟨4, 5, 7, 39⟩, ⟨12, 28, 30, 22⟩, ⟨12, 28, 30, 54⟩, ⟨12, 5, 7, 39⟩, ⟨7, 39, 55, 53⟩, ⟨6, 22, 23, 53⟩, ⟨6, 22, 30, 29⟩]⟩

def layout18446744073709551615 : ChainLayout := ⟨33, 8589934591, [⟨2, 22, 23, 21⟩, ⟨12, 28, 30, 22⟩, ⟨0, 1, 3, 11⟩, ⟨4, 5, 3, 11⟩, ⟨3, 43, 59, 57⟩, ⟨0, 8, 12, 13⟩, ⟨0, 8, 12, 28⟩, ⟨3, 39, 55, 54⟩, ⟨0, 5, 7, 39⟩, ⟨12, 13, 47, 39⟩, ⟨12, 28, 61, 57⟩, ⟨0, 1, 3, 43⟩, ⟨12, 13, 47, 43⟩, ⟨0, 1, 3, 35⟩, ⟨12, 28, 60, 56⟩, ⟨12, 28, 60, 52⟩, ⟨3, 35, 51, 50⟩, ⟨3, 35, 51, 49⟩, ⟨4, 5, 7, 39⟩, ⟨7, 39, 47, 43⟩, ⟨44, 36, 4, 5⟩, ⟨6, 22, 23, 21⟩, ⟨19, 18, 2, 10⟩, ⟨12, 13, 45, 37⟩, ⟨45, 53, 55, 54⟩, ⟨62, 54, 55, 39⟩, ⟨4, 5, 7, 22⟩, ⟨27, 26, 30, 28⟩, ⟨30, 28, 12, 13⟩, ⟨7, 39, 55, 54⟩, ⟨12, 13, 15, 39⟩, ⟨15, 11, 3, 35⟩, ⟨23, 22, 6, 38⟩]⟩

def layouts (M : ℕ) : Option ChainLayout :=
  if M = 4294967295 then some layout4294967295 else
  if M = 17361641481138401520 then some layout17361641481138401520 else
  if M = 18446744073709551615 then some layout18446744073709551615 else
    none

def allMasks : List W → ℕ × ℕ
  | [] => (0,0)
  | w :: ws =>
    let z := allMasks ws
    (Nat.lor w.s0 z.1, Nat.lor (Nat.land w.hi w.s1) z.2)

def clearAt (h : ChainLayout) (v : ℕ × ℕ) (j : ℕ) : Prop :=
  j < h.width ∧ v.1.testBit j = false ∧ v.2.testBit (j+h.width) = false ∧
  v.1.testBit (j+2*h.width) = false

instance (h : ChainLayout) (v : ℕ × ℕ) (j : ℕ) : Decidable (clearAt h v j) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def chainBits (m : ℕ) (ws : List W) : Bool :=
  match layouts m with
  | none => false
  | some h =>
    let v := allMasks ws
    let bad := Nat.lor v.1 (Nat.lor (Nat.shiftRight v.2 h.width) (Nat.shiftRight v.1 (2 * h.width)))
    let good := Nat.xor h.mask (Nat.land h.mask bad)
    if good = 0 then false else decide (clearAt h v good.log2)

abbrev positions (m t : ℕ) (pairs : List (ℕ × ℕ)) (h : ChainLayout) (j : ℕ) : Prop :=
  let c := h.rows.getD j ⟨0,0,0,0⟩
  rowValid m t c ∧ pairs[j]? = some (c.p,c.q) ∧
    pairs[j+h.width]? = some (c.r,c.q) ∧ pairs[j+2*h.width]? = some (c.r,c.s)

def checkedLayout (m t : ℕ) (pairs : List (ℕ × ℕ)) : Bool :=
  match layouts m with
  | none => true
  | some h => (List.range h.width).all (fun j => decide (positions m t pairs h j))

def chainCheck (cell target m k : ℕ) (ws : List W) : Bool :=
  if k ≤ (lenW ws)+1 then
    if chainBits cell ws then
      if k < (lenW ws)+1 then false else disjPairGo m ws 0 0
    else true
  else true

def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ ls pz ws => Bool.rec (motive := fun _ => Bool) false (stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws) (chainCheck cell target m60 (k2+3) ws))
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
  simp only [lazyNat, brec, revK_eq, orB_eq, callChk_eq]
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
    change lazyNat (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [lazyNat, brec, brec, ih, bOne_eq, bOne_eq]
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
    change lazyNat (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [lazyNat, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne kidsUOne
  simp only [lazyNat, brec, revK_eq, orB_eq, callChk_eq]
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
  simp only [lazyNat, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem guarded_refute (b value : Bool) (h : !value = true) :
    !(Bool.rec (motive := fun _ => Bool) false value b) = true := by cases b <;> simp_all

theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  apply guarded_refute (chainCheck cell target m60 (k+3) s.ws)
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

theorem splitTest_of_go {m : ℕ} {w : W} {rest : List W}
    (h : disjPairGo m (w :: rest) 0 0 = true) :
    orB (Nat.beq 0 m) (splitTest m w rest) = true := by
  simp only [disjPairGo, stT_eq, st_eq, brec, orB_eq] at h
  simp only [orB_eq, splitTest, st_eq, lor_eq, land_eq, Nat.zero_or, Nat.or_zero] at *
  cases hm : Nat.beq 0 m <;>
    cases ha : Nat.beq (w.s0 ||| ncuts true rest) m <;>
    cases hb : Nat.beq ((w.hi &&& w.s1) ||| ncuts true rest) m <;>
    simp only [hm, ha, hb, Bool.false_or, Bool.true_or, Bool.or_false, Bool.false_eq_true,
      ite_false, ite_true] at * <;>
    split_ifs at h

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
      by_cases hm : Nat.beq 0 (2 ^ pairs.length - 1) = true
      · simp [orB_eq,hm]
      · simp only [orB_eq,hm,Bool.false_or]
        suffices hd : ∀ (pre rest : List W), ws.Perm (pre ++ rest) →
            directedOne (2 ^ pairs.length - 1) rest (ncuts true pre) = true by
          exact hd [] ws (by simp)
        intro pre rest; induction rest generalizing pre with
        | nil => intro _; rfl
        | cons a rest ih =>
          intro hperm
          have hp' := hperm.trans List.perm_middle
          have he : (ws.map W.tt).toFinset = ((a :: (pre ++ rest)).map W.tt).toFinset := by
            ext x; simp only [List.mem_toFinset]; exact (hp'.map W.tt).mem_iff
          have hg := disjPairGo_of_split (a :: (pre ++ rest)) ((hp'.map W.tt).nodup_iff.mp hnd)
            (fun w hw => hwf w (hp'.mem_iff.mpr hw)) R S 0 0 (he ▸ hR) (he ▸ hS) hdisj
            (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
          have hh := splitTest_of_go hg
          simp only [orB_eq, hm, Bool.false_or, splitTest, st_eq, ncuts_append] at hh
          unfold directedOne
          simp only [st_eq, brec]
          rw [show (orB _ _) = true by simpa only [orB_eq,Nat.or_comm] using hh]
          simp only [↓reduceIte]
          have hpnext : ws.Perm ((a :: pre) ++ rest) := hp'
          have hnext := ih (a :: pre) hpnext
          simpa only [ncuts_cons, wsep, Nat.or_comm] using hnext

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

inductive GateCount (M target : ℕ) : List ℕ → Finset ℕ → ℕ → Prop where
  | done : GateCount M target [] {target} 0
  | bin {a b z n : ℕ} {r : Finset ℕ} {zs : List ℕ}
      (hab : a ≠ b) (hz : z ∈ bopM M a b) (hnew : z ∉ r)
      (tail : GateCount M target zs (insert z r) n) :
      GateCount M target (z :: zs) (insert a (insert b r)) n
  | neg {a z n : ℕ} {r : Finset ℕ} {zs : List ℕ}
      (hz : z ∈ uopM M a) (hnew : z ∉ r)
      (tail : GateCount M target zs (insert z r) n) :
      GateCount M target (z :: zs) (insert a r) (n+1)

theorem countTrace {M target : ℕ} {zs : List ℕ} {s : Finset ℕ}
    (h : liveTrace (bopM M) (uopM M) target zs s) : ∃ n, GateCount M target zs s n := by
  induction zs generalizing s with
  | nil => change s = {target} at h; exact ⟨0, h ▸ GateCount.done⟩
  | cons z zs ih =>
    rcases h with ⟨_,⟨A,r,hok,hout,rfl,rfl⟩,ht⟩
    obtain ⟨n,tail⟩ := ih ht
    have hz : z ∉ r := fun h => hout (Finset.mem_union_right _ h)
    rcases hok with ⟨a,b,hab,rfl,hz'⟩ | ⟨a,rfl,hz'⟩
    · exact ⟨_,by simpa using GateCount.bin hab hz' hz tail⟩
    · exact ⟨_,by simpa using GateCount.neg hz' hz tail⟩

theorem countBound {M t n : ℕ} {zs : List ℕ} {s : Finset ℕ}
    (h : GateCount M t zs s n) : s.card+n ≤ zs.length+1 := by
  induction h with
  | done => simp
  | @bin a b z n r zs hab hz hnew tail ih =>
    rw [Finset.card_insert_of_notMem hnew] at ih
    have := Finset.card_insert_le a (insert b r); have := Finset.card_insert_le b r
    simp only [List.length_cons]; omega
  | @neg a z n r zs hz hnew tail ih =>
    rw [Finset.card_insert_of_notMem hnew] at ih
    have := Finset.card_insert_le a r
    simp only [List.length_cons]; omega

def Up (p q w : ℕ) := w.testBit p = true → w.testBit q = true

theorem monGate {M p q a b z : ℕ} (h : z ∈ bopM M a b) (ha : Up p q a) (hb : Up p q b) : Up p q z := by
  intro hp; cases hq : z.testBit q
  · have := bopM_mon M p q a b z h ⟨hp,hq⟩
    rcases this with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · simp [ha h1] at h2
    · simp [hb h1] at h2
  · rfl

theorem monoCount {M t n p q : ℕ} {zs : List ℕ} {s : Finset ℕ}
    (h : GateCount M t zs s n) (hn : n=0) (hu : ∀ w∈s, Up p q w) : Up p q t := by
  induction h with
  | done => exact hu _ (by simp)
  | @bin a b z n r zs hab hz hnew tail ih =>
    apply ih hn; intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hr
    · exact monGate hz (hu _ (by simp)) (hu _ (by simp))
    · exact hu _ (by simp [hr])
  | neg => omega

theorem twoNeg {M t n p q r s : ℕ} {zs : List ℕ} {bank : Finset ℕ}
    (h : GateCount M t zs bank n)
    (hm : M.testBit p=true ∧ M.testBit q=true ∧ M.testBit r=true ∧ M.testBit s=true)
    (ht : t.testBit p=true ∧ t.testBit q=false ∧ t.testBit r=true ∧ t.testBit s=false)
    (hu : ∀ w∈bank, Up p q w ∧ Up q r w ∧ Up r s w) : 2 ≤ n := by
  induction h with
  | done => have h1 := (hu _ (by simp)).1 ht.1; simp [ht.2.1] at h1
  | @bin a b z n bank zs hab hz hnew tail ih =>
    apply ih; intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hr
    · have ha := hu a (by simp); have hb := hu b (by simp)
      exact ⟨monGate hz ha.1 hb.1,monGate hz ha.2.1 hb.2.1, monGate hz ha.2.2 hb.2.2⟩
    · exact hu _ (by simp [hr])
  | @neg a z n bank zs hz hnew tail ih =>
    by_contra! hsmall
    have hn : n=0 := by omega
    have ha := hu a (by simp)
    have hneg : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
    have hzpw : Up p q z ∨ Up r s z := by
      subst z; unfold Up
      simp only [Nat.testBit_xor,hm.1,hm.2.1,hm.2.2.1,hm.2.2.2,Bool.true_xor]
      unfold Up at ha
      cases h1 : a.testBit p <;> cases h2 : a.testBit q <;> cases h3 : a.testBit r <;> cases h4 : a.testBit s <;> simp_all
    rcases hzpw with h1 | h2
    · have hgoal : Up p q t := monoCount tail hn (fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | hr
        · exact h1
        · exact (hu _ (by simp [hr])).1)
      simpa [ht.2.1] using hgoal ht.1
    · have hgoal : Up r s t := monoCount tail hn (fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | hr
        · exact h2
        · exact (hu _ (by simp [hr])).2.2)
      simpa [ht.2.2.2] using hgoal ht.2.2.1

theorem countTightSplit {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {s : Finset ℕ} {n : ℕ} (h : GateCount M target zs s n)
    (htight : s.card+n=zs.length+1) :
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  induction h with
  | done =>
    refine ⟨{target},∅,Finset.Subset.refl _, Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr => ?_⟩
    have hpr := hp _ (List.getElem_mem hr)
    exact Or.inl ⟨target, by simp,hpr.2.1,hpr.2.2.2⟩
  | @bin a b z n rest zs hab hz hzr tail ih =>
    have hc := countBound tail
    rw [Finset.card_insert_of_notMem hzr] at hc
    simp only [List.length_cons] at htight
    have h2 := Finset.card_insert_le a (insert b rest)
    have h1 := Finset.card_insert_le b rest
    have ha_nr : a ∉ rest := by
      intro ha
      rw [Finset.insert_comm,Finset.insert_eq_of_mem ha] at htight; omega
    have hb_nr : b ∉ rest := by
      intro hb
      rw [Finset.insert_eq_of_mem hb] at htight
      have := Finset.card_insert_le a rest
      omega
    have heq : (insert z rest).card + n = zs.length+1 := by rw [Finset.card_insert_of_notMem hzr]; omega
    obtain ⟨R',S',hR',hS',hdisj,hcov⟩ := ih heq
    have hsubR : R'.erase z ⊆ rest := fun u hu =>
      (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
    have hsubS : S'.erase z ⊆ rest := fun u hu =>
      (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
    by_cases hzR : z ∈ R'
    · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
      have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
      refine ⟨insert a (insert b (R'.erase z)), S',
        Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
        hSrest.trans (fun u hu => by simp [hu]), ?_, fun r hr => ?_⟩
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
          hRrest.trans (fun u hu => by simp [hu]),
          Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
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
        exact ⟨R', S', hRrest.trans (fun u hu => by simp [hu]), hSrest.trans (fun u hu => by simp [hu]), hdisj, hcov⟩
  | @neg a z n rest zs hz hzr tail ih =>
    have hc := countBound tail
    rw [Finset.card_insert_of_notMem hzr] at hc
    simp only [List.length_cons] at htight
    have hi := Finset.card_insert_le a rest
    have ha_nr : a ∉ rest := by
      intro ha; rw [Finset.insert_eq_of_mem ha] at htight; omega
    have heq : (insert z rest).card+n=zs.length+1 := by rw [Finset.card_insert_of_notMem hzr]; omega
    obtain ⟨R',S',hR',hS',hdisj,hcov⟩ := ih heq
    have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
    have crop : ∀ V : Finset ℕ, V ⊆ insert z rest → V.erase z ⊆ rest := fun V hV u hu =>
      (Finset.mem_insert.mp (hV (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
    let R := (if z ∈ S' then insert a (R'.erase z) else R'.erase z)
    let S := (if z ∈ R' then insert a (S'.erase z) else S'.erase z)
    have desc : ∀ (u : ℕ), (u ∈ R ↔ (u=a ∧ z∈S') ∨ (u≠z ∧ u∈R')) ∧
        (u ∈ S ↔ (u=a ∧ z∈R') ∨ (u≠z ∧ u∈S')) := by
      intro u; by_cases hR : z∈R' <;> by_cases hS : z∈S' <;> simp only [R,S,hR,hS,ite_true,ite_false,Finset.mem_insert,Finset.mem_erase,and_true,and_false,false_or]
    refine ⟨R,S,?_,?_,?_,fun i hi => ?_⟩
    · intro u hu; rcases (desc u).1.mp hu with ⟨rfl,_⟩ | ⟨hn,hm⟩
      · simp
      · exact Finset.mem_insert_of_mem (crop R' hR' (Finset.mem_erase.mpr ⟨hn,hm⟩))
    · intro u hu; rcases (desc u).2.mp hu with ⟨rfl,_⟩ | ⟨hn,hm⟩
      · simp
      · exact Finset.mem_insert_of_mem (crop S' hS' (Finset.mem_erase.mpr ⟨hn,hm⟩))
    · rw [Finset.disjoint_left]; intro u hu hv
      rcases (desc u).1.mp hu with ⟨rfl,hs⟩ | ⟨hn,hr⟩
      · rcases (desc u).2.mp hv with ⟨_,hr⟩ | ⟨hn,hs'⟩
        · exact Finset.disjoint_left.mp hdisj hr hs
        · exact ha_nr (crop S' hS' (Finset.mem_erase.mpr ⟨hn,hs'⟩))
      · rcases (desc u).2.mp hv with ⟨rfl,_⟩ | ⟨_,hs⟩
        · exact ha_nr (crop R' hR' (Finset.mem_erase.mpr ⟨hn,hr⟩))
        · exact Finset.disjoint_left.mp hdisj hr hs
    · have hpq := hp _ (List.getElem_mem hi)
      rcases hcov i hi with ⟨u,hu,huv⟩ | ⟨u,hu,huv⟩
      · by_cases h : u=z
        · subst u; right; refine ⟨a,(desc _).2.mpr (Or.inl ⟨rfl,hu⟩),?_⟩
          rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpq.1,hpq.2.2.1] at huv
          simpa using huv
        · exact Or.inl ⟨u,(desc _).1.mpr (Or.inr ⟨h,hu⟩),huv⟩
      · by_cases h : u=z
        · subst u; left; refine ⟨a,(desc _).1.mpr (Or.inl ⟨rfl,hu⟩),?_⟩
          rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpq.1,hpq.2.2.1] at huv
          simpa using huv
        · exact Or.inr ⟨u,(desc _).2.mpr (Or.inr ⟨h,hu⟩),huv⟩

theorem goodWire_up (c : FourRows) (w : W) (h : goodWire c w = true) :
    Up c.p c.q w.tt ∧ Up c.q c.r w.tt ∧ Up c.r c.s w.tt := by
  unfold goodWire at h; unfold Up
  cases h1 : w.tt.testBit c.p <;> cases h2 : w.tt.testBit c.q <;>
    cases h3 : w.tt.testBit c.r <;> cases h4 : w.tt.testBit c.s <;> simp_all

theorem allMasks_forward (ws : List W) (w : W) (hw : w ∈ ws) (j : ℕ)
    (hz : (allMasks ws).1.testBit j = false) : w.s0.testBit j = false := by
  induction ws with
  | nil => simp at hw
  | cons a xs ih =>
    change (a.s0 ||| (allMasks xs).1).testBit j = false at hz
    rw [Nat.testBit_lor, Bool.or_eq_false_iff] at hz
    rcases List.mem_cons.mp hw with rfl | hx
    · exact hz.1
    · exact ih hx hz.2

theorem allMasks_reverse (ws : List W) (w : W) (hw : w ∈ ws) (j : ℕ)
    (hz : (allMasks ws).2.testBit j = false) : (w.hi &&& w.s1).testBit j = false := by
  induction ws with
  | nil => simp at hw
  | cons a xs ih =>
    change ((a.hi &&& a.s1) ||| (allMasks xs).2).testBit j = false at hz
    rw [Nat.testBit_lor, Bool.or_eq_false_iff] at hz
    rcases List.mem_cons.mp hw with rfl | hx
    · exact hz.1
    · exact ih hx hz.2

theorem forward_up {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (wf : WWF M pairs lanes w)
    {j p q : ℕ} (h : pairs[j]? = some (p,q)) (hz : w.s0.testBit j = false) : Up p q w.tt := by
  obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp h
  rw [WWF_testBit_s0 wf, dif_pos hj, he] at hz
  unfold Up
  cases h₁ : w.tt.testBit p <;> cases h₂ : w.tt.testBit q <;> simp_all

theorem reverse_up {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (wf : WWF M pairs lanes w)
    {j p q : ℕ} (h : pairs[j]? = some (p,q)) (hz : (w.hi &&& w.s1).testBit j = false) : Up q p w.tt := by
  obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp h
  rw [WWF_testBit_sA wf, dif_pos hj, he] at hz
  unfold Up
  cases h₁ : w.tt.testBit p <;> cases h₂ : w.tt.testBit q <;> simp_all

theorem chainBits_sound {M target : ℕ} {pairs lanes : List (ℕ × ℕ)} {ws : List W}
    (layoutOK : checkedLayout M target pairs = true) (wf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hit : chainBits M ws = true) :
    ∃ c : FourRows, rowValid M target c ∧ ∀ w ∈ ws, Up c.p c.q w.tt ∧ Up c.q c.r w.tt ∧ Up c.r c.s w.tt := by
  cases hl : layouts M with
  | none => simp [chainBits, hl] at hit
  | some h =>
    simp only [chainBits,hl] at hit
    split at hit
    · contradiction
    · have hclear := of_decide_eq_true hit
      obtain ⟨hj,hp,hq,hr⟩ := hclear
      simp only [checkedLayout,hl] at layoutOK
      have hh := of_decide_eq_true (List.all_eq_true.mp layoutOK _ (List.mem_range.mpr hj))
      obtain ⟨hv, pp, qq, rr⟩ := hh
      refine ⟨_,hv,?_⟩
      intro w hw
      exact ⟨forward_up (wf w hw) pp (allMasks_forward ws w hw _ hp),
             reverse_up (wf w hw) qq (allMasks_reverse ws w hw _ hq),
             forward_up (wf w hw) rr (allMasks_forward ws w hw _ hr)⟩

theorem chainCheck_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (layoutOK : checkedLayout M target pairs = true)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) : chainCheck M target (2^pairs.length-1) k ws=true := by
  unfold chainCheck; split
  next hg =>
    have hs := hg
    split
    next hc =>
      obtain ⟨c,⟨hm,hgoal⟩,hw⟩ := chainBits_sound layoutOK hwf hc
      obtain ⟨n,ht⟩ := countTrace h
      have hn := twoNeg ht hm hgoal (fun u hu => by
        obtain ⟨w,hw',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
        exact hw w hw')
      have hb := countBound ht
      rw [lenW_eq] at hs
      have he : (ws.map W.tt).toFinset.card=ws.length := by rw [List.toFinset_card_of_nodup hnd,List.length_map]
      have henough : ¬ k < (lenW ws)+1 := by rw [lenW_eq]; omega
      rw [if_neg henough]
      have htight : (ws.map W.tt).toFinset.card+n=zs.length+1 := by omega
      obtain ⟨R,S,hR,hS,hd,hcov⟩ := countTightSplit hp ht htight
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hd
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp,by simp⟩)
    next => rfl
  next => rfl

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (layoutOK : checkedLayout M target pairs = true)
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
        have hg := chainCheck_live layoutOK hp hnd hwf (livePor_to_trace hpor) hle
        change Bool.rec (motive := fun _ => Bool) false (_ : Bool)
          (chainCheck M target (2 ^ pairs.length - 1) (k+3) ws) = true
        rw [hg]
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
def fullCellMask : ℕ := 18446744073709551615

def NM : ℕ := 64
def CELL_FULL : ℕ := fullCellMask
def TARGET_FULL : ℕ := 17908827804393853149

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def f (x : Fin 6 → Bool) : Bool := (17908827804393853149 : ℕ).testBit (tableIndex x)

def allCells : List (Fin 6 → Bool) := (List.range 64).map (fun r i => r.testBit i.val)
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
  Nat.ble K 30 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 31) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt) && checkedLayout M target pairs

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
  obtain ⟨hchk,layoutOK⟩ := Bool.and_eq_true_iff.mp hchk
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
        have hmem : (p, q) ∈ originalPairs M target (List.range NM) := by
          simp only [originalPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact positive_mkPairs (List.length_pos_of_mem hmem)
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
  have h1 := noptF_complete ht0 ht1 layoutOK hpairs hL_props K 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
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
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 6 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 6).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map f) = TARGET_FULL := by decide +kernel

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
lemma node252645135 : SubRefute 252645135 6 :=
  prove_node (M := 252645135) (target := 134742029) (ngoal := 117903106) (m60 := (2 ^ 55 - 1)) (guard := packedGuard 0) (binit := packedBInit 6 []) (K := 6) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node4278255360 : SubRefute 4278255360 5 :=
  prove_node (M := 4278255360) (target := 3355496448) (ngoal := 922758912) (m60 := (2 ^ 60 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node3435973836 : SubRefute 3435973836 5 :=
  prove_node (M := 3435973836) (target := 3364405452) (ngoal := 71568384) (m60 := (2 ^ 55 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node1431655765 : SubRefute 1431655765 5 :=
  prove_node (M := 1431655765) (target := 1073762389) (ngoal := 357893376) (m60 := (2 ^ 63 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node4042322160 : SubRefute 4042322160 4 :=
  prove_node (M := 4042322160) (target := 3229667536) (ngoal := 812654624) (m60 := (2 ^ 63 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node65535 : SubRefute 65535 4 :=
  prove_node (M := 65535) (target := 53469) (ngoal := 12066) (m60 := (2 ^ 63 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node858993459 : SubRefute 858993459 4 :=
  prove_node (M := 858993459) (target := 4113) (ngoal := 858989346) (m60 := (2 ^ 39 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node983055 : SubRefute 983055 3 :=
  prove_node (M := 983055) (target := 524301) (ngoal := 458754) (m60 := (2 ^ 16 - 1)) (guard := packedGuard 0) (binit := packedBInit 3 []) (K := 3) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node15728880 : SubRefute 15728880 3 :=
  prove_node (M := 15728880) (target := 8388816) (ngoal := 7340064) (m60 := (2 ^ 16 - 1)) (guard := packedGuard 0) (binit := packedBInit 3 []) (K := 3) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node4294967295 : SubRefute 4294967295 9 :=
  prove_node (M := 4294967295) (target := 3364409565) (ngoal := 930557730) (m60 := (2 ^ 285 - 1)) (guard := packedGuard 9) (binit := packedBInit 9 [(252645135, 7), (4278255360, 6), (3435973836, 6), (1431655765, 6), (4042322160, 5), (65535, 5), (858993459, 5), (983055, 4), (15728880, 4)]) (K := 9) (lanes := [(252645135, 7), (4278255360, 6), (3435973836, 6), (1431655765, 6), (4042322160, 5), (65535, 5), (858993459, 5), (983055, 4), (15728880, 4)]) (ball_cons node252645135 (ball_cons node4278255360 (ball_cons node3435973836 (ball_cons node1431655765 (ball_cons node4042322160 (ball_cons node65535 (ball_cons node858993459 (ball_cons node983055 (ball_cons node15728880 ball_nil))))))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node67555025218437360 : SubRefute 67555025218437360 6 :=
  prove_node (M := 67555025218437360) (target := 36028797027352784) (ngoal := 31526228191084576) (m60 := (2 ^ 55 - 1)) (guard := packedGuard 0) (binit := packedBInit 6 []) (K := 6) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node264913582878960 : SubRefute 264913582878960 5 :=
  prove_node (M := 264913582878960) (target := 263882790719696) (ngoal := 1030792159264) (m60 := (2 ^ 60 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node17361641481138401520 : SubRefute 17361641481138401520 9 :=
  prove_node (M := 17361641481138401520) (target := 17330115252142002384) (ngoal := 31526228996399136) (m60 := (2 ^ 297 - 1)) (guard := packedGuard 2) (binit := packedBInit 9 [(67555025218437360, 7), (264913582878960, 6)]) (K := 9) (lanes := [(67555025218437360, 7), (264913582878960, 6)]) (ball_cons node67555025218437360 (ball_cons node264913582878960 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node281470681808895 : SubRefute 281470681808895 7 :=
  prove_node (M := 281470681808895) (target := 263882790719709) (ngoal := 17587891089186) (m60 := (2 ^ 247 - 1)) (guard := packedGuard 0) (binit := packedBInit 7 []) (K := 7) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node12297829382473034410 : SubRefute 12297829382473034410 7 :=
  prove_node (M := 12297829382473034410) (target := 12144132319355633800) (ngoal := 153697063117400610) (m60 := (2 ^ 252 - 1)) (guard := packedGuard 0) (binit := packedBInit 7 []) (K := 7) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node18374966859414961920 : SubRefute 18374966859414961920 7 :=
  prove_node (M := 18374966859414961920) (target := 17870547207552290816) (ngoal := 504419651862671104) (m60 := (2 ^ 255 - 1)) (guard := packedGuard 0) (binit := packedBInit 7 []) (K := 7) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node6148914691236517205 : SubRefute 6148914691236517205 7 :=
  prove_node (M := 6148914691236517205) (target := 5764695485038219349) (ngoal := 384219206198297856) (m60 := (2 ^ 231 - 1)) (guard := packedGuard 0) (binit := packedBInit 7 []) (K := 7) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node3689348814741910323 : SubRefute 3689348814741910323 7 :=
  prove_node (M := 3689348814741910323) (target := 3458817290378678289) (ngoal := 230531524363232034) (m60 := (2 ^ 175 - 1)) (guard := packedGuard 0) (binit := packedBInit 7 []) (K := 7) (lanes := []) ball_nil (by decide +kernel)

def fullCell_L : List (ℕ × ℕ) := [(4294967295, 10), (17361641481138401520, 10), (281470681808895, 8), (12297829382473034410, 8), (18374966859414961920, 8), (6148914691236517205, 8), (3689348814741910323, 8), (252645135, 7), (67555025218437360, 7), (3435973836, 6), (4278255360, 6), (1431655765, 6), (264913582878960, 6), (4042322160, 5), (65535, 5), (858993459, 5), (983055, 4), (15728880, 4)]
def fullCell_M : ℕ := 2 ^ 227 - 1
def fullCell_g : ℕ := (Nat.lor (Nat.shiftLeft 8935713546370 64) 585610922974906400)
def fullCell_b : ℕ := (Nat.lor (Nat.shiftLeft 11169573758618 64) 7612655986030037154)
def fullCell_w0 : ℕ := Nat.lor (Nat.shiftLeft 2114453503 64) 17888237246776049784
def fullCell_w1 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w0 64) 283726792072429173
def fullCell_w2 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w1 64) 14942520507881947280
def fullCell_w3 : ℕ := Nat.lor (Nat.shiftLeft 18632305879 64) 3258293079100073340
def fullCell_w4 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w3 64) 5067119313756421365
def fullCell_w5 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w4 64) 14636266925253933980
def fullCell_w6 : ℕ := Nat.lor (Nat.shiftLeft 671453992 64) 14990232137865625600
def fullCell_w7 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w6 64) 117093592794923520
def fullCell_w8 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w7 64) 306253583777529856
def fullCell_w9 : ℕ := Nat.lor (Nat.shiftLeft 17860760360 64) 15350520108055274756
def fullCell_w10 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w9 64) 5017579707273839232
def fullCell_w11 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w10 64) 306253584927046412
def fullCell_w12 : ℕ := Nat.lor (Nat.shiftLeft 4 64) 1073741824
def fullCell_w13 : ℕ := Nat.lor (Nat.shiftLeft 4 64) 1074003968
def fullCell_w14 : ℕ := Nat.lor (Nat.shiftLeft 15032909823 64) 18428747267386110079
def fullCell_w15 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w14 64) 14123286265658666623
def fullCell_w16 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w15 64) 16059404436843987089
def fullCell_w17 : ℕ := Nat.lor (Nat.shiftLeft 15586344811 64) 18429859663625244775
def fullCell_w18 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w17 64) 10659686099153382971
def fullCell_w19 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w18 64) 6113074796896649361
def fullCell_w20 : ℕ := Nat.lor (Nat.shiftLeft 213140 64) 13503667707928
def fullCell_w21 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w20 64) 4616521671112130628
def fullCell_w22 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w21 64) 9946329639947337728
def fullCell_w23 : ℕ := Nat.lor (Nat.shiftLeft 553861268 64) 1139403574550552
def fullCell_w24 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w23 64) 5769443175718977604
def fullCell_w25 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w24 64) 9946329639947337728
def fullCell_w26 : ℕ := Nat.lor (Nat.shiftLeft 67108864 64) 68719476736
def fullCell_w27 : ℕ := Nat.lor (Nat.shiftLeft 67108864 64) 18014467228958720
def fullCell_w28 : ℕ := Nat.lor (Nat.shiftLeft 17179345888 64) 4611684923077033983
def fullCell_w29 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w28 64) 18158513723310038926
def fullCell_w30 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w29 64) 18408938225243313674
def fullCell_w31 : ℕ := Nat.lor (Nat.shiftLeft 5338860016 64) 9918858224424152919
def fullCell_w32 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w31 64) 9010301002792963982
def fullCell_w33 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w32 64) 17256015962574739339
def fullCell_w34 : ℕ := Nat.lor (Nat.shiftLeft 11840520704 64) 3916198735578960040
def fullCell_w35 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w34 64) 9223372036856958976
def fullCell_w36 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w35 64) 1152922331388051456
def fullCell_w37 : ℕ := Nat.lor (Nat.shiftLeft 11840555536 64) 13139570772505039016
def fullCell_w38 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w37 64) 9298531353196843008
def fullCell_w39 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w38 64) 1152922400107528577
def fullCell_w40 : ℕ := Nat.lor (Nat.shiftLeft 4294967296 64) 4398046511104
def fullCell_w41 : ℕ := Nat.lor (Nat.shiftLeft 274877923584 64) 281474976710720
def fullCell_w42 : ℕ := Nat.lor (Nat.shiftLeft 279172890880 64) 285873023221824
def fullCell_w43 : ℕ := Nat.lor (Nat.shiftLeft 17179868160 64) 4611686014132944768
def fullCell_w44 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w43 64) 5941451208
def fullCell_w45 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w44 64) 12759169318253549058
def fullCell_w46 : ℕ := Nat.lor (Nat.shiftLeft 11943227906 64) 3916142637803747232
def fullCell_w47 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w46 64) 9250420230686077425
def fullCell_w48 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w47 64) 12754665718574798450
def fullCell_w49 : ℕ := Nat.lor (Nat.shiftLeft 5236640768 64) 695543376329721856
def fullCell_w50 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w49 64) 4328654856
def fullCell_w51 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w50 64) 4503599678750720
def fullCell_w52 : ℕ := Nat.lor (Nat.shiftLeft 5236641282 64) 695543376330246176
def fullCell_w53 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w52 64) 9250420233401935929
def fullCell_w54 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w53 64) 4503599678750832
def fullCell_w55 : ℕ := Nat.lor (Nat.shiftLeft 279172874240 64) 281474976710656
def fullCell_w56 : ℕ := Nat.lor (Nat.shiftLeft 279172874240 64) 1153202979600334848
def fullCell_w57 : ℕ := Nat.lor (Nat.shiftLeft 17179869183 64) 13835075647467683840
def fullCell_w58 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w57 64) 2895057484
def fullCell_w59 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w58 64) 6217088611645390848
def fullCell_w60 : ℕ := Nat.lor (Nat.shiftLeft 17146299292 64) 13844223430656787969
def fullCell_w61 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w60 64) 1840952178711139150
def fullCell_w62 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w61 64) 3945584312658740227
def fullCell_w63 : ℕ := Nat.lor (Nat.shiftLeft 33569891 64) 153553993728
def fullCell_w64 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w63 64) 134217728
def fullCell_w65 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w64 64) 4613376105238233088
def fullCell_w66 : ℕ := Nat.lor (Nat.shiftLeft 33569891 64) 9148090297091585
def fullCell_w67 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w66 64) 1840952176084517122
def fullCell_w68 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w67 64) 6955247911489815555
def fullCell_w69 : ℕ := Nat.lor (Nat.shiftLeft 1048832 64) 4096
def fullCell_w70 : ℕ := Nat.lor (Nat.shiftLeft 17179869183 64) 18446726481523507200
def fullCell_w71 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w70 64) 2385467968
def fullCell_w72 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w71 64) 5122753454159167488
def fullCell_w73 : ℕ := Nat.lor (Nat.shiftLeft 14930149375 64) 4593443886919469126
def fullCell_w74 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w73 64) 2454322741147336256
def fullCell_w75 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w74 64) 5059232468936884368
def fullCell_w76 : ℕ := Nat.lor (Nat.shiftLeft 2249719808 64) 13853283560024178688
def fullCell_w77 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w76 64) 0
def fullCell_w78 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w77 64) 72528185014616064
def fullCell_w79 : ℕ := Nat.lor (Nat.shiftLeft 2249719808 64) 13853284525444319302
def fullCell_w80 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w79 64) 2454322738761868288
def fullCell_w81 : ℕ := Nat.lor (Nat.shiftLeft fullCell_w80 64) 81535384806949008
def fullCell_w82 : ℕ := Nat.lor (Nat.shiftLeft 279241048068 64) 1170940301162840065
def fullCell_I : List W := [⟨12297829382473034410, fullCell_w2, fullCell_w5, fullCell_w8, fullCell_w11, fullCell_w12, 262144, fullCell_w13⟩, ⟨14757395258967641292, fullCell_w16, fullCell_w19, fullCell_w22, fullCell_w25, fullCell_w26, 18014398509481984, fullCell_w27⟩, ⟨17361641481138401520, fullCell_w30, fullCell_w33, fullCell_w36, fullCell_w39, fullCell_w40, fullCell_w41, fullCell_w42⟩, ⟨18374966859414961920, fullCell_w45, fullCell_w48, fullCell_w51, fullCell_w54, fullCell_w55, 1152921504623624192, fullCell_w56⟩, ⟨18446462603027742720, fullCell_w59, fullCell_w62, fullCell_w65, fullCell_w68, fullCell_w69, 0, fullCell_w69⟩, ⟨18446744069414584320, fullCell_w72, fullCell_w75, fullCell_w78, fullCell_w81, fullCell_w82, 0, fullCell_w82⟩]
def fullCell_root : List St := (fullCell_I.sublists.filter (okRoot fullCell_M fullCell_g fullCell_b 12)).map (fun l => ⟨0, Nat.sub fullCell_b (sumC l), l⟩)
abbrev fullCell_f (k : ℕ) (s : St) : Bool := !noptF fullCellMask 17908827804393853149 537916269315698466 fullCell_M fullCell_g k s.ls s.pz s.ws
theorem frontAll {x y : List St} {f : St → Bool} (h : x = y) (ha : y.all f = true) : x.all f = true := h.symm ▸ ha
def frontNat0 : ℕ := Nat.lor (Nat.shiftLeft 10331784569994 64) 5252197825844492385
def frontNat1 : ℕ := Nat.lor (Nat.shiftLeft 524287 64) 17870293217010745464
def frontNat2 : ℕ := Nat.lor (Nat.shiftLeft frontNat1 64) 283726792038870645
def frontNat3 : ℕ := Nat.lor (Nat.shiftLeft frontNat2 64) 14870454117734219920
def frontNat4 : ℕ := Nat.lor (Nat.shiftLeft 11331 64) 3243717643434098788
def frontNat5 : ℕ := Nat.lor (Nat.shiftLeft frontNat4 64) 162692549561084977
def frontNat6 : ℕ := Nat.lor (Nat.shiftLeft frontNat5 64) 4617879707550679184
def frontNat7 : ℕ := Nat.lor (Nat.shiftLeft 512956 64) 14987989443673128984
def frontNat8 : ℕ := Nat.lor (Nat.shiftLeft frontNat7 64) 121597192431206980
def frontNat9 : ℕ := Nat.lor (Nat.shiftLeft frontNat8 64) 10252574410183540736
def frontNat10 : ℕ := Nat.lor (Nat.shiftLeft 512956 64) 15349403313769611292
def frontNat11 : ℕ := Nat.lor (Nat.shiftLeft frontNat10 64) 122160142384628292
def frontNat12 : ℕ := Nat.lor (Nat.shiftLeft frontNat11 64) 10252574410183540736
def frontNat13 : ℕ := Nat.lor (Nat.shiftLeft 67108868 64) 69793218560
def frontW0 : W := ⟨9838263505978427528, frontNat3, frontNat6, frontNat9, frontNat12, frontNat13, 0, frontNat13⟩
def frontNat14 : ℕ := Nat.lor (Nat.shiftLeft 2114453503 64) 17888237246776049784
def frontNat15 : ℕ := Nat.lor (Nat.shiftLeft frontNat14 64) 283726792072429173
def frontNat16 : ℕ := Nat.lor (Nat.shiftLeft frontNat15 64) 14942520507881947280
def frontNat17 : ℕ := Nat.lor (Nat.shiftLeft 18632305879 64) 3258293079100073340
def frontNat18 : ℕ := Nat.lor (Nat.shiftLeft frontNat17 64) 5067119313756421365
def frontNat19 : ℕ := Nat.lor (Nat.shiftLeft frontNat18 64) 14636266925253933980
def frontNat20 : ℕ := Nat.lor (Nat.shiftLeft 671453992 64) 14990232137865625600
def frontNat21 : ℕ := Nat.lor (Nat.shiftLeft frontNat20 64) 117093592794923520
def frontNat22 : ℕ := Nat.lor (Nat.shiftLeft frontNat21 64) 306253583777529856
def frontNat23 : ℕ := Nat.lor (Nat.shiftLeft 17860760360 64) 15350520108055274756
def frontNat24 : ℕ := Nat.lor (Nat.shiftLeft frontNat23 64) 5017579707273839232
def frontNat25 : ℕ := Nat.lor (Nat.shiftLeft frontNat24 64) 306253584927046412
def frontNat26 : ℕ := Nat.lor (Nat.shiftLeft 4 64) 1073741824
def frontNat27 : ℕ := Nat.lor (Nat.shiftLeft 4 64) 1074003968
def frontW1 : W := ⟨12297829382473034410, frontNat16, frontNat19, frontNat22, frontNat25, frontNat26, 262144, frontNat27⟩
def frontNat28 : ℕ := Nat.lor (Nat.shiftLeft 15032909823 64) 18428747267386110079
def frontNat29 : ℕ := Nat.lor (Nat.shiftLeft frontNat28 64) 14123286265658666623
def frontNat30 : ℕ := Nat.lor (Nat.shiftLeft frontNat29 64) 16059404436843987089
def frontNat31 : ℕ := Nat.lor (Nat.shiftLeft 15586344811 64) 18429859663625244775
def frontNat32 : ℕ := Nat.lor (Nat.shiftLeft frontNat31 64) 10659686099153382971
def frontNat33 : ℕ := Nat.lor (Nat.shiftLeft frontNat32 64) 6113074796896649361
def frontNat34 : ℕ := Nat.lor (Nat.shiftLeft 213140 64) 13503667707928
def frontNat35 : ℕ := Nat.lor (Nat.shiftLeft frontNat34 64) 4616521671112130628
def frontNat36 : ℕ := Nat.lor (Nat.shiftLeft frontNat35 64) 9946329639947337728
def frontNat37 : ℕ := Nat.lor (Nat.shiftLeft 553861268 64) 1139403574550552
def frontNat38 : ℕ := Nat.lor (Nat.shiftLeft frontNat37 64) 5769443175718977604
def frontNat39 : ℕ := Nat.lor (Nat.shiftLeft frontNat38 64) 9946329639947337728
def frontNat40 : ℕ := Nat.lor (Nat.shiftLeft 67108864 64) 68719476736
def frontNat41 : ℕ := Nat.lor (Nat.shiftLeft 67108864 64) 18014467228958720
def frontW2 : W := ⟨14757395258967641292, frontNat30, frontNat33, frontNat36, frontNat39, frontNat40, 18014398509481984, frontNat41⟩
def frontNat42 : ℕ := Nat.lor (Nat.shiftLeft 17179345888 64) 4611684923077033983
def frontNat43 : ℕ := Nat.lor (Nat.shiftLeft frontNat42 64) 18158513723310038926
def frontNat44 : ℕ := Nat.lor (Nat.shiftLeft frontNat43 64) 18408938225243313674
def frontNat45 : ℕ := Nat.lor (Nat.shiftLeft 5338860016 64) 9918858224424152919
def frontNat46 : ℕ := Nat.lor (Nat.shiftLeft frontNat45 64) 9010301002792963982
def frontNat47 : ℕ := Nat.lor (Nat.shiftLeft frontNat46 64) 17256015962574739339
def frontNat48 : ℕ := Nat.lor (Nat.shiftLeft 11840520704 64) 3916198735578960040
def frontNat49 : ℕ := Nat.lor (Nat.shiftLeft frontNat48 64) 9223372036856958976
def frontNat50 : ℕ := Nat.lor (Nat.shiftLeft frontNat49 64) 1152922331388051456
def frontNat51 : ℕ := Nat.lor (Nat.shiftLeft 11840555536 64) 13139570772505039016
def frontNat52 : ℕ := Nat.lor (Nat.shiftLeft frontNat51 64) 9298531353196843008
def frontNat53 : ℕ := Nat.lor (Nat.shiftLeft frontNat52 64) 1152922400107528577
def frontNat54 : ℕ := Nat.lor (Nat.shiftLeft 4294967296 64) 4398046511104
def frontNat55 : ℕ := Nat.lor (Nat.shiftLeft 274877923584 64) 281474976710720
def frontNat56 : ℕ := Nat.lor (Nat.shiftLeft 279172890880 64) 285873023221824
def frontW3 : W := ⟨17361641481138401520, frontNat44, frontNat47, frontNat50, frontNat53, frontNat54, frontNat55, frontNat56⟩
def frontNat57 : ℕ := Nat.lor (Nat.shiftLeft 17179868160 64) 4611686014132944768
def frontNat58 : ℕ := Nat.lor (Nat.shiftLeft frontNat57 64) 5941451208
def frontNat59 : ℕ := Nat.lor (Nat.shiftLeft frontNat58 64) 12759169318253549058
def frontNat60 : ℕ := Nat.lor (Nat.shiftLeft 11943227906 64) 3916142637803747232
def frontNat61 : ℕ := Nat.lor (Nat.shiftLeft frontNat60 64) 9250420230686077425
def frontNat62 : ℕ := Nat.lor (Nat.shiftLeft frontNat61 64) 12754665718574798450
def frontNat63 : ℕ := Nat.lor (Nat.shiftLeft 5236640768 64) 695543376329721856
def frontNat64 : ℕ := Nat.lor (Nat.shiftLeft frontNat63 64) 4328654856
def frontNat65 : ℕ := Nat.lor (Nat.shiftLeft frontNat64 64) 4503599678750720
def frontNat66 : ℕ := Nat.lor (Nat.shiftLeft 5236641282 64) 695543376330246176
def frontNat67 : ℕ := Nat.lor (Nat.shiftLeft frontNat66 64) 9250420233401935929
def frontNat68 : ℕ := Nat.lor (Nat.shiftLeft frontNat67 64) 4503599678750832
def frontNat69 : ℕ := Nat.lor (Nat.shiftLeft 279172874240 64) 281474976710656
def frontNat70 : ℕ := Nat.lor (Nat.shiftLeft 279172874240 64) 1153202979600334848
def frontW4 : W := ⟨18374966859414961920, frontNat59, frontNat62, frontNat65, frontNat68, frontNat69, 1152921504623624192, frontNat70⟩
def frontNat71 : ℕ := Nat.lor (Nat.shiftLeft 17179869183 64) 13835075647467683840
def frontNat72 : ℕ := Nat.lor (Nat.shiftLeft frontNat71 64) 2895057484
def frontNat73 : ℕ := Nat.lor (Nat.shiftLeft frontNat72 64) 6217088611645390848
def frontNat74 : ℕ := Nat.lor (Nat.shiftLeft 17146299292 64) 13844223430656787969
def frontNat75 : ℕ := Nat.lor (Nat.shiftLeft frontNat74 64) 1840952178711139150
def frontNat76 : ℕ := Nat.lor (Nat.shiftLeft frontNat75 64) 3945584312658740227
def frontNat77 : ℕ := Nat.lor (Nat.shiftLeft 33569891 64) 153553993728
def frontNat78 : ℕ := Nat.lor (Nat.shiftLeft frontNat77 64) 134217728
def frontNat79 : ℕ := Nat.lor (Nat.shiftLeft frontNat78 64) 4613376105238233088
def frontNat80 : ℕ := Nat.lor (Nat.shiftLeft 33569891 64) 9148090297091585
def frontNat81 : ℕ := Nat.lor (Nat.shiftLeft frontNat80 64) 1840952176084517122
def frontNat82 : ℕ := Nat.lor (Nat.shiftLeft frontNat81 64) 6955247911489815555
def frontNat83 : ℕ := Nat.lor (Nat.shiftLeft 1048832 64) 4096
def frontW5 : W := ⟨18446462603027742720, frontNat73, frontNat76, frontNat79, frontNat82, frontNat83, 0, frontNat83⟩
def frontNat84 : ℕ := Nat.lor (Nat.shiftLeft 17179869183 64) 18446726481523507200
def frontNat85 : ℕ := Nat.lor (Nat.shiftLeft frontNat84 64) 2385467968
def frontNat86 : ℕ := Nat.lor (Nat.shiftLeft frontNat85 64) 5122753454159167488
def frontNat87 : ℕ := Nat.lor (Nat.shiftLeft 14930149375 64) 4593443886919469126
def frontNat88 : ℕ := Nat.lor (Nat.shiftLeft frontNat87 64) 2454322741147336256
def frontNat89 : ℕ := Nat.lor (Nat.shiftLeft frontNat88 64) 5059232468936884368
def frontNat90 : ℕ := Nat.lor (Nat.shiftLeft 2249719808 64) 13853283560024178688
def frontNat91 : ℕ := Nat.lor (Nat.shiftLeft frontNat90 64) 0
def frontNat92 : ℕ := Nat.lor (Nat.shiftLeft frontNat91 64) 72528185014616064
def frontNat93 : ℕ := Nat.lor (Nat.shiftLeft 2249719808 64) 13853284525444319302
def frontNat94 : ℕ := Nat.lor (Nat.shiftLeft frontNat93 64) 2454322738761868288
def frontNat95 : ℕ := Nat.lor (Nat.shiftLeft frontNat94 64) 81535384806949008
def frontNat96 : ℕ := Nat.lor (Nat.shiftLeft 279241048068 64) 1170940301162840065
def frontW6 : W := ⟨18446744069414584320, frontNat86, frontNat89, frontNat92, frontNat95, frontNat96, 0, frontNat96⟩
def frontNat97 : ℕ := Nat.lor (Nat.shiftLeft 10331851678862 64) 5234183497127966817
def frontNat98 : ℕ := Nat.lor (Nat.shiftLeft 17146839039 64) 18446691297151414399
def frontNat99 : ℕ := Nat.lor (Nat.shiftLeft frontNat98 64) 14123286265692225151
def frontNat100 : ℕ := Nat.lor (Nat.shiftLeft frontNat99 64) 16131470826991714449
def frontNat101 : ℕ := Nat.lor (Nat.shiftLeft 34218639359 64) 18444435099291219327
def frontNat102 : ℕ := Nat.lor (Nat.shiftLeft frontNat101 64) 15564112863348719359
def frontNat103 : ℕ := Nat.lor (Nat.shiftLeft frontNat102 64) 16131462014599904157
def frontNat104 : ℕ := Nat.lor (Nat.shiftLeft 134283264 64) 2256197860196352
def frontNat105 : ℕ := Nat.lor (Nat.shiftLeft frontNat104 64) 325455978692608
def frontNat106 : ℕ := Nat.lor (Nat.shiftLeft frontNat105 64) 8813541326848
def frontNat107 : ℕ := Nat.lor (Nat.shiftLeft 17340366848 64) 2256197860197632
def frontNat108 : ℕ := Nat.lor (Nat.shiftLeft frontNat107 64) 1441477509613879424
def frontNat109 : ℕ := Nat.lor (Nat.shiftLeft frontNat108 64) 8814690843404
def frontW7 : W := ⟨17216961135462248174, frontNat100, frontNat103, frontNat106, frontNat109, 0, 18014398509744128, 18014398509744128⟩
def frontNat110 : ℕ := Nat.lor (Nat.shiftLeft 10048450929546 64) 5269922090723194913
def frontNat111 : ℕ := Nat.lor (Nat.shiftLeft 2113930208 64) 4053178096143532152
def frontNat112 : ℕ := Nat.lor (Nat.shiftLeft frontNat111 64) 6957325828
def frontNat113 : ℕ := Nat.lor (Nat.shiftLeft frontNat112 64) 14940743456434683904
def frontNat114 : ℕ := Nat.lor (Nat.shiftLeft 370149584 64) 659434300202231124
def frontNat115 : ℕ := Nat.lor (Nat.shiftLeft frontNat114 64) 4900483748129148036
def frontNat116 : ℕ := Nat.lor (Nat.shiftLeft frontNat115 64) 14634489940517065608
def frontNat117 : ℕ := Nat.lor (Nat.shiftLeft 1744831264 64) 3465801389983432744
def frontNat118 : ℕ := Nat.lor (Nat.shiftLeft frontNat117 64) 2485146112
def frontNat119 : ℕ := Nat.lor (Nat.shiftLeft frontNat118 64) 306253585786601472
def frontNat120 : ℕ := Nat.lor (Nat.shiftLeft 1745881904 64) 3537858984025564460
def frontNat121 : ℕ := Nat.lor (Nat.shiftLeft frontNat120 64) 4900483746142114432
def frontNat122 : ℕ := Nat.lor (Nat.shiftLeft frontNat121 64) 306253655655584648
def frontNat123 : ℕ := Nat.lor (Nat.shiftLeft 4294967300 64) 4399120252928
def frontW8 : W := ⟨11574427654092267680, frontNat113, frontNat116, frontNat119, frontNat122, frontNat123, 0, frontNat123⟩
def frontNat124 : ℕ := Nat.lor (Nat.shiftLeft 9773573039242 64) 4116727907215882337
def frontNat125 : ℕ := Nat.lor (Nat.shiftLeft 2114452480 64) 4053179187199442944
def frontNat126 : ℕ := Nat.lor (Nat.shiftLeft frontNat125 64) 4330641472
def frontNat127 : ℕ := Nat.lor (Nat.shiftLeft frontNat126 64) 9299981748769128448
def frontNat128 : ℕ := Nat.lor (Nat.shiftLeft 1183981570 64) 2598797205146805536
def frontNat129 : ℕ := Nat.lor (Nat.shiftLeft frontNat128 64) 18014537024303345
def frontNat130 : ℕ := Nat.lor (Nat.shiftLeft frontNat129 64) 9295469353979875856
def frontNat131 : ℕ := Nat.lor (Nat.shiftLeft 939908096 64) 1742612358204882944
def frontNat132 : ℕ := Nat.lor (Nat.shiftLeft frontNat131 64) 4328523776
def frontNat133 : ℕ := Nat.lor (Nat.shiftLeft frontNat132 64) 4512395871387648
def frontNat134 : ℕ := Nat.lor (Nat.shiftLeft 949345282 64) 2030842734357128480
def frontNat135 : ℕ := Nat.lor (Nat.shiftLeft frontNat134 64) 18014541350709425
def frontNat136 : ℕ := Nat.lor (Nat.shiftLeft frontNat135 64) 4512396953522704
def frontNat137 : ℕ := Nat.lor (Nat.shiftLeft 279172874244 64) 281476050452480
def frontW9 : W := ⟨12249977906276641280, frontNat127, frontNat130, frontNat133, frontNat136, frontNat137, 0, frontNat137⟩
def frontNat138 : ℕ := Nat.lor (Nat.shiftLeft 10052745913486 64) 2964087878642448481
def frontNat139 : ℕ := Nat.lor (Nat.shiftLeft 17179869183 64) 18446744073709551608
def frontNat140 : ℕ := Nat.lor (Nat.shiftLeft frontNat139 64) 283726793683238909
def frontNat141 : ℕ := Nat.lor (Nat.shiftLeft frontNat140 64) 18401708077366367890
def frontNat142 : ℕ := Nat.lor (Nat.shiftLeft 29391552215 64) 4575638511757015036
def frontNat143 : ℕ := Nat.lor (Nat.shiftLeft frontNat142 64) 14299525007418195445
def frontNat144 : ℕ := Nat.lor (Nat.shiftLeft frontNat143 64) 18095463289848856574
def frontNat145 : ℕ := Nat.lor (Nat.shiftLeft 4968186152 64) 13871105561952536576
def frontNat146 : ℕ := Nat.lor (Nat.shiftLeft frontNat145 64) 108086393540313608
def frontNat147 : ℕ := Nat.lor (Nat.shiftLeft frontNat146 64) 306244787584892928
def frontNat148 : ℕ := Nat.lor (Nat.shiftLeft 22148055336 64) 13871105561952536580
def frontNat149 : ℕ := Nat.lor (Nat.shiftLeft frontNat148 64) 14231971000815583752
def frontNat150 : ℕ := Nat.lor (Nat.shiftLeft frontNat149 64) 306244787652274540
def frontW10 : W := ⟨18422818335611355050, frontNat141, frontNat144, frontNat147, frontNat150, 0, 1152921504623886336, 1152921504623886336⟩
def frontNat151 : ℕ := Nat.lor (Nat.shiftLeft 10331916690058 64) 5270212361792919649
def frontNat152 : ℕ := Nat.lor (Nat.shiftLeft 2114453503 64) 13835067950886289408
def frontNat153 : ℕ := Nat.lor (Nat.shiftLeft frontNat152 64) 2357989956
def frontNat154 : ℕ := Nat.lor (Nat.shiftLeft frontNat153 64) 5063744877091618816
def frontNat155 : ℕ := Nat.lor (Nat.shiftLeft 1418870932 64) 9157042364220416
def frontNat156 : ℕ := Nat.lor (Nat.shiftLeft frontNat155 64) 8917060
def frontNat157 : ℕ := Nat.lor (Nat.shiftLeft frontNat156 64) 144115188092633088
def frontNat158 : ℕ := Nat.lor (Nat.shiftLeft 705019755 64) 13835058845265166336
def frontNat159 : ℕ := Nat.lor (Nat.shiftLeft frontNat158 64) 2349072896
def frontNat160 : ℕ := Nat.lor (Nat.shiftLeft frontNat159 64) 4919629689015762944
def frontNat161 : ℕ := Nat.lor (Nat.shiftLeft 714456939 64) 13844206782008263680
def frontNat162 : ℕ := Nat.lor (Nat.shiftLeft frontNat161 64) 2349072896
def frontNat163 : ℕ := Nat.lor (Nat.shiftLeft frontNat162 64) 4919629689032540160
def frontNat164 : ℕ := Nat.lor (Nat.shiftLeft 1048836 64) 1073745920
def frontW11 : W := ⟨12297641735351828480, frontNat154, frontNat157, frontNat160, frontNat163, frontNat164, 0, frontNat164⟩
def frontNat165 : ℕ := Nat.lor (Nat.shiftLeft 10331917738894 64) 5270212362866403425
def frontNat166 : ℕ := Nat.lor (Nat.shiftLeft 17179869183 64) 17888244943357444216
def frontNat167 : ℕ := Nat.lor (Nat.shiftLeft frontNat166 64) 283726792609496701
def frontNat168 : ℕ := Nat.lor (Nat.shiftLeft frontNat167 64) 16095864242435719312
def frontNat169 : ℕ := Nat.lor (Nat.shiftLeft 34359734239 64) 17093359467392640893
def frontNat170 : ℕ := Nat.lor (Nat.shiftLeft frontNat169 64) 6908071492458643455
def frontNat171 : ℕ := Nat.lor (Nat.shiftLeft frontNat170 64) 18437736049820041119
def frontNat172 : ℕ := Nat.lor (Nat.shiftLeft 4128 64) 1155173446154452992
def frontNat173 : ℕ := Nat.lor (Nat.shiftLeft frontNat172 64) 9007199254740992
def frontNat174 : ℕ := Nat.lor (Nat.shiftLeft frontNat173 64) 0
def frontNat175 : ℕ := Nat.lor (Nat.shiftLeft 17179873312 64) 1515461416344102661
def frontNat176 : ℕ := Nat.lor (Nat.shiftLeft frontNat175 64) 6642359098358628738
def frontNat177 : ℕ := Nat.lor (Nat.shiftLeft frontNat176 64) 2341871807384321807
def frontW12 : W := ⟨18446650250148948650, frontNat168, frontNat171, frontNat174, frontNat177, 0, 262144, 262144⟩
def frontNat178 : ℕ := Nat.lor (Nat.shiftLeft 10052677739658 64) 4099272061703567456
def frontNat179 : ℕ := Nat.lor (Nat.shiftLeft 17179869183 64) 18446736377128124536
def frontNat180 : ℕ := Nat.lor (Nat.shiftLeft frontNat179 64) 283726792072625781
def frontNat181 : ℕ := Nat.lor (Nat.shiftLeft frontNat180 64) 14942942720381616272
def frontNat182 : ℕ := Nat.lor (Nat.shiftLeft 32211730431 64) 4593663832469007742
def frontNat183 : ℕ := Nat.lor (Nat.shiftLeft frontNat182 64) 7376763903818071797
def frontNat184 : ℕ := Nat.lor (Nat.shiftLeft frontNat183 64) 14933504500694989724
def frontNat185 : ℕ := Nat.lor (Nat.shiftLeft 2148007936 64) 13853072544659144704
def frontNat186 : ℕ := Nat.lor (Nat.shiftLeft frontNat185 64) 117093590580068352
def frontNat187 : ℕ := Nat.lor (Nat.shiftLeft frontNat186 64) 18445420090884096
def frontNat188 : ℕ := Nat.lor (Nat.shiftLeft 19327877120 64) 13853072544659172614
def frontNat189 : ℕ := Nat.lor (Nat.shiftLeft frontNat188 64) 7327224292905582720
def frontNat190 : ℕ := Nat.lor (Nat.shiftLeft frontNat189 64) 27452620495141644
def frontNat191 : ℕ := Nat.lor (Nat.shiftLeft 4 64) 0
def frontNat192 : ℕ := Nat.lor (Nat.shiftLeft 4 64) 262144
def frontW13 : W := ⟨18446744072277895850, frontNat181, frontNat184, frontNat187, frontNat190, frontNat191, 262144, frontNat192⟩
def frontNat193 : ℕ := Nat.lor (Nat.shiftLeft 10048316711826 64) 5251907556922505249
def frontNat194 : ℕ := Nat.lor (Nat.shiftLeft 15032386528 64) 4593688116753592447
def frontNat195 : ℕ := Nat.lor (Nat.shiftLeft frontNat194 64) 13835058079922671118
def frontNat196 : ℕ := Nat.lor (Nat.shiftLeft frontNat195 64) 16021598588377759744
def frontNat197 : ℕ := Nat.lor (Nat.shiftLeft 4831873376 64) 9909046182385172551
def frontNat198 : ℕ := Nat.lor (Nat.shiftLeft frontNat197 64) 1227793872505015818
def frontNat199 : ℕ := Nat.lor (Nat.shiftLeft frontNat198 64) 4922435505685528705
def frontNat200 : ℕ := Nat.lor (Nat.shiftLeft 10737418880 64) 3909139871197147192
def frontNat201 : ℕ := Nat.lor (Nat.shiftLeft frontNat200 64) 13835058055829536772
def frontNat202 : ℕ := Nat.lor (Nat.shiftLeft frontNat201 64) 11099163082692231168
def frontNat203 : ℕ := Nat.lor (Nat.shiftLeft 11274324608 64) 13133637808025874488
def frontNat204 : ℕ := Nat.lor (Nat.shiftLeft frontNat203 64) 15062851904241418244
def frontNat205 : ℕ := Nat.lor (Nat.shiftLeft frontNat204 64) 11099163082692231297
def frontNat206 : ℕ := Nat.lor (Nat.shiftLeft 4362076160 64) 4466765987840
def frontW14 : W := ⟨13889313184910721216, frontNat196, frontNat199, frontNat202, frontNat205, frontNat206, 0, frontNat206⟩
def frontNat207 : ℕ := Nat.lor (Nat.shiftLeft 9773438821522 64) 4098713373415192673
def frontNat208 : ℕ := Nat.lor (Nat.shiftLeft 15032908800 64) 4593689207809503232
def frontNat209 : ℕ := Nat.lor (Nat.shiftLeft frontNat208 64) 4833953864
def frontNat210 : ℕ := Nat.lor (Nat.shiftLeft frontNat209 64) 10380836880710107136
def frontNat211 : ℕ := Nat.lor (Nat.shiftLeft 10754470402 64) 3909127444380815392
def frontNat212 : ℕ := Nat.lor (Nat.shiftLeft frontNat211 64) 9250411226823942193
def frontNat213 : ℕ := Nat.lor (Nat.shiftLeft frontNat212 64) 1152921644327501840
def frontNat214 : ℕ := Nat.lor (Nat.shiftLeft 4295216128 64) 684561763429212160
def frontNat215 : ℕ := Nat.lor (Nat.shiftLeft frontNat214 64) 4831840328
def frontNat216 : ℕ := Nat.lor (Nat.shiftLeft frontNat215 64) 9227915236382605312
def frontNat217 : ℕ := Nat.lor (Nat.shiftLeft 4311993858 64) 684561763429736480
def frontNat218 : ℕ := Nat.lor (Nat.shiftLeft frontNat217 64) 9250411231653668985
def frontNat219 : ℕ := Nat.lor (Nat.shiftLeft frontNat218 64) 9227915236382605328
def frontNat220 : ℕ := Nat.lor (Nat.shiftLeft 279239983104 64) 281543696187392
def frontW15 : W := ⟨14699973487531969536, frontNat210, frontNat213, frontNat216, frontNat219, frontNat220, 0, frontNat220⟩
def frontNat221 : ℕ := Nat.lor (Nat.shiftLeft 10052678804626 64) 2928059013978273889
def frontNat222 : ℕ := Nat.lor (Nat.shiftLeft 17179869183 64) fullCellMask
def frontNat223 : ℕ := Nat.lor (Nat.shiftLeft frontNat222 64) 14123286266766163967
def frontNat224 : ℕ := Nat.lor (Nat.shiftLeft frontNat223 64) 18437736874387429011
def frontNat225 : ℕ := Nat.lor (Nat.shiftLeft 16775102315 64) 18436874857048176615
def frontNat226 : ℕ := Nat.lor (Nat.shiftLeft frontNat225 64) 10659695103015518203
def frontNat227 : ℕ := Nat.lor (Nat.shiftLeft frontNat226 64) 17714818871143945971
def frontNat228 : ℕ := Nat.lor (Nat.shiftLeft 404766868 64) 9869216661375000
def frontNat229 : ℕ := Nat.lor (Nat.shiftLeft frontNat228 64) 4616512874515922948
def frontNat230 : ℕ := Nat.lor (Nat.shiftLeft frontNat229 64) 722918003243483136
def frontNat231 : ℕ := Nat.lor (Nat.shiftLeft frontNat228 64) 5769434585281200132
def frontNat232 : ℕ := Nat.lor (Nat.shiftLeft frontNat231 64) 722918003243483232
def frontW16 : W := ⟨18432388630850633676, frontNat224, frontNat227, frontNat230, frontNat232, 0, 1170935903133106176, 1170935903133106176⟩
def frontNat233 : ℕ := Nat.lor (Nat.shiftLeft 10331782472338 64) 5252197827992229985
def frontNat234 : ℕ := Nat.lor (Nat.shiftLeft 15032909823 64) 13835075647467683840
def frontNat235 : ℕ := Nat.lor (Nat.shiftLeft frontNat234 64) 2894856780
def frontNat236 : ℕ := Nat.lor (Nat.shiftLeft frontNat235 64) 6216657603087302656
def frontNat237 : ℕ := Nat.lor (Nat.shiftLeft 15586329352 64) 13835061990246055937
def frontNat238 : ℕ := Nat.lor (Nat.shiftLeft frontNat237 64) 1264455966611735050
def frontNat239 : ℕ := Nat.lor (Nat.shiftLeft frontNat238 64) 1495195089345970177
def frontNat240 : ℕ := Nat.lor (Nat.shiftLeft 228599 64) 13657221627904
def frontNat241 : ℕ := Nat.lor (Nat.shiftLeft frontNat240 64) 680001604
def frontNat242 : ℕ := Nat.lor (Nat.shiftLeft frontNat241 64) 4757491310762393600
def frontNat243 : ℕ := Nat.lor (Nat.shiftLeft 553876727 64) 13657221627905
def frontNat244 : ℕ := Nat.lor (Nat.shiftLeft frontNat243 64) 1264455965076881478
def frontNat245 : ℕ := Nat.lor (Nat.shiftLeft frontNat244 64) 4793520107783454721
def frontNat246 : ℕ := Nat.lor (Nat.shiftLeft 68157696 64) 68719480832
def frontW17 : W := ⟨14757170082422194176, frontNat236, frontNat239, frontNat242, frontNat245, frontNat246, 0, frontNat246⟩
def frontNat247 : ℕ := Nat.lor (Nat.shiftLeft 10331850630034 64) 5234183498202228833
def frontNat248 : ℕ := Nat.lor (Nat.shiftLeft 17179869183 64) 18428747267386110079
def frontNat249 : ℕ := Nat.lor (Nat.shiftLeft frontNat248 64) 14123286265658867327
def frontNat250 : ℕ := Nat.lor (Nat.shiftLeft frontNat249 64) 16059835445402075281
def frontNat251 : ℕ := Nat.lor (Nat.shiftLeft 17146314751 64) 18439021104035976807
def frontNat252 : ℕ := Nat.lor (Nat.shiftLeft frontNat251 64) 11236182311252787071
def frontNat253 : ℕ := Nat.lor (Nat.shiftLeft frontNat252 64) 8563464020209419411
def frontNat254 : ℕ := Nat.lor (Nat.shiftLeft 33554432 64) 73752
def frontNat255 : ℕ := Nat.lor (Nat.shiftLeft frontNat254 64) 4616486486194257920
def frontNat256 : ℕ := Nat.lor (Nat.shiftLeft frontNat255 64) 9802214434423177216
def frontNat257 : ℕ := Nat.lor (Nat.shiftLeft 33554432 64) 10273836650014232
def frontNat258 : ℕ := Nat.lor (Nat.shiftLeft frontNat257 64) 6345869017982435584
def frontNat259 : ℕ := Nat.lor (Nat.shiftLeft frontNat258 64) 12108057443653698562
def frontW18 : W := ⟨18446687779573189836, frontNat250, frontNat253, frontNat256, frontNat259, 0, 18014398509481984, 18014398509481984⟩
def frontNat260 : ℕ := Nat.lor (Nat.shiftLeft 10052610630798 64) 4081257595548874848
def frontNat261 : ℕ := Nat.lor (Nat.shiftLeft 17179869183 64) 18446744073709547647
def frontNat262 : ℕ := Nat.lor (Nat.shiftLeft frontNat261 64) 14123286265692421759
def frontNat263 : ℕ := Nat.lor (Nat.shiftLeft frontNat262 64) 16131893039457829009
def frontNat264 : ℕ := Nat.lor (Nat.shiftLeft 17077633023 64) 18446519738703992935
def frontNat265 : ℕ := Nat.lor (Nat.shiftLeft frontNat264 64) 12965812232645508731
def frontNat266 : ℕ := Nat.lor (Nat.shiftLeft frontNat265 64) 6266197184245072017
def frontNat267 : ℕ := Nat.lor (Nat.shiftLeft 102236160 64) 224335005556760
def frontNat268 : ℕ := Nat.lor (Nat.shiftLeft frontNat267 64) 4616240196134895620
def frontNat269 : ℕ := Nat.lor (Nat.shiftLeft frontNat268 64) 9874703054467497984
def frontNat270 : ℕ := Nat.lor (Nat.shiftLeft 102236160 64) 224335005558808
def frontNat271 : ℕ := Nat.lor (Nat.shiftLeft frontNat270 64) 8075006359222878212
def frontNat272 : ℕ := Nat.lor (Nat.shiftLeft frontNat271 64) 9883710253722238976
def frontNat273 : ℕ := Nat.lor (Nat.shiftLeft 67108864 64) 0
def frontNat274 : ℕ := Nat.lor (Nat.shiftLeft 67108864 64) 18014398509481984
def frontW19 : W := ⟨18446744072850558156, frontNat263, frontNat266, frontNat269, frontNat272, frontNat273, 18014398509481984, frontNat274⟩
def frontNat275 : ℕ := Nat.lor (Nat.shiftLeft 10052745913490 64) 4117004986293827681
def frontNat276 : ℕ := Nat.lor (Nat.shiftLeft 17179344896 64) 4611684918916284288
def frontNat277 : ℕ := Nat.lor (Nat.shiftLeft frontNat276 64) 5941451144
def frontNat278 : ℕ := Nat.lor (Nat.shiftLeft frontNat277 64) 12759169180680377858
def frontNat279 : ℕ := Nat.lor (Nat.shiftLeft 102236160 64) 224300372141824
def frontNat280 : ℕ := Nat.lor (Nat.shiftLeft frontNat279 64) 1610613120
def frontNat281 : ℕ := Nat.lor (Nat.shiftLeft frontNat280 64) 11601743249613575682
def frontNat282 : ℕ := Nat.lor (Nat.shiftLeft 17077108736 64) 4611460618544142464
def frontNat283 : ℕ := Nat.lor (Nat.shiftLeft frontNat282 64) 4330838024
def frontNat284 : ℕ := Nat.lor (Nat.shiftLeft frontNat283 64) 1157425931066802176
def frontNat285 : ℕ := Nat.lor (Nat.shiftLeft 279172874240 64) 285873023221760
def frontW20 : W := ⟨17294086455919964160, frontNat278, frontNat281, frontNat284, frontNat284, frontNat285, 0, frontNat285⟩
def frontNat286 : ℕ := Nat.lor (Nat.shiftLeft 9773573022610 64) 4116719113270605857
def frontNat287 : ℕ := Nat.lor (Nat.shiftLeft 10048448832146 64) 5269922092870932513
def frontNat288 : ℕ := Nat.lor (Nat.shiftLeft 17179345888 64) 16496835166208
def frontNat289 : ℕ := Nat.lor (Nat.shiftLeft frontNat288 64) 2894270988
def frontNat290 : ℕ := Nat.lor (Nat.shiftLeft frontNat289 64) 6215399624207761408
def frontNat291 : ℕ := Nat.lor (Nat.shiftLeft 5305303440 64) 9232534268125644289
def frontNat292 : ℕ := Nat.lor (Nat.shiftLeft frontNat291 64) 1803691653790302990
def frontNat293 : ℕ := Nat.lor (Nat.shiftLeft frontNat292 64) 2756634010894517251
def frontNat294 : ℕ := Nat.lor (Nat.shiftLeft 11874075232 64) 2202378698752
def frontNat295 : ℕ := Nat.lor (Nat.shiftLeft frontNat294 64) 134287360
def frontNat296 : ℕ := Nat.lor (Nat.shiftLeft frontNat295 64) 5764608622545862656
def frontNat297 : ℕ := Nat.lor (Nat.shiftLeft 11874108016 64) 9232522176047875585
def frontNat298 : ℕ := Nat.lor (Nat.shiftLeft frontNat297 64) 1803691651164606722
def frontNat299 : ℕ := Nat.lor (Nat.shiftLeft frontNat298 64) 8070451631778481155
def frontNat300 : ℕ := Nat.lor (Nat.shiftLeft 4296016128 64) 4398046515200
def frontW21 : W := ⟨17361376567555522560, frontNat290, frontNat293, frontNat296, frontNat299, frontNat300, 0, frontNat300⟩
def frontNat301 : ℕ := Nat.lor (Nat.shiftLeft 9773570941586 64) 4116727909363619937
def frontNat302 : ℕ := Nat.lor (Nat.shiftLeft 17179868160 64) 17587891077120
def frontNat303 : ℕ := Nat.lor (Nat.shiftLeft frontNat302 64) 537071688
def frontNat304 : ℕ := Nat.lor (Nat.shiftLeft frontNat303 64) 1153352668219965440
def frontNat305 : ℕ := Nat.lor (Nat.shiftLeft 11909661184 64) 157058364081664
def frontNat306 : ℕ := Nat.lor (Nat.shiftLeft frontNat305 64) 536940864
def frontNat307 : ℕ := Nat.lor (Nat.shiftLeft frontNat306 64) 3459195539961201666
def frontNat308 : ℕ := Nat.lor (Nat.shiftLeft 5270207488 64) 1267015352320
def frontNat309 : ℕ := Nat.lor (Nat.shiftLeft frontNat308 64) 131080
def frontNat310 : ℕ := Nat.lor (Nat.shiftLeft frontNat309 64) 137472507904
def frontNat311 : ℕ := Nat.lor (Nat.shiftLeft 5270208000 64) 142004503709184
def frontNat312 : ℕ := Nat.lor (Nat.shiftLeft frontNat311 64) 131336
def frontNat313 : ℕ := Nat.lor (Nat.shiftLeft frontNat312 64) 2305843146686252034
def frontNat314 : ℕ := Nat.lor (Nat.shiftLeft 279173923072 64) 281474976714752
def frontW22 : W := ⟨18374686483949813760, frontNat304, frontNat307, frontNat310, frontNat313, frontNat314, 0, frontNat314⟩
def frontNat315 : ℕ := Nat.lor (Nat.shiftLeft 10052744864658 64) 2964087879716710497
def frontNat316 : ℕ := Nat.lor (Nat.shiftLeft 17179869183 64) 18446744073709551488
def frontNat317 : ℕ := Nat.lor (Nat.shiftLeft frontNat316 64) 8299437004
def frontNat318 : ℕ := Nat.lor (Nat.shiftLeft frontNat317 64) 17822905261678974466
def frontNat319 : ℕ := Nat.lor (Nat.shiftLeft 17179866014 64) 17760209010096453537
def frontNat320 : ℕ := Nat.lor (Nat.shiftLeft frontNat319 64) 11091372408860275711
def frontNat321 : ℕ := Nat.lor (Nat.shiftLeft frontNat320 64) 13241054491272337011
def frontNat322 : ℕ := Nat.lor (Nat.shiftLeft 3169 64) 686535063613097984
def frontNat323 : ℕ := Nat.lor (Nat.shiftLeft frontNat322 64) 4462741504
def frontNat324 : ℕ := Nat.lor (Nat.shiftLeft frontNat323 64) 4617879567427698688
def frontNat325 : ℕ := Nat.lor (Nat.shiftLeft 3169 64) 686535063613098017
def frontNat326 : ℕ := Nat.lor (Nat.shiftLeft frontNat325 64) 11091372409486321715
def frontNat327 : ℕ := Nat.lor (Nat.shiftLeft frontNat326 64) 4653908364448759921
def frontW23 : W := ⟨18446742978492890880, frontNat318, frontNat321, frontNat324, frontNat327, 0, 1152921504623624192, 1152921504623624192⟩
def frontNat328 : ℕ := Nat.lor (Nat.shiftLeft 9773504865422 64) 2946069083160721504
def frontNat329 : ℕ := Nat.lor (Nat.shiftLeft 17179869183 64) 18446744069415108480
def frontNat330 : ℕ := Nat.lor (Nat.shiftLeft frontNat329 64) 8291048392
def frontNat331 : ℕ := Nat.lor (Nat.shiftLeft frontNat330 64) 17804890850280396290
def frontNat332 : ℕ := Nat.lor (Nat.shiftLeft 17179869183 64) 4611684900789026790
def frontNat333 : ℕ := Nat.lor (Nat.shiftLeft frontNat332 64) 11704742971831222257
def frontNat334 : ℕ := Nat.lor (Nat.shiftLeft frontNat333 64) 17813898050072729330
def frontNat335 : ℕ := Nat.lor (Nat.shiftLeft 13835059171973660672 64) 8
def frontNat336 : ℕ := Nat.lor (Nat.shiftLeft frontNat335 64) 0
def frontNat337 : ℕ := Nat.lor (Nat.shiftLeft 13835059175321239654 64) 11704742963540173881
def frontNat338 : ℕ := Nat.lor (Nat.shiftLeft frontNat337 64) 9007199792333040
def frontNat339 : ℕ := Nat.lor (Nat.shiftLeft 279172874240 64) 0
def frontNat340 : ℕ := Nat.lor (Nat.shiftLeft 279172874240 64) 1152921504623624192
def frontW24 : W := ⟨18446744073692839680, frontNat331, frontNat334, frontNat336, frontNat338, frontNat339, 1152921504623624192, frontNat340⟩
def frontNat341 : ℕ := Nat.lor (Nat.shiftLeft 10052676690830 64) 4099272062777829472
def frontNat342 : ℕ := Nat.lor (Nat.shiftLeft 17179869183 64) 18446744073709027328
def frontNat343 : ℕ := Nat.lor (Nat.shiftLeft frontNat342 64) 2930727500
def frontNat344 : ℕ := Nat.lor (Nat.shiftLeft frontNat343 64) 6293689387747115008
def frontNat345 : ℕ := Nat.lor (Nat.shiftLeft 17146314751 64) 18428659293570354759
def frontNat346 : ℕ := Nat.lor (Nat.shiftLeft frontNat345 64) 4291897217922367310
def frontNat347 : ℕ := Nat.lor (Nat.shiftLeft frontNat346 64) 8572471217317725331
def frontNat348 : ℕ := Nat.lor (Nat.shiftLeft 33554432 64) 18084780139085824
def frontNat349 : ℕ := Nat.lor (Nat.shiftLeft frontNat348 64) 0
def frontNat350 : ℕ := Nat.lor (Nat.shiftLeft frontNat349 64) 72097176456527872
def frontNat351 : ℕ := Nat.lor (Nat.shiftLeft 33554432 64) 18084780139499079
def frontNat352 : ℕ := Nat.lor (Nat.shiftLeft frontNat351 64) 4291897214991639810
def frontNat353 : ℕ := Nat.lor (Nat.shiftLeft frontNat352 64) 2422976182483666067
def frontNat354 : ℕ := Nat.lor (Nat.shiftLeft 1048576 64) 0
def frontW25 : W := ⟨18446744073709486080, frontNat344, frontNat347, frontNat350, frontNat353, frontNat354, 0, frontNat354⟩
def frontNat355 : ℕ := Nat.lor (Nat.shiftLeft 10331918787726 64) 5270212362866669665
def frontNat356 : ℕ := Nat.lor (Nat.shiftLeft 32245284864 64) 558506826933501831
def frontNat357 : ℕ := Nat.lor (Nat.shiftLeft frontNat356 64) 18163017281637122442
def frontNat358 : ℕ := Nat.lor (Nat.shiftLeft frontNat357 64) 3504223565827604335
def frontNat359 : ℕ := Nat.lor (Nat.shiftLeft 15727432488 64) 15188450994609478275
def frontNat360 : ℕ := Nat.lor (Nat.shiftLeft frontNat359 64) 13379624759953130250
def frontNat361 : ℕ := Nat.lor (Nat.shiftLeft frontNat360 64) 3810477148455617635
def frontNat362 : ℕ := Nat.lor (Nat.shiftLeft 17189306368 64) 360287970189649156
def frontNat363 : ℕ := Nat.lor (Nat.shiftLeft frontNat362 64) 4900486114478915712
def frontNat364 : ℕ := Nat.lor (Nat.shiftLeft frontNat363 64) 1149516556
def frontW26 : W := ⟨6148914691236517205, frontNat358, frontNat361, frontNat364, frontNat25, 262144, frontNat26, frontNat27⟩
def frontNat365 : ℕ := Nat.lor (Nat.shiftLeft 10331918787722 64) 5270212361792665697
def frontNat366 : ℕ := Nat.lor (Nat.shiftLeft 10331851678866 64) 5252197896711714913
def frontNat367 : ℕ := Nat.lor (Nat.shiftLeft 19326828544 64) 17996806323441536
def frontNat368 : ℕ := Nat.lor (Nat.shiftLeft frontNat367 64) 4323457808050884992
def frontNat369 : ℕ := Nat.lor (Nat.shiftLeft frontNat368 64) 2387339636865564526
def frontNat370 : ℕ := Nat.lor (Nat.shiftLeft 18773393556 64) 16884410084306840
def frontNat371 : ℕ := Nat.lor (Nat.shiftLeft frontNat370 64) 7787057974556168644
def frontNat372 : ℕ := Nat.lor (Nat.shiftLeft frontNat371 64) 12333669276812902254
def frontNat373 : ℕ := Nat.lor (Nat.shiftLeft 553648128 64) 1125899906842624
def frontNat374 : ℕ := Nat.lor (Nat.shiftLeft frontNat373 64) 1152921504606846976
def frontNat375 : ℕ := Nat.lor (Nat.shiftLeft frontNat374 64) 0
def frontW27 : W := ⟨3689348814741910323, frontNat369, frontNat372, frontNat375, frontNat39, 18014398509481984, frontNat40, frontNat41⟩
def frontNat376 : ℕ := Nat.lor (Nat.shiftLeft 10331784570002 64) 5234183429482756193
def frontNat377 : ℕ := Nat.lor (Nat.shiftLeft 10052745896850 64) 5269926490917451809
def frontNat378 : ℕ := Nat.lor (Nat.shiftLeft 17180392479 64) 13835059150632517632
def frontNat379 : ℕ := Nat.lor (Nat.shiftLeft frontNat378 64) 288230350399512689
def frontNat380 : ℕ := Nat.lor (Nat.shiftLeft frontNat379 64) 37805848466237941
def frontNat381 : ℕ := Nat.lor (Nat.shiftLeft 29020878351 64) 8527885849285398696
def frontNat382 : ℕ := Nat.lor (Nat.shiftLeft frontNat381 64) 9436443070916587633
def frontNat383 : ℕ := Nat.lor (Nat.shiftLeft frontNat382 64) 1190728111134812276
def frontNat384 : ℕ := Nat.lor (Nat.shiftLeft 34832 64) 9223372036926078976
def frontNat385 : ℕ := Nat.lor (Nat.shiftLeft frontNat384 64) 75159316339884032
def frontNat386 : ℕ := Nat.lor (Nat.shiftLeft frontNat385 64) 68719477121
def frontW28 : W := ⟨1085102592571150095, frontNat380, frontNat383, frontNat386, frontNat53, frontNat55, frontNat54, frontNat56⟩
def frontNat387 : ℕ := Nat.lor (Nat.shiftLeft 10052745913490 64) 4117009384340338785
def frontNat388 : ℕ := Nat.lor (Nat.shiftLeft 17179870207 64) 13835058059576606847
def frontNat389 : ℕ := Nat.lor (Nat.shiftLeft frontNat388 64) 18446744067768100407
def frontNat390 : ℕ := Nat.lor (Nat.shiftLeft frontNat389 64) 5687574755456002557
def frontNat391 : ℕ := Nat.lor (Nat.shiftLeft 22416510461 64) 14530601435905804383
def frontNat392 : ℕ := Nat.lor (Nat.shiftLeft frontNat391 64) 9196323843023474190
def frontNat393 : ℕ := Nat.lor (Nat.shiftLeft frontNat392 64) 5692078355134753165
def frontNat394 : ℕ := Nat.lor (Nat.shiftLeft 514 64) 524320
def frontNat395 : ℕ := Nat.lor (Nat.shiftLeft frontNat394 64) 9250420229073281073
def frontNat396 : ℕ := Nat.lor (Nat.shiftLeft frontNat395 64) 112
def frontW29 : W := ⟨71777214294589695, frontNat390, frontNat393, frontNat396, frontNat68, 1152921504623624192, frontNat69, frontNat70⟩
def frontNat397 : ℕ := Nat.lor (Nat.shiftLeft 9773573039250 64) 2963806404740003937
def frontNat398 : ℕ := Nat.lor (Nat.shiftLeft 10331917738898 64) 5270212363940669537
def frontNat399 : ℕ := Nat.lor (Nat.shiftLeft 17179869184 64) 4611668426241867775
def frontNat400 : ℕ := Nat.lor (Nat.shiftLeft frontNat399 64) 18446744070814494131
def frontNat401 : ℕ := Nat.lor (Nat.shiftLeft frontNat400 64) 12229655462064160767
def frontNat402 : ℕ := Nat.lor (Nat.shiftLeft 17213439075 64) 4602520643052763646
def frontNat403 : ℕ := Nat.lor (Nat.shiftLeft frontNat402 64) 16605791894998412465
def frontNat404 : ℕ := Nat.lor (Nat.shiftLeft frontNat403 64) 14501159761050811388
def frontNat405 : ℕ := Nat.lor (Nat.shiftLeft 9147936743097857 64) 1840952175950299394
def frontNat406 : ℕ := Nat.lor (Nat.shiftLeft frontNat405 64) 2341871806251582467
def frontW30 : W := ⟨281470681808895, frontNat401, frontNat404, frontNat406, frontNat82, 0, frontNat83, frontNat83⟩
def frontNat407 : ℕ := Nat.lor (Nat.shiftLeft 10331916690066 64) 5270212363940665441
def frontNat408 : ℕ := Nat.lor (Nat.shiftLeft 10052677739662 64) 4099272062777833568
def frontNat409 : ℕ := Nat.lor (Nat.shiftLeft 17179869184 64) 17592186044415
def frontNat410 : ℕ := Nat.lor (Nat.shiftLeft frontNat409 64) 18446744071324083647
def frontNat411 : ℕ := Nat.lor (Nat.shiftLeft frontNat410 64) 13323990619550384127
def frontNat412 : ℕ := Nat.lor (Nat.shiftLeft 19429588992 64) 13853300186790082489
def frontNat413 : ℕ := Nat.lor (Nat.shiftLeft frontNat412 64) 15992421332562215359
def frontNat414 : ℕ := Nat.lor (Nat.shiftLeft frontNat413 64) 13387511604772667247
def frontNat415 : ℕ := Nat.lor (Nat.shiftLeft 965420140614 64) 2454322738761868288
def frontNat416 : ℕ := Nat.lor (Nat.shiftLeft frontNat415 64) 9007199792332944
def frontW31 : W := ⟨4294967295, frontNat411, frontNat414, frontNat416, frontNat95, 0, frontNat96, frontNat96⟩
def frontNat417 : ℕ := Nat.lor (Nat.shiftLeft 10048249602950 64) 5251907484981540897
def frontNat418 : ℕ := Nat.lor (Nat.shiftLeft 992 64) 4035234066378227832
def frontNat419 : ℕ := Nat.lor (Nat.shiftLeft frontNat418 64) 6923767300
def frontNat420 : ℕ := Nat.lor (Nat.shiftLeft frontNat419 64) 14868677066286956544
def frontNat421 : ℕ := Nat.lor (Nat.shiftLeft 2112 64) 649644248395808836
def frontNat422 : ℕ := Nat.lor (Nat.shiftLeft frontNat421 64) 562954383657984
def frontNat423 : ℕ := Nat.lor (Nat.shiftLeft frontNat422 64) 4616190718103781504
def frontNat424 : ℕ := Nat.lor (Nat.shiftLeft 928 64) 3458773311927189560
def frontNat425 : ℕ := Nat.lor (Nat.shiftLeft frontNat424 64) 2493530628
def frontNat426 : ℕ := Nat.lor (Nat.shiftLeft frontNat425 64) 10252486348183175168
def frontNat427 : ℕ := Nat.lor (Nat.shiftLeft 2976 64) 3531956805871960124
def frontNat428 : ℕ := Nat.lor (Nat.shiftLeft frontNat427 64) 562952446951940
def frontNat429 : ℕ := Nat.lor (Nat.shiftLeft frontNat428 64) 10252486348183175296
def frontNat430 : ℕ := Nat.lor (Nat.shiftLeft 4362076164 64) 4467839729664
def frontW32 : W := ⟨9259542123273814144, frontNat420, frontNat423, frontNat426, frontNat429, frontNat430, 0, frontNat430⟩
def frontNat431 : ℕ := Nat.lor (Nat.shiftLeft 9773371712646 64) 4098713301474228321
def frontNat432 : ℕ := Nat.lor (Nat.shiftLeft 523264 64) 4035235157434138624
def frontNat433 : ℕ := Nat.lor (Nat.shiftLeft frontNat432 64) 4297082944
def frontNat434 : ℕ := Nat.lor (Nat.shiftLeft frontNat433 64) 9227915358621401088
def frontNat435 : ℕ := Nat.lor (Nat.shiftLeft 8194 64) 2594073393956159520
def frontNat436 : ℕ := Nat.lor (Nat.shiftLeft frontNat435 64) 18014398511603761
def frontNat437 : ℕ := Nat.lor (Nat.shiftLeft frontNat436 64) 139586437136
def frontNat438 : ℕ := Nat.lor (Nat.shiftLeft 515072 64) 1729392139630215168
def frontNat439 : ℕ := Nat.lor (Nat.shiftLeft frontNat438 64) 4294969408
def frontNat440 : ℕ := Nat.lor (Nat.shiftLeft frontNat439 64) 9227915219034963968
def frontNat441 : ℕ := Nat.lor (Nat.shiftLeft 515074 64) 2017622515782451232
def frontNat442 : ℕ := Nat.lor (Nat.shiftLeft frontNat441 64) 18014402804459633
def frontNat443 : ℕ := Nat.lor (Nat.shiftLeft frontNat442 64) 9227915219034963984
def frontNat444 : ℕ := Nat.lor (Nat.shiftLeft 279239983108 64) 281544769929216
def frontW33 : W := ⟨9799982325021313024, frontNat434, frontNat437, frontNat440, frontNat443, frontNat444, 0, frontNat444⟩
def frontNat445 : ℕ := Nat.lor (Nat.shiftLeft 10052611695754 64) 2946073341620533345
def frontNat446 : ℕ := Nat.lor (Nat.shiftLeft 11943231043 64) 4565786887281686500
def frontNat447 : ℕ := Nat.lor (Nat.shiftLeft frontNat446 64) 9395098381735558641
def frontNat448 : ℕ := Nat.lor (Nat.shiftLeft frontNat447 64) 17372545286539040498
def frontNat449 : ℕ := Nat.lor (Nat.shiftLeft 5236638140 64) 13880957186427865112
def frontNat450 : ℕ := Nat.lor (Nat.shiftLeft frontNat449 64) 112589993210151436
def frontNat451 : ℕ := Nat.lor (Nat.shiftLeft frontNat450 64) 1029162790827327488
def frontNat452 : ℕ := Nat.lor (Nat.shiftLeft 5236638140 64) 13880957186427865116
def frontNat453 : ℕ := Nat.lor (Nat.shiftLeft frontNat452 64) 9336551574472622604
def frontNat454 : ℕ := Nat.lor (Nat.shiftLeft frontNat453 64) 1029162790827327584
def frontW34 : W := ⟨18413248040372076424, frontNat141, frontNat448, frontNat451, frontNat454, 0, 1152921504623624192, 1152921504623624192⟩
def frontNat455 : ℕ := Nat.lor (Nat.shiftLeft 10052544586886 64) 2946073271827314785
def frontNat456 : ℕ := Nat.lor (Nat.shiftLeft 10331715363462 64) 5252197756051265633
def frontNat457 : ℕ := Nat.lor (Nat.shiftLeft 524287 64) 13835067950886289408
def frontNat458 : ℕ := Nat.lor (Nat.shiftLeft frontNat457 64) 2357985860
def frontNat459 : ℕ := Nat.lor (Nat.shiftLeft frontNat458 64) 5063736080998596608
def frontNat460 : ℕ := Nat.lor (Nat.shiftLeft 68157700 64) 69793222656
def frontW35 : W := ⟨9838113388281462784, frontNat459, 0, frontNat459, frontNat459, frontNat460, 0, frontNat460⟩
def frontNat461 : ℕ := Nat.lor (Nat.shiftLeft 10331783521162 64) 5252197825844488289
def frontNat462 : ℕ := Nat.lor (Nat.shiftLeft 17179869183 64) 17870300913592139896
def frontNat463 : ℕ := Nat.lor (Nat.shiftLeft frontNat462 64) 283726792575942269
def frontNat464 : ℕ := Nat.lor (Nat.shiftLeft frontNat463 64) 16023806648381014160
def frontNat465 : ℕ := Nat.lor (Nat.shiftLeft 17146310623 64) 17087941074090886757
def frontNat466 : ℕ := Nat.lor (Nat.shiftLeft frontNat465 64) 2003644728272224127
def frontNat467 : ℕ := Nat.lor (Nat.shiftLeft frontNat466 64) 8563464020209419411
def frontNat468 : ℕ := Nat.lor (Nat.shiftLeft 33558560 64) 1152921646340833304
def frontNat469 : ℕ := Nat.lor (Nat.shiftLeft frontNat468 64) 13510798882111488
def frontNat470 : ℕ := Nat.lor (Nat.shiftLeft frontNat469 64) 9802214434423177216
def frontNat471 : ℕ := Nat.lor (Nat.shiftLeft 33558560 64) 1523483453180413469
def frontNat472 : ℕ := Nat.lor (Nat.shiftLeft frontNat471 64) 1746939533460504834
def frontNat473 : ℕ := Nat.lor (Nat.shiftLeft frontNat472 64) 12144086240674759683
def frontW36 : W := ⟨18446612720724707464, frontNat464, frontNat467, frontNat470, frontNat473, 0, 0, 0⟩
def frontNat474 : ℕ := Nat.lor (Nat.shiftLeft 10331716412294 64) 5252197756051269729
def frontNat475 : ℕ := Nat.lor (Nat.shiftLeft 10052543521926 64) 4081257524681652320
def frontNat476 : ℕ := Nat.lor (Nat.shiftLeft 14930149375 64) 4593443895509960806
def frontNat477 : ℕ := Nat.lor (Nat.shiftLeft frontNat476 64) 2472337139656818289
def frontNat478 : ℕ := Nat.lor (Nat.shiftLeft frontNat477 64) 5059232471084368016
def frontNat479 : ℕ := Nat.lor (Nat.shiftLeft 2249719808 64) 13853292481618182168
def frontNat480 : ℕ := Nat.lor (Nat.shiftLeft frontNat479 64) 121597190215827460
def frontNat481 : ℕ := Nat.lor (Nat.shiftLeft frontNat480 64) 9892717448551989248
def frontNat482 : ℕ := Nat.lor (Nat.shiftLeft 2249719808 64) 13853292481618200606
def frontNat483 : ℕ := Nat.lor (Nat.shiftLeft frontNat482 64) 2431804728015847428
def frontNat484 : ℕ := Nat.lor (Nat.shiftLeft frontNat483 64) 9901724647806730240
def frontNat485 : ℕ := Nat.lor (Nat.shiftLeft 67108868 64) 0
def frontW37 : W := ⟨18446744071705233544, frontNat181, frontNat478, frontNat481, frontNat484, frontNat485, 0, frontNat485⟩
def frontNat486 : ℕ := Nat.lor (Nat.shiftLeft 10052476413058 64) 4081257454888433760
def frontNat487 : ℕ := Nat.lor (Nat.shiftLeft 10331784569990 64) 5234183426260744289
def frontNat488 : ℕ := Nat.lor (Nat.shiftLeft 10331717461130 64) 5216168960105789537
def frontNat489 : ℕ := Nat.lor (Nat.shiftLeft 10331717461126 64) 5216168959031785569
def frontNat490 : ℕ := Nat.lor (Nat.shiftLeft 10052611695750 64) 2946073340546267233
def frontNat491 : ℕ := Nat.lor (Nat.shiftLeft 10331783521162 64) 5252197825844226145
def frontNat492 : ℕ := Nat.lor (Nat.shiftLeft 10331783521158 64) 5252197824770222177
def frontNat493 : ℕ := Nat.lor (Nat.shiftLeft 10052543521926 64) 4081257524681390176
def frontNat494 : ℕ := Nat.lor (Nat.shiftLeft 10052543521922 64) 4081257523607386208
def frontNat495 : ℕ := Nat.lor (Nat.shiftLeft 10048249602954 64) 5251907486055282721
def frontNat496 : ℕ := Nat.lor (Nat.shiftLeft 9773371712650 64) 4098713302547970145
def frontNat497 : ℕ := Nat.lor (Nat.shiftLeft 10052544586890 64) 2910044475882092641
def frontNat498 : ℕ := Nat.lor (Nat.shiftLeft 10331715363466 64) 5252197757125007457
def frontNat499 : ℕ := Nat.lor (Nat.shiftLeft 10331716412298 64) 5216168960106047585
def frontNat500 : ℕ := Nat.lor (Nat.shiftLeft 10052476413062 64) 4063243057452693600
def frontNat501 : ℕ := Nat.lor (Nat.shiftLeft 10052611695754 64) 4098990448197646433
def frontNat502 : ℕ := Nat.lor (Nat.shiftLeft 9773438804874 64) 4098704575174424609
def frontNat503 : ℕ := Nat.lor (Nat.shiftLeft 10048314614410 64) 5251907554774751265
def frontNat504 : ℕ := Nat.lor (Nat.shiftLeft 9773436723850 64) 4098713371267438689
def frontNat505 : ℕ := Nat.lor (Nat.shiftLeft 10052610646922 64) 2946073341620529249
def frontNat506 : ℕ := Nat.lor (Nat.shiftLeft 9773370647686 64) 2928054545064540256
def frontNat507 : ℕ := Nat.lor (Nat.shiftLeft 10052542473094 64) 4081257524681648224
def frontNat508 : ℕ := Nat.lor (Nat.shiftLeft 10331717461126 64) 5252197756051273825
def frontNat509 : ℕ := Nat.lor (Nat.shiftLeft 34359214080 64) 576450856698806151
def frontNat510 : ℕ := Nat.lor (Nat.shiftLeft frontNat509 64) 18163017281670680970
def frontNat511 : ℕ := Nat.lor (Nat.shiftLeft frontNat510 64) 3576289955975331695
def frontNat512 : ℕ := Nat.lor (Nat.shiftLeft 34359727036 64) 15203026430275452827
def frontNat513 : ℕ := Nat.lor (Nat.shiftLeft frontNat512 64) 18284051524148466638
def frontNat514 : ℕ := Nat.lor (Nat.shiftLeft frontNat513 64) 13828864366158872431
def frontNat515 : ℕ := Nat.lor (Nat.shiftLeft 361413870096482308 64) 562949953421312
def frontNat516 : ℕ := Nat.lor (Nat.shiftLeft frontNat515 64) 0
def frontW38 : W := ⟨8608480567731124087, frontNat511, frontNat514, frontNat516, frontNat12, 0, frontNat13, frontNat13⟩
def frontNat517 : ℕ := Nat.lor (Nat.shiftLeft 10331781423494 64) 5252197824770738273
def frontNat518 : ℕ := Nat.lor (Nat.shiftLeft 10331849581194 64) 5234183496054478945
def frontNat519 : ℕ := Nat.lor (Nat.shiftLeft 17146839039 64) 18428747267386110079
def frontNat520 : ℕ := Nat.lor (Nat.shiftLeft frontNat519 64) 14123286265658670719
def frontNat521 : ℕ := Nat.lor (Nat.shiftLeft frontNat520 64) 16059413232937009297
def frontNat522 : ℕ := Nat.lor (Nat.shiftLeft 17005215743 64) 18439016705989465191
def frontNat523 : ℕ := Nat.lor (Nat.shiftLeft frontNat522 64) 10659686099162300031
def frontNat524 : ℕ := Nat.lor (Nat.shiftLeft frontNat523 64) 6257189984989282449
def frontNat525 : ℕ := Nat.lor (Nat.shiftLeft 167837696 64) 4398046584856
def frontNat526 : ℕ := Nat.lor (Nat.shiftLeft frontNat525 64) 4616521671103217664
def frontNat527 : ℕ := Nat.lor (Nat.shiftLeft frontNat526 64) 9802223247964504064
def frontNat528 : ℕ := Nat.lor (Nat.shiftLeft 194052096 64) 10278234696524824
def frontNat529 : ℕ := Nat.lor (Nat.shiftLeft frontNat528 64) 5769443175710064640
def frontNat530 : ℕ := Nat.lor (Nat.shiftLeft frontNat529 64) 9802223247981281280
def frontW39 : W := ⟨17216923606038006988, frontNat521, frontNat524, frontNat527, frontNat530, 0, 18014398509481984, 18014398509481984⟩
def frontNat531 : ℕ := Nat.lor (Nat.shiftLeft 10331848532358 64) 5234183494980733025
def frontNat532 : ℕ := Nat.lor (Nat.shiftLeft 10048447783302 64) 5269922089649440801
def frontNat533 : ℕ := Nat.lor (Nat.shiftLeft 2113930208 64) 8800253771776
def frontNat534 : ℕ := Nat.lor (Nat.shiftLeft frontNat533 64) 2357203460
def frontNat535 : ℕ := Nat.lor (Nat.shiftLeft frontNat534 64) 5062055889653989376
def frontNat536 : ℕ := Nat.lor (Nat.shiftLeft 336593040 64) 9156733108749312
def frontNat537 : ℕ := Nat.lor (Nat.shiftLeft frontNat536 64) 8388612
def frontNat538 : ℕ := Nat.lor (Nat.shiftLeft frontNat537 64) 144115188092633088
def frontNat539 : ℕ := Nat.lor (Nat.shiftLeft 1778385760 64) 3892314112
def frontNat540 : ℕ := Nat.lor (Nat.shiftLeft frontNat539 64) 2348814848
def frontNat541 : ℕ := Nat.lor (Nat.shiftLeft frontNat540 64) 4917940701578133504
def frontNat542 : ℕ := Nat.lor (Nat.shiftLeft 1779434352 64) 9147940639605760
def frontNat543 : ℕ := Nat.lor (Nat.shiftLeft frontNat542 64) 2348814848
def frontNat544 : ℕ := Nat.lor (Nat.shiftLeft frontNat543 64) 4917940701594910720
def frontNat545 : ℕ := Nat.lor (Nat.shiftLeft 4296016132 64) 4399120257024
def frontW40 : W := ⟨11574251045037015040, frontNat535, frontNat538, frontNat541, frontNat544, frontNat545, 0, frontNat545⟩
def frontNat546 : ℕ := Nat.lor (Nat.shiftLeft 9773569892742 64) 4116727906142128225
def frontNat547 : ℕ := Nat.lor (Nat.shiftLeft 2114452480 64) 9891309682688
def frontNat548 : ℕ := Nat.lor (Nat.shiftLeft frontNat547 64) 4160
def frontNat549 : ℕ := Nat.lor (Nat.shiftLeft frontNat548 64) 8933666193408
def frontNat550 : ℕ := Nat.lor (Nat.shiftLeft 1150418944 64) 149842819023872
def frontNat551 : ℕ := Nat.lor (Nat.shiftLeft frontNat550 64) 4160
def frontNat552 : ℕ := Nat.lor (Nat.shiftLeft frontNat551 64) 0
def frontNat553 : ℕ := Nat.lor (Nat.shiftLeft 973470720 64) 785979015168
def frontNat554 : ℕ := Nat.lor (Nat.shiftLeft frontNat553 64) 0
def frontNat555 : ℕ := Nat.lor (Nat.shiftLeft frontNat554 64) 8933666193408
def frontNat556 : ℕ := Nat.lor (Nat.shiftLeft 982907904 64) 141523467371520
def frontNat557 : ℕ := Nat.lor (Nat.shiftLeft frontNat556 64) 0
def frontNat558 : ℕ := Nat.lor (Nat.shiftLeft frontNat557 64) 8933666193408
def frontNat559 : ℕ := Nat.lor (Nat.shiftLeft 279173923076 64) 281476050456576
def frontW41 : W := ⟨12249790989299875840, frontNat549, frontNat552, frontNat555, frontNat558, frontNat559, 0, frontNat559⟩
def frontNat560 : ℕ := Nat.lor (Nat.shiftLeft 10052743815818 64) 2964087877568960609
def frontNat561 : ℕ := Nat.lor (Nat.shiftLeft 12211679894 64) 3925149837348943776
def frontNat562 : ℕ := Nat.lor (Nat.shiftLeft frontNat561 64) 9250420230694990325
def frontNat563 : ℕ := Nat.lor (Nat.shiftLeft frontNat562 64) 12898780906667431538
def frontNat564 : ℕ := Nat.lor (Nat.shiftLeft 4968189289 64) 14521594236360607744
def frontNat565 : ℕ := Nat.lor (Nat.shiftLeft frontNat564 64) 6677727752
def frontNat566 : ℕ := Nat.lor (Nat.shiftLeft frontNat565 64) 4924124355011543040
def frontNat567 : ℕ := Nat.lor (Nat.shiftLeft 4968189289 64) 14521594236360607776
def frontNat568 : ℕ := Nat.lor (Nat.shiftLeft frontNat567 64) 9250420235751008825
def frontNat569 : ℕ := Nat.lor (Nat.shiftLeft frontNat568 64) 4924124355011543152
def frontW42 : W := ⟨18422817605466914560, frontNat318, frontNat563, frontNat566, frontNat569, 0, 1152921504623624192, 1152921504623624192⟩
def frontNat570 : ℕ := Nat.lor (Nat.shiftLeft 10052742766982 64) 2964087876495214689
def frontNat571 : ℕ := Nat.lor (Nat.shiftLeft 10052675641990 64) 4099272060630079584
def frontNat572 : ℕ := Nat.lor (Nat.shiftLeft 17179869183 64) 18446736377127632896
def frontNat573 : ℕ := Nat.lor (Nat.shiftLeft frontNat572 64) 2393856580
def frontNat574 : ℕ := Nat.lor (Nat.shiftLeft frontNat573 64) 5140767865691963392
def frontNat575 : ℕ := Nat.lor (Nat.shiftLeft 14998306815 64) 4593593455134264390
def frontNat576 : ℕ := Nat.lor (Nat.shiftLeft frontNat575 64) 2454322741155724868
def frontNat577 : ℕ := Nat.lor (Nat.shiftLeft frontNat576 64) 5059232468936884368
def frontNat578 : ℕ := Nat.lor (Nat.shiftLeft 2181562368 64) 13853142921993781248
def frontNat579 : ℕ := Nat.lor (Nat.shiftLeft frontNat578 64) 0
def frontNat580 : ℕ := Nat.lor (Nat.shiftLeft frontNat579 64) 90542596547411968
def frontNat581 : ℕ := Nat.lor (Nat.shiftLeft 2181562368 64) 13853142921994193990
def frontNat582 : ℕ := Nat.lor (Nat.shiftLeft frontNat581 64) 2454322738761868288
def frontNat583 : ℕ := Nat.lor (Nat.shiftLeft frontNat582 64) 99549796339744912
def frontNat584 : ℕ := Nat.lor (Nat.shiftLeft 1048580 64) 0
def frontW43 : W := ⟨18446744072277852160, frontNat574, frontNat577, frontNat580, frontNat583, frontNat584, 0, frontNat584⟩
def frontNat585 : ℕ := Nat.lor (Nat.shiftLeft 10052674593154 64) 4099272059556333664
def frontNat586 : ℕ := Nat.lor (Nat.shiftLeft 10331916690054 64) 5270212360718653537
def frontNat587 : ℕ := Nat.lor (Nat.shiftLeft 10331915641226 64) 5270212361792653409
def frontNat588 : ℕ := Nat.lor (Nat.shiftLeft 10331915641222 64) 5270212360718649441
def frontNat589 : ℕ := Nat.lor (Nat.shiftLeft 10331849581194 64) 5234183496054216801
def frontNat590 : ℕ := Nat.lor (Nat.shiftLeft 10331849581190 64) 5234183494980212833
def frontNat591 : ℕ := Nat.lor (Nat.shiftLeft 10052743815814 64) 2964087876494694497
def frontNat592 : ℕ := Nat.lor (Nat.shiftLeft 10052675641990 64) 4099272060629817440
def frontNat593 : ℕ := Nat.lor (Nat.shiftLeft 10052675641986 64) 4099272059555813472
def frontNat594 : ℕ := Nat.lor (Nat.shiftLeft 10331848532362 64) 5234183496054474849
def frontNat595 : ℕ := Nat.lor (Nat.shiftLeft 10052742766986 64) 2964087877568956513
def frontNat596 : ℕ := Nat.lor (Nat.shiftLeft 10052674593158 64) 4099272060630075488
def frontNat597 : ℕ := Nat.lor (Nat.shiftLeft 10048314614154 64) 5251907554774751265
def frontNat598 : ℕ := Nat.lor (Nat.shiftLeft 10052676706954 64) 2928059011830519905
def frontNat599 : ℕ := Nat.lor (Nat.shiftLeft 10052608533126 64) 4081257593401120864
def frontNat600 : ℕ := Nat.lor (Nat.shiftLeft 10052743815818 64) 4117004984146073697
def frontNat601 : ℕ := Nat.lor (Nat.shiftLeft 9773570924938 64) 4116719111122851873
def frontNat602 : ℕ := Nat.lor (Nat.shiftLeft 9773502767750 64) 2946069081012967520
def frontNat603 : ℕ := Nat.lor (Nat.shiftLeft 10331915641222 64) 5270212360719173729
def frontNat604 : ℕ := Nat.lor (Nat.shiftLeft 32245284864 64) 4611676122823262207
def frontNat605 : ℕ := Nat.lor (Nat.shiftLeft frontNat604 64) 18446744071351561659
def frontNat606 : ℕ := Nat.lor (Nat.shiftLeft frontNat605 64) 13382999196617932799
def frontNat607 : ℕ := Nat.lor (Nat.shiftLeft 32940867435 64) 18437587031345331199
def frontNat608 : ℕ := Nat.lor (Nat.shiftLeft frontNat607 64) 18446744073700634555
def frontNat609 : ℕ := Nat.lor (Nat.shiftLeft frontNat608 64) 18302628885616918527
def frontNat610 : ℕ := Nat.lor (Nat.shiftLeft 9437184 64) 9147936743097344
def frontNat611 : ℕ := Nat.lor (Nat.shiftLeft frontNat610 64) 0
def frontNat612 : ℕ := Nat.lor (Nat.shiftLeft frontNat611 64) 16777216
def frontW44 : W := ⟨6149102338357723135, frontNat606, frontNat609, frontNat612, frontNat163, 0, frontNat164, frontNat164⟩
def frontNat613 : ℕ := Nat.lor (Nat.shiftLeft 10331850630030 64) 5270212294146926689
def frontNat614 : ℕ := Nat.lor (Nat.shiftLeft 15032909823 64) 17870300913592139896
def frontNat615 : ℕ := Nat.lor (Nat.shiftLeft frontNat614 64) 283726792575741565
def frontNat616 : ℕ := Nat.lor (Nat.shiftLeft frontNat615 64) 16023375639822925968
def frontNat617 : ℕ := Nat.lor (Nat.shiftLeft 15586340683 64) 17078779633680154725
def frontNat618 : ℕ := Nat.lor (Nat.shiftLeft frontNat617 64) 1427148516172820027
def frontNat619 : ℕ := Nat.lor (Nat.shiftLeft frontNat618 64) 6113074796896649361
def frontNat620 : ℕ := Nat.lor (Nat.shiftLeft 217268 64) 1152935150008467480
def frontNat621 : ℕ := Nat.lor (Nat.shiftLeft frontNat620 64) 13510799427895364
def frontNat622 : ℕ := Nat.lor (Nat.shiftLeft frontNat621 64) 9946329639947337728
def frontNat623 : ℕ := Nat.lor (Nat.shiftLeft 553865396 64) 1514349020104949789
def frontNat624 : ℕ := Nat.lor (Nat.shiftLeft frontNat623 64) 1170443322452869190
def frontNat625 : ℕ := Nat.lor (Nat.shiftLeft frontNat624 64) 9982358436968398849
def frontW45 : W := ⟨14757320200119158920, frontNat616, frontNat619, frontNat622, frontNat625, frontNat40, 0, frontNat40⟩
def frontNat626 : ℕ := Nat.lor (Nat.shiftLeft 10331850630030 64) 5270212294146664545
def frontNat627 : ℕ := Nat.lor (Nat.shiftLeft 10331783521166 64) 5252197826917967969
def frontNat628 : ℕ := Nat.lor (Nat.shiftLeft 10331783521166 64) 5252197826917705825
def frontNat629 : ℕ := Nat.lor (Nat.shiftLeft 10331850630030 64) 5234183497127700577
def frontNat630 : ℕ := Nat.lor (Nat.shiftLeft 17179869183 64) 18446691297151414399
def frontNat631 : ℕ := Nat.lor (Nat.shiftLeft frontNat630 64) 14123286265692421759
def frontNat632 : ℕ := Nat.lor (Nat.shiftLeft frontNat631 64) 16131893039456780433
def frontNat633 : ℕ := Nat.lor (Nat.shiftLeft 34359738367 64) 18444439497337730943
def frontNat634 : ℕ := Nat.lor (Nat.shiftLeft frontNat633 64) 16140609075439206399
def frontNat635 : ℕ := Nat.lor (Nat.shiftLeft frontNat634 64) 18437736049820041119
def frontNat636 : ℕ := Nat.lor (Nat.shiftLeft 2251799813685248 64) 290271069732864
def frontNat637 : ℕ := Nat.lor (Nat.shiftLeft frontNat636 64) 0
def frontNat638 : ℕ := Nat.lor (Nat.shiftLeft 17179869184 64) 2251799813687040
def frontNat639 : ℕ := Nat.lor (Nat.shiftLeft frontNat638 64) 2017903351886250368
def frontNat640 : ℕ := Nat.lor (Nat.shiftLeft frontNat639 64) 2305843010363260686
def frontW46 : W := ⟨18446725308997431022, frontNat632, frontNat635, frontNat637, frontNat640, 0, 18014398509744128, 18014398509744128⟩
def frontNat641 : ℕ := Nat.lor (Nat.shiftLeft 10048449880718 64) 5269922091796670497
def frontNat642 : ℕ := Nat.lor (Nat.shiftLeft 17179345888 64) 4053185792724926584
def frontNat643 : ℕ := Nat.lor (Nat.shiftLeft frontNat642 64) 7494393356
def frontNat644 : ℕ := Nat.lor (Nat.shiftLeft frontNat643 64) 16094087190988455936
def frontNat645 : ℕ := Nat.lor (Nat.shiftLeft 5338859984 64) 9882811835219126101
def frontNat646 : ℕ := Nat.lor (Nat.shiftLeft frontNat645 64) 6704175401911062414
def frontNat647 : ℕ := Nat.lor (Nat.shiftLeft frontNat646 64) 17247008763318949771
def frontNat648 : ℕ := Nat.lor (Nat.shiftLeft 11840520736 64) 3465803588469817384
def frontNat649 : ℕ := Nat.lor (Nat.shiftLeft frontNat648 64) 2183168
def frontNat650 : ℕ := Nat.lor (Nat.shiftLeft frontNat649 64) 1152921506754330624
def frontNat651 : ℕ := Nat.lor (Nat.shiftLeft 11840555568 64) 12761233219433834285
def frontNat652 : ℕ := Nat.lor (Nat.shiftLeft frontNat651 64) 6704175394421035394
def frontNat653 : ℕ := Nat.lor (Nat.shiftLeft frontNat652 64) 3458764585839155083
def frontW47 : W := ⟨17361553176610775200, frontNat644, frontNat647, frontNat650, frontNat653, frontNat54, 0, frontNat54⟩
def frontNat654 : ℕ := Nat.lor (Nat.shiftLeft 10048449880718 64) 5269922091796408353
def frontNat655 : ℕ := Nat.lor (Nat.shiftLeft 9773571990414 64) 4116727908289357921
def frontNat656 : ℕ := Nat.lor (Nat.shiftLeft 17179868160 64) 4053186883780837376
def frontNat657 : ℕ := Nat.lor (Nat.shiftLeft frontNat656 64) 4867709000
def frontNat658 : ℕ := Nat.lor (Nat.shiftLeft frontNat657 64) 10453325483322900480
def frontNat659 : ℕ := Nat.lor (Nat.shiftLeft 11943223810 64) 2598804420691863328
def frontNat660 : ℕ := Nat.lor (Nat.shiftLeft frontNat659 64) 18014537561240049
def frontNat661 : ℕ := Nat.lor (Nat.shiftLeft frontNat660 64) 12754664893941077522
def frontNat662 : ℕ := Nat.lor (Nat.shiftLeft 5236644864 64) 1742612839241220096
def frontNat663 : ℕ := Nat.lor (Nat.shiftLeft frontNat662 64) 4328654856
def frontNat664 : ℕ := Nat.lor (Nat.shiftLeft frontNat663 64) 4503599677702144
def frontNat665 : ℕ := Nat.lor (Nat.shiftLeft 5236645378 64) 2030843215393466144
def frontNat666 : ℕ := Nat.lor (Nat.shiftLeft frontNat665 64) 18014541350840761
def frontNat667 : ℕ := Nat.lor (Nat.shiftLeft frontNat666 64) 2310346609973581330
def frontW48 : W := ⟨18374873400926579200, frontNat658, frontNat661, frontNat664, frontNat667, frontNat69, 0, frontNat69⟩
def frontNat668 : ℕ := Nat.lor (Nat.shiftLeft 9773571990414 64) 4116727908289095777
def frontNat669 : ℕ := Nat.lor (Nat.shiftLeft 10052744864654 64) 2964087878642182241
def frontNat670 : ℕ := Nat.lor (Nat.shiftLeft 34359738335 64) 18410697684504524797
def frontNat671 : ℕ := Nat.lor (Nat.shiftLeft frontNat670 64) 16140477185583480831
def frontNat672 : ℕ := Nat.lor (Nat.shiftLeft frontNat671 64) 18437736874453762047
def frontNat673 : ℕ := Nat.lor (Nat.shiftLeft 32 64) 36046389205026816
def frontNat674 : ℕ := Nat.lor (Nat.shiftLeft frontNat673 64) 0
def frontNat675 : ℕ := Nat.lor (Nat.shiftLeft frontNat674 64) 1048576
def frontNat676 : ℕ := Nat.lor (Nat.shiftLeft 17179869216 64) 36046389205026821
def frontNat677 : ℕ := Nat.lor (Nat.shiftLeft frontNat676 64) 15856750391900241922
def frontNat678 : ℕ := Nat.lor (Nat.shiftLeft frontNat677 64) 36028797089491309
def frontW49 : W := ⟨18446743708637331370, frontNat141, frontNat672, frontNat675, frontNat678, 0, 1152921504623886336, 1152921504623886336⟩
def frontNat679 : ℕ := Nat.lor (Nat.shiftLeft 10052676690826 64) 4099272061703301216
def frontNat680 : ℕ := Nat.lor (Nat.shiftLeft 17179869183 64) 18446744073709518968
def frontNat681 : ℕ := Nat.lor (Nat.shiftLeft frontNat680 64) 283726792609496701
def frontNat682 : ℕ := Nat.lor (Nat.shiftLeft frontNat681 64) 16095864242436767888
def frontNat683 : ℕ := Nat.lor (Nat.shiftLeft 34359738367 64) 18428729670905098111
def frontNat684 : ℕ := Nat.lor (Nat.shiftLeft frontNat683 64) 9214338380584714239
def frontNat685 : ℕ := Nat.lor (Nat.shiftLeft frontNat684 64) 18446743249075830687
def frontNat686 : ℕ := Nat.lor (Nat.shiftLeft 18014402804449280 64) 9007199254740992
def frontNat687 : ℕ := Nat.lor (Nat.shiftLeft frontNat686 64) 0
def frontNat688 : ℕ := Nat.lor (Nat.shiftLeft 17179869184 64) 18014402804477703
def frontNat689 : ℕ := Nat.lor (Nat.shiftLeft frontNat688 64) 8948625986484699522
def frontNat690 : ℕ := Nat.lor (Nat.shiftLeft frontNat689 64) 2350879006639062799
def frontW50 : W := ⟨18446744073709529770, frontNat682, frontNat685, frontNat687, frontNat690, 0, 262144, 262144⟩
def frontNat691 : ℕ := Nat.lor (Nat.shiftLeft 10331849581198 64) 5234183497127958625
def frontNat692 : ℕ := Nat.lor (Nat.shiftLeft 10052743815822 64) 2964087878642440289
def frontNat693 : ℕ := Nat.lor (Nat.shiftLeft 10052675641994 64) 4099272061703559264
def frontNat694 : ℕ := Nat.lor (Nat.shiftLeft 10052609581962 64) 4081257594474604640
def frontNat695 : ℕ := Nat.lor (Nat.shiftLeft 9773503816586 64) 2946069082086451296
def frontNat696 : ℕ := Nat.lor (Nat.shiftLeft 10331917738894 64) 5270212362866141281
def frontNat697 : ℕ := Nat.lor (Nat.shiftLeft 17179869184 64) 558499130352107399
def frontNat698 : ℕ := Nat.lor (Nat.shiftLeft frontNat697 64) 18163017281100054914
def frontNat699 : ℕ := Nat.lor (Nat.shiftLeft frontNat698 64) 2350879831273832303
def frontNat700 : ℕ := Nat.lor (Nat.shiftLeft 4128 64) 1353384606316910722
def frontNat701 : ℕ := Nat.lor (Nat.shiftLeft frontNat700 64) 11538672581250908160
def frontNat702 : ℕ := Nat.lor (Nat.shiftLeft frontNat701 64) 9008023889510496
def frontNat703 : ℕ := Nat.lor (Nat.shiftLeft 17179869184 64) 360287970189649669
def frontNat704 : ℕ := Nat.lor (Nat.shiftLeft frontNat703 64) 6633351899103887746
def frontNat705 : ℕ := Nat.lor (Nat.shiftLeft frontNat704 64) 2341871807384321807
def frontW51 : W := ⟨93823560602965, frontNat699, frontNat702, frontNat705, frontNat177, 262144, 0, 262144⟩
def frontNat706 : ℕ := Nat.lor (Nat.shiftLeft 10331714314634 64) 5252197757125003361
def frontNat707 : ℕ := Nat.lor (Nat.shiftLeft 10331782472334 64) 5252197826917963873
def frontNat708 : ℕ := Nat.lor (Nat.shiftLeft 17146839039 64) 17888244943357444216
def frontNat709 : ℕ := Nat.lor (Nat.shiftLeft frontNat708 64) 283726792609300093
def frontNat710 : ℕ := Nat.lor (Nat.shiftLeft frontNat709 64) 16095442029970653328
def frontNat711 : ℕ := Nat.lor (Nat.shiftLeft 34218635231 64) 17093355069346129277
def frontNat712 : ℕ := Nat.lor (Nat.shiftLeft frontNat711 64) 6331575280368156415
def frontNat713 : ℕ := Nat.lor (Nat.shiftLeft frontNat712 64) 16131462014599904157
def frontNat714 : ℕ := Nat.lor (Nat.shiftLeft 134287392 64) 1155177844200964096
def frontNat715 : ℕ := Nat.lor (Nat.shiftLeft frontNat714 64) 9007199791611904
def frontNat716 : ℕ := Nat.lor (Nat.shiftLeft frontNat715 64) 8813541326848
def frontNat717 : ℕ := Nat.lor (Nat.shiftLeft 17340370976 64) 1515465814390613253
def frontNat718 : ℕ := Nat.lor (Nat.shiftLeft frontNat717 64) 6065862887342080130
def frontNat719 : ℕ := Nat.lor (Nat.shiftLeft frontNat718 64) 36037611711904525
def frontW52 : W := ⟨17216886076613765802, frontNat710, frontNat713, frontNat716, frontNat719, 0, 262144, 262144⟩
def frontNat720 : ℕ := Nat.lor (Nat.shiftLeft 10331714314638 64) 5252197758198483041
def frontNat721 : ℕ := Nat.lor (Nat.shiftLeft 10048246456722 64) 5251907488203016225
def frontNat722 : ℕ := Nat.lor (Nat.shiftLeft 15032386528 64) 16496835166208
def frontNat723 : ℕ := Nat.lor (Nat.shiftLeft frontNat722 64) 2894070284
def frontNat724 : ℕ := Nat.lor (Nat.shiftLeft frontNat723 64) 6214968615649673216
def frontNat725 : ℕ := Nat.lor (Nat.shiftLeft 4831871232 64) 9223373136970383361
def frontNat726 : ℕ := Nat.lor (Nat.shiftLeft frontNat725 64) 1227230900941488650
def frontNat727 : ℕ := Nat.lor (Nat.shiftLeft frontNat726 64) 306244787581747201
def frontNat728 : ℕ := Nat.lor (Nat.shiftLeft 10737418976 64) 15396786667520
def frontNat729 : ℕ := Nat.lor (Nat.shiftLeft frontNat728 64) 679477252
def frontNat730 : ℕ := Nat.lor (Nat.shiftLeft frontNat729 64) 5908723828070023168
def frontNat731 : ℕ := Nat.lor (Nat.shiftLeft 11274322656 64) 9223387433708552193
def frontNat732 : ℕ := Nat.lor (Nat.shiftLeft frontNat731 64) 1227230899406372870
def frontNat733 : ℕ := Nat.lor (Nat.shiftLeft frontNat732 64) 5908723828072120321
def frontNat734 : ℕ := Nat.lor (Nat.shiftLeft 4363124992 64) 4466765991936
def frontW53 : W := ⟨13889101254044418048, frontNat724, frontNat727, frontNat730, frontNat733, frontNat734, 0, frontNat734⟩
def frontNat735 : ℕ := Nat.lor (Nat.shiftLeft 9773368566162 64) 4098713304695703649
def frontNat736 : ℕ := Nat.lor (Nat.shiftLeft 15032908800 64) 17587891077120
def frontNat737 : ℕ := Nat.lor (Nat.shiftLeft frontNat736 64) 536870984
def frontNat738 : ℕ := Nat.lor (Nat.shiftLeft frontNat737 64) 1152921659661877248
def frontNat739 : ℕ := Nat.lor (Nat.shiftLeft 10754458112 64) 2817498546176
def frontNat740 : ℕ := Nat.lor (Nat.shiftLeft frontNat739 64) 0
def frontNat741 : ℕ := Nat.lor (Nat.shiftLeft frontNat740 64) 1152921504741064704
def frontNat742 : ℕ := Nat.lor (Nat.shiftLeft 4295228416 64) 14770392530944
def frontNat743 : ℕ := Nat.lor (Nat.shiftLeft frontNat742 64) 536870984
def frontNat744 : ℕ := Nat.lor (Nat.shiftLeft frontNat743 64) 154920812544
def frontNat745 : ℕ := Nat.lor (Nat.shiftLeft 4312006144 64) 14770392530944
def frontNat746 : ℕ := Nat.lor (Nat.shiftLeft frontNat745 64) 536870984
def frontNat747 : ℕ := Nat.lor (Nat.shiftLeft frontNat746 64) 154920812544
def frontNat748 : ℕ := Nat.lor (Nat.shiftLeft 279241031936 64) 281543696191488
def frontW54 : W := ⟨14699749187159851008, frontNat738, frontNat741, frontNat744, frontNat747, frontNat748, 0, frontNat748⟩
def frontNat749 : ℕ := Nat.lor (Nat.shiftLeft 10052609598098 64) 2946073343768270945
def frontNat750 : ℕ := Nat.lor (Nat.shiftLeft 16775099146 64) 17751201810551256993
def frontNat751 : ℕ := Nat.lor (Nat.shiftLeft frontNat750 64) 10514876197297812475
def frontNat752 : ℕ := Nat.lor (Nat.shiftLeft frontNat751 64) 13096939303179703923
def frontNat753 : ℕ := Nat.lor (Nat.shiftLeft 404770037 64) 695542263158294528
def frontNat754 : ℕ := Nat.lor (Nat.shiftLeft frontNat753 64) 4471785476
def frontNat755 : ℕ := Nat.lor (Nat.shiftLeft frontNat754 64) 4761994755520331776
def frontNat756 : ℕ := Nat.lor (Nat.shiftLeft 404770037 64) 695542263158294561
def frontNat757 : ℕ := Nat.lor (Nat.shiftLeft frontNat756 64) 10514876197941946423
def frontNat758 : ℕ := Nat.lor (Nat.shiftLeft frontNat757 64) 4798023552541393009
def frontW55 : W := ⟨18432387754677305088, frontNat318, frontNat752, frontNat755, frontNat758, 0, 1152921504623624192, 1152921504623624192⟩
def frontNat759 : ℕ := Nat.lor (Nat.shiftLeft 10052541440402 64) 2946073275048790113
def frontNat760 : ℕ := Nat.lor (Nat.shiftLeft 17077633023 64) 18428505327309047879
def frontNat761 : ℕ := Nat.lor (Nat.shiftLeft frontNat760 64) 3715401005823688266
def frontNat762 : ℕ := Nat.lor (Nat.shiftLeft frontNat761 64) 6266197182097588369
def frontNat763 : ℕ := Nat.lor (Nat.shiftLeft 102236160 64) 18238746400391168
def frontNat764 : ℕ := Nat.lor (Nat.shiftLeft frontNat763 64) 545259524
def frontNat765 : ℕ := Nat.lor (Nat.shiftLeft frontNat764 64) 72528202462920704
def frontNat766 : ℕ := Nat.lor (Nat.shiftLeft 102236160 64) 18238746400802887
def frontNat767 : ℕ := Nat.lor (Nat.shiftLeft frontNat766 64) 3715401003983479814
def frontNat768 : ℕ := Nat.lor (Nat.shiftLeft frontNat767 64) 117564199276314769
def frontNat769 : ℕ := Nat.lor (Nat.shiftLeft 68157440 64) 0
def frontW56 : W := ⟨18446744072850505728, frontNat344, frontNat762, frontNat765, frontNat768, frontNat769, 0, frontNat769⟩
def frontNat770 : ℕ := Nat.lor (Nat.shiftLeft 10331714314642 64) 5252197759272749153
def frontNat771 : ℕ := Nat.lor (Nat.shiftLeft 10052541424270 64) 4081257526829389920
def frontNat772 : ℕ := Nat.lor (Nat.shiftLeft 10052473266574 64) 4081257458109909088
def frontNat773 : ℕ := Nat.lor (Nat.shiftLeft 10331715363474 64) 5216168962253789281
def frontNat774 : ℕ := Nat.lor (Nat.shiftLeft 10331781423506 64) 5234183429482743905
def frontNat775 : ℕ := Nat.lor (Nat.shiftLeft 10331714314642 64) 5216168962253785185
def frontNat776 : ℕ := Nat.lor (Nat.shiftLeft 10331715363470 64) 5216168961179523169
def frontNat777 : ℕ := Nat.lor (Nat.shiftLeft 10052542489234 64) 2910044478029830241
def frontNat778 : ℕ := Nat.lor (Nat.shiftLeft 10052474315406 64) 4063243059600431200
def frontNat779 : ℕ := Nat.lor (Nat.shiftLeft 10331781423502 64) 5252197826917959777
def frontNat780 : ℕ := Nat.lor (Nat.shiftLeft 10052608549266 64) 2946073343768266849
def frontNat781 : ℕ := Nat.lor (Nat.shiftLeft 10052540375438 64) 4081257526829385824
def frontNat782 : ℕ := Nat.lor (Nat.shiftLeft 10052609598094 64) 2946073342694004833
def frontNat783 : ℕ := Nat.lor (Nat.shiftLeft 10052541424266 64) 4081257525755123808
def frontNat784 : ℕ := Nat.lor (Nat.shiftLeft 10052609598098 64) 4098990450345384033
def frontNat785 : ℕ := Nat.lor (Nat.shiftLeft 9773436707218 64) 4098704577322162209
def frontNat786 : ℕ := Nat.lor (Nat.shiftLeft 9773368550030 64) 2928054547212277856
def frontNat787 : ℕ := Nat.lor (Nat.shiftLeft 19326828544 64) 4611668426241867775
def frontNat788 : ℕ := Nat.lor (Nat.shiftLeft frontNat787 64) 18446744070814694835
def frontNat789 : ℕ := Nat.lor (Nat.shiftLeft frontNat788 64) 12230086470622248959
def frontNat790 : ℕ := Nat.lor (Nat.shiftLeft 18773409015 64) 4611682083463495678
def frontNat791 : ℕ := Nat.lor (Nat.shiftLeft frontNat790 64) 17182288107097816565
def frontNat792 : ℕ := Nat.lor (Nat.shiftLeft frontNat791 64) 16951548984363581438
def frontNat793 : ℕ := Nat.lor (Nat.shiftLeft 553648128 64) 1
def frontNat794 : ℕ := Nat.lor (Nat.shiftLeft frontNat793 64) 1264455964396879874
def frontNat795 : ℕ := Nat.lor (Nat.shiftLeft frontNat794 64) 36028797021061121
def frontW57 : W := ⟨3689573991287357439, frontNat789, frontNat792, frontNat795, frontNat245, 0, frontNat246, frontNat246⟩
def frontNat796 : ℕ := Nat.lor (Nat.shiftLeft 10052543521926 64) 4081257593401129056
def frontNat797 : ℕ := Nat.lor (Nat.shiftLeft 1350724823 64) 3258073142141026404
def frontNat798 : ℕ := Nat.lor (Nat.shiftLeft frontNat797 64) 162692549595167857
def frontNat799 : ℕ := Nat.lor (Nat.shiftLeft frontNat798 64) 4761994895643312272
def frontNat800 : ℕ := Nat.lor (Nat.shiftLeft 772117288 64) 14990452074824663064
def frontNat801 : ℕ := Nat.lor (Nat.shiftLeft frontNat800 64) 121597192430682628
def frontNat802 : ℕ := Nat.lor (Nat.shiftLeft frontNat801 64) 10180525612238635008
def frontNat803 : ℕ := Nat.lor (Nat.shiftLeft 780505896 64) 15350740045014302748
def frontNat804 : ℕ := Nat.lor (Nat.shiftLeft frontNat803 64) 122160142384103940
def frontNat805 : ℕ := Nat.lor (Nat.shiftLeft frontNat804 64) 10180525612238635008
def frontNat806 : ℕ := Nat.lor (Nat.shiftLeft 67108868 64) 1073741824
def frontW58 : W := ⟨12297829381900372104, frontNat16, frontNat799, frontNat802, frontNat805, frontNat806, 0, frontNat806⟩
def frontNat807 : ℕ := Nat.lor (Nat.shiftLeft 10052476413062 64) 4063243194891647072
def frontNat808 : ℕ := Nat.lor (Nat.shiftLeft 10052610630794 64) 4063243195965126752
def frontNat809 : ℕ := Nat.lor (Nat.shiftLeft 34359214079 64) 18446739675663039871
def frontNat810 : ℕ := Nat.lor (Nat.shiftLeft frontNat809 64) 17870238996806762239
def frontNat811 : ℕ := Nat.lor (Nat.shiftLeft frontNat810 64) 16140469213855693725
def frontNat812 : ℕ := Nat.lor (Nat.shiftLeft 524288 64) 4398046511104
def frontNat813 : ℕ := Nat.lor (Nat.shiftLeft frontNat812 64) 43981001981952
def frontNat814 : ℕ := Nat.lor (Nat.shiftLeft frontNat813 64) 431026006392832
def frontNat815 : ℕ := Nat.lor (Nat.shiftLeft 17180393472 64) 4398046514432
def frontNat816 : ℕ := Nat.lor (Nat.shiftLeft frontNat815 64) 3747040693118304384
def frontNat817 : ℕ := Nat.lor (Nat.shiftLeft frontNat816 64) 9438226410650380
def frontW59 : W := ⟨18446744073423220462, frontNat263, frontNat811, frontNat814, frontNat817, 0, 18014398509744128, 18014398509744128⟩
def frontNat818 : ℕ := Nat.lor (Nat.shiftLeft 10052543521930 64) 4045228797455644768
def frontNat819 : ℕ := Nat.lor (Nat.shiftLeft 9769075663758 64) 4080967324479141920
def frontNat820 : ℕ := Nat.lor (Nat.shiftLeft 17179345888 64) 4611684923077030015
def frontNat821 : ℕ := Nat.lor (Nat.shiftLeft frontNat820 64) 13835058079956426254
def frontNat822 : ℕ := Nat.lor (Nat.shiftLeft frontNat821 64) 16094087190991601664
def frontNat823 : ℕ := Nat.lor (Nat.shiftLeft 5236623856 64) 9918633923779381319
def frontNat824 : ℕ := Nat.lor (Nat.shiftLeft frontNat823 64) 3533919456240733706
def frontNat825 : ℕ := Nat.lor (Nat.shiftLeft frontNat824 64) 5075557893033951361
def frontNat826 : ℕ := Nat.lor (Nat.shiftLeft 11942756864 64) 3916423036219535416
def frontNat827 : ℕ := Nat.lor (Nat.shiftLeft frontNat826 64) 13835058055829606404
def frontNat828 : ℕ := Nat.lor (Nat.shiftLeft frontNat827 64) 11027536497212391424
def frontNat829 : ℕ := Nat.lor (Nat.shiftLeft 11942791696 64) 13139795073141422136
def frontNat830 : ℕ := Nat.lor (Nat.shiftLeft frontNat829 64) 17368977487943520260
def frontNat831 : ℕ := Nat.lor (Nat.shiftLeft frontNat830 64) 11036543696467132545
def frontNat832 : ℕ := Nat.lor (Nat.shiftLeft 4362076160 64) 4398046511104
def frontW60 : W := ⟨17361641480329937088, frontNat822, frontNat825, frontNat828, frontNat831, frontNat832, 0, frontNat832⟩
def frontNat833 : ℕ := Nat.lor (Nat.shiftLeft 9769008554894 64) 4062952925969659936
def frontNat834 : ℕ := Nat.lor (Nat.shiftLeft 9494197773454 64) 2927773140971829344
def frontNat835 : ℕ := Nat.lor (Nat.shiftLeft 17179868160 64) 4611686014132940800
def frontNat836 : ℕ := Nat.lor (Nat.shiftLeft frontNat835 64) 4867709000
def frontNat837 : ℕ := Nat.lor (Nat.shiftLeft frontNat836 64) 10453325483323949056
def frontNat838 : ℕ := Nat.lor (Nat.shiftLeft 11840991746 64) 3915918303071866912
def frontNat839 : ℕ := Nat.lor (Nat.shiftLeft frontNat838 64) 9250411226824011889
def frontNat840 : ℕ := Nat.lor (Nat.shiftLeft frontNat839 64) 1152921644327501840
def frontNat841 : ℕ := Nat.lor (Nat.shiftLeft 5338876928 64) 695767711061598208
def frontNat842 : ℕ := Nat.lor (Nat.shiftLeft frontNat841 64) 4865525768
def frontNat843 : ℕ := Nat.lor (Nat.shiftLeft frontNat842 64) 9300403838996447232
def frontNat844 : ℕ := Nat.lor (Nat.shiftLeft 5338877442 64) 695767711062122528
def frontNat845 : ℕ := Nat.lor (Nat.shiftLeft frontNat844 64) 9250411231687354425
def frontNat846 : ℕ := Nat.lor (Nat.shiftLeft frontNat845 64) 9300403838996447248
def frontNat847 : ℕ := Nat.lor (Nat.shiftLeft 279239983104 64) 281474976710656
def frontW61 : W := ⟨18374966858559310848, frontNat837, frontNat840, frontNat843, frontNat846, frontNat847, 0, frontNat847⟩
def frontNat848 : ℕ := Nat.lor (Nat.shiftLeft 9494130664590 64) 2909758742462347360
def frontNat849 : ℕ := Nat.lor (Nat.shiftLeft 9773437756558 64) 1757118712815433824
def frontNat850 : ℕ := Nat.lor (Nat.shiftLeft 17179869183 64) 18446744073435873255
def frontNat851 : ℕ := Nat.lor (Nat.shiftLeft frontNat850 64) 12965821236507574267
def frontNat852 : ℕ := Nat.lor (Nat.shiftLeft frontNat851 64) 17867941258492368627
def frontNat853 : ℕ := Nat.lor (Nat.shiftLeft 273678360 64) 4616231399505002500
def frontNat854 : ℕ := Nat.lor (Nat.shiftLeft frontNat853 64) 578802815149801472
def frontNat855 : ℕ := Nat.lor (Nat.shiftLeft 273678360 64) 8074997768751415300
def frontNat856 : ℕ := Nat.lor (Nat.shiftLeft frontNat855 64) 587810014404542560
def frontW62 : W := ⟨18446744073706209228, frontNat224, frontNat852, frontNat854, frontNat856, 0, 1170935903133106176, 1170935903133106176⟩
def frontNat857 : ℕ := Nat.lor (Nat.shiftLeft 9773370647694 64) 1739104314305951840
def frontNat858 : ℕ := Nat.lor (Nat.shiftLeft 10052541424270 64) 4081257595548866656
def frontNat859 : ℕ := Nat.lor (Nat.shiftLeft 17077617564 64) 13844069464395481089
def frontNat860 : ℕ := Nat.lor (Nat.shiftLeft frontNat859 64) 1264455966612460106
def frontNat861 : ℕ := Nat.lor (Nat.shiftLeft frontNat860 64) 1639310277438603265
def frontNat862 : ℕ := Nat.lor (Nat.shiftLeft 102251619 64) 13382326943744
def frontNat863 : ℕ := Nat.lor (Nat.shiftLeft frontNat862 64) 679477252
def frontNat864 : ℕ := Nat.lor (Nat.shiftLeft frontNat863 64) 4613807131244625920
def frontNat865 : ℕ := Nat.lor (Nat.shiftLeft 102251619 64) 9020581581684737
def frontNat866 : ℕ := Nat.lor (Nat.shiftLeft frontNat865 64) 1264455965076357126
def frontNat867 : ℕ := Nat.lor (Nat.shiftLeft frontNat866 64) 4649835928282464257
def frontNat868 : ℕ := Nat.lor (Nat.shiftLeft 68157696 64) 4096
def frontW63 : W := ⟨18446462602168762368, frontNat73, frontNat861, frontNat864, frontNat867, frontNat868, 0, frontNat868⟩
def frontNat869 : ℕ := Nat.lor (Nat.shiftLeft 10052474315406 64) 4063243197039384672
def frontNat870 : ℕ := Nat.lor (Nat.shiftLeft 10052609581966 64) 4063243197039388768
def frontNat871 : ℕ := Nat.lor (Nat.shiftLeft 17146314751 64) 18446673704965299815
def frontNat872 : ℕ := Nat.lor (Nat.shiftLeft frontNat871 64) 13542308444744187775
def frontNat873 : ℕ := Nat.lor (Nat.shiftLeft frontNat872 64) 8572471219465208979
def frontNat874 : ℕ := Nat.lor (Nat.shiftLeft 33554432 64) 70368744251416
def frontNat875 : ℕ := Nat.lor (Nat.shiftLeft frontNat874 64) 4616205011217547264
def frontNat876 : ℕ := Nat.lor (Nat.shiftLeft frontNat875 64) 9874272028461105152
def frontNat877 : ℕ := Nat.lor (Nat.shiftLeft 33554432 64) 70368744255000
def frontNat878 : ℕ := Nat.lor (Nat.shiftLeft frontNat877 64) 8651432201486860544
def frontNat879 : ℕ := Nat.lor (Nat.shiftLeft frontNat878 64) 12189122236929590274
def frontW64 : W := ⟨18446744073709538508, frontNat263, frontNat873, frontNat876, frontNat879, 0, 18014398509481984, 18014398509481984⟩
def frontNat880 : ℕ := Nat.lor (Nat.shiftLeft 10052542473102 64) 4045228798529906784
def frontNat881 : ℕ := Nat.lor (Nat.shiftLeft 9773437756558 64) 2928054615931762784
def frontNat882 : ℕ := Nat.lor (Nat.shiftLeft 10052609581966 64) 4081257595548870752
def frontNat883 : ℕ := Nat.lor (Nat.shiftLeft 10052543521934 64) 4063243197039392864
def frontNat884 : ℕ := Nat.lor (Nat.shiftLeft 17179869184 64) 3968
def frontNat885 : ℕ := Nat.lor (Nat.shiftLeft frontNat884 64) 4323457808017129856
def frontNat886 : ℕ := Nat.lor (Nat.shiftLeft frontNat885 64) 2314851034251722606
def frontNat887 : ℕ := Nat.lor (Nat.shiftLeft 17282105344 64) 224335005558680
def frontNat888 : ℕ := Nat.lor (Nat.shiftLeft frontNat887 64) 5480931841064042884
def frontNat889 : ℕ := Nat.lor (Nat.shiftLeft frontNat888 64) 12180546889464479598
def frontNat890 : ℕ := Nat.lor (Nat.shiftLeft 2048 64) 3458766163087982592
def frontNat891 : ℕ := Nat.lor (Nat.shiftLeft frontNat890 64) 9007199254740992
def frontW65 : W := ⟨858993459, frontNat886, frontNat889, frontNat891, frontNat272, 18014398509481984, frontNat273, frontNat274⟩
def frontNat892 : ℕ := Nat.lor (Nat.shiftLeft 10052476413070 64) 4045228798529910880
def frontNat893 : ℕ := Nat.lor (Nat.shiftLeft 9494400165002 64) 4116433238099638369
def frontNat894 : ℕ := Nat.lor (Nat.shiftLeft 2113929216 64) 4053178091982782464
def frontNat895 : ℕ := Nat.lor (Nat.shiftLeft frontNat894 64) 4330641408
def frontNat896 : ℕ := Nat.lor (Nat.shiftLeft frontNat895 64) 9299981611195957248
def frontNat897 : ℕ := Nat.lor (Nat.shiftLeft 101711872 64) 219902325630208
def frontNat898 : ℕ := Nat.lor (Nat.shiftLeft frontNat897 64) 1073741952
def frontNat899 : ℕ := Nat.lor (Nat.shiftLeft frontNat898 64) 9295469214393438720
def frontNat900 : ℕ := Nat.lor (Nat.shiftLeft 2013265920 64) 4052958189657161728
def frontNat901 : ℕ := Nat.lor (Nat.shiftLeft frontNat900 64) 4330641408
def frontNat902 : ℕ := Nat.lor (Nat.shiftLeft frontNat901 64) 4512397884653568
def frontNat903 : ℕ := Nat.lor (Nat.shiftLeft 2014314496 64) 4052958189657171200
def frontNat904 : ℕ := Nat.lor (Nat.shiftLeft frontNat903 64) 5404383360
def frontNat905 : ℕ := Nat.lor (Nat.shiftLeft frontNat904 64) 4512398966788608
def frontNat906 : ℕ := Nat.lor (Nat.shiftLeft 279172874244 64) 285874096963584
def frontW66 : W := ⟨11529390970613309440, frontNat896, frontNat899, frontNat902, frontNat905, frontNat906, 0, frontNat906⟩
def frontNat907 : ℕ := Nat.lor (Nat.shiftLeft 9773573039246 64) 4116719112196339809
def frontNat908 : ℕ := Nat.lor (Nat.shiftLeft 18632830167 64) 3258297477146584956
def frontNat909 : ℕ := Nat.lor (Nat.shiftLeft frontNat908 64) 5067119314293292533
def frontNat910 : ℕ := Nat.lor (Nat.shiftLeft frontNat909 64) 16942540960474070942
def frontNat911 : ℕ := Nat.lor (Nat.shiftLeft 15726908200 64) 15188446596562966656
def frontNat912 : ℕ := Nat.lor (Nat.shiftLeft frontNat911 64) 117093592795120136
def frontNat913 : ℕ := Nat.lor (Nat.shiftLeft frontNat912 64) 1459167116959678464
def frontNat914 : ℕ := Nat.lor (Nat.shiftLeft 32906777384 64) 15188446596562966660
def frontNat915 : ℕ := Nat.lor (Nat.shiftLeft frontNat914 64) 5017579706200293896
def frontNat916 : ℕ := Nat.lor (Nat.shiftLeft frontNat915 64) 1459167117027059980
def frontW67 : W := ⟨18062524867779689130, frontNat141, frontNat910, frontNat913, frontNat916, 0, 262144, 262144⟩
def frontNat917 : ℕ := Nat.lor (Nat.shiftLeft 9494265947282 64) 4098418704298948705
def frontNat918 : ℕ := Nat.lor (Nat.shiftLeft 15032385536 64) 4593688112592842752
def frontNat919 : ℕ := Nat.lor (Nat.shiftLeft frontNat918 64) 4833953800
def frontNat920 : ℕ := Nat.lor (Nat.shiftLeft frontNat919 64) 10380836743136935936
def frontNat921 : ℕ := Nat.lor (Nat.shiftLeft 279239983104 64) 285941742698496
def frontW68 : W := ⟨13835269164735971328, frontNat920, 0, frontNat920, frontNat920, frontNat921, 0, frontNat921⟩
def frontNat922 : ℕ := Nat.lor (Nat.shiftLeft 9773505930386 64) 4080690247532165217
def frontNat923 : ℕ := Nat.lor (Nat.shiftLeft 15688580971 64) 18430083963997386599
def frontNat924 : ℕ := Nat.lor (Nat.shiftLeft frontNat923 64) 10659686100763996091
def frontNat925 : ℕ := Nat.lor (Nat.shiftLeft frontNat924 64) 17714818046510225043
def frontNat926 : ℕ := Nat.lor (Nat.shiftLeft 1491288212 64) 16660109712165016
def frontNat927 : ℕ := Nat.lor (Nat.shiftLeft frontNat926 64) 4616521670609014852
def frontNat928 : ℕ := Nat.lor (Nat.shiftLeft frontNat927 64) 722918827877203968
def frontNat929 : ℕ := Nat.lor (Nat.shiftLeft frontNat926 64) 5769443175215861828
def frontNat930 : ℕ := Nat.lor (Nat.shiftLeft frontNat929 64) 722918827877203968
def frontW69 : W := ⟨18216212550151634124, frontNat224, frontNat925, frontNat928, frontNat930, 0, 18014398509481984, 18014398509481984⟩
def frontNat931 : ℕ := Nat.lor (Nat.shiftLeft 9494398067346 64) 4116433240247375969
def frontNat932 : ℕ := Nat.lor (Nat.shiftLeft 17179344896 64) 16492674416640
def frontNat933 : ℕ := Nat.lor (Nat.shiftLeft frontNat932 64) 537071624
def frontNat934 : ℕ := Nat.lor (Nat.shiftLeft frontNat933 64) 1153352530646794240
def frontNat935 : ℕ := Nat.lor (Nat.shiftLeft 68681728 64) 153931627890176
def frontNat936 : ℕ := Nat.lor (Nat.shiftLeft frontNat935 64) 536871168
def frontNat937 : ℕ := Nat.lor (Nat.shiftLeft frontNat936 64) 2306274035220136962
def frontNat938 : ℕ := Nat.lor (Nat.shiftLeft 17110663168 64) 3298534883328
def frontNat939 : ℕ := Nat.lor (Nat.shiftLeft frontNat938 64) 200712
def frontNat940 : ℕ := Nat.lor (Nat.shiftLeft frontNat939 64) 1152921504640401408
def frontNat941 : ℕ := Nat.lor (Nat.shiftLeft 17110663168 64) 144036023240192
def frontNat942 : ℕ := Nat.lor (Nat.shiftLeft frontNat941 64) 200968
def frontNat943 : ℕ := Nat.lor (Nat.shiftLeft frontNat942 64) 3458764513854145538
def frontNat944 : ℕ := Nat.lor (Nat.shiftLeft 279173923072 64) 285873023225856
def frontW70 : W := ⟨17293822573129236480, frontNat934, frontNat937, frontNat940, frontNat943, frontNat944, 0, frontNat944⟩
def frontNat945 : ℕ := Nat.lor (Nat.shiftLeft 9773571990418 64) 4116719113270601825
def frontNat946 : ℕ := Nat.lor (Nat.shiftLeft 17179853724 64) 13844293799401039617
def frontNat947 : ℕ := Nat.lor (Nat.shiftLeft frontNat946 64) 1840952179784881102
def frontNat948 : ℕ := Nat.lor (Nat.shiftLeft frontNat947 64) 13241053527052178947
def frontNat949 : ℕ := Nat.lor (Nat.shiftLeft 15459 64) 4602450274308511872
def frontNat950 : ℕ := Nat.lor (Nat.shiftLeft frontNat949 64) 4464855040
def frontNat951 : ℕ := Nat.lor (Nat.shiftLeft frontNat950 64) 4617880531647856640
def frontNat952 : ℕ := Nat.lor (Nat.shiftLeft 15459 64) 4602450274308511873
def frontNat953 : ℕ := Nat.lor (Nat.shiftLeft frontNat952 64) 1840952180415154178
def frontNat954 : ℕ := Nat.lor (Nat.shiftLeft frontNat953 64) 4653909328668917761
def frontW71 : W := ⟨18446726485818470400, frontNat318, frontNat948, frontNat951, frontNat954, 0, 0, 0⟩
def frontNat955 : ℕ := Nat.lor (Nat.shiftLeft 9494331991182 64) 2945778812107765856
def frontNat956 : ℕ := Nat.lor (Nat.shiftLeft 17179869183 64) 18446742974198448000
def frontNat957 : ℕ := Nat.lor (Nat.shiftLeft frontNat956 64) 8291048392
def frontNat958 : ℕ := Nat.lor (Nat.shiftLeft frontNat957 64) 17804890850146178562
def frontNat959 : ℕ := Nat.lor (Nat.shiftLeft 15032385535 64) 4593668187291610950
def frontNat960 : ℕ := Nat.lor (Nat.shiftLeft frontNat959 64) 2454322742757949376
def frontNat961 : ℕ := Nat.lor (Nat.shiftLeft frontNat960 64) 16660975718550460050
def frontNat962 : ℕ := Nat.lor (Nat.shiftLeft 2147483648 64) 13853075752326566016
def frontNat963 : ℕ := Nat.lor (Nat.shiftLeft frontNat962 64) 8
def frontNat964 : ℕ := Nat.lor (Nat.shiftLeft frontNat963 64) 1152922331388051456
def frontNat965 : ℕ := Nat.lor (Nat.shiftLeft 2147483648 64) 13853076717746294982
def frontNat966 : ℕ := Nat.lor (Nat.shiftLeft frontNat965 64) 2454322734466901000
def frontNat967 : ℕ := Nat.lor (Nat.shiftLeft frontNat966 64) 1161929531180384400
def frontNat968 : ℕ := Nat.lor (Nat.shiftLeft 279172874240 64) 4398046511104
def frontW72 : W := ⟨18446744073441177600, frontNat958, frontNat961, frontNat964, frontNat967, frontNat968, 0, frontNat968⟩
def frontNat969 : ℕ := Nat.lor (Nat.shiftLeft 9773573039246 64) 1810880500995602529
def frontNat970 : ℕ := Nat.lor (Nat.shiftLeft 9773505930386 64) 1774851636331427937
def frontNat971 : ℕ := Nat.lor (Nat.shiftLeft 9494398067346 64) 2963520531716773985
def frontNat972 : ℕ := Nat.lor (Nat.shiftLeft 10052744864658 64) 2964083481670199393
def frontNat973 : ℕ := Nat.lor (Nat.shiftLeft 9773571990418 64) 1810880502069864545
def frontNat974 : ℕ := Nat.lor (Nat.shiftLeft 9773504865422 64) 2946064685114210400
def frontNat975 : ℕ := Nat.lor (Nat.shiftLeft 9494331991182 64) 1792861705513875552
def frontNat976 : ℕ := Nat.lor (Nat.shiftLeft 10052744864654 64) 4117004985219557473
def frontNat977 : ℕ := Nat.lor (Nat.shiftLeft 9773504865418 64) 2946064684056721504
def frontNat978 : ℕ := Nat.lor (Nat.shiftLeft 10052677755794 64) 4080976120555382881
def frontNat979 : ℕ := Nat.lor (Nat.shiftLeft 9773437756558 64) 2928050217902028896
def frontNat980 : ℕ := Nat.lor (Nat.shiftLeft 9773503816590 64) 2946064685130983520
def frontNat981 : ℕ := Nat.lor (Nat.shiftLeft 9773573039250 64) 4116719113270605921
def frontNat982 : ℕ := Nat.lor (Nat.shiftLeft 17180393471 64) 13835059154793267327
def frontNat983 : ℕ := Nat.lor (Nat.shiftLeft frontNat982 64) 18446744067768100471
def frontNat984 : ℕ := Nat.lor (Nat.shiftLeft frontNat983 64) 5687574893029173757
def frontNat985 : ℕ := Nat.lor (Nat.shiftLeft 34257502207 64) 18446519773337409791
def frontNat986 : ℕ := Nat.lor (Nat.shiftLeft frontNat985 64) 18446744072098938495
def frontNat987 : ℕ := Nat.lor (Nat.shiftLeft frontNat986 64) 6845000824095975933
def frontW73 : W := ⟨1152657617789587455, frontNat984, frontNat987, 0, frontNat284, 0, frontNat285, frontNat285⟩
def frontNat988 : ℕ := Nat.lor (Nat.shiftLeft 9494400165010 64) 4116433240247384161
def frontNat989 : ℕ := Nat.lor (Nat.shiftLeft 10052675642246 64) 4099272060630083680
def frontNat990 : ℕ := Nat.lor (Nat.shiftLeft 2114453503 64) 17888237246775558144
def frontNat991 : ℕ := Nat.lor (Nat.shiftLeft frontNat990 64) 2393659972
def frontNat992 : ℕ := Nat.lor (Nat.shiftLeft frontNat991 64) 5140345653192294400
def frontNat993 : ℕ := Nat.lor (Nat.shiftLeft 1418882263 64) 3258222701765329988
def frontNat994 : ℕ := Nat.lor (Nat.shiftLeft frontNat993 64) 144678151094074436
def frontNat995 : ℕ := Nat.lor (Nat.shiftLeft frontNat994 64) 4761994893495828624
def frontNat996 : ℕ := Nat.lor (Nat.shiftLeft 705008424 64) 14990302515200262144
def frontNat997 : ℕ := Nat.lor (Nat.shiftLeft frontNat996 64) 2214855168
def frontNat998 : ℕ := Nat.lor (Nat.shiftLeft frontNat997 64) 378350760234057728
def frontNat999 : ℕ := Nat.lor (Nat.shiftLeft 714445608 64) 15350590485390296132
def frontNat1000 : ℕ := Nat.lor (Nat.shiftLeft frontNat999 64) 144678153130124800
def frontNat1001 : ℕ := Nat.lor (Nat.shiftLeft frontNat1000 64) 378350760771649680
def frontNat1002 : ℕ := Nat.lor (Nat.shiftLeft 1048580 64) 1073741824
def frontW74 : W := ⟨12297829382472990720, frontNat992, frontNat995, frontNat998, frontNat1001, frontNat1002, 0, frontNat1002⟩
def frontNat1003 : ℕ := Nat.lor (Nat.shiftLeft 10052674593670 64) 4099272060630083680
def frontNat1004 : ℕ := Nat.lor (Nat.shiftLeft 10052676690826 64) 4099272061703563360
def frontNat1005 : ℕ := Nat.lor (Nat.shiftLeft 10052675642250 64) 4099272061703563360
def frontNat1006 : ℕ := Nat.lor (Nat.shiftLeft 10052541424526 64) 4081257526829394016
def frontNat1007 : ℕ := Nat.lor (Nat.shiftLeft 15032909823 64) 18428747267385589760
def frontNat1008 : ℕ := Nat.lor (Nat.shiftLeft frontNat1007 64) 2896972364
def frontNat1009 : ℕ := Nat.lor (Nat.shiftLeft frontNat1008 64) 6221200785133273088
def frontNat1010 : ℕ := Nat.lor (Nat.shiftLeft 15586344811 64) 18411845252230299719
def frontNat1011 : ℕ := Nat.lor (Nat.shiftLeft frontNat1010 64) 1409274872331562506
def frontNat1012 : ℕ := Nat.lor (Nat.shiftLeft frontNat1011 64) 6113074794749165713
def frontNat1013 : ℕ := Nat.lor (Nat.shiftLeft 213140 64) 18027915062542336
def frontNat1014 : ℕ := Nat.lor (Nat.shiftLeft frontNat1013 64) 545783876
def frontNat1015 : ℕ := Nat.lor (Nat.shiftLeft frontNat1014 64) 144154787942760448
def frontNat1016 : ℕ := Nat.lor (Nat.shiftLeft 553861268 64) 19153814969794631
def frontNat1017 : ℕ := Nat.lor (Nat.shiftLeft frontNat1016 64) 1409274870526157894
def frontNat1018 : ℕ := Nat.lor (Nat.shiftLeft frontNat1017 64) 180183585501413521
def frontNat1019 : ℕ := Nat.lor (Nat.shiftLeft 68157440 64) 68719476736
def frontW75 : W := ⟨14757395258967588864, frontNat1009, frontNat1012, frontNat1015, frontNat1018, frontNat1019, 0, frontNat1019⟩
def frontNat1020 : ℕ := Nat.lor (Nat.shiftLeft 10052540375950 64) 4081257526829394016
def frontNat1021 : ℕ := Nat.lor (Nat.shiftLeft 10052608533390 64) 4063243197039388768
def frontNat1022 : ℕ := Nat.lor (Nat.shiftLeft 9769207784078 64) 4098981791708096544
def frontNat1023 : ℕ := Nat.lor (Nat.shiftLeft 17179345888 64) 4611684923076509696
def frontNat1024 : ℕ := Nat.lor (Nat.shiftLeft frontNat1023 64) 2929941004
def frontNat1025 : ℕ := Nat.lor (Nat.shiftLeft frontNat1024 64) 6292000400309485568
def frontNat1026 : ℕ := Nat.lor (Nat.shiftLeft 5305305584 64) 9918787855679901255
def frontNat1027 : ℕ := Nat.lor (Nat.shiftLeft frontNat1026 64) 4110380209089416974
def frontNat1028 : ℕ := Nat.lor (Nat.shiftLeft frontNat1027 64) 7381831928254088323
def frontNat1029 : ℕ := Nat.lor (Nat.shiftLeft 11874075136 64) 3916269104322838528
def frontNat1030 : ℕ := Nat.lor (Nat.shiftLeft frontNat1029 64) 2183168
def frontNat1031 : ℕ := Nat.lor (Nat.shiftLeft frontNat1030 64) 1225018681063374848
def frontNat1032 : ℕ := Nat.lor (Nat.shiftLeft 11874109968 64) 13139641141249068615
def frontNat1033 : ℕ := Nat.lor (Nat.shiftLeft frontNat1032 64) 4110380206163842306
def frontNat1034 : ℕ := Nat.lor (Nat.shiftLeft frontNat1033 64) 3539868890071352451
def frontNat1035 : ℕ := Nat.lor (Nat.shiftLeft 4296015872 64) 4398046511104
def frontW76 : W := ⟨17361641481138339840, frontNat1025, frontNat1028, frontNat1031, frontNat1034, frontNat1035, 0, frontNat1035⟩
def frontNat1036 : ℕ := Nat.lor (Nat.shiftLeft 9769206735502 64) 4098981791708096544
def frontNat1037 : ℕ := Nat.lor (Nat.shiftLeft 9494329893774 64) 2945787608200783968
def frontNat1038 : ℕ := Nat.lor (Nat.shiftLeft 17179868160 64) 4611686014132420608
def frontNat1039 : ℕ := Nat.lor (Nat.shiftLeft frontNat1038 64) 572741704
def frontNat1040 : ℕ := Nat.lor (Nat.shiftLeft frontNat1039 64) 1229953444321689600
def frontNat1041 : ℕ := Nat.lor (Nat.shiftLeft 11909673474 64) 3898057857664550400
def frontNat1042 : ℕ := Nat.lor (Nat.shiftLeft frontNat1041 64) 539062592
def frontNat1043 : ℕ := Nat.lor (Nat.shiftLeft frontNat1042 64) 3459195677400155154
def frontNat1044 : ℕ := Nat.lor (Nat.shiftLeft 5270195200 64) 713628156468133888
def frontNat1045 : ℕ := Nat.lor (Nat.shiftLeft frontNat1044 64) 33687560
def frontNat1046 : ℕ := Nat.lor (Nat.shiftLeft frontNat1045 64) 76600776135278592
def frontNat1047 : ℕ := Nat.lor (Nat.shiftLeft 5270195714 64) 713628156468397568
def frontNat1048 : ℕ := Nat.lor (Nat.shiftLeft frontNat1047 64) 33696008
def frontNat1049 : ℕ := Nat.lor (Nat.shiftLeft frontNat1048 64) 2382443785349022738
def frontNat1050 : ℕ := Nat.lor (Nat.shiftLeft 279173922816 64) 281474976710656
def frontW77 : W := ⟨18374966859414896640, frontNat1040, frontNat1043, frontNat1046, frontNat1049, frontNat1050, 0, frontNat1050⟩
def frontNat1051 : ℕ := Nat.lor (Nat.shiftLeft 9494328845198 64) 2945787608200783968
def frontNat1052 : ℕ := Nat.lor (Nat.shiftLeft 9773503816590 64) 1793147578553870432
def frontNat1053 : ℕ := Nat.lor (Nat.shiftLeft 17179869183 64) 18446744073709551591
def frontNat1054 : ℕ := Nat.lor (Nat.shiftLeft frontNat1053 64) 13542317448069382143
def frontNat1055 : ℕ := Nat.lor (Nat.shiftLeft frontNat1054 64) 17867941258492368627
def frontNat1056 : ℕ := Nat.lor (Nat.shiftLeft 103 64) 13542317439769945139
def frontNat1057 : ℕ := Nat.lor (Nat.shiftLeft frontNat1056 64) 45035996813394161
def frontW78 : W := ⟨18446744073709551360, frontNat318, frontNat1055, 0, frontNat1057, 0, 1152921504623624192, 1152921504623624192⟩
def frontNat1058 : ℕ := Nat.lor (Nat.shiftLeft 9773502768014 64) 1793147578553870432
def frontNat1059 : ℕ := Nat.lor (Nat.shiftLeft 10052675642254 64) 4099272062777829472
def frontNat1060 : ℕ := Nat.lor (Nat.shiftLeft 17179869184 64) 524287
def frontNat1061 : ℕ := Nat.lor (Nat.shiftLeft frontNat1060 64) 18446744070778824115
def frontNat1062 : ℕ := Nat.lor (Nat.shiftLeft frontNat1061 64) 12153054685962436607
def frontNat1063 : ℕ := Nat.lor (Nat.shiftLeft 17213423616 64) 18084780139196856
def frontNat1064 : ℕ := Nat.lor (Nat.shiftLeft frontNat1063 64) 14154846855787184305
def frontNat1065 : ℕ := Nat.lor (Nat.shiftLeft frontNat1064 64) 9874272856391826284
def frontNat1066 : ℕ := Nat.lor (Nat.shiftLeft 413255 64) 4291897214991639810
def frontNat1067 : ℕ := Nat.lor (Nat.shiftLeft frontNat1066 64) 2350879006027138195
def frontW79 : W := ⟨65535, frontNat1062, frontNat1065, frontNat1067, frontNat353, 0, frontNat354, frontNat354⟩
def frontNat1068 : ℕ := Nat.lor (Nat.shiftLeft 10052674593678 64) 4099272062777829472
def frontNat1069 : ℕ := Nat.lor (Nat.shiftLeft 10331784569994 64) 5252197825843968097
def frontNat1070 : ℕ := Nat.lor (Nat.shiftLeft 15032385536 64) 558454050375364615
def frontNat1071 : ℕ := Nat.lor (Nat.shiftLeft frontNat1070 64) 13839559473619795978
def frontNat1072 : ℕ := Nat.lor (Nat.shiftLeft frontNat1071 64) 1188950319109767169
def frontNat1073 : ℕ := Nat.lor (Nat.shiftLeft 15586333480 64) 15186142020191145987
def frontNat1074 : ℕ := Nat.lor (Nat.shiftLeft frontNat1073 64) 10496993549592297994
def frontNat1075 : ℕ := Nat.lor (Nat.shiftLeft frontNat1074 64) 1495195089345970177
def frontNat1076 : ℕ := Nat.lor (Nat.shiftLeft 360292368236158980 64) 4612581021429268480
def frontNat1077 : ℕ := Nat.lor (Nat.shiftLeft frontNat1076 64) 17448304640
def frontNat1078 : ℕ := Nat.lor (Nat.shiftLeft 553947944 64) 15348272706288099332
def frontNat1079 : ℕ := Nat.lor (Nat.shiftLeft frontNat1078 64) 5882596118831038976
def frontNat1080 : ℕ := Nat.lor (Nat.shiftLeft frontNat1079 64) 306244805132812288
def frontNat1081 : ℕ := Nat.lor (Nat.shiftLeft 67108864 64) 68719738880
def frontW80 : W := ⟨4919131752989213764, frontNat1072, frontNat1075, frontNat1077, frontNat1080, frontNat1081, 0, frontNat1081⟩
def frontNat1082 : ℕ := Nat.lor (Nat.shiftLeft 10331851678854 64) 5234183494980483169
def frontNat1083 : ℕ := Nat.lor (Nat.shiftLeft 32245809151 64) 18428800043944247295
def frontNat1084 : ℕ := Nat.lor (Nat.shiftLeft frontNat1083 64) 18446744073675993087
def frontNat1085 : ℕ := Nat.lor (Nat.shiftLeft frontNat1084 64) 18374677683561824255
def frontNat1086 : ℕ := Nat.lor (Nat.shiftLeft 15727443819 64) 18432168638043577063
def frontNat1087 : ℕ := Nat.lor (Nat.shiftLeft frontNat1086 64) 13542317309514215227
def frontNat1088 : ℕ := Nat.lor (Nat.shiftLeft frontNat1087 64) 8428356856006296819
def frontNat1089 : ℕ := Nat.lor (Nat.shiftLeft 17189453972 64) 9105621198104
def frontNat1090 : ℕ := Nat.lor (Nat.shiftLeft frontNat1089 64) 4904426764161777860
def frontNat1091 : ℕ := Nat.lor (Nat.shiftLeft frontNat1090 64) 9946329623648549644
def frontNat1092 : ℕ := Nat.lor (Nat.shiftLeft 17860542612 64) 3386805341725976
def frontNat1093 : ℕ := Nat.lor (Nat.shiftLeft frontNat1092 64) 4904426764161777860
def frontNat1094 : ℕ := Nat.lor (Nat.shiftLeft frontNat1093 64) 9946338419741571852
def frontNat1095 : ℕ := Nat.lor (Nat.shiftLeft 4 64) 18014399583223808
def frontW81 : W := ⟨15987178197214944733, frontNat1085, frontNat1088, frontNat1091, frontNat1094, 0, frontNat1095, frontNat1095⟩
def frontNat1096 : ℕ := Nat.lor (Nat.shiftLeft 10048450929546 64) 5269922090722670625
def frontNat1097 : ℕ := Nat.lor (Nat.shiftLeft 15065415680 64) 558506826933501831
def frontNat1098 : ℕ := Nat.lor (Nat.shiftLeft frontNat1097 64) 18158513716352713098
def frontNat1099 : ℕ := Nat.lor (Nat.shiftLeft frontNat1098 64) 3468194768808629770
def frontNat1100 : ℕ := Nat.lor (Nat.shiftLeft 4968710432 64) 9259423924221921795
def frontNat1101 : ℕ := Nat.lor (Nat.shiftLeft frontNat1100 64) 4109817254663815946
def frontNat1102 : ℕ := Nat.lor (Nat.shiftLeft frontNat1101 64) 2621526022057673731
def frontNat1103 : ℕ := Nat.lor (Nat.shiftLeft 10767826944 64) 522454940170335620
def frontNat1104 : ℕ := Nat.lor (Nat.shiftLeft frontNat1103 64) 14123288432511877248
def frontNat1105 : ℕ := Nat.lor (Nat.shiftLeft frontNat1104 64) 1152922330390073864
def frontNat1106 : ℕ := Nat.lor (Nat.shiftLeft 11438948640 64) 9745826977629091204
def frontNat1107 : ℕ := Nat.lor (Nat.shiftLeft frontNat1106 64) 14197880403334857344
def frontNat1108 : ℕ := Nat.lor (Nat.shiftLeft frontNat1107 64) 1459175914029191689
def frontNat1109 : ℕ := Nat.lor (Nat.shiftLeft 4294967296 64) 4398046773248
def frontW82 : W := ⟨5787213827046133840, frontNat1099, frontNat1102, frontNat1105, frontNat1108, frontNat1109, 0, frontNat1109⟩
def frontNat1110 : ℕ := Nat.lor (Nat.shiftLeft 9773573039242 64) 4116727907215358049
def frontNat1111 : ℕ := Nat.lor (Nat.shiftLeft 15065415680 64) 558506826933501824
def frontNat1112 : ℕ := Nat.lor (Nat.shiftLeft frontNat1111 64) 1610809736
def frontNat1113 : ℕ := Nat.lor (Nat.shiftLeft frontNat1112 64) 3459187569484420610
def frontNat1114 : ℕ := Nat.lor (Nat.shiftLeft 10759246336 64) 1317345432656941696
def frontNat1115 : ℕ := Nat.lor (Nat.shiftLeft frontNat1114 64) 9232405693661774080
def frontNat1116 : ℕ := Nat.lor (Nat.shiftLeft frontNat1115 64) 3459196364594922594
def frontNat1117 : ℕ := Nat.lor (Nat.shiftLeft 4306501632 64) 396335458906303744
def frontNat1118 : ℕ := Nat.lor (Nat.shiftLeft frontNat1117 64) 1073873032
def frontNat1119 : ℕ := Nat.lor (Nat.shiftLeft frontNat1118 64) 1116738048
def frontNat1120 : ℕ := Nat.lor (Nat.shiftLeft 4306833920 64) 1551509523536047360
def frontNat1121 : ℕ := Nat.lor (Nat.shiftLeft frontNat1120 64) 9232405694198710408
def frontNat1122 : ℕ := Nat.lor (Nat.shiftLeft frontNat1121 64) 8797343978080
def frontNat1123 : ℕ := Nat.lor (Nat.shiftLeft 279172874240 64) 281474976972800
def frontW83 : W := ⟨6124988953138320640, frontNat1113, frontNat1116, frontNat1119, frontNat1122, frontNat1123, 0, frontNat1123⟩
def frontNat1124 : ℕ := Nat.lor (Nat.shiftLeft 10052745913478 64) 2964087876494964833
def frontNat1125 : ℕ := Nat.lor (Nat.shiftLeft 34359737344 64) 4611686014132944775
def frontNat1126 : ℕ := Nat.lor (Nat.shiftLeft frontNat1125 64) 18163017285967763914
def frontNat1127 : ℕ := Nat.lor (Nat.shiftLeft frontNat1126 64) 12804205314596732783
def frontNat1128 : ℕ := Nat.lor (Nat.shiftLeft 16911414058 64) 17787248199756283811
def frontNat1129 : ℕ := Nat.lor (Nat.shiftLeft frontNat1128 64) 13397639296977433595
def frontNat1130 : ℕ := Nat.lor (Nat.shiftLeft frontNat1129 64) 13105946502435493491
def frontNat1131 : ℕ := Nat.lor (Nat.shiftLeft 17448324096 64) 659495870433198084
def frontNat1132 : ℕ := Nat.lor (Nat.shiftLeft frontNat1131 64) 4900485980294744064
def frontNat1133 : ℕ := Nat.lor (Nat.shiftLeft frontNat1132 64) 4503599711529228
def frontNat1134 : ℕ := Nat.lor (Nat.shiftLeft 17448324906 64) 14494553926489735204
def frontNat1135 : ℕ := Nat.lor (Nat.shiftLeft frontNat1134 64) 5035593971599157809
def frontNat1136 : ℕ := Nat.lor (Nat.shiftLeft frontNat1135 64) 310748387261819164
def frontNat1137 : ℕ := Nat.lor (Nat.shiftLeft 4 64) 1152921505697366016
def frontW84 : W := ⟨18398892597513158485, frontNat1127, frontNat1130, frontNat1133, frontNat1136, 0, frontNat1137, frontNat1137⟩
def frontNat1138 : ℕ := Nat.lor (Nat.shiftLeft 10331916690058 64) 5270212361792395361
def frontNat1139 : ℕ := Nat.lor (Nat.shiftLeft 15065415680 64) 7696581394432
def frontNat1140 : ℕ := Nat.lor (Nat.shiftLeft frontNat1139 64) 537067528
def frontNat1141 : ℕ := Nat.lor (Nat.shiftLeft frontNat1140 64) 1153343734553772032
def frontNat1142 : ℕ := Nat.lor (Nat.shiftLeft 15727428360 64) 13835066388292567553
def frontNat1143 : ℕ := Nat.lor (Nat.shiftLeft frontNat1142 64) 1840952178702222090
def frontNat1144 : ℕ := Nat.lor (Nat.shiftLeft frontNat1143 64) 3801469124566107139
def frontNat1145 : ℕ := Nat.lor (Nat.shiftLeft 9437184 64) 0
def frontNat1146 : ℕ := Nat.lor (Nat.shiftLeft frontNat1145 64) 0
def frontNat1147 : ℕ := Nat.lor (Nat.shiftLeft frontNat1146 64) 0
def frontNat1148 : ℕ := Nat.lor (Nat.shiftLeft 680887048 64) 13835058691711173121
def frontNat1149 : ℕ := Nat.lor (Nat.shiftLeft frontNat1148 64) 1840952178165154562
def frontNat1150 : ℕ := Nat.lor (Nat.shiftLeft frontNat1149 64) 2648125390012335107
def frontNat1151 : ℕ := Nat.lor (Nat.shiftLeft 1048832 64) 266240
def frontW85 : W := ⟨6148820867675914240, frontNat1141, frontNat1144, frontNat1147, frontNat1150, frontNat1151, 0, frontNat1151⟩
def frontNat1152 : ℕ := Nat.lor (Nat.shiftLeft 10331917738886 64) 5270212360718919777
def frontNat1153 : ℕ := Nat.lor (Nat.shiftLeft 34359738367 64) 14393574777819791239
def frontNat1154 : ℕ := Nat.lor (Nat.shiftLeft frontNat1153 64) 18163017283995112398
def frontNat1155 : ℕ := Nat.lor (Nat.shiftLeft frontNat1154 64) 8567968442919223151
def frontNat1156 : ℕ := Nat.lor (Nat.shiftLeft 17146303420 64) 15197608036973698691
def frontNat1157 : ℕ := Nat.lor (Nat.shiftLeft frontNat1156 64) 13379624759962047310
def frontNat1158 : ℕ := Nat.lor (Nat.shiftLeft frontNat1157 64) 3954592336548250723
def frontNat1159 : ℕ := Nat.lor (Nat.shiftLeft 17213434947 64) 360287982009721092
def frontNat1160 : ℕ := Nat.lor (Nat.shiftLeft frontNat1159 64) 4900486114613133440
def frontNat1161 : ℕ := Nat.lor (Nat.shiftLeft frontNat1160 64) 4613376106387749644
def frontNat1162 : ℕ := Nat.lor (Nat.shiftLeft 17213434947 64) 1524609223173349636
def frontNat1163 : ℕ := Nat.lor (Nat.shiftLeft frontNat1162 64) 5017579705193201792
def frontNat1164 : ℕ := Nat.lor (Nat.shiftLeft frontNat1163 64) 4613376106404526860
def frontW86 : W := ⟨18446556426588345685, frontNat1155, frontNat1158, frontNat1161, frontNat1164, 0, frontNat26, frontNat26⟩
def frontNat1165 : ℕ := Nat.lor (Nat.shiftLeft 10052677739654 64) 4099272059556083808
def frontNat1166 : ℕ := Nat.lor (Nat.shiftLeft 34359738367 64) 18446734178104934279
def frontNat1167 : ℕ := Nat.lor (Nat.shiftLeft frontNat1166 64) 18163017284022393802
def frontNat1168 : ℕ := Nat.lor (Nat.shiftLeft frontNat1167 64) 8626554807487102831
def frontNat1169 : ℕ := Nat.lor (Nat.shiftLeft 17078157311 64) 18446524128160012999
def frontNat1170 : ℕ := Nat.lor (Nat.shiftLeft frontNat1169 64) 13524302911038816074
def frontNat1171 : ℕ := Nat.lor (Nat.shiftLeft frontNat1170 64) 8572472041951446259
def frontNat1172 : ℕ := Nat.lor (Nat.shiftLeft 17281581056 64) 211106232542464
def frontNat1173 : ℕ := Nat.lor (Nat.shiftLeft frontNat1172 64) 4899923164525494400
def frontNat1174 : ℕ := Nat.lor (Nat.shiftLeft frontNat1173 64) 72097177606044428
def frontNat1175 : ℕ := Nat.lor (Nat.shiftLeft 17281581056 64) 212162520163648
def frontNat1176 : ℕ := Nat.lor (Nat.shiftLeft frontNat1175 64) 5161131956067411072
def frontNat1177 : ℕ := Nat.lor (Nat.shiftLeft frontNat1176 64) 90111589676432284
def frontW87 : W := ⟨18446744070846240085, frontNat1168, frontNat1171, frontNat1174, frontNat1177, 0, frontNat26, frontNat26⟩
def frontNat1178 : ℕ := Nat.lor (Nat.shiftLeft 10048316711822 64) 5251907555848501281
def frontNat1179 : ℕ := Nat.lor (Nat.shiftLeft 9773438821518 64) 4098713372341188705
def frontNat1180 : ℕ := Nat.lor (Nat.shiftLeft 10052678804622 64) 2928059012904269921
def frontNat1181 : ℕ := Nat.lor (Nat.shiftLeft 10331782472334 64) 5252197826918226017
def frontNat1182 : ℕ := Nat.lor (Nat.shiftLeft 10331850630030 64) 5234183497128224865
def frontNat1183 : ℕ := Nat.lor (Nat.shiftLeft 10052610630794 64) 4081257594474870880
def frontNat1184 : ℕ := Nat.lor (Nat.shiftLeft 10052745913486 64) 4117004985219823713
def frontNat1185 : ℕ := Nat.lor (Nat.shiftLeft 9773573022606 64) 4116719112196601889
def frontNat1186 : ℕ := Nat.lor (Nat.shiftLeft 10048448832142 64) 5269922091796928545
def frontNat1187 : ℕ := Nat.lor (Nat.shiftLeft 9773570941582 64) 4116727908289615969
def frontNat1188 : ℕ := Nat.lor (Nat.shiftLeft 10052744864654 64) 2964087878642706529
def frontNat1189 : ℕ := Nat.lor (Nat.shiftLeft 9773504865418 64) 2946069082086717536
def frontNat1190 : ℕ := Nat.lor (Nat.shiftLeft 10052676690826 64) 4099272061703825504
def frontNat1191 : ℕ := Nat.lor (Nat.shiftLeft 10331918787718 64) 5270212360718661729
def frontNat1192 : ℕ := Nat.lor (Nat.shiftLeft 10331784569990 64) 5252197824770488417
def frontNat1193 : ℕ := Nat.lor (Nat.shiftLeft 10331851678858 64) 5234183496053962849
def frontNat1194 : ℕ := Nat.lor (Nat.shiftLeft 10048450929542 64) 5269922089649190945
def frontNat1195 : ℕ := Nat.lor (Nat.shiftLeft 9773573039238 64) 4116727906141878369
def frontNat1196 : ℕ := Nat.lor (Nat.shiftLeft 10052745913482 64) 2964087877568444513
def frontNat1197 : ℕ := Nat.lor (Nat.shiftLeft 10331916690054 64) 5270212360718915681
def frontNat1198 : ℕ := Nat.lor (Nat.shiftLeft 10331917738890 64) 5270212361792399457
def frontNat1199 : ℕ := Nat.lor (Nat.shiftLeft 10052677739654 64) 4099272060629563488
def frontNat1200 : ℕ := Nat.lor (Nat.shiftLeft 10048316711818 64) 5251907554774497313
def frontNat1201 : ℕ := Nat.lor (Nat.shiftLeft 9773438821514 64) 4098713371267184737
def frontNat1202 : ℕ := Nat.lor (Nat.shiftLeft 10052678804618 64) 2928059011830265953
def frontNat1203 : ℕ := Nat.lor (Nat.shiftLeft 10331782472330 64) 5252197825844222049
def frontNat1204 : ℕ := Nat.lor (Nat.shiftLeft 10331850630026 64) 5234183496054220897
def frontNat1205 : ℕ := Nat.lor (Nat.shiftLeft 10052610630790 64) 4081257593400866912
def frontNat1206 : ℕ := Nat.lor (Nat.shiftLeft 10052745913482 64) 4117004984145819745
def frontNat1207 : ℕ := Nat.lor (Nat.shiftLeft 9773573022602 64) 4116719111122597921
def frontNat1208 : ℕ := Nat.lor (Nat.shiftLeft 10048448832138 64) 5269922090722924577
def frontNat1209 : ℕ := Nat.lor (Nat.shiftLeft 9773570941578 64) 4116727907215612001
def frontNat1210 : ℕ := Nat.lor (Nat.shiftLeft 10052744864650 64) 2964087877568702561
def frontNat1211 : ℕ := Nat.lor (Nat.shiftLeft 9773504865414 64) 2946069081012713568
def frontNat1212 : ℕ := Nat.lor (Nat.shiftLeft 10052676690822 64) 4099272060629821536
def frontNat1213 : ℕ := Nat.lor (Nat.shiftLeft 10331784569994 64) 5216169028825528417
def frontNat1214 : ℕ := Nat.lor (Nat.shiftLeft 2113929216 64) 17944029765304320
def frontNat1215 : ℕ := Nat.lor (Nat.shiftLeft frontNat1214 64) 33558528
def frontNat1216 : ℕ := Nat.lor (Nat.shiftLeft frontNat1215 64) 72066390147727360
def frontNat1217 : ℕ := Nat.lor (Nat.shiftLeft 18632294548 64) 14575435665974552
def frontNat1218 : ℕ := Nat.lor (Nat.shiftLeft frontNat1217 64) 4904426764195336388
def frontNat1219 : ℕ := Nat.lor (Nat.shiftLeft frontNat1218 64) 10018387217703254796
def frontNat1220 : ℕ := Nat.lor (Nat.shiftLeft 671088640 64) 3377699720527872
def frontNat1221 : ℕ := Nat.lor (Nat.shiftLeft frontNat1220 64) 0
def frontNat1222 : ℕ := Nat.lor (Nat.shiftLeft frontNat1221 64) 8796093022208
def frontW88 : W := ⟨2459565876494606882, frontNat1216, frontNat1219, frontNat1222, frontNat1094, frontNat1095, 0, frontNat1095⟩
def frontNat1223 : ℕ := Nat.lor (Nat.shiftLeft 10331717461134 64) 5234183359689013345
def frontNat1224 : ℕ := Nat.lor (Nat.shiftLeft 19327352831 64) 17888290023334187000
def frontNat1225 : ℕ := Nat.lor (Nat.shiftLeft frontNat1224 64) 4607184600089755637
def frontNat1226 : ℕ := Nat.lor (Nat.shiftLeft frontNat1225 64) 17257793754599784446
def frontNat1227 : ℕ := Nat.lor (Nat.shiftLeft 18773404887 64) 3260602053518405628
def frontNat1228 : ℕ := Nat.lor (Nat.shiftLeft frontNat1227 64) 7949750524117253621
def frontNat1229 : ℕ := Nat.lor (Nat.shiftLeft frontNat1228 64) 16951548984363581438
def frontNat1230 : ℕ := Nat.lor (Nat.shiftLeft 553947944 64) 14987980338051940352
def frontNat1231 : ℕ := Nat.lor (Nat.shiftLeft frontNat1230 64) 1270015097401770496
def frontNat1232 : ℕ := Nat.lor (Nat.shiftLeft frontNat1231 64) 306244787684507648
def frontW89 : W := ⟨13527612320720337851, frontNat1226, frontNat1229, frontNat1232, frontNat1080, 0, frontNat1081, frontNat1081⟩
def frontNat1233 : ℕ := Nat.lor (Nat.shiftLeft 10048316711826 64) 5215878759903541281
def frontNat1234 : ℕ := Nat.lor (Nat.shiftLeft 2146959360 64) 17996806323441536
def frontNat1235 : ℕ := Nat.lor (Nat.shiftLeft frontNat1234 64) 4323455643387367808
def frontNat1236 : ℕ := Nat.lor (Nat.shiftLeft frontNat1235 64) 2387339636865553930
def frontNat1237 : ℕ := Nat.lor (Nat.shiftLeft 506986640 64) 9812042038980368
def frontNat1238 : ℕ := Nat.lor (Nat.shiftLeft frontNat1237 64) 7782507130287948164
def frontNat1239 : ℕ := Nat.lor (Nat.shiftLeft frontNat1238 64) 12333580456889210634
def frontNat1240 : ℕ := Nat.lor (Nat.shiftLeft 1639972864 64) 8197958696697984
def frontNat1241 : ℕ := Nat.lor (Nat.shiftLeft frontNat1240 64) 1152921504606916608
def frontNat1242 : ℕ := Nat.lor (Nat.shiftLeft frontNat1241 64) 824633720832
def frontNat1243 : ℕ := Nat.lor (Nat.shiftLeft 1639973008 64) 8211153108934800
def frontNat1244 : ℕ := Nat.lor (Nat.shiftLeft frontNat1243 64) 5764894496114413572
def frontNat1245 : ℕ := Nat.lor (Nat.shiftLeft frontNat1244 64) 9946242469291098368
def frontNat1246 : ℕ := Nat.lor (Nat.shiftLeft 4294967296 64) 18018796555993088
def frontW90 : W := ⟨3472328296227680304, frontNat1236, frontNat1239, frontNat1242, frontNat1245, frontNat1246, 0, frontNat1246⟩
def frontNat1247 : ℕ := Nat.lor (Nat.shiftLeft 9773438821522 64) 4062684576396228705
def frontNat1248 : ℕ := Nat.lor (Nat.shiftLeft frontNat1234 64) 1107497344
def frontNat1249 : ℕ := Nat.lor (Nat.shiftLeft frontNat1248 64) 2378332437543441922
def frontNat1250 : ℕ := Nat.lor (Nat.shiftLeft 1188757504 64) 7015193422931840
def frontNat1251 : ℕ := Nat.lor (Nat.shiftLeft frontNat1250 64) 9003862135232
def frontNat1252 : ℕ := Nat.lor (Nat.shiftLeft frontNat1251 64) 11601744074247296610
def frontNat1253 : ℕ := Nat.lor (Nat.shiftLeft 958398464 64) 10995116277762048
def frontNat1254 : ℕ := Nat.lor (Nat.shiftLeft frontNat1253 64) 33685504
def frontNat1255 : ℕ := Nat.lor (Nat.shiftLeft frontNat1254 64) 17825792
def frontNat1256 : ℕ := Nat.lor (Nat.shiftLeft 958595072 64) 11008619655014400
def frontNat1257 : ℕ := Nat.lor (Nat.shiftLeft frontNat1256 64) 9002822008896
def frontNat1258 : ℕ := Nat.lor (Nat.shiftLeft frontNat1257 64) 9223411636739506272
def frontNat1259 : ℕ := Nat.lor (Nat.shiftLeft 279172874240 64) 18295873486192640
def frontW91 : W := ⟨3674993371882992384, frontNat1249, frontNat1252, frontNat1255, frontNat1258, frontNat1259, 0, frontNat1259⟩
def frontNat1260 : ℕ := Nat.lor (Nat.shiftLeft 10052544586898 64) 2928058876539320417
def frontNat1261 : ℕ := Nat.lor (Nat.shiftLeft 34359737344 64) 4611686014132944768
def frontNat1262 : ℕ := Nat.lor (Nat.shiftLeft frontNat1261 64) 4323457812884838856
def frontNat1263 : ℕ := Nat.lor (Nat.shiftLeft frontNat1262 64) 12768176517575671662
def frontNat1264 : ℕ := Nat.lor (Nat.shiftLeft 29527863958 64) 3926011854465122232
def frontNat1265 : ℕ := Nat.lor (Nat.shiftLeft frontNat1264 64) 17037469201380110837
def frontNat1266 : ℕ := Nat.lor (Nat.shiftLeft frontNat1265 64) 13486590921140404094
def frontNat1267 : ℕ := Nat.lor (Nat.shiftLeft 4831874048 64) 685674159958802432
def frontNat1268 : ℕ := Nat.lor (Nat.shiftLeft frontNat1267 64) 1152921508901816328
def frontNat1269 : ℕ := Nat.lor (Nat.shiftLeft frontNat1268 64) 4503599660924928
def frontNat1270 : ℕ := Nat.lor (Nat.shiftLeft 4831874710 64) 685674160249782328
def frontNat1271 : ℕ := Nat.lor (Nat.shiftLeft frontNat1270 64) 15019854406298904637
def frontNat1272 : ℕ := Nat.lor (Nat.shiftLeft frontNat1271 64) 727421602886582288
def frontNat1273 : ℕ := Nat.lor (Nat.shiftLeft 67108864 64) 1152921573343100928
def frontW92 : W := ⟨18389322302273879859, frontNat1263, frontNat1266, frontNat1269, frontNat1272, 0, frontNat1273, frontNat1273⟩
def frontNat1274 : ℕ := Nat.lor (Nat.shiftLeft 10331782472338 64) 5216169030973266017
def frontNat1275 : ℕ := Nat.lor (Nat.shiftLeft 2146959360 64) 0
def frontNat1276 : ℕ := Nat.lor (Nat.shiftLeft frontNat1275 64) 200704
def frontNat1277 : ℕ := Nat.lor (Nat.shiftLeft frontNat1276 64) 431008558088192
def frontNat1278 : ℕ := Nat.lor (Nat.shiftLeft 1559969940 64) 9161440410732032
def frontNat1279 : ℕ := Nat.lor (Nat.shiftLeft frontNat1278 64) 576496212099404100
def frontNat1280 : ℕ := Nat.lor (Nat.shiftLeft frontNat1279 64) 2450389223312770050
def frontNat1281 : ℕ := Nat.lor (Nat.shiftLeft 587202560 64) 0
def frontNat1282 : ℕ := Nat.lor (Nat.shiftLeft frontNat1281 64) 0
def frontNat1283 : ℕ := Nat.lor (Nat.shiftLeft frontNat1282 64) 0
def frontNat1284 : ℕ := Nat.lor (Nat.shiftLeft 587415700 64) 9161440410732032
def frontNat1285 : ℕ := Nat.lor (Nat.shiftLeft frontNat1284 64) 576496212099203396
def frontNat1286 : ℕ := Nat.lor (Nat.shiftLeft frontNat1285 64) 2449958214754681858
def frontNat1287 : ℕ := Nat.lor (Nat.shiftLeft 1048832 64) 18014398509486080
def frontW93 : W := ⟨3689292520605548544, frontNat1277, frontNat1280, frontNat1283, frontNat1286, frontNat1287, 0, frontNat1287⟩
def frontNat1288 : ℕ := Nat.lor (Nat.shiftLeft 10331716412306 64) 5234183360763275361
def frontNat1289 : ℕ := Nat.lor (Nat.shiftLeft 34359738367 64) 13853072453791125376
def frontNat1290 : ℕ := Nat.lor (Nat.shiftLeft frontNat1289 64) 4323457810945741772
def frontNat1291 : ℕ := Nat.lor (Nat.shiftLeft frontNat1290 64) 8603997239952867182
def frontNat1292 : ℕ := Nat.lor (Nat.shiftLeft 34359722908 64) 13851946400330362777
def frontNat1293 : ℕ := Nat.lor (Nat.shiftLeft frontNat1292 64) 9051513941167903694
def frontNat1294 : ℕ := Nat.lor (Nat.shiftLeft frontNat1293 64) 13828864366158872431
def frontNat1295 : ℕ := Nat.lor (Nat.shiftLeft 15459 64) 1126053460836352
def frontNat1296 : ℕ := Nat.lor (Nat.shiftLeft frontNat1295 64) 134217728
def frontNat1297 : ℕ := Nat.lor (Nat.shiftLeft frontNat1296 64) 4613376105238233088
def frontNat1298 : ℕ := Nat.lor (Nat.shiftLeft 15459 64) 1126053460910105
def frontNat1299 : ℕ := Nat.lor (Nat.shiftLeft frontNat1298 64) 4728056130490597378
def frontNat1300 : ℕ := Nat.lor (Nat.shiftLeft frontNat1299 64) 14451619336682471425
def frontW94 : W := ⟨18446518897164104499, frontNat1291, frontNat1294, frontNat1297, frontNat1300, 0, frontNat40, frontNat40⟩
def frontNat1301 : ℕ := Nat.lor (Nat.shiftLeft 10052543521934 64) 4063243059600439392
def frontNat1302 : ℕ := Nat.lor (Nat.shiftLeft 34359738367 64) 18446726481523511168
def frontNat1303 : ℕ := Nat.lor (Nat.shiftLeft frontNat1302 64) 4323457810402597824
def frontNat1304 : ℕ := Nat.lor (Nat.shiftLeft frontNat1303 64) 7437604488410890094
def frontNat1305 : ℕ := Nat.lor (Nat.shiftLeft 32212254719 64) 4593668221925027806
def frontNat1306 : ℕ := Nat.lor (Nat.shiftLeft frontNat1305 64) 7935254582211379140
def frontNat1307 : ℕ := Nat.lor (Nat.shiftLeft frontNat1306 64) 17239779358401363966
def frontNat1308 : ℕ := Nat.lor (Nat.shiftLeft 2147483648 64) 13853072453791645696
def frontNat1309 : ℕ := Nat.lor (Nat.shiftLeft frontNat1308 64) 1152921504606846976
def frontNat1310 : ℕ := Nat.lor (Nat.shiftLeft frontNat1309 64) 0
def frontNat1311 : ℕ := Nat.lor (Nat.shiftLeft 2147483648 64) 13853086647984808030
def frontNat1312 : ℕ := Nat.lor (Nat.shiftLeft frontNat1311 64) 5917639781022475268
def frontNat1313 : ℕ := Nat.lor (Nat.shiftLeft frontNat1312 64) 9802174869990473872
def frontW95 : W := ⟨18446744070273577779, frontNat1304, frontNat1307, frontNat1310, frontNat1313, 18014398509481984, frontNat40, frontNat41⟩
def frontNat1314 : ℕ := Nat.lor (Nat.shiftLeft 10048383820682 64) 5251907623494236193
def frontNat1315 : ℕ := Nat.lor (Nat.shiftLeft 9773505930378 64) 4098713439986923617
def frontNat1316 : ℕ := Nat.lor (Nat.shiftLeft 10052678804622 64) 2946073411413489761
def frontNat1317 : ℕ := Nat.lor (Nat.shiftLeft 10331849581194 64) 5252197894563960929
def frontNat1318 : ℕ := Nat.lor (Nat.shiftLeft 10331850630030 64) 5252197895637444705
def frontNat1319 : ℕ := Nat.lor (Nat.shiftLeft 10052610630794 64) 4081257594474608736
def frontNat1320 : ℕ := Nat.lor (Nat.shiftLeft 10052678804626 64) 4098990519064868961
def frontNat1321 : ℕ := Nat.lor (Nat.shiftLeft 9773505913746 64) 4098704646041647137
def frontNat1322 : ℕ := Nat.lor (Nat.shiftLeft 10048381723282 64) 5251907625641973793
def frontNat1323 : ℕ := Nat.lor (Nat.shiftLeft 9773503832722 64) 4098713442134661217
def frontNat1324 : ℕ := Nat.lor (Nat.shiftLeft 10052677755794 64) 2946073412487751777
def frontNat1325 : ℕ := Nat.lor (Nat.shiftLeft 10331717461138 64) 5216168962253797473
def frontNat1326 : ℕ := Nat.lor (Nat.shiftLeft 10331851678862 64) 5252197895637710945
def frontNat1327 : ℕ := Nat.lor (Nat.shiftLeft 10331851678858 64) 5252197894563706977
def frontNat1328 : ℕ := Nat.lor (Nat.shiftLeft 10331717461130 64) 5198154561596569697
def frontNat1329 : ℕ := Nat.lor (Nat.shiftLeft 10048249602962 64) 5197864292674582561
def frontNat1330 : ℕ := Nat.lor (Nat.shiftLeft 9773371712658 64) 4044670109167269985
def frontNat1331 : ℕ := Nat.lor (Nat.shiftLeft 10331715363474 64) 5198154563744307297
def frontNat1332 : ℕ := Nat.lor (Nat.shiftLeft 10331717461130 64) 5234183358615533665
def frontNat1333 : ℕ := Nat.lor (Nat.shiftLeft 10331784569998 64) 5216169029899008097
def frontNat1334 : ℕ := Nat.lor (Nat.shiftLeft 10331717461134 64) 5198154562670049377
def frontNat1335 : ℕ := Nat.lor (Nat.shiftLeft 10048249602962 64) 5233893089693546529
def frontNat1336 : ℕ := Nat.lor (Nat.shiftLeft 9773371712658 64) 4080698906186233953
def frontNat1337 : ℕ := Nat.lor (Nat.shiftLeft 10052611695762 64) 2910044546749315169
def frontNat1338 : ℕ := Nat.lor (Nat.shiftLeft 10052544586898 64) 2892030079520356449
def frontNat1339 : ℕ := Nat.lor (Nat.shiftLeft 10331715363474 64) 5234183360763271265
def frontNat1340 : ℕ := Nat.lor (Nat.shiftLeft 10331783521170 64) 5216169030973270113
def frontNat1341 : ℕ := Nat.lor (Nat.shiftLeft 10331716412306 64) 5198154563744311393
def frontNat1342 : ℕ := Nat.lor (Nat.shiftLeft 10052543521934 64) 4063243128319916128
def frontNat1343 : ℕ := Nat.lor (Nat.shiftLeft 10052476413070 64) 4045228661090957408
def frontNat1344 : ℕ := Nat.lor (Nat.shiftLeft 10048316711818 64) 5233893156265277473
def frontNat1345 : ℕ := Nat.lor (Nat.shiftLeft 9773438821514 64) 4080698972757964897
def frontNat1346 : ℕ := Nat.lor (Nat.shiftLeft 10052611695758 64) 2928058944184531041
def frontNat1347 : ℕ := Nat.lor (Nat.shiftLeft 10331782472330 64) 5234183427335002209
def frontNat1348 : ℕ := Nat.lor (Nat.shiftLeft 10331783521166 64) 5234183428408485985
def frontNat1349 : ℕ := Nat.lor (Nat.shiftLeft 10052543521930 64) 4063243127245650016
def frontNat1350 : ℕ := Nat.lor (Nat.shiftLeft 10052611695762 64) 4080976051835910241
def frontNat1351 : ℕ := Nat.lor (Nat.shiftLeft 9773438804882 64) 4080690178812688417
def frontNat1352 : ℕ := Nat.lor (Nat.shiftLeft 10048314614418 64) 5233893158413015073
def frontNat1353 : ℕ := Nat.lor (Nat.shiftLeft 9773436723858 64) 4080698974905702497
def frontNat1354 : ℕ := Nat.lor (Nat.shiftLeft 10052610646930 64) 2928058945258793057
def frontNat1355 : ℕ := Nat.lor (Nat.shiftLeft 9773370647694 64) 2910040148702804064
def frontNat1356 : ℕ := Nat.lor (Nat.shiftLeft 10052542473102 64) 4063243128319912032
def frontNat1357 : ℕ := Nat.lor (Nat.shiftLeft 10331784569998 64) 5234183428408752225
def frontNat1358 : ℕ := Nat.lor (Nat.shiftLeft 10331784569994 64) 5234183427334748257
def frontNat1359 : ℕ := Nat.lor (Nat.shiftLeft 10052611679114 64) 5251911952821270561
def frontNat1360 : ℕ := Nat.lor (Nat.shiftLeft 10052678787982 64) 5233897624104744993
def frontNat1361 : ℕ := Nat.lor (Nat.shiftLeft 9494400148362 64) 4116442034192660513
def frontNat1362 : ℕ := Nat.lor (Nat.shiftLeft 9773573022606 64) 2963802005619226657
def frontNat1363 : ℕ := Nat.lor (Nat.shiftLeft 10052743799178 64) 5269926488769697825
def frontNat1364 : ℕ := Nat.lor (Nat.shiftLeft 10052744848014 64) 5269926489843181601
def frontNat1365 : ℕ := Nat.lor (Nat.shiftLeft 9773504848778 64) 4098986188680345632
def frontNat1366 : ℕ := Nat.lor (Nat.shiftLeft 9494265930642 64) 4098427500391970849
def frontNat1367 : ℕ := Nat.lor (Nat.shiftLeft 9773505913746 64) 2927773140955052065
def frontNat1368 : ℕ := Nat.lor (Nat.shiftLeft 10052609581458 64) 5251911954969008161
def frontNat1369 : ℕ := Nat.lor (Nat.shiftLeft 10052677739154 64) 5233897625179007009
def frontNat1370 : ℕ := Nat.lor (Nat.shiftLeft 9773437739918 64) 4080971722525653024
def frontNat1371 : ℕ := Nat.lor (Nat.shiftLeft 9494398050706 64) 4116442036340398113
def frontNat1372 : ℕ := Nat.lor (Nat.shiftLeft 9773571973778 64) 2963802006693488673
def frontNat1373 : ℕ := Nat.lor (Nat.shiftLeft 9494331974542 64) 2945783210137499680
def frontNat1374 : ℕ := Nat.lor (Nat.shiftLeft 9773503799950 64) 4098986189754607648
def frontNat1375 : ℕ := Nat.lor (Nat.shiftLeft 10052745896846 64) 5269926489843447841
def frontNat1376 : ℕ := Nat.lor (Nat.shiftLeft 10052745896842 64) 5269926488769443873
def frontNat1377 : ℕ := Nat.lor (Nat.shiftLeft 10052678787986 64) 5251912023688493089
def frontNat1378 : ℕ := Nat.lor (Nat.shiftLeft 10052611679122 64) 5233897556459534369
def frontNat1379 : ℕ := Nat.lor (Nat.shiftLeft 9773573039242 64) 1810884897968633953
def frontNat1380 : ℕ := Nat.lor (Nat.shiftLeft 1023 64) 13835058059576606840
def frontNat1381 : ℕ := Nat.lor (Nat.shiftLeft frontNat1380 64) 283726787741787701
def frontNat1382 : ℕ := Nat.lor (Nat.shiftLeft frontNat1381 64) 5642538759112818832
def frontNat1383 : ℕ := Nat.lor (Nat.shiftLeft 17448324309 64) 659495873953267804
def frontNat1384 : ℕ := Nat.lor (Nat.shiftLeft frontNat1383 64) 5049104776732118020
def frontNat1385 : ℕ := Nat.lor (Nat.shiftLeft frontNat1384 64) 5340797571274058124
def frontNat1386 : ℕ := Nat.lor (Nat.shiftLeft 810 64) 13835058056056537120
def frontNat1387 : ℕ := Nat.lor (Nat.shiftLeft frontNat1386 64) 135107991304413745
def frontNat1388 : ℕ := Nat.lor (Nat.shiftLeft frontNat1387 64) 306244787550289936
def frontW96 : W := ⟨47851476196393130, frontNat1382, frontNat1385, frontNat1388, frontNat1136, frontNat1137, 0, frontNat1137⟩
def frontNat1389 : ℕ := Nat.lor (Nat.shiftLeft 9494400165006 64) 2963524928689027169
def frontNat1390 : ℕ := Nat.lor (Nat.shiftLeft 19294322687 64) 17888237246776049791
def frontNat1391 : ℕ := Nat.lor (Nat.shiftLeft frontNat1390 64) 18446744072098741879
def frontNat1392 : ℕ := Nat.lor (Nat.shiftLeft frontNat1391 64) 14987556504225131005
def frontNat1393 : ℕ := Nat.lor (Nat.shiftLeft 23600492031 64) 17129398641052609919
def frontNat1394 : ℕ := Nat.lor (Nat.shiftLeft frontNat1393 64) 9214338380047777535
def frontNat1395 : ℕ := Nat.lor (Nat.shiftLeft frontNat1394 64) 14987547709114629021
def frontNat1396 : ℕ := Nat.lor (Nat.shiftLeft 332288 64) 1155174064629743616
def frontNat1397 : ℕ := Nat.lor (Nat.shiftLeft frontNat1396 64) 9232405693124837376
def frontNat1398 : ℕ := Nat.lor (Nat.shiftLeft frontNat1397 64) 8796227240032
def frontW97 : W := ⟨12321755120571230975, frontNat1392, frontNat1395, frontNat1398, frontNat1122, 0, frontNat1123, frontNat1123⟩
def frontNat1399 : ℕ := Nat.lor (Nat.shiftLeft 9773438821522 64) 1792870364167944289
def frontNat1400 : ℕ := Nat.lor (Nat.shiftLeft 1023 64) 13835058059576606847
def frontNat1401 : ℕ := Nat.lor (Nat.shiftLeft frontNat1400 64) 14123286260824712759
def frontNat1402 : ℕ := Nat.lor (Nat.shiftLeft frontNat1401 64) 5678567556133879953
def frontNat1403 : ℕ := Nat.lor (Nat.shiftLeft 4831874409 64) 14520732219244429383
def frontNat1404 : ℕ := Nat.lor (Nat.shiftLeft frontNat1403 64) 1409274872329440778
def frontNat1405 : ℕ := Nat.lor (Nat.shiftLeft frontNat1404 64) 4960153152569147521
def frontNat1406 : ℕ := Nat.lor (Nat.shiftLeft 662 64) 290979896
def frontNat1407 : ℕ := Nat.lor (Nat.shiftLeft frontNat1406 64) 13866932897397088309
def frontNat1408 : ℕ := Nat.lor (Nat.shiftLeft frontNat1407 64) 722918003225657360
def frontW98 : W := ⟨57421771435671756, frontNat1402, frontNat1405, frontNat1408, frontNat1272, frontNat1273, 0, frontNat1273⟩
def frontNat1409 : ℕ := Nat.lor (Nat.shiftLeft 9494333056146 64) 2927496064024852577
def frontNat1410 : ℕ := Nat.lor (Nat.shiftLeft 32212779007 64) 18428747267386110079
def frontNat1411 : ℕ := Nat.lor (Nat.shiftLeft frontNat1410 64) 18446744072602054271
def frontNat1412 : ℕ := Nat.lor (Nat.shiftLeft frontNat1411 64) 16068411636166109693
def frontNat1413 : ℕ := Nat.lor (Nat.shiftLeft 33170980863 64) 18439728880286619775
def frontNat1414 : ℕ := Nat.lor (Nat.shiftLeft frontNat1413 64) 18446735069847416383
def frontNat1415 : ℕ := Nat.lor (Nat.shiftLeft frontNat1414 64) 6844999999462255005
def frontNat1416 : ℕ := Nat.lor (Nat.shiftLeft 196608 64) 13503377252352
def frontNat1417 : ℕ := Nat.lor (Nat.shiftLeft frontNat1416 64) 9002788323392
def frontNat1418 : ℕ := Nat.lor (Nat.shiftLeft frontNat1417 64) 9223411636721680480
def frontW99 : W := ⟨14771750701826559231, frontNat1412, frontNat1415, frontNat1418, frontNat1258, 0, frontNat1259, frontNat1259⟩
def frontNat1419 : ℕ := Nat.lor (Nat.shiftLeft 9494400148370 64) 1810594629046646817
def frontNat1420 : ℕ := Nat.lor (Nat.shiftLeft 992 64) 4160749695
def frontNat1421 : ℕ := Nat.lor (Nat.shiftLeft frontNat1420 64) 18158513717368587782
def frontNat1422 : ℕ := Nat.lor (Nat.shiftLeft frontNat1421 64) 5649769044562935816
def frontNat1423 : ℕ := Nat.lor (Nat.shiftLeft 5236623856 64) 9918633924052011095
def frontNat1424 : ℕ := Nat.lor (Nat.shiftLeft frontNat1423 64) 9010301001182350862
def frontNat1425 : ℕ := Nat.lor (Nat.shiftLeft frontNat1424 64) 5654272712961163657
def frontNat1426 : ℕ := Nat.lor (Nat.shiftLeft 512 64) 1207959592
def frontNat1427 : ℕ := Nat.lor (Nat.shiftLeft frontNat1426 64) 9223372036854775808
def frontNat1428 : ℕ := Nat.lor (Nat.shiftLeft frontNat1427 64) 0
def frontNat1429 : ℕ := Nat.lor (Nat.shiftLeft 5236623888 64) 9918633922307180584
def frontNat1430 : ℕ := Nat.lor (Nat.shiftLeft frontNat1429 64) 9298531357523314696
def frontNat1431 : ℕ := Nat.lor (Nat.shiftLeft frontNat1430 64) 4503668398227841
def frontNat1432 : ℕ := Nat.lor (Nat.shiftLeft 4294967296 64) 1152925902670135296
def frontNat1433 : ℕ := Nat.lor (Nat.shiftLeft 274877906944 64) 281474976710656
def frontNat1434 : ℕ := Nat.lor (Nat.shiftLeft 279172874240 64) 1153207377646845952
def frontW100 : W := ⟨67555025218437360, frontNat1422, frontNat1425, frontNat1428, frontNat1431, frontNat1432, frontNat1433, frontNat1434⟩
def frontNat1435 : ℕ := Nat.lor (Nat.shiftLeft 9773573022610 64) 2963806404740003873
def frontNat1436 : ℕ := Nat.lor (Nat.shiftLeft 34359215103 64) 18446742978492891135
def frontNat1437 : ℕ := Nat.lor (Nat.shiftLeft frontNat1436 64) 18446744073709551551
def frontNat1438 : ℕ := Nat.lor (Nat.shiftLeft frontNat1437 64) 18446743936136380415
def frontNat1439 : ℕ := Nat.lor (Nat.shiftLeft 22518746621 64) 14530825736277946207
def frontNat1440 : ℕ := Nat.lor (Nat.shiftLeft frontNat1439 64) 9196323844634087310
def frontNat1441 : ℕ := Nat.lor (Nat.shiftLeft frontNat1440 64) 17293821604748328847
def frontNat1442 : ℕ := Nat.lor (Nat.shiftLeft 11840520706 64) 3915917259394814112
def frontNat1443 : ℕ := Nat.lor (Nat.shiftLeft frontNat1442 64) 9250420229075464241
def frontNat1444 : ℕ := Nat.lor (Nat.shiftLeft frontNat1443 64) 1152922331388051568
def frontNat1445 : ℕ := Nat.lor (Nat.shiftLeft 11840572930 64) 3915917276574683296
def frontNat1446 : ℕ := Nat.lor (Nat.shiftLeft frontNat1445 64) 9250420229075464241
def frontNat1447 : ℕ := Nat.lor (Nat.shiftLeft frontNat1446 64) 1152922331388051568
def frontNat1448 : ℕ := Nat.lor (Nat.shiftLeft 279172890880 64) 281474976710720
def frontW101 : W := ⟨17365863670214553855, frontNat1438, frontNat1441, frontNat1444, frontNat1447, 0, frontNat1448, frontNat1448⟩
def frontNat1449 : ℕ := Nat.lor (Nat.shiftLeft 9773570941586 64) 1810884900116371553
def frontNat1450 : ℕ := Nat.lor (Nat.shiftLeft 1023 64) 13835058059576606720
def frontNat1451 : ℕ := Nat.lor (Nat.shiftLeft frontNat1450 64) 2357985796
def frontNat1452 : ℕ := Nat.lor (Nat.shiftLeft frontNat1451 64) 5063735943425425408
def frontNat1453 : ℕ := Nat.lor (Nat.shiftLeft 5236638108 64) 13844066372292706305
def frontNat1454 : ℕ := Nat.lor (Nat.shiftLeft frontNat1453 64) 1840952178174198286
def frontNat1455 : ℕ := Nat.lor (Nat.shiftLeft frontNat1454 64) 486388772697538561
def frontNat1456 : ℕ := Nat.lor (Nat.shiftLeft 611 64) 3230138368
def frontNat1457 : ℕ := Nat.lor (Nat.shiftLeft frontNat1456 64) 134217728
def frontNat1458 : ℕ := Nat.lor (Nat.shiftLeft frontNat1457 64) 4613375967799279616
def frontNat1459 : ℕ := Nat.lor (Nat.shiftLeft 5236638307 64) 9008319176376321
def frontNat1460 : ℕ := Nat.lor (Nat.shiftLeft frontNat1459 64) 1840952176084647946
def frontNat1461 : ℕ := Nat.lor (Nat.shiftLeft frontNat1460 64) 4649404764870672385
def frontNat1462 : ℕ := Nat.lor (Nat.shiftLeft 1048832 64) 1152921504623628288
def frontW102 : W := ⟨71776119077928960, frontNat1452, frontNat1455, frontNat1458, frontNat1461, frontNat1462, 0, frontNat1462⟩
def frontNat1463 : ℕ := Nat.lor (Nat.shiftLeft 9494399116178 64) 2963524929763289185
def frontNat1464 : ℕ := Nat.lor (Nat.shiftLeft 34359738367 64) 13835075647467683967
def frontNat1465 : ℕ := Nat.lor (Nat.shiftLeft frontNat1464 64) 18446744068305172095
def frontNat1466 : ℕ := Nat.lor (Nat.shiftLeft frontNat1465 64) 6840927423675967997
def frontNat1467 : ℕ := Nat.lor (Nat.shiftLeft 34326171645 64) 14530758494269886047
def frontNat1468 : ℕ := Nat.lor (Nat.shiftLeft frontNat1467 64) 9196323843560415054
def frontNat1469 : ℕ := Nat.lor (Nat.shiftLeft frontNat1468 64) 9151273895095954831
def frontNat1470 : ℕ := Nat.lor (Nat.shiftLeft 33566722 64) 150324379680
def frontNat1471 : ℕ := Nat.lor (Nat.shiftLeft frontNat1470 64) 9250420229073281073
def frontNat1472 : ℕ := Nat.lor (Nat.shiftLeft frontNat1471 64) 137438953584
def frontNat1473 : ℕ := Nat.lor (Nat.shiftLeft 33566722 64) 695683147450961440
def frontNat1474 : ℕ := Nat.lor (Nat.shiftLeft frontNat1473 64) 9250420233401805105
def frontNat1475 : ℕ := Nat.lor (Nat.shiftLeft frontNat1474 64) 2310346746297894002
def frontW103 : W := ⟨18446463698244403455, frontNat1466, frontNat1469, frontNat1472, frontNat1475, 0, frontNat69, frontNat69⟩
def frontNat1476 : ℕ := Nat.lor (Nat.shiftLeft 9494331991182 64) 1792584628600453216
def frontNat1477 : ℕ := Nat.lor (Nat.shiftLeft 34359738367 64) 18446726485817950335
def frontNat1478 : ℕ := Nat.lor (Nat.shiftLeft frontNat1477 64) 18446744067803971191
def frontNat1479 : ℕ := Nat.lor (Nat.shiftLeft frontNat1478 64) 5764606677588322813
def frontNat1480 : ℕ := Nat.lor (Nat.shiftLeft 32110018559 64) 18428503059839993951
def frontNat1481 : ℕ := Nat.lor (Nat.shiftLeft frontNat1480 64) 9196323843025665614
def frontNat1482 : ℕ := Nat.lor (Nat.shiftLeft frontNat1481 64) 5692078492573706653
def frontNat1483 : ℕ := Nat.lor (Nat.shiftLeft 2249719808 64) 18225504742539296
def frontNat1484 : ℕ := Nat.lor (Nat.shiftLeft frontNat1483 64) 9250420229073272881
def frontNat1485 : ℕ := Nat.lor (Nat.shiftLeft frontNat1484 64) 72528185014616160
def frontNat1486 : ℕ := Nat.lor (Nat.shiftLeft 2249719808 64) 18227583507122208
def frontNat1487 : ℕ := Nat.lor (Nat.shiftLeft frontNat1486 64) 9250420233368240185
def frontNat1488 : ℕ := Nat.lor (Nat.shiftLeft frontNat1487 64) 72528185014616160
def frontNat1489 : ℕ := Nat.lor (Nat.shiftLeft 279172874240 64) 1153202979583557632
def frontW104 : W := ⟨18446744069431296255, frontNat1479, frontNat1482, frontNat1485, frontNat1488, 1152921504606846976, frontNat69, frontNat1489⟩
def frontNat1490 : ℕ := Nat.lor (Nat.shiftLeft 10052611695754 64) 4098994846244157537
def frontNat1491 : ℕ := Nat.lor (Nat.shiftLeft 10052678804622 64) 4080980517527631969
def frontNat1492 : ℕ := Nat.lor (Nat.shiftLeft 9769278055306 64) 4116719111122860065
def frontNat1493 : ℕ := Nat.lor (Nat.shiftLeft 10052743815818 64) 4117009382192584801
def frontNat1494 : ℕ := Nat.lor (Nat.shiftLeft 10052744864654 64) 4117009383266068577
def frontNat1495 : ℕ := Nat.lor (Nat.shiftLeft 9773504865418 64) 2946069082103232608
def frontNat1496 : ℕ := Nat.lor (Nat.shiftLeft 9769143837586 64) 4098704577322170401
def frontNat1497 : ℕ := Nat.lor (Nat.shiftLeft 10052609598098 64) 4098994848391895137
def frontNat1498 : ℕ := Nat.lor (Nat.shiftLeft 10052677755794 64) 4080980518601893985
def frontNat1499 : ℕ := Nat.lor (Nat.shiftLeft 9773437756558 64) 2928054615948540000
def frontNat1500 : ℕ := Nat.lor (Nat.shiftLeft 9769275957906 64) 4116719113270597665
def frontNat1501 : ℕ := Nat.lor (Nat.shiftLeft 9773503816590 64) 2946069083177494624
def frontNat1502 : ℕ := Nat.lor (Nat.shiftLeft 9494400165010 64) 1810603425139669089
def frontNat1503 : ℕ := Nat.lor (Nat.shiftLeft 10052745913486 64) 4117009383266334817
def frontNat1504 : ℕ := Nat.lor (Nat.shiftLeft 10052745913482 64) 4117009382192330849
def frontNat1505 : ℕ := Nat.lor (Nat.shiftLeft 10052678804626 64) 4098994917111380065
def frontNat1506 : ℕ := Nat.lor (Nat.shiftLeft 10052611695762 64) 4080980449882421345
def frontNat1507 : ℕ := Nat.lor (Nat.shiftLeft 9773573022610 64) 4116723511317116961
def frontNat1508 : ℕ := Nat.lor (Nat.shiftLeft 9494400148370 64) 1810603425139669025
def frontNat1509 : ℕ := Nat.lor (Nat.shiftLeft 9494400165002 64) 2963524927615547489
def frontNat1510 : ℕ := Nat.lor (Nat.shiftLeft 9773573039246 64) 1810884899042113633
def frontNat1511 : ℕ := Nat.lor (Nat.shiftLeft 9494265947282 64) 2945510393814857825
def frontNat1512 : ℕ := Nat.lor (Nat.shiftLeft 9773505930386 64) 1774856034377939041
def frontNat1513 : ℕ := Nat.lor (Nat.shiftLeft 9773573039250 64) 2963802006693492833
def frontNat1514 : ℕ := Nat.lor (Nat.shiftLeft 9494400165010 64) 1810599027093157985
def frontNat1515 : ℕ := Nat.lor (Nat.shiftLeft 9494400148370 64) 2963516133670271009
def frontNat1516 : ℕ := Nat.lor (Nat.shiftLeft 9494398067346 64) 2963524929763285089
def frontNat1517 : ℕ := Nat.lor (Nat.shiftLeft 9773571990418 64) 1810884900116375649
def frontNat1518 : ℕ := Nat.lor (Nat.shiftLeft 9494331991182 64) 1792866103560386656
def frontNat1519 : ℕ := Nat.lor (Nat.shiftLeft 9773438821514 64) 2945791866643822689
def frontNat1520 : ℕ := Nat.lor (Nat.shiftLeft 9773505930382 64) 2927777537927297121
def frontNat1521 : ℕ := Nat.lor (Nat.shiftLeft 9490105181066 64) 2963516131522525217
def frontNat1522 : ℕ := Nat.lor (Nat.shiftLeft 9773570941578 64) 2963806402592249953
def frontNat1523 : ℕ := Nat.lor (Nat.shiftLeft 9773571990414 64) 2963806403665733729
def frontNat1524 : ℕ := Nat.lor (Nat.shiftLeft 9494331991178 64) 1792866102502897760
def frontNat1525 : ℕ := Nat.lor (Nat.shiftLeft 9489970963346 64) 2945501597721835553
def frontNat1526 : ℕ := Nat.lor (Nat.shiftLeft 9773436723858 64) 2945791868791560289
def frontNat1527 : ℕ := Nat.lor (Nat.shiftLeft 9773504881554 64) 2927777539001559137
def frontNat1528 : ℕ := Nat.lor (Nat.shiftLeft 9494264882318 64) 1774851636348205152
def frontNat1529 : ℕ := Nat.lor (Nat.shiftLeft 9490103083666 64) 2963516133670262817
def frontNat1530 : ℕ := Nat.lor (Nat.shiftLeft 9494330942350 64) 1792866103577159776
def frontNat1531 : ℕ := Nat.lor (Nat.shiftLeft 9773573039246 64) 2963806403665999969
def frontNat1532 : ℕ := Nat.lor (Nat.shiftLeft 9773573039242 64) 2963806402591996001
def frontNat1533 : ℕ := Nat.lor (Nat.shiftLeft 9773505930386 64) 2945791937511045217
def frontNat1534 : ℕ := Nat.lor (Nat.shiftLeft 9773438821522 64) 2927777470282086497
def frontNat1535 : ℕ := Nat.lor (Nat.shiftLeft 9494400148370 64) 2963520531716782113
def frontNat1536 : ℕ := Nat.lor (Nat.shiftLeft 4053169295889760376 64) 283726789714439217
def frontNat1537 : ℕ := Nat.lor (Nat.shiftLeft frontNat1536 64) 9878775630790328464
def frontNat1538 : ℕ := Nat.lor (Nat.shiftLeft 17213434947 64) 3249136036735852924
def frontNat1539 : ℕ := Nat.lor (Nat.shiftLeft frontNat1538 64) 5067119313747504305
def frontNat1540 : ℕ := Nat.lor (Nat.shiftLeft frontNat1539 64) 14492151737161300892
def frontNat1541 : ℕ := Nat.lor (Nat.shiftLeft 1164321241163628544 64) 117093590580068352
def frontNat1542 : ℕ := Nat.lor (Nat.shiftLeft frontNat1541 64) 16777216
def frontW105 : W := ⟨187647121205930, frontNat1537, frontNat1540, frontNat1542, frontNat1164, frontNat26, 0, frontNat26⟩
def frontNat1543 : ℕ := Nat.lor (Nat.shiftLeft 10331915641230 64) 5270212362866395233
def frontNat1544 : ℕ := Nat.lor (Nat.shiftLeft 19294322687 64) 18446736377128157183
def frontNat1545 : ℕ := Nat.lor (Nat.shiftLeft frontNat1544 64) 18446744073172484087
def frontNat1546 : ℕ := Nat.lor (Nat.shiftLeft frontNat1545 64) 17293400339155779583
def frontNat1547 : ℕ := Nat.lor (Nat.shiftLeft 18632310007 64) 4611677685416984062
def frontNat1548 : ℕ := Nat.lor (Nat.shiftLeft frontNat1547 64) 16605791895007329525
def frontNat1549 : ℕ := Nat.lor (Nat.shiftLeft frontNat1548 64) 14645274949143444476
def frontNat1550 : ℕ := Nat.lor (Nat.shiftLeft 671449864 64) 13835058691711173121
def frontNat1551 : ℕ := Nat.lor (Nat.shiftLeft frontNat1550 64) 1840952178165154562
def frontNat1552 : ℕ := Nat.lor (Nat.shiftLeft frontNat1551 64) 2648125390012335107
def frontW106 : W := ⟨12297923206033637375, frontNat1546, frontNat1549, frontNat1552, frontNat1150, 0, frontNat1151, frontNat1151⟩
def frontNat1553 : ℕ := Nat.lor (Nat.shiftLeft 4593671619918426239 64) 14123286262763809843
def frontNat1554 : ℕ := Nat.lor (Nat.shiftLeft frontNat1553 64) 9842746833756684433
def frontNat1555 : ℕ := Nat.lor (Nat.shiftLeft 15459 64) 4594797673379188838
def frontNat1556 : ℕ := Nat.lor (Nat.shiftLeft frontNat1555 64) 9395230132541647921
def frontNat1557 : ℕ := Nat.lor (Nat.shiftLeft frontNat1556 64) 4617879707550679184
def frontNat1558 : ℕ := Nat.lor (Nat.shiftLeft 73753 64) 4728056130356379650
def frontNat1559 : ℕ := Nat.lor (Nat.shiftLeft frontNat1558 64) 9838243231444238337
def frontW107 : W := ⟨225176545447116, frontNat1554, frontNat1557, frontNat1559, frontNat1300, frontNat40, 0, frontNat40⟩
def frontNat1560 : ℕ := Nat.lor (Nat.shiftLeft 10331848532370 64) 5234183498202220641
def frontNat1561 : ℕ := Nat.lor (Nat.shiftLeft 32212779007 64) fullCellMask
def frontNat1562 : ℕ := Nat.lor (Nat.shiftLeft frontNat1561 64) 18446744073709350911
def frontNat1563 : ℕ := Nat.lor (Nat.shiftLeft frontNat1562 64) 18446313065151463423
def frontNat1564 : ℕ := Nat.lor (Nat.shiftLeft 32799768427 64) 18437582633298819583
def frontNat1565 : ℕ := Nat.lor (Nat.shiftLeft frontNat1564 64) 17870247861610147515
def frontNat1566 : ℕ := Nat.lor (Nat.shiftLeft frontNat1565 64) 15996354850396781565
def frontNat1567 : ℕ := Nat.lor (Nat.shiftLeft 213140 64) 9161440410732032
def frontNat1568 : ℕ := Nat.lor (Nat.shiftLeft frontNat1567 64) 576496212099203396
def frontNat1569 : ℕ := Nat.lor (Nat.shiftLeft frontNat1568 64) 2449958214754681858
def frontW108 : W := ⟨14757451553104003071, frontNat1563, frontNat1566, frontNat1569, frontNat1286, 0, frontNat1287, frontNat1287⟩
def frontNat1570 : ℕ := Nat.lor (Nat.shiftLeft 10048448831890 64) 5269922092870932513
def frontNat1571 : ℕ := Nat.lor (Nat.shiftLeft 4611668426241867775 64) 18158513720415767938
def frontNat1572 : ℕ := Nat.lor (Nat.shiftLeft frontNat1571 64) 12193538601035552266
def frontNat1573 : ℕ := Nat.lor (Nat.shiftLeft 33556576 64) 686323956298508630
def frontNat1574 : ℕ := Nat.lor (Nat.shiftLeft frontNat1573 64) 7206609349002660992
def frontNat1575 : ℕ := Nat.lor (Nat.shiftLeft frontNat1574 64) 14499381951680222088
def frontNat1576 : ℕ := Nat.lor (Nat.shiftLeft 3925344472090842793 64) 10952754294035595522
def frontNat1577 : ℕ := Nat.lor (Nat.shiftLeft frontNat1576 64) 2305843836013822978
def frontNat1578 : ℕ := Nat.lor (Nat.shiftLeft 33556576 64) 3925344474238326441
def frontNat1579 : ℕ := Nat.lor (Nat.shiftLeft frontNat1578 64) 10953604216658084098
def frontNat1580 : ℕ := Nat.lor (Nat.shiftLeft frontNat1579 64) 6917531022672315778
def frontNat1581 : ℕ := Nat.lor (Nat.shiftLeft 256 64) 0
def frontNat1582 : ℕ := Nat.lor (Nat.shiftLeft 4294967552 64) 4398046511104
def frontW109 : W := ⟨264913582878960, frontNat1572, frontNat1575, frontNat1577, frontNat1580, frontNat54, frontNat1581, frontNat1582⟩
def frontNat1583 : ℕ := Nat.lor (Nat.shiftLeft 4611668426241867648 64) 5404379520
def frontNat1584 : ℕ := Nat.lor (Nat.shiftLeft frontNat1583 64) 11605816650033583618
def frontNat1585 : ℕ := Nat.lor (Nat.shiftLeft 33566722 64) 3915985579439665568
def frontNat1586 : ℕ := Nat.lor (Nat.shiftLeft frontNat1585 64) 9250420230149136561
def frontNat1587 : ℕ := Nat.lor (Nat.shiftLeft frontNat1586 64) 9295470178613596784
def frontNat1588 : ℕ := Nat.lor (Nat.shiftLeft 695682997126581760 64) 4328524032
def frontNat1589 : ℕ := Nat.lor (Nat.shiftLeft frontNat1588 64) 2310346608858940418
def frontW110 : W := ⟨280375465148160, frontNat1584, frontNat1587, frontNat1589, frontNat1475, frontNat69, 0, frontNat69⟩
def frontNat1590 : ℕ := Nat.lor (Nat.shiftLeft 10052742766994 64) 2964087879716702305
def frontNat1591 : ℕ := Nat.lor (Nat.shiftLeft 34359737344 64) 4611686014132944895
def frontNat1592 : ℕ := Nat.lor (Nat.shiftLeft frontNat1591 64) 18446744071351565819
def frontNat1593 : ℕ := Nat.lor (Nat.shiftLeft frontNat1592 64) 13383008130284126207
def frontNat1594 : ℕ := Nat.lor (Nat.shiftLeft 29123100259 64) 4602677701416845310
def frontNat1595 : ℕ := Nat.lor (Nat.shiftLeft frontNat1594 64) 16605791895535353329
def frontNat1596 : ℕ := Nat.lor (Nat.shiftLeft frontNat1595 64) 17960355301012013054
def frontNat1597 : ℕ := Nat.lor (Nat.shiftLeft 5236637696 64) 9008315946237953
def frontNat1598 : ℕ := Nat.lor (Nat.shiftLeft frontNat1597 64) 1840952175950430218
def frontNat1599 : ℕ := Nat.lor (Nat.shiftLeft frontNat1598 64) 36028797071392769
def frontW111 : W := ⟨18374967954631622655, frontNat1593, frontNat1596, frontNat1599, frontNat1461, 0, frontNat1462, frontNat1462⟩
def frontNat1600 : ℕ := Nat.lor (Nat.shiftLeft 10052675641742 64) 4099272062777821280
def frontNat1601 : ℕ := Nat.lor (Nat.shiftLeft 34359738367 64) 18446726481524031487
def frontNat1602 : ℕ := Nat.lor (Nat.shiftLeft frontNat1601 64) 18446744073164292083
def frontNat1603 : ℕ := Nat.lor (Nat.shiftLeft frontNat1602 64) 17275808140121604095
def frontNat1604 : ℕ := Nat.lor (Nat.shiftLeft 32143572991 64) 4611528667058665982
def frontNat1605 : ℕ := Nat.lor (Nat.shiftLeft frontNat1604 64) 16609169596934520561
def frontNat1606 : ℕ := Nat.lor (Nat.shiftLeft frontNat1605 64) 14933505325328710652
def frontNat1607 : ℕ := Nat.lor (Nat.shiftLeft 2216165376 64) 13835198792770520577
def frontNat1608 : ℕ := Nat.lor (Nat.shiftLeft frontNat1607 64) 1837574476229771522
def frontNat1609 : ℕ := Nat.lor (Nat.shiftLeft frontNat1608 64) 2342302814792893443
def frontNat1610 : ℕ := Nat.lor (Nat.shiftLeft 2216165376 64) 13835199771075675649
def frontNat1611 : ℕ := Nat.lor (Nat.shiftLeft frontNat1610 64) 1837574476229771522
def frontNat1612 : ℕ := Nat.lor (Nat.shiftLeft frontNat1611 64) 2342302814792893443
def frontW112 : W := ⟨18446744069414649855, frontNat1603, frontNat1606, frontNat1609, frontNat1612, 0, frontNat83, frontNat83⟩
def frontNat1613 : ℕ := Nat.lor (Nat.shiftLeft 10331850630030 64) 5234183497127962721
def frontNat1614 : ℕ := Nat.lor (Nat.shiftLeft 10048449880714 64) 5269922090723190817
def frontNat1615 : ℕ := Nat.lor (Nat.shiftLeft 9773571990410 64) 4116727907215878241
def frontNat1616 : ℕ := Nat.lor (Nat.shiftLeft 10052744864654 64) 2964087878642444385
def frontNat1617 : ℕ := Nat.lor (Nat.shiftLeft 10048315662994 64) 5251907556922501153
def frontNat1618 : ℕ := Nat.lor (Nat.shiftLeft 9773437772690 64) 4098713373415188577
def frontNat1619 : ℕ := Nat.lor (Nat.shiftLeft 10052677755794 64) 2928059013978269793
def frontNat1620 : ℕ := Nat.lor (Nat.shiftLeft 10052744864658 64) 4117004986293823585
def frontNat1621 : ℕ := Nat.lor (Nat.shiftLeft 9773571973778 64) 4116719113270601761
def frontNat1622 : ℕ := Nat.lor (Nat.shiftLeft 9773503816590 64) 2946069083160717408
def frontNat1623 : ℕ := Nat.lor (Nat.shiftLeft 10331915641234 64) 5270212363940661345
def frontNat1624 : ℕ := Nat.lor (Nat.shiftLeft 10331917738894 64) 5270212362866665569
def frontNat1625 : ℕ := Nat.lor (Nat.shiftLeft 10331917738890 64) 5270212361792661601
def frontNat1626 : ℕ := Nat.lor (Nat.shiftLeft 10331850630034 64) 5252197896711710817
def frontNat1627 : ℕ := Nat.lor (Nat.shiftLeft 10331783521170 64) 5234183429482752097
def frontNat1628 : ℕ := Nat.lor (Nat.shiftLeft 10052744848018 64) 5269926490917447713
def frontNat1629 : ℕ := Nat.lor (Nat.shiftLeft 10052744864658 64) 4117009384340334689
def frontNat1630 : ℕ := Nat.lor (Nat.shiftLeft 9773571990418 64) 2963806404739999841
def frontNat1631 : ℕ := Nat.lor (Nat.shiftLeft 10331915641226 64) 5270212361792915553
def frontNat1632 : ℕ := Nat.lor (Nat.shiftLeft 10331781423506 64) 5252197827992225889
def frontNat1633 : ℕ := Nat.lor (Nat.shiftLeft 10048447783058 64) 5269922092870928417
def frontNat1634 : ℕ := Nat.lor (Nat.shiftLeft 9773569892754 64) 4116727909363615841
def frontNat1635 : ℕ := Nat.lor (Nat.shiftLeft 10331916690062 64) 5270212362866399329
def frontNat1636 : ℕ := Nat.lor (Nat.shiftLeft 10331849581202 64) 5234183498202224737
def frontNat1637 : ℕ := Nat.lor (Nat.shiftLeft 10048447783314 64) 5269922092870928417
def frontNat1638 : ℕ := Nat.lor (Nat.shiftLeft 10052743815826 64) 2964087879716706401
def frontNat1639 : ℕ := Nat.lor (Nat.shiftLeft 10052675641998 64) 4099272062777825376
def frontNat1640 : ℕ := Nat.lor (Nat.shiftLeft 10052674593166 64) 4099272062777821280
def frontNat1641 : ℕ := Nat.lor (Nat.shiftLeft 10331782472330 64) 5252197825844484193
def frontNat1642 : ℕ := Nat.lor (Nat.shiftLeft 10048448831882 64) 5269922090723186721
def frontNat1643 : ℕ := Nat.lor (Nat.shiftLeft 9773570941578 64) 4116727907215874145
def frontNat1644 : ℕ := Nat.lor (Nat.shiftLeft 10048314614162 64) 5251907556922497057
def frontNat1645 : ℕ := Nat.lor (Nat.shiftLeft 9773436723858 64) 4098713373415184481
def frontNat1646 : ℕ := Nat.lor (Nat.shiftLeft 10052676706962 64) 2928059013978265697
def frontNat1647 : ℕ := Nat.lor (Nat.shiftLeft 10052608533134 64) 4081257595548866656
def frontNat1648 : ℕ := Nat.lor (Nat.shiftLeft 10052743815826 64) 4117004986293819489
def frontNat1649 : ℕ := Nat.lor (Nat.shiftLeft 9773570924946 64) 4116719113270597665
def frontNat1650 : ℕ := Nat.lor (Nat.shiftLeft 9773502767758 64) 2946069083160713312
def frontNat1651 : ℕ := Nat.lor (Nat.shiftLeft 10331916690062 64) 5270212362866661473
def frontNat1652 : ℕ := Nat.lor (Nat.shiftLeft 10331916690058 64) 5270212361792657505
def frontNat1653 : ℕ := Nat.lor (Nat.shiftLeft 10331849581202 64) 5252197896711706721
def frontNat1654 : ℕ := Nat.lor (Nat.shiftLeft 10331782472338 64) 5234183429482748001
def frontNat1655 : ℕ := Nat.lor (Nat.shiftLeft 10052743799186 64) 5269926490917443617
def frontNat1656 : ℕ := Nat.lor (Nat.shiftLeft 10052743815826 64) 4117009384340330593
def frontNat1657 : ℕ := Nat.lor (Nat.shiftLeft 9773570941586 64) 2963806404739995745
def frontNat1658 : ℕ := Nat.lor (Nat.shiftLeft 9769209881478 64) 4098981789560354848
def frontNat1659 : ℕ := Nat.lor (Nat.shiftLeft 9494331991174 64) 2945787606053042272
def frontNat1660 : ℕ := Nat.lor (Nat.shiftLeft 9773504865418 64) 1793147577479608416
def frontNat1661 : ℕ := Nat.lor (Nat.shiftLeft 9769075663758 64) 4080967255759665184
def frontNat1662 : ℕ := Nat.lor (Nat.shiftLeft 9494197773454 64) 2927773072252352608
def frontNat1663 : ℕ := Nat.lor (Nat.shiftLeft 9773504865422 64) 2946064685130987616
def frontNat1664 : ℕ := Nat.lor (Nat.shiftLeft 9494331974542 64) 2945778812107765792
def frontNat1665 : ℕ := Nat.lor (Nat.shiftLeft 9769207784078 64) 4098981791708092448
def frontNat1666 : ℕ := Nat.lor (Nat.shiftLeft 9494329893518 64) 2945787608200779872
def frontNat1667 : ℕ := Nat.lor (Nat.shiftLeft 10052677739658 64) 4099272061703829600
def frontNat1668 : ℕ := Nat.lor (Nat.shiftLeft 10052677739654 64) 4099272060629825632
def frontNat1669 : ℕ := Nat.lor (Nat.shiftLeft 9773504848782 64) 4098986189754611744
def frontNat1670 : ℕ := Nat.lor (Nat.shiftLeft 9773504865422 64) 2946069083177498720
def frontNat1671 : ℕ := Nat.lor (Nat.shiftLeft 9494331991182 64) 1792866103577163872
def fullCell_cert_k0_computed : List St := (fullCell_root).flatMap (kidsL fullCellMask fullCell_M fullCell_g 11)
def fullCell_cert_k0 : List St := [⟨9838263505978427528, frontNat0, [frontW0, frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨17216961135462248174, frontNat97, [frontW7, frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨11574427654092267680, frontNat110, [frontW8, frontW1, frontW3, frontW2, frontW4, frontW5, frontW6]⟩, ⟨12249977906276641280, frontNat124, [frontW9, frontW1, frontW4, frontW2, frontW3, frontW5, frontW6]⟩, ⟨18422818335611355050, frontNat138, [frontW10, frontW1, frontW4, frontW2, frontW3, frontW5, frontW6]⟩, ⟨12297641735351828480, frontNat151, [frontW11, frontW1, frontW5, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446650250148948650, frontNat165, [frontW12, frontW1, frontW5, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446744072277895850, frontNat178, [frontW13, frontW1, frontW6, frontW2, frontW3, frontW4, frontW5]⟩, ⟨13889313184910721216, frontNat193, [frontW14, frontW2, frontW3, frontW1, frontW4, frontW5, frontW6]⟩, ⟨14699973487531969536, frontNat207, [frontW15, frontW2, frontW4, frontW1, frontW3, frontW5, frontW6]⟩, ⟨18432388630850633676, frontNat221, [frontW16, frontW2, frontW4, frontW1, frontW3, frontW5, frontW6]⟩, ⟨14757170082422194176, frontNat233, [frontW17, frontW2, frontW5, frontW1, frontW3, frontW4, frontW6]⟩, ⟨18446687779573189836, frontNat247, [frontW18, frontW2, frontW5, frontW1, frontW3, frontW4, frontW6]⟩, ⟨18446744072850558156, frontNat260, [frontW19, frontW2, frontW6, frontW1, frontW3, frontW4, frontW5]⟩, ⟨17294086455919964160, frontNat275, [frontW20, frontW4, frontW1, frontW2, frontW5, frontW6]⟩, ⟨17294086455919964160, frontNat286, [frontW20, frontW3, frontW4, frontW1, frontW2, frontW5, frontW6]⟩, ⟨17361376567555522560, frontNat287, [frontW21, frontW3, frontW5, frontW1, frontW2, frontW4, frontW6]⟩, ⟨18374686483949813760, frontNat301, [frontW22, frontW4, frontW5, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446742978492890880, frontNat315, [frontW23, frontW4, frontW5, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446744073692839680, frontNat328, [frontW24, frontW4, frontW6, frontW1, frontW2, frontW3, frontW5]⟩, ⟨18446744073709486080, frontNat341, [frontW25, frontW5, frontW6, frontW1, frontW2, frontW3, frontW4]⟩, ⟨6148914691236517205, frontNat355, [frontW26, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨6148914691236517205, frontNat365, [frontW26, frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨3689348814741910323, frontNat366, [frontW27, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨3689348814741910323, frontNat376, [frontW27, frontW2, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨1085102592571150095, frontNat377, [frontW28, frontW1, frontW2, frontW4, frontW5, frontW6]⟩, ⟨71777214294589695, frontNat387, [frontW29, frontW1, frontW2, frontW3, frontW5, frontW6]⟩, ⟨71777214294589695, frontNat397, [frontW29, frontW4, frontW1, frontW2, frontW3, frontW5, frontW6]⟩, ⟨281470681808895, frontNat398, [frontW30, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨281470681808895, frontNat407, [frontW30, frontW5, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨4294967295, frontNat408, [frontW31, frontW1, frontW2, frontW3, frontW4, frontW5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCell_cert_k0_eq : fullCell_cert_k0_computed = fullCell_cert_k0 := by rfl
def fullCellBranch1_computed : List St := ((fullCell_cert_k0).take 1).flatMap (kidsL fullCellMask fullCell_M fullCell_g 10)
def fullCellBranch1 : List St := [⟨9259542123273814144, frontNat417, [frontW32, frontW3, frontW1, frontW2, frontW4, frontW5, frontW6]⟩, ⟨9799982325021313024, frontNat431, [frontW33, frontW4, frontW1, frontW2, frontW3, frontW5, frontW6]⟩, ⟨18413248040372076424, frontNat445, [frontW34, frontW4, frontW1, frontW2, frontW3, frontW5, frontW6]⟩, ⟨18413248040372076424, frontNat455, [frontW34, frontW0, frontW4, frontW1, frontW2, frontW3, frontW5, frontW6]⟩, ⟨9838113388281462784, frontNat456, [frontW35, frontW5, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446612720724707464, frontNat461, [frontW36, frontW5, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446612720724707464, frontNat474, [frontW36, frontW0, frontW5, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446744071705233544, frontNat475, [frontW37, frontW6, frontW1, frontW2, frontW3, frontW4, frontW5]⟩, ⟨18446744071705233544, frontNat486, [frontW37, frontW0, frontW6, frontW1, frontW2, frontW3, frontW4, frontW5]⟩, ⟨17216961135462248174, frontNat487, [frontW7, frontW1, frontW0, frontW3, frontW4, frontW5, frontW6]⟩, ⟨17216961135462248174, frontNat488, [frontW7, frontW2, frontW0, frontW3, frontW4, frontW5, frontW6]⟩, ⟨17216961135462248174, frontNat489, [frontW7, frontW1, frontW2, frontW0, frontW3, frontW4, frontW5, frontW6]⟩, ⟨18422818335611355050, frontNat490, [frontW10, frontW1, frontW4, frontW0, frontW2, frontW3, frontW5, frontW6]⟩, ⟨18446650250148948650, frontNat491, [frontW12, frontW5, frontW0, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446650250148948650, frontNat492, [frontW12, frontW1, frontW5, frontW0, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446744072277895850, frontNat493, [frontW13, frontW6, frontW0, frontW2, frontW3, frontW4, frontW5]⟩, ⟨18446744072277895850, frontNat494, [frontW13, frontW1, frontW6, frontW0, frontW2, frontW3, frontW4, frontW5]⟩, ⟨13889313184910721216, frontNat495, [frontW14, frontW3, frontW0, frontW1, frontW4, frontW5, frontW6]⟩, ⟨14699973487531969536, frontNat496, [frontW15, frontW4, frontW0, frontW1, frontW3, frontW5, frontW6]⟩, ⟨18432388630850633676, frontNat497, [frontW16, frontW2, frontW4, frontW0, frontW1, frontW3, frontW5, frontW6]⟩, ⟨14757170082422194176, frontNat498, [frontW17, frontW5, frontW0, frontW1, frontW3, frontW4, frontW6]⟩, ⟨18446687779573189836, frontNat499, [frontW18, frontW2, frontW5, frontW0, frontW1, frontW3, frontW4, frontW6]⟩, ⟨18446744072850558156, frontNat475, [frontW19, frontW6, frontW0, frontW1, frontW3, frontW4, frontW5]⟩, ⟨18446744072850558156, frontNat500, [frontW19, frontW2, frontW6, frontW0, frontW1, frontW3, frontW4, frontW5]⟩, ⟨17294086455919964160, frontNat501, [frontW20, frontW4, frontW0, frontW1, frontW2, frontW5, frontW6]⟩, ⟨17294086455919964160, frontNat502, [frontW20, frontW3, frontW4, frontW0, frontW1, frontW2, frontW5, frontW6]⟩, ⟨17361376567555522560, frontNat503, [frontW21, frontW3, frontW5, frontW0, frontW1, frontW2, frontW4, frontW6]⟩, ⟨18374686483949813760, frontNat504, [frontW22, frontW4, frontW5, frontW0, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446742978492890880, frontNat505, [frontW23, frontW4, frontW5, frontW0, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446744073692839680, frontNat506, [frontW24, frontW4, frontW6, frontW0, frontW1, frontW2, frontW3, frontW5]⟩, ⟨18446744073709486080, frontNat507, [frontW25, frontW5, frontW6, frontW0, frontW1, frontW2, frontW3, frontW4]⟩, ⟨8608480567731124087, frontNat508, [frontW38, frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch1_eq : fullCellBranch1_computed = fullCellBranch1 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch2 : ((fullCellBranch1).take 20).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch3 : (((fullCellBranch1).drop 20).take 10).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch4 : ((fullCellBranch1).drop 30).all (fullCell_f 10) = true := by decide +kernel
lemma fullCellBranch5 : (fullCellBranch1).all (fullCell_f 10) = true :=
  all_first fullCellBranch1 (fullCell_f 10) 20 fullCellBranch2 (all_next fullCellBranch1 (fullCell_f 10) 20 10 fullCellBranch3 (fullCellBranch4))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch6 : ((fullCell_cert_k0).take 1).all (fullCell_f 11) = true :=
  expand_refute fullCellMask 17908827804393853149 537916269315698466 fullCell_M fullCell_g 8 ((fullCell_cert_k0).take 1) (by decide +kernel) (frontAll fullCellBranch1_eq fullCellBranch5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch7 : (((fullCell_cert_k0).drop 1).take 1).all (fullCell_f 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch8 : (((fullCell_cert_k0).drop 2).take 2).all (fullCell_f 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch9 : (((fullCell_cert_k0).drop 4).take 1).all (fullCell_f 11) = true := by decide +kernel
def fullCellBranch10_computed : List St := (((fullCell_cert_k0).drop 5).take 1).flatMap (kidsL fullCellMask fullCell_M fullCell_g 10)
def fullCellBranch10 : List St := [⟨9838113388281462784, frontNat517, [frontW35, frontW2, frontW1, frontW5, frontW3, frontW4, frontW6]⟩, ⟨17216923606038006988, frontNat518, [frontW39, frontW2, frontW1, frontW5, frontW3, frontW4, frontW6]⟩, ⟨17216923606038006988, frontNat531, [frontW39, frontW11, frontW2, frontW1, frontW5, frontW3, frontW4, frontW6]⟩, ⟨11574251045037015040, frontNat532, [frontW40, frontW3, frontW1, frontW5, frontW2, frontW4, frontW6]⟩, ⟨12249790989299875840, frontNat546, [frontW41, frontW4, frontW1, frontW5, frontW2, frontW3, frontW6]⟩, ⟨18422817605466914560, frontNat560, [frontW42, frontW4, frontW1, frontW5, frontW2, frontW3, frontW6]⟩, ⟨18422817605466914560, frontNat570, [frontW42, frontW11, frontW4, frontW1, frontW5, frontW2, frontW3, frontW6]⟩, ⟨18446744072277852160, frontNat571, [frontW43, frontW6, frontW1, frontW5, frontW2, frontW3, frontW4]⟩, ⟨18446744072277852160, frontNat585, [frontW43, frontW11, frontW6, frontW1, frontW5, frontW2, frontW3, frontW4]⟩, ⟨18446650250148948650, frontNat586, [frontW12, frontW1, frontW11, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446650250148948650, frontNat587, [frontW12, frontW5, frontW11, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446650250148948650, frontNat588, [frontW12, frontW1, frontW5, frontW11, frontW2, frontW3, frontW4, frontW6]⟩, ⟨17216961135462248174, frontNat589, [frontW7, frontW2, frontW11, frontW5, frontW3, frontW4, frontW6]⟩, ⟨17216961135462248174, frontNat590, [frontW7, frontW1, frontW2, frontW11, frontW5, frontW3, frontW4, frontW6]⟩, ⟨18422818335611355050, frontNat591, [frontW10, frontW1, frontW4, frontW11, frontW5, frontW2, frontW3, frontW6]⟩, ⟨18446744072277895850, frontNat592, [frontW13, frontW6, frontW11, frontW5, frontW2, frontW3, frontW4]⟩, ⟨18446744072277895850, frontNat593, [frontW13, frontW1, frontW6, frontW11, frontW5, frontW2, frontW3, frontW4]⟩, ⟨18446687779573189836, frontNat594, [frontW18, frontW5, frontW2, frontW11, frontW1, frontW3, frontW4, frontW6]⟩, ⟨18446742978492890880, frontNat595, [frontW23, frontW5, frontW4, frontW11, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446744073709486080, frontNat571, [frontW25, frontW6, frontW11, frontW1, frontW2, frontW3, frontW4]⟩, ⟨18446744073709486080, frontNat596, [frontW25, frontW5, frontW6, frontW11, frontW1, frontW2, frontW3, frontW4]⟩, ⟨13889313184910721216, frontNat597, [frontW14, frontW2, frontW3, frontW11, frontW1, frontW5, frontW4, frontW6]⟩, ⟨14699973487531969536, frontNat504, [frontW15, frontW2, frontW4, frontW11, frontW1, frontW5, frontW3, frontW6]⟩, ⟨18432388630850633676, frontNat598, [frontW16, frontW2, frontW4, frontW11, frontW1, frontW5, frontW3, frontW6]⟩, ⟨18446744072850558156, frontNat599, [frontW19, frontW2, frontW6, frontW11, frontW1, frontW5, frontW3, frontW4]⟩, ⟨17294086455919964160, frontNat600, [frontW20, frontW4, frontW11, frontW1, frontW5, frontW2, frontW6]⟩, ⟨17294086455919964160, frontNat601, [frontW20, frontW3, frontW4, frontW11, frontW1, frontW5, frontW2, frontW6]⟩, ⟨18446744073692839680, frontNat602, [frontW24, frontW4, frontW6, frontW11, frontW1, frontW5, frontW2, frontW3]⟩, ⟨6149102338357723135, frontNat603, [frontW44, frontW1, frontW5, frontW2, frontW3, frontW4, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch10_eq : fullCellBranch10_computed = fullCellBranch10 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch11 : ((fullCellBranch10).take 23).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch12 : ((fullCellBranch10).drop 23).all (fullCell_f 10) = true := by decide +kernel
lemma fullCellBranch13 : (fullCellBranch10).all (fullCell_f 10) = true :=
  all_first fullCellBranch10 (fullCell_f 10) 23 fullCellBranch11 (fullCellBranch12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch14 : (((fullCell_cert_k0).drop 5).take 1).all (fullCell_f 11) = true :=
  expand_refute fullCellMask 17908827804393853149 537916269315698466 fullCell_M fullCell_g 8 (((fullCell_cert_k0).drop 5).take 1) (by decide +kernel) (frontAll fullCellBranch10_eq fullCellBranch13)
def fullCellBranch15_computed : List St := (((fullCell_cert_k0).drop 6).take 1).flatMap (kidsL fullCellMask fullCell_M fullCell_g 10)
def fullCellBranch15 : List St := [⟨14757320200119158920, frontNat613, [frontW45, frontW1, frontW5, frontW3, frontW4, frontW6]⟩, ⟨14757320200119158920, frontNat626, [frontW45, frontW12, frontW1, frontW5, frontW3, frontW4, frontW6]⟩, ⟨14757320200119158920, frontNat627, [frontW45, frontW2, frontW1, frontW5, frontW3, frontW4, frontW6]⟩, ⟨14757320200119158920, frontNat628, [frontW45, frontW12, frontW2, frontW1, frontW5, frontW3, frontW4, frontW6]⟩, ⟨18446725308997431022, frontNat629, [frontW46, frontW2, frontW1, frontW5, frontW3, frontW4, frontW6]⟩, ⟨17361553176610775200, frontNat641, [frontW47, frontW3, frontW1, frontW5, frontW2, frontW4, frontW6]⟩, ⟨17361553176610775200, frontNat654, [frontW47, frontW12, frontW3, frontW1, frontW5, frontW2, frontW4, frontW6]⟩, ⟨18374873400926579200, frontNat655, [frontW48, frontW4, frontW1, frontW5, frontW2, frontW3, frontW6]⟩, ⟨18374873400926579200, frontNat668, [frontW48, frontW12, frontW4, frontW1, frontW5, frontW2, frontW3, frontW6]⟩, ⟨18446743708637331370, frontNat669, [frontW49, frontW4, frontW1, frontW5, frontW2, frontW3, frontW6]⟩, ⟨18446744073709529770, frontNat679, [frontW50, frontW6, frontW1, frontW5, frontW2, frontW3, frontW4]⟩, ⟨18446687779573189836, frontNat691, [frontW18, frontW5, frontW2, frontW12, frontW1, frontW3, frontW4, frontW6]⟩, ⟨18446742978492890880, frontNat692, [frontW23, frontW5, frontW4, frontW12, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446744073709486080, frontNat693, [frontW25, frontW5, frontW6, frontW12, frontW1, frontW2, frontW3, frontW4]⟩, ⟨18446744072850558156, frontNat694, [frontW19, frontW2, frontW6, frontW12, frontW1, frontW5, frontW3, frontW4]⟩, ⟨18446744073692839680, frontNat695, [frontW24, frontW4, frontW6, frontW12, frontW1, frontW5, frontW2, frontW3]⟩, ⟨93823560602965, frontNat696, [frontW51, frontW1, frontW5, frontW2, frontW3, frontW4, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch15_eq : fullCellBranch15_computed = fullCellBranch15 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch16 : ((fullCellBranch15).take 16).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch17 : ((fullCellBranch15).drop 16).all (fullCell_f 10) = true := by decide +kernel
lemma fullCellBranch18 : (fullCellBranch15).all (fullCell_f 10) = true :=
  all_first fullCellBranch15 (fullCell_f 10) 16 fullCellBranch16 (fullCellBranch17)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch19 : (((fullCell_cert_k0).drop 6).take 1).all (fullCell_f 11) = true :=
  expand_refute fullCellMask 17908827804393853149 537916269315698466 fullCell_M fullCell_g 8 (((fullCell_cert_k0).drop 6).take 1) (by decide +kernel) (frontAll fullCellBranch15_eq fullCellBranch18)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch20 : (((fullCell_cert_k0).drop 7).take 2).all (fullCell_f 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch21 : (((fullCell_cert_k0).drop 9).take 1).all (fullCell_f 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch22 : (((fullCell_cert_k0).drop 10).take 1).all (fullCell_f 11) = true := by decide +kernel
def fullCellBranch23_computed : List St := (((fullCell_cert_k0).drop 11).take 1).flatMap (kidsL fullCellMask fullCell_M fullCell_g 10)
def fullCellBranch23 : List St := [⟨9838113388281462784, frontNat706, [frontW35, frontW1, frontW2, frontW5, frontW3, frontW4, frontW6]⟩, ⟨17216886076613765802, frontNat707, [frontW52, frontW1, frontW2, frontW5, frontW3, frontW4, frontW6]⟩, ⟨17216886076613765802, frontNat720, [frontW52, frontW17, frontW1, frontW2, frontW5, frontW3, frontW4, frontW6]⟩, ⟨13889101254044418048, frontNat721, [frontW53, frontW3, frontW2, frontW5, frontW1, frontW4, frontW6]⟩, ⟨14699749187159851008, frontNat735, [frontW54, frontW4, frontW2, frontW5, frontW1, frontW3, frontW6]⟩, ⟨18432387754677305088, frontNat749, [frontW55, frontW4, frontW2, frontW5, frontW1, frontW3, frontW6]⟩, ⟨18432387754677305088, frontNat759, [frontW55, frontW17, frontW4, frontW2, frontW5, frontW1, frontW3, frontW6]⟩, ⟨18446744072850505728, frontNat233, [frontW56, frontW2, frontW5, frontW1, frontW3, frontW4]⟩, ⟨18446744072850505728, frontNat770, [frontW56, frontW17, frontW2, frontW5, frontW1, frontW3, frontW4]⟩, ⟨18446744072850505728, frontNat771, [frontW56, frontW6, frontW2, frontW5, frontW1, frontW3, frontW4]⟩, ⟨18446744072850505728, frontNat772, [frontW56, frontW17, frontW6, frontW2, frontW5, frontW1, frontW3, frontW4]⟩, ⟨18446687779573189836, frontNat773, [frontW18, frontW2, frontW17, frontW1, frontW3, frontW4, frontW6]⟩, ⟨18446687779573189836, frontNat774, [frontW18, frontW5, frontW17, frontW1, frontW3, frontW4, frontW6]⟩, ⟨18446687779573189836, frontNat775, [frontW18, frontW2, frontW5, frontW17, frontW1, frontW3, frontW4, frontW6]⟩, ⟨17216961135462248174, frontNat776, [frontW7, frontW2, frontW1, frontW17, frontW5, frontW3, frontW4, frontW6]⟩, ⟨18432388630850633676, frontNat777, [frontW16, frontW2, frontW4, frontW17, frontW5, frontW1, frontW3, frontW6]⟩, ⟨18446744072850558156, frontNat771, [frontW19, frontW6, frontW17, frontW5, frontW1, frontW3, frontW4]⟩, ⟨18446744072850558156, frontNat778, [frontW19, frontW2, frontW6, frontW17, frontW5, frontW1, frontW3, frontW4]⟩, ⟨18446650250148948650, frontNat707, [frontW12, frontW1, frontW17, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446650250148948650, frontNat779, [frontW12, frontW5, frontW1, frontW17, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446742978492890880, frontNat780, [frontW23, frontW5, frontW4, frontW17, frontW2, frontW1, frontW3, frontW6]⟩, ⟨18446744073709486080, frontNat771, [frontW25, frontW6, frontW17, frontW2, frontW1, frontW3, frontW4]⟩, ⟨18446744073709486080, frontNat781, [frontW25, frontW5, frontW6, frontW17, frontW2, frontW1, frontW3, frontW4]⟩, ⟨18422818335611355050, frontNat782, [frontW10, frontW1, frontW4, frontW17, frontW2, frontW5, frontW3, frontW6]⟩, ⟨18446744072277895850, frontNat783, [frontW13, frontW1, frontW6, frontW17, frontW2, frontW5, frontW3, frontW4]⟩, ⟨17294086455919964160, frontNat784, [frontW20, frontW4, frontW17, frontW2, frontW5, frontW1, frontW6]⟩, ⟨17294086455919964160, frontNat785, [frontW20, frontW3, frontW4, frontW17, frontW2, frontW5, frontW1, frontW6]⟩, ⟨18446744073692839680, frontNat786, [frontW24, frontW4, frontW6, frontW17, frontW2, frontW5, frontW1, frontW3]⟩, ⟨3689573991287357439, frontNat770, [frontW57, frontW2, frontW5, frontW1, frontW3, frontW4, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch23_eq : fullCellBranch23_computed = fullCellBranch23 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch24 : ((fullCellBranch23).take 18).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch25 : ((fullCellBranch23).drop 18).all (fullCell_f 10) = true := by decide +kernel
lemma fullCellBranch26 : (fullCellBranch23).all (fullCell_f 10) = true :=
  all_first fullCellBranch23 (fullCell_f 10) 18 fullCellBranch24 (fullCellBranch25)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch27 : (((fullCell_cert_k0).drop 11).take 1).all (fullCell_f 11) = true :=
  expand_refute fullCellMask 17908827804393853149 537916269315698466 fullCell_M fullCell_g 8 (((fullCell_cert_k0).drop 11).take 1) (by decide +kernel) (frontAll fullCellBranch23_eq fullCellBranch26)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch28 : (((fullCell_cert_k0).drop 12).take 1).all (fullCell_f 11) = true := by decide +kernel
def fullCellBranch29_computed : List St := (((fullCell_cert_k0).drop 13).take 1).flatMap (kidsL fullCellMask fullCell_M fullCell_g 10)
def fullCellBranch29 : List St := [⟨12297829381900372104, frontNat796, [frontW58, frontW1, frontW2, frontW6, frontW3, frontW4, frontW5]⟩, ⟨12297829381900372104, frontNat807, [frontW58, frontW19, frontW1, frontW2, frontW6, frontW3, frontW4, frontW5]⟩, ⟨18446744073423220462, frontNat808, [frontW59, frontW1, frontW2, frontW6, frontW3, frontW4, frontW5]⟩, ⟨18446744073423220462, frontNat818, [frontW59, frontW19, frontW1, frontW2, frontW6, frontW3, frontW4, frontW5]⟩, ⟨17361641480329937088, frontNat819, [frontW60, frontW3, frontW2, frontW6, frontW1, frontW4, frontW5]⟩, ⟨17361641480329937088, frontNat833, [frontW60, frontW19, frontW3, frontW2, frontW6, frontW1, frontW4, frontW5]⟩, ⟨18374966858559310848, frontNat834, [frontW61, frontW4, frontW2, frontW6, frontW1, frontW3, frontW5]⟩, ⟨18374966858559310848, frontNat848, [frontW61, frontW19, frontW4, frontW2, frontW6, frontW1, frontW3, frontW5]⟩, ⟨18446744073706209228, frontNat849, [frontW62, frontW4, frontW2, frontW6, frontW1, frontW3, frontW5]⟩, ⟨18446744073706209228, frontNat857, [frontW62, frontW19, frontW4, frontW2, frontW6, frontW1, frontW3, frontW5]⟩, ⟨18446462602168762368, frontNat858, [frontW63, frontW5, frontW2, frontW6, frontW1, frontW3, frontW4]⟩, ⟨18446462602168762368, frontNat869, [frontW63, frontW19, frontW5, frontW2, frontW6, frontW1, frontW3, frontW4]⟩, ⟨18446744073709538508, frontNat870, [frontW64, frontW5, frontW2, frontW6, frontW1, frontW3, frontW4]⟩, ⟨18446744073709538508, frontNat880, [frontW64, frontW19, frontW5, frontW2, frontW6, frontW1, frontW3, frontW4]⟩, ⟨18446744073692839680, frontNat881, [frontW24, frontW4, frontW19, frontW2, frontW1, frontW3, frontW5]⟩, ⟨18446744073709486080, frontNat882, [frontW25, frontW5, frontW19, frontW2, frontW1, frontW3, frontW4]⟩, ⟨858993459, frontNat883, [frontW65, frontW2, frontW6, frontW1, frontW3, frontW4, frontW5]⟩, ⟨858993459, frontNat892, [frontW65, frontW19, frontW2, frontW6, frontW1, frontW3, frontW4, frontW5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch29_eq : fullCellBranch29_computed = fullCellBranch29 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch30 : ((fullCellBranch29).take 16).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch31 : ((fullCellBranch29).drop 16).all (fullCell_f 10) = true := by decide +kernel
lemma fullCellBranch32 : (fullCellBranch29).all (fullCell_f 10) = true :=
  all_first fullCellBranch29 (fullCell_f 10) 16 fullCellBranch30 (fullCellBranch31)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch33 : (((fullCell_cert_k0).drop 13).take 1).all (fullCell_f 11) = true :=
  expand_refute fullCellMask 17908827804393853149 537916269315698466 fullCell_M fullCell_g 8 (((fullCell_cert_k0).drop 13).take 1) (by decide +kernel) (frontAll fullCellBranch29_eq fullCellBranch32)
def fullCellBranch34_computed : List St := (((fullCell_cert_k0).drop 14).take 1).flatMap (kidsL fullCellMask fullCell_M fullCell_g 10)
def fullCellBranch34 : List St := [⟨11529390970613309440, frontNat893, [frontW66, frontW20, frontW1, frontW4, frontW2, frontW5, frontW6]⟩, ⟨18062524867779689130, frontNat907, [frontW67, frontW20, frontW1, frontW4, frontW2, frontW5, frontW6]⟩, ⟨13835269164735971328, frontNat917, [frontW68, frontW20, frontW2, frontW4, frontW1, frontW5, frontW6]⟩, ⟨18216212550151634124, frontNat922, [frontW69, frontW20, frontW2, frontW4, frontW1, frontW5, frontW6]⟩, ⟨17293822573129236480, frontNat931, [frontW70, frontW20, frontW5, frontW4, frontW1, frontW2, frontW6]⟩, ⟨18446726485818470400, frontNat945, [frontW71, frontW20, frontW5, frontW4, frontW1, frontW2, frontW6]⟩, ⟨18446744073441177600, frontNat955, [frontW72, frontW20, frontW6, frontW4, frontW1, frontW2, frontW5]⟩, ⟨18422818335611355050, frontNat969, [frontW10, frontW4, frontW1, frontW20, frontW2, frontW5, frontW6]⟩, ⟨18432388630850633676, frontNat970, [frontW16, frontW4, frontW2, frontW20, frontW1, frontW5, frontW6]⟩, ⟨18374686483949813760, frontNat971, [frontW22, frontW4, frontW5, frontW20, frontW1, frontW2, frontW6]⟩, ⟨18446742978492890880, frontNat972, [frontW23, frontW5, frontW20, frontW1, frontW2, frontW6]⟩, ⟨18446742978492890880, frontNat973, [frontW23, frontW4, frontW5, frontW20, frontW1, frontW2, frontW6]⟩, ⟨18446744073692839680, frontNat974, [frontW24, frontW6, frontW20, frontW1, frontW2, frontW5]⟩, ⟨18446744073692839680, frontNat975, [frontW24, frontW4, frontW6, frontW20, frontW1, frontW2, frontW5]⟩, ⟨18446650250148948650, frontNat976, [frontW12, frontW1, frontW5, frontW20, frontW4, frontW2, frontW6]⟩, ⟨18446744072277895850, frontNat977, [frontW13, frontW1, frontW6, frontW20, frontW4, frontW2, frontW5]⟩, ⟨18446687779573189836, frontNat978, [frontW18, frontW2, frontW5, frontW20, frontW4, frontW1, frontW6]⟩, ⟨18446744072850558156, frontNat979, [frontW19, frontW2, frontW6, frontW20, frontW4, frontW1, frontW5]⟩, ⟨18446744073709486080, frontNat980, [frontW25, frontW5, frontW6, frontW20, frontW4, frontW1, frontW2]⟩, ⟨1152657617789587455, frontNat981, [frontW73, frontW4, frontW1, frontW2, frontW5, frontW6]⟩, ⟨1152657617789587455, frontNat988, [frontW73, frontW20, frontW4, frontW1, frontW2, frontW5, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch34_eq : fullCellBranch34_computed = fullCellBranch34 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch35 : ((fullCellBranch34).take 12).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch36 : (((fullCellBranch34).drop 12).take 5).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch37 : (((fullCellBranch34).drop 17).take 3).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch38 : ((fullCellBranch34).drop 20).all (fullCell_f 10) = true := by decide +kernel
lemma fullCellBranch39 : (fullCellBranch34).all (fullCell_f 10) = true :=
  all_first fullCellBranch34 (fullCell_f 10) 12 fullCellBranch35 (all_next fullCellBranch34 (fullCell_f 10) 12 5 fullCellBranch36 (all_next fullCellBranch34 (fullCell_f 10) 17 3 fullCellBranch37 (fullCellBranch38)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch40 : (((fullCell_cert_k0).drop 14).take 1).all (fullCell_f 11) = true :=
  expand_refute fullCellMask 17908827804393853149 537916269315698466 fullCell_M fullCell_g 8 (((fullCell_cert_k0).drop 14).take 1) (by decide +kernel) (frontAll fullCellBranch34_eq fullCellBranch39)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch41 : (((fullCell_cert_k0).drop 15).take 1).all (fullCell_f 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch42 : (((fullCell_cert_k0).drop 16).take 2).all (fullCell_f 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch43 : (((fullCell_cert_k0).drop 18).take 1).all (fullCell_f 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch44 : (((fullCell_cert_k0).drop 19).take 1).all (fullCell_f 11) = true := by decide +kernel
def fullCellBranch45_computed : List St := (((fullCell_cert_k0).drop 20).take 1).flatMap (kidsL fullCellMask fullCell_M fullCell_g 10)
def fullCellBranch45 : List St := [⟨12297829382472990720, frontNat989, [frontW74, frontW1, frontW5, frontW6, frontW2, frontW3, frontW4]⟩, ⟨12297829382472990720, frontNat1003, [frontW74, frontW25, frontW1, frontW5, frontW6, frontW2, frontW3, frontW4]⟩, ⟨18446744073709529770, frontNat1004, [frontW50, frontW1, frontW5, frontW6, frontW2, frontW3, frontW4]⟩, ⟨18446744073709529770, frontNat1005, [frontW50, frontW25, frontW1, frontW5, frontW6, frontW2, frontW3, frontW4]⟩, ⟨14757395258967588864, frontNat1006, [frontW75, frontW2, frontW5, frontW6, frontW1, frontW3, frontW4]⟩, ⟨14757395258967588864, frontNat1020, [frontW75, frontW25, frontW2, frontW5, frontW6, frontW1, frontW3, frontW4]⟩, ⟨18446744073709538508, frontNat870, [frontW64, frontW2, frontW5, frontW6, frontW1, frontW3, frontW4]⟩, ⟨18446744073709538508, frontNat1021, [frontW64, frontW25, frontW2, frontW5, frontW6, frontW1, frontW3, frontW4]⟩, ⟨17361641481138339840, frontNat1022, [frontW76, frontW3, frontW5, frontW6, frontW1, frontW2, frontW4]⟩, ⟨17361641481138339840, frontNat1036, [frontW76, frontW25, frontW3, frontW5, frontW6, frontW1, frontW2, frontW4]⟩, ⟨18374966859414896640, frontNat1037, [frontW77, frontW4, frontW5, frontW6, frontW1, frontW2, frontW3]⟩, ⟨18374966859414896640, frontNat1051, [frontW77, frontW25, frontW4, frontW5, frontW6, frontW1, frontW2, frontW3]⟩, ⟨18446744073709551360, frontNat1052, [frontW78, frontW4, frontW5, frontW6, frontW1, frontW2, frontW3]⟩, ⟨18446744073709551360, frontNat1058, [frontW78, frontW25, frontW4, frontW5, frontW6, frontW1, frontW2, frontW3]⟩, ⟨65535, frontNat1059, [frontW79, frontW5, frontW6, frontW1, frontW2, frontW3, frontW4]⟩, ⟨65535, frontNat1068, [frontW79, frontW25, frontW5, frontW6, frontW1, frontW2, frontW3, frontW4]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch45_eq : fullCellBranch45_computed = fullCellBranch45 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch46 : ((fullCellBranch45).take 14).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch47 : ((fullCellBranch45).drop 14).all (fullCell_f 10) = true := by decide +kernel
lemma fullCellBranch48 : (fullCellBranch45).all (fullCell_f 10) = true :=
  all_first fullCellBranch45 (fullCell_f 10) 14 fullCellBranch46 (fullCellBranch47)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch49 : (((fullCell_cert_k0).drop 20).take 1).all (fullCell_f 11) = true :=
  expand_refute fullCellMask 17908827804393853149 537916269315698466 fullCell_M fullCell_g 8 (((fullCell_cert_k0).drop 20).take 1) (by decide +kernel) (frontAll fullCellBranch45_eq fullCellBranch48)
def fullCellBranch50_computed : List St := (((fullCell_cert_k0).drop 21).take 1).flatMap (kidsL fullCellMask fullCell_M fullCell_g 10)
def fullCellBranch50 : List St := [⟨4919131752989213764, frontNat1069, [frontW80, frontW26, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨15987178197214944733, frontNat1082, [frontW81, frontW26, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨5787213827046133840, frontNat1096, [frontW82, frontW26, frontW3, frontW2, frontW4, frontW5, frontW6]⟩, ⟨6124988953138320640, frontNat1110, [frontW83, frontW26, frontW4, frontW2, frontW3, frontW5, frontW6]⟩, ⟨18398892597513158485, frontNat1124, [frontW84, frontW26, frontW4, frontW2, frontW3, frontW5, frontW6]⟩, ⟨6148820867675914240, frontNat1138, [frontW85, frontW26, frontW5, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446556426588345685, frontNat1152, [frontW86, frontW26, frontW5, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446744070846240085, frontNat1165, [frontW87, frontW26, frontW6, frontW2, frontW3, frontW4, frontW5]⟩, ⟨13889313184910721216, frontNat1178, [frontW14, frontW2, frontW3, frontW26, frontW4, frontW5, frontW6]⟩, ⟨14699973487531969536, frontNat1179, [frontW15, frontW2, frontW4, frontW26, frontW3, frontW5, frontW6]⟩, ⟨18432388630850633676, frontNat1180, [frontW16, frontW2, frontW4, frontW26, frontW3, frontW5, frontW6]⟩, ⟨14757170082422194176, frontNat1181, [frontW17, frontW2, frontW5, frontW26, frontW3, frontW4, frontW6]⟩, ⟨18446687779573189836, frontNat1182, [frontW18, frontW2, frontW5, frontW26, frontW3, frontW4, frontW6]⟩, ⟨18446744072850558156, frontNat1183, [frontW19, frontW2, frontW6, frontW26, frontW3, frontW4, frontW5]⟩, ⟨17294086455919964160, frontNat1184, [frontW20, frontW4, frontW26, frontW2, frontW5, frontW6]⟩, ⟨17294086455919964160, frontNat1185, [frontW20, frontW3, frontW4, frontW26, frontW2, frontW5, frontW6]⟩, ⟨17361376567555522560, frontNat1186, [frontW21, frontW3, frontW5, frontW26, frontW2, frontW4, frontW6]⟩, ⟨18374686483949813760, frontNat1187, [frontW22, frontW4, frontW5, frontW26, frontW2, frontW3, frontW6]⟩, ⟨18446742978492890880, frontNat1188, [frontW23, frontW4, frontW5, frontW26, frontW2, frontW3, frontW6]⟩, ⟨18446744073692839680, frontNat1189, [frontW24, frontW4, frontW6, frontW26, frontW2, frontW3, frontW5]⟩, ⟨18446744073709486080, frontNat1190, [frontW25, frontW5, frontW6, frontW26, frontW2, frontW3, frontW4]⟩, ⟨12297829382473034410, frontNat365, [frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨12297829382473034410, frontNat1191, [frontW1, frontW26, frontW2, frontW3, frontW4, frontW5, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch50_eq : fullCellBranch50_computed = fullCellBranch50 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch51 : ((fullCellBranch50).take 14).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch52 : ((fullCellBranch50).drop 14).all (fullCell_f 10) = true := by decide +kernel
lemma fullCellBranch53 : (fullCellBranch50).all (fullCell_f 10) = true :=
  all_first fullCellBranch50 (fullCell_f 10) 14 fullCellBranch51 (fullCellBranch52)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch54 : (((fullCell_cert_k0).drop 21).take 1).all (fullCell_f 11) = true :=
  expand_refute fullCellMask 17908827804393853149 537916269315698466 fullCell_M fullCell_g 8 (((fullCell_cert_k0).drop 21).take 1) (by decide +kernel) (frontAll fullCellBranch50_eq fullCellBranch53)
def fullCellBranch55_computed : List St := (((fullCell_cert_k0).drop 22).take 1).flatMap (kidsL fullCellMask fullCell_M fullCell_g 10)
def fullCellBranch55 : List St := [⟨4919131752989213764, frontNat1069, [frontW80, frontW2, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨15987178197214944733, frontNat1082, [frontW81, frontW2, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨5787213827046133840, frontNat1096, [frontW82, frontW3, frontW1, frontW2, frontW4, frontW5, frontW6]⟩, ⟨6124988953138320640, frontNat1110, [frontW83, frontW4, frontW1, frontW2, frontW3, frontW5, frontW6]⟩, ⟨18398892597513158485, frontNat1124, [frontW84, frontW4, frontW1, frontW2, frontW3, frontW5, frontW6]⟩, ⟨6148820867675914240, frontNat1138, [frontW85, frontW5, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446556426588345685, frontNat1152, [frontW86, frontW5, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446744070846240085, frontNat1165, [frontW87, frontW6, frontW1, frontW2, frontW3, frontW4, frontW5]⟩, ⟨9838263505978427528, frontNat1192, [frontW0, frontW2, frontW26, frontW3, frontW4, frontW5, frontW6]⟩, ⟨17216961135462248174, frontNat1193, [frontW7, frontW2, frontW26, frontW3, frontW4, frontW5, frontW6]⟩, ⟨11574427654092267680, frontNat1194, [frontW8, frontW3, frontW26, frontW2, frontW4, frontW5, frontW6]⟩, ⟨12249977906276641280, frontNat1195, [frontW9, frontW4, frontW26, frontW2, frontW3, frontW5, frontW6]⟩, ⟨18422818335611355050, frontNat1196, [frontW10, frontW4, frontW26, frontW2, frontW3, frontW5, frontW6]⟩, ⟨12297641735351828480, frontNat1197, [frontW11, frontW5, frontW26, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446650250148948650, frontNat1198, [frontW12, frontW5, frontW26, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446744072277895850, frontNat1199, [frontW13, frontW6, frontW26, frontW2, frontW3, frontW4, frontW5]⟩, ⟨13889313184910721216, frontNat1200, [frontW14, frontW2, frontW3, frontW26, frontW1, frontW4, frontW5, frontW6]⟩, ⟨14699973487531969536, frontNat1201, [frontW15, frontW2, frontW4, frontW26, frontW1, frontW3, frontW5, frontW6]⟩, ⟨18432388630850633676, frontNat1202, [frontW16, frontW2, frontW4, frontW26, frontW1, frontW3, frontW5, frontW6]⟩, ⟨14757170082422194176, frontNat1203, [frontW17, frontW2, frontW5, frontW26, frontW1, frontW3, frontW4, frontW6]⟩, ⟨18446687779573189836, frontNat1204, [frontW18, frontW2, frontW5, frontW26, frontW1, frontW3, frontW4, frontW6]⟩, ⟨18446744072850558156, frontNat1205, [frontW19, frontW2, frontW6, frontW26, frontW1, frontW3, frontW4, frontW5]⟩, ⟨17294086455919964160, frontNat1206, [frontW20, frontW4, frontW26, frontW1, frontW2, frontW5, frontW6]⟩, ⟨17294086455919964160, frontNat1207, [frontW20, frontW3, frontW4, frontW26, frontW1, frontW2, frontW5, frontW6]⟩, ⟨17361376567555522560, frontNat1208, [frontW21, frontW3, frontW5, frontW26, frontW1, frontW2, frontW4, frontW6]⟩, ⟨18374686483949813760, frontNat1209, [frontW22, frontW4, frontW5, frontW26, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446742978492890880, frontNat1210, [frontW23, frontW4, frontW5, frontW26, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446744073692839680, frontNat1211, [frontW24, frontW4, frontW6, frontW26, frontW1, frontW2, frontW3, frontW5]⟩, ⟨18446744073709486080, frontNat1212, [frontW25, frontW5, frontW6, frontW26, frontW1, frontW2, frontW3, frontW4]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch55_eq : fullCellBranch55_computed = fullCellBranch55 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch56 : ((fullCellBranch55).take 22).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch57 : ((fullCellBranch55).drop 22).all (fullCell_f 10) = true := by decide +kernel
lemma fullCellBranch58 : (fullCellBranch55).all (fullCell_f 10) = true :=
  all_first fullCellBranch55 (fullCell_f 10) 22 fullCellBranch56 (fullCellBranch57)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch59 : (((fullCell_cert_k0).drop 22).take 1).all (fullCell_f 11) = true :=
  expand_refute fullCellMask 17908827804393853149 537916269315698466 fullCell_M fullCell_g 8 (((fullCell_cert_k0).drop 22).take 1) (by decide +kernel) (frontAll fullCellBranch55_eq fullCellBranch58)
def fullCellBranch60_computed : List St := (((fullCell_cert_k0).drop 23).take 1).flatMap (kidsL fullCellMask fullCell_M fullCell_g 10)
def fullCellBranch60 : List St := [⟨2459565876494606882, frontNat1213, [frontW88, frontW27, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨13527612320720337851, frontNat1223, [frontW89, frontW27, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨3472328296227680304, frontNat1233, [frontW90, frontW27, frontW3, frontW1, frontW4, frontW5, frontW6]⟩, ⟨3674993371882992384, frontNat1247, [frontW91, frontW27, frontW4, frontW1, frontW3, frontW5, frontW6]⟩, ⟨18389322302273879859, frontNat1260, [frontW92, frontW27, frontW4, frontW1, frontW3, frontW5, frontW6]⟩, ⟨3689292520605548544, frontNat1274, [frontW93, frontW27, frontW5, frontW1, frontW3, frontW4, frontW6]⟩, ⟨18446518897164104499, frontNat1288, [frontW94, frontW27, frontW5, frontW1, frontW3, frontW4, frontW6]⟩, ⟨18446744070273577779, frontNat1301, [frontW95, frontW27, frontW6, frontW1, frontW3, frontW4, frontW5]⟩, ⟨11574427654092267680, frontNat1314, [frontW8, frontW1, frontW3, frontW27, frontW4, frontW5, frontW6]⟩, ⟨12249977906276641280, frontNat1315, [frontW9, frontW1, frontW4, frontW27, frontW3, frontW5, frontW6]⟩, ⟨18422818335611355050, frontNat1316, [frontW10, frontW1, frontW4, frontW27, frontW3, frontW5, frontW6]⟩, ⟨12297641735351828480, frontNat1317, [frontW11, frontW1, frontW5, frontW27, frontW3, frontW4, frontW6]⟩, ⟨18446650250148948650, frontNat1318, [frontW12, frontW1, frontW5, frontW27, frontW3, frontW4, frontW6]⟩, ⟨18446744072277895850, frontNat1319, [frontW13, frontW1, frontW6, frontW27, frontW3, frontW4, frontW5]⟩, ⟨17294086455919964160, frontNat1320, [frontW20, frontW4, frontW27, frontW1, frontW5, frontW6]⟩, ⟨17294086455919964160, frontNat1321, [frontW20, frontW3, frontW4, frontW27, frontW1, frontW5, frontW6]⟩, ⟨17361376567555522560, frontNat1322, [frontW21, frontW3, frontW5, frontW27, frontW1, frontW4, frontW6]⟩, ⟨18374686483949813760, frontNat1323, [frontW22, frontW4, frontW5, frontW27, frontW1, frontW3, frontW6]⟩, ⟨18446742978492890880, frontNat1324, [frontW23, frontW4, frontW5, frontW27, frontW1, frontW3, frontW6]⟩, ⟨18446744073692839680, frontNat881, [frontW24, frontW4, frontW6, frontW27, frontW1, frontW3, frontW5]⟩, ⟨18446744073709486080, frontNat882, [frontW25, frontW5, frontW6, frontW27, frontW1, frontW3, frontW4]⟩, ⟨14757395258967641292, frontNat376, [frontW2, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨14757395258967641292, frontNat1325, [frontW2, frontW27, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨6148914691236517205, frontNat1326, [frontW26, frontW27, frontW3, frontW4, frontW5, frontW6]⟩, ⟨6148914691236517205, frontNat1327, [frontW26, frontW1, frontW27, frontW3, frontW4, frontW5, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch60_eq : fullCellBranch60_computed = fullCellBranch60 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch61 : ((fullCellBranch60).take 12).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch62 : (((fullCellBranch60).drop 12).take 9).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch63 : ((fullCellBranch60).drop 21).all (fullCell_f 10) = true := by decide +kernel
lemma fullCellBranch64 : (fullCellBranch60).all (fullCell_f 10) = true :=
  all_first fullCellBranch60 (fullCell_f 10) 12 fullCellBranch61 (all_next fullCellBranch60 (fullCell_f 10) 12 9 fullCellBranch62 (fullCellBranch63))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch65 : (((fullCell_cert_k0).drop 23).take 1).all (fullCell_f 11) = true :=
  expand_refute fullCellMask 17908827804393853149 537916269315698466 fullCell_M fullCell_g 8 (((fullCell_cert_k0).drop 23).take 1) (by decide +kernel) (frontAll fullCellBranch60_eq fullCellBranch64)
def fullCellBranch66_computed : List St := (((fullCell_cert_k0).drop 24).take 1).flatMap (kidsL fullCellMask fullCell_M fullCell_g 10)
def fullCellBranch66 : List St := [⟨2459565876494606882, frontNat1213, [frontW88, frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨2459565876494606882, frontNat1328, [frontW88, frontW27, frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨13527612320720337851, frontNat1223, [frontW89, frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨3472328296227680304, frontNat1233, [frontW90, frontW3, frontW2, frontW1, frontW4, frontW5, frontW6]⟩, ⟨3472328296227680304, frontNat1329, [frontW90, frontW27, frontW3, frontW2, frontW1, frontW4, frontW5, frontW6]⟩, ⟨3674993371882992384, frontNat1247, [frontW91, frontW4, frontW2, frontW1, frontW3, frontW5, frontW6]⟩, ⟨3674993371882992384, frontNat1330, [frontW91, frontW27, frontW4, frontW2, frontW1, frontW3, frontW5, frontW6]⟩, ⟨18389322302273879859, frontNat1260, [frontW92, frontW4, frontW2, frontW1, frontW3, frontW5, frontW6]⟩, ⟨3689292520605548544, frontNat1274, [frontW93, frontW5, frontW2, frontW1, frontW3, frontW4, frontW6]⟩, ⟨3689292520605548544, frontNat1331, [frontW93, frontW27, frontW5, frontW2, frontW1, frontW3, frontW4, frontW6]⟩, ⟨18446518897164104499, frontNat1288, [frontW94, frontW5, frontW2, frontW1, frontW3, frontW4, frontW6]⟩, ⟨18446744070273577779, frontNat1301, [frontW95, frontW6, frontW2, frontW1, frontW3, frontW4, frontW5]⟩, ⟨9838263505978427528, frontNat1332, [frontW0, frontW1, frontW27, frontW3, frontW4, frontW5, frontW6]⟩, ⟨17216961135462248174, frontNat1333, [frontW7, frontW1, frontW27, frontW3, frontW4, frontW5, frontW6]⟩, ⟨17216961135462248174, frontNat1334, [frontW7, frontW2, frontW1, frontW27, frontW3, frontW4, frontW5, frontW6]⟩, ⟨13889313184910721216, frontNat1335, [frontW14, frontW3, frontW27, frontW1, frontW4, frontW5, frontW6]⟩, ⟨14699973487531969536, frontNat1336, [frontW15, frontW4, frontW27, frontW1, frontW3, frontW5, frontW6]⟩, ⟨18432388630850633676, frontNat1337, [frontW16, frontW4, frontW27, frontW1, frontW3, frontW5, frontW6]⟩, ⟨18432388630850633676, frontNat1338, [frontW16, frontW2, frontW4, frontW27, frontW1, frontW3, frontW5, frontW6]⟩, ⟨14757170082422194176, frontNat1339, [frontW17, frontW5, frontW27, frontW1, frontW3, frontW4, frontW6]⟩, ⟨18446687779573189836, frontNat1340, [frontW18, frontW5, frontW27, frontW1, frontW3, frontW4, frontW6]⟩, ⟨18446687779573189836, frontNat1341, [frontW18, frontW2, frontW5, frontW27, frontW1, frontW3, frontW4, frontW6]⟩, ⟨18446744072850558156, frontNat1342, [frontW19, frontW6, frontW27, frontW1, frontW3, frontW4, frontW5]⟩, ⟨18446744072850558156, frontNat1343, [frontW19, frontW2, frontW6, frontW27, frontW1, frontW3, frontW4, frontW5]⟩, ⟨11574427654092267680, frontNat1344, [frontW8, frontW1, frontW3, frontW27, frontW2, frontW4, frontW5, frontW6]⟩, ⟨12249977906276641280, frontNat1345, [frontW9, frontW1, frontW4, frontW27, frontW2, frontW3, frontW5, frontW6]⟩, ⟨18422818335611355050, frontNat1346, [frontW10, frontW1, frontW4, frontW27, frontW2, frontW3, frontW5, frontW6]⟩, ⟨12297641735351828480, frontNat1347, [frontW11, frontW1, frontW5, frontW27, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446650250148948650, frontNat1348, [frontW12, frontW1, frontW5, frontW27, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446744072277895850, frontNat1349, [frontW13, frontW1, frontW6, frontW27, frontW2, frontW3, frontW4, frontW5]⟩, ⟨17294086455919964160, frontNat1350, [frontW20, frontW4, frontW27, frontW2, frontW1, frontW5, frontW6]⟩, ⟨17294086455919964160, frontNat1351, [frontW20, frontW3, frontW4, frontW27, frontW2, frontW1, frontW5, frontW6]⟩, ⟨17361376567555522560, frontNat1352, [frontW21, frontW3, frontW5, frontW27, frontW2, frontW1, frontW4, frontW6]⟩, ⟨18374686483949813760, frontNat1353, [frontW22, frontW4, frontW5, frontW27, frontW2, frontW1, frontW3, frontW6]⟩, ⟨18446742978492890880, frontNat1354, [frontW23, frontW4, frontW5, frontW27, frontW2, frontW1, frontW3, frontW6]⟩, ⟨18446744073692839680, frontNat1355, [frontW24, frontW4, frontW6, frontW27, frontW2, frontW1, frontW3, frontW5]⟩, ⟨18446744073709486080, frontNat1356, [frontW25, frontW5, frontW6, frontW27, frontW2, frontW1, frontW3, frontW4]⟩, ⟨6148914691236517205, frontNat1357, [frontW26, frontW27, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨6148914691236517205, frontNat1358, [frontW26, frontW1, frontW27, frontW2, frontW3, frontW4, frontW5, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch66_eq : fullCellBranch66_computed = fullCellBranch66 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch67 : ((fullCellBranch66).take 17).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch68 : (((fullCellBranch66).drop 17).take 19).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch69 : ((fullCellBranch66).drop 36).all (fullCell_f 10) = true := by decide +kernel
lemma fullCellBranch70 : (fullCellBranch66).all (fullCell_f 10) = true :=
  all_first fullCellBranch66 (fullCell_f 10) 17 fullCellBranch67 (all_next fullCellBranch66 (fullCell_f 10) 17 19 fullCellBranch68 (fullCellBranch69))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch71 : (((fullCell_cert_k0).drop 24).take 1).all (fullCell_f 11) = true :=
  expand_refute fullCellMask 17908827804393853149 537916269315698466 fullCell_M fullCell_g 8 (((fullCell_cert_k0).drop 24).take 1) (by decide +kernel) (frontAll fullCellBranch66_eq fullCellBranch70)
def fullCellBranch72_computed : List St := (((fullCell_cert_k0).drop 25).take 1).flatMap (kidsL fullCellMask fullCell_M fullCell_g 10)
def fullCellBranch72 : List St := [⟨9838263505978427528, frontNat1359, [frontW0, frontW1, frontW2, frontW28, frontW4, frontW5, frontW6]⟩, ⟨17216961135462248174, frontNat1360, [frontW7, frontW1, frontW2, frontW28, frontW4, frontW5, frontW6]⟩, ⟨12249977906276641280, frontNat1361, [frontW9, frontW1, frontW4, frontW28, frontW2, frontW5, frontW6]⟩, ⟨18422818335611355050, frontNat1362, [frontW10, frontW1, frontW4, frontW28, frontW2, frontW5, frontW6]⟩, ⟨12297641735351828480, frontNat1363, [frontW11, frontW1, frontW5, frontW28, frontW2, frontW4, frontW6]⟩, ⟨18446650250148948650, frontNat1364, [frontW12, frontW1, frontW5, frontW28, frontW2, frontW4, frontW6]⟩, ⟨18446744072277895850, frontNat1365, [frontW13, frontW1, frontW6, frontW28, frontW2, frontW4, frontW5]⟩, ⟨14699973487531969536, frontNat1366, [frontW15, frontW2, frontW4, frontW28, frontW1, frontW5, frontW6]⟩, ⟨18432388630850633676, frontNat1367, [frontW16, frontW2, frontW4, frontW28, frontW1, frontW5, frontW6]⟩, ⟨14757170082422194176, frontNat1368, [frontW17, frontW2, frontW5, frontW28, frontW1, frontW4, frontW6]⟩, ⟨18446687779573189836, frontNat1369, [frontW18, frontW2, frontW5, frontW28, frontW1, frontW4, frontW6]⟩, ⟨18446744072850558156, frontNat1370, [frontW19, frontW2, frontW6, frontW28, frontW1, frontW4, frontW5]⟩, ⟨18374686483949813760, frontNat1371, [frontW22, frontW4, frontW5, frontW28, frontW1, frontW2, frontW6]⟩, ⟨18446742978492890880, frontNat1372, [frontW23, frontW4, frontW5, frontW28, frontW1, frontW2, frontW6]⟩, ⟨18446744073692839680, frontNat1373, [frontW24, frontW4, frontW6, frontW28, frontW1, frontW2, frontW5]⟩, ⟨18446744073709486080, frontNat1374, [frontW25, frontW5, frontW6, frontW28, frontW1, frontW2, frontW4]⟩, ⟨6148914691236517205, frontNat1375, [frontW26, frontW28, frontW2, frontW4, frontW5, frontW6]⟩, ⟨6148914691236517205, frontNat1376, [frontW26, frontW1, frontW28, frontW2, frontW4, frontW5, frontW6]⟩, ⟨3689348814741910323, frontNat1377, [frontW27, frontW28, frontW1, frontW4, frontW5, frontW6]⟩, ⟨3689348814741910323, frontNat1378, [frontW27, frontW2, frontW28, frontW1, frontW4, frontW5, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch72_eq : fullCellBranch72_computed = fullCellBranch72 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch73 : ((fullCellBranch72).take 17).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch74 : ((fullCellBranch72).drop 17).all (fullCell_f 10) = true := by decide +kernel
lemma fullCellBranch75 : (fullCellBranch72).all (fullCell_f 10) = true :=
  all_first fullCellBranch72 (fullCell_f 10) 17 fullCellBranch73 (fullCellBranch74)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch76 : (((fullCell_cert_k0).drop 25).take 1).all (fullCell_f 11) = true :=
  expand_refute fullCellMask 17908827804393853149 537916269315698466 fullCell_M fullCell_g 8 (((fullCell_cert_k0).drop 25).take 1) (by decide +kernel) (frontAll fullCellBranch72_eq fullCellBranch75)
def fullCellBranch77_computed : List St := (((fullCell_cert_k0).drop 26).take 1).flatMap (kidsL fullCellMask fullCell_M fullCell_g 10)
def fullCellBranch77 : List St := [⟨47851476196393130, frontNat1379, [frontW96, frontW29, frontW1, frontW2, frontW3, frontW5, frontW6]⟩, ⟨12321755120571230975, frontNat1389, [frontW97, frontW29, frontW1, frontW2, frontW3, frontW5, frontW6]⟩, ⟨57421771435671756, frontNat1399, [frontW98, frontW29, frontW2, frontW1, frontW3, frontW5, frontW6]⟩, ⟨14771750701826559231, frontNat1409, [frontW99, frontW29, frontW2, frontW1, frontW3, frontW5, frontW6]⟩, ⟨67555025218437360, frontNat1419, [frontW100, frontW29, frontW3, frontW1, frontW2, frontW5, frontW6]⟩, ⟨17365863670214553855, frontNat1435, [frontW101, frontW29, frontW1, frontW2, frontW5, frontW6]⟩, ⟨71776119077928960, frontNat1449, [frontW102, frontW29, frontW5, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446463698244403455, frontNat1463, [frontW103, frontW29, frontW5, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446744069431296255, frontNat1476, [frontW104, frontW29, frontW6, frontW1, frontW2, frontW3, frontW5]⟩, ⟨9838263505978427528, frontNat1490, [frontW0, frontW1, frontW2, frontW29, frontW3, frontW5, frontW6]⟩, ⟨17216961135462248174, frontNat1491, [frontW7, frontW1, frontW2, frontW29, frontW3, frontW5, frontW6]⟩, ⟨11574427654092267680, frontNat1492, [frontW8, frontW1, frontW3, frontW29, frontW2, frontW5, frontW6]⟩, ⟨12297641735351828480, frontNat1493, [frontW11, frontW1, frontW5, frontW29, frontW2, frontW3, frontW6]⟩, ⟨18446650250148948650, frontNat1494, [frontW12, frontW1, frontW5, frontW29, frontW2, frontW3, frontW6]⟩, ⟨18446744072277895850, frontNat1495, [frontW13, frontW1, frontW6, frontW29, frontW2, frontW3, frontW5]⟩, ⟨13889313184910721216, frontNat1496, [frontW14, frontW2, frontW3, frontW29, frontW1, frontW5, frontW6]⟩, ⟨14757170082422194176, frontNat1497, [frontW17, frontW2, frontW5, frontW29, frontW1, frontW3, frontW6]⟩, ⟨18446687779573189836, frontNat1498, [frontW18, frontW2, frontW5, frontW29, frontW1, frontW3, frontW6]⟩, ⟨18446744072850558156, frontNat1499, [frontW19, frontW2, frontW6, frontW29, frontW1, frontW3, frontW5]⟩, ⟨17361376567555522560, frontNat1500, [frontW21, frontW3, frontW5, frontW29, frontW1, frontW2, frontW6]⟩, ⟨18446744073709486080, frontNat1501, [frontW25, frontW5, frontW6, frontW29, frontW1, frontW2, frontW3]⟩, ⟨18374966859414961920, frontNat397, [frontW4, frontW1, frontW2, frontW3, frontW5, frontW6]⟩, ⟨18374966859414961920, frontNat1502, [frontW4, frontW29, frontW1, frontW2, frontW3, frontW5, frontW6]⟩, ⟨6148914691236517205, frontNat1503, [frontW26, frontW29, frontW2, frontW3, frontW5, frontW6]⟩, ⟨6148914691236517205, frontNat1504, [frontW26, frontW1, frontW29, frontW2, frontW3, frontW5, frontW6]⟩, ⟨3689348814741910323, frontNat1505, [frontW27, frontW29, frontW1, frontW3, frontW5, frontW6]⟩, ⟨3689348814741910323, frontNat1506, [frontW27, frontW2, frontW29, frontW1, frontW3, frontW5, frontW6]⟩, ⟨1085102592571150095, frontNat1507, [frontW28, frontW29, frontW1, frontW2, frontW5, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch77_eq : fullCellBranch77_computed = fullCellBranch77 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch78 : ((fullCellBranch77).take 17).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch79 : (((fullCellBranch77).drop 17).take 9).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch80 : ((fullCellBranch77).drop 26).all (fullCell_f 10) = true := by decide +kernel
lemma fullCellBranch81 : (fullCellBranch77).all (fullCell_f 10) = true :=
  all_first fullCellBranch77 (fullCell_f 10) 17 fullCellBranch78 (all_next fullCellBranch77 (fullCell_f 10) 17 9 fullCellBranch79 (fullCellBranch80))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch82 : (((fullCell_cert_k0).drop 26).take 1).all (fullCell_f 11) = true :=
  expand_refute fullCellMask 17908827804393853149 537916269315698466 fullCell_M fullCell_g 8 (((fullCell_cert_k0).drop 26).take 1) (by decide +kernel) (frontAll fullCellBranch77_eq fullCellBranch81)
def fullCellBranch83_computed : List St := (((fullCell_cert_k0).drop 27).take 1).flatMap (kidsL fullCellMask fullCell_M fullCell_g 10)
def fullCellBranch83 : List St := [⟨47851476196393130, frontNat1379, [frontW96, frontW1, frontW4, frontW2, frontW3, frontW5, frontW6]⟩, ⟨12321755120571230975, frontNat1389, [frontW97, frontW1, frontW4, frontW2, frontW3, frontW5, frontW6]⟩, ⟨57421771435671756, frontNat1399, [frontW98, frontW2, frontW4, frontW1, frontW3, frontW5, frontW6]⟩, ⟨14771750701826559231, frontNat1409, [frontW99, frontW2, frontW4, frontW1, frontW3, frontW5, frontW6]⟩, ⟨67555025218437360, frontNat1419, [frontW100, frontW3, frontW4, frontW1, frontW2, frontW5, frontW6]⟩, ⟨17365863670214553855, frontNat1435, [frontW101, frontW4, frontW1, frontW2, frontW5, frontW6]⟩, ⟨17365863670214553855, frontNat1508, [frontW101, frontW29, frontW4, frontW1, frontW2, frontW5, frontW6]⟩, ⟨71776119077928960, frontNat1449, [frontW102, frontW5, frontW4, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446463698244403455, frontNat1463, [frontW103, frontW5, frontW4, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446744069431296255, frontNat1476, [frontW104, frontW6, frontW4, frontW1, frontW2, frontW3, frontW5]⟩, ⟨12249977906276641280, frontNat1509, [frontW9, frontW1, frontW29, frontW2, frontW3, frontW5, frontW6]⟩, ⟨18422818335611355050, frontNat1510, [frontW10, frontW1, frontW29, frontW2, frontW3, frontW5, frontW6]⟩, ⟨14699973487531969536, frontNat1511, [frontW15, frontW2, frontW29, frontW1, frontW3, frontW5, frontW6]⟩, ⟨18432388630850633676, frontNat1512, [frontW16, frontW2, frontW29, frontW1, frontW3, frontW5, frontW6]⟩, ⟨17294086455919964160, frontNat1513, [frontW20, frontW29, frontW1, frontW2, frontW5, frontW6]⟩, ⟨17294086455919964160, frontNat1514, [frontW20, frontW4, frontW29, frontW1, frontW2, frontW5, frontW6]⟩, ⟨17294086455919964160, frontNat1515, [frontW20, frontW3, frontW29, frontW1, frontW2, frontW5, frontW6]⟩, ⟨18374686483949813760, frontNat1516, [frontW22, frontW5, frontW29, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446742978492890880, frontNat1517, [frontW23, frontW5, frontW29, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446744073692839680, frontNat1518, [frontW24, frontW6, frontW29, frontW1, frontW2, frontW3, frontW5]⟩, ⟨9838263505978427528, frontNat1519, [frontW0, frontW1, frontW2, frontW29, frontW4, frontW3, frontW5, frontW6]⟩, ⟨17216961135462248174, frontNat1520, [frontW7, frontW1, frontW2, frontW29, frontW4, frontW3, frontW5, frontW6]⟩, ⟨11574427654092267680, frontNat1521, [frontW8, frontW1, frontW3, frontW29, frontW4, frontW2, frontW5, frontW6]⟩, ⟨12297641735351828480, frontNat1522, [frontW11, frontW1, frontW5, frontW29, frontW4, frontW2, frontW3, frontW6]⟩, ⟨18446650250148948650, frontNat1523, [frontW12, frontW1, frontW5, frontW29, frontW4, frontW2, frontW3, frontW6]⟩, ⟨18446744072277895850, frontNat1524, [frontW13, frontW1, frontW6, frontW29, frontW4, frontW2, frontW3, frontW5]⟩, ⟨13889313184910721216, frontNat1525, [frontW14, frontW2, frontW3, frontW29, frontW4, frontW1, frontW5, frontW6]⟩, ⟨14757170082422194176, frontNat1526, [frontW17, frontW2, frontW5, frontW29, frontW4, frontW1, frontW3, frontW6]⟩, ⟨18446687779573189836, frontNat1527, [frontW18, frontW2, frontW5, frontW29, frontW4, frontW1, frontW3, frontW6]⟩, ⟨18446744072850558156, frontNat1528, [frontW19, frontW2, frontW6, frontW29, frontW4, frontW1, frontW3, frontW5]⟩, ⟨17361376567555522560, frontNat1529, [frontW21, frontW3, frontW5, frontW29, frontW4, frontW1, frontW2, frontW6]⟩, ⟨18446744073709486080, frontNat1530, [frontW25, frontW5, frontW6, frontW29, frontW4, frontW1, frontW2, frontW3]⟩, ⟨6148914691236517205, frontNat1531, [frontW26, frontW29, frontW4, frontW2, frontW3, frontW5, frontW6]⟩, ⟨6148914691236517205, frontNat1532, [frontW26, frontW1, frontW29, frontW4, frontW2, frontW3, frontW5, frontW6]⟩, ⟨3689348814741910323, frontNat1533, [frontW27, frontW29, frontW4, frontW1, frontW3, frontW5, frontW6]⟩, ⟨3689348814741910323, frontNat1534, [frontW27, frontW2, frontW29, frontW4, frontW1, frontW3, frontW5, frontW6]⟩, ⟨1085102592571150095, frontNat1535, [frontW28, frontW29, frontW4, frontW1, frontW2, frontW5, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch83_eq : fullCellBranch83_computed = fullCellBranch83 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch84 : ((fullCellBranch83).take 23).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch85 : (((fullCellBranch83).drop 23).take 13).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch86 : ((fullCellBranch83).drop 36).all (fullCell_f 10) = true := by decide +kernel
lemma fullCellBranch87 : (fullCellBranch83).all (fullCell_f 10) = true :=
  all_first fullCellBranch83 (fullCell_f 10) 23 fullCellBranch84 (all_next fullCellBranch83 (fullCell_f 10) 23 13 fullCellBranch85 (fullCellBranch86))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch88 : (((fullCell_cert_k0).drop 27).take 1).all (fullCell_f 11) = true :=
  expand_refute fullCellMask 17908827804393853149 537916269315698466 fullCell_M fullCell_g 8 (((fullCell_cert_k0).drop 27).take 1) (by decide +kernel) (frontAll fullCellBranch83_eq fullCellBranch87)
def fullCellBranch89_computed : List St := (((fullCell_cert_k0).drop 28).take 1).flatMap (kidsL fullCellMask fullCell_M fullCell_g 10)
def fullCellBranch89 : List St := [⟨187647121205930, frontNat151, [frontW105, frontW30, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨12297923206033637375, frontNat1543, [frontW106, frontW30, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨225176545447116, frontNat233, [frontW107, frontW30, frontW2, frontW1, frontW3, frontW4, frontW6]⟩, ⟨14757451553104003071, frontNat1560, [frontW108, frontW30, frontW2, frontW1, frontW3, frontW4, frontW6]⟩, ⟨264913582878960, frontNat1570, [frontW109, frontW30, frontW3, frontW1, frontW2, frontW4, frontW6]⟩, ⟨280375465148160, frontNat301, [frontW110, frontW30, frontW4, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18374967954631622655, frontNat1590, [frontW111, frontW30, frontW4, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446744069414649855, frontNat1600, [frontW112, frontW30, frontW6, frontW1, frontW2, frontW3, frontW4]⟩, ⟨9838263505978427528, frontNat461, [frontW0, frontW1, frontW2, frontW30, frontW3, frontW4, frontW6]⟩, ⟨17216961135462248174, frontNat1613, [frontW7, frontW1, frontW2, frontW30, frontW3, frontW4, frontW6]⟩, ⟨11574427654092267680, frontNat1614, [frontW8, frontW1, frontW3, frontW30, frontW2, frontW4, frontW6]⟩, ⟨12249977906276641280, frontNat1615, [frontW9, frontW1, frontW4, frontW30, frontW2, frontW3, frontW6]⟩, ⟨18422818335611355050, frontNat1616, [frontW10, frontW1, frontW4, frontW30, frontW2, frontW3, frontW6]⟩, ⟨18446744072277895850, frontNat1004, [frontW13, frontW1, frontW6, frontW30, frontW2, frontW3, frontW4]⟩, ⟨13889313184910721216, frontNat1617, [frontW14, frontW2, frontW3, frontW30, frontW1, frontW4, frontW6]⟩, ⟨14699973487531969536, frontNat1618, [frontW15, frontW2, frontW4, frontW30, frontW1, frontW3, frontW6]⟩, ⟨18432388630850633676, frontNat1619, [frontW16, frontW2, frontW4, frontW30, frontW1, frontW3, frontW6]⟩, ⟨18446744072850558156, frontNat882, [frontW19, frontW2, frontW6, frontW30, frontW1, frontW3, frontW4]⟩, ⟨17294086455919964160, frontNat1620, [frontW20, frontW4, frontW30, frontW1, frontW2, frontW6]⟩, ⟨17294086455919964160, frontNat1621, [frontW20, frontW3, frontW4, frontW30, frontW1, frontW2, frontW6]⟩, ⟨18446744073692839680, frontNat1622, [frontW24, frontW4, frontW6, frontW30, frontW1, frontW2, frontW3]⟩, ⟨18446462603027742720, frontNat407, [frontW5, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446462603027742720, frontNat1623, [frontW5, frontW30, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨6148914691236517205, frontNat1624, [frontW26, frontW30, frontW2, frontW3, frontW4, frontW6]⟩, ⟨6148914691236517205, frontNat1625, [frontW26, frontW1, frontW30, frontW2, frontW3, frontW4, frontW6]⟩, ⟨3689348814741910323, frontNat1626, [frontW27, frontW30, frontW1, frontW3, frontW4, frontW6]⟩, ⟨3689348814741910323, frontNat1627, [frontW27, frontW2, frontW30, frontW1, frontW3, frontW4, frontW6]⟩, ⟨1085102592571150095, frontNat1628, [frontW28, frontW30, frontW1, frontW2, frontW4, frontW6]⟩, ⟨71777214294589695, frontNat1629, [frontW29, frontW30, frontW1, frontW2, frontW3, frontW6]⟩, ⟨71777214294589695, frontNat1630, [frontW29, frontW4, frontW30, frontW1, frontW2, frontW3, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch89_eq : fullCellBranch89_computed = fullCellBranch89 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch90 : ((fullCellBranch89).take 9).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch91 : (((fullCellBranch89).drop 9).take 10).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch92 : (((fullCellBranch89).drop 19).take 6).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch93 : (((fullCellBranch89).drop 25).take 4).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch94 : ((fullCellBranch89).drop 29).all (fullCell_f 10) = true := by decide +kernel
lemma fullCellBranch95 : (fullCellBranch89).all (fullCell_f 10) = true :=
  all_first fullCellBranch89 (fullCell_f 10) 9 fullCellBranch90 (all_next fullCellBranch89 (fullCell_f 10) 9 10 fullCellBranch91 (all_next fullCellBranch89 (fullCell_f 10) 19 6 fullCellBranch92 (all_next fullCellBranch89 (fullCell_f 10) 25 4 fullCellBranch93 (fullCellBranch94))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch96 : (((fullCell_cert_k0).drop 28).take 1).all (fullCell_f 11) = true :=
  expand_refute fullCellMask 17908827804393853149 537916269315698466 fullCell_M fullCell_g 8 (((fullCell_cert_k0).drop 28).take 1) (by decide +kernel) (frontAll fullCellBranch89_eq fullCellBranch95)
def fullCellBranch97_computed : List St := (((fullCell_cert_k0).drop 29).take 1).flatMap (kidsL fullCellMask fullCell_M fullCell_g 10)
def fullCellBranch97 : List St := [⟨187647121205930, frontNat151, [frontW105, frontW1, frontW5, frontW2, frontW3, frontW4, frontW6]⟩, ⟨187647121205930, frontNat1631, [frontW105, frontW30, frontW1, frontW5, frontW2, frontW3, frontW4, frontW6]⟩, ⟨12297923206033637375, frontNat1543, [frontW106, frontW1, frontW5, frontW2, frontW3, frontW4, frontW6]⟩, ⟨225176545447116, frontNat233, [frontW107, frontW2, frontW5, frontW1, frontW3, frontW4, frontW6]⟩, ⟨225176545447116, frontNat1632, [frontW107, frontW30, frontW2, frontW5, frontW1, frontW3, frontW4, frontW6]⟩, ⟨14757451553104003071, frontNat1560, [frontW108, frontW2, frontW5, frontW1, frontW3, frontW4, frontW6]⟩, ⟨264913582878960, frontNat1570, [frontW109, frontW3, frontW5, frontW1, frontW2, frontW4, frontW6]⟩, ⟨264913582878960, frontNat1633, [frontW109, frontW30, frontW3, frontW5, frontW1, frontW2, frontW4, frontW6]⟩, ⟨280375465148160, frontNat301, [frontW110, frontW4, frontW5, frontW1, frontW2, frontW3, frontW6]⟩, ⟨280375465148160, frontNat1634, [frontW110, frontW30, frontW4, frontW5, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18374967954631622655, frontNat1590, [frontW111, frontW4, frontW5, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446744069414649855, frontNat1600, [frontW112, frontW6, frontW5, frontW1, frontW2, frontW3, frontW4]⟩, ⟨12297641735351828480, frontNat1631, [frontW11, frontW1, frontW30, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446650250148948650, frontNat1635, [frontW12, frontW1, frontW30, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446650250148948650, frontNat1543, [frontW12, frontW5, frontW1, frontW30, frontW2, frontW3, frontW4, frontW6]⟩, ⟨14757170082422194176, frontNat1632, [frontW17, frontW2, frontW30, frontW1, frontW3, frontW4, frontW6]⟩, ⟨18446687779573189836, frontNat1636, [frontW18, frontW2, frontW30, frontW1, frontW3, frontW4, frontW6]⟩, ⟨18446687779573189836, frontNat1560, [frontW18, frontW5, frontW2, frontW30, frontW1, frontW3, frontW4, frontW6]⟩, ⟨17361376567555522560, frontNat1637, [frontW21, frontW3, frontW30, frontW1, frontW2, frontW4, frontW6]⟩, ⟨18374686483949813760, frontNat1634, [frontW22, frontW4, frontW30, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446742978492890880, frontNat1638, [frontW23, frontW4, frontW30, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446742978492890880, frontNat1590, [frontW23, frontW5, frontW4, frontW30, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446744073709486080, frontNat1639, [frontW25, frontW6, frontW30, frontW1, frontW2, frontW3, frontW4]⟩, ⟨18446744073709486080, frontNat1640, [frontW25, frontW5, frontW6, frontW30, frontW1, frontW2, frontW3, frontW4]⟩, ⟨9838263505978427528, frontNat1641, [frontW0, frontW1, frontW2, frontW30, frontW5, frontW3, frontW4, frontW6]⟩, ⟨17216961135462248174, frontNat691, [frontW7, frontW1, frontW2, frontW30, frontW5, frontW3, frontW4, frontW6]⟩, ⟨11574427654092267680, frontNat1642, [frontW8, frontW1, frontW3, frontW30, frontW5, frontW2, frontW4, frontW6]⟩, ⟨12249977906276641280, frontNat1643, [frontW9, frontW1, frontW4, frontW30, frontW5, frontW2, frontW3, frontW6]⟩, ⟨18422818335611355050, frontNat692, [frontW10, frontW1, frontW4, frontW30, frontW5, frontW2, frontW3, frontW6]⟩, ⟨18446744072277895850, frontNat693, [frontW13, frontW1, frontW6, frontW30, frontW5, frontW2, frontW3, frontW4]⟩, ⟨13889313184910721216, frontNat1644, [frontW14, frontW2, frontW3, frontW30, frontW5, frontW1, frontW4, frontW6]⟩, ⟨14699973487531969536, frontNat1645, [frontW15, frontW2, frontW4, frontW30, frontW5, frontW1, frontW3, frontW6]⟩, ⟨18432388630850633676, frontNat1646, [frontW16, frontW2, frontW4, frontW30, frontW5, frontW1, frontW3, frontW6]⟩, ⟨18446744072850558156, frontNat1647, [frontW19, frontW2, frontW6, frontW30, frontW5, frontW1, frontW3, frontW4]⟩, ⟨17294086455919964160, frontNat1648, [frontW20, frontW4, frontW30, frontW5, frontW1, frontW2, frontW6]⟩, ⟨17294086455919964160, frontNat1649, [frontW20, frontW3, frontW4, frontW30, frontW5, frontW1, frontW2, frontW6]⟩, ⟨18446744073692839680, frontNat1650, [frontW24, frontW4, frontW6, frontW30, frontW5, frontW1, frontW2, frontW3]⟩, ⟨6148914691236517205, frontNat1651, [frontW26, frontW30, frontW5, frontW2, frontW3, frontW4, frontW6]⟩, ⟨6148914691236517205, frontNat1652, [frontW26, frontW1, frontW30, frontW5, frontW2, frontW3, frontW4, frontW6]⟩, ⟨3689348814741910323, frontNat1653, [frontW27, frontW30, frontW5, frontW1, frontW3, frontW4, frontW6]⟩, ⟨3689348814741910323, frontNat1654, [frontW27, frontW2, frontW30, frontW5, frontW1, frontW3, frontW4, frontW6]⟩, ⟨1085102592571150095, frontNat1655, [frontW28, frontW30, frontW5, frontW1, frontW2, frontW4, frontW6]⟩, ⟨71777214294589695, frontNat1656, [frontW29, frontW30, frontW5, frontW1, frontW2, frontW3, frontW6]⟩, ⟨71777214294589695, frontNat1657, [frontW29, frontW4, frontW30, frontW5, frontW1, frontW2, frontW3, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch97_eq : fullCellBranch97_computed = fullCellBranch97 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch98 : ((fullCellBranch97).take 12).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch99 : (((fullCellBranch97).drop 12).take 15).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch100 : (((fullCellBranch97).drop 27).take 11).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch101 : ((fullCellBranch97).drop 38).all (fullCell_f 10) = true := by decide +kernel
lemma fullCellBranch102 : (fullCellBranch97).all (fullCell_f 10) = true :=
  all_first fullCellBranch97 (fullCell_f 10) 12 fullCellBranch98 (all_next fullCellBranch97 (fullCell_f 10) 12 15 fullCellBranch99 (all_next fullCellBranch97 (fullCell_f 10) 27 11 fullCellBranch100 (fullCellBranch101)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch103 : (((fullCell_cert_k0).drop 29).take 1).all (fullCell_f 11) = true :=
  expand_refute fullCellMask 17908827804393853149 537916269315698466 fullCell_M fullCell_g 8 (((fullCell_cert_k0).drop 29).take 1) (by decide +kernel) (frontAll fullCellBranch97_eq fullCellBranch102)
def fullCellBranch104_computed : List St := ((fullCell_cert_k0).drop 30).flatMap (kidsL fullCellMask fullCell_M fullCell_g 10)
def fullCellBranch104 : List St := [⟨9838263505978427528, frontNat475, [frontW0, frontW1, frontW2, frontW31, frontW3, frontW4, frontW5]⟩, ⟨17216961135462248174, frontNat808, [frontW7, frontW1, frontW2, frontW31, frontW3, frontW4, frontW5]⟩, ⟨11574427654092267680, frontNat1658, [frontW8, frontW1, frontW3, frontW31, frontW2, frontW4, frontW5]⟩, ⟨12249977906276641280, frontNat1659, [frontW9, frontW1, frontW4, frontW31, frontW2, frontW3, frontW5]⟩, ⟨18422818335611355050, frontNat1660, [frontW10, frontW1, frontW4, frontW31, frontW2, frontW3, frontW5]⟩, ⟨12297641735351828480, frontNat571, [frontW11, frontW1, frontW5, frontW31, frontW2, frontW3, frontW4]⟩, ⟨18446650250148948650, frontNat1004, [frontW12, frontW1, frontW5, frontW31, frontW2, frontW3, frontW4]⟩, ⟨13889313184910721216, frontNat1661, [frontW14, frontW2, frontW3, frontW31, frontW1, frontW4, frontW5]⟩, ⟨14699973487531969536, frontNat1662, [frontW15, frontW2, frontW4, frontW31, frontW1, frontW3, frontW5]⟩, ⟨18432388630850633676, frontNat849, [frontW16, frontW2, frontW4, frontW31, frontW1, frontW3, frontW5]⟩, ⟨14757170082422194176, frontNat771, [frontW17, frontW2, frontW5, frontW31, frontW1, frontW3, frontW4]⟩, ⟨18446687779573189836, frontNat870, [frontW18, frontW2, frontW5, frontW31, frontW1, frontW3, frontW4]⟩, ⟨17294086455919964160, frontNat1663, [frontW20, frontW4, frontW31, frontW1, frontW2, frontW5]⟩, ⟨17294086455919964160, frontNat1664, [frontW20, frontW3, frontW4, frontW31, frontW1, frontW2, frontW5]⟩, ⟨17361376567555522560, frontNat1665, [frontW21, frontW3, frontW5, frontW31, frontW1, frontW2, frontW4]⟩, ⟨18374686483949813760, frontNat1666, [frontW22, frontW4, frontW5, frontW31, frontW1, frontW2, frontW3]⟩, ⟨18446742978492890880, frontNat1052, [frontW23, frontW4, frontW5, frontW31, frontW1, frontW2, frontW3]⟩, ⟨6148914691236517205, frontNat1667, [frontW26, frontW31, frontW2, frontW3, frontW4, frontW5]⟩, ⟨6148914691236517205, frontNat1668, [frontW26, frontW1, frontW31, frontW2, frontW3, frontW4, frontW5]⟩, ⟨3689348814741910323, frontNat260, [frontW27, frontW31, frontW1, frontW3, frontW4, frontW5]⟩, ⟨3689348814741910323, frontNat1342, [frontW27, frontW2, frontW31, frontW1, frontW3, frontW4, frontW5]⟩, ⟨1085102592571150095, frontNat1669, [frontW28, frontW31, frontW1, frontW2, frontW4, frontW5]⟩, ⟨71777214294589695, frontNat1670, [frontW29, frontW31, frontW1, frontW2, frontW3, frontW5]⟩, ⟨71777214294589695, frontNat1671, [frontW29, frontW4, frontW31, frontW1, frontW2, frontW3, frontW5]⟩, ⟨281470681808895, frontNat341, [frontW30, frontW31, frontW1, frontW2, frontW3, frontW4]⟩, ⟨281470681808895, frontNat1639, [frontW30, frontW5, frontW31, frontW1, frontW2, frontW3, frontW4]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch104_eq : fullCellBranch104_computed = fullCellBranch104 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch105 : ((fullCellBranch104).take 17).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch106 : (((fullCellBranch104).drop 17).take 6).all (fullCell_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch107 : ((fullCellBranch104).drop 23).all (fullCell_f 10) = true := by decide +kernel
lemma fullCellBranch108 : (fullCellBranch104).all (fullCell_f 10) = true :=
  all_first fullCellBranch104 (fullCell_f 10) 17 fullCellBranch105 (all_next fullCellBranch104 (fullCell_f 10) 17 6 fullCellBranch106 (fullCellBranch107))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCellBranch109 : ((fullCell_cert_k0).drop 30).all (fullCell_f 11) = true :=
  expand_refute fullCellMask 17908827804393853149 537916269315698466 fullCell_M fullCell_g 8 ((fullCell_cert_k0).drop 30) (by decide +kernel) (frontAll fullCellBranch104_eq fullCellBranch108)
lemma fullCell_cert_s0 : (fullCell_cert_k0).all (fullCell_f 11) = true :=
  all_first fullCell_cert_k0 (fullCell_f 11) 1 fullCellBranch6 (all_next fullCell_cert_k0 (fullCell_f 11) 1 1 fullCellBranch7 (all_next fullCell_cert_k0 (fullCell_f 11) 2 2 fullCellBranch8 (all_next fullCell_cert_k0 (fullCell_f 11) 4 1 fullCellBranch9 (all_next fullCell_cert_k0 (fullCell_f 11) 5 1 fullCellBranch14 (all_next fullCell_cert_k0 (fullCell_f 11) 6 1 fullCellBranch19 (all_next fullCell_cert_k0 (fullCell_f 11) 7 2 fullCellBranch20 (all_next fullCell_cert_k0 (fullCell_f 11) 9 1 fullCellBranch21 (all_next fullCell_cert_k0 (fullCell_f 11) 10 1 fullCellBranch22 (all_next fullCell_cert_k0 (fullCell_f 11) 11 1 fullCellBranch27 (all_next fullCell_cert_k0 (fullCell_f 11) 12 1 fullCellBranch28 (all_next fullCell_cert_k0 (fullCell_f 11) 13 1 fullCellBranch33 (all_next fullCell_cert_k0 (fullCell_f 11) 14 1 fullCellBranch40 (all_next fullCell_cert_k0 (fullCell_f 11) 15 1 fullCellBranch41 (all_next fullCell_cert_k0 (fullCell_f 11) 16 2 fullCellBranch42 (all_next fullCell_cert_k0 (fullCell_f 11) 18 1 fullCellBranch43 (all_next fullCell_cert_k0 (fullCell_f 11) 19 1 fullCellBranch44 (all_next fullCell_cert_k0 (fullCell_f 11) 20 1 fullCellBranch49 (all_next fullCell_cert_k0 (fullCell_f 11) 21 1 fullCellBranch54 (all_next fullCell_cert_k0 (fullCell_f 11) 22 1 fullCellBranch59 (all_next fullCell_cert_k0 (fullCell_f 11) 23 1 fullCellBranch65 (all_next fullCell_cert_k0 (fullCell_f 11) 24 1 fullCellBranch71 (all_next fullCell_cert_k0 (fullCell_f 11) 25 1 fullCellBranch76 (all_next fullCell_cert_k0 (fullCell_f 11) 26 1 fullCellBranch82 (all_next fullCell_cert_k0 (fullCell_f 11) 27 1 fullCellBranch88 (all_next fullCell_cert_k0 (fullCell_f 11) 28 1 fullCellBranch96 (all_next fullCell_cert_k0 (fullCell_f 11) 29 1 fullCellBranch103 (fullCellBranch109)))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullCell_cert_p0 : (fullCell_root).all (fullCell_f 12) = true :=
  expand_refute fullCellMask 17908827804393853149 537916269315698466 fullCell_M fullCell_g 9 (fullCell_root) (by decide +kernel) (frontAll fullCell_cert_k0_eq fullCell_cert_s0)
lemma fullCell_cert : (fullCell_root).all (fullCell_f 12) = true :=
  fullCell_cert_p0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma main_refute : SubRefute fullCellMask 12 :=
  prove_submat (M := fullCellMask) (target := 17908827804393853149) (ngoal := 537916269315698466) (m60 := fullCell_M) (guard := fullCell_g) (binit := fullCell_b) (K := 12) (lanes := fullCell_L) (inpw := fullCell_I) (by decide +kernel) (ball_cons node4294967295 (ball_cons node17361641481138401520 (ball_cons node281470681808895 (ball_cons node12297829382473034410 (ball_cons node18374966859414961920 (ball_cons node6148914691236517205 (ball_cons node3689348814741910323 (ball_cons node252645135 (ball_cons node67555025218437360 (ball_cons node3435973836 (ball_cons node4278255360 (ball_cons node1431655765 (ball_cons node264913582878960 (ball_cons node4042322160 (ball_cons node65535 (ball_cons node858993459 (ball_cons node983055 (ball_cons node15728880 ball_nil)))))))))))))))))) fullCell_cert
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 12)
    (hrep : ∀ p : Fin 6 → Bool, C.eval (List.ofFn p) = f p) : False := by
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

theorem lower : ∀ t : ℕ, HasCircuitSize 6 f t → 13 ≤ t := by
  rintro t ⟨C,hfan,hs,he⟩
  by_contra ht
  exact refute_core C hfan (by omega) he
end CircP
end PEqualNP.Outside.V_meta_130107__k13.Coach007_V_meta_127671
namespace PEqualNP.Outside.V_meta_130107__k13.Proof
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [10]⟩, ⟨.not, [8]⟩, ⟨.or, [12, 1]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [15, 7]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [17, 16]⟩], 18⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 (fun x : Fin 6 → Bool => (17908827804393853149 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness, by simp [FanInTwo, witness], by decide, by decide +kernel⟩
end PEqualNP.Outside.V_meta_130107__k13.Proof

theorem PEqualNP.Outside.V_meta_130107__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17908827804393853149 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17908827804393853149 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130107__k13.Proof.upper, PEqualNP.Outside.V_meta_130107__k13.Coach007_V_meta_127671.lower⟩
