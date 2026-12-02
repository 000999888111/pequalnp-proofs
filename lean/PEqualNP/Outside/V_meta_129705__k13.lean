import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129705__k13.Coach007_V_meta_127671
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

def sampleMask : List ℕ := [0, 0, 0, 918022, 0, 1179666, 0, 274877907008, 0, 0, 16777476, 576460752471196162, 16777488, 33555216, 336, 512, 0, 0, 0, 0, 0, 562949954666514, 274879217744, 2251799814209600, 0, 0, 185401600, 0, 17891328, 34734592, 0, 134217728, 4503685526716423, 2814766947106818, 0, 3377991778828292, 0, 68719476752, 0, 274877906944, 144115205255725312, 144678138029277696, 292057776128, 578712552117108736, 68719476736, 68719476736, 274877906944, 0, 8444318020993024, 0, 0, 0, 0, 7318349394477056, 5629791592251392, 583216151744479232, 149181737673490432, 0, 577586669406912512, 0, 4503599627370496, 144115188109410304, 5629499534213120, 576460752303423488]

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
  if M = 71777214294589695 then [(32,34), (33,49), (5,1), (35,34), (53,49), (33,1), (35,51), (53,52), (33,49)] else
  if M = 18446744069414584320 then [(32,34), (33,49), (48,50), (33,49), (35,34), (53,49), (58,50), (48,49), (35,51), (53,52), (58,59), (48,50)] else
  if M = 18446462603027742720 then [(48,50), (26,24), (58,50), (56,24), (58,59), (56,57)] else
  if M = 18446744073709551615 then [(48,50), (11,9), (32,34), (33,49), (5,1), (32,34), (26,24), (33,49), (58,50), (41,9), (43,34), (53,49), (33,1), (43,34), (56,24), (53,49), (58,59), (41,57), (43,59), (53,52), (33,49), (43,59), (56,57), (53,52)] else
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

def layout71777214294589695 : ChainLayout := ⟨3, 7, [⟨32, 34, 35, 51⟩, ⟨33, 49, 53, 52⟩, ⟨5, 1, 33, 49⟩]⟩

def layout18446744069414584320 : ChainLayout := ⟨4, 15, [⟨32, 34, 35, 51⟩, ⟨33, 49, 53, 52⟩, ⟨48, 50, 58, 59⟩, ⟨33, 49, 48, 50⟩]⟩

def layout18446462603027742720 : ChainLayout := ⟨2, 3, [⟨48, 50, 58, 59⟩, ⟨26, 24, 56, 57⟩]⟩

def layout18446744073709551615 : ChainLayout := ⟨8, 255, [⟨48, 50, 58, 59⟩, ⟨11, 9, 41, 57⟩, ⟨32, 34, 43, 59⟩, ⟨33, 49, 53, 52⟩, ⟨5, 1, 33, 49⟩, ⟨32, 34, 43, 59⟩, ⟨26, 24, 56, 57⟩, ⟨33, 49, 53, 52⟩]⟩

def layouts (M : ℕ) : Option ChainLayout :=
  if M = 71777214294589695 then some layout71777214294589695 else
  if M = 18446744069414584320 then some layout18446744069414584320 else
  if M = 18446462603027742720 then some layout18446462603027742720 else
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

def NM : ℕ := 64
def CELL_FULL : ℕ := 18446744073709551615
def TARGET_FULL : ℕ := 17717723523065117864

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def f (x : Fin 6 → Bool) : Bool := (17717723523065117864 : ℕ).testBit (tableIndex x)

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
lemma node14355442855575552 : SubRefute 14355442855575552 4 :=
  prove_node (M := 14355442855575552) (target := 9288824555307008) (ngoal := 5066618300268544) (m60 := (2 ^ 15 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node23925738092625920 : SubRefute 23925738092625920 4 :=
  prove_node (M := 23925738092625920) (target := 18295877781159936) (ngoal := 5629860311465984) (m60 := (2 ^ 15 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node71776119061217280 : SubRefute 71776119061217280 4 :=
  prove_node (M := 71776119061217280) (target := 63331869759897600) (ngoal := 8444249301319680) (m60 := (2 ^ 16 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node4222189075169280 : SubRefute 4222189075169280 4 :=
  prove_node (M := 4222189075169280) (target := 281522221350912) (ngoal := 3940666853818368) (m60 := (2 ^ 16 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node57421771422302208 : SubRefute 57421771422302208 3 :=
  prove_node (M := 57421771422302208) (target := 54043779643998208) (ngoal := 3377991778304000) (m60 := (2 ^ 16 - 1)) (guard := packedGuard 0) (binit := packedBInit 3 []) (K := 3) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node14355223812243456 : SubRefute 14355223812243456 3 :=
  prove_node (M := 14355223812243456) (target := 9288674231451648) (ngoal := 5066549580791808) (m60 := (2 ^ 4 - 1)) (guard := packedGuard 0) (binit := packedBInit 3 []) (K := 3) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node23925373020405760 : SubRefute 23925373020405760 3 :=
  prove_node (M := 23925373020405760) (target := 18295873486192640) (ngoal := 5629499534213120) (m60 := (2 ^ 4 - 1)) (guard := packedGuard 0) (binit := packedBInit 3 []) (K := 3) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node1095216660480 : SubRefute 1095216660480 2 :=
  prove_node (M := 1095216660480) (target := 734439407616) (ngoal := 360777252864) (m60 := (2 ^ 15 - 1)) (guard := packedGuard 0) (binit := packedBInit 2 []) (K := 2) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node71777214277877760 : SubRefute 71777214277877760 8 :=
  prove_node (M := 71777214277877760) (target := 63332604199305216) (ngoal := 8444610078572544) (m60 := (2 ^ 63 - 1)) (guard := packedGuard 8) (binit := packedBInit 8 [(14355442855575552, 5), (23925738092625920, 5), (71776119061217280, 5), (4222189075169280, 5), (57421771422302208, 4), (14355223812243456, 4), (23925373020405760, 4), (1095216660480, 3)]) (K := 8) (lanes := [(14355442855575552, 5), (23925738092625920, 5), (71776119061217280, 5), (4222189075169280, 5), (57421771422302208, 4), (14355223812243456, 4), (23925373020405760, 4), (1095216660480, 3)]) (ball_cons node14355442855575552 (ball_cons node23925738092625920 (ball_cons node71776119061217280 (ball_cons node4222189075169280 (ball_cons node57421771422302208 (ball_cons node14355223812243456 (ball_cons node23925373020405760 (ball_cons node1095216660480 ball_nil)))))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node4222189076152335 : SubRefute 4222189076152335 6 :=
  prove_node (M := 4222189076152335) (target := 281522221350920) (ngoal := 3940666854801415) (m60 := (2 ^ 55 - 1)) (guard := packedGuard 0) (binit := packedBInit 6 []) (K := 6) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node14355442858917939 : SubRefute 14355442858917939 5 :=
  prove_node (M := 14355442858917939) (target := 9288824557404192) (ngoal := 5066618301513747) (m60 := (2 ^ 63 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node23925738098196565 : SubRefute 23925738098196565 5 :=
  prove_node (M := 23925738098196565) (target := 18295877785354240) (ngoal := 5629860312842325) (m60 := (2 ^ 48 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node71776119077928960 : SubRefute 71776119077928960 5 :=
  prove_node (M := 71776119077928960) (target := 63331869774577664) (ngoal := 8444249303351296) (m60 := (2 ^ 63 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node16711935 : SubRefute 16711935 5 :=
  prove_node (M := 16711935) (target := 14680232) (ngoal := 2031703) (m60 := (2 ^ 60 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node1095216660735 : SubRefute 1095216660735 4 :=
  prove_node (M := 1095216660735) (target := 734439407784) (ngoal := 360777252951) (m60 := (2 ^ 64 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node14355223815585792 : SubRefute 14355223815585792 4 :=
  prove_node (M := 14355223815585792) (target := 9288674233548800) (ngoal := 5066549582036992) (m60 := (2 ^ 15 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

def p71777214294589695_L : List (ℕ × ℕ) := [(71777214277877760, 9), (4222189076152335, 7), (14355442858917939, 6), (23925738098196565, 6), (71776119077928960, 6), (16711935, 6), (1095216660735, 5), (14355442855575552, 5), (14355223815585792, 5)]
def p71777214294589695_M : ℕ := 2 ^ 264 - 1
def p71777214294589695_g : ℕ := 9150170671482912
def p71777214294589695_b : ℕ := 10579883748116705
def p71777214294589695_w0 : ℕ := Nat.lor (Nat.shiftLeft 255 64) 18410715551566397455
def p71777214294589695_w1 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w0 64) 18446744073709551615
def p71777214294589695_w2 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w1 64) 140736414621695
def p71777214294589695_w3 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w2 64) 18446744073709551614
def p71777214294589695_w4 : ℕ := Nat.lor (Nat.shiftLeft 80 64) 11612620236436149285
def p71777214294589695_w5 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w4 64) 725788764777259330
def p71777214294589695_w6 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w5 64) 5809969320832813588
def p71777214294589695_w7 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w6 64) 2668966091765745014
def p71777214294589695_w8 : ℕ := Nat.lor (Nat.shiftLeft 175 64) 6809442824885370890
def p71777214294589695_w9 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w8 64) 17720955308932292285
def p71777214294589695_w10 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w9 64) 96410204640747
def p71777214294589695_w11 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w10 64) 15777777981943806600
def p71777214294589695_w12 : ℕ := Nat.lor (Nat.shiftLeft 175 64) 6820790334640493610
def p71777214294589695_w13 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w12 64) 17720955308932292285
def p71777214294589695_w14 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w13 64) 5810021404827473387
def p71777214294589695_w15 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w14 64) 15777777981943806600
def p71777214294589695_w16 : ℕ := Nat.lor (Nat.shiftLeft 255 64) 18446743798831644687
def p71777214294589695_w17 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w16 64) 18444492291075604480
def p71777214294589695_w18 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w17 64) 140737488347136
def p71777214294589695_w19 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w18 64) 1152912708580933192
def p71777214294589695_w20 : ℕ := Nat.lor (Nat.shiftLeft 106 64) 14570663334766270790
def p71777214294589695_w21 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w20 64) 12439881504491361684
def p71777214294589695_w22 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w21 64) 7695021621671791961
def p71777214294589695_w23 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w22 64) 5092624869781874761
def p71777214294589695_w24 : ℕ := Nat.lor (Nat.shiftLeft 149 64) 3876080578730131465
def p71777214294589695_w25 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w24 64) 6005550113111801856
def p71777214294589695_w26 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w25 64) 82029132472320
def p71777214294589695_w27 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w26 64) 671977526470694400
def p71777214294589695_w28 : ℕ := Nat.lor (Nat.shiftLeft 149 64) 3876080693394889033
def p71777214294589695_w29 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w28 64) 6006489439639360916
def p71777214294589695_w30 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w29 64) 7695044942448389465
def p71777214294589695_w31 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w30 64) 5283667214142330369
def p71777214294589695_w32 : ℕ := Nat.lor (Nat.shiftLeft 255 64) 18446744073707454479
def p71777214294589695_w33 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w32 64) 18446744056529682432
def p71777214294589695_w34 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w33 64) 140737488355327
def p71777214294589695_w35 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w34 64) 18446744073642442900
def p71777214294589695_w36 : ℕ := Nat.lor (Nat.shiftLeft 141 64) 884541862832087432
def p71777214294589695_w37 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w36 64) 15043263426316016152
def p71777214294589695_w38 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w37 64) 10163576000999526817
def p71777214294589695_w39 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w38 64) 9858595536917246080
def p71777214294589695_w40 : ℕ := Nat.lor (Nat.shiftLeft 114 64) 17562202210876522503
def p71777214294589695_w41 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w40 64) 3403480639679234048
def p71777214294589695_w42 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w41 64) 63195557195358
def p71777214294589695_w43 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w42 64) 8588148536762171412
def p71777214294589695_w44 : ℕ := Nat.lor (Nat.shiftLeft 114 64) 17562202210877677959
def p71777214294589695_w45 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w44 64) 3403480649144801816
def p71777214294589695_w46 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w45 64) 10163561654625562206
def p71777214294589695_w47 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w46 64) 8588148536799146004
def p71777214294589695_w48 : ℕ := Nat.lor (Nat.shiftLeft 255 64) 18446744073709551600
def p71777214294589695_w49 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w48 64) 0
def p71777214294589695_w50 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w49 64) 140737488355327
def p71777214294589695_w51 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w50 64) 17293822569102704784
def p71777214294589695_w52 : ℕ := Nat.lor (Nat.shiftLeft 241 64) 17327872504972066319
def p71777214294589695_w53 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w52 64) 2235913536167601120
def p71777214294589695_w54 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w53 64) 17433567165113179710
def p71777214294589695_w55 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w54 64) 1089597947819573714
def p71777214294589695_w56 : ℕ := Nat.lor (Nat.shiftLeft 14 64) 1118871568737485296
def p71777214294589695_w57 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w56 64) 0
def p71777214294589695_w58 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w57 64) 7729926365633
def p71777214294589695_w59 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w58 64) 17293822569102704640
def p71777214294589695_w60 : ℕ := Nat.lor (Nat.shiftLeft 14 64) 1118871568737485311
def p71777214294589695_w61 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w60 64) 2235913536167601120
def p71777214294589695_w62 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w61 64) 17433441887477555649
def p71777214294589695_w63 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w62 64) 18383420516922278210
def p71777214294589695_w64 : ℕ := Nat.lor (Nat.shiftLeft 255 64) 18446744073709551615
def p71777214294589695_w65 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w64 64) 18446744073709551615
def p71777214294589695_w66 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w65 64) 18446603336221196288
def p71777214294589695_w67 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w66 64) 507
def p71777214294589695_w68 : ℕ := Nat.lor (Nat.shiftLeft 254 64) 35747594774757391
def p71777214294589695_w69 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w68 64) 16143135289169280000
def p71777214294589695_w70 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w69 64) 18302768524675784640
def p71777214294589695_w71 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w70 64) 1143923032792236507
def p71777214294589695_w72 : ℕ := Nat.lor (Nat.shiftLeft 1 64) 18410996478934794224
def p71777214294589695_w73 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w72 64) 2303608784540271615
def p71777214294589695_w74 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w73 64) 143974450587500544
def p71777214294589695_w75 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w74 64) 32
def p71777214294589695_w76 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w73 64) 144114089629589440
def p71777214294589695_w77 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w76 64) 1143923032792236064
def p71777214294589695_I : List W := [⟨47851476196393130, p71777214294589695_w3, p71777214294589695_w7, p71777214294589695_w11, p71777214294589695_w15, 262144, 0, 262144⟩, ⟨57421771435671756, p71777214294589695_w19, p71777214294589695_w23, p71777214294589695_w27, p71777214294589695_w31, 285873023225856, 0, 285873023225856⟩, ⟨67555025218437360, p71777214294589695_w35, p71777214294589695_w39, p71777214294589695_w43, p71777214294589695_w47, 64, 0, 64⟩, ⟨71776119077928960, p71777214294589695_w51, p71777214294589695_w55, p71777214294589695_w59, p71777214294589695_w63, 68719476736, 281474993487872, 281543712964608⟩, ⟨71777214277877760, p71777214294589695_w67, p71777214294589695_w71, p71777214294589695_w75, p71777214294589695_w77, 1073741824, 4398046511105, 4399120252929⟩]
def p71777214294589695_root : List St := (p71777214294589695_I.sublists.filter (okRoot p71777214294589695_M p71777214294589695_g p71777214294589695_b 10)).map (fun l => ⟨0, Nat.sub p71777214294589695_b (sumC l), l⟩)
abbrev p71777214294589695_f (k : ℕ) (s : St) : Bool := !noptF 71777214294589695 63332604213985448 8444610080604247 p71777214294589695_M p71777214294589695_g k s.ls s.pz s.ws
def p71777214294589695_cert_k0 : List St := (p71777214294589695_root).flatMap (kidsL 71777214294589695 p71777214294589695_M p71777214294589695_g 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p71777214294589695_cert_s0_p0 : ((p71777214294589695_cert_k0).take 14).all (p71777214294589695_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p71777214294589695_cert_s0_p14 : ((p71777214294589695_cert_k0).drop 14).all (p71777214294589695_f 9) = true := by decide +kernel
lemma p71777214294589695_cert_s0 : (p71777214294589695_cert_k0).all (p71777214294589695_f 9) = true :=
  all_first p71777214294589695_cert_k0 (p71777214294589695_f 9) 14 p71777214294589695_cert_s0_p0 (p71777214294589695_cert_s0_p14)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p71777214294589695_cert_p0 : (p71777214294589695_root).all (p71777214294589695_f 10) = true :=
  expand_refute 71777214294589695 63332604213985448 8444610080604247 p71777214294589695_M p71777214294589695_g 7 (p71777214294589695_root) (by decide +kernel) p71777214294589695_cert_s0
lemma p71777214294589695_cert : (p71777214294589695_root).all (p71777214294589695_f 10) = true :=
  p71777214294589695_cert_p0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node71777214294589695 : SubRefute 71777214294589695 10 :=
  prove_submat (M := 71777214294589695) (target := 63332604213985448) (ngoal := 8444610080604247) (m60 := p71777214294589695_M) (guard := p71777214294589695_g) (binit := p71777214294589695_b) (K := 10) (lanes := p71777214294589695_L) (inpw := p71777214294589695_I) (by decide +kernel) (ball_cons node71777214277877760 (ball_cons node4222189076152335 (ball_cons node14355442858917939 (ball_cons node23925738098196565 (ball_cons node71776119077928960 (ball_cons node16711935 (ball_cons node1095216660735 (ball_cons node14355442855575552 (ball_cons node14355223815585792 ball_nil))))))))) p71777214294589695_cert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node18446462598732840960 : SubRefute 18446462598732840960 7 :=
  prove_node (M := 18446462598732840960) (target := 17717442409052241920) (ngoal := 729020189680599040) (m60 := (2 ^ 60 - 1)) (guard := packedGuard 0) (binit := packedBInit 7 []) (K := 7) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node3689348813882916864 : SubRefute 3689348813882916864 5 :=
  prove_node (M := 3689348813882916864) (target := 3540167007506792448) (ngoal := 149181806376124416) (m60 := (2 ^ 48 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node14757395255531667456 : SubRefute 14757395255531667456 5 :=
  prove_node (M := 14757395255531667456) (target := 14177556511449939968) (ngoal := 579838744081727488) (m60 := (2 ^ 55 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node6148914689804861440 : SubRefute 6148914689804861440 5 :=
  prove_node (M := 6148914689804861440) (target := 6143284829493395456) (ngoal := 5629860311465984) (m60 := (2 ^ 55 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node1085102592318504960 : SubRefute 1085102592318504960 5 :=
  prove_node (M := 1085102592318504960) (target := 360585985085407232) (ngoal := 724516607233097728) (m60 := (2 ^ 60 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node3689292519746568192 : SubRefute 3689292519746568192 4 :=
  prove_node (M := 3689292519746568192) (target := 3540110782089920512) (ngoal := 149181737656647680) (m60 := (2 ^ 15 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node6148820866244280320 : SubRefute 6148820866244280320 4 :=
  prove_node (M := 6148820866244280320) (target := 6143191366710067200) (ngoal := 5629499534213120) (m60 := (2 ^ 12 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

def p18446744069414584320_L : List (ℕ × ℕ) := [(71777214277877760, 9), (18446462598732840960, 8), (3689348813882916864, 6), (14757395255531667456, 6), (6148914689804861440, 6), (1085102592318504960, 6), (3689292519746568192, 5), (14355442855575552, 5), (6148820866244280320, 5)]
def p18446744069414584320_M : ℕ := 2 ^ 219 - 1
def p18446744069414584320_g : ℕ := 9150170671482912
def p18446744069414584320_b : ℕ := 10579883748116641
def p18446744069414584320_w0 : ℕ := Nat.lor (Nat.shiftLeft 133956095 64) 137171041281
def p18446744069414584320_w1 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w0 64) 18374826942817896444
def p18446744069414584320_w2 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w1 64) 144115188073759546
def p18446744069414584320_w3 : ℕ := Nat.lor (Nat.shiftLeft 111366568 64) 15306104671727690577
def p18446744069414584320_w4 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w3 64) 12165465269745829539
def p18446744069414584320_w5 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w4 64) 5884186465782105514
def p18446744069414584320_w6 : ℕ := Nat.lor (Nat.shiftLeft 22806615 64) 23353973760
def p18446744069414584320_w7 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w6 64) 6269034595768861020
def p18446744069414584320_w8 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w7 64) 24536245327626768
def p18446744069414584320_w9 : ℕ := Nat.lor (Nat.shiftLeft 23023703 64) 15306104581264596816
def p18446744069414584320_w10 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w9 64) 6328707518465655135
def p18446744069414584320_w11 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w10 64) 5789143768363599504
def p18446744069414584320_w12 : ℕ := Nat.lor (Nat.shiftLeft 134217216 64) 35958565713215489
def p18446744069414584320_w13 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w12 64) 18446603336758065152
def p18446744069414584320_w14 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w13 64) 143834261781218640
def p18446744069414584320_w15 : ℕ := Nat.lor (Nat.shiftLeft 81161013 64) 11154684772556265067
def p18446744069414584320_w16 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w15 64) 3862625471402978518
def p18446744069414584320_w17 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w16 64) 7725250942805957973
def p18446744069414584320_w18 : ℕ := Nat.lor (Nat.shiftLeft 53056512 64) 14214540653756416
def p18446744069414584320_w19 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w18 64) 14584062968521445376
def p18446744069414584320_w20 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w19 64) 56858162191400960
def p18446744069414584320_w21 : ℕ := Nat.lor (Nat.shiftLeft 53056821 64) 11147155288150562410
def p18446744069414584320_w22 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w21 64) 14584148071687804118
def p18446744069414584320_w23 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w22 64) 7695133005407541253
def p18446744069414584320_w24 : ℕ := Nat.lor (Nat.shiftLeft 134217727 64) 18410715414129540097
def p18446744069414584320_w25 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w24 64) 18446744073172680704
def p18446744069414584320_w26 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w25 64) 144114638320042528
def p18446744069414584320_w27 : ℕ := Nat.lor (Nat.shiftLeft 18385990 64) 2526951242973911180
def p18446744069414584320_w28 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w27 64) 5053902485947822360
def p18446744069414584320_w29 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w28 64) 10107804971895644672
def p18446744069414584320_w30 : ℕ := Nat.lor (Nat.shiftLeft 115831737 64) 15888699603974808577
def p18446744069414584320_w31 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w30 64) 13392841587298402304
def p18446744069414584320_w32 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w31 64) 124372907043323936
def p18446744069414584320_w33 : ℕ := Nat.lor (Nat.shiftLeft 115831737 64) 15893635036793988237
def p18446744069414584320_w34 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w33 64) 13392841587371946264
def p18446744069414584320_w35 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w34 64) 10212436147662250016
def p18446744069414584320_w36 : ℕ := Nat.lor (Nat.shiftLeft 134217727 64) 18446743936270598145
def p18446744069414584320_w37 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w36 64) 18446744073709551615
def p18446744069414584320_w38 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w37 64) 18302628885633696832
def p18446744069414584320_w39 : ℕ := Nat.lor (Nat.shiftLeft 100860288 64) 13862132532885455617
def p18446744069414584320_w40 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w39 64) 9277520992061359619
def p18446744069414584320_w41 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w40 64) 108297910413165568
def p18446744069414584320_w42 : ℕ := Nat.lor (Nat.shiftLeft 33357439 64) 4584611506666078208
def p18446744069414584320_w43 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w42 64) 9169223081648191996
def p18446744069414584320_w44 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w43 64) 18302628885633695808
def p18446744069414584320_w45 : ℕ := Nat.lor (Nat.shiftLeft 33357439 64) 4584611609947013888
def p18446744069414584320_w46 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w45 64) 9169223081648191996
def p18446744069414584320_w47 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w46 64) 18410926796046860352
def p18446744069414584320_w48 : ℕ := Nat.lor (Nat.shiftLeft 134217727 64) 18446744073709551614
def p18446744069414584320_w49 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w48 64) 0
def p18446744069414584320_w50 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w49 64) 3812
def p18446744069414584320_w51 : ℕ := Nat.lor (Nat.shiftLeft 132379128 64) 18194048949412160497
def p18446744069414584320_w52 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w51 64) 17941353825114769379
def p18446744069414584320_w53 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w52 64) 17435963576519987182
def p18446744069414584320_w54 : ℕ := Nat.lor (Nat.shiftLeft 1838599 64) 252695124297391118
def p18446744069414584320_w55 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w54 64) 0
def p18446744069414584320_w56 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w55 64) 0
def p18446744069414584320_w57 : ℕ := Nat.lor (Nat.shiftLeft 1838599 64) 252695124297391119
def p18446744069414584320_w58 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w57 64) 17941353825114769379
def p18446744069414584320_w59 : ℕ := Nat.lor (Nat.shiftLeft p18446744069414584320_w58 64) 17435963576519983370
def p18446744069414584320_I : List W := [⟨12297829379609722880, p18446744069414584320_w2, p18446744069414584320_w5, p18446744069414584320_w8, p18446744069414584320_w11, 281474993487872, 0, 281474993487872⟩, ⟨14757395255531667456, p18446744069414584320_w14, p18446744069414584320_w17, p18446744069414584320_w20, p18446744069414584320_w23, 4466765991936, 262144, 4466766254080⟩, ⟨17361641477096079360, p18446744069414584320_w26, p18446744069414584320_w29, p18446744069414584320_w32, p18446744069414584320_w35, 1073741824, 0, 1073741824⟩, ⟨18374966855136706560, p18446744069414584320_w38, p18446744069414584320_w41, p18446744069414584320_w44, p18446744069414584320_w47, 4398046511105, 0, 4398046511105⟩, ⟨18446462598732840960, p18446744069414584320_w50, p18446744069414584320_w53, p18446744069414584320_w56, p18446744069414584320_w59, 0, 281543696187456, 281543696187456⟩]
def p18446744069414584320_root : List St := (p18446744069414584320_I.sublists.filter (okRoot p18446744069414584320_M p18446744069414584320_g p18446744069414584320_b 10)).map (fun l => ⟨0, Nat.sub p18446744069414584320_b (sumC l), l⟩)
abbrev p18446744069414584320_f (k : ℕ) (s : St) : Bool := !noptF 18446744069414584320 17717723518956732416 729020550457851904 p18446744069414584320_M p18446744069414584320_g k s.ls s.pz s.ws
def p18446744069414584320_cert_k0 : List St := (p18446744069414584320_root).flatMap (kidsL 18446744069414584320 p18446744069414584320_M p18446744069414584320_g 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744069414584320_cert_s0_p0 : ((p18446744069414584320_cert_k0).take 6).all (p18446744069414584320_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744069414584320_cert_s0_p6 : (((p18446744069414584320_cert_k0).drop 6).take 6).all (p18446744069414584320_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744069414584320_cert_s0_p12 : (((p18446744069414584320_cert_k0).drop 12).take 4).all (p18446744069414584320_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744069414584320_cert_s0_p16 : ((p18446744069414584320_cert_k0).drop 16).all (p18446744069414584320_f 9) = true := by decide +kernel
lemma p18446744069414584320_cert_s0 : (p18446744069414584320_cert_k0).all (p18446744069414584320_f 9) = true :=
  all_first p18446744069414584320_cert_k0 (p18446744069414584320_f 9) 6 p18446744069414584320_cert_s0_p0 (all_next p18446744069414584320_cert_k0 (p18446744069414584320_f 9) 6 6 p18446744069414584320_cert_s0_p6 (all_next p18446744069414584320_cert_k0 (p18446744069414584320_f 9) 12 4 p18446744069414584320_cert_s0_p12 (p18446744069414584320_cert_s0_p16)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744069414584320_cert_p0 : (p18446744069414584320_root).all (p18446744069414584320_f 10) = true :=
  expand_refute 18446744069414584320 17717723518956732416 729020550457851904 p18446744069414584320_M p18446744069414584320_g 7 (p18446744069414584320_root) (by decide +kernel) p18446744069414584320_cert_s0
lemma p18446744069414584320_cert : (p18446744069414584320_root).all (p18446744069414584320_f 10) = true :=
  p18446744069414584320_cert_p0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node18446744069414584320 : SubRefute 18446744069414584320 10 :=
  prove_submat (M := 18446744069414584320) (target := 17717723518956732416) (ngoal := 729020550457851904) (m60 := p18446744069414584320_M) (guard := p18446744069414584320_g) (binit := p18446744069414584320_b) (K := 10) (lanes := p18446744069414584320_L) (inpw := p18446744069414584320_I) (by decide +kernel) (ball_cons node71777214277877760 (ball_cons node18446462598732840960 (ball_cons node3689348813882916864 (ball_cons node14757395255531667456 (ball_cons node6148914689804861440 (ball_cons node1085102592318504960 (ball_cons node3689292519746568192 (ball_cons node14355442855575552 (ball_cons node6148820866244280320 ball_nil))))))))) p18446744069414584320_cert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node6148820867675914240 : SubRefute 6148820867675914240 6 :=
  prove_node (M := 6148820867675914240) (target := 6143191368123547648) (ngoal := 5629499552366592) (m60 := (2 ^ 60 - 1)) (guard := packedGuard 0) (binit := packedBInit 6 []) (K := 6) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node4294901760 : SubRefute 4294901760 6 :=
  prove_node (M := 4294901760) (target := 4108320768) (ngoal := 186580992) (m60 := (2 ^ 64 - 1)) (guard := packedGuard 0) (binit := packedBInit 6 []) (K := 6) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node3689292520605548544 : SubRefute 3689292520605548544 5 :=
  prove_node (M := 3689292520605548544) (target := 3540110782897324032) (ngoal := 149181737708224512) (m60 := (2 ^ 64 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node1085086035472220160 : SubRefute 1085086035472220160 5 :=
  prove_node (M := 1085086035472220160) (target := 360569445233459200) (ngoal := 724516590238760960) (m60 := (2 ^ 48 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node18446462603027742720 : SubRefute 18446462603027742720 9 :=
  prove_node (M := 18446462603027742720) (target := 17717442413160562688) (ngoal := 729020189867180032) (m60 := (2 ^ 258 - 1)) (guard := packedGuard 9) (binit := packedBInit 9 [(18446462598732840960, 8), (6148820867675914240, 7), (4294901760, 7), (3689292520605548544, 6), (71776119077928960, 6), (1085086035472220160, 6), (3689292519746568192, 5), (14355223815585792, 5), (6148820866244280320, 5)]) (K := 9) (lanes := [(18446462598732840960, 8), (6148820867675914240, 7), (4294901760, 7), (3689292520605548544, 6), (71776119077928960, 6), (1085086035472220160, 6), (3689292519746568192, 5), (14355223815585792, 5), (6148820866244280320, 5)]) (ball_cons node18446462598732840960 (ball_cons node6148820867675914240 (ball_cons node4294901760 (ball_cons node3689292520605548544 (ball_cons node71776119077928960 (ball_cons node1085086035472220160 (ball_cons node3689292519746568192 (ball_cons node14355223815585792 (ball_cons node6148820866244280320 ball_nil))))))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node3435973836 : SubRefute 3435973836 5 :=
  prove_node (M := 3435973836) (target := 3300969608) (ngoal := 135004228) (m60 := (2 ^ 55 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node4294967295 : SubRefute 4294967295 8 :=
  prove_node (M := 4294967295) (target := 4108385448) (ngoal := 186581847) (m60 := (2 ^ 255 - 1)) (guard := packedGuard 2) (binit := packedBInit 8 [(4294901760, 7), (3435973836, 6)]) (K := 8) (lanes := [(4294901760, 7), (3435973836, 6)]) (ball_cons node4294901760 (ball_cons node3435973836 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node1085102592571150095 : SubRefute 1085102592571150095 7 :=
  prove_node (M := 1085102592571150095) (target := 360585985152519176) (ngoal := 724516607418630919) (m60 := (2 ^ 252 - 1)) (guard := packedGuard 0) (binit := packedBInit 7 []) (K := 7) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node6148914691236517205 : SubRefute 6148914691236517205 7 :=
  prove_node (M := 6148914691236517205) (target := 6143284830906897408) (ngoal := 5629860329619797) (m60 := (2 ^ 252 - 1)) (guard := packedGuard 0) (binit := packedBInit 7 []) (K := 7) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node3689348814741910323 : SubRefute 3689348814741910323 6 :=
  prove_node (M := 3689348814741910323) (target := 3540167008314208288) (ngoal := 149181806427702035) (m60 := (2 ^ 252 - 1)) (guard := packedGuard 0) (binit := packedBInit 6 []) (K := 6) (lanes := []) ball_nil (by decide +kernel)

def p18446744073709551615_L : List (ℕ × ℕ) := [(71777214294589695, 11), (18446744069414584320, 11), (18446462603027742720, 10), (4294967295, 9), (71777214277877760, 9), (1085102592571150095, 8), (6148914691236517205, 8), (18446462598732840960, 8), (3689348814741910323, 7)]
def p18446744073709551615_M : ℕ := 2 ^ 151 - 1
def p18446744073709551615_g : ℕ := 9150170671482912
def p18446744073709551615_b : ℕ := 10575416965081185
def p18446744073709551615_w0 : ℕ := Nat.lor (Nat.shiftLeft 6684784 64) 8073609429088436252
def p18446744073709551615_w1 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w0 64) 2289956784174972570
def p18446744073709551615_w2 : ℕ := Nat.lor (Nat.shiftLeft 2525776 64) 3837977352976829720
def p18446744073709551615_w3 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w2 64) 1496900974709021338
def p18446744073709551615_w4 : ℕ := Nat.lor (Nat.shiftLeft 4194336 64) 4613938842859339780
def p18446744073709551615_w5 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w4 64) 793055809470211072
def p18446744073709551615_w6 : ℕ := Nat.lor (Nat.shiftLeft 4229664 64) 4992245609607073028
def p18446744073709551615_w7 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w6 64) 793055809474470912
def p18446744073709551615_w8 : ℕ := Nat.lor (Nat.shiftLeft 7925887 64) 9228931852692623359
def p18446744073709551615_w9 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w8 64) 16174695637766710594
def p18446744073709551615_w10 : ℕ := Nat.lor (Nat.shiftLeft 2678871 64) 11967122626511899038
def p18446744073709551615_w11 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w10 64) 13839574970149446949
def p18446744073709551615_w12 : ℕ := Nat.lor (Nat.shiftLeft 5247016 64) 1633
def p18446744073709551615_w13 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w12 64) 2335120667617263682
def p18446744073709551615_w14 : ℕ := Nat.lor (Nat.shiftLeft 5247016 64) 2738190773819278945
def p18446744073709551615_w15 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w14 64) 2335120667617263719
def p18446744073709551615_w16 : ℕ := Nat.lor (Nat.shiftLeft 4128895 64) 17301704830524321823
def p18446744073709551615_w17 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w16 64) 18446726549178189840
def p18446744073709551615_w18 : ℕ := Nat.lor (Nat.shiftLeft 1115178 64) 5232198583889043463
def p18446744073709551615_w19 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w18 64) 7572961165383827456
def p18446744073709551615_w20 : ℕ := Nat.lor (Nat.shiftLeft 3014741 64) 12682136550676221976
def p18446744073709551615_w21 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w20 64) 10873765383794362384
def p18446744073709551615_w22 : ℕ := Nat.lor (Nat.shiftLeft 3015765 64) 13294766854717165592
def p18446744073709551615_w23 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w22 64) 10873765383794362384
def p18446744073709551615_w24 : ℕ := Nat.lor (Nat.shiftLeft 4194176 64) 9006099744161760
def p18446744073709551615_w25 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w24 64) 36028728306263874
def p18446744073709551615_w26 : ℕ := Nat.lor (Nat.shiftLeft 2529600 64) 612427977510432
def p18446744073709551615_w27 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w26 64) 29114380782617154
def p18446744073709551615_w28 : ℕ := Nat.lor (Nat.shiftLeft 1664640 64) 8393671766651328
def p18446744073709551615_w29 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w28 64) 6914347590755584
def p18446744073709551615_w30 : ℕ := Nat.lor (Nat.shiftLeft 1664704 64) 8393671766651328
def p18446744073709551615_w31 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w30 64) 6914347657864448
def p18446744073709551615_w32 : ℕ := Nat.lor (Nat.shiftLeft 4194303 64) 18437736874455859199
def p18446744073709551615_w33 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w32 64) 18410715276703811905
def p18446744073709551615_w34 : ℕ := Nat.lor (Nat.shiftLeft 4186108 64) 18402609786124206041
def p18446744073709551615_w35 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w34 64) 11386311808525519305
def p18446744073709551615_w36 : ℕ := Nat.lor (Nat.shiftLeft 8195 64) 36028797018996774
def p18446744073709551615_w37 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w36 64) 7025615418697973760
def p18446744073709551615_w38 : ℕ := Nat.lor (Nat.shiftLeft 8195 64) 36930505706340390
def p18446744073709551615_w39 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w38 64) 7026827369217654920
def p18446744073709551615_w40 : ℕ := Nat.lor (Nat.shiftLeft 4194303 64) 18446744073708503040
def p18446744073709551615_w41 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w40 64) 16777133
def p18446744073709551615_w42 : ℕ := Nat.lor (Nat.shiftLeft 4058751 64) 9196340399394783250
def p18446744073709551615_w43 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w42 64) 1152930335076363693
def p18446744073709551615_w44 : ℕ := Nat.lor (Nat.shiftLeft 135552 64) 9250403674313719808
def p18446744073709551615_w45 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w44 64) 20992
def p18446744073709551615_w46 : ℕ := Nat.lor (Nat.shiftLeft 135552 64) 9250403674313719826
def p18446744073709551615_w47 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w46 64) 1152930335059628544
def p18446744073709551615_I : List W := [⟨12297829382473034410, p18446744073709551615_w1, p18446744073709551615_w3, p18446744073709551615_w5, p18446744073709551615_w7, 68719476736, 0, 68719476736⟩, ⟨14757395258967641292, p18446744073709551615_w9, p18446744073709551615_w11, p18446744073709551615_w13, p18446744073709551615_w15, 281474976710656, 0, 281474976710656⟩, ⟨17361641481138401520, p18446744073709551615_w17, p18446744073709551615_w19, p18446744073709551615_w21, p18446744073709551615_w23, 1073741824, 0, 1073741824⟩, ⟨18374966859414961920, p18446744073709551615_w25, p18446744073709551615_w27, p18446744073709551615_w29, p18446744073709551615_w31, 16777217, 0, 16777217⟩, ⟨18446462603027742720, p18446744073709551615_w33, p18446744073709551615_w35, p18446744073709551615_w37, p18446744073709551615_w39, 0, 4398046515200, 4398046515200⟩, ⟨18446744069414584320, p18446744073709551615_w41, p18446744073709551615_w43, p18446744073709551615_w45, p18446744073709551615_w47, 262144, 4398063288384, 4398063550528⟩]
def p18446744073709551615_root : List St := (p18446744073709551615_I.sublists.filter (okRoot p18446744073709551615_M p18446744073709551615_g p18446744073709551615_b 12)).map (fun l => ⟨0, Nat.sub p18446744073709551615_b (sumC l), l⟩)
abbrev p18446744073709551615_f (k : ℕ) (s : St) : Bool := !noptF 18446744073709551615 17717723523065117864 729020550644433751 p18446744073709551615_M p18446744073709551615_g k s.ls s.pz s.ws
theorem frontAll {x y : List St} {f : St → Bool} (h : x = y) (ha : y.all f = true) : x.all f = true := h.symm ▸ ha
def frontNat0 : ℕ := Nat.lor (Nat.shiftLeft 6291568 64) 845109977939996
def frontNat1 : ℕ := Nat.lor (Nat.shiftLeft frontNat0 64) 18031493538653186
def frontNat2 : ℕ := Nat.lor (Nat.shiftLeft 2130000 64) 2594917884384250136
def frontNat3 : ℕ := Nat.lor (Nat.shiftLeft frontNat2 64) 13194678829056
def frontNat4 : ℕ := Nat.lor (Nat.shiftLeft 4194336 64) 612032839684
def frontNat5 : ℕ := Nat.lor (Nat.shiftLeft frontNat4 64) 18018298859889666
def frontNat6 : ℕ := Nat.lor (Nat.shiftLeft 4227104 64) 2594073998471989508
def frontNat7 : ℕ := Nat.lor (Nat.shiftLeft frontNat6 64) 18018298859955202
def frontW0 : W := ⟨9838263505978427528, frontNat1, frontNat3, frontNat5, frontNat7, 281543696187392, 0, 281543696187392⟩
def frontNat8 : ℕ := Nat.lor (Nat.shiftLeft 6684784 64) 8073609429088436252
def frontNat9 : ℕ := Nat.lor (Nat.shiftLeft frontNat8 64) 2289956784174972570
def frontNat10 : ℕ := Nat.lor (Nat.shiftLeft 2525776 64) 3837977352976829720
def frontNat11 : ℕ := Nat.lor (Nat.shiftLeft frontNat10 64) 1496900974709021338
def frontNat12 : ℕ := Nat.lor (Nat.shiftLeft 4194336 64) 4613938842859339780
def frontNat13 : ℕ := Nat.lor (Nat.shiftLeft frontNat12 64) 793055809470211072
def frontNat14 : ℕ := Nat.lor (Nat.shiftLeft 4229664 64) 4992245609607073028
def frontNat15 : ℕ := Nat.lor (Nat.shiftLeft frontNat14 64) 793055809474470912
def frontW1 : W := ⟨12297829382473034410, frontNat9, frontNat11, frontNat13, frontNat15, 68719476736, 0, 68719476736⟩
def frontNat16 : ℕ := Nat.lor (Nat.shiftLeft 7925887 64) 9228931852692623359
def frontNat17 : ℕ := Nat.lor (Nat.shiftLeft frontNat16 64) 16174695637766710594
def frontNat18 : ℕ := Nat.lor (Nat.shiftLeft 2678871 64) 11967122626511899038
def frontNat19 : ℕ := Nat.lor (Nat.shiftLeft frontNat18 64) 13839574970149446949
def frontNat20 : ℕ := Nat.lor (Nat.shiftLeft 5247016 64) 1633
def frontNat21 : ℕ := Nat.lor (Nat.shiftLeft frontNat20 64) 2335120667617263682
def frontNat22 : ℕ := Nat.lor (Nat.shiftLeft 5247016 64) 2738190773819278945
def frontNat23 : ℕ := Nat.lor (Nat.shiftLeft frontNat22 64) 2335120667617263719
def frontW2 : W := ⟨14757395258967641292, frontNat17, frontNat19, frontNat21, frontNat23, 281474976710656, 0, 281474976710656⟩
def frontNat24 : ℕ := Nat.lor (Nat.shiftLeft 4128895 64) 17301704830524321823
def frontNat25 : ℕ := Nat.lor (Nat.shiftLeft frontNat24 64) 18446726549178189840
def frontNat26 : ℕ := Nat.lor (Nat.shiftLeft 1115178 64) 5232198583889043463
def frontNat27 : ℕ := Nat.lor (Nat.shiftLeft frontNat26 64) 7572961165383827456
def frontNat28 : ℕ := Nat.lor (Nat.shiftLeft 3014741 64) 12682136550676221976
def frontNat29 : ℕ := Nat.lor (Nat.shiftLeft frontNat28 64) 10873765383794362384
def frontNat30 : ℕ := Nat.lor (Nat.shiftLeft 3015765 64) 13294766854717165592
def frontNat31 : ℕ := Nat.lor (Nat.shiftLeft frontNat30 64) 10873765383794362384
def frontW3 : W := ⟨17361641481138401520, frontNat25, frontNat27, frontNat29, frontNat31, 1073741824, 0, 1073741824⟩
def frontNat32 : ℕ := Nat.lor (Nat.shiftLeft 4194176 64) 9006099744161760
def frontNat33 : ℕ := Nat.lor (Nat.shiftLeft frontNat32 64) 36028728306263874
def frontNat34 : ℕ := Nat.lor (Nat.shiftLeft 2529600 64) 612427977510432
def frontNat35 : ℕ := Nat.lor (Nat.shiftLeft frontNat34 64) 29114380782617154
def frontNat36 : ℕ := Nat.lor (Nat.shiftLeft 1664640 64) 8393671766651328
def frontNat37 : ℕ := Nat.lor (Nat.shiftLeft frontNat36 64) 6914347590755584
def frontNat38 : ℕ := Nat.lor (Nat.shiftLeft 1664704 64) 8393671766651328
def frontNat39 : ℕ := Nat.lor (Nat.shiftLeft frontNat38 64) 6914347657864448
def frontW4 : W := ⟨18374966859414961920, frontNat33, frontNat35, frontNat37, frontNat39, 16777217, 0, 16777217⟩
def frontNat40 : ℕ := Nat.lor (Nat.shiftLeft 4194303 64) 18437736874455859199
def frontNat41 : ℕ := Nat.lor (Nat.shiftLeft frontNat40 64) 18410715276703811905
def frontNat42 : ℕ := Nat.lor (Nat.shiftLeft 4186108 64) 18402609786124206041
def frontNat43 : ℕ := Nat.lor (Nat.shiftLeft frontNat42 64) 11386311808525519305
def frontNat44 : ℕ := Nat.lor (Nat.shiftLeft 8195 64) 36028797018996774
def frontNat45 : ℕ := Nat.lor (Nat.shiftLeft frontNat44 64) 7025615418697973760
def frontNat46 : ℕ := Nat.lor (Nat.shiftLeft 8195 64) 36930505706340390
def frontNat47 : ℕ := Nat.lor (Nat.shiftLeft frontNat46 64) 7026827369217654920
def frontW5 : W := ⟨18446462603027742720, frontNat41, frontNat43, frontNat45, frontNat47, 0, 4398046515200, 4398046515200⟩
def frontNat48 : ℕ := Nat.lor (Nat.shiftLeft 4194303 64) 18446744073708503040
def frontNat49 : ℕ := Nat.lor (Nat.shiftLeft frontNat48 64) 16777133
def frontNat50 : ℕ := Nat.lor (Nat.shiftLeft 4058751 64) 9196340399394783250
def frontNat51 : ℕ := Nat.lor (Nat.shiftLeft frontNat50 64) 1152930335076363693
def frontNat52 : ℕ := Nat.lor (Nat.shiftLeft 135552 64) 9250403674313719808
def frontNat53 : ℕ := Nat.lor (Nat.shiftLeft frontNat52 64) 20992
def frontNat54 : ℕ := Nat.lor (Nat.shiftLeft 135552 64) 9250403674313719826
def frontNat55 : ℕ := Nat.lor (Nat.shiftLeft frontNat54 64) 1152930335059628544
def frontW6 : W := ⟨18446744069414584320, frontNat49, frontNat51, frontNat53, frontNat55, 262144, 4398063288384, 4398063550528⟩
def frontNat56 : ℕ := Nat.lor (Nat.shiftLeft 8319103 64) 17301696171803119615
def frontNat57 : ℕ := Nat.lor (Nat.shiftLeft frontNat56 64) 18446620928403029978
def frontNat58 : ℕ := Nat.lor (Nat.shiftLeft 3074647 64) 13210182095104478622
def frontNat59 : ℕ := Nat.lor (Nat.shiftLeft frontNat58 64) 15336462750179639231
def frontNat60 : ℕ := Nat.lor (Nat.shiftLeft 5247016 64) 4613938230558065249
def frontNat61 : ℕ := Nat.lor (Nat.shiftLeft frontNat60 64) 3110158178227585088
def frontNat62 : ℕ := Nat.lor (Nat.shiftLeft 5249576 64) 5136362384417489505
def frontNat63 : ℕ := Nat.lor (Nat.shiftLeft frontNat62 64) 3110158178231779429
def frontW7 : W := ⟨17216961135462248174, frontNat57, frontNat59, frontNat61, frontNat63, 0, 0, 0⟩
def frontNat64 : ℕ := Nat.lor (Nat.shiftLeft 2490480 64) 8072703294135304220
def frontNat65 : ℕ := Nat.lor (Nat.shiftLeft frontNat64 64) 2289939740684224528
def frontW8 : W := ⟨11574427654092267680, frontNat65, 0, frontNat65, frontNat65, 69793218560, 0, 69793218560⟩
def frontNat66 : ℕ := Nat.lor (Nat.shiftLeft 8323199 64) 17302610965477453855
def frontNat67 : ℕ := Nat.lor (Nat.shiftLeft frontNat66 64) 18446743592668937882
def frontNat68 : ℕ := Nat.lor (Nat.shiftLeft 3640954 64) 9070175936865873183
def frontNat69 : ℕ := Nat.lor (Nat.shiftLeft frontNat68 64) 9069862140092848794
def frontNat70 : ℕ := Nat.lor (Nat.shiftLeft 4718597 64) 9223372082220388352
def frontNat71 : ℕ := Nat.lor (Nat.shiftLeft frontNat70 64) 9376881452580348928
def frontNat72 : ℕ := Nat.lor (Nat.shiftLeft 4754949 64) 10214309135829196032
def frontNat73 : ℕ := Nat.lor (Nat.shiftLeft frontNat72 64) 9376881452584608768
def frontW9 : W := ⟨18085043209519168250, frontNat67, frontNat69, frontNat71, frontNat73, 0, 0, 0⟩
def frontNat74 : ℕ := Nat.lor (Nat.shiftLeft 8388592 64) 8079457731436609532
def frontNat75 : ℕ := Nat.lor (Nat.shiftLeft frontNat74 64) 2305843009213693914
def frontNat76 : ℕ := Nat.lor (Nat.shiftLeft 2530128 64) 3837978452488474424
def frontNat77 : ℕ := Nat.lor (Nat.shiftLeft frontNat76 64) 1506295614373616346
def frontNat78 : ℕ := Nat.lor (Nat.shiftLeft 5858464 64) 4619781647649353924
def frontNat79 : ℕ := Nat.lor (Nat.shiftLeft frontNat78 64) 799547394840077568
def frontNat80 : ℕ := Nat.lor (Nat.shiftLeft 5858464 64) 4998084016350572740
def frontNat81 : ℕ := Nat.lor (Nat.shiftLeft frontNat80 64) 799547394840077568
def frontW10 : W := ⟨18422818335611355050, frontNat75, frontNat77, frontNat79, frontNat81, 0, 0, 0⟩
def frontNat82 : ℕ := Nat.lor (Nat.shiftLeft 2490480 64) 8070450532248944668
def frontNat83 : ℕ := Nat.lor (Nat.shiftLeft frontNat82 64) 2269814212203677696
def frontNat84 : ℕ := Nat.lor (Nat.shiftLeft 2525776 64) 3837968556814568728
def frontNat85 : ℕ := Nat.lor (Nat.shiftLeft frontNat84 64) 1442293178802079880
def frontNat86 : ℕ := Nat.lor (Nat.shiftLeft 32 64) 4611686018427551748
def frontNat87 : ℕ := Nat.lor (Nat.shiftLeft frontNat86 64) 828662331445084160
def frontNat88 : ℕ := Nat.lor (Nat.shiftLeft 35360 64) 4990890061420727556
def frontNat89 : ℕ := Nat.lor (Nat.shiftLeft frontNat88 64) 829803629488570504
def frontW11 : W := ⟨12297641735351828480, frontNat83, frontNat85, frontNat87, frontNat89, 68719476736, 0, 68719476736⟩
def frontNat90 : ℕ := Nat.lor (Nat.shiftLeft 3670143 64) 9227876186238484511
def frontNat91 : ℕ := Nat.lor (Nat.shiftLeft frontNat90 64) 16174678113240743936
def frontNat92 : ℕ := Nat.lor (Nat.shiftLeft 2 64) 4644904051408902
def frontNat93 : ℕ := Nat.lor (Nat.shiftLeft frontNat92 64) 4616189669594365952
def frontNat94 : ℕ := Nat.lor (Nat.shiftLeft 3670141 64) 9223372036855300121
def frontNat95 : ℕ := Nat.lor (Nat.shiftLeft frontNat94 64) 11558488443646377984
def frontNat96 : ℕ := Nat.lor (Nat.shiftLeft 3670141 64) 9223512791523524633
def frontNat97 : ℕ := Nat.lor (Nat.shiftLeft frontNat96 64) 11558488443646377984
def frontW12 : W := ⟨13889313184910721216, frontNat91, frontNat93, frontNat95, frontNat97, 281476050452480, 0, 281476050452480⟩
def frontNat98 : ℕ := Nat.lor (Nat.shiftLeft 8384639 64) 17302760496978460671
def frontNat99 : ℕ := Nat.lor (Nat.shiftLeft frontNat98 64) 18446744073704156498
def frontNat100 : ℕ := Nat.lor (Nat.shiftLeft 3794047 64) 17194676306349533599
def frontNat101 : ℕ := Nat.lor (Nat.shiftLeft frontNat100 64) 16796346465938908453
def frontNat102 : ℕ := Nat.lor (Nat.shiftLeft 4591616 64) 1152921504607229536
def frontNat103 : ℕ := Nat.lor (Nat.shiftLeft frontNat102 64) 1650397607765248082
def frontNat104 : ℕ := Nat.lor (Nat.shiftLeft 4592640 64) 2197758818585532000
def frontNat105 : ℕ := Nat.lor (Nat.shiftLeft frontNat104 64) 1650397607765248119
def frontW13 : W := ⟨18229723555195321596, frontNat99, frontNat101, frontNat103, frontNat105, 0, 0, 0⟩
def frontNat106 : ℕ := Nat.lor (Nat.shiftLeft 3731583 64) 9223372036855304191
def frontNat107 : ℕ := Nat.lor (Nat.shiftLeft frontNat106 64) 16140901064495923520
def frontNat108 : ℕ := Nat.lor (Nat.shiftLeft 2670676 64) 11962405143674620312
def frontNat109 : ℕ := Nat.lor (Nat.shiftLeft frontNat108 64) 9223385231802040577
def frontNat110 : ℕ := Nat.lor (Nat.shiftLeft 1060907 64) 1639
def frontNat111 : ℕ := Nat.lor (Nat.shiftLeft frontNat110 64) 6917529027641081920
def frontNat112 : ℕ := Nat.lor (Nat.shiftLeft 1060907 64) 2739033106819319399
def frontNat113 : ℕ := Nat.lor (Nat.shiftLeft frontNat112 64) 6917542222588280897
def frontW14 : W := ⟨14757170082422194176, frontNat107, frontNat109, frontNat111, frontNat113, 281474976710656, 0, 281474976710656⟩
def frontNat114 : ℕ := Nat.lor (Nat.shiftLeft 4128895 64) 17293822569103749151
def frontNat115 : ℕ := Nat.lor (Nat.shiftLeft frontNat114 64) 18410715276699535360
def frontNat116 : ℕ := Nat.lor (Nat.shiftLeft 1115176 64) 5188146770764505089
def frontNat117 : ℕ := Nat.lor (Nat.shiftLeft frontNat116 64) 576460760902270976
def frontNat118 : ℕ := Nat.lor (Nat.shiftLeft 3014743 64) 12682136550676221982
def frontNat119 : ℕ := Nat.lor (Nat.shiftLeft frontNat118 64) 17834254524387198976
def frontNat120 : ℕ := Nat.lor (Nat.shiftLeft 3015767 64) 13258597303013199902
def frontNat121 : ℕ := Nat.lor (Nat.shiftLeft frontNat120 64) 17834254532977133568
def frontW15 : W := ⟨17361376567555522560, frontNat115, frontNat117, frontNat119, frontNat121, 1073741824, 0, 1073741824⟩
def frontNat122 : ℕ := Nat.lor (Nat.shiftLeft 1703823 64) 10373134644621115363
def frontNat123 : ℕ := Nat.lor (Nat.shiftLeft frontNat122 64) 16156787289534579045
def frontNat124 : ℕ := Nat.lor (Nat.shiftLeft 5862831 64) 14608766720732721895
def frontNat125 : ℕ := Nat.lor (Nat.shiftLeft frontNat124 64) 16949843099000530277
def frontNat126 : ℕ := Nat.lor (Nat.shiftLeft 35328 64) 378306766747733248
def frontNat127 : ℕ := Nat.lor (Nat.shiftLeft frontNat126 64) 4259840
def frontW16 : W := ⟨6148914691236517205, frontNat123, frontNat125, frontNat127, frontNat15, 0, 68719476736, 68719476736⟩
def frontNat128 : ℕ := Nat.lor (Nat.shiftLeft 462720 64) 9217812221016928256
def frontNat129 : ℕ := Nat.lor (Nat.shiftLeft frontNat128 64) 2272048435942841021
def frontNat130 : ℕ := Nat.lor (Nat.shiftLeft 5709736 64) 6479621447197652577
def frontNat131 : ℕ := Nat.lor (Nat.shiftLeft frontNat130 64) 4607169103560104666
def frontNat132 : ℕ := Nat.lor (Nat.shiftLeft 2738190773819277312 64) 37
def frontW17 : W := ⟨3689348814741910323, frontNat129, frontNat131, frontNat132, frontNat23, 0, 281474976710656, 281474976710656⟩
def frontNat133 : ℕ := Nat.lor (Nat.shiftLeft 4259712 64) 1145039243185229792
def frontNat134 : ℕ := Nat.lor (Nat.shiftLeft frontNat133 64) 17524531361775
def frontNat135 : ℕ := Nat.lor (Nat.shiftLeft 7273429 64) 13214545489820508152
def frontNat136 : ℕ := Nat.lor (Nat.shiftLeft frontNat135 64) 10873782908325724159
def frontNat137 : ℕ := Nat.lor (Nat.shiftLeft 1024 64) 612630304040943616
def frontNat138 : ℕ := Nat.lor (Nat.shiftLeft frontNat137 64) 0
def frontW18 : W := ⟨1085102592571150095, frontNat134, frontNat136, frontNat138, frontNat31, 0, 1073741824, 1073741824⟩
def frontNat139 : ℕ := Nat.lor (Nat.shiftLeft 4194304 64) 9007199253692416
def frontNat140 : ℕ := Nat.lor (Nat.shiftLeft frontNat139 64) 36028797005739710
def frontNat141 : ℕ := Nat.lor (Nat.shiftLeft 4202499 64) 44134287585345574
def frontNat142 : ℕ := Nat.lor (Nat.shiftLeft frontNat141 64) 7060432265184032310
def frontNat143 : ℕ := Nat.lor (Nat.shiftLeft 901708687343616 64) 1211950519681160
def frontW19 : W := ⟨281470681808895, frontNat140, frontNat142, frontNat143, frontNat47, 4398046515200, 0, 4398046515200⟩
def frontNat144 : ℕ := Nat.lor (Nat.shiftLeft 4063359 64) 17300578930617450527
def frontNat145 : ℕ := Nat.lor (Nat.shiftLeft frontNat144 64) 18446603403875878928
def frontNat146 : ℕ := Nat.lor (Nat.shiftLeft 4063357 64) 17296074781234266137
def frontNat147 : ℕ := Nat.lor (Nat.shiftLeft frontNat146 64) 13830413734281512976
def frontNat148 : ℕ := Nat.lor (Nat.shiftLeft 4063357 64) 17296215535902490649
def frontNat149 : ℕ := Nat.lor (Nat.shiftLeft frontNat148 64) 13830413734281512976
def frontW20 : W := ⟨16204198715729174752, frontNat145, frontNat93, frontNat147, frontNat149, 1073741824, 0, 1073741824⟩
def frontNat150 : ℕ := Nat.lor (Nat.shiftLeft 8384639 64) 17302822071709990911
def frontNat151 : ℕ := Nat.lor (Nat.shiftLeft frontNat150 64) 18446744073705340890
def frontNat152 : ℕ := Nat.lor (Nat.shiftLeft 4189823 64) 18437735774942113183
def frontNat153 : ℕ := Nat.lor (Nat.shiftLeft frontNat152 64) 18293234245969100735
def frontNat154 : ℕ := Nat.lor (Nat.shiftLeft 4198400 64) 21088
def frontNat155 : ℕ := Nat.lor (Nat.shiftLeft frontNat154 64) 153509827740434496
def frontNat156 : ℕ := Nat.lor (Nat.shiftLeft 4201984 64) 1134913703232164448
def frontNat157 : ℕ := Nat.lor (Nat.shiftLeft frontNat156 64) 153509827744628837
def frontW21 : W := ⟨18374403900871474942, frontNat151, frontNat153, frontNat155, frontNat157, 0, 0, 0⟩
def frontNat158 : ℕ := Nat.lor (Nat.shiftLeft 4124799 64) 17293822569103724543
def frontNat159 : ℕ := Nat.lor (Nat.shiftLeft frontNat158 64) 18410715276699601216
def frontNat160 : ℕ := Nat.lor (Nat.shiftLeft 3066452 64) 13205455816104938904
def frontNat161 : ℕ := Nat.lor (Nat.shiftLeft frontNat160 64) 10665665215925291401
def frontNat162 : ℕ := Nat.lor (Nat.shiftLeft 1060907 64) 4611686018427552359
def frontNat163 : ℕ := Nat.lor (Nat.shiftLeft frontNat162 64) 7746191359086166080
def frontNat164 : ℕ := Nat.lor (Nat.shiftLeft 1063467 64) 5135005283856319079
def frontNat165 : ℕ := Nat.lor (Nat.shiftLeft frontNat164 64) 7747332657398022345
def frontW22 : W := ⟨17216698429492559872, frontNat159, frontNat161, frontNat163, frontNat165, 0, 0, 0⟩
def frontNat166 : ℕ := Nat.lor (Nat.shiftLeft 69504 64) 1145047901906432000
def frontNat167 : ℕ := Nat.lor (Nat.shiftLeft frontNat166 64) 123145306521637
def frontNat168 : ℕ := Nat.lor (Nat.shiftLeft 5313960 64) 5236561978605072993
def frontNat169 : ℕ := Nat.lor (Nat.shiftLeft frontNat168 64) 3110281323529912384
def frontNat170 : ℕ := Nat.lor (Nat.shiftLeft 2560 64) 522424153859424256
def frontNat171 : ℕ := Nat.lor (Nat.shiftLeft frontNat170 64) 4194341
def frontW23 : W := ⟨1229782938247303441, frontNat167, frontNat169, frontNat171, frontNat63, 0, 0, 0⟩
def frontNat172 : ℕ := Nat.lor (Nat.shiftLeft 7864447 64) 9228720746460086303
def frontNat173 : ℕ := Nat.lor (Nat.shiftLeft frontNat172 64) 16174695156730307586
def frontNat174 : ℕ := Nat.lor (Nat.shiftLeft 2130002 64) 2599562788435659038
def frontNat175 : ℕ := Nat.lor (Nat.shiftLeft frontNat174 64) 4616202864273195008
def frontNat176 : ℕ := Nat.lor (Nat.shiftLeft 5767213 64) 9223372081951932417
def frontNat177 : ℕ := Nat.lor (Nat.shiftLeft frontNat176 64) 11558492292457178114
def frontNat178 : ℕ := Nat.lor (Nat.shiftLeft 5799981 64) 11817586205879437569
def frontNat179 : ℕ := Nat.lor (Nat.shiftLeft frontNat178 64) 11558492292457243650
def frontW24 : W := ⟨14468034567615334600, frontNat173, frontNat175, frontNat177, frontNat179, 281474976710656, 0, 281474976710656⟩
def frontNat180 : ℕ := Nat.lor (Nat.shiftLeft 3640952 64) 9026115327579073817
def frontNat181 : ℕ := Nat.lor (Nat.shiftLeft frontNat180 64) 2018753939704350856
def frontNat182 : ℕ := Nat.lor (Nat.shiftLeft 524295 64) 9223372036854829062
def frontNat183 : ℕ := Nat.lor (Nat.shiftLeft frontNat182 64) 16393102643628605440
def frontNat184 : ℕ := Nat.lor (Nat.shiftLeft 560647 64) 10179036832184982790
def frontNat185 : ℕ := Nat.lor (Nat.shiftLeft frontNat184 64) 16394243950262026376
def frontW25 : W := ⟨18084767257870336000, frontNat115, frontNat181, frontNat183, frontNat185, 0, 0, 0⟩
def frontNat186 : ℕ := Nat.lor (Nat.shiftLeft 65408 64) 1144133108232097760
def frontNat187 : ℕ := Nat.lor (Nat.shiftLeft frontNat186 64) 481040613733
def frontNat188 : ℕ := Nat.lor (Nat.shiftLeft 4747653 64) 9376568136843678432
def frontNat189 : ℕ := Nat.lor (Nat.shiftLeft frontNat188 64) 9376881933616702821
def frontNat190 : ℕ := Nat.lor (Nat.shiftLeft 36352 64) 990937053608807680
def frontNat191 : ℕ := Nat.lor (Nat.shiftLeft frontNat190 64) 4259840
def frontW26 : W := ⟨361700864190383365, frontNat187, frontNat189, frontNat191, frontNat73, 0, 0, 0⟩
def frontNat192 : ℕ := Nat.lor (Nat.shiftLeft 7925872 64) 5559815837847548
def frontNat193 : ℕ := Nat.lor (Nat.shiftLeft frontNat192 64) 33794573270852930
def frontNat194 : ℕ := Nat.lor (Nat.shiftLeft 5795872 64) 4715317892744932
def frontNat195 : ℕ := Nat.lor (Nat.shiftLeft frontNat194 64) 33781378592023874
def frontNat196 : ℕ := Nat.lor (Nat.shiftLeft 5795872 64) 2598788704331892452
def frontNat197 : ℕ := Nat.lor (Nat.shiftLeft frontNat196 64) 33781378592023874
def frontW27 : W := ⟨14738254668489084040, frontNat193, frontNat3, frontNat195, frontNat197, 281474976710656, 0, 281474976710656⟩
def frontNat198 : ℕ := Nat.lor (Nat.shiftLeft 8388607 64) 17302829768291385343
def frontNat199 : ℕ := Nat.lor (Nat.shiftLeft frontNat198 64) 18446744073709551578
def frontNat200 : ℕ := Nat.lor (Nat.shiftLeft 3078999 64) 13210183194616123326
def frontNat201 : ℕ := Nat.lor (Nat.shiftLeft frontNat200 64) 15345857389844234239
def frontNat202 : ℕ := Nat.lor (Nat.shiftLeft 5309608 64) 4615064130464919617
def frontNat203 : ℕ := Nat.lor (Nat.shiftLeft frontNat202 64) 3100886683865317376
def frontNat204 : ℕ := Nat.lor (Nat.shiftLeft 5309608 64) 5137481687254577217
def frontNat205 : ℕ := Nat.lor (Nat.shiftLeft frontNat204 64) 3100886683865317413
def frontW28 : W := ⟨18441958926089912302, frontNat199, frontNat201, frontNat203, frontNat205, 0, 0, 0⟩
def frontNat206 : ℕ := Nat.lor (Nat.shiftLeft 4128880 64) 8078332793669546012
def frontNat207 : ℕ := Nat.lor (Nat.shiftLeft frontNat206 64) 2305825484682332176
def frontW29 : W := ⟨17339123139398922400, frontNat207, 0, frontNat207, frontNat207, 1073741824, 0, 1073741824⟩
def frontNat208 : ℕ := Nat.lor (Nat.shiftLeft 3645306 64) 9070177036377517887
def frontNat209 : ℕ := Nat.lor (Nat.shiftLeft frontNat208 64) 9079256779757443802
def frontNat210 : ℕ := Nat.lor (Nat.shiftLeft 4743301 64) 9223444649987805376
def frontNat211 : ℕ := Nat.lor (Nat.shiftLeft frontNat210 64) 9367487293952107776
def frontNat212 : ℕ := Nat.lor (Nat.shiftLeft 4743301 64) 10214236568061743296
def frontNat213 : ℕ := Nat.lor (Nat.shiftLeft frontNat212 64) 9367487293952107776
def frontW30 : W := ⟨18445336677350834170, frontNat199, frontNat209, frontNat211, frontNat213, 0, 0, 0⟩
def frontNat214 : ℕ := Nat.lor (Nat.shiftLeft 4194288 64) 8070450532248977404
def frontNat215 : ℕ := Nat.lor (Nat.shiftLeft frontNat214 64) 2269814212207954240
def frontNat216 : ℕ := Nat.lor (Nat.shiftLeft 2530128 64) 3837968556814585624
def frontNat217 : ℕ := Nat.lor (Nat.shiftLeft frontNat216 64) 1442363822424180936
def frontNat218 : ℕ := Nat.lor (Nat.shiftLeft 1664160 64) 4611686018427564260
def frontNat219 : ℕ := Nat.lor (Nat.shiftLeft frontNat218 64) 828662331445084416
def frontNat220 : ℕ := Nat.lor (Nat.shiftLeft 1664160 64) 4990890061420736740
def frontNat221 : ℕ := Nat.lor (Nat.shiftLeft frontNat220 64) 829874273106395528
def frontW31 : W := ⟨18422537230001766400, frontNat215, frontNat217, frontNat219, frontNat221, 0, 0, 0⟩
def frontNat222 : ℕ := Nat.lor (Nat.shiftLeft 15 64) 10367286342272942083
def frontNat223 : ℕ := Nat.lor (Nat.shiftLeft frontNat222 64) 16140901064495857701
def frontNat224 : ℕ := Nat.lor (Nat.shiftLeft 5858479 64) 14608765621221077191
def frontNat225 : ℕ := Nat.lor (Nat.shiftLeft frontNat224 64) 16940448459335935269
def frontNat226 : ℕ := Nat.lor (Nat.shiftLeft 378302368701218816 64) 0
def frontW32 : W := ⟨23925738098196565, frontNat223, frontNat225, frontNat226, frontNat81, 0, 0, 0⟩
def frontNat227 : ℕ := Nat.lor (Nat.shiftLeft 2097264 64) 524316
def frontNat228 : ℕ := Nat.lor (Nat.shiftLeft frontNat227 64) 0
def frontNat229 : ℕ := Nat.lor (Nat.shiftLeft 32 64) 4
def frontNat230 : ℕ := Nat.lor (Nat.shiftLeft frontNat229 64) 0
def frontNat231 : ℕ := Nat.lor (Nat.shiftLeft 32800 64) 2594917884383725828
def frontNat232 : ℕ := Nat.lor (Nat.shiftLeft frontNat231 64) 13194678829056
def frontW33 : W := ⟨9838113388281462784, frontNat228, frontNat3, frontNat230, frontNat232, 281543696187392, 0, 281543696187392⟩
def frontNat233 : ℕ := Nat.lor (Nat.shiftLeft 8319103 64) 17299382384941043711
def frontNat234 : ℕ := Nat.lor (Nat.shiftLeft frontNat233 64) 18444509849970388290
def frontNat235 : ℕ := Nat.lor (Nat.shiftLeft 3074647 64) 13210173298942217630
def frontNat236 : ℕ := Nat.lor (Nat.shiftLeft frontNat235 64) 15281854954272697773
def frontNat237 : ℕ := Nat.lor (Nat.shiftLeft 5247016 64) 4611686018427552353
def frontNat238 : ℕ := Nat.lor (Nat.shiftLeft frontNat237 64) 3163780799904874562
def frontNat239 : ℕ := Nat.lor (Nat.shiftLeft 5249576 64) 5134162950856278625
def frontNat240 : ℕ := Nat.lor (Nat.shiftLeft frontNat239 64) 3164906704112058607
def frontW34 : W := ⟨17216923606038006988, frontNat234, frontNat236, frontNat238, frontNat240, 0, 0, 0⟩
def frontW35 : W := ⟨11574251045037015040, frontNat83, 0, frontNat83, frontNat83, 69793218560, 0, 69793218560⟩
def frontNat241 : ℕ := Nat.lor (Nat.shiftLeft 3640954 64) 9070167140703612191
def frontNat242 : ℕ := Nat.lor (Nat.shiftLeft frontNat241 64) 9015254344185907336
def frontNat243 : ℕ := Nat.lor (Nat.shiftLeft 524293 64) 9223372036854829056
def frontNat244 : ℕ := Nat.lor (Nat.shiftLeft frontNat243 64) 9431487598833958928
def frontNat245 : ℕ := Nat.lor (Nat.shiftLeft 560645 64) 10215206383888948480
def frontNat246 : ℕ := Nat.lor (Nat.shiftLeft frontNat245 64) 9431502992675635352
def frontW36 : W := ⟨18085032171453214960, frontNat25, frontNat242, frontNat244, frontNat246, 0, 0, 0⟩
def frontNat247 : ℕ := Nat.lor (Nat.shiftLeft 4194288 64) 8079456631992090620
def frontNat248 : ℕ := Nat.lor (Nat.shiftLeft frontNat247 64) 2305842940509941570
def frontNat249 : ℕ := Nat.lor (Nat.shiftLeft 2530128 64) 3837978452419268408
def frontNat250 : ℕ := Nat.lor (Nat.shiftLeft frontNat249 64) 1470266266508315338
def frontNat251 : ℕ := Nat.lor (Nat.shiftLeft 1664160 64) 4619780623031218372
def frontNat252 : ℕ := Nat.lor (Nat.shiftLeft frontNat251 64) 835576679035839744
def frontNat253 : ℕ := Nat.lor (Nat.shiftLeft 1664160 64) 4998083066489614532
def frontNat254 : ℕ := Nat.lor (Nat.shiftLeft frontNat253 64) 835576684070053256
def frontW37 : W := ⟨18422817605466914560, frontNat248, frontNat250, frontNat252, frontNat254, 0, 0, 0⟩
def frontNat255 : ℕ := Nat.lor (Nat.shiftLeft 5898127 64) 10376293541460606947
def frontNat256 : ℕ := Nat.lor (Nat.shiftLeft frontNat255 64) 16176929861505873919
def frontNat257 : ℕ := Nat.lor (Nat.shiftLeft 5862831 64) 14608775516894982887
def frontNat258 : ℕ := Nat.lor (Nat.shiftLeft frontNat257 64) 17004450894907471735
def frontNat259 : ℕ := Nat.lor (Nat.shiftLeft 35328 64) 379204042993175808
def frontNat260 : ℕ := Nat.lor (Nat.shiftLeft frontNat259 64) 1141298043486344
def frontW38 : W := ⟨6149102338357723135, frontNat256, frontNat258, frontNat260, frontNat89, 0, 68719476736, 68719476736⟩
def frontNat261 : ℕ := Nat.lor (Nat.shiftLeft 6684784 64) 8073547854356906012
def frontNat262 : ℕ := Nat.lor (Nat.shiftLeft frontNat261 64) 2289956784173788178
def frontNat263 : ℕ := Nat.lor (Nat.shiftLeft 4587552 64) 5766860347198111748
def frontNat264 : ℕ := Nat.lor (Nat.shiftLeft frontNat263 64) 2289943589495024658
def frontNat265 : ℕ := Nat.lor (Nat.shiftLeft 4620320 64) 6055090724423567620
def frontNat266 : ℕ := Nat.lor (Nat.shiftLeft frontNat265 64) 2289943589495090194
def frontW39 : W := ⟨12153149036796881064, frontNat262, frontNat3, frontNat264, frontNat266, 68719476736, 0, 68719476736⟩
def frontNat267 : ℕ := Nat.lor (Nat.shiftLeft 4190335 64) 17293822569103753215
def frontNat268 : ℕ := Nat.lor (Nat.shiftLeft frontNat267 64) 18410715276699601216
def frontNat269 : ℕ := Nat.lor (Nat.shiftLeft 3785852 64) 17150551914439125401
def frontNat270 : ℕ := Nat.lor (Nat.shiftLeft frontNat269 64) 9799845992704311553
def frontNat271 : ℕ := Nat.lor (Nat.shiftLeft 405507 64) 1152921504607229542
def frontNat272 : ℕ := Nat.lor (Nat.shiftLeft frontNat271 64) 8610882487532423232
def frontNat273 : ℕ := Nat.lor (Nat.shiftLeft 406531 64) 2162572354549831270
def frontNat274 : ℕ := Nat.lor (Nat.shiftLeft frontNat273 64) 8610895691069556801
def frontW40 : W := ⟨18229445395933298688, frontNat268, frontNat270, frontNat272, frontNat274, 0, 0, 0⟩
def frontNat275 : ℕ := Nat.lor (Nat.shiftLeft 3968 64) 1143983576731090944
def frontNat276 : ℕ := Nat.lor (Nat.shiftLeft frontNat275 64) 5395117
def frontNat277 : ℕ := Nat.lor (Nat.shiftLeft 4594560 64) 1252067767360018016
def frontNat278 : ℕ := Nat.lor (Nat.shiftLeft frontNat277 64) 1650397607770643162
def frontNat279 : ℕ := Nat.lor (Nat.shiftLeft 1024 64) 1044837313978302464
def frontNat280 : ℕ := Nat.lor (Nat.shiftLeft frontNat279 64) 37
def frontW41 : W := ⟨217020518514230019, frontNat276, frontNat278, frontNat280, frontNat105, 0, 0, 0⟩
def frontNat281 : ℕ := Nat.lor (Nat.shiftLeft 1634319 64) 9228086742714683363
def frontNat282 : ℕ := Nat.lor (Nat.shiftLeft frontNat281 64) 16156664144228057408
def frontNat283 : ℕ := Nat.lor (Nat.shiftLeft 548871 64) 9372204742127648902
def frontNat284 : ℕ := Nat.lor (Nat.shiftLeft frontNat283 64) 13839561775470617893
def frontNat285 : ℕ := Nat.lor (Nat.shiftLeft 1085448 64) 3937
def frontNat286 : ℕ := Nat.lor (Nat.shiftLeft frontNat285 64) 2317102420599046208
def frontNat287 : ℕ := Nat.lor (Nat.shiftLeft 1085448 64) 144117999412973413
def frontNat288 : ℕ := Nat.lor (Nat.shiftLeft frontNat287 64) 2317102472440652901
def frontW42 : W := ⟨4919131752989213764, frontNat282, frontNat284, frontNat286, frontNat288, 281474976710656, 0, 281474976710656⟩
def frontNat289 : ℕ := Nat.lor (Nat.shiftLeft 7995391 64) 10373979754599055359
def frontNat290 : ℕ := Nat.lor (Nat.shiftLeft frontNat289 64) 16174818783073232231
def frontNat291 : ℕ := Nat.lor (Nat.shiftLeft 7992831 64) 17203684605116972031
def frontNat292 : ℕ := Nat.lor (Nat.shiftLeft frontNat291 64) 16949856293679359333
def frontNat293 : ℕ := Nat.lor (Nat.shiftLeft 2560 64) 90076390596019200
def frontNat294 : ℕ := Nat.lor (Nat.shiftLeft frontNat293 64) 18018247022477314
def frontNat295 : ℕ := Nat.lor (Nat.shiftLeft 2560 64) 7009857631709955072
def frontNat296 : ℕ := Nat.lor (Nat.shiftLeft frontNat295 64) 811074004651081730
def frontW43 : W := ⟨15987178197214944733, frontNat290, frontNat292, frontNat294, frontNat296, 0, 68719476736, 68719476736⟩
def frontNat297 : ℕ := Nat.lor (Nat.shiftLeft 1638415 64) 9229001536389017603
def frontNat298 : ℕ := Nat.lor (Nat.shiftLeft frontNat297 64) 16156786808493965312
def frontNat299 : ℕ := Nat.lor (Nat.shiftLeft 524293 64) 9223372036854796288
def frontNat300 : ℕ := Nat.lor (Nat.shiftLeft frontNat299 64) 9232484789225783296
def frontNat301 : ℕ := Nat.lor (Nat.shiftLeft 525349 64) 14449941121209618436
def frontNat302 : ℕ := Nat.lor (Nat.shiftLeft frontNat301 64) 9881143935341428736
def frontW44 : W := ⟨5787213827046133840, frontNat298, frontNat27, frontNat300, frontNat302, 1073741824, 0, 1073741824⟩
def frontNat303 : ℕ := Nat.lor (Nat.shiftLeft 4194303 64) 18445837938756419583
def frontNat304 : ℕ := Nat.lor (Nat.shiftLeft frontNat303 64) 18446727030218803573
def frontNat305 : ℕ := Nat.lor (Nat.shiftLeft 2525776 64) 3837071280569158936
def frontNat306 : ℕ := Nat.lor (Nat.shiftLeft frontNat305 64) 1496883931520272400
def frontNat307 : ℕ := Nat.lor (Nat.shiftLeft 6720080 64) 3837071343114620184
def frontNat308 : ℕ := Nat.lor (Nat.shiftLeft frontNat307 64) 1496883931822271504
def frontW45 : W := ⟨17723342345328784885, frontNat304, frontNat125, frontNat306, frontNat308, 0, 68719476736, 68719476736⟩
def frontNat309 : ℕ := Nat.lor (Nat.shiftLeft 1703823 64) 10367286342206914531
def frontNat310 : ℕ := Nat.lor (Nat.shiftLeft frontNat309 64) 16140901064500134209
def frontNat311 : ℕ := Nat.lor (Nat.shiftLeft 1660332 64) 14564641229309637313
def frontNat312 : ℕ := Nat.lor (Nat.shiftLeft frontNat311 64) 9944018629723439425
def frontNat313 : ℕ := Nat.lor (Nat.shiftLeft 43523 64) 414331165718088994
def frontNat314 : ℕ := Nat.lor (Nat.shiftLeft frontNat313 64) 6917529027645341696
def frontNat315 : ℕ := Nat.lor (Nat.shiftLeft 43555 64) 5026017218538900770
def frontNat316 : ℕ := Nat.lor (Nat.shiftLeft frontNat315 64) 7638175620513988608
def frontW46 : W := ⟨6148820867675914240, frontNat310, frontNat312, frontNat314, frontNat316, 0, 0, 0⟩
def frontNat317 : ℕ := Nat.lor (Nat.shiftLeft 393216 64) 8072764319110496256
def frontNat318 : ℕ := Nat.lor (Nat.shiftLeft frontNat317 64) 2271925290636319384
def frontNat319 : ℕ := Nat.lor (Nat.shiftLeft 395776 64) 1243059468592579584
def frontNat320 : ℕ := Nat.lor (Nat.shiftLeft frontNat319 64) 1496887780030192282
def frontNat321 : ℕ := Nat.lor (Nat.shiftLeft 6919781241113935872 64) 793055757628604416
def frontW47 : W := ⟨2459565876494606882, frontNat318, frontNat320, frontNat321, frontNat296, 68719476736, 0, 68719476736⟩
def frontNat322 : ℕ := Nat.lor (Nat.shiftLeft 6754288 64) 9218657330994868252
def frontNat323 : ℕ := Nat.lor (Nat.shiftLeft frontNat322 64) 2290079929481494207
def frontNat324 : ℕ := Nat.lor (Nat.shiftLeft 7839736 64) 9074539331581902713
def frontNat325 : ℕ := Nat.lor (Nat.shiftLeft frontNat324 64) 4607182298238933722
def frontNat326 : ℕ := Nat.lor (Nat.shiftLeft 144117999412969476 64) 51841606693
def frontW48 : W := ⟨13527612320720337851, frontNat323, frontNat325, frontNat326, frontNat288, 0, 281474976710656, 281474976710656⟩
def frontNat327 : ℕ := Nat.lor (Nat.shiftLeft 458752 64) 8073828644285837312
def frontNat328 : ℕ := Nat.lor (Nat.shiftLeft frontNat327 64) 2272048435937445904
def frontNat329 : ℕ := Nat.lor (Nat.shiftLeft 1115176 64) 5227553679837634561
def frontNat330 : ℕ := Nat.lor (Nat.shiftLeft frontNat329 64) 2956771495789461504
def frontNat331 : ℕ := Nat.lor (Nat.shiftLeft 393216 64) 3458764513820921856
def frontNat332 : ℕ := Nat.lor (Nat.shiftLeft frontNat331 64) 1623371749175363600
def frontNat333 : ℕ := Nat.lor (Nat.shiftLeft 1442856 64) 4071254063193640961
def frontNat334 : ℕ := Nat.lor (Nat.shiftLeft frontNat333 64) 3931466558202742800
def frontW49 : W := ⟨3472328296227680304, frontNat328, frontNat330, frontNat332, frontNat334, 1073741824, 0, 1073741824⟩
def frontNat335 : ℕ := Nat.lor (Nat.shiftLeft 4132863 64) 18445688407255412767
def frontNat336 : ℕ := Nat.lor (Nat.shiftLeft frontNat335 64) 18446726549183584957
def frontNat337 : ℕ := Nat.lor (Nat.shiftLeft 5709738 64) 6484266351249061479
def frontNat338 : ℕ := Nat.lor (Nat.shiftLeft frontNat337 64) 9223358773154470618
def frontNat339 : ℕ := Nat.lor (Nat.shiftLeft 2621525 64) 11961562810674577432
def frontNat340 : ℕ := Nat.lor (Nat.shiftLeft frontNat339 64) 9223372036854775845
def frontNat341 : ℕ := Nat.lor (Nat.shiftLeft 6819925 64) 11961703565342803576
def frontNat342 : ℕ := Nat.lor (Nat.shiftLeft frontNat341 64) 9223376297680437351
def frontW50 : W := ⟨17578661999652631539, frontNat336, frontNat338, frontNat340, frontNat342, 0, 281474976710656, 281474976710656⟩
def frontNat343 : ℕ := Nat.lor (Nat.shiftLeft 462720 64) 9214364837600555008
def frontNat344 : ℕ := Nat.lor (Nat.shiftLeft frontNat343 64) 2269814212207888385
def frontNat345 : ℕ := Nat.lor (Nat.shiftLeft 1515432 64) 6440204642449585729
def frontNat346 : ℕ := Nat.lor (Nat.shiftLeft frontNat345 64) 2162926576723478728
def frontNat347 : ℕ := Nat.lor (Nat.shiftLeft 2774217370460258304 64) 108086391056891905
def frontNat348 : ℕ := Nat.lor (Nat.shiftLeft 1052712 64) 2774274545769547329
def frontNat349 : ℕ := Nat.lor (Nat.shiftLeft frontNat348 64) 109285146629374153
def frontW51 : W := ⟨3689292520605548544, frontNat344, frontNat346, frontNat347, frontNat349, 0, 0, 0⟩
def frontNat350 : ℕ := Nat.lor (Nat.shiftLeft 462720 64) 9217812221016408064
def frontNat351 : ℕ := Nat.lor (Nat.shiftLeft frontNat350 64) 14342829
def frontNat352 : ℕ := Nat.lor (Nat.shiftLeft 1379880 64) 6452589816184832000
def frontNat353 : ℕ := Nat.lor (Nat.shiftLeft frontNat352 64) 1152921504621168776
def frontNat354 : ℕ := Nat.lor (Nat.shiftLeft 131456 64) 2765222404831576064
def frontNat355 : ℕ := Nat.lor (Nat.shiftLeft frontNat354 64) 21029
def frontNat356 : ℕ := Nat.lor (Nat.shiftLeft 1180072 64) 2765222404831576064
def frontNat357 : ℕ := Nat.lor (Nat.shiftLeft frontNat356 64) 1152921504606868005
def frontW52 : W := ⟨3689348813882916864, frontNat351, frontNat353, frontNat355, frontNat357, 262144, 0, 262144⟩
def frontNat358 : ℕ := Nat.lor (Nat.shiftLeft 4194304 64) 906134953132032
def frontNat359 : ℕ := Nat.lor (Nat.shiftLeft frontNat358 64) 17043490748042
def frontNat360 : ℕ := Nat.lor (Nat.shiftLeft 4194304 64) 62545461248
def frontNat361 : ℕ := Nat.lor (Nat.shiftLeft frontNat360 64) 301999104
def frontW53 : W := ⟨723401728380766730, frontNat359, frontNat11, frontNat361, frontNat308, 68719476736, 0, 68719476736⟩
def frontNat362 : ℕ := Nat.lor (Nat.shiftLeft 6750192 64) 9217742537320534012
def frontNat363 : ℕ := Nat.lor (Nat.shiftLeft frontNat362 64) 2289957265215586303
def frontNat364 : ℕ := Nat.lor (Nat.shiftLeft 1056 64) 5226569084354822148
def frontNat365 : ℕ := Nat.lor (Nat.shiftLeft frontNat364 64) 648659146115645440
def frontW54 : W := ⟨12659530246663417775, frontNat363, frontNat136, frontNat365, frontNat302, 0, 1073741824, 1073741824⟩
def frontNat366 : ℕ := Nat.lor (Nat.shiftLeft 4255744 64) 1055666454138848
def frontNat367 : ℕ := Nat.lor (Nat.shiftLeft frontNat366 64) 17524525966658
def frontNat368 : ℕ := Nat.lor (Nat.shiftLeft 2678869 64) 11962477722460490136
def frontNat369 : ℕ := Nat.lor (Nat.shiftLeft frontNat368 64) 9223385300555080997
def frontNat370 : ℕ := Nat.lor (Nat.shiftLeft 4198400 64) 140754668226144
def frontNat371 : ℕ := Nat.lor (Nat.shiftLeft frontNat370 64) 4260825661506
def frontW55 : W := ⟨868082074056920076, frontNat367, frontNat369, frontNat371, frontNat342, 281474976710656, 0, 281474976710656⟩
def frontNat372 : ℕ := Nat.lor (Nat.shiftLeft 7929855 64) 10372915429423714303
def frontNat373 : ℕ := Nat.lor (Nat.shiftLeft frontNat372 64) 16174695637772105711
def frontNat374 : ℕ := Nat.lor (Nat.shiftLeft 7273431 64) 13219190393871917054
def frontNat375 : ℕ := Nat.lor (Nat.shiftLeft frontNat374 64) 15489972577920090111
def frontNat376 : ℕ := Nat.lor (Nat.shiftLeft 1049640 64) 612489549372719105
def frontNat377 : ℕ := Nat.lor (Nat.shiftLeft frontNat376 64) 2308094809027379200
def frontW56 : W := ⟨14974415777481871311, frontNat373, frontNat375, frontNat377, frontNat334, 0, 1073741824, 1073741824⟩
def frontNat378 : ℕ := Nat.lor (Nat.shiftLeft 65408 64) 1143914305352110048
def frontNat379 : ℕ := Nat.lor (Nat.shiftLeft frontNat378 64) 4276545
def frontNat380 : ℕ := Nat.lor (Nat.shiftLeft 3070932 64) 13214463015359700952
def frontNat381 : ℕ := Nat.lor (Nat.shiftLeft frontNat380 64) 10809851047623248329
def frontNat382 : ℕ := Nat.lor (Nat.shiftLeft 9216 64) 612489549322387488
def frontNat383 : ℕ := Nat.lor (Nat.shiftLeft frontNat382 64) 0
def frontNat384 : ℕ := Nat.lor (Nat.shiftLeft 3023956 64) 13295527808652365880
def frontNat385 : ℕ := Nat.lor (Nat.shiftLeft frontNat384 64) 10809851047618971784
def frontW57 : W := ⟨1085086035472220160, frontNat379, frontNat381, frontNat383, frontNat385, 0, 0, 0⟩
def frontNat386 : ℕ := Nat.lor (Nat.shiftLeft 65408 64) 1145039243185225728
def frontNat387 : ℕ := Nat.lor (Nat.shiftLeft frontNat386 64) 7829421
def frontNat388 : ℕ := Nat.lor (Nat.shiftLeft 2943573 64) 3964141952944832528
def frontNat389 : ℕ := Nat.lor (Nat.shiftLeft frontNat388 64) 1152930300707712429
def frontNat390 : ℕ := Nat.lor (Nat.shiftLeft 5504 64) 639661804060934144
def frontNat391 : ℕ := Nat.lor (Nat.shiftLeft frontNat390 64) 20992
def frontNat392 : ℕ := Nat.lor (Nat.shiftLeft 2889173 64) 4098426317881475088
def frontNat393 : ℕ := Nat.lor (Nat.shiftLeft frontNat392 64) 1152930300699924992
def frontW58 : W := ⟨1085102592318504960, frontNat387, frontNat389, frontNat391, frontNat393, 262144, 0, 262144⟩
def p18446744073709551615_cert_k0_computed : List St := (p18446744073709551615_root).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 11)
def p18446744073709551615_cert_k0 : List St := [⟨9838263505978427528, 9721988675934240, [frontW0, frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨17216961135462248174, 10003532372121632, [frontW7, frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨11574427654092267680, 10284936481871904, [frontW8, frontW1, frontW3, frontW2, frontW4, frontW5, frontW6]⟩, ⟨18085043209519168250, 10285006275090464, [frontW9, frontW1, frontW3, frontW2, frontW4, frontW5, frontW6]⟩, ⟨18422818335611355050, 10285007348832288, [frontW10, frontW1, frontW2, frontW3, frontW5, frontW6]⟩, ⟨12297641735351828480, 10280540582840352, [frontW11, frontW1, frontW5, frontW2, frontW3, frontW4, frontW6]⟩, ⟨13889313184910721216, 9722123967404064, [frontW12, frontW2, frontW3, frontW1, frontW4, frontW5, frontW6]⟩, ⟨18229723555195321596, 10003600017856544, [frontW13, frontW2, frontW3, frontW1, frontW4, frontW5, frontW6]⟩, ⟨14757170082422194176, 9717728068372512, [frontW14, frontW2, frontW5, frontW1, frontW3, frontW4, frontW6]⟩, ⟨17361376567555522560, 10280675874310176, [frontW15, frontW3, frontW5, frontW1, frontW2, frontW4, frontW6]⟩, ⟨6148914691236517205, 10285007348832288, [frontW16, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨6148914691236517205, 10284938629355552, [frontW16, frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨3689348814741910323, 10003601091598368, [frontW17, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨3689348814741910323, 9722126114887712, [frontW17, frontW2, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨1085102592571150095, 10285074994567200, [frontW18, frontW1, frontW2, frontW4, frontW5, frontW6]⟩, ⟨1085102592571150095, 10285073920825376, [frontW18, frontW3, frontW1, frontW2, frontW4, frontW5, frontW6]⟩, ⟨281470681808895, 10280678021793824, [frontW19, frontW1, frontW2, frontW3, frontW4, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_k0_eq : p18446744073709551615_cert_k0_computed = p18446744073709551615_cert_k0 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p0 : ((p18446744073709551615_cert_k0).take 1).all (p18446744073709551615_f 11) = true := by decide +kernel
def p18446744073709551615_cert_s0_k1_computed : List St := (((p18446744073709551615_cert_k0).drop 1).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k1 : List St := [⟨16204198715729174752, 10003530224637984, [frontW20, frontW3, frontW1, frontW2, frontW4, frontW5, frontW6]⟩, ⟨16204198715729174752, 10003530224637984, [frontW20, frontW7, frontW3, frontW1, frontW2, frontW4, frontW5, frontW6]⟩, ⟨18374403900871474942, 10003531298379808, [frontW21, frontW3, frontW1, frontW2, frontW4, frontW5, frontW6]⟩, ⟨18374403900871474942, 10003531298379808, [frontW21, frontW7, frontW3, frontW1, frontW2, frontW4, frontW5, frontW6]⟩, ⟨17216698429492559872, 10003532372121632, [frontW22, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨17216698429492559872, 10003532372121632, [frontW22, frontW7, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨17216698429492559872, 9999134325606432, [frontW22, frontW5, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨17216698429492559872, 9999134325606432, [frontW22, frontW7, frontW5, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18085043209519168250, 10003462578903072, [frontW9, frontW1, frontW3, frontW7, frontW2, frontW4, frontW5, frontW6]⟩, ⟨18422818335611355050, 10003463652644896, [frontW10, frontW1, frontW7, frontW2, frontW3, frontW5, frontW6]⟩, ⟨18229723555195321596, 10003531298379808, [frontW13, frontW3, frontW7, frontW1, frontW4, frontW5, frontW6]⟩, ⟨18229723555195321596, 9722056321669152, [frontW13, frontW2, frontW3, frontW7, frontW1, frontW4, frontW5, frontW6]⟩, ⟨17361376567555522560, 9999132178122784, [frontW15, frontW3, frontW5, frontW7, frontW1, frontW2, frontW4, frontW6]⟩, ⟨1229782938247303441, 10003532372121632, [frontW23, frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨1229782938247303441, 10003532372121632, [frontW23, frontW7, frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k1_eq : p18446744073709551615_cert_s0_k1_computed = p18446744073709551615_cert_s0_k1 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s1_p0 : ((p18446744073709551615_cert_s0_k1).take 9).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s1_p9 : ((p18446744073709551615_cert_s0_k1).drop 9).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s1 : (p18446744073709551615_cert_s0_k1).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k1 (p18446744073709551615_f 10) 9 p18446744073709551615_cert_s0_s1_p0 (p18446744073709551615_cert_s0_s1_p9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p1 : (((p18446744073709551615_cert_k0).drop 1).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 17717723523065117864 729020550644433751 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 1).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k1_eq p18446744073709551615_cert_s0_s1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p2 : (((p18446744073709551615_cert_k0).drop 2).take 1).all (p18446744073709551615_f 11) = true := by decide +kernel
def p18446744073709551615_cert_s0_k3_computed : List St := (((p18446744073709551615_cert_k0).drop 3).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k3 : List St := [⟨14468034567615334600, 9722056321669152, [frontW24, frontW2, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨14468034567615334600, 9722056321669152, [frontW24, frontW9, frontW2, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨18374403900871474942, 10003531298379808, [frontW21, frontW2, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨18374403900871474942, 10003531298379808, [frontW21, frontW9, frontW2, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨18084767257870336000, 10285006275090464, [frontW25, frontW1, frontW3, frontW2, frontW4, frontW6]⟩, ⟨18084767257870336000, 10285006275090464, [frontW25, frontW9, frontW1, frontW3, frontW2, frontW4, frontW6]⟩, ⟨18084767257870336000, 10280608228575264, [frontW25, frontW5, frontW1, frontW3, frontW2, frontW4, frontW6]⟩, ⟨18084767257870336000, 10280608228575264, [frontW25, frontW9, frontW5, frontW1, frontW3, frontW2, frontW4, frontW6]⟩, ⟨18422818335611355050, 10285006275090464, [frontW10, frontW9, frontW3, frontW2, frontW5, frontW6]⟩, ⟨18422818335611355050, 10284937555613728, [frontW10, frontW1, frontW9, frontW3, frontW2, frontW5, frontW6]⟩, ⟨18229723555195321596, 10003530224637984, [frontW13, frontW3, frontW2, frontW9, frontW1, frontW4, frontW5, frontW6]⟩, ⟨361700864190383365, 10285006275090464, [frontW26, frontW1, frontW3, frontW2, frontW4, frontW5, frontW6]⟩, ⟨361700864190383365, 10285006275090464, [frontW26, frontW9, frontW1, frontW3, frontW2, frontW4, frontW5, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k3_eq : p18446744073709551615_cert_s0_k3_computed = p18446744073709551615_cert_s0_k3 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s3_p0 : ((p18446744073709551615_cert_s0_k3).take 6).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s3_p6 : (((p18446744073709551615_cert_s0_k3).drop 6).take 5).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s3_p11 : ((p18446744073709551615_cert_s0_k3).drop 11).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s3 : (p18446744073709551615_cert_s0_k3).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k3 (p18446744073709551615_f 10) 6 p18446744073709551615_cert_s0_s3_p0 (all_next p18446744073709551615_cert_s0_k3 (p18446744073709551615_f 10) 6 5 p18446744073709551615_cert_s0_s3_p6 (p18446744073709551615_cert_s0_s3_p11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p3 : (((p18446744073709551615_cert_k0).drop 3).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 17717723523065117864 729020550644433751 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 3).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k3_eq p18446744073709551615_cert_s0_s3)
def p18446744073709551615_cert_s0_k4_computed : List St := (((p18446744073709551615_cert_k0).drop 4).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k4 : List St := [⟨14738254668489084040, 9722057395410976, [frontW27, frontW10, frontW2, frontW1, frontW3, frontW5, frontW6]⟩, ⟨18441958926089912302, 10003532372121632, [frontW28, frontW10, frontW2, frontW1, frontW3, frontW5, frontW6]⟩, ⟨17339123139398922400, 10285005201348640, [frontW29, frontW10, frontW3, frontW1, frontW2, frontW5, frontW6]⟩, ⟨18445336677350834170, 10285006275090464, [frontW30, frontW10, frontW3, frontW1, frontW2, frontW5, frontW6]⟩, ⟨18422537230001766400, 10280609302317088, [frontW31, frontW10, frontW5, frontW1, frontW2, frontW3, frontW6]⟩, ⟨23925738098196565, 10285007348832288, [frontW32, frontW1, frontW2, frontW3, frontW5, frontW6]⟩, ⟨23925738098196565, 10285007348832288, [frontW32, frontW10, frontW1, frontW2, frontW3, frontW5, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k4_eq : p18446744073709551615_cert_s0_k4_computed = p18446744073709551615_cert_s0_k4 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s4_p0 : ((p18446744073709551615_cert_s0_k4).take 5).all (p18446744073709551615_f 10) = true := by decide +kernel
def p18446744073709551615_cert_s0_s4_k5 : List St := (((p18446744073709551615_cert_s0_k4).drop 5).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s4_s5_p0 : ((p18446744073709551615_cert_s0_s4_k5).take 26).all (p18446744073709551615_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s4_s5_p26 : ((p18446744073709551615_cert_s0_s4_k5).drop 26).all (p18446744073709551615_f 9) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s4_s5 : (p18446744073709551615_cert_s0_s4_k5).all (p18446744073709551615_f 9) = true :=
  all_first p18446744073709551615_cert_s0_s4_k5 (p18446744073709551615_f 9) 26 p18446744073709551615_cert_s0_s4_s5_p0 (p18446744073709551615_cert_s0_s4_s5_p26)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s4_p5 : (((p18446744073709551615_cert_s0_k4).drop 5).take 1).all (p18446744073709551615_f 10) = true :=
  expand_refute 18446744073709551615 17717723523065117864 729020550644433751 p18446744073709551615_M p18446744073709551615_g 7 (((p18446744073709551615_cert_s0_k4).drop 5).take 1) (by decide +kernel) p18446744073709551615_cert_s0_s4_s5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s4_p6 : ((p18446744073709551615_cert_s0_k4).drop 6).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s4 : (p18446744073709551615_cert_s0_k4).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k4 (p18446744073709551615_f 10) 5 p18446744073709551615_cert_s0_s4_p0 (all_next p18446744073709551615_cert_s0_k4 (p18446744073709551615_f 10) 5 1 p18446744073709551615_cert_s0_s4_p5 (p18446744073709551615_cert_s0_s4_p6))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p4 : (((p18446744073709551615_cert_k0).drop 4).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 17717723523065117864 729020550644433751 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 4).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k4_eq p18446744073709551615_cert_s0_s4)
def p18446744073709551615_cert_s0_k5_computed : List St := (((p18446744073709551615_cert_k0).drop 5).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k5 : List St := [⟨9838113388281462784, 9717521909942304, [frontW33, frontW2, frontW1, frontW5, frontW3, frontW4, frontW6]⟩, ⟨17216923606038006988, 10280540582840352, [frontW34, frontW1, frontW5, frontW3, frontW4, frontW6]⟩, ⟨17216923606038006988, 10280471863363616, [frontW34, frontW11, frontW1, frontW5, frontW3, frontW4, frontW6]⟩, ⟨17216923606038006988, 9999065606129696, [frontW34, frontW2, frontW1, frontW5, frontW3, frontW4, frontW6]⟩, ⟨17216923606038006988, 9998996886652960, [frontW34, frontW11, frontW2, frontW1, frontW5, frontW3, frontW4, frontW6]⟩, ⟨11574251045037015040, 10280469715879968, [frontW35, frontW3, frontW1, frontW5, frontW2, frontW4, frontW6]⟩, ⟨18085032171453214960, 10280539509098528, [frontW36, frontW3, frontW1, frontW5, frontW2, frontW4, frontW6]⟩, ⟨18085032171453214960, 10280470789621792, [frontW36, frontW11, frontW3, frontW1, frontW5, frontW2, frontW4, frontW6]⟩, ⟨18422817605466914560, 10280540582840352, [frontW37, frontW1, frontW5, frontW2, frontW3, frontW6]⟩, ⟨18422817605466914560, 10280471863363616, [frontW37, frontW11, frontW1, frontW5, frontW2, frontW3, frontW6]⟩, ⟨17216961135462248174, 9998996886652960, [frontW7, frontW1, frontW2, frontW11, frontW5, frontW3, frontW4, frontW6]⟩, ⟨18085043209519168250, 10280470789621792, [frontW9, frontW1, frontW3, frontW11, frontW5, frontW2, frontW4, frontW6]⟩, ⟨18422818335611355050, 10280540582840352, [frontW10, frontW11, frontW5, frontW2, frontW3, frontW6]⟩, ⟨18422818335611355050, 10280471863363616, [frontW10, frontW1, frontW11, frontW5, frontW2, frontW3, frontW6]⟩, ⟨14757170082422194176, 9717590629419040, [frontW14, frontW2, frontW11, frontW1, frontW3, frontW4, frontW6]⟩, ⟨17361376567555522560, 10280538435356704, [frontW15, frontW3, frontW11, frontW1, frontW2, frontW4, frontW6]⟩, ⟨13889313184910721216, 9717588481935392, [frontW12, frontW2, frontW3, frontW11, frontW1, frontW5, frontW4, frontW6]⟩, ⟨18229723555195321596, 9999064532387872, [frontW13, frontW2, frontW3, frontW11, frontW1, frontW5, frontW4, frontW6]⟩, ⟨6149102338357723135, 10280471863363616, [frontW38, frontW1, frontW5, frontW2, frontW3, frontW4, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k5_eq : p18446744073709551615_cert_s0_k5_computed = p18446744073709551615_cert_s0_k5 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s5_p0 : ((p18446744073709551615_cert_s0_k5).take 7).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s5_p7 : (((p18446744073709551615_cert_s0_k5).drop 7).take 7).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s5_p14 : (((p18446744073709551615_cert_s0_k5).drop 14).take 3).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s5_p17 : ((p18446744073709551615_cert_s0_k5).drop 17).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s5 : (p18446744073709551615_cert_s0_k5).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k5 (p18446744073709551615_f 10) 7 p18446744073709551615_cert_s0_s5_p0 (all_next p18446744073709551615_cert_s0_k5 (p18446744073709551615_f 10) 7 7 p18446744073709551615_cert_s0_s5_p7 (all_next p18446744073709551615_cert_s0_k5 (p18446744073709551615_f 10) 14 3 p18446744073709551615_cert_s0_s5_p14 (p18446744073709551615_cert_s0_s5_p17)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p5 : (((p18446744073709551615_cert_k0).drop 5).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 17717723523065117864 729020550644433751 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 5).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k5_eq p18446744073709551615_cert_s0_s5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p6 : (((p18446744073709551615_cert_k0).drop 6).take 1).all (p18446744073709551615_f 11) = true := by decide +kernel
def p18446744073709551615_cert_s0_k7_computed : List St := (((p18446744073709551615_cert_k0).drop 7).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k7 : List St := [⟨12153149036796881064, 10003462578903072, [frontW39, frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨12153149036796881064, 10003462578903072, [frontW39, frontW13, frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨18374403900871474942, 10003531298379808, [frontW21, frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨18374403900871474942, 10003531298379808, [frontW21, frontW13, frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨18229445395933298688, 9999201971341344, [frontW40, frontW5, frontW2, frontW3, frontW1, frontW4, frontW6]⟩, ⟨18229445395933298688, 9999201971341344, [frontW40, frontW13, frontW5, frontW2, frontW3, frontW1, frontW4, frontW6]⟩, ⟨18422818335611355050, 10003531298379808, [frontW10, frontW1, frontW13, frontW2, frontW3, frontW5, frontW6]⟩, ⟨217020518514230019, 10003600017856544, [frontW41, frontW2, frontW3, frontW1, frontW4, frontW5, frontW6]⟩, ⟨217020518514230019, 10003600017856544, [frontW41, frontW13, frontW2, frontW3, frontW1, frontW4, frontW5, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k7_eq : p18446744073709551615_cert_s0_k7_computed = p18446744073709551615_cert_s0_k7 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s7_p0 : ((p18446744073709551615_cert_s0_k7).take 7).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s7_p7 : (((p18446744073709551615_cert_s0_k7).drop 7).take 1).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s7_p8 : ((p18446744073709551615_cert_s0_k7).drop 8).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s7 : (p18446744073709551615_cert_s0_k7).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k7 (p18446744073709551615_f 10) 7 p18446744073709551615_cert_s0_s7_p0 (all_next p18446744073709551615_cert_s0_k7 (p18446744073709551615_f 10) 7 1 p18446744073709551615_cert_s0_s7_p7 (p18446744073709551615_cert_s0_s7_p8))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p7 : (((p18446744073709551615_cert_k0).drop 7).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 17717723523065117864 729020550644433751 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 7).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k7_eq p18446744073709551615_cert_s0_s7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p8 : (((p18446744073709551615_cert_k0).drop 8).take 1).all (p18446744073709551615_f 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p9 : (((p18446744073709551615_cert_k0).drop 9).take 1).all (p18446744073709551615_f 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p10 : (((p18446744073709551615_cert_k0).drop 10).take 1).all (p18446744073709551615_f 11) = true := by decide +kernel
def p18446744073709551615_cert_s0_k11_computed : List St := (((p18446744073709551615_cert_k0).drop 11).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k11 : List St := [⟨4919131752989213764, 9721988675934240, [frontW42, frontW2, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨4919131752989213764, 9721919956457504, [frontW42, frontW16, frontW2, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨15987178197214944733, 10003394933168160, [frontW43, frontW2, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨5787213827046133840, 10284936481871904, [frontW44, frontW3, frontW1, frontW2, frontW4, frontW5, frontW6]⟩, ⟨5787213827046133840, 10284867762395168, [frontW44, frontW16, frontW3, frontW1, frontW2, frontW4, frontW5, frontW6]⟩, ⟨17723342345328784885, 10284868836136992, [frontW45, frontW3, frontW1, frontW2, frontW4, frontW5, frontW6]⟩, ⟨6148820867675914240, 10280540582840352, [frontW46, frontW5, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨6148820867675914240, 10280471863363616, [frontW46, frontW16, frontW5, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨9838263505978427528, 9721919956457504, [frontW0, frontW2, frontW16, frontW3, frontW4, frontW5, frontW6]⟩, ⟨17216961135462248174, 10003463652644896, [frontW7, frontW2, frontW16, frontW3, frontW4, frontW5, frontW6]⟩, ⟨17216961135462248174, 10003394933168160, [frontW7, frontW1, frontW2, frontW16, frontW3, frontW4, frontW5, frontW6]⟩, ⟨11574427654092267680, 10284867762395168, [frontW8, frontW3, frontW16, frontW2, frontW4, frontW5, frontW6]⟩, ⟨18085043209519168250, 10284937555613728, [frontW9, frontW3, frontW16, frontW2, frontW4, frontW5, frontW6]⟩, ⟨18085043209519168250, 10284868836136992, [frontW9, frontW1, frontW3, frontW16, frontW2, frontW4, frontW5, frontW6]⟩, ⟨18422818335611355050, 10284938629355552, [frontW10, frontW16, frontW2, frontW3, frontW5, frontW6]⟩, ⟨18422818335611355050, 10284869909878816, [frontW10, frontW1, frontW16, frontW2, frontW3, frontW5, frontW6]⟩, ⟨12297641735351828480, 10280471863363616, [frontW11, frontW5, frontW16, frontW2, frontW3, frontW4, frontW6]⟩, ⟨13889313184910721216, 9721986528450592, [frontW12, frontW2, frontW3, frontW16, frontW1, frontW4, frontW5, frontW6]⟩, ⟨18229723555195321596, 10003462578903072, [frontW13, frontW2, frontW3, frontW16, frontW1, frontW4, frontW5, frontW6]⟩, ⟨14757170082422194176, 9717590629419040, [frontW14, frontW2, frontW5, frontW16, frontW1, frontW3, frontW4, frontW6]⟩, ⟨17361376567555522560, 10280538435356704, [frontW15, frontW3, frontW5, frontW16, frontW1, frontW2, frontW4, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k11_eq : p18446744073709551615_cert_s0_k11_computed = p18446744073709551615_cert_s0_k11 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s11_p0 : ((p18446744073709551615_cert_s0_k11).take 14).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s11_p14 : ((p18446744073709551615_cert_s0_k11).drop 14).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s11 : (p18446744073709551615_cert_s0_k11).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k11 (p18446744073709551615_f 10) 14 p18446744073709551615_cert_s0_s11_p0 (p18446744073709551615_cert_s0_s11_p14)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p11 : (((p18446744073709551615_cert_k0).drop 11).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 17717723523065117864 729020550644433751 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 11).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k11_eq p18446744073709551615_cert_s0_s11)
def p18446744073709551615_cert_s0_k12_computed : List St := (((p18446744073709551615_cert_k0).drop 12).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k12 : List St := [⟨2459565876494606882, 9721988675934240, [frontW47, frontW17, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨13527612320720337851, 9440582418700320, [frontW48, frontW17, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨3472328296227680304, 9722123967404064, [frontW49, frontW17, frontW3, frontW1, frontW4, frontW5, frontW6]⟩, ⟨17578661999652631539, 9440650064435232, [frontW50, frontW17, frontW3, frontW1, frontW4, frontW5, frontW6]⟩, ⟨3689292520605548544, 9717728068372512, [frontW51, frontW17, frontW5, frontW1, frontW3, frontW4, frontW6]⟩, ⟨3689348813882916864, 9722126114625568, [frontW52, frontW17, frontW1, frontW3, frontW4, frontW5]⟩, ⟨11574427654092267680, 10003461505161248, [frontW8, frontW1, frontW3, frontW17, frontW4, frontW5, frontW6]⟩, ⟨18085043209519168250, 10003531298379808, [frontW9, frontW1, frontW3, frontW17, frontW4, frontW5, frontW6]⟩, ⟨18422818335611355050, 10003532372121632, [frontW10, frontW1, frontW17, frontW3, frontW5, frontW6]⟩, ⟨12297641735351828480, 9999065606129696, [frontW11, frontW1, frontW5, frontW17, frontW3, frontW4, frontW6]⟩, ⟨17361376567555522560, 9999200897599520, [frontW15, frontW3, frontW5, frontW17, frontW1, frontW4, frontW6]⟩, ⟨14757395258967641292, 9722126114887712, [frontW2, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨14757395258967641292, 9440651138177056, [frontW2, frontW17, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨6148914691236517205, 10003532372121632, [frontW16, frontW17, frontW3, frontW4, frontW5, frontW6]⟩, ⟨6148914691236517205, 10003463652644896, [frontW16, frontW1, frontW17, frontW3, frontW4, frontW5, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k12_eq : p18446744073709551615_cert_s0_k12_computed = p18446744073709551615_cert_s0_k12 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s12_p0 : ((p18446744073709551615_cert_s0_k12).take 8).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s12_p8 : ((p18446744073709551615_cert_s0_k12).drop 8).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s12 : (p18446744073709551615_cert_s0_k12).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k12 (p18446744073709551615_f 10) 8 p18446744073709551615_cert_s0_s12_p0 (p18446744073709551615_cert_s0_s12_p8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p12 : (((p18446744073709551615_cert_k0).drop 12).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 17717723523065117864 729020550644433751 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 12).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k12_eq p18446744073709551615_cert_s0_s12)
def p18446744073709551615_cert_s0_k13_computed : List St := (((p18446744073709551615_cert_k0).drop 13).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k13 : List St := [⟨2459565876494606882, 9721988675934240, [frontW47, frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨2459565876494606882, 9440513699223584, [frontW47, frontW17, frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨13527612320720337851, 9440582418700320, [frontW48, frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨13527612320720337851, 9159107441989664, [frontW48, frontW17, frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨3472328296227680304, 9722123967404064, [frontW49, frontW3, frontW2, frontW1, frontW4, frontW5, frontW6]⟩, ⟨3472328296227680304, 9440648990693408, [frontW49, frontW17, frontW3, frontW2, frontW1, frontW4, frontW5, frontW6]⟩, ⟨17578661999652631539, 9440650064435232, [frontW50, frontW3, frontW2, frontW1, frontW4, frontW5, frontW6]⟩, ⟨17578661999652631539, 9159175087724576, [frontW50, frontW17, frontW3, frontW2, frontW1, frontW4, frontW5, frontW6]⟩, ⟨3689292520605548544, 9717728068372512, [frontW51, frontW5, frontW2, frontW1, frontW3, frontW4, frontW6]⟩, ⟨3689292520605548544, 9436253091661856, [frontW51, frontW17, frontW5, frontW2, frontW1, frontW3, frontW4, frontW6]⟩, ⟨3689348813882916864, 9722126114625568, [frontW52, frontW2, frontW1, frontW3, frontW4, frontW5]⟩, ⟨3689348813882916864, 9440651137914912, [frontW52, frontW17, frontW2, frontW1, frontW3, frontW4, frontW5]⟩, ⟨9838263505978427528, 9440513699223584, [frontW0, frontW1, frontW17, frontW3, frontW4, frontW5, frontW6]⟩, ⟨9838263505978427528, 9159038722512928, [frontW0, frontW2, frontW1, frontW17, frontW3, frontW4, frontW5, frontW6]⟩, ⟨17216961135462248174, 9722057395410976, [frontW7, frontW1, frontW17, frontW3, frontW4, frontW5, frontW6]⟩, ⟨17216961135462248174, 9440582418700320, [frontW7, frontW2, frontW1, frontW17, frontW3, frontW4, frontW5, frontW6]⟩, ⟨13889313184910721216, 9440648990693408, [frontW12, frontW3, frontW17, frontW1, frontW4, frontW5, frontW6]⟩, ⟨13889313184910721216, 9159174013982752, [frontW12, frontW2, frontW3, frontW17, frontW1, frontW4, frontW5, frontW6]⟩, ⟨18229723555195321596, 9722125041145888, [frontW13, frontW3, frontW17, frontW1, frontW4, frontW5, frontW6]⟩, ⟨18229723555195321596, 9440650064435232, [frontW13, frontW2, frontW3, frontW17, frontW1, frontW4, frontW5, frontW6]⟩, ⟨14757170082422194176, 9436253091661856, [frontW14, frontW5, frontW17, frontW1, frontW3, frontW4, frontW6]⟩, ⟨14757170082422194176, 9154778114951200, [frontW14, frontW2, frontW5, frontW17, frontW1, frontW3, frontW4, frontW6]⟩, ⟨11574427654092267680, 9721986528450592, [frontW8, frontW1, frontW3, frontW17, frontW2, frontW4, frontW5, frontW6]⟩, ⟨18085043209519168250, 9722056321669152, [frontW9, frontW1, frontW3, frontW17, frontW2, frontW4, frontW5, frontW6]⟩, ⟨18422818335611355050, 9722057395410976, [frontW10, frontW1, frontW17, frontW2, frontW3, frontW5, frontW6]⟩, ⟨12297641735351828480, 9717590629419040, [frontW11, frontW1, frontW5, frontW17, frontW2, frontW3, frontW4, frontW6]⟩, ⟨17361376567555522560, 9717725920888864, [frontW15, frontW3, frontW5, frontW17, frontW2, frontW1, frontW4, frontW6]⟩, ⟨6148914691236517205, 9722057395410976, [frontW16, frontW17, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨6148914691236517205, 9721988675934240, [frontW16, frontW1, frontW17, frontW2, frontW3, frontW4, frontW5, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k13_eq : p18446744073709551615_cert_s0_k13_computed = p18446744073709551615_cert_s0_k13 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s13_p0 : ((p18446744073709551615_cert_s0_k13).take 10).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s13_p10 : (((p18446744073709551615_cert_s0_k13).drop 10).take 1).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s13_p11 : (((p18446744073709551615_cert_s0_k13).drop 11).take 11).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s13_p22 : (((p18446744073709551615_cert_s0_k13).drop 22).take 6).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s13_p28 : ((p18446744073709551615_cert_s0_k13).drop 28).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s13 : (p18446744073709551615_cert_s0_k13).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k13 (p18446744073709551615_f 10) 10 p18446744073709551615_cert_s0_s13_p0 (all_next p18446744073709551615_cert_s0_k13 (p18446744073709551615_f 10) 10 1 p18446744073709551615_cert_s0_s13_p10 (all_next p18446744073709551615_cert_s0_k13 (p18446744073709551615_f 10) 11 11 p18446744073709551615_cert_s0_s13_p11 (all_next p18446744073709551615_cert_s0_k13 (p18446744073709551615_f 10) 22 6 p18446744073709551615_cert_s0_s13_p22 (p18446744073709551615_cert_s0_s13_p28))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p13 : (((p18446744073709551615_cert_k0).drop 13).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 17717723523065117864 729020550644433751 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 13).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k13_eq p18446744073709551615_cert_s0_s13)
def p18446744073709551615_cert_s0_k14_computed : List St := (((p18446744073709551615_cert_k0).drop 14).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k14 : List St := [⟨723401728380766730, 10284936481871904, [frontW53, frontW18, frontW1, frontW2, frontW4, frontW5, frontW6]⟩, ⟨12659530246663417775, 10285004127606816, [frontW54, frontW18, frontW1, frontW2, frontW4, frontW5, frontW6]⟩, ⟨868082074056920076, 9722123967404064, [frontW55, frontW18, frontW2, frontW1, frontW4, frontW5, frontW6]⟩, ⟨14974415777481871311, 10003597870372896, [frontW56, frontW18, frontW2, frontW1, frontW4, frontW5, frontW6]⟩, ⟨1085086035472220160, 10280675874310176, [frontW57, frontW18, frontW5, frontW1, frontW2, frontW4, frontW6]⟩, ⟨1085102592318504960, 10285073920563232, [frontW58, frontW18, frontW1, frontW2, frontW4, frontW5]⟩, ⟨9838263505978427528, 9721987602192416, [frontW0, frontW1, frontW2, frontW18, frontW4, frontW5, frontW6]⟩, ⟨17216961135462248174, 10003531298379808, [frontW7, frontW1, frontW2, frontW18, frontW4, frontW5, frontW6]⟩, ⟨18422818335611355050, 10285006275090464, [frontW10, frontW1, frontW18, frontW2, frontW5, frontW6]⟩, ⟨12297641735351828480, 10280539509098528, [frontW11, frontW1, frontW5, frontW18, frontW2, frontW4, frontW6]⟩, ⟨14757170082422194176, 9717726994630688, [frontW14, frontW2, frontW5, frontW18, frontW1, frontW4, frontW6]⟩, ⟨17361641481138401520, 10285073920825376, [frontW3, frontW1, frontW2, frontW4, frontW5, frontW6]⟩, ⟨17361641481138401520, 10285072847083552, [frontW3, frontW18, frontW1, frontW2, frontW4, frontW5, frontW6]⟩, ⟨6148914691236517205, 10285006275090464, [frontW16, frontW18, frontW2, frontW4, frontW5, frontW6]⟩, ⟨6148914691236517205, 10284937555613728, [frontW16, frontW1, frontW18, frontW2, frontW4, frontW5, frontW6]⟩, ⟨3689348814741910323, 10003600017856544, [frontW17, frontW18, frontW1, frontW4, frontW5, frontW6]⟩, ⟨3689348814741910323, 9722125041145888, [frontW17, frontW2, frontW18, frontW1, frontW4, frontW5, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k14_eq : p18446744073709551615_cert_s0_k14_computed = p18446744073709551615_cert_s0_k14 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s14_p0 : ((p18446744073709551615_cert_s0_k14).take 8).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s14_p8 : (((p18446744073709551615_cert_s0_k14).drop 8).take 8).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s14_p16 : ((p18446744073709551615_cert_s0_k14).drop 16).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s14 : (p18446744073709551615_cert_s0_k14).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k14 (p18446744073709551615_f 10) 8 p18446744073709551615_cert_s0_s14_p0 (all_next p18446744073709551615_cert_s0_k14 (p18446744073709551615_f 10) 8 8 p18446744073709551615_cert_s0_s14_p8 (p18446744073709551615_cert_s0_s14_p16))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p14 : (((p18446744073709551615_cert_k0).drop 14).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 17717723523065117864 729020550644433751 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 14).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k14_eq p18446744073709551615_cert_s0_s14)
def p18446744073709551615_cert_s0_k15_computed : List St := (((p18446744073709551615_cert_k0).drop 15).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k15 : List St := [⟨723401728380766730, 10284936481871904, [frontW53, frontW1, frontW3, frontW2, frontW4, frontW5, frontW6]⟩, ⟨723401728380766730, 10284935408130080, [frontW53, frontW18, frontW1, frontW3, frontW2, frontW4, frontW5, frontW6]⟩, ⟨12659530246663417775, 10285004127606816, [frontW54, frontW1, frontW3, frontW2, frontW4, frontW5, frontW6]⟩, ⟨868082074056920076, 9722123967404064, [frontW55, frontW2, frontW3, frontW1, frontW4, frontW5, frontW6]⟩, ⟨868082074056920076, 9722122893662240, [frontW55, frontW18, frontW2, frontW3, frontW1, frontW4, frontW5, frontW6]⟩, ⟨14974415777481871311, 10003597870372896, [frontW56, frontW2, frontW3, frontW1, frontW4, frontW5, frontW6]⟩, ⟨1085086035472220160, 10280675874310176, [frontW57, frontW5, frontW3, frontW1, frontW2, frontW4, frontW6]⟩, ⟨1085086035472220160, 10280674800568352, [frontW57, frontW18, frontW5, frontW3, frontW1, frontW2, frontW4, frontW6]⟩, ⟨1085102592318504960, 10285073920563232, [frontW58, frontW3, frontW1, frontW2, frontW4, frontW5]⟩, ⟨1085102592318504960, 10285072846821408, [frontW58, frontW18, frontW3, frontW1, frontW2, frontW4, frontW5]⟩, ⟨11574427654092267680, 10284935408130080, [frontW8, frontW1, frontW18, frontW2, frontW4, frontW5, frontW6]⟩, ⟨18085043209519168250, 10285005201348640, [frontW9, frontW1, frontW18, frontW2, frontW4, frontW5, frontW6]⟩, ⟨18085043209519168250, 10285004127606816, [frontW9, frontW3, frontW1, frontW18, frontW2, frontW4, frontW5, frontW6]⟩, ⟨13889313184910721216, 9722122893662240, [frontW12, frontW2, frontW18, frontW1, frontW4, frontW5, frontW6]⟩, ⟨18229723555195321596, 10003598944114720, [frontW13, frontW2, frontW18, frontW1, frontW4, frontW5, frontW6]⟩, ⟨18229723555195321596, 10003597870372896, [frontW13, frontW3, frontW2, frontW18, frontW1, frontW4, frontW5, frontW6]⟩, ⟨17361376567555522560, 10280674800568352, [frontW15, frontW5, frontW18, frontW1, frontW2, frontW4, frontW6]⟩, ⟨9838263505978427528, 9721986528450592, [frontW0, frontW1, frontW2, frontW18, frontW3, frontW4, frontW5, frontW6]⟩, ⟨17216961135462248174, 10003530224637984, [frontW7, frontW1, frontW2, frontW18, frontW3, frontW4, frontW5, frontW6]⟩, ⟨18422818335611355050, 10285005201348640, [frontW10, frontW1, frontW18, frontW3, frontW2, frontW5, frontW6]⟩, ⟨12297641735351828480, 10280538435356704, [frontW11, frontW1, frontW5, frontW18, frontW3, frontW2, frontW4, frontW6]⟩, ⟨14757170082422194176, 9717725920888864, [frontW14, frontW2, frontW5, frontW18, frontW3, frontW1, frontW4, frontW6]⟩, ⟨6148914691236517205, 10285005201348640, [frontW16, frontW18, frontW3, frontW2, frontW4, frontW5, frontW6]⟩, ⟨6148914691236517205, 10284936481871904, [frontW16, frontW1, frontW18, frontW3, frontW2, frontW4, frontW5, frontW6]⟩, ⟨3689348814741910323, 10003598944114720, [frontW17, frontW18, frontW3, frontW1, frontW4, frontW5, frontW6]⟩, ⟨3689348814741910323, 9722123967404064, [frontW17, frontW2, frontW18, frontW3, frontW1, frontW4, frontW5, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k15_eq : p18446744073709551615_cert_s0_k15_computed = p18446744073709551615_cert_s0_k15 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s15_p0 : ((p18446744073709551615_cert_s0_k15).take 8).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s15_p8 : (((p18446744073709551615_cert_s0_k15).drop 8).take 9).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s15_p17 : (((p18446744073709551615_cert_s0_k15).drop 17).take 8).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s15_p25 : ((p18446744073709551615_cert_s0_k15).drop 25).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s15 : (p18446744073709551615_cert_s0_k15).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k15 (p18446744073709551615_f 10) 8 p18446744073709551615_cert_s0_s15_p0 (all_next p18446744073709551615_cert_s0_k15 (p18446744073709551615_f 10) 8 9 p18446744073709551615_cert_s0_s15_p8 (all_next p18446744073709551615_cert_s0_k15 (p18446744073709551615_f 10) 17 8 p18446744073709551615_cert_s0_s15_p17 (p18446744073709551615_cert_s0_s15_p25)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p15 : (((p18446744073709551615_cert_k0).drop 15).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 17717723523065117864 729020550644433751 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 15).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k15_eq p18446744073709551615_cert_s0_s15)
def p18446744073709551615_cert_s0_k16_computed : List St := ((p18446744073709551615_cert_k0).drop 16).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k16 : List St := [⟨9838263505978427528, 9717590629419040, [frontW0, frontW1, frontW2, frontW19, frontW3, frontW4, frontW6]⟩, ⟨17216961135462248174, 9999134325606432, [frontW7, frontW1, frontW2, frontW19, frontW3, frontW4, frontW6]⟩, ⟨11574427654092267680, 10280538435356704, [frontW8, frontW1, frontW3, frontW19, frontW2, frontW4, frontW6]⟩, ⟨18085043209519168250, 10280608228575264, [frontW9, frontW1, frontW3, frontW19, frontW2, frontW4, frontW6]⟩, ⟨18422818335611355050, 10280609302317088, [frontW10, frontW1, frontW19, frontW2, frontW3, frontW6]⟩, ⟨13889313184910721216, 9717725920888864, [frontW12, frontW2, frontW3, frontW19, frontW1, frontW4, frontW6]⟩, ⟨18229723555195321596, 9999201971341344, [frontW13, frontW2, frontW3, frontW19, frontW1, frontW4, frontW6]⟩, ⟨6148914691236517205, 10280609302317088, [frontW16, frontW19, frontW2, frontW3, frontW4, frontW6]⟩, ⟨6148914691236517205, 10280540582840352, [frontW16, frontW1, frontW19, frontW2, frontW3, frontW4, frontW6]⟩, ⟨3689348814741910323, 9999203045083168, [frontW17, frontW19, frontW1, frontW3, frontW4, frontW6]⟩, ⟨3689348814741910323, 9717728068372512, [frontW17, frontW2, frontW19, frontW1, frontW3, frontW4, frontW6]⟩, ⟨1085102592571150095, 10280676948052000, [frontW18, frontW19, frontW1, frontW2, frontW4, frontW6]⟩, ⟨1085102592571150095, 10280675874310176, [frontW18, frontW3, frontW19, frontW1, frontW2, frontW4, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k16_eq : p18446744073709551615_cert_s0_k16_computed = p18446744073709551615_cert_s0_k16 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s16_p0 : ((p18446744073709551615_cert_s0_k16).take 10).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s16_p10 : ((p18446744073709551615_cert_s0_k16).drop 10).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s16 : (p18446744073709551615_cert_s0_k16).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k16 (p18446744073709551615_f 10) 10 p18446744073709551615_cert_s0_s16_p0 (p18446744073709551615_cert_s0_s16_p10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p16 : ((p18446744073709551615_cert_k0).drop 16).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 17717723523065117864 729020550644433751 p18446744073709551615_M p18446744073709551615_g 8 ((p18446744073709551615_cert_k0).drop 16) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k16_eq p18446744073709551615_cert_s0_s16)
lemma p18446744073709551615_cert_s0 : (p18446744073709551615_cert_k0).all (p18446744073709551615_f 11) = true :=
  all_first p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 1 p18446744073709551615_cert_s0_p0 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 1 1 p18446744073709551615_cert_s0_p1 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 2 1 p18446744073709551615_cert_s0_p2 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 3 1 p18446744073709551615_cert_s0_p3 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 4 1 p18446744073709551615_cert_s0_p4 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 5 1 p18446744073709551615_cert_s0_p5 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 6 1 p18446744073709551615_cert_s0_p6 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 7 1 p18446744073709551615_cert_s0_p7 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 8 1 p18446744073709551615_cert_s0_p8 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 9 1 p18446744073709551615_cert_s0_p9 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 10 1 p18446744073709551615_cert_s0_p10 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 11 1 p18446744073709551615_cert_s0_p11 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 12 1 p18446744073709551615_cert_s0_p12 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 13 1 p18446744073709551615_cert_s0_p13 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 14 1 p18446744073709551615_cert_s0_p14 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 15 1 p18446744073709551615_cert_s0_p15 (p18446744073709551615_cert_s0_p16))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_p0 : (p18446744073709551615_root).all (p18446744073709551615_f 12) = true :=
  expand_refute 18446744073709551615 17717723523065117864 729020550644433751 p18446744073709551615_M p18446744073709551615_g 9 (p18446744073709551615_root) (by decide +kernel) (frontAll p18446744073709551615_cert_k0_eq p18446744073709551615_cert_s0)
lemma p18446744073709551615_cert : (p18446744073709551615_root).all (p18446744073709551615_f 12) = true :=
  p18446744073709551615_cert_p0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma main_refute : SubRefute 18446744073709551615 12 :=
  prove_submat (M := 18446744073709551615) (target := 17717723523065117864) (ngoal := 729020550644433751) (m60 := p18446744073709551615_M) (guard := p18446744073709551615_g) (binit := p18446744073709551615_b) (K := 12) (lanes := p18446744073709551615_L) (inpw := p18446744073709551615_I) (by decide +kernel) (ball_cons node71777214294589695 (ball_cons node18446744069414584320 (ball_cons node18446462603027742720 (ball_cons node4294967295 (ball_cons node71777214277877760 (ball_cons node1085102592571150095 (ball_cons node6148914691236517205 (ball_cons node18446462598732840960 (ball_cons node3689348814741910323 ball_nil))))))))) p18446744073709551615_cert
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
end PEqualNP.Outside.V_meta_129705__k13.Coach007_V_meta_127671
namespace PEqualNP.Outside.V_meta_129705__k13.Proof
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [3, 0]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 9]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [13, 12]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [17, 16]⟩], 18⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 (fun x : Fin 6 → Bool => (17717723523065117864 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness, by simp [FanInTwo, witness], by decide, by decide +kernel⟩
end PEqualNP.Outside.V_meta_129705__k13.Proof

theorem PEqualNP.Outside.V_meta_129705__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17717723523065117864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17717723523065117864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129705__k13.Proof.upper, PEqualNP.Outside.V_meta_129705__k13.Coach007_V_meta_127671.lower⟩
