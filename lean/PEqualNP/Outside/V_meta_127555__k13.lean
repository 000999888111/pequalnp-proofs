import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127555__k13.Coach007_V_meta_127671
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

def sampleMask : List ℕ := [256, 0, 67649728, 8913024, 272650688, 8320, 0, 0, 0, 16785664, 83902720, 565248, 0, 0, 0, 0, 83886336, 25690112, 71827520, 0, 1346371648, 281542656, 0, 0, 0, 285212672, 0, 84410368, 0, 1358962688, 0, 1149280384]

def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  let all := originalPairs M target cells
  if M = 2 ^ 65 then
    (all.filter fun pq => (sampleMask.getD pq.1 0).testBit pq.2) ++ all.take 1
  else all

lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hp
  apply valid_originalPairs M target cells pq
  unfold mkPairs at hp
  split at hp
  · rcases List.mem_append.mp hp with hf | ht
    · exact (List.mem_filter.mp hf).1
    · exact (List.take_sublist _ _).subset ht
  · exact hp

lemma positive_mkPairs {M target : ℕ} {cells : List ℕ}
    (h : 0 < (originalPairs M target cells).length) : 0 < (mkPairs M target cells).length := by
  unfold mkPairs
  split
  · simp only [List.length_append, List.length_take]
    omega
  · exact h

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

def chains : List FourRows := [⟨13, 29, 31, 63⟩, ⟨5, 29, 31, 63⟩, ⟨5, 23, 31, 63⟩, ⟨5, 21, 31, 63⟩, ⟨20, 29, 31, 63⟩, ⟨24, 29, 31, 63⟩, ⟨22, 23, 31, 63⟩, ⟨13, 15, 31, 63⟩, ⟨28, 29, 31, 63⟩, ⟨14, 15, 31, 63⟩, ⟨6, 23, 31, 63⟩, ⟨6, 7, 31, 63⟩]

def chainCheck (cell target m k : ℕ) (ws : List W) : Bool :=
  if (lenW ws)+1 = k ∧ cell = 18446744073709551615 ∧ target = 6871504007224914032 then
    if chains.any (fun c => ws.all (goodWire c)) then disjPairGo m ws 0 0 else true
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

theorem chain_rows : ∀ c ∈ chains,
    ((18446744073709551615 : ℕ).testBit c.p=true ∧ (18446744073709551615 : ℕ).testBit c.q=true ∧
     (18446744073709551615 : ℕ).testBit c.r=true ∧ (18446744073709551615 : ℕ).testBit c.s=true) ∧
    ((6871504007224914032 : ℕ).testBit c.p=true ∧ (6871504007224914032 : ℕ).testBit c.q=false ∧
     (6871504007224914032 : ℕ).testBit c.r=true ∧ (6871504007224914032 : ℕ).testBit c.s=false) := by
  intro c hc; unfold chains at hc; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem chainCheck_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) : chainCheck M target (2^pairs.length-1) k ws=true := by
  unfold chainCheck; split
  next hg =>
    obtain ⟨hs,rfl,rfl⟩ := hg
    split
    next hc =>
      obtain ⟨c,hc,hw⟩ := List.any_eq_true.mp hc
      obtain ⟨n,ht⟩ := countTrace h
      obtain ⟨hm,hgoal⟩ := chain_rows c hc
      have hn := twoNeg ht hm hgoal (fun u hu => by
        obtain ⟨w,hw',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
        exact goodWire_up c w (List.all_eq_true.mp hw w hw'))
      have hb := countBound ht
      rw [lenW_eq] at hs
      have he : (ws.map W.tt).toFinset.card=ws.length := by rw [List.toFinset_card_of_nodup hnd,List.length_map]
      have htight : (ws.map W.tt).toFinset.card+n=zs.length+1 := by omega
      obtain ⟨R,S,hR,hS,hd,hcov⟩ := countTightSplit hp ht htight
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hd
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp,by simp⟩)
    next => rfl
  next => rfl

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
        have hg := chainCheck_live hp hnd hwf (livePor_to_trace hpor) hle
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
def TARGET_FULL : ℕ := 6871504007224914032

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def f (x : Fin 6 → Bool) : Bool := (6871504007224914032 : ℕ).testBit (tableIndex x)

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
lemma node2852170240 : SubRefute 2852170240 5 :=
  prove_node (M := 2852170240) (target := 2315264000) (ngoal := 536906240) (m60 := (2 ^ 16 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node11529390970613309440 : SubRefute 11529390970613309440 5 :=
  prove_node (M := 11529390970613309440) (target := 35186519580672) (ngoal := 11529355784093728768) (m60 := (2 ^ 15 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node186916976765440 : SubRefute 186916976765440 4 :=
  prove_node (M := 186916976765440) (target := 43980465119232) (ngoal := 142936511646208) (m60 := (2 ^ 15 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node12249977903424471040 : SubRefute 12249977903424471040 4 :=
  prove_node (M := 12249977903424471040) (target := 720619920844390400) (ngoal := 11529357982580080640) (m60 := (2 ^ 16 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node9799982325021313024 : SubRefute 9799982325021313024 3 :=
  prove_node (M := 9799982325021313024) (target := 576469550678147072) (ngoal := 9223512774343165952) (m60 := (2 ^ 16 - 1)) (guard := packedGuard 0) (binit := packedBInit 3 []) (K := 3) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node186916976721920 : SubRefute 186916976721920 3 :=
  prove_node (M := 186916976721920) (target := 43980465111040) (ngoal := 142936511610880) (m60 := (2 ^ 4 - 1)) (guard := packedGuard 0) (binit := packedBInit 3 []) (K := 3) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node2684395520 : SubRefute 2684395520 3 :=
  prove_node (M := 2684395520) (target := 2147491840) (ngoal := 536903680) (m60 := (2 ^ 4 - 1)) (guard := packedGuard 0) (binit := packedBInit 3 []) (K := 3) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node570434048 : SubRefute 570434048 3 :=
  prove_node (M := 570434048) (target := 33562624) (ngoal := 536871424) (m60 := (2 ^ 4 - 1)) (guard := packedGuard 0) (binit := packedBInit 3 []) (K := 3) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node2449995580684894208 : SubRefute 2449995580684894208 3 :=
  prove_node (M := 2449995580684894208) (target := 144150372447944704) (ngoal := 2305845208236949504) (m60 := (2 ^ 4 - 1)) (guard := packedGuard 0) (binit := packedBInit 3 []) (K := 3) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node12249977906276641280 : SubRefute 12249977906276641280 8 :=
  prove_node (M := 12249977906276641280) (target := 720619923159654400) (ngoal := 11529357983116986880) (m60 := (2 ^ 64 - 1)) (guard := packedGuard 9) (binit := packedBInit 8 [(2852170240, 6), (11529390970613309440, 6), (186916976765440, 5), (12249977903424471040, 5), (9799982325021313024, 4), (186916976721920, 4), (2684395520, 4), (570434048, 4), (2449995580684894208, 4)]) (K := 8) (lanes := [(2852170240, 6), (11529390970613309440, 6), (186916976765440, 5), (12249977903424471040, 5), (9799982325021313024, 4), (186916976721920, 4), (2684395520, 4), (570434048, 4), (2449995580684894208, 4)]) (ball_cons node2852170240 (ball_cons node11529390970613309440 (ball_cons node186916976765440 (ball_cons node12249977903424471040 (ball_cons node9799982325021313024 (ball_cons node186916976721920 (ball_cons node2684395520 (ball_cons node570434048 (ball_cons node2449995580684894208 ball_nil))))))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node4278255360 : SubRefute 4278255360 7 :=
  prove_node (M := 4278255360) (target := 3741347840) (ngoal := 536907520) (m60 := (2 ^ 60 - 1)) (guard := packedGuard 0) (binit := packedBInit 7 []) (K := 7) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node14699973487531969536 : SubRefute 14699973487531969536 6 :=
  prove_node (M := 14699973487531969536) (target := 5476460713188802560) (ngoal := 9223512774343166976) (m60 := (2 ^ 55 - 1)) (guard := packedGuard 0) (binit := packedBInit 6 []) (K := 6) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node17294086455919964160 : SubRefute 17294086455919964160 6 :=
  prove_node (M := 17294086455919964160) (target := 5764730671826235392) (ngoal := 11529355784093728768) (m60 := (2 ^ 55 - 1)) (guard := packedGuard 0) (binit := packedBInit 6 []) (K := 6) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node280375465148160 : SubRefute 280375465148160 5 :=
  prove_node (M := 280375465148160) (target := 136339441872896) (ngoal := 144036023275264) (m60 := (2 ^ 64 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node18374966855136706560 : SubRefute 18374966855136706560 5 :=
  prove_node (M := 18374966855136706560) (target := 6845607773044998144) (ngoal := 11529359082091708416) (m60 := (2 ^ 55 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node280375465082880 : SubRefute 280375465082880 4 :=
  prove_node (M := 280375465082880) (target := 136339441844224) (ngoal := 144036023238656) (m60 := (2 ^ 15 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

def p18374966859414961920_L : List (ℕ × ℕ) := [(12249977906276641280, 9), (4278255360, 8), (14699973487531969536, 7), (17294086455919964160, 7), (280375465148160, 6), (18374966855136706560, 6), (2852170240, 6), (11529390970613309440, 6), (280375465082880, 5)]
def p18374966859414961920_M : ℕ := 2 ^ 231 - 1
def p18374966859414961920_g : ℕ := 9150170671482912
def p18374966859414961920_b : ℕ := 10575416981862561
def p18374966859414961920_w0 : ℕ := Nat.lor (Nat.shiftLeft 131008 64) 576179277393788943
def p18374966859414961920_w1 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w0 64) 18302699220018143228
def p18374966859414961920_w2 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w1 64) 36011204837111808
def p18374966859414961920_w3 : ℕ := Nat.lor (Nat.shiftLeft 531224719037 64) 15545009050878835631
def p18374966859414961920_w4 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w3 64) 8497938281147096811
def p18374966859414961920_w5 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w4 64) 15959542625568937914
def p18374966859414961920_w6 : ℕ := Nat.lor (Nat.shiftLeft 4416 64) 19421773395296256
def p18374966859414961920_w7 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w6 64) 9943950348056002836
def p18374966859414961920_w8 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w7 64) 1213860837206016
def p18374966859414961920_w9 : ℕ := Nat.lor (Nat.shiftLeft 531224596861 64) 15007673320275639200
def p18374966859414961920_w10 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w9 64) 10083139757240959255
def p18374966859414961920_w11 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w10 64) 15925959142406238138
def p18374966859414961920_w12 : ℕ := Nat.lor (Nat.shiftLeft 549487509503 64) 17870283458777972751
def p18374966859414961920_w13 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w12 64) 18446744073692782591
def p18374966859414961920_w14 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w13 64) 18410715285276327936
def p18374966859414961920_w15 : ℕ := Nat.lor (Nat.shiftLeft 351285102376 64) 16509250192005812682
def p18374966859414961920_w16 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w15 64) 4127312548001453170
def p18374966859414961920_w17 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w16 64) 10255200173855139100
def p18374966859414961920_w18 : ℕ := Nat.lor (Nat.shiftLeft 198373849303 64) 1729382306503720965
def p18374966859414961920_w19 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w18 64) 14319431525702044557
def p18374966859414961920_w20 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w19 64) 8178536926404411392
def p18374966859414961920_w21 : ℕ := Nat.lor (Nat.shiftLeft 198545291479 64) 2097731346235281861
def p18374966859414961920_w22 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w21 64) 14319431525712759693
def p18374966859414961920_w23 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w22 64) 8201558741387633948
def p18374966859414961920_w24 : ℕ := Nat.lor (Nat.shiftLeft 549755682816 64) 137438953456
def p18374966859414961920_w25 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w24 64) 70368744169472
def p18374966859414961920_w26 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w25 64) 8589934591
def p18374966859414961920_w27 : ℕ := Nat.lor (Nat.shiftLeft 494162529337 64) 9741539005217403662
def p18374966859414961920_w28 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w27 64) 7047070769731738819
def p18374966859414961920_w29 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w28 64) 10985139729287710512
def p18374966859414961920_w30 : ℕ := Nat.lor (Nat.shiftLeft 55593271296 64) 13898321136
def p18374966859414961920_w31 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w30 64) 7115940421632
def p18374966859414961920_w32 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w31 64) 868645071
def p18374966859414961920_w33 : ℕ := Nat.lor (Nat.shiftLeft 55593389113 64) 9741538895575092478
def p18374966859414961920_w34 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w33 64) 7047014632868412611
def p18374966859414961920_w35 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w34 64) 10985139722435066063
def p18374966859414961920_w36 : ℕ := Nat.lor (Nat.shiftLeft 549755813887 64) 18446743936270598144
def p18374966859414961920_w37 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w36 64) 70368744177663
def p18374966859414961920_w38 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w37 64) 18446744065119617024
def p18374966859414961920_w39 : ℕ := Nat.lor (Nat.shiftLeft 421112416305 64) 441568373039456780
def p18374966859414961920_w40 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w39 64) 4722078111687252099
def p18374966859414961920_w41 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w40 64) 1180519527921813024
def p18374966859414961920_w42 : ℕ := Nat.lor (Nat.shiftLeft 128643397582 64) 18005175668509245440
def p18374966859414961920_w43 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w42 64) 16466354890620
def p18374966859414961920_w44 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w43 64) 17266224543777685504
def p18374966859414961920_w45 : ℕ := Nat.lor (Nat.shiftLeft 128643397582 64) 18005175773787349516
def p18374966859414961920_w46 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w45 64) 4722040675652855676
def p18374966859414961920_w47 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w46 64) 17266224550357567008
def p18374966859414961920_w48 : ℕ := Nat.lor (Nat.shiftLeft 549755813887 64) 18446744073709551615
def p18374966859414961920_w49 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w48 64) 18446673704965373952
def p18374966859414961920_w50 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w49 64) 0
def p18374966859414961920_w51 : ℕ := Nat.lor (Nat.shiftLeft 532836118590 64) 558719165886659599
def p18374966859414961920_w52 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w51 64) 9363051828326440707
def p18374966859414961920_w53 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w52 64) 16175821012363773888
def p18374966859414961920_w54 : ℕ := Nat.lor (Nat.shiftLeft 16919695297 64) 17888024907822892016
def p18374966859414961920_w55 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w54 64) 9083690079662112768
def p18374966859414961920_w56 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w55 64) 0
def p18374966859414961920_w57 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w54 64) 9083758282685292291
def p18374966859414961920_w58 : ℕ := Nat.lor (Nat.shiftLeft p18374966859414961920_w57 64) 16175821012363773888
def p18374966859414961920_I : List W := [⟨12249977906276641280, p18374966859414961920_w2, p18374966859414961920_w5, p18374966859414961920_w8, p18374966859414961920_w11, 0, 4466765987841, 4466765987841⟩, ⟨14699973487531969536, p18374966859414961920_w14, p18374966859414961920_w17, p18374966859414961920_w20, p18374966859414961920_w23, 0, 4096, 4096⟩, ⟨17294086455919964160, p18374966859414961920_w26, p18374966859414961920_w29, p18374966859414961920_w32, p18374966859414961920_w35, 0, 4398046773248, 4398046773248⟩, ⟨18374686483949813760, p18374966859414961920_w38, p18374966859414961920_w41, p18374966859414961920_w44, p18374966859414961920_w47, 281474993487872, 0, 281474993487872⟩, ⟨18374966855136706560, p18374966859414961920_w50, p18374966859414961920_w53, p18374966859414961920_w56, p18374966859414961920_w58, 68719476800, 281476050452480, 281544769929280⟩]
def p18374966859414961920_root : List St := (p18374966859414961920_I.sublists.filter (okRoot p18374966859414961920_M p18374966859414961920_g p18374966859414961920_b 10)).map (fun l => ⟨0, Nat.sub p18374966859414961920_b (sumC l), l⟩)
abbrev p18374966859414961920_f (k : ℕ) (s : St) : Bool := !noptF 18374966859414961920 6845607776786345984 11529359082628615936 p18374966859414961920_M p18374966859414961920_g k s.ls s.pz s.ws
def p18374966859414961920_cert_k0 : List St := (p18374966859414961920_root).flatMap (kidsL 18374966859414961920 p18374966859414961920_M p18374966859414961920_g 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18374966859414961920_cert_s0_p0 : ((p18374966859414961920_cert_k0).take 9).all (p18374966859414961920_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18374966859414961920_cert_s0_p9 : (((p18374966859414961920_cert_k0).drop 9).take 5).all (p18374966859414961920_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18374966859414961920_cert_s0_p14 : (((p18374966859414961920_cert_k0).drop 14).take 2).all (p18374966859414961920_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18374966859414961920_cert_s0_p16 : ((p18374966859414961920_cert_k0).drop 16).all (p18374966859414961920_f 9) = true := by decide +kernel
lemma p18374966859414961920_cert_s0 : (p18374966859414961920_cert_k0).all (p18374966859414961920_f 9) = true :=
  all_first p18374966859414961920_cert_k0 (p18374966859414961920_f 9) 9 p18374966859414961920_cert_s0_p0 (all_next p18374966859414961920_cert_k0 (p18374966859414961920_f 9) 9 5 p18374966859414961920_cert_s0_p9 (all_next p18374966859414961920_cert_k0 (p18374966859414961920_f 9) 14 2 p18374966859414961920_cert_s0_p14 (p18374966859414961920_cert_s0_p16)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18374966859414961920_cert_p0 : (p18374966859414961920_root).all (p18374966859414961920_f 10) = true :=
  expand_refute 18374966859414961920 6845607776786345984 11529359082628615936 p18374966859414961920_M p18374966859414961920_g 7 (p18374966859414961920_root) (by decide +kernel) p18374966859414961920_cert_s0
lemma p18374966859414961920_cert : (p18374966859414961920_root).all (p18374966859414961920_f 10) = true :=
  p18374966859414961920_cert_p0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node18374966859414961920 : SubRefute 18374966859414961920 10 :=
  prove_submat (M := 18374966859414961920) (target := 6845607776786345984) (ngoal := 11529359082628615936) (m60 := p18374966859414961920_M) (guard := p18374966859414961920_g) (binit := p18374966859414961920_b) (K := 10) (lanes := p18374966859414961920_L) (inpw := p18374966859414961920_I) (by decide +kernel) (ball_cons node12249977906276641280 (ball_cons node4278255360 (ball_cons node14699973487531969536 (ball_cons node17294086455919964160 (ball_cons node280375465148160 (ball_cons node18374966855136706560 (ball_cons node2852170240 (ball_cons node11529390970613309440 (ball_cons node280375465082880 ball_nil))))))))) p18374966859414961920_cert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node2863311530 : SubRefute 2863311530 6 :=
  prove_node (M := 2863311530) (target := 2315264032) (ngoal := 548047498) (m60 := (2 ^ 55 - 1)) (guard := packedGuard 0) (binit := packedBInit 6 []) (K := 6) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node12297829379609722880 : SubRefute 12297829379609722880 6 :=
  prove_node (M := 12297829379609722880) (target := 722871892456767488) (ngoal := 11574957487152955392) (m60 := (2 ^ 63 - 1)) (guard := packedGuard 0) (binit := packedBInit 6 []) (K := 6) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node12297641735351828480 : SubRefute 12297641735351828480 6 :=
  prove_node (M := 12297641735351828480) (target := 722827742508220416) (ngoal := 11574813992843608064) (m60 := (2 ^ 60 - 1)) (guard := packedGuard 0) (binit := packedBInit 6 []) (K := 6) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node11574427654092267680 : SubRefute 11574427654092267680 6 :=
  prove_node (M := 11574427654092267680) (target := 35323958534176) (ngoal := 11574392330133733504) (m60 := (2 ^ 55 - 1)) (guard := packedGuard 0) (binit := packedBInit 6 []) (K := 6) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node47851476196393130 : SubRefute 47851476196393130 5 :=
  prove_node (M := 47851476196393130) (target := 2251971612377120) (ngoal := 45599504584016010) (m60 := (2 ^ 48 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node9838263505978427528 : SubRefute 9838263505978427528 4 :=
  prove_node (M := 9838263505978427528) (target := 578721384851570688) (ngoal := 9259542121126856840) (m60 := (2 ^ 60 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

def p12297829382473034410_L : List (ℕ × ℕ) := [(12249977906276641280, 9), (2863311530, 7), (12297829379609722880, 7), (12297641735351828480, 7), (11574427654092267680, 7), (47851476196393130, 6), (2852170240, 6), (11529390970613309440, 6), (9838263505978427528, 5)]
def p12297829382473034410_M : ℕ := 2 ^ 240 - 1
def p12297829382473034410_g : ℕ := 9150170671482912
def p12297829382473034410_b : ℕ := 10575416965085409
def p12297829382473034410_w0 : ℕ := Nat.lor (Nat.shiftLeft 281474708275455 64) 18442240478377144320
def p12297829382473034410_w1 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w0 64) 72057594037927935
def p12297829382473034410_w2 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w1 64) 17293822569102704640
def p12297829382473034410_w3 : ℕ := Nat.lor (Nat.shiftLeft 181605885982373 64) 3128403835570842194
def p12297829382473034410_w4 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w3 64) 13160973221714371883
def p12297829382473034410_w5 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w4 64) 7661386736624882358
def p12297829382473034410_w6 : ℕ := Nat.lor (Nat.shiftLeft 99868995485786 64) 15316742334210936832
def p12297829382473034410_w7 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w6 64) 25566487226440404
def p12297829382473034410_w8 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w7 64) 10376293541461622784
def p12297829382473034410_w9 : ℕ := Nat.lor (Nat.shiftLeft 99869168678490 64) 15319648025615571538
def p12297829382473034410_w10 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w9 64) 13140048602129324756
def p12297829382473034410_w11 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w10 64) 11120151250445423286
def p12297829382473034410_w12 : ℕ := Nat.lor (Nat.shiftLeft 4503595332407295 64) 18374686548391034880
def p12297829382473034410_w13 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w12 64) 1099511627775
def p12297829382473034410_w14 : ℕ := Nat.lor (Nat.shiftLeft 269871306188021 64) 8236898059732275031
def p12297829382473034410_w15 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w14 64) 2663160439749539186
def p12297829382473034410_w16 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w15 64) 5717078888573523748
def p12297829382473034410_w17 : ℕ := Nat.lor (Nat.shiftLeft 185658551304360 64) 15780613097139142656
def p12297829382473034410_w18 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w17 64) 45326837979
def p12297829382473034410_w19 : ℕ := Nat.lor (Nat.shiftLeft 269871306188021 64) 8232765781502476456
def p12297829382473034410_w20 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w19 64) 15849700085636789618
def p12297829382473034410_w21 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w20 64) 5717077879715571931
def p12297829382473034410_w22 : ℕ := Nat.lor (Nat.shiftLeft 281474976710400 64) 4503599627366400
def p12297829382473034410_w23 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w22 64) 68719476735
def p12297829382473034410_w24 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w23 64) 18446744073708503040
def p12297829382473034410_w25 : ℕ := Nat.lor (Nat.shiftLeft 217993420486854 64) 4867375492287925348
def p12297829382473034410_w26 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w25 64) 4091031581768599107
def p12297829382473034410_w27 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w26 64) 10116273087168930872
def p12297829382473034410_w28 : ℕ := Nat.lor (Nat.shiftLeft 63481556223744 64) 1015704899579904
def p12297829382473034410_w29 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w28 64) 15498426812
def p12297829382473034410_w30 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w29 64) 8330470986540384256
def p12297829382473034410_w31 : ℕ := Nat.lor (Nat.shiftLeft 63481556223942 64) 4864903302459718756
def p12297829382473034410_w32 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w31 64) 4091031544045975996
def p12297829382473034410_w33 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w32 64) 8330470986541196344
def p12297829382473034410_w34 : ℕ := Nat.lor (Nat.shiftLeft 281474976710655 64) 18442240474082181120
def p12297829382473034410_w35 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w34 64) 68719476735
def p12297829382473034410_w36 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w35 64) 18446742974197923840
def p12297829382473034410_w37 : ℕ := Nat.lor (Nat.shiftLeft 273211720188152 64) 8939513048226074503
def p12297829382473034410_w38 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w37 64) 13905000255650330748
def p12297829382473034410_w39 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w38 64) 1119075205890672576
def p12297829382473034410_w40 : ℕ := Nat.lor (Nat.shiftLeft 8263256522503 64) 9507098813379117056
def p12297829382473034410_w41 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w40 64) 2017396611
def p12297829382473034410_w42 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w41 64) 17327668835540533248
def p12297829382473034410_w43 : ℕ := Nat.lor (Nat.shiftLeft 8263256522503 64) 9511470200902127495
def p12297829382473034410_w44 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w43 64) 13905000190965647235
def p12297829382473034410_w45 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w44 64) 17327669902773815232
def p12297829382473034410_w46 : ℕ := Nat.lor (Nat.shiftLeft 281474976710655 64) 18446744073709551615
def p12297829382473034410_w47 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w46 64) 18446744004990074880
def p12297829382473034410_w48 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w47 64) 0
def p12297829382473034410_w49 : ℕ := Nat.lor (Nat.shiftLeft 280925488808191 64) 9227866844675706872
def p12297829382473034410_w50 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w49 64) 71916925134897024
def p12297829382473034410_w51 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w50 64) 1150670802158352384
def p12297829382473034410_w52 : ℕ := Nat.lor (Nat.shiftLeft 549487902464 64) 9218877229033844743
def p12297829382473034410_w53 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w52 64) 18374827148440502272
def p12297829382473034410_w54 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w53 64) 0
def p12297829382473034410_w55 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w52 64) 18374827217025826688
def p12297829382473034410_w56 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w55 64) 1150670802158352384
def p12297829382473034410_I : List W := [⟨9838263505978427528, p12297829382473034410_w2, p12297829382473034410_w5, p12297829382473034410_w8, p12297829382473034410_w11, 0, 281474976710656, 281474976710656⟩, ⟨11574427654092267680, p12297829382473034410_w13, p12297829382473034410_w16, p12297829382473034410_w18, p12297829382473034410_w21, 0, 4398063288320, 4398063288320⟩, ⟨12249977906276641280, p12297829382473034410_w24, p12297829382473034410_w27, p12297829382473034410_w30, p12297829382473034410_w33, 1073741824, 4466765987841, 4467839729665⟩, ⟨12297641735351828480, p12297829382473034410_w36, p12297829382473034410_w39, p12297829382473034410_w42, p12297829382473034410_w45, 0, 262144, 262144⟩, ⟨12297829379609722880, p12297829382473034410_w48, p12297829382473034410_w51, p12297829382473034410_w54, p12297829382473034410_w56, 68719476800, 4096, 68719480896⟩]
def p12297829382473034410_root : List St := (p12297829382473034410_I.sublists.filter (okRoot p12297829382473034410_M p12297829382473034410_g p12297829382473034410_b 10)).map (fun l => ⟨0, Nat.sub p12297829382473034410_b (sumC l), l⟩)
abbrev p12297829382473034410_f (k : ℕ) (s : St) : Bool := !noptF 12297829382473034410 722871894772031520 11574957487701002890 p12297829382473034410_M p12297829382473034410_g k s.ls s.pz s.ws
def p12297829382473034410_cert_k0 : List St := (p12297829382473034410_root).flatMap (kidsL 12297829382473034410 p12297829382473034410_M p12297829382473034410_g 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p12297829382473034410_cert_s0_p0 : ((p12297829382473034410_cert_k0).take 3).all (p12297829382473034410_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p12297829382473034410_cert_s0_p3 : (((p12297829382473034410_cert_k0).drop 3).take 4).all (p12297829382473034410_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p12297829382473034410_cert_s0_p7 : (((p12297829382473034410_cert_k0).drop 7).take 4).all (p12297829382473034410_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p12297829382473034410_cert_s0_p11 : (((p12297829382473034410_cert_k0).drop 11).take 3).all (p12297829382473034410_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p12297829382473034410_cert_s0_p14 : (((p12297829382473034410_cert_k0).drop 14).take 1).all (p12297829382473034410_f 9) = true := by decide +kernel
def p12297829382473034410_cert_s0_k15 : List St := (((p12297829382473034410_cert_k0).drop 15).take 1).flatMap (kidsL 12297829382473034410 p12297829382473034410_M p12297829382473034410_g 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p12297829382473034410_cert_s0_s15_p0 : ((p12297829382473034410_cert_s0_k15).take 30).all (p12297829382473034410_f 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p12297829382473034410_cert_s0_s15_p30 : ((p12297829382473034410_cert_s0_k15).drop 30).all (p12297829382473034410_f 8) = true := by decide +kernel
lemma p12297829382473034410_cert_s0_s15 : (p12297829382473034410_cert_s0_k15).all (p12297829382473034410_f 8) = true :=
  all_first p12297829382473034410_cert_s0_k15 (p12297829382473034410_f 8) 30 p12297829382473034410_cert_s0_s15_p0 (p12297829382473034410_cert_s0_s15_p30)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p12297829382473034410_cert_s0_p15 : (((p12297829382473034410_cert_k0).drop 15).take 1).all (p12297829382473034410_f 9) = true :=
  expand_refute 12297829382473034410 722871894772031520 11574957487701002890 p12297829382473034410_M p12297829382473034410_g 6 (((p12297829382473034410_cert_k0).drop 15).take 1) (by decide +kernel) p12297829382473034410_cert_s0_s15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p12297829382473034410_cert_s0_p16 : (((p12297829382473034410_cert_k0).drop 16).take 2).all (p12297829382473034410_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p12297829382473034410_cert_s0_p18 : (((p12297829382473034410_cert_k0).drop 18).take 2).all (p12297829382473034410_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p12297829382473034410_cert_s0_p20 : ((p12297829382473034410_cert_k0).drop 20).all (p12297829382473034410_f 9) = true := by decide +kernel
lemma p12297829382473034410_cert_s0 : (p12297829382473034410_cert_k0).all (p12297829382473034410_f 9) = true :=
  all_first p12297829382473034410_cert_k0 (p12297829382473034410_f 9) 3 p12297829382473034410_cert_s0_p0 (all_next p12297829382473034410_cert_k0 (p12297829382473034410_f 9) 3 4 p12297829382473034410_cert_s0_p3 (all_next p12297829382473034410_cert_k0 (p12297829382473034410_f 9) 7 4 p12297829382473034410_cert_s0_p7 (all_next p12297829382473034410_cert_k0 (p12297829382473034410_f 9) 11 3 p12297829382473034410_cert_s0_p11 (all_next p12297829382473034410_cert_k0 (p12297829382473034410_f 9) 14 1 p12297829382473034410_cert_s0_p14 (all_next p12297829382473034410_cert_k0 (p12297829382473034410_f 9) 15 1 p12297829382473034410_cert_s0_p15 (all_next p12297829382473034410_cert_k0 (p12297829382473034410_f 9) 16 2 p12297829382473034410_cert_s0_p16 (all_next p12297829382473034410_cert_k0 (p12297829382473034410_f 9) 18 2 p12297829382473034410_cert_s0_p18 (p12297829382473034410_cert_s0_p20))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p12297829382473034410_cert_p0 : (p12297829382473034410_root).all (p12297829382473034410_f 10) = true :=
  expand_refute 12297829382473034410 722871894772031520 11574957487701002890 p12297829382473034410_M p12297829382473034410_g 7 (p12297829382473034410_root) (by decide +kernel) p12297829382473034410_cert_s0
lemma p12297829382473034410_cert : (p12297829382473034410_root).all (p12297829382473034410_f 10) = true :=
  p12297829382473034410_cert_p0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node12297829382473034410 : SubRefute 12297829382473034410 10 :=
  prove_submat (M := 12297829382473034410) (target := 722871894772031520) (ngoal := 11574957487701002890) (m60 := p12297829382473034410_M) (guard := p12297829382473034410_g) (binit := p12297829382473034410_b) (K := 10) (lanes := p12297829382473034410_L) (inpw := p12297829382473034410_I) (by decide +kernel) (ball_cons node12249977906276641280 (ball_cons node2863311530 (ball_cons node12297829379609722880 (ball_cons node12297641735351828480 (ball_cons node11574427654092267680 (ball_cons node47851476196393130 (ball_cons node2852170240 (ball_cons node11529390970613309440 (ball_cons node9838263505978427528 ball_nil))))))))) p12297829382473034410_cert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node14757170082422194176 : SubRefute 14757170082422194176 6 :=
  prove_node (M := 14757170082422194176) (target := 5497769248539279360) (ngoal := 9259400833882914816) (m60 := (2 ^ 55 - 1)) (guard := packedGuard 0) (binit := packedBInit 6 []) (K := 6) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node4294901760 : SubRefute 4294901760 5 :=
  prove_node (M := 4294901760) (target := 3746562048) (ngoal := 548339712) (m60 := (2 ^ 63 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node18446462598732840960 : SubRefute 18446462598732840960 4 :=
  prove_node (M := 18446462598732840960) (target := 6871367131460534272) (ngoal := 11575095467272306688) (m60 := (2 ^ 60 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node71776119077928960 : SubRefute 71776119077928960 4 :=
  prove_node (M := 71776119077928960) (target := 25895697862623232) (ngoal := 45880421215305728) (m60 := (2 ^ 60 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node18374686483949813760 : SubRefute 18374686483949813760 4 :=
  prove_node (M := 18374686483949813760) (target := 6845471437344473088) (ngoal := 11529215046605340672) (m60 := (2 ^ 39 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node17361376567555522560 : SubRefute 17361376567555522560 4 :=
  prove_node (M := 17361376567555522560) (target := 5787125524665991168) (ngoal := 11574251042889531392) (m60 := (2 ^ 63 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node71776119061217280 : SubRefute 71776119061217280 3 :=
  prove_node (M := 71776119061217280) (target := 25895697857380352) (ngoal := 45880421203836928) (m60 := (2 ^ 16 - 1)) (guard := packedGuard 0) (binit := packedBInit 3 []) (K := 3) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node858980352 : SubRefute 858980352 3 :=
  prove_node (M := 858980352) (target := 319815680) (ngoal := 539164672) (m60 := (2 ^ 16 - 1)) (guard := packedGuard 0) (binit := packedBInit 3 []) (K := 3) (lanes := []) ball_nil (by decide +kernel)

def p18446462603027742720_L : List (ℕ × ℕ) := [(14757170082422194176, 7), (12297641735351828480, 7), (4294901760, 6), (18446462598732840960, 5), (71776119077928960, 5), (18374686483949813760, 5), (17361376567555522560, 5), (71776119061217280, 4), (858980352, 4)]
def p18446462603027742720_M : ℕ := 2 ^ 247 - 1
def p18446462603027742720_g : ℕ := 9150170671482912
def p18446462603027742720_b : ℕ := 10579815028635810
def p18446462603027742720_w0 : ℕ := Nat.lor (Nat.shiftLeft 536805383 64) 18428729675200102396
def p18446462603027742720_w1 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w0 64) 9006099743129598
def p18446462603027742720_w2 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w1 64) 4503049871556608
def p18446462603027742720_w3 : ℕ := Nat.lor (Nat.shiftLeft 35443785420438487 64) 16050536566149185003
def p18446462603027742720_w4 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w3 64) 17248640319929368309
def p18446462603027742720_w5 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w4 64) 17847692196819459962
def p18446462603027742720_w6 : ℕ := Nat.lor (Nat.shiftLeft 8716288 64) 2395915001761104404
def p18446462603027742720_w7 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w6 64) 146235046494474
def p18446462603027742720_w8 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w7 64) 73117523247104
def p18446462603027742720_w9 : ℕ := Nat.lor (Nat.shiftLeft 35443784901065680 64) 2413636894471291415
def p18446462603027742720_w10 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w9 64) 17239926690279227659
def p18446462603027742720_w11 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w10 64) 17843335381994397562
def p18446462603027742720_w12 : ℕ := Nat.lor (Nat.shiftLeft 36024399509323768 64) 2198754852863
def p18446462603027742720_w13 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w12 64) 18446744073575350271
def p18446462603027742720_w14 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w13 64) 18442240474149281792
def p18446462603027742720_w15 : ℕ := Nat.lor (Nat.shiftLeft 22714284923199845 64) 803990676878807218
def p18446462603027742720_w16 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w15 64) 9625367375294179417
def p18446462603027742720_w17 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w16 64) 4812683687647089708
def p18446462603027742720_w18 : ℕ := Nat.lor (Nat.shiftLeft 13312886987513496 64) 812554137421
def p18446462603027742720_w19 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w18 64) 8821376698365777830
def p18446462603027742720_w20 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w19 64) 13632396072075288576
def p18446462603027742720_w21 : ℕ := Nat.lor (Nat.shiftLeft 13315659388903069 64) 803990103232229197
def p18446462603027742720_w22 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w21 64) 8821376698450384806
def p18446462603027742720_w23 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w22 64) 13635235357648385068
def p18446462603027742720_w24 : ℕ := Nat.lor (Nat.shiftLeft 36028796482093056 64) 2199023222784
def p18446462603027742720_w25 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w24 64) 9007199254724608
def p18446462603027742720_w26 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w25 64) 67108863
def p18446462603027742720_w27 : ℕ := Nat.lor (Nat.shiftLeft 34273762223387527 64) 11258121551028451779
def p18446462603027742720_w28 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w27 64) 14852432812369001697
def p18446462603027742720_w29 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w28 64) 16649588443039276656
def p18446462603027742720_w30 : ℕ := Nat.lor (Nat.shiftLeft 1755034769424384 64) 107118821376
def p18446462603027742720_w31 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w30 64) 438758698893312
def p18446462603027742720_w32 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w31 64) 3269007
def p18446462603027742720_w33 : ℕ := Nat.lor (Nat.shiftLeft 1755035280143239 64) 11258119566242871747
def p18446462603027742720_w34 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w33 64) 14844303130512063713
def p18446462603027742720_w35 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w34 64) 16649588442978705807
def p18446462603027742720_w36 : ℕ := Nat.lor (Nat.shiftLeft 36028797018963967 64) 18446741874686296064
def p18446462603027742720_w37 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w36 64) 9007199254740991
def p18446462603027742720_w38 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w37 64) 18446744073642442752
def p18446462603027742720_w39 : ℕ := Nat.lor (Nat.shiftLeft 27306406042452486 64) 1166574707628073219
def p18446462603027742720_w40 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w39 64) 583287353814036609
def p18446462603027742720_w41 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w40 64) 9515015713761794112
def p18446462603027742720_w42 : ℕ := Nat.lor (Nat.shiftLeft 8722390976511481 64) 17280168833708982272
def p18446462603027742720_w43 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w42 64) 2180597744127870
def p18446462603027742720_w44 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w43 64) 8931728359931510784
def p18446462603027742720_w45 : ℕ := Nat.lor (Nat.shiftLeft 8722390976511481 64) 17280170500359741699
def p18446462603027742720_w46 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w45 64) 578641350047551358
def p18446462603027742720_w47 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w46 64) 8931728359982372928
def p18446462603027742720_w48 : ℕ := Nat.lor (Nat.shiftLeft 36028797018963967 64) 18446744073709551615
def p18446462603027742720_w49 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w48 64) 18437736874454810624
def p18446462603027742720_w50 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w49 64) 0
def p18446462603027742720_w51 : ℕ := Nat.lor (Nat.shiftLeft 35470176921123847 64) 16158636152956419587
def p18446462603027742720_w52 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w51 64) 17302690113332985601
def p18446462603027742720_w53 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w52 64) 17874717093521268608
def p18446462603027742720_w54 : ℕ := Nat.lor (Nat.shiftLeft 558620097840120 64) 2288107920753132028
def p18446462603027742720_w55 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w54 64) 1143914305352105984
def p18446462603027742720_w56 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w55 64) 0
def p18446462603027742720_w57 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w54 64) 1152781849582386945
def p18446462603027742720_w58 : ℕ := Nat.lor (Nat.shiftLeft p18446462603027742720_w57 64) 17874717093521268608
def p18446462603027742720_I : List W := [⟨12297641735351828480, p18446462603027742720_w2, p18446462603027742720_w5, p18446462603027742720_w8, p18446462603027742720_w11, 0, 64, 64⟩, ⟨14757170082422194176, p18446462603027742720_w14, p18446462603027742720_w17, p18446462603027742720_w20, p18446462603027742720_w23, 281474976710656, 1, 281474976710657⟩, ⟨17361376567555522560, p18446462603027742720_w26, p18446462603027742720_w29, p18446462603027742720_w32, p18446462603027742720_w35, 0, 68719476736, 68719476736⟩, ⟨18374686483949813760, p18446462603027742720_w38, p18446462603027742720_w41, p18446462603027742720_w44, p18446462603027742720_w47, 4398063288320, 1073741824, 4399137030144⟩, ⟨18446462598732840960, p18446462603027742720_w50, p18446462603027742720_w53, p18446462603027742720_w56, p18446462603027742720_w58, 281474976714752, 4398046773248, 285873023488000⟩]
def p18446462603027742720_root : List St := (p18446462603027742720_I.sublists.filter (okRoot p18446462603027742720_M p18446462603027742720_g p18446462603027742720_b 9)).map (fun l => ⟨0, Nat.sub p18446462603027742720_b (sumC l), l⟩)
abbrev p18446462603027742720_f (k : ℕ) (s : St) : Bool := !noptF 18446462603027742720 6871367135207096320 11575095467820646400 p18446462603027742720_M p18446462603027742720_g k s.ls s.pz s.ws
def p18446462603027742720_cert_k0 : List St := (p18446462603027742720_root).flatMap (kidsL 18446462603027742720 p18446462603027742720_M p18446462603027742720_g 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446462603027742720_cert_s0_p0 : ((p18446462603027742720_cert_k0).take 7).all (p18446462603027742720_f 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446462603027742720_cert_s0_p7 : (((p18446462603027742720_cert_k0).drop 7).take 12).all (p18446462603027742720_f 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446462603027742720_cert_s0_p19 : ((p18446462603027742720_cert_k0).drop 19).all (p18446462603027742720_f 8) = true := by decide +kernel
lemma p18446462603027742720_cert_s0 : (p18446462603027742720_cert_k0).all (p18446462603027742720_f 8) = true :=
  all_first p18446462603027742720_cert_k0 (p18446462603027742720_f 8) 7 p18446462603027742720_cert_s0_p0 (all_next p18446462603027742720_cert_k0 (p18446462603027742720_f 8) 7 12 p18446462603027742720_cert_s0_p7 (p18446462603027742720_cert_s0_p19))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446462603027742720_cert_p0 : (p18446462603027742720_root).all (p18446462603027742720_f 9) = true :=
  expand_refute 18446462603027742720 6871367135207096320 11575095467820646400 p18446462603027742720_M p18446462603027742720_g 6 (p18446462603027742720_root) (by decide +kernel) p18446462603027742720_cert_s0
lemma p18446462603027742720_cert : (p18446462603027742720_root).all (p18446462603027742720_f 9) = true :=
  p18446462603027742720_cert_p0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node18446462603027742720 : SubRefute 18446462603027742720 9 :=
  prove_submat (M := 18446462603027742720) (target := 6871367135207096320) (ngoal := 11575095467820646400) (m60 := p18446462603027742720_M) (guard := p18446462603027742720_g) (binit := p18446462603027742720_b) (K := 9) (lanes := p18446462603027742720_L) (inpw := p18446462603027742720_I) (by decide +kernel) (ball_cons node14757170082422194176 (ball_cons node12297641735351828480 (ball_cons node4294901760 (ball_cons node18446462598732840960 (ball_cons node71776119077928960 (ball_cons node18374686483949813760 (ball_cons node17361376567555522560 (ball_cons node71776119061217280 (ball_cons node858980352 ball_nil))))))))) p18446462603027742720_cert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node4294967295 : SubRefute 4294967295 8 :=
  prove_node (M := 4294967295) (target := 3746590832) (ngoal := 548376463) (m60 := (2 ^ 255 - 1)) (guard := packedGuard 2) (binit := packedBInit 8 [(4278255360, 8), (2863311530, 7)]) (K := 8) (lanes := [(4278255360, 8), (2863311530, 7)]) (ball_cons node4278255360 (ball_cons node2863311530 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node18446744069414584320 : SubRefute 18446744069414584320 7 :=
  prove_node (M := 18446744069414584320) (target := 6871504003478323200) (ngoal := 11575240065936261120) (m60 := (2 ^ 240 - 1)) (guard := packedGuard 0) (binit := packedBInit 7 []) (K := 7) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node14757395258967641292 : SubRefute 14757395258967641292 7 :=
  prove_node (M := 14757395258967641292) (target := 5497853137840521280) (ngoal := 9259542121127120012) (m60 := (2 ^ 247 - 1)) (guard := packedGuard 0) (binit := packedBInit 7 []) (K := 7) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node17361641481138401520 : SubRefute 17361641481138401520 7 :=
  prove_node (M := 17361641481138401520) (target := 5787249151004668016) (ngoal := 11574392330133733504) (m60 := (2 ^ 231 - 1)) (guard := packedGuard 0) (binit := packedBInit 7 []) (K := 7) (lanes := []) ball_nil (by decide +kernel)

def p18446744073709551615_L : List (ℕ × ℕ) := [(18374966859414961920, 11), (12297829382473034410, 11), (18446462603027742720, 10), (4294967295, 9), (12249977906276641280, 9), (18446744069414584320, 8), (14757395258967641292, 8), (17361641481138401520, 8), (4278255360, 8)]
def p18446744073709551615_M : ℕ := 2 ^ 1015 - 1
def p18446744073709551615_g : ℕ := 9150170671482912
def p18446744073709551615_b : ℕ := 10293941988370529
def p18446744073709551615_w0 : ℕ := Nat.lor (Nat.shiftLeft 2305843004918726663 64) 18446743798831644672
def p18446744073709551615_w1 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w0 64) 32767
def p18446744073709551615_w2 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w1 64) 18445618173802708992
def p18446744073709551615_w3 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w2 64) 72057593903710208
def p18446744073709551615_w4 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w3 64) 4611686009837453312
def p18446744073709551615_w5 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w4 64) 549755812864
def p18446744073709551615_w6 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w5 64) 35184372023296
def p18446744073709551615_w7 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w6 64) 2251799809490944
def p18446744073709551615_w8 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w7 64) 268435455
def p18446744073709551615_w9 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w8 64) 9223372054034644960
def p18446744073709551615_w10 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w9 64) 0
def p18446744073709551615_w11 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w10 64) 131071
def p18446744073709551615_w12 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w11 64) 18442240474082181120
def p18446744073709551615_w13 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w12 64) 288230375614840832
def p18446744073709551615_w14 : ℕ := Nat.lor (Nat.shiftLeft 35386327556799851 64) 6876410982062578391
def p18446744073709551615_w15 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w14 64) 15815189156685329910
def p18446744073709551615_w16 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w15 64) 16047926047545327031
def p18446744073709551615_w17 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w16 64) 12496342988875591147
def p18446744073709551615_w18 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w17 64) 6555956118527113942
def p18446744073709551615_w19 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w18 64) 13752821964125156783
def p18446744073709551615_w20 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w19 64) 13183634239661108205
def p18446744073709551615_w21 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w20 64) 13649108021381102447
def p18446744073709551615_w22 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w21 64) 6545941904041630678
def p18446744073709551615_w23 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w22 64) 13111912237054227885
def p18446744073709551615_w24 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w23 64) 9058899854540761951
def p18446744073709551615_w25 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w24 64) 7920524405612664795
def p18446744073709551615_w26 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w25 64) 8851471969052653278
def p18446744073709551615_w27 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w26 64) 13091883808083261357
def p18446744073709551615_w28 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w27 64) 7777080400398904154
def p18446744073709551615_w29 : ℕ := Nat.lor (Nat.shiftLeft 41118045501915136 64) 2631554912122568704
def p18446744073709551615_w30 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w29 64) 584
def p18446744073709551615_w31 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w30 64) 5950381007663267840
def p18446744073709551615_w32 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w31 64) 1284938921934848
def p18446744073709551615_w33 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w32 64) 82236091003830272
def p18446744073709551615_w34 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w33 64) 9803305984
def p18446744073709551615_w35 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w34 64) 627411582976
def p18446744073709551615_w36 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w35 64) 40154341310464
def p18446744073709551615_w37 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w36 64) 4786770
def p18446744073709551615_w38 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w37 64) 9223372037161129120
def p18446744073709551615_w39 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w38 64) 0
def p18446744073709551615_w40 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w39 64) 2337
def p18446744073709551615_w41 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w40 64) 5354779956943519744
def p18446744073709551615_w42 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w41 64) 5139755687739392
def p18446744073709551615_w43 : ℕ := Nat.lor (Nat.shiftLeft 35386327556799851 64) 4652804068147682000
def p18446744073709551615_w44 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w43 64) 2631555182098822646
def p18446744073709551615_w45 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w44 64) 16047926047545295432
def p18446744073709551615_w46 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w45 64) 5951486830399417835
def p18446744073709551615_w47 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w46 64) 6486468402467273430
def p18446744073709551615_w48 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w47 64) 9305608136295364015
def p18446744073709551615_w49 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w48 64) 13183633709511907309
def p18446744073709551615_w50 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w49 64) 13649074091832245103
def p18446744073709551615_w51 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w50 64) 6543770412914760662
def p18446744073709551615_w52 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w51 64) 13111912236795365970
def p18446744073709551615_w53 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w52 64) 18282271874828375231
def p18446744073709551615_w54 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w53 64) 7920524405612664795
def p18446744073709551615_w55 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w54 64) 8851471969052526881
def p18446744073709551615_w56 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w55 64) 5359203247888119725
def p18446744073709551615_w57 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w56 64) 7499129536159542106
def p18446744073709551615_w58 : ℕ := Nat.lor (Nat.shiftLeft 36028796951855104 64) 2305843009213693944
def p18446744073709551615_w59 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w58 64) 511
def p18446744073709551615_w60 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w59 64) 18446726481523539967
def p18446744073709551615_w61 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w60 64) 18446744073709551615
def p18446744073709551615_w62 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w61 64) 18374686479671623680
def p18446744073709551615_w63 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w62 64) 4611686018427387903
def p18446744073709551615_w64 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w63 64) 18446743523953737728
def p18446744073709551615_w65 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w64 64) 35184372088831
def p18446744073709551615_w66 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w65 64) 18446744073709551615
def p18446744073709551615_w67 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w66 64) 18302628885902131199
def p18446744073709551615_w68 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w67 64) 18446744056529682432
def p18446744073709551615_w69 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w68 64) 1099511625728
def p18446744073709551615_w70 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w69 64) 70368744046592
def p18446744073709551615_w71 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w70 64) 8388607
def p18446744073709551615_w72 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w71 64) 18158513697557839872
def p18446744073709551615_w73 : ℕ := Nat.lor (Nat.shiftLeft 22837743193757299 64) 10684987601255242981
def p18446744073709551615_w74 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w73 64) 1309675753082140996
def p18446744073709551615_w75 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w74 64) 10032271902418817314
def p18446744073709551615_w76 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w75 64) 14876103248679553203
def p18446744073709551615_w77 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w76 64) 11286660156304272615
def p18446744073709551615_w78 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w77 64) 2923231128800934346
def p18446744073709551615_w79 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w78 64) 2619351506164281993
def p18446744073709551615_w80 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w79 64) 1617799731128083013
def p18446744073709551615_w81 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w80 64) 11305462423649554791
def p18446744073709551615_w82 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w81 64) 4126576238898993614
def p18446744073709551615_w83 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w82 64) 5846462257601868692
def p18446744073709551615_w84 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w83 64) 5238703012328563986
def p18446744073709551615_w85 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w84 64) 3235599462256166027
def p18446744073709551615_w86 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w85 64) 4164180773589557966
def p18446744073709551615_w87 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w86 64) 8253152477797987228
def p18446744073709551615_w88 : ℕ := Nat.lor (Nat.shiftLeft 13191053800636416 64) 844227444813226776
def p18446744073709551615_w89 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w88 64) 187
def p18446744073709551615_w90 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w89 64) 8414465730346495709
def p18446744073709551615_w91 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w90 64) 3570640825029998412
def p18446744073709551615_w92 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w91 64) 7133701809754865664
def p18446744073709551615_w93 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w92 64) 1688454889626453557
def p18446744073709551615_w94 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w93 64) 15827392366265761792
def p18446744073709551615_w95 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w94 64) 12881888501178
def p18446744073709551615_w96 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w95 64) 7141281650059996824
def p18446744073709551615_w97 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w96 64) 14267403619608012337
def p18446744073709551615_w98 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w97 64) 12600281809817698304
def p18446744073709551615_w99 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w98 64) 402559014912
def p18446744073709551615_w100 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w99 64) 25763776954368
def p18446744073709551615_w101 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w100 64) 3071281
def p18446744073709551615_w102 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w101 64) 10088063165309911040
def p18446744073709551615_w103 : ℕ := Nat.lor (Nat.shiftLeft 13191053843175027 64) 10067599481668002589
def p18446744073709551615_w104 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w103 64) 1309675753082140859
def p18446744073709551615_w105 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w104 64) 8414476881588268765
def p18446744073709551615_w106 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w105 64) 3570640825029998412
def p18446744073709551615_w107 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w106 64) 7179377296142380263
def p18446744073709551615_w108 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w107 64) 1688454889626453557
def p18446744073709551615_w109 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w108 64) 15827392714742067849
def p18446744073709551615_w110 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w109 64) 1617790310532996538
def p18446744073709551615_w111 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w110 64) 7141281650059996824
def p18446744073709551615_w112 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w111 64) 14358754592212887089
def p18446744073709551615_w113 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w112 64) 12600281820707582868
def p18446744073709551615_w114 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w113 64) 5238702717934968082
def p18446744073709551615_w115 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w114 64) 3235580621066028171
def p18446744073709551615_w116 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w115 64) 4164180773587311921
def p18446744073709551615_w117 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w116 64) 10270765110859969436
def p18446744073709551615_w118 : ℕ := Nat.lor (Nat.shiftLeft 36028797018963967 64) 16140901064495857664
def p18446744073709551615_w119 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w118 64) 511
def p18446744073709551615_w120 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w119 64) 18446744073709518848
def p18446744073709551615_w121 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w120 64) 2097151
def p18446744073709551615_w122 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w121 64) 18446744073709551615
def p18446744073709551615_w123 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w122 64) 13835058055282163727
def p18446744073709551615_w124 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w123 64) 18446744073709551615
def p18446744073709551615_w125 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w124 64) 18446708889337462784
def p18446744073709551615_w126 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w125 64) 2251799813685247
def p18446744073709551615_w127 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w126 64) 18446744073441116160
def p18446744073709551615_w128 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w127 64) 0
def p18446744073709551615_w129 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w128 64) 1099511627775
def p18446744073709551615_w130 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w129 64) 18446744073709551615
def p18446744073709551615_w131 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w130 64) 18446744073709551615
def p18446744073709551615_w132 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w131 64) 18446744073709551615
def p18446744073709551615_w133 : ℕ := Nat.lor (Nat.shiftLeft 34101388632471618 64) 2182488872478183559
def p18446744073709551615_w134 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w133 64) 10552079322636886500
def p18446744073709551615_w135 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w134 64) 11250289995216877863
def p18446744073709551615_w136 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w135 64) 595540819207670210
def p18446744073709551615_w137 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w136 64) 1221124281871790212
def p18446744073709551615_w138 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w137 64) 4364977744956367119
def p18446744073709551615_w139 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w138 64) 2657414571564221385
def p18446744073709551615_w140 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w139 64) 4053835916724204110
def p18446744073709551615_w141 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w140 64) 1191081638415340420
def p18446744073709551615_w142 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w141 64) 2442248563743580424
def p18446744073709551615_w143 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w142 64) 8729955489912734238
def p18446744073709551615_w144 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w143 64) 5314829143128442770
def p18446744073709551615_w145 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w144 64) 8107671833448408220
def p18446744073709551615_w146 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w145 64) 2382163276830680840
def p18446744073709551615_w147 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w146 64) 4884497127487160848
def p18446744073709551615_w148 : ℕ := Nat.lor (Nat.shiftLeft 1927408386492349 64) 16140901064495857664
def p18446744073709551615_w149 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w148 64) 27
def p18446744073709551615_w150 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w149 64) 7196454078492672000
def p18446744073709551615_w151 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w150 64) 112189
def p18446744073709551615_w152 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w151 64) 17225619791837761403
def p18446744073709551615_w153 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w152 64) 13835058055282163712
def p18446744073709551615_w154 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w153 64) 15789329502145330230
def p18446744073709551615_w155 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w154 64) 14392906274750595072
def p18446744073709551615_w156 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w155 64) 120463024155771
def p18446744073709551615_w157 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w156 64) 16004495509951610880
def p18446744073709551615_w158 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w157 64) 0
def p18446744073709551615_w159 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w158 64) 58819836013
def p18446744073709551615_w160 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w159 64) 10339072240261143395
def p18446744073709551615_w161 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w160 64) 16064580796878870775
def p18446744073709551615_w162 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w161 64) 13562246946222390767
def p18446744073709551615_w163 : ℕ := Nat.lor (Nat.shiftLeft 1927408386492349 64) 18323389936974041223
def p18446744073709551615_w164 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w163 64) 10552079322636886043
def p18446744073709551615_w165 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w164 64) 7196454078492703015
def p18446744073709551615_w166 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w165 64) 595540819205797437
def p18446744073709551615_w167 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w166 64) 17225619791837761403
def p18446744073709551615_w168 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w167 64) 18200035800238530816
def p18446744073709551615_w169 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w168 64) 15789329502145330230
def p18446744073709551615_w170 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w169 64) 14392939576887931470
def p18446744073709551615_w171 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w170 64) 1189070764649966715
def p18446744073709551615_w172 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w171 64) 16004495510205686024
def p18446744073709551615_w173 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w172 64) 8729955489912734238
def p18446744073709551615_w174 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w173 64) 5314828161256487021
def p18446744073709551615_w175 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w174 64) 10339072240261143395
def p18446744073709551615_w176 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w175 64) 16064580796878870775
def p18446744073709551615_w177 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w176 64) 13562246946222390767
def p18446744073709551615_w178 : ℕ := Nat.lor (Nat.shiftLeft 36028797018963967 64) 18446744073709551615
def p18446744073709551615_w179 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w178 64) 18446744073709551104
def p18446744073709551615_w180 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w179 64) 0
def p18446744073709551615_w181 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w180 64) 2097151
def p18446744073709551615_w182 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w181 64) 18446744073709551615
def p18446744073709551615_w183 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w182 64) 18446744073709551600
def p18446744073709551615_w184 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w183 64) 0
def p18446744073709551615_w185 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w184 64) 0
def p18446744073709551615_w186 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w185 64) 2251799813685247
def p18446744073709551615_w187 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w186 64) 18446744073709551615
def p18446744073709551615_w188 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w187 64) 18446744073709551615
def p18446744073709551615_w189 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w188 64) 18446742974197923840
def p18446744073709551615_w190 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w189 64) 70368744177663
def p18446744073709551615_w191 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w190 64) 18446744073701163008
def p18446744073709551615_w192 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w191 64) 0
def p18446744073709551615_w193 : ℕ := Nat.lor (Nat.shiftLeft 27518643643228284 64) 1761193193166610182
def p18446744073709551615_w194 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w193 64) 2035899920405741959
def p18446744073709551615_w195 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w194 64) 1170386390000624068
def p18446744073709551615_w196 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w195 64) 1117752665201733891
def p18446744073709551615_w197 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w196 64) 16195938351782314232
def p18446744073709551615_w198 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w197 64) 3522386386333220364
def p18446744073709551615_w199 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w198 64) 4071799840811483918
def p18446744073709551615_w200 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w199 64) 2340772780001248136
def p18446744073709551615_w201 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w200 64) 2235505330403467783
def p18446744073709551615_w202 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w201 64) 13945132629855076848
def p18446744073709551615_w203 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w202 64) 7044772772666440728
def p18446744073709551615_w204 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w203 64) 8143599681622967836
def p18446744073709551615_w205 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w204 64) 4681545560002496272
def p18446744073709551615_w206 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w205 64) 4471010660806935567
def p18446744073709551615_w207 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w206 64) 9443521186000602080
def p18446744073709551615_w208 : ℕ := Nat.lor (Nat.shiftLeft 8510153375735683 64) 16685550880542941433
def p18446744073709551615_w209 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w208 64) 16410844153303809536
def p18446744073709551615_w210 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w209 64) 0
def p18446744073709551615_w211 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w210 64) 495356
def p18446744073709551615_w212 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w211 64) 2250805721927237383
def p18446744073709551615_w213 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w212 64) 14924357687376331248
def p18446744073709551615_w214 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w213 64) 0
def p18446744073709551615_w215 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w214 64) 0
def p18446744073709551615_w216 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w215 64) 531884585983480
def p18446744073709551615_w217 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w216 64) 4501611443854474767
def p18446744073709551615_w218 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w217 64) 11401971301043110887
def p18446744073709551615_w219 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w218 64) 10303144132377313280
def p18446744073709551615_w220 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w219 64) 16621393311983
def p18446744073709551615_w221 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w220 64) 13975733412900634624
def p18446744073709551615_w222 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w221 64) 0
def p18446744073709551615_w223 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w208 64) 16410844153303809927
def p18446744073709551615_w224 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w223 64) 1170386390000624068
def p18446744073709551615_w225 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w224 64) 1117752665200627452
def p18446744073709551615_w226 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w225 64) 2250805721927237383
def p18446744073709551615_w227 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w226 64) 14924357687376331260
def p18446744073709551615_w228 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w227 64) 4071799840811483918
def p18446744073709551615_w229 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w228 64) 2340772780001248136
def p18446744073709551615_w230 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w229 64) 2234317299761749496
def p18446744073709551615_w231 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w230 64) 4501611443854474767
def p18446744073709551615_w232 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w231 64) 11401971301043110887
def p18446744073709551615_w233 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w232 64) 10303144972179670556
def p18446744073709551615_w234 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w233 64) 4681508434044942575
def p18446744073709551615_w235 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w234 64) 13975733412907041807
def p18446744073709551615_w236 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w235 64) 9443521186000602080
def p18446744073709551615_w237 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w178 64) 18446744073709551615
def p18446744073709551615_w238 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w237 64) 18446744073709551615
def p18446744073709551615_w239 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w238 64) 18446744073707454464
def p18446744073709551615_w240 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w239 64) 0
def p18446744073709551615_w241 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w240 64) 0
def p18446744073709551615_w242 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w241 64) 0
def p18446744073709551615_w243 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w242 64) 0
def p18446744073709551615_w244 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w243 64) 2251799813685247
def p18446744073709551615_w245 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w244 64) 18446744073709551615
def p18446744073709551615_w246 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w245 64) 18446744073709551615
def p18446744073709551615_w247 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w246 64) 18446744073709551615
def p18446744073709551615_w248 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w247 64) 18446673704965373952
def p18446744073709551615_w249 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w248 64) 0
def p18446744073709551615_w250 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w249 64) 0
def p18446744073709551615_w251 : ℕ := Nat.lor (Nat.shiftLeft 35474574505164672 64) 2270372768330539015
def p18446744073709551615_w252 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w251 64) 16176648657187635704
def p18446744073709551615_w253 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w252 64) 2287845932273794567
def p18446744073709551615_w254 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w253 64) 17294931149555991036
def p18446744073709551615_w255 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w254 64) 70949149010329344
def p18446744073709551615_w256 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w255 64) 4540745536661078031
def p18446744073709551615_w257 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w256 64) 13906553240665719792
def p18446744073709551615_w258 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w257 64) 4575691864547589135
def p18446744073709551615_w259 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w258 64) 16143118225402430456
def p18446744073709551615_w260 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w259 64) 141898298020658688
def p18446744073709551615_w261 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w260 64) 9081491073322156063
def p18446744073709551615_w262 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w261 64) 9366362407621887968
def p18446744073709551615_w263 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w262 64) 9151383729095178271
def p18446744073709551615_w264 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w263 64) 13839492377095309296
def p18446744073709551615_w265 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w264 64) 283796596041317376
def p18446744073709551615_w266 : ℕ := Nat.lor (Nat.shiftLeft 554222513799295 64) 16176371305379012600
def p18446744073709551615_w267 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w266 64) 2270095416521915911
def p18446744073709551615_w268 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w267 64) 16158898141435757048
def p18446744073709551615_w269 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w268 64) 1151812924153528320
def p18446744073709551615_w270 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w269 64) 0
def p18446744073709551615_w271 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w270 64) 0
def p18446744073709551615_w272 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w271 64) 0
def p18446744073709551615_w273 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w272 64) 0
def p18446744073709551615_w274 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w273 64) 34638907112455
def p18446744073709551615_w275 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w274 64) 18304845775688892927
def p18446744073709551615_w276 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w275 64) 9365253000387395552
def p18446744073709551615_w277 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w276 64) 9080381666087663647
def p18446744073709551615_w278 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w277 64) 9295359262148526080
def p18446744073709551615_w279 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w278 64) 0
def p18446744073709551615_w280 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w279 64) 0
def p18446744073709551615_w281 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w268 64) 1151812924155593212
def p18446744073709551615_w282 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w281 64) 70949149010329344
def p18446744073709551615_w283 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w282 64) 4540745536661078031
def p18446744073709551615_w284 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w283 64) 13906553240665719792
def p18446744073709551615_w285 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w284 64) 4575691864547589135
def p18446744073709551615_w286 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w285 64) 16140935703402970119
def p18446744073709551615_w287 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w286 64) 18304845775688892927
def p18446744073709551615_w288 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w287 64) 9365253000387395552
def p18446744073709551615_w289 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w288 64) 9080381666087663647
def p18446744073709551615_w290 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w289 64) 9295428548426856479
def p18446744073709551615_w291 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w290 64) 13839492377095309296
def p18446744073709551615_w292 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w291 64) 283796596041317376
def p18446744073709551615_w293 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w238 64) 18446744073709551615
def p18446744073709551615_w294 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w293 64) 18446744073709551615
def p18446744073709551615_w295 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w294 64) 18446744073709551615
def p18446744073709551615_w296 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w295 64) 18446744073709551615
def p18446744073709551615_w297 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w296 64) 18446744073709551615
def p18446744073709551615_w298 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w297 64) 18444492273895866368
def p18446744073709551615_w299 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w298 64) 0
def p18446744073709551615_w300 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w299 64) 0
def p18446744073709551615_w301 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w300 64) 0
def p18446744073709551615_w302 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w301 64) 0
def p18446744073709551615_w303 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w302 64) 0
def p18446744073709551615_w304 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w303 64) 0
def p18446744073709551615_w305 : ℕ := Nat.lor (Nat.shiftLeft 36020000993034240 64) 2305280063554191367
def p18446744073709551615_w306 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w305 64) 18410715551501386239
def p18446744073709551615_w307 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w306 64) 16140918652386967544
def p18446744073709551615_w308 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w307 64) 1125625031032320
def p18446744073709551615_w309 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w308 64) 72040001986068480
def p18446744073709551615_w310 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w309 64) 4610560127108382735
def p18446744073709551615_w311 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w310 64) 18374687029293220863
def p18446744073709551615_w312 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w311 64) 13835093231064383472
def p18446744073709551615_w313 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w312 64) 2251250062064640
def p18446744073709551615_w314 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w313 64) 144080003972136960
def p18446744073709551615_w315 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w314 64) 9221120254216765471
def p18446744073709551615_w316 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w315 64) 18302629984876890111
def p18446744073709551615_w317 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w316 64) 9223442388419215328
def p18446744073709551615_w318 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w317 64) 4502500124129280
def p18446744073709551615_w319 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w318 64) 288160007944273920
def p18446744073709551615_w320 : ℕ := Nat.lor (Nat.shiftLeft 8796025929727 64) 16141464010155360248
def p18446744073709551615_w321 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w320 64) 36028522208165376
def p18446744073709551615_w322 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w321 64) 2305825421322584071
def p18446744073709551615_w323 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w322 64) 18445618448678519295
def p18446744073709551615_w324 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w323 64) 18374704071723483135
def p18446744073709551615_w325 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w324 64) 13836183946601168880
def p18446744073709551615_w326 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w325 64) 72057044416330752
def p18446744073709551615_w327 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w326 64) 4611650842645168143
def p18446744073709551615_w328 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w327 64) 18444492273895866368
def p18446744073709551615_w329 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w328 64) 0
def p18446744073709551615_w330 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w329 64) 0
def p18446744073709551615_w331 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w330 64) 0
def p18446744073709551615_w332 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w331 64) 0
def p18446744073709551615_w333 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w332 64) 0
def p18446744073709551615_w334 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w333 64) 0
def p18446744073709551615_w335 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w327 64) 18446743523957931008
def p18446744073709551615_w336 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w335 64) 144080003972136960
def p18446744073709551615_w337 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w336 64) 9221120254216765471
def p18446744073709551615_w338 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w337 64) 18302629984876890111
def p18446744073709551615_w339 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w338 64) 9223442388419215328
def p18446744073709551615_w340 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w339 64) 4502500124129280
def p18446744073709551615_w341 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w340 64) 288160007944273920
def p18446744073709551615_I : List W := [⟨12297829382473034410, p18446744073709551615_w13, p18446744073709551615_w28, p18446744073709551615_w42, p18446744073709551615_w57, 0, 16777280, 16777280⟩, ⟨14757395258967641292, p18446744073709551615_w72, p18446744073709551615_w87, p18446744073709551615_w102, p18446744073709551615_w117, 0, 68719476736, 68719476736⟩, ⟨17361641481138401520, p18446744073709551615_w132, p18446744073709551615_w147, p18446744073709551615_w162, p18446744073709551615_w177, 0, 4398046511104, 4398046511104⟩, ⟨18374966859414961920, p18446744073709551615_w192, p18446744073709551615_w207, p18446744073709551615_w222, p18446744073709551615_w236, 0, 281474993487873, 281474993487873⟩, ⟨18446462603027742720, p18446744073709551615_w250, p18446744073709551615_w265, p18446744073709551615_w280, p18446744073709551615_w292, 0, 4096, 4096⟩, ⟨18446744069414584320, p18446744073709551615_w304, p18446744073709551615_w319, p18446744073709551615_w334, p18446744073709551615_w341, 281474976972800, 1073741824, 281476050714624⟩]
def p18446744073709551615_root : List St := (p18446744073709551615_I.sublists.filter (okRoot p18446744073709551615_M p18446744073709551615_g p18446744073709551615_b 12)).map (fun l => ⟨0, Nat.sub p18446744073709551615_b (sumC l), l⟩)
abbrev p18446744073709551615_f (k : ℕ) (s : St) : Bool := !noptF 18446744073709551615 6871504007224914032 11575240066484637583 p18446744073709551615_M p18446744073709551615_g k s.ls s.pz s.ws
def p18446744073709551615_cert_k0 : List St := (p18446744073709551615_root).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 11)
def p18446744073709551615_cert_s0_k0 : List St := ((p18446744073709551615_cert_k0).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s0_p0 : ((p18446744073709551615_cert_s0_k0).take 2).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s0_p2 : (((p18446744073709551615_cert_s0_k0).drop 2).take 3).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s0_p5 : (((p18446744073709551615_cert_s0_k0).drop 5).take 5).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s0_p10 : (((p18446744073709551615_cert_s0_k0).drop 10).take 4).all (p18446744073709551615_f 10) = true := by decide +kernel
def p18446744073709551615_cert_s0_s0_k14 : List St := (((p18446744073709551615_cert_s0_k0).drop 14).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s0_s14_p0 : ((p18446744073709551615_cert_s0_s0_k14).take 13).all (p18446744073709551615_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s0_s14_p13 : ((p18446744073709551615_cert_s0_s0_k14).drop 13).all (p18446744073709551615_f 9) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s0_s14 : (p18446744073709551615_cert_s0_s0_k14).all (p18446744073709551615_f 9) = true :=
  all_first p18446744073709551615_cert_s0_s0_k14 (p18446744073709551615_f 9) 13 p18446744073709551615_cert_s0_s0_s14_p0 (p18446744073709551615_cert_s0_s0_s14_p13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s0_p14 : (((p18446744073709551615_cert_s0_k0).drop 14).take 1).all (p18446744073709551615_f 10) = true :=
  expand_refute 18446744073709551615 6871504007224914032 11575240066484637583 p18446744073709551615_M p18446744073709551615_g 7 (((p18446744073709551615_cert_s0_k0).drop 14).take 1) (by decide +kernel) p18446744073709551615_cert_s0_s0_s14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s0_p15 : (((p18446744073709551615_cert_s0_k0).drop 15).take 1).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s0_p16 : (((p18446744073709551615_cert_s0_k0).drop 16).take 1).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s0_p17 : ((p18446744073709551615_cert_s0_k0).drop 17).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s0 : (p18446744073709551615_cert_s0_k0).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k0 (p18446744073709551615_f 10) 2 p18446744073709551615_cert_s0_s0_p0 (all_next p18446744073709551615_cert_s0_k0 (p18446744073709551615_f 10) 2 3 p18446744073709551615_cert_s0_s0_p2 (all_next p18446744073709551615_cert_s0_k0 (p18446744073709551615_f 10) 5 5 p18446744073709551615_cert_s0_s0_p5 (all_next p18446744073709551615_cert_s0_k0 (p18446744073709551615_f 10) 10 4 p18446744073709551615_cert_s0_s0_p10 (all_next p18446744073709551615_cert_s0_k0 (p18446744073709551615_f 10) 14 1 p18446744073709551615_cert_s0_s0_p14 (all_next p18446744073709551615_cert_s0_k0 (p18446744073709551615_f 10) 15 1 p18446744073709551615_cert_s0_s0_p15 (all_next p18446744073709551615_cert_s0_k0 (p18446744073709551615_f 10) 16 1 p18446744073709551615_cert_s0_s0_p16 (p18446744073709551615_cert_s0_s0_p17)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p0 : ((p18446744073709551615_cert_k0).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 6871504007224914032 11575240066484637583 p18446744073709551615_M p18446744073709551615_g 8 ((p18446744073709551615_cert_k0).take 1) (by decide +kernel) p18446744073709551615_cert_s0_s0
def p18446744073709551615_cert_s0_k1 : List St := (((p18446744073709551615_cert_k0).drop 1).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s1_p0 : ((p18446744073709551615_cert_s0_k1).take 12).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s1_p12 : (((p18446744073709551615_cert_s0_k1).drop 12).take 8).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s1_p20 : ((p18446744073709551615_cert_s0_k1).drop 20).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s1 : (p18446744073709551615_cert_s0_k1).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k1 (p18446744073709551615_f 10) 12 p18446744073709551615_cert_s0_s1_p0 (all_next p18446744073709551615_cert_s0_k1 (p18446744073709551615_f 10) 12 8 p18446744073709551615_cert_s0_s1_p12 (p18446744073709551615_cert_s0_s1_p20))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p1 : (((p18446744073709551615_cert_k0).drop 1).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 6871504007224914032 11575240066484637583 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 1).take 1) (by decide +kernel) p18446744073709551615_cert_s0_s1
def p18446744073709551615_cert_s0_k2 : List St := (((p18446744073709551615_cert_k0).drop 2).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s2_p0 : ((p18446744073709551615_cert_s0_k2).take 9).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s2_p9 : ((p18446744073709551615_cert_s0_k2).drop 9).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s2 : (p18446744073709551615_cert_s0_k2).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k2 (p18446744073709551615_f 10) 9 p18446744073709551615_cert_s0_s2_p0 (p18446744073709551615_cert_s0_s2_p9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p2 : (((p18446744073709551615_cert_k0).drop 2).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 6871504007224914032 11575240066484637583 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 2).take 1) (by decide +kernel) p18446744073709551615_cert_s0_s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p3 : (((p18446744073709551615_cert_k0).drop 3).take 1).all (p18446744073709551615_f 11) = true := by decide +kernel
def p18446744073709551615_cert_s0_k4 : List St := (((p18446744073709551615_cert_k0).drop 4).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s4_p0 : ((p18446744073709551615_cert_s0_k4).take 4).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s4_p4 : ((p18446744073709551615_cert_s0_k4).drop 4).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s4 : (p18446744073709551615_cert_s0_k4).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k4 (p18446744073709551615_f 10) 4 p18446744073709551615_cert_s0_s4_p0 (p18446744073709551615_cert_s0_s4_p4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p4 : (((p18446744073709551615_cert_k0).drop 4).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 6871504007224914032 11575240066484637583 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 4).take 1) (by decide +kernel) p18446744073709551615_cert_s0_s4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p5 : (((p18446744073709551615_cert_k0).drop 5).take 1).all (p18446744073709551615_f 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p6 : (((p18446744073709551615_cert_k0).drop 6).take 1).all (p18446744073709551615_f 11) = true := by decide +kernel
def p18446744073709551615_cert_s0_k7 : List St := (((p18446744073709551615_cert_k0).drop 7).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s7_p0 : ((p18446744073709551615_cert_s0_k7).take 6).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s7_p6 : (((p18446744073709551615_cert_s0_k7).drop 6).take 5).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s7_p11 : (((p18446744073709551615_cert_s0_k7).drop 11).take 2).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s7_p13 : ((p18446744073709551615_cert_s0_k7).drop 13).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s7 : (p18446744073709551615_cert_s0_k7).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k7 (p18446744073709551615_f 10) 6 p18446744073709551615_cert_s0_s7_p0 (all_next p18446744073709551615_cert_s0_k7 (p18446744073709551615_f 10) 6 5 p18446744073709551615_cert_s0_s7_p6 (all_next p18446744073709551615_cert_s0_k7 (p18446744073709551615_f 10) 11 2 p18446744073709551615_cert_s0_s7_p11 (p18446744073709551615_cert_s0_s7_p13)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p7 : (((p18446744073709551615_cert_k0).drop 7).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 6871504007224914032 11575240066484637583 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 7).take 1) (by decide +kernel) p18446744073709551615_cert_s0_s7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p8 : (((p18446744073709551615_cert_k0).drop 8).take 1).all (p18446744073709551615_f 11) = true := by decide +kernel
def p18446744073709551615_cert_s0_k9 : List St := (((p18446744073709551615_cert_k0).drop 9).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s9_p0 : ((p18446744073709551615_cert_s0_k9).take 7).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s9_p7 : ((p18446744073709551615_cert_s0_k9).drop 7).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s9 : (p18446744073709551615_cert_s0_k9).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k9 (p18446744073709551615_f 10) 7 p18446744073709551615_cert_s0_s9_p0 (p18446744073709551615_cert_s0_s9_p7)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p9 : (((p18446744073709551615_cert_k0).drop 9).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 6871504007224914032 11575240066484637583 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 9).take 1) (by decide +kernel) p18446744073709551615_cert_s0_s9
def p18446744073709551615_cert_s0_k10 : List St := (((p18446744073709551615_cert_k0).drop 10).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s10_p0 : ((p18446744073709551615_cert_s0_k10).take 3).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s10_p3 : (((p18446744073709551615_cert_s0_k10).drop 3).take 4).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s10_p7 : (((p18446744073709551615_cert_s0_k10).drop 7).take 1).all (p18446744073709551615_f 10) = true := by decide +kernel
def p18446744073709551615_cert_s0_s10_k8 : List St := (((p18446744073709551615_cert_s0_k10).drop 8).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s10_s8_p0 : ((p18446744073709551615_cert_s0_s10_k8).take 14).all (p18446744073709551615_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s10_s8_p14 : ((p18446744073709551615_cert_s0_s10_k8).drop 14).all (p18446744073709551615_f 9) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s10_s8 : (p18446744073709551615_cert_s0_s10_k8).all (p18446744073709551615_f 9) = true :=
  all_first p18446744073709551615_cert_s0_s10_k8 (p18446744073709551615_f 9) 14 p18446744073709551615_cert_s0_s10_s8_p0 (p18446744073709551615_cert_s0_s10_s8_p14)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s10_p8 : (((p18446744073709551615_cert_s0_k10).drop 8).take 1).all (p18446744073709551615_f 10) = true :=
  expand_refute 18446744073709551615 6871504007224914032 11575240066484637583 p18446744073709551615_M p18446744073709551615_g 7 (((p18446744073709551615_cert_s0_k10).drop 8).take 1) (by decide +kernel) p18446744073709551615_cert_s0_s10_s8
def p18446744073709551615_cert_s0_s10_k9 : List St := ((p18446744073709551615_cert_s0_k10).drop 9).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s10_s9_p0 : ((p18446744073709551615_cert_s0_s10_k9).take 27).all (p18446744073709551615_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s10_s9_p27 : ((p18446744073709551615_cert_s0_s10_k9).drop 27).all (p18446744073709551615_f 9) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s10_s9 : (p18446744073709551615_cert_s0_s10_k9).all (p18446744073709551615_f 9) = true :=
  all_first p18446744073709551615_cert_s0_s10_k9 (p18446744073709551615_f 9) 27 p18446744073709551615_cert_s0_s10_s9_p0 (p18446744073709551615_cert_s0_s10_s9_p27)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s10_p9 : ((p18446744073709551615_cert_s0_k10).drop 9).all (p18446744073709551615_f 10) = true :=
  expand_refute 18446744073709551615 6871504007224914032 11575240066484637583 p18446744073709551615_M p18446744073709551615_g 7 ((p18446744073709551615_cert_s0_k10).drop 9) (by decide +kernel) p18446744073709551615_cert_s0_s10_s9
lemma p18446744073709551615_cert_s0_s10 : (p18446744073709551615_cert_s0_k10).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k10 (p18446744073709551615_f 10) 3 p18446744073709551615_cert_s0_s10_p0 (all_next p18446744073709551615_cert_s0_k10 (p18446744073709551615_f 10) 3 4 p18446744073709551615_cert_s0_s10_p3 (all_next p18446744073709551615_cert_s0_k10 (p18446744073709551615_f 10) 7 1 p18446744073709551615_cert_s0_s10_p7 (all_next p18446744073709551615_cert_s0_k10 (p18446744073709551615_f 10) 8 1 p18446744073709551615_cert_s0_s10_p8 (p18446744073709551615_cert_s0_s10_p9))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p10 : (((p18446744073709551615_cert_k0).drop 10).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 6871504007224914032 11575240066484637583 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 10).take 1) (by decide +kernel) p18446744073709551615_cert_s0_s10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p11 : (((p18446744073709551615_cert_k0).drop 11).take 1).all (p18446744073709551615_f 11) = true := by decide +kernel
def p18446744073709551615_cert_s0_k12 : List St := (((p18446744073709551615_cert_k0).drop 12).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s12_p0 : ((p18446744073709551615_cert_s0_k12).take 6).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s12_p6 : (((p18446744073709551615_cert_s0_k12).drop 6).take 3).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s12_p9 : (((p18446744073709551615_cert_s0_k12).drop 9).take 3).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s12_p12 : ((p18446744073709551615_cert_s0_k12).drop 12).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s12 : (p18446744073709551615_cert_s0_k12).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k12 (p18446744073709551615_f 10) 6 p18446744073709551615_cert_s0_s12_p0 (all_next p18446744073709551615_cert_s0_k12 (p18446744073709551615_f 10) 6 3 p18446744073709551615_cert_s0_s12_p6 (all_next p18446744073709551615_cert_s0_k12 (p18446744073709551615_f 10) 9 3 p18446744073709551615_cert_s0_s12_p9 (p18446744073709551615_cert_s0_s12_p12)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p12 : (((p18446744073709551615_cert_k0).drop 12).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 6871504007224914032 11575240066484637583 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 12).take 1) (by decide +kernel) p18446744073709551615_cert_s0_s12
def p18446744073709551615_cert_s0_k13 : List St := (((p18446744073709551615_cert_k0).drop 13).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s13_p0 : ((p18446744073709551615_cert_s0_k13).take 5).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s13_p5 : (((p18446744073709551615_cert_s0_k13).drop 5).take 5).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s13_p10 : (((p18446744073709551615_cert_s0_k13).drop 10).take 6).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s13_p16 : (((p18446744073709551615_cert_s0_k13).drop 16).take 4).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s13_p20 : (((p18446744073709551615_cert_s0_k13).drop 20).take 4).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s13_p24 : ((p18446744073709551615_cert_s0_k13).drop 24).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s13 : (p18446744073709551615_cert_s0_k13).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k13 (p18446744073709551615_f 10) 5 p18446744073709551615_cert_s0_s13_p0 (all_next p18446744073709551615_cert_s0_k13 (p18446744073709551615_f 10) 5 5 p18446744073709551615_cert_s0_s13_p5 (all_next p18446744073709551615_cert_s0_k13 (p18446744073709551615_f 10) 10 6 p18446744073709551615_cert_s0_s13_p10 (all_next p18446744073709551615_cert_s0_k13 (p18446744073709551615_f 10) 16 4 p18446744073709551615_cert_s0_s13_p16 (all_next p18446744073709551615_cert_s0_k13 (p18446744073709551615_f 10) 20 4 p18446744073709551615_cert_s0_s13_p20 (p18446744073709551615_cert_s0_s13_p24)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p13 : (((p18446744073709551615_cert_k0).drop 13).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 6871504007224914032 11575240066484637583 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 13).take 1) (by decide +kernel) p18446744073709551615_cert_s0_s13
def p18446744073709551615_cert_s0_k14 : List St := (((p18446744073709551615_cert_k0).drop 14).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s14_p0 : ((p18446744073709551615_cert_s0_k14).take 7).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s14_p7 : (((p18446744073709551615_cert_s0_k14).drop 7).take 6).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s14_p13 : ((p18446744073709551615_cert_s0_k14).drop 13).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s14 : (p18446744073709551615_cert_s0_k14).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k14 (p18446744073709551615_f 10) 7 p18446744073709551615_cert_s0_s14_p0 (all_next p18446744073709551615_cert_s0_k14 (p18446744073709551615_f 10) 7 6 p18446744073709551615_cert_s0_s14_p7 (p18446744073709551615_cert_s0_s14_p13))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p14 : (((p18446744073709551615_cert_k0).drop 14).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 6871504007224914032 11575240066484637583 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 14).take 1) (by decide +kernel) p18446744073709551615_cert_s0_s14
def p18446744073709551615_cert_s0_k15 : List St := (((p18446744073709551615_cert_k0).drop 15).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s15_p0 : ((p18446744073709551615_cert_s0_k15).take 7).all (p18446744073709551615_f 10) = true := by decide +kernel
def p18446744073709551615_cert_s0_s15_k7 : List St := (((p18446744073709551615_cert_s0_k15).drop 7).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s15_s7_p0 : ((p18446744073709551615_cert_s0_s15_k7).take 17).all (p18446744073709551615_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s15_s7_p17 : ((p18446744073709551615_cert_s0_s15_k7).drop 17).all (p18446744073709551615_f 9) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s15_s7 : (p18446744073709551615_cert_s0_s15_k7).all (p18446744073709551615_f 9) = true :=
  all_first p18446744073709551615_cert_s0_s15_k7 (p18446744073709551615_f 9) 17 p18446744073709551615_cert_s0_s15_s7_p0 (p18446744073709551615_cert_s0_s15_s7_p17)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s15_p7 : (((p18446744073709551615_cert_s0_k15).drop 7).take 1).all (p18446744073709551615_f 10) = true :=
  expand_refute 18446744073709551615 6871504007224914032 11575240066484637583 p18446744073709551615_M p18446744073709551615_g 7 (((p18446744073709551615_cert_s0_k15).drop 7).take 1) (by decide +kernel) p18446744073709551615_cert_s0_s15_s7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s15_p8 : (((p18446744073709551615_cert_s0_k15).drop 8).take 3).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s15_p11 : (((p18446744073709551615_cert_s0_k15).drop 11).take 7).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s15_p18 : (((p18446744073709551615_cert_s0_k15).drop 18).take 5).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s15_p23 : ((p18446744073709551615_cert_s0_k15).drop 23).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s15 : (p18446744073709551615_cert_s0_k15).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k15 (p18446744073709551615_f 10) 7 p18446744073709551615_cert_s0_s15_p0 (all_next p18446744073709551615_cert_s0_k15 (p18446744073709551615_f 10) 7 1 p18446744073709551615_cert_s0_s15_p7 (all_next p18446744073709551615_cert_s0_k15 (p18446744073709551615_f 10) 8 3 p18446744073709551615_cert_s0_s15_p8 (all_next p18446744073709551615_cert_s0_k15 (p18446744073709551615_f 10) 11 7 p18446744073709551615_cert_s0_s15_p11 (all_next p18446744073709551615_cert_s0_k15 (p18446744073709551615_f 10) 18 5 p18446744073709551615_cert_s0_s15_p18 (p18446744073709551615_cert_s0_s15_p23)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p15 : (((p18446744073709551615_cert_k0).drop 15).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 6871504007224914032 11575240066484637583 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 15).take 1) (by decide +kernel) p18446744073709551615_cert_s0_s15
def p18446744073709551615_cert_s0_k16 : List St := (((p18446744073709551615_cert_k0).drop 16).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s16_p0 : ((p18446744073709551615_cert_s0_k16).take 4).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s16_p4 : (((p18446744073709551615_cert_s0_k16).drop 4).take 6).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s16_p10 : ((p18446744073709551615_cert_s0_k16).drop 10).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s16 : (p18446744073709551615_cert_s0_k16).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k16 (p18446744073709551615_f 10) 4 p18446744073709551615_cert_s0_s16_p0 (all_next p18446744073709551615_cert_s0_k16 (p18446744073709551615_f 10) 4 6 p18446744073709551615_cert_s0_s16_p4 (p18446744073709551615_cert_s0_s16_p10))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p16 : (((p18446744073709551615_cert_k0).drop 16).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 6871504007224914032 11575240066484637583 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 16).take 1) (by decide +kernel) p18446744073709551615_cert_s0_s16
def p18446744073709551615_cert_s0_k17 : List St := (((p18446744073709551615_cert_k0).drop 17).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s17_p0 : ((p18446744073709551615_cert_s0_k17).take 3).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s17_p3 : (((p18446744073709551615_cert_s0_k17).drop 3).take 3).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s17_p6 : (((p18446744073709551615_cert_s0_k17).drop 6).take 3).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s17_p9 : (((p18446744073709551615_cert_s0_k17).drop 9).take 3).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s17_p12 : (((p18446744073709551615_cert_s0_k17).drop 12).take 2).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s17_p14 : ((p18446744073709551615_cert_s0_k17).drop 14).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s17 : (p18446744073709551615_cert_s0_k17).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k17 (p18446744073709551615_f 10) 3 p18446744073709551615_cert_s0_s17_p0 (all_next p18446744073709551615_cert_s0_k17 (p18446744073709551615_f 10) 3 3 p18446744073709551615_cert_s0_s17_p3 (all_next p18446744073709551615_cert_s0_k17 (p18446744073709551615_f 10) 6 3 p18446744073709551615_cert_s0_s17_p6 (all_next p18446744073709551615_cert_s0_k17 (p18446744073709551615_f 10) 9 3 p18446744073709551615_cert_s0_s17_p9 (all_next p18446744073709551615_cert_s0_k17 (p18446744073709551615_f 10) 12 2 p18446744073709551615_cert_s0_s17_p12 (p18446744073709551615_cert_s0_s17_p14)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p17 : (((p18446744073709551615_cert_k0).drop 17).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 6871504007224914032 11575240066484637583 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 17).take 1) (by decide +kernel) p18446744073709551615_cert_s0_s17
def p18446744073709551615_cert_s0_k18 : List St := ((p18446744073709551615_cert_k0).drop 18).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s18_p0 : ((p18446744073709551615_cert_s0_k18).take 7).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s18_p7 : (((p18446744073709551615_cert_s0_k18).drop 7).take 7).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s18_p14 : ((p18446744073709551615_cert_s0_k18).drop 14).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s18 : (p18446744073709551615_cert_s0_k18).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k18 (p18446744073709551615_f 10) 7 p18446744073709551615_cert_s0_s18_p0 (all_next p18446744073709551615_cert_s0_k18 (p18446744073709551615_f 10) 7 7 p18446744073709551615_cert_s0_s18_p7 (p18446744073709551615_cert_s0_s18_p14))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p18 : ((p18446744073709551615_cert_k0).drop 18).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 6871504007224914032 11575240066484637583 p18446744073709551615_M p18446744073709551615_g 8 ((p18446744073709551615_cert_k0).drop 18) (by decide +kernel) p18446744073709551615_cert_s0_s18
lemma p18446744073709551615_cert_s0 : (p18446744073709551615_cert_k0).all (p18446744073709551615_f 11) = true :=
  all_first p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 1 p18446744073709551615_cert_s0_p0 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 1 1 p18446744073709551615_cert_s0_p1 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 2 1 p18446744073709551615_cert_s0_p2 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 3 1 p18446744073709551615_cert_s0_p3 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 4 1 p18446744073709551615_cert_s0_p4 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 5 1 p18446744073709551615_cert_s0_p5 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 6 1 p18446744073709551615_cert_s0_p6 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 7 1 p18446744073709551615_cert_s0_p7 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 8 1 p18446744073709551615_cert_s0_p8 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 9 1 p18446744073709551615_cert_s0_p9 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 10 1 p18446744073709551615_cert_s0_p10 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 11 1 p18446744073709551615_cert_s0_p11 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 12 1 p18446744073709551615_cert_s0_p12 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 13 1 p18446744073709551615_cert_s0_p13 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 14 1 p18446744073709551615_cert_s0_p14 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 15 1 p18446744073709551615_cert_s0_p15 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 16 1 p18446744073709551615_cert_s0_p16 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 17 1 p18446744073709551615_cert_s0_p17 (p18446744073709551615_cert_s0_p18))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_p0 : (p18446744073709551615_root).all (p18446744073709551615_f 12) = true :=
  expand_refute 18446744073709551615 6871504007224914032 11575240066484637583 p18446744073709551615_M p18446744073709551615_g 9 (p18446744073709551615_root) (by decide +kernel) p18446744073709551615_cert_s0
lemma p18446744073709551615_cert : (p18446744073709551615_root).all (p18446744073709551615_f 12) = true :=
  p18446744073709551615_cert_p0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma main_refute : SubRefute 18446744073709551615 12 :=
  prove_submat (M := 18446744073709551615) (target := 6871504007224914032) (ngoal := 11575240066484637583) (m60 := p18446744073709551615_M) (guard := p18446744073709551615_g) (binit := p18446744073709551615_b) (K := 12) (lanes := p18446744073709551615_L) (inpw := p18446744073709551615_I) (by decide +kernel) (ball_cons node18374966859414961920 (ball_cons node12297829382473034410 (ball_cons node18446462603027742720 (ball_cons node4294967295 (ball_cons node12249977906276641280 (ball_cons node18446744069414584320 (ball_cons node14757395258967641292 (ball_cons node17361641481138401520 (ball_cons node4278255360 ball_nil))))))))) p18446744073709551615_cert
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
end PEqualNP.Outside.V_meta_127555__k13.Coach007_V_meta_127671
namespace PEqualNP.Outside.V_meta_127555__k13.Proof
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [12, 2]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [14, 11]⟩, ⟨.not, [15]⟩, ⟨.and, [17, 16]⟩], 18⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 (fun x : Fin 6 → Bool => (6871504007224914032 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness, by simp [FanInTwo, witness], by decide, by decide +kernel⟩
end PEqualNP.Outside.V_meta_127555__k13.Proof

theorem PEqualNP.Outside.V_meta_127555__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6871504007224914032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6871504007224914032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127555__k13.Proof.upper, PEqualNP.Outside.V_meta_127555__k13.Coach007_V_meta_127671.lower⟩
