import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130119__k13.Coach007_V_meta_127671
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

def sampleMask : List ℕ := [0, 0, 0, 0, 259, 8589934603, 5, 584115554312, 0, 1099645847811, 0, 0, 285212928, 256, 4399388689408, 140739635841032, 16777477, 3, 83887109, 2281703434, 285212673, 0, 1073741828, 2281701384, 0, 2298478848, 0, 0, 0, 2550136832, 0, 0, 0, 0, 0, 0, 4294967297, 141295834103810, 566935683072, 0, 0, 9908489551872, 0, 0, 141841563386112, 140746078289920, 145135534866432, 0, 4311744512, 8589934592, 55834574848, 9388798509056, 268435456, 558345748480, 550829555712, 141321603907584, 5497843351552, 1108101562368, 4398130397184, 153931762108416, 1358954496, 2147483648, 140738830532608, 141289525870592]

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
  if M = 12297829382473034410 then [(9,11), (5,33), (9,11), (49,33), (19,27), (15,11), (41,33), (15,11), (41,33), (63,27), (15,47), (41,43), (15,31), (41,43), (63,47)] else
  if M = 18446744073709551615 then [(20,28), (4,0), (9,11), (20,28), (9,11), (18,26), (9,11), (38,39), (29,28), (16,0), (15,11), (29,28), (15,11), (58,26), (15,11), (55,39), (29,31), (16,24), (15,47), (29,31), (15,31), (58,42), (15,47), (55,31)] else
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

def layout12297829382473034410 : ChainLayout := ⟨5, 31, [⟨9, 11, 15, 47⟩, ⟨5, 33, 41, 43⟩, ⟨9, 11, 15, 31⟩, ⟨49, 33, 41, 43⟩, ⟨19, 27, 63, 47⟩]⟩

def layout18446744073709551615 : ChainLayout := ⟨8, 255, [⟨20, 28, 29, 31⟩, ⟨4, 0, 16, 24⟩, ⟨9, 11, 15, 47⟩, ⟨20, 28, 29, 31⟩, ⟨9, 11, 15, 31⟩, ⟨18, 26, 58, 42⟩, ⟨9, 11, 15, 47⟩, ⟨38, 39, 55, 31⟩]⟩

def layouts (M : ℕ) : Option ChainLayout :=
  if M = 12297829382473034410 then some layout12297829382473034410 else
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
def TARGET_FULL : ℕ := 18446588424681943792

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def f (x : Fin 6 → Bool) : Bool := (18446588424681943792 : ℕ).testBit (tableIndex x)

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
lemma node9838263505978427528 : SubRefute 9838263505978427528 6 :=
  prove_node (M := 9838263505978427528) (target := 9838113385999794304) (ngoal := 150119978633224) (m60 := (2 ^ 64 - 1)) (guard := packedGuard 0) (binit := packedBInit 6 []) (K := 6) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node2863311530 : SubRefute 2863311530 6 :=
  prove_node (M := 2863311530) (target := 581608096) (ngoal := 2281703434) (m60 := (2 ^ 55 - 1)) (guard := packedGuard 0) (binit := packedBInit 6 []) (K := 6) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node12249977906276641280 : SubRefute 12249977906276641280 6 :=
  prove_node (M := 12249977906276641280) (target := 12249828370413560320) (ngoal := 149535863080960) (m60 := (2 ^ 55 - 1)) (guard := packedGuard 0) (binit := packedBInit 6 []) (K := 6) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node11574427654092267680 : SubRefute 11574427654092267680 5 :=
  prove_node (M := 11574427654092267680) (target := 11574286364700614816) (ngoal := 141289391652864) (m60 := (2 ^ 39 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node723401728380766730 : SubRefute 723401728380766730 5 :=
  prove_node (M := 723401728380766730) (target := 723392889203851776) (ngoal := 8839176914954) (m60 := (2 ^ 63 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node187647121205930 : SubRefute 187647121205930 5 :=
  prove_node (M := 187647121205930) (target := 37520834339488) (ngoal := 150126286866442) (m60 := (2 ^ 64 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node11529390970613309440 : SubRefute 11529390970613309440 4 :=
  prove_node (M := 11529390970613309440) (target := 11529250230977470464) (ngoal := 140739635838976) (m60 := (2 ^ 12 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node9799982325021313024 : SubRefute 9799982325021313024 4 :=
  prove_node (M := 9799982325021313024) (target := 9799832789158232064) (ngoal := 149535863080960) (m60 := (2 ^ 15 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node9259542123273814144 : SubRefute 9259542123273814144 4 :=
  prove_node (M := 9259542123273814144) (target := 9259400833882161280) (ngoal := 141289391652864) (m60 := (2 ^ 15 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

def p12297829382473034410_L : List (ℕ × ℕ) := [(9838263505978427528, 7), (2863311530, 7), (12249977906276641280, 7), (11574427654092267680, 6), (723401728380766730, 6), (187647121205930, 6), (11529390970613309440, 5), (9799982325021313024, 5), (9259542123273814144, 5)]
def p12297829382473034410_M : ℕ := 2 ^ 235 - 1
def p12297829382473034410_g : ℕ := 9150170671482912
def p12297829382473034410_b : ℕ := 10579883748112611
def p12297829382473034410_w0 : ℕ := Nat.lor (Nat.shiftLeft 8787511468039 64) 18302769485683097600
def p12297829382473034410_w1 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w0 64) 2196877867009
def p12297829382473034410_w2 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w1 64) 18410715311016793776
def p12297829382473034410_w3 : ℕ := Nat.lor (Nat.shiftLeft 8512348086007 64) 13686293990171602811
def p12297829382473034410_w4 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w3 64) 16066519031940577213
def p12297829382473034410_w5 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w4 64) 17256631552825065141
def p12297829382473034410_w6 : ℕ := Nat.lor (Nat.shiftLeft 283468111872 64) 4755805741988708352
def p12297829382473034410_w7 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w6 64) 70867027968
def p12297829382473034410_w8 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w7 64) 1188950302733107200
def p12297829382473034410_w9 : ℕ := Nat.lor (Nat.shiftLeft 291772841712 64) 4895135988465921915
def p12297829382473034410_w10 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w9 64) 16066516976796766140
def p12297829382473034410_w11 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w10 64) 1223816847274485765
def p12297829382473034410_w12 : ℕ := Nat.lor (Nat.shiftLeft 8796084633607 64) 18446603336355283071
def p12297829382473034410_w13 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w12 64) 18444494472917024769
def p12297829382473034410_w14 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w13 64) 18446708923697190562
def p12297829382473034410_w15 : ℕ := Nat.lor (Nat.shiftLeft 5640505398405 64) 2398257049661163602
def p12297829382473034410_w16 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w15 64) 1478624647159514401
def p12297829382473034410_w17 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w16 64) 5211250280842679296
def p12297829382473034410_w18 : ℕ := Nat.lor (Nat.shiftLeft 3155584614402 64) 16048436534694510637
def p12297829382473034410_w19 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w18 64) 16967312385014497280
def p12297829382473034410_w20 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w19 64) 13235481182842880674
def p12297829382473034410_w21 : ℕ := Nat.lor (Nat.shiftLeft 3155589993602 64) 16048526782694901805
def p12297829382473034410_w22 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w21 64) 16968754944271484192
def p12297829382473034410_w23 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w22 64) 13235503722831250082
def p12297829382473034410_w24 : ℕ := Nat.lor (Nat.shiftLeft 8796093022200 64) 134217600
def p12297829382473034410_w25 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w24 64) 2305840810190438401
def p12297829382473034410_w26 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w25 64) 18446744039349845989
def p12297829382473034410_w27 : ℕ := Nat.lor (Nat.shiftLeft 6844271794406 64) 4147361815203516003
def p12297829382473034410_w28 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w27 64) 11017556822127601209
def p12297829382473034410_w29 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w28 64) 10260212490655661749
def p12297829382473034410_w30 : ℕ := Nat.lor (Nat.shiftLeft 1951821227800 64) 29782400
def p12297829382473034410_w31 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w30 64) 511657735985561600
def p12297829382473034410_w32 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w31 64) 8186531575429595456
def p12297829382473034410_w33 : ℕ := Nat.lor (Nat.shiftLeft 1951821227806 64) 4147361815128863203
def p12297829382473034410_w34 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w33 64) 9735031483908286008
def p12297829382473034410_w35 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w34 64) 8186531602165006672
def p12297829382473034410_w36 : ℕ := Nat.lor (Nat.shiftLeft 8796093022207 64) 18446744073575333888
def p12297829382473034410_w37 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w36 64) 2305843009213693950
def p12297829382473034410_w38 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w37 64) 16920
def p12297829382473034410_w39 : ℕ := Nat.lor (Nat.shiftLeft 206359953600 64) 3462145515300326403
def p12297829382473034410_w40 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w39 64) 54096023676567600
def p12297829382473034410_w41 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w40 64) 865536378825085456
def p12297829382473034410_w42 : ℕ := Nat.lor (Nat.shiftLeft 8589733068607 64) 14984598558278156288
def p12297829382473034410_w43 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w42 64) 2251746985537126350
def p12297829382473034410_w44 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w43 64) 16392
def p12297829382473034410_w45 : ℕ := Nat.lor (Nat.shiftLeft 8589733068607 64) 14984598558281305091
def p12297829382473034410_w46 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w45 64) 2251746985537126350
def p12297829382473034410_w47 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w46 64) 865536378825101320
def p12297829382473034410_w48 : ℕ := Nat.lor (Nat.shiftLeft 8796093022207 64) 18446744073709551615
def p12297829382473034410_w49 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w48 64) 16140901064495857664
def p12297829382473034410_w50 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w49 64) 27464
def p12297829382473034410_w51 : ℕ := Nat.lor (Nat.shiftLeft 8529544748807 64) 13974806116446630012
def p12297829382473034410_w52 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w51 64) 2235968978631460801
def p12297829382473034410_w53 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w52 64) 17328759584393817418
def p12297829382473034410_w54 : ℕ := Nat.lor (Nat.shiftLeft 266548273400 64) 4471937957262921603
def p12297829382473034410_w55 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w54 64) 16140901064495857664
def p12297829382473034410_w56 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w55 64) 512
def p12297829382473034410_w57 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w54 64) 18376870043127318465
def p12297829382473034410_w58 : ℕ := Nat.lor (Nat.shiftLeft p12297829382473034410_w57 64) 17328759584393790978
def p12297829382473034410_I : List W := [⟨9838263505978427528, p12297829382473034410_w2, p12297829382473034410_w5, p12297829382473034410_w8, p12297829382473034410_w11, 0, 285873023221761, 285873023221761⟩, ⟨11574427654092267680, p12297829382473034410_w14, p12297829382473034410_w17, p12297829382473034410_w20, p12297829382473034410_w23, 16777216, 281543696449536, 281543713226752⟩, ⟨12249977906276641280, p12297829382473034410_w26, p12297829382473034410_w29, p12297829382473034410_w32, p12297829382473034410_w35, 0, 4466765991936, 4466765991936⟩, ⟨12297641735351828480, p12297829382473034410_w38, p12297829382473034410_w41, p12297829382473034410_w44, p12297829382473034410_w47, 1073741824, 0, 1073741824⟩, ⟨12297829379609722880, p12297829382473034410_w50, p12297829382473034410_w53, p12297829382473034410_w56, p12297829382473034410_w58, 64, 0, 64⟩]
def p12297829382473034410_root : List St := (p12297829382473034410_I.sublists.filter (okRoot p12297829382473034410_M p12297829382473034410_g p12297829382473034410_b 10)).map (fun l => ⟨0, Nat.sub p12297829382473034410_b (sumC l), l⟩)
abbrev p12297829382473034410_f (k : ℕ) (s : St) : Bool := !noptF 12297829382473034410 12297679253904466592 150128568567818 p12297829382473034410_M p12297829382473034410_g k s.ls s.pz s.ws
def p12297829382473034410_cert_k0 : List St := (p12297829382473034410_root).flatMap (kidsL 12297829382473034410 p12297829382473034410_M p12297829382473034410_g 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p12297829382473034410_cert_s0_p0 : ((p12297829382473034410_cert_k0).take 14).all (p12297829382473034410_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p12297829382473034410_cert_s0_p14 : (((p12297829382473034410_cert_k0).drop 14).take 9).all (p12297829382473034410_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p12297829382473034410_cert_s0_p23 : (((p12297829382473034410_cert_k0).drop 23).take 4).all (p12297829382473034410_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p12297829382473034410_cert_s0_p27 : (((p12297829382473034410_cert_k0).drop 27).take 2).all (p12297829382473034410_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p12297829382473034410_cert_s0_p29 : (((p12297829382473034410_cert_k0).drop 29).take 2).all (p12297829382473034410_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p12297829382473034410_cert_s0_p31 : ((p12297829382473034410_cert_k0).drop 31).all (p12297829382473034410_f 9) = true := by decide +kernel
lemma p12297829382473034410_cert_s0 : (p12297829382473034410_cert_k0).all (p12297829382473034410_f 9) = true :=
  all_first p12297829382473034410_cert_k0 (p12297829382473034410_f 9) 14 p12297829382473034410_cert_s0_p0 (all_next p12297829382473034410_cert_k0 (p12297829382473034410_f 9) 14 9 p12297829382473034410_cert_s0_p14 (all_next p12297829382473034410_cert_k0 (p12297829382473034410_f 9) 23 4 p12297829382473034410_cert_s0_p23 (all_next p12297829382473034410_cert_k0 (p12297829382473034410_f 9) 27 2 p12297829382473034410_cert_s0_p27 (all_next p12297829382473034410_cert_k0 (p12297829382473034410_f 9) 29 2 p12297829382473034410_cert_s0_p29 (p12297829382473034410_cert_s0_p31)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p12297829382473034410_cert_p0 : (p12297829382473034410_root).all (p12297829382473034410_f 10) = true :=
  expand_refute 12297829382473034410 12297679253904466592 150128568567818 p12297829382473034410_M p12297829382473034410_g 7 (p12297829382473034410_root) (by decide +kernel) p12297829382473034410_cert_s0
lemma p12297829382473034410_cert : (p12297829382473034410_root).all (p12297829382473034410_f 10) = true :=
  p12297829382473034410_cert_p0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node12297829382473034410 : SubRefute 12297829382473034410 10 :=
  prove_submat (M := 12297829382473034410) (target := 12297679253904466592) (ngoal := 150128568567818) (m60 := p12297829382473034410_M) (guard := p12297829382473034410_g) (binit := p12297829382473034410_b) (K := 10) (lanes := p12297829382473034410_L) (inpw := p12297829382473034410_I) (by decide +kernel) (ball_cons node9838263505978427528 (ball_cons node2863311530 (ball_cons node12249977906276641280 (ball_cons node11574427654092267680 (ball_cons node723401728380766730 (ball_cons node187647121205930 (ball_cons node11529390970613309440 (ball_cons node9799982325021313024 (ball_cons node9259542123273814144 ball_nil))))))))) p12297829382473034410_cert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node17294086455919964160 : SubRefute 17294086455919964160 7 :=
  prove_node (M := 17294086455919964160) (target := 17293945714941947904) (ngoal := 140740978016256) (m60 := (2 ^ 48 - 1)) (guard := packedGuard 0) (binit := packedBInit 7 []) (K := 7) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node18374966859414961920 : SubRefute 18374966859414961920 8 :=
  prove_node (M := 18374966859414961920) (target := 18374811824567677440) (ngoal := 155034847284480) (m60 := (2 ^ 247 - 1)) (guard := packedGuard 2) (binit := packedBInit 8 [(17294086455919964160, 8), (12249977906276641280, 7)]) (K := 8) (lanes := [(17294086455919964160, 8), (12249977906276641280, 7)]) (ball_cons node17294086455919964160 (ball_cons node12249977906276641280 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node280375465148160 : SubRefute 280375465148160 5 :=
  prove_node (M := 280375465148160) (target := 125344325628416) (ngoal := 155031139519744) (m60 := (2 ^ 63 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node281470681808895 : SubRefute 281470681808895 7 :=
  prove_node (M := 281470681808895) (target := 125825361965808) (ngoal := 155645319843087) (m60 := (2 ^ 256 - 1)) (guard := packedGuard 2) (binit := packedBInit 7 [(280375465148160, 6), (187647121205930, 6)]) (K := 7) (lanes := [(280375465148160, 6), (187647121205930, 6)]) (ball_cons node280375465148160 (ball_cons node187647121205930 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node14757395258967641292 : SubRefute 14757395258967641292 7 :=
  prove_node (M := 14757395258967641292) (target := 14757240722621776064) (ngoal := 154536345865228) (m60 := (2 ^ 252 - 1)) (guard := packedGuard 0) (binit := packedBInit 7 []) (K := 7) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node4294967295 : SubRefute 4294967295 7 :=
  prove_node (M := 4294967295) (target := 587199216) (ngoal := 3707768079) (m60 := (2 ^ 247 - 1)) (guard := packedGuard 0) (binit := packedBInit 7 []) (K := 7) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node3689348814741910323 : SubRefute 3689348814741910323 6 :=
  prove_node (M := 3689348814741910323) (target := 3689347702060167728) (ngoal := 1112681742595) (m60 := (2 ^ 192 - 1)) (guard := packedGuard 0) (binit := packedBInit 6 []) (K := 6) (lanes := []) ball_nil (by decide +kernel)

def p18446744073709551615_L : List (ℕ × ℕ) := [(12297829382473034410, 11), (18374966859414961920, 9), (281470681808895, 8), (14757395258967641292, 8), (4294967295, 8), (17294086455919964160, 8), (3689348814741910323, 7)]
def p18446744073709551615_M : ℕ := 2 ^ 151 - 1
def p18446744073709551615_g : ℕ := 2233928386592
def p18446744073709551615_b : ℕ := 2581888911585
def p18446744073709551615_w0 : ℕ := Nat.lor (Nat.shiftLeft 3950534 64) 2080136927893254268
def p18446744073709551615_w1 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w0 64) 1763238412390620500
def p18446744073709551615_w2 : ℕ := Nat.lor (Nat.shiftLeft 4081346 64) 2224538259037253756
def p18446744073709551615_w3 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w2 64) 1186702206001075412
def p18446744073709551615_w4 : ℕ := Nat.lor (Nat.shiftLeft 260 64) 5369856000
def p18446744073709551615_w5 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w4 64) 576536206423099648
def p18446744073709551615_w6 : ℕ := Nat.lor (Nat.shiftLeft 131332 64) 144401341883711488
def p18446744073709551615_w7 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w6 64) 576536206456654208
def p18446744073709551615_w8 : ℕ := Nat.lor (Nat.shiftLeft 4163576 64) 2242728843561434239
def p18446744073709551615_w9 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w8 64) 16176789259333989536
def p18446744073709551615_w10 : ℕ := Nat.lor (Nat.shiftLeft 4155377 64) 2278125705066609786
def p18446744073709551615_w11 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w10 64) 13942725666106373364
def p18446744073709551615_w12 : ℕ := Nat.lor (Nat.shiftLeft 32776 64) 633318697598981
def p18446744073709551615_w13 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w12 64) 2306124486337888256
def p18446744073709551615_w14 : ℕ := Nat.lor (Nat.shiftLeft 57353 64) 36663498900373509
def p18446744073709551615_w15 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w14 64) 2378185379448160340
def p18446744073709551615_w16 : ℕ := Nat.lor (Nat.shiftLeft 8386560 64) 2296844589945356160
def p18446744073709551615_w17 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w16 64) 36020138362658187
def p18446744073709551615_w18 : ℕ := Nat.lor (Nat.shiftLeft 3929088 64) 6604534661076240960
def p18446744073709551615_w19 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w18 64) 27901275800439177
def p18446744073709551615_w20 : ℕ := Nat.lor (Nat.shiftLeft 4458496 64) 306247747110450560
def p18446744073709551615_w21 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w20 64) 8118862562219010
def p18446744073709551615_w22 : ℕ := Nat.lor (Nat.shiftLeft 4459520 64) 4920185565351785920
def p18446744073709551615_w23 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w22 64) 8118862562219010
def p18446744073709551615_w24 : ℕ := Nat.lor (Nat.shiftLeft 4194303 64) 16140909859519299584
def p18446744073709551615_w25 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w24 64) 36028659588234580
def p18446744073709551615_w26 : ℕ := Nat.lor (Nat.shiftLeft 3145725 64) 17379407931576937331
def p18446744073709551615_w27 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w26 64) 9689494065795530109
def p18446744073709551615_w28 : ℕ := Nat.lor (Nat.shiftLeft 1048578 64) 621696516096
def p18446744073709551615_w29 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w28 64) 2252212130545664
def p18446744073709551615_w30 : ℕ := Nat.lor (Nat.shiftLeft 1048578 64) 1238499315450669939
def p18446744073709551615_w31 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w30 64) 9657969830468386857
def p18446744073709551615_w32 : ℕ := Nat.lor (Nat.shiftLeft 4194303 64) 18446735277620723711
def p18446744073709551615_w33 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w32 64) 18410715276701838121
def p18446744073709551615_w34 : ℕ := Nat.lor (Nat.shiftLeft 915608 64) 6998602651390667619
def p18446744073709551615_w35 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w34 64) 298136975928142121
def p18446744073709551615_w36 : ℕ := Nat.lor (Nat.shiftLeft 3278695 64) 11448132660589794460
def p18446744073709551615_w37 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w36 64) 18122484900541006336
def p18446744073709551615_w38 : ℕ := Nat.lor (Nat.shiftLeft 3278695 64) 11448132694949532828
def p18446744073709551615_w39 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w38 64) 18132391500308316672
def p18446744073709551615_w40 : ℕ := Nat.lor (Nat.shiftLeft 4194303 64) 18446744073705357312
def p18446744073709551615_w41 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w40 64) 10526848
def p18446744073709551615_w42 : ℕ := Nat.lor (Nat.shiftLeft 3278631 64) 11448141405118005248
def p18446744073709551615_w43 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w42 64) 19144800622379136
def p18446744073709551615_w44 : ℕ := Nat.lor (Nat.shiftLeft 915672 64) 6998602668587352064
def p18446744073709551615_w45 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w44 64) 8396800
def p18446744073709551615_w46 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w44 64) 19144800628645888
def p18446744073709551615_I : List W := [⟨12297829382473034410, p18446744073709551615_w1, p18446744073709551615_w3, p18446744073709551615_w5, p18446744073709551615_w7, 0, 1, 1⟩, ⟨14757395258967641292, p18446744073709551615_w9, p18446744073709551615_w11, p18446744073709551615_w13, p18446744073709551615_w15, 68719476736, 262144, 68719738880⟩, ⟨17361641481138401520, p18446744073709551615_w17, p18446744073709551615_w19, p18446744073709551615_w21, p18446744073709551615_w23, 0, 1073741824, 1073741824⟩, ⟨18374966859414961920, p18446744073709551615_w25, p18446744073709551615_w27, p18446744073709551615_w29, p18446744073709551615_w31, 0, 1073741888, 1073741888⟩, ⟨18446462603027742720, p18446744073709551615_w33, p18446744073709551615_w35, p18446744073709551615_w37, p18446744073709551615_w39, 4096, 0, 4096⟩, ⟨18446744069414584320, p18446744073709551615_w41, p18446744073709551615_w43, p18446744073709551615_w45, p18446744073709551615_w46, 16777216, 0, 16777216⟩]
def p18446744073709551615_root : List St := (p18446744073709551615_I.sublists.filter (okRoot p18446744073709551615_M p18446744073709551615_g p18446744073709551615_b 12)).map (fun l => ⟨0, Nat.sub p18446744073709551615_b (sumC l), l⟩)
abbrev p18446744073709551615_f (k : ℕ) (s : St) : Bool := !noptF 18446744073709551615 18446588424681943792 155649027607823 p18446744073709551615_M p18446744073709551615_g k s.ls s.pz s.ws
theorem frontAll {x y : List St} {f : St → Bool} (h : x = y) (ha : y.all f = true) : x.all f = true := h.symm ▸ ha
def frontNat0 : ℕ := Nat.lor (Nat.shiftLeft 4161536 64) 2233792013050870784
def frontNat1 : ℕ := Nat.lor (Nat.shiftLeft frontNat0 64) 35888194836026496
def frontNat2 : ℕ := Nat.lor (Nat.shiftLeft 3892224 64) 1983841409033324608
def frontNat3 : ℕ := Nat.lor (Nat.shiftLeft frontNat2 64) 27584616451637376
def frontNat4 : ℕ := Nat.lor (Nat.shiftLeft 294912 64) 288232575443416064
def frontNat5 : ℕ := Nat.lor (Nat.shiftLeft frontNat4 64) 8303578384978944
def frontNat6 : ℕ := Nat.lor (Nat.shiftLeft 320512 64) 326514546869285952
def frontNat7 : ℕ := Nat.lor (Nat.shiftLeft frontNat6 64) 8303578385568768
def frontW0 : W := ⟨13889313184910721216, frontNat1, frontNat3, frontNat5, frontNat7, 68719476736, 0, 68719476736⟩
def frontNat8 : ℕ := Nat.lor (Nat.shiftLeft 4163576 64) 2242728843561434239
def frontNat9 : ℕ := Nat.lor (Nat.shiftLeft frontNat8 64) 16176789259333989536
def frontNat10 : ℕ := Nat.lor (Nat.shiftLeft 4155377 64) 2278125705066609786
def frontNat11 : ℕ := Nat.lor (Nat.shiftLeft frontNat10 64) 13942725666106373364
def frontNat12 : ℕ := Nat.lor (Nat.shiftLeft 32776 64) 633318697598981
def frontNat13 : ℕ := Nat.lor (Nat.shiftLeft frontNat12 64) 2306124486337888256
def frontNat14 : ℕ := Nat.lor (Nat.shiftLeft 57353 64) 36663498900373509
def frontNat15 : ℕ := Nat.lor (Nat.shiftLeft frontNat14 64) 2378185379448160340
def frontW1 : W := ⟨14757395258967641292, frontNat9, frontNat11, frontNat13, frontNat15, 68719476736, 262144, 68719738880⟩
def frontNat16 : ℕ := Nat.lor (Nat.shiftLeft 8386560 64) 2296844589945356160
def frontNat17 : ℕ := Nat.lor (Nat.shiftLeft frontNat16 64) 36020138362658187
def frontNat18 : ℕ := Nat.lor (Nat.shiftLeft 3929088 64) 6604534661076240960
def frontNat19 : ℕ := Nat.lor (Nat.shiftLeft frontNat18 64) 27901275800439177
def frontNat20 : ℕ := Nat.lor (Nat.shiftLeft 4458496 64) 306247747110450560
def frontNat21 : ℕ := Nat.lor (Nat.shiftLeft frontNat20 64) 8118862562219010
def frontNat22 : ℕ := Nat.lor (Nat.shiftLeft 4459520 64) 4920185565351785920
def frontNat23 : ℕ := Nat.lor (Nat.shiftLeft frontNat22 64) 8118862562219010
def frontW2 : W := ⟨17361641481138401520, frontNat17, frontNat19, frontNat21, frontNat23, 0, 1073741824, 1073741824⟩
def frontNat24 : ℕ := Nat.lor (Nat.shiftLeft 3950534 64) 2080136927893254268
def frontNat25 : ℕ := Nat.lor (Nat.shiftLeft frontNat24 64) 1763238412390620500
def frontNat26 : ℕ := Nat.lor (Nat.shiftLeft 4081346 64) 2224538259037253756
def frontNat27 : ℕ := Nat.lor (Nat.shiftLeft frontNat26 64) 1186702206001075412
def frontNat28 : ℕ := Nat.lor (Nat.shiftLeft 260 64) 5369856000
def frontNat29 : ℕ := Nat.lor (Nat.shiftLeft frontNat28 64) 576536206423099648
def frontNat30 : ℕ := Nat.lor (Nat.shiftLeft 131332 64) 144401341883711488
def frontNat31 : ℕ := Nat.lor (Nat.shiftLeft frontNat30 64) 576536206456654208
def frontW3 : W := ⟨12297829382473034410, frontNat25, frontNat27, frontNat29, frontNat31, 0, 1, 1⟩
def frontNat32 : ℕ := Nat.lor (Nat.shiftLeft 4194303 64) 16140909859519299584
def frontNat33 : ℕ := Nat.lor (Nat.shiftLeft frontNat32 64) 36028659588234580
def frontNat34 : ℕ := Nat.lor (Nat.shiftLeft 3145725 64) 17379407931576937331
def frontNat35 : ℕ := Nat.lor (Nat.shiftLeft frontNat34 64) 9689494065795530109
def frontNat36 : ℕ := Nat.lor (Nat.shiftLeft 1048578 64) 621696516096
def frontNat37 : ℕ := Nat.lor (Nat.shiftLeft frontNat36 64) 2252212130545664
def frontNat38 : ℕ := Nat.lor (Nat.shiftLeft 1048578 64) 1238499315450669939
def frontNat39 : ℕ := Nat.lor (Nat.shiftLeft frontNat38 64) 9657969830468386857
def frontW4 : W := ⟨18374966859414961920, frontNat33, frontNat35, frontNat37, frontNat39, 0, 1073741888, 1073741888⟩
def frontNat40 : ℕ := Nat.lor (Nat.shiftLeft 4194303 64) 18446735277620723711
def frontNat41 : ℕ := Nat.lor (Nat.shiftLeft frontNat40 64) 18410715276701838121
def frontNat42 : ℕ := Nat.lor (Nat.shiftLeft 915608 64) 6998602651390667619
def frontNat43 : ℕ := Nat.lor (Nat.shiftLeft frontNat42 64) 298136975928142121
def frontNat44 : ℕ := Nat.lor (Nat.shiftLeft 3278695 64) 11448132660589794460
def frontNat45 : ℕ := Nat.lor (Nat.shiftLeft frontNat44 64) 18122484900541006336
def frontNat46 : ℕ := Nat.lor (Nat.shiftLeft 3278695 64) 11448132694949532828
def frontNat47 : ℕ := Nat.lor (Nat.shiftLeft frontNat46 64) 18132391500308316672
def frontW5 : W := ⟨18446462603027742720, frontNat41, frontNat43, frontNat45, frontNat47, 4096, 0, 4096⟩
def frontNat48 : ℕ := Nat.lor (Nat.shiftLeft 4194303 64) 18446744073705357312
def frontNat49 : ℕ := Nat.lor (Nat.shiftLeft frontNat48 64) 10526848
def frontNat50 : ℕ := Nat.lor (Nat.shiftLeft 3278631 64) 11448141405118005248
def frontNat51 : ℕ := Nat.lor (Nat.shiftLeft frontNat50 64) 19144800622379136
def frontNat52 : ℕ := Nat.lor (Nat.shiftLeft 915672 64) 6998602668587352064
def frontNat53 : ℕ := Nat.lor (Nat.shiftLeft frontNat52 64) 8396800
def frontNat54 : ℕ := Nat.lor (Nat.shiftLeft frontNat52 64) 19144800628645888
def frontW6 : W := ⟨18446744069414584320, frontNat49, frontNat51, frontNat53, frontNat54, 16777216, 0, 16777216⟩
def frontNat55 : ℕ := Nat.lor (Nat.shiftLeft 8388600 64) 2305781420455919615
def frontNat56 : ℕ := Nat.lor (Nat.shiftLeft frontNat55 64) 16176921202860621227
def frontNat57 : ℕ := Nat.lor (Nat.shiftLeft 4192241 64) 6898818957109526138
def frontNat58 : ℕ := Nat.lor (Nat.shiftLeft frontNat57 64) 13943042325455175165
def frontNat59 : ℕ := Nat.lor (Nat.shiftLeft 4196360 64) 18648490364109189
def frontNat60 : ℕ := Nat.lor (Nat.shiftLeft frontNat59 64) 2305939769978257410
def frontNat61 : ℕ := Nat.lor (Nat.shiftLeft 4196361 64) 4630334517381824901
def frontNat62 : ℕ := Nat.lor (Nat.shiftLeft frontNat61 64) 2378000662551068758
def frontW7 : W := ⟨18229723555195321596, frontNat56, frontNat58, frontNat60, frontNat62, 0, 1074003968, 1074003968⟩
def frontNat63 : ℕ := Nat.lor (Nat.shiftLeft 4163576 64) 6597069766656
def frontNat64 : ℕ := Nat.lor (Nat.shiftLeft frontNat63 64) 35888059538240512
def frontNat65 : ℕ := Nat.lor (Nat.shiftLeft 3106801 64) 1229490678458640498
def frontNat66 : ℕ := Nat.lor (Nat.shiftLeft frontNat65 64) 9256730137326351476
def frontNat67 : ℕ := Nat.lor (Nat.shiftLeft 1081352 64) 0
def frontNat68 : ℕ := Nat.lor (Nat.shiftLeft frontNat67 64) 2533274790395904
def frontNat69 : ℕ := Nat.lor (Nat.shiftLeft 1105929 64) 1229484081388873842
def frontNat70 : ℕ := Nat.lor (Nat.shiftLeft frontNat69 64) 9225908627368902772
def frontW8 : W := ⟨14699973487531969536, frontNat64, frontNat66, frontNat68, frontNat70, 68719476736, 0, 68719476736⟩
def frontNat71 : ℕ := Nat.lor (Nat.shiftLeft 4194303 64) 18383632106010967167
def frontNat72 : ℕ := Nat.lor (Nat.shiftLeft frontNat71 64) 16176929859383983604
def frontNat73 : ℕ := Nat.lor (Nat.shiftLeft 4194301 64) 18428042958184906619
def frontNat74 : ℕ := Nat.lor (Nat.shiftLeft frontNat73 64) 14375489594575551997
def frontNat75 : ℕ := Nat.lor (Nat.shiftLeft 2 64) 633940394115076
def frontNat76 : ℕ := Nat.lor (Nat.shiftLeft frontNat75 64) 2305843423678038016
def frontNat77 : ℕ := Nat.lor (Nat.shiftLeft 2 64) 45678732962169604
def frontNat78 : ℕ := Nat.lor (Nat.shiftLeft frontNat77 64) 2810246582547644425
def frontW9 : W := ⟨18432388630850633676, frontNat72, frontNat74, frontNat76, frontNat78, 0, 1074004032, 1074004032⟩
def frontNat79 : ℕ := Nat.lor (Nat.shiftLeft 4163576 64) 2242722245686361215
def frontNat80 : ℕ := Nat.lor (Nat.shiftLeft frontNat79 64) 16140901064506384416
def frontNat81 : ℕ := Nat.lor (Nat.shiftLeft 876688 64) 72057594040969314
def frontNat82 : ℕ := Nat.lor (Nat.shiftLeft frontNat81 64) 9572348241453088
def frontNat83 : ℕ := Nat.lor (Nat.shiftLeft 3311464 64) 2170664651648406557
def frontNat84 : ℕ := Nat.lor (Nat.shiftLeft frontNat83 64) 16140901064497987584
def frontNat85 : ℕ := Nat.lor (Nat.shiftLeft 3336040 64) 2170664651651421213
def frontNat86 : ℕ := Nat.lor (Nat.shiftLeft frontNat85 64) 16150473412731043840
def frontW10 : W := ⟨14757170082422194176, frontNat80, frontNat82, frontNat84, frontNat86, 68719480832, 0, 68719480832⟩
def frontNat87 : ℕ := Nat.lor (Nat.shiftLeft 4194303 64) 18446741875495796735
def frontNat88 : ℕ := Nat.lor (Nat.shiftLeft frontNat87 64) 18446603471529443241
def frontNat89 : ℕ := Nat.lor (Nat.shiftLeft 4194297 64) 9204670762416308091
def frontNat90 : ℕ := Nat.lor (Nat.shiftLeft frontNat89 64) 14231290293793062397
def frontNat91 : ℕ := Nat.lor (Nat.shiftLeft 6 64) 9242072530620022916
def frontNat92 : ℕ := Nat.lor (Nat.shiftLeft frontNat91 64) 4215369253366268416
def frontNat93 : ℕ := Nat.lor (Nat.shiftLeft 6 64) 9242073948160557188
def frontNat94 : ℕ := Nat.lor (Nat.shiftLeft frontNat93 64) 4215425328996155988
def frontW11 : W := ⟨18446687779573189836, frontNat88, frontNat90, frontNat92, frontNat94, 0, 262144, 262144⟩
def frontNat95 : ℕ := Nat.lor (Nat.shiftLeft 4163576 64) 2242728843561402368
def frontNat96 : ℕ := Nat.lor (Nat.shiftLeft frontNat95 64) 10526848
def frontNat97 : ℕ := Nat.lor (Nat.shiftLeft 3278625 64) 2206068111025635328
def frontNat98 : ℕ := Nat.lor (Nat.shiftLeft frontNat97 64) 19140401502126208
def frontNat99 : ℕ := Nat.lor (Nat.shiftLeft 884952 64) 72690912735526912
def frontNat100 : ℕ := Nat.lor (Nat.shiftLeft frontNat99 64) 8396800
def frontNat101 : ℕ := Nat.lor (Nat.shiftLeft 884953 64) 108721092935286784
def frontNat102 : ℕ := Nat.lor (Nat.shiftLeft frontNat101 64) 19140401508392960
def frontW12 : W := ⟨14757395255531667456, frontNat96, frontNat98, frontNat100, frontNat102, 68736253952, 0, 68736253952⟩
def frontNat103 : ℕ := Nat.lor (Nat.shiftLeft 4194303 64) 18446744073705389183
def frontNat104 : ℕ := Nat.lor (Nat.shiftLeft frontNat103 64) 16176789259333989536
def frontNat105 : ℕ := Nat.lor (Nat.shiftLeft 4155383 64) 11520198999158979706
def frontNat106 : ℕ := Nat.lor (Nat.shiftLeft frontNat105 64) 13942730065226626292
def frontNat107 : ℕ := Nat.lor (Nat.shiftLeft 38920 64) 6926545074549424133
def frontNat108 : ℕ := Nat.lor (Nat.shiftLeft frontNat107 64) 2306124486337888256
def frontNat109 : ℕ := Nat.lor (Nat.shiftLeft 38920 64) 6926545074552438789
def frontNat110 : ℕ := Nat.lor (Nat.shiftLeft frontNat109 64) 2378189778568413268
def frontW13 : W := ⟨18446744072850558156, frontNat104, frontNat106, frontNat108, frontNat110, 0, 262144, 262144⟩
def frontNat111 : ℕ := Nat.lor (Nat.shiftLeft 4192256 64) 8778916823040
def frontNat112 : ℕ := Nat.lor (Nat.shiftLeft frontNat111 64) 36020000932060416
def frontNat113 : ℕ := Nat.lor (Nat.shiftLeft 2880512 64) 5845678123260332608
def frontNat114 : ℕ := Nat.lor (Nat.shiftLeft frontNat113 64) 27901207080929545
def frontNat115 : ℕ := Nat.lor (Nat.shiftLeft 1312768 64) 2972117893120
def frontNat116 : ℕ := Nat.lor (Nat.shiftLeft frontNat115 64) 8118793859519488
def frontNat117 : ℕ := Nat.lor (Nat.shiftLeft 1313792 64) 5845675288579295808
def frontNat118 : ℕ := Nat.lor (Nat.shiftLeft frontNat117 64) 8118793867908105
def frontW14 : W := ⟨17294086455919964160, frontNat112, frontNat114, frontNat116, frontNat118, 0, 1073741824, 1073741824⟩
def frontNat119 : ℕ := Nat.lor (Nat.shiftLeft 8388607 64) 18437745670547832704
def frontNat120 : ℕ := Nat.lor (Nat.shiftLeft frontNat119 64) 36028797018832351
def frontNat121 : ℕ := Nat.lor (Nat.shiftLeft 4194301 64) 18138264469392845683
def frontNat122 : ℕ := Nat.lor (Nat.shiftLeft frontNat121 64) 9689494134515039741
def frontNat123 : ℕ := Nat.lor (Nat.shiftLeft 4194306 64) 306245396689065088
def frontNat124 : ℕ := Nat.lor (Nat.shiftLeft frontNat123 64) 2252263586267138
def frontNat125 : ℕ := Nat.lor (Nat.shiftLeft 4194306 64) 313009592223143155
def frontNat126 : ℕ := Nat.lor (Nat.shiftLeft frontNat125 64) 9657969864668741666
def frontW15 : W := ⟨18442521884633399280, frontNat120, frontNat122, frontNat124, frontNat126, 0, 1073741888, 1073741888⟩
def frontNat127 : ℕ := Nat.lor (Nat.shiftLeft 4192256 64) 2296835809962655616
def frontNat128 : ℕ := Nat.lor (Nat.shiftLeft frontNat127 64) 9013513
def frontNat129 : ℕ := Nat.lor (Nat.shiftLeft 651264 64) 4692750846083222080
def frontNat130 : ℕ := Nat.lor (Nat.shiftLeft frontNat129 64) 9886808566991113
def frontNat131 : ℕ := Nat.lor (Nat.shiftLeft 3540992 64) 2215771016666822016
def frontNat132 : ℕ := Nat.lor (Nat.shiftLeft frontNat131 64) 32768
def frontNat133 : ℕ := Nat.lor (Nat.shiftLeft 3540992 64) 6827457069454210496
def frontNat134 : ℕ := Nat.lor (Nat.shiftLeft frontNat133 64) 9886808558043136
def frontW16 : W := ⟨17361376567555522560, frontNat128, frontNat130, frontNat132, frontNat134, 4096, 0, 4096⟩
def frontNat135 : ℕ := Nat.lor (Nat.shiftLeft 8388607 64) 18446744057603424255
def frontNat136 : ℕ := Nat.lor (Nat.shiftLeft frontNat135 64) 18446735415055482795
def frontNat137 : ℕ := Nat.lor (Nat.shiftLeft 4193432 64) 8910386466383686499
def frontNat138 : ℕ := Nat.lor (Nat.shiftLeft frontNat137 64) 316151443161590185
def frontNat139 : ℕ := Nat.lor (Nat.shiftLeft 4195175 64) 9536357591219737756
def frontNat140 : ℕ := Nat.lor (Nat.shiftLeft frontNat139 64) 18130586170917148162
def frontNat141 : ℕ := Nat.lor (Nat.shiftLeft frontNat139 64) 18130588369940403714
def frontW17 : W := ⟨18446727516610621680, frontNat136, frontNat138, frontNat140, frontNat141, 0, 1073741824, 1073741824⟩
def frontNat142 : ℕ := Nat.lor (Nat.shiftLeft 4192256 64) 2296844589941653504
def frontNat143 : ℕ := Nat.lor (Nat.shiftLeft frontNat142 64) 8421504
def frontNat144 : ℕ := Nat.lor (Nat.shiftLeft 3277824 64) 1911783814993018880
def frontNat145 : ℕ := Nat.lor (Nat.shiftLeft frontNat144 64) 18014467233448064
def frontNat146 : ℕ := Nat.lor (Nat.shiftLeft 915456 64) 387312574762319872
def frontNat147 : ℕ := Nat.lor (Nat.shiftLeft frontNat146 64) 8388608
def frontNat148 : ℕ := Nat.lor (Nat.shiftLeft 916480 64) 389564374576005120
def frontNat149 : ℕ := Nat.lor (Nat.shiftLeft frontNat148 64) 18014467241803776
def frontW18 : W := ⟨17361641477096079360, frontNat143, frontNat145, frontNat147, frontNat149, 16777216, 0, 16777216⟩
def frontNat150 : ℕ := Nat.lor (Nat.shiftLeft 8388607 64) 18446744073709059968
def frontNat151 : ℕ := Nat.lor (Nat.shiftLeft frontNat150 64) 36020138364763531
def frontNat152 : ℕ := Nat.lor (Nat.shiftLeft 3929895 64) 16140892251201227328
def frontNat153 : ℕ := Nat.lor (Nat.shiftLeft frontNat152 64) 29031609189370249
def frontNat154 : ℕ := Nat.lor (Nat.shiftLeft 4458712 64) 2305851822508094848
def frontNat155 : ℕ := Nat.lor (Nat.shiftLeft frontNat154 64) 6992927221904386
def frontNat156 : ℕ := Nat.lor (Nat.shiftLeft 4458712 64) 2305851822508357056
def frontNat157 : ℕ := Nat.lor (Nat.shiftLeft frontNat156 64) 6997325268415490
def frontW19 : W := ⟨18446744073456906480, frontNat151, frontNat153, frontNat155, frontNat157, 0, 1073741824, 1073741824⟩
def frontNat158 : ℕ := Nat.lor (Nat.shiftLeft 4194303 64) 16140901064500019200
def frontNat159 : ℕ := Nat.lor (Nat.shiftLeft frontNat158 64) 2697472
def frontNat160 : ℕ := Nat.lor (Nat.shiftLeft 3278695 64) 9223372036854808576
def frontNat161 : ℕ := Nat.lor (Nat.shiftLeft frontNat160 64) 2097152
def frontNat162 : ℕ := Nat.lor (Nat.shiftLeft 3278695 64) 9304445660600265571
def frontNat163 : ℕ := Nat.lor (Nat.shiftLeft frontNat162 64) 298136975929638953
def frontW20 : W := ⟨18374686483949813760, frontNat159, frontNat43, frontNat161, frontNat163, 4096, 0, 4096⟩
def frontNat164 : ℕ := Nat.lor (Nat.shiftLeft 4194303 64) 18446744072640004095
def frontNat165 : ℕ := Nat.lor (Nat.shiftLeft frontNat164 64) 18446743936287375229
def frontNat166 : ℕ := Nat.lor (Nat.shiftLeft 1048578 64) 1067336141197284492
def frontNat167 : ℕ := Nat.lor (Nat.shiftLeft frontNat166 64) 8757249887738823168
def frontNat168 : ℕ := Nat.lor (Nat.shiftLeft 1048578 64) 1067336141331502220
def frontNat169 : ℕ := Nat.lor (Nat.shiftLeft frontNat168 64) 8757249904985801216
def frontW21 : W := ⟨18446742978492890880, frontNat165, frontNat35, frontNat167, frontNat169, 0, 1073741888, 1073741888⟩
def frontNat170 : ℕ := Nat.lor (Nat.shiftLeft 4194303 64) 16140909859515138048
def frontNat171 : ℕ := Nat.lor (Nat.shiftLeft frontNat170 64) 2105344
def frontNat172 : ℕ := Nat.lor (Nat.shiftLeft 2230053 64) 10380805263006367744
def frontNat173 : ℕ := Nat.lor (Nat.shiftLeft frontNat172 64) 19144696469389312
def frontNat174 : ℕ := Nat.lor (Nat.shiftLeft 1964250 64) 6917529700877205504
def frontNat175 : ℕ := Nat.lor (Nat.shiftLeft frontNat174 64) 8192
def frontNat176 : ℕ := Nat.lor (Nat.shiftLeft 1964250 64) 8074954805245640704
def frontNat177 : ℕ := Nat.lor (Nat.shiftLeft frontNat176 64) 19144696467300352
def frontW22 : W := ⟨18374966855136706560, frontNat171, frontNat173, frontNat175, frontNat177, 16777216, 0, 16777216⟩
def frontNat178 : ℕ := Nat.lor (Nat.shiftLeft 4194303 64) 18446744073709518848
def frontNat179 : ℕ := Nat.lor (Nat.shiftLeft frontNat178 64) 36028659596656084
def frontNat180 : ℕ := Nat.lor (Nat.shiftLeft 4194303 64) 18446744073688574835
def frontNat181 : ℕ := Nat.lor (Nat.shiftLeft frontNat180 64) 9689494169948519933
def frontNat182 : ℕ := Nat.lor (Nat.shiftLeft 20971520 64) 2252212130545664
def frontNat183 : ℕ := Nat.lor (Nat.shiftLeft 20999027 64) 9657969934612955177
def frontW23 : W := ⟨18446744073692839680, frontNat179, frontNat181, frontNat182, frontNat183, 0, 1073741888, 1073741888⟩
def frontNat184 : ℕ := Nat.lor (Nat.shiftLeft 4194303 64) 18446735277616529408
def frontNat185 : ℕ := Nat.lor (Nat.shiftLeft frontNat184 64) 10526720
def frontW24 : W := ⟨18446462598732840960, frontNat185, 0, frontNat185, frontNat185, 16781312, 0, 16781312⟩
def frontNat186 : ℕ := Nat.lor (Nat.shiftLeft 4194303 64) 18446744073709551615
def frontNat187 : ℕ := Nat.lor (Nat.shiftLeft frontNat186 64) 18410715276701838249
def frontNat188 : ℕ := Nat.lor (Nat.shiftLeft 4194239 64) 18446744056508672867
def frontNat189 : ℕ := Nat.lor (Nat.shiftLeft frontNat188 64) 317281776550521257
def frontNat190 : ℕ := Nat.lor (Nat.shiftLeft 64 64) 17200878748
def frontNat191 : ℕ := Nat.lor (Nat.shiftLeft frontNat190 64) 18122484900538876416
def frontNat192 : ℕ := Nat.lor (Nat.shiftLeft frontNat190 64) 18151536300926435840
def frontW25 : W := ⟨18446744073709486080, frontNat187, frontNat189, frontNat191, frontNat192, 0, 0, 0⟩
def frontNat193 : ℕ := Nat.lor (Nat.shiftLeft 4225031 64) 16204015230148117376
def frontNat194 : ℕ := Nat.lor (Nat.shiftLeft frontNat193 64) 2269954814375562079
def frontNat195 : ℕ := Nat.lor (Nat.shiftLeft 4233230 64) 16168618368642941829
def frontNat196 : ℕ := Nat.lor (Nat.shiftLeft frontNat195 64) 4504018407603178251
def frontNat197 : ℕ := Nat.lor (Nat.shiftLeft 24577 64) 36030180202774528
def frontNat198 : ℕ := Nat.lor (Nat.shiftLeft frontNat197 64) 72060893110272084
def frontW26 : W := ⟨3689348814741910323, frontNat194, frontNat196, frontNat198, frontNat15, 262144, 68719476736, 68719738880⟩
def frontNat199 : ℕ := Nat.lor (Nat.shiftLeft 2047 64) 16149899483764195455
def frontNat200 : ℕ := Nat.lor (Nat.shiftLeft frontNat199 64) 18410723935346893428
def frontNat201 : ℕ := Nat.lor (Nat.shiftLeft 4459519 64) 11842209412633310655
def frontNat202 : ℕ := Nat.lor (Nat.shiftLeft frontNat201 64) 18418842797909112438
def frontNat203 : ℕ := Nat.lor (Nat.shiftLeft 1024 64) 4613937818241335360
def frontNat204 : ℕ := Nat.lor (Nat.shiftLeft frontNat203 64) 0
def frontW27 : W := ⟨1085102592571150095, frontNat200, frontNat202, frontNat204, frontNat23, 1073741824, 0, 1073741824⟩
def frontNat205 : ℕ := Nat.lor (Nat.shiftLeft 4194304 64) 2305834214190252031
def frontNat206 : ℕ := Nat.lor (Nat.shiftLeft frontNat205 64) 18410715414121317035
def frontNat207 : ℕ := Nat.lor (Nat.shiftLeft 5242882 64) 1067336142132614284
def frontNat208 : ℕ := Nat.lor (Nat.shiftLeft frontNat207 64) 8757250007914021506
def frontNat209 : ℕ := Nat.lor (Nat.shiftLeft 1238498693754153843 64) 9655717618337841193
def frontW28 : W := ⟨71777214294589695, frontNat206, frontNat208, frontNat209, frontNat39, 1073741888, 0, 1073741888⟩
def frontNat210 : ℕ := Nat.lor (Nat.shiftLeft 4194304 64) 8796088827904
def frontNat211 : ℕ := Nat.lor (Nat.shiftLeft frontNat210 64) 36028797007713494
def frontNat212 : ℕ := Nat.lor (Nat.shiftLeft 7472999 64) 11448141422318883996
def frontNat213 : ℕ := Nat.lor (Nat.shiftLeft frontNat212 64) 18148607097781409494
def frontNat214 : ℕ := Nat.lor (Nat.shiftLeft 34359738368 64) 9906599767310336
def frontW29 : W := ⟨281470681808895, frontNat211, frontNat213, frontNat214, frontNat47, 0, 4096, 4096⟩
def frontNat215 : ℕ := Nat.lor (Nat.shiftLeft 4194304 64) 4194303
def frontNat216 : ℕ := Nat.lor (Nat.shiftLeft frontNat215 64) 18446744073699024767
def frontNat217 : ℕ := Nat.lor (Nat.shiftLeft 5109976 64) 6998602668591546367
def frontNat218 : ℕ := Nat.lor (Nat.shiftLeft frontNat217 64) 18427599273087172479
def frontW30 : W := ⟨4294967295, frontNat216, frontNat218, 19144800620249088, frontNat54, 0, 16777216, 16777216⟩
def frontNat219 : ℕ := Nat.lor (Nat.shiftLeft 4225024 64) 63052576894485376
def frontNat220 : ℕ := Nat.lor (Nat.shiftLeft frontNat219 64) 131943526631691
def frontNat221 : ℕ := Nat.lor (Nat.shiftLeft 36864 64) 4620693252042916352
def frontNat222 : ℕ := Nat.lor (Nat.shiftLeft frontNat221 64) 316659348801801
def frontNat223 : ℕ := Nat.lor (Nat.shiftLeft 4220928 64) 54045343278956928
def frontNat224 : ℕ := Nat.lor (Nat.shiftLeft frontNat223 64) 96759154540546
def frontNat225 : ℕ := Nat.lor (Nat.shiftLeft 4253696 64) 4665731361706344832
def frontNat226 : ℕ := Nat.lor (Nat.shiftLeft frontNat225 64) 378234131251202
def frontW31 : W := ⟨3472328296227680304, frontNat220, frontNat222, frontNat224, frontNat226, 262144, 0, 262144⟩
def frontNat227 : ℕ := Nat.lor (Nat.shiftLeft 8386567 64) 18437807243198988160
def frontNat228 : ℕ := Nat.lor (Nat.shiftLeft frontNat227 64) 2305843009211588575
def frontNat229 : ℕ := Nat.lor (Nat.shiftLeft 8125454 64) 18152459777676266437
def frontNat230 : ℕ := Nat.lor (Nat.shiftLeft frontNat229 64) 4531603024054815627
def frontNat231 : ℕ := Nat.lor (Nat.shiftLeft 262145 64) 288232584034006016
def frontNat232 : ℕ := Nat.lor (Nat.shiftLeft frontNat231 64) 80082994370466900
def frontNat233 : ℕ := Nat.lor (Nat.shiftLeft 263177 64) 291117702545290309
def frontNat234 : ℕ := Nat.lor (Nat.shiftLeft frontNat233 64) 2385926003584160852
def frontW32 : W := ⟨17578661999652631539, frontNat228, frontNat230, frontNat232, frontNat234, 0, 69793218560, 69793218560⟩
def frontNat235 : ℕ := Nat.lor (Nat.shiftLeft 30727 64) 16140903262449532928
def frontNat236 : ℕ := Nat.lor (Nat.shiftLeft frontNat235 64) 140600049994068
def frontNat237 : ℕ := Nat.lor (Nat.shiftLeft 38924 64) 16149917253118296833
def frontNat238 : ℕ := Nat.lor (Nat.shiftLeft frontNat237 64) 432763928469178633
def frontNat239 : ℕ := Nat.lor (Nat.shiftLeft 24579 64) 2004679000064
def frontNat240 : ℕ := Nat.lor (Nat.shiftLeft frontNat239 64) 3710852333652
def frontNat241 : ℕ := Nat.lor (Nat.shiftLeft 57355 64) 9018000026764033
def frontNat242 : ℕ := Nat.lor (Nat.shiftLeft frontNat241 64) 432630750123851869
def frontW33 : W := ⟨3674993371882992384, frontNat236, frontNat238, frontNat240, frontNat242, 262144, 0, 262144⟩
def frontNat243 : ℕ := Nat.lor (Nat.shiftLeft 8388607 64) 16204021827217884032
def frontNat244 : ℕ := Nat.lor (Nat.shiftLeft frontNat243 64) 2305842873913802591
def frontNat245 : ℕ := Nat.lor (Nat.shiftLeft 7340031 64) 17398109047101582327
def frontNat246 : ℕ := Nat.lor (Nat.shiftLeft frontNat245 64) 13760748544929529727
def frontNat247 : ℕ := Nat.lor (Nat.shiftLeft 1048576 64) 36028797086072832
def frontNat248 : ℕ := Nat.lor (Nat.shiftLeft frontNat247 64) 74309394388484096
def frontNat249 : ℕ := Nat.lor (Nat.shiftLeft 1048576 64) 1266144814055843959
def frontNat250 : ℕ := Nat.lor (Nat.shiftLeft frontNat249 64) 11603524459792695328
def frontW34 : W := ⟨18389322302273879859, frontNat244, frontNat246, frontNat248, frontNat250, 0, 69793218624, 69793218624⟩
def frontNat251 : ℕ := Nat.lor (Nat.shiftLeft 30727 64) 16204013031934362496
def frontNat252 : ℕ := Nat.lor (Nat.shiftLeft frontNat251 64) 2269814212195453705
def frontNat253 : ℕ := Nat.lor (Nat.shiftLeft 38920 64) 6926545057349698305
def frontNat254 : ℕ := Nat.lor (Nat.shiftLeft frontNat253 64) 288564627686689033
def frontNat255 : ℕ := Nat.lor (Nat.shiftLeft 24583 64) 9277468008944402560
def frontNat256 : ℕ := Nat.lor (Nat.shiftLeft frontNat255 64) 1981583836043608576
def frontNat257 : ℕ := Nat.lor (Nat.shiftLeft 57359 64) 9277468043304140929
def frontNat258 : ℕ := Nat.lor (Nat.shiftLeft frontNat257 64) 1981918087578452480
def frontW35 : W := ⟨3689292520605548544, frontNat252, frontNat254, frontNat256, frontNat258, 266240, 0, 266240⟩
def frontNat259 : ℕ := Nat.lor (Nat.shiftLeft 8388607 64) 18446737475834478591
def frontNat260 : ℕ := Nat.lor (Nat.shiftLeft frontNat259 64) 18410855878881946495
def frontNat261 : ℕ := Nat.lor (Nat.shiftLeft 5109918 64) 16240675962683911143
def frontNat262 : ℕ := Nat.lor (Nat.shiftLeft frontNat261 64) 4513590755844631339
def frontNat263 : ℕ := Nat.lor (Nat.shiftLeft 3278689 64) 2206061513150567448
def frontNat264 : ℕ := Nat.lor (Nat.shiftLeft frontNat263 64) 13907116749370720340
def frontNat265 : ℕ := Nat.lor (Nat.shiftLeft frontNat263 64) 13916968375704125524
def frontW36 : W := ⟨18446518897164104499, frontNat260, frontNat262, frontNat264, frontNat265, 0, 68719476736, 68719476736⟩
def frontNat266 : ℕ := Nat.lor (Nat.shiftLeft 30727 64) 16204015230143954944
def frontNat267 : ℕ := Nat.lor (Nat.shiftLeft frontNat266 64) 0
def frontNat268 : ℕ := Nat.lor (Nat.shiftLeft 6 64) 9242073294092369920
def frontNat269 : ℕ := Nat.lor (Nat.shiftLeft frontNat268 64) 4399120252928
def frontNat270 : ℕ := Nat.lor (Nat.shiftLeft 30721 64) 6962575254749184000
def frontNat271 : ℕ := Nat.lor (Nat.shiftLeft frontNat270 64) 0
def frontNat272 : ℕ := Nat.lor (Nat.shiftLeft 30721 64) 6963208573446782976
def frontNat273 : ℕ := Nat.lor (Nat.shiftLeft frontNat272 64) 4399120252928
def frontW37 : W := ⟨3689348813882916864, frontNat267, frontNat269, frontNat271, frontNat273, 17039360, 0, 17039360⟩
def frontNat274 : ℕ := Nat.lor (Nat.shiftLeft 8388607 64) 18446744073709519744
def frontNat275 : ℕ := Nat.lor (Nat.shiftLeft frontNat274 64) 2269954814386088927
def frontNat276 : ℕ := Nat.lor (Nat.shiftLeft 7511855 64) 18374686479668577157
def frontNat277 : ℕ := Nat.lor (Nat.shiftLeft frontNat276 64) 4523158809105304459
def frontNat278 : ℕ := Nat.lor (Nat.shiftLeft 876752 64) 72057594040942592
def frontNat279 : ℕ := Nat.lor (Nat.shiftLeft frontNat278 64) 72060893118668884
def frontNat280 : ℕ := Nat.lor (Nat.shiftLeft 876752 64) 72057594040942597
def frontNat281 : ℕ := Nat.lor (Nat.shiftLeft frontNat280 64) 2397325780956553300
def frontW38 : W := ⟨18446744070273577779, frontNat275, frontNat277, frontNat279, frontNat281, 0, 68719476736, 68719476736⟩
def frontNat282 : ℕ := Nat.lor (Nat.shiftLeft 4163583 64) 18383691496815066239
def frontNat283 : ℕ := Nat.lor (Nat.shiftLeft frontNat282 64) 18446612130182919924
def frontNat284 : ℕ := Nat.lor (Nat.shiftLeft 8351743 64) 13826050821666635263
def frontNat285 : ℕ := Nat.lor (Nat.shiftLeft frontNat284 64) 18446427414360749814
def frontNat286 : ℕ := Nat.lor (Nat.shiftLeft 32768 64) 4611686018427387904
def frontNat287 : ℕ := Nat.lor (Nat.shiftLeft frontNat286 64) 281474976710656
def frontW39 : W := ⟨14974415777481871311, frontNat283, frontNat285, frontNat287, frontNat226, 0, 262144, 262144⟩
def frontNat288 : ℕ := Nat.lor (Nat.shiftLeft 4194303 64) 18446735293726851071
def frontNat289 : ℕ := Nat.lor (Nat.shiftLeft frontNat288 64) 18410723935355906941
def frontNat290 : ℕ := Nat.lor (Nat.shiftLeft 5110783 64) 16534960258716532735
def frontNat291 : ℕ := Nat.lor (Nat.shiftLeft frontNat290 64) 18428729606476103551
def frontNat292 : ℕ := Nat.lor (Nat.shiftLeft 3277824 64) 1911778041818775552
def frontNat293 : ℕ := Nat.lor (Nat.shiftLeft frontNat292 64) 32768
def frontNat294 : ℕ := Nat.lor (Nat.shiftLeft 7472128 64) 1911781048627232768
def frontNat295 : ℕ := Nat.lor (Nat.shiftLeft frontNat294 64) 18005671120262146
def frontW40 : W := ⟨18446479160126672655, frontNat289, frontNat291, frontNat293, frontNat295, 0, 0, 0⟩
def frontNat296 : ℕ := Nat.lor (Nat.shiftLeft 4194303 64) 18446744073705848959
def frontNat297 : ℕ := Nat.lor (Nat.shiftLeft frontNat296 64) 18410723935355314932
def frontNat298 : ℕ := Nat.lor (Nat.shiftLeft 7737343 64) 13753993227626329535
def frontNat299 : ℕ := Nat.lor (Nat.shiftLeft frontNat298 64) 18436857265142560502
def frontNat300 : ℕ := Nat.lor (Nat.shiftLeft 651264 64) 4692750846080057408
def frontNat301 : ℕ := Nat.lor (Nat.shiftLeft frontNat300 64) 8388608
def frontNat302 : ℕ := Nat.lor (Nat.shiftLeft 4845568 64) 4692750846080595392
def frontNat303 : ℕ := Nat.lor (Nat.shiftLeft frontNat302 64) 26133329804022786
def frontW41 : W := ⟨18446744069667229455, frontNat297, frontNat299, frontNat301, frontNat303, 0, 0, 0⟩
def frontNat304 : ℕ := Nat.lor (Nat.shiftLeft 8357880 64) 2305840811260018687
def frontNat305 : ℕ := Nat.lor (Nat.shiftLeft frontNat304 64) 18446603473659557547
def frontNat306 : ℕ := Nat.lor (Nat.shiftLeft 8349683 64) 2296826820591254782
def frontNat307 : ℕ := Nat.lor (Nat.shiftLeft frontNat306 64) 18013980145240372982
def frontNat308 : ℕ := Nat.lor (Nat.shiftLeft 32776 64) 9015995347763969
def frontNat309 : ℕ := Nat.lor (Nat.shiftLeft frontNat308 64) 432627039271518217
def frontW42 : W := ⟨14771750701826559231, frontNat305, frontNat307, frontNat309, frontNat242, 0, 262144, 262144⟩
def frontNat310 : ℕ := Nat.lor (Nat.shiftLeft 8388607 64) 18446735278690271231
def frontNat311 : ℕ := Nat.lor (Nat.shiftLeft frontNat310 64) 18410715414124014507
def frontNat312 : ℕ := Nat.lor (Nat.shiftLeft 6158490 64) 8065938793523281903
def frontNat313 : ℕ := Nat.lor (Nat.shiftLeft frontNat312 64) 9055386983842163627
def frontNat314 : ℕ := Nat.lor (Nat.shiftLeft 2230117 64) 10380797141223243792
def frontNat315 : ℕ := Nat.lor (Nat.shiftLeft frontNat314 64) 9367487242179706880
def frontNat316 : ℕ := Nat.lor (Nat.shiftLeft 2230117 64) 10380797797279498256
def frontNat317 : ℕ := Nat.lor (Nat.shiftLeft frontNat316 64) 9379646054077562880
def frontW43 : W := ⟨18446463698244403455, frontNat311, frontNat313, frontNat315, frontNat317, 0, 0, 0⟩
def frontNat318 : ℕ := Nat.lor (Nat.shiftLeft 8388607 64) 18446744073705390079
def frontNat319 : ℕ := Nat.lor (Nat.shiftLeft frontNat318 64) 18410715414123422379
def frontNat320 : ℕ := Nat.lor (Nat.shiftLeft 7472935 64) 11448141405138982028
def frontNat321 : ℕ := Nat.lor (Nat.shiftLeft frontNat320 64) 8776394704383410818
def frontNat322 : ℕ := Nat.lor (Nat.shiftLeft 915672 64) 6998602668566408051
def frontNat323 : ℕ := Nat.lor (Nat.shiftLeft frontNat322 64) 9655717618337849385
def frontNat324 : ℕ := Nat.lor (Nat.shiftLeft frontNat322 64) 9677114526935687209
def frontW44 : W := ⟨18446744069431296255, frontNat319, frontNat321, frontNat323, frontNat324, 0, 0, 0⟩
def frontNat325 : ℕ := Nat.lor (Nat.shiftLeft 6597875073024 64) 35888194827605120
def frontNat326 : ℕ := Nat.lor (Nat.shiftLeft 3278689 64) 2206068111025640472
def frontNat327 : ℕ := Nat.lor (Nat.shiftLeft frontNat326 64) 13933153317864920276
def frontW45 : W := ⟨225176545447116, frontNat325, frontNat327, 9851626333405184, frontNat265, 68719476736, 0, 68719476736⟩
def frontNat328 : ℕ := Nat.lor (Nat.shiftLeft 8357880 64) 2242731041775189119
def frontNat329 : ℕ := Nat.lor (Nat.shiftLeft frontNat328 64) 16176929861514097910
def frontNat330 : ℕ := Nat.lor (Nat.shiftLeft 8349687 64) 11520199016359853310
def frontNat331 : ℕ := Nat.lor (Nat.shiftLeft frontNat330 64) 18158179446022862582
def frontNat332 : ℕ := Nat.lor (Nat.shiftLeft 32776 64) 34359738369
def frontNat333 : ℕ := Nat.lor (Nat.shiftLeft frontNat332 64) 334251534843904
def frontW46 : W := ⟨14757451553104003071, frontNat329, frontNat331, frontNat333, frontNat258, 0, 266240, 266240⟩
def frontNat334 : ℕ := Nat.lor (Nat.shiftLeft 4194304 64) 8779982700544
def frontNat335 : ℕ := Nat.lor (Nat.shiftLeft frontNat334 64) 36020138353644674
def frontNat336 : ℕ := Nat.lor (Nat.shiftLeft 4194304 64) 3006808457216
def frontNat337 : ℕ := Nat.lor (Nat.shiftLeft frontNat336 64) 18005671120229378
def frontW47 : W := ⟨264913582878960, frontNat335, frontNat145, frontNat337, frontNat295, 0, 0, 0⟩
def frontNat338 : ℕ := Nat.lor (Nat.shiftLeft 8386560 64) 2296844606051483520
def frontNat339 : ℕ := Nat.lor (Nat.shiftLeft frontNat338 64) 36028797016727007
def frontNat340 : ℕ := Nat.lor (Nat.shiftLeft 8124263 64) 16140892268402106076
def frontNat341 : ℕ := Nat.lor (Nat.shiftLeft frontNat340 64) 18158493906348400607
def frontNat342 : ℕ := Nat.lor (Nat.shiftLeft 264192 64) 532736
def frontNat343 : ℕ := Nat.lor (Nat.shiftLeft frontNat342 64) 19791209299968
def frontNat344 : ℕ := Nat.lor (Nat.shiftLeft 266087 64) 13844047662351688028
def frontNat345 : ℕ := Nat.lor (Nat.shiftLeft frontNat344 64) 18122504691750273536
def frontW48 : W := ⟨17361658038237331455, frontNat339, frontNat341, frontNat343, frontNat345, 0, 1073745920, 1073745920⟩
def frontNat346 : ℕ := Nat.lor (Nat.shiftLeft 8795019280384 64) 36028659585537108
def frontNat347 : ℕ := Nat.lor (Nat.shiftLeft 2230117 64) 10380805280186269712
def frontNat348 : ℕ := Nat.lor (Nat.shiftLeft frontNat347 64) 9391357089867387988
def frontNat349 : ℕ := Nat.lor (Nat.shiftLeft 656056254464 64) 12158811897856000
def frontW49 : W := ⟨280375465148160, frontNat346, frontNat348, frontNat349, frontNat317, 0, 0, 0⟩
def frontNat350 : ℕ := Nat.lor (Nat.shiftLeft 8388607 64) 16140909860588847104
def frontNat351 : ℕ := Nat.lor (Nat.shiftLeft frontNat350 64) 36028797010410966
def frontNat352 : ℕ := Nat.lor (Nat.shiftLeft 8388607 64) 18446744073709551615
def frontNat353 : ℕ := Nat.lor (Nat.shiftLeft frontNat352 64) 18446744073709551615
def frontNat354 : ℕ := Nat.lor (Nat.shiftLeft 2305834213120704511 64) 18410715276699140649
def frontW50 : W := ⟨18374967954631622655, frontNat351, frontNat353, 0, frontNat354, 0, 1073745984, 1073745984⟩
def frontNat355 : ℕ := Nat.lor (Nat.shiftLeft 8796088827904 64) 128
def frontNat356 : ℕ := Nat.lor (Nat.shiftLeft 51560579072 64) 0
def frontNat357 : ℕ := Nat.lor (Nat.shiftLeft 3278631 64) 11448132712150335488
def frontNat358 : ℕ := Nat.lor (Nat.shiftLeft frontNat357 64) 19144800622379008
def frontW51 : W := ⟨281470681743360, frontNat355, frontNat51, frontNat356, frontNat358, 16777216, 0, 16777216⟩
def frontNat359 : ℕ := Nat.lor (Nat.shiftLeft 8388607 64) 18446744073705357312
def frontNat360 : ℕ := Nat.lor (Nat.shiftLeft frontNat359 64) 36028797018240214
def frontNat361 : ℕ := Nat.lor (Nat.shiftLeft 915608 64) 6998602651386511360
def frontNat362 : ℕ := Nat.lor (Nat.shiftLeft frontNat361 64) 9906599775707136
def frontNat363 : ℕ := Nat.lor (Nat.shiftLeft 915608 64) 6998602651386549404
def frontNat364 : ℕ := Nat.lor (Nat.shiftLeft frontNat363 64) 18132391500314583552
def frontW52 : W := ⟨18446744069414649855, frontNat360, frontNat213, frontNat362, frontNat364, 0, 4096, 4096⟩
def frontNat365 : ℕ := Nat.lor (Nat.shiftLeft 31871 64) 16176789259323462688
def frontNat366 : ℕ := Nat.lor (Nat.shiftLeft 876752 64) 72057594040974458
def frontNat367 : ℕ := Nat.lor (Nat.shiftLeft frontNat366 64) 13923585264604247156
def frontNat368 : ℕ := Nat.lor (Nat.shiftLeft 5 64) 2325264887837884416
def frontW53 : W := ⟨3435973836, frontNat365, frontNat367, frontNat368, frontNat281, 68719476736, 0, 68719476736⟩
def frontNat369 : ℕ := Nat.lor (Nat.shiftLeft 8357880 64) 2242728843565596671
def frontNat370 : ℕ := Nat.lor (Nat.shiftLeft frontNat369 64) 18446744073709551615
def frontNat371 : ℕ := Nat.lor (Nat.shiftLeft 8388601 64) 9204670779617181695
def frontNat372 : ℕ := Nat.lor (Nat.shiftLeft frontNat371 64) 18446739674589298687
def frontNat373 : ℕ := Nat.lor (Nat.shiftLeft 633318697598976 64) 4399120252928
def frontW54 : W := ⟨14757395259826634751, frontNat370, frontNat372, frontNat373, frontNat273, 0, 17039360, 17039360⟩
def frontNat374 : ℕ := Nat.lor (Nat.shiftLeft 4194304 64) 3702656
def frontNat375 : ℕ := Nat.lor (Nat.shiftLeft frontNat374 64) 36020138354236683
def frontNat376 : ℕ := Nat.lor (Nat.shiftLeft 4194304 64) 537984
def frontNat377 : ℕ := Nat.lor (Nat.shiftLeft frontNat376 64) 26133329795634178
def frontW55 : W := ⟨4042322160, frontNat375, frontNat130, frontNat377, frontNat303, 0, 0, 0⟩
def frontNat378 : ℕ := Nat.lor (Nat.shiftLeft 8386560 64) 2296844589945847807
def frontNat379 : ℕ := Nat.lor (Nat.shiftLeft frontNat378 64) 18446744073707446271
def frontNat380 : ℕ := Nat.lor (Nat.shiftLeft 8387800 64) 8910386483584565247
def frontNat381 : ℕ := Nat.lor (Nat.shiftLeft frontNat380 64) 18445613740320620543
def frontNat382 : ℕ := Nat.lor (Nat.shiftLeft 306247729909071872 64) 1130333386833920
def frontNat383 : ℕ := Nat.lor (Nat.shiftLeft 1240 64) 7226037353456861184
def frontNat384 : ℕ := Nat.lor (Nat.shiftLeft frontNat383 64) 1130333386842112
def frontW56 : W := ⟨17361641481391046655, frontNat379, frontNat381, frontNat382, frontNat384, 0, 1090519040, 1090519040⟩
def frontNat385 : ℕ := Nat.lor (Nat.shiftLeft 4161536 64) 36028659586129236
def frontNat386 : ℕ := Nat.lor (Nat.shiftLeft 915672 64) 6998602668570569587
def frontNat387 : ℕ := Nat.lor (Nat.shiftLeft frontNat386 64) 9670349369326140797
def frontW57 : W := ⟨4278255360, frontNat385, frontNat387, 21396908597837824, frontNat324, 0, 0, 0⟩
def frontNat388 : ℕ := Nat.lor (Nat.shiftLeft 8388607 64) 16140909859519332351
def frontNat389 : ℕ := Nat.lor (Nat.shiftLeft frontNat388 64) 18446744073701130111
def frontNat390 : ℕ := Nat.lor (Nat.shiftLeft 7340029 64) 17379407931597914111
def frontNat391 : ℕ := Nat.lor (Nat.shiftLeft frontNat390 64) 18446743969556561791
def frontNat392 : ℕ := Nat.lor (Nat.shiftLeft frontNat36 64) 104152956928
def frontNat393 : ℕ := Nat.lor (Nat.shiftLeft 1048578 64) 1238499315471613952
def frontNat394 : ℕ := Nat.lor (Nat.shiftLeft frontNat393 64) 104161345536
def frontW58 : W := ⟨18374966859431673855, frontNat389, frontNat391, frontNat392, frontNat394, 0, 1090519104, 1090519104⟩
def frontNat395 : ℕ := Nat.lor (Nat.shiftLeft 4194303 64) 18410715276691311401
def frontNat396 : ℕ := Nat.lor (Nat.shiftLeft 38044 64) 18122484900538876416
def frontW59 : W := ⟨4294901760, frontNat395, frontNat43, frontNat396, frontNat364, 4096, 0, 4096⟩
def frontNat397 : ℕ := Nat.lor (Nat.shiftLeft 8388607 64) 18446735277620723711
def frontNat398 : ℕ := Nat.lor (Nat.shiftLeft frontNat397 64) 18446744073709551487
def frontNat399 : ℕ := Nat.lor (Nat.shiftLeft 3278631 64) 11448132660589756416
def frontNat400 : ℕ := Nat.lor (Nat.shiftLeft frontNat399 64) 19144800622379008
def frontW60 : W := ⟨18446462603027808255, frontNat398, frontNat218, frontNat400, frontNat358, 0, 16777216, 16777216⟩
def p18446744073709551615_cert_k0_computed : List St := (p18446744073709551615_root).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 11)
def p18446744073709551615_cert_k0 : List St := [⟨13889313184910721216, 2372491950240, [frontW0, frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨18229723555195321596, 2440137423008, [frontW7, frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨14699973487531969536, 2372491950176, [frontW8, frontW1, frontW4, frontW3, frontW2, frontW5, frontW6]⟩, ⟨18432388630850633676, 2440137422880, [frontW9, frontW1, frontW4, frontW3, frontW2, frontW5, frontW6]⟩, ⟨14757170082422194176, 2373565683872, [frontW10, frontW1, frontW5, frontW3, frontW2, frontW4, frontW6]⟩, ⟨18446687779573189836, 2442284902560, [frontW11, frontW1, frontW5, frontW3, frontW2, frontW4, frontW6]⟩, ⟨14757395255531667456, 2373532137632, [frontW12, frontW1, frontW6, frontW3, frontW2, frontW4, frontW5]⟩, ⟨18446744072850558156, 2442268129440, [frontW13, frontW1, frontW6, frontW3, frontW2, frontW4, frontW5]⟩, ⟨17294086455919964160, 2508857423968, [frontW14, frontW2, frontW4, frontW3, frontW1, frontW5, frontW6]⟩, ⟨18442521884633399280, 2508857423904, [frontW15, frontW2, frontW4, frontW3, frontW1, frontW5, frontW6]⟩, ⟨17361376567555522560, 2509931157664, [frontW16, frontW2, frontW5, frontW3, frontW1, frontW4, frontW6]⟩, ⟨18446727516610621680, 2509931161760, [frontW17, frontW5, frontW3, frontW1, frontW4, frontW6]⟩, ⟨18446727516610621680, 2508857419936, [frontW17, frontW2, frontW5, frontW3, frontW1, frontW4, frontW6]⟩, ⟨17361641477096079360, 2509897611424, [frontW18, frontW2, frontW6, frontW3, frontW1, frontW4, frontW5]⟩, ⟨18446744073456906480, 2508840646816, [frontW19, frontW2, frontW6, frontW3, frontW1, frontW4, frontW5]⟩, ⟨18374686483949813760, 2509931157600, [frontW20, frontW4, frontW5, frontW3, frontW1, frontW2, frontW6]⟩, ⟨18446742978492890880, 2508857419808, [frontW21, frontW4, frontW5, frontW3, frontW1, frontW2, frontW6]⟩, ⟨18374966855136706560, 2509897611360, [frontW22, frontW4, frontW6, frontW3, frontW1, frontW2, frontW5]⟩, ⟨18446744073692839680, 2508840646688, [frontW23, frontW4, frontW6, frontW3, frontW1, frontW2, frontW5]⟩, ⟨18446462598732840960, 2510971345056, [frontW24, frontW5, frontW6, frontW3, frontW1, frontW2, frontW4]⟩, ⟨18446744073709486080, 2510988126368, [frontW25, frontW5, frontW6, frontW3, frontW1, frontW2, frontW4]⟩, ⟨3689348814741910323, 2442285168800, [frontW26, frontW3, frontW2, frontW4, frontW5, frontW6]⟩, ⟨3689348814741910323, 2373565429920, [frontW26, frontW1, frontW3, frontW2, frontW4, frontW5, frontW6]⟩, ⟨1085102592571150095, 2509931165856, [frontW27, frontW3, frontW1, frontW4, frontW5, frontW6]⟩, ⟨1085102592571150095, 2508857424032, [frontW27, frontW2, frontW3, frontW1, frontW4, frontW5, frontW6]⟩, ⟨71777214294589695, 2509931165792, [frontW28, frontW3, frontW1, frontW2, frontW5, frontW6]⟩, ⟨71777214294589695, 2508857423904, [frontW28, frontW4, frontW3, frontW1, frontW2, frontW5, frontW6]⟩, ⟨281470681808895, 2511004903584, [frontW29, frontW3, frontW1, frontW2, frontW4, frontW6]⟩, ⟨281470681808895, 2511004899488, [frontW29, frontW5, frontW3, frontW1, frontW2, frontW4, frontW6]⟩, ⟨4294967295, 2510988130464, [frontW30, frontW3, frontW1, frontW2, frontW4, frontW5]⟩, ⟨4294967295, 2510971353248, [frontW30, frontW6, frontW3, frontW1, frontW2, frontW4, frontW5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_k0_eq : p18446744073709551615_cert_k0_computed = p18446744073709551615_cert_k0 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p0 : ((p18446744073709551615_cert_k0).take 2).all (p18446744073709551615_f 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p2 : (((p18446744073709551615_cert_k0).drop 2).take 1).all (p18446744073709551615_f 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p3 : (((p18446744073709551615_cert_k0).drop 3).take 2).all (p18446744073709551615_f 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p5 : (((p18446744073709551615_cert_k0).drop 5).take 1).all (p18446744073709551615_f 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p6 : (((p18446744073709551615_cert_k0).drop 6).take 1).all (p18446744073709551615_f 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p7 : (((p18446744073709551615_cert_k0).drop 7).take 2).all (p18446744073709551615_f 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p9 : (((p18446744073709551615_cert_k0).drop 9).take 2).all (p18446744073709551615_f 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p11 : (((p18446744073709551615_cert_k0).drop 11).take 4).all (p18446744073709551615_f 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p15 : (((p18446744073709551615_cert_k0).drop 15).take 3).all (p18446744073709551615_f 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p18 : (((p18446744073709551615_cert_k0).drop 18).take 2).all (p18446744073709551615_f 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p20 : (((p18446744073709551615_cert_k0).drop 20).take 1).all (p18446744073709551615_f 11) = true := by decide +kernel
def p18446744073709551615_cert_s0_k21_computed : List St := (((p18446744073709551615_cert_k0).drop 21).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k21 : List St := [⟨3472328296227680304, 2372491425952, [frontW31, frontW26, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨17578661999652631539, 2302698469536, [frontW32, frontW26, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨3674993371882992384, 2372491425888, [frontW33, frontW26, frontW4, frontW3, frontW2, frontW5, frontW6]⟩, ⟨18389322302273879859, 2302698469408, [frontW34, frontW26, frontW4, frontW3, frontW2, frontW5, frontW6]⟩, ⟨3689292520605548544, 2373565159584, [frontW35, frontW26, frontW5, frontW3, frontW2, frontW4, frontW6]⟩, ⟨18446518897164104499, 2304845949088, [frontW36, frontW26, frontW5, frontW3, frontW2, frontW4, frontW6]⟩, ⟨3689348813882916864, 2373531613344, [frontW37, frontW26, frontW6, frontW3, frontW2, frontW4, frontW5]⟩, ⟨18446744070273577779, 2304829175968, [frontW38, frontW26, frontW6, frontW3, frontW2, frontW4, frontW5]⟩, ⟨17294086455919964160, 2440137685088, [frontW14, frontW2, frontW4, frontW26, frontW3, frontW5, frontW6]⟩, ⟨18442521884633399280, 2440137685024, [frontW15, frontW2, frontW4, frontW26, frontW3, frontW5, frontW6]⟩, ⟨17361376567555522560, 2441211418784, [frontW16, frontW2, frontW5, frontW26, frontW3, frontW4, frontW6]⟩, ⟨18446727516610621680, 2441211422880, [frontW17, frontW5, frontW26, frontW3, frontW4, frontW6]⟩, ⟨18446727516610621680, 2440137681056, [frontW17, frontW2, frontW5, frontW26, frontW3, frontW4, frontW6]⟩, ⟨17361641477096079360, 2441177872544, [frontW18, frontW2, frontW6, frontW26, frontW3, frontW4, frontW5]⟩, ⟨18446744073456906480, 2440120907936, [frontW19, frontW2, frontW6, frontW26, frontW3, frontW4, frontW5]⟩, ⟨18374686483949813760, 2441211418720, [frontW20, frontW4, frontW5, frontW26, frontW3, frontW2, frontW6]⟩, ⟨18446742978492890880, 2440137680928, [frontW21, frontW4, frontW5, frontW26, frontW3, frontW2, frontW6]⟩, ⟨18374966855136706560, 2441177872480, [frontW22, frontW4, frontW6, frontW26, frontW3, frontW2, frontW5]⟩, ⟨18446744073692839680, 2440120907808, [frontW23, frontW4, frontW6, frontW26, frontW3, frontW2, frontW5]⟩, ⟨18446462598732840960, 2442251606176, [frontW24, frontW5, frontW6, frontW26, frontW3, frontW2, frontW4]⟩, ⟨18446744073709486080, 2442268387488, [frontW25, frontW5, frontW6, frontW26, frontW3, frontW2, frontW4]⟩, ⟨14757395258967641292, 2373565429920, [frontW1, frontW3, frontW2, frontW4, frontW5, frontW6]⟩, ⟨14757395258967641292, 2304845691040, [frontW1, frontW26, frontW3, frontW2, frontW4, frontW5, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k21_eq : p18446744073709551615_cert_s0_k21_computed = p18446744073709551615_cert_s0_k21 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s21_p0 : ((p18446744073709551615_cert_s0_k21).take 11).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s21_p11 : (((p18446744073709551615_cert_s0_k21).drop 11).take 11).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s21_p22 : ((p18446744073709551615_cert_s0_k21).drop 22).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s21 : (p18446744073709551615_cert_s0_k21).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k21 (p18446744073709551615_f 10) 11 p18446744073709551615_cert_s0_s21_p0 (all_next p18446744073709551615_cert_s0_k21 (p18446744073709551615_f 10) 11 11 p18446744073709551615_cert_s0_s21_p11 (p18446744073709551615_cert_s0_s21_p22))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p21 : (((p18446744073709551615_cert_k0).drop 21).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 18446588424681943792 155649027607823 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 21).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k21_eq p18446744073709551615_cert_s0_s21)
def p18446744073709551615_cert_s0_k22_computed : List St := (((p18446744073709551615_cert_k0).drop 22).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k22 : List St := [⟨3472328296227680304, 2372491425952, [frontW31, frontW2, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨17578661999652631539, 2302698469536, [frontW32, frontW2, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨17578661999652631539, 2233978730656, [frontW32, frontW26, frontW2, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨3674993371882992384, 2372491425888, [frontW33, frontW4, frontW1, frontW3, frontW2, frontW5, frontW6]⟩, ⟨18389322302273879859, 2302698469408, [frontW34, frontW4, frontW1, frontW3, frontW2, frontW5, frontW6]⟩, ⟨18389322302273879859, 2233978730528, [frontW34, frontW26, frontW4, frontW1, frontW3, frontW2, frontW5, frontW6]⟩, ⟨3689292520605548544, 2373565159584, [frontW35, frontW5, frontW1, frontW3, frontW2, frontW4, frontW6]⟩, ⟨18446518897164104499, 2304845949088, [frontW36, frontW5, frontW1, frontW3, frontW2, frontW4, frontW6]⟩, ⟨18446518897164104499, 2236126210208, [frontW36, frontW26, frontW5, frontW1, frontW3, frontW2, frontW4, frontW6]⟩, ⟨3689348813882916864, 2373531613344, [frontW37, frontW6, frontW1, frontW3, frontW2, frontW4, frontW5]⟩, ⟨18446744070273577779, 2304829175968, [frontW38, frontW6, frontW1, frontW3, frontW2, frontW4, frontW5]⟩, ⟨18446744070273577779, 2236109437088, [frontW38, frontW26, frontW6, frontW1, frontW3, frontW2, frontW4, frontW5]⟩, ⟨13889313184910721216, 2303772211360, [frontW0, frontW2, frontW26, frontW3, frontW4, frontW5, frontW6]⟩, ⟨13889313184910721216, 2235052472480, [frontW0, frontW1, frontW2, frontW26, frontW3, frontW4, frontW5, frontW6]⟩, ⟨18229723555195321596, 2371417684128, [frontW7, frontW2, frontW26, frontW3, frontW4, frontW5, frontW6]⟩, ⟨14699973487531969536, 2303772211296, [frontW8, frontW4, frontW26, frontW3, frontW2, frontW5, frontW6]⟩, ⟨14699973487531969536, 2235052472416, [frontW8, frontW1, frontW4, frontW26, frontW3, frontW2, frontW5, frontW6]⟩, ⟨18432388630850633676, 2371417684000, [frontW9, frontW4, frontW26, frontW3, frontW2, frontW5, frontW6]⟩, ⟨14757170082422194176, 2304845944992, [frontW10, frontW5, frontW26, frontW3, frontW2, frontW4, frontW6]⟩, ⟨14757170082422194176, 2236126206112, [frontW10, frontW1, frontW5, frontW26, frontW3, frontW2, frontW4, frontW6]⟩, ⟨18446687779573189836, 2373565163680, [frontW11, frontW5, frontW26, frontW3, frontW2, frontW4, frontW6]⟩, ⟨14757395255531667456, 2304812398752, [frontW12, frontW6, frontW26, frontW3, frontW2, frontW4, frontW5]⟩, ⟨14757395255531667456, 2236092659872, [frontW12, frontW1, frontW6, frontW26, frontW3, frontW2, frontW4, frontW5]⟩, ⟨18446744072850558156, 2373548390560, [frontW13, frontW6, frontW26, frontW3, frontW2, frontW4, frontW5]⟩, ⟨17294086455919964160, 2371417946208, [frontW14, frontW2, frontW4, frontW26, frontW1, frontW3, frontW5, frontW6]⟩, ⟨18442521884633399280, 2371417946144, [frontW15, frontW2, frontW4, frontW26, frontW1, frontW3, frontW5, frontW6]⟩, ⟨17361376567555522560, 2372491679904, [frontW16, frontW2, frontW5, frontW26, frontW1, frontW3, frontW4, frontW6]⟩, ⟨18446727516610621680, 2372491684000, [frontW17, frontW5, frontW26, frontW1, frontW3, frontW4, frontW6]⟩, ⟨18446727516610621680, 2371417942176, [frontW17, frontW2, frontW5, frontW26, frontW1, frontW3, frontW4, frontW6]⟩, ⟨17361641477096079360, 2372458133664, [frontW18, frontW2, frontW6, frontW26, frontW1, frontW3, frontW4, frontW5]⟩, ⟨18446744073456906480, 2371401169056, [frontW19, frontW2, frontW6, frontW26, frontW1, frontW3, frontW4, frontW5]⟩, ⟨18374686483949813760, 2372491679840, [frontW20, frontW4, frontW5, frontW26, frontW1, frontW3, frontW2, frontW6]⟩, ⟨18446742978492890880, 2371417942048, [frontW21, frontW4, frontW5, frontW26, frontW1, frontW3, frontW2, frontW6]⟩, ⟨18374966855136706560, 2372458133600, [frontW22, frontW4, frontW6, frontW26, frontW1, frontW3, frontW2, frontW5]⟩, ⟨18446744073692839680, 2371401168928, [frontW23, frontW4, frontW6, frontW26, frontW1, frontW3, frontW2, frontW5]⟩, ⟨18446462598732840960, 2373531867296, [frontW24, frontW5, frontW6, frontW26, frontW1, frontW3, frontW2, frontW4]⟩, ⟨18446744073709486080, 2373548648608, [frontW25, frontW5, frontW6, frontW26, frontW1, frontW3, frontW2, frontW4]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k22_eq : p18446744073709551615_cert_s0_k22_computed = p18446744073709551615_cert_s0_k22 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s22_p0 : ((p18446744073709551615_cert_s0_k22).take 20).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s22_p20 : (((p18446744073709551615_cert_s0_k22).drop 20).take 14).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s22_p34 : ((p18446744073709551615_cert_s0_k22).drop 34).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s22 : (p18446744073709551615_cert_s0_k22).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k22 (p18446744073709551615_f 10) 20 p18446744073709551615_cert_s0_s22_p0 (all_next p18446744073709551615_cert_s0_k22 (p18446744073709551615_f 10) 20 14 p18446744073709551615_cert_s0_s22_p20 (p18446744073709551615_cert_s0_s22_p34))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p22 : (((p18446744073709551615_cert_k0).drop 22).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 18446588424681943792 155649027607823 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 22).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k22_eq p18446744073709551615_cert_s0_s22)
def p18446744073709551615_cert_s0_k23_computed : List St := (((p18446744073709551615_cert_k0).drop 23).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k23 : List St := [⟨14974415777481871311, 2440137423008, [frontW39, frontW27, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨18446479160126672655, 2509931161760, [frontW40, frontW5, frontW3, frontW1, frontW4, frontW6]⟩, ⟨18446479160126672655, 2508857419936, [frontW40, frontW27, frontW5, frontW3, frontW1, frontW4, frontW6]⟩, ⟨18446744069667229455, 2508840646816, [frontW41, frontW27, frontW6, frontW3, frontW1, frontW4, frontW5]⟩, ⟨14699973487531969536, 2371418208352, [frontW8, frontW1, frontW4, frontW27, frontW3, frontW5, frontW6]⟩, ⟨14757170082422194176, 2372491942048, [frontW10, frontW1, frontW5, frontW27, frontW3, frontW4, frontW6]⟩, ⟨18446687779573189836, 2441211160736, [frontW11, frontW1, frontW5, frontW27, frontW3, frontW4, frontW6]⟩, ⟨14757395255531667456, 2372458395808, [frontW12, frontW1, frontW6, frontW27, frontW3, frontW4, frontW5]⟩, ⟨18446744072850558156, 2441194387616, [frontW13, frontW1, frontW6, frontW27, frontW3, frontW4, frontW5]⟩, ⟨18374686483949813760, 2508857415776, [frontW20, frontW4, frontW5, frontW27, frontW3, frontW1, frontW6]⟩, ⟨18374966855136706560, 2508823869536, [frontW22, frontW4, frontW6, frontW27, frontW3, frontW1, frontW5]⟩, ⟨18446462598732840960, 2509897603232, [frontW24, frontW5, frontW6, frontW27, frontW3, frontW1, frontW4]⟩, ⟨18446744073709486080, 2509914384544, [frontW25, frontW5, frontW6, frontW27, frontW3, frontW1, frontW4]⟩, ⟨17361641481138401520, 2508857424032, [frontW2, frontW3, frontW1, frontW4, frontW5, frontW6]⟩, ⟨3689348814741910323, 2441211426976, [frontW26, frontW27, frontW3, frontW4, frontW5, frontW6]⟩, ⟨3689348814741910323, 2372491688096, [frontW26, frontW1, frontW27, frontW3, frontW4, frontW5, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k23_eq : p18446744073709551615_cert_s0_k23_computed = p18446744073709551615_cert_s0_k23 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s23_p0 : ((p18446744073709551615_cert_s0_k23).take 13).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s23_p13 : ((p18446744073709551615_cert_s0_k23).drop 13).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s23 : (p18446744073709551615_cert_s0_k23).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k23 (p18446744073709551615_f 10) 13 p18446744073709551615_cert_s0_s23_p0 (p18446744073709551615_cert_s0_s23_p13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p23 : (((p18446744073709551615_cert_k0).drop 23).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 18446588424681943792 155649027607823 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 23).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k23_eq p18446744073709551615_cert_s0_s23)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p24 : (((p18446744073709551615_cert_k0).drop 24).take 1).all (p18446744073709551615_f 11) = true := by decide +kernel
def p18446744073709551615_cert_s0_k25_computed : List St := (((p18446744073709551615_cert_k0).drop 25).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k25 : List St := [⟨14771750701826559231, 2440137422880, [frontW42, frontW28, frontW1, frontW3, frontW2, frontW5, frontW6]⟩, ⟨18446463698244403455, 2508857419808, [frontW43, frontW28, frontW5, frontW3, frontW1, frontW2, frontW6]⟩, ⟨18446744069431296255, 2508840646688, [frontW44, frontW28, frontW6, frontW3, frontW1, frontW2, frontW5]⟩, ⟨13889313184910721216, 2371418208352, [frontW0, frontW1, frontW2, frontW28, frontW3, frontW5, frontW6]⟩, ⟨14757170082422194176, 2372491941984, [frontW10, frontW1, frontW5, frontW28, frontW3, frontW2, frontW6]⟩, ⟨18446687779573189836, 2441211160672, [frontW11, frontW1, frontW5, frontW28, frontW3, frontW2, frontW6]⟩, ⟨14757395255531667456, 2372458395744, [frontW12, frontW1, frontW6, frontW28, frontW3, frontW2, frontW5]⟩, ⟨18446744072850558156, 2441194387552, [frontW13, frontW1, frontW6, frontW28, frontW3, frontW2, frontW5]⟩, ⟨17361376567555522560, 2508857415776, [frontW16, frontW2, frontW5, frontW28, frontW3, frontW1, frontW6]⟩, ⟨18446727516610621680, 2508857419872, [frontW17, frontW5, frontW28, frontW3, frontW1, frontW6]⟩, ⟨17361641477096079360, 2508823869536, [frontW18, frontW2, frontW6, frontW28, frontW3, frontW1, frontW5]⟩, ⟨18446462598732840960, 2509897603168, [frontW24, frontW5, frontW6, frontW28, frontW3, frontW1, frontW2]⟩, ⟨18446744073709486080, 2509914384480, [frontW25, frontW5, frontW6, frontW28, frontW3, frontW1, frontW2]⟩, ⟨18374966859414961920, 2508857423904, [frontW4, frontW3, frontW1, frontW2, frontW5, frontW6]⟩, ⟨3689348814741910323, 2441211426912, [frontW26, frontW28, frontW3, frontW2, frontW5, frontW6]⟩, ⟨3689348814741910323, 2372491688032, [frontW26, frontW1, frontW28, frontW3, frontW2, frontW5, frontW6]⟩, ⟨1085102592571150095, 2508857423968, [frontW27, frontW28, frontW3, frontW1, frontW5, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k25_eq : p18446744073709551615_cert_s0_k25_computed = p18446744073709551615_cert_s0_k25 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s25_p0 : ((p18446744073709551615_cert_s0_k25).take 15).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s25_p15 : ((p18446744073709551615_cert_s0_k25).drop 15).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s25 : (p18446744073709551615_cert_s0_k25).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k25 (p18446744073709551615_f 10) 15 p18446744073709551615_cert_s0_s25_p0 (p18446744073709551615_cert_s0_s25_p15)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p25 : (((p18446744073709551615_cert_k0).drop 25).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 18446588424681943792 155649027607823 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 25).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k25_eq p18446744073709551615_cert_s0_s25)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p26 : (((p18446744073709551615_cert_k0).drop 26).take 1).all (p18446744073709551615_f 11) = true := by decide +kernel
def p18446744073709551615_cert_s0_k27_computed : List St := (((p18446744073709551615_cert_k0).drop 27).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k27 : List St := [⟨225176545447116, 2373565683872, [frontW45, frontW29, frontW1, frontW3, frontW2, frontW4, frontW6]⟩, ⟨14757451553104003071, 2442284894368, [frontW46, frontW29, frontW1, frontW3, frontW2, frontW4, frontW6]⟩, ⟨264913582878960, 2511004899488, [frontW47, frontW29, frontW3, frontW1, frontW4, frontW6]⟩, ⟨264913582878960, 2509931157664, [frontW47, frontW29, frontW2, frontW3, frontW1, frontW4, frontW6]⟩, ⟨17361658038237331455, 2508857411744, [frontW48, frontW29, frontW2, frontW3, frontW1, frontW4, frontW6]⟩, ⟨280375465148160, 2509931157600, [frontW49, frontW29, frontW4, frontW3, frontW1, frontW2, frontW6]⟩, ⟨18374967954631622655, 2508857411616, [frontW50, frontW29, frontW4, frontW3, frontW1, frontW2, frontW6]⟩, ⟨281470681743360, 2510971345056, [frontW51, frontW29, frontW6, frontW3, frontW1, frontW2, frontW4]⟩, ⟨18446744069414649855, 2510988118176, [frontW52, frontW29, frontW6, frontW3, frontW1, frontW2, frontW4]⟩, ⟨13889313184910721216, 2372491946144, [frontW0, frontW1, frontW2, frontW29, frontW3, frontW4, frontW6]⟩, ⟨18229723555195321596, 2440137418912, [frontW7, frontW1, frontW2, frontW29, frontW3, frontW4, frontW6]⟩, ⟨14699973487531969536, 2372491946080, [frontW8, frontW1, frontW4, frontW29, frontW3, frontW2, frontW6]⟩, ⟨18432388630850633676, 2440137418784, [frontW9, frontW1, frontW4, frontW29, frontW3, frontW2, frontW6]⟩, ⟨14757395255531667456, 2373532133536, [frontW12, frontW1, frontW6, frontW29, frontW3, frontW2, frontW4]⟩, ⟨18446744072850558156, 2442268125344, [frontW13, frontW1, frontW6, frontW29, frontW3, frontW2, frontW4]⟩, ⟨17294086455919964160, 2508857419872, [frontW14, frontW2, frontW4, frontW29, frontW3, frontW1, frontW6]⟩, ⟨18442521884633399280, 2508857419808, [frontW15, frontW2, frontW4, frontW29, frontW3, frontW1, frontW6]⟩, ⟨17361641477096079360, 2509897607328, [frontW18, frontW2, frontW6, frontW29, frontW3, frontW1, frontW4]⟩, ⟨18446744073456906480, 2508840642720, [frontW19, frontW2, frontW6, frontW29, frontW3, frontW1, frontW4]⟩, ⟨18374966855136706560, 2509897607264, [frontW22, frontW4, frontW6, frontW29, frontW3, frontW1, frontW2]⟩, ⟨18446744073692839680, 2508840642592, [frontW23, frontW4, frontW6, frontW29, frontW3, frontW1, frontW2]⟩, ⟨18446462603027742720, 2511004899488, [frontW5, frontW3, frontW1, frontW2, frontW4, frontW6]⟩, ⟨18446462603027742720, 2511004895392, [frontW5, frontW29, frontW3, frontW1, frontW2, frontW4, frontW6]⟩, ⟨3689348814741910323, 2442285164704, [frontW26, frontW29, frontW3, frontW2, frontW4, frontW6]⟩, ⟨3689348814741910323, 2373565425824, [frontW26, frontW1, frontW29, frontW3, frontW2, frontW4, frontW6]⟩, ⟨1085102592571150095, 2509931161760, [frontW27, frontW29, frontW3, frontW1, frontW4, frontW6]⟩, ⟨1085102592571150095, 2508857419936, [frontW27, frontW2, frontW29, frontW3, frontW1, frontW4, frontW6]⟩, ⟨71777214294589695, 2509931161696, [frontW28, frontW29, frontW3, frontW1, frontW2, frontW6]⟩, ⟨71777214294589695, 2508857419808, [frontW28, frontW4, frontW29, frontW3, frontW1, frontW2, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k27_eq : p18446744073709551615_cert_s0_k27_computed = p18446744073709551615_cert_s0_k27 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s27_p0 : ((p18446744073709551615_cert_s0_k27).take 8).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s27_p8 : (((p18446744073709551615_cert_s0_k27).drop 8).take 16).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s27_p24 : ((p18446744073709551615_cert_s0_k27).drop 24).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s27 : (p18446744073709551615_cert_s0_k27).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k27 (p18446744073709551615_f 10) 8 p18446744073709551615_cert_s0_s27_p0 (all_next p18446744073709551615_cert_s0_k27 (p18446744073709551615_f 10) 8 16 p18446744073709551615_cert_s0_s27_p8 (p18446744073709551615_cert_s0_s27_p24))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p27 : (((p18446744073709551615_cert_k0).drop 27).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 18446588424681943792 155649027607823 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 27).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k27_eq p18446744073709551615_cert_s0_s27)
def p18446744073709551615_cert_s0_k28_computed : List St := (((p18446744073709551615_cert_k0).drop 28).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k28 : List St := [⟨225176545447116, 2373565683872, [frontW45, frontW1, frontW5, frontW3, frontW2, frontW4, frontW6]⟩, ⟨225176545447116, 2373565679776, [frontW45, frontW29, frontW1, frontW5, frontW3, frontW2, frontW4, frontW6]⟩, ⟨14757451553104003071, 2442284894368, [frontW46, frontW1, frontW5, frontW3, frontW2, frontW4, frontW6]⟩, ⟨264913582878960, 2511004899488, [frontW47, frontW5, frontW3, frontW1, frontW4, frontW6]⟩, ⟨264913582878960, 2511004895392, [frontW47, frontW29, frontW5, frontW3, frontW1, frontW4, frontW6]⟩, ⟨264913582878960, 2509931157664, [frontW47, frontW2, frontW5, frontW3, frontW1, frontW4, frontW6]⟩, ⟨264913582878960, 2509931153568, [frontW47, frontW29, frontW2, frontW5, frontW3, frontW1, frontW4, frontW6]⟩, ⟨17361658038237331455, 2508857411744, [frontW48, frontW2, frontW5, frontW3, frontW1, frontW4, frontW6]⟩, ⟨280375465148160, 2509931157600, [frontW49, frontW4, frontW5, frontW3, frontW1, frontW2, frontW6]⟩, ⟨280375465148160, 2509931153504, [frontW49, frontW29, frontW4, frontW5, frontW3, frontW1, frontW2, frontW6]⟩, ⟨18374967954631622655, 2508857411616, [frontW50, frontW4, frontW5, frontW3, frontW1, frontW2, frontW6]⟩, ⟨281470681743360, 2510971345056, [frontW51, frontW6, frontW5, frontW3, frontW1, frontW2, frontW4]⟩, ⟨281470681743360, 2510971340960, [frontW51, frontW29, frontW6, frontW5, frontW3, frontW1, frontW2, frontW4]⟩, ⟨18446744069414649855, 2510988118176, [frontW52, frontW6, frontW5, frontW3, frontW1, frontW2, frontW4]⟩, ⟨14757170082422194176, 2373565679776, [frontW10, frontW1, frontW29, frontW3, frontW2, frontW4, frontW6]⟩, ⟨18446687779573189836, 2442284898464, [frontW11, frontW1, frontW29, frontW3, frontW2, frontW4, frontW6]⟩, ⟨18446687779573189836, 2442284894368, [frontW11, frontW5, frontW1, frontW29, frontW3, frontW2, frontW4, frontW6]⟩, ⟨17361376567555522560, 2509931153568, [frontW16, frontW2, frontW29, frontW3, frontW1, frontW4, frontW6]⟩, ⟨18446727516610621680, 2509931157664, [frontW17, frontW29, frontW3, frontW1, frontW4, frontW6]⟩, ⟨18446727516610621680, 2509931153568, [frontW17, frontW5, frontW29, frontW3, frontW1, frontW4, frontW6]⟩, ⟨18446727516610621680, 2508857415840, [frontW17, frontW2, frontW29, frontW3, frontW1, frontW4, frontW6]⟩, ⟨18446727516610621680, 2508857411744, [frontW17, frontW5, frontW2, frontW29, frontW3, frontW1, frontW4, frontW6]⟩, ⟨18374686483949813760, 2509931153504, [frontW20, frontW4, frontW29, frontW3, frontW1, frontW2, frontW6]⟩, ⟨18446742978492890880, 2508857415712, [frontW21, frontW4, frontW29, frontW3, frontW1, frontW2, frontW6]⟩, ⟨18446742978492890880, 2508857411616, [frontW21, frontW5, frontW4, frontW29, frontW3, frontW1, frontW2, frontW6]⟩, ⟨18446462598732840960, 2510971340960, [frontW24, frontW6, frontW29, frontW3, frontW1, frontW2, frontW4]⟩, ⟨18446744073709486080, 2510988122272, [frontW25, frontW6, frontW29, frontW3, frontW1, frontW2, frontW4]⟩, ⟨18446744073709486080, 2510988118176, [frontW25, frontW5, frontW6, frontW29, frontW3, frontW1, frontW2, frontW4]⟩, ⟨13889313184910721216, 2372491942048, [frontW0, frontW1, frontW2, frontW29, frontW5, frontW3, frontW4, frontW6]⟩, ⟨18229723555195321596, 2440137414816, [frontW7, frontW1, frontW2, frontW29, frontW5, frontW3, frontW4, frontW6]⟩, ⟨14699973487531969536, 2372491941984, [frontW8, frontW1, frontW4, frontW29, frontW5, frontW3, frontW2, frontW6]⟩, ⟨18432388630850633676, 2440137414688, [frontW9, frontW1, frontW4, frontW29, frontW5, frontW3, frontW2, frontW6]⟩, ⟨14757395255531667456, 2373532129440, [frontW12, frontW1, frontW6, frontW29, frontW5, frontW3, frontW2, frontW4]⟩, ⟨18446744072850558156, 2442268121248, [frontW13, frontW1, frontW6, frontW29, frontW5, frontW3, frontW2, frontW4]⟩, ⟨17294086455919964160, 2508857415776, [frontW14, frontW2, frontW4, frontW29, frontW5, frontW3, frontW1, frontW6]⟩, ⟨18442521884633399280, 2508857415712, [frontW15, frontW2, frontW4, frontW29, frontW5, frontW3, frontW1, frontW6]⟩, ⟨17361641477096079360, 2509897603232, [frontW18, frontW2, frontW6, frontW29, frontW5, frontW3, frontW1, frontW4]⟩, ⟨18446744073456906480, 2508840638624, [frontW19, frontW2, frontW6, frontW29, frontW5, frontW3, frontW1, frontW4]⟩, ⟨18374966855136706560, 2509897603168, [frontW22, frontW4, frontW6, frontW29, frontW5, frontW3, frontW1, frontW2]⟩, ⟨18446744073692839680, 2508840638496, [frontW23, frontW4, frontW6, frontW29, frontW5, frontW3, frontW1, frontW2]⟩, ⟨3689348814741910323, 2442285160608, [frontW26, frontW29, frontW5, frontW3, frontW2, frontW4, frontW6]⟩, ⟨3689348814741910323, 2373565421728, [frontW26, frontW1, frontW29, frontW5, frontW3, frontW2, frontW4, frontW6]⟩, ⟨1085102592571150095, 2509931157664, [frontW27, frontW29, frontW5, frontW3, frontW1, frontW4, frontW6]⟩, ⟨1085102592571150095, 2508857415840, [frontW27, frontW2, frontW29, frontW5, frontW3, frontW1, frontW4, frontW6]⟩, ⟨71777214294589695, 2509931157600, [frontW28, frontW29, frontW5, frontW3, frontW1, frontW2, frontW6]⟩, ⟨71777214294589695, 2508857415712, [frontW28, frontW4, frontW29, frontW5, frontW3, frontW1, frontW2, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k28_eq : p18446744073709551615_cert_s0_k28_computed = p18446744073709551615_cert_s0_k28 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s28_p0 : ((p18446744073709551615_cert_s0_k28).take 5).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s28_p5 : (((p18446744073709551615_cert_s0_k28).drop 5).take 14).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s28_p19 : (((p18446744073709551615_cert_s0_k28).drop 19).take 21).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s28_p40 : ((p18446744073709551615_cert_s0_k28).drop 40).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s28 : (p18446744073709551615_cert_s0_k28).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k28 (p18446744073709551615_f 10) 5 p18446744073709551615_cert_s0_s28_p0 (all_next p18446744073709551615_cert_s0_k28 (p18446744073709551615_f 10) 5 14 p18446744073709551615_cert_s0_s28_p5 (all_next p18446744073709551615_cert_s0_k28 (p18446744073709551615_f 10) 19 21 p18446744073709551615_cert_s0_s28_p19 (p18446744073709551615_cert_s0_s28_p40)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p28 : (((p18446744073709551615_cert_k0).drop 28).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 18446588424681943792 155649027607823 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 28).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k28_eq p18446744073709551615_cert_s0_s28)
def p18446744073709551615_cert_s0_k29_computed : List St := (((p18446744073709551615_cert_k0).drop 29).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k29 : List St := [⟨3435973836, 2373532137632, [frontW53, frontW30, frontW1, frontW3, frontW2, frontW4, frontW5]⟩, ⟨14757395259826634751, 2442234575008, [frontW54, frontW30, frontW1, frontW3, frontW2, frontW4, frontW5]⟩, ⟨4042322160, 2509897611424, [frontW55, frontW30, frontW2, frontW3, frontW1, frontW4, frontW5]⟩, ⟨17361641481391046655, 2508807092384, [frontW56, frontW30, frontW2, frontW3, frontW1, frontW4, frontW5]⟩, ⟨4278255360, 2509897611360, [frontW57, frontW30, frontW4, frontW3, frontW1, frontW2, frontW5]⟩, ⟨18374966859431673855, 2508807092256, [frontW58, frontW30, frontW4, frontW3, frontW1, frontW2, frontW5]⟩, ⟨4294901760, 2510971345056, [frontW59, frontW30, frontW5, frontW3, frontW1, frontW2, frontW4]⟩, ⟨18446462603027808255, 2510954571936, [frontW60, frontW30, frontW5, frontW3, frontW1, frontW2, frontW4]⟩, ⟨13889313184910721216, 2372475173024, [frontW0, frontW1, frontW2, frontW30, frontW3, frontW4, frontW5]⟩, ⟨18229723555195321596, 2440120645792, [frontW7, frontW1, frontW2, frontW30, frontW3, frontW4, frontW5]⟩, ⟨14699973487531969536, 2372475172960, [frontW8, frontW1, frontW4, frontW30, frontW3, frontW2, frontW5]⟩, ⟨18432388630850633676, 2440120645664, [frontW9, frontW1, frontW4, frontW30, frontW3, frontW2, frontW5]⟩, ⟨14757170082422194176, 2373548906656, [frontW10, frontW1, frontW5, frontW30, frontW3, frontW2, frontW4]⟩, ⟨18446687779573189836, 2442268125344, [frontW11, frontW1, frontW5, frontW30, frontW3, frontW2, frontW4]⟩, ⟨17294086455919964160, 2508840646752, [frontW14, frontW2, frontW4, frontW30, frontW3, frontW1, frontW5]⟩, ⟨18442521884633399280, 2508840646688, [frontW15, frontW2, frontW4, frontW30, frontW3, frontW1, frontW5]⟩, ⟨17361376567555522560, 2509914380448, [frontW16, frontW2, frontW5, frontW30, frontW3, frontW1, frontW4]⟩, ⟨18446727516610621680, 2509914384544, [frontW17, frontW5, frontW30, frontW3, frontW1, frontW4]⟩, ⟨18446727516610621680, 2508840642720, [frontW17, frontW2, frontW5, frontW30, frontW3, frontW1, frontW4]⟩, ⟨18374686483949813760, 2509914380384, [frontW20, frontW4, frontW5, frontW30, frontW3, frontW1, frontW2]⟩, ⟨18446742978492890880, 2508840642592, [frontW21, frontW4, frontW5, frontW30, frontW3, frontW1, frontW2]⟩, ⟨18446744069414584320, 2510971353248, [frontW6, frontW3, frontW1, frontW2, frontW4, frontW5]⟩, ⟨18446744069414584320, 2510954576032, [frontW6, frontW30, frontW3, frontW1, frontW2, frontW4, frontW5]⟩, ⟨3689348814741910323, 2442268391584, [frontW26, frontW30, frontW3, frontW2, frontW4, frontW5]⟩, ⟨3689348814741910323, 2373548652704, [frontW26, frontW1, frontW30, frontW3, frontW2, frontW4, frontW5]⟩, ⟨1085102592571150095, 2509914388640, [frontW27, frontW30, frontW3, frontW1, frontW4, frontW5]⟩, ⟨1085102592571150095, 2508840646816, [frontW27, frontW2, frontW30, frontW3, frontW1, frontW4, frontW5]⟩, ⟨71777214294589695, 2509914388576, [frontW28, frontW30, frontW3, frontW1, frontW2, frontW5]⟩, ⟨71777214294589695, 2508840646688, [frontW28, frontW4, frontW30, frontW3, frontW1, frontW2, frontW5]⟩, ⟨281470681808895, 2510988126368, [frontW29, frontW30, frontW3, frontW1, frontW2, frontW4]⟩, ⟨281470681808895, 2510988122272, [frontW29, frontW5, frontW30, frontW3, frontW1, frontW2, frontW4]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k29_eq : p18446744073709551615_cert_s0_k29_computed = p18446744073709551615_cert_s0_k29 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s29_p0 : ((p18446744073709551615_cert_s0_k29).take 11).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s29_p11 : (((p18446744073709551615_cert_s0_k29).drop 11).take 13).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s29_p24 : (((p18446744073709551615_cert_s0_k29).drop 24).take 6).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s29_p30 : ((p18446744073709551615_cert_s0_k29).drop 30).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s29 : (p18446744073709551615_cert_s0_k29).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k29 (p18446744073709551615_f 10) 11 p18446744073709551615_cert_s0_s29_p0 (all_next p18446744073709551615_cert_s0_k29 (p18446744073709551615_f 10) 11 13 p18446744073709551615_cert_s0_s29_p11 (all_next p18446744073709551615_cert_s0_k29 (p18446744073709551615_f 10) 24 6 p18446744073709551615_cert_s0_s29_p24 (p18446744073709551615_cert_s0_s29_p30)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p29 : (((p18446744073709551615_cert_k0).drop 29).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 18446588424681943792 155649027607823 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 29).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k29_eq p18446744073709551615_cert_s0_s29)
def p18446744073709551615_cert_s0_k30_computed : List St := ((p18446744073709551615_cert_k0).drop 30).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k30 : List St := [⟨3435973836, 2373532137632, [frontW53, frontW1, frontW6, frontW3, frontW2, frontW4, frontW5]⟩, ⟨3435973836, 2373515360416, [frontW53, frontW30, frontW1, frontW6, frontW3, frontW2, frontW4, frontW5]⟩, ⟨14757395259826634751, 2442234575008, [frontW54, frontW1, frontW6, frontW3, frontW2, frontW4, frontW5]⟩, ⟨4042322160, 2509897611424, [frontW55, frontW2, frontW6, frontW3, frontW1, frontW4, frontW5]⟩, ⟨4042322160, 2509880834208, [frontW55, frontW30, frontW2, frontW6, frontW3, frontW1, frontW4, frontW5]⟩, ⟨17361641481391046655, 2508807092384, [frontW56, frontW2, frontW6, frontW3, frontW1, frontW4, frontW5]⟩, ⟨4278255360, 2509897611360, [frontW57, frontW4, frontW6, frontW3, frontW1, frontW2, frontW5]⟩, ⟨4278255360, 2509880834144, [frontW57, frontW30, frontW4, frontW6, frontW3, frontW1, frontW2, frontW5]⟩, ⟨18374966859431673855, 2508807092256, [frontW58, frontW4, frontW6, frontW3, frontW1, frontW2, frontW5]⟩, ⟨4294901760, 2510971345056, [frontW59, frontW5, frontW6, frontW3, frontW1, frontW2, frontW4]⟩, ⟨4294901760, 2510954567840, [frontW59, frontW30, frontW5, frontW6, frontW3, frontW1, frontW2, frontW4]⟩, ⟨18446462603027808255, 2510954571936, [frontW60, frontW5, frontW6, frontW3, frontW1, frontW2, frontW4]⟩, ⟨14757395255531667456, 2373515360416, [frontW12, frontW1, frontW30, frontW3, frontW2, frontW4, frontW5]⟩, ⟨18446744072850558156, 2442251352224, [frontW13, frontW1, frontW30, frontW3, frontW2, frontW4, frontW5]⟩, ⟨18446744072850558156, 2442234575008, [frontW13, frontW6, frontW1, frontW30, frontW3, frontW2, frontW4, frontW5]⟩, ⟨17361641477096079360, 2509880834208, [frontW18, frontW2, frontW30, frontW3, frontW1, frontW4, frontW5]⟩, ⟨18446744073456906480, 2508823869600, [frontW19, frontW2, frontW30, frontW3, frontW1, frontW4, frontW5]⟩, ⟨18446744073456906480, 2508807092384, [frontW19, frontW6, frontW2, frontW30, frontW3, frontW1, frontW4, frontW5]⟩, ⟨18374966855136706560, 2509880834144, [frontW22, frontW4, frontW30, frontW3, frontW1, frontW2, frontW5]⟩, ⟨18446744073692839680, 2508823869472, [frontW23, frontW4, frontW30, frontW3, frontW1, frontW2, frontW5]⟩, ⟨18446744073692839680, 2508807092256, [frontW23, frontW6, frontW4, frontW30, frontW3, frontW1, frontW2, frontW5]⟩, ⟨18446462598732840960, 2510954567840, [frontW24, frontW5, frontW30, frontW3, frontW1, frontW2, frontW4]⟩, ⟨18446744073709486080, 2510971349152, [frontW25, frontW5, frontW30, frontW3, frontW1, frontW2, frontW4]⟩, ⟨18446744073709486080, 2510954571936, [frontW25, frontW6, frontW5, frontW30, frontW3, frontW1, frontW2, frontW4]⟩, ⟨13889313184910721216, 2372458395808, [frontW0, frontW1, frontW2, frontW30, frontW6, frontW3, frontW4, frontW5]⟩, ⟨18229723555195321596, 2440103868576, [frontW7, frontW1, frontW2, frontW30, frontW6, frontW3, frontW4, frontW5]⟩, ⟨14699973487531969536, 2372458395744, [frontW8, frontW1, frontW4, frontW30, frontW6, frontW3, frontW2, frontW5]⟩, ⟨18432388630850633676, 2440103868448, [frontW9, frontW1, frontW4, frontW30, frontW6, frontW3, frontW2, frontW5]⟩, ⟨14757170082422194176, 2373532129440, [frontW10, frontW1, frontW5, frontW30, frontW6, frontW3, frontW2, frontW4]⟩, ⟨18446687779573189836, 2442251348128, [frontW11, frontW1, frontW5, frontW30, frontW6, frontW3, frontW2, frontW4]⟩, ⟨17294086455919964160, 2508823869536, [frontW14, frontW2, frontW4, frontW30, frontW6, frontW3, frontW1, frontW5]⟩, ⟨18442521884633399280, 2508823869472, [frontW15, frontW2, frontW4, frontW30, frontW6, frontW3, frontW1, frontW5]⟩, ⟨17361376567555522560, 2509897603232, [frontW16, frontW2, frontW5, frontW30, frontW6, frontW3, frontW1, frontW4]⟩, ⟨18446727516610621680, 2509897607328, [frontW17, frontW5, frontW30, frontW6, frontW3, frontW1, frontW4]⟩, ⟨18446727516610621680, 2508823865504, [frontW17, frontW2, frontW5, frontW30, frontW6, frontW3, frontW1, frontW4]⟩, ⟨18374686483949813760, 2509897603168, [frontW20, frontW4, frontW5, frontW30, frontW6, frontW3, frontW1, frontW2]⟩, ⟨18446742978492890880, 2508823865376, [frontW21, frontW4, frontW5, frontW30, frontW6, frontW3, frontW1, frontW2]⟩, ⟨3689348814741910323, 2442251614368, [frontW26, frontW30, frontW6, frontW3, frontW2, frontW4, frontW5]⟩, ⟨3689348814741910323, 2373531875488, [frontW26, frontW1, frontW30, frontW6, frontW3, frontW2, frontW4, frontW5]⟩, ⟨1085102592571150095, 2509897611424, [frontW27, frontW30, frontW6, frontW3, frontW1, frontW4, frontW5]⟩, ⟨1085102592571150095, 2508823869600, [frontW27, frontW2, frontW30, frontW6, frontW3, frontW1, frontW4, frontW5]⟩, ⟨71777214294589695, 2509897611360, [frontW28, frontW30, frontW6, frontW3, frontW1, frontW2, frontW5]⟩, ⟨71777214294589695, 2508823869472, [frontW28, frontW4, frontW30, frontW6, frontW3, frontW1, frontW2, frontW5]⟩, ⟨281470681808895, 2510971349152, [frontW29, frontW30, frontW6, frontW3, frontW1, frontW2, frontW4]⟩, ⟨281470681808895, 2510971345056, [frontW29, frontW5, frontW30, frontW6, frontW3, frontW1, frontW2, frontW4]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k30_eq : p18446744073709551615_cert_s0_k30_computed = p18446744073709551615_cert_s0_k30 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s30_p0 : ((p18446744073709551615_cert_s0_k30).take 12).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s30_p12 : (((p18446744073709551615_cert_s0_k30).drop 12).take 25).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s30_p37 : ((p18446744073709551615_cert_s0_k30).drop 37).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s30 : (p18446744073709551615_cert_s0_k30).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k30 (p18446744073709551615_f 10) 12 p18446744073709551615_cert_s0_s30_p0 (all_next p18446744073709551615_cert_s0_k30 (p18446744073709551615_f 10) 12 25 p18446744073709551615_cert_s0_s30_p12 (p18446744073709551615_cert_s0_s30_p37))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p30 : ((p18446744073709551615_cert_k0).drop 30).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 18446588424681943792 155649027607823 p18446744073709551615_M p18446744073709551615_g 8 ((p18446744073709551615_cert_k0).drop 30) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k30_eq p18446744073709551615_cert_s0_s30)
lemma p18446744073709551615_cert_s0 : (p18446744073709551615_cert_k0).all (p18446744073709551615_f 11) = true :=
  all_first p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 2 p18446744073709551615_cert_s0_p0 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 2 1 p18446744073709551615_cert_s0_p2 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 3 2 p18446744073709551615_cert_s0_p3 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 5 1 p18446744073709551615_cert_s0_p5 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 6 1 p18446744073709551615_cert_s0_p6 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 7 2 p18446744073709551615_cert_s0_p7 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 9 2 p18446744073709551615_cert_s0_p9 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 11 4 p18446744073709551615_cert_s0_p11 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 15 3 p18446744073709551615_cert_s0_p15 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 18 2 p18446744073709551615_cert_s0_p18 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 20 1 p18446744073709551615_cert_s0_p20 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 21 1 p18446744073709551615_cert_s0_p21 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 22 1 p18446744073709551615_cert_s0_p22 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 23 1 p18446744073709551615_cert_s0_p23 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 24 1 p18446744073709551615_cert_s0_p24 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 25 1 p18446744073709551615_cert_s0_p25 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 26 1 p18446744073709551615_cert_s0_p26 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 27 1 p18446744073709551615_cert_s0_p27 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 28 1 p18446744073709551615_cert_s0_p28 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 29 1 p18446744073709551615_cert_s0_p29 (p18446744073709551615_cert_s0_p30))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_p0 : (p18446744073709551615_root).all (p18446744073709551615_f 12) = true :=
  expand_refute 18446744073709551615 18446588424681943792 155649027607823 p18446744073709551615_M p18446744073709551615_g 9 (p18446744073709551615_root) (by decide +kernel) (frontAll p18446744073709551615_cert_k0_eq p18446744073709551615_cert_s0)
lemma p18446744073709551615_cert : (p18446744073709551615_root).all (p18446744073709551615_f 12) = true :=
  p18446744073709551615_cert_p0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma main_refute : SubRefute 18446744073709551615 12 :=
  prove_submat (M := 18446744073709551615) (target := 18446588424681943792) (ngoal := 155649027607823) (m60 := p18446744073709551615_M) (guard := p18446744073709551615_g) (binit := p18446744073709551615_b) (K := 12) (lanes := p18446744073709551615_L) (inpw := p18446744073709551615_I) (by decide +kernel) (ball_cons node12297829382473034410 (ball_cons node18374966859414961920 (ball_cons node281470681808895 (ball_cons node14757395258967641292 (ball_cons node4294967295 (ball_cons node17294086455919964160 (ball_cons node3689348814741910323 ball_nil))))))) p18446744073709551615_cert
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
end PEqualNP.Outside.V_meta_130119__k13.Coach007_V_meta_127671
namespace PEqualNP.Outside.V_meta_130119__k13.Proof
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [3]⟩, ⟨.or, [11, 6]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 0]⟩, ⟨.or, [14, 10]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [16, 4]⟩, ⟨.or, [17, 15]⟩], 18⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446588424681943792 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness, by simp [FanInTwo, witness], by decide, by decide +kernel⟩
end PEqualNP.Outside.V_meta_130119__k13.Proof

theorem PEqualNP.Outside.V_meta_130119__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446588424681943792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446588424681943792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130119__k13.Proof.upper, PEqualNP.Outside.V_meta_130119__k13.Coach007_V_meta_127671.lower⟩
