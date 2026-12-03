import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124910__k14_aux

namespace Base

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
def TARGET_FULL : ℕ := 13341038215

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
lemma hGOAL_eq : enc (allCells.map (fun p => (13341038215 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

def runNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let inpw := mkInpw M target lanes
  checkNode M target ngoal m60 guard binit K lanes inpw &&
  ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
    (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws)

end CircP
end Base

namespace Budget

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

def buildN : ℕ → ℕ → Finset α → Prop
  | 0, _, av => goal ∈ av
  | k + 1, budget, av => buildN k budget av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b,
        buildN k budget (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, ∃ remaining,
        budget = remaining + 1 ∧ buildN k remaining (insert z av))

def stepOkN (cost : ℕ) (A : Finset α) (z : α) : Prop :=
  (cost = 0 ∧ ∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨
  (cost = 1 ∧ ∃ a, A = {a} ∧ z ∈ uop a)

def liveStepN (cost : ℕ) (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOkN bop uop cost A z ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTraceN : List α → ℕ → Finset α → Prop
  | [], _, s => s = {goal}
  | z :: zs, budget, s => ∃ cost, cost ≤ budget ∧ ∃ s',
      liveStepN bop uop cost s z s' ∧ liveTraceN zs (budget - cost) s'

variable {bop uop goal}

theorem buildN_forget {k budget : ℕ} {av : Finset α}
    (h : buildN bop uop goal k budget av) : build bop uop goal k av := by
  induction k generalizing budget av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ |
      ⟨a, ha, z, hz, remaining, _, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem liveTraceN_mono {zs : List α} {b c : ℕ} {s : Finset α}
    (h : liveTraceN bop uop goal zs b s) (hbc : b ≤ c) :
    liveTraceN bop uop goal zs c s := by
  induction zs generalizing b c s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨cost, hcost, s', hstep, htail⟩
    exact ⟨cost, le_trans hcost hbc, s', hstep,
      ih htail (Nat.sub_le_sub_right hbc cost)⟩

theorem liveTraceN_forget {zs : List α} {budget : ℕ} {s : Finset α}
    (h : liveTraceN bop uop goal zs budget s) : liveTrace bop uop goal zs s := by
  induction zs generalizing budget s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨cost, _, s', ⟨A, rest, hok, hz, hs, hs'⟩, htail⟩
    have hok' : stepOk bop uop A z := by
      rcases hok with ⟨_, hb⟩ | ⟨_, hu⟩
      · exact Or.inl hb
      · exact Or.inr hu
    exact ⟨s', ⟨A, rest, hok', hz, hs, hs'⟩, ih htail⟩

theorem compress_traceN {k budget : ℕ} {av : Finset α}
    (h : buildN bop uop goal k budget av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av,
      liveTraceN bop uop goal zs budget s := by
  induction k generalizing budget av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ |
      ⟨a, ha, z, hz, remaining, rfl, tail⟩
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
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, 0, Nat.zero_le _, insert z rest,
          ⟨{a, b}, rest, Or.inl ⟨rfl, a, b, hab, rfl, hz⟩,
            fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub,
          liveTraceN_mono htr (Nat.le_succ _)⟩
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
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, 1, by omega, insert z rest,
          ⟨{a}, rest, Or.inr ⟨rfl, a, rfl, hz⟩,
            fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem unrestricted_refutes_budget {k budget : ℕ} {av : Finset α}
    (h : ¬ build bop uop goal k av) : ¬ buildN bop uop goal k budget av :=
  fun hb => h (buildN_forget hb)

def reachAvN (bop : α → α → Finset α) (uop : α → Finset α) : ℕ → ℕ → Finset α → Finset α → Prop
  | 0, _, av0, av => av ⊆ av0
  | u + 1, budget, av0, av => reachAvN bop uop u budget av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b,
        reachAvN bop uop u budget (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, ∃ remaining,
        budget = remaining + 1 ∧ reachAvN bop uop u remaining (insert z av0) av)

theorem buildN_mono {k n budget : ℕ} {av : Finset α}
    (h : buildN bop uop goal k budget av) (hle : k ≤ n) :
    buildN bop uop goal n budget av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem buildN_budget_mono {k b c : ℕ} {av : Finset α}
    (h : buildN bop uop goal k b av) (hle : b ≤ c) :
    buildN bop uop goal k c av := by
  induction k generalizing b c av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, d, hd, had, z, hz, tail⟩ |
      ⟨a, ha, z, hz, remaining, rfl, tail⟩
    · exact Or.inl (ih skip hle)
    · exact Or.inr (Or.inl ⟨a, ha, d, hd, had, z, hz, ih tail hle⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, c - 1, by omega,
        ih tail (by omega)⟩)

theorem buildN_subset {k budget : ℕ} {av1 av2 : Finset α}
    (h : buildN bop uop goal k budget av1) (hsub : av1 ⊆ av2) :
    buildN bop uop goal k budget av2 := by
  induction k generalizing budget av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ |
      ⟨a, ha, z, hz, remaining, hbudget, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz,
        ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, remaining, hbudget,
        ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAvN_subset_right {u budget : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAvN bop uop u budget av0 av1) (hsub : av2 ⊆ av1) :
    reachAvN bop uop u budget av0 av2 := by
  induction u generalizing budget av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ |
      ⟨a, ha, z, hz, remaining, hbudget, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, remaining, hbudget, ih tail⟩)

theorem reachAvN_build {u m b c : ℕ} {av0 av : Finset α}
    (hr : reachAvN bop uop u b av0 av)
    (hb : buildN bop uop goal m c av) :
    buildN bop uop goal (u + m) (b + c) av0 := by
  induction u generalizing b av0 with
  | zero => simpa using buildN_budget_mono (buildN_subset hb hr) (show c ≤ b + c by omega)
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, d, hd, had, z, hz, tail⟩ |
      ⟨a, ha, z, hz, remaining, rfl, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, d, hd, had, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, remaining + c, by omega, ih tail⟩)

theorem reachAvN_append {u m b c : ℕ} {av0 av1 av2 : Finset α}
    (hr : reachAvN bop uop u b av0 av1)
    (hs : reachAvN bop uop m c av1 av2) :
    reachAvN bop uop (u + m) (b + c) av0 av2 := by
  have subset_left : ∀ {m c : ℕ} {av1 av0 av2 : Finset α}, av1 ⊆ av0 →
      reachAvN bop uop m c av1 av2 → reachAvN bop uop m c av0 av2 := by
    intro m; induction m with
    | zero => intro c av1 av0 av2 hsub h; exact h.trans hsub
    | succ m ih =>
      intro c av1 av0 av2 hsub h
      rcases h with skip | ⟨a, ha, d, hd, had, z, hz, tail⟩ |
        ⟨a, ha, z, hz, remaining, hc, tail⟩
      · exact Or.inl (ih hsub skip)
      · exact Or.inr (Or.inl ⟨a, hsub ha, d, hsub hd, had, z, hz,
          ih (Finset.insert_subset_insert z hsub) tail⟩)
      · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, remaining, hc,
          ih (Finset.insert_subset_insert z hsub) tail⟩)
  have budget_mono : ∀ {m b c : ℕ} {av0 av2 : Finset α},
      reachAvN bop uop m b av0 av2 → b ≤ c → reachAvN bop uop m c av0 av2 := by
    intro m; induction m with
    | zero => intro b c av0 av2 h _; exact h
    | succ m ih =>
      intro b c av0 av2 h hle
      rcases h with skip | ⟨a, ha, d, hd, had, z, hz, tail⟩ |
        ⟨a, ha, z, hz, remaining, rfl, tail⟩
      · exact Or.inl (ih skip hle)
      · exact Or.inr (Or.inl ⟨a, ha, d, hd, had, z, hz, ih tail hle⟩)
      · exact Or.inr (Or.inr ⟨a, ha, z, hz, c - 1, by omega, ih tail (by omega)⟩)
  induction u generalizing b av0 with
  | zero => simpa using budget_mono (subset_left hr hs) (show c ≤ b + c by omega)
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, d, hd, had, z, hz, tail⟩ |
      ⟨a, ha, z, hz, remaining, rfl, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, d, hd, had, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, remaining + c, by omega, ih tail⟩)

theorem liveStepN_reachAv {u budget cost : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAvN bop uop u budget av0 s)
    (hs : liveStepN bop uop cost s z s') :
    reachAvN bop uop (u + 1) (budget + cost) av0 s' := by
  apply reachAvN_append hr
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨rfl, a, d, had, rfl, hz⟩ | ⟨rfl, a, rfl, hz⟩
  · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
      d, hseq ▸ Finset.mem_union_left _ (by simp), had, z, hz,
      Finset.insert_subset_insert z hsub⟩)
  · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz,
      0, rfl, Finset.insert_subset_insert z hsub⟩)

theorem liveTraceN_to_build {zs : List α} {budget : ℕ} {s : Finset α}
    (h : liveTraceN bop uop goal zs budget s) :
    buildN bop uop goal zs.length budget s := by
  induction zs generalizing budget s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨cost, hcost, s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s :=
      Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨rfl, a, d, had, rfl, hz⟩ | ⟨rfl, a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        d, hseq ▸ Finset.mem_union_left _ (by simp), had, z, hz,
        buildN_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz,
        budget - 1, by omega, buildN_subset hb hsub⟩)

def traceReachN (bop : α → α → Finset α) (uop : α → Finset α) : List α → ℕ → Finset α → Finset α → Prop
  | [], _, s0, s => s = s0
  | z :: zs, budget, s0, s => ∃ cost, cost ≤ budget ∧ ∃ sm,
      liveStepN bop uop cost s0 z sm ∧ traceReachN bop uop zs (budget - cost) sm s

theorem traceReachN_snoc {p : List α} {budget cost : ℕ} {s0 s1 s2 : Finset α} {z : α}
    (h : traceReachN bop uop p budget s0 s1)
    (hs : liveStepN bop uop cost s1 z s2) :
    traceReachN bop uop (p ++ [z]) (budget + cost) s0 s2 := by
  induction p generalizing budget s0 with
  | nil => change s1 = s0 at h; subst s1; exact ⟨cost, by omega, s2, hs, rfl⟩
  | cons a p ih =>
    rcases h with ⟨c, hc, sm, hst, htl⟩
    refine ⟨c, by omega, sm, hst, ?_⟩
    have heq : budget + cost - c = (budget - c) + cost := by omega
    simpa [heq] using ih htl

theorem traceReachN_split_last {p : List α} {budget : ℕ} {s0 s : Finset α} {z : α}
    (h : traceReachN bop uop (p ++ [z]) budget s0 s) :
    ∃ cost, cost ≤ budget ∧ ∃ sp,
      traceReachN bop uop p (budget - cost) s0 sp ∧ liveStepN bop uop cost sp z s := by
  induction p generalizing budget s0 with
  | nil =>
    rcases h with ⟨cost, hc, sm, hst, htl⟩
    change s = sm at htl; subst s
    exact ⟨cost, hc, s0, rfl, hst⟩
  | cons a p ih =>
    rcases h with ⟨c, hc, sm, hst, htl⟩
    obtain ⟨cost, hcost, sp, hpre, hlast⟩ := ih htl
    refine ⟨cost, by omega, sp, ⟨c, by omega, sm, hst, ?_⟩, hlast⟩
    have heq : budget - cost - c = budget - c - cost := by omega
    simpa [heq] using hpre

theorem traceReachN_to_liveTrace {p q : List α} {b c : ℕ} {s0 s : Finset α}
    (hr : traceReachN bop uop p b s0 s)
    (ht : liveTraceN bop uop goal q c s) :
    liveTraceN bop uop goal (p ++ q) (b + c) s0 := by
  induction p generalizing b s0 with
  | nil => change s = s0 at hr; subst s; exact liveTraceN_mono ht (by omega)
  | cons a p ih =>
    rcases hr with ⟨cost, hc, sm, hst, htl⟩
    refine ⟨cost, by omega, sm, hst, ?_⟩
    have heq : b + c - cost = (b - cost) + c := by omega
    simpa [heq] using ih htl

theorem traceReachN_reachAv {p : List α} {budget : ℕ} {av0 s0 s : Finset α}
    (hsub : s0 ⊆ av0) (h : traceReachN bop uop p budget s0 s) :
    reachAvN bop uop p.length budget av0 s := by
  induction p generalizing budget av0 s0 with
  | nil => change s = s0 at h; subst s; exact hsub
  | cons a p ih =>
    rcases h with ⟨cost, hc, sm, hst, htl⟩
    have hfirst : reachAvN bop uop 1 cost av0 sm := by
      simpa using liveStepN_reachAv (u := 0) (budget := 0) hsub hst
    have htail := ih (Finset.Subset.refl sm) htl
    have ha := reachAvN_append hfirst htail
    have heq : cost + (budget - cost) = budget := by omega
    simpa [heq, Nat.add_comm] using ha

section Por
variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ)

def liveStepPorN (cost ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOkN bop uop cost A z ∧
    (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

variable {bop uop}

lemma swap_or_shortenN {s0 s1 s2 : Finset ℕ} {z1 z2 cost1 cost2 : ℕ}
    (h1 : liveStepN bop uop cost1 s0 z1 s1)
    (h2 : liveStepN bop uop cost2 s1 z2 s2)
    (hnot : ¬ liveStepPorN bop uop cost2 z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStepN bop uop cost1 s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStepN bop uop cost2 s0 z2 sm ∧
      liveStepN bop uop cost1 sm z1 s2) := by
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

variable (bop uop) (goal : ℕ)

def livePorN : ℕ → List ℕ → ℕ → Finset ℕ → Prop
  | _, [], _, s => s = {goal}
  | ls, z :: zs, budget, s => ∃ cost, cost ≤ budget ∧ ∃ s',
      liveStepPorN bop uop cost ls s z s' ∧ livePorN z zs (budget - cost) s'

variable {bop uop goal}

theorem livePorN_to_trace {ls budget : ℕ} {zs : List ℕ} {s : Finset ℕ}
    (h : livePorN bop uop goal ls zs budget s) : liveTraceN bop uop goal zs budget s := by
  induction zs generalizing ls budget s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨cost, hc, s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨cost, hc, s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩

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

lemma suffix_porN_of_min {t total : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ}
    (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0,
      ¬ liveTraceN bop uop goal zs total s)
    (hmin_lex : ∀ ys, ys.length = t →
      (∃ s' ⊆ av0, liveTraceN bop uop goal ys total s') → ¬ listLex ys full_zs) :
    ∀ (sfx pfx : List ℕ) (s : Finset ℕ) (used remaining : ℕ),
      pfx ++ sfx = full_zs → full_zs.length = t → used + remaining ≤ total →
      traceReachN bop uop pfx used s0 s →
      liveTraceN bop uop goal sfx remaining s →
      livePorN bop uop goal (pfx.getLastD 0) sfx remaining s := by
  intro sfx; induction sfx with
  | nil => intro pfx s used remaining _ _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s used remaining heq_full hlen hbudget hreach htr
    rcases htr with ⟨cost2, hcost2, s_next, hst2, htr_tl⟩
    have hpor2 : liveStepPorN bop uop cost2 (pfx.getLastD 0) s z2 s_next := by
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
        obtain ⟨cost1, hcost1, s_prev, hr_prev, hst1⟩ :=
          traceReachN_split_last (p := prev_rev.reverse) (by simpa [hp] using hreach)
        rcases swap_or_shortenN hst1 hst2 hnot with
          ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : reachAvN bop uop prev_rev.reverse.length (used - cost1) av0 s' :=
            reachAvN_subset_right (traceReachN_reachAv hs0 hr_prev) hs'sub
          have htr_short : liveTraceN bop uop goal (z1 :: sfx)
              (cost1 + (remaining - cost2)) s' := by
            refine ⟨cost1, by omega, s_next, hst_short, ?_⟩
            simpa using htr_tl
          have hb_tl : buildN bop uop goal (1 + sfx.length)
              (cost1 + (remaining - cost2)) s' := by
            simpa [Nat.add_comm] using liveTraceN_to_build htr_short
          have hb_all : buildN bop uop goal (prev_rev.reverse.length + (1 + sfx.length))
              total av0 :=
            buildN_budget_mono (reachAvN_build hr_av hb_tl) (by omega)
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_traceN hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen
            omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_swap : liveTraceN bop uop goal (z2 :: z1 :: sfx)
              (cost1 + remaining) s_prev := by
            refine ⟨cost2, by omega, sm, hst_a, cost1, by omega, s_next, hst_b, ?_⟩
            have heq : cost1 + remaining - cost2 - cost1 = remaining - cost2 := by omega
            simpa [heq] using htr_tl
          have htr_ys : liveTraceN bop uop goal ys total s0 :=
            liveTraceN_mono (traceReachN_to_liveTrace hr_prev htr_swap) (by omega)
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen
            simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢
            omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by
              rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReachN bop uop (pfx ++ [z2]) (used + cost2) s0 s_next :=
      traceReachN_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next (used + cost2) (remaining - cost2)
      heq' hlen (by omega) hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨cost2, hcost2, s_next, hpor2, htl_por⟩

theorem exists_min_porN {k budget : ℕ} {av0 : Finset ℕ}
    (h : buildN bop uop goal k budget av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0,
      livePorN bop uop goal 0 zs budget s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_traceN h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0,
      liveTraceN bop uop goal zs budget s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0,
      liveTraceN bop uop goal zs budget s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0,
      ¬ liveTraceN bop uop goal zs budget s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTraceN bop uop goal xs budget s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_porN_of_min hs hmin_len hlex_min zs [] s 0 budget
    rfl hzs_len (by omega) rfl htr
  simpa using hpor

end Por

end Budget

namespace Budget

variable {α : Type} [DecidableEq α]
variable {bop : α → α → Finset α} {uop : α → Finset α} {goal : α}

theorem buildN_zero_invariant (P : α → Prop)
    (hp : ∀ a b z, z ∈ bop a b → P z → P a ∨ P b)
    (hg : P goal) {k : ℕ} {av : Finset α}
    (h : buildN bop uop goal k 0 av) : ∃ a ∈ av, P a := by
  induction k generalizing av with
  | zero => exact ⟨goal, h, hg⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ |
      ⟨a, ha, z, hz, remaining, hbudget, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hPw⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hp a b w hz hPw with hPa | hPb
        · exact ⟨a, ha, hPa⟩
        · exact ⟨b, hb, hPb⟩
      · exact ⟨w, hw, hPw⟩
    · omega

theorem liveTraceN_zero_invariant (P : α → Prop)
    (hp : ∀ a b z, z ∈ bop a b → P z → P a ∨ P b)
    (hg : P goal) {zs : List α} {s : Finset α}
    (h : liveTraceN bop uop goal zs 0 s) : ∃ a ∈ s, P a := by
  induction zs generalizing s with
  | nil =>
    change s = {goal} at h
    exact ⟨goal, h ▸ Finset.mem_singleton_self goal, hg⟩
  | cons z zs ih =>
    rcases h with ⟨cost, hcost, s', ⟨A, rest, hok, hn, hs, rfl⟩, htail⟩
    have hc : cost = 0 := by omega
    subst cost
    obtain ⟨w, hw, hPw⟩ := ih htail
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨_, a, b, hab, rfl, hz⟩ | ⟨hc, _⟩
      · rcases hp a b w hz hPw with hPa | hPb
        · exact ⟨a, hs ▸ Finset.mem_union_left _ (by simp), hPa⟩
        · exact ⟨b, hs ▸ Finset.mem_union_left _ (by simp), hPb⟩
      · omega
    · exact ⟨w, hs ▸ Finset.mem_union_right _ hw, hPw⟩

end Budget

namespace Budget.NumericalZeroBudget

open Base

lemma ncuts0_of_liveN {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W}
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTraceN (bopM M) (uopM M) target zs 0 (ws.map W.tt).toFinset) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false :=
      ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTraceN_zero_invariant
      (fun w : ℕ => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      (bopM_mon M pairs[r].1 pairs[r].2) hgd h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]
    simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso
      obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr
      simp [hr] at hwr

end Budget.NumericalZeroBudget

namespace Budget

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Base

theorem gate_stepNM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (g.op = GateOp.not ∧ ∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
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
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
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
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def gateNotCount (gs : List Gate) : Nat :=
  (gs.filter (fun g => @decide (g.op = GateOp.not) (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq g.op GateOp.not))).length

lemma gateNotCount_cons_le (g : Gate) (gs : List Gate) :
    gateNotCount gs ≤ gateNotCount (g :: gs) := by
  by_cases h : g.op = GateOp.not <;> simp [gateNotCount, h]

lemma gateNotCount_cons_not {g : Gate} (gs : List Gate) (h : g.op = GateOp.not) :
    gateNotCount (g :: gs) = gateNotCount gs + 1 := by
  simp [gateNotCount, h]

theorem gate_buildN_budget_mono {α : Type} [DecidableEq α]
    {bop : α → α → Finset α} {uop : α → Finset α} {goal : α}
    {k budget extra : Nat} {av : Finset α}
    (h : buildN bop uop goal k budget av) (hle : budget ≤ extra) :
    buildN bop uop goal k extra av := by
  exact buildN_budget_mono (bop := bop) (uop := uop) (goal := goal) h hle

theorem to_buildNM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      buildN (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length (gateNotCount gs) av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepNM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨hop, a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (gate_buildN_budget_mono
        (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
        (gateNotCount_cons_le g gs))
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        gate_buildN_budget_mono
          (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho)
          (gateNotCount_cons_le g gs)⟩)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz, gateNotCount gs, gateNotCount_cons_not gs hop,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

theorem circuit_to_buildN (C : Circuit) (hF : FanInTwo C)
    (hrep : PEqualNP.Represents.Represents
      (fun (u : Fin 6) (v : Fin 6) => (13341038215 : ℕ).testBit (6 * u.val + v.val)) C) :
    buildN (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL C.size
      (PEqualNP.NotBracket.notCount C) (avM CELL_FULL) := by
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
            exact Or.inr (Or.inr (Finset.mem_filter.mpr
              ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  exact to_buildNM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1
    12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin

theorem circuit_to_buildN_bounded (C : Circuit) (hF : FanInTwo C)
    (hrep : PEqualNP.Represents.Represents
      (fun (u : Fin 6) (v : Fin 6) => (13341038215 : ℕ).testBit (6 * u.val + v.val)) C)
    {K budget : Nat} (hsize : C.size ≤ K)
    (hnot : PEqualNP.NotBracket.notCount C ≤ budget) :
    buildN (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL K budget (avM CELL_FULL) := by
  apply buildN_budget_mono (bop := bopM CELL_FULL) (uop := uopM CELL_FULL)
    (goal := TARGET_FULL) _ hnot
  exact buildN_mono (bop := bopM CELL_FULL) (uop := uopM CELL_FULL)
    (goal := TARGET_FULL) (circuit_to_buildN C hF hrep) hsize

end Budget

namespace Compute

open Base

def reach1N (target ngoal budget : Nat) (ws : List W) : Bool :=
  match ws with
  | [a] => a.tt == target || (budget > 0 && a.tt == ngoal)
  | [a, b] => (a.tt &&& b.tt) == target || (a.tt ||| b.tt) == target
  | _ => false

def reach2N (cell target ngoal budget : Nat) (ws : List W) : Bool :=
  match ws with
  | [a] => a.tt == target || (budget > 0 && a.tt == ngoal)
  | [a, b] =>
      let ab := a.tt &&& b.tt
      let aob := a.tt ||| b.tt
      a.tt == target || b.tt == target || ab == target || aob == target ||
      (budget > 0 &&
        (ab == ngoal || aob == ngoal ||
         (((cell ^^^ a.tt) &&& b.tt) == target) ||
         (((cell ^^^ a.tt) ||| b.tt) == target) ||
         ((a.tt &&& (cell ^^^ b.tt)) == target) ||
         ((a.tt ||| (cell ^^^ b.tt)) == target)))
  | [a, b, c] =>
      let ab := a.tt &&& b.tt
      let aob := a.tt ||| b.tt
      a.tt == target || b.tt == target || c.tt == target ||
      (ab &&& c.tt) == target || (aob ||| c.tt) == target ||
      (ab ||| c.tt) == target || (aob &&& c.tt) == target ||
      ((a.tt &&& c.tt) ||| b.tt) == target ||
      ((a.tt ||| c.tt) &&& b.tt) == target ||
      ((b.tt &&& c.tt) ||| a.tt) == target ||
      ((b.tt ||| c.tt) &&& a.tt) == target
  | _ => false

def stepN (strongZero : Bool) (cell target m60 guard nk budget : Nat)
    (next : Nat → Nat → Nat → List W → Bool)
    (ls pz : Nat) (ws : List W) : Bool :=
  let sz := lenW ws
  let maxNext := nk + 1
  let binary := next budget
  isGoalW target ws ||
  (if sz == maxNext + 1 || (strongZero && budget == 0) then
    ncuts false ws == m60 &&
      bOuter cell m60 guard false maxNext sz ls pz binary ws ws [] 0
   else
    bOuter cell m60 guard true maxNext sz ls pz binary ws ws [] 0 ||
      (budget > 0 &&
        uAux cell m60 guard true maxNext sz ls pz (next (budget - 1)) ws ws [] 0))

def noptN (strongZero : Bool) (cell target ngoal m60 guard : Nat) :
    Nat → Nat → Nat → Nat → List W → Bool :=
  Nat.rec
    (fun _ _ _ ws => isGoalW target ws)
    (fun k ih budget ls pz ws =>
      if k == 0 then reach1N target ngoal budget ws
      else if k == 1 then reach2N cell target ngoal budget ws
      else stepN strongZero cell target m60 guard k budget ih ls pz ws)

def rootsN (M target K : Nat) (lanes : List (Nat × Nat)) : List St :=
  let pairs := mkPairs M target (List.range NM)
  let m60 := 2 ^ pairs.length - 1
  let guard := packedGuard lanes.length
  let binit := packedBInit K lanes
  let inpw := mkInpw M target lanes
  (inpw.sublists.filter (okRoot m60 guard binit K)).map
    (fun l => ⟨0, binit - sumC l, l⟩)

def runNodeN (strongZero : Bool) (M K budget : Nat)
    (lanes : List (Nat × Nat)) : Bool :=
  let target := TARGET_FULL &&& M
  let ngoal := M ^^^ target
  let pairs := mkPairs M target (List.range NM)
  let m60 := 2 ^ pairs.length - 1
  let guard := packedGuard lanes.length
  let binit := packedBInit K lanes
  let inpw := mkInpw M target lanes
  checkNode M target ngoal m60 guard binit K lanes inpw &&
    (rootsN M target K lanes).all
      (fun s => !noptN strongZero M target ngoal m60 guard K budget s.ls s.pz s.ws)

def fullLanes : List (Nat × Nat) := [(68702961663, 12), (67662512127, 12)]

end Compute

namespace Budget

open Base
open Compute

theorem baseCases_traceN_legacy {α : Type} [DecidableEq α]
    {bop : α → α → Finset α} {uop : α → Finset α} {goal : α}
    {zs : List α} {budget : Nat} {s : Finset α}
    (h : liveTraceN bop uop goal zs budget s) :
    Base.liveTrace bop uop goal zs s := by
  induction zs generalizing budget s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨cost, _, s', ⟨A, rest, hok, hz, hs, hs'⟩, htail⟩
    have hok' : Base.stepOk bop uop A z := by
      rcases hok with ⟨_, hb⟩ | ⟨_, hu⟩
      · exact Or.inl hb
      · exact Or.inr hu
    exact ⟨s', ⟨A, rest, hok', hz, hs, hs'⟩, ih htail⟩

theorem liveTraceN_zero_mem_closed {α : Type} [DecidableEq α]
    {bop : α → α → Finset α} {uop : α → Finset α} {goal : α}
    {zs : List α} {s closed : Finset α}
    (hclosed : ∀ a ∈ closed, ∀ b ∈ closed, ∀ z ∈ bop a b, z ∈ closed)
    (h : liveTraceN bop uop goal zs 0 s) (hs : s ⊆ closed) : goal ∈ closed := by
  induction zs generalizing s with
  | nil =>
    change s = {goal} at h
    rw [h] at hs
    exact hs (Finset.mem_singleton_self _)
  | cons z zs ih =>
    rcases h with ⟨cost, hcost, s', ⟨A, rest, hok, _, hs0, hs'⟩, htail⟩
    have hc : cost = 0 := by omega
    subst cost
    rcases hok with ⟨_, a, b, _, rfl, hz⟩ | ⟨hbad, _⟩
    · have ha : a ∈ closed := by
        apply hs; rw [hs0]; exact Finset.mem_union_left _ (by simp)
      have hb : b ∈ closed := by
        apply hs; rw [hs0]; exact Finset.mem_union_left _ (by simp)
      have hr : rest ⊆ closed := by
        intro x hx; apply hs; rw [hs0]; exact Finset.mem_union_right _ hx
      apply ih htail
      rw [hs']
      exact Finset.insert_subset_iff.mpr ⟨hclosed a ha b hb z hz, hr⟩
    · omega

def baseCases_four (a b : Nat) : Finset Nat := {a, b, a &&& b, a ||| b}

lemma baseCases_four_closed (a b : Nat) {x y : Nat}
    (hx : x ∈ baseCases_four a b) (hy : y ∈ baseCases_four a b) :
    x &&& y ∈ baseCases_four a b ∧ x ||| y ∈ baseCases_four a b := by
  simp only [baseCases_four, Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
  rcases hx with hx | hx | hx | hx <;>
    rcases hy with hy | hy | hy | hy <;> rw [hx, hy] <;> constructor
  all_goals first
    | (left; apply Nat.eq_of_testBit_eq; intro r
       simp only [Nat.testBit_land, Nat.testBit_lor]
       cases a.testBit r <;> cases b.testBit r <;> rfl)
    | (right; left; apply Nat.eq_of_testBit_eq; intro r
       simp only [Nat.testBit_land, Nat.testBit_lor]
       cases a.testBit r <;> cases b.testBit r <;> rfl)
    | (right; right; left
       first
       | rfl
       | (apply Nat.eq_of_testBit_eq; intro r
          simp only [Nat.testBit_land, Nat.testBit_lor]
          cases a.testBit r <;> cases b.testBit r <;> rfl))
    | (right; right; right
       first
       | rfl
       | (apply Nat.eq_of_testBit_eq; intro r
          simp only [Nat.testBit_land, Nat.testBit_lor]
          cases a.testBit r <;> cases b.testBit r <;> rfl))

lemma baseCases_zero_four {M target a b : Nat} {zs : List Nat} {s : Finset Nat}
    (h : liveTraceN (bopM M) (uopM M) target zs 0 s)
    (hs : s ⊆ baseCases_four a b) : target ∈ baseCases_four a b := by
  apply liveTraceN_zero_mem_closed (h := h) (hs := hs)
  intro x hx y hy z hz
  have hz' := (Finset.mem_filter.mp hz).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
  rcases hz' with rfl | rfl
  · exact (baseCases_four_closed a b hx hy).1
  · exact (baseCases_four_closed a b hx hy).2

lemma reach1N_complete {M target budget : Nat} {zs : List Nat} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTraceN (bopM M) (uopM M) target zs budget (ws.map W.tt).toFinset)
    (hle : zs.length ≤ 1) :
    reach1N target (M ^^^ target) budget ws = true := by
  have hold := reach1W_complete hnd (baseCases_traceN_legacy h) hle
  cases ws with
  | nil => simp [reach1W] at hold
  | cons a rest =>
    cases rest with
    | nil =>
      by_cases hb : budget = 0
      · subst budget
        have hm := baseCases_zero_four (a := a.tt) (b := a.tt) h (by simp [baseCases_four])
        have ht : target = a.tt := by simpa [baseCases_four] using hm
        simp [reach1N, ht]
      · have hp : 0 < budget := Nat.pos_of_ne_zero hb
        simpa [reach1N, reach1W, orB_eq, hp] using hold
    | cons b rest =>
      cases rest with
      | nil => simpa [reach1N, reach1W, orB_eq, land_eq, lor_eq] using hold
      | cons c rest => simp [reach1W] at hold

lemma reach2N_complete {M target budget : Nat} {zs : List Nat} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTraceN (bopM M) (uopM M) target zs budget (ws.map W.tt).toFinset)
    (hle : zs.length ≤ 2) :
    reach2N M target (M ^^^ target) budget ws = true := by
  have hold := reach2W_complete hnd hsub ht0 ht1 (baseCases_traceN_legacy h) hle
  cases ws with
  | nil => simp [reach2W] at hold
  | cons a rest =>
    cases rest with
    | nil =>
      by_cases hb : budget = 0
      · subst budget
        have hm := baseCases_zero_four (a := a.tt) (b := a.tt) h (by simp [baseCases_four])
        have ht : target = a.tt := by simpa [baseCases_four] using hm
        simp [reach2N, ht]
      · have hp : 0 < budget := Nat.pos_of_ne_zero hb
        simpa [reach2N, reach2W, orB_eq, hp] using hold
    | cons b rest =>
      cases rest with
      | nil =>
        by_cases hb : budget = 0
        · subst budget
          have hm := baseCases_zero_four (a := a.tt) (b := b.tt) h (by simp [baseCases_four])
          simp only [baseCases_four, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with ht | ht | ht | ht <;> simp [reach2N, ht]
        · have hp : 0 < budget := Nat.pos_of_ne_zero hb
          simpa [reach2N, reach2W, st_eq, orB_eq, hp, land_eq, lor_eq, xor_eq,
            Bool.or_assoc] using hold
      | cons c rest =>
        cases rest with
        | nil =>
          simpa [reach2N, reach2W, st_eq, orB_eq, land_eq, lor_eq, Bool.or_assoc] using hold
        | cons d rest => simp [reach2W] at hold

end Budget

namespace Search
open Base
open Budget
  (buildN livePorN livePorN_to_trace liveTraceN liveTraceN_forget)

lemma liveTraceN_to_old {M target budget : ℕ} {zs : List ℕ} {s : Finset ℕ}
    (h : liveTraceN (bopM M) (uopM M) target zs budget s) :
    liveTrace (bopM M) (uopM M) target zs s := by
  induction zs generalizing budget s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨cost, _, s', ⟨A, rest, hok, hz, hs, hs'⟩, htl⟩
    have hok' : stepOk (bopM M) (uopM M) A z := by
      rcases hok with ⟨_, hb⟩ | ⟨_, hu⟩
      · exact Or.inl hb
      · exact Or.inr hu
    exact ⟨s', ⟨A, rest, hok', hz, hs, hs'⟩, ih htl⟩

def kidsN (strongZero : Bool) (cell m60 guard nk budget : ℕ) (st0 : St) : List (ℕ × St) :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) || (strongZero && Nat.beq budget 0) then
    if Nat.beq (ncuts false st0.ws) m60 then
      (kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map
        (fun c => (budget, c))
    else []
  else
    (kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map
      (fun c => (budget, c)) ++
    (if 0 < budget then
      (kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map
        (fun c => (budget - 1, c))
     else [])

end Search

namespace Search
open Base
open Compute
open Budget (liveTraceN livePorN livePorN_to_trace)

theorem stepN_eq (strongZero : Bool) (cell target m60 guard nk budget : ℕ)
    (next : ℕ → ℕ → ℕ → List W → Bool) (st0 : St) :
    stepN strongZero cell target m60 guard nk budget next st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws ||
        (kidsN strongZero cell m60 guard nk budget st0).any
          (fun c => next c.1 c.2.ls c.2.pz c.2.ws)) := by
  unfold stepN kidsN
  simp only [bOuter_eq, uAux_eq]
  split_ifs <;> simp_all [Function.comp_def]

end Search

namespace Search
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Base
open Budget
  (buildN livePorN livePorN_to_trace exists_min_porN circuit_to_buildN_bounded)
open Compute

def SubRefuteN (M k budget : ℕ) : Prop :=
  ¬ buildN (bopM M) (uopM M) (TARGET_FULL &&& M) k budget (avM M)

theorem oneNotLower14_of_refute (hno : SubRefuteN CELL_FULL 13 1)
    (C : Circuit) (hF : FanInTwo C) (hnot : PEqualNP.NotBracket.notCount C ≤ 1)
    (hrep : PEqualNP.Represents.Represents
      (fun (u : Fin 6) (v : Fin 6) => (13341038215 : ℕ).testBit (6 * u.val + v.val)) C) :
    14 ≤ C.size := by
  apply Nat.succ_le_of_lt
  apply Nat.lt_of_not_le
  intro hs
  have hb := circuit_to_buildN_bounded C hF hrep hs hnot
  rw [← hTARGET_proper.2.2] at hb
  exact hno hb

end Search

namespace Budget
open Base

theorem liveTrace_proj_submatN {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (budget : ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTraceN (bopM M) (uopM M) target zs budget s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        buildN (bopM M') (uopM M') (target &&& M') m budget av := by
  intro zs; induction zs with
  | nil =>
    intro budget s av htr hinv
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
    intro budget s av htr hinv
    rcases htr with ⟨cost, hcost, s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨rfl, a, b, hab, rfl, hz⟩ | ⟨rfl, a, rfl, hz⟩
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
        obtain ⟨m', hm', hb'⟩ := ih budget (insert z rest) av htl hinv'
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
          obtain ⟨m', hm', hbm'⟩ := ih budget (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih budget (insert z rest) (insert (z &&& M') av) htl hinv'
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
        obtain ⟨m', hm', hb'⟩ := ih (budget - 1) (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, buildN_budget_mono hb' (Nat.sub_le budget 1)⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (budget - 1) (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, buildN_budget_mono hb' (Nat.sub_le budget 1)⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (budget - 1) (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a', ha', z &&& M', hz', budget - 1, by omega, hb'⟩)⟩

end Budget

namespace Budget

variable {α : Type} [DecidableEq α]
  {bop : α → α → Finset α} {uop : α → Finset α}

theorem reachAvN_budget_mono {u b c : Nat} {av0 av : Finset α}
    (hr : reachAvN bop uop u b av0 av) (hle : b ≤ c) :
    reachAvN bop uop u c av0 av := by
  induction u generalizing b c av0 with
  | zero => exact hr
  | succ u ih =>
    rcases hr with skip | ⟨a, ha, d, hd, had, z, hz, tail⟩ |
      ⟨a, ha, z, hz, remaining, rfl, tail⟩
    · exact Or.inl (ih skip hle)
    · exact Or.inr (Or.inl ⟨a, ha, d, hd, had, z, hz, ih tail hle⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, c - 1, by omega, ih tail (by omega)⟩)

theorem reachAvN_snoc_noop {u budget : Nat} {av0 av : Finset α}
    (hr : reachAvN bop uop u budget av0 av) :
    reachAvN bop uop (u + 1) budget av0 av := by
  exact Or.inl hr

theorem reachAvN_snoc_bop {u budget : Nat} {av0 av : Finset α} {a b z : α}
    (hr : reachAvN bop uop u budget av0 av)
    (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAvN bop uop (u + 1) budget av0 (insert z av) := by
  have hs : reachAvN bop uop 1 0 av (insert z av) :=
    Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, fun _ h => h⟩)
  simpa only [Nat.add_zero] using reachAvN_append hr hs

theorem reachAvN_snoc_uop {u budget : Nat} {av0 av : Finset α} {a z : α}
    (hr : reachAvN bop uop u budget av0 av)
    (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAvN bop uop (u + 1) (budget + 1) av0 (insert z av) := by
  have hs : reachAvN bop uop 1 1 av (insert z av) :=
    Or.inr (Or.inr ⟨a, ha, z, hz, 0, rfl, fun _ h => h⟩)
  exact reachAvN_append hr hs

end Budget

namespace Budget
open Base

def LaneInvN (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (B budget k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      reachAvN (bopM M_l) (uopM M_l) u (B - budget) (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInvN_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {B budget : ℕ} (hbudget : budget ≤ B)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) B (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInvN avM_fn lanes B budget k pz ws)
    (htr : liveTraceN (bopM M) (uopM M) target zs budget (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTrace_proj_submatN hsub_l ht0_l ht1_l zs budget (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAvN_build hr_av hb_m
  rw [Nat.sub_add_cancel hbudget] at hb_all
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (buildN_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega

lemma laneInvN_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {B budget k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInvN avM_fn lanes B budget (k + 1) pz ws)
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
    LaneInvN avM_fn lanes B budget k pz' cws ∧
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
        reachAvN (bopM M_l) (uopM M_l) u' (B - budget) (avM_fn M_l) av' ∧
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
      · refine ⟨u + 1, av, reachAvN_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAvN_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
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

lemma laneInvN_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {B budget k pz : ℕ} (hbudget : budget ≤ B) (hpos : 0 < budget) {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInvN avM_fn lanes B budget (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInvN avM_fn lanes B (budget - 1) k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hspent : B - budget + 1 = B - (budget - 1) := by omega
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAvN (bopM M_l) (uopM M_l) u' (B - (budget - 1)) (avM_fn M_l) av' ∧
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
      · refine ⟨u + 1, av, reachAvN_budget_mono (reachAvN_snoc_noop hr_av) (by omega), ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, (by simpa [hspent] using reachAvN_snoc_uop hr_av ha' hz'), ?_, by omega⟩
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
      refine ⟨u, av, reachAvN_budget_mono hr_av (by omega), ?_, by omega⟩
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

end Budget

namespace Search

open Base
open Budget
  (buildN livePorN livePorN_to_trace liveTraceN LaneInvN
   laneInvN_guard laneInvN_binary_step laneInvN_unary_step)

lemma kidsN_budget_le {strongZero : Bool} {cell m60 guard nk budget : Nat}
    {st0 : St} {c : Nat × St}
    (hc : c ∈ kidsN strongZero cell m60 guard nk budget st0) : c.1 ≤ budget := by
  unfold kidsN at hc
  dsimp only at hc
  split_ifs at hc with hcap hcut hpos
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hc
    exact le_refl _
  · simp at hc
  · rcases List.mem_append.mp hc with h | h
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
      exact le_refl _
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
      exact Nat.sub_le _ _
  · simp only [List.append_nil] at hc
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hc
    exact le_refl _

lemma step_kidsNN {M target : ℕ} {avM_fn : ℕ → Finset ℕ}
    {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {B : ℕ}
    (strongZero : Bool)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) B (avM_fn p.1))
    (hzero : ∀ {zs : List ℕ} {ws : List W}, (∀ w ∈ ws, WWF M pairs lanes w) →
      liveTraceN (bopM M) (uopM M) target zs 0 (ws.map W.tt).toFinset →
      ncuts false ws = 2 ^ pairs.length - 1)
    {k ls pz budget : ℕ} {zs : List ℕ} {ws : List W}
    (hbudget : budget ≤ B)
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInvN avM_fn lanes B budget (k + 3) pz ws)
    (hpor : livePorN (bopM M) (uopM M) target ls zs budget (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsN strongZero M (2 ^ pairs.length - 1) (packedGuard lanes.length)
        (k + 2) budget ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.2.ws.map W.tt).Nodup ∧ (∀ w ∈ c.2.ws, WWF M pairs lanes w) ∧
        LaneInvN avM_fn lanes B c.1 (k + 2) c.2.pz c.2.ws ∧
        livePorN (bopM M) (uopM M) target c.2.ls zs' c.1 (c.2.ws.map W.tt).toFinset := by
  have htrN : liveTraceN (bopM M) (uopM M) target zs budget (ws.map W.tt).toFinset :=
    livePorN_to_trace hpor
  have htr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset :=
    liveTraceN_to_old htrN
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨cost, hcost, s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr : liveTrace (bopM M) (uopM M) target zs' (insert z rest) :=
      liveTraceN_to_old (livePorN_to_trace htl_por)
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInvN_guard hbudget hL_ok hnd hwf hinv htrN hle)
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
    rcases hok with ⟨rfl, a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨rfl, a_tt, rfl, hz⟩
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
              LaneInvN avM_fn lanes B budget (k + 2) c.pz c.ws ∧
              livePorN (bopM M) (uopM M) target c.ls zs' budget (c.ws.map W.tt).toFinset := by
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
        have hli := laneInvN_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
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
        have hstep_inv' : LaneInvN avM_fn lanes B budget (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInvN_guard hbudget hL_ok hnc hwfc hstep_inv' (hfc ▸ livePorN_to_trace htl_por) hle'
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
      unfold kidsN; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hcases : ws.length = k + 4 ∨ (strongZero = true ∧ budget = 0) := by
          simpa only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] using htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup →
            (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
          intro cws hnc hwfc hfc
          rcases hcases with hlen_t | ⟨_, hB⟩
          · have hwr : ws.length ≤ rest.card + 2 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
              have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
              have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
            have hclen : cws.length = k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc,
                hfc, Finset.card_insert_of_notMem hzr]; omega
            exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
          · have htailN := livePorN_to_trace htl_por
            exact hzero hwfc (by simpa [hB, ← hfc] using htailN)
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair hcut_child
          exact ⟨(budget, c), List.mem_map.mpr ⟨c, hc, rfl⟩, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm])
            (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
          exact ⟨(budget, c), List.mem_map.mpr ⟨c, hc, rfl⟩, rest_ex⟩
      · exfalso
        have hcases : ws.length = k + 4 ∨ (strongZero = true ∧ budget = 0) := by
          simpa only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] using htight
        have h0 : ncuts false ws = m60 := by
          rcases hcases with hlen_t | ⟨_, hB⟩
          · exact ncuts0_of_live hp hnd hwf htr hle hlen_t
          · exact hzero hwf (by
              apply livePorN_to_trace
              change livePorN (bopM M) (uopM M) target ls (z :: zs') 0 (ws.map W.tt).toFinset
              subst budget
              exact ⟨0, by omega, insert z rest,
                ⟨{wa.tt, wb.tt}, rest, Or.inl ⟨rfl, wa.tt, wb.tt, hab_tt, rfl, hz⟩,
                  hpor_c, hout, hs, rfl⟩, htl_por⟩)
        simp [h0, m60] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨(budget, c), List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩), rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm])
            (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨(budget, c), List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩), rest_ex⟩
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨(budget, c), List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩), rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm])
            (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨(budget, c), List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩), rest_ex⟩
    · have hbpos : 0 < budget := by omega
      have hbudget' : budget - 1 ≤ B := by omega
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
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
      have hli := laneInvN_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hbudget hbpos hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
      have hcpz_gd : cpz &&& gd = gd := laneInvN_guard hbudget' hL_ok hnd_c hwfc hstep_inv (hfc ▸ livePorN_to_trace htl_por) hle'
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
      unfold kidsN; simp only [lenW_eq]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      have hne_zero : Nat.beq budget 0 = false := by
        cases hb : Nat.beq budget 0
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, hne_zero, Bool.and_false, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, hbpos]
      exact ⟨(budget - 1, ⟨z, cpz, cws⟩),
        List.mem_append_right _ (List.mem_map.mpr ⟨⟨z, cpz, cws⟩, hmem_un, rfl⟩),
        zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩

end Search

namespace Search
open Base
open Compute
open Budget
  (buildN liveTraceN livePorN livePorN_to_trace LaneInvN)

theorem noptNN_complete_core {M target B : ℕ} {avM_fn : ℕ → Finset ℕ}
    {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (strongZero : Bool)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) B (avM_fn p.1))
    (hzero : ∀ {zs : List ℕ} {ws : List W}, (∀ w ∈ ws, WWF M pairs lanes w) →
      liveTraceN (bopM M) (uopM M) target zs 0 (ws.map W.tt).toFinset →
      ncuts false ws = 2 ^ pairs.length - 1)
    (hbase1 : ∀ {budget : ℕ} {zs : List ℕ} {ws : List W},
      (ws.map W.tt).Nodup →
      liveTraceN (bopM M) (uopM M) target zs budget (ws.map W.tt).toFinset →
      zs.length ≤ 1 → reach1N target (M ^^^ target) budget ws = true)
    (hbase2 : ∀ {budget : ℕ} {zs : List ℕ} {ws : List W},
      (ws.map W.tt).Nodup → (∀ w ∈ ws, w.tt &&& M = w.tt) →
      liveTraceN (bopM M) (uopM M) target zs budget (ws.map W.tt).toFinset →
      zs.length ≤ 2 → reach2N M target (M ^^^ target) budget ws = true) :
    ∀ (k budget ls pz : ℕ) (zs : List ℕ) (ws : List W),
      budget ≤ B →
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInvN avM_fn lanes B budget k pz ws →
      livePorN (bopM M) (uopM M) target ls zs budget (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptN strongZero M target (M ^^^ target) (2 ^ pairs.length - 1)
        (packedGuard lanes.length) k budget ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro budget ls pz zs ws _ hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptN, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro budget ls pz zs ws _ hnd _ _ hpor hle
      exact hbase1 hnd (livePorN_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro budget ls pz zs ws _ hnd hwf _ hpor hle
        exact hbase2 hnd (fun w hw => (hwf w hw).sub) (livePorN_to_trace hpor) hle
      | succ k =>
        intro budget ls pz zs ws hbudget hnd hwf hinv hpor hle
        change stepN strongZero M target (2 ^ pairs.length - 1) (packedGuard lanes.length)
          (k + 2) budget
          (noptN strongZero M target (M ^^^ target) (2 ^ pairs.length - 1)
            (packedGuard lanes.length) (k + 2)) ls pz ws = true
        have hst := stepN_eq strongZero M target (2 ^ pairs.length - 1)
          (packedGuard lanes.length) (k + 2) budget
          (noptN strongZero M target (M ^^^ target) (2 ^ pairs.length - 1)
            (packedGuard lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ :=
            step_kidsNN strongZero hp hL_ok hzero hbudget hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.1 c.2.ls c.2.pz zs' c.2.ws ((kidsN_budget_le hc).trans hbudget) hnc hwfc hinvc hporc hle'⟩

theorem noptNN_complete {M target B : ℕ} {avM_fn : ℕ → Finset ℕ}
    {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (strongZero : Bool) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) B (avM_fn p.1)) :
    ∀ (k budget ls pz : ℕ) (zs : List ℕ) (ws : List W),
      budget ≤ B →
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInvN avM_fn lanes B budget k pz ws →
      livePorN (bopM M) (uopM M) target ls zs budget (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptN strongZero M target (M ^^^ target) (2 ^ pairs.length - 1)
        (packedGuard lanes.length) k budget ls pz ws = true := by
  apply noptNN_complete_core strongZero hp hL_ok
  · exact Budget.NumericalZeroBudget.ncuts0_of_liveN hp
  · exact Budget.reach1N_complete
  · intro budget zs ws hnd hsub htr hle
    exact Budget.reach2N_complete hnd hsub ht0 ht1 htr hle

end Search

namespace Search
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Base
open Budget
  (buildN livePorN livePorN_to_trace exists_min_porN circuit_to_buildN_bounded LaneInvN laneInvN_guard)
open Compute

theorem buildN_to_old {α : Type} [DecidableEq α]
    {bop : α → α → Finset α} {uop : α → Finset α} {goal : α}
    {k budget : Nat} {av : Finset α}
    (h : buildN bop uop goal k budget av) :
    Base.build bop uop goal k av := by
  induction k generalizing budget av with
  | zero => exact h
  | succ k ih =>
    rcases h with h | ⟨a, ha, b, hb, hab, z, hz, htail⟩ |
      ⟨a, ha, z, hz, rem, _, htail⟩
    · exact Or.inl (ih h)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih htail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih htail⟩)

theorem SubRefuteN_of_SubRefute {M k budget : Nat} (h : SubRefute M k) :
    SubRefuteN M k budget := fun hn => h (buildN_to_old hn)

end Search

namespace Search

open Base
open Budget (buildN)
open Compute

def avMI (I : List Nat) (M : Nat) : Finset Nat :=
  (I.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefuteNI (I : List Nat) (M k budget : Nat) : Prop :=
  ¬ buildN (bopM M) (uopM M) (TARGET_FULL &&& M) k budget (avMI I M)

def mkInpwI (I : List Nat) (M target : Nat) (lanes : List (Nat × Nat)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (I.map (fun x => Nat.land x M)).filter
    (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNodeI (I : List Nat) (M target ngoal m60 guard binit K : Nat)
    (lanes : List (Nat × Nat)) (inpw : List W) : Bool :=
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
  I.all (fun x => let y := Nat.land x M;
    Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (I.map (fun x => Nat.land x M)).contains w.tt)

def rootsNI (I : List Nat) (M target K : Nat) (lanes : List (Nat × Nat)) : List St :=
  let pairs := mkPairs M target (List.range NM)
  let m60 := 2 ^ pairs.length - 1
  let guard := packedGuard lanes.length
  let binit := packedBInit K lanes
  let inpw := mkInpwI I M target lanes
  (inpw.sublists.filter (okRoot m60 guard binit K)).map
    (fun l => ⟨0, binit - sumC l, l⟩)

def runNodeNI (strongZero : Bool) (I : List Nat) (M K budget : Nat)
    (lanes : List (Nat × Nat)) : Bool :=
  let target := TARGET_FULL &&& M
  let ngoal := M ^^^ target
  let pairs := mkPairs M target (List.range NM)
  let m60 := 2 ^ pairs.length - 1
  let guard := packedGuard lanes.length
  let binit := packedBInit K lanes
  let inpw := mkInpwI I M target lanes
  checkNodeI I M target ngoal m60 guard binit K lanes inpw &&
    (rootsNI I M target K lanes).all
      (fun s => !noptN strongZero M target ngoal m60 guard K budget s.ls s.pz s.ws)

theorem avMI_all (M : Nat) : avMI INP_ALL M = avM M := rfl

theorem SubRefuteNI_all (M k budget : Nat) :
    SubRefuteNI INP_ALL M k budget ↔ SubRefuteN M k budget := Iff.rfl

theorem mkInpwI_all (M target : Nat) (lanes : List (Nat × Nat)) :
    mkInpwI INP_ALL M target lanes = mkInpw M target lanes := rfl

theorem checkNodeI_all (M target ngoal m60 guard binit K : Nat)
    (lanes : List (Nat × Nat)) (inpw : List W) :
    checkNodeI INP_ALL M target ngoal m60 guard binit K lanes inpw =
      checkNode M target ngoal m60 guard binit K lanes inpw := rfl

theorem rootsNI_all (M target K : Nat) (lanes : List (Nat × Nat)) :
    rootsNI INP_ALL M target K lanes = rootsN M target K lanes := rfl

theorem runNodeNI_all (strongZero : Bool) (M K budget : Nat)
    (lanes : List (Nat × Nat)) :
    runNodeNI strongZero INP_ALL M K budget lanes = runNodeN strongZero M K budget lanes := rfl

end Search

namespace Search
open Base
open Budget
  (buildN livePorN liveTraceN livePorN_to_trace exists_min_porN LaneInvN laneInvN_guard)
open Compute

theorem prove_submatNI_mixed (strongZero : Bool) (I : List ℕ) {M target ngoal m60 guard binit K budget : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNodeI I M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefuteNI I p.1 (p.2 - 1) budget)
    (hRoots : ∀ s ∈ ((inpw.sublists.filter (okRoot m60 guard binit K)).map
        (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))),
      (∀ zs : List Nat, zs.length ≤ K →
        ¬ liveTraceN (bopM M) (uopM M) target zs budget (s.ws.map W.tt).toFinset) ∨
      (noptN strongZero M target ngoal m60 guard K budget s.ls s.pz s.ws = false)) :
    SubRefuteNI I M K budget := by
  unfold checkNodeI at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) budget (avMI I p.1) := by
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
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_porN hb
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
      simp only [avMI, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePorN (bopM M) (uopM M) target 0 zs budget (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := liveTraceN_to_old (livePorN_to_trace hpor')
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
  have hinv_l : LaneInvN (avMI I) lanes budget budget K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMI I (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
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
    rw [hguard]; exact laneInvN_guard (Nat.le_refl budget) hL_props hl_nd hwf_l hinv_l (livePorN_to_trace hpor') hzs_le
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
  rcases hRoots ⟨0, Nat.sub binit (sumC l), l⟩
      (List.mem_map.mpr ⟨l, hl_root, rfl⟩) with hNo | hSearch
  · exact hNo zs hzs_le (livePorN_to_trace hpor')
  · have h1 := noptNN_complete strongZero ht0 ht1 hpairs hL_props K budget 0
      (binit - sumC l) zs l (Nat.le_refl budget) hl_nd hwf_l hinv_l hpor' hzs_le
    rw [← hngoal, ← hm60, ← hguard] at h1
    change noptN strongZero M target ngoal m60 guard K budget 0 (binit - sumC l) l = false at hSearch
    rw [h1] at hSearch; exact Bool.noConfusion hSearch

end Search

namespace Search
open Base
open Budget
  (buildN livePorN livePorN_to_trace exists_min_porN LaneInvN laneInvN_guard)
open Compute

theorem prove_submatNI (strongZero : Bool) (I : List ℕ) {M target ngoal m60 guard binit K budget : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNodeI I M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefuteNI I p.1 (p.2 - 1) budget)
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptN strongZero M target ngoal m60 guard K budget s.ls s.pz s.ws) = true) :
    SubRefuteNI I M K budget := by
  apply prove_submatNI_mixed strongZero I hchk hL
  intro s hs
  apply Or.inr
  simpa only [Bool.not_eq_true'] using List.all_eq_true.mp hRoots s hs

theorem prove_nodeNI (strongZero : Bool) (I : List ℕ) {M K budget : ℕ} {lanes : List (ℕ × ℕ)}
    (hL : ∀ p ∈ lanes, SubRefuteNI I p.1 (p.2 - 1) budget)
    (h : runNodeNI strongZero I M K budget lanes = true) : SubRefuteNI I M K budget := by
  unfold runNodeNI at h
  simp only [Bool.and_eq_true] at h
  apply prove_submatNI strongZero I h.1 hL
  simpa [rootsNI] using h.2

end Search

namespace Search

open Base
open Budget (buildN_subset)

theorem avMI_subset {I J : List Nat} (hsub : I ⊆ J) (M : Nat) :
    avMI I M ⊆ avMI J M := by
  intro x hx
  obtain ⟨hxmap, hx0, hx1⟩ := Finset.mem_filter.mp hx
  obtain ⟨u, hu, hueq⟩ := List.mem_map.mp (List.mem_toFinset.mp hxmap)
  exact Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hsub hu, hueq⟩), hx0, hx1⟩

theorem SubRefuteNI_of_avMI_subset {I J : List Nat} {M k budget : Nat}
    (hsub : avMI I M ⊆ avMI J M) (h : SubRefuteNI J M k budget) :
    SubRefuteNI I M k budget := by
  intro hb
  exact h (buildN_subset hb hsub)

theorem SubRefuteNI_mono_inputs {I J : List Nat} {M k budget : Nat}
    (hsub : I ⊆ J) (h : SubRefuteNI J M k budget) :
    SubRefuteNI I M k budget :=
  SubRefuteNI_of_avMI_subset (avMI_subset hsub M) h

theorem SubRefuteNI_of_SubRefuteN {I : List Nat} {M k budget : Nat}
    (hsub : I ⊆ INP_ALL) (h : SubRefuteN M k budget) :
    SubRefuteNI I M k budget :=
  SubRefuteNI_mono_inputs hsub ((SubRefuteNI_all M k budget).mpr h)

theorem SubRefuteNI_of_SubRefute {I : List Nat} {M k budget : Nat}
    (hsub : I ⊆ INP_ALL) (h : SubRefute M k) :
    SubRefuteNI I M k budget :=
  SubRefuteNI_of_SubRefuteN hsub (SubRefuteN_of_SubRefute h)

end Search

namespace Search
open Base
open Budget
  (buildN livePorN liveTraceN livePorN_to_trace exists_min_porN LaneInvN laneInvN_guard)
open Compute

theorem prove_submatNI_cases (I : List ℕ) {M target ngoal m60 guard binit K budget : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNodeI I M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefuteNI I p.1 (p.2 - 1) budget)
    (hRoots : ∀ s ∈ ((inpw.sublists.filter (okRoot m60 guard binit K)).map
        (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))),
      ∀ zs : List ℕ, zs.length ≤ K →
        ¬ liveTraceN (bopM M) (uopM M) target zs budget (s.ws.map W.tt).toFinset) :
    SubRefuteNI I M K budget := by
  apply prove_submatNI_mixed true I hchk hL
  intro s hs
  exact Or.inl (hRoots s hs)

def checkRootNodeI (I : List Nat) (M K : Nat) (lanes : List (Nat × Nat)) : Bool :=
  let target := TARGET_FULL &&& M
  let pairs := mkPairs M target (List.range NM)
  checkNodeI I M target (M ^^^ target) (2 ^ pairs.length - 1)
    (packedGuard lanes.length) (packedBInit K lanes) K lanes (mkInpwI I M target lanes)

def checkRootNode (M K : Nat) (lanes : List (Nat × Nat)) : Bool :=
  checkRootNodeI INP_ALL M K lanes

theorem buildNI_refuted_of_cases (I : List Nat) {M K budget : Nat}
    {lanes : List (Nat × Nat)}
    (hchk : checkRootNodeI I M K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteNI I p.1 (p.2 - 1) budget)
    (hRoots : ∀ s ∈ rootsNI I M (TARGET_FULL &&& M) K lanes,
      ∀ zs : List Nat, zs.length ≤ K →
        ¬ liveTraceN (bopM M) (uopM M) (TARGET_FULL &&& M)
          zs budget (s.ws.map W.tt).toFinset) :
    SubRefuteNI I M K budget := by
  unfold checkRootNodeI at hchk
  apply prove_submatNI_cases I hchk hL
  simpa [rootsNI] using hRoots

theorem buildN_refuted_of_cases {M K budget : Nat}
    {lanes : List (Nat × Nat)}
    (hchk : checkRootNode M K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteN p.1 (p.2 - 1) budget)
    (hRoots : ∀ s ∈ rootsN M (TARGET_FULL &&& M) K lanes,
      ∀ zs : List Nat, zs.length ≤ K →
        ¬ liveTraceN (bopM M) (uopM M) (TARGET_FULL &&& M)
          zs budget (s.ws.map W.tt).toFinset) :
    SubRefuteN M K budget := by
  apply (SubRefuteNI_all M K budget).mp
  apply buildNI_refuted_of_cases INP_ALL hchk
  · intro p hp
    exact (SubRefuteNI_all p.1 (p.2 - 1) budget).mpr (hL p hp)
  · simpa only [rootsNI_all] using hRoots

end Search

namespace RootProjection
open Base
open Budget (buildN liveTraceN buildN_mono liveTrace_proj_submatN)

theorem refute_live_of_projection {M M' target K threshold budget : Nat}
    {zs : List Nat} {s av : Finset Nat}
    (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M')
    (hcover : ∀ w ∈ s, inAvailM M' av (w &&& M'))
    (hno : ¬ buildN (bopM M') (uopM M') (target &&& M') threshold budget av)
    (hcut : K ≤ threshold + (s.filter (fun w => isFlatOn M' w = true)).card)
    (htrace : liveTraceN (bopM M) (uopM M) target zs budget s)
    (hlen : zs.length ≤ K) : False := by
  obtain ⟨m, hm, hb⟩ := liveTrace_proj_submatN hsub ht0 ht1 zs budget s av htrace hcover
  exact hno (buildN_mono hb (by omega))

theorem refute_live_of_projection_sub {M M' target K budget : Nat}
    {zs : List Nat} {s av : Finset Nat}
    (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M')
    (hcover : ∀ w ∈ s, inAvailM M' av (w &&& M'))
    (hno : ¬ buildN (bopM M') (uopM M') (target &&& M')
      (K - (s.filter (fun w => isFlatOn M' w = true)).card) budget av)
    (htrace : liveTraceN (bopM M) (uopM M) target zs budget s)
    (hlen : zs.length ≤ K) : False := by
  obtain ⟨m, hm, hb⟩ := liveTrace_proj_submatN hsub ht0 ht1 zs budget s av htrace hcover
  exact hno (buildN_mono hb (by omega))

end RootProjection

namespace RootProjection

open Base
open Budget (liveTraceN)
open Compute
open Search

def RefutesInputN (I : List Nat) (M K budget : Nat) : Prop :=
  ∀ zs : List Nat, zs.length ≤ K →
    ¬ liveTraceN (bopM M) (uopM M) (TARGET_FULL &&& M) zs budget I.toFinset

theorem input_projection_covered (I : List Nat) (M : Nat) :
    ∀ w ∈ I.toFinset, inAvailM M (avMI I M) (w &&& M) := by
  intro w hw
  by_cases h0 : w &&& M = 0
  · exact Or.inl h0
  by_cases h1 : w &&& M = M
  · exact Or.inr (Or.inl h1)
  exact Or.inr (Or.inr (Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨w, List.mem_toFinset.mp hw, rfl⟩), h0, h1⟩))

theorem input_refuted_of_projection {I : List Nat} {M M' K threshold budget : Nat}
    (hsub : M' &&& M = M')
    (ht0 : TARGET_FULL &&& M' ≠ 0) (ht1 : TARGET_FULL &&& M' ≠ M')
    (hno : SubRefuteNI I M' threshold budget)
    (hcut : K ≤ threshold +
      (I.toFinset.filter (fun w => isFlatOn M' w = true)).card) :
    RefutesInputN I M K budget := by
  have ht : (TARGET_FULL &&& M) &&& M' = TARGET_FULL &&& M' := by
    rw [Nat.and_assoc, Nat.and_comm M M', hsub]
  intro zs hlen htrace
  apply refute_live_of_projection hsub
    (ht ▸ ht0) (ht ▸ ht1) (input_projection_covered I M')
    (ht ▸ hno) hcut htrace hlen

theorem buildN_refuted_of_input_obligations {M K budget : Nat}
    {lanes : List (Nat × Nat)} {inputs : List (List Nat)}
    (hchk : checkRootNode M K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteN p.1 (p.2 - 1) budget)
    (hcover : (rootsN M (TARGET_FULL &&& M) K lanes).all
      (fun s => inputs.contains (s.ws.map W.tt)) = true)
    (hI : ∀ I ∈ inputs, RefutesInputN I M K budget) :
    SubRefuteN M K budget := by
  apply buildN_refuted_of_cases hchk hL
  intro s hs zs hlen
  have hmem := List.all_eq_true.mp hcover s hs
  have hi : s.ws.map W.tt ∈ inputs := by simpa using hmem
  exact hI _ hi zs hlen

end RootProjection

namespace RootProjection
open Base
open Compute
open Search

def inputSet (mask : Nat) : List Nat :=
  (INP_ALL.zipIdx.filter (fun p => mask.testBit p.2)).map Prod.fst

def mainInputMasks : List Nat := [2007, 2015, 2031, 2039, 2043, 2045, 2046, 2047, 3031, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3543, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3799, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3927, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3991, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4055, 4063, 4079, 4087, 4091, 4093, 4094, 4095]

def mainInputSets : List (List Nat) := mainInputMasks.map inputSet

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem mainRoot_check : checkRootNode CELL_FULL 13 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem mainRoots_covered :
    (rootsN CELL_FULL (TARGET_FULL &&& CELL_FULL) 13 []).all
      (fun s => mainInputSets.contains (s.ws.map W.tt)) = true := by
  decide +kernel

theorem main_refuted_of_inputs
    (hI : ∀ I ∈ mainInputSets, RefutesInputN I CELL_FULL 13 1) :
    SubRefuteN CELL_FULL 13 1 :=
  buildN_refuted_of_input_obligations mainRoot_check
    (by intro p hp; simp at hp) mainRoots_covered hI

end RootProjection

namespace RootSmallI3031

open Base

open Search

def ni_inputs : List Nat := [63, 4032, 258048, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040]

abbrev S := SubRefuteNI ni_inputs
theorem p {M K B : Nat} {lanes : List (Nat × Nat)}
    (hL : ∀ q ∈ lanes, S q.1 (q.2 - 1) B)
    (h : runNodeNI true ni_inputs M K B lanes = true) : S M K B :=
  prove_nodeNI true ni_inputs hL h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_0 : S 7341852 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_1 : S 6555225 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_2 : S 5244160 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_3 : S 5326080 4 1 :=
  p (lanes := [(5244160,4)])
    (ball_cons ni_2 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_4 : S 5506389 6 1 :=
  p (lanes := [(5244160,4)])
    (ball_cons ni_2 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_5 : S 5592384 7 1 :=
  p (lanes := [(5244160,4)])
    (ball_cons ni_2 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_6 : S 6657600 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_7 : S 7604061 8 1 :=
  p (lanes := [(5244160,4),(6555225,6),(5506389,7)])
    (ball_cons ni_2 (ball_cons ni_1 (ball_cons ni_4 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_8 : S 7720989 7 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_9 : S 7722845 10 1 :=
  p (lanes := [(5326080,5),(6555225,6),(6657600,6),(7341852,6),(5592384,8),(7720989,8),(7604061,9)])
    (ball_cons ni_3 (ball_cons ni_1 (ball_cons ni_6 (ball_cons ni_0 (ball_cons ni_5 (ball_cons ni_8 (ball_cons ni_7 ball_nil))))))) (by decide +kernel)

def ni_main_lanes : List (Nat × Nat) := [(7722845,11)]
theorem ni_main_lanes_checked : ∀ p ∈ ni_main_lanes,
    S p.1 (p.2 - 1) 1 :=
  (ball_cons ni_9 ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_main : S 31146235741 10 1 :=
  p ni_main_lanes_checked (by decide +kernel)

end RootSmallI3031

namespace RootSmallI3799

open Base

open Search

def ni_inputs : List Nat := [63, 4032, 258048, 1056964608, 1090785345, 2181570690, 8726282760, 17452565520, 34905131040]

abbrev S := SubRefuteNI ni_inputs
theorem p {M K B : Nat} {lanes : List (Nat × Nat)}
    (hL : ∀ q ∈ lanes, S q.1 (q.2 - 1) B)
    (h : runNodeNI true ni_inputs M K B lanes = true) : S M K B :=
  prove_nodeNI true ni_inputs hL h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_0 : S 1573248 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_1 : S 3146508 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_2 : S 3407885 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_3 : S 3670030 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_4 : S 3408717 6 1 :=
  p (lanes := [(3146508,5),(3407885,5)])
    (ball_cons ni_1 (ball_cons ni_2 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_5 : S 3670926 7 1 :=
  p (lanes := [(1573248,4),(3146508,5),(3670030,5)])
    (ball_cons ni_0 (ball_cons ni_1 (ball_cons ni_3 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_6 : S 3933135 9 1 :=
  p (lanes := [(1573248,4),(3146508,5),(3407885,5),(3670030,5),(3408717,7),(3670926,8)])
    (ball_cons ni_0 (ball_cons ni_1 (ball_cons ni_2 (ball_cons ni_3 (ball_cons ni_4 (ball_cons ni_5 ball_nil)))))) (by decide +kernel)

def ni_main_lanes : List (Nat × Nat) := [(3933135,10)]
theorem ni_main_lanes_checked : ∀ p ∈ ni_main_lanes,
    S p.1 (p.2 - 1) 1 :=
  (ball_cons ni_6 ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_main : S 16110121935 10 1 :=
  p ni_main_lanes_checked (by decide +kernel)

end RootSmallI3799

namespace RootSmallI3991

open Base

open Search

def ni_inputs : List Nat := [63, 4032, 258048, 1056964608, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

abbrev S := SubRefuteNI ni_inputs
theorem p {M K B : Nat} {lanes : List (Nat × Nat)}
    (hL : ∀ q ∈ lanes, S q.1 (q.2 - 1) B)
    (h : runNodeNI true ni_inputs M K B lanes = true) : S M K B :=
  prove_nodeNI true ni_inputs hL h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_0 : S 1331200 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_1 : S 2359305 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_2 : S 2396160 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_3 : S 9663676425 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_4 : S 9663713280 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_5 : S 3461133 7 1 :=
  p (lanes := [(1331200,4),(2359305,4),(2396160,4)])
    (ball_cons ni_0 (ball_cons ni_1 (ball_cons ni_2 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_6 : S 5592384 7 1 :=
  p (lanes := [(1331200,4)])
    (ball_cons ni_0 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_7 : S 6555225 6 1 :=
  p (lanes := [(2359305,4)])
    (ball_cons ni_1 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_8 : S 6657600 6 1 :=
  p (lanes := [(2396160,4)])
    (ball_cons ni_2 ball_nil) (by decide +kernel)

def ni_main_lanes : List (Nat × Nat) := [(9663676425,4),(9663713280,4),(6555225,7),(6657600,7),(3461133,8),(5592384,8)]
theorem ni_main_lanes_checked : ∀ p ∈ ni_main_lanes,
    S p.1 (p.2 - 1) 1 :=
  (ball_cons ni_3 (ball_cons ni_4 (ball_cons ni_7 (ball_cons ni_8 (ball_cons ni_5 (ball_cons ni_6 ball_nil))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_main : S 31146235741 10 1 :=
  p ni_main_lanes_checked (by decide +kernel)

end RootSmallI3991

namespace RootSmallI4079

open Base

open Search

def ni_inputs : List Nat := [63, 4032, 258048, 16515072, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

abbrev S := SubRefuteNI ni_inputs
theorem p {M K B : Nat} {lanes : List (Nat × Nat)}
    (hL : ∀ q ∈ lanes, S q.1 (q.2 - 1) B)
    (h : runNodeNI true ni_inputs M K B lanes = true) : S M K B :=
  prove_nodeNI true ni_inputs hL h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_0 : S 14176747533 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_1 : S 201326604 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_2 : S 5452595200 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_3 : S 6543114240 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_4 : S 218103821 4 1 :=
  p (lanes := [(201326604,4)])
    (ball_cons ni_1 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_5 : S 234881038 4 1 :=
  p (lanes := [(201326604,4)])
    (ball_cons ni_1 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_6 : S 6543114246 4 1 :=
  p (lanes := [(6543114240,4)])
    (ball_cons ni_3 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_7 : S 13086228492 4 1 :=
  p (lanes := [(201326604,4)])
    (ball_cons ni_1 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_8 : S 14176747520 4 1 :=
  p (lanes := [(5452595200,4)])
    (ball_cons ni_2 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_9 : S 15267266560 4 1 :=
  p (lanes := [(6543114240,4)])
    (ball_cons ni_3 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_10 : S 11995709451 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_11 : S 11995754496 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_12 : S 11995754507 7 1 :=
  p (lanes := [(11995709451,5),(11995754496,6)])
    (ball_cons ni_10 (ball_cons ni_11 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_13 : S 16357785615 6 1 :=
  p (lanes := [(234881038,5),(6543114246,5),(15267266560,5),(11995709451,5),(14176747533,6)])
    (ball_cons ni_5 (ball_cons ni_6 (ball_cons ni_9 (ball_cons ni_10 (ball_cons ni_0 ball_nil))))) (by decide +kernel)

def ni_main_lanes : List (Nat × Nat) := [(5452595200,4),(6543114240,4),(218103821,5),(234881038,5),(13086228492,5),(14176747520,5),(15267266560,5),(11995709451,5),(11995754496,6),(16357785615,7),(11995754507,8)]
theorem ni_main_lanes_checked : ∀ p ∈ ni_main_lanes,
    S p.1 (p.2 - 1) 1 :=
  (ball_cons ni_2 (ball_cons ni_3 (ball_cons ni_4 (ball_cons ni_5 (ball_cons ni_7 (ball_cons ni_8 (ball_cons ni_9 (ball_cons ni_10 (ball_cons ni_11 (ball_cons ni_13 (ball_cons ni_12 ball_nil)))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_main : S 16357847055 9 1 :=
  p ni_main_lanes_checked (by decide +kernel)

end RootSmallI4079

namespace RootSmallI3071

open Base

open Search

def ni_inputs : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040]

abbrev S := SubRefuteNI ni_inputs
theorem p {M K B : Nat} {lanes : List (Nat × Nat)}
    (hL : ∀ q ∈ lanes, S q.1 (q.2 - 1) B)
    (h : runNodeNI true ni_inputs M K B lanes = true) : S M K B :=
  prove_nodeNI true ni_inputs hL h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_0 : S 1105 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_1 : S 1300 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_2 : S 70720 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_3 : S 21474837760 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_4 : S 87381 6 1 :=
  p (lanes := [(1105,4),(1300,4),(70720,4)])
    (ball_cons ni_0 (ball_cons ni_1 (ball_cons ni_2 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_5 : S 22548579669 6 1 :=
  p (lanes := [(1105,4),(1300,4),(21474837760,4)])
    (ball_cons ni_0 (ball_cons ni_1 (ball_cons ni_3 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_6 : S 22548665685 8 1 :=
  p (lanes := [(1105,4),(1300,4),(70720,4),(21474837760,4),(87381,7),(22548579669,7)])
    (ball_cons ni_0 (ball_cons ni_1 (ball_cons ni_2 (ball_cons ni_3 (ball_cons ni_4 (ball_cons ni_5 ball_nil)))))) (by decide +kernel)

def ni_main_lanes : List (Nat × Nat) := [(22548665685,9)]
theorem ni_main_lanes_checked : ∀ p ∈ ni_main_lanes,
    S p.1 (p.2 - 1) 1 :=
  (ball_cons ni_6 ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_main : S 31138633565 9 1 :=
  p ni_main_lanes_checked (by decide +kernel)

end RootSmallI3071

namespace RootSmallI3063

open Base

open Search

def ni_inputs : List Nat := [63, 4032, 258048, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_0 : SubRefuteNI ni_inputs 5506389 5 1 :=
  prove_nodeNI true ni_inputs (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_1 : SubRefuteNI ni_inputs 3408717 5 1 :=
  prove_nodeNI true ni_inputs (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_2 : SubRefuteNI ni_inputs 7341852 5 1 :=
  prove_nodeNI true ni_inputs (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_3 : SubRefuteNI ni_inputs 6555225 5 1 :=
  prove_nodeNI true ni_inputs (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_4 : SubRefuteNI ni_inputs 7604061 7 1 :=
  prove_nodeNI true ni_inputs (lanes := [])
    ball_nil (by decide +kernel)

def ni_main_lanes : List (Nat × Nat) := [(5506389,6),(3408717,6),(7341852,6),(6555225,6),(7604061,8)]
theorem ni_main_lanes_checked : ∀ p ∈ ni_main_lanes,
    SubRefuteNI ni_inputs p.1 (p.2 - 1) 1 :=
  (ball_cons ni_0 (ball_cons ni_1 (ball_cons ni_2 (ball_cons ni_3 (ball_cons ni_4 ball_nil)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_main : SubRefuteNI ni_inputs 7604061 8 1 :=
  prove_nodeNI true ni_inputs ni_main_lanes_checked (by decide +kernel)

end RootSmallI3063

namespace RootSmallI3055

open Base

open Search

def ni_inputs : List Nat := [63, 4032, 258048, 16515072, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040]

abbrev S := SubRefuteNI ni_inputs
theorem p {M K B : Nat} {lanes : List (Nat × Nat)}
    (hL : ∀ q ∈ lanes, S q.1 (q.2 - 1) B)
    (h : runNodeNI true ni_inputs M K B lanes = true) : S M K B :=
  prove_nodeNI true ni_inputs hL h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_0 : S 22900901184 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_1 : S 22900899861 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_2 : S 22548579669 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_3 : S 352322901 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_4 : S 22900901205 7 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_5 : S 24696063447 6 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_6 : S 23991418902 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_7 : S 23991420310 6 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_8 : S 385877463 6 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_9 : S 7633633728 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_10 : S 25081939415 8 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_11 : S 23622321558 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_12 : S 7633633735 6 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

def ni_main_lanes : List (Nat × Nat) := [(22900901184,6),(22900899861,6),(22548579669,6),(352322901,6),(22900901205,8),(24696063447,7),(23991418902,6),(23991420310,7),(385877463,7),(7633633728,6),(25081939415,9),(23622321558,6),(7633633735,7)]
theorem ni_main_lanes_checked : ∀ p ∈ ni_main_lanes,
    S p.1 (p.2 - 1) 1 :=
  (ball_cons ni_0 (ball_cons ni_1 (ball_cons ni_2 (ball_cons ni_3 (ball_cons ni_4 (ball_cons ni_5 (ball_cons ni_6 (ball_cons ni_7 (ball_cons ni_8 (ball_cons ni_9 (ball_cons ni_10 (ball_cons ni_11 (ball_cons ni_12 ball_nil)))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_main : S 25081939415 9 1 :=
  p ni_main_lanes_checked (by decide +kernel)

end RootSmallI3055

namespace RestrictedI3543

open Base

open Search

def ni_inputs : List Nat := [63, 4032, 258048, 1056964608, 1090785345, 2181570690, 4363141380, 17452565520, 34905131040]

abbrev S := SubRefuteNI ni_inputs
theorem p {M K B : Nat} {lanes : List (Nat × Nat)}
    (hL : ∀ q ∈ lanes, S q.1 (q.2 - 1) B)
    (h : runNodeNI true ni_inputs M K B lanes = true) : S M K B :=
  prove_nodeNI true ni_inputs hL h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_0 : S 2359305 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_1 : S 2396160 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_2 : S 2621450 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_3 : S 9663676425 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_4 : S 3146508 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_5 : S 3670912 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_6 : S 15032386432 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_7 : S 30064772864 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_8 : S 16106128320 5 1 :=
  p (lanes := [(15032386432,5)])
    (ball_cons ni_6 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_9 : S 31138514752 5 1 :=
  p (lanes := [(30064772864,5)])
    (ball_cons ni_7 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_10 : S 2928651 7 1 :=
  p (lanes := [(2359305,4),(2396160,4),(2621450,4)])
    (ball_cons ni_0 (ball_cons ni_1 (ball_cons ni_2 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_11 : S 3408717 6 1 :=
  p (lanes := [(2359305,4),(3146508,5)])
    (ball_cons ni_0 (ball_cons ni_4 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_12 : S 3670926 7 1 :=
  p (lanes := [(2621450,4),(3146508,5),(3670912,5)])
    (ball_cons ni_2 (ball_cons ni_4 (ball_cons ni_5 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_13 : S 13958644557 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_14 : S 13958696973 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_15 : S 13958697792 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_16 : S 26843547225 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_17 : S 30064772892 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_18 : S 13958697805 7 1 :=
  p (lanes := [(13958644557,6),(13958696973,6),(13958697792,6)])
    (ball_cons ni_13 (ball_cons ni_14 (ball_cons ni_15 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_19 : S 13962104845 6 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_20 : S 30064887580 6 1 :=
  p (lanes := [(30064772892,6)])
    (ball_cons ni_17 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_21 : S 31138514781 7 1 :=
  p (lanes := [(13958644557,6),(26843547225,6),(30064772892,6)])
    (ball_cons ni_13 (ball_cons ni_16 (ball_cons ni_17 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_22 : S 31138633536 6 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_23 : S 13962105677 7 1 :=
  p (lanes := [(13958697805,8)])
    (ball_cons ni_18 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_24 : S 30072227612 6 1 :=
  p (lanes := [(30064887580,7)])
    (ball_cons ni_20 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_25 : S 31146116957 7 1 :=
  p (lanes := [(31138514781,8)])
    (ball_cons ni_21 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_26 : S 31146233885 7 1 :=
  p (lanes := [(13962104845,7)])
    (ball_cons ni_19 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_27 : S 31146235712 6 1 :=
  p (lanes := [(31138633536,7)])
    (ball_cons ni_22 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_28 : S 31146235741 9 1 :=
  p (lanes := [(30072227612,7),(31146235712,7),(13962105677,8),(31146116957,8),(31146233885,8)])
    (ball_cons ni_24 (ball_cons ni_27 (ball_cons ni_23 (ball_cons ni_25 (ball_cons ni_26 ball_nil))))) (by decide +kernel)

def ni_main_lanes : List (Nat × Nat) := [(2396160,4),(9663676425,4),(16106128320,6),(31138514752,6),(3408717,7),(2928651,8),(3670926,8),(31146235741,10)]
theorem ni_main_lanes_checked : ∀ p ∈ ni_main_lanes,
    S p.1 (p.2 - 1) 1 :=
  (ball_cons ni_1 (ball_cons ni_3 (ball_cons ni_8 (ball_cons ni_9 (ball_cons ni_11 (ball_cons ni_10 (ball_cons ni_12 (ball_cons ni_28 ball_nil))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_main : S 33294251999 11 1 :=
  p ni_main_lanes_checked (by decide +kernel)

end RestrictedI3543

namespace RestrictedI3927

open Base

open Search

def ni_inputs : List Nat := [63, 4032, 258048, 1056964608, 1090785345, 4363141380, 8726282760, 17452565520, 34905131040]

abbrev S := SubRefuteNI ni_inputs
theorem p {M K B : Nat} {lanes : List (Nat × Nat)}
    (hL : ∀ q ∈ lanes, S q.1 (q.2 - 1) B)
    (h : runNodeNI true ni_inputs M K B lanes = true) : S M K B :=
  prove_nodeNI true ni_inputs hL h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_0 : S 1597824 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_1 : S 2622090 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_2 : S 2662410 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_3 : S 102236544 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_4 : S 102260736 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_5 : S 6442451334 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_6 : S 6444024192 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_7 : S 6543114246 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_8 : S 6544687104 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_9 : S 10740039690 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_10 : S 10905190410 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_11 : S 1864128 7 1 :=
  p (lanes := [(1597824,5)])
    (ball_cons ni_0 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_12 : S 2928651 6 1 :=
  p (lanes := [(2662410,5)])
    (ball_cons ni_2 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_13 : S 2929344 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_14 : S 119275968 6 1 :=
  p (lanes := [(102236544,5)])
    (ball_cons ni_3 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_15 : S 119304192 6 1 :=
  p (lanes := [(102260736,5)])
    (ball_cons ni_4 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_16 : S 11811160779 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_17 : S 11811205824 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_18 : S 15036055566 4 1 :=
  p (lanes := [(10740039690,4)])
    (ball_cons ni_9 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_19 : S 15036056448 4 1 :=
  p (lanes := [(6444024192,4)])
    (ball_cons ni_6 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_20 : S 15270936576 4 1 :=
  p (lanes := [(6544687104,4)])
    (ball_cons ni_8 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_21 : S 1864135 8 1 :=
  p (lanes := [(1864128,8)])
    (ball_cons ni_11 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_22 : S 2929355 8 1 :=
  p (lanes := [(2622090,5),(2662410,5),(2929344,6),(2928651,7)])
    (ball_cons ni_1 (ball_cons ni_2 (ball_cons ni_13 (ball_cons ni_12 ball_nil)))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_23 : S 3994560 8 1 :=
  p (lanes := [(1864128,8)])
    (ball_cons ni_11 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_24 : S 16110120975 7 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

def ni_main_lanes : List (Nat × Nat) := [(6442451334,5),(6543114246,5),(10905190410,5),(15036055566,5),(15036056448,5),(15270936576,5),(11811160779,6),(11811205824,6),(119275968,7),(119304192,7),(16110120975,8),(1864135,9),(2929355,9),(3994560,9)]
theorem ni_main_lanes_checked : ∀ p ∈ ni_main_lanes,
    S p.1 (p.2 - 1) 1 :=
  (ball_cons ni_5 (ball_cons ni_7 (ball_cons ni_10 (ball_cons ni_18 (ball_cons ni_19 (ball_cons ni_20 (ball_cons ni_16 (ball_cons ni_17 (ball_cons ni_14 (ball_cons ni_15 (ball_cons ni_24 (ball_cons ni_21 (ball_cons ni_22 (ball_cons ni_23 ball_nil))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_main : S 16361780175 11 1 :=
  p ni_main_lanes_checked (by decide +kernel)

end RestrictedI3927

namespace ScopedI2007Old137

open Base

open Search

def ni_inputs : List Nat := [63, 4032, 258048, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520]

def ni_main_lanes : List (Nat × Nat) := []
theorem ni_main_lanes_checked : ∀ p ∈ ni_main_lanes,
    SubRefuteNI ni_inputs p.1 (p.2 - 1) 1 :=
  ball_nil

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_main : SubRefuteNI ni_inputs 50478379055 8 1 :=
  prove_nodeNI true ni_inputs ni_main_lanes_checked (by decide +kernel)

end ScopedI2007Old137

namespace RestrictedI2007
open Base
open Search

def ni_inputs : List Nat := [63, 4032, 258048, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520]

abbrev S := SubRefuteNI ni_inputs
theorem p {M K B : Nat} {lanes : List (Nat × Nat)}
    (hL : ∀ q ∈ lanes, S q.1 (q.2 - 1) B)
    (h : runNodeNI true ni_inputs M K B lanes = true) : S M K B :=
  prove_nodeNI true ni_inputs hL h

theorem ni_inputs_sub : ni_inputs ⊆ INP_ALL := by decide +kernel

theorem ni_old137 : S 50478379055 8 1 :=
  ScopedI2007Old137.ni_main

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_0 : S 1331200 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_1 : S 2359305 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_2 : S 2396160 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_3 : S 2621450 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_4 : S 85196800 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_5 : S 102236160 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_6 : S 2928651 6 1 :=
  p (lanes := [(2359305,4),(2396160,4),(2621450,4)])
    (ball_cons ni_1 (ball_cons ni_2 (ball_cons ni_3 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_7 : S 119304192 6 1 :=
  p (lanes := [(1331200,4),(85196800,4),(102236160,4)])
    (ball_cons ni_0 (ball_cons ni_4 (ball_cons ni_5 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_8 : S 749731884 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_9 : S 10383399 6 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_10 : S 11448363 6 1 :=
  p (lanes := [(2928651,7)])
    (ball_cons ni_6 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_11 : S 664694784 6 1 :=
  p (lanes := [(119304192,7)])
    (ball_cons ni_7 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_12 : S 732868608 6 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_13 : S 766771245 8 1 :=
  p (lanes := [(749731884,6)])
    (ball_cons ni_8 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_14 : S 766955520 7 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_15 : S 783810606 8 1 :=
  p (lanes := [(749731884,6)])
    (ball_cons ni_8 ball_nil) (by decide +kernel)

def ni_main_lanes : List (Nat × Nat) := [(766955520,8),(732868608,7),(11448363,7),(664694784,7),(10383399,7),(783810606,9),(766771245,9),(50478379055,9)]
theorem ni_main_lanes_checked : ∀ p ∈ ni_main_lanes,
    S p.1 (p.2 - 1) 1 :=
  (ball_cons ni_14 (ball_cons ni_12 (ball_cons ni_10 (ball_cons ni_11 (ball_cons ni_9 (ball_cons ni_15 (ball_cons ni_13 (ball_cons ni_old137 ball_nil))))))))

end RestrictedI2007

namespace Search

open Base
open Compute

theorem expand_refuteN (strongZero : Bool) (cell target ngoal m60 guard k : Nat)
    (L : List (Nat × St))
    (h1 : L.all (fun s => !isGoalW target s.2.ws) = true)
    (h2 : (L.flatMap (fun s => kidsN strongZero cell m60 guard (k + 2) s.1 s.2)).all
      (fun s => !noptN strongZero cell target ngoal m60 guard
        (k + 2) s.1 s.2.ls s.2.pz s.2.ws) = true) :
    L.all (fun s => !noptN strongZero cell target ngoal m60 guard
      (k + 3) s.1 s.2.ls s.2.pz s.2.ws) = true := by
  rw [List.all_eq_true]
  intro s hs
  change !stepN strongZero cell target m60 guard (k + 2) s.1
    (noptN strongZero cell target ngoal m60 guard (k + 2))
    s.2.ls s.2.pz s.2.ws = true
  rw [stepN_eq]
  have hng : isGoalW target s.2.ws = false := by
    simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsN strongZero cell m60 guard (k + 2) s.1 s.2).any
      (fun c => noptN strongZero cell target ngoal m60 guard
        (k + 2) c.1 c.2.ls c.2.pz c.2.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap
        (fun s => kidsN strongZero cell m60 guard (k + 2) s.1 s.2) :=
      List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have hfalse := List.all_eq_true.mp h2 c hm
    simp [hnc] at hfalse

theorem all_take_drop_merge {α : Type*} (L : List α) (p : α → Bool) (n : Nat)
    (ht : (L.take n).all p = true)
    (hd : (L.drop n).all p = true) : L.all p = true := by
  calc
    L.all p = (L.take n ++ L.drop n).all p :=
      congrArg (fun xs => xs.all p) (List.take_append_drop n L).symm
    _ = true := by simp only [List.all_append, ht, hd, Bool.and_self]

theorem all_drop_take_merge {α : Type*} (L : List α) (p : α → Bool)
    (start count : Nat)
    (ht : ((L.drop start).take count).all p = true)
    (hd : (L.drop (start + count)).all p = true) :
    (L.drop start).all p = true := by
  apply all_take_drop_merge (L.drop start) p count ht
  simpa only [List.drop_drop] using hd

theorem all_drop_of_length_le {α : Type*} (L : List α) (p : α → Bool) (n : Nat)
    (hlen : L.length ≤ n) : (L.drop n).all p = true := by
  simp only [List.drop_eq_nil_of_le hlen, List.all_nil]

end Search

namespace Search

open Base
open Compute

theorem runNodeNI_eq_tagged (strongZero : Bool) (I : List Nat)
    (M K budget : Nat) (lanes : List (Nat × Nat)) :
    runNodeNI strongZero I M K budget lanes =
      (let target := TARGET_FULL &&& M
       let ngoal := M ^^^ target
       let m60 := 2 ^ (mkPairs M target (List.range NM)).length - 1
       let guard := packedGuard lanes.length
       checkNodeI I M target ngoal m60 guard (packedBInit K lanes) K lanes
           (mkInpwI I M target lanes) &&
         ((rootsNI I M target K lanes).map (fun s => (budget, s))).all
           (fun s => !noptN strongZero M target ngoal m60 guard
             K s.1 s.2.ls s.2.pz s.2.ws)) := by
  simp only [runNodeNI, List.all_map, Function.comp_def]

end Search

namespace NI2007Case
open Base
open Compute
open Search

def inputs : List Nat := [63, 4032, 258048, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520]
def cell : Nat := 51266908207
def target : Nat := TARGET_FULL &&& cell
def ngoal : Nat := cell ^^^ target
def gateCount : Nat := 11
def notBudget : Nat := 1
def lanes : List (Nat × Nat) := [(766955520,8),(732868608,7),(11448363,7),(664694784,7),(10383399,7),(783810606,9),(766771245,9),(50478379055,9)]
def m60 : Nat := 2 ^ (mkPairs cell target (List.range NM)).length - 1
def guard : Nat := packedGuard lanes.length
def notGoal (s : Nat × St) : Bool := !isGoalW target s.2.ws
def refuted (k : Nat) (s : Nat × St) : Bool :=
  !noptN true cell target ngoal m60 guard k s.1 s.2.ls s.2.pz s.2.ws

def statesR : List (Nat × St) :=
  (rootsNI inputs cell target gateCount lanes).map (fun s => (notBudget, s))

def statesR_0 : List (Nat × St) :=
  ((statesR.drop 0).take 1).flatMap
    (fun s => kidsN true cell m60 guard 10 s.1 s.2)

def statesR_0_0 : List (Nat × St) :=
  ((statesR_0.drop 0).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

def statesR_0_8 : List (Nat × St) :=
  ((statesR_0.drop 8).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_0_0_6 :
    ((statesR_0_0.drop 0).take 6).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_0_6_20 :
    ((statesR_0_0.drop 6).take 20).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0_0 : statesR_0_0.length = 26 := by decide +kernel

theorem allR_0_0 : statesR_0_0.all (refuted 9) = true := by
  have tail_26 : (statesR_0_0.drop 26).all (refuted 9) = true :=
    all_drop_of_length_le statesR_0_0 (refuted 9) 26 (Nat.le_of_eq lengthR_0_0)
  have tail_6 : (statesR_0_0.drop 6).all (refuted 9) = true :=
    all_drop_take_merge statesR_0_0 (refuted 9) 6 20 sliceR_0_0_6_20 tail_26
  have tail_0 : (statesR_0_0.drop 0).all (refuted 9) = true :=
    all_drop_take_merge statesR_0_0 (refuted 9) 0 6 sliceR_0_0_0_6 tail_6
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0_0 :
    ((statesR_0.drop 0).take 1).all notGoal = true := by decide +kernel

theorem liftR_0_0 : ((statesR_0.drop 0).take 1).all (refuted 10) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 7
    ((statesR_0.drop 0).take 1) nonGoalR_0_0 allR_0_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_1_2 :
    ((statesR_0.drop 1).take 2).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_3_1 :
    ((statesR_0.drop 3).take 1).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_4_4 :
    ((statesR_0.drop 4).take 4).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_8_0_8 :
    ((statesR_0_8.drop 0).take 8).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_8_8_16 :
    ((statesR_0_8.drop 8).take 16).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0_8 : statesR_0_8.length = 24 := by decide +kernel

theorem allR_0_8 : statesR_0_8.all (refuted 9) = true := by
  have tail_24 : (statesR_0_8.drop 24).all (refuted 9) = true :=
    all_drop_of_length_le statesR_0_8 (refuted 9) 24 (Nat.le_of_eq lengthR_0_8)
  have tail_8 : (statesR_0_8.drop 8).all (refuted 9) = true :=
    all_drop_take_merge statesR_0_8 (refuted 9) 8 16 sliceR_0_8_8_16 tail_24
  have tail_0 : (statesR_0_8.drop 0).all (refuted 9) = true :=
    all_drop_take_merge statesR_0_8 (refuted 9) 0 8 sliceR_0_8_0_8 tail_8
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0_8 :
    ((statesR_0.drop 8).take 1).all notGoal = true := by decide +kernel

theorem liftR_0_8 : ((statesR_0.drop 8).take 1).all (refuted 10) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 7
    ((statesR_0.drop 8).take 1) nonGoalR_0_8 allR_0_8


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_9_1 :
    ((statesR_0.drop 9).take 1).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_10_4 :
    ((statesR_0.drop 10).take 4).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_14_2 :
    ((statesR_0.drop 14).take 2).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_16_11 :
    ((statesR_0.drop 16).take 11).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0 : statesR_0.length = 27 := by decide +kernel

theorem allR_0 : statesR_0.all (refuted 10) = true := by
  have tail_27 : (statesR_0.drop 27).all (refuted 10) = true :=
    all_drop_of_length_le statesR_0 (refuted 10) 27 (Nat.le_of_eq lengthR_0)
  have tail_16 : (statesR_0.drop 16).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 16 11 sliceR_0_16_11 tail_27
  have tail_14 : (statesR_0.drop 14).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 14 2 sliceR_0_14_2 tail_16
  have tail_10 : (statesR_0.drop 10).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 10 4 sliceR_0_10_4 tail_14
  have tail_9 : (statesR_0.drop 9).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 9 1 sliceR_0_9_1 tail_10
  have tail_8 : (statesR_0.drop 8).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 8 1 liftR_0_8 tail_9
  have tail_4 : (statesR_0.drop 4).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 4 4 sliceR_0_4_4 tail_8
  have tail_3 : (statesR_0.drop 3).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 3 1 sliceR_0_3_1 tail_4
  have tail_1 : (statesR_0.drop 1).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 1 2 sliceR_0_1_2 tail_3
  have tail_0 : (statesR_0.drop 0).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 0 1 liftR_0_0 tail_1
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0 :
    ((statesR.drop 0).take 1).all notGoal = true := by decide +kernel

theorem liftR_0 : ((statesR.drop 0).take 1).all (refuted 11) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 8
    ((statesR.drop 0).take 1) nonGoalR_0 allR_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR : statesR.length = 1 := by decide +kernel

theorem allR : statesR.all (refuted 11) = true := by
  have tail_1 : (statesR.drop 1).all (refuted 11) = true :=
    all_drop_of_length_le statesR (refuted 11) 1 (Nat.le_of_eq lengthR)
  have tail_0 : (statesR.drop 0).all (refuted 11) = true :=
    all_drop_take_merge statesR (refuted 11) 0 1 liftR_0 tail_1
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nodeParameters :
    checkNodeI inputs cell target ngoal m60 guard (packedBInit gateCount lanes)
      gateCount lanes (mkInpwI inputs cell target lanes) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem refutedNode : runNodeNI true inputs cell gateCount notBudget lanes = true := by
  have hr : statesR.all (refuted gateCount) = true := by
    simpa only [gateCount] using allR
  have hc := nodeParameters
  dsimp only [statesR, refuted, target, ngoal, m60, guard] at hr hc
  have hf : refuted gateCount = (fun s : Nat × St =>
      !noptN true cell (TARGET_FULL &&& cell) (cell ^^^ (TARGET_FULL &&& cell))
        (2 ^ (mkPairs cell (TARGET_FULL &&& cell) (List.range NM)).length - 1)
        (packedGuard lanes.length) gateCount s.1 s.2.ls s.2.pz s.2.ws) := by
    funext s
    simp only [refuted, target, ngoal, m60, guard]
  rw [hf] at hr
  rw [runNodeNI_eq_tagged]
  simp only [Bool.and_eq_true]
  exact ⟨hc, hr⟩

theorem lowerBound
    (hL : ∀ p ∈ lanes, SubRefuteNI inputs p.1 (p.2 - 1) notBudget) :
    SubRefuteNI inputs cell gateCount notBudget :=
  prove_nodeNI true inputs hL refutedNode

end NI2007Case

namespace RestrictedI2007

open Search

theorem ni_main : SubRefuteNI ni_inputs 51266908207 11 1 :=
  NI2007Case.lowerBound ni_main_lanes_checked

end RestrictedI2007

namespace Search
open Base
open Budget
  (buildN livePorN liveTraceN livePorN_to_trace exists_min_porN LaneInvN laneInvN_guard)
open Compute

def rootSearchRefutedN (strongZero : Bool) (M K budget : Nat)
    (lanes : List (Nat × Nat)) (s : St) : Bool :=
  !noptN strongZero M (TARGET_FULL &&& M) (M ^^^ (TARGET_FULL &&& M))
    (2 ^ (mkPairs M (TARGET_FULL &&& M) (List.range NM)).length - 1)
    (packedGuard lanes.length) K budget s.ls s.pz s.ws

theorem buildNI_refuted_of_mixed_roots (strongZero : Bool) (I : List Nat)
    {M K budget : Nat} {lanes : List (Nat × Nat)}
    (hchk : checkRootNodeI I M K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteNI I p.1 (p.2 - 1) budget)
    (hRoots : ∀ s ∈ rootsNI I M (TARGET_FULL &&& M) K lanes,
      RootProjection.RefutesInputN (s.ws.map W.tt) M K budget ∨
      rootSearchRefutedN strongZero M K budget lanes s = true) :
    SubRefuteNI I M K budget := by
  unfold checkRootNodeI at hchk
  apply prove_submatNI_mixed strongZero I hchk hL
  simpa [rootsNI, RootProjection.RefutesInputN,
    rootSearchRefutedN, Bool.not_eq_true'] using hRoots

end Search

namespace RowSymmetry
open Base
open Budget (buildN)
open Search (SubRefuteN)

theorem buildN_map {α β : Type} [DecidableEq α] [DecidableEq β]
    {bopA : α → α → Finset α} {uopA : α → Finset α} {goalA : α}
    {bopB : β → β → Finset β} {uopB : β → Finset β} {goalB : β}
    (f : α → β) (hf : Function.Injective f) (hg : f goalA = goalB)
    (hbin : ∀ a b z, z ∈ bopA a b → f z ∈ bopB (f a) (f b))
    (hun : ∀ a z, z ∈ uopA a → f z ∈ uopB (f a))
    {k budget : Nat} {av : Finset α} (h : buildN bopA uopA goalA k budget av) :
    buildN bopB uopB goalB k budget (av.image f) := by
  induction k generalizing budget av with
  | zero =>
    change goalB ∈ av.image f
    rw [← hg]
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ |
      ⟨a, ha, z, hz, remaining, hbudget, tail⟩
    · exact Or.inl (ih skip)
    · refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha,
        f b, Finset.mem_image_of_mem f hb, fun he => hab (hf he), f z, hbin a b z hz, ?_⟩)
      simpa only [Finset.image_insert] using ih tail
    · refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha,
        f z, hun a z hz, remaining, hbudget, ?_⟩)
      simpa only [Finset.image_insert] using ih tail

end RowSymmetry

namespace InputPermutation
open Base
open Budget (buildN buildN_subset)
open Search
open RowSymmetry (buildN_map)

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

theorem permGateWord_buildN (xs : List (Nat × Nat)) {M target k budget : Nat}
    {av : Finset Nat} (h : buildN (bopM M) (uopM M) target k budget av) :
    buildN (bopM (permGateWord xs M)) (uopM (permGateWord xs M))
      (permGateWord xs target) k budget (av.image (permGateWord xs)) := by
  apply buildN_map (permGateWord xs) (permGateWord_inj xs) rfl ?_ ?_ h
  · intro a b z hz
    obtain ⟨hop, hz0, hzM⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hop ⊢
      rcases hop with rfl | rfl
      · exact Or.inl (permGateWord_and xs a b)
      · exact Or.inr (permGateWord_or xs a b)
    · intro he; apply hz0; apply permGateWord_inj xs
      simpa only [permGateWord_zero] using he
    · exact fun he => hzM (permGateWord_inj xs he)
  · intro a z hz
    obtain ⟨hop, hz0, hzM⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
    · have he : z = M ^^^ a := Finset.mem_singleton.mp hop
      exact Finset.mem_singleton.mpr (by rw [he, permGateWord_xor])
    · intro he; apply hz0; apply permGateWord_inj xs
      simpa only [permGateWord_zero] using he
    · exact fun he => hzM (permGateWord_inj xs he)

theorem transportNI (xs : List (Nat × Nat)) {I J : List Nat} {M M' k budget : Nat}
    (hM : permGateWord xs M = M')
    (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMI I M).image (permGateWord xs) ⊆ avMI J M')
    (h : SubRefuteNI J M' k budget) : SubRefuteNI I M k budget := by
  intro hb
  have hb' := permGateWord_buildN xs hb
  rw [hM, hT] at hb'
  exact h (buildN_subset hb' hA)

end InputPermutation

namespace CriticalI2047
open Base
open Search
open RootProjection
open InputPermutation


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootInputs975 : List Nat := [47, 3008, 192512, 12320768, 17043521, 34087042, 68174084, 136348168]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootInputs983 : List Nat := [47, 3008, 192512, 788529152, 17043521, 34087042, 68174084, 136348168]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootInputs987 : List Nat := [47, 3008, 12320768, 788529152, 17043521, 34087042, 68174084, 136348168]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootInputs989 : List Nat := [47, 192512, 12320768, 788529152, 17043521, 34087042, 68174084, 136348168]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootInputs990 : List Nat := [3008, 192512, 12320768, 788529152, 17043521, 34087042, 68174084, 136348168]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rootInputs991 : List Nat := [47, 3008, 192512, 12320768, 788529152, 17043521, 34087042, 68174084, 136348168]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def trianglePerm0 : List (Nat × Nat) := [(11,29),(9,27),(7,24),(19,26),(11,23),(9,21),(8,18),(7,20),(0,2),(0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem triangle0 : SubRefuteNI (inputSet 2045) 12061614 8 1 :=
  transportNI trianglePerm0 (I := inputSet 2045)
    (J := RestrictedI2007.ni_inputs)
    (M := 12061614) (M' := 766771245)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    RestrictedI2007.ni_13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def trianglePerm1 : List (Nat × Nat) := [(23,29),(21,27),(20,24),(18,26),(0,2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem triangle1 : SubRefuteNI (inputSet 2031) 766771245 8 1 :=
  transportNI trianglePerm1 (I := inputSet 2031)
    (J := RestrictedI2007.ni_inputs)
    (M := 766771245) (M' := 766771245)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    RestrictedI2007.ni_13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def trianglePerm2 : List (Nat × Nat) := [(18,19),(11,29),(9,27),(8,26),(7,24),(0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem triangle2 : SubRefuteNI (inputSet 2039) 12061614 8 1 :=
  transportNI trianglePerm2 (I := inputSet 2039)
    (J := RestrictedI2007.ni_inputs)
    (M := 12061614) (M' := 766771245)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    RestrictedI2007.ni_13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def trianglePerm3 : List (Nat × Nat) := [(24,27),(5,23),(3,18),(2,20),(0,21)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem triangle3 : SubRefuteNI (inputSet 2046) 766771245 8 1 :=
  transportNI trianglePerm3 (I := inputSet 2046)
    (J := RestrictedI2007.ni_inputs)
    (M := 766771245) (M' := 766771245)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    RestrictedI2007.ni_13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root989_refuted : RefutesInputN rootInputs989 801045487 11 1 :=
  input_refuted_of_projection (M' := 12061614) (threshold := 8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (SubRefuteNI_of_avMI_subset (by decide +kernel) triangle0)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root975_refuted : RefutesInputN rootInputs975 801045487 11 1 :=
  input_refuted_of_projection (M' := 766771245) (threshold := 8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (SubRefuteNI_of_avMI_subset (by decide +kernel) triangle1)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root983_refuted : RefutesInputN rootInputs983 801045487 11 1 :=
  input_refuted_of_projection (M' := 12061614) (threshold := 8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (SubRefuteNI_of_avMI_subset (by decide +kernel) triangle2)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root990_refuted : RefutesInputN rootInputs990 801045487 11 1 :=
  input_refuted_of_projection (M' := 766771245) (threshold := 8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (SubRefuteNI_of_avMI_subset (by decide +kernel) triangle3)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def projectedInputs : List (List Nat) :=
  [rootInputs975, rootInputs983, rootInputs989, rootInputs990]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem projectedInputs_refuted : ∀ I ∈ projectedInputs,
    RefutesInputN I 801045487 11 1 :=
  ball_cons root975_refuted (ball_cons root983_refuted
    (ball_cons root989_refuted (ball_cons root990_refuted ball_nil)))

end CriticalI2047

namespace CriticalI2047
open Base
open Compute
open Search
open RootProjection


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def inputs : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cell : Nat := 801045487
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def target : Nat := TARGET_FULL &&& cell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ngoal : Nat := cell ^^^ target
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gateCount : Nat := 11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def notBudget : Nat := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lanes : List (Nat × Nat) := [(12516335,10),(732871403,10),(800852975,10),(801042479,10),(801045440,9),(10385895,8),(11983725,8),(654473703,8),(664537575,8),(664694823,8),(732695275,8),(732868651,8),(766774125,8),(766955565,8),(178923,7),(11274987,7),(12061614,7),(732868608,7),(754977645,7),(766955520,7),(783810606,7),(11448363,6),(587348195,6),(664537536,6),(721423083,6),(2929344,6),(596379875,5),(732695232,5),(145635,5),(11012778,5),(238608384,5),(587348160,5),(630456357,5),(647495718,5),(688036416,5),(698613801,5),(715653162,5),(749731884,5),(174762,4),(11184768,4),(596520960,4),(620759397,4),(637689894,4),(704815146,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m60 : Nat := 2 ^ (mkPairs cell target (List.range NM)).length - 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def guard : Nat := packedGuard lanes.length

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def allRoots : List St := rootsNI inputs cell target gateCount lanes
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def allStates : List (Nat × St) := allRoots.map (fun s => (notBudget, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def projectedRoot (s : St) : Bool := projectedInputs.contains (s.ws.map W.tt)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def directRoots : List St := allRoots.filter (fun s => !projectedRoot s)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def directStates : List (Nat × St) := directRoots.map (fun s => (notBudget, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def selectedStates : List (Nat × St) :=
  (allStates.drop 2).take 1 ++ (allStates.drop 5).take 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def taggedRefuted (s : Nat × St) : Bool :=
  !noptN true cell target ngoal m60 guard gateCount s.1 s.2.ls s.2.pz s.2.ws

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root_check : checkRootNodeI inputs cell gateCount lanes = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directStates_eq_selectedStates : directStates = selectedStates := by
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem directRoots_tagged :
    directRoots.all (rootSearchRefutedN true cell gateCount notBudget lanes) =
      directStates.all taggedRefuted := by
  simp only [directStates, List.all_map, Function.comp_def]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem critical_refuted_of_direct
    (hL : ∀ p ∈ lanes, SubRefuteNI inputs p.1 (p.2 - 1) notBudget)
    (hSearch : selectedStates.all taggedRefuted = true) :
    SubRefuteNI inputs cell gateCount notBudget := by
  have hD : directRoots.all (rootSearchRefutedN true cell gateCount notBudget lanes) = true := by
    rw [directRoots_tagged, directStates_eq_selectedStates]
    exact hSearch
  apply buildNI_refuted_of_mixed_roots true inputs root_check hL
  intro s hs
  by_cases hp : projectedRoot s = true
  · left
    have hm : s.ws.map W.tt ∈ projectedInputs := by
      simpa only [projectedRoot, List.contains_iff_mem] using hp
    exact projectedInputs_refuted _ hm
  · right
    have hm : s ∈ directRoots := by
      apply List.mem_filter.mpr
      exact ⟨hs, by simpa only [Bool.not_eq_true'] using Bool.eq_false_iff.mpr hp⟩
    exact List.all_eq_true.mp hD s hm

end CriticalI2047

namespace CriticalI2047
open Base
open Search
open RootProjection
open InputPermutation


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def rowSwap : List (Nat × Nat) :=
  [(18,30),(19,31),(20,32),(21,33),(22,34),(23,35)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem critical_row5
    (hcore : SubRefuteNI inputs cell gateCount notBudget) :
    SubRefuteNI inputs 1073741823 12 1 :=
  prove_nodeNI true inputs (lanes := [(801045487,12)])
    (ball_cons hcore ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem critical_row3
    (hcore : SubRefuteNI inputs cell gateCount notBudget) :
    SubRefuteNI inputs 68702961663 12 1 :=
  transportNI rowSwap (I := inputs) (J := inputs)
    (M := 68702961663) (M' := 1073741823)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (critical_row5 hcore)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem inputs_eq_inputSet : inputs = inputSet 2047 := by rfl

end CriticalI2047

namespace RestrictedI2047

open Base

open Search

def ni_inputs : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520]

abbrev S := SubRefuteNI ni_inputs
theorem p {M K B : Nat} {lanes : List (Nat × Nat)}
    (hL : ∀ q ∈ lanes, S q.1 (q.2 - 1) B)
    (h : runNodeNI true ni_inputs M K B lanes = true) : S M K B :=
  prove_nodeNI true ni_inputs hL h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_0 : S 45771 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_1 : S 54093 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_2 : S 145635 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_3 : S 153957 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_4 : S 158118 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_5 : S 174762 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_6 : S 2884299 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_7 : S 2928651 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_8 : S 2929344 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_9 : S 3408717 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_10 : S 3461133 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_11 : S 3461952 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_12 : S 9850917 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_13 : S 9963942 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_14 : S 11012778 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_15 : S 11184768 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_16 : S 11537196 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_17 : S 119275968 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_18 : S 119304192 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_19 : S 238608384 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_20 : S 587348160 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_21 : S 596379840 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_22 : S 596520960 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_23 : S 620759397 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_24 : S 630456357 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_25 : S 637689894 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_26 : S 647495718 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_27 : S 687868521 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_28 : S 688036416 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_29 : S 698613801 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_30 : S 698781696 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_31 : S 704815146 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_32 : S 715653162 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_33 : S 715825152 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_34 : S 749731884 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_35 : S 162279 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_36 : S 162279 6 1 :=
  p (lanes := [(153957,4),(158118,4),(145635,5)])
    (ball_cons ni_3 (ball_cons ni_4 (ball_cons ni_2 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_37 : S 178923 6 1 :=
  p (lanes := [(145635,5)])
    (ball_cons ni_2 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_38 : S 2929355 7 1 :=
  p (lanes := [(45771,6),(2884299,6),(2928651,6),(2929344,6)])
    (ball_cons ni_0 (ball_cons ni_6 (ball_cons ni_7 (ball_cons ni_8 ball_nil)))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_39 : S 3461965 7 1 :=
  p (lanes := [(54093,6),(3408717,6),(3461133,6),(3461952,6)])
    (ball_cons ni_1 (ball_cons ni_9 (ball_cons ni_10 (ball_cons ni_11 ball_nil)))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_40 : S 3994560 6 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_41 : S 10226151 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_42 : S 10383399 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_43 : S 11274987 6 1 :=
  p (lanes := [(11012778,5)])
    (ball_cons ni_14 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_44 : S 11448363 5 1 :=
  p (lanes := [(2928651,6)])
    (ball_cons ni_7 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_45 : S 11799405 6 1 :=
  p (lanes := [(11537196,5)])
    (ball_cons ni_16 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_46 : S 11980845 6 1 :=
  p (lanes := [(9850917,5)])
    (ball_cons ni_12 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_47 : S 12061614 6 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_48 : S 255591360 6 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_49 : S 587348195 5 1 :=
  p (lanes := [(145635,5),(587348160,5)])
    (ball_cons ni_2 (ball_cons ni_20 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_50 : S 596379875 4 1 :=
  p (lanes := [(596379840,4)])
    (ball_cons ni_21 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_51 : S 654313959 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_52 : S 664537536 5 1 :=
  p (lanes := [(119275968,6)])
    (ball_cons ni_17 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_53 : S 664694784 5 1 :=
  p (lanes := [(119304192,6)])
    (ball_cons ni_18 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_54 : S 704817834 4 1 :=
  p (lanes := [(704815146,4)])
    (ball_cons ni_31 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_55 : S 721423083 5 1 :=
  p (lanes := [(687868521,5)])
    (ball_cons ni_27 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_56 : S 732695232 4 1 :=
  p (lanes := [(596379840,4)])
    (ball_cons ni_21 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_57 : S 732868608 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_58 : S 732868608 6 1 :=
  p (lanes := [(596520960,4),(715825152,4),(698781696,5)])
    (ball_cons ni_22 (ball_cons ni_33 (ball_cons ni_30 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_59 : S 754977645 6 1 :=
  p (lanes := [(687868521,5)])
    (ball_cons ni_27 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_60 : S 766771245 6 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_61 : S 766955520 6 1 :=
  p (lanes := [(698781696,5)])
    (ball_cons ni_30 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_62 : S 783810606 6 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_63 : S 195567 7 1 :=
  p (lanes := [(178923,7)])
    (ball_cons ni_37 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_64 : S 12513327 7 1 :=
  p (lanes := [(11980845,7)])
    (ball_cons ni_46 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_65 : S 12516288 6 1 :=
  p (lanes := [(3994560,7)])
    (ball_cons ni_40 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_66 : S 800852928 6 1 :=
  p (lanes := [(255591360,7)])
    (ball_cons ni_48 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_67 : S 801042432 7 1 :=
  p (lanes := [(766955520,7)])
    (ball_cons ni_61 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_68 : S 10385895 7 1 :=
  p (lanes := [(9963942,5),(162279,6),(10383399,6)])
    (ball_cons ni_13 (ball_cons ni_35 (ball_cons ni_42 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_69 : S 11451115 7 1 :=
  p (lanes := [(2929355,8)])
    (ball_cons ni_38 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_70 : S 11983725 7 1 :=
  p (lanes := [(3461965,8)])
    (ball_cons ni_39 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_71 : S 654473703 7 1 :=
  p (lanes := [(587348160,5),(587348195,6),(162279,7)])
    (ball_cons ni_20 (ball_cons ni_49 (ball_cons ni_36 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_72 : S 664537575 7 1 :=
  p (lanes := [(647495718,5),(654313959,5),(10226151,6),(664537536,6)])
    (ball_cons ni_26 (ball_cons ni_51 (ball_cons ni_41 (ball_cons ni_52 ball_nil)))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_73 : S 664694823 7 1 :=
  p (lanes := [(647495718,5),(10383399,6),(664694784,6)])
    (ball_cons ni_26 (ball_cons ni_42 (ball_cons ni_53 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_74 : S 721599211 7 1 :=
  p (lanes := [(688036416,5),(704817834,5),(587348195,6),(721423083,6),(178923,7)])
    (ball_cons ni_28 (ball_cons ni_54 (ball_cons ni_49 (ball_cons ni_55 (ball_cons ni_37 ball_nil))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_75 : S 732695275 7 1 :=
  p (lanes := [(11274987,7)])
    (ball_cons ni_43 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_76 : S 732868651 7 1 :=
  p (lanes := [(715653162,5),(11448363,6),(732868608,6)])
    (ball_cons ni_32 (ball_cons ni_44 (ball_cons ni_57 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_77 : S 732871360 7 1 :=
  p (lanes := [(732868608,7)])
    (ball_cons ni_58 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_78 : S 766774125 7 1 :=
  p (lanes := [(766771245,7)])
    (ball_cons ni_60 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_79 : S 766955565 7 1 :=
  p (lanes := [(766955520,7)])
    (ball_cons ni_61 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_80 : S 12516335 9 1 :=
  p (lanes := [(11799405,7),(12061614,7),(12516288,7),(195567,8),(12513327,8),(10385895,8),(11451115,8),(11983725,8)])
    (ball_cons ni_45 (ball_cons ni_47 (ball_cons ni_65 (ball_cons ni_63 (ball_cons ni_64 (ball_cons ni_68 (ball_cons ni_69 (ball_cons ni_70 ball_nil)))))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_81 : S 732871403 9 1 :=
  p (lanes := [(587348160,5),(688036416,5),(698613801,5),(715653162,5),(596379875,5),(704817834,5),(11451115,8),(721599211,8),(732695275,8),(732868651,8),(732871360,8)])
    (ball_cons ni_20 (ball_cons ni_28 (ball_cons ni_29 (ball_cons ni_32 (ball_cons ni_50 (ball_cons ni_54 (ball_cons ni_69 (ball_cons ni_74 (ball_cons ni_75 (ball_cons ni_76 (ball_cons ni_77 ball_nil))))))))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_82 : S 800852975 9 1 :=
  p (lanes := [(11274987,7),(754977645,7),(783810606,7),(800852928,7),(664537575,8),(732695275,8),(766774125,8)])
    (ball_cons ni_43 (ball_cons ni_59 (ball_cons ni_62 (ball_cons ni_66 (ball_cons ni_72 (ball_cons ni_75 (ball_cons ni_78 ball_nil))))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_83 : S 801042479 9 1 :=
  p (lanes := [(783810606,7),(12513327,8),(801042432,8),(664694823,8),(732868651,8),(766955565,8)])
    (ball_cons ni_62 (ball_cons ni_64 (ball_cons ni_67 (ball_cons ni_73 (ball_cons ni_76 (ball_cons ni_79 ball_nil)))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_84 : S 801045440 8 1 :=
  p (lanes := [(732871360,8)])
    (ball_cons ni_77 ball_nil) (by decide +kernel)

def ni_main_lanes : List (Nat × Nat) := [(12516335,10),(732871403,10),(800852975,10),(801042479,10),(801045440,9),(10385895,8),(11983725,8),(654473703,8),(664537575,8),(664694823,8),(732695275,8),(732868651,8),(766774125,8),(766955565,8),(178923,7),(11274987,7),(12061614,7),(732868608,7),(754977645,7),(766955520,7),(783810606,7),(11448363,6),(587348195,6),(664537536,6),(721423083,6),(2929344,6),(596379875,5),(732695232,5),(145635,5),(11012778,5),(238608384,5),(587348160,5),(630456357,5),(647495718,5),(688036416,5),(698613801,5),(715653162,5),(749731884,5),(174762,4),(11184768,4),(596520960,4),(620759397,4),(637689894,4),(704815146,4)]
theorem ni_main_lanes_checked : ∀ p ∈ ni_main_lanes,
    S p.1 (p.2 - 1) 1 :=
  (ball_cons ni_80 (ball_cons ni_81 (ball_cons ni_82 (ball_cons ni_83 (ball_cons ni_84 (ball_cons ni_68 (ball_cons ni_70 (ball_cons ni_71 (ball_cons ni_72 (ball_cons ni_73 (ball_cons ni_75 (ball_cons ni_76 (ball_cons ni_78 (ball_cons ni_79 (ball_cons ni_37 (ball_cons ni_43 (ball_cons ni_47 (ball_cons ni_58 (ball_cons ni_59 (ball_cons ni_61 (ball_cons ni_62 (ball_cons ni_44 (ball_cons ni_49 (ball_cons ni_52 (ball_cons ni_55 (ball_cons ni_8 (ball_cons ni_50 (ball_cons ni_56 (ball_cons ni_2 (ball_cons ni_14 (ball_cons ni_19 (ball_cons ni_20 (ball_cons ni_24 (ball_cons ni_26 (ball_cons ni_28 (ball_cons ni_29 (ball_cons ni_32 (ball_cons ni_34 (ball_cons ni_5 (ball_cons ni_15 (ball_cons ni_22 (ball_cons ni_23 (ball_cons ni_25 (ball_cons ni_31 ball_nil))))))))))))))))))))))))))))))))))))))))))))

end RestrictedI2047


namespace I2047DirectChunks
open Base
open Compute
open Search

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def inputs : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cell : Nat := 801045487
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def target : Nat := TARGET_FULL &&& cell
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ngoal : Nat := cell ^^^ target
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def gateCount : Nat := 11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def notBudget : Nat := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lanes : List (Nat × Nat) := [(12516335,10),(732871403,10),(800852975,10),(801042479,10),(801045440,9),(10385895,8),(11983725,8),(654473703,8),(664537575,8),(664694823,8),(732695275,8),(732868651,8),(766774125,8),(766955565,8),(178923,7),(11274987,7),(12061614,7),(732868608,7),(754977645,7),(766955520,7),(783810606,7),(11448363,6),(587348195,6),(664537536,6),(721423083,6),(2929344,6),(596379875,5),(732695232,5),(145635,5),(11012778,5),(238608384,5),(587348160,5),(630456357,5),(647495718,5),(688036416,5),(698613801,5),(715653162,5),(749731884,5),(174762,4),(11184768,4),(596520960,4),(620759397,4),(637689894,4),(704815146,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def m60 : Nat := 2 ^ (mkPairs cell target (List.range NM)).length - 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def guard : Nat := packedGuard lanes.length
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def notGoal (s : Nat × St) : Bool := !isGoalW target s.2.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def refuted (k : Nat) (s : Nat × St) : Bool :=
  !noptN true cell target ngoal m60 guard k s.1 s.2.ls s.2.pz s.2.ws

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def allRootStates : List (Nat × St) :=
  (rootsNI inputs cell target gateCount lanes).map (fun s => (notBudget, s))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def selectedStates : List (Nat × St) := ((allRootStates.drop 2).take 1) ++ ((allRootStates.drop 5).take 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def statesR : List (Nat × St) := selectedStates

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def statesR_0 : List (Nat × St) :=
  ((statesR.drop 0).take 1).flatMap
    (fun s => kidsN true cell m60 guard 10 s.1 s.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def statesR_0_16 : List (Nat × St) :=
  ((statesR_0.drop 16).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def statesR_1 : List (Nat × St) :=
  ((statesR.drop 1).take 1).flatMap
    (fun s => kidsN true cell m60 guard 10 s.1 s.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def statesR_1_1 : List (Nat × St) :=
  ((statesR_1.drop 1).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def statesR_1_15 : List (Nat × St) :=
  ((statesR_1.drop 15).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def statesR_1_27 : List (Nat × St) :=
  ((statesR_1.drop 27).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def statesR_1_29 : List (Nat × St) :=
  ((statesR_1.drop 29).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def statesR_1_31 : List (Nat × St) :=
  ((statesR_1.drop 31).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem profileWires :
    statesR.map (fun s => s.2.ws.map W.tt) = [[47, 3008, 12320768, 788529152, 17043521, 34087042, 68174084, 136348168], [47, 3008, 192512, 12320768, 788529152, 17043521, 34087042, 68174084, 136348168]] := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_0_5 :
    ((statesR_0.drop 0).take 5).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_5_6 :
    ((statesR_0.drop 5).take 6).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_11_4 :
    ((statesR_0.drop 11).take 4).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_15_1 :
    ((statesR_0.drop 15).take 1).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_16_0_12 :
    ((statesR_0_16.drop 0).take 12).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_16_12_12 :
    ((statesR_0_16.drop 12).take 12).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0_16 : statesR_0_16.length = 24 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allR_0_16 : statesR_0_16.all (refuted 9) = true := by
  have tail_24 : (statesR_0_16.drop 24).all (refuted 9) = true :=
    all_drop_of_length_le statesR_0_16 (refuted 9) 24 (Nat.le_of_eq lengthR_0_16)
  have tail_12 : (statesR_0_16.drop 12).all (refuted 9) = true :=
    all_drop_take_merge statesR_0_16 (refuted 9) 12 12 sliceR_0_16_12_12 tail_24
  have tail_0 : (statesR_0_16.drop 0).all (refuted 9) = true :=
    all_drop_take_merge statesR_0_16 (refuted 9) 0 12 sliceR_0_16_0_12 tail_12
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0_16 :
    ((statesR_0.drop 16).take 1).all notGoal = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem liftR_0_16 : ((statesR_0.drop 16).take 1).all (refuted 10) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 7
    ((statesR_0.drop 16).take 1) nonGoalR_0_16 allR_0_16


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_17_5 :
    ((statesR_0.drop 17).take 5).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_22_7 :
    ((statesR_0.drop 22).take 7).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_29_11 :
    ((statesR_0.drop 29).take 11).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0 : statesR_0.length = 40 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allR_0 : statesR_0.all (refuted 10) = true := by
  have tail_40 : (statesR_0.drop 40).all (refuted 10) = true :=
    all_drop_of_length_le statesR_0 (refuted 10) 40 (Nat.le_of_eq lengthR_0)
  have tail_29 : (statesR_0.drop 29).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 29 11 sliceR_0_29_11 tail_40
  have tail_22 : (statesR_0.drop 22).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 22 7 sliceR_0_22_7 tail_29
  have tail_17 : (statesR_0.drop 17).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 17 5 sliceR_0_17_5 tail_22
  have tail_16 : (statesR_0.drop 16).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 16 1 liftR_0_16 tail_17
  have tail_15 : (statesR_0.drop 15).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 15 1 sliceR_0_15_1 tail_16
  have tail_11 : (statesR_0.drop 11).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 11 4 sliceR_0_11_4 tail_15
  have tail_5 : (statesR_0.drop 5).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 5 6 sliceR_0_5_6 tail_11
  have tail_0 : (statesR_0.drop 0).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 0 5 sliceR_0_0_5 tail_5
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0 :
    ((statesR.drop 0).take 1).all notGoal = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem liftR_0 : ((statesR.drop 0).take 1).all (refuted 11) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 8
    ((statesR.drop 0).take 1) nonGoalR_0 allR_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_0_1 :
    ((statesR_1.drop 0).take 1).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_1_0_17 :
    ((statesR_1_1.drop 0).take 17).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_1_17_4 :
    ((statesR_1_1.drop 17).take 4).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_1_21_11 :
    ((statesR_1_1.drop 21).take 11).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_1_1 : statesR_1_1.length = 32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allR_1_1 : statesR_1_1.all (refuted 9) = true := by
  have tail_32 : (statesR_1_1.drop 32).all (refuted 9) = true :=
    all_drop_of_length_le statesR_1_1 (refuted 9) 32 (Nat.le_of_eq lengthR_1_1)
  have tail_21 : (statesR_1_1.drop 21).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_1 (refuted 9) 21 11 sliceR_1_1_21_11 tail_32
  have tail_17 : (statesR_1_1.drop 17).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_1 (refuted 9) 17 4 sliceR_1_1_17_4 tail_21
  have tail_0 : (statesR_1_1.drop 0).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_1 (refuted 9) 0 17 sliceR_1_1_0_17 tail_17
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_1_1 :
    ((statesR_1.drop 1).take 1).all notGoal = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem liftR_1_1 : ((statesR_1.drop 1).take 1).all (refuted 10) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 7
    ((statesR_1.drop 1).take 1) nonGoalR_1_1 allR_1_1


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_2_5 :
    ((statesR_1.drop 2).take 5).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_7_2 :
    ((statesR_1.drop 7).take 2).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_9_2 :
    ((statesR_1.drop 9).take 2).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_11_3 :
    ((statesR_1.drop 11).take 3).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_14_1 :
    ((statesR_1.drop 14).take 1).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_15_0_8 :
    ((statesR_1_15.drop 0).take 8).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_15_8_16 :
    ((statesR_1_15.drop 8).take 16).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_1_15 : statesR_1_15.length = 24 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allR_1_15 : statesR_1_15.all (refuted 9) = true := by
  have tail_24 : (statesR_1_15.drop 24).all (refuted 9) = true :=
    all_drop_of_length_le statesR_1_15 (refuted 9) 24 (Nat.le_of_eq lengthR_1_15)
  have tail_8 : (statesR_1_15.drop 8).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_15 (refuted 9) 8 16 sliceR_1_15_8_16 tail_24
  have tail_0 : (statesR_1_15.drop 0).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_15 (refuted 9) 0 8 sliceR_1_15_0_8 tail_8
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_1_15 :
    ((statesR_1.drop 15).take 1).all notGoal = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem liftR_1_15 : ((statesR_1.drop 15).take 1).all (refuted 10) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 7
    ((statesR_1.drop 15).take 1) nonGoalR_1_15 allR_1_15


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_16_6 :
    ((statesR_1.drop 16).take 6).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_22_5 :
    ((statesR_1.drop 22).take 5).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_27_0_10 :
    ((statesR_1_27.drop 0).take 10).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_27_10_2 :
    ((statesR_1_27.drop 10).take 2).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_27_12_9 :
    ((statesR_1_27.drop 12).take 9).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_27_21_12 :
    ((statesR_1_27.drop 21).take 12).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_1_27 : statesR_1_27.length = 33 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allR_1_27 : statesR_1_27.all (refuted 9) = true := by
  have tail_33 : (statesR_1_27.drop 33).all (refuted 9) = true :=
    all_drop_of_length_le statesR_1_27 (refuted 9) 33 (Nat.le_of_eq lengthR_1_27)
  have tail_21 : (statesR_1_27.drop 21).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_27 (refuted 9) 21 12 sliceR_1_27_21_12 tail_33
  have tail_12 : (statesR_1_27.drop 12).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_27 (refuted 9) 12 9 sliceR_1_27_12_9 tail_21
  have tail_10 : (statesR_1_27.drop 10).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_27 (refuted 9) 10 2 sliceR_1_27_10_2 tail_12
  have tail_0 : (statesR_1_27.drop 0).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_27 (refuted 9) 0 10 sliceR_1_27_0_10 tail_10
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_1_27 :
    ((statesR_1.drop 27).take 1).all notGoal = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem liftR_1_27 : ((statesR_1.drop 27).take 1).all (refuted 10) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 7
    ((statesR_1.drop 27).take 1) nonGoalR_1_27 allR_1_27


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_28_1 :
    ((statesR_1.drop 28).take 1).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_29_0_13 :
    ((statesR_1_29.drop 0).take 13).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_29_13_13 :
    ((statesR_1_29.drop 13).take 13).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_1_29 : statesR_1_29.length = 26 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allR_1_29 : statesR_1_29.all (refuted 9) = true := by
  have tail_26 : (statesR_1_29.drop 26).all (refuted 9) = true :=
    all_drop_of_length_le statesR_1_29 (refuted 9) 26 (Nat.le_of_eq lengthR_1_29)
  have tail_13 : (statesR_1_29.drop 13).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_29 (refuted 9) 13 13 sliceR_1_29_13_13 tail_26
  have tail_0 : (statesR_1_29.drop 0).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_29 (refuted 9) 0 13 sliceR_1_29_0_13 tail_13
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_1_29 :
    ((statesR_1.drop 29).take 1).all notGoal = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem liftR_1_29 : ((statesR_1.drop 29).take 1).all (refuted 10) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 7
    ((statesR_1.drop 29).take 1) nonGoalR_1_29 allR_1_29


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_30_1 :
    ((statesR_1.drop 30).take 1).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_31_0_10 :
    ((statesR_1_31.drop 0).take 10).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_31_10_6 :
    ((statesR_1_31.drop 10).take 6).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_31_16_11 :
    ((statesR_1_31.drop 16).take 11).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_1_31 : statesR_1_31.length = 27 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allR_1_31 : statesR_1_31.all (refuted 9) = true := by
  have tail_27 : (statesR_1_31.drop 27).all (refuted 9) = true :=
    all_drop_of_length_le statesR_1_31 (refuted 9) 27 (Nat.le_of_eq lengthR_1_31)
  have tail_16 : (statesR_1_31.drop 16).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_31 (refuted 9) 16 11 sliceR_1_31_16_11 tail_27
  have tail_10 : (statesR_1_31.drop 10).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_31 (refuted 9) 10 6 sliceR_1_31_10_6 tail_16
  have tail_0 : (statesR_1_31.drop 0).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_31 (refuted 9) 0 10 sliceR_1_31_0_10 tail_10
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_1_31 :
    ((statesR_1.drop 31).take 1).all notGoal = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem liftR_1_31 : ((statesR_1.drop 31).take 1).all (refuted 10) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 7
    ((statesR_1.drop 31).take 1) nonGoalR_1_31 allR_1_31


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_32_1 :
    ((statesR_1.drop 32).take 1).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_33_4 :
    ((statesR_1.drop 33).take 4).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_37_11 :
    ((statesR_1.drop 37).take 11).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_48_8 :
    ((statesR_1.drop 48).take 8).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_1 : statesR_1.length = 56 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allR_1 : statesR_1.all (refuted 10) = true := by
  have tail_56 : (statesR_1.drop 56).all (refuted 10) = true :=
    all_drop_of_length_le statesR_1 (refuted 10) 56 (Nat.le_of_eq lengthR_1)
  have tail_48 : (statesR_1.drop 48).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 48 8 sliceR_1_48_8 tail_56
  have tail_37 : (statesR_1.drop 37).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 37 11 sliceR_1_37_11 tail_48
  have tail_33 : (statesR_1.drop 33).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 33 4 sliceR_1_33_4 tail_37
  have tail_32 : (statesR_1.drop 32).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 32 1 sliceR_1_32_1 tail_33
  have tail_31 : (statesR_1.drop 31).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 31 1 liftR_1_31 tail_32
  have tail_30 : (statesR_1.drop 30).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 30 1 sliceR_1_30_1 tail_31
  have tail_29 : (statesR_1.drop 29).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 29 1 liftR_1_29 tail_30
  have tail_28 : (statesR_1.drop 28).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 28 1 sliceR_1_28_1 tail_29
  have tail_27 : (statesR_1.drop 27).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 27 1 liftR_1_27 tail_28
  have tail_22 : (statesR_1.drop 22).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 22 5 sliceR_1_22_5 tail_27
  have tail_16 : (statesR_1.drop 16).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 16 6 sliceR_1_16_6 tail_22
  have tail_15 : (statesR_1.drop 15).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 15 1 liftR_1_15 tail_16
  have tail_14 : (statesR_1.drop 14).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 14 1 sliceR_1_14_1 tail_15
  have tail_11 : (statesR_1.drop 11).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 11 3 sliceR_1_11_3 tail_14
  have tail_9 : (statesR_1.drop 9).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 9 2 sliceR_1_9_2 tail_11
  have tail_7 : (statesR_1.drop 7).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 7 2 sliceR_1_7_2 tail_9
  have tail_2 : (statesR_1.drop 2).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 2 5 sliceR_1_2_5 tail_7
  have tail_1 : (statesR_1.drop 1).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 1 1 liftR_1_1 tail_2
  have tail_0 : (statesR_1.drop 0).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 0 1 sliceR_1_0_1 tail_1
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_1 :
    ((statesR.drop 1).take 1).all notGoal = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem liftR_1 : ((statesR.drop 1).take 1).all (refuted 11) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 8
    ((statesR.drop 1).take 1) nonGoalR_1 allR_1


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR : statesR.length = 2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allR : statesR.all (refuted 11) = true := by
  have tail_2 : (statesR.drop 2).all (refuted 11) = true :=
    all_drop_of_length_le statesR (refuted 11) 2 (Nat.le_of_eq lengthR)
  have tail_1 : (statesR.drop 1).all (refuted 11) = true :=
    all_drop_take_merge statesR (refuted 11) 1 1 liftR_1 tail_2
  have tail_0 : (statesR.drop 0).all (refuted 11) = true :=
    all_drop_take_merge statesR (refuted 11) 0 1 liftR_0 tail_1
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem selectedRootsRefuted :
    selectedStates.all (refuted gateCount) = true := by
  simpa only [statesR, gateCount] using allR

end I2047DirectChunks

namespace CriticalI2047
open Search
open RootProjection


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem critical_lanes_checked : ∀ p ∈ lanes,
    SubRefuteNI inputs p.1 (p.2 - 1) notBudget := by
  simpa only [lanes, inputs, notBudget,
    RestrictedI2047.ni_main_lanes,
    RestrictedI2047.S,
    RestrictedI2047.ni_inputs] using
    RestrictedI2047.ni_main_lanes_checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem selectedStates_eq_chunks : selectedStates =
    I2047DirectChunks.selectedStates := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem taggedRefuted_eq_chunks : taggedRefuted =
    I2047DirectChunks.refuted
      I2047DirectChunks.gateCount := by
  funext s
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem critical_direct_checked : selectedStates.all taggedRefuted = true :=
  (congrArg₂ (fun xs f => List.all xs f)
    selectedStates_eq_chunks taggedRefuted_eq_chunks).trans
      I2047DirectChunks.selectedRootsRefuted

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem core_refuted : SubRefuteNI inputs cell gateCount notBudget :=
  critical_refuted_of_direct critical_lanes_checked critical_direct_checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row5_refuted : SubRefuteNI (inputSet 2047) 1073741823 12 1 := by
  have h := critical_row5 core_refuted
  rw [inputs_eq_inputSet] at h
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row3_refuted : SubRefuteNI (inputSet 2047) 68702961663 12 1 := by
  have h := critical_row3 core_refuted
  rw [inputs_eq_inputSet] at h
  exact h

end CriticalI2047

namespace RestrictedI2007Col5

open Base

open Search

def ni_inputs : List Nat := [63, 4032, 258048, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520]

abbrev S := SubRefuteNI ni_inputs
theorem p {M K B : Nat} {lanes : List (Nat × Nat)}
    (hL : ∀ q ∈ lanes, S q.1 (q.2 - 1) B)
    (h : runNodeNI true ni_inputs M K B lanes = true) : S M K B :=
  prove_nodeNI true ni_inputs hL h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_0 : S 1331205 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_1 : S 1331520 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_2 : S 2396169 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_3 : S 2662410 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_4 : S 5326080 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_5 : S 85196805 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_6 : S 85197120 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_7 : S 85217280 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_8 : S 102236544 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_9 : S 102260736 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_10 : S 153354249 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_11 : S 153391104 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_12 : S 340788480 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_13 : S 340869120 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_14 : S 5368729605 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_15 : S 5368729920 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_16 : S 5452595520 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_17 : S 5452615680 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_18 : S 6442451334 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_19 : S 6442475904 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_20 : S 6444024192 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_21 : S 6543114246 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_22 : S 6543114624 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_23 : S 6543138816 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_24 : S 6544687104 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_25 : S 10737418890 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_26 : S 10740039690 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_27 : S 10905190410 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_28 : S 21474919680 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_29 : S 2928651 6 1 :=
  p (lanes := [(2396169,5),(2662410,5)])
    (ball_cons ni_2 (ball_cons ni_3 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_30 : S 3408717 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_31 : S 3461133 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_32 : S 3461133 6 1 :=
  p (lanes := [(1331205,5),(2396169,5)])
    (ball_cons ni_0 (ball_cons ni_2 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_33 : S 3461952 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_34 : S 5506389 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_35 : S 6555225 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_36 : S 6657600 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_37 : S 7341852 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_38 : S 7456512 5 1 :=
  p (lanes := [(5326080,5)])
    (ball_cons ni_4 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_39 : S 119275968 6 1 :=
  p (lanes := [(85197120,5),(102236544,5)])
    (ball_cons ni_6 (ball_cons ni_8 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_40 : S 119304192 6 1 :=
  p (lanes := [(85217280,5),(102260736,5)])
    (ball_cons ni_7 (ball_cons ni_9 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_41 : S 221511693 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_42 : S 221512512 5 1 :=
  p (lanes := [(85197120,5)])
    (ball_cons ni_6 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_43 : S 221564928 6 1 :=
  p (lanes := [(85217280,5),(153391104,5)])
    (ball_cons ni_7 (ball_cons ni_11 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_44 : S 238551936 5 1 :=
  p (lanes := [(102236544,5)])
    (ball_cons ni_8 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_45 : S 357826581 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_46 : S 357827904 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_47 : S 357827904 6 1 :=
  p (lanes := [(85197120,5),(340788480,5)])
    (ball_cons ni_6 (ball_cons ni_12 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_48 : S 357912576 6 1 :=
  p (lanes := [(85217280,5),(340869120,5)])
    (ball_cons ni_7 (ball_cons ni_13 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_49 : S 477102108 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_50 : S 477103872 5 1 :=
  p (lanes := [(340788480,5)])
    (ball_cons ni_12 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_51 : S 477216768 5 1 :=
  p (lanes := [(340869120,5)])
    (ball_cons ni_13 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_52 : S 7633633728 6 1 :=
  p (lanes := [(5452595520,5),(6543114624,5)])
    (ball_cons ni_16 (ball_cons ni_22 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_53 : S 7633661952 6 1 :=
  p (lanes := [(5452615680,5),(6543138816,5)])
    (ball_cons ni_17 (ball_cons ni_23 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_54 : S 11811160779 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_55 : S 11811205131 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_56 : S 11811205824 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_57 : S 13958644557 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_58 : S 13958696973 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_59 : S 13958697792 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_60 : S 15032386446 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_61 : S 15036055566 4 1 :=
  p (lanes := [(10740039690,4)])
    (ball_cons ni_26 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_62 : S 15036056448 4 1 :=
  p (lanes := [(6444024192,4)])
    (ball_cons ni_20 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_63 : S 15270936576 4 1 :=
  p (lanes := [(6544687104,4)])
    (ball_cons ni_24 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_64 : S 20401095891 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_65 : S 20401172499 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_66 : S 22548579669 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_67 : S 22548665664 5 1 :=
  p (lanes := [(5368729920,5),(21474919680,5)])
    (ball_cons ni_15 (ball_cons ni_28 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_68 : S 26843547225 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_69 : S 30064772892 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_70 : S 3461965 7 1 :=
  p (lanes := [(3408717,6),(3461133,6),(3461952,6)])
    (ball_cons ni_30 (ball_cons ni_31 (ball_cons ni_33 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_71 : S 3993615 7 1 :=
  p (lanes := [(2928651,7),(3461133,7)])
    (ball_cons ni_29 (ball_cons ni_32 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_72 : S 7604061 7 1 :=
  p (lanes := [(3408717,6),(5506389,6),(6555225,6),(7341852,6)])
    (ball_cons ni_30 (ball_cons ni_34 (ball_cons ni_35 (ball_cons ni_37 ball_nil)))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_73 : S 7720989 7 1 :=
  p (lanes := [(3461133,7)])
    (ball_cons ni_32 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_74 : S 119275975 7 1 :=
  p (lanes := [(119275968,7)])
    (ball_cons ni_39 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_75 : S 119304199 7 1 :=
  p (lanes := [(119304192,7)])
    (ball_cons ni_40 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_76 : S 187478027 7 1 :=
  p (lanes := [(2928651,7)])
    (ball_cons ni_29 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_77 : S 221564941 8 1 :=
  p (lanes := [(1331205,5),(85196805,5),(153354249,5),(153391104,5),(3461133,7),(221564928,7)])
    (ball_cons ni_0 (ball_cons ni_5 (ball_cons ni_10 (ball_cons ni_11 (ball_cons ni_32 (ball_cons ni_43 ball_nil)))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_78 : S 221565760 7 1 :=
  p (lanes := [(221564928,7)])
    (ball_cons ni_43 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_79 : S 255591360 7 1 :=
  p (lanes := [(221512512,6),(238551936,6),(119275968,7)])
    (ball_cons ni_42 (ball_cons ni_44 (ball_cons ni_39 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_80 : S 255651840 7 1 :=
  p (lanes := [(119304192,7),(221564928,7)])
    (ball_cons ni_40 (ball_cons ni_43 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_81 : S 357827925 7 1 :=
  p (lanes := [(5506389,6),(357826581,6),(357827904,6)])
    (ball_cons ni_34 (ball_cons ni_45 (ball_cons ni_46 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_82 : S 357912597 7 1 :=
  p (lanes := [(357912576,7)])
    (ball_cons ni_48 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_83 : S 357913920 8 1 :=
  p (lanes := [(1331520,5),(5326080,5),(85197120,5),(340869120,5),(357827904,7),(357912576,7)])
    (ball_cons ni_1 (ball_cons ni_4 (ball_cons ni_6 (ball_cons ni_13 (ball_cons ni_47 (ball_cons ni_48 ball_nil)))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_84 : S 494143296 7 1 :=
  p (lanes := [(221512512,6),(477103872,6),(357827904,7)])
    (ball_cons ni_42 (ball_cons ni_50 (ball_cons ni_47 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_85 : S 494260224 7 1 :=
  p (lanes := [(221564928,7),(357912576,7)])
    (ball_cons ni_43 (ball_cons ni_48 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_86 : S 7633662400 8 1 :=
  p (lanes := [(5368729920,5),(5452595520,5),(6442475904,5),(6543138816,5),(7633633728,7),(7633661952,7)])
    (ball_cons ni_15 (ball_cons ni_16 (ball_cons ni_19 (ball_cons ni_23 (ball_cons ni_52 (ball_cons ni_53 ball_nil)))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_87 : S 11811205835 7 1 :=
  p (lanes := [(11811160779,6),(11811205131,6),(11811205824,6)])
    (ball_cons ni_54 (ball_cons ni_55 (ball_cons ni_56 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_88 : S 11995755200 6 1 :=
  p (lanes := [(11811205824,6)])
    (ball_cons ni_56 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_89 : S 13958697805 7 1 :=
  p (lanes := [(13958644557,6),(13958696973,6),(13958697792,6)])
    (ball_cons ni_57 (ball_cons ni_58 (ball_cons ni_59 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_90 : S 13962104845 6 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_91 : S 20401173715 6 1 :=
  p (lanes := [(20401172499,4),(20401095891,5)])
    (ball_cons ni_65 (ball_cons ni_64 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_92 : S 30064887580 6 1 :=
  p (lanes := [(30064772892,6)])
    (ball_cons ni_69 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_93 : S 31138514781 7 1 :=
  p (lanes := [(13958644557,6),(22548579669,6),(26843547225,6),(30064772892,6)])
    (ball_cons ni_57 (ball_cons ni_66 (ball_cons ni_68 (ball_cons ni_69 ball_nil)))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_94 : S 31138633536 6 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_95 : S 221565773 9 1 :=
  p (lanes := [(221564941,9)])
    (ball_cons ni_77 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_96 : S 357913941 9 1 :=
  p (lanes := [(357913920,9)])
    (ball_cons ni_83 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_97 : S 11814089419 7 1 :=
  p (lanes := [(11811205835,8)])
    (ball_cons ni_87 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_98 : S 13962105677 7 1 :=
  p (lanes := [(13958697805,8)])
    (ball_cons ni_89 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_99 : S 30072227612 6 1 :=
  p (lanes := [(30064887580,7)])
    (ball_cons ni_92 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_100 : S 7722845 9 1 :=
  p (lanes := [(1331205,5),(1331520,5),(2396169,5),(5326080,5),(3408717,6),(3461952,6),(6657600,6),(7456512,6),(3461965,8),(7604061,8),(7720989,8)])
    (ball_cons ni_0 (ball_cons ni_1 (ball_cons ni_2 (ball_cons ni_4 (ball_cons ni_30 (ball_cons ni_33 (ball_cons ni_36 (ball_cons ni_38 (ball_cons ni_70 (ball_cons ni_72 (ball_cons ni_73 ball_nil))))))))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_101 : S 494143325 9 1 :=
  p (lanes := [(85197120,5),(153354249,5),(340788480,5),(5506389,6),(6555225,6),(221511693,6),(221512512,6),(357826581,6),(477102108,6),(7604061,8),(357827925,8),(494143296,8)])
    (ball_cons ni_6 (ball_cons ni_10 (ball_cons ni_12 (ball_cons ni_34 (ball_cons ni_35 (ball_cons ni_41 (ball_cons ni_42 (ball_cons ni_45 (ball_cons ni_49 (ball_cons ni_72 (ball_cons ni_81 (ball_cons ni_84 ball_nil)))))))))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_102 : S 494260253 9 1 :=
  p (lanes := [(340869120,5),(357826581,6),(477102108,6),(7720989,8),(357912597,8),(494260224,8),(221564941,9)])
    (ball_cons ni_13 (ball_cons ni_45 (ball_cons ni_49 (ball_cons ni_73 (ball_cons ni_82 (ball_cons ni_85 (ball_cons ni_77 ball_nil))))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_103 : S 494262080 9 1 :=
  p (lanes := [(153391104,5),(3461952,6),(6657600,6),(7456512,6),(221512512,6),(477216768,6),(221565760,8),(494143296,8),(494260224,8),(357913920,9)])
    (ball_cons ni_11 (ball_cons ni_33 (ball_cons ni_36 (ball_cons ni_38 (ball_cons ni_42 (ball_cons ni_51 (ball_cons ni_78 (ball_cons ni_84 (ball_cons ni_85 (ball_cons ni_83 ball_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_104 : S 16110120975 7 1 :=
  p (lanes := [(13962104845,7)])
    (ball_cons ni_90 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_105 : S 24696157655 8 1 :=
  p (lanes := [(5368729605,5),(6442451334,5),(6442475904,5),(21474919680,5),(22548579669,6),(22548665664,6),(20401173715,7)])
    (ball_cons ni_14 (ball_cons ni_18 (ball_cons ni_19 (ball_cons ni_28 (ball_cons ni_66 (ball_cons ni_67 (ball_cons ni_91 ball_nil))))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_106 : S 31146116957 7 1 :=
  p (lanes := [(31138514781,8)])
    (ball_cons ni_93 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_107 : S 31146233885 7 1 :=
  p (lanes := [(13962104845,7)])
    (ball_cons ni_90 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_108 : S 31146235712 6 1 :=
  p (lanes := [(31138633536,7)])
    (ball_cons ni_94 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_109 : S 494262109 11 1 :=
  p (lanes := [(1331205,5),(5326080,5),(85197120,5),(153354249,5),(153391104,5),(340869120,5),(3408717,6),(5506389,6),(6657600,6),(221512512,6),(477102108,6),(221565760,8),(357912597,8),(221565773,10),(357913941,10),(7722845,10),(494143325,10),(494260253,10),(494262080,10)])
    (ball_cons ni_0 (ball_cons ni_4 (ball_cons ni_6 (ball_cons ni_10 (ball_cons ni_11 (ball_cons ni_13 (ball_cons ni_30 (ball_cons ni_34 (ball_cons ni_36 (ball_cons ni_42 (ball_cons ni_49 (ball_cons ni_78 (ball_cons ni_82 (ball_cons ni_95 (ball_cons ni_96 (ball_cons ni_100 (ball_cons ni_101 (ball_cons ni_102 (ball_cons ni_103 ball_nil))))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_110 : S 16110121935 9 1 :=
  p (lanes := [(15032386446,6),(11814089419,8),(13962105677,8),(16110120975,8)])
    (ball_cons ni_60 (ball_cons ni_97 (ball_cons ni_98 (ball_cons ni_104 ball_nil)))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_111 : S 31146235741 9 1 :=
  p (lanes := [(30072227612,7),(31146235712,7),(13962105677,8),(31146116957,8),(31146233885,8)])
    (ball_cons ni_99 (ball_cons ni_108 (ball_cons ni_98 (ball_cons ni_106 (ball_cons ni_107 ball_nil))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_112 : S 33294251999 10 1 :=
  p (lanes := [(16110121935,10),(31146235741,10)])
    (ball_cons ni_110 (ball_cons ni_111 ball_nil)) (by decide +kernel)

def ni_main_lanes : List (Nat × Nat) := [(6442451334,5),(6543114246,5),(10737418890,5),(10905190410,5),(15036055566,5),(15036056448,5),(15270936576,5),(11995755200,7),(20401173715,7),(3993615,8),(119275975,8),(119304199,8),(187478027,8),(255591360,8),(255651840,8),(7633662400,9),(24696157655,9),(33294251999,11),(494262109,12)]
theorem ni_main_lanes_checked : ∀ p ∈ ni_main_lanes,
    S p.1 (p.2 - 1) 1 :=
  (ball_cons ni_18 (ball_cons ni_21 (ball_cons ni_25 (ball_cons ni_27 (ball_cons ni_61 (ball_cons ni_62 (ball_cons ni_63 (ball_cons ni_88 (ball_cons ni_91 (ball_cons ni_71 (ball_cons ni_74 (ball_cons ni_75 (ball_cons ni_76 (ball_cons ni_79 (ball_cons ni_80 (ball_cons ni_86 (ball_cons ni_105 (ball_cons ni_112 (ball_cons ni_109 ball_nil)))))))))))))))))))

end RestrictedI2007Col5

namespace Budget95

open Base

open Search

def b95_inputs : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

abbrev S := SubRefuteNI b95_inputs
theorem p {M K B : Nat} {lanes : List (Nat × Nat)}
    (hL : ∀ q ∈ lanes, S q.1 (q.2 - 1) B)
    (h : runNodeNI true b95_inputs M K B lanes = true) : S M K B :=
  prove_nodeNI true b95_inputs hL h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_0 : S 45760 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_1 : S 9663677001 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_2 : S 9663713856 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_3 : S 13958696960 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_4 : S 845 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_5 : S 975 4 1 :=
  p (lanes := [(845,4)])
    (ball_cons b95_4 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_6 : S 11811160075 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_7 : S 16106127375 4 1 :=
  p (lanes := [(11811160075,4)])
    (ball_cons b95_6 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_8 : S 58254 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_9 : S 15032442894 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_10 : S 15032443776 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_11 : S 45771 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_12 : S 54093 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_13 : S 11811160779 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_14 : S 11811205131 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_15 : S 11811205824 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_16 : S 13958644557 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_17 : S 13958696973 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_18 : S 13958697792 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_19 : S 15032386446 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_20 : S 15032443790 6 1 :=
  p (lanes := [(58254,5),(15032442894,5),(15032443776,5),(15032386446,6)])
    (ball_cons b95_8 (ball_cons b95_9 (ball_cons b95_10 (ball_cons b95_19 ball_nil)))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_21 : S 11811205835 7 1 :=
  p (lanes := [(11811205824,6),(11811205131,6),(11811160779,6),(45771,6)])
    (ball_cons b95_15 (ball_cons b95_14 (ball_cons b95_13 (ball_cons b95_11 ball_nil)))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_22 : S 13958697805 7 1 :=
  p (lanes := [(13958697792,6),(13958696973,6),(13958644557,6),(54093,6)])
    (ball_cons b95_18 (ball_cons b95_17 (ball_cons b95_16 (ball_cons b95_12 ball_nil)))) (by decide +kernel)

def b95_main_lanes : List (Nat × Nat) := [(45760,4),(9663677001,4),(9663713856,4),(13958696960,4),(975,5),(16106127375,5),(58254,5),(15032442894,5),(15032443776,5),(45771,6),(54093,6),(11811160779,6),(11811205131,6),(11811205824,6),(13958644557,6),(13958696973,6),(13958697792,6),(15032386446,6),(15032443790,7),(11811205835,8),(13958697805,8)]
theorem b95_main_lanes_checked : ∀ p ∈ b95_main_lanes,
    S p.1 (p.2 - 1) 1 :=
  (ball_cons b95_0 (ball_cons b95_1 (ball_cons b95_2 (ball_cons b95_3 (ball_cons b95_5 (ball_cons b95_7 (ball_cons b95_8 (ball_cons b95_9 (ball_cons b95_10 (ball_cons b95_11 (ball_cons b95_12 (ball_cons b95_13 (ball_cons b95_14 (ball_cons b95_15 (ball_cons b95_16 (ball_cons b95_17 (ball_cons b95_18 (ball_cons b95_19 (ball_cons b95_20 (ball_cons b95_21 (ball_cons b95_22 ball_nil)))))))))))))))))))))

end Budget95

namespace Budget95Chunks
open Base
open Compute
open Search

def inputs : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def cell : Nat := 16106189775
def target : Nat := TARGET_FULL &&& cell
def ngoal : Nat := cell ^^^ target
def gateCount : Nat := 9
def notBudget : Nat := 1
def lanes : List (Nat × Nat) := [(45760,4),(9663677001,4),(9663713856,4),(13958696960,4),(975,5),(16106127375,5),(58254,5),(15032442894,5),(15032443776,5),(45771,6),(54093,6),(11811160779,6),(11811205131,6),(11811205824,6),(13958644557,6),(13958696973,6),(13958697792,6),(15032386446,6),(15032443790,7),(11811205835,8),(13958697805,8)]
def m60 : Nat := 2 ^ (mkPairs cell target (List.range NM)).length - 1
def guard : Nat := packedGuard lanes.length
def notGoal (s : Nat × St) : Bool := !isGoalW target s.2.ws
def refuted (k : Nat) (s : Nat × St) : Bool :=
  !noptN true cell target ngoal m60 guard k s.1 s.2.ls s.2.pz s.2.ws

def allRootStates : List (Nat × St) :=
  (rootsNI inputs cell target gateCount lanes).map (fun s => (notBudget, s))

def statesR : List (Nat × St) := allRootStates

def statesR_5 : List (Nat × St) :=
  ((statesR.drop 5).take 1).flatMap
    (fun s => kidsN true cell m60 guard 8 s.1 s.2)

def statesR_7 : List (Nat × St) :=
  ((statesR.drop 7).take 1).flatMap
    (fun s => kidsN true cell m60 guard 8 s.1 s.2)

def statesR_10 : List (Nat × St) :=
  ((statesR.drop 10).take 1).flatMap
    (fun s => kidsN true cell m60 guard 8 s.1 s.2)

def statesR_12 : List (Nat × St) :=
  ((statesR.drop 12).take 1).flatMap
    (fun s => kidsN true cell m60 guard 8 s.1 s.2)

def statesR_24 : List (Nat × St) :=
  ((statesR.drop 24).take 1).flatMap
    (fun s => kidsN true cell m60 guard 8 s.1 s.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem profileWires :
    statesR.map (fun s => s.2.ws.map W.tt) = [[15, 960, 61440, 1073745985, 2147491970, 4294983940], [15, 960, 16106127360, 1073745985, 2147491970, 4294983940], [15, 61440, 16106127360, 1073745985, 2147491970, 4294983940], [960, 61440, 16106127360, 1073745985, 2147491970, 4294983940], [15, 960, 61440, 16106127360, 1073745985, 2147491970, 4294983940], [15, 960, 61440, 1073745985, 2147491970, 8589967880], [15, 960, 16106127360, 1073745985, 2147491970, 8589967880], [15, 61440, 16106127360, 1073745985, 2147491970, 8589967880], [960, 61440, 16106127360, 1073745985, 2147491970, 8589967880], [15, 960, 61440, 16106127360, 1073745985, 2147491970, 8589967880], [15, 960, 61440, 1073745985, 4294983940, 8589967880], [15, 960, 16106127360, 1073745985, 4294983940, 8589967880], [15, 61440, 16106127360, 1073745985, 4294983940, 8589967880], [960, 61440, 16106127360, 1073745985, 4294983940, 8589967880], [15, 960, 61440, 16106127360, 1073745985, 4294983940, 8589967880], [15, 960, 61440, 2147491970, 4294983940, 8589967880], [15, 960, 16106127360, 2147491970, 4294983940, 8589967880], [15, 61440, 16106127360, 2147491970, 4294983940, 8589967880], [960, 61440, 16106127360, 2147491970, 4294983940, 8589967880], [15, 960, 61440, 16106127360, 2147491970, 4294983940, 8589967880], [15, 960, 61440, 1073745985, 2147491970, 4294983940, 8589967880], [15, 960, 16106127360, 1073745985, 2147491970, 4294983940, 8589967880], [15, 61440, 16106127360, 1073745985, 2147491970, 4294983940, 8589967880], [960, 61440, 16106127360, 1073745985, 2147491970, 4294983940, 8589967880], [15, 960, 61440, 16106127360, 1073745985, 2147491970, 4294983940, 8589967880]] := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_2 :
    ((statesR.drop 0).take 2).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_2_2 :
    ((statesR.drop 2).take 2).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_4_1 :
    ((statesR.drop 4).take 1).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_5_0_13 :
    ((statesR_5.drop 0).take 13).all (refuted 8) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_5_13_21 :
    ((statesR_5.drop 13).take 21).all (refuted 8) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_5 : statesR_5.length = 34 := by decide +kernel

theorem allR_5 : statesR_5.all (refuted 8) = true := by
  have tail_34 : (statesR_5.drop 34).all (refuted 8) = true :=
    all_drop_of_length_le statesR_5 (refuted 8) 34 (Nat.le_of_eq lengthR_5)
  have tail_13 : (statesR_5.drop 13).all (refuted 8) = true :=
    all_drop_take_merge statesR_5 (refuted 8) 13 21 sliceR_5_13_21 tail_34
  have tail_0 : (statesR_5.drop 0).all (refuted 8) = true :=
    all_drop_take_merge statesR_5 (refuted 8) 0 13 sliceR_5_0_13 tail_13
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_5 :
    ((statesR.drop 5).take 1).all notGoal = true := by decide +kernel

theorem liftR_5 : ((statesR.drop 5).take 1).all (refuted 9) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 6
    ((statesR.drop 5).take 1) nonGoalR_5 allR_5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_6_1 :
    ((statesR.drop 6).take 1).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_7_0_25 :
    ((statesR_7.drop 0).take 25).all (refuted 8) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_7_25_9 :
    ((statesR_7.drop 25).take 9).all (refuted 8) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_7 : statesR_7.length = 34 := by decide +kernel

theorem allR_7 : statesR_7.all (refuted 8) = true := by
  have tail_34 : (statesR_7.drop 34).all (refuted 8) = true :=
    all_drop_of_length_le statesR_7 (refuted 8) 34 (Nat.le_of_eq lengthR_7)
  have tail_25 : (statesR_7.drop 25).all (refuted 8) = true :=
    all_drop_take_merge statesR_7 (refuted 8) 25 9 sliceR_7_25_9 tail_34
  have tail_0 : (statesR_7.drop 0).all (refuted 8) = true :=
    all_drop_take_merge statesR_7 (refuted 8) 0 25 sliceR_7_0_25 tail_25
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_7 :
    ((statesR.drop 7).take 1).all notGoal = true := by decide +kernel

theorem liftR_7 : ((statesR.drop 7).take 1).all (refuted 9) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 6
    ((statesR.drop 7).take 1) nonGoalR_7 allR_7


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_8_1 :
    ((statesR.drop 8).take 1).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_9_1 :
    ((statesR.drop 9).take 1).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_10_0_20 :
    ((statesR_10.drop 0).take 20).all (refuted 8) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_10_20_14 :
    ((statesR_10.drop 20).take 14).all (refuted 8) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_10 : statesR_10.length = 34 := by decide +kernel

theorem allR_10 : statesR_10.all (refuted 8) = true := by
  have tail_34 : (statesR_10.drop 34).all (refuted 8) = true :=
    all_drop_of_length_le statesR_10 (refuted 8) 34 (Nat.le_of_eq lengthR_10)
  have tail_20 : (statesR_10.drop 20).all (refuted 8) = true :=
    all_drop_take_merge statesR_10 (refuted 8) 20 14 sliceR_10_20_14 tail_34
  have tail_0 : (statesR_10.drop 0).all (refuted 8) = true :=
    all_drop_take_merge statesR_10 (refuted 8) 0 20 sliceR_10_0_20 tail_20
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_10 :
    ((statesR.drop 10).take 1).all notGoal = true := by decide +kernel

theorem liftR_10 : ((statesR.drop 10).take 1).all (refuted 9) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 6
    ((statesR.drop 10).take 1) nonGoalR_10 allR_10


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_11_1 :
    ((statesR.drop 11).take 1).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_12_0_13 :
    ((statesR_12.drop 0).take 13).all (refuted 8) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_12_13_21 :
    ((statesR_12.drop 13).take 21).all (refuted 8) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_12 : statesR_12.length = 34 := by decide +kernel

theorem allR_12 : statesR_12.all (refuted 8) = true := by
  have tail_34 : (statesR_12.drop 34).all (refuted 8) = true :=
    all_drop_of_length_le statesR_12 (refuted 8) 34 (Nat.le_of_eq lengthR_12)
  have tail_13 : (statesR_12.drop 13).all (refuted 8) = true :=
    all_drop_take_merge statesR_12 (refuted 8) 13 21 sliceR_12_13_21 tail_34
  have tail_0 : (statesR_12.drop 0).all (refuted 8) = true :=
    all_drop_take_merge statesR_12 (refuted 8) 0 13 sliceR_12_0_13 tail_13
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_12 :
    ((statesR.drop 12).take 1).all notGoal = true := by decide +kernel

theorem liftR_12 : ((statesR.drop 12).take 1).all (refuted 9) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 6
    ((statesR.drop 12).take 1) nonGoalR_12 allR_12


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_13_1 :
    ((statesR.drop 13).take 1).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_14_1 :
    ((statesR.drop 14).take 1).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_15_1 :
    ((statesR.drop 15).take 1).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_16_1 :
    ((statesR.drop 16).take 1).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_17_2 :
    ((statesR.drop 17).take 2).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_19_2 :
    ((statesR.drop 19).take 2).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_21_1 :
    ((statesR.drop 21).take 1).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_22_2 :
    ((statesR.drop 22).take 2).all (refuted 9) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_24_0_18 :
    ((statesR_24.drop 0).take 18).all (refuted 8) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_24_18_11 :
    ((statesR_24.drop 18).take 11).all (refuted 8) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_24_29_17 :
    ((statesR_24.drop 29).take 17).all (refuted 8) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_24_46_26 :
    ((statesR_24.drop 46).take 26).all (refuted 8) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_24 : statesR_24.length = 72 := by decide +kernel

theorem allR_24 : statesR_24.all (refuted 8) = true := by
  have tail_72 : (statesR_24.drop 72).all (refuted 8) = true :=
    all_drop_of_length_le statesR_24 (refuted 8) 72 (Nat.le_of_eq lengthR_24)
  have tail_46 : (statesR_24.drop 46).all (refuted 8) = true :=
    all_drop_take_merge statesR_24 (refuted 8) 46 26 sliceR_24_46_26 tail_72
  have tail_29 : (statesR_24.drop 29).all (refuted 8) = true :=
    all_drop_take_merge statesR_24 (refuted 8) 29 17 sliceR_24_29_17 tail_46
  have tail_18 : (statesR_24.drop 18).all (refuted 8) = true :=
    all_drop_take_merge statesR_24 (refuted 8) 18 11 sliceR_24_18_11 tail_29
  have tail_0 : (statesR_24.drop 0).all (refuted 8) = true :=
    all_drop_take_merge statesR_24 (refuted 8) 0 18 sliceR_24_0_18 tail_18
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_24 :
    ((statesR.drop 24).take 1).all notGoal = true := by decide +kernel

theorem liftR_24 : ((statesR.drop 24).take 1).all (refuted 9) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 6
    ((statesR.drop 24).take 1) nonGoalR_24 allR_24


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR : statesR.length = 25 := by decide +kernel

theorem allR : statesR.all (refuted 9) = true := by
  have tail_25 : (statesR.drop 25).all (refuted 9) = true :=
    all_drop_of_length_le statesR (refuted 9) 25 (Nat.le_of_eq lengthR)
  have tail_24 : (statesR.drop 24).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 24 1 liftR_24 tail_25
  have tail_22 : (statesR.drop 22).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 22 2 sliceR_22_2 tail_24
  have tail_21 : (statesR.drop 21).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 21 1 sliceR_21_1 tail_22
  have tail_19 : (statesR.drop 19).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 19 2 sliceR_19_2 tail_21
  have tail_17 : (statesR.drop 17).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 17 2 sliceR_17_2 tail_19
  have tail_16 : (statesR.drop 16).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 16 1 sliceR_16_1 tail_17
  have tail_15 : (statesR.drop 15).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 15 1 sliceR_15_1 tail_16
  have tail_14 : (statesR.drop 14).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 14 1 sliceR_14_1 tail_15
  have tail_13 : (statesR.drop 13).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 13 1 sliceR_13_1 tail_14
  have tail_12 : (statesR.drop 12).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 12 1 liftR_12 tail_13
  have tail_11 : (statesR.drop 11).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 11 1 sliceR_11_1 tail_12
  have tail_10 : (statesR.drop 10).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 10 1 liftR_10 tail_11
  have tail_9 : (statesR.drop 9).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 9 1 sliceR_9_1 tail_10
  have tail_8 : (statesR.drop 8).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 8 1 sliceR_8_1 tail_9
  have tail_7 : (statesR.drop 7).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 7 1 liftR_7 tail_8
  have tail_6 : (statesR.drop 6).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 6 1 sliceR_6_1 tail_7
  have tail_5 : (statesR.drop 5).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 5 1 liftR_5 tail_6
  have tail_4 : (statesR.drop 4).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 4 1 sliceR_4_1 tail_5
  have tail_2 : (statesR.drop 2).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 2 2 sliceR_2_2 tail_4
  have tail_0 : (statesR.drop 0).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 0 2 sliceR_0_2 tail_2
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nodeParameters :
    checkNodeI inputs cell target ngoal m60 guard (packedBInit gateCount lanes)
      gateCount lanes (mkInpwI inputs cell target lanes) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem refutedNode : runNodeNI true inputs cell gateCount notBudget lanes = true := by
  have hr : statesR.all (refuted gateCount) = true := by
    simpa only [gateCount] using allR
  have hc := nodeParameters
  dsimp only [statesR, allRootStates, refuted, target, ngoal, m60, guard] at hr hc
  have hf : refuted gateCount = (fun s : Nat × St =>
      !noptN true cell (TARGET_FULL &&& cell) (cell ^^^ (TARGET_FULL &&& cell))
        (2 ^ (mkPairs cell (TARGET_FULL &&& cell) (List.range NM)).length - 1)
        (packedGuard lanes.length) gateCount s.1 s.2.ls s.2.pz s.2.ws) := by
    funext s
    simp only [refuted, target, ngoal, m60, guard]
  rw [hf] at hr
  rw [runNodeNI_eq_tagged]
  simp only [Bool.and_eq_true]
  exact ⟨hc, hr⟩

theorem lowerBound
    (hL : ∀ p ∈ lanes, SubRefuteNI inputs p.1 (p.2 - 1) notBudget) :
    SubRefuteNI inputs cell gateCount notBudget :=
  prove_nodeNI true inputs hL refutedNode

end Budget95Chunks

namespace Budget95
open Base
open Search
open InputPermutation

theorem b95_main : SubRefuteNI b95_inputs 16106189775 9 1 :=
  Budget95Chunks.lowerBound b95_main_lanes_checked

def b95_rowSwap : List (Nat × Nat) :=
  [(18,30),(19,31),(20,32),(21,33),(22,34),(23,35)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_mirror : SubRefuteNI b95_inputs 3994575 9 1 :=
  transportNI b95_rowSwap (I := b95_inputs) (J := b95_inputs)
    (M := 3994575) (M' := 16106189775)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) b95_main

end Budget95

namespace RootProjection
open Base
open Search

structure ProjectionCertificate where
  inputMask : Nat
  cell : Nat
  gates : Nat

def ProjectionValid (c : ProjectionCertificate) : Prop :=
  SubRefuteNI (inputSet c.inputMask) c.cell c.gates 1

def checkProjection (mask : Nat) (c : ProjectionCertificate) : Bool :=
  decide (c.cell &&& CELL_FULL = c.cell ∧
    TARGET_FULL &&& c.cell ≠ 0 ∧ TARGET_FULL &&& c.cell ≠ c.cell ∧
    avMI (inputSet mask) c.cell ⊆ avMI (inputSet c.inputMask) c.cell ∧
    13 ≤ c.gates + ((inputSet mask).toFinset.filter
      (fun w => isFlatOn c.cell w = true)).card)

theorem refute_input_of_certificate (mask : Nat) (c : ProjectionCertificate)
    (hcheck : checkProjection mask c = true) (hvalid : ProjectionValid c) :
    RefutesInputN (inputSet mask) CELL_FULL 13 1 := by
  obtain ⟨hsub, ht0, ht1, hcover, hcut⟩ := of_decide_eq_true hcheck
  exact input_refuted_of_projection hsub ht0 ht1
    (SubRefuteNI_of_avMI_subset hcover hvalid) hcut

theorem main_refuted_of_certificates (certificates : List ProjectionCertificate)
    (hvalid : ∀ c ∈ certificates, ProjectionValid c)
    (hcover : mainInputMasks.all
      (fun mask => certificates.any (checkProjection mask)) = true) :
    SubRefuteN CELL_FULL 13 1 := by
  apply main_refuted_of_inputs
  intro I hI
  change I ∈ mainInputMasks.map inputSet at hI
  obtain ⟨mask, hm, rfl⟩ := List.mem_map.mp hI
  have hsome := List.all_eq_true.mp hcover mask hm
  obtain ⟨c, hc, hcheck⟩ := List.any_eq_true.mp hsome
  exact refute_input_of_certificate mask c hcheck (hvalid c hc)

end RootProjection

namespace RootProjection
open Base
open Search

def mainProjectionCertificates : List ProjectionCertificate := [
  ⟨4095, 16106189775, 9⟩,
  ⟨4095, 3994575, 9⟩,
  ⟨2007, 51266908207, 11⟩,
  ⟨4079, 16357847055, 9⟩,
  ⟨3071, 31138633565, 9⟩,
  ⟨2047, 1073741823, 12⟩,
  ⟨3063, 7604061, 8⟩,
  ⟨3055, 25081939415, 9⟩,
  ⟨2047, 68702961663, 12⟩,
  ⟨3991, 31146235741, 10⟩,
  ⟨3927, 16361780175, 11⟩,
  ⟨3799, 16110121935, 10⟩,
  ⟨3543, 33294251999, 11⟩,
  ⟨3031, 31146235741, 10⟩,
  ⟨2007, 33814345695, 12⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem mainProjectionCoverage : mainInputMasks.all
    (fun mask => mainProjectionCertificates.any (checkProjection mask)) = true := by
  decide +kernel

theorem main_refuted_of_projection_certificates
    (hvalid : ∀ c ∈ mainProjectionCertificates, ProjectionValid c) :
    SubRefuteN CELL_FULL 13 1 :=
  main_refuted_of_certificates mainProjectionCertificates hvalid mainProjectionCoverage

end RootProjection

namespace RootProjection
open Base
open Search
open InputPermutation

theorem projectionValid_of_lower {I : List Nat} {inputMask M K : Nat}
    (hI : inputSet inputMask = I) (h : SubRefuteNI I M K 1) :
    ProjectionValid ⟨inputMask, M, K⟩ := by
  change SubRefuteNI (inputSet inputMask) M K 1
  rw [hI]
  exact h

theorem projected_2007 : ProjectionValid ⟨2007, 51266908207, 11⟩ :=
  projectionValid_of_lower (by decide +kernel) RestrictedI2007.ni_main

theorem projected_4079 : ProjectionValid ⟨4079, 16357847055, 9⟩ :=
  projectionValid_of_lower (by decide +kernel) RootSmallI4079.ni_main

theorem projected_3071 : ProjectionValid ⟨3071, 31138633565, 9⟩ :=
  projectionValid_of_lower (by decide +kernel) RootSmallI3071.ni_main

theorem projected_3063 : ProjectionValid ⟨3063, 7604061, 8⟩ :=
  projectionValid_of_lower (by decide +kernel) RootSmallI3063.ni_main

theorem projected_3055 : ProjectionValid ⟨3055, 25081939415, 9⟩ :=
  projectionValid_of_lower (by decide +kernel) RootSmallI3055.ni_main

theorem projected_3991 : ProjectionValid ⟨3991, 31146235741, 10⟩ :=
  projectionValid_of_lower (by decide +kernel) RootSmallI3991.ni_main

theorem projected_3927 : ProjectionValid ⟨3927, 16361780175, 11⟩ :=
  projectionValid_of_lower (by decide +kernel) RestrictedI3927.ni_main

theorem projected_3799 : ProjectionValid ⟨3799, 16110121935, 10⟩ :=
  projectionValid_of_lower (by decide +kernel) RootSmallI3799.ni_main

theorem projected_3543 : ProjectionValid ⟨3543, 33294251999, 11⟩ :=
  projectionValid_of_lower (by decide +kernel) RestrictedI3543.ni_main

theorem projected_3031 : ProjectionValid ⟨3031, 31146235741, 10⟩ :=
  projectionValid_of_lower (by decide +kernel) RootSmallI3031.ni_main

theorem budget95_mirror
    (h : SubRefuteNI (inputSet 4095) 16106189775 9 1) :
    SubRefuteNI (inputSet 4095) 3994575 9 1 :=
  transportNI [(18,30),(19,31),(20,32),(21,33),(22,34),(23,35)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) h

theorem projection_certificates_of_remaining
    (hbudget : SubRefuteNI (inputSet 4095) 16106189775 9 1)
    (hrow5 : SubRefuteNI (inputSet 2047) 1073741823 12 1)
    (hrow3 : SubRefuteNI (inputSet 2047) 68702961663 12 1)
    (hdeletez : SubRefuteNI (inputSet 2007) 33814345695 12 1) :
    ∀ c ∈ mainProjectionCertificates, ProjectionValid c :=
  ball_cons hbudget (ball_cons (budget95_mirror hbudget)
    (ball_cons projected_2007 (ball_cons projected_4079
      (ball_cons projected_3071 (ball_cons hrow5
        (ball_cons projected_3063 (ball_cons projected_3055
          (ball_cons hrow3 (ball_cons projected_3991
            (ball_cons projected_3927 (ball_cons projected_3799
              (ball_cons projected_3543 (ball_cons projected_3031
                (ball_cons hdeletez ball_nil))))))))))))))

end RootProjection

namespace Root4055Main
open Base
open Compute
open Search

def inputs : List Nat := [63, 4032, 258048, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520]
def cell : Nat := 33814345695
def target : Nat := TARGET_FULL &&& cell
def ngoal : Nat := cell ^^^ target
def gateCount : Nat := 12
def notBudget : Nat := 1
def lanes : List (Nat × Nat) := [(6442451334,5),(6543114246,5),(10737418890,5),(10905190410,5),(15036055566,5),(15036056448,5),(15270936576,5),(11995755200,7),(20401173715,7),(3993615,8),(119275975,8),(119304199,8),(187478027,8),(255591360,8),(255651840,8),(7633662400,9),(24696157655,9),(33294251999,11),(494262109,12)]
def m60 : Nat := 2 ^ (mkPairs cell target (List.range NM)).length - 1
def guard : Nat := packedGuard lanes.length
def notGoal (s : Nat × St) : Bool := !isGoalW target s.2.ws
def refuted (k : Nat) (s : Nat × St) : Bool :=
  !noptN true cell target ngoal m60 guard k s.1 s.2.ls s.2.pz s.2.ws

def allRootStates : List (Nat × St) :=
  (rootsNI inputs cell target gateCount lanes).map (fun s => (notBudget, s))

def statesR : List (Nat × St) := allRootStates

def statesR_0 : List (Nat × St) :=
  ((statesR.drop 0).take 1).flatMap
    (fun s => kidsN true cell m60 guard 11 s.1 s.2)

def statesR_0_1 : List (Nat × St) :=
  ((statesR_0.drop 1).take 1).flatMap
    (fun s => kidsN true cell m60 guard 10 s.1 s.2)

def statesR_0_2 : List (Nat × St) :=
  ((statesR_0.drop 2).take 1).flatMap
    (fun s => kidsN true cell m60 guard 10 s.1 s.2)

def statesR_0_3 : List (Nat × St) :=
  ((statesR_0.drop 3).take 1).flatMap
    (fun s => kidsN true cell m60 guard 10 s.1 s.2)

def statesR_0_5 : List (Nat × St) :=
  ((statesR_0.drop 5).take 1).flatMap
    (fun s => kidsN true cell m60 guard 10 s.1 s.2)

def statesR_0_6 : List (Nat × St) :=
  ((statesR_0.drop 6).take 1).flatMap
    (fun s => kidsN true cell m60 guard 10 s.1 s.2)

def statesR_0_7 : List (Nat × St) :=
  ((statesR_0.drop 7).take 1).flatMap
    (fun s => kidsN true cell m60 guard 10 s.1 s.2)

def statesR_0_13 : List (Nat × St) :=
  ((statesR_0.drop 13).take 1).flatMap
    (fun s => kidsN true cell m60 guard 10 s.1 s.2)

def statesR_0_15 : List (Nat × St) :=
  ((statesR_0.drop 15).take 1).flatMap
    (fun s => kidsN true cell m60 guard 10 s.1 s.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem profileWires :
    statesR.map (fun s => s.2.ws.map W.tt) = [[31, 1984, 126976, 520093696, 1090785345, 4363141380, 8726282760, 17452565520]] := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_0_1 :
    ((statesR_0.drop 0).take 1).all (refuted 11) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_1_0_3 :
    ((statesR_0_1.drop 0).take 3).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_1_3_2 :
    ((statesR_0_1.drop 3).take 2).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_1_5_6 :
    ((statesR_0_1.drop 5).take 6).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_1_11_13 :
    ((statesR_0_1.drop 11).take 13).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0_1 : statesR_0_1.length = 24 := by decide +kernel

theorem allR_0_1 : statesR_0_1.all (refuted 10) = true := by
  have tail_24 : (statesR_0_1.drop 24).all (refuted 10) = true :=
    all_drop_of_length_le statesR_0_1 (refuted 10) 24 (Nat.le_of_eq lengthR_0_1)
  have tail_11 : (statesR_0_1.drop 11).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_1 (refuted 10) 11 13 sliceR_0_1_11_13 tail_24
  have tail_5 : (statesR_0_1.drop 5).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_1 (refuted 10) 5 6 sliceR_0_1_5_6 tail_11
  have tail_3 : (statesR_0_1.drop 3).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_1 (refuted 10) 3 2 sliceR_0_1_3_2 tail_5
  have tail_0 : (statesR_0_1.drop 0).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_1 (refuted 10) 0 3 sliceR_0_1_0_3 tail_3
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0_1 :
    ((statesR_0.drop 1).take 1).all notGoal = true := by decide +kernel

theorem liftR_0_1 : ((statesR_0.drop 1).take 1).all (refuted 11) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 8
    ((statesR_0.drop 1).take 1) nonGoalR_0_1 allR_0_1


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_2_0_1 :
    ((statesR_0_2.drop 0).take 1).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_2_1_1 :
    ((statesR_0_2.drop 1).take 1).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_2_2_4 :
    ((statesR_0_2.drop 2).take 4).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_2_6_6 :
    ((statesR_0_2.drop 6).take 6).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_2_12_9 :
    ((statesR_0_2.drop 12).take 9).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0_2 : statesR_0_2.length = 21 := by decide +kernel

theorem allR_0_2 : statesR_0_2.all (refuted 10) = true := by
  have tail_21 : (statesR_0_2.drop 21).all (refuted 10) = true :=
    all_drop_of_length_le statesR_0_2 (refuted 10) 21 (Nat.le_of_eq lengthR_0_2)
  have tail_12 : (statesR_0_2.drop 12).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_2 (refuted 10) 12 9 sliceR_0_2_12_9 tail_21
  have tail_6 : (statesR_0_2.drop 6).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_2 (refuted 10) 6 6 sliceR_0_2_6_6 tail_12
  have tail_2 : (statesR_0_2.drop 2).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_2 (refuted 10) 2 4 sliceR_0_2_2_4 tail_6
  have tail_1 : (statesR_0_2.drop 1).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_2 (refuted 10) 1 1 sliceR_0_2_1_1 tail_2
  have tail_0 : (statesR_0_2.drop 0).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_2 (refuted 10) 0 1 sliceR_0_2_0_1 tail_1
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0_2 :
    ((statesR_0.drop 2).take 1).all notGoal = true := by decide +kernel

theorem liftR_0_2 : ((statesR_0.drop 2).take 1).all (refuted 11) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 8
    ((statesR_0.drop 2).take 1) nonGoalR_0_2 allR_0_2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_3_0_7 :
    ((statesR_0_3.drop 0).take 7).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_3_7_10 :
    ((statesR_0_3.drop 7).take 10).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0_3 : statesR_0_3.length = 17 := by decide +kernel

theorem allR_0_3 : statesR_0_3.all (refuted 10) = true := by
  have tail_17 : (statesR_0_3.drop 17).all (refuted 10) = true :=
    all_drop_of_length_le statesR_0_3 (refuted 10) 17 (Nat.le_of_eq lengthR_0_3)
  have tail_7 : (statesR_0_3.drop 7).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_3 (refuted 10) 7 10 sliceR_0_3_7_10 tail_17
  have tail_0 : (statesR_0_3.drop 0).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_3 (refuted 10) 0 7 sliceR_0_3_0_7 tail_7
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0_3 :
    ((statesR_0.drop 3).take 1).all notGoal = true := by decide +kernel

theorem liftR_0_3 : ((statesR_0.drop 3).take 1).all (refuted 11) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 8
    ((statesR_0.drop 3).take 1) nonGoalR_0_3 allR_0_3


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_4_1 :
    ((statesR_0.drop 4).take 1).all (refuted 11) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_5_0_9 :
    ((statesR_0_5.drop 0).take 9).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_5_9_13 :
    ((statesR_0_5.drop 9).take 13).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0_5 : statesR_0_5.length = 22 := by decide +kernel

theorem allR_0_5 : statesR_0_5.all (refuted 10) = true := by
  have tail_22 : (statesR_0_5.drop 22).all (refuted 10) = true :=
    all_drop_of_length_le statesR_0_5 (refuted 10) 22 (Nat.le_of_eq lengthR_0_5)
  have tail_9 : (statesR_0_5.drop 9).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_5 (refuted 10) 9 13 sliceR_0_5_9_13 tail_22
  have tail_0 : (statesR_0_5.drop 0).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_5 (refuted 10) 0 9 sliceR_0_5_0_9 tail_9
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0_5 :
    ((statesR_0.drop 5).take 1).all notGoal = true := by decide +kernel

theorem liftR_0_5 : ((statesR_0.drop 5).take 1).all (refuted 11) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 8
    ((statesR_0.drop 5).take 1) nonGoalR_0_5 allR_0_5


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_6_0_13 :
    ((statesR_0_6.drop 0).take 13).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_6_13_1 :
    ((statesR_0_6.drop 13).take 1).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0_6 : statesR_0_6.length = 14 := by decide +kernel

theorem allR_0_6 : statesR_0_6.all (refuted 10) = true := by
  have tail_14 : (statesR_0_6.drop 14).all (refuted 10) = true :=
    all_drop_of_length_le statesR_0_6 (refuted 10) 14 (Nat.le_of_eq lengthR_0_6)
  have tail_13 : (statesR_0_6.drop 13).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_6 (refuted 10) 13 1 sliceR_0_6_13_1 tail_14
  have tail_0 : (statesR_0_6.drop 0).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_6 (refuted 10) 0 13 sliceR_0_6_0_13 tail_13
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0_6 :
    ((statesR_0.drop 6).take 1).all notGoal = true := by decide +kernel

theorem liftR_0_6 : ((statesR_0.drop 6).take 1).all (refuted 11) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 8
    ((statesR_0.drop 6).take 1) nonGoalR_0_6 allR_0_6


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_7_0_7 :
    ((statesR_0_7.drop 0).take 7).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_7_7_7 :
    ((statesR_0_7.drop 7).take 7).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0_7 : statesR_0_7.length = 14 := by decide +kernel

theorem allR_0_7 : statesR_0_7.all (refuted 10) = true := by
  have tail_14 : (statesR_0_7.drop 14).all (refuted 10) = true :=
    all_drop_of_length_le statesR_0_7 (refuted 10) 14 (Nat.le_of_eq lengthR_0_7)
  have tail_7 : (statesR_0_7.drop 7).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_7 (refuted 10) 7 7 sliceR_0_7_7_7 tail_14
  have tail_0 : (statesR_0_7.drop 0).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_7 (refuted 10) 0 7 sliceR_0_7_0_7 tail_7
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0_7 :
    ((statesR_0.drop 7).take 1).all notGoal = true := by decide +kernel

theorem liftR_0_7 : ((statesR_0.drop 7).take 1).all (refuted 11) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 8
    ((statesR_0.drop 7).take 1) nonGoalR_0_7 allR_0_7


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_8_2 :
    ((statesR_0.drop 8).take 2).all (refuted 11) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_10_3 :
    ((statesR_0.drop 10).take 3).all (refuted 11) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_13_0_9 :
    ((statesR_0_13.drop 0).take 9).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_13_9_16 :
    ((statesR_0_13.drop 9).take 16).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0_13 : statesR_0_13.length = 25 := by decide +kernel

theorem allR_0_13 : statesR_0_13.all (refuted 10) = true := by
  have tail_25 : (statesR_0_13.drop 25).all (refuted 10) = true :=
    all_drop_of_length_le statesR_0_13 (refuted 10) 25 (Nat.le_of_eq lengthR_0_13)
  have tail_9 : (statesR_0_13.drop 9).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_13 (refuted 10) 9 16 sliceR_0_13_9_16 tail_25
  have tail_0 : (statesR_0_13.drop 0).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_13 (refuted 10) 0 9 sliceR_0_13_0_9 tail_9
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0_13 :
    ((statesR_0.drop 13).take 1).all notGoal = true := by decide +kernel

theorem liftR_0_13 : ((statesR_0.drop 13).take 1).all (refuted 11) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 8
    ((statesR_0.drop 13).take 1) nonGoalR_0_13 allR_0_13


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_14_1 :
    ((statesR_0.drop 14).take 1).all (refuted 11) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_15_0_5 :
    ((statesR_0_15.drop 0).take 5).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_15_5_11 :
    ((statesR_0_15.drop 5).take 11).all (refuted 10) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0_15 : statesR_0_15.length = 16 := by decide +kernel

theorem allR_0_15 : statesR_0_15.all (refuted 10) = true := by
  have tail_16 : (statesR_0_15.drop 16).all (refuted 10) = true :=
    all_drop_of_length_le statesR_0_15 (refuted 10) 16 (Nat.le_of_eq lengthR_0_15)
  have tail_5 : (statesR_0_15.drop 5).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_15 (refuted 10) 5 11 sliceR_0_15_5_11 tail_16
  have tail_0 : (statesR_0_15.drop 0).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_15 (refuted 10) 0 5 sliceR_0_15_0_5 tail_5
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0_15 :
    ((statesR_0.drop 15).take 1).all notGoal = true := by decide +kernel

theorem liftR_0_15 : ((statesR_0.drop 15).take 1).all (refuted 11) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 8
    ((statesR_0.drop 15).take 1) nonGoalR_0_15 allR_0_15


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_16_4 :
    ((statesR_0.drop 16).take 4).all (refuted 11) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_20_1 :
    ((statesR_0.drop 20).take 1).all (refuted 11) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_21_3 :
    ((statesR_0.drop 21).take 3).all (refuted 11) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_24_9 :
    ((statesR_0.drop 24).take 9).all (refuted 11) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0 : statesR_0.length = 33 := by decide +kernel

theorem allR_0 : statesR_0.all (refuted 11) = true := by
  have tail_33 : (statesR_0.drop 33).all (refuted 11) = true :=
    all_drop_of_length_le statesR_0 (refuted 11) 33 (Nat.le_of_eq lengthR_0)
  have tail_24 : (statesR_0.drop 24).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 24 9 sliceR_0_24_9 tail_33
  have tail_21 : (statesR_0.drop 21).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 21 3 sliceR_0_21_3 tail_24
  have tail_20 : (statesR_0.drop 20).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 20 1 sliceR_0_20_1 tail_21
  have tail_16 : (statesR_0.drop 16).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 16 4 sliceR_0_16_4 tail_20
  have tail_15 : (statesR_0.drop 15).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 15 1 liftR_0_15 tail_16
  have tail_14 : (statesR_0.drop 14).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 14 1 sliceR_0_14_1 tail_15
  have tail_13 : (statesR_0.drop 13).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 13 1 liftR_0_13 tail_14
  have tail_10 : (statesR_0.drop 10).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 10 3 sliceR_0_10_3 tail_13
  have tail_8 : (statesR_0.drop 8).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 8 2 sliceR_0_8_2 tail_10
  have tail_7 : (statesR_0.drop 7).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 7 1 liftR_0_7 tail_8
  have tail_6 : (statesR_0.drop 6).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 6 1 liftR_0_6 tail_7
  have tail_5 : (statesR_0.drop 5).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 5 1 liftR_0_5 tail_6
  have tail_4 : (statesR_0.drop 4).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 4 1 sliceR_0_4_1 tail_5
  have tail_3 : (statesR_0.drop 3).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 3 1 liftR_0_3 tail_4
  have tail_2 : (statesR_0.drop 2).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 2 1 liftR_0_2 tail_3
  have tail_1 : (statesR_0.drop 1).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 1 1 liftR_0_1 tail_2
  have tail_0 : (statesR_0.drop 0).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 0 1 sliceR_0_0_1 tail_1
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0 :
    ((statesR.drop 0).take 1).all notGoal = true := by decide +kernel

theorem liftR_0 : ((statesR.drop 0).take 1).all (refuted 12) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 9
    ((statesR.drop 0).take 1) nonGoalR_0 allR_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR : statesR.length = 1 := by decide +kernel

theorem allR : statesR.all (refuted 12) = true := by
  have tail_1 : (statesR.drop 1).all (refuted 12) = true :=
    all_drop_of_length_le statesR (refuted 12) 1 (Nat.le_of_eq lengthR)
  have tail_0 : (statesR.drop 0).all (refuted 12) = true :=
    all_drop_take_merge statesR (refuted 12) 0 1 liftR_0 tail_1
  simpa only [List.drop_zero] using tail_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nodeParameters :
    checkNodeI inputs cell target ngoal m60 guard (packedBInit gateCount lanes)
      gateCount lanes (mkInpwI inputs cell target lanes) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem refutedNode : runNodeNI true inputs cell gateCount notBudget lanes = true := by
  have hr : statesR.all (refuted gateCount) = true := by
    simpa only [gateCount] using allR
  have hc := nodeParameters
  dsimp only [statesR, allRootStates, refuted, target, ngoal, m60, guard] at hr hc
  have hf : refuted gateCount = (fun s : Nat × St =>
      !noptN true cell (TARGET_FULL &&& cell) (cell ^^^ (TARGET_FULL &&& cell))
        (2 ^ (mkPairs cell (TARGET_FULL &&& cell) (List.range NM)).length - 1)
        (packedGuard lanes.length) gateCount s.1 s.2.ls s.2.pz s.2.ws) := by
    funext s
    simp only [refuted, target, ngoal, m60, guard]
  rw [hf] at hr
  rw [runNodeNI_eq_tagged]
  simp only [Bool.and_eq_true]
  exact ⟨hc, hr⟩

theorem lowerBound
    (hL : ∀ p ∈ lanes, SubRefuteNI inputs p.1 (p.2 - 1) notBudget) :
    SubRefuteNI inputs cell gateCount notBudget :=
  prove_nodeNI true inputs hL refutedNode

end Root4055Main

namespace RestrictedI2007Col5
open Search
open RootProjection


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem niRootLanesChecked :
    ∀ p ∈ Root4055Main.lanes,
      SubRefuteNI Root4055Main.inputs p.1 (p.2 - 1)
        Root4055Main.notBudget := by
  simpa only [Root4055Main.lanes,
    Root4055Main.inputs,
    Root4055Main.notBudget, S, ni_inputs, ni_main_lanes] using
    ni_main_lanes_checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_main : SubRefuteNI (inputSet 2007) 33814345695 12 1 :=
  SubRefuteNI_of_avMI_subset
    (I := inputSet 2007) (J := Root4055Main.inputs)
    (by decide +kernel)
    (Root4055Main.lowerBound niRootLanesChecked)

end RestrictedI2007Col5

namespace RootProjection
open Base
open Search

theorem projection_certificates_checked :
    ∀ c ∈ mainProjectionCertificates, ProjectionValid c := by
  have hbudget : SubRefuteNI (inputSet 4095) 16106189775 9 1 := by
    rw [show inputSet 4095 = Budget95.b95_inputs by decide +kernel]
    exact Budget95.b95_main
  exact projection_certificates_of_remaining hbudget
    CriticalI2047.row5_refuted CriticalI2047.row3_refuted
    RestrictedI2007Col5.ni_main

theorem no_thirteen_with_one_not : SubRefuteN CELL_FULL 13 1 :=
  main_refuted_of_projection_certificates projection_certificates_checked

end RootProjection

def upper14 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [9, 0]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [1, 13]⟩,
    ⟨.or, [2, 13]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [16, 7]⟩,
    ⟨.or, [6, 17]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [19, 17]⟩,
    ⟨.and, [14, 20]⟩, ⟨.and, [18, 12]⟩, ⟨.or, [21, 22]⟩,
    ⟨.and, [6, 15]⟩, ⟨.or, [24, 23]⟩], 25⟩

theorem upper14_fanin : PEqualNP.MetaComplexity.FanInTwo upper14 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, upper14]

theorem upper14_earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 upper14 := by
  decide

theorem upper14_notCount : PEqualNP.NotBracket.notCount upper14 ≤ 1 := by
  decide

theorem upper14_size : upper14.size ≤ 14 := by
  decide

set_option maxRecDepth 65536 in
theorem upper14_rep : PEqualNP.Represents.Represents
    (fun (i j : Fin 6) => Nat.testBit 13341038215 (6 * i.val + j.val)) upper14 := by
  decide +kernel


theorem exact14_of_projection_certificates
    (hValid : ∀ c ∈ RootProjection.mainProjectionCertificates,
      RootProjection.ProjectionValid c) :
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 13341038215 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 13341038215 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨upper14, upper14_fanin, upper14_earlier, upper14_notCount,
    upper14_size, upper14_rep⟩, ?_⟩
  intro C hF _hEarlier hNot hRep
  exact Search.oneNotLower14_of_refute
    (RootProjection.main_refuted_of_projection_certificates hValid) C hF hNot hRep


end PEqualNP.Outside.V_meta_124910__k14_aux

theorem PEqualNP.Outside.V_meta_124910__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 13341038215 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 13341038215 (6 * i.val + j.val)) C →
  14 ≤ C.size) :=
  PEqualNP.Outside.V_meta_124910__k14_aux.exact14_of_projection_certificates
    PEqualNP.Outside.V_meta_124910__k14_aux.RootProjection.projection_certificates_checked
