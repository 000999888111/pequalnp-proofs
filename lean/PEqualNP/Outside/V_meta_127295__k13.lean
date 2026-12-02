import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127295__k13.Coach007_V_meta_127671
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

def sampleMask : List ℕ := [0, 2236933, 0, 560132, 4294967301, 35184374194176, 4, 557056, 0, 0, 0, 0, 536912128, 0, 4398046544900, 0, 131073, 0, 1125900041585668, 0, 538968064, 0, 1125899908939780, 2251799950524416, 1099545182976, 0, 864691128589356032, 0, 536870912, 0, 536871936, 576601490496454656, 0, 2220498092032, 0, 2401350574931968, 35205846925312, 35188667056128, 1130319428190208, 2392554481942528, 0, 0, 0, 0, 40681930227712, 0, 190215511606272, 0, 1127003713437696, 2251799813816320, 0, 0, 2097152, 2286984188002304, 289356293238423552, 2392537302040576, 289357375603736832, 864693328048816128, 0, 0, 288231475663339520, 35184942514176, 289360674105065472, 576601489791778816]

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
  if M = 71777214294589695 then [(1,17), (48,50), (18,19), (16,17), (33,32), (3,19), (6,2), (49,51), (3,2), (18,50), (6,2), (23,19), (49,17), (18,50), (23,19), (49,17), (48,32), (23,19), (18,2), (35,51), (18,2), (48,50), (18,2), (18,19), (49,51), (18,19), (23,21), (49,51), (48,50), (23,21), (18,50), (35,34), (18,50), (48,32), (18,19), (18,50)] else
  if M = 18374966859414961920 then [(24,25), (26,27), (44,45), (57,25), (31,27), (61,45), (57,59), (31,29), (61,29)] else
  if M = 1085102592571150095 then [(33,41), (16,25), (48,58), (16,17), (57,41), (57,25), (26,58), (1,17), (57,59), (57,59), (26,27), (1,9)] else
  if M = 14757395258967641292 then [(3,2), (18,2), (26,27), (3,2), (7,47), (26,2), (35,2), (31,27), (18,2), (63,47), (26,58), (35,43), (31,47), (18,50), (63,59)] else
  if M = 18446744073709551615 then [(33,41), (7,15), (3,19), (16,25), (48,50), (26,27), (4,0), (18,27), (49,59), (56,58), (3,2), (39,47), (31,29), (37,45), (20,21), (33,41), (44,40), (1,17), (26,58), (18,50), (24,25), (1,9), (53,21), (18,50), (49,19), (57,41), (31,15), (18,19), (57,25), (18,50), (31,27), (1,0), (31,27), (63,59), (26,58), (26,2), (46,47), (61,29), (61,45), (5,21), (56,41), (56,40), (49,17), (62,58), (35,50), (57,25), (26,9), (5,21), (48,50), (57,19), (57,59), (31,29), (18,50), (57,59), (18,27), (31,29), (1,9), (31,29), (63,47), (26,27), (26,58), (46,42), (61,45), (61,29), (5,13), (56,58), (56,58), (49,59), (62,47), (35,58), (57,59), (26,58), (5,13), (48,32), (57,27)] else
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

def layout71777214294589695 : ChainLayout := ⟨12, 4095, [⟨1, 17, 49, 51⟩, ⟨48, 50, 18, 19⟩, ⟨18, 19, 23, 21⟩, ⟨16, 17, 49, 51⟩, ⟨33, 32, 48, 50⟩, ⟨3, 19, 23, 21⟩, ⟨6, 2, 18, 50⟩, ⟨49, 51, 35, 34⟩, ⟨3, 2, 18, 50⟩, ⟨18, 50, 48, 32⟩, ⟨6, 2, 18, 19⟩, ⟨23, 19, 18, 50⟩]⟩

def layout18374966859414961920 : ChainLayout := ⟨3, 7, [⟨24, 25, 57, 59⟩, ⟨26, 27, 31, 29⟩, ⟨44, 45, 61, 29⟩]⟩

def layout1085102592571150095 : ChainLayout := ⟨4, 15, [⟨33, 41, 57, 59⟩, ⟨16, 25, 57, 59⟩, ⟨48, 58, 26, 27⟩, ⟨16, 17, 1, 9⟩]⟩

def layout14757395258967641292 : ChainLayout := ⟨5, 31, [⟨3, 2, 26, 58⟩, ⟨18, 2, 35, 43⟩, ⟨26, 27, 31, 47⟩, ⟨3, 2, 18, 50⟩, ⟨7, 47, 63, 59⟩]⟩

def layout18446744073709551615 : ChainLayout := ⟨25, 33554431, [⟨33, 41, 57, 59⟩, ⟨7, 15, 31, 29⟩, ⟨3, 19, 18, 50⟩, ⟨16, 25, 57, 59⟩, ⟨48, 50, 18, 27⟩, ⟨26, 27, 31, 29⟩, ⟨4, 0, 1, 9⟩, ⟨18, 27, 31, 29⟩, ⟨49, 59, 63, 47⟩, ⟨56, 58, 26, 27⟩, ⟨3, 2, 26, 58⟩, ⟨39, 47, 46, 42⟩, ⟨31, 29, 61, 45⟩, ⟨37, 45, 61, 29⟩, ⟨20, 21, 5, 13⟩, ⟨33, 41, 56, 58⟩, ⟨44, 40, 56, 58⟩, ⟨1, 17, 49, 59⟩, ⟨26, 58, 62, 47⟩, ⟨18, 50, 35, 58⟩, ⟨24, 25, 57, 59⟩, ⟨1, 9, 26, 58⟩, ⟨53, 21, 5, 13⟩, ⟨18, 50, 48, 32⟩, ⟨49, 19, 57, 27⟩]⟩

def layouts (M : ℕ) : Option ChainLayout :=
  if M = 71777214294589695 then some layout71777214294589695 else
  if M = 18374966859414961920 then some layout18374966859414961920 else
  if M = 1085102592571150095 then some layout1085102592571150095 else
  if M = 14757395258967641292 then some layout14757395258967641292 else
  if M = 18446744073709551615 then some layout18446744073709551615 else
    none

def chosenRows (M : ℕ) (ws : List W) : List FourRows :=
  match layouts M with
  | none => []
  | some h => gatherBits h ws 0 0

def certifiedRows (M target : ℕ) (ws : List W) : List FourRows :=
  (chosenRows M ws).filter (fun c => decide (rowValid M target c))

theorem certifiedRows_sound {M target : ℕ} {ws : List W} (c : FourRows)
    (hc : c ∈ certifiedRows M target ws) : rowValid M target c := by
  exact of_decide_eq_true (List.mem_filter.mp hc).2

def chainCheck (cell target m k : ℕ) (ws : List W) : Bool :=
  if k ≤ (lenW ws)+1 then
    if (certifiedRows cell target ws).any (fun c => ws.all (goodWire c)) then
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

theorem chainCheck_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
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
      obtain ⟨c,hc,hw⟩ := List.any_eq_true.mp hc
      obtain ⟨n,ht⟩ := countTrace h
      obtain ⟨hm,hgoal⟩ := certifiedRows_sound (M := M) (target := target) (ws := ws) c hc
      have hn := twoNeg ht hm hgoal (fun u hu => by
        obtain ⟨w,hw',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
        exact goodWire_up c w (List.all_eq_true.mp hw w hw'))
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
def TARGET_FULL : ℕ := 17578482808816750842

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def f (x : Fin 6 → Bool) : Bool := (17578482808816750842 : ℕ).testBit (tableIndex x)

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
lemma node4222189076152335 : SubRefute 4222189076152335 7 :=
  prove_node (M := 4222189076152335) (target := 844467880132618) (ngoal := 3377721196019717) (m60 := (2 ^ 64 - 1)) (guard := packedGuard 0) (binit := packedBInit 7 []) (K := 7) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node71776119077928960 : SubRefute 71776119077928960 6 :=
  prove_node (M := 71776119077928960) (target := 68398419354648576) (ngoal := 3377699723280384) (m60 := (2 ^ 55 - 1)) (guard := packedGuard 0) (binit := packedBInit 6 []) (K := 6) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node16711935 : SubRefute 16711935 6 :=
  prove_node (M := 16711935) (target := 13959418) (ngoal := 2752517) (m60 := (2 ^ 55 - 1)) (guard := packedGuard 0) (binit := packedBInit 6 []) (K := 6) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node14355442858917939 : SubRefute 14355442858917939 5 :=
  prove_node (M := 14355442858917939) (target := 14355438561722418) (ngoal := 4297195521) (m60 := (2 ^ 48 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node57421771435671756 : SubRefute 57421771435671756 5 :=
  prove_node (M := 57421771435671756) (target := 54044054534750408) (ngoal := 3377716900921348) (m60 := (2 ^ 55 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node47851476196393130 : SubRefute 47851476196393130 5 :=
  prove_node (M := 47851476196393130) (target := 45599676379955370) (ngoal := 2251799816437760) (m60 := (2 ^ 48 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node71777214277877760 : SubRefute 71777214277877760 4 :=
  prove_node (M := 71777214277877760) (target := 68399493082513408) (ngoal := 3377721195364352) (m60 := (2 ^ 48 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node3342387 : SubRefute 3342387 4 :=
  prove_node (M := 3342387) (target := 1114162) (ngoal := 2228225) (m60 := (2 ^ 15 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node844437815230467 : SubRefute 844437815230467 4 :=
  prove_node (M := 844437815230467) (target := 844433520132098) (ngoal := 4295098369) (m60 := (2 ^ 15 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

def p71777214294589695_L : List (ℕ × ℕ) := [(4222189076152335, 8), (71776119077928960, 7), (16711935, 7), (14355442858917939, 6), (57421771435671756, 6), (47851476196393130, 6), (71777214277877760, 5), (3342387, 5), (844437815230467, 5)]
def p71777214294589695_M : ℕ := 2 ^ 243 - 1
def p71777214294589695_g : ℕ := 9150170671482912
def p71777214294589695_b : ℕ := 10579883748112610
def p71777214294589695_w0 : ℕ := Nat.lor (Nat.shiftLeft 2247410340364224 64) 2301348188533030911
def p71777214294589695_w1 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w0 64) 13835058055349141759
def p71777214294589695_w2 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w1 64) 9241386369547950513
def p71777214294589695_w3 : ℕ := Nat.lor (Nat.shiftLeft 1251489524631331 64) 10504897310077259335
def p71777214294589695_w4 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w3 64) 2563050546444967054
def p71777214294589695_w5 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w4 64) 5126101072675002541
def p71777214294589695_w6 : ℕ := Nat.lor (Nat.shiftLeft 998360366463168 64) 1022321015258313144
def p71777214294589695_w7 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w6 64) 13835058055311917169
def p71777214294589695_w8 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w7 64) 9231374490787643664
def p71777214294589695_w9 : ℕ := Nat.lor (Nat.shiftLeft 1000799917193443 64) 10248191152060854712
def p71777214294589695_w10 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w9 64) 16398108601719659633
def p71777214294589695_w11 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w10 64) 14347463684702339356
def p71777214294589695_w12 : ℕ := Nat.lor (Nat.shiftLeft 2251791223750656 64) 2305834213154160767
def p71777214294589695_w13 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w12 64) 18437754432348225280
def p71777214294589695_w14 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w13 64) 17979273845305188
def p71777214294589695_w15 : ℕ := Nat.lor (Nat.shiftLeft 2018247191130809 64) 6678371142145336690
def p71777214294589695_w16 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w15 64) 13356742284290673381
def p71777214294589695_w17 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w16 64) 8266740492805238758
def p71777214294589695_w18 : ℕ := Nat.lor (Nat.shiftLeft 233551731621888 64) 239156973184286733
def p71777214294589695_w19 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w18 64) 5089069400001754368
def p71777214294589695_w20 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w19 64) 1864772324687872
def p71777214294589695_w21 : ℕ := Nat.lor (Nat.shiftLeft 233559430623929 64) 4850850875359749389
def p71777214294589695_w22 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w21 64) 5097126651945956837
def p71777214294589695_w23 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w22 64) 8252490763609309314
def p71777214294589695_w24 : ℕ := Nat.lor (Nat.shiftLeft 2251799813652480 64) 2305843009180139647
def p71777214294589695_w25 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w24 64) 18446726481590616063
def p71777214294589695_w26 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w25 64) 18428729675804200000
def p71777214294589695_w27 : ℕ := Nat.lor (Nat.shiftLeft 70506452091906 64) 72198606942111748
def p71777214294589695_w28 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w27 64) 144397213884223496
def p71777214294589695_w29 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w28 64) 288794426220740608
def p71777214294589695_w30 : ℕ := Nat.lor (Nat.shiftLeft 2181293361561600 64) 2233644402239078523
def p71777214294589695_w31 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w30 64) 18302329818535948279
def p71777214294589695_w32 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w31 64) 18140499299048508480
def p71777214294589695_w33 : ℕ := Nat.lor (Nat.shiftLeft 2181293361562626 64) 2233644402240129147
def p71777214294589695_w34 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w33 64) 18302330369365503991
def p71777214294589695_w35 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w34 64) 18141063348513557568
def p71777214294589695_w36 : ℕ := Nat.lor (Nat.shiftLeft 2251799813685247 64) 16140901064495857791
def p71777214294589695_w37 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w36 64) 18446744073642442752
def p71777214294589695_w38 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w37 64) 66571467406
def p71777214294589695_w39 : ℕ := Nat.lor (Nat.shiftLeft 1815541141366579 64) 11082486165614153319
def p71777214294589695_w40 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w39 64) 3718228257518755022
def p71777214294589695_w41 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w40 64) 7436456517608077999
def p71777214294589695_w42 : ℕ := Nat.lor (Nat.shiftLeft 436258672318668 64) 6917529027641081880
def p71777214294589695_w43 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w42 64) 14728515816177795072
def p71777214294589695_w44 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w43 64) 8595505152
def p71777214294589695_w45 : ℕ := Nat.lor (Nat.shiftLeft 436258672318668 64) 8776643156400459288
def p71777214294589695_w46 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w45 64) 14728515816231902414
def p71777214294589695_w47 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w46 64) 7436456468227620897
def p71777214294589695_w48 : ℕ := Nat.lor (Nat.shiftLeft 2251799813685247 64) 18446744073709551488
def p71777214294589695_w49 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w48 64) 0
def p71777214294589695_w50 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w49 64) 11159572626
def p71777214294589695_w51 : ℕ := Nat.lor (Nat.shiftLeft 2115193562757180 64) 2165958208263352440
def p71777214294589695_w52 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w51 64) 4331916416526704880
def p71777214294589695_w53 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w52 64) 8663832819390816914
def p71777214294589695_w54 : ℕ := Nat.lor (Nat.shiftLeft 136606250928067 64) 16280785865446199168
def p71777214294589695_w55 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w54 64) 0
def p71777214294589695_w56 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w55 64) 36864
def p71777214294589695_w57 : ℕ := Nat.lor (Nat.shiftLeft 136606250928067 64) 16280785865446199288
def p71777214294589695_w58 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w57 64) 4331916416526704880
def p71777214294589695_w59 : ℕ := Nat.lor (Nat.shiftLeft p71777214294589695_w58 64) 8663832808231318016
def p71777214294589695_I : List W := [⟨47851476196393130, p71777214294589695_w2, p71777214294589695_w5, p71777214294589695_w8, p71777214294589695_w11, 0, 1073741824, 1073741824⟩, ⟨57421771435671756, p71777214294589695_w14, p71777214294589695_w17, p71777214294589695_w20, p71777214294589695_w23, 285873023483904, 16777216, 285873040261120⟩, ⟨67555025218437360, p71777214294589695_w26, p71777214294589695_w29, p71777214294589695_w32, p71777214294589695_w35, 281474976710657, 0, 281474976710657⟩, ⟨71776119077928960, p71777214294589695_w38, p71777214294589695_w41, p71777214294589695_w44, p71777214294589695_w47, 0, 64, 64⟩, ⟨71777214277877760, p71777214294589695_w50, p71777214294589695_w53, p71777214294589695_w56, p71777214294589695_w59, 4398046515200, 68719476736, 4466765991936⟩]
def p71777214294589695_root : List St := (p71777214294589695_I.sublists.filter (okRoot p71777214294589695_M p71777214294589695_g p71777214294589695_b 10)).map (fun l => ⟨0, Nat.sub p71777214294589695_b (sumC l), l⟩)
abbrev p71777214294589695_f (k : ℕ) (s : St) : Bool := !noptF 71777214294589695 68399493096472826 3377721198116869 p71777214294589695_M p71777214294589695_g k s.ls s.pz s.ws
def p71777214294589695_cert_k0 : List St := (p71777214294589695_root).flatMap (kidsL 71777214294589695 p71777214294589695_M p71777214294589695_g 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p71777214294589695_cert_s0_p0 : ((p71777214294589695_cert_k0).take 14).all (p71777214294589695_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p71777214294589695_cert_s0_p14 : (((p71777214294589695_cert_k0).drop 14).take 7).all (p71777214294589695_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p71777214294589695_cert_s0_p21 : (((p71777214294589695_cert_k0).drop 21).take 4).all (p71777214294589695_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p71777214294589695_cert_s0_p25 : ((p71777214294589695_cert_k0).drop 25).all (p71777214294589695_f 9) = true := by decide +kernel
lemma p71777214294589695_cert_s0 : (p71777214294589695_cert_k0).all (p71777214294589695_f 9) = true :=
  all_first p71777214294589695_cert_k0 (p71777214294589695_f 9) 14 p71777214294589695_cert_s0_p0 (all_next p71777214294589695_cert_k0 (p71777214294589695_f 9) 14 7 p71777214294589695_cert_s0_p14 (all_next p71777214294589695_cert_k0 (p71777214294589695_f 9) 21 4 p71777214294589695_cert_s0_p21 (p71777214294589695_cert_s0_p25)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p71777214294589695_cert_p0 : (p71777214294589695_root).all (p71777214294589695_f 10) = true :=
  expand_refute 71777214294589695 68399493096472826 3377721198116869 p71777214294589695_M p71777214294589695_g 7 (p71777214294589695_root) (by decide +kernel) p71777214294589695_cert_s0
lemma p71777214294589695_cert : (p71777214294589695_root).all (p71777214294589695_f 10) = true :=
  p71777214294589695_cert_p0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node71777214294589695 : SubRefute 71777214294589695 10 :=
  prove_submat (M := 71777214294589695) (target := 68399493096472826) (ngoal := 3377721198116869) (m60 := p71777214294589695_M) (guard := p71777214294589695_g) (binit := p71777214294589695_b) (K := 10) (lanes := p71777214294589695_L) (inpw := p71777214294589695_I) (by decide +kernel) (ball_cons node4222189076152335 (ball_cons node71776119077928960 (ball_cons node16711935 (ball_cons node14355442858917939 (ball_cons node57421771435671756 (ball_cons node47851476196393130 (ball_cons node71777214277877760 (ball_cons node3342387 (ball_cons node844437815230467 ball_nil))))))))) p71777214294589695_cert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node18374686483949813760 : SubRefute 18374686483949813760 6 :=
  prove_node (M := 18374686483949813760) (target := 17509995354790035456) (ngoal := 864691129159778304) (m60 := (2 ^ 55 - 1)) (guard := packedGuard 0) (binit := packedBInit 6 []) (K := 6) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node14699973487531969536 : SubRefute 14699973487531969536 6 :=
  prove_node (M := 14699973487531969536) (target := 13835128427314692096) (ngoal := 864845060217277440) (m60 := (2 ^ 63 - 1)) (guard := packedGuard 0) (binit := packedBInit 6 []) (K := 6) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node1080880403494997760 : SubRefute 1080880403494997760 5 :=
  prove_node (M := 1080880403494997760) (target := 216172782197669888) (ngoal := 864707621297327872) (m60 := (2 ^ 48 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node18374966855136706560 : SubRefute 18374966855136706560 5 :=
  prove_node (M := 18374966855136706560) (target := 17510083312146710528) (ngoal := 864883542989996032) (m60 := (2 ^ 64 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node4278255360 : SubRefute 4278255360 5 :=
  prove_node (M := 4278255360) (target := 3573567488) (ngoal := 704687872) (m60 := (2 ^ 63 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node12249977906276641280 : SubRefute 12249977906276641280 4 :=
  prove_node (M := 12249977906276641280) (target := 11673330236291809280) (ngoal := 576647669984832000) (m60 := (2 ^ 48 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node1080863910820577280 : SubRefute 1080863910820577280 4 :=
  prove_node (M := 1080863910820577280) (target := 216172782197669888) (ngoal := 864691128622907392) (m60 := (2 ^ 16 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node3674993371882992384 : SubRefute 3674993371882992384 4 :=
  prove_node (M := 3674993371882992384) (target := 3674954888405585920) (ngoal := 38483477406464) (m60 := (2 ^ 64 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node3422604288 : SubRefute 3422604288 4 :=
  prove_node (M := 3422604288) (target := 3288350720) (ngoal := 134253568) (m60 := (2 ^ 16 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node18374966859414961920 : SubRefute 18374966859414961920 9 :=
  prove_node (M := 18374966859414961920) (target := 17510083315720278016) (ngoal := 864883543694683904) (m60 := (2 ^ 264 - 1)) (guard := packedGuard 9) (binit := packedBInit 9 [(18374686483949813760, 7), (14699973487531969536, 7), (1080880403494997760, 6), (18374966855136706560, 6), (4278255360, 6), (12249977906276641280, 5), (1080863910820577280, 5), (3674993371882992384, 5), (3422604288, 5)]) (K := 9) (lanes := [(18374686483949813760, 7), (14699973487531969536, 7), (1080880403494997760, 6), (18374966855136706560, 6), (4278255360, 6), (12249977906276641280, 5), (1080863910820577280, 5), (3674993371882992384, 5), (3422604288, 5)]) (ball_cons node18374686483949813760 (ball_cons node14699973487531969536 (ball_cons node1080880403494997760 (ball_cons node18374966855136706560 (ball_cons node4278255360 (ball_cons node12249977906276641280 (ball_cons node1080863910820577280 (ball_cons node3674993371882992384 (ball_cons node3422604288 ball_nil))))))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node217020518514230019 : SubRefute 217020518514230019 6 :=
  prove_node (M := 217020518514230019) (target := 217017215650693122) (ngoal := 3302863536897) (m60 := (2 ^ 64 - 1)) (guard := packedGuard 0) (binit := packedBInit 6 []) (K := 6) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node868082074056920076 : SubRefute 868082074056920076 5 :=
  prove_node (M := 868082074056920076) (target := 34427109384) (ngoal := 868082039629810692) (m60 := (2 ^ 48 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node1085102592318504960 : SubRefute 1085102592318504960 5 :=
  prove_node (M := 1085102592318504960) (target := 217017249993588736) (ngoal := 868085342324916224) (m60 := (2 ^ 60 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node723401728380766730 : SubRefute 723401728380766730 5 :=
  prove_node (M := 723401728380766730) (target := 144678180978950154) (ngoal := 578723547401816576) (m60 := (2 ^ 60 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node50529027 : SubRefute 50529027 4 :=
  prove_node (M := 50529027) (target := 16842754) (ngoal := 33686273) (m60 := (2 ^ 15 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node202116108 : SubRefute 202116108 4 :=
  prove_node (M := 202116108) (target := 67371016) (ngoal := 134745092) (m60 := (2 ^ 15 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node1085102592571150095 : SubRefute 1085102592571150095 9 :=
  prove_node (M := 1085102592571150095) (target := 217017250077802506) (ngoal := 868085342493347589) (m60 := (2 ^ 252 - 1)) (guard := packedGuard 9) (binit := packedBInit 9 [(4222189076152335, 8), (217020518514230019, 7), (868082074056920076, 6), (1085102592318504960, 6), (1080880403494997760, 6), (723401728380766730, 6), (50529027, 5), (844437815230467, 5), (202116108, 5)]) (K := 9) (lanes := [(4222189076152335, 8), (217020518514230019, 7), (868082074056920076, 6), (1085102592318504960, 6), (1080880403494997760, 6), (723401728380766730, 6), (50529027, 5), (844437815230467, 5), (202116108, 5)]) (ball_cons node4222189076152335 (ball_cons node217020518514230019 (ball_cons node868082074056920076 (ball_cons node1085102592318504960 (ball_cons node1080880403494997760 (ball_cons node723401728380766730 (ball_cons node50529027 (ball_cons node844437815230467 (ball_cons node202116108 ball_nil))))))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node3435973836 : SubRefute 3435973836 7 :=
  prove_node (M := 3435973836) (target := 3301195976) (ngoal := 134777860) (m60 := (2 ^ 60 - 1)) (guard := packedGuard 0) (binit := packedBInit 7 []) (K := 7) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node14757395255531667456 : SubRefute 14757395255531667456 5 :=
  prove_node (M := 14757395255531667456) (target := 13889172478548246528) (ngoal := 868222776983420928) (m60 := (2 ^ 64 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node13369548 : SubRefute 13369548 4 :=
  prove_node (M := 13369548) (target := 12845256) (ngoal := 524292) (m60 := (2 ^ 12 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node3377751260921868 : SubRefute 3377751260921868 4 :=
  prove_node (M := 3377751260921868) (target := 34360000520) (ngoal := 3377716900921348) (m60 := (2 ^ 15 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

def p14757395258967641292_L : List (ℕ × ℕ) := [(3435973836, 8), (14699973487531969536, 7), (14757395255531667456, 6), (57421771435671756, 6), (868082074056920076, 6), (13369548, 5), (202116108, 5), (3377751260921868, 5), (3422604288, 5)]
def p14757395258967641292_M : ℕ := 2 ^ 267 - 1
def p14757395258967641292_g : ℕ := 9150170671482912
def p14757395258967641292_b : ℕ := 10293941988374689
def p14757395258967641292_w0 : ℕ := Nat.lor (Nat.shiftLeft 2047 64) 16141041793394278431
def p14757395258967641292_w1 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w0 64) 18410717475713835008
def p14757395258967641292_w2 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w1 64) 562915593682944
def p14757395258967641292_w3 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w2 64) 144106392519695065
def p14757395258967641292_w4 : ℕ := Nat.lor (Nat.shiftLeft 1383 64) 10781149637170784149
def p14757395258967641292_w5 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w4 64) 11409440132997551518
def p14757395258967641292_w6 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w5 64) 6231110401264033366
def p14757395258967641292_w7 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w6 64) 8744272384571103892
def p14757395258967641292_w8 : ℕ := Nat.lor (Nat.shiftLeft 664 64) 6917574683143438346
def p14757395258967641292_w9 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w8 64) 7025616132108738560
def p14757395258967641292_w10 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w9 64) 182622009425920
def p14757395258967641292_w11 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w10 64) 46751234587197513
def p14757395258967641292_w12 : ℕ := Nat.lor (Nat.shiftLeft 664 64) 8475257210063382410
def p14757395258967641292_w13 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w12 64) 7049954921501193630
def p14757395258967641292_w14 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w13 64) 6230912729689202262
def p14757395258967641292_w15 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w14 64) 8693668461225803853
def p14757395258967641292_w16 : ℕ := Nat.lor (Nat.shiftLeft 2047 64) 18446744073709551615
def p14757395258967641292_w17 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w16 64) 18446741874820513791
def p14757395258967641292_w18 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w17 64) 9223934986806100095
def p14757395258967641292_w19 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w18 64) 18446744073172701840
def p14757395258967641292_w20 : ℕ := Nat.lor (Nat.shiftLeft 65 64) 73187960983404801
def p14757395258967641292_w21 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w20 64) 289373938042077444
def p14757395258967641292_w22 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w21 64) 292751843933619204
def p14757395258967641292_w23 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w22 64) 1157495752168313360
def p14757395258967641292_w24 : ℕ := Nat.lor (Nat.shiftLeft 1982 64) 18373556112726146814
def p14757395258967641292_w25 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w24 64) 18157368006571654907
def p14757395258967641292_w26 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w25 64) 9223917118651629691
def p14757395258967641292_w27 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w26 64) 17289248321021427840
def p14757395258967641292_w28 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w24 64) 18157368076364873467
def p14757395258967641292_w29 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w28 64) 9516651094430778491
def p14757395258967641292_w30 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w29 64) 17289248321038467200
def p14757395258967641292_w31 : ℕ := Nat.lor (Nat.shiftLeft 2047 64) 18446603336221720544
def p14757395258967641292_w32 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w31 64) 134217727
def p14757395258967641292_w33 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w32 64) 18446181123756130431
def p14757395258967641292_w34 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w33 64) 18302628885633717924
def p14757395258967641292_w35 : ℕ := Nat.lor (Nat.shiftLeft 1653 64) 15697128677994558937
def p14757395258967641292_w36 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w35 64) 15521477571634387415
def p14757395258967641292_w37 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w36 64) 7448282490849580903
def p14757395258967641292_w38 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w37 64) 6745678065408892564
def p14757395258967641292_w39 : ℕ := Nat.lor (Nat.shiftLeft 394 64) 2749588309998144032
def p14757395258967641292_w40 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w39 64) 25830952
def p14757395258967641292_w41 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w40 64) 10998353239992172568
def p14757395258967641292_w42 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w41 64) 11673330234144325664
def p14757395258967641292_w43 : ℕ := Nat.lor (Nat.shiftLeft 394 64) 2749701961769126457
def p14757395258967641292_w44 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w43 64) 15521477571551831592
def p14757395258967641292_w45 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w44 64) 10998807847077795608
def p14757395258967641292_w46 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w45 64) 11789709648063825968
def p14757395258967641292_w47 : ℕ := Nat.lor (Nat.shiftLeft 2047 64) 18446744073709027328
def p14757395258967641292_w48 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w47 64) 134217727
def p14757395258967641292_w49 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w48 64) 18446744073709551488
def p14757395258967641292_w50 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w49 64) 30630
def p14757395258967641292_w51 : ℕ := Nat.lor (Nat.shiftLeft 1926 64) 2168615582369809950
def p14757395258967641292_w52 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w51 64) 1763266875384798744
def p14757395258967641292_w53 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w52 64) 8674462329479239800
def p14757395258967641292_w54 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w53 64) 7053067501539189892
def p14757395258967641292_w55 : ℕ := Nat.lor (Nat.shiftLeft 121 64) 16278128491339710464
def p14757395258967641292_w56 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w55 64) 7987687
def p14757395258967641292_w57 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w56 64) 9772281744230311808
def p14757395258967641292_w58 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w57 64) 4898
def p14757395258967641292_w59 : ℕ := Nat.lor (Nat.shiftLeft 121 64) 16278128491340203550
def p14757395258967641292_w60 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w59 64) 1763266875266556391
def p14757395258967641292_w61 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w60 64) 9772281744230311928
def p14757395258967641292_w62 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w61 64) 7053067501539169058
def p14757395258967641292_w63 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w16 64) 18446744073575333888
def p14757395258967641292_w64 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w63 64) 0
def p14757395258967641292_w65 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w64 64) 19008
def p14757395258967641292_w66 : ℕ := Nat.lor (Nat.shiftLeft 2040 64) 2296976006248396831
def p14757395258967641292_w67 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w66 64) 16176791314593488864
def p14757395258967641292_w68 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w67 64) 9187904024993587327
def p14757395258967641292_w69 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w68 64) 9366933037245300240
def p14757395258967641292_w70 : ℕ := Nat.lor (Nat.shiftLeft 7 64) 16149768067461154784
def p14757395258967641292_w71 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w70 64) 2269952759115546624
def p14757395258967641292_w72 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w71 64) 0
def p14757395258967641292_w73 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w72 64) 64
def p14757395258967641292_w74 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w70 64) 2269952759249248224
def p14757395258967641292_w75 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w74 64) 9187904024993587327
def p14757395258967641292_w76 : ℕ := Nat.lor (Nat.shiftLeft p14757395258967641292_w75 64) 9366933037245281360
def p14757395258967641292_I : List W := [⟨9838263505978427528, p14757395258967641292_w3, p14757395258967641292_w7, p14757395258967641292_w11, p14757395258967641292_w15, 0, 0, 0⟩, ⟨13889313184910721216, p14757395258967641292_w19, p14757395258967641292_w23, p14757395258967641292_w27, p14757395258967641292_w30, 4466782765056, 0, 4466782765056⟩, ⟨14699973487531969536, p14757395258967641292_w34, p14757395258967641292_w38, p14757395258967641292_w42, p14757395258967641292_w46, 4399120515072, 281474976710720, 285874097225792⟩, ⟨14757170082422194176, p14757395258967641292_w50, p14757395258967641292_w54, p14757395258967641292_w58, p14757395258967641292_w62, 0, 0, 0⟩, ⟨14757395255531667456, p14757395258967641292_w65, p14757395258967641292_w69, p14757395258967641292_w73, p14757395258967641292_w76, 281544769929217, 4096, 281544769933313⟩]
def p14757395258967641292_root : List St := (p14757395258967641292_I.sublists.filter (okRoot p14757395258967641292_M p14757395258967641292_g p14757395258967641292_b 9)).map (fun l => ⟨0, Nat.sub p14757395258967641292_b (sumC l), l⟩)
abbrev p14757395258967641292_f (k : ℕ) (s : St) : Bool := !noptF 14757395258967641292 13889172481849442504 868222777118198788 p14757395258967641292_M p14757395258967641292_g k s.ls s.pz s.ws
def p14757395258967641292_cert_k0 : List St := (p14757395258967641292_root).flatMap (kidsL 14757395258967641292 p14757395258967641292_M p14757395258967641292_g 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p14757395258967641292_cert_s0_p0 : ((p14757395258967641292_cert_k0).take 17).all (p14757395258967641292_f 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p14757395258967641292_cert_s0_p17 : ((p14757395258967641292_cert_k0).drop 17).all (p14757395258967641292_f 8) = true := by decide +kernel
lemma p14757395258967641292_cert_s0 : (p14757395258967641292_cert_k0).all (p14757395258967641292_f 8) = true :=
  all_first p14757395258967641292_cert_k0 (p14757395258967641292_f 8) 17 p14757395258967641292_cert_s0_p0 (p14757395258967641292_cert_s0_p17)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p14757395258967641292_cert_p0 : (p14757395258967641292_root).all (p14757395258967641292_f 9) = true :=
  expand_refute 14757395258967641292 13889172481849442504 868222777118198788 p14757395258967641292_M p14757395258967641292_g 6 (p14757395258967641292_root) (by decide +kernel) p14757395258967641292_cert_s0
lemma p14757395258967641292_cert : (p14757395258967641292_root).all (p14757395258967641292_f 9) = true :=
  p14757395258967641292_cert_p0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node14757395258967641292 : SubRefute 14757395258967641292 9 :=
  prove_submat (M := 14757395258967641292) (target := 13889172481849442504) (ngoal := 868222777118198788) (m60 := p14757395258967641292_M) (guard := p14757395258967641292_g) (binit := p14757395258967641292_b) (K := 9) (lanes := p14757395258967641292_L) (inpw := p14757395258967641292_I) (by decide +kernel) (ball_cons node3435973836 (ball_cons node14699973487531969536 (ball_cons node14757395255531667456 (ball_cons node57421771435671756 (ball_cons node868082074056920076 (ball_cons node13369548 (ball_cons node202116108 (ball_cons node3377751260921868 (ball_cons node3422604288 ball_nil))))))))) p14757395258967641292_cert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node4294967295 : SubRefute 4294967295 8 :=
  prove_node (M := 4294967295) (target := 3587526906) (ngoal := 707440389) (m60 := (2 ^ 252 - 1)) (guard := packedGuard 2) (binit := packedBInit 8 [(3435973836, 8), (16711935, 7)]) (K := 8) (lanes := [(3435973836, 8), (16711935, 7)]) (ball_cons node3435973836 (ball_cons node16711935 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node12297829379609722880 : SubRefute 12297829379609722880 5 :=
  prove_node (M := 12297829379609722880) (target := 11718929910515892224) (ngoal := 578899469093830656) (m60 := (2 ^ 60 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node3689348813882916864 : SubRefute 3689348813882916864 4 :=
  prove_node (M := 3689348813882916864) (target := 3689310326680977408) (ngoal := 38487201939456) (m60 := (2 ^ 48 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node723401728212336640 : SubRefute 723401728212336640 4 :=
  prove_node (M := 723401728212336640) (target := 144678180978950144) (ngoal := 578723547233386496) (m60 := (2 ^ 16 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node4222189075169280 : SubRefute 4222189075169280 3 :=
  prove_node (M := 4222189075169280) (target := 844467879804928) (ngoal := 3377721195364352) (m60 := (2 ^ 16 - 1)) (guard := packedGuard 0) (binit := packedBInit 3 []) (K := 3) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node56294136348672 : SubRefute 56294136348672 3 :=
  prove_node (M := 56294136348672) (target := 17806934409216) (ngoal := 38487201939456) (m60 := (2 ^ 16 - 1)) (guard := packedGuard 0) (binit := packedBInit 3 []) (K := 3) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node18446744069414584320 : SubRefute 18446744069414584320 8 :=
  prove_node (M := 18446744069414584320) (target := 17578482805229223936) (ngoal := 868261264185360384) (m60 := (2 ^ 240 - 1)) (guard := packedGuard 9) (binit := packedBInit 8 [(14757395255531667456, 6), (1085102592318504960, 6), (12297829379609722880, 6), (18374966855136706560, 6), (71777214277877760, 5), (3689348813882916864, 5), (723401728212336640, 5), (4222189075169280, 4), (56294136348672, 4)]) (K := 8) (lanes := [(14757395255531667456, 6), (1085102592318504960, 6), (12297829379609722880, 6), (18374966855136706560, 6), (71777214277877760, 5), (3689348813882916864, 5), (723401728212336640, 5), (4222189075169280, 4), (56294136348672, 4)]) (ball_cons node14757395255531667456 (ball_cons node1085102592318504960 (ball_cons node12297829379609722880 (ball_cons node18374966855136706560 (ball_cons node71777214277877760 (ball_cons node3689348813882916864 (ball_cons node723401728212336640 (ball_cons node4222189075169280 (ball_cons node56294136348672 ball_nil))))))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node3689348814741910323 : SubRefute 3689348814741910323 7 :=
  prove_node (M := 3689348814741910323) (target := 3689310326967308338) (ngoal := 38487774601985) (m60 := (2 ^ 240 - 1)) (guard := packedGuard 0) (binit := packedBInit 7 []) (K := 7) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node12297829382473034410 : SubRefute 12297829382473034410 7 :=
  prove_node (M := 12297829382473034410) (target := 11718929912671764650) (ngoal := 578899469801269760) (m60 := (2 ^ 256 - 1)) (guard := packedGuard 0) (binit := packedBInit 7 []) (K := 7) (lanes := []) ball_nil (by decide +kernel)

def p18446744073709551615_L : List (ℕ × ℕ) := [(71777214294589695, 11), (18374966859414961920, 10), (1085102592571150095, 10), (14757395258967641292, 10), (4294967295, 9), (18446744069414584320, 9), (4222189076152335, 8), (3435973836, 8), (3689348814741910323, 8), (12297829382473034410, 8)]
def p18446744073709551615_M : ℕ := 2 ^ 202 - 1
def p18446744073709551615_g : ℕ := 585610922974906400
def p18446744073709551615_b : ℕ := 658812287255718049
def p18446744073709551615_w0 : ℕ := Nat.lor (Nat.shiftLeft 910 64) 8942167540509507576
def p18446744073709551615_w1 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w0 64) 33776999054966121
def p18446744073709551615_w2 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w1 64) 14388636750159461639
def p18446744073709551615_w3 : ℕ := Nat.lor (Nat.shiftLeft 398 64) 6654347968496593405
def p18446744073709551615_w4 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w3 64) 12932888043324040537
def p18446744073709551615_w5 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w4 64) 14983165843749403055
def p18446744073709551615_w6 : ℕ := Nat.lor (Nat.shiftLeft 512 64) 2305843009281332736
def p18446744073709551615_w7 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w6 64) 399392
def p18446744073709551615_w8 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w7 64) 17594333529088
def p18446744073709551615_w9 : ℕ := Nat.lor (Nat.shiftLeft 512 64) 2323866446549751301
def p18446744073709551615_w10 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w9 64) 12899111044269873200
def p18446744073709551615_w11 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w10 64) 594564282256999592
def p18446744073709551615_w12 : ℕ := Nat.lor (Nat.shiftLeft 496 64) 8725995395805694
def p18446744073709551615_w13 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w12 64) 17906099330448490672
def p18446744073709551615_w14 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w13 64) 4528466317309385894
def p18446744073709551615_w15 : ℕ := Nat.lor (Nat.shiftLeft 497 64) 7142573963959530922
def p18446744073709551615_w16 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w15 64) 17901032789466027262
def p18446744073709551615_w17 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w16 64) 4356977687765192630
def p18446744073709551615_w18 : ℕ := Nat.lor (Nat.shiftLeft 77311508564 64) 5066549580791808
def p18446744073709551615_w19 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w18 64) 182466153652686848
def p18446744073709551615_w20 : ℕ := Nat.lor (Nat.shiftLeft 1 64) 7133848123186742356
def p18446744073709551615_w21 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w20 64) 5066558179120206
def p18446744073709551615_w22 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w21 64) 193443677761180432
def p18446744073709551615_w23 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 9232370714894336511
def p18446744073709551615_w24 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w23 64) 35958978026406161
def p18446744073709551615_w25 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w24 64) 16611677803959646274
def p18446744073709551615_w26 : ℕ := Nat.lor (Nat.shiftLeft 140 64) 578827109801410765
def p18446744073709551615_w27 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w26 64) 5277824089932049
def p18446744073709551615_w28 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w27 64) 14305825984694220802
def p18446744073709551615_w29 : ℕ := Nat.lor (Nat.shiftLeft 371 64) 9230004357396365618
def p18446744073709551615_w30 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w29 64) 30681153937604608
def p18446744073709551615_w31 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w30 64) 2305851819265425472
def p18446744073709551615_w32 : ℕ := Nat.lor (Nat.shiftLeft 371 64) 9806465109699805490
def p18446744073709551615_w33 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w32 64) 30681153938735104
def p18446744073709551615_w34 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w33 64) 2305851819265425472
def p18446744073709551615_w35 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18437737148795847167
def p18446744073709551615_w36 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w35 64) 18410715824298919126
def p18446744073709551615_w37 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w36 64) 18351723726230589984
def p18446744073709551615_w38 : ℕ := Nat.lor (Nat.shiftLeft 479 64) 18369128173155936767
def p18446744073709551615_w39 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w38 64) 18419885717621335551
def p18446744073709551615_w40 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w39 64) 18441232734466980779
def p18446744073709551615_w41 : ℕ := Nat.lor (Nat.shiftLeft 32 64) 72057594037927936
def p18446744073709551615_w42 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w41 64) 34359738368
def p18446744073709551615_w43 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w42 64) 562984313159680
def p18446744073709551615_w44 : ℕ := Nat.lor (Nat.shiftLeft 32 64) 75506212435945472
def p18446744073709551615_w45 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w44 64) 9169962041893161
def p18446744073709551615_w46 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w45 64) 90634976862710155
def p18446744073709551615_w47 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18446743798831645183
def p18446744073709551615_w48 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w47 64) 18446743523953739486
def p18446744073709551615_w49 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w48 64) 16068684520158417848
def p18446744073709551615_w50 : ℕ := Nat.lor (Nat.shiftLeft 359 64) 8022809793213268341
def p18446744073709551615_w51 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w50 64) 16320755896355489006
def p18446744073709551615_w52 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w51 64) 11168853028392293308
def p18446744073709551615_w53 : ℕ := Nat.lor (Nat.shiftLeft 152 64) 10423934005903622282
def p18446744073709551615_w54 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w53 64) 2125987645921165840
def p18446744073709551615_w55 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w54 64) 4899990371196469248
def p18446744073709551615_w56 : ℕ := Nat.lor (Nat.shiftLeft 152 64) 10423934006188867722
def p18446744073709551615_w57 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w56 64) 2125987664244081200
def p18446744073709551615_w58 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w57 64) 4900149250626813956
def p18446744073709551615_w59 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18446744073709551104
def p18446744073709551615_w60 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w59 64) 1662
def p18446744073709551615_w61 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w60 64) 16440178723921177361
def p18446744073709551615_w62 : ℕ := Nat.lor (Nat.shiftLeft 505 64) 17554967571487260544
def p18446744073709551615_w63 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w62 64) 14142464189251191550
def p18446744073709551615_w64 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w63 64) 8373629138926152465
def p18446744073709551615_w65 : ℕ := Nat.lor (Nat.shiftLeft 6 64) 891776502222290944
def p18446744073709551615_w66 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w65 64) 1024
def p18446744073709551615_w67 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w66 64) 9223974706955157504
def p18446744073709551615_w68 : ℕ := Nat.lor (Nat.shiftLeft 6 64) 891776502222291328
def p18446744073709551615_w69 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w68 64) 14142464189251191936
def p18446744073709551615_w70 : ℕ := Nat.lor (Nat.shiftLeft p18446744073709551615_w69 64) 10381399828915290112
def p18446744073709551615_I : List W := [⟨12297829382473034410, p18446744073709551615_w2, p18446744073709551615_w5, p18446744073709551615_w8, p18446744073709551615_w11, 0, 18014398509481984, 18014398509481984⟩, ⟨14757395258967641292, p18446744073709551615_w14, p18446744073709551615_w17, p18446744073709551615_w19, p18446744073709551615_w22, 281474976710656, 4398046773248, 285873023483904⟩, ⟨17361641481138401520, p18446744073709551615_w25, p18446744073709551615_w28, p18446744073709551615_w31, p18446744073709551615_w34, 68719480832, 0, 68719480832⟩, ⟨18374966859414961920, p18446744073709551615_w37, p18446744073709551615_w40, p18446744073709551615_w43, p18446744073709551615_w46, 68719476737, 64, 68719476801⟩, ⟨18446462603027742720, p18446744073709551615_w49, p18446744073709551615_w52, p18446744073709551615_w55, p18446744073709551615_w58, 0, 0, 0⟩, ⟨18446744069414584320, p18446744073709551615_w61, p18446744073709551615_w64, p18446744073709551615_w67, p18446744073709551615_w70, 4398063288320, 1073741824, 4399137030144⟩]
def p18446744073709551615_root : List St := (p18446744073709551615_I.sublists.filter (okRoot p18446744073709551615_M p18446744073709551615_g p18446744073709551615_b 12)).map (fun l => ⟨0, Nat.sub p18446744073709551615_b (sumC l), l⟩)
abbrev p18446744073709551615_f (k : ℕ) (s : St) : Bool := !noptF 18446744073709551615 17578482808816750842 868261264892800773 p18446744073709551615_M p18446744073709551615_g k s.ls s.pz s.ws
theorem frontAll {x y : List St} {f : St → Bool} (h : x = y) (ha : y.all f = true) : x.all f = true := h.symm ▸ ha
def frontNat0 : ℕ := Nat.lor (Nat.shiftLeft 384 64) 6755399944434168
def frontNat1 : ℕ := Nat.lor (Nat.shiftLeft frontNat0 64) 33776998819954720
def frontNat2 : ℕ := Nat.lor (Nat.shiftLeft frontNat1 64) 470643767272020998
def frontNat3 : ℕ := Nat.lor (Nat.shiftLeft 384 64) 4618586725638267304
def frontNat4 : ℕ := Nat.lor (Nat.shiftLeft frontNat3 64) 12711436484175463512
def frontNat5 : ℕ := Nat.lor (Nat.shiftLeft frontNat4 64) 893401658975848870
def frontNat6 : ℕ := Nat.lor (Nat.shiftLeft 67113040 64) 4503599627763744
def frontNat7 : ℕ := Nat.lor (Nat.shiftLeft frontNat6 64) 182413377094554624
def frontNat8 : ℕ := Nat.lor (Nat.shiftLeft 4611831325828059216 64) 12686666684611036280
def frontNat9 : ℕ := Nat.lor (Nat.shiftLeft frontNat8 64) 787584645892937120
def frontW0 : W := ⟨9838263505978427528, frontNat2, frontNat5, frontNat7, frontNat9, 281474976710656, 0, 281474976710656⟩
def frontNat10 : ℕ := Nat.lor (Nat.shiftLeft 910 64) 8942167540509507576
def frontNat11 : ℕ := Nat.lor (Nat.shiftLeft frontNat10 64) 33776999054966121
def frontNat12 : ℕ := Nat.lor (Nat.shiftLeft frontNat11 64) 14388636750159461639
def frontNat13 : ℕ := Nat.lor (Nat.shiftLeft 398 64) 6654347968496593405
def frontNat14 : ℕ := Nat.lor (Nat.shiftLeft frontNat13 64) 12932888043324040537
def frontNat15 : ℕ := Nat.lor (Nat.shiftLeft frontNat14 64) 14983165843749403055
def frontNat16 : ℕ := Nat.lor (Nat.shiftLeft 512 64) 2305843009281332736
def frontNat17 : ℕ := Nat.lor (Nat.shiftLeft frontNat16 64) 399392
def frontNat18 : ℕ := Nat.lor (Nat.shiftLeft frontNat17 64) 17594333529088
def frontNat19 : ℕ := Nat.lor (Nat.shiftLeft 512 64) 2323866446549751301
def frontNat20 : ℕ := Nat.lor (Nat.shiftLeft frontNat19 64) 12899111044269873200
def frontNat21 : ℕ := Nat.lor (Nat.shiftLeft frontNat20 64) 594564282256999592
def frontW1 : W := ⟨12297829382473034410, frontNat12, frontNat15, frontNat18, frontNat21, 0, 18014398509481984, 18014398509481984⟩
def frontNat22 : ℕ := Nat.lor (Nat.shiftLeft 496 64) 8725995395805694
def frontNat23 : ℕ := Nat.lor (Nat.shiftLeft frontNat22 64) 17906099330448490672
def frontNat24 : ℕ := Nat.lor (Nat.shiftLeft frontNat23 64) 4528466317309385894
def frontNat25 : ℕ := Nat.lor (Nat.shiftLeft 497 64) 7142573963959530922
def frontNat26 : ℕ := Nat.lor (Nat.shiftLeft frontNat25 64) 17901032789466027262
def frontNat27 : ℕ := Nat.lor (Nat.shiftLeft frontNat26 64) 4356977687765192630
def frontNat28 : ℕ := Nat.lor (Nat.shiftLeft 77311508564 64) 5066549580791808
def frontNat29 : ℕ := Nat.lor (Nat.shiftLeft frontNat28 64) 182466153652686848
def frontNat30 : ℕ := Nat.lor (Nat.shiftLeft 1 64) 7133848123186742356
def frontNat31 : ℕ := Nat.lor (Nat.shiftLeft frontNat30 64) 5066558179120206
def frontNat32 : ℕ := Nat.lor (Nat.shiftLeft frontNat31 64) 193443677761180432
def frontW2 : W := ⟨14757395258967641292, frontNat24, frontNat27, frontNat29, frontNat32, 281474976710656, 4398046773248, 285873023483904⟩
def frontNat33 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 9232370714894336511
def frontNat34 : ℕ := Nat.lor (Nat.shiftLeft frontNat33 64) 35958978026406161
def frontNat35 : ℕ := Nat.lor (Nat.shiftLeft frontNat34 64) 16611677803959646274
def frontNat36 : ℕ := Nat.lor (Nat.shiftLeft 140 64) 578827109801410765
def frontNat37 : ℕ := Nat.lor (Nat.shiftLeft frontNat36 64) 5277824089932049
def frontNat38 : ℕ := Nat.lor (Nat.shiftLeft frontNat37 64) 14305825984694220802
def frontNat39 : ℕ := Nat.lor (Nat.shiftLeft 371 64) 9230004357396365618
def frontNat40 : ℕ := Nat.lor (Nat.shiftLeft frontNat39 64) 30681153937604608
def frontNat41 : ℕ := Nat.lor (Nat.shiftLeft frontNat40 64) 2305851819265425472
def frontNat42 : ℕ := Nat.lor (Nat.shiftLeft 371 64) 9806465109699805490
def frontNat43 : ℕ := Nat.lor (Nat.shiftLeft frontNat42 64) 30681153938735104
def frontNat44 : ℕ := Nat.lor (Nat.shiftLeft frontNat43 64) 2305851819265425472
def frontW3 : W := ⟨17361641481138401520, frontNat35, frontNat38, frontNat41, frontNat44, 68719480832, 0, 68719480832⟩
def frontNat45 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18437737148795847167
def frontNat46 : ℕ := Nat.lor (Nat.shiftLeft frontNat45 64) 18410715824298919126
def frontNat47 : ℕ := Nat.lor (Nat.shiftLeft frontNat46 64) 18351723726230589984
def frontNat48 : ℕ := Nat.lor (Nat.shiftLeft 479 64) 18369128173155936767
def frontNat49 : ℕ := Nat.lor (Nat.shiftLeft frontNat48 64) 18419885717621335551
def frontNat50 : ℕ := Nat.lor (Nat.shiftLeft frontNat49 64) 18441232734466980779
def frontNat51 : ℕ := Nat.lor (Nat.shiftLeft 32 64) 72057594037927936
def frontNat52 : ℕ := Nat.lor (Nat.shiftLeft frontNat51 64) 34359738368
def frontNat53 : ℕ := Nat.lor (Nat.shiftLeft frontNat52 64) 562984313159680
def frontNat54 : ℕ := Nat.lor (Nat.shiftLeft 32 64) 75506212435945472
def frontNat55 : ℕ := Nat.lor (Nat.shiftLeft frontNat54 64) 9169962041893161
def frontNat56 : ℕ := Nat.lor (Nat.shiftLeft frontNat55 64) 90634976862710155
def frontW4 : W := ⟨18374966859414961920, frontNat47, frontNat50, frontNat53, frontNat56, 68719476737, 64, 68719476801⟩
def frontNat57 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18446743798831645183
def frontNat58 : ℕ := Nat.lor (Nat.shiftLeft frontNat57 64) 18446743523953739486
def frontNat59 : ℕ := Nat.lor (Nat.shiftLeft frontNat58 64) 16068684520158417848
def frontNat60 : ℕ := Nat.lor (Nat.shiftLeft 359 64) 8022809793213268341
def frontNat61 : ℕ := Nat.lor (Nat.shiftLeft frontNat60 64) 16320755896355489006
def frontNat62 : ℕ := Nat.lor (Nat.shiftLeft frontNat61 64) 11168853028392293308
def frontNat63 : ℕ := Nat.lor (Nat.shiftLeft 152 64) 10423934005903622282
def frontNat64 : ℕ := Nat.lor (Nat.shiftLeft frontNat63 64) 2125987645921165840
def frontNat65 : ℕ := Nat.lor (Nat.shiftLeft frontNat64 64) 4899990371196469248
def frontNat66 : ℕ := Nat.lor (Nat.shiftLeft 152 64) 10423934006188867722
def frontNat67 : ℕ := Nat.lor (Nat.shiftLeft frontNat66 64) 2125987664244081200
def frontNat68 : ℕ := Nat.lor (Nat.shiftLeft frontNat67 64) 4900149250626813956
def frontW5 : W := ⟨18446462603027742720, frontNat59, frontNat62, frontNat65, frontNat68, 0, 0, 0⟩
def frontNat69 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18446744073709551104
def frontNat70 : ℕ := Nat.lor (Nat.shiftLeft frontNat69 64) 1662
def frontNat71 : ℕ := Nat.lor (Nat.shiftLeft frontNat70 64) 16440178723921177361
def frontNat72 : ℕ := Nat.lor (Nat.shiftLeft 505 64) 17554967571487260544
def frontNat73 : ℕ := Nat.lor (Nat.shiftLeft frontNat72 64) 14142464189251191550
def frontNat74 : ℕ := Nat.lor (Nat.shiftLeft frontNat73 64) 8373629138926152465
def frontNat75 : ℕ := Nat.lor (Nat.shiftLeft 6 64) 891776502222290944
def frontNat76 : ℕ := Nat.lor (Nat.shiftLeft frontNat75 64) 1024
def frontNat77 : ℕ := Nat.lor (Nat.shiftLeft frontNat76 64) 9223974706955157504
def frontNat78 : ℕ := Nat.lor (Nat.shiftLeft 6 64) 891776502222291328
def frontNat79 : ℕ := Nat.lor (Nat.shiftLeft frontNat78 64) 14142464189251191936
def frontNat80 : ℕ := Nat.lor (Nat.shiftLeft frontNat79 64) 10381399828915290112
def frontW6 : W := ⟨18446744069414584320, frontNat71, frontNat74, frontNat77, frontNat80, 4398063288320, 1073741824, 4399137030144⟩
def frontNat81 : ℕ := Nat.lor (Nat.shiftLeft 1023 64) 18167518972667232255
def frontNat82 : ℕ := Nat.lor (Nat.shiftLeft frontNat81 64) 35958978030599545
def frontNat83 : ℕ := Nat.lor (Nat.shiftLeft frontNat82 64) 16694488624185736519
def frontNat84 : ℕ := Nat.lor (Nat.shiftLeft 625 64) 11531185402680120834
def frontNat85 : ℕ := Nat.lor (Nat.shiftLeft frontNat84 64) 1407755286353952
def frontNat86 : ℕ := Nat.lor (Nat.shiftLeft frontNat85 64) 2305869399640310848
def frontNat87 : ℕ := Nat.lor (Nat.shiftLeft 625 64) 11549199801189602818
def frontNat88 : ℕ := Nat.lor (Nat.shiftLeft frontNat87 64) 12899744575866148896
def frontNat89 : ℕ := Nat.lor (Nat.shiftLeft frontNat88 64) 2900416018844288232
def frontW7 : W := ⟨18085043209519168250, frontNat83, frontNat15, frontNat86, frontNat89, 0, 18014398509481984, 18014398509481984⟩
def frontNat90 : ℕ := Nat.lor (Nat.shiftLeft 398 64) 8942167540004553208
def frontNat91 : ℕ := Nat.lor (Nat.shiftLeft frontNat90 64) 33776997205279816
def frontNat92 : ℕ := Nat.lor (Nat.shiftLeft frontNat91 64) 14316420274541564160
def frontNat93 : ℕ := Nat.lor (Nat.shiftLeft 262 64) 5499104052497121653
def frontNat94 : ℕ := Nat.lor (Nat.shiftLeft frontNat93 64) 11707908793649169480
def frontNat95 : ℕ := Nat.lor (Nat.shiftLeft frontNat94 64) 10011120043176382892
def frontNat96 : ℕ := Nat.lor (Nat.shiftLeft 136 64) 3461086682378403976
def frontNat97 : ℕ := Nat.lor (Nat.shiftLeft frontNat96 64) 0
def frontNat98 : ℕ := Nat.lor (Nat.shiftLeft frontNat97 64) 4899916669557669888
def frontNat99 : ℕ := Nat.lor (Nat.shiftLeft 136 64) 3479109877249376397
def frontNat100 : ℕ := Nat.lor (Nat.shiftLeft frontNat99 64) 11674131796443889664
def frontNat101 : ℕ := Nat.lor (Nat.shiftLeft frontNat100 64) 5494533107750158508
def frontW8 : W := ⟨12297641735351828480, frontNat92, frontNat95, frontNat98, frontNat101, 0, 0, 0⟩
def frontNat102 : ℕ := Nat.lor (Nat.shiftLeft 1023 64) 18446743799336599551
def frontNat103 : ℕ := Nat.lor (Nat.shiftLeft frontNat102 64) 18446743525803425791
def frontNat104 : ℕ := Nat.lor (Nat.shiftLeft frontNat103 64) 16140900995776315327
def frontNat105 : ℕ := Nat.lor (Nat.shiftLeft 495 64) 9178053709212740093
def frontNat106 : ℕ := Nat.lor (Nat.shiftLeft frontNat105 64) 17545735146030360063
def frontNat107 : ℕ := Nat.lor (Nat.shiftLeft frontNat106 64) 16140898828965313471
def frontNat108 : ℕ := Nat.lor (Nat.shiftLeft 528 64) 9268690332806551042
def frontNat109 : ℕ := Nat.lor (Nat.shiftLeft frontNat108 64) 901008547276790272
def frontNat110 : ℕ := Nat.lor (Nat.shiftLeft frontNat109 64) 2235530478592
def frontNat111 : ℕ := Nat.lor (Nat.shiftLeft 528 64) 9268690575489242626
def frontNat112 : ℕ := Nat.lor (Nat.shiftLeft frontNat111 64) 901008714780514816
def frontNat113 : ℕ := Nat.lor (Nat.shiftLeft frontNat112 64) 2304249955328
def frontW9 : W := ⟨18446650250148948650, frontNat104, frontNat107, frontNat110, frontNat113, 0, 18014398509481984, 18014398509481984⟩
def frontNat114 : ℕ := Nat.lor (Nat.shiftLeft 398 64) 8942167540509507072
def frontNat115 : ℕ := Nat.lor (Nat.shiftLeft frontNat114 64) 1128
def frontNat116 : ℕ := Nat.lor (Nat.shiftLeft frontNat115 64) 14134042076383324417
def frontNat117 : ℕ := Nat.lor (Nat.shiftLeft 392 64) 5771578669824010624
def frontNat118 : ℕ := Nat.lor (Nat.shiftLeft frontNat117 64) 9241386435498475608
def frontNat119 : ℕ := Nat.lor (Nat.shiftLeft frontNat118 64) 4910050945473227009
def frontNat120 : ℕ := Nat.lor (Nat.shiftLeft 6 64) 3170589113351411200
def frontNat121 : ℕ := Nat.lor (Nat.shiftLeft frontNat120 64) 1056
def frontNat122 : ℕ := Nat.lor (Nat.shiftLeft frontNat121 64) 9223992299141201920
def frontNat123 : ℕ := Nat.lor (Nat.shiftLeft 6 64) 3170589356017325952
def frontNat124 : ℕ := Nat.lor (Nat.shiftLeft frontNat123 64) 9241386435498476592
def frontNat125 : ℕ := Nat.lor (Nat.shiftLeft frontNat124 64) 9223993467372306432
def frontW10 : W := ⟨12297829379609722880, frontNat116, frontNat119, frontNat122, frontNat125, 4398063288320, 0, 4398063288320⟩
def frontNat126 : ℕ := Nat.lor (Nat.shiftLeft 1023 64) 18446744073709551608
def frontNat127 : ℕ := Nat.lor (Nat.shiftLeft frontNat126 64) 33776999054966655
def frontNat128 : ℕ := Nat.lor (Nat.shiftLeft frontNat127 64) 16694773397697314583
def frontNat129 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18437736870159843325
def frontNat130 : ℕ := Nat.lor (Nat.shiftLeft frontNat129 64) 17833965797076756479
def frontNat131 : ℕ := Nat.lor (Nat.shiftLeft frontNat130 64) 18446744037202328511
def frontNat132 : ℕ := Nat.lor (Nat.shiftLeft 512 64) 9007203549708288
def frontNat133 : ℕ := Nat.lor (Nat.shiftLeft frontNat132 64) 399360
def frontNat134 : ℕ := Nat.lor (Nat.shiftLeft frontNat133 64) 2147484672
def frontNat135 : ℕ := Nat.lor (Nat.shiftLeft 512 64) 9007203549708293
def frontNat136 : ℕ := Nat.lor (Nat.shiftLeft frontNat135 64) 17800188798022588544
def frontNat137 : ℕ := Nat.lor (Nat.shiftLeft frontNat136 64) 1751970643799983272
def frontW11 : W := ⟨18446744072277895850, frontNat128, frontNat131, frontNat134, frontNat137, 0, 18014399583223808, 18014399583223808⟩
def frontNat138 : ℕ := Nat.lor (Nat.shiftLeft 496 64) 8725724278030846
def frontNat139 : ℕ := Nat.lor (Nat.shiftLeft frontNat138 64) 17906098813169303696
def frontNat140 : ℕ := Nat.lor (Nat.shiftLeft frontNat139 64) 2222605647190167712
def frontNat141 : ℕ := Nat.lor (Nat.shiftLeft 353 64) 7140040494574240032
def frontNat142 : ℕ := Nat.lor (Nat.shiftLeft frontNat141 64) 16171361935707604206
def frontNat143 : ℕ := Nat.lor (Nat.shiftLeft frontNat142 64) 1762904199253459892
def frontNat144 : ℕ := Nat.lor (Nat.shiftLeft 144 64) 2533274790396126
def frontNat145 : ℕ := Nat.lor (Nat.shiftLeft frontNat144 64) 1734736878537539600
def frontNat146 : ℕ := Nat.lor (Nat.shiftLeft frontNat145 64) 470696564231245824
def frontNat147 : ℕ := Nat.lor (Nat.shiftLeft 145 64) 7136381319877001438
def frontNat148 : ℕ := Nat.lor (Nat.shiftLeft frontNat147 64) 1734736879613379710
def frontNat149 : ℕ := Nat.lor (Nat.shiftLeft frontNat148 64) 481691680525783828
def frontW12 : W := ⟨14757170082422194176, frontNat140, frontNat143, frontNat146, frontNat149, 281474976710656, 0, 281474976710656⟩
def frontNat150 : ℕ := Nat.lor (Nat.shiftLeft 496 64) 8725995395805184
def frontNat151 : ℕ := Nat.lor (Nat.shiftLeft frontNat150 64) 48
def frontNat152 : ℕ := Nat.lor (Nat.shiftLeft frontNat151 64) 2594099850953885696
def frontNat153 : ℕ := Nat.lor (Nat.shiftLeft 497 64) 7142573959631009152
def frontNat154 : ℕ := Nat.lor (Nat.shiftLeft frontNat153 64) 13854233812948484350
def frontNat155 : ℕ := Nat.lor (Nat.shiftLeft frontNat154 64) 3761939547052313360
def frontNat156 : ℕ := Nat.lor (Nat.shiftLeft 81640030208 64) 0
def frontNat157 : ℕ := Nat.lor (Nat.shiftLeft frontNat156 64) 0
def frontNat158 : ℕ := Nat.lor (Nat.shiftLeft 1 64) 7133848127515264384
def frontNat159 : ℕ := Nat.lor (Nat.shiftLeft frontNat158 64) 13854233812948484302
def frontNat160 : ℕ := Nat.lor (Nat.shiftLeft frontNat159 64) 1167839696098427664
def frontW13 : W := ⟨14757395255531667456, frontNat152, frontNat155, frontNat157, frontNat160, 285873039998976, 0, 285873039998976⟩
def frontNat161 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18446744073709486591
def frontNat162 : ℕ := Nat.lor (Nat.shiftLeft frontNat161 64) 18446744073705359327
def frontNat163 : ℕ := Nat.lor (Nat.shiftLeft frontNat162 64) 18374668885335833594
def frontNat164 : ℕ := Nat.lor (Nat.shiftLeft 495 64) 8025132170246144509
def frontNat165 : ℕ := Nat.lor (Nat.shiftLeft frontNat164 64) 16320756047385052671
def frontNat166 : ℕ := Nat.lor (Nat.shiftLeft frontNat165 64) 16068769766635895742
def frontNat167 : ℕ := Nat.lor (Nat.shiftLeft 16 64) 10421611903463391234
def frontNat168 : ℕ := Nat.lor (Nat.shiftLeft frontNat167 64) 2125988026323567104
def frontNat169 : ℕ := Nat.lor (Nat.shiftLeft frontNat168 64) 2305916710886113344
def frontNat170 : ℕ := Nat.lor (Nat.shiftLeft 16 64) 10421611903463440386
def frontNat171 : ℕ := Nat.lor (Nat.shiftLeft frontNat170 64) 2125988026326827552
def frontNat172 : ℕ := Nat.lor (Nat.shiftLeft frontNat171 64) 2305934303072288836
def frontW14 : W := ⟨18446727516610621680, frontNat163, frontNat166, frontNat169, frontNat172, 0, 0, 0⟩
def frontNat173 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18446744073709551615
def frontNat174 : ℕ := Nat.lor (Nat.shiftLeft frontNat173 64) 35958978026407807
def frontNat175 : ℕ := Nat.lor (Nat.shiftLeft frontNat174 64) 16622715801509690195
def frontNat176 : ℕ := Nat.lor (Nat.shiftLeft 509 64) 18131472304289349581
def frontNat177 : ℕ := Nat.lor (Nat.shiftLeft frontNat176 64) 14147742013206905855
def frontNat178 : ℕ := Nat.lor (Nat.shiftLeft frontNat177 64) 17779538385443879699
def frontNat179 : ℕ := Nat.lor (Nat.shiftLeft 2 64) 315271769420202034
def frontNat180 : ℕ := Nat.lor (Nat.shiftLeft frontNat179 64) 11540580626596864
def frontNat181 : ℕ := Nat.lor (Nat.shiftLeft frontNat180 64) 602538025943104
def frontNat182 : ℕ := Nat.lor (Nat.shiftLeft frontNat179 64) 14134864196433691776
def frontNat183 : ℕ := Nat.lor (Nat.shiftLeft frontNat182 64) 1158027659986075712
def frontW15 : W := ⟨18446744073456906480, frontNat175, frontNat178, frontNat181, frontNat183, 0, 1073741824, 1073741824⟩
def frontNat184 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18446744073172681215
def frontNat185 : ℕ := Nat.lor (Nat.shiftLeft frontNat184 64) 18446744071562069726
def frontNat186 : ℕ := Nat.lor (Nat.shiftLeft frontNat185 64) 18374527598091654072
def frontNat187 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18446462323780807167
def frontNat188 : ℕ := Nat.lor (Nat.shiftLeft frontNat187 64) 18446459815296099839
def frontNat189 : ℕ := Nat.lor (Nat.shiftLeft frontNat188 64) 18446744037202328511
def frontNat190 : ℕ := Nat.lor (Nat.shiftLeft 281749854617600 64) 284258115518976
def frontNat191 : ℕ := Nat.lor (Nat.shiftLeft frontNat190 64) 34359738368
def frontNat192 : ℕ := Nat.lor (Nat.shiftLeft 281750317361152 64) 284259965068065
def frontNat193 : ℕ := Nat.lor (Nat.shiftLeft frontNat192 64) 72216507830151175
def frontW16 : W := ⟨18446742978492890880, frontNat186, frontNat189, frontNat191, frontNat193, 0, 64, 64⟩
def frontNat194 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18446743798831644672
def frontNat195 : ℕ := Nat.lor (Nat.shiftLeft frontNat194 64) 1630
def frontNat196 : ℕ := Nat.lor (Nat.shiftLeft frontNat195 64) 14134318053801853712
def frontNat197 : ℕ := Nat.lor (Nat.shiftLeft 353 64) 7140040494574240000
def frontNat198 : ℕ := Nat.lor (Nat.shiftLeft frontNat197 64) 13854233538070577390
def frontNat199 : ℕ := Nat.lor (Nat.shiftLeft frontNat198 64) 1167866092967428880
def frontNat200 : ℕ := Nat.lor (Nat.shiftLeft 158 64) 11306703304542650368
def frontNat201 : ℕ := Nat.lor (Nat.shiftLeft frontNat200 64) 1552
def frontNat202 : ℕ := Nat.lor (Nat.shiftLeft frontNat201 64) 14123894674980601856
def frontNat203 : ℕ := Nat.lor (Nat.shiftLeft 158 64) 11306703304827896064
def frontNat204 : ℕ := Nat.lor (Nat.shiftLeft frontNat203 64) 13854233538070578864
def frontNat205 : ℕ := Nat.lor (Nat.shiftLeft frontNat204 64) 15281337389126778880
def frontW17 : W := ⟨18446462598732840960, frontNat196, frontNat199, frontNat202, frontNat205, 4398063288320, 0, 4398063288320⟩
def frontNat206 : ℕ := Nat.lor (Nat.shiftLeft frontNat173 64) 18446743523953739518
def frontNat207 : ℕ := Nat.lor (Nat.shiftLeft frontNat206 64) 18374545190277741497
def frontNat208 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18437736870126288885
def frontNat209 : ℕ := Nat.lor (Nat.shiftLeft frontNat208 64) 16608986547536103166
def frontNat210 : ℕ := Nat.lor (Nat.shiftLeft frontNat209 64) 18374616074351016893
def frontNat211 : ℕ := Nat.lor (Nat.shiftLeft 9007203583262730 64) 1837757269769453568
def frontNat212 : ℕ := Nat.lor (Nat.shiftLeft frontNat211 64) 70403171024896
def frontNat213 : ℕ := Nat.lor (Nat.shiftLeft 9007203583262730 64) 1837757563121270784
def frontNat214 : ℕ := Nat.lor (Nat.shiftLeft frontNat213 64) 211690415325188
def frontW18 : W := ⟨18446744073709486080, frontNat207, frontNat210, frontNat212, frontNat214, 0, 1073741824, 1073741824⟩
def frontNat215 : ℕ := Nat.lor (Nat.shiftLeft 113 64) 9504576533200044039
def frontNat216 : ℕ := Nat.lor (Nat.shiftLeft frontNat215 64) 18412967074654585494
def frontNat217 : ℕ := Nat.lor (Nat.shiftLeft frontNat216 64) 4058107323550089976
def frontNat218 : ℕ := Nat.lor (Nat.shiftLeft 625 64) 11792396105212958210
def frontNat219 : ℕ := Nat.lor (Nat.shiftLeft frontNat218 64) 5513856030385511078
def frontNat220 : ℕ := Nat.lor (Nat.shiftLeft frontNat219 64) 3463578229960148560
def frontNat221 : ℕ := Nat.lor (Nat.shiftLeft 18023437268418565 64) 12899111044269473808
def frontNat222 : ℕ := Nat.lor (Nat.shiftLeft frontNat221 64) 594546687923470504
def frontW19 : W := ⟨6148914691236517205, frontNat217, frontNat220, frontNat222, frontNat21, 18014398509481984, 0, 18014398509481984⟩
def frontNat223 : ℕ := Nat.lor (Nat.shiftLeft 527 64) 18438018078313745921
def frontNat224 : ℕ := Nat.lor (Nat.shiftLeft frontNat223 64) 540644743261060943
def frontNat225 : ℕ := Nat.lor (Nat.shiftLeft frontNat224 64) 13918277756400165721
def frontNat226 : ℕ := Nat.lor (Nat.shiftLeft 526 64) 11304170109750020693
def frontNat227 : ℕ := Nat.lor (Nat.shiftLeft frontNat226 64) 545711284243524353
def frontNat228 : ℕ := Nat.lor (Nat.shiftLeft frontNat227 64) 14089766385944358985
def frontNat229 : ℕ := Nat.lor (Nat.shiftLeft 1 64) 7133848045875233792
def frontNat230 : ℕ := Nat.lor (Nat.shiftLeft frontNat229 64) 8598328398
def frontNat231 : ℕ := Nat.lor (Nat.shiftLeft frontNat230 64) 10977524108493584
def frontW20 : W := ⟨3689348814741910323, frontNat225, frontNat228, frontNat231, frontNat32, 4398046773248, 281474976710656, 285873023483904⟩
def frontNat232 : ℕ := Nat.lor (Nat.shiftLeft 512 64) 9214373358815215104
def frontNat233 : ℕ := Nat.lor (Nat.shiftLeft frontNat232 64) 18410785095683145454
def frontNat234 : ℕ := Nat.lor (Nat.shiftLeft frontNat233 64) 1835066269749905341
def frontNat235 : ℕ := Nat.lor (Nat.shiftLeft 883 64) 17867916963908140850
def frontNat236 : ℕ := Nat.lor (Nat.shiftLeft frontNat235 64) 18441466249619619566
def frontNat237 : ℕ := Nat.lor (Nat.shiftLeft frontNat236 64) 4140918089015330813
def frontNat238 : ℕ := Nat.lor (Nat.shiftLeft 576460752303439872 64) 1130496
def frontNat239 : ℕ := Nat.lor (Nat.shiftLeft frontNat238 64) 0
def frontW21 : W := ⟨1085102592571150095, frontNat234, frontNat237, frontNat239, frontNat44, 0, 68719480832, 68719480832⟩
def frontNat240 : ℕ := Nat.lor (Nat.shiftLeft 512 64) 274877906432
def frontNat241 : ℕ := Nat.lor (Nat.shiftLeft frontNat240 64) 549755812129
def frontNat242 : ℕ := Nat.lor (Nat.shiftLeft frontNat241 64) 2378059553551133767
def frontNat243 : ℕ := Nat.lor (Nat.shiftLeft 664 64) 10423934280496283274
def frontNat244 : ℕ := Nat.lor (Nat.shiftLeft frontNat243 64) 2125988177354062609
def frontNat245 : ℕ := Nat.lor (Nat.shiftLeft frontNat244 64) 7277891045317258307
def frontNat246 : ℕ := Nat.lor (Nat.shiftLeft 285245440 64) 18322915360
def frontNat247 : ℕ := Nat.lor (Nat.shiftLeft frontNat246 64) 158879430344708
def frontW22 : W := ⟨281470681808895, frontNat242, frontNat245, frontNat247, frontNat68, 0, 0, 0⟩
def frontNat248 : ℕ := Nat.lor (Nat.shiftLeft 512 64) 511
def frontNat249 : ℕ := Nat.lor (Nat.shiftLeft frontNat248 64) 18446744073709549953
def frontNat250 : ℕ := Nat.lor (Nat.shiftLeft frontNat249 64) 2006565349788374254
def frontNat251 : ℕ := Nat.lor (Nat.shiftLeft 518 64) 891776502222291071
def frontNat252 : ℕ := Nat.lor (Nat.shiftLeft frontNat251 64) 4304279884458360065
def frontNat253 : ℕ := Nat.lor (Nat.shiftLeft frontNat252 64) 10073114934783399150
def frontNat254 : ℕ := Nat.lor (Nat.shiftLeft 384 64) 14142464189251190912
def frontNat255 : ℕ := Nat.lor (Nat.shiftLeft frontNat254 64) 1157425121960132608
def frontW23 : W := ⟨4294967295, frontNat250, frontNat253, frontNat255, frontNat80, 1073741824, 4398063288320, 4399137030144⟩
def frontNat256 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 9232370714894397951
def frontNat257 : ℕ := Nat.lor (Nat.shiftLeft frontNat256 64) 35958978030469425
def frontNat258 : ℕ := Nat.lor (Nat.shiftLeft frontNat257 64) 16611695396145691718
def frontNat259 : ℕ := Nat.lor (Nat.shiftLeft 396 64) 5195161898019250669
def frontNat260 : ℕ := Nat.lor (Nat.shiftLeft frontNat259 64) 12716714161698587993
def frontNat261 : ℕ := Nat.lor (Nat.shiftLeft frontNat260 64) 14910997198731770278
def frontNat262 : ℕ := Nat.lor (Nat.shiftLeft 115 64) 9225359985652469778
def frontNat263 : ℕ := Nat.lor (Nat.shiftLeft frontNat262 64) 1407755286347808
def frontNat264 : ℕ := Nat.lor (Nat.shiftLeft frontNat263 64) 2305869397492827200
def frontNat265 : ℕ := Nat.lor (Nat.shiftLeft 115 64) 14413511154429792274
def frontNat266 : ℕ := Nat.lor (Nat.shiftLeft frontNat265 64) 12683570694240814184
def frontNat267 : ℕ := Nat.lor (Nat.shiftLeft frontNat266 64) 2911040597571732960
def frontW24 : W := ⟨17940362863843014904, frontNat258, frontNat261, frontNat264, frontNat267, 0, 0, 0⟩
def frontNat268 : ℕ := Nat.lor (Nat.shiftLeft 384 64) 6755399441056248
def frontNat269 : ℕ := Nat.lor (Nat.shiftLeft frontNat268 64) 33776997205278720
def frontNat270 : ℕ := Nat.lor (Nat.shiftLeft frontNat269 64) 470626175085973504
def frontNat271 : ℕ := Nat.lor (Nat.shiftLeft 256 64) 4616334753858093344
def frontNat272 : ℕ := Nat.lor (Nat.shiftLeft frontNat271 64) 11558514833001284680
def frontNat273 : ℕ := Nat.lor (Nat.shiftLeft frontNat272 64) 605171214037549476
def frontNat274 : ℕ := Nat.lor (Nat.shiftLeft 128 64) 2251799813685464
def frontNat275 : ℕ := Nat.lor (Nat.shiftLeft frontNat274 64) 4503599627370496
def frontNat276 : ℕ := Nat.lor (Nat.shiftLeft frontNat275 64) 470626161127329792
def frontNat277 : ℕ := Nat.lor (Nat.shiftLeft 128 64) 4614082954044408024
def frontNat278 : ℕ := Nat.lor (Nat.shiftLeft frontNat277 64) 11533745035050746952
def frontNat279 : ℕ := Nat.lor (Nat.shiftLeft frontNat278 64) 1075797361206235556
def frontW25 : W := ⟨9838113388281462784, frontNat270, frontNat273, frontNat276, frontNat279, 281474976710656, 0, 281474976710656⟩
def frontNat280 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18446743799335023103
def frontNat281 : ℕ := Nat.lor (Nat.shiftLeft frontNat280 64) 18446743525568415486
def frontNat282 : ℕ := Nat.lor (Nat.shiftLeft frontNat281 64) 16068702112344465342
def frontNat283 : ℕ := Nat.lor (Nat.shiftLeft 487 64) 8025061764993442301
def frontNat284 : ℕ := Nat.lor (Nat.shiftLeft frontNat283 64) 17473677547529667838
def frontNat285 : ℕ := Nat.lor (Nat.shiftLeft frontNat284 64) 11457083473330592702
def frontNat286 : ℕ := Nat.lor (Nat.shiftLeft 24 64) 10421682206157049858
def frontNat287 : ℕ := Nat.lor (Nat.shiftLeft frontNat286 64) 973066141314712064
def frontNat288 : ℕ := Nat.lor (Nat.shiftLeft frontNat287 64) 4611759994977649664
def frontNat289 : ℕ := Nat.lor (Nat.shiftLeft 24 64) 10421682377972518914
def frontNat290 : ℕ := Nat.lor (Nat.shiftLeft frontNat289 64) 973066304590676480
def frontNat291 : ℕ := Nat.lor (Nat.shiftLeft frontNat290 64) 4611901350941426688
def frontW26 : W := ⟨18446612720724707464, frontNat282, frontNat285, frontNat288, frontNat291, 0, 0, 0⟩
def frontNat292 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18446744073709551608
def frontNat293 : ℕ := Nat.lor (Nat.shiftLeft frontNat292 64) 33776998819956350
def frontNat294 : ℕ := Nat.lor (Nat.shiftLeft frontNat293 64) 16622574514265505559
def frontNat295 : ℕ := Nat.lor (Nat.shiftLeft 505 64) 17554967571520815016
def frontNat296 : ℕ := Nat.lor (Nat.shiftLeft frontNat295 64) 17612514238062397182
def frontNat297 : ℕ := Nat.lor (Nat.shiftLeft frontNat296 64) 8968667245279292343
def frontNat298 : ℕ := Nat.lor (Nat.shiftLeft 6 64) 891776502188736592
def frontNat299 : ℕ := Nat.lor (Nat.shiftLeft frontNat298 64) 4503599627763712
def frontNat300 : ℕ := Nat.lor (Nat.shiftLeft frontNat299 64) 9405807541893469184
def frontNat301 : ℕ := Nat.lor (Nat.shiftLeft frontNat298 64) 17587744438497968256
def frontNat302 : ℕ := Nat.lor (Nat.shiftLeft frontNat301 64) 11157707814800725152
def frontW27 : W := ⟨18446744071705233544, frontNat294, frontNat297, frontNat300, frontNat302, 0, 1073741824, 1073741824⟩
def frontNat303 : ℕ := Nat.lor (Nat.shiftLeft 639 64) 18439988673765117447
def frontNat304 : ℕ := Nat.lor (Nat.shiftLeft frontNat303 64) 18412967074889596895
def frontNat305 : ℕ := Nat.lor (Nat.shiftLeft frontNat304 64) 17976100306437530617
def frontNat306 : ℕ := Nat.lor (Nat.shiftLeft 639 64) 13828157348071284311
def frontNat307 : ℕ := Nat.lor (Nat.shiftLeft frontNat306 64) 5735307589534088103
def frontNat308 : ℕ := Nat.lor (Nat.shiftLeft frontNat307 64) 17553342414733702745
def frontNat309 : ℕ := Nat.lor (Nat.shiftLeft 4611831325760946176 64) 12682163084983272536
def frontNat310 : ℕ := Nat.lor (Nat.shiftLeft frontNat309 64) 605171268798382496
def frontW28 : W := ⟨8608480567731124087, frontNat305, frontNat308, frontNat310, frontNat9, 0, 281474976710656, 281474976710656⟩
def frontNat311 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18167518972667167231
def frontNat312 : ℕ := Nat.lor (Nat.shiftLeft frontNat311 64) 35958978026407257
def frontNat313 : ℕ := Nat.lor (Nat.shiftLeft frontNat312 64) 16622413435812018498
def frontNat314 : ℕ := Nat.lor (Nat.shiftLeft 398 64) 5501426429529997821
def frontNat315 : ℕ := Nat.lor (Nat.shiftLeft frontNat314 64) 11707908944678733145
def frontNat316 : ℕ := Nat.lor (Nat.shiftLeft frontNat315 64) 14911036781419985326
def frontNat317 : ℕ := Nat.lor (Nat.shiftLeft 113 64) 12684106941646700546
def frontNat318 : ℕ := Nat.lor (Nat.shiftLeft frontNat317 64) 1407755285954560
def frontNat319 : ℕ := Nat.lor (Nat.shiftLeft frontNat318 64) 2305851805340336192
def frontNat320 : ℕ := Nat.lor (Nat.shiftLeft 113 64) 12702121340156231682
def frontNat321 : ℕ := Nat.lor (Nat.shiftLeft frontNat320 64) 11674765477224235008
def frontNat322 : ℕ := Nat.lor (Nat.shiftLeft frontNat321 64) 2900326956288639212
def frontW29 : W := ⟨18085032171453214960, frontNat313, frontNat316, frontNat319, frontNat322, 0, 0, 0⟩
def frontNat323 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18444763028097335807
def frontNat324 : ℕ := Nat.lor (Nat.shiftLeft frontNat323 64) 18444492821504197854
def frontNat325 : ℕ := Nat.lor (Nat.shiftLeft frontNat324 64) 18351728124298072864
def frontNat326 : ℕ := Nat.lor (Nat.shiftLeft 479 64) 18373840680261052927
def frontNat327 : ℕ := Nat.lor (Nat.shiftLeft frontNat326 64) 18445298731017168383
def frontNat328 : ℕ := Nat.lor (Nat.shiftLeft frontNat327 64) 18441941369866419119
def frontNat329 : ℕ := Nat.lor (Nat.shiftLeft frontNat52 64) 34359738368
def frontNat330 : ℕ := Nat.lor (Nat.shiftLeft 32 64) 73192840239572992
def frontNat331 : ℕ := Nat.lor (Nat.shiftLeft frontNat330 64) 805978232447265
def frontNat332 : ℕ := Nat.lor (Nat.shiftLeft frontNat331 64) 90213314287822991
def frontW30 : W := ⟨18422817605466914560, frontNat325, frontNat328, frontNat329, frontNat332, 0, 64, 64⟩
def frontNat333 : ℕ := Nat.lor (Nat.shiftLeft 398 64) 8942167540004552704
def frontNat334 : ℕ := Nat.lor (Nat.shiftLeft frontNat333 64) 1096
def frontNat335 : ℕ := Nat.lor (Nat.shiftLeft frontNat334 64) 14134024484197236992
def frontNat336 : ℕ := Nat.lor (Nat.shiftLeft 256 64) 4616334753858093312
def frontNat337 : ℕ := Nat.lor (Nat.shiftLeft frontNat336 64) 9241386435364257864
def frontNat338 : ℕ := Nat.lor (Nat.shiftLeft frontNat337 64) 10133107751518464
def frontNat339 : ℕ := Nat.lor (Nat.shiftLeft 142 64) 4325832786414927872
def frontNat340 : ℕ := Nat.lor (Nat.shiftLeft frontNat339 64) 1024
def frontNat341 : ℕ := Nat.lor (Nat.shiftLeft frontNat340 64) 14123891376445718528
def frontNat342 : ℕ := Nat.lor (Nat.shiftLeft 142 64) 4325832786683396352
def frontNat343 : ℕ := Nat.lor (Nat.shiftLeft frontNat342 64) 9241386435364258816
def frontNat344 : ℕ := Nat.lor (Nat.shiftLeft frontNat343 64) 14123891376445718528
def frontW31 : W := ⟨12297641732488560640, frontNat335, frontNat338, frontNat341, frontNat344, 4398063288320, 0, 4398063288320⟩
def frontNat345 : ℕ := Nat.lor (Nat.shiftLeft frontNat292 64) 33776997205280382
def frontNat346 : ℕ := Nat.lor (Nat.shiftLeft frontNat345 64) 16622574514265504529
def frontNat347 : ℕ := Nat.lor (Nat.shiftLeft 9007203583262728 64) 0
def frontNat348 : ℕ := Nat.lor (Nat.shiftLeft frontNat347 64) 67108864
def frontNat349 : ℕ := Nat.lor (Nat.shiftLeft 9007203583262733 64) 16575209550330822784
def frontNat350 : ℕ := Nat.lor (Nat.shiftLeft frontNat349 64) 1752041560219730092
def frontW32 : W := ⟨18446744072277852160, frontNat346, frontNat210, frontNat348, frontNat350, 0, 1073741824, 1073741824⟩
def frontNat351 : ℕ := Nat.lor (Nat.shiftLeft 625 64) 9504576533704998407
def frontNat352 : ℕ := Nat.lor (Nat.shiftLeft frontNat351 64) 18412967076504271799
def frontNat353 : ℕ := Nat.lor (Nat.shiftLeft frontNat352 64) 4130323799167987455
def frontNat354 : ℕ := Nat.lor (Nat.shiftLeft 761 64) 12947640021212429962
def frontNat355 : ℕ := Nat.lor (Nat.shiftLeft frontNat354 64) 6738835280060382135
def frontNat356 : ℕ := Nat.lor (Nat.shiftLeft frontNat355 64) 8435624030533168723
def frontNat357 : ℕ := Nat.lor (Nat.shiftLeft 18023194870972421 64) 11674131796443889664
def frontNat358 : ℕ := Nat.lor (Nat.shiftLeft frontNat357 64) 594616438192488620
def frontW33 : W := ⟨6149102338357723135, frontNat353, frontNat356, frontNat358, frontNat101, 0, 0, 0⟩
def frontNat359 : ℕ := Nat.lor (Nat.shiftLeft 496 64) 8725724781408766
def frontNat360 : ℕ := Nat.lor (Nat.shiftLeft frontNat359 64) 17906098814783979696
def frontNat361 : ℕ := Nat.lor (Nat.shiftLeft frontNat360 64) 2222623239376215206
def frontNat362 : ℕ := Nat.lor (Nat.shiftLeft 481 64) 7142292466354413992
def frontNat363 : ℕ := Nat.lor (Nat.shiftLeft frontNat362 64) 17324283586881783038
def frontNat364 : ℕ := Nat.lor (Nat.shiftLeft frontNat363 64) 2051134644191759286
def frontNat365 : ℕ := Nat.lor (Nat.shiftLeft 16 64) 281475043823702
def frontNat366 : ℕ := Nat.lor (Nat.shiftLeft frontNat365 64) 581815373931085824
def frontNat367 : ℕ := Nat.lor (Nat.shiftLeft frontNat366 64) 182466188012426240
def frontNat368 : ℕ := Nat.lor (Nat.shiftLeft 17 64) 7134129691660652630
def frontNat369 : ℕ := Nat.lor (Nat.shiftLeft frontNat368 64) 581815519959974990
def frontNat370 : ℕ := Nat.lor (Nat.shiftLeft frontNat369 64) 193443780840396560
def frontW34 : W := ⟨14757320200119158920, frontNat361, frontNat364, frontNat367, frontNat370, 281474976710656, 0, 281474976710656⟩
def frontNat371 : ℕ := Nat.lor (Nat.shiftLeft 1023 64) 18446744073709551615
def frontNat372 : ℕ := Nat.lor (Nat.shiftLeft frontNat371 64) 18446744073709551615
def frontNat373 : ℕ := Nat.lor (Nat.shiftLeft frontNat372 64) 18446744073709551615
def frontNat374 : ℕ := Nat.lor (Nat.shiftLeft 528 64) 9268690364496811522
def frontNat375 : ℕ := Nat.lor (Nat.shiftLeft frontNat374 64) 901008927679191552
def frontNat376 : ℕ := Nat.lor (Nat.shiftLeft frontNat375 64) 2305845244744238144
def frontW35 : W := ⟨18446738554676574970, frontNat373, frontNat107, frontNat376, frontNat376, 0, 18014398509481984, 18014398509481984⟩
def frontNat377 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18446743799336599040
def frontNat378 : ℕ := Nat.lor (Nat.shiftLeft frontNat377 64) 1662
def frontNat379 : ℕ := Nat.lor (Nat.shiftLeft frontNat378 64) 14134335645987941137
def frontNat380 : ℕ := Nat.lor (Nat.shiftLeft 489 64) 8295284410540157312
def frontNat381 : ℕ := Nat.lor (Nat.shiftLeft frontNat380 64) 13854233538204795134
def frontNat382 : ℕ := Nat.lor (Nat.shiftLeft frontNat381 64) 6067783930689137425
def frontNat383 : ℕ := Nat.lor (Nat.shiftLeft 22 64) 10151459631479133696
def frontNat384 : ℕ := Nat.lor (Nat.shiftLeft frontNat383 64) 1536
def frontNat385 : ℕ := Nat.lor (Nat.shiftLeft frontNat384 64) 9223976905978413056
def frontNat386 : ℕ := Nat.lor (Nat.shiftLeft 22 64) 10151459874161825664
def frontNat387 : ℕ := Nat.lor (Nat.shiftLeft frontNat386 64) 13854233538204796544
def frontNat388 : ℕ := Nat.lor (Nat.shiftLeft frontNat387 64) 10381402096658022400
def frontW36 : W := ⟨18446650245854003200, frontNat379, frontNat382, frontNat385, frontNat388, 4398063288320, 0, 4398063288320⟩
def frontNat389 : ℕ := Nat.lor (Nat.shiftLeft frontNat371 64) 18446743525803425791
def frontNat390 : ℕ := Nat.lor (Nat.shiftLeft frontNat389 64) 18446744073709551551
def frontNat391 : ℕ := Nat.lor (Nat.shiftLeft 512 64) 9007203549708290
def frontNat392 : ℕ := Nat.lor (Nat.shiftLeft frontNat391 64) 612778171125078016
def frontNat393 : ℕ := Nat.lor (Nat.shiftLeft frontNat392 64) 36507223040
def frontNat394 : ℕ := Nat.lor (Nat.shiftLeft frontNat391 64) 612778613523486720
def frontNat395 : ℕ := Nat.lor (Nat.shiftLeft frontNat394 64) 36507223040
def frontW37 : W := ⟨18446744073709529770, frontNat390, frontNat131, frontNat393, frontNat395, 0, 18014399583223808, 18014399583223808⟩
def frontNat396 : ℕ := Nat.lor (Nat.shiftLeft 274372952064 64) 547906125824
def frontNat397 : ℕ := Nat.lor (Nat.shiftLeft frontNat396 64) 2305843077933236288
def frontNat398 : ℕ := Nat.lor (Nat.shiftLeft 242682691584 64) 167503724544
def frontNat399 : ℕ := Nat.lor (Nat.shiftLeft frontNat398 64) 68719476736
def frontW38 : W := ⟨93823560602965, frontNat397, frontNat376, frontNat399, frontNat113, 18014398509481984, 0, 18014398509481984⟩
def frontNat400 : ℕ := Nat.lor (Nat.shiftLeft 1022 64) 8944137865346482174
def frontNat401 : ℕ := Nat.lor (Nat.shiftLeft frontNat400 64) 17906098815018991097
def frontNat402 : ℕ := Nat.lor (Nat.shiftLeft frontNat401 64) 16140616222263655847
def frontNat403 : ℕ := Nat.lor (Nat.shiftLeft 528 64) 281475044349442
def frontNat404 : ℕ := Nat.lor (Nat.shiftLeft frontNat403 64) 576748824350300160
def frontNat405 : ℕ := Nat.lor (Nat.shiftLeft frontNat404 64) 36507223040
def frontNat406 : ℕ := Nat.lor (Nat.shiftLeft 529 64) 234478793954956803
def frontNat407 : ℕ := Nat.lor (Nat.shiftLeft frontNat406 64) 793133979711969286
def frontNat408 : ℕ := Nat.lor (Nat.shiftLeft frontNat407 64) 282679716103704
def frontW39 : W := ⟨17216886076613765802, frontNat402, frontNat107, frontNat405, frontNat408, 0, 18014398509481984, 18014398509481984⟩
def frontNat409 : ℕ := Nat.lor (Nat.shiftLeft frontNat33 64) 17906310469153456529
def frontNat410 : ℕ := Nat.lor (Nat.shiftLeft frontNat409 64) 18363648479970818274
def frontNat411 : ℕ := Nat.lor (Nat.shiftLeft 493 64) 7718867604375650797
def frontNat412 : ℕ := Nat.lor (Nat.shiftLeft frontNat411 64) 16176639759797536255
def frontNat413 : ℕ := Nat.lor (Nat.shiftLeft frontNat412 64) 16068730183947680694
def frontNat414 : ℕ := Nat.lor (Nat.shiftLeft 18 64) 9223671170135162898
def frontNat415 : ℕ := Nat.lor (Nat.shiftLeft frontNat414 64) 1729670709359149056
def frontNat416 : ℕ := Nat.lor (Nat.shiftLeft frontNat415 64) 2305913412317675584
def frontNat417 : ℕ := Nat.lor (Nat.shiftLeft 18 64) 16933839229751640082
def frontNat418 : ℕ := Nat.lor (Nat.shiftLeft frontNat417 64) 1729670709362377838
def frontNat419 : ℕ := Nat.lor (Nat.shiftLeft frontNat418 64) 2316908528612213588
def frontW40 : W := ⟨18229710309516177648, frontNat410, frontNat413, frontNat416, frontNat419, 0, 0, 0⟩
def frontNat420 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18446462873073877503
def frontNat421 : ℕ := Nat.lor (Nat.shiftLeft frontNat420 64) 18446531316062094550
def frontNat422 : ℕ := Nat.lor (Nat.shiftLeft frontNat421 64) 18374241725047444128
def frontNat423 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18446398552106396159
def frontNat424 : ℕ := Nat.lor (Nat.shiftLeft frontNat423 64) 18441321797392295423
def frontNat425 : ℕ := Nat.lor (Nat.shiftLeft frontNat424 64) 18446598351907306431
def frontNat426 : ℕ := Nat.lor (Nat.shiftLeft 281474976710656 64) 5350257940496384
def frontNat427 : ℕ := Nat.lor (Nat.shiftLeft frontNat426 64) 34359738368
def frontNat428 : ℕ := Nat.lor (Nat.shiftLeft 498628985939968 64) 5490997211193641
def frontNat429 : ℕ := Nat.lor (Nat.shiftLeft frontNat428 64) 72356695579339039
def frontW41 : W := ⟨18432387754677305088, frontNat422, frontNat425, frontNat427, frontNat429, 0, 64, 64⟩
def frontNat430 : ℕ := Nat.lor (Nat.shiftLeft 496 64) 8725724278030336
def frontNat431 : ℕ := Nat.lor (Nat.shiftLeft frontNat430 64) 16
def frontNat432 : ℕ := Nat.lor (Nat.shiftLeft frontNat431 64) 288239180834668544
def frontNat433 : ℕ := Nat.lor (Nat.shiftLeft 144 64) 2533274790395904
def frontNat434 : ℕ := Nat.lor (Nat.shiftLeft frontNat433 64) 16
def frontNat435 : ℕ := Nat.lor (Nat.shiftLeft frontNat434 64) 288230376151711744
def frontNat436 : ℕ := Nat.lor (Nat.shiftLeft 145 64) 7136381319877001472
def frontNat437 : ℕ := Nat.lor (Nat.shiftLeft frontNat436 64) 13854233538070577406
def frontNat438 : ℕ := Nat.lor (Nat.shiftLeft frontNat437 64) 1456087664436183824
def frontW42 : W := ⟨14757170078986272768, frontNat432, frontNat199, frontNat435, frontNat438, 285873039998976, 0, 285873039998976⟩
def frontNat439 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18446744073709551614
def frontNat440 : ℕ := Nat.lor (Nat.shiftLeft frontNat439 64) 17906098813169305342
def frontNat441 : ℕ := Nat.lor (Nat.shiftLeft frontNat440 64) 18374545190276676529
def frontNat442 : ℕ := Nat.lor (Nat.shiftLeft 505 64) 17554967571487260576
def frontNat443 : ℕ := Nat.lor (Nat.shiftLeft frontNat442 64) 16459592586888218366
def frontNat444 : ℕ := Nat.lor (Nat.shiftLeft frontNat443 64) 8968667245212183477
def frontNat445 : ℕ := Nat.lor (Nat.shiftLeft 6 64) 891776502222291038
def frontNat446 : ℕ := Nat.lor (Nat.shiftLeft frontNat445 64) 1734736878537539584
def frontNat447 : ℕ := Nat.lor (Nat.shiftLeft frontNat446 64) 9405877945064493056
def frontNat448 : ℕ := Nat.lor (Nat.shiftLeft frontNat445 64) 2022967530793992192
def frontNat449 : ℕ := Nat.lor (Nat.shiftLeft frontNat448 64) 9405877945064493060
def frontW43 : W := ⟨18446744072850505728, frontNat441, frontNat444, frontNat447, frontNat449, 0, 1073741824, 1073741824⟩
def frontNat450 : ℕ := Nat.lor (Nat.shiftLeft 527 64) 18438018349431520769
def frontNat451 : ℕ := Nat.lor (Nat.shiftLeft frontNat450 64) 540645260540247919
def frontNat452 : ℕ := Nat.lor (Nat.shiftLeft frontNat451 64) 16224138426519383903
def frontNat453 : ℕ := Nat.lor (Nat.shiftLeft 670 64) 11306703579135311583
def frontNat454 : ℕ := Nat.lor (Nat.shiftLeft frontNat453 64) 2275382138001947409
def frontNat455 : ℕ := Nat.lor (Nat.shiftLeft frontNat454 64) 16683839874456091723
def frontNat456 : ℕ := Nat.lor (Nat.shiftLeft 1 64) 7133848045086605312
def frontNat457 : ℕ := Nat.lor (Nat.shiftLeft frontNat456 64) 1075840110
def frontNat458 : ℕ := Nat.lor (Nat.shiftLeft frontNat457 64) 10995116294538004
def frontW44 : W := ⟨3689573991287357439, frontNat452, frontNat455, frontNat458, frontNat149, 0, 281474976710656, 281474976710656⟩
def frontNat459 : ℕ := Nat.lor (Nat.shiftLeft 398 64) 8942167540509442552
def frontNat460 : ℕ := Nat.lor (Nat.shiftLeft frontNat459 64) 33776999050773833
def frontNat461 : ℕ := Nat.lor (Nat.shiftLeft frontNat460 64) 14316561561785743618
def frontNat462 : ℕ := Nat.lor (Nat.shiftLeft 3458764513888174080 64) 0
def frontNat463 : ℕ := Nat.lor (Nat.shiftLeft frontNat462 64) 33554432
def frontNat464 : ℕ := Nat.lor (Nat.shiftLeft 3476787916796903429 64) 11674131945627959312
def frontNat465 : ℕ := Nat.lor (Nat.shiftLeft frontNat464 64) 594475219701350572
def frontW45 : W := ⟨12297818344407081120, frontNat461, frontNat316, frontNat463, frontNat465, 0, 0, 0⟩
def frontNat466 : ℕ := Nat.lor (Nat.shiftLeft 496 64) 8725995395744254
def frontNat467 : ℕ := Nat.lor (Nat.shiftLeft frontNat466 64) 17906099330444427408
def frontNat468 : ℕ := Nat.lor (Nat.shiftLeft frontNat467 64) 4528448725123340450
def frontNat469 : ℕ := Nat.lor (Nat.shiftLeft 481 64) 7142292431994667432
def frontNat470 : ℕ := Nat.lor (Nat.shiftLeft frontNat469 64) 16171362082274411774
def frontNat471 : ℕ := Nat.lor (Nat.shiftLeft frontNat470 64) 2051134644191759286
def frontNat472 : ℕ := Nat.lor (Nat.shiftLeft 16 64) 281608202485846
def frontNat473 : ℕ := Nat.lor (Nat.shiftLeft frontNat472 64) 1734737256763097088
def frontNat474 : ℕ := Nat.lor (Nat.shiftLeft frontNat473 64) 2488309197226119168
def frontNat475 : ℕ := Nat.lor (Nat.shiftLeft 17 64) 7134129653003894870
def frontNat476 : ℕ := Nat.lor (Nat.shiftLeft frontNat475 64) 1734737265356178542
def frontNat477 : ℕ := Nat.lor (Nat.shiftLeft frontNat476 64) 2499304313520657172
def frontW46 : W := ⟨14757382013288497344, frontNat468, frontNat471, frontNat474, frontNat477, 281474976710656, 0, 281474976710656⟩
def frontNat478 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18446744073709486080
def frontNat479 : ℕ := Nat.lor (Nat.shiftLeft frontNat478 64) 1630
def frontNat480 : ℕ := Nat.lor (Nat.shiftLeft frontNat479 64) 16440161131735100176
def frontNat481 : ℕ := Nat.lor (Nat.shiftLeft 489 64) 7142362871573561728
def frontNat482 : ℕ := Nat.lor (Nat.shiftLeft frontNat481 64) 13854233538204795134
def frontNat483 : ℕ := Nat.lor (Nat.shiftLeft frontNat482 64) 6067782831143922448
def frontNat484 : ℕ := Nat.lor (Nat.shiftLeft 22 64) 11304381202135973888
def frontNat485 : ℕ := Nat.lor (Nat.shiftLeft frontNat484 64) 1536
def frontNat486 : ℕ := Nat.lor (Nat.shiftLeft frontNat485 64) 11529821014737354752
def frontNat487 : ℕ := Nat.lor (Nat.shiftLeft 22 64) 11304381202136023424
def frontNat488 : ℕ := Nat.lor (Nat.shiftLeft frontNat487 64) 13854233538204796576
def frontNat489 : ℕ := Nat.lor (Nat.shiftLeft frontNat488 64) 12687263728883531776
def frontW47 : W := ⟨18446727512315658240, frontNat480, frontNat483, frontNat486, frontNat489, 4398063288320, 0, 4398063288320⟩
def frontNat490 : ℕ := Nat.lor (Nat.shiftLeft frontNat173 64) 18446744073705359359
def frontNat491 : ℕ := Nat.lor (Nat.shiftLeft frontNat490 64) 18374686477521910779
def frontNat492 : ℕ := Nat.lor (Nat.shiftLeft frontNat129 64) 16608986698431449087
def frontNat493 : ℕ := Nat.lor (Nat.shiftLeft frontNat492 64) 18374616074418125759
def frontNat494 : ℕ := Nat.lor (Nat.shiftLeft 9007203549708290 64) 1837757375277170688
def frontNat495 : ℕ := Nat.lor (Nat.shiftLeft frontNat494 64) 70403103916096
def frontNat496 : ℕ := Nat.lor (Nat.shiftLeft 9007203549708290 64) 1837757375280431104
def frontNat497 : ℕ := Nat.lor (Nat.shiftLeft frontNat496 64) 70403104047172
def frontW48 : W := ⟨18446744073709547760, frontNat491, frontNat493, frontNat495, frontNat497, 0, 1073741824, 1073741824⟩
def frontNat498 : ℕ := Nat.lor (Nat.shiftLeft 512 64) 65024
def frontNat499 : ℕ := Nat.lor (Nat.shiftLeft frontNat498 64) 4192288
def frontNat500 : ℕ := Nat.lor (Nat.shiftLeft frontNat499 64) 72075188373718021
def frontNat501 : ℕ := Nat.lor (Nat.shiftLeft 528 64) 10421611903463407106
def frontNat502 : ℕ := Nat.lor (Nat.shiftLeft frontNat501 64) 2125988026324498944
def frontNat503 : ℕ := Nat.lor (Nat.shiftLeft frontNat502 64) 2377974307073655873
def frontNat504 : ℕ := Nat.lor (Nat.shiftLeft 49152 64) 3260448
def frontNat505 : ℕ := Nat.lor (Nat.shiftLeft frontNat504 64) 17592186175492
def frontW49 : W := ⟨16557098929935, frontNat500, frontNat503, frontNat505, frontNat172, 0, 0, 0⟩
def frontNat506 : ℕ := Nat.lor (Nat.shiftLeft 112 64) 1970595451371526
def frontNat507 : ℕ := Nat.lor (Nat.shiftLeft frontNat506 64) 17872322331628535952
def frontNat508 : ℕ := Nat.lor (Nat.shiftLeft frontNat507 64) 4057822550037364896
def frontNat509 : ℕ := Nat.lor (Nat.shiftLeft 113 64) 2523987238321263618
def frontNat510 : ℕ := Nat.lor (Nat.shiftLeft frontNat509 64) 5189596305290563750
def frontNat511 : ℕ := Nat.lor (Nat.shiftLeft frontNat510 64) 3463576028789343760
def frontNat512 : ℕ := Nat.lor (Nat.shiftLeft 249110200324 64) 12682726026346758160
def frontNat513 : ℕ := Nat.lor (Nat.shiftLeft frontNat512 64) 594545588410777760
def frontNat514 : ℕ := Nat.lor (Nat.shiftLeft 1 64) 2522017141090292740
def frontNat515 : ℕ := Nat.lor (Nat.shiftLeft frontNat514 64) 12682726026355544118
def frontNat516 : ℕ := Nat.lor (Nat.shiftLeft frontNat515 64) 594844655573534384
def frontW50 : W := ⟨4919131752989213764, frontNat508, frontNat511, frontNat513, frontNat516, 18295873486192640, 0, 18295873486192640⟩
def frontNat517 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 9511595815936655871
def frontNat518 : ℕ := Nat.lor (Nat.shiftLeft frontNat517 64) 18446744073705358231
def frontNat519 : ℕ := Nat.lor (Nat.shiftLeft frontNat518 64) 18363933253483461370
def frontNat520 : ℕ := Nat.lor (Nat.shiftLeft 765 64) 12371223215014368975
def frontNat521 : ℕ := Nat.lor (Nat.shiftLeft frontNat520 64) 5519133854475443127
def frontNat522 : ℕ := Nat.lor (Nat.shiftLeft frontNat521 64) 17769404214654369362
def frontNat523 : ℕ := Nat.lor (Nat.shiftLeft 258 64) 22676362439426352
def frontNat524 : ℕ := Nat.lor (Nat.shiftLeft frontNat523 64) 12927610219231444992
def frontNat525 : ℕ := Nat.lor (Nat.shiftLeft frontNat524 64) 594546633162621096
def frontNat526 : ℕ := Nat.lor (Nat.shiftLeft 770 64) 2904980123956565808
def frontNat527 : ℕ := Nat.lor (Nat.shiftLeft frontNat526 64) 12927610219232974880
def frontNat528 : ℕ := Nat.lor (Nat.shiftLeft frontNat527 64) 594564227496150184
def frontW51 : W := ⟨17723342345328784885, frontNat519, frontNat522, frontNat525, frontNat528, 0, 0, 0⟩
def frontNat529 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18439718193903108607
def frontNat530 : ℕ := Nat.lor (Nat.shiftLeft frontNat529 64) 18412967074654586582
def frontNat531 : ℕ := Nat.lor (Nat.shiftLeft frontNat530 64) 18374523200024171256
def frontNat532 : ℕ := Nat.lor (Nat.shiftLeft 1023 64) 18442031566604435455
def frontNat533 : ℕ := Nat.lor (Nat.shiftLeft frontNat532 64) 18421331060313718783
def frontNat534 : ℕ := Nat.lor (Nat.shiftLeft frontNat533 64) 18446035438310113275
def frontNat535 : ℕ := Nat.lor (Nat.shiftLeft 8796093022208 64) 643214302248960
def frontNat536 : ℕ := Nat.lor (Nat.shiftLeft frontNat535 64) 562950087655424
def frontNat537 : ℕ := Nat.lor (Nat.shiftLeft 512 64) 2330964887371264
def frontNat538 : ℕ := Nat.lor (Nat.shiftLeft frontNat537 64) 9650414263630121
def frontNat539 : ℕ := Nat.lor (Nat.shiftLeft frontNat538 64) 72638138461252867
def frontW52 : W := ⟨18398892597513158485, frontNat531, frontNat534, frontNat536, frontNat539, 0, 64, 64⟩
def frontNat540 : ℕ := Nat.lor (Nat.shiftLeft 113 64) 9504576258827091975
def frontNat541 : ℕ := Nat.lor (Nat.shiftLeft frontNat540 64) 18412966526748459670
def frontNat542 : ℕ := Nat.lor (Nat.shiftLeft frontNat541 64) 1752264245616853688
def frontNat543 : ℕ := Nat.lor (Nat.shiftLeft 97 64) 2523705740716146688
def frontNat544 : ℕ := Nat.lor (Nat.shiftLeft frontNat543 64) 4612847102706319526
def frontNat545 : ℕ := Nat.lor (Nat.shiftLeft frontNat544 64) 1157732985215910416
def frontNat546 : ℕ := Nat.lor (Nat.shiftLeft 16 64) 9286713527341416455
def frontNat547 : ℕ := Nat.lor (Nat.shiftLeft frontNat546 64) 13800119424042140176
def frontNat548 : ℕ := Nat.lor (Nat.shiftLeft frontNat547 64) 594548852586987688
def frontNat549 : ℕ := Nat.lor (Nat.shiftLeft 16 64) 11592556536571887623
def frontNat550 : ℕ := Nat.lor (Nat.shiftLeft frontNat549 64) 13800119424042140208
def frontNat551 : ℕ := Nat.lor (Nat.shiftLeft frontNat550 64) 594566444773032104
def frontW53 : W := ⟨6148820867675914240, frontNat542, frontNat545, frontNat548, frontNat551, 18014398509481984, 0, 18014398509481984⟩
def frontNat552 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18446744073204597247
def frontNat553 : ℕ := Nat.lor (Nat.shiftLeft frontNat552 64) 18446744071859865310
def frontNat554 : ℕ := Nat.lor (Nat.shiftLeft frontNat553 64) 18374527598091654136
def frontNat555 : ℕ := Nat.lor (Nat.shiftLeft 887 64) 17291500157710079863
def frontNat556 : ℕ := Nat.lor (Nat.shiftLeft frontNat555 64) 17221764824034680558
def frontNat557 : ℕ := Nat.lor (Nat.shiftLeft frontNat556 64) 13474698273136531452
def frontNat558 : ℕ := Nat.lor (Nat.shiftLeft 136 64) 1155243915830624392
def frontNat559 : ℕ := Nat.lor (Nat.shiftLeft frontNat558 64) 1224979248968630288
def frontNat560 : ℕ := Nat.lor (Nat.shiftLeft frontNat559 64) 4899988206532952064
def frontNat561 : ℕ := Nat.lor (Nat.shiftLeft 648 64) 1155243916166731400
def frontNat562 : ℕ := Nat.lor (Nat.shiftLeft frontNat561 64) 1224979250112075824
def frontNat563 : ℕ := Nat.lor (Nat.shiftLeft frontNat562 64) 4900147088110781444
def frontW54 : W := ⟨18446556426588345685, frontNat554, frontNat557, frontNat560, frontNat563, 0, 0, 0⟩
def frontNat564 : ℕ := Nat.lor (Nat.shiftLeft 113 64) 9504576533200044032
def frontNat565 : ℕ := Nat.lor (Nat.shiftLeft frontNat564 64) 534
def frontNat566 : ℕ := Nat.lor (Nat.shiftLeft frontNat565 64) 2306136647537852944
def frontNat567 : ℕ := Nat.lor (Nat.shiftLeft 113 64) 11783388901663249920
def frontNat568 : ℕ := Nat.lor (Nat.shiftLeft frontNat567 64) 4901077753752715942
def frontNat569 : ℕ := Nat.lor (Nat.shiftLeft frontNat568 64) 3463578193452925456
def frontNat570 : ℕ := Nat.lor (Nat.shiftLeft 27030640818126848 64) 16
def frontNat571 : ℕ := Nat.lor (Nat.shiftLeft frontNat570 64) 1168231104512
def frontNat572 : ℕ := Nat.lor (Nat.shiftLeft 2332873650099459584 64) 4901077753752715440
def frontNat573 : ℕ := Nat.lor (Nat.shiftLeft frontNat572 64) 1157443882377281536
def frontW55 : W := ⟨6148914689804861440, frontNat566, frontNat569, frontNat571, frontNat573, 18018796572770304, 0, 18018796572770304⟩
def frontNat574 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18446744073709551111
def frontNat575 : ℕ := Nat.lor (Nat.shiftLeft frontNat574 64) 18412967074654586622
def frontNat576 : ℕ := Nat.lor (Nat.shiftLeft frontNat575 64) 18192149399933414393
def frontNat577 : ℕ := Nat.lor (Nat.shiftLeft 1017 64) 17563974775036968834
def frontNat578 : ℕ := Nat.lor (Nat.shiftLeft frontNat577 64) 14755242465883986686
def frontNat579 : ℕ := Nat.lor (Nat.shiftLeft frontNat578 64) 8373629175433375569
def frontNat580 : ℕ := Nat.lor (Nat.shiftLeft 6 64) 882769298672582661
def frontNat581 : ℕ := Nat.lor (Nat.shiftLeft frontNat580 64) 3675739007414699008
def frontNat582 : ℕ := Nat.lor (Nat.shiftLeft frontNat581 64) 9818520226647523496
def frontNat583 : ℕ := Nat.lor (Nat.shiftLeft 518 64) 882769298672583045
def frontNat584 : ℕ := Nat.lor (Nat.shiftLeft frontNat583 64) 3693753406058798080
def frontNat585 : ℕ := Nat.lor (Nat.shiftLeft frontNat584 64) 9818520228795008168
def frontW56 : W := ⟨18446744070846240085, frontNat576, frontNat579, frontNat582, frontNat585, 0, 1073741824, 1073741824⟩
def frontNat586 : ℕ := Nat.lor (Nat.shiftLeft 512 64) 504954368
def frontNat587 : ℕ := Nat.lor (Nat.shiftLeft frontNat586 64) 1849686305
def frontNat588 : ℕ := Nat.lor (Nat.shiftLeft frontNat587 64) 72216475617897479
def frontNat589 : ℕ := Nat.lor (Nat.shiftLeft 136 64) 1155243915999471752
def frontNat590 : ℕ := Nat.lor (Nat.shiftLeft frontNat589 64) 1224979249674871057
def frontNat591 : ℕ := Nat.lor (Nat.shiftLeft frontNat590 64) 4972045800573020163
def frontNat592 : ℕ := Nat.lor (Nat.shiftLeft 512 64) 336107008
def frontNat593 : ℕ := Nat.lor (Nat.shiftLeft frontNat592 64) 1143445536
def frontNat594 : ℕ := Nat.lor (Nat.shiftLeft frontNat593 64) 158881577829380
def frontW57 : W := ⟨187647121205930, frontNat588, frontNat591, frontNat594, frontNat563, 0, 0, 0⟩
def frontNat595 : ℕ := Nat.lor (Nat.shiftLeft 910 64) 8942167814882459640
def frontNat596 : ℕ := Nat.lor (Nat.shiftLeft frontNat595 64) 33777546961091945
def frontNat597 : ℕ := Nat.lor (Nat.shiftLeft frontNat596 64) 16694479828092697927
def frontNat598 : ℕ := Nat.lor (Nat.shiftLeft 926 64) 15923038332993404927
def frontNat599 : ℕ := Nat.lor (Nat.shiftLeft frontNat598 64) 13833896971003232089
def frontNat600 : ℕ := Nat.lor (Nat.shiftLeft frontNat599 64) 17289011088493641199
def frontNat601 : ℕ := Nat.lor (Nat.shiftLeft 2305843009230471168 64) 32
def frontNat602 : ℕ := Nat.lor (Nat.shiftLeft frontNat601 64) 17592186044416
def frontW58 : W := ⟨12297923206033637375, frontNat597, frontNat600, frontNat602, frontNat551, 0, 18014398509481984, 18014398509481984⟩
def frontNat603 : ℕ := Nat.lor (Nat.shiftLeft 271117774848 64) 517279186976
def frontNat604 : ℕ := Nat.lor (Nat.shiftLeft frontNat603 64) 2305860670119218182
def frontNat605 : ℕ := Nat.lor (Nat.shiftLeft 144 64) 2533469385290890
def frontNat606 : ℕ := Nat.lor (Nat.shiftLeft frontNat605 64) 1729670853758423056
def frontNat607 : ℕ := Nat.lor (Nat.shiftLeft frontNat606 64) 2594073488511732738
def frontNat608 : ℕ := Nat.lor (Nat.shiftLeft 77596753920 64) 1075839008
def frontNat609 : ℕ := Nat.lor (Nat.shiftLeft frontNat608 64) 17592186044420
def frontNat610 : ℕ := Nat.lor (Nat.shiftLeft 144 64) 2533353461023882
def frontNat611 : ℕ := Nat.lor (Nat.shiftLeft frontNat610 64) 1729670338630914096
def frontNat612 : ℕ := Nat.lor (Nat.shiftLeft frontNat611 64) 288248002764603396
def frontW59 : W := ⟨225176545447116, frontNat604, frontNat607, frontNat609, frontNat612, 281474976710656, 0, 281474976710656⟩
def frontNat613 : ℕ := Nat.lor (Nat.shiftLeft 1008 64) 8725999155937278
def frontNat614 : ℕ := Nat.lor (Nat.shiftLeft frontNat613 64) 17906099362925115825
def frontNat615 : ℕ := Nat.lor (Nat.shiftLeft frontNat614 64) 4600665200741301479
def frontNat616 : ℕ := Nat.lor (Nat.shiftLeft 1017 64) 17563974775070523306
def frontNat617 : ℕ := Nat.lor (Nat.shiftLeft frontNat616 64) 18297350113061666815
def frontNat618 : ℕ := Nat.lor (Nat.shiftLeft frontNat617 64) 9040795244570718199
def frontNat619 : ℕ := Nat.lor (Nat.shiftLeft 84 64) 5066566827868160
def frontNat620 : ℕ := Nat.lor (Nat.shiftLeft frontNat619 64) 182537072152809472
def frontNat621 : ℕ := Nat.lor (Nat.shiftLeft 9 64) 17555248775914586196
def frontNat622 : ℕ := Nat.lor (Nat.shiftLeft frontNat621 64) 401383883792287310
def frontNat623 : ℕ := Nat.lor (Nat.shiftLeft frontNat622 64) 4805204188135035664
def frontW60 : W := ⟨14757451553104003071, frontNat615, frontNat618, frontNat620, frontNat623, 0, 4398046773248, 4398046773248⟩
def frontNat624 : ℕ := Nat.lor (Nat.shiftLeft 1023 64) 9232370714894401535
def frontNat625 : ℕ := Nat.lor (Nat.shiftLeft frontNat624 64) 35958978030598449
def frontNat626 : ℕ := Nat.lor (Nat.shiftLeft frontNat625 64) 16683752992333364295
def frontNat627 : ℕ := Nat.lor (Nat.shiftLeft 668 64) 11000439013264817871
def frontNat628 : ℕ := Nat.lor (Nat.shiftLeft frontNat627 64) 2131265850414430993
def frontNat629 : ℕ := Nat.lor (Nat.shiftLeft frontNat628 64) 16683800291767876675
def frontNat630 : ℕ := Nat.lor (Nat.shiftLeft 355 64) 6350779447279920
def frontNat631 : ℕ := Nat.lor (Nat.shiftLeft frontNat630 64) 30399298560622624
def frontNat632 : ℕ := Nat.lor (Nat.shiftLeft frontNat631 64) 26402237841412
def frontNat633 : ℕ := Nat.lor (Nat.shiftLeft 355 64) 1780769857264976176
def frontNat634 : ℕ := Nat.lor (Nat.shiftLeft frontNat633 64) 2156105469505077792
def frontNat635 : ℕ := Nat.lor (Nat.shiftLeft frontNat634 64) 100103910195204
def frontW61 : W := ⟨17361658038237331455, frontNat626, frontNat629, frontNat632, frontNat635, 0, 0, 0⟩
def frontNat636 : ℕ := Nat.lor (Nat.shiftLeft 274877906432 64) 32
def frontNat637 : ℕ := Nat.lor (Nat.shiftLeft frontNat636 64) 2305860670119323649
def frontNat638 : ℕ := Nat.lor (Nat.shiftLeft 152 64) 10414927076913020544
def frontNat639 : ℕ := Nat.lor (Nat.shiftLeft frontNat638 64) 288230651180614160
def frontNat640 : ℕ := Nat.lor (Nat.shiftLeft frontNat639 64) 7205763045958723585
def frontNat641 : ℕ := Nat.lor (Nat.shiftLeft 4613767168 64) 32
def frontNat642 : ℕ := Nat.lor (Nat.shiftLeft frontNat641 64) 17592186044416
def frontNat643 : ℕ := Nat.lor (Nat.shiftLeft 152 64) 10414926811262648448
def frontNat644 : ℕ := Nat.lor (Nat.shiftLeft frontNat643 64) 288230651180614192
def frontNat645 : ℕ := Nat.lor (Nat.shiftLeft frontNat644 64) 4899937560211488768
def frontW62 : W := ⟨281470681743360, frontNat637, frontNat640, frontNat642, frontNat645, 4398063288320, 0, 4398063288320⟩
def frontNat646 : ℕ := Nat.lor (Nat.shiftLeft 1023 64) 18446744073709551104
def frontNat647 : ℕ := Nat.lor (Nat.shiftLeft frontNat646 64) 549755813759
def frontNat648 : ℕ := Nat.lor (Nat.shiftLeft frontNat647 64) 16512377607352987479
def frontNat649 : ℕ := Nat.lor (Nat.shiftLeft 1017 64) 17563974775070523274
def frontNat650 : ℕ := Nat.lor (Nat.shiftLeft frontNat649 64) 15980221715424639999
def frontNat651 : ℕ := Nat.lor (Nat.shiftLeft frontNat650 64) 8445757138284687187
def frontNat652 : ℕ := Nat.lor (Nat.shiftLeft 6 64) 882769298639028224
def frontNat653 : ℕ := Nat.lor (Nat.shiftLeft frontNat652 64) 18322916352
def frontNat654 : ℕ := Nat.lor (Nat.shiftLeft frontNat653 64) 9224115994199457796
def frontNat655 : ℕ := Nat.lor (Nat.shiftLeft 6 64) 882769298639028618
def frontNat656 : ℕ := Nat.lor (Nat.shiftLeft frontNat655 64) 15980221202314658944
def frontNat657 : ℕ := Nat.lor (Nat.shiftLeft frontNat656 64) 10381611519330615300
def frontW63 : W := ⟨18446744069414649855, frontNat648, frontNat651, frontNat654, frontNat657, 0, 1073741824, 1073741824⟩
def frontNat658 : ℕ := Nat.lor (Nat.shiftLeft 511 64) 18446743523953737856
def frontNat659 : ℕ := Nat.lor (Nat.shiftLeft frontNat658 64) 1934366466356564136
def frontNat660 : ℕ := Nat.lor (Nat.shiftLeft 6 64) 882769298639028341
def frontNat661 : ℕ := Nat.lor (Nat.shiftLeft frontNat660 64) 2466522358284911616
def frontNat662 : ℕ := Nat.lor (Nat.shiftLeft frontNat661 64) 10000986935424864428
def frontNat663 : ℕ := Nat.lor (Nat.shiftLeft 394 64) 15980221183991742592
def frontNat664 : ℕ := Nat.lor (Nat.shiftLeft frontNat663 64) 1157495525131157504
def frontW64 : W := ⟨4294901760, frontNat659, frontNat662, frontNat664, frontNat657, 1073741824, 0, 1073741824⟩
def p18446744073709551615_cert_k0_computed : List St := (p18446744073709551615_root).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 11)
def p18446744073709551615_cert_k0 : List St := [⟨9838263505978427528, 621925732637087840, [frontW0, frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨18085043209519168250, 604478613408319584, [frontW7, frontW1, frontW3, frontW2, frontW4, frontW5, frontW6]⟩, ⟨12297641735351828480, 622493080637282400, [frontW8, frontW1, frontW5, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446650250148948650, 604478682127800416, [frontW9, frontW1, frontW5, frontW2, frontW3, frontW4, frontW6]⟩, ⟨12297829379609722880, 622484283436963936, [frontW10, frontW1, frontW6, frontW2, frontW3, frontW4, frontW5]⟩, ⟨18446744072277895850, 604474281917028448, [frontW11, frontW1, frontW6, frontW2, frontW3, frontW4, frontW5]⟩, ⟨14757170082422194176, 640226004170053728, [frontW12, frontW5, frontW1, frontW3, frontW4, frontW6]⟩, ⟨14757170082422194176, 639940131146569824, [frontW12, frontW2, frontW5, frontW1, frontW3, frontW4, frontW6]⟩, ⟨14757395255531667456, 639935731992762464, [frontW13, frontW2, frontW6, frontW1, frontW3, frontW4, frontW5]⟩, ⟨18446727516610621680, 640507410427283552, [frontW14, frontW3, frontW5, frontW1, frontW2, frontW4, frontW6]⟩, ⟨18446744073456906480, 640503010216511584, [frontW15, frontW3, frontW6, frontW1, frontW2, frontW4, frontW5]⟩, ⟨18446742978492890880, 640507479146764320, [frontW16, frontW5, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446462598732840960, 640503081083476064, [frontW17, frontW5, frontW1, frontW2, frontW3, frontW4]⟩, ⟨18446462598732840960, 640498681946445920, [frontW17, frontW5, frontW6, frontW1, frontW2, frontW3, frontW4]⟩, ⟨18446744073709486080, 640503078935992416, [frontW18, frontW5, frontW6, frontW1, frontW2, frontW3, frontW4]⟩, ⟨6148914691236517205, 622493080637282400, [frontW19, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨6148914691236517205, 604478682127800416, [frontW19, frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨3689348814741910323, 640221606123280480, [frontW20, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨1085102592571150095, 640507410427283552, [frontW21, frontW1, frontW2, frontW4, frontW5, frontW6]⟩, ⟨281470681808895, 640507479146764384, [frontW22, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨281470681808895, 640507479146764384, [frontW22, frontW5, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨4294967295, 640503080009734240, [frontW23, frontW1, frontW2, frontW3, frontW4, frontW5]⟩, ⟨4294967295, 640498680872704096, [frontW23, frontW6, frontW1, frontW2, frontW3, frontW4, frontW5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_k0_eq : p18446744073709551615_cert_k0_computed = p18446744073709551615_cert_k0 := by rfl
def p18446744073709551615_cert_s0_k0_computed : List St := ((p18446744073709551615_cert_k0).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k0 : List St := [⟨17940362863843014904, 621925663917607008, [frontW24, frontW3, frontW1, frontW2, frontW4, frontW5, frontW6]⟩, ⟨17940362863843014904, 621644188940896352, [frontW24, frontW0, frontW3, frontW1, frontW2, frontW4, frontW5, frontW6]⟩, ⟨9838113388281462784, 621644257660377184, [frontW25, frontW5, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446612720724707464, 621925732637087840, [frontW26, frontW5, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446612720724707464, 621644257660377184, [frontW26, frontW0, frontW5, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446744071705233544, 621925731563346016, [frontW27, frontW1, frontW2, frontW3, frontW4, frontW5]⟩, ⟨18446744071705233544, 621644256586635360, [frontW27, frontW0, frontW1, frontW2, frontW3, frontW4, frontW5]⟩, ⟨18446744071705233544, 621921332426315872, [frontW27, frontW6, frontW1, frontW2, frontW3, frontW4, frontW5]⟩, ⟨18446744071705233544, 621639857449605216, [frontW27, frontW0, frontW6, frontW1, frontW2, frontW3, frontW4, frontW5]⟩, ⟨18085043209519168250, 585896866898643040, [frontW7, frontW1, frontW3, frontW0, frontW2, frontW4, frontW5, frontW6]⟩, ⟨12297641735351828480, 603911334127605856, [frontW8, frontW1, frontW5, frontW0, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446650250148948650, 585896935618123872, [frontW9, frontW1, frontW5, frontW0, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446744072277895850, 585892535407351904, [frontW11, frontW1, frontW6, frontW0, frontW2, frontW3, frontW4, frontW5]⟩, ⟨14757170082422194176, 621644257660377184, [frontW12, frontW5, frontW0, frontW1, frontW3, frontW4, frontW6]⟩, ⟨14757395255531667456, 621639858506569824, [frontW13, frontW6, frontW0, frontW1, frontW3, frontW4, frontW5]⟩, ⟨18446727516610621680, 621925663917607008, [frontW14, frontW3, frontW5, frontW0, frontW1, frontW2, frontW4, frontW6]⟩, ⟨18446744073456906480, 621921263706835040, [frontW15, frontW3, frontW6, frontW0, frontW1, frontW2, frontW4, frontW5]⟩, ⟨18446742978492890880, 621925732637087776, [frontW16, frontW5, frontW0, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446462598732840960, 621921334573799520, [frontW17, frontW5, frontW0, frontW1, frontW2, frontW3, frontW4]⟩, ⟨18446744073709486080, 621921332426315872, [frontW18, frontW5, frontW6, frontW0, frontW1, frontW2, frontW3, frontW4]⟩, ⟨8608480567731124087, 621644257660377184, [frontW28, frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k0_eq : p18446744073709551615_cert_s0_k0_computed = p18446744073709551615_cert_s0_k0 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s0_p0 : ((p18446744073709551615_cert_s0_k0).take 20).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s0_p20 : ((p18446744073709551615_cert_s0_k0).drop 20).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s0 : (p18446744073709551615_cert_s0_k0).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k0 (p18446744073709551615_f 10) 20 p18446744073709551615_cert_s0_s0_p0 (p18446744073709551615_cert_s0_s0_p20)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p0 : ((p18446744073709551615_cert_k0).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 17578482808816750842 868261264892800773 p18446744073709551615_M p18446744073709551615_g 8 ((p18446744073709551615_cert_k0).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k0_eq p18446744073709551615_cert_s0_s0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p1 : (((p18446744073709551615_cert_k0).drop 1).take 1).all (p18446744073709551615_f 11) = true := by decide +kernel
def p18446744073709551615_cert_s0_k2_computed : List St := (((p18446744073709551615_cert_k0).drop 2).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k2 : List St := [⟨9838113388281462784, 621925732637087840, [frontW25, frontW2, frontW1, frontW5, frontW3, frontW4, frontW6]⟩, ⟨9838113388281462784, 621925732637087840, [frontW25, frontW8, frontW2, frontW1, frontW5, frontW3, frontW4, frontW6]⟩, ⟨18085032171453214960, 622493011917801568, [frontW29, frontW3, frontW1, frontW5, frontW2, frontW4, frontW6]⟩, ⟨18085032171453214960, 622493011917801568, [frontW29, frontW8, frontW3, frontW1, frontW5, frontW2, frontW4, frontW6]⟩, ⟨18422817605466914560, 622493080637282336, [frontW30, frontW1, frontW5, frontW2, frontW3, frontW6]⟩, ⟨18422817605466914560, 622493080637282336, [frontW30, frontW8, frontW1, frontW5, frontW2, frontW3, frontW6]⟩, ⟨12297641732488560640, 622484283436963936, [frontW31, frontW6, frontW1, frontW5, frontW2, frontW3, frontW4]⟩, ⟨12297641732488560640, 622484283436963936, [frontW31, frontW8, frontW6, frontW1, frontW5, frontW2, frontW3, frontW4]⟩, ⟨18446744072277852160, 622488680426510432, [frontW32, frontW6, frontW1, frontW5, frontW2, frontW3, frontW4]⟩, ⟨18446744072277852160, 622488680426510432, [frontW32, frontW8, frontW6, frontW1, frontW5, frontW2, frontW3, frontW4]⟩, ⟨18446650250148948650, 586464283618318432, [frontW9, frontW1, frontW8, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446650250148948650, 604478682127800416, [frontW9, frontW5, frontW8, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446650250148948650, 586464283618318432, [frontW9, frontW1, frontW5, frontW8, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18085043209519168250, 586464214898837600, [frontW7, frontW1, frontW3, frontW8, frontW5, frontW2, frontW4, frontW6]⟩, ⟨12297829379609722880, 604469884927481952, [frontW10, frontW1, frontW6, frontW8, frontW5, frontW2, frontW3, frontW4]⟩, ⟨18446744072277895850, 586459883407546464, [frontW11, frontW1, frontW6, frontW8, frontW5, frontW2, frontW3, frontW4]⟩, ⟨14757170082422194176, 622211605660571744, [frontW12, frontW5, frontW8, frontW1, frontW3, frontW4, frontW6]⟩, ⟨14757170082422194176, 621925732637087840, [frontW12, frontW5, frontW2, frontW8, frontW1, frontW3, frontW4, frontW6]⟩, ⟨18446727516610621680, 622493011917801568, [frontW14, frontW3, frontW8, frontW1, frontW2, frontW4, frontW6]⟩, ⟨18446727516610621680, 622493011917801568, [frontW14, frontW5, frontW3, frontW8, frontW1, frontW2, frontW4, frontW6]⟩, ⟨18446742978492890880, 622493080637282336, [frontW16, frontW5, frontW8, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446462598732840960, 622488682573994080, [frontW17, frontW5, frontW8, frontW1, frontW2, frontW3, frontW4]⟩, ⟨18446462598732840960, 622484283436963936, [frontW17, frontW5, frontW6, frontW8, frontW1, frontW2, frontW3, frontW4]⟩, ⟨18446744073709486080, 622488680426510432, [frontW18, frontW5, frontW6, frontW8, frontW1, frontW2, frontW3, frontW4]⟩, ⟨14757395255531667456, 621921333483280480, [frontW13, frontW2, frontW6, frontW8, frontW1, frontW5, frontW3, frontW4]⟩, ⟨18446744073456906480, 622488611707029600, [frontW15, frontW3, frontW6, frontW8, frontW1, frontW5, frontW2, frontW4]⟩, ⟨6149102338357723135, 622493080637282400, [frontW33, frontW1, frontW5, frontW2, frontW3, frontW4, frontW6]⟩, ⟨6149102338357723135, 622493080637282400, [frontW33, frontW8, frontW1, frontW5, frontW2, frontW3, frontW4, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k2_eq : p18446744073709551615_cert_s0_k2_computed = p18446744073709551615_cert_s0_k2 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s2_p0 : ((p18446744073709551615_cert_s0_k2).take 16).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s2_p16 : ((p18446744073709551615_cert_s0_k2).drop 16).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s2 : (p18446744073709551615_cert_s0_k2).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k2 (p18446744073709551615_f 10) 16 p18446744073709551615_cert_s0_s2_p0 (p18446744073709551615_cert_s0_s2_p16)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p2 : (((p18446744073709551615_cert_k0).drop 2).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 17578482808816750842 868261264892800773 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 2).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k2_eq p18446744073709551615_cert_s0_s2)
def p18446744073709551615_cert_s0_k3_computed : List St := (((p18446744073709551615_cert_k0).drop 3).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k3 : List St := [⟨14757320200119158920, 604197207151089760, [frontW34, frontW1, frontW5, frontW3, frontW4, frontW6]⟩, ⟨14757320200119158920, 586182808641607776, [frontW34, frontW9, frontW1, frontW5, frontW3, frontW4, frontW6]⟩, ⟨14757320200119158920, 603911334127605856, [frontW34, frontW2, frontW1, frontW5, frontW3, frontW4, frontW6]⟩, ⟨14757320200119158920, 585896935618123872, [frontW34, frontW9, frontW2, frontW1, frontW5, frontW3, frontW4, frontW6]⟩, ⟨18446738554676574970, 586464214898837600, [frontW35, frontW3, frontW1, frontW5, frontW2, frontW4, frontW6]⟩, ⟨18446650245854003200, 604474284064512096, [frontW36, frontW1, frontW5, frontW2, frontW3, frontW4]⟩, ⟨18446650245854003200, 586459885555030112, [frontW36, frontW9, frontW1, frontW5, frontW2, frontW3, frontW4]⟩, ⟨18446650245854003200, 604469884927481952, [frontW36, frontW6, frontW1, frontW5, frontW2, frontW3, frontW4]⟩, ⟨18446650245854003200, 586455486417999968, [frontW36, frontW9, frontW6, frontW1, frontW5, frontW2, frontW3, frontW4]⟩, ⟨18446744073709529770, 586459883407546464, [frontW37, frontW6, frontW1, frontW5, frontW2, frontW3, frontW4]⟩, ⟨18446744072277895850, 586459883407546464, [frontW11, frontW6, frontW9, frontW5, frontW2, frontW3, frontW4]⟩, ⟨18446727516610621680, 604478613408319584, [frontW14, frontW5, frontW3, frontW9, frontW1, frontW2, frontW4, frontW6]⟩, ⟨18446742978492890880, 604478682127800352, [frontW16, frontW5, frontW9, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446744073709486080, 604474281917028448, [frontW18, frontW5, frontW6, frontW9, frontW1, frontW2, frontW3, frontW4]⟩, ⟨18446744073456906480, 604474213197547616, [frontW15, frontW3, frontW6, frontW9, frontW1, frontW5, frontW2, frontW4]⟩, ⟨93823560602965, 586464283618318432, [frontW38, frontW1, frontW5, frontW2, frontW3, frontW4, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k3_eq : p18446744073709551615_cert_s0_k3_computed = p18446744073709551615_cert_s0_k3 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s3_p0 : ((p18446744073709551615_cert_s0_k3).take 15).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s3_p15 : ((p18446744073709551615_cert_s0_k3).drop 15).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s3 : (p18446744073709551615_cert_s0_k3).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k3 (p18446744073709551615_f 10) 15 p18446744073709551615_cert_s0_s3_p0 (p18446744073709551615_cert_s0_s3_p15)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p3 : (((p18446744073709551615_cert_k0).drop 3).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 17578482808816750842 868261264892800773 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 3).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k3_eq p18446744073709551615_cert_s0_s3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p4 : (((p18446744073709551615_cert_k0).drop 4).take 2).all (p18446744073709551615_f 11) = true := by decide +kernel
def p18446744073709551615_cert_s0_k6_computed : List St := (((p18446744073709551615_cert_k0).drop 6).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k6 : List St := [⟨9838113388281462784, 621648655707150432, [frontW25, frontW12, frontW1, frontW5, frontW3, frontW4, frontW6]⟩, ⟨17216886076613765802, 603915732174379104, [frontW39, frontW12, frontW1, frontW5, frontW3, frontW4, frontW6]⟩, ⟨18229710309516177648, 639944460473862240, [frontW40, frontW12, frontW3, frontW5, frontW1, frontW4, frontW6]⟩, ⟨18432387754677305088, 639944529193343008, [frontW41, frontW12, frontW5, frontW1, frontW3, frontW6]⟩, ⟨14757170078986272768, 639654257016313952, [frontW42, frontW12, frontW6, frontW5, frontW1, frontW3, frontW4]⟩, ⟨18446744072850505728, 639940128982571104, [frontW43, frontW12, frontW6, frontW5, frontW1, frontW3, frontW4]⟩, ⟨18446650250148948650, 604197207151089760, [frontW9, frontW5, frontW1, frontW12, frontW3, frontW4, frontW6]⟩, ⟨18446727516610621680, 640225935450572896, [frontW14, frontW5, frontW3, frontW12, frontW1, frontW4, frontW6]⟩, ⟨18446742978492890880, 640226004170053664, [frontW16, frontW5, frontW12, frontW1, frontW3, frontW6]⟩, ⟨18446462598732840960, 640221606106765408, [frontW17, frontW5, frontW12, frontW1, frontW3, frontW4]⟩, ⟨18446462598732840960, 640217206969735264, [frontW17, frontW5, frontW6, frontW12, frontW1, frontW3, frontW4]⟩, ⟨18446744073709486080, 640221603959281760, [frontW18, frontW5, frontW6, frontW12, frontW1, frontW3, frontW4]⟩, ⟨18085043209519168250, 604197138431608928, [frontW7, frontW1, frontW3, frontW12, frontW5, frontW4, frontW6]⟩, ⟨18446744072277895850, 604192806940317792, [frontW11, frontW1, frontW6, frontW12, frontW5, frontW3, frontW4]⟩, ⟨18446744073456906480, 640221535239800928, [frontW15, frontW3, frontW6, frontW12, frontW5, frontW1, frontW4]⟩, ⟨3689573991287357439, 639944529193343072, [frontW44, frontW5, frontW1, frontW3, frontW4, frontW6]⟩, ⟨3689573991287357439, 639663054216632416, [frontW44, frontW12, frontW5, frontW1, frontW3, frontW4, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k6_eq : p18446744073709551615_cert_s0_k6_computed = p18446744073709551615_cert_s0_k6 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s6_p0 : ((p18446744073709551615_cert_s0_k6).take 9).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s6_p9 : (((p18446744073709551615_cert_s0_k6).drop 9).take 6).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s6_p15 : ((p18446744073709551615_cert_s0_k6).drop 15).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s6 : (p18446744073709551615_cert_s0_k6).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k6 (p18446744073709551615_f 10) 9 p18446744073709551615_cert_s0_s6_p0 (all_next p18446744073709551615_cert_s0_k6 (p18446744073709551615_f 10) 9 6 p18446744073709551615_cert_s0_s6_p9 (p18446744073709551615_cert_s0_s6_p15))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p6 : (((p18446744073709551615_cert_k0).drop 6).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 17578482808816750842 868261264892800773 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 6).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k6_eq p18446744073709551615_cert_s0_s6)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p7 : (((p18446744073709551615_cert_k0).drop 7).take 1).all (p18446744073709551615_f 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p8 : (((p18446744073709551615_cert_k0).drop 8).take 1).all (p18446744073709551615_f 11) = true := by decide +kernel
def p18446744073709551615_cert_s0_k9_computed : List St := (((p18446744073709551615_cert_k0).drop 9).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k9 : List St := [⟨12297818344407081120, 622493011917801568, [frontW45, frontW1, frontW3, frontW5, frontW2, frontW4, frontW6]⟩, ⟨12297818344407081120, 622493011917801568, [frontW45, frontW14, frontW1, frontW3, frontW5, frontW2, frontW4, frontW6]⟩, ⟨18446738554676574970, 604478613408319584, [frontW35, frontW1, frontW3, frontW5, frontW2, frontW4, frontW6]⟩, ⟨18446738554676574970, 604478613408319584, [frontW35, frontW14, frontW1, frontW3, frontW5, frontW2, frontW4, frontW6]⟩, ⟨14757382013288497344, 640225935450572896, [frontW46, frontW3, frontW5, frontW1, frontW4, frontW6]⟩, ⟨14757382013288497344, 640225935450572896, [frontW46, frontW14, frontW3, frontW5, frontW1, frontW4, frontW6]⟩, ⟨14757382013288497344, 639940062427088992, [frontW46, frontW2, frontW3, frontW5, frontW1, frontW4, frontW6]⟩, ⟨14757382013288497344, 639940062427088992, [frontW46, frontW14, frontW2, frontW3, frontW5, frontW1, frontW4, frontW6]⟩, ⟨18446727512315658240, 640503012363995232, [frontW47, frontW3, frontW5, frontW1, frontW2, frontW4]⟩, ⟨18446727512315658240, 640503012363995232, [frontW47, frontW14, frontW3, frontW5, frontW1, frontW2, frontW4]⟩, ⟨18446727512315658240, 640498613226965088, [frontW47, frontW6, frontW3, frontW5, frontW1, frontW2, frontW4]⟩, ⟨18446727512315658240, 640498613226965088, [frontW47, frontW14, frontW6, frontW3, frontW5, frontW1, frontW2, frontW4]⟩, ⟨18446744073709547760, 640503010216511584, [frontW48, frontW6, frontW3, frontW5, frontW1, frontW2, frontW4]⟩, ⟨18446744073709547760, 640503010216511584, [frontW48, frontW14, frontW6, frontW3, frontW5, frontW1, frontW2, frontW4]⟩, ⟨18446742978492890880, 640507410427283488, [frontW16, frontW5, frontW14, frontW3, frontW1, frontW2, frontW6]⟩, ⟨18446744073709486080, 640503010216511584, [frontW18, frontW5, frontW6, frontW14, frontW3, frontW1, frontW2, frontW4]⟩, ⟨18446744072277895850, 604474213197547616, [frontW11, frontW1, frontW6, frontW14, frontW3, frontW5, frontW2, frontW4]⟩, ⟨16557098929935, 640507410427283552, [frontW49, frontW3, frontW5, frontW1, frontW2, frontW4, frontW6]⟩, ⟨16557098929935, 640507410427283552, [frontW49, frontW14, frontW3, frontW5, frontW1, frontW2, frontW4, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k9_eq : p18446744073709551615_cert_s0_k9_computed = p18446744073709551615_cert_s0_k9 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s9_p0 : ((p18446744073709551615_cert_s0_k9).take 15).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s9_p15 : ((p18446744073709551615_cert_s0_k9).drop 15).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s9 : (p18446744073709551615_cert_s0_k9).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k9 (p18446744073709551615_f 10) 15 p18446744073709551615_cert_s0_s9_p0 (p18446744073709551615_cert_s0_s9_p15)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p9 : (((p18446744073709551615_cert_k0).drop 9).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 17578482808816750842 868261264892800773 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 9).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k9_eq p18446744073709551615_cert_s0_s9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p10 : (((p18446744073709551615_cert_k0).drop 10).take 1).all (p18446744073709551615_f 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p11 : (((p18446744073709551615_cert_k0).drop 11).take 1).all (p18446744073709551615_f 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p12 : (((p18446744073709551615_cert_k0).drop 12).take 1).all (p18446744073709551615_f 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p13 : (((p18446744073709551615_cert_k0).drop 13).take 2).all (p18446744073709551615_f 11) = true := by decide +kernel
def p18446744073709551615_cert_s0_k15_computed : List St := (((p18446744073709551615_cert_k0).drop 15).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k15 : List St := [⟨4919131752989213764, 585896935618123872, [frontW50, frontW19, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨17723342345328784885, 604478613408319584, [frontW51, frontW19, frontW3, frontW2, frontW4, frontW5, frontW6]⟩, ⟨18398892597513158485, 604478682127800352, [frontW52, frontW19, frontW2, frontW3, frontW5, frontW6]⟩, ⟨6148820867675914240, 586464283618318432, [frontW53, frontW19, frontW5, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446556426588345685, 604478682127800416, [frontW54, frontW19, frontW5, frontW2, frontW3, frontW4, frontW6]⟩, ⟨6148914689804861440, 586455486417999968, [frontW55, frontW19, frontW6, frontW2, frontW3, frontW4, frontW5]⟩, ⟨18446744070846240085, 604474281917028448, [frontW56, frontW19, frontW6, frontW2, frontW3, frontW4, frontW5]⟩, ⟨14757170082422194176, 622211605660571744, [frontW12, frontW5, frontW19, frontW3, frontW4, frontW6]⟩, ⟨14757170082422194176, 621925732637087840, [frontW12, frontW2, frontW5, frontW19, frontW3, frontW4, frontW6]⟩, ⟨14757395255531667456, 621921333483280480, [frontW13, frontW2, frontW6, frontW19, frontW3, frontW4, frontW5]⟩, ⟨18446727516610621680, 622493011917801568, [frontW14, frontW3, frontW5, frontW19, frontW2, frontW4, frontW6]⟩, ⟨18446744073456906480, 622488611707029600, [frontW15, frontW3, frontW6, frontW19, frontW2, frontW4, frontW5]⟩, ⟨18446742978492890880, 622493080637282336, [frontW16, frontW5, frontW19, frontW2, frontW3, frontW6]⟩, ⟨18446462598732840960, 622488682573994080, [frontW17, frontW5, frontW19, frontW2, frontW3, frontW4]⟩, ⟨18446462598732840960, 622484283436963936, [frontW17, frontW5, frontW6, frontW19, frontW2, frontW3, frontW4]⟩, ⟨18446744073709486080, 622488680426510432, [frontW18, frontW5, frontW6, frontW19, frontW2, frontW3, frontW4]⟩, ⟨12297829382473034410, 604478682127800416, [frontW1, frontW2, frontW3, frontW4, frontW5, frontW6]⟩, ⟨12297829382473034410, 586464283618318432, [frontW1, frontW19, frontW2, frontW3, frontW4, frontW5, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k15_eq : p18446744073709551615_cert_s0_k15_computed = p18446744073709551615_cert_s0_k15 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s15_p0 : ((p18446744073709551615_cert_s0_k15).take 7).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s15_p7 : (((p18446744073709551615_cert_s0_k15).drop 7).take 8).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s15_p15 : ((p18446744073709551615_cert_s0_k15).drop 15).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s15 : (p18446744073709551615_cert_s0_k15).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k15 (p18446744073709551615_f 10) 7 p18446744073709551615_cert_s0_s15_p0 (all_next p18446744073709551615_cert_s0_k15 (p18446744073709551615_f 10) 7 8 p18446744073709551615_cert_s0_s15_p7 (p18446744073709551615_cert_s0_s15_p15))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p15 : (((p18446744073709551615_cert_k0).drop 15).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 17578482808816750842 868261264892800773 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 15).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k15_eq p18446744073709551615_cert_s0_s15)
def p18446744073709551615_cert_s0_k16_computed : List St := (((p18446744073709551615_cert_k0).drop 16).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k16 : List St := [⟨4919131752989213764, 585896935618123872, [frontW50, frontW2, frontW1, frontW3, frontW4, frontW5, frontW6]⟩, ⟨17723342345328784885, 604478613408319584, [frontW51, frontW3, frontW1, frontW2, frontW4, frontW5, frontW6]⟩, ⟨17723342345328784885, 586464214898837600, [frontW51, frontW19, frontW3, frontW1, frontW2, frontW4, frontW5, frontW6]⟩, ⟨18398892597513158485, 604478682127800352, [frontW52, frontW1, frontW2, frontW3, frontW5, frontW6]⟩, ⟨18398892597513158485, 586464283618318368, [frontW52, frontW19, frontW1, frontW2, frontW3, frontW5, frontW6]⟩, ⟨6148820867675914240, 586464283618318432, [frontW53, frontW5, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446556426588345685, 604478682127800416, [frontW54, frontW5, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446556426588345685, 586464283618318432, [frontW54, frontW19, frontW5, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨6148914689804861440, 586455486417999968, [frontW55, frontW6, frontW1, frontW2, frontW3, frontW4, frontW5]⟩, ⟨18446744070846240085, 604474281917028448, [frontW56, frontW6, frontW1, frontW2, frontW3, frontW4, frontW5]⟩, ⟨18446744070846240085, 586459883407546464, [frontW56, frontW19, frontW6, frontW1, frontW2, frontW3, frontW4, frontW5]⟩, ⟨9838263505978427528, 603911334127605856, [frontW0, frontW2, frontW19, frontW3, frontW4, frontW5, frontW6]⟩, ⟨9838263505978427528, 585896935618123872, [frontW0, frontW1, frontW2, frontW19, frontW3, frontW4, frontW5, frontW6]⟩, ⟨18085043209519168250, 586464214898837600, [frontW7, frontW3, frontW19, frontW2, frontW4, frontW5, frontW6]⟩, ⟨12297641735351828480, 604478682127800416, [frontW8, frontW5, frontW19, frontW2, frontW3, frontW4, frontW6]⟩, ⟨12297641735351828480, 586464283618318432, [frontW8, frontW1, frontW5, frontW19, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446650250148948650, 586464283618318432, [frontW9, frontW5, frontW19, frontW2, frontW3, frontW4, frontW6]⟩, ⟨12297829379609722880, 604469884927481952, [frontW10, frontW6, frontW19, frontW2, frontW3, frontW4, frontW5]⟩, ⟨12297829379609722880, 586455486417999968, [frontW10, frontW1, frontW6, frontW19, frontW2, frontW3, frontW4, frontW5]⟩, ⟨18446744072277895850, 586459883407546464, [frontW11, frontW6, frontW19, frontW2, frontW3, frontW4, frontW5]⟩, ⟨14757170082422194176, 604197207151089760, [frontW12, frontW5, frontW19, frontW1, frontW3, frontW4, frontW6]⟩, ⟨14757170082422194176, 603911334127605856, [frontW12, frontW2, frontW5, frontW19, frontW1, frontW3, frontW4, frontW6]⟩, ⟨14757395255531667456, 603906934973798496, [frontW13, frontW2, frontW6, frontW19, frontW1, frontW3, frontW4, frontW5]⟩, ⟨18446727516610621680, 604478613408319584, [frontW14, frontW3, frontW5, frontW19, frontW1, frontW2, frontW4, frontW6]⟩, ⟨18446744073456906480, 604474213197547616, [frontW15, frontW3, frontW6, frontW19, frontW1, frontW2, frontW4, frontW5]⟩, ⟨18446742978492890880, 604478682127800352, [frontW16, frontW5, frontW19, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446462598732840960, 604474284064512096, [frontW17, frontW5, frontW19, frontW1, frontW2, frontW3, frontW4]⟩, ⟨18446462598732840960, 604469884927481952, [frontW17, frontW5, frontW6, frontW19, frontW1, frontW2, frontW3, frontW4]⟩, ⟨18446744073709486080, 604474281917028448, [frontW18, frontW5, frontW6, frontW19, frontW1, frontW2, frontW3, frontW4]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k16_eq : p18446744073709551615_cert_s0_k16_computed = p18446744073709551615_cert_s0_k16 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s16_p0 : ((p18446744073709551615_cert_s0_k16).take 11).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s16_p11 : (((p18446744073709551615_cert_s0_k16).drop 11).take 10).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s16_p21 : ((p18446744073709551615_cert_s0_k16).drop 21).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s16 : (p18446744073709551615_cert_s0_k16).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k16 (p18446744073709551615_f 10) 11 p18446744073709551615_cert_s0_s16_p0 (all_next p18446744073709551615_cert_s0_k16 (p18446744073709551615_f 10) 11 10 p18446744073709551615_cert_s0_s16_p11 (p18446744073709551615_cert_s0_s16_p21))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p16 : (((p18446744073709551615_cert_k0).drop 16).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 17578482808816750842 868261264892800773 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 16).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k16_eq p18446744073709551615_cert_s0_s16)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p17 : (((p18446744073709551615_cert_k0).drop 17).take 1).all (p18446744073709551615_f 11) = true := by decide +kernel
def p18446744073709551615_cert_s0_k18_computed : List St := (((p18446744073709551615_cert_k0).drop 18).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k18 : List St := [⟨9838263505978427528, 621925663917607008, [frontW0, frontW1, frontW2, frontW21, frontW4, frontW5, frontW6]⟩, ⟨12297641735351828480, 622493011917801568, [frontW8, frontW1, frontW5, frontW21, frontW2, frontW4, frontW6]⟩, ⟨18446650250148948650, 604478613408319584, [frontW9, frontW1, frontW5, frontW21, frontW2, frontW4, frontW6]⟩, ⟨12297829379609722880, 622484214717483104, [frontW10, frontW1, frontW6, frontW21, frontW2, frontW4, frontW5]⟩, ⟨18446744072277895850, 604474213197547616, [frontW11, frontW1, frontW6, frontW21, frontW2, frontW4, frontW5]⟩, ⟨14757170082422194176, 640225935450572896, [frontW12, frontW5, frontW21, frontW1, frontW4, frontW6]⟩, ⟨14757170082422194176, 639940062427088992, [frontW12, frontW2, frontW5, frontW21, frontW1, frontW4, frontW6]⟩, ⟨14757395255531667456, 639935663273281632, [frontW13, frontW2, frontW6, frontW21, frontW1, frontW4, frontW5]⟩, ⟨18446742978492890880, 640507410427283488, [frontW16, frontW5, frontW21, frontW1, frontW2, frontW6]⟩, ⟨18446462598732840960, 640503012363995232, [frontW17, frontW5, frontW21, frontW1, frontW2, frontW4]⟩, ⟨18446462598732840960, 640498613226965088, [frontW17, frontW5, frontW6, frontW21, frontW1, frontW2, frontW4]⟩, ⟨18446744073709486080, 640503010216511584, [frontW18, frontW5, frontW6, frontW21, frontW1, frontW2, frontW4]⟩, ⟨6148914691236517205, 622493011917801568, [frontW19, frontW21, frontW2, frontW4, frontW5, frontW6]⟩, ⟨6148914691236517205, 604478613408319584, [frontW19, frontW1, frontW21, frontW2, frontW4, frontW5, frontW6]⟩, ⟨3689348814741910323, 640221537403799648, [frontW20, frontW21, frontW1, frontW4, frontW5, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k18_eq : p18446744073709551615_cert_s0_k18_computed = p18446744073709551615_cert_s0_k18 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s18_p0 : ((p18446744073709551615_cert_s0_k18).take 12).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s18_p12 : ((p18446744073709551615_cert_s0_k18).drop 12).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s18 : (p18446744073709551615_cert_s0_k18).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k18 (p18446744073709551615_f 10) 12 p18446744073709551615_cert_s0_s18_p0 (p18446744073709551615_cert_s0_s18_p12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p18 : (((p18446744073709551615_cert_k0).drop 18).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 17578482808816750842 868261264892800773 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 18).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k18_eq p18446744073709551615_cert_s0_s18)
def p18446744073709551615_cert_s0_k19_computed : List St := (((p18446744073709551615_cert_k0).drop 19).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k19 : List St := [⟨187647121205930, 622493080637282400, [frontW57, frontW22, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨12297923206033637375, 604478682127800416, [frontW58, frontW22, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨225176545447116, 639940131146569824, [frontW59, frontW22, frontW2, frontW1, frontW3, frontW4, frontW6]⟩, ⟨14757451553104003071, 640503081099991136, [frontW60, frontW22, frontW1, frontW3, frontW4, frontW6]⟩, ⟨17361658038237331455, 640507410427283552, [frontW61, frontW22, frontW3, frontW1, frontW2, frontW4, frontW6]⟩, ⟨281470681743360, 640498681946445920, [frontW62, frontW22, frontW6, frontW1, frontW2, frontW3, frontW4]⟩, ⟨18446744069414649855, 640507478073022560, [frontW63, frontW22, frontW1, frontW2, frontW3, frontW4]⟩, ⟨18446744069414649855, 640503078935992416, [frontW63, frontW22, frontW6, frontW1, frontW2, frontW3, frontW4]⟩, ⟨9838263505978427528, 621925732637087840, [frontW0, frontW1, frontW2, frontW22, frontW3, frontW4, frontW6]⟩, ⟨18085043209519168250, 604478613408319584, [frontW7, frontW1, frontW3, frontW22, frontW2, frontW4, frontW6]⟩, ⟨12297829379609722880, 622484283436963936, [frontW10, frontW1, frontW6, frontW22, frontW2, frontW3, frontW4]⟩, ⟨18446744072277895850, 604474281917028448, [frontW11, frontW1, frontW6, frontW22, frontW2, frontW3, frontW4]⟩, ⟨14757395255531667456, 639935731992762464, [frontW13, frontW2, frontW6, frontW22, frontW1, frontW3, frontW4]⟩, ⟨18446744073456906480, 640503010216511584, [frontW15, frontW3, frontW6, frontW22, frontW1, frontW2, frontW4]⟩, ⟨18446462603027742720, 640507479146764384, [frontW5, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446462603027742720, 640507479146764384, [frontW5, frontW22, frontW1, frontW2, frontW3, frontW4, frontW6]⟩, ⟨6148914691236517205, 622493080637282400, [frontW19, frontW22, frontW2, frontW3, frontW4, frontW6]⟩, ⟨6148914691236517205, 604478682127800416, [frontW19, frontW1, frontW22, frontW2, frontW3, frontW4, frontW6]⟩, ⟨3689348814741910323, 640221606123280480, [frontW20, frontW22, frontW1, frontW3, frontW4, frontW6]⟩, ⟨1085102592571150095, 640507410427283552, [frontW21, frontW22, frontW1, frontW2, frontW4, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k19_eq : p18446744073709551615_cert_s0_k19_computed = p18446744073709551615_cert_s0_k19 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s19_p0 : ((p18446744073709551615_cert_s0_k19).take 9).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s19_p9 : (((p18446744073709551615_cert_s0_k19).drop 9).take 7).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s19_p16 : ((p18446744073709551615_cert_s0_k19).drop 16).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s19 : (p18446744073709551615_cert_s0_k19).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k19 (p18446744073709551615_f 10) 9 p18446744073709551615_cert_s0_s19_p0 (all_next p18446744073709551615_cert_s0_k19 (p18446744073709551615_f 10) 9 7 p18446744073709551615_cert_s0_s19_p9 (p18446744073709551615_cert_s0_s19_p16))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p19 : (((p18446744073709551615_cert_k0).drop 19).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 17578482808816750842 868261264892800773 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 19).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k19_eq p18446744073709551615_cert_s0_s19)
def p18446744073709551615_cert_s0_k20_computed : List St := (((p18446744073709551615_cert_k0).drop 20).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k20 : List St := [⟨187647121205930, 622493080637282400, [frontW57, frontW1, frontW5, frontW2, frontW3, frontW4, frontW6]⟩, ⟨187647121205930, 622493080637282400, [frontW57, frontW22, frontW1, frontW5, frontW2, frontW3, frontW4, frontW6]⟩, ⟨12297923206033637375, 604478682127800416, [frontW58, frontW1, frontW5, frontW2, frontW3, frontW4, frontW6]⟩, ⟨12297923206033637375, 604478682127800416, [frontW58, frontW22, frontW1, frontW5, frontW2, frontW3, frontW4, frontW6]⟩, ⟨225176545447116, 639940131146569824, [frontW59, frontW2, frontW5, frontW1, frontW3, frontW4, frontW6]⟩, ⟨225176545447116, 639940131146569824, [frontW59, frontW22, frontW2, frontW5, frontW1, frontW3, frontW4, frontW6]⟩, ⟨14757451553104003071, 640503081099991136, [frontW60, frontW5, frontW1, frontW3, frontW4, frontW6]⟩, ⟨14757451553104003071, 640503081099991136, [frontW60, frontW22, frontW5, frontW1, frontW3, frontW4, frontW6]⟩, ⟨17361658038237331455, 640507410427283552, [frontW61, frontW3, frontW5, frontW1, frontW2, frontW4, frontW6]⟩, ⟨17361658038237331455, 640507410427283552, [frontW61, frontW22, frontW3, frontW5, frontW1, frontW2, frontW4, frontW6]⟩, ⟨281470681743360, 640498681946445920, [frontW62, frontW6, frontW5, frontW1, frontW2, frontW3, frontW4]⟩, ⟨281470681743360, 640498681946445920, [frontW62, frontW22, frontW6, frontW5, frontW1, frontW2, frontW3, frontW4]⟩, ⟨18446744069414649855, 640507478073022560, [frontW63, frontW5, frontW1, frontW2, frontW3, frontW4]⟩, ⟨18446744069414649855, 640507478073022560, [frontW63, frontW22, frontW5, frontW1, frontW2, frontW3, frontW4]⟩, ⟨18446744069414649855, 640503078935992416, [frontW63, frontW6, frontW5, frontW1, frontW2, frontW3, frontW4]⟩, ⟨18446744069414649855, 640503078935992416, [frontW63, frontW22, frontW6, frontW5, frontW1, frontW2, frontW3, frontW4]⟩, ⟨12297641735351828480, 622493080637282400, [frontW8, frontW1, frontW22, frontW2, frontW3, frontW4, frontW6]⟩, ⟨12297641735351828480, 622493080637282400, [frontW8, frontW5, frontW1, frontW22, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446650250148948650, 604478682127800416, [frontW9, frontW1, frontW22, frontW2, frontW3, frontW4, frontW6]⟩, ⟨18446650250148948650, 604478682127800416, [frontW9, frontW5, frontW1, frontW22, frontW2, frontW3, frontW4, frontW6]⟩, ⟨14757170082422194176, 640226004170053728, [frontW12, frontW22, frontW1, frontW3, frontW4, frontW6]⟩, ⟨14757170082422194176, 640226004170053728, [frontW12, frontW5, frontW22, frontW1, frontW3, frontW4, frontW6]⟩, ⟨14757170082422194176, 639940131146569824, [frontW12, frontW2, frontW22, frontW1, frontW3, frontW4, frontW6]⟩, ⟨14757170082422194176, 639940131146569824, [frontW12, frontW5, frontW2, frontW22, frontW1, frontW3, frontW4, frontW6]⟩, ⟨18446727516610621680, 640507410427283552, [frontW14, frontW3, frontW22, frontW1, frontW2, frontW4, frontW6]⟩, ⟨18446727516610621680, 640507410427283552, [frontW14, frontW5, frontW3, frontW22, frontW1, frontW2, frontW4, frontW6]⟩, ⟨18446742978492890880, 640507479146764320, [frontW16, frontW22, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446742978492890880, 640507479146764320, [frontW16, frontW5, frontW22, frontW1, frontW2, frontW3, frontW6]⟩, ⟨18446462598732840960, 640503081083476064, [frontW17, frontW22, frontW1, frontW2, frontW3, frontW4]⟩, ⟨18446462598732840960, 640503081083476064, [frontW17, frontW5, frontW22, frontW1, frontW2, frontW3, frontW4]⟩, ⟨18446462598732840960, 640498681946445920, [frontW17, frontW6, frontW22, frontW1, frontW2, frontW3, frontW4]⟩, ⟨18446462598732840960, 640498681946445920, [frontW17, frontW5, frontW6, frontW22, frontW1, frontW2, frontW3, frontW4]⟩, ⟨18446744073709486080, 640503078935992416, [frontW18, frontW6, frontW22, frontW1, frontW2, frontW3, frontW4]⟩, ⟨18446744073709486080, 640503078935992416, [frontW18, frontW5, frontW6, frontW22, frontW1, frontW2, frontW3, frontW4]⟩, ⟨9838263505978427528, 621925732637087840, [frontW0, frontW1, frontW2, frontW22, frontW5, frontW3, frontW4, frontW6]⟩, ⟨18085043209519168250, 604478613408319584, [frontW7, frontW1, frontW3, frontW22, frontW5, frontW2, frontW4, frontW6]⟩, ⟨12297829379609722880, 622484283436963936, [frontW10, frontW1, frontW6, frontW22, frontW5, frontW2, frontW3, frontW4]⟩, ⟨18446744072277895850, 604474281917028448, [frontW11, frontW1, frontW6, frontW22, frontW5, frontW2, frontW3, frontW4]⟩, ⟨14757395255531667456, 639935731992762464, [frontW13, frontW2, frontW6, frontW22, frontW5, frontW1, frontW3, frontW4]⟩, ⟨18446744073456906480, 640503010216511584, [frontW15, frontW3, frontW6, frontW22, frontW5, frontW1, frontW2, frontW4]⟩, ⟨6148914691236517205, 622493080637282400, [frontW19, frontW22, frontW5, frontW2, frontW3, frontW4, frontW6]⟩, ⟨6148914691236517205, 604478682127800416, [frontW19, frontW1, frontW22, frontW5, frontW2, frontW3, frontW4, frontW6]⟩, ⟨3689348814741910323, 640221606123280480, [frontW20, frontW22, frontW5, frontW1, frontW3, frontW4, frontW6]⟩, ⟨1085102592571150095, 640507410427283552, [frontW21, frontW22, frontW5, frontW1, frontW2, frontW4, frontW6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k20_eq : p18446744073709551615_cert_s0_k20_computed = p18446744073709551615_cert_s0_k20 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s20_p0 : ((p18446744073709551615_cert_s0_k20).take 3).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s20_p3 : (((p18446744073709551615_cert_s0_k20).drop 3).take 6).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s20_p9 : (((p18446744073709551615_cert_s0_k20).drop 9).take 9).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s20_p18 : (((p18446744073709551615_cert_s0_k20).drop 18).take 3).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s20_p21 : (((p18446744073709551615_cert_s0_k20).drop 21).take 5).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s20_p26 : (((p18446744073709551615_cert_s0_k20).drop 26).take 4).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s20_p30 : (((p18446744073709551615_cert_s0_k20).drop 30).take 10).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s20_p40 : (((p18446744073709551615_cert_s0_k20).drop 40).take 1).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s20_p41 : (((p18446744073709551615_cert_s0_k20).drop 41).take 2).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s20_p43 : ((p18446744073709551615_cert_s0_k20).drop 43).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s20 : (p18446744073709551615_cert_s0_k20).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k20 (p18446744073709551615_f 10) 3 p18446744073709551615_cert_s0_s20_p0 (all_next p18446744073709551615_cert_s0_k20 (p18446744073709551615_f 10) 3 6 p18446744073709551615_cert_s0_s20_p3 (all_next p18446744073709551615_cert_s0_k20 (p18446744073709551615_f 10) 9 9 p18446744073709551615_cert_s0_s20_p9 (all_next p18446744073709551615_cert_s0_k20 (p18446744073709551615_f 10) 18 3 p18446744073709551615_cert_s0_s20_p18 (all_next p18446744073709551615_cert_s0_k20 (p18446744073709551615_f 10) 21 5 p18446744073709551615_cert_s0_s20_p21 (all_next p18446744073709551615_cert_s0_k20 (p18446744073709551615_f 10) 26 4 p18446744073709551615_cert_s0_s20_p26 (all_next p18446744073709551615_cert_s0_k20 (p18446744073709551615_f 10) 30 10 p18446744073709551615_cert_s0_s20_p30 (all_next p18446744073709551615_cert_s0_k20 (p18446744073709551615_f 10) 40 1 p18446744073709551615_cert_s0_s20_p40 (all_next p18446744073709551615_cert_s0_k20 (p18446744073709551615_f 10) 41 2 p18446744073709551615_cert_s0_s20_p41 (p18446744073709551615_cert_s0_s20_p43)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p20 : (((p18446744073709551615_cert_k0).drop 20).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 17578482808816750842 868261264892800773 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 20).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k20_eq p18446744073709551615_cert_s0_s20)
def p18446744073709551615_cert_s0_k21_computed : List St := (((p18446744073709551615_cert_k0).drop 21).take 1).flatMap (kidsL 18446744073709551615 p18446744073709551615_M p18446744073709551615_g 10)
def p18446744073709551615_cert_s0_k21 : List St := [⟨4294901760, 640503078935992416, [frontW64, frontW5, frontW1, frontW2, frontW3, frontW4]⟩, ⟨9838263505978427528, 621921333500057696, [frontW0, frontW1, frontW2, frontW23, frontW3, frontW4, frontW5]⟩, ⟨18085043209519168250, 604474214271289440, [frontW7, frontW1, frontW3, frontW23, frontW2, frontW4, frontW5]⟩, ⟨12297641735351828480, 622488681500252256, [frontW8, frontW1, frontW5, frontW23, frontW2, frontW3, frontW4]⟩, ⟨18446650250148948650, 604474282990770272, [frontW9, frontW1, frontW5, frontW23, frontW2, frontW3, frontW4]⟩, ⟨14757170082422194176, 640221605033023584, [frontW12, frontW5, frontW23, frontW1, frontW3, frontW4]⟩, ⟨14757170082422194176, 639935732009539680, [frontW12, frontW2, frontW5, frontW23, frontW1, frontW3, frontW4]⟩, ⟨18446727516610621680, 640503011290253408, [frontW14, frontW3, frontW5, frontW23, frontW1, frontW2, frontW4]⟩, ⟨18446742978492890880, 640503080009734176, [frontW16, frontW5, frontW23, frontW1, frontW2, frontW3]⟩, ⟨18446744069414584320, 640498680872704096, [frontW6, frontW1, frontW2, frontW3, frontW4, frontW5]⟩, ⟨6148914691236517205, 622488681500252256, [frontW19, frontW23, frontW2, frontW3, frontW4, frontW5]⟩, ⟨6148914691236517205, 604474282990770272, [frontW19, frontW1, frontW23, frontW2, frontW3, frontW4, frontW5]⟩, ⟨3689348814741910323, 640217206986250336, [frontW20, frontW23, frontW1, frontW3, frontW4, frontW5]⟩, ⟨1085102592571150095, 640503011290253408, [frontW21, frontW23, frontW1, frontW2, frontW4, frontW5]⟩, ⟨281470681808895, 640503080009734240, [frontW22, frontW23, frontW1, frontW2, frontW3, frontW4]⟩, ⟨281470681808895, 640503080009734240, [frontW22, frontW5, frontW23, frontW1, frontW2, frontW3, frontW4]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_k21_eq : p18446744073709551615_cert_s0_k21_computed = p18446744073709551615_cert_s0_k21 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s21_p0 : ((p18446744073709551615_cert_s0_k21).take 10).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s21_p10 : (((p18446744073709551615_cert_s0_k21).drop 10).take 5).all (p18446744073709551615_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_s21_p15 : ((p18446744073709551615_cert_s0_k21).drop 15).all (p18446744073709551615_f 10) = true := by decide +kernel
lemma p18446744073709551615_cert_s0_s21 : (p18446744073709551615_cert_s0_k21).all (p18446744073709551615_f 10) = true :=
  all_first p18446744073709551615_cert_s0_k21 (p18446744073709551615_f 10) 10 p18446744073709551615_cert_s0_s21_p0 (all_next p18446744073709551615_cert_s0_k21 (p18446744073709551615_f 10) 10 5 p18446744073709551615_cert_s0_s21_p10 (p18446744073709551615_cert_s0_s21_p15))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p21 : (((p18446744073709551615_cert_k0).drop 21).take 1).all (p18446744073709551615_f 11) = true :=
  expand_refute 18446744073709551615 17578482808816750842 868261264892800773 p18446744073709551615_M p18446744073709551615_g 8 (((p18446744073709551615_cert_k0).drop 21).take 1) (by decide +kernel) (frontAll p18446744073709551615_cert_s0_k21_eq p18446744073709551615_cert_s0_s21)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_s0_p22 : ((p18446744073709551615_cert_k0).drop 22).all (p18446744073709551615_f 11) = true := by decide +kernel
lemma p18446744073709551615_cert_s0 : (p18446744073709551615_cert_k0).all (p18446744073709551615_f 11) = true :=
  all_first p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 1 p18446744073709551615_cert_s0_p0 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 1 1 p18446744073709551615_cert_s0_p1 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 2 1 p18446744073709551615_cert_s0_p2 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 3 1 p18446744073709551615_cert_s0_p3 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 4 2 p18446744073709551615_cert_s0_p4 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 6 1 p18446744073709551615_cert_s0_p6 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 7 1 p18446744073709551615_cert_s0_p7 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 8 1 p18446744073709551615_cert_s0_p8 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 9 1 p18446744073709551615_cert_s0_p9 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 10 1 p18446744073709551615_cert_s0_p10 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 11 1 p18446744073709551615_cert_s0_p11 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 12 1 p18446744073709551615_cert_s0_p12 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 13 2 p18446744073709551615_cert_s0_p13 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 15 1 p18446744073709551615_cert_s0_p15 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 16 1 p18446744073709551615_cert_s0_p16 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 17 1 p18446744073709551615_cert_s0_p17 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 18 1 p18446744073709551615_cert_s0_p18 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 19 1 p18446744073709551615_cert_s0_p19 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 20 1 p18446744073709551615_cert_s0_p20 (all_next p18446744073709551615_cert_k0 (p18446744073709551615_f 11) 21 1 p18446744073709551615_cert_s0_p21 (p18446744073709551615_cert_s0_p22))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18446744073709551615_cert_p0 : (p18446744073709551615_root).all (p18446744073709551615_f 12) = true :=
  expand_refute 18446744073709551615 17578482808816750842 868261264892800773 p18446744073709551615_M p18446744073709551615_g 9 (p18446744073709551615_root) (by decide +kernel) (frontAll p18446744073709551615_cert_k0_eq p18446744073709551615_cert_s0)
lemma p18446744073709551615_cert : (p18446744073709551615_root).all (p18446744073709551615_f 12) = true :=
  p18446744073709551615_cert_p0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma main_refute : SubRefute 18446744073709551615 12 :=
  prove_submat (M := 18446744073709551615) (target := 17578482808816750842) (ngoal := 868261264892800773) (m60 := p18446744073709551615_M) (guard := p18446744073709551615_g) (binit := p18446744073709551615_b) (K := 12) (lanes := p18446744073709551615_L) (inpw := p18446744073709551615_I) (by decide +kernel) (ball_cons node71777214294589695 (ball_cons node18374966859414961920 (ball_cons node1085102592571150095 (ball_cons node14757395258967641292 (ball_cons node4294967295 (ball_cons node18446744069414584320 (ball_cons node4222189076152335 (ball_cons node3435973836 (ball_cons node3689348814741910323 (ball_cons node12297829382473034410 ball_nil)))))))))) p18446744073709551615_cert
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
end PEqualNP.Outside.V_meta_127295__k13.Coach007_V_meta_127671
namespace PEqualNP.Outside.V_meta_127295__k13.Proof
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [1, 11]⟩, ⟨.not, [10]⟩, ⟨.or, [13, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [15, 8]⟩, ⟨.or, [16, 2]⟩, ⟨.and, [17, 14]⟩], 18⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578482808816750842 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness, by simp [FanInTwo, witness], by decide, by decide +kernel⟩
end PEqualNP.Outside.V_meta_127295__k13.Proof

theorem PEqualNP.Outside.V_meta_127295__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578482808816750842 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578482808816750842 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127295__k13.Proof.upper, PEqualNP.Outside.V_meta_127295__k13.Coach007_V_meta_127671.lower⟩
