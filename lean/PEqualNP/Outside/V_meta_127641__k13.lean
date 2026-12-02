import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127641__k13.Coach007_V_meta_127671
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

def sampleMask : List ℕ := [0, 48, 0, 524452, 0, 0, 0, 0, 0, 288, 0, 134218752, 1297, 288, 1073742848, 2147483776, 257, 2621440, 71827460, 0, 6291472, 0, 0, 0, 67110144, 2621440, 0, 0, 2097152, 2149580800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def basePairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  let all := originalPairs M target cells
  if M = 4294967295 then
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
  if M = 4294967295 then [(1,5), (17,21), (20,21), (16,21), (1,21), (1,5), (3,7), (1,7), (1,5), (1,0), (1,5), (18,2), (3,2), (12,4), (9,8), (1,8), (12,4), (18,19), (9,8), (16,0), (12,8), (24,26), (18,22), (14,10), (20,22), (3,19), (12,4), (9,8), (18,26), (28,30), (17,21), (1,4), (11,10), (17,19), (3,19), (29,21), (29,5), (29,21), (29,21), (29,21), (29,21), (13,5), (15,7), (15,7), (15,5), (28,0), (28,5), (3,2), (18,2), (20,4), (12,8), (24,8), (20,4), (17,19), (24,8), (1,0), (24,8), (18,26), (20,22), (11,10), (18,22), (18,19), (20,4), (12,8), (24,26), (14,30), (20,21), (20,4), (14,10), (18,19), (18,19), (17,21), (29,31), (29,31), (29,31), (29,31), (29,31), (13,31), (15,31), (15,31), (15,31), (28,30), (28,30), (3,7), (18,22), (20,23), (12,30), (24,30), (20,22), (17,21), (24,26), (1,5), (24,26), (18,19), (20,21), (11,27), (18,26), (18,26), (20,21), (12,4), (24,8), (14,10), (20,4), (20,22), (14,30), (18,26), (18,22), (17,19)] else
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

def layout4294967295 : ChainLayout := ⟨36, 68719476735, [⟨1, 5, 29, 31⟩, ⟨17, 21, 29, 31⟩, ⟨20, 21, 29, 31⟩, ⟨16, 21, 29, 31⟩, ⟨1, 21, 29, 31⟩, ⟨1, 5, 13, 31⟩, ⟨3, 7, 15, 31⟩, ⟨1, 7, 15, 31⟩, ⟨1, 5, 15, 31⟩, ⟨1, 0, 28, 30⟩, ⟨1, 5, 28, 30⟩, ⟨18, 2, 3, 7⟩, ⟨3, 2, 18, 22⟩, ⟨12, 4, 20, 23⟩, ⟨9, 8, 12, 30⟩, ⟨1, 8, 24, 30⟩, ⟨12, 4, 20, 22⟩, ⟨18, 19, 17, 21⟩, ⟨9, 8, 24, 26⟩, ⟨16, 0, 1, 5⟩, ⟨12, 8, 24, 26⟩, ⟨24, 26, 18, 19⟩, ⟨18, 22, 20, 21⟩, ⟨14, 10, 11, 27⟩, ⟨20, 22, 18, 26⟩, ⟨3, 19, 18, 26⟩, ⟨12, 4, 20, 21⟩, ⟨9, 8, 12, 4⟩, ⟨18, 26, 24, 8⟩, ⟨28, 30, 14, 10⟩, ⟨17, 21, 20, 4⟩, ⟨1, 4, 20, 22⟩, ⟨11, 10, 14, 30⟩, ⟨17, 19, 18, 26⟩, ⟨3, 19, 18, 22⟩, ⟨29, 21, 17, 19⟩]⟩

def layouts (M : ℕ) : Option ChainLayout :=
  if M = 4294967295 then some layout4294967295 else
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

def NM : ℕ := 32
def CELL_FULL : ℕ := 4294967295
def TARGET_FULL : ℕ := 857209354

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def f (x : Fin 5 → Bool) : Bool := (857209354 : ℕ).testBit (tableIndex x)

def allCells : List (Fin 5 → Bool) := (List.range 32).map (fun r i => r.testBit i.val)
def oneRow (p : Fin 5 → Bool) : List Bool := List.ofFn p
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [2863311530, 3435973836, 4042322160, 4278255360, 4294901760]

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
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 5 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 5).all (fun i =>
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
lemma node1145324612 : SubRefute 1145324612 5 :=
  prove_node (M := 1145324612) (target := 278528) (ngoal := 1145046084) (m60 := (2 ^ 12 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node13369548 : SubRefute 13369548 4 :=
  prove_node (M := 13369548) (target := 262152) (ngoal := 13107396) (m60 := (2 ^ 12 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node202116108 : SubRefute 202116108 4 :=
  prove_node (M := 202116108) (target := 264200) (ngoal := 201851908) (m60 := (2 ^ 15 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node52428 : SubRefute 52428 3 :=
  prove_node (M := 52428) (target := 51208) (ngoal := 1220) (m60 := (2 ^ 16 - 1)) (guard := packedGuard 0) (binit := packedBInit 3 []) (K := 3) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node786444 : SubRefute 786444 3 :=
  prove_node (M := 786444) (target := 262152) (ngoal := 524292) (m60 := (2 ^ 4 - 1)) (guard := packedGuard 0) (binit := packedBInit 3 []) (K := 3) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node2290649224 : SubRefute 2290649224 3 :=
  prove_node (M := 2290649224) (target := 34824) (ngoal := 2290614400) (m60 := (2 ^ 15 - 1)) (guard := packedGuard 0) (binit := packedBInit 3 []) (K := 3) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node3435921408 : SubRefute 3435921408 2 :=
  prove_node (M := 3435921408) (target := 262144) (ngoal := 3435659264) (m60 := (2 ^ 7 - 1)) (guard := packedGuard 0) (binit := packedBInit 2 []) (K := 2) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node3422604288 : SubRefute 3422604288 2 :=
  prove_node (M := 3422604288) (target := 51200) (ngoal := 3422553088) (m60 := (2 ^ 15 - 1)) (guard := packedGuard 0) (binit := packedBInit 2 []) (K := 2) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node3435973836 : SubRefute 3435973836 8 :=
  prove_node (M := 3435973836) (target := 313352) (ngoal := 3435660484) (m60 := (2 ^ 55 - 1)) (guard := packedGuard 8) (binit := packedBInit 8 [(1145324612, 6), (13369548, 5), (202116108, 5), (52428, 4), (786444, 4), (2290649224, 4), (3435921408, 3), (3422604288, 3)]) (K := 8) (lanes := [(1145324612, 6), (13369548, 5), (202116108, 5), (52428, 4), (786444, 4), (2290649224, 4), (3435921408, 3), (3422604288, 3)]) (ball_cons node1145324612 (ball_cons node13369548 (ball_cons node202116108 (ball_cons node52428 (ball_cons node786444 (ball_cons node2290649224 (ball_cons node3435921408 (ball_cons node3422604288 ball_nil)))))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node16711935 : SubRefute 16711935 7 :=
  prove_node (M := 16711935) (target := 1507338) (ngoal := 15204597) (m60 := (2 ^ 60 - 1)) (guard := packedGuard 0) (binit := packedBInit 7 []) (K := 7) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node16711680 : SubRefute 16711680 4 :=
  prove_node (M := 16711680) (target := 1507328) (ngoal := 15204352) (m60 := (2 ^ 16 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node4042260480 : SubRefute 4042260480 3 :=
  prove_node (M := 4042260480) (target := 806354944) (ngoal := 3235905536) (m60 := (2 ^ 15 - 1)) (guard := packedGuard 0) (binit := packedBInit 3 []) (K := 3) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node2863267840 : SubRefute 2863267840 3 :=
  prove_node (M := 2863267840) (target := 570556416) (ngoal := 2292711424) (m60 := (2 ^ 15 - 1)) (guard := packedGuard 0) (binit := packedBInit 3 []) (K := 3) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node252641280 : SubRefute 252641280 2 :=
  prove_node (M := 252641280) (target := 50790400) (ngoal := 201850880) (m60 := (2 ^ 15 - 1)) (guard := packedGuard 0) (binit := packedBInit 2 []) (K := 2) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node858980352 : SubRefute 858980352 2 :=
  prove_node (M := 858980352) (target := 856883200) (ngoal := 2097152) (m60 := (2 ^ 7 - 1)) (guard := packedGuard 0) (binit := packedBInit 2 []) (K := 2) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node4294901760 : SubRefute 4294901760 7 :=
  prove_node (M := 4294901760) (target := 857145344) (ngoal := 3437756416) (m60 := (2 ^ 64 - 1)) (guard := packedGuard 5) (binit := packedBInit 7 [(16711680, 5), (4042260480, 4), (2863267840, 4), (252641280, 3), (858980352, 3)]) (K := 7) (lanes := [(16711680, 5), (4042260480, 4), (2863267840, 4), (252641280, 3), (858980352, 3)]) (ball_cons node16711680 (ball_cons node4042260480 (ball_cons node2863267840 (ball_cons node252641280 (ball_cons node858980352 ball_nil))))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node858993459 : SubRefute 858993459 5 :=
  prove_node (M := 858993459) (target := 856896002) (ngoal := 2097457) (m60 := (2 ^ 55 - 1)) (guard := packedGuard 0) (binit := packedBInit 5 []) (K := 5) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node4278255360 : SubRefute 4278255360 4 :=
  prove_node (M := 4278255360) (target := 855702016) (ngoal := 3422553344) (m60 := (2 ^ 60 - 1)) (guard := packedGuard 0) (binit := packedBInit 4 []) (K := 4) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node251662080 : SubRefute 251662080 3 :=
  prove_node (M := 251662080) (target := 50334208) (ngoal := 201327872) (m60 := (2 ^ 16 - 1)) (guard := packedGuard 0) (binit := packedBInit 3 []) (K := 3) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node13107 : SubRefute 13107 3 :=
  prove_node (M := 13107) (target := 12802) (ngoal := 305) (m60 := (2 ^ 16 - 1)) (guard := packedGuard 0) (binit := packedBInit 3 []) (K := 3) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node3342387 : SubRefute 3342387 3 :=
  prove_node (M := 3342387) (target := 1245186) (ngoal := 2097201) (m60 := (2 ^ 16 - 1)) (guard := packedGuard 0) (binit := packedBInit 3 []) (K := 3) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node1426085120 : SubRefute 1426085120 3 :=
  prove_node (M := 1426085120) (target := 285233152) (ngoal := 1140851968) (m60 := (2 ^ 16 - 1)) (guard := packedGuard 0) (binit := packedBInit 3 []) (K := 3) (lanes := []) ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma node1347440720 : SubRefute 1347440720 3 :=
  prove_node (M := 1347440720) (target := 269504512) (ngoal := 1077936208) (m60 := (2 ^ 16 - 1)) (guard := packedGuard 0) (binit := packedBInit 3 []) (K := 3) (lanes := []) ball_nil (by decide +kernel)

def p4294967295_L : List (ℕ × ℕ) := [(3435973836, 9), (16711935, 8), (4294901760, 8), (858993459, 6), (1145324612, 6), (4278255360, 5), (13369548, 5), (202116108, 5), (16711680, 5), (251662080, 4), (13107, 4), (3342387, 4), (52428, 4), (1426085120, 4), (1347440720, 4), (786444, 4), (4042260480, 4), (2863267840, 4), (2290649224, 4)]
def p4294967295_M : ℕ := 2 ^ 148 - 1
def p4294967295_g : ℕ := (Nat.lor (Nat.shiftLeft 571885666967682 64) 585610922974906400)
def p4294967295_b : ℕ := (Nat.lor (Nat.shiftLeft 696985656616862 64) 8783877901773060322)
def p4294967295_w0 : ℕ := Nat.lor (Nat.shiftLeft 966668 64) 14717754788469669760
def p4294967295_w1 : ℕ := Nat.lor (Nat.shiftLeft p4294967295_w0 64) 621672669531920371
def p4294967295_w2 : ℕ := Nat.lor (Nat.shiftLeft 508460 64) 14134450694587547620
def p4294967295_w3 : ℕ := Nat.lor (Nat.shiftLeft p4294967295_w2 64) 2314955754102195711
def p4294967295_w4 : ℕ := Nat.lor (Nat.shiftLeft 524288 64) 583304112674701312
def p4294967295_w5 : ℕ := Nat.lor (Nat.shiftLeft p4294967295_w4 64) 612630293387727360
def p4294967295_w6 : ℕ := Nat.lor (Nat.shiftLeft 590368 64) 583304131467280484
def p4294967295_w7 : ℕ := Nat.lor (Nat.shiftLeft p4294967295_w6 64) 2918543671345730060
def p4294967295_w8 : ℕ := Nat.lor (Nat.shiftLeft 1064960 64) 16777216
def p4294967295_w9 : ℕ := Nat.lor (Nat.shiftLeft 17867063951360 64) 0
def p4294967295_w10 : ℕ := Nat.lor (Nat.shiftLeft 17867065016320 64) 16777216
def p4294967295_w11 : ℕ := Nat.lor (Nat.shiftLeft 240 64) 17308396748738773106
def p4294967295_w12 : ℕ := Nat.lor (Nat.shiftLeft p4294967295_w11 64) 4179793474780010560
def p4294967295_w13 : ℕ := Nat.lor (Nat.shiftLeft 292084 64) 17452380545542520691
def p4294967295_w14 : ℕ := Nat.lor (Nat.shiftLeft p4294967295_w13 64) 4477013467146098880
def p4294967295_w15 : ℕ := Nat.lor (Nat.shiftLeft 140737488355328 64) 17592186044416
def p4294967295_w16 : ℕ := Nat.lor (Nat.shiftLeft 291844 64) 144265271780458241
def p4294967295_w17 : ℕ := Nat.lor (Nat.shiftLeft p4294967295_w16 64) 297255176738177152
def p4294967295_w18 : ℕ := Nat.lor (Nat.shiftLeft 4 64) 1152921504607109120
def p4294967295_w19 : ℕ := Nat.lor (Nat.shiftLeft 17592253153536 64) 4466782765057
def p4294967295_w20 : ℕ := Nat.lor (Nat.shiftLeft 17592253153540 64) 1152925971389874177
def p4294967295_w21 : ℕ := Nat.lor (Nat.shiftLeft 460544 64) 18428731789421313822
def p4294967295_w22 : ℕ := Nat.lor (Nat.shiftLeft p4294967295_w21 64) 14129621584680394756
def p4294967295_w23 : ℕ := Nat.lor (Nat.shiftLeft 493384 64) 16466767501603110798
def p4294967295_w24 : ℕ := Nat.lor (Nat.shiftLeft p4294967295_w23 64) 6058009971369518591
def p4294967295_w25 : ℕ := Nat.lor (Nat.shiftLeft 1963569574972489744 64) 9224533121143144448
def p4294967295_w26 : ℕ := Nat.lor (Nat.shiftLeft 32840 64) 1965174862126776464
def p4294967295_w27 : ℕ := Nat.lor (Nat.shiftLeft p4294967295_w26 64) 10377454628975412731
def p4294967295_w28 : ℕ := Nat.lor (Nat.shiftLeft 67108864 64) 18018796555993088
def p4294967295_w29 : ℕ := Nat.lor (Nat.shiftLeft 4296015872 64) 0
def p4294967295_w30 : ℕ := Nat.lor (Nat.shiftLeft 4363124736 64) 18018796555993088
def p4294967295_w31 : ℕ := Nat.lor (Nat.shiftLeft 522240 64) 18445619516328640275
def p4294967295_w32 : ℕ := Nat.lor (Nat.shiftLeft p4294967295_w31 64) 9893423189599805440
def p4294967295_w33 : ℕ := Nat.lor (Nat.shiftLeft 276610 64) 13490536203862671123
def p4294967295_w34 : ℕ := Nat.lor (Nat.shiftLeft p4294967295_w33 64) 10037397674748329984
def p4294967295_w35 : ℕ := Nat.lor (Nat.shiftLeft 245760 64) 4955085524374126592
def p4294967295_w36 : ℕ := Nat.lor (Nat.shiftLeft p4294967295_w35 64) 140703195799552
def p4294967295_w37 : ℕ := Nat.lor (Nat.shiftLeft 245890 64) 4955087736282284032
def p4294967295_w38 : ℕ := Nat.lor (Nat.shiftLeft p4294967295_w37 64) 144255891540123648
def p4294967295_w39 : ℕ := Nat.lor (Nat.shiftLeft 67108868 64) 281543696187456
def p4294967295_w40 : ℕ := Nat.lor (Nat.shiftLeft 16384 64) 18014399583223808
def p4294967295_w41 : ℕ := Nat.lor (Nat.shiftLeft 67125252 64) 18295943279411264
def p4294967295_w42 : ℕ := Nat.lor (Nat.shiftLeft 524287 64) 16318589181933
def p4294967295_w43 : ℕ := Nat.lor (Nat.shiftLeft p4294967295_w42 64) 8609582840921327630
def p4294967295_w44 : ℕ := Nat.lor (Nat.shiftLeft 517868 64) 11538802271931858919
def p4294967295_w45 : ℕ := Nat.lor (Nat.shiftLeft p4294967295_w44 64) 3900119400952496158
def p4294967295_w46 : ℕ := Nat.lor (Nat.shiftLeft 6419 64) 343597383688
def p4294967295_w47 : ℕ := Nat.lor (Nat.shiftLeft p4294967295_w46 64) 4709463457182255104
def p4294967295_w48 : ℕ := Nat.lor (Nat.shiftLeft 6419 64) 11538786640537444362
def p4294967295_w49 : ℕ := Nat.lor (Nat.shiftLeft p4294967295_w48 64) 4709463474395678736
def p4294967295_w50 : ℕ := Nat.lor (Nat.shiftLeft 256 64) 1152921504606846976
def p4294967295_w51 : ℕ := Nat.lor (Nat.shiftLeft 279172874240 64) 281474976714752
def p4294967295_w52 : ℕ := Nat.lor (Nat.shiftLeft 279172874496 64) 1153202979583561728
def p4294967295_I : List W := [⟨2863311530, p4294967295_w1, p4294967295_w3, p4294967295_w5, p4294967295_w7, p4294967295_w8, p4294967295_w9, p4294967295_w10⟩, ⟨3435973836, p4294967295_w12, p4294967295_w14, p4294967295_w15, p4294967295_w17, p4294967295_w18, p4294967295_w19, p4294967295_w20⟩, ⟨4042322160, p4294967295_w22, p4294967295_w24, p4294967295_w25, p4294967295_w27, p4294967295_w28, p4294967295_w29, p4294967295_w30⟩, ⟨4278255360, p4294967295_w32, p4294967295_w34, p4294967295_w36, p4294967295_w38, p4294967295_w39, p4294967295_w40, p4294967295_w41⟩, ⟨4294901760, p4294967295_w43, p4294967295_w45, p4294967295_w47, p4294967295_w49, p4294967295_w50, p4294967295_w51, p4294967295_w52⟩]
def p4294967295_root : List St := (p4294967295_I.sublists.filter (okRoot p4294967295_M p4294967295_g p4294967295_b 11)).map (fun l => ⟨0, Nat.sub p4294967295_b (sumC l), l⟩)
abbrev p4294967295_f (k : ℕ) (s : St) : Bool := !noptF 4294967295 857209354 3437757941 p4294967295_M p4294967295_g k s.ls s.pz s.ws
theorem frontAll {x y : List St} {f : St → Bool} (h : x = y) (ha : y.all f = true) : x.all f = true := h.symm ▸ ha
def sub4294967295FrontNat0 : ℕ := Nat.lor (Nat.shiftLeft 625783416087694 64) 4135586734933682336
def sub4294967295FrontNat1 : ℕ := Nat.lor (Nat.shiftLeft 13849624387475062784 64) 576632297625751616
def sub4294967295FrontNat2 : ℕ := Nat.lor (Nat.shiftLeft 278564 64) 13844918478247165792
def sub4294967295FrontNat3 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat2 64) 2314863428411457728
def sub4294967295FrontNat4 : ℕ := Nat.lor (Nat.shiftLeft 4714705859903488 64) 576619086272794624
def sub4294967295FrontNat5 : ℕ := Nat.lor (Nat.shiftLeft 278564 64) 4723502491909984
def sub4294967295FrontNat6 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat5 64) 2891469303331295360
def sub4294967295FrontNat7 : ℕ := Nat.lor (Nat.shiftLeft 1064964 64) 1152921504623886336
def sub4294967295FrontNat8 : ℕ := Nat.lor (Nat.shiftLeft 17592186044416 64) 0
def sub4294967295FrontNat9 : ℕ := Nat.lor (Nat.shiftLeft 17592187109380 64) 1152921504623886336
def sub4294967295FrontW0 : W := ⟨2290649224, sub4294967295FrontNat1, sub4294967295FrontNat3, sub4294967295FrontNat4, sub4294967295FrontNat6, sub4294967295FrontNat7, sub4294967295FrontNat8, sub4294967295FrontNat9⟩
def sub4294967295FrontNat10 : ℕ := Nat.lor (Nat.shiftLeft 966668 64) 14717754788469669760
def sub4294967295FrontNat11 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat10 64) 621672669531920371
def sub4294967295FrontNat12 : ℕ := Nat.lor (Nat.shiftLeft 508460 64) 14134450694587547620
def sub4294967295FrontNat13 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat12 64) 2314955754102195711
def sub4294967295FrontNat14 : ℕ := Nat.lor (Nat.shiftLeft 524288 64) 583304112674701312
def sub4294967295FrontNat15 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat14 64) 612630293387727360
def sub4294967295FrontNat16 : ℕ := Nat.lor (Nat.shiftLeft 590368 64) 583304131467280484
def sub4294967295FrontNat17 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat16 64) 2918543671345730060
def sub4294967295FrontNat18 : ℕ := Nat.lor (Nat.shiftLeft 1064960 64) 16777216
def sub4294967295FrontNat19 : ℕ := Nat.lor (Nat.shiftLeft 17867063951360 64) 0
def sub4294967295FrontNat20 : ℕ := Nat.lor (Nat.shiftLeft 17867065016320 64) 16777216
def sub4294967295FrontW1 : W := ⟨2863311530, sub4294967295FrontNat11, sub4294967295FrontNat13, sub4294967295FrontNat15, sub4294967295FrontNat17, sub4294967295FrontNat18, sub4294967295FrontNat19, sub4294967295FrontNat20⟩
def sub4294967295FrontNat21 : ℕ := Nat.lor (Nat.shiftLeft 240 64) 17308396748738773106
def sub4294967295FrontNat22 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat21 64) 4179793474780010560
def sub4294967295FrontNat23 : ℕ := Nat.lor (Nat.shiftLeft 292084 64) 17452380545542520691
def sub4294967295FrontNat24 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat23 64) 4477013467146098880
def sub4294967295FrontNat25 : ℕ := Nat.lor (Nat.shiftLeft 140737488355328 64) 17592186044416
def sub4294967295FrontNat26 : ℕ := Nat.lor (Nat.shiftLeft 291844 64) 144265271780458241
def sub4294967295FrontNat27 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat26 64) 297255176738177152
def sub4294967295FrontNat28 : ℕ := Nat.lor (Nat.shiftLeft 4 64) 1152921504607109120
def sub4294967295FrontNat29 : ℕ := Nat.lor (Nat.shiftLeft 17592253153536 64) 4466782765057
def sub4294967295FrontNat30 : ℕ := Nat.lor (Nat.shiftLeft 17592253153540 64) 1152925971389874177
def sub4294967295FrontW2 : W := ⟨3435973836, sub4294967295FrontNat22, sub4294967295FrontNat24, sub4294967295FrontNat25, sub4294967295FrontNat27, sub4294967295FrontNat28, sub4294967295FrontNat29, sub4294967295FrontNat30⟩
def sub4294967295FrontNat31 : ℕ := Nat.lor (Nat.shiftLeft 460544 64) 18428731789421313822
def sub4294967295FrontNat32 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat31 64) 14129621584680394756
def sub4294967295FrontNat33 : ℕ := Nat.lor (Nat.shiftLeft 493384 64) 16466767501603110798
def sub4294967295FrontNat34 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat33 64) 6058009971369518591
def sub4294967295FrontNat35 : ℕ := Nat.lor (Nat.shiftLeft 1963569574972489744 64) 9224533121143144448
def sub4294967295FrontNat36 : ℕ := Nat.lor (Nat.shiftLeft 32840 64) 1965174862126776464
def sub4294967295FrontNat37 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat36 64) 10377454628975412731
def sub4294967295FrontNat38 : ℕ := Nat.lor (Nat.shiftLeft 67108864 64) 18018796555993088
def sub4294967295FrontNat39 : ℕ := Nat.lor (Nat.shiftLeft 4296015872 64) 0
def sub4294967295FrontNat40 : ℕ := Nat.lor (Nat.shiftLeft 4363124736 64) 18018796555993088
def sub4294967295FrontW3 : W := ⟨4042322160, sub4294967295FrontNat32, sub4294967295FrontNat34, sub4294967295FrontNat35, sub4294967295FrontNat37, sub4294967295FrontNat38, sub4294967295FrontNat39, sub4294967295FrontNat40⟩
def sub4294967295FrontNat41 : ℕ := Nat.lor (Nat.shiftLeft 522240 64) 18445619516328640275
def sub4294967295FrontNat42 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat41 64) 9893423189599805440
def sub4294967295FrontNat43 : ℕ := Nat.lor (Nat.shiftLeft 276610 64) 13490536203862671123
def sub4294967295FrontNat44 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat43 64) 10037397674748329984
def sub4294967295FrontNat45 : ℕ := Nat.lor (Nat.shiftLeft 245760 64) 4955085524374126592
def sub4294967295FrontNat46 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat45 64) 140703195799552
def sub4294967295FrontNat47 : ℕ := Nat.lor (Nat.shiftLeft 245890 64) 4955087736282284032
def sub4294967295FrontNat48 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat47 64) 144255891540123648
def sub4294967295FrontNat49 : ℕ := Nat.lor (Nat.shiftLeft 67108868 64) 281543696187456
def sub4294967295FrontNat50 : ℕ := Nat.lor (Nat.shiftLeft 16384 64) 18014399583223808
def sub4294967295FrontNat51 : ℕ := Nat.lor (Nat.shiftLeft 67125252 64) 18295943279411264
def sub4294967295FrontW4 : W := ⟨4278255360, sub4294967295FrontNat42, sub4294967295FrontNat44, sub4294967295FrontNat46, sub4294967295FrontNat48, sub4294967295FrontNat49, sub4294967295FrontNat50, sub4294967295FrontNat51⟩
def sub4294967295FrontNat52 : ℕ := Nat.lor (Nat.shiftLeft 524287 64) 16318589181933
def sub4294967295FrontNat53 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat52 64) 8609582840921327630
def sub4294967295FrontNat54 : ℕ := Nat.lor (Nat.shiftLeft 517868 64) 11538802271931858919
def sub4294967295FrontNat55 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat54 64) 3900119400952496158
def sub4294967295FrontNat56 : ℕ := Nat.lor (Nat.shiftLeft 6419 64) 343597383688
def sub4294967295FrontNat57 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat56 64) 4709463457182255104
def sub4294967295FrontNat58 : ℕ := Nat.lor (Nat.shiftLeft 6419 64) 11538786640537444362
def sub4294967295FrontNat59 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat58 64) 4709463474395678736
def sub4294967295FrontNat60 : ℕ := Nat.lor (Nat.shiftLeft 256 64) 1152921504606846976
def sub4294967295FrontNat61 : ℕ := Nat.lor (Nat.shiftLeft 279172874240 64) 281474976714752
def sub4294967295FrontNat62 : ℕ := Nat.lor (Nat.shiftLeft 279172874496 64) 1153202979583561728
def sub4294967295FrontW5 : W := ⟨4294901760, sub4294967295FrontNat53, sub4294967295FrontNat55, sub4294967295FrontNat57, sub4294967295FrontNat59, sub4294967295FrontNat60, sub4294967295FrontNat61, sub4294967295FrontNat62⟩
def sub4294967295FrontNat63 : ℕ := Nat.lor (Nat.shiftLeft 643371240056214 64) 6405396617801902241
def sub4294967295FrontNat64 : ℕ := Nat.lor (Nat.shiftLeft 393216 64) 14699749183737429760
def sub4294967295FrontNat65 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat64 64) 35150012350464
def sub4294967295FrontNat66 : ℕ := Nat.lor (Nat.shiftLeft 492040 64) 14124871746602008452
def sub4294967295FrontNat67 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat66 64) 105519830271487
def sub4294967295FrontNat68 : ℕ := Nat.lor (Nat.shiftLeft 576460752303423488 64) 0
def sub4294967295FrontNat69 : ℕ := Nat.lor (Nat.shiftLeft 98824 64) 578044067471425668
def sub4294967295FrontNat70 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat69 64) 70369817921023
def sub4294967295FrontNat71 : ℕ := Nat.lor (Nat.shiftLeft 68173824 64) 18018796572770304
def sub4294967295FrontW6 : W := ⟨2694881440, sub4294967295FrontNat65, sub4294967295FrontNat67, sub4294967295FrontNat68, sub4294967295FrontNat70, sub4294967295FrontNat71, 0, sub4294967295FrontNat71⟩
def sub4294967295FrontNat72 : ℕ := Nat.lor (Nat.shiftLeft 625499948262806 64) 6423415414374672545
def sub4294967295FrontNat73 : ℕ := Nat.lor (Nat.shiftLeft 1033996 64) 18446737394153553822
def sub4294967295FrontNat74 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat73 64) 14751259104199964663
def sub4294967295FrontNat75 : ℕ := Nat.lor (Nat.shiftLeft 509804 64) 16476346449588649966
def sub4294967295FrontNat76 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat75 64) 8372860205641442815
def sub4294967295FrontNat77 : ℕ := Nat.lor (Nat.shiftLeft 524288 64) 1970395343157723152
def sub4294967295FrontNat78 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat77 64) 9837163412383388160
def sub4294967295FrontNat79 : ℕ := Nat.lor (Nat.shiftLeft 524384 64) 1970399741750542448
def sub4294967295FrontNat80 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat79 64) 13295927926208254472
def sub4294967295FrontNat81 : ℕ := Nat.lor (Nat.shiftLeft 17871359967232 64) 0
def sub4294967295FrontW7 : W := ⟨4210752250, sub4294967295FrontNat74, sub4294967295FrontNat76, sub4294967295FrontNat78, sub4294967295FrontNat80, 0, sub4294967295FrontNat81, sub4294967295FrontNat81⟩
def sub4294967295FrontNat82 : ℕ := Nat.lor (Nat.shiftLeft 643375535023502 64) 6422856723938289697
def sub4294967295FrontNat83 : ℕ := Nat.lor (Nat.shiftLeft 442368 64) 14716637684487552768
def sub4294967295FrontNat84 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat83 64) 576495906745237504
def sub4294967295FrontNat85 : ℕ := Nat.lor (Nat.shiftLeft 262144 64) 9232379238257131264
def sub4294967295FrontNat86 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat85 64) 0
def sub4294967295FrontNat87 : ℕ := Nat.lor (Nat.shiftLeft 180224 64) 5484258446230421504
def sub4294967295FrontNat88 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat87 64) 576495906745237504
def sub4294967295FrontNat89 : ℕ := Nat.lor (Nat.shiftLeft 68173828 64) 281543712964672
def sub4294967295FrontW8 : W := ⟨2852170240, sub4294967295FrontNat84, sub4294967295FrontNat86, sub4294967295FrontNat88, sub4294967295FrontNat88, sub4294967295FrontNat89, 0, sub4294967295FrontNat89⟩
def sub4294967295FrontNat90 : ℕ := Nat.lor (Nat.shiftLeft 625508539229586 64) 6405123868068030561
def sub4294967295FrontNat91 : ℕ := Nat.lor (Nat.shiftLeft 1046540 64) 18446736620310757267
def sub4294967295FrontNat92 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat91 64) 9938599952386488307
def sub4294967295FrontNat93 : ℕ := Nat.lor (Nat.shiftLeft 522926 64) 18392607660193087479
def sub4294967295FrontNat94 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat93 64) 12352353428850525695
def sub4294967295FrontNat95 : ℕ := Nat.lor (Nat.shiftLeft 524288 64) 54131190818406400
def sub4294967295FrontNat96 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat95 64) 36204721094078976
def sub4294967295FrontNat97 : ℕ := Nat.lor (Nat.shiftLeft 524962 64) 54133421519143012
def sub4294967295FrontNat98 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat97 64) 2486162918652195340
def sub4294967295FrontNat99 : ℕ := Nat.lor (Nat.shiftLeft 17867063967744 64) 18014399583223808
def sub4294967295FrontW9 : W := ⟨4289396650, sub4294967295FrontNat92, sub4294967295FrontNat94, sub4294967295FrontNat96, sub4294967295FrontNat98, 0, sub4294967295FrontNat99, sub4294967295FrontNat99⟩
def sub4294967295FrontNat100 : ℕ := Nat.lor (Nat.shiftLeft 643096496366486 64) 4135309726723479713
def sub4294967295FrontNat101 : ℕ := Nat.lor (Nat.shiftLeft 442380 64) 8796126584704
def sub4294967295FrontNat102 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat101 64) 9009373581934594
def sub4294967295FrontNat103 : ℕ := Nat.lor (Nat.shiftLeft 508460 64) 9232951003129708516
def sub4294967295FrontNat104 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat103 64) 2314852331289706526
def sub4294967295FrontNat105 : ℕ := Nat.lor (Nat.shiftLeft 66080 64) 9232942207003123812
def sub4294967295FrontNat106 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat105 64) 2305843095146725404
def sub4294967295FrontNat107 : ℕ := Nat.lor (Nat.shiftLeft 1065216 64) 1152921504623624192
def sub4294967295FrontNat108 : ℕ := Nat.lor (Nat.shiftLeft 274877906944 64) 0
def sub4294967295FrontNat109 : ℕ := Nat.lor (Nat.shiftLeft 274878972160 64) 1152921504623624192
def sub4294967295FrontW10 : W := ⟨2863267840, sub4294967295FrontNat102, sub4294967295FrontNat104, 68719476736, sub4294967295FrontNat106, sub4294967295FrontNat107, sub4294967295FrontNat108, sub4294967295FrontNat109⟩
def sub4294967295FrontNat110 : ℕ := Nat.lor (Nat.shiftLeft 625500016419990 64) 5287949756370389153
def sub4294967295FrontNat111 : ℕ := Nat.lor (Nat.shiftLeft 1048575 64) 14717762310932266989
def sub4294967295FrontNat112 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat111 64) 9222246136871313407
def sub4294967295FrontNat113 : ℕ := Nat.lor (Nat.shiftLeft 517868 64) 16440301963389698023
def sub4294967295FrontNat114 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat113 64) 3900222823764985343
def sub4294967295FrontNat115 : ℕ := Nat.lor (Nat.shiftLeft 530707 64) 583304456272085000
def sub4294967295FrontNat116 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat115 64) 5322023313106328064
def sub4294967295FrontNat117 : ℕ := Nat.lor (Nat.shiftLeft 530707 64) 2889148565001601034
def sub4294967295FrontNat118 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat117 64) 5322023313106328064
def sub4294967295FrontNat119 : ℕ := Nat.lor (Nat.shiftLeft 17871358918656 64) 281474976714752
def sub4294967295FrontW11 : W := ⟨4294945450, sub4294967295FrontNat112, sub4294967295FrontNat114, sub4294967295FrontNat116, sub4294967295FrontNat118, 0, sub4294967295FrontNat119, sub4294967295FrontNat119⟩
def sub4294967295FrontNat120 : ℕ := Nat.lor (Nat.shiftLeft 643646119044238 64) 4099553539884984480
def sub4294967295FrontNat121 : ℕ := Nat.lor (Nat.shiftLeft 17293823806053400594 64) 30786333966336
def sub4294967295FrontNat122 : ℕ := Nat.lor (Nat.shiftLeft 263232 64) 16141188586820075266
def sub4294967295FrontNat123 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat122 64) 1441165075455934656
def sub4294967295FrontNat124 : ℕ := Nat.lor (Nat.shiftLeft 1152921642045800464 64) 17592194433024
def sub4294967295FrontNat125 : ℕ := Nat.lor (Nat.shiftLeft 263232 64) 1153208064858275600
def sub4294967295FrontNat126 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat125 64) 1441169473510834368
def sub4294967295FrontNat127 : ℕ := Nat.lor (Nat.shiftLeft 67108868 64) 1170940301163102208
def sub4294967295FrontW12 : W := ⟨3233857728, sub4294967295FrontNat121, sub4294967295FrontNat123, sub4294967295FrontNat124, sub4294967295FrontNat126, sub4294967295FrontNat127, 0, sub4294967295FrontNat127⟩
def sub4294967295FrontNat128 : ℕ := Nat.lor (Nat.shiftLeft 643650415043726 64) 4117009316694337568
def sub4294967295FrontNat129 : ℕ := Nat.lor (Nat.shiftLeft 17307334607082995730 64) 576491542932357120
def sub4294967295FrontNat130 : ℕ := Nat.lor (Nat.shiftLeft 274560 64) 12839765988988157715
def sub4294967295FrontNat131 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat130 64) 720575945490038784
def sub4294967295FrontNat132 : ℕ := Nat.lor (Nat.shiftLeft 4611686018427387904 64) 30786325577728
def sub4294967295FrontNat133 : ℕ := Nat.lor (Nat.shiftLeft 274560 64) 4755803418759937793
def sub4294967295FrontNat134 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat133 64) 144145975208837120
def sub4294967295FrontNat135 : ℕ := Nat.lor (Nat.shiftLeft 67108868 64) 1153203048303296576
def sub4294967295FrontW13 : W := ⟨3422604288, sub4294967295FrontNat129, sub4294967295FrontNat131, sub4294967295FrontNat132, sub4294967295FrontNat134, sub4294967295FrontNat135, 0, sub4294967295FrontNat135⟩
def sub4294967295FrontNat136 : ℕ := Nat.lor (Nat.shiftLeft 660963562448018 64) 5288231231363618977
def sub4294967295FrontNat137 : ℕ := Nat.lor (Nat.shiftLeft 240 64) 6610492588128
def sub4294967295FrontNat138 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat137 64) 3603161177145870336
def sub4294967295FrontNat139 : ℕ := Nat.lor (Nat.shiftLeft 287972 64) 11538802253644693347
def sub4294967295FrontNat140 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat139 64) 3900117303934713856
def sub4294967295FrontNat141 : ℕ := Nat.lor (Nat.shiftLeft 16 64) 0
def sub4294967295FrontNat142 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat141 64) 281474976712704
def sub4294967295FrontNat143 : ℕ := Nat.lor (Nat.shiftLeft 287764 64) 11538795643152105219
def sub4294967295FrontNat144 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat143 64) 297519076742268928
def sub4294967295FrontNat145 : ℕ := Nat.lor (Nat.shiftLeft 260 64) 1152921504607109120
def sub4294967295FrontW14 : W := ⟨3435921408, sub4294967295FrontNat138, sub4294967295FrontNat140, sub4294967295FrontNat142, sub4294967295FrontNat144, sub4294967295FrontNat145, 0, sub4294967295FrontNat145⟩
def sub4294967295FrontNat146 : ℕ := Nat.lor (Nat.shiftLeft 643371309294478 64) 4135305259973744800
def sub4294967295FrontNat147 : ℕ := Nat.lor (Nat.shiftLeft 661238305072526 64) 6404833529369339937
def sub4294967295FrontNat148 : ℕ := Nat.lor (Nat.shiftLeft 458752 64) 18428730946515107602
def sub4294967295FrontNat149 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat148 64) 9224638640503726080
def sub4294967295FrontNat150 : ℕ := Nat.lor (Nat.shiftLeft 262144 64) 11529216145593204482
def sub4294967295FrontNat151 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat150 64) 536870912
def sub4294967295FrontNat152 : ℕ := Nat.lor (Nat.shiftLeft 196608 64) 6899514800930291728
def sub4294967295FrontNat153 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat152 64) 9224638639966855168
def sub4294967295FrontNat154 : ℕ := Nat.lor (Nat.shiftLeft 196608 64) 6899514800938680336
def sub4294967295FrontNat155 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat154 64) 9224638639966855168
def sub4294967295FrontNat156 : ℕ := Nat.lor (Nat.shiftLeft 67108868 64) 18300340252180544
def sub4294967295FrontW15 : W := ⟨4026593280, sub4294967295FrontNat149, sub4294967295FrontNat151, sub4294967295FrontNat153, sub4294967295FrontNat155, sub4294967295FrontNat156, 0, sub4294967295FrontNat156⟩
def sub4294967295FrontNat157 : ℕ := Nat.lor (Nat.shiftLeft 661234009040274 64) 6405119470038296673
def sub4294967295FrontNat158 : ℕ := Nat.lor (Nat.shiftLeft 524032 64) 18445620359234846495
def sub4294967295FrontNat159 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat158 64) 14798406133776474116
def sub4294967295FrontNat160 : ℕ := Nat.lor (Nat.shiftLeft 507850 64) 18428087559872577439
def sub4294967295FrontNat161 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat160 64) 16095407645580977663
def sub4294967295FrontNat162 : ℕ := Nat.lor (Nat.shiftLeft 16384 64) 18014398509481984
def sub4294967295FrontNat163 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat162 64) 35184372088832
def sub4294967295FrontNat164 : ℕ := Nat.lor (Nat.shiftLeft 16586 64) 18495997656694912
def sub4294967295FrontNat165 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat164 64) 1297071880548681211
def sub4294967295FrontNat166 : ℕ := Nat.lor (Nat.shiftLeft 67108864 64) 0
def sub4294967295FrontNat167 : ℕ := Nat.lor (Nat.shiftLeft 4296032256 64) 18014399583223808
def sub4294967295FrontNat168 : ℕ := Nat.lor (Nat.shiftLeft 4363141120 64) 18014399583223808
def sub4294967295FrontW16 : W := ⟨4293984240, sub4294967295FrontNat159, sub4294967295FrontNat161, sub4294967295FrontNat163, sub4294967295FrontNat165, sub4294967295FrontNat166, sub4294967295FrontNat167, sub4294967295FrontNat168⟩
def sub4294967295FrontNat169 : ℕ := Nat.lor (Nat.shiftLeft 660959132214166 64) 4099272133645047969
def sub4294967295FrontNat170 : ℕ := Nat.lor (Nat.shiftLeft 460544 64) 842906607372
def sub4294967295FrontNat171 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat170 64) 4905090662493323268
def sub4294967295FrontNat172 : ℕ := Nat.lor (Nat.shiftLeft 493128 64) 11529221111702617990
def sub4294967295FrontNat173 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat172 64) 1441153978334183454
def sub4294967295FrontNat174 : ℕ := Nat.lor (Nat.shiftLeft 256 64) 274877906952
def sub4294967295FrontNat175 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat174 64) 4616858189843922944
def sub4294967295FrontNat176 : ℕ := Nat.lor (Nat.shiftLeft 33096 64) 11529220818551824522
def sub4294967295FrontNat177 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat176 64) 5769779695528706074
def sub4294967295FrontNat178 : ℕ := Nat.lor (Nat.shiftLeft 67109120 64) 1170940301162840064
def sub4294967295FrontNat179 : ℕ := Nat.lor (Nat.shiftLeft 4294967296 64) 0
def sub4294967295FrontNat180 : ℕ := Nat.lor (Nat.shiftLeft 4362076416 64) 1170940301162840064
def sub4294967295FrontW17 : W := ⟨4042260480, sub4294967295FrontNat171, sub4294967295FrontNat173, sub4294967295FrontNat175, sub4294967295FrontNat177, sub4294967295FrontNat178, sub4294967295FrontNat179, sub4294967295FrontNat180⟩
def sub4294967295FrontNat181 : ℕ := Nat.lor (Nat.shiftLeft 660684320367766 64) 5269930959831173281
def sub4294967295FrontNat182 : ℕ := Nat.lor (Nat.shiftLeft 524287 64) 18428747265103888383
def sub4294967295FrontNat183 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat182 64) 17834113763108399118
def sub4294967295FrontNat184 : ℕ := Nat.lor (Nat.shiftLeft 518124 64) 16476348661832351727
def sub4294967295FrontNat185 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat184 64) 8516975393987831295
def sub4294967295FrontNat186 : ℕ := Nat.lor (Nat.shiftLeft 6163 64) 1963569643691966480
def sub4294967295FrontNat187 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat186 64) 9317138388481476608
def sub4294967295FrontNat188 : ℕ := Nat.lor (Nat.shiftLeft 6163 64) 1974740684112396304
def sub4294967295FrontNat189 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat188 64) 9317138407842385393
def sub4294967295FrontNat190 : ℕ := Nat.lor (Nat.shiftLeft 279173922816 64) 281474976714752
def sub4294967295FrontW18 : W := ⟨4294963440, sub4294967295FrontNat183, sub4294967295FrontNat185, sub4294967295FrontNat187, sub4294967295FrontNat189, 0, sub4294967295FrontNat190, sub4294967295FrontNat190⟩
def sub4294967295FrontNat191 : ℕ := Nat.lor (Nat.shiftLeft 660963428213646 64) 4117013714758146081
def sub4294967295FrontNat192 : ℕ := Nat.lor (Nat.shiftLeft 522240 64) 69063810817
def sub4294967295FrontNat193 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat192 64) 92431510679846912
def sub4294967295FrontNat194 : ℕ := Nat.lor (Nat.shiftLeft 270464 64) 11538225559239130883
def sub4294967295FrontNat195 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat194 64) 144115188883259392
def sub4294967295FrontNat196 : ℕ := Nat.lor (Nat.shiftLeft 251904 64) 68719476736
def sub4294967295FrontNat197 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat196 64) 92431510140878848
def sub4294967295FrontNat198 : ℕ := Nat.lor (Nat.shiftLeft 252032 64) 11538225627614273538
def sub4294967295FrontNat199 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat198 64) 236546698485170176
def sub4294967295FrontNat200 : ℕ := Nat.lor (Nat.shiftLeft 67109124 64) 1153203048303034432
def sub4294967295FrontW19 : W := ⟨4278190080, sub4294967295FrontNat193, sub4294967295FrontNat195, sub4294967295FrontNat197, sub4294967295FrontNat199, sub4294967295FrontNat200, 0, sub4294967295FrontNat200⟩
def sub4294967295FrontNat201 : ℕ := Nat.lor (Nat.shiftLeft 660684322432146 64) 5251920888501241953
def sub4294967295FrontNat202 : ℕ := Nat.lor (Nat.shiftLeft 524287 64) 18445635765854011391
def sub4294967295FrontNat203 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat202 64) 18410574519841286158
def sub4294967295FrontNat204 : ℕ := Nat.lor (Nat.shiftLeft 524014 64) 13491112916555399159
def sub4294967295FrontNat205 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat204 64) 13793401886817566750
def sub4294967295FrontNat206 : ℕ := Nat.lor (Nat.shiftLeft 273 64) 4955085799252033544
def sub4294967295FrontNat207 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat206 64) 4617172650237175808
def sub4294967295FrontNat208 : ℕ := Nat.lor (Nat.shiftLeft 273 64) 4955648749205454856
def sub4294967295FrontNat209 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat208 64) 4617172667450632208
def sub4294967295FrontNat210 : ℕ := Nat.lor (Nat.shiftLeft 279172890624 64) 18295874559938560
def sub4294967295FrontW20 : W := ⟨4294967040, sub4294967295FrontNat203, sub4294967295FrontNat205, sub4294967295FrontNat207, sub4294967295FrontNat209, 0, sub4294967295FrontNat210, sub4294967295FrontNat210⟩
def sub4294967295FrontNat211 : ℕ := Nat.lor (Nat.shiftLeft 643375670306198 64) 6441434210930665633
def sub4294967295FrontNat212 : ℕ := Nat.lor (Nat.shiftLeft 81907 64) 3728989285239881855
def sub4294967295FrontNat213 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat212 64) 17825071404177631244
def sub4294967295FrontNat214 : ℕ := Nat.lor (Nat.shiftLeft 540115 64) 4312293379122003995
def sub4294967295FrontNat215 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat214 64) 16131788319607355904
def sub4294967295FrontNat216 : ℕ := Nat.lor (Nat.shiftLeft 66080 64) 18792579172
def sub4294967295FrontNat217 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat216 64) 2305913377958002700
def sub4294967295FrontW21 : W := ⟨1431655765, sub4294967295FrontNat213, sub4294967295FrontNat215, sub4294967295FrontNat217, sub4294967295FrontNat17, sub4294967295FrontNat19, sub4294967295FrontNat18, sub4294967295FrontNat20⟩
def sub4294967295FrontNat218 : ℕ := Nat.lor (Nat.shiftLeft 625508605289878 64) 6441434210913888417
def sub4294967295FrontNat219 : ℕ := Nat.lor (Nat.shiftLeft 643650482168978 64) 5288508239557568672
def sub4294967295FrontNat220 : ℕ := Nat.lor (Nat.shiftLeft 1048335 64) 1138347324970778509
def sub4294967295FrontNat221 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat220 64) 14266950598929541055
def sub4294967295FrontNat222 : ℕ := Nat.lor (Nat.shiftLeft 756491 64) 994363528167030924
def sub4294967295FrontNat223 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat222 64) 13969730606563452735
def sub4294967295FrontNat224 : ℕ := Nat.lor (Nat.shiftLeft 291844 64) 144124534292102913
def sub4294967295FrontNat225 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat224 64) 297237584552132736
def sub4294967295FrontW22 : W := ⟨858993459, sub4294967295FrontNat221, sub4294967295FrontNat223, sub4294967295FrontNat225, sub4294967295FrontNat27, sub4294967295FrontNat29, sub4294967295FrontNat28, sub4294967295FrontNat30⟩
def sub4294967295FrontNat226 : ℕ := Nat.lor (Nat.shiftLeft 661238372197782 64) 6423415414391449761
def sub4294967295FrontNat227 : ℕ := Nat.lor (Nat.shiftLeft 588031 64) 18012284288237793
def sub4294967295FrontNat228 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat227 64) 4317122489029156859
def sub4294967295FrontNat229 : ℕ := Nat.lor (Nat.shiftLeft 555191 64) 1979976572106440817
def sub4294967295FrontNat230 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat229 64) 12388734102340033024
def sub4294967295FrontNat231 : ℕ := Nat.lor (Nat.shiftLeft 32840 64) 1605287154286720
def sub4294967295FrontNat232 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat231 64) 1152921507832268283
def sub4294967295FrontW23 : W := ⟨252645135, sub4294967295FrontNat228, sub4294967295FrontNat230, sub4294967295FrontNat232, sub4294967295FrontNat37, sub4294967295FrontNat39, sub4294967295FrontNat38, sub4294967295FrontNat40⟩
def sub4294967295FrontNat233 : ℕ := Nat.lor (Nat.shiftLeft 661234009073046 64) 6405396617835456673
def sub4294967295FrontNat234 : ℕ := Nat.lor (Nat.shiftLeft 661242668197266 64) 6423138267668031585
def sub4294967295FrontNat235 : ℕ := Nat.lor (Nat.shiftLeft 526335 64) 1124557380911340
def sub4294967295FrontNat236 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat235 64) 8553320884109746175
def sub4294967295FrontNat237 : ℕ := Nat.lor (Nat.shiftLeft 771965 64) 4956207869846880492
def sub4294967295FrontNat238 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat237 64) 8409346398961221631
def sub4294967295FrontNat239 : ℕ := Nat.lor (Nat.shiftLeft 130 64) 2211908157440
def sub4294967295FrontNat240 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat239 64) 144115188344324096
def sub4294967295FrontW24 : W := ⟨16711935, sub4294967295FrontNat236, sub4294967295FrontNat238, sub4294967295FrontNat240, sub4294967295FrontNat48, sub4294967295FrontNat50, sub4294967295FrontNat49, sub4294967295FrontNat51⟩
def sub4294967295FrontNat241 : ℕ := Nat.lor (Nat.shiftLeft 661242601072014 64) 6404842324388620321
def sub4294967295FrontNat242 : ℕ := Nat.lor (Nat.shiftLeft 660963562448022 64) 5288231231363881121
def sub4294967295FrontNat243 : ℕ := Nat.lor (Nat.shiftLeft 524288 64) 18446727755120369682
def sub4294967295FrontNat244 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat243 64) 9837161232788223985
def sub4294967295FrontNat245 : ℕ := Nat.lor (Nat.shiftLeft 530707 64) 6907941801777692696
def sub4294967295FrontNat246 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat245 64) 14546624672757055457
def sub4294967295FrontNat247 : ℕ := Nat.lor (Nat.shiftLeft 11538786296940060674 64) 17213423632
def sub4294967295FrontW25 : W := ⟨65535, sub4294967295FrontNat244, sub4294967295FrontNat246, sub4294967295FrontNat247, sub4294967295FrontNat59, sub4294967295FrontNat61, sub4294967295FrontNat60, sub4294967295FrontNat62⟩
def sub4294967295FrontNat248 : ℕ := Nat.lor (Nat.shiftLeft 660684389573526 64) 4135028251780319393
def sub4294967295FrontNat249 : ℕ := Nat.lor (Nat.shiftLeft 607907695109262 64) 4117567938377689248
def sub4294967295FrontNat250 : ℕ := Nat.lor (Nat.shiftLeft 17308390138246184978 64) 576632297634140224
def sub4294967295FrontNat251 : ℕ := Nat.lor (Nat.shiftLeft 279652 64) 16150767534805614434
def sub4294967295FrontNat252 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat251 64) 3756015309727858880
def sub4294967295FrontNat253 : ℕ := Nat.lor (Nat.shiftLeft 1157636347905703952 64) 576619086281183232
def sub4294967295FrontNat254 : ℕ := Nat.lor (Nat.shiftLeft 279652 64) 1157650092370837360
def sub4294967295FrontNat255 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat254 64) 4332621184656085120
def sub4294967295FrontNat256 : ℕ := Nat.lor (Nat.shiftLeft 17592186044420 64) 1152921504607109120
def sub4294967295FrontW26 : W := ⟨3368601800, sub4294967295FrontNat250, sub4294967295FrontNat252, sub4294967295FrontNat253, sub4294967295FrontNat255, sub4294967295FrontNat28, sub4294967295FrontNat8, sub4294967295FrontNat256⟩
def sub4294967295FrontNat257 : ℕ := Nat.lor (Nat.shiftLeft 590036335142030 64) 4117567938377689248
def sub4294967295FrontNat258 : ℕ := Nat.lor (Nat.shiftLeft 625499814028686 64) 6404837927399073825
def sub4294967295FrontNat259 : ℕ := Nat.lor (Nat.shiftLeft 507904 64) 18445619447265230610
def sub4294967295FrontNat260 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat259 64) 9801099397236613120
def sub4294967295FrontNat261 : ℕ := Nat.lor (Nat.shiftLeft 262144 64) 11538223346995429122
def sub4294967295FrontNat262 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat261 64) 536870912
def sub4294967295FrontNat263 : ℕ := Nat.lor (Nat.shiftLeft 245760 64) 6907396100278190096
def sub4294967295FrontNat264 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat263 64) 9801099396699742208
def sub4294967295FrontNat265 : ℕ := Nat.lor (Nat.shiftLeft 245760 64) 6907396100286578704
def sub4294967295FrontNat266 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat265 64) 9801099396699742208
def sub4294967295FrontW27 : W := ⟨4194368000, sub4294967295FrontNat260, sub4294967295FrontNat262, sub4294967295FrontNat264, sub4294967295FrontNat266, sub4294967295FrontNat49, 0, sub4294967295FrontNat49⟩
def sub4294967295FrontNat267 : ℕ := Nat.lor (Nat.shiftLeft 607628454061454 64) 6404837927399073825
def sub4294967295FrontNat268 : ℕ := Nat.lor (Nat.shiftLeft 607628521153938 64) 6387105071512037473
def sub4294967295FrontNat269 : ℕ := Nat.lor (Nat.shiftLeft 1048332 64) 18446737463216963487
def sub4294967295FrontNat270 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat269 64) 14843582896563156983
def sub4294967295FrontNat271 : ℕ := Nat.lor (Nat.shiftLeft 524270 64) 18428659306455891967
def sub4294967295FrontNat272 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat271 64) 18410257879852901887
def sub4294967295FrontNat273 : ℕ := Nat.lor (Nat.shiftLeft 524288 64) 18084767253659648
def sub4294967295FrontNat274 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat273 64) 36204718879412736
def sub4294967295FrontNat275 : ℕ := Nat.lor (Nat.shiftLeft 524514 64) 18091377746247776
def sub4294967295FrontNat276 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat275 64) 3639084421048570376
def sub4294967295FrontNat277 : ℕ := Nat.lor (Nat.shiftLeft 17871359983616 64) 18014399583223808
def sub4294967295FrontW28 : W := ⟨4294639610, sub4294967295FrontNat270, sub4294967295FrontNat272, sub4294967295FrontNat274, sub4294967295FrontNat276, 0, sub4294967295FrontNat277, sub4294967295FrontNat277⟩
def sub4294967295FrontNat278 : ℕ := Nat.lor (Nat.shiftLeft 589757161186706 64) 6387105071512037473
def sub4294967295FrontNat279 : ℕ := Nat.lor (Nat.shiftLeft 625220775388054 64) 4117290930184263841
def sub4294967295FrontNat280 : ℕ := Nat.lor (Nat.shiftLeft 509708 64) 9639033184140
def sub4294967295FrontNat281 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat280 64) 4914097871411740678
def sub4294967295FrontNat282 : ℕ := Nat.lor (Nat.shiftLeft 509548 64) 11538800059688157158
def sub4294967295FrontNat283 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat282 64) 3756004212606107678
def sub4294967295FrontNat284 : ℕ := Nat.lor (Nat.shiftLeft 352 64) 11538790970410786922
def sub4294967295FrontNat285 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat284 64) 8075622720882212888
def sub4294967295FrontNat286 : ℕ := Nat.lor (Nat.shiftLeft 279172874240 64) 0
def sub4294967295FrontNat287 : ℕ := Nat.lor (Nat.shiftLeft 279172874496 64) 1152921504606846976
def sub4294967295FrontW29 : W := ⟨4210688000, sub4294967295FrontNat281, sub4294967295FrontNat283, sub4294967295FrontNat175, sub4294967295FrontNat285, sub4294967295FrontNat60, sub4294967295FrontNat286, sub4294967295FrontNat287⟩
def sub4294967295FrontNat288 : ℕ := Nat.lor (Nat.shiftLeft 607349415420822 64) 4117290930184263841
def sub4294967295FrontNat289 : ℕ := Nat.lor (Nat.shiftLeft 607628588295318 64) 5269930959814396065
def sub4294967295FrontNat290 : ℕ := Nat.lor (Nat.shiftLeft 1048575 64) 18446744073709551615
def sub4294967295FrontNat291 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat290 64) 18446744073709551615
def sub4294967295FrontNat292 : ℕ := Nat.lor (Nat.shiftLeft 530451 64) 1970395411877199888
def sub4294967295FrontNat293 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat292 64) 9929768679721720320
def sub4294967295FrontNat294 : ℕ := Nat.lor (Nat.shiftLeft 17871359967232 64) 281474976714752
def sub4294967295FrontW30 : W := ⟨4294966010, sub4294967295FrontNat291, sub4294967295FrontNat185, sub4294967295FrontNat293, sub4294967295FrontNat293, 0, sub4294967295FrontNat294, sub4294967295FrontNat294⟩
def sub4294967295FrontNat295 : ℕ := Nat.lor (Nat.shiftLeft 589757228328086 64) 5269930959814396065
def sub4294967295FrontNat296 : ℕ := Nat.lor (Nat.shiftLeft 607632817186194 64) 6387105071512037473
def sub4294967295FrontNat297 : ℕ := Nat.lor (Nat.shiftLeft 589765752169874 64) 6387105071495260257
def sub4294967295FrontNat298 : ℕ := Nat.lor (Nat.shiftLeft 589757229360278 64) 5269930959797618849
def sub4294967295FrontNat299 : ℕ := Nat.lor (Nat.shiftLeft 625495585105298 64) 6405119470021519457
def sub4294967295FrontNat300 : ℕ := Nat.lor (Nat.shiftLeft 625491221980562 64) 6387100673465526369
def sub4294967295FrontNat301 : ℕ := Nat.lor (Nat.shiftLeft 624941533308054 64) 5251912163258402977
def sub4294967295FrontNat302 : ℕ := Nat.lor (Nat.shiftLeft 625220641153934 64) 4098994918185375777
def sub4294967295FrontNat303 : ℕ := Nat.lor (Nat.shiftLeft 624941535372434 64) 5233902091928471649
def sub4294967295FrontNat304 : ℕ := Nat.lor (Nat.shiftLeft 607628588295574 64) 6423415414374672545
def sub4294967295FrontNat305 : ℕ := Nat.lor (Nat.shiftLeft 14579 64) 6679555997793
def sub4294967295FrontNat306 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat305 64) 3695484969509586952
def sub4294967295FrontNat307 : ℕ := Nat.lor (Nat.shiftLeft 538771 64) 1970397624120901649
def sub4294967295FrontNat308 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat307 64) 10073883868068108800
def sub4294967295FrontNat309 : ℕ := Nat.lor (Nat.shiftLeft 96 64) 4398592819296
def sub4294967295FrontNat310 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat309 64) 3458764513824866312
def sub4294967295FrontW31 : W := ⟨84215045, sub4294967295FrontNat306, sub4294967295FrontNat308, sub4294967295FrontNat310, sub4294967295FrontNat80, sub4294967295FrontNat81, 0, sub4294967295FrontNat81⟩
def sub4294967295FrontNat311 : ℕ := Nat.lor (Nat.shiftLeft 589757228328342 64) 6423415414374672545
def sub4294967295FrontNat312 : ℕ := Nat.lor (Nat.shiftLeft 607916286076042 64) 4099276392071047264
def sub4294967295FrontNat313 : ℕ := Nat.lor (Nat.shiftLeft 290980 64) 17452305228978192243
def sub4294967295FrontNat314 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat313 64) 3035439373901496512
def sub4294967295FrontNat315 : ℕ := Nat.lor (Nat.shiftLeft 211106232532992 64) 158329674403840
def sub4294967295FrontNat316 : ℕ := Nat.lor (Nat.shiftLeft 290980 64) 144337303197073249
def sub4294967295FrontNat317 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat316 64) 2459123735616163968
def sub4294967295FrontW32 : W := ⟨3431517320, sub4294967295FrontNat250, sub4294967295FrontNat314, sub4294967295FrontNat315, sub4294967295FrontNat317, sub4294967295FrontNat28, sub4294967295FrontNat8, sub4294967295FrontNat256⟩
def sub4294967295FrontNat318 : ℕ := Nat.lor (Nat.shiftLeft 590049222108298 64) 4081261992487823456
def sub4294967295FrontNat319 : ℕ := Nat.lor (Nat.shiftLeft 625504108995986 64) 6387100673465526369
def sub4294967295FrontNat320 : ℕ := Nat.lor (Nat.shiftLeft 492040 64) 16430715855340306310
def sub4294967295FrontNat321 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat320 64) 105520367142399
def sub4294967295FrontNat322 : ℕ := Nat.lor (Nat.shiftLeft 1999598406351192080 64) 9224533121210327040
def sub4294967295FrontNat323 : ℕ := Nat.lor (Nat.shiftLeft 33288 64) 2001181721527582868
def sub4294967295FrontNat324 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat323 64) 9224533122284070399
def sub4294967295FrontW33 : W := ⟨4037079200, sub4294967295FrontNat149, sub4294967295FrontNat321, sub4294967295FrontNat322, sub4294967295FrontNat324, sub4294967295FrontNat38, 0, sub4294967295FrontNat38⟩
def sub4294967295FrontNat325 : ℕ := Nat.lor (Nat.shiftLeft 607637045028242 64) 6369086273882302561
def sub4294967295FrontNat326 : ℕ := Nat.lor (Nat.shiftLeft 607632816121234 64) 6387105070438295649
def sub4294967295FrontNat327 : ℕ := Nat.lor (Nat.shiftLeft 589765752153490 64) 6369090670855071841
def sub4294967295FrontNat328 : ℕ := Nat.lor (Nat.shiftLeft 625229366354834 64) 4098999383877621857
def sub4294967295FrontNat329 : ℕ := Nat.lor (Nat.shiftLeft 522252 64) 8865190387585
def sub4294967295FrontNat330 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat329 64) 101438719598264322
def sub4294967295FrontNat331 : ℕ := Nat.lor (Nat.shiftLeft 516780 64) 11538797324111708135
def sub4294967295FrontNat332 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat331 64) 2458967520172965918
def sub4294967295FrontNat333 : ℕ := Nat.lor (Nat.shiftLeft 6144 64) 68719476736
def sub4294967295FrontNat334 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat333 64) 92429414196838400
def sub4294967295FrontNat335 : ℕ := Nat.lor (Nat.shiftLeft 6816 64) 11538788596360274022
def sub4294967295FrontNat336 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat335 64) 2542387628968378396
def sub4294967295FrontNat337 : ℕ := Nat.lor (Nat.shiftLeft 274877907200 64) 1152921504606846976
def sub4294967295FrontW34 : W := ⟨4289331200, sub4294967295FrontNat330, sub4294967295FrontNat332, sub4294967295FrontNat334, sub4294967295FrontNat336, sub4294967295FrontNat60, sub4294967295FrontNat108, sub4294967295FrontNat337⟩
def sub4294967295FrontNat338 : ℕ := Nat.lor (Nat.shiftLeft 607362302387090 64) 4080984984294398049
def sub4294967295FrontNat339 : ℕ := Nat.lor (Nat.shiftLeft 607632885326994 64) 5233625013924530273
def sub4294967295FrontNat340 : ℕ := Nat.lor (Nat.shiftLeft 524014 64) 18392612608013238263
def sub4294967295FrontNat341 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat340 64) 13793505309630055935
def sub4294967295FrontNat342 : ℕ := Nat.lor (Nat.shiftLeft 524561 64) 54131465696313352
def sub4294967295FrontNat343 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat342 64) 4653238764079495680
def sub4294967295FrontNat344 : ℕ := Nat.lor (Nat.shiftLeft 17871358935040 64) 18295874559938560
def sub4294967295FrontW35 : W := ⟨4294967210, sub4294967295FrontNat291, sub4294967295FrontNat341, sub4294967295FrontNat343, sub4294967295FrontNat343, 0, sub4294967295FrontNat344, sub4294967295FrontNat344⟩
def sub4294967295FrontNat345 : ℕ := Nat.lor (Nat.shiftLeft 589765821359250 64) 5215610614341306465
def sub4294967295FrontNat346 : ℕ := Nat.lor (Nat.shiftLeft 607632885343378 64) 5251639413507754081
def sub4294967295FrontNat347 : ℕ := Nat.lor (Nat.shiftLeft 589765820327058 64) 5251639413490976865
def sub4294967295FrontNat348 : ℕ := Nat.lor (Nat.shiftLeft 625499812947342 64) 6368809127158884385
def sub4294967295FrontNat349 : ℕ := Nat.lor (Nat.shiftLeft 624950126339214 64) 5215610545621829665
def sub4294967295FrontNat350 : ℕ := Nat.lor (Nat.shiftLeft 624950124274834 64) 5233620616951760993
def sub4294967295FrontNat351 : ℕ := Nat.lor (Nat.shiftLeft 607641475261842 64) 6387109468484806753
def sub4294967295FrontNat352 : ℕ := Nat.lor (Nat.shiftLeft 2035 64) 7453398794348
def sub4294967295FrontNat353 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat352 64) 8508144121323063308
def sub4294967295FrontNat354 : ℕ := Nat.lor (Nat.shiftLeft 525649 64) 54136413516464136
def sub4294967295FrontNat355 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat354 64) 6094390644859025920
def sub4294967295FrontNat356 : ℕ := Nat.lor (Nat.shiftLeft 674 64) 2230700736612
def sub4294967295FrontNat357 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat356 64) 2449958197558116364
def sub4294967295FrontW36 : W := ⟨5570645, sub4294967295FrontNat353, sub4294967295FrontNat355, sub4294967295FrontNat357, sub4294967295FrontNat98, sub4294967295FrontNat99, 0, sub4294967295FrontNat99⟩
def sub4294967295FrontNat358 : ℕ := Nat.lor (Nat.shiftLeft 589774411294098 64) 6369095068901582945
def sub4294967295FrontNat359 : ℕ := Nat.lor (Nat.shiftLeft 643096496366218 64) 2982388222115846305
def sub4294967295FrontNat360 : ℕ := Nat.lor (Nat.shiftLeft 278564 64) 9232950984842542944
def sub4294967295FrontNat361 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat360 64) 2314850234271924224
def sub4294967295FrontNat362 : ℕ := Nat.lor (Nat.shiftLeft 1065220 64) 1152921504623886336
def sub4294967295FrontW37 : W := ⟨2290614272, 0, sub4294967295FrontNat361, 0, sub4294967295FrontNat361, sub4294967295FrontNat362, 0, sub4294967295FrontNat362⟩
def sub4294967295FrontNat363 : ℕ := Nat.lor (Nat.shiftLeft 625229433480078 64) 4135309726739732641
def sub4294967295FrontNat364 : ℕ := Nat.lor (Nat.shiftLeft 966908 64) 14717761398962257888
def sub4294967295FrontNat365 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat364 64) 4224833846677790707
def sub4294967295FrontNat366 : ℕ := Nat.lor (Nat.shiftLeft 524304 64) 583304112674701312
def sub4294967295FrontNat367 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat366 64) 612911768364440064
def sub4294967295FrontNat368 : ℕ := Nat.lor (Nat.shiftLeft 599568 64) 2889148789776842759
def sub4294967295FrontNat369 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat368 64) 901212513816074764
def sub4294967295FrontW38 : W := ⟨4008618666, sub4294967295FrontNat365, sub4294967295FrontNat114, sub4294967295FrontNat367, sub4294967295FrontNat369, 0, sub4294967295FrontNat19, sub4294967295FrontNat19⟩
def sub4294967295FrontNat370 : ℕ := Nat.lor (Nat.shiftLeft 660959132213898 64) 2946350629037414561
def sub4294967295FrontNat371 : ℕ := Nat.lor (Nat.shiftLeft 263232 64) 11529221093415452418
def sub4294967295FrontNat372 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat371 64) 1441151881316401152
def sub4294967295FrontNat373 : ℕ := Nat.lor (Nat.shiftLeft 67109124 64) 1170940301163102208
def sub4294967295FrontW39 : W := ⟨3233808384, 0, sub4294967295FrontNat372, 0, sub4294967295FrontNat372, sub4294967295FrontNat373, 0, sub4294967295FrontNat373⟩
def sub4294967295FrontNat374 : ℕ := Nat.lor (Nat.shiftLeft 660954903307150 64) 4117290930200516769
def sub4294967295FrontNat375 : ℕ := Nat.lor (Nat.shiftLeft 460784 64) 18428738399913901950
def sub4294967295FrontNat376 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat375 64) 17732782761826265092
def sub4294967295FrontNat377 : ℕ := Nat.lor (Nat.shiftLeft 16 64) 1963569574972489744
def sub4294967295FrontNat378 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat377 64) 9224814596119857152
def sub4294967295FrontNat379 : ℕ := Nat.lor (Nat.shiftLeft 57372 64) 1974749411863429265
def sub4294967295FrontNat380 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat379 64) 9233821824401280507
def sub4294967295FrontW40 : W := ⟨4244435184, sub4294967295FrontNat376, sub4294967295FrontNat185, sub4294967295FrontNat378, sub4294967295FrontNat380, 0, sub4294967295FrontNat39, sub4294967295FrontNat39⟩
def sub4294967295FrontNat381 : ℕ := Nat.lor (Nat.shiftLeft 660963428213386 64) 2963810735173802017
def sub4294967295FrontNat382 : ℕ := Nat.lor (Nat.shiftLeft 67109124 64) 1153203048303296576
def sub4294967295FrontW41 : W := ⟨3422552064, 0, sub4294967295FrontNat195, 0, sub4294967295FrontNat195, sub4294967295FrontNat382, 0, sub4294967295FrontNat382⟩
def sub4294967295FrontNat383 : ℕ := Nat.lor (Nat.shiftLeft 660963495306122 64) 4098999383893874785
def sub4294967295FrontNat384 : ℕ := Nat.lor (Nat.shiftLeft 522480 64) 18445626126821228403
def sub4294967295FrontNat385 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat384 64) 13496584366745675776
def sub4294967295FrontNat386 : ℕ := Nat.lor (Nat.shiftLeft 294118 64) 13491112898268233587
def sub4294967295FrontNat387 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat386 64) 13793399789799784448
def sub4294967295FrontNat388 : ℕ := Nat.lor (Nat.shiftLeft 229392 64) 4955085524374126592
def sub4294967295FrontNat389 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat388 64) 422178172512256
def sub4294967295FrontNat390 : ℕ := Nat.lor (Nat.shiftLeft 230422 64) 4955657820195258368
def sub4294967295FrontNat391 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat390 64) 297659779399133184
def sub4294967295FrontNat392 : ℕ := Nat.lor (Nat.shiftLeft 4 64) 0
def sub4294967295FrontNat393 : ℕ := Nat.lor (Nat.shiftLeft 16388 64) 18014399583223808
def sub4294967295FrontW42 : W := ⟨4291624704, sub4294967295FrontNat385, sub4294967295FrontNat387, sub4294967295FrontNat389, sub4294967295FrontNat391, sub4294967295FrontNat392, sub4294967295FrontNat50, sub4294967295FrontNat393⟩
def sub4294967295FrontNat394 : ℕ := Nat.lor (Nat.shiftLeft 625500016419986 64) 5287949756370127009
def sub4294967295FrontNat395 : ℕ := Nat.lor (Nat.shiftLeft 660679959339666 64) 2946069154061224097
def sub4294967295FrontNat396 : ℕ := Nat.lor (Nat.shiftLeft 660684255339146 64) 2963810735174322209
def sub4294967295FrontNat397 : ℕ := Nat.lor (Nat.shiftLeft 625220775388306 64) 5270212434790848673
def sub4294967295FrontNat398 : ℕ := Nat.lor (Nat.shiftLeft 625229366355086 64) 5251920888484206689
def sub4294967295FrontNat399 : ℕ := Nat.lor (Nat.shiftLeft 660959132198026 64) 5251630549785516065
def sub4294967295FrontNat400 : ℕ := Nat.lor (Nat.shiftLeft 660954836165774 64) 5251916490454472801
def sub4294967295FrontNat401 : ℕ := Nat.lor (Nat.shiftLeft 660963562447758 64) 4135309726756509857
def sub4294967295FrontNat402 : ℕ := Nat.lor (Nat.shiftLeft 1048335 64) 18446737463216963487
def sub4294967295FrontNat403 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat402 64) 14843582896563681279
def sub4294967295FrontNat404 : ℕ := Nat.lor (Nat.shiftLeft 760603 64) 6907941820064858268
def sub4294967295FrontNat405 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat404 64) 14546626769774837759
def sub4294967295FrontNat406 : ℕ := Nat.lor (Nat.shiftLeft 287748 64) 11538795643152105219
def sub4294967295FrontNat407 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat406 64) 297237601765556224
def sub4294967295FrontW43 : W := ⟨859045887, sub4294967295FrontNat403, sub4294967295FrontNat405, sub4294967295FrontNat407, sub4294967295FrontNat144, 0, sub4294967295FrontNat145, sub4294967295FrontNat145⟩
def sub4294967295FrontNat408 : ℕ := Nat.lor (Nat.shiftLeft 660963562447498 64) 2982388222149400737
def sub4294967295FrontNat409 : ℕ := Nat.lor (Nat.shiftLeft 625504243212938 64) 2982383755333081248
def sub4294967295FrontNat410 : ℕ := Nat.lor (Nat.shiftLeft 625504243212678 64) 1829462250725972128
def sub4294967295FrontNat411 : ℕ := Nat.lor (Nat.shiftLeft 607637180326798 64) 4135305259956967584
def sub4294967295FrontNat412 : ℕ := Nat.lor (Nat.shiftLeft 607637180326538 64) 2982383755349858464
def sub4294967295FrontNat413 : ℕ := Nat.lor (Nat.shiftLeft 643366879060618 64) 2946346162254649504
def sub4294967295FrontNat414 : ℕ := Nat.lor (Nat.shiftLeft 643366879060358 64) 1793424657647540384
def sub4294967295FrontNat415 : ℕ := Nat.lor (Nat.shiftLeft 643362650153870 64) 4117286463417751712
def sub4294967295FrontNat416 : ℕ := Nat.lor (Nat.shiftLeft 643362650153610 64) 2964364958810642592
def sub4294967295FrontNat417 : ℕ := Nat.lor (Nat.shiftLeft 643371175060106 64) 2963806268391036960
def sub4294967295FrontNat418 : ℕ := Nat.lor (Nat.shiftLeft 643371175059846 64) 1810884763783927840
def sub4294967295FrontNat419 : ℕ := Nat.lor (Nat.shiftLeft 643371242152842 64) 4098994917111109728
def sub4294967295FrontNat420 : ℕ := Nat.lor (Nat.shiftLeft 643371242152582 64) 2946073412504000608
def sub4294967295FrontNat421 : ℕ := Nat.lor (Nat.shiftLeft 607907763266446 64) 4135023784980252832
def sub4294967295FrontNat422 : ℕ := Nat.lor (Nat.shiftLeft 643087706186126 64) 1793143182671349920
def sub4294967295FrontNat423 : ℕ := Nat.lor (Nat.shiftLeft 643092002185606 64) 1810884763784448032
def sub4294967295FrontNat424 : ℕ := Nat.lor (Nat.shiftLeft 607628522234766 64) 4117286463400974496
def sub4294967295FrontNat425 : ℕ := Nat.lor (Nat.shiftLeft 607637113201546 64) 4098994917094332512
def sub4294967295FrontNat426 : ℕ := Nat.lor (Nat.shiftLeft 643366879044486 64) 4098704578395641888
def sub4294967295FrontNat427 : ℕ := Nat.lor (Nat.shiftLeft 643362583012234 64) 4098990519064598624
def sub4294967295FrontNat428 : ℕ := Nat.lor (Nat.shiftLeft 643371309294218 64) 2982383755366635680
def sub4294967295FrontNat429 : ℕ := Nat.lor (Nat.shiftLeft 643371309293958 64) 1829462250759526560
def sub4294967295FrontNat430 : ℕ := Nat.lor (Nat.shiftLeft 607641474229390 64) 4135586734916905120
def sub4294967295FrontNat431 : ℕ := Nat.lor (Nat.shiftLeft 240 64) 3458772361263710322
def sub4294967295FrontNat432 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat431 64) 3603161177154258944
def sub4294967295FrontNat433 : ℕ := Nat.lor (Nat.shiftLeft 13520 64) 3607462067295354899
def sub4294967295FrontNat434 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat433 64) 2162150038734641152
def sub4294967295FrontNat435 : ℕ := Nat.lor (Nat.shiftLeft 32 64) 536871008
def sub4294967295FrontNat436 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat435 64) 2305843009213825024
def sub4294967295FrontNat437 : ℕ := Nat.lor (Nat.shiftLeft 13344 64) 148689707105386593
def sub4294967295FrontNat438 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat437 64) 3170674880008032256
def sub4294967295FrontNat439 : ℕ := Nat.lor (Nat.shiftLeft 17867063951364 64) 1152921504607109120
def sub4294967295FrontNat440 : ℕ := Nat.lor (Nat.shiftLeft 17867063951364 64) 1152921504623886336
def sub4294967295FrontW44 : W := ⟨1145324612, sub4294967295FrontNat432, sub4294967295FrontNat434, sub4294967295FrontNat436, sub4294967295FrontNat438, sub4294967295FrontNat439, 16777216, sub4294967295FrontNat440⟩
def sub4294967295FrontNat441 : ℕ := Nat.lor (Nat.shiftLeft 607637111104918 64) 6405396617801902241
def sub4294967295FrontNat442 : ℕ := Nat.lor (Nat.shiftLeft 67328 64) 3728982605683884062
def sub4294967295FrontNat443 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat442 64) 14129586434668044292
def sub4294967295FrontNat444 : ℕ := Nat.lor (Nat.shiftLeft 1344 64) 2341895755001102346
def sub4294967295FrontNat445 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat444 64) 6057904451539247104
def sub4294967295FrontNat446 : ℕ := Nat.lor (Nat.shiftLeft 66048 64) 1387108840924774420
def sub4294967295FrontNat447 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat446 64) 9224603489887322116
def sub4294967295FrontNat448 : ℕ := Nat.lor (Nat.shiftLeft 66112 64) 1387130831166767124
def sub4294967295FrontNat449 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat448 64) 10377524996645847044
def sub4294967295FrontNat450 : ℕ := Nat.lor (Nat.shiftLeft 17867131060224 64) 18018796555993088
def sub4294967295FrontNat451 : ℕ := Nat.lor (Nat.shiftLeft 1048576 64) 0
def sub4294967295FrontNat452 : ℕ := Nat.lor (Nat.shiftLeft 17867132108800 64) 18018796555993088
def sub4294967295FrontW45 : W := ⟨1347440720, sub4294967295FrontNat443, sub4294967295FrontNat445, sub4294967295FrontNat447, sub4294967295FrontNat449, sub4294967295FrontNat450, sub4294967295FrontNat451, sub4294967295FrontNat452⟩
def sub4294967295FrontNat453 : ℕ := Nat.lor (Nat.shiftLeft 625499947181462 64) 6423415414341118113
def sub4294967295FrontNat454 : ℕ := Nat.lor (Nat.shiftLeft 475123 64) 18428738468977311615
def sub4294967295FrontNat455 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat454 64) 17825106554189981708
def sub4294967295FrontNat456 : ℕ := Nat.lor (Nat.shiftLeft 1032155 64) 18437165125724012447
def sub4294967295FrontNat457 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat456 64) 16131893839437627391
def sub4294967295FrontNat458 : ℕ := Nat.lor (Nat.shiftLeft 557096 64) 8426657820442848
def sub4294967295FrontNat459 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat458 64) 2918473303675295731
def sub4294967295FrontNat460 : ℕ := Nat.lor (Nat.shiftLeft 4296032256 64) 16777216
def sub4294967295FrontW46 : W := ⟨4126537205, sub4294967295FrontNat455, sub4294967295FrontNat457, sub4294967295FrontNat436, sub4294967295FrontNat459, 0, sub4294967295FrontNat460, sub4294967295FrontNat460⟩
def sub4294967295FrontNat461 : ℕ := Nat.lor (Nat.shiftLeft 607641407104398 64) 6422856723938289697
def sub4294967295FrontNat462 : ℕ := Nat.lor (Nat.shiftLeft 79872 64) 3728981831841087507
def sub4294967295FrontNat463 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat462 64) 9316927282854567936
def sub4294967295FrontNat464 : ℕ := Nat.lor (Nat.shiftLeft 14466 64) 4258156965605539859
def sub4294967295FrontNat465 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat464 64) 10037397674748329984
def sub4294967295FrontNat466 : ℕ := Nat.lor (Nat.shiftLeft 65536 64) 54043229888184320
def sub4294967295FrontNat467 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat466 64) 105553183449088
def sub4294967295FrontNat468 : ℕ := Nat.lor (Nat.shiftLeft 65666 64) 637261593540820992
def sub4294967295FrontNat469 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat468 64) 720681498260660224
def sub4294967295FrontNat470 : ℕ := Nat.lor (Nat.shiftLeft 17867131060228 64) 281543696187456
def sub4294967295FrontNat471 : ℕ := Nat.lor (Nat.shiftLeft 16384 64) 0
def sub4294967295FrontNat472 : ℕ := Nat.lor (Nat.shiftLeft 17867131076612 64) 281543696187456
def sub4294967295FrontW47 : W := ⟨1426085120, sub4294967295FrontNat463, sub4294967295FrontNat465, sub4294967295FrontNat467, sub4294967295FrontNat469, sub4294967295FrontNat470, sub4294967295FrontNat471, sub4294967295FrontNat472⟩
def sub4294967295FrontNat473 : ℕ := Nat.lor (Nat.shiftLeft 625508537116050 64) 6405123868034476129
def sub4294967295FrontNat474 : ℕ := Nat.lor (Nat.shiftLeft 524275 64) 18445626969727434623
def sub4294967295FrontNat475 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat474 64) 18401567310922868748
def sub4294967295FrontNat476 : ℕ := Nat.lor (Nat.shiftLeft 802259 64) 13544672617379135259
def sub4294967295FrontNat477 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat476 64) 16131788319607355904
def sub4294967295FrontNat478 : ℕ := Nat.lor (Nat.shiftLeft 246304 64) 4901042313278521444
def sub4294967295FrontNat479 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat478 64) 2305948527970353164
def sub4294967295FrontNat480 : ℕ := Nat.lor (Nat.shiftLeft 770592 64) 4901130274208743524
def sub4294967295FrontNat481 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat480 64) 2342118064625193484
def sub4294967295FrontNat482 : ℕ := Nat.lor (Nat.shiftLeft 1064960 64) 18014399600001024
def sub4294967295FrontW48 : W := ⟨4283826005, sub4294967295FrontNat475, sub4294967295FrontNat477, sub4294967295FrontNat479, sub4294967295FrontNat481, 0, sub4294967295FrontNat482, sub4294967295FrontNat482⟩
def sub4294967295FrontNat483 : ℕ := Nat.lor (Nat.shiftLeft 607637246370710 64) 4135309726723479713
def sub4294967295FrontNat484 : ℕ := Nat.lor (Nat.shiftLeft 81907 64) 7522462597229
def sub4294967295FrontNat485 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat484 64) 8600573467339393036
def sub4294967295FrontNat486 : ℕ := Nat.lor (Nat.shiftLeft 9408 64) 2305851268802150403
def sub4294967295FrontNat487 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat486 64) 1585267069662789632
def sub4294967295FrontNat488 : ℕ := Nat.lor (Nat.shiftLeft 72499 64) 362389962860
def sub4294967295FrontNat489 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat488 64) 7015306397676603404
def sub4294967295FrontNat490 : ℕ := Nat.lor (Nat.shiftLeft 72499 64) 2305844471119478894
def sub4294967295FrontNat491 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat490 64) 7015306397676603404
def sub4294967295FrontNat492 : ℕ := Nat.lor (Nat.shiftLeft 17867063951616 64) 1152921504606846976
def sub4294967295FrontW49 : W := ⟨1431633920, sub4294967295FrontNat485, sub4294967295FrontNat487, sub4294967295FrontNat489, sub4294967295FrontNat491, sub4294967295FrontNat492, 0, sub4294967295FrontNat492⟩
def sub4294967295FrontNat493 : ℕ := Nat.lor (Nat.shiftLeft 625225136383126 64) 5287949756336834721
def sub4294967295FrontNat494 : ℕ := Nat.lor (Nat.shiftLeft 524287 64) 3728998081366466559
def sub4294967295FrontNat495 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat494 64) 17834080777759565838
def sub4294967295FrontNat496 : ℕ := Nat.lor (Nat.shiftLeft 1048575 64) 13545244382251712511
def sub4294967295FrontNat497 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat496 64) 18446640650897062430
def sub4294967295FrontNat498 : ℕ := Nat.lor (Nat.shiftLeft 524288 64) 9816246300885245952
def sub4294967295FrontNat499 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat498 64) 612700748064805392
def sub4294967295FrontNat500 : ℕ := Nat.lor (Nat.shiftLeft 279173939200 64) 281474993491968
def sub4294967295FrontW50 : W := ⟨4294923605, sub4294967295FrontNat495, sub4294967295FrontNat497, 70437463654400, sub4294967295FrontNat499, 0, sub4294967295FrontNat500, sub4294967295FrontNat500⟩
def sub4294967295FrontNat501 : ℕ := Nat.lor (Nat.shiftLeft 625779054027918 64) 4099553539868207264
def sub4294967295FrontNat502 : ℕ := Nat.lor (Nat.shiftLeft 625783350027406 64) 4117009316677560352
def sub4294967295FrontNat503 : ℕ := Nat.lor (Nat.shiftLeft 643096497431698 64) 5288231231346841761
def sub4294967295FrontNat504 : ℕ := Nat.lor (Nat.shiftLeft 625504244278158 64) 4135305259956967584
def sub4294967295FrontNat505 : ℕ := Nat.lor (Nat.shiftLeft 643371240056206 64) 6404833529352562721
def sub4294967295FrontNat506 : ℕ := Nat.lor (Nat.shiftLeft 643366944023954 64) 6405119470021519457
def sub4294967295FrontNat507 : ℕ := Nat.lor (Nat.shiftLeft 643092067197846 64) 4099272133628270753
def sub4294967295FrontNat508 : ℕ := Nat.lor (Nat.shiftLeft 642817255351446 64) 5269930959814396065
def sub4294967295FrontNat509 : ℕ := Nat.lor (Nat.shiftLeft 643096363197326 64) 4117013714741368865
def sub4294967295FrontNat510 : ℕ := Nat.lor (Nat.shiftLeft 642817257415826 64) 5251920888484464737
def sub4294967295FrontNat511 : ℕ := Nat.lor (Nat.shiftLeft 607641540273558 64) 6441434210897111201
def sub4294967295FrontNat512 : ℕ := Nat.lor (Nat.shiftLeft 589770046088598 64) 6405396617785125025
def sub4294967295FrontNat513 : ℕ := Nat.lor (Nat.shiftLeft 589774342088078 64) 6422856723921512481
def sub4294967295FrontNat514 : ℕ := Nat.lor (Nat.shiftLeft 589770181354390 64) 4135309726706702497
def sub4294967295FrontNat515 : ℕ := Nat.lor (Nat.shiftLeft 607916351071374 64) 4135586734916905120
def sub4294967295FrontNat516 : ℕ := Nat.lor (Nat.shiftLeft 625504175039894 64) 6405396617785125025
def sub4294967295FrontNat517 : ℕ := Nat.lor (Nat.shiftLeft 607632883246486 64) 6423415414357895329
def sub4294967295FrontNat518 : ℕ := Nat.lor (Nat.shiftLeft 589765818230166 64) 6423415414341118113
def sub4294967295FrontNat519 : ℕ := Nat.lor (Nat.shiftLeft 625508470007182 64) 6422856723921512481
def sub4294967295FrontNat520 : ℕ := Nat.lor (Nat.shiftLeft 607641474213266 64) 6405123868051253345
def sub4294967295FrontNat521 : ℕ := Nat.lor (Nat.shiftLeft 589774409196946 64) 6405123868034476129
def sub4294967295FrontNat522 : ℕ := Nat.lor (Nat.shiftLeft 625229431350166 64) 4135309726706702497
def sub4294967295FrontNat523 : ℕ := Nat.lor (Nat.shiftLeft 607632951403670 64) 5287949756353611937
def sub4294967295FrontNat524 : ℕ := Nat.lor (Nat.shiftLeft 589765886387350 64) 5287949756336834721
def sub4294967295FrontNat525 : ℕ := Nat.lor (Nat.shiftLeft 607911989011598 64) 4099553539851430048
def sub4294967295FrontNat526 : ℕ := Nat.lor (Nat.shiftLeft 607916285011086 64) 4117009316660783136
def sub4294967295FrontNat527 : ℕ := Nat.lor (Nat.shiftLeft 625229432415378 64) 5288231231330064545
def sub4294967295FrontNat528 : ℕ := Nat.lor (Nat.shiftLeft 607637179261838 64) 4135305259940190368
def sub4294967295FrontNat529 : ℕ := Nat.lor (Nat.shiftLeft 625504175039886 64) 6404833529335785505
def sub4294967295FrontNat530 : ℕ := Nat.lor (Nat.shiftLeft 625499879007634 64) 6405119470004742241
def sub4294967295FrontNat531 : ℕ := Nat.lor (Nat.shiftLeft 625225002181526 64) 4099272133611493537
def sub4294967295FrontNat532 : ℕ := Nat.lor (Nat.shiftLeft 624950190335126 64) 5269930959797618849
def sub4294967295FrontNat533 : ℕ := Nat.lor (Nat.shiftLeft 625229298181006 64) 4117013714724591649
def sub4294967295FrontNat534 : ℕ := Nat.lor (Nat.shiftLeft 624950192399506 64) 5251920888467687521
def sub4294967295FrontNat535 : ℕ := Nat.lor (Nat.shiftLeft 643362649073046 64) 6405396617801902241
def sub4294967295FrontNat536 : ℕ := Nat.lor (Nat.shiftLeft 573452 64) 18005604732240000
def sub4294967295FrontNat537 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat536 64) 621637519519569907
def sub4294967295FrontNat538 : ℕ := Nat.lor (Nat.shiftLeft 16420 64) 9578947985539168
def sub4294967295FrontNat539 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat538 64) 2314850234271924224
def sub4294967295FrontNat540 : ℕ := Nat.lor (Nat.shiftLeft 557064 64) 8426657283571840
def sub4294967295FrontNat541 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat540 64) 612630294461470707
def sub4294967295FrontW51 : W := ⟨168430090, sub4294967295FrontNat537, sub4294967295FrontNat539, sub4294967295FrontNat541, sub4294967295FrontNat459, sub4294967295FrontNat460, 0, sub4294967295FrontNat460⟩
def sub4294967295FrontNat542 : ℕ := Nat.lor (Nat.shiftLeft 625499812996502 64) 6387377821262686369
def sub4294967295FrontNat543 : ℕ := Nat.lor (Nat.shiftLeft 981247 64) 14717761468025667553
def sub4294967295FrontNat544 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat543 64) 4317157639041507323
def sub4294967295FrontNat545 : ℕ := Nat.lor (Nat.shiftLeft 1047231 64) 16104848318708449269
def sub4294967295FrontNat546 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat545 64) 12388839622170304511
def sub4294967295FrontNat547 : ℕ := Nat.lor (Nat.shiftLeft 64 64) 21990241992704
def sub4294967295FrontNat548 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat547 64) 1152921506758524928
def sub4294967295FrontW52 : W := ⟨2947526575, sub4294967295FrontNat544, sub4294967295FrontNat546, sub4294967295FrontNat548, sub4294967295FrontNat449, sub4294967295FrontNat451, sub4294967295FrontNat450, sub4294967295FrontNat452⟩
def sub4294967295FrontNat549 : ℕ := Nat.lor (Nat.shiftLeft 643637459903630 64) 4099549141838473376
def sub4294967295FrontNat550 : ℕ := Nat.lor (Nat.shiftLeft 240 64) 14572942685372512
def sub4294967295FrontNat551 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat550 64) 4179762688446044224
def sub4294967295FrontNat552 : ℕ := Nat.lor (Nat.shiftLeft 28852 64) 1311191958722445425
def sub4294967295FrontNat553 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat552 64) 3035848391690164224
def sub4294967295FrontNat554 : ℕ := Nat.lor (Nat.shiftLeft 64 64) 426610513149952
def sub4294967295FrontNat555 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat554 64) 1152921504611041344
def sub4294967295FrontNat556 : ℕ := Nat.lor (Nat.shiftLeft 28740 64) 1297472237063372817
def sub4294967295FrontNat557 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat556 64) 1161928712466202688
def sub4294967295FrontNat558 : ℕ := Nat.lor (Nat.shiftLeft 4296015876 64) 1152921504607109120
def sub4294967295FrontNat559 : ℕ := Nat.lor (Nat.shiftLeft 67108864 64) 4398046511104
def sub4294967295FrontNat560 : ℕ := Nat.lor (Nat.shiftLeft 4363124740 64) 1152925902653620224
def sub4294967295FrontW53 : W := ⟨202116108, sub4294967295FrontNat551, sub4294967295FrontNat553, sub4294967295FrontNat555, sub4294967295FrontNat557, sub4294967295FrontNat558, sub4294967295FrontNat559, sub4294967295FrontNat560⟩
def sub4294967295FrontNat561 : ℕ := Nat.lor (Nat.shiftLeft 661229645931918 64) 6386819130859857953
def sub4294967295FrontNat562 : ℕ := Nat.lor (Nat.shiftLeft 63488 64) 16888569813532673
def sub4294967295FrontNat563 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat562 64) 668784549096079360
def sub4294967295FrontNat564 : ℕ := Nat.lor (Nat.shiftLeft 14466 64) 1961320058269466641
def sub4294967295FrontNat565 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat564 64) 10037397674211459072
def sub4294967295FrontNat566 : ℕ := Nat.lor (Nat.shiftLeft 49152 64) 1125899915231232
def sub4294967295FrontNat567 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat566 64) 0
def sub4294967295FrontNat568 : ℕ := Nat.lor (Nat.shiftLeft 49282 64) 1946683288286396432
def sub4294967295FrontNat569 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat568 64) 9368613125115379712
def sub4294967295FrontNat570 : ℕ := Nat.lor (Nat.shiftLeft 4363124740 64) 281543696187456
def sub4294967295FrontNat571 : ℕ := Nat.lor (Nat.shiftLeft 4363124740 64) 18295942205669440
def sub4294967295FrontW54 : W := ⟨251662080, sub4294967295FrontNat563, sub4294967295FrontNat565, sub4294967295FrontNat567, sub4294967295FrontNat569, sub4294967295FrontNat570, 18014398509481984, sub4294967295FrontNat571⟩
def sub4294967295FrontNat572 : ℕ := Nat.lor (Nat.shiftLeft 661233941931410 64) 6387096275435792481
def sub4294967295FrontNat573 : ℕ := Nat.lor (Nat.shiftLeft 1046783 64) 18446743230803345395
def sub4294967295FrontNat574 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat573 64) 13541761129532882939
def sub4294967295FrontNat575 : ℕ := Nat.lor (Nat.shiftLeft 817335 64) 13509192717699645299
def sub4294967295FrontNat576 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat575 64) 12388734102876903936
def sub4294967295FrontNat577 : ℕ := Nat.lor (Nat.shiftLeft 229448 64) 4937550513103700096
def sub4294967295FrontNat578 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat577 64) 1153027026655979003
def sub4294967295FrontNat579 : ℕ := Nat.lor (Nat.shiftLeft 67125248 64) 18018797629734912
def sub4294967295FrontW55 : W := ⟨4279238415, sub4294967295FrontNat574, sub4294967295FrontNat576, sub4294967295FrontNat578, sub4294967295FrontNat578, 0, sub4294967295FrontNat579, sub4294967295FrontNat579⟩
def sub4294967295FrontNat580 : ℕ := Nat.lor (Nat.shiftLeft 660954835149718 64) 4099272133645047969
def sub4294967295FrontNat581 : ℕ := Nat.lor (Nat.shiftLeft 63743 64) 15475682574561
def sub4294967295FrontNat582 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat581 64) 3704492178428004362
def sub4294967295FrontNat583 : ℕ := Nat.lor (Nat.shiftLeft 24740 64) 9581160229240929
def sub4294967295FrontNat584 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat583 64) 2458965422618312704
def sub4294967295FrontNat585 : ℕ := Nat.lor (Nat.shiftLeft 39003 64) 4466808979584
def sub4294967295FrontNat586 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat585 64) 1245526773023115274
def sub4294967295FrontNat587 : ℕ := Nat.lor (Nat.shiftLeft 39003 64) 9574618164625536
def sub4294967295FrontNat588 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat587 64) 1245526790236538890
def sub4294967295FrontNat589 : ℕ := Nat.lor (Nat.shiftLeft 4296016128 64) 1152921504606846976
def sub4294967295FrontW56 : W := ⟨252641280, sub4294967295FrontNat582, sub4294967295FrontNat584, sub4294967295FrontNat586, sub4294967295FrontNat588, sub4294967295FrontNat589, 0, sub4294967295FrontNat589⟩
def sub4294967295FrontNat590 : ℕ := Nat.lor (Nat.shiftLeft 660679891182742 64) 5233893366719187105
def sub4294967295FrontNat591 : ℕ := Nat.lor (Nat.shiftLeft 1048575 64) 18013127194845165
def sub4294967295FrontNat592 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat591 64) 9222213151522480127
def sub4294967295FrontNat593 : ℕ := Nat.lor (Nat.shiftLeft 1048319 64) 13509197683809058807
def sub4294967295FrontNat594 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat593 64) 13829888080674216478
def sub4294967295FrontNat595 : ℕ := Nat.lor (Nat.shiftLeft 256 64) 1601163942690824
def sub4294967295FrontNat596 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat595 64) 4616823007619319265
def sub4294967295FrontNat597 : ℕ := Nat.lor (Nat.shiftLeft 256 64) 13494386884499595290
def sub4294967295FrontNat598 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat597 64) 13841320944390374881
def sub4294967295FrontNat599 : ℕ := Nat.lor (Nat.shiftLeft 279239983104 64) 18300271532707840
def sub4294967295FrontW57 : W := ⟨4294905615, sub4294967295FrontNat592, sub4294967295FrontNat594, sub4294967295FrontNat596, sub4294967295FrontNat598, 0, sub4294967295FrontNat599, sub4294967295FrontNat599⟩
def sub4294967295FrontNat600 : ℕ := Nat.lor (Nat.shiftLeft 625779052962958 64) 4117567938377689248
def sub4294967295FrontNat601 : ℕ := Nat.lor (Nat.shiftLeft 643371171898766 64) 6404837927382296609
def sub4294967295FrontNat602 : ℕ := Nat.lor (Nat.shiftLeft 625504176104850 64) 6387105071512037473
def sub4294967295FrontNat603 : ℕ := Nat.lor (Nat.shiftLeft 643092133241750 64) 4117290930167486625
def sub4294967295FrontNat604 : ℕ := Nat.lor (Nat.shiftLeft 625495653295254 64) 5269930959814396065
def sub4294967295FrontNat605 : ℕ := Nat.lor (Nat.shiftLeft 643646051918990 64) 4098990520138344480
def sub4294967295FrontNat606 : ℕ := Nat.lor (Nat.shiftLeft 660959199323282 64) 5270212434807625889
def sub4294967295FrontNat607 : ℕ := Nat.lor (Nat.shiftLeft 643366946169742 64) 4117286463417751712
def sub4294967295FrontNat608 : ℕ := Nat.lor (Nat.shiftLeft 660959065088910 64) 4098994918202152993
def sub4294967295FrontNat609 : ℕ := Nat.lor (Nat.shiftLeft 660679959307410 64) 5233902091945248865
def sub4294967295FrontNat610 : ℕ := Nat.lor (Nat.shiftLeft 661229645948310 64) 6387377821279463585
def sub4294967295FrontNat611 : ℕ := Nat.lor (Nat.shiftLeft 643371307181462 64) 6423415414374672545
def sub4294967295FrontNat612 : ℕ := Nat.lor (Nat.shiftLeft 625504242165142 64) 6423415414357895329
def sub4294967295FrontNat613 : ℕ := Nat.lor (Nat.shiftLeft 643646119044242 64) 5270489443001575584
def sub4294967295FrontNat614 : ℕ := Nat.lor (Nat.shiftLeft 643358285948310 64) 6387377821245909153
def sub4294967295FrontNat615 : ℕ := Nat.lor (Nat.shiftLeft 625495449871766 64) 6369359024706693281
def sub4294967295FrontNat616 : ℕ := Nat.lor (Nat.shiftLeft 643633096778894 64) 4081530345282480288
def sub4294967295FrontNat617 : ℕ := Nat.lor (Nat.shiftLeft 661225282807182 64) 6368800334303864865
def sub4294967295FrontNat618 : ℕ := Nat.lor (Nat.shiftLeft 661229578806674 64) 6369077478879799393
def sub4294967295FrontNat619 : ℕ := Nat.lor (Nat.shiftLeft 660950472024982 64) 4081253337089054881
def sub4294967295FrontNat620 : ℕ := Nat.lor (Nat.shiftLeft 660675528058006 64) 5215874570163194017
def sub4294967295FrontNat621 : ℕ := Nat.lor (Nat.shiftLeft 643366876931478 64) 6387377821245909153
def sub4294967295FrontNat622 : ℕ := Nat.lor (Nat.shiftLeft 643362513806742 64) 6369359024689916065
def sub4294967295FrontNat623 : ℕ := Nat.lor (Nat.shiftLeft 625495585138070 64) 6405396617818679457
def sub4294967295FrontNat624 : ℕ := Nat.lor (Nat.shiftLeft 625491222013334 64) 6387377821262686369
def sub4294967295FrontNat625 : ℕ := Nat.lor (Nat.shiftLeft 643641755919502 64) 4081534743328991392
def sub4294967295FrontNat626 : ℕ := Nat.lor (Nat.shiftLeft 643637392794766 64) 4063515946772998304
def sub4294967295FrontNat627 : ℕ := Nat.lor (Nat.shiftLeft 661233941947790 64) 6386814732813346849
def sub4294967295FrontNat628 : ℕ := Nat.lor (Nat.shiftLeft 661229578823054 64) 6368795936257353761
def sub4294967295FrontNat629 : ℕ := Nat.lor (Nat.shiftLeft 661229645915538 64) 6387100673482303585
def sub4294967295FrontNat630 : ℕ := Nat.lor (Nat.shiftLeft 661225282790802 64) 6369081876926310497
def sub4294967295FrontNat631 : ℕ := Nat.lor (Nat.shiftLeft 660954769089430 64) 4081253337089054881
def sub4294967295FrontNat632 : ℕ := Nat.lor (Nat.shiftLeft 660950405964694 64) 4063234540533061793
def sub4294967295FrontNat633 : ℕ := Nat.lor (Nat.shiftLeft 660679957243030 64) 5251912163275180193
def sub4294967295FrontNat634 : ℕ := Nat.lor (Nat.shiftLeft 660675594118294 64) 5233893366719187105
def sub4294967295FrontNat635 : ℕ := Nat.lor (Nat.shiftLeft 625774689838222 64) 4099549141821696160
def sub4294967295FrontNat636 : ℕ := Nat.lor (Nat.shiftLeft 643366808774030 64) 6386819130826303521
def sub4294967295FrontNat637 : ℕ := Nat.lor (Nat.shiftLeft 625499812980114 64) 6369086274956044385
def sub4294967295FrontNat638 : ℕ := Nat.lor (Nat.shiftLeft 643087770117014 64) 4099272133611493537
def sub4294967295FrontNat639 : ℕ := Nat.lor (Nat.shiftLeft 625491290170518 64) 5251912163258402977
def sub4294967295FrontNat640 : ℕ := Nat.lor (Nat.shiftLeft 643641688794254 64) 4080971723582351392
def sub4294967295FrontNat641 : ℕ := Nat.lor (Nat.shiftLeft 660954836198546 64) 5252193638251632801
def sub4294967295FrontNat642 : ℕ := Nat.lor (Nat.shiftLeft 643362583045006 64) 4099267666861758624
def sub4294967295FrontNat643 : ℕ := Nat.lor (Nat.shiftLeft 660954701964174 64) 4080976121646159905
def sub4294967295FrontNat644 : ℕ := Nat.lor (Nat.shiftLeft 660675596182674 64) 5215883295389255777
def sub4294967295FrontNat645 : ℕ := Nat.lor (Nat.shiftLeft 643366944056726 64) 6405396617818679457
def sub4294967295FrontNat646 : ℕ := Nat.lor (Nat.shiftLeft 625499879040406 64) 6405396617801902241
def sub4294967295FrontNat647 : ℕ := Nat.lor (Nat.shiftLeft 643641755919506 64) 5252470646445582496
def sub4294967295FrontNat648 : ℕ := Nat.lor (Nat.shiftLeft 643375535007118 64) 6386827924771842081
def sub4294967295FrontNat649 : ℕ := Nat.lor (Nat.shiftLeft 524300 64) 1117103982116992
def sub4294967295FrontNat650 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat649 64) 45176762786682867
def sub4294967295FrontNat651 : ℕ := Nat.lor (Nat.shiftLeft 246316 64) 4902071456330416356
def sub4294967295FrontNat652 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat651 64) 2314955754102195711
def sub4294967295FrontNat653 : ℕ := Nat.lor (Nat.shiftLeft 524288 64) 87960930222080
def sub4294967295FrontNat654 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat653 64) 36169536654840320
def sub4294967295FrontW58 : W := ⟨11141290, sub4294967295FrontNat650, sub4294967295FrontNat652, sub4294967295FrontNat654, sub4294967295FrontNat481, sub4294967295FrontNat482, 0, sub4294967295FrontNat482⟩
def sub4294967295FrontNat655 : ℕ := Nat.lor (Nat.shiftLeft 643650347902090 64) 4080980448808413216
def sub4294967295FrontNat656 : ℕ := Nat.lor (Nat.shiftLeft 240 64) 1062141655777376
def sub4294967295FrontNat657 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat656 64) 3603301931847653440
def sub4294967295FrontNat658 : ℕ := Nat.lor (Nat.shiftLeft 17524 64) 4612614556554362976
def sub4294967295FrontNat659 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat658 64) 3756437521656060096
def sub4294967295FrontNat660 : ℕ := Nat.lor (Nat.shiftLeft 128 64) 142949396512768
def sub4294967295FrontNat661 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat660 64) 144115188344291328
def sub4294967295FrontNat662 : ℕ := Nat.lor (Nat.shiftLeft 17540 64) 4611838313691611136
def sub4294967295FrontNat663 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat662 64) 441365966496989312
def sub4294967295FrontNat664 : ℕ := Nat.lor (Nat.shiftLeft 16388 64) 1170935904190332928
def sub4294967295FrontNat665 : ℕ := Nat.lor (Nat.shiftLeft 67108864 64) 68719476736
def sub4294967295FrontNat666 : ℕ := Nat.lor (Nat.shiftLeft 67125252 64) 1170935972909809664
def sub4294967295FrontW59 : W := ⟨13369548, sub4294967295FrontNat657, sub4294967295FrontNat659, sub4294967295FrontNat661, sub4294967295FrontNat663, sub4294967295FrontNat664, sub4294967295FrontNat665, sub4294967295FrontNat666⟩
def sub4294967295FrontNat667 : ℕ := Nat.lor (Nat.shiftLeft 661238237930894 64) 6386819128712374305
def sub4294967295FrontNat668 : ℕ := Nat.lor (Nat.shiftLeft 1792 64) 842906206220
def sub4294967295FrontNat669 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat668 64) 4904982944176668676
def sub4294967295FrontNat670 : ℕ := Nat.lor (Nat.shiftLeft 231240 64) 4937551356009906316
def sub4294967295FrontNat671 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat670 64) 6058009970832647679
def sub4294967295FrontW60 : W := ⟨15728880, sub4294967295FrontNat669, sub4294967295FrontNat671, 0, sub4294967295FrontNat578, sub4294967295FrontNat579, 0, sub4294967295FrontNat579⟩
def sub4294967295FrontNat672 : ℕ := Nat.lor (Nat.shiftLeft 660963428180878 64) 4080703440614987809
def sub4294967295FrontNat673 : ℕ := Nat.lor (Nat.shiftLeft 2047 64) 16249525371116
def sub4294967295FrontNat674 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat673 64) 8517151330241480718
def sub4294967295FrontNat675 : ℕ := Nat.lor (Nat.shiftLeft 247404 64) 576712692728036
def sub4294967295FrontNat676 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat675 64) 3756004212069236766
def sub4294967295FrontNat677 : ℕ := Nat.lor (Nat.shiftLeft 403 64) 2486786064392
def sub4294967295FrontNat678 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat677 64) 4761149231329708032
def sub4294967295FrontNat679 : ℕ := Nat.lor (Nat.shiftLeft 246163 64) 565436739485704
def sub4294967295FrontNat680 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat679 64) 4761151344487172112
def sub4294967295FrontNat681 : ℕ := Nat.lor (Nat.shiftLeft 16640 64) 1170935904190070784
def sub4294967295FrontNat682 : ℕ := Nat.lor (Nat.shiftLeft 16640 64) 1171217379166781440
def sub4294967295FrontW61 : W := ⟨16711680, sub4294967295FrontNat674, sub4294967295FrontNat676, sub4294967295FrontNat678, sub4294967295FrontNat680, sub4294967295FrontNat681, 281474976710656, sub4294967295FrontNat682⟩
def sub4294967295FrontNat683 : ℕ := Nat.lor (Nat.shiftLeft 625783348962442 64) 4117290791654271072
def sub4294967295FrontNat684 : ℕ := Nat.lor (Nat.shiftLeft 643371172930962 64) 6387100674522490977
def sub4294967295FrontNat685 : ℕ := Nat.lor (Nat.shiftLeft 625499881137554 64) 6405119471095261281
def sub4294967295FrontNat686 : ℕ := Nat.lor (Nat.shiftLeft 643096429241234 64) 4117013783444068449
def sub4294967295FrontNat687 : ℕ := Nat.lor (Nat.shiftLeft 625499949294738 64) 5269653813090977889
def sub4294967295FrontNat688 : ℕ := Nat.lor (Nat.shiftLeft 643646051918986 64) 4081257596605573216
def sub4294967295FrontNat689 : ℕ := Nat.lor (Nat.shiftLeft 660963495322766 64) 5269935288084207713
def sub4294967295FrontNat690 : ℕ := Nat.lor (Nat.shiftLeft 643371242169226 64) 4117009316694333536
def sub4294967295FrontNat691 : ℕ := Nat.lor (Nat.shiftLeft 660959065088914 64) 4080976190365636705
def sub4294967295FrontNat692 : ℕ := Nat.lor (Nat.shiftLeft 660684253242514 64) 5251635016551762017
def sub4294967295FrontNat693 : ℕ := Nat.lor (Nat.shiftLeft 643375603180946 64) 6423138267651254369
def sub4294967295FrontNat694 : ℕ := Nat.lor (Nat.shiftLeft 625508538164626 64) 6423138267634477153
def sub4294967295FrontNat695 : ℕ := Nat.lor (Nat.shiftLeft 643650415043726 64) 5270212296278157408
def sub4294967295FrontNat696 : ℕ := Nat.lor (Nat.shiftLeft 661238305072530 64) 6405119471112038497
def sub4294967295FrontNat697 : ℕ := Nat.lor (Nat.shiftLeft 661233941947794 64) 6387100674556045409
def sub4294967295FrontNat698 : ℕ := Nat.lor (Nat.shiftLeft 625508472104334 64) 6386827924788619297
def sub4294967295FrontNat699 : ℕ := Nat.lor (Nat.shiftLeft 661233941915022 64) 6386823526758885409
def sub4294967295FrontNat700 : ℕ := Nat.lor (Nat.shiftLeft 660684255306894 64) 5233624945221830689
def sub4294967295FrontNat701 : ℕ := Nat.lor (Nat.shiftLeft 625783281837190 64) 4098994848374859808
def sub4294967295FrontNat702 : ℕ := Nat.lor (Nat.shiftLeft 643371105805710 64) 6368804731243079713
def sub4294967295FrontNat703 : ℕ := Nat.lor (Nat.shiftLeft 625499814012302 64) 6386823527815850017
def sub4294967295FrontNat704 : ℕ := Nat.lor (Nat.shiftLeft 643096362115982 64) 4098717840164657185
def sub4294967295FrontNat705 : ℕ := Nat.lor (Nat.shiftLeft 625499882169486 64) 5251357869811566625
def sub4294967295FrontNat706 : ℕ := Nat.lor (Nat.shiftLeft 643645984793734 64) 4062961653326161952
def sub4294967295FrontNat707 : ℕ := Nat.lor (Nat.shiftLeft 660963428197514 64) 5251639344804796449
def sub4294967295FrontNat708 : ℕ := Nat.lor (Nat.shiftLeft 643371175043974 64) 4098713373414922272
def sub4294967295FrontNat709 : ℕ := Nat.lor (Nat.shiftLeft 660958997963662 64) 4062680247086225441
def sub4294967295FrontNat710 : ℕ := Nat.lor (Nat.shiftLeft 660684186117262 64) 5233339073272350753
def sub4294967295FrontNat711 : ℕ := Nat.lor (Nat.shiftLeft 643375536055694 64) 6404842324371843105
def sub4294967295FrontNat712 : ℕ := Nat.lor (Nat.shiftLeft 625508471039374 64) 6404842324355065889
def sub4294967295FrontNat713 : ℕ := Nat.lor (Nat.shiftLeft 643650347918474 64) 5251916352998746144
def sub4294967295FrontNat714 : ℕ := Nat.lor (Nat.shiftLeft 661238237947278 64) 6386823527832627233
def sub4294967295FrontNat715 : ℕ := Nat.lor (Nat.shiftLeft 661233874822542 64) 6368804731276634145
def sub4294967295FrontNat716 : ℕ := Nat.lor (Nat.shiftLeft 625225138512534 64) 2982106747156695201
def sub4294967295FrontNat717 : ℕ := Nat.lor (Nat.shiftLeft 966668 64) 18446736551246954386
def sub4294967295FrontNat718 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat717 64) 9846170606370158579
def sub4294967295FrontNat719 : ℕ := Nat.lor (Nat.shiftLeft 1039167 64) 16140892804907401212
def sub4294967295FrontNat720 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat719 64) 16861477004046761983
def sub4294967295FrontNat721 : ℕ := Nat.lor (Nat.shiftLeft 2305844108729516034 64) 0
def sub4294967295FrontW62 : W := ⟨2863333375, sub4294967295FrontNat718, sub4294967295FrontNat720, sub4294967295FrontNat721, sub4294967295FrontNat491, 0, sub4294967295FrontNat492, sub4294967295FrontNat492⟩
def sub4294967295FrontNat722 : ℕ := Nat.lor (Nat.shiftLeft 643092136420246 64) 4135023784997554336
def sub4294967295FrontNat723 : ℕ := Nat.lor (Nat.shiftLeft 524528 64) 18446734365612957810
def sub4294967295FrontNat724 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat723 64) 13440322409934094321
def sub4294967295FrontNat725 : ℕ := Nat.lor (Nat.shiftLeft 818679 64) 18446744055422386043
def sub4294967295FrontNat726 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat725 64) 18446741976691769313
def sub4294967295FrontNat727 : ℕ := Nat.lor (Nat.shiftLeft 294151 64) 9689809428233
def sub4294967295FrontNat728 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat727 64) 5006419566757675024
def sub4294967295FrontNat729 : ℕ := Nat.lor (Nat.shiftLeft 17592253153536 64) 1152925971389612033
def sub4294967295FrontW63 : W := ⟨3435986943, sub4294967295FrontNat724, sub4294967295FrontNat726, 16, sub4294967295FrontNat728, 0, sub4294967295FrontNat729, sub4294967295FrontNat729⟩
def sub4294967295FrontNat730 : ℕ := Nat.lor (Nat.shiftLeft 660680025399958 64) 2964087950617479329
def sub4294967295FrontNat731 : ℕ := Nat.lor (Nat.shiftLeft 984832 64) 18446728598026977054
def sub4294967295FrontNat732 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat731 64) 14742251895281547253
def sub4294967295FrontNat733 : ℕ := Nat.lor (Nat.shiftLeft 1023835 64) 18437162913480310686
def sub4294967295FrontNat734 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat733 64) 15987778651091238911
def sub4294967295FrontNat735 : ℕ := Nat.lor (Nat.shiftLeft 9570151355645952 64) 17213423616
def sub4294967295FrontW64 : W := ⟨4042326015, sub4294967295FrontNat732, sub4294967295FrontNat734, sub4294967295FrontNat735, sub4294967295FrontNat588, 0, sub4294967295FrontNat589, sub4294967295FrontNat589⟩
def sub4294967295FrontNat736 : ℕ := Nat.lor (Nat.shiftLeft 660684322431634 64) 2945796404310837345
def sub4294967295FrontNat737 : ℕ := Nat.lor (Nat.shiftLeft 1046528 64) 18446727824184180499
def sub4294967295FrontNat738 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat737 64) 9929592743468070897
def sub4294967295FrontNat739 : ℕ := Nat.lor (Nat.shiftLeft 801171 64) 18446167361016823579
def sub4294967295FrontNat740 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat739 64) 14690739861640314849
def sub4294967295FrontNat741 : ℕ := Nat.lor (Nat.shiftLeft 245760 64) 562949953421312
def sub4294967295FrontNat742 : ℕ := Nat.lor (Nat.shiftLeft sub4294967295FrontNat741 64) 2113157464080
def sub4294967295FrontW65 : W := ⟨4278255615, sub4294967295FrontNat738, sub4294967295FrontNat740, sub4294967295FrontNat742, sub4294967295FrontNat680, 281474976710656, sub4294967295FrontNat681, sub4294967295FrontNat682⟩
def sub4294967295FrontNat743 : ℕ := Nat.lor (Nat.shiftLeft 625504243213198 64) 2982383755350120608
def sub4294967295FrontNat744 : ℕ := Nat.lor (Nat.shiftLeft 643092067181718 64) 5252193638218340513
def sub4294967295FrontNat745 : ℕ := Nat.lor (Nat.shiftLeft 625220775388310 64) 5270212434791110817
def sub4294967295FrontNat746 : ℕ := Nat.lor (Nat.shiftLeft 643096362149006 64) 5269653744354727969
def sub4294967295FrontNat747 : ℕ := Nat.lor (Nat.shiftLeft 625229366355090 64) 5251920888484468833
def sub4294967295FrontNat748 : ℕ := Nat.lor (Nat.shiftLeft 643366946169742 64) 2946350560301422752
def sub4294967295FrontNat749 : ℕ := Nat.lor (Nat.shiftLeft 643371242169230 64) 2963806337110775840
def sub4294967295FrontNat750 : ℕ := Nat.lor (Nat.shiftLeft 660959132198030 64) 5251630549785778209
def sub4294967295FrontNat751 : ℕ := Nat.lor (Nat.shiftLeft 660954836165778 64) 5251916490454734945
def sub4294967295FrontNat752 : ℕ := Nat.lor (Nat.shiftLeft 643096497431702 64) 5288231231347103905
def sub4294967295FrontNat753 : ℕ := Nat.lor (Nat.shiftLeft 625229432415382 64) 5288231231330326689
def sub4294967295FrontNat754 : ℕ := Nat.lor (Nat.shiftLeft 643371309294482 64) 4135305259974006944
def sub4294967295FrontNat755 : ℕ := Nat.lor (Nat.shiftLeft 660959199323286 64) 5270212434807888033
def sub4294967295FrontNat756 : ℕ := Nat.lor (Nat.shiftLeft 660954836198550 64) 5252193638251894945
def sub4294967295FrontNat757 : ℕ := Nat.lor (Nat.shiftLeft 660963495322770 64) 5269935288084469857
def sub4294967295FrontNat758 : ℕ := Nat.lor (Nat.shiftLeft 660963428197518 64) 5251639344805058593
def sub4294967295FrontNat759 : ℕ := Nat.lor (Nat.shiftLeft 642817323491990 64) 2982106747139917985
def sub4294967295FrontNat760 : ℕ := Nat.lor (Nat.shiftLeft 660684389573522 64) 4135028251780057249
def sub4294967295FrontNat761 : ℕ := Nat.lor (Nat.shiftLeft 643092136419982 64) 2982102280390183072
def sub4294967295FrontNat762 : ℕ := Nat.lor (Nat.shiftLeft 660679959339670 64) 2946069154061486241
def sub4294967295FrontNat763 : ℕ := Nat.lor (Nat.shiftLeft 660684255339150 64) 2963810735174584353
def sub4294967295FrontNat764 : ℕ := Nat.lor (Nat.shiftLeft 625225070338702 64) 1829180775766558880
def sub4294967295FrontNat765 : ℕ := Nat.lor (Nat.shiftLeft 642812894307222 64) 4098990658634778785
def sub4294967295FrontNat766 : ℕ := Nat.lor (Nat.shiftLeft 624941602513814 64) 4117009455207549089
def sub4294967295FrontNat767 : ℕ := Nat.lor (Nat.shiftLeft 642817189274510 64) 4116450764771166241
def sub4294967295FrontNat768 : ℕ := Nat.lor (Nat.shiftLeft 624950193480594 64) 4098717908900907105
def sub4294967295FrontNat769 : ℕ := Nat.lor (Nat.shiftLeft 643087773295246 64) 1793147580717861024
def sub4294967295FrontNat770 : ℕ := Nat.lor (Nat.shiftLeft 643092069294734 64) 1810603357527214112
def sub4294967295FrontNat771 : ℕ := Nat.lor (Nat.shiftLeft 660679959323534 64) 4098427570202216481
def sub4294967295FrontNat772 : ℕ := Nat.lor (Nat.shiftLeft 660675663291282 64) 4098713510871173217
def sub4294967295FrontNat773 : ℕ := Nat.lor (Nat.shiftLeft 642817324557206 64) 4135028251763542177
def sub4294967295FrontNat774 : ℕ := Nat.lor (Nat.shiftLeft 624950259540886 64) 4135028251746764961
def sub4294967295FrontNat775 : ℕ := Nat.lor (Nat.shiftLeft 643092136419986 64) 2982102280390445216
def sub4294967295FrontNat776 : ℕ := Nat.lor (Nat.shiftLeft 660680026448790 64) 4117009455224326305
def sub4294967295FrontNat777 : ℕ := Nat.lor (Nat.shiftLeft 660675663324054 64) 4098990658668333217
def sub4294967295FrontNat778 : ℕ := Nat.lor (Nat.shiftLeft 660684322448274 64) 4116732308500908129
def sub4294967295FrontNat779 : ℕ := Nat.lor (Nat.shiftLeft 660684255323022 64) 4098436365221496865
def p4294967295_cert_k0_computed : List St := (p4294967295_root).flatMap (kidsL 4294967295 p4294967295_M p4294967295_g 10)
def p4294967295_cert_k0 : List St := [⟨2290649224, sub4294967295FrontNat0, [sub4294967295FrontW0, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨2694881440, sub4294967295FrontNat63, [sub4294967295FrontW6, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨4210752250, sub4294967295FrontNat72, [sub4294967295FrontW7, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨2852170240, sub4294967295FrontNat82, [sub4294967295FrontW8, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨4289396650, sub4294967295FrontNat90, [sub4294967295FrontW9, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨2863267840, sub4294967295FrontNat100, [sub4294967295FrontW10, sub4294967295FrontW1, sub4294967295FrontW5, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨4294945450, sub4294967295FrontNat110, [sub4294967295FrontW11, sub4294967295FrontW1, sub4294967295FrontW5, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨3233857728, sub4294967295FrontNat120, [sub4294967295FrontW12, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨3422604288, sub4294967295FrontNat128, [sub4294967295FrontW13, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨3435921408, sub4294967295FrontNat136, [sub4294967295FrontW14, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨3435921408, sub4294967295FrontNat146, [sub4294967295FrontW14, sub4294967295FrontW2, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨4026593280, sub4294967295FrontNat147, [sub4294967295FrontW15, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4293984240, sub4294967295FrontNat157, [sub4294967295FrontW16, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4042260480, sub4294967295FrontNat169, [sub4294967295FrontW17, sub4294967295FrontW3, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨4294963440, sub4294967295FrontNat181, [sub4294967295FrontW18, sub4294967295FrontW3, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨4278190080, sub4294967295FrontNat191, [sub4294967295FrontW19, sub4294967295FrontW4, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨4294967040, sub4294967295FrontNat201, [sub4294967295FrontW20, sub4294967295FrontW4, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨1431655765, sub4294967295FrontNat211, [sub4294967295FrontW21, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨1431655765, sub4294967295FrontNat218, [sub4294967295FrontW21, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨858993459, sub4294967295FrontNat219, [sub4294967295FrontW22, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨252645135, sub4294967295FrontNat226, [sub4294967295FrontW23, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨252645135, sub4294967295FrontNat233, [sub4294967295FrontW23, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨16711935, sub4294967295FrontNat234, [sub4294967295FrontW24, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨16711935, sub4294967295FrontNat241, [sub4294967295FrontW24, sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨65535, sub4294967295FrontNat242, [sub4294967295FrontW25, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨65535, sub4294967295FrontNat248, [sub4294967295FrontW25, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_k0_eq : p4294967295_cert_k0_computed = p4294967295_cert_k0 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_p0 : ((p4294967295_cert_k0).take 1).all (p4294967295_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_p1 : (((p4294967295_cert_k0).drop 1).take 1).all (p4294967295_f 10) = true := by decide +kernel
def p4294967295_cert_s0_k2_computed : List St := (((p4294967295_cert_k0).drop 2).take 1).flatMap (kidsL 4294967295 p4294967295_M p4294967295_g 9)
def p4294967295_cert_s0_k2 : List St := [⟨3368601800, sub4294967295FrontNat249, [sub4294967295FrontW26, sub4294967295FrontW2, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨3368601800, sub4294967295FrontNat257, [sub4294967295FrontW26, sub4294967295FrontW7, sub4294967295FrontW2, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨4194368000, sub4294967295FrontNat258, [sub4294967295FrontW27, sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4194368000, sub4294967295FrontNat267, [sub4294967295FrontW27, sub4294967295FrontW7, sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4294639610, sub4294967295FrontNat268, [sub4294967295FrontW28, sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4294639610, sub4294967295FrontNat278, [sub4294967295FrontW28, sub4294967295FrontW7, sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4210688000, sub4294967295FrontNat279, [sub4294967295FrontW29, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨4210688000, sub4294967295FrontNat288, [sub4294967295FrontW29, sub4294967295FrontW7, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨4294966010, sub4294967295FrontNat289, [sub4294967295FrontW30, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨4294966010, sub4294967295FrontNat295, [sub4294967295FrontW30, sub4294967295FrontW7, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨4289396650, sub4294967295FrontNat296, [sub4294967295FrontW9, sub4294967295FrontW4, sub4294967295FrontW7, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4289396650, sub4294967295FrontNat297, [sub4294967295FrontW9, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW7, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4294945450, sub4294967295FrontNat298, [sub4294967295FrontW11, sub4294967295FrontW1, sub4294967295FrontW5, sub4294967295FrontW7, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨4293984240, sub4294967295FrontNat299, [sub4294967295FrontW16, sub4294967295FrontW4, sub4294967295FrontW7, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4293984240, sub4294967295FrontNat300, [sub4294967295FrontW16, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW7, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4294963440, sub4294967295FrontNat301, [sub4294967295FrontW18, sub4294967295FrontW3, sub4294967295FrontW5, sub4294967295FrontW7, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨4278190080, sub4294967295FrontNat302, [sub4294967295FrontW19, sub4294967295FrontW4, sub4294967295FrontW5, sub4294967295FrontW7, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW2]⟩, ⟨4294967040, sub4294967295FrontNat303, [sub4294967295FrontW20, sub4294967295FrontW4, sub4294967295FrontW5, sub4294967295FrontW7, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW2]⟩, ⟨84215045, sub4294967295FrontNat304, [sub4294967295FrontW31, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨84215045, sub4294967295FrontNat311, [sub4294967295FrontW31, sub4294967295FrontW7, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_k2_eq : p4294967295_cert_s0_k2_computed = p4294967295_cert_s0_k2 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s2_p0 : ((p4294967295_cert_s0_k2).take 15).all (p4294967295_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s2_p15 : ((p4294967295_cert_s0_k2).drop 15).all (p4294967295_f 9) = true := by decide +kernel
lemma p4294967295_cert_s0_s2 : (p4294967295_cert_s0_k2).all (p4294967295_f 9) = true :=
  all_first p4294967295_cert_s0_k2 (p4294967295_f 9) 15 p4294967295_cert_s0_s2_p0 (p4294967295_cert_s0_s2_p15)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_p2 : (((p4294967295_cert_k0).drop 2).take 1).all (p4294967295_f 10) = true :=
  expand_refute 4294967295 857209354 3437757941 p4294967295_M p4294967295_g 7 (((p4294967295_cert_k0).drop 2).take 1) (by decide +kernel) (frontAll p4294967295_cert_s0_k2_eq p4294967295_cert_s0_s2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_p3 : (((p4294967295_cert_k0).drop 3).take 1).all (p4294967295_f 10) = true := by decide +kernel
def p4294967295_cert_s0_k4_computed : List St := (((p4294967295_cert_k0).drop 4).take 1).flatMap (kidsL 4294967295 p4294967295_M p4294967295_g 9)
def p4294967295_cert_s0_k4 : List St := [⟨3431517320, sub4294967295FrontNat312, [sub4294967295FrontW32, sub4294967295FrontW2, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨3431517320, sub4294967295FrontNat318, [sub4294967295FrontW32, sub4294967295FrontW9, sub4294967295FrontW2, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨4037079200, sub4294967295FrontNat319, [sub4294967295FrontW33, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4037079200, sub4294967295FrontNat325, [sub4294967295FrontW33, sub4294967295FrontW9, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4294639610, sub4294967295FrontNat326, [sub4294967295FrontW28, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4294639610, sub4294967295FrontNat327, [sub4294967295FrontW28, sub4294967295FrontW9, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4289331200, sub4294967295FrontNat328, [sub4294967295FrontW34, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨4289331200, sub4294967295FrontNat338, [sub4294967295FrontW34, sub4294967295FrontW9, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨4294967210, sub4294967295FrontNat339, [sub4294967295FrontW35, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨4294967210, sub4294967295FrontNat345, [sub4294967295FrontW35, sub4294967295FrontW9, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨4294945450, sub4294967295FrontNat346, [sub4294967295FrontW11, sub4294967295FrontW5, sub4294967295FrontW9, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨4294945450, sub4294967295FrontNat347, [sub4294967295FrontW11, sub4294967295FrontW1, sub4294967295FrontW5, sub4294967295FrontW9, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨4293984240, sub4294967295FrontNat348, [sub4294967295FrontW16, sub4294967295FrontW4, sub4294967295FrontW3, sub4294967295FrontW9, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4294967040, sub4294967295FrontNat349, [sub4294967295FrontW20, sub4294967295FrontW4, sub4294967295FrontW5, sub4294967295FrontW9, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨4294963440, sub4294967295FrontNat350, [sub4294967295FrontW18, sub4294967295FrontW3, sub4294967295FrontW5, sub4294967295FrontW9, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW2]⟩, ⟨5570645, sub4294967295FrontNat351, [sub4294967295FrontW36, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨5570645, sub4294967295FrontNat358, [sub4294967295FrontW36, sub4294967295FrontW9, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_k4_eq : p4294967295_cert_s0_k4_computed = p4294967295_cert_s0_k4 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s4_p0 : ((p4294967295_cert_s0_k4).take 15).all (p4294967295_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s4_p15 : ((p4294967295_cert_s0_k4).drop 15).all (p4294967295_f 9) = true := by decide +kernel
lemma p4294967295_cert_s0_s4 : (p4294967295_cert_s0_k4).all (p4294967295_f 9) = true :=
  all_first p4294967295_cert_s0_k4 (p4294967295_f 9) 15 p4294967295_cert_s0_s4_p0 (p4294967295_cert_s0_s4_p15)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_p4 : (((p4294967295_cert_k0).drop 4).take 1).all (p4294967295_f 10) = true :=
  expand_refute 4294967295 857209354 3437757941 p4294967295_M p4294967295_g 7 (((p4294967295_cert_k0).drop 4).take 1) (by decide +kernel) (frontAll p4294967295_cert_s0_k4_eq p4294967295_cert_s0_s4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_p5 : (((p4294967295_cert_k0).drop 5).take 2).all (p4294967295_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_p7 : (((p4294967295_cert_k0).drop 7).take 1).all (p4294967295_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_p8 : (((p4294967295_cert_k0).drop 8).take 1).all (p4294967295_f 10) = true := by decide +kernel
def p4294967295_cert_s0_k9_computed : List St := (((p4294967295_cert_k0).drop 9).take 1).flatMap (kidsL 4294967295 p4294967295_M p4294967295_g 9)
def p4294967295_cert_s0_k9 : List St := [⟨2290614272, sub4294967295FrontNat359, [sub4294967295FrontW37, sub4294967295FrontW14, sub4294967295FrontW1, sub4294967295FrontW5, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨4008618666, sub4294967295FrontNat363, [sub4294967295FrontW38, sub4294967295FrontW14, sub4294967295FrontW1, sub4294967295FrontW5, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨3233808384, sub4294967295FrontNat370, [sub4294967295FrontW39, sub4294967295FrontW14, sub4294967295FrontW3, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW4]⟩, ⟨4244435184, sub4294967295FrontNat374, [sub4294967295FrontW40, sub4294967295FrontW14, sub4294967295FrontW3, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW4]⟩, ⟨3422552064, sub4294967295FrontNat381, [sub4294967295FrontW41, sub4294967295FrontW14, sub4294967295FrontW4, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW3]⟩, ⟨4291624704, sub4294967295FrontNat383, [sub4294967295FrontW42, sub4294967295FrontW14, sub4294967295FrontW4, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW3]⟩, ⟨4294945450, sub4294967295FrontNat394, [sub4294967295FrontW11, sub4294967295FrontW1, sub4294967295FrontW14, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨4042260480, sub4294967295FrontNat395, [sub4294967295FrontW17, sub4294967295FrontW5, sub4294967295FrontW3, sub4294967295FrontW14, sub4294967295FrontW1, sub4294967295FrontW4]⟩, ⟨4278190080, sub4294967295FrontNat396, [sub4294967295FrontW19, sub4294967295FrontW5, sub4294967295FrontW4, sub4294967295FrontW14, sub4294967295FrontW1, sub4294967295FrontW3]⟩, ⟨4210752250, sub4294967295FrontNat397, [sub4294967295FrontW7, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW14, sub4294967295FrontW5, sub4294967295FrontW4]⟩, ⟨4289396650, sub4294967295FrontNat398, [sub4294967295FrontW9, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW14, sub4294967295FrontW5, sub4294967295FrontW3]⟩, ⟨4026593280, sub4294967295FrontNat399, [sub4294967295FrontW15, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW14, sub4294967295FrontW5, sub4294967295FrontW1]⟩, ⟨4293984240, sub4294967295FrontNat400, [sub4294967295FrontW16, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW14, sub4294967295FrontW5, sub4294967295FrontW1]⟩, ⟨859045887, sub4294967295FrontNat401, [sub4294967295FrontW43, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨859045887, sub4294967295FrontNat408, [sub4294967295FrontW43, sub4294967295FrontW14, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW4]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_k9_eq : p4294967295_cert_s0_k9_computed = p4294967295_cert_s0_k9 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s9_p0 : ((p4294967295_cert_s0_k9).take 5).all (p4294967295_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s9_p5 : (((p4294967295_cert_s0_k9).drop 5).take 7).all (p4294967295_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s9_p12 : ((p4294967295_cert_s0_k9).drop 12).all (p4294967295_f 9) = true := by decide +kernel
lemma p4294967295_cert_s0_s9 : (p4294967295_cert_s0_k9).all (p4294967295_f 9) = true :=
  all_first p4294967295_cert_s0_k9 (p4294967295_f 9) 5 p4294967295_cert_s0_s9_p0 (all_next p4294967295_cert_s0_k9 (p4294967295_f 9) 5 7 p4294967295_cert_s0_s9_p5 (p4294967295_cert_s0_s9_p12))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_p9 : (((p4294967295_cert_k0).drop 9).take 1).all (p4294967295_f 10) = true :=
  expand_refute 4294967295 857209354 3437757941 p4294967295_M p4294967295_g 7 (((p4294967295_cert_k0).drop 9).take 1) (by decide +kernel) (frontAll p4294967295_cert_s0_k9_eq p4294967295_cert_s0_s9)
def p4294967295_cert_s0_k10_computed : List St := (((p4294967295_cert_k0).drop 10).take 1).flatMap (kidsL 4294967295 p4294967295_M p4294967295_g 9)
def p4294967295_cert_s0_k10 : List St := [⟨2290614272, sub4294967295FrontNat409, [sub4294967295FrontW37, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨2290614272, sub4294967295FrontNat410, [sub4294967295FrontW37, sub4294967295FrontW14, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨4008618666, sub4294967295FrontNat411, [sub4294967295FrontW38, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨4008618666, sub4294967295FrontNat412, [sub4294967295FrontW38, sub4294967295FrontW14, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨3233808384, sub4294967295FrontNat413, [sub4294967295FrontW39, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW4]⟩, ⟨3233808384, sub4294967295FrontNat414, [sub4294967295FrontW39, sub4294967295FrontW14, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW4]⟩, ⟨4244435184, sub4294967295FrontNat415, [sub4294967295FrontW40, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW4]⟩, ⟨4244435184, sub4294967295FrontNat416, [sub4294967295FrontW40, sub4294967295FrontW14, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW4]⟩, ⟨3422552064, sub4294967295FrontNat417, [sub4294967295FrontW41, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW3]⟩, ⟨3422552064, sub4294967295FrontNat418, [sub4294967295FrontW41, sub4294967295FrontW14, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW3]⟩, ⟨4291624704, sub4294967295FrontNat419, [sub4294967295FrontW42, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW3]⟩, ⟨4291624704, sub4294967295FrontNat420, [sub4294967295FrontW42, sub4294967295FrontW14, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW3]⟩, ⟨4294945450, sub4294967295FrontNat421, [sub4294967295FrontW11, sub4294967295FrontW1, sub4294967295FrontW14, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨4042260480, sub4294967295FrontNat422, [sub4294967295FrontW17, sub4294967295FrontW5, sub4294967295FrontW3, sub4294967295FrontW14, sub4294967295FrontW2, sub4294967295FrontW1, sub4294967295FrontW4]⟩, ⟨4278190080, sub4294967295FrontNat423, [sub4294967295FrontW19, sub4294967295FrontW5, sub4294967295FrontW4, sub4294967295FrontW14, sub4294967295FrontW2, sub4294967295FrontW1, sub4294967295FrontW3]⟩, ⟨4210752250, sub4294967295FrontNat424, [sub4294967295FrontW7, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW14, sub4294967295FrontW2, sub4294967295FrontW5, sub4294967295FrontW4]⟩, ⟨4289396650, sub4294967295FrontNat425, [sub4294967295FrontW9, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW14, sub4294967295FrontW2, sub4294967295FrontW5, sub4294967295FrontW3]⟩, ⟨4026593280, sub4294967295FrontNat426, [sub4294967295FrontW15, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW14, sub4294967295FrontW2, sub4294967295FrontW5, sub4294967295FrontW1]⟩, ⟨4293984240, sub4294967295FrontNat427, [sub4294967295FrontW16, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW14, sub4294967295FrontW2, sub4294967295FrontW5, sub4294967295FrontW1]⟩, ⟨859045887, sub4294967295FrontNat428, [sub4294967295FrontW43, sub4294967295FrontW2, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨859045887, sub4294967295FrontNat429, [sub4294967295FrontW43, sub4294967295FrontW14, sub4294967295FrontW2, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW4]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_k10_eq : p4294967295_cert_s0_k10_computed = p4294967295_cert_s0_k10 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s10_p0 : ((p4294967295_cert_s0_k10).take 17).all (p4294967295_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s10_p17 : ((p4294967295_cert_s0_k10).drop 17).all (p4294967295_f 9) = true := by decide +kernel
lemma p4294967295_cert_s0_s10 : (p4294967295_cert_s0_k10).all (p4294967295_f 9) = true :=
  all_first p4294967295_cert_s0_k10 (p4294967295_f 9) 17 p4294967295_cert_s0_s10_p0 (p4294967295_cert_s0_s10_p17)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_p10 : (((p4294967295_cert_k0).drop 10).take 1).all (p4294967295_f 10) = true :=
  expand_refute 4294967295 857209354 3437757941 p4294967295_M p4294967295_g 7 (((p4294967295_cert_k0).drop 10).take 1) (by decide +kernel) (frontAll p4294967295_cert_s0_k10_eq p4294967295_cert_s0_s10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_p11 : (((p4294967295_cert_k0).drop 11).take 1).all (p4294967295_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_p12 : (((p4294967295_cert_k0).drop 12).take 1).all (p4294967295_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_p13 : (((p4294967295_cert_k0).drop 13).take 3).all (p4294967295_f 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_p16 : (((p4294967295_cert_k0).drop 16).take 1).all (p4294967295_f 10) = true := by decide +kernel
def p4294967295_cert_s0_k17_computed : List St := (((p4294967295_cert_k0).drop 17).take 1).flatMap (kidsL 4294967295 p4294967295_M p4294967295_g 9)
def p4294967295_cert_s0_k17 : List St := [⟨1145324612, sub4294967295FrontNat430, [sub4294967295FrontW44, sub4294967295FrontW21, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨1347440720, sub4294967295FrontNat441, [sub4294967295FrontW45, sub4294967295FrontW21, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨4126537205, sub4294967295FrontNat453, [sub4294967295FrontW46, sub4294967295FrontW21, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨1426085120, sub4294967295FrontNat461, [sub4294967295FrontW47, sub4294967295FrontW21, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨4283826005, sub4294967295FrontNat473, [sub4294967295FrontW48, sub4294967295FrontW21, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨1431633920, sub4294967295FrontNat483, [sub4294967295FrontW49, sub4294967295FrontW21, sub4294967295FrontW5, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨4294923605, sub4294967295FrontNat493, [sub4294967295FrontW50, sub4294967295FrontW21, sub4294967295FrontW5, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨3233857728, sub4294967295FrontNat501, [sub4294967295FrontW12, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW21, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨3422604288, sub4294967295FrontNat502, [sub4294967295FrontW13, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW21, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨3435921408, sub4294967295FrontNat503, [sub4294967295FrontW14, sub4294967295FrontW5, sub4294967295FrontW21, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨3435921408, sub4294967295FrontNat504, [sub4294967295FrontW14, sub4294967295FrontW2, sub4294967295FrontW5, sub4294967295FrontW21, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨4026593280, sub4294967295FrontNat505, [sub4294967295FrontW15, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW21, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4293984240, sub4294967295FrontNat506, [sub4294967295FrontW16, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW21, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4042260480, sub4294967295FrontNat507, [sub4294967295FrontW17, sub4294967295FrontW3, sub4294967295FrontW5, sub4294967295FrontW21, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨4294963440, sub4294967295FrontNat508, [sub4294967295FrontW18, sub4294967295FrontW3, sub4294967295FrontW5, sub4294967295FrontW21, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨4278190080, sub4294967295FrontNat509, [sub4294967295FrontW19, sub4294967295FrontW4, sub4294967295FrontW5, sub4294967295FrontW21, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨4294967040, sub4294967295FrontNat510, [sub4294967295FrontW20, sub4294967295FrontW4, sub4294967295FrontW5, sub4294967295FrontW21, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨2863311530, sub4294967295FrontNat218, [sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨2863311530, sub4294967295FrontNat511, [sub4294967295FrontW1, sub4294967295FrontW21, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_k17_eq : p4294967295_cert_s0_k17_computed = p4294967295_cert_s0_k17 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s17_p0 : ((p4294967295_cert_s0_k17).take 13).all (p4294967295_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s17_p13 : ((p4294967295_cert_s0_k17).drop 13).all (p4294967295_f 9) = true := by decide +kernel
lemma p4294967295_cert_s0_s17 : (p4294967295_cert_s0_k17).all (p4294967295_f 9) = true :=
  all_first p4294967295_cert_s0_k17 (p4294967295_f 9) 13 p4294967295_cert_s0_s17_p0 (p4294967295_cert_s0_s17_p13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_p17 : (((p4294967295_cert_k0).drop 17).take 1).all (p4294967295_f 10) = true :=
  expand_refute 4294967295 857209354 3437757941 p4294967295_M p4294967295_g 7 (((p4294967295_cert_k0).drop 17).take 1) (by decide +kernel) (frontAll p4294967295_cert_s0_k17_eq p4294967295_cert_s0_s17)
def p4294967295_cert_s0_k18_computed : List St := (((p4294967295_cert_k0).drop 18).take 1).flatMap (kidsL 4294967295 p4294967295_M p4294967295_g 9)
def p4294967295_cert_s0_k18 : List St := [⟨1145324612, sub4294967295FrontNat430, [sub4294967295FrontW44, sub4294967295FrontW2, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨1347440720, sub4294967295FrontNat441, [sub4294967295FrontW45, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨1347440720, sub4294967295FrontNat512, [sub4294967295FrontW45, sub4294967295FrontW21, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨4126537205, sub4294967295FrontNat453, [sub4294967295FrontW46, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨1426085120, sub4294967295FrontNat461, [sub4294967295FrontW47, sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨1426085120, sub4294967295FrontNat513, [sub4294967295FrontW47, sub4294967295FrontW21, sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨4283826005, sub4294967295FrontNat473, [sub4294967295FrontW48, sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨1431633920, sub4294967295FrontNat483, [sub4294967295FrontW49, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨1431633920, sub4294967295FrontNat514, [sub4294967295FrontW49, sub4294967295FrontW21, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨4294923605, sub4294967295FrontNat493, [sub4294967295FrontW50, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨2290649224, sub4294967295FrontNat515, [sub4294967295FrontW0, sub4294967295FrontW2, sub4294967295FrontW21, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨2694881440, sub4294967295FrontNat516, [sub4294967295FrontW6, sub4294967295FrontW3, sub4294967295FrontW21, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨4210752250, sub4294967295FrontNat517, [sub4294967295FrontW7, sub4294967295FrontW3, sub4294967295FrontW21, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨4210752250, sub4294967295FrontNat518, [sub4294967295FrontW7, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW21, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨2852170240, sub4294967295FrontNat519, [sub4294967295FrontW8, sub4294967295FrontW4, sub4294967295FrontW21, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨4289396650, sub4294967295FrontNat520, [sub4294967295FrontW9, sub4294967295FrontW4, sub4294967295FrontW21, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨4289396650, sub4294967295FrontNat521, [sub4294967295FrontW9, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW21, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨2863267840, sub4294967295FrontNat522, [sub4294967295FrontW10, sub4294967295FrontW5, sub4294967295FrontW21, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨4294945450, sub4294967295FrontNat523, [sub4294967295FrontW11, sub4294967295FrontW5, sub4294967295FrontW21, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨4294945450, sub4294967295FrontNat524, [sub4294967295FrontW11, sub4294967295FrontW1, sub4294967295FrontW5, sub4294967295FrontW21, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨3233857728, sub4294967295FrontNat525, [sub4294967295FrontW12, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW21, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨3422604288, sub4294967295FrontNat526, [sub4294967295FrontW13, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW21, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨3435921408, sub4294967295FrontNat527, [sub4294967295FrontW14, sub4294967295FrontW5, sub4294967295FrontW21, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨3435921408, sub4294967295FrontNat528, [sub4294967295FrontW14, sub4294967295FrontW2, sub4294967295FrontW5, sub4294967295FrontW21, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨4026593280, sub4294967295FrontNat529, [sub4294967295FrontW15, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW21, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4293984240, sub4294967295FrontNat530, [sub4294967295FrontW16, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW21, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4042260480, sub4294967295FrontNat531, [sub4294967295FrontW17, sub4294967295FrontW3, sub4294967295FrontW5, sub4294967295FrontW21, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨4294963440, sub4294967295FrontNat532, [sub4294967295FrontW18, sub4294967295FrontW3, sub4294967295FrontW5, sub4294967295FrontW21, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨4278190080, sub4294967295FrontNat533, [sub4294967295FrontW19, sub4294967295FrontW4, sub4294967295FrontW5, sub4294967295FrontW21, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨4294967040, sub4294967295FrontNat534, [sub4294967295FrontW20, sub4294967295FrontW4, sub4294967295FrontW5, sub4294967295FrontW21, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_k18_eq : p4294967295_cert_s0_k18_computed = p4294967295_cert_s0_k18 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s18_p0 : ((p4294967295_cert_s0_k18).take 18).all (p4294967295_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s18_p18 : ((p4294967295_cert_s0_k18).drop 18).all (p4294967295_f 9) = true := by decide +kernel
lemma p4294967295_cert_s0_s18 : (p4294967295_cert_s0_k18).all (p4294967295_f 9) = true :=
  all_first p4294967295_cert_s0_k18 (p4294967295_f 9) 18 p4294967295_cert_s0_s18_p0 (p4294967295_cert_s0_s18_p18)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_p18 : (((p4294967295_cert_k0).drop 18).take 1).all (p4294967295_f 10) = true :=
  expand_refute 4294967295 857209354 3437757941 p4294967295_M p4294967295_g 7 (((p4294967295_cert_k0).drop 18).take 1) (by decide +kernel) (frontAll p4294967295_cert_s0_k18_eq p4294967295_cert_s0_s18)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_p19 : (((p4294967295_cert_k0).drop 19).take 1).all (p4294967295_f 10) = true := by decide +kernel
def p4294967295_cert_s0_k20_computed : List St := (((p4294967295_cert_k0).drop 20).take 1).flatMap (kidsL 4294967295 p4294967295_M p4294967295_g 9)
def p4294967295_cert_s0_k20 : List St := [⟨168430090, sub4294967295FrontNat535, [sub4294967295FrontW51, sub4294967295FrontW23, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨2947526575, sub4294967295FrontNat542, [sub4294967295FrontW52, sub4294967295FrontW23, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨202116108, sub4294967295FrontNat549, [sub4294967295FrontW53, sub4294967295FrontW23, sub4294967295FrontW2, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨251662080, sub4294967295FrontNat561, [sub4294967295FrontW54, sub4294967295FrontW23, sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4279238415, sub4294967295FrontNat572, [sub4294967295FrontW55, sub4294967295FrontW23, sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨252641280, sub4294967295FrontNat580, [sub4294967295FrontW56, sub4294967295FrontW23, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨4294905615, sub4294967295FrontNat590, [sub4294967295FrontW57, sub4294967295FrontW23, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨2290649224, sub4294967295FrontNat600, [sub4294967295FrontW0, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW23, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨2852170240, sub4294967295FrontNat601, [sub4294967295FrontW8, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW23, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4289396650, sub4294967295FrontNat602, [sub4294967295FrontW9, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW23, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨2863267840, sub4294967295FrontNat603, [sub4294967295FrontW10, sub4294967295FrontW1, sub4294967295FrontW5, sub4294967295FrontW23, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨4294945450, sub4294967295FrontNat604, [sub4294967295FrontW11, sub4294967295FrontW1, sub4294967295FrontW5, sub4294967295FrontW23, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨3422604288, sub4294967295FrontNat605, [sub4294967295FrontW13, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW23, sub4294967295FrontW1, sub4294967295FrontW5]⟩, ⟨3435921408, sub4294967295FrontNat606, [sub4294967295FrontW14, sub4294967295FrontW5, sub4294967295FrontW23, sub4294967295FrontW1, sub4294967295FrontW4]⟩, ⟨3435921408, sub4294967295FrontNat607, [sub4294967295FrontW14, sub4294967295FrontW2, sub4294967295FrontW5, sub4294967295FrontW23, sub4294967295FrontW1, sub4294967295FrontW4]⟩, ⟨4278190080, sub4294967295FrontNat608, [sub4294967295FrontW19, sub4294967295FrontW4, sub4294967295FrontW5, sub4294967295FrontW23, sub4294967295FrontW1, sub4294967295FrontW2]⟩, ⟨4294967040, sub4294967295FrontNat609, [sub4294967295FrontW20, sub4294967295FrontW4, sub4294967295FrontW5, sub4294967295FrontW23, sub4294967295FrontW1, sub4294967295FrontW2]⟩, ⟨4042322160, sub4294967295FrontNat233, [sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨4042322160, sub4294967295FrontNat610, [sub4294967295FrontW3, sub4294967295FrontW23, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨1431655765, sub4294967295FrontNat611, [sub4294967295FrontW21, sub4294967295FrontW23, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨1431655765, sub4294967295FrontNat612, [sub4294967295FrontW21, sub4294967295FrontW1, sub4294967295FrontW23, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨858993459, sub4294967295FrontNat613, [sub4294967295FrontW22, sub4294967295FrontW23, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_k20_eq : p4294967295_cert_s0_k20_computed = p4294967295_cert_s0_k20 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s20_p0 : ((p4294967295_cert_s0_k20).take 13).all (p4294967295_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s20_p13 : ((p4294967295_cert_s0_k20).drop 13).all (p4294967295_f 9) = true := by decide +kernel
lemma p4294967295_cert_s0_s20 : (p4294967295_cert_s0_k20).all (p4294967295_f 9) = true :=
  all_first p4294967295_cert_s0_k20 (p4294967295_f 9) 13 p4294967295_cert_s0_s20_p0 (p4294967295_cert_s0_s20_p13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_p20 : (((p4294967295_cert_k0).drop 20).take 1).all (p4294967295_f 10) = true :=
  expand_refute 4294967295 857209354 3437757941 p4294967295_M p4294967295_g 7 (((p4294967295_cert_k0).drop 20).take 1) (by decide +kernel) (frontAll p4294967295_cert_s0_k20_eq p4294967295_cert_s0_s20)
def p4294967295_cert_s0_k21_computed : List St := (((p4294967295_cert_k0).drop 21).take 1).flatMap (kidsL 4294967295 p4294967295_M p4294967295_g 9)
def p4294967295_cert_s0_k21 : List St := [⟨168430090, sub4294967295FrontNat535, [sub4294967295FrontW51, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨168430090, sub4294967295FrontNat614, [sub4294967295FrontW51, sub4294967295FrontW23, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨2947526575, sub4294967295FrontNat542, [sub4294967295FrontW52, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨2947526575, sub4294967295FrontNat615, [sub4294967295FrontW52, sub4294967295FrontW23, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨202116108, sub4294967295FrontNat549, [sub4294967295FrontW53, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨202116108, sub4294967295FrontNat616, [sub4294967295FrontW53, sub4294967295FrontW23, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨251662080, sub4294967295FrontNat561, [sub4294967295FrontW54, sub4294967295FrontW4, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨251662080, sub4294967295FrontNat617, [sub4294967295FrontW54, sub4294967295FrontW23, sub4294967295FrontW4, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4279238415, sub4294967295FrontNat572, [sub4294967295FrontW55, sub4294967295FrontW4, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4279238415, sub4294967295FrontNat618, [sub4294967295FrontW55, sub4294967295FrontW23, sub4294967295FrontW4, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨252641280, sub4294967295FrontNat580, [sub4294967295FrontW56, sub4294967295FrontW5, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨252641280, sub4294967295FrontNat619, [sub4294967295FrontW56, sub4294967295FrontW23, sub4294967295FrontW5, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨4294905615, sub4294967295FrontNat590, [sub4294967295FrontW57, sub4294967295FrontW5, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨4294905615, sub4294967295FrontNat620, [sub4294967295FrontW57, sub4294967295FrontW23, sub4294967295FrontW5, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨2694881440, sub4294967295FrontNat621, [sub4294967295FrontW6, sub4294967295FrontW1, sub4294967295FrontW23, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨2694881440, sub4294967295FrontNat622, [sub4294967295FrontW6, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW23, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨4210752250, sub4294967295FrontNat623, [sub4294967295FrontW7, sub4294967295FrontW1, sub4294967295FrontW23, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨4210752250, sub4294967295FrontNat624, [sub4294967295FrontW7, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW23, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨3233857728, sub4294967295FrontNat625, [sub4294967295FrontW12, sub4294967295FrontW2, sub4294967295FrontW23, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨3233857728, sub4294967295FrontNat626, [sub4294967295FrontW12, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW23, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨4026593280, sub4294967295FrontNat627, [sub4294967295FrontW15, sub4294967295FrontW4, sub4294967295FrontW23, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4026593280, sub4294967295FrontNat628, [sub4294967295FrontW15, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW23, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4293984240, sub4294967295FrontNat629, [sub4294967295FrontW16, sub4294967295FrontW4, sub4294967295FrontW23, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4293984240, sub4294967295FrontNat630, [sub4294967295FrontW16, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW23, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4042260480, sub4294967295FrontNat631, [sub4294967295FrontW17, sub4294967295FrontW5, sub4294967295FrontW23, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨4042260480, sub4294967295FrontNat632, [sub4294967295FrontW17, sub4294967295FrontW3, sub4294967295FrontW5, sub4294967295FrontW23, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨4294963440, sub4294967295FrontNat633, [sub4294967295FrontW18, sub4294967295FrontW5, sub4294967295FrontW23, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨4294963440, sub4294967295FrontNat634, [sub4294967295FrontW18, sub4294967295FrontW3, sub4294967295FrontW5, sub4294967295FrontW23, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨2290649224, sub4294967295FrontNat635, [sub4294967295FrontW0, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW23, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨2852170240, sub4294967295FrontNat636, [sub4294967295FrontW8, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW23, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4289396650, sub4294967295FrontNat637, [sub4294967295FrontW9, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW23, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨2863267840, sub4294967295FrontNat638, [sub4294967295FrontW10, sub4294967295FrontW1, sub4294967295FrontW5, sub4294967295FrontW23, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨4294945450, sub4294967295FrontNat639, [sub4294967295FrontW11, sub4294967295FrontW1, sub4294967295FrontW5, sub4294967295FrontW23, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨3422604288, sub4294967295FrontNat640, [sub4294967295FrontW13, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW23, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW5]⟩, ⟨3435921408, sub4294967295FrontNat641, [sub4294967295FrontW14, sub4294967295FrontW5, sub4294967295FrontW23, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW4]⟩, ⟨3435921408, sub4294967295FrontNat642, [sub4294967295FrontW14, sub4294967295FrontW2, sub4294967295FrontW5, sub4294967295FrontW23, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW4]⟩, ⟨4278190080, sub4294967295FrontNat643, [sub4294967295FrontW19, sub4294967295FrontW4, sub4294967295FrontW5, sub4294967295FrontW23, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW2]⟩, ⟨4294967040, sub4294967295FrontNat644, [sub4294967295FrontW20, sub4294967295FrontW4, sub4294967295FrontW5, sub4294967295FrontW23, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW2]⟩, ⟨1431655765, sub4294967295FrontNat645, [sub4294967295FrontW21, sub4294967295FrontW23, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨1431655765, sub4294967295FrontNat646, [sub4294967295FrontW21, sub4294967295FrontW1, sub4294967295FrontW23, sub4294967295FrontW3, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW5]⟩, ⟨858993459, sub4294967295FrontNat647, [sub4294967295FrontW22, sub4294967295FrontW23, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_k21_eq : p4294967295_cert_s0_k21_computed = p4294967295_cert_s0_k21 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s21_p0 : ((p4294967295_cert_s0_k21).take 16).all (p4294967295_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s21_p16 : (((p4294967295_cert_s0_k21).drop 16).take 18).all (p4294967295_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s21_p34 : ((p4294967295_cert_s0_k21).drop 34).all (p4294967295_f 9) = true := by decide +kernel
lemma p4294967295_cert_s0_s21 : (p4294967295_cert_s0_k21).all (p4294967295_f 9) = true :=
  all_first p4294967295_cert_s0_k21 (p4294967295_f 9) 16 p4294967295_cert_s0_s21_p0 (all_next p4294967295_cert_s0_k21 (p4294967295_f 9) 16 18 p4294967295_cert_s0_s21_p16 (p4294967295_cert_s0_s21_p34))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_p21 : (((p4294967295_cert_k0).drop 21).take 1).all (p4294967295_f 10) = true :=
  expand_refute 4294967295 857209354 3437757941 p4294967295_M p4294967295_g 7 (((p4294967295_cert_k0).drop 21).take 1) (by decide +kernel) (frontAll p4294967295_cert_s0_k21_eq p4294967295_cert_s0_s21)
def p4294967295_cert_s0_k22_computed : List St := (((p4294967295_cert_k0).drop 22).take 1).flatMap (kidsL 4294967295 p4294967295_M p4294967295_g 9)
def p4294967295_cert_s0_k22 : List St := [⟨11141290, sub4294967295FrontNat648, [sub4294967295FrontW58, sub4294967295FrontW24, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨13369548, sub4294967295FrontNat655, [sub4294967295FrontW59, sub4294967295FrontW24, sub4294967295FrontW2, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨15728880, sub4294967295FrontNat667, [sub4294967295FrontW60, sub4294967295FrontW24, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨16711680, sub4294967295FrontNat672, [sub4294967295FrontW61, sub4294967295FrontW24, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨2290649224, sub4294967295FrontNat683, [sub4294967295FrontW0, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW24, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨2694881440, sub4294967295FrontNat684, [sub4294967295FrontW6, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW24, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4210752250, sub4294967295FrontNat685, [sub4294967295FrontW7, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW24, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨2863267840, sub4294967295FrontNat686, [sub4294967295FrontW10, sub4294967295FrontW1, sub4294967295FrontW5, sub4294967295FrontW24, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨4294945450, sub4294967295FrontNat687, [sub4294967295FrontW11, sub4294967295FrontW1, sub4294967295FrontW5, sub4294967295FrontW24, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨3233857728, sub4294967295FrontNat688, [sub4294967295FrontW12, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW24, sub4294967295FrontW1, sub4294967295FrontW5]⟩, ⟨3435921408, sub4294967295FrontNat689, [sub4294967295FrontW14, sub4294967295FrontW5, sub4294967295FrontW24, sub4294967295FrontW1, sub4294967295FrontW3]⟩, ⟨3435921408, sub4294967295FrontNat690, [sub4294967295FrontW14, sub4294967295FrontW2, sub4294967295FrontW5, sub4294967295FrontW24, sub4294967295FrontW1, sub4294967295FrontW3]⟩, ⟨4042260480, sub4294967295FrontNat691, [sub4294967295FrontW17, sub4294967295FrontW3, sub4294967295FrontW5, sub4294967295FrontW24, sub4294967295FrontW1, sub4294967295FrontW2]⟩, ⟨4294963440, sub4294967295FrontNat692, [sub4294967295FrontW18, sub4294967295FrontW3, sub4294967295FrontW5, sub4294967295FrontW24, sub4294967295FrontW1, sub4294967295FrontW2]⟩, ⟨4278255360, sub4294967295FrontNat241, [sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨1431655765, sub4294967295FrontNat693, [sub4294967295FrontW21, sub4294967295FrontW24, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨1431655765, sub4294967295FrontNat694, [sub4294967295FrontW21, sub4294967295FrontW1, sub4294967295FrontW24, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨858993459, sub4294967295FrontNat695, [sub4294967295FrontW22, sub4294967295FrontW24, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨252645135, sub4294967295FrontNat696, [sub4294967295FrontW23, sub4294967295FrontW24, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨252645135, sub4294967295FrontNat697, [sub4294967295FrontW23, sub4294967295FrontW3, sub4294967295FrontW24, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_k22_eq : p4294967295_cert_s0_k22_computed = p4294967295_cert_s0_k22 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s22_p0 : ((p4294967295_cert_s0_k22).take 12).all (p4294967295_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s22_p12 : ((p4294967295_cert_s0_k22).drop 12).all (p4294967295_f 9) = true := by decide +kernel
lemma p4294967295_cert_s0_s22 : (p4294967295_cert_s0_k22).all (p4294967295_f 9) = true :=
  all_first p4294967295_cert_s0_k22 (p4294967295_f 9) 12 p4294967295_cert_s0_s22_p0 (p4294967295_cert_s0_s22_p12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_p22 : (((p4294967295_cert_k0).drop 22).take 1).all (p4294967295_f 10) = true :=
  expand_refute 4294967295 857209354 3437757941 p4294967295_M p4294967295_g 7 (((p4294967295_cert_k0).drop 22).take 1) (by decide +kernel) (frontAll p4294967295_cert_s0_k22_eq p4294967295_cert_s0_s22)
def p4294967295_cert_s0_k23_computed : List St := (((p4294967295_cert_k0).drop 23).take 1).flatMap (kidsL 4294967295 p4294967295_M p4294967295_g 9)
def p4294967295_cert_s0_k23 : List St := [⟨11141290, sub4294967295FrontNat648, [sub4294967295FrontW58, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨13369548, sub4294967295FrontNat655, [sub4294967295FrontW59, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨15728880, sub4294967295FrontNat667, [sub4294967295FrontW60, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨16711680, sub4294967295FrontNat672, [sub4294967295FrontW61, sub4294967295FrontW5, sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨4289396650, sub4294967295FrontNat698, [sub4294967295FrontW9, sub4294967295FrontW1, sub4294967295FrontW24, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨4293984240, sub4294967295FrontNat699, [sub4294967295FrontW16, sub4294967295FrontW3, sub4294967295FrontW24, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4294967040, sub4294967295FrontNat700, [sub4294967295FrontW20, sub4294967295FrontW5, sub4294967295FrontW24, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨2290649224, sub4294967295FrontNat701, [sub4294967295FrontW0, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW24, sub4294967295FrontW4, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨2694881440, sub4294967295FrontNat702, [sub4294967295FrontW6, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW24, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨4210752250, sub4294967295FrontNat703, [sub4294967295FrontW7, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW24, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨2863267840, sub4294967295FrontNat704, [sub4294967295FrontW10, sub4294967295FrontW1, sub4294967295FrontW5, sub4294967295FrontW24, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨4294945450, sub4294967295FrontNat705, [sub4294967295FrontW11, sub4294967295FrontW1, sub4294967295FrontW5, sub4294967295FrontW24, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨3233857728, sub4294967295FrontNat706, [sub4294967295FrontW12, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW24, sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW5]⟩, ⟨3435921408, sub4294967295FrontNat707, [sub4294967295FrontW14, sub4294967295FrontW5, sub4294967295FrontW24, sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW3]⟩, ⟨3435921408, sub4294967295FrontNat708, [sub4294967295FrontW14, sub4294967295FrontW2, sub4294967295FrontW5, sub4294967295FrontW24, sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW3]⟩, ⟨4042260480, sub4294967295FrontNat709, [sub4294967295FrontW17, sub4294967295FrontW3, sub4294967295FrontW5, sub4294967295FrontW24, sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW2]⟩, ⟨4294963440, sub4294967295FrontNat710, [sub4294967295FrontW18, sub4294967295FrontW3, sub4294967295FrontW5, sub4294967295FrontW24, sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW2]⟩, ⟨1431655765, sub4294967295FrontNat711, [sub4294967295FrontW21, sub4294967295FrontW24, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨1431655765, sub4294967295FrontNat712, [sub4294967295FrontW21, sub4294967295FrontW1, sub4294967295FrontW24, sub4294967295FrontW4, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨858993459, sub4294967295FrontNat713, [sub4294967295FrontW22, sub4294967295FrontW24, sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW5]⟩, ⟨252645135, sub4294967295FrontNat714, [sub4294967295FrontW23, sub4294967295FrontW24, sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5]⟩, ⟨252645135, sub4294967295FrontNat715, [sub4294967295FrontW23, sub4294967295FrontW3, sub4294967295FrontW24, sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_k23_eq : p4294967295_cert_s0_k23_computed = p4294967295_cert_s0_k23 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s23_p0 : ((p4294967295_cert_s0_k23).take 12).all (p4294967295_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s23_p12 : ((p4294967295_cert_s0_k23).drop 12).all (p4294967295_f 9) = true := by decide +kernel
lemma p4294967295_cert_s0_s23 : (p4294967295_cert_s0_k23).all (p4294967295_f 9) = true :=
  all_first p4294967295_cert_s0_k23 (p4294967295_f 9) 12 p4294967295_cert_s0_s23_p0 (p4294967295_cert_s0_s23_p12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_p23 : (((p4294967295_cert_k0).drop 23).take 1).all (p4294967295_f 10) = true :=
  expand_refute 4294967295 857209354 3437757941 p4294967295_M p4294967295_g 7 (((p4294967295_cert_k0).drop 23).take 1) (by decide +kernel) (frontAll p4294967295_cert_s0_k23_eq p4294967295_cert_s0_s23)
def p4294967295_cert_s0_k24_computed : List St := (((p4294967295_cert_k0).drop 24).take 1).flatMap (kidsL 4294967295 p4294967295_M p4294967295_g 9)
def p4294967295_cert_s0_k24 : List St := [⟨2863333375, sub4294967295FrontNat716, [sub4294967295FrontW62, sub4294967295FrontW25, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨3435986943, sub4294967295FrontNat722, [sub4294967295FrontW63, sub4294967295FrontW25, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨4042326015, sub4294967295FrontNat730, [sub4294967295FrontW64, sub4294967295FrontW25, sub4294967295FrontW3, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨4278255615, sub4294967295FrontNat736, [sub4294967295FrontW65, sub4294967295FrontW25, sub4294967295FrontW4, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨2290649224, sub4294967295FrontNat743, [sub4294967295FrontW0, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW25, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨2694881440, sub4294967295FrontNat744, [sub4294967295FrontW6, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW25, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨4210752250, sub4294967295FrontNat745, [sub4294967295FrontW7, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW25, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨2852170240, sub4294967295FrontNat746, [sub4294967295FrontW8, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW25, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨4289396650, sub4294967295FrontNat747, [sub4294967295FrontW9, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW25, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨3233857728, sub4294967295FrontNat748, [sub4294967295FrontW12, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW25, sub4294967295FrontW1, sub4294967295FrontW4]⟩, ⟨3422604288, sub4294967295FrontNat749, [sub4294967295FrontW13, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW25, sub4294967295FrontW1, sub4294967295FrontW3]⟩, ⟨4026593280, sub4294967295FrontNat750, [sub4294967295FrontW15, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW25, sub4294967295FrontW1, sub4294967295FrontW2]⟩, ⟨4293984240, sub4294967295FrontNat751, [sub4294967295FrontW16, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW25, sub4294967295FrontW1, sub4294967295FrontW2]⟩, ⟨4294901760, sub4294967295FrontNat248, [sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨1431655765, sub4294967295FrontNat752, [sub4294967295FrontW21, sub4294967295FrontW25, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨1431655765, sub4294967295FrontNat753, [sub4294967295FrontW21, sub4294967295FrontW1, sub4294967295FrontW25, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨858993459, sub4294967295FrontNat754, [sub4294967295FrontW22, sub4294967295FrontW25, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨252645135, sub4294967295FrontNat755, [sub4294967295FrontW23, sub4294967295FrontW25, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨252645135, sub4294967295FrontNat756, [sub4294967295FrontW23, sub4294967295FrontW3, sub4294967295FrontW25, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨16711935, sub4294967295FrontNat757, [sub4294967295FrontW24, sub4294967295FrontW25, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨16711935, sub4294967295FrontNat758, [sub4294967295FrontW24, sub4294967295FrontW4, sub4294967295FrontW25, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_k24_eq : p4294967295_cert_s0_k24_computed = p4294967295_cert_s0_k24 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s24_p0 : ((p4294967295_cert_s0_k24).take 16).all (p4294967295_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s24_p16 : ((p4294967295_cert_s0_k24).drop 16).all (p4294967295_f 9) = true := by decide +kernel
lemma p4294967295_cert_s0_s24 : (p4294967295_cert_s0_k24).all (p4294967295_f 9) = true :=
  all_first p4294967295_cert_s0_k24 (p4294967295_f 9) 16 p4294967295_cert_s0_s24_p0 (p4294967295_cert_s0_s24_p16)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_p24 : (((p4294967295_cert_k0).drop 24).take 1).all (p4294967295_f 10) = true :=
  expand_refute 4294967295 857209354 3437757941 p4294967295_M p4294967295_g 7 (((p4294967295_cert_k0).drop 24).take 1) (by decide +kernel) (frontAll p4294967295_cert_s0_k24_eq p4294967295_cert_s0_s24)
def p4294967295_cert_s0_k25_computed : List St := ((p4294967295_cert_k0).drop 25).flatMap (kidsL 4294967295 p4294967295_M p4294967295_g 9)
def p4294967295_cert_s0_k25 : List St := [⟨2863333375, sub4294967295FrontNat716, [sub4294967295FrontW62, sub4294967295FrontW1, sub4294967295FrontW5, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨3435986943, sub4294967295FrontNat722, [sub4294967295FrontW63, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨4042326015, sub4294967295FrontNat730, [sub4294967295FrontW64, sub4294967295FrontW3, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨4278255615, sub4294967295FrontNat736, [sub4294967295FrontW65, sub4294967295FrontW4, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨2863267840, sub4294967295FrontNat759, [sub4294967295FrontW10, sub4294967295FrontW1, sub4294967295FrontW25, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨3435921408, sub4294967295FrontNat760, [sub4294967295FrontW14, sub4294967295FrontW25, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨3435921408, sub4294967295FrontNat761, [sub4294967295FrontW14, sub4294967295FrontW2, sub4294967295FrontW25, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨4042260480, sub4294967295FrontNat762, [sub4294967295FrontW17, sub4294967295FrontW3, sub4294967295FrontW25, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨4278190080, sub4294967295FrontNat763, [sub4294967295FrontW19, sub4294967295FrontW4, sub4294967295FrontW25, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨2290649224, sub4294967295FrontNat764, [sub4294967295FrontW0, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW25, sub4294967295FrontW5, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨2694881440, sub4294967295FrontNat765, [sub4294967295FrontW6, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW25, sub4294967295FrontW5, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨4210752250, sub4294967295FrontNat766, [sub4294967295FrontW7, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW25, sub4294967295FrontW5, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨2852170240, sub4294967295FrontNat767, [sub4294967295FrontW8, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW25, sub4294967295FrontW5, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨4289396650, sub4294967295FrontNat768, [sub4294967295FrontW9, sub4294967295FrontW1, sub4294967295FrontW4, sub4294967295FrontW25, sub4294967295FrontW5, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨3233857728, sub4294967295FrontNat769, [sub4294967295FrontW12, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW25, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW4]⟩, ⟨3422604288, sub4294967295FrontNat770, [sub4294967295FrontW13, sub4294967295FrontW2, sub4294967295FrontW4, sub4294967295FrontW25, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW3]⟩, ⟨4026593280, sub4294967295FrontNat771, [sub4294967295FrontW15, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW25, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW2]⟩, ⟨4293984240, sub4294967295FrontNat772, [sub4294967295FrontW16, sub4294967295FrontW3, sub4294967295FrontW4, sub4294967295FrontW25, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW2]⟩, ⟨1431655765, sub4294967295FrontNat773, [sub4294967295FrontW21, sub4294967295FrontW25, sub4294967295FrontW5, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨1431655765, sub4294967295FrontNat774, [sub4294967295FrontW21, sub4294967295FrontW1, sub4294967295FrontW25, sub4294967295FrontW5, sub4294967295FrontW2, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨858993459, sub4294967295FrontNat775, [sub4294967295FrontW22, sub4294967295FrontW25, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW3, sub4294967295FrontW4]⟩, ⟨252645135, sub4294967295FrontNat776, [sub4294967295FrontW23, sub4294967295FrontW25, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨252645135, sub4294967295FrontNat777, [sub4294967295FrontW23, sub4294967295FrontW3, sub4294967295FrontW25, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW4]⟩, ⟨16711935, sub4294967295FrontNat778, [sub4294967295FrontW24, sub4294967295FrontW25, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3]⟩, ⟨16711935, sub4294967295FrontNat779, [sub4294967295FrontW24, sub4294967295FrontW4, sub4294967295FrontW25, sub4294967295FrontW5, sub4294967295FrontW1, sub4294967295FrontW2, sub4294967295FrontW3]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_k25_eq : p4294967295_cert_s0_k25_computed = p4294967295_cert_s0_k25 := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s25_p0 : ((p4294967295_cert_s0_k25).take 14).all (p4294967295_f 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_s25_p14 : ((p4294967295_cert_s0_k25).drop 14).all (p4294967295_f 9) = true := by decide +kernel
lemma p4294967295_cert_s0_s25 : (p4294967295_cert_s0_k25).all (p4294967295_f 9) = true :=
  all_first p4294967295_cert_s0_k25 (p4294967295_f 9) 14 p4294967295_cert_s0_s25_p0 (p4294967295_cert_s0_s25_p14)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_s0_p25 : ((p4294967295_cert_k0).drop 25).all (p4294967295_f 10) = true :=
  expand_refute 4294967295 857209354 3437757941 p4294967295_M p4294967295_g 7 ((p4294967295_cert_k0).drop 25) (by decide +kernel) (frontAll p4294967295_cert_s0_k25_eq p4294967295_cert_s0_s25)
lemma p4294967295_cert_s0 : (p4294967295_cert_k0).all (p4294967295_f 10) = true :=
  all_first p4294967295_cert_k0 (p4294967295_f 10) 1 p4294967295_cert_s0_p0 (all_next p4294967295_cert_k0 (p4294967295_f 10) 1 1 p4294967295_cert_s0_p1 (all_next p4294967295_cert_k0 (p4294967295_f 10) 2 1 p4294967295_cert_s0_p2 (all_next p4294967295_cert_k0 (p4294967295_f 10) 3 1 p4294967295_cert_s0_p3 (all_next p4294967295_cert_k0 (p4294967295_f 10) 4 1 p4294967295_cert_s0_p4 (all_next p4294967295_cert_k0 (p4294967295_f 10) 5 2 p4294967295_cert_s0_p5 (all_next p4294967295_cert_k0 (p4294967295_f 10) 7 1 p4294967295_cert_s0_p7 (all_next p4294967295_cert_k0 (p4294967295_f 10) 8 1 p4294967295_cert_s0_p8 (all_next p4294967295_cert_k0 (p4294967295_f 10) 9 1 p4294967295_cert_s0_p9 (all_next p4294967295_cert_k0 (p4294967295_f 10) 10 1 p4294967295_cert_s0_p10 (all_next p4294967295_cert_k0 (p4294967295_f 10) 11 1 p4294967295_cert_s0_p11 (all_next p4294967295_cert_k0 (p4294967295_f 10) 12 1 p4294967295_cert_s0_p12 (all_next p4294967295_cert_k0 (p4294967295_f 10) 13 3 p4294967295_cert_s0_p13 (all_next p4294967295_cert_k0 (p4294967295_f 10) 16 1 p4294967295_cert_s0_p16 (all_next p4294967295_cert_k0 (p4294967295_f 10) 17 1 p4294967295_cert_s0_p17 (all_next p4294967295_cert_k0 (p4294967295_f 10) 18 1 p4294967295_cert_s0_p18 (all_next p4294967295_cert_k0 (p4294967295_f 10) 19 1 p4294967295_cert_s0_p19 (all_next p4294967295_cert_k0 (p4294967295_f 10) 20 1 p4294967295_cert_s0_p20 (all_next p4294967295_cert_k0 (p4294967295_f 10) 21 1 p4294967295_cert_s0_p21 (all_next p4294967295_cert_k0 (p4294967295_f 10) 22 1 p4294967295_cert_s0_p22 (all_next p4294967295_cert_k0 (p4294967295_f 10) 23 1 p4294967295_cert_s0_p23 (all_next p4294967295_cert_k0 (p4294967295_f 10) 24 1 p4294967295_cert_s0_p24 (p4294967295_cert_s0_p25))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4294967295_cert_p0 : (p4294967295_root).all (p4294967295_f 11) = true :=
  expand_refute 4294967295 857209354 3437757941 p4294967295_M p4294967295_g 8 (p4294967295_root) (by decide +kernel) (frontAll p4294967295_cert_k0_eq p4294967295_cert_s0)
lemma p4294967295_cert : (p4294967295_root).all (p4294967295_f 11) = true :=
  p4294967295_cert_p0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma main_refute : SubRefute 4294967295 11 :=
  prove_submat (M := 4294967295) (target := 857209354) (ngoal := 3437757941) (m60 := p4294967295_M) (guard := p4294967295_g) (binit := p4294967295_b) (K := 11) (lanes := p4294967295_L) (inpw := p4294967295_I) (by decide +kernel) (ball_cons node3435973836 (ball_cons node16711935 (ball_cons node4294901760 (ball_cons node858993459 (ball_cons node1145324612 (ball_cons node4278255360 (ball_cons node13369548 (ball_cons node202116108 (ball_cons node16711680 (ball_cons node251662080 (ball_cons node13107 (ball_cons node3342387 (ball_cons node52428 (ball_cons node1426085120 (ball_cons node1347440720 (ball_cons node786444 (ball_cons node4042260480 (ball_cons node2863267840 (ball_cons node2290649224 ball_nil))))))))))))))))))) p4294967295_cert
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11)
    (hrep : ∀ p : Fin 5 → Bool, C.eval (List.ofFn p) = f p) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 5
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
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 5 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

theorem lower : ∀ t : ℕ, HasCircuitSize 5 f t → 12 ≤ t := by
  rintro t ⟨C,hfan,hs,he⟩
  by_contra ht
  exact refute_core C hfan (by omega) he
end CircP
end PEqualNP.Outside.V_meta_127641__k13.Coach007_V_meta_127671
namespace PEqualNP.Outside.V_meta_127641__k13.Proof
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

namespace AntonEklund_V_meta_127040
section elim
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev St := Bool ⊕ ℕ

def sv (nv : ℕ → Bool) : St → Bool
  | .inl b => b
  | .inr j => nv j

def simpAnd : List St → St ⊕ Gate
  | [] => .inl (.inl true)
  | [s] => .inl s
  | [.inl b, s] => .inl (bif b then s else .inl false)
  | [.inr j, .inl b] => .inl (bif b then .inr j else .inl false)
  | [.inr j, .inr l] => .inr ⟨.and, [j, l]⟩
  | _ => .inl (.inl false)

def simpOr : List St → St ⊕ Gate
  | [] => .inl (.inl false)
  | [s] => .inl s
  | [.inl b, s] => .inl (bif b then .inl true else s)
  | [.inr j, .inl b] => .inl (bif b then .inl true else .inr j)
  | [.inr j, .inr l] => .inr ⟨.or, [j, l]⟩
  | _ => .inl (.inl false)

def simpNot : List St → St ⊕ Gate
  | [] => .inl (.inl true)
  | .inl b :: _ => .inl (.inl (!b))
  | .inr j :: _ => .inr ⟨.not, [j]⟩

def simpG (op : GateOp) (ins : List St) : St ⊕ Gate :=
  match op with
  | .and => simpAnd ins
  | .or => simpOr ins
  | .not => simpNot ins
  | _ => .inl (.inl false)

def okG (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

lemma simpG_inl (nv : ℕ → Bool) {op : GateOp} (hop : op = .and ∨ op = .or ∨ op = .not)
    (ins : List St) (hl : ins.length ≤ 2) (s : St) (h : simpG op ins = .inl s) :
    op.eval (ins.map (sv nv)) = sv nv s ∧ ∀ j, s = .inr j → .inr j ∈ ins := by
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;> simp [simpG, simpAnd, simpOr, simpNot] at h <;> subst h <;>
      simp [GateOp.eval, sv]
  · rcases a with (_ | _) | j <;> rcases hop with rfl | rfl | rfl <;>
      simp [simpG, simpAnd, simpOr, simpNot] at h <;> subst h <;> simp [GateOp.eval, sv]
  · rcases a with (_ | _) | j <;> rcases b with (_ | _) | l <;> rcases hop with rfl | rfl | rfl <;>
      simp [simpG, simpAnd, simpOr, simpNot] at h <;> subst h <;> simp [GateOp.eval, sv]
  · simp only [List.length_cons] at hl
    omega

lemma simpG_inr (nv val : ℕ → Bool) (st : ℕ → St) (hw : ∀ a j, st a = .inr j → val a = nv j)
    {op : GateOp} (hop : op = .and ∨ op = .or ∨ op = .not)
    (l : List ℕ) (hl : l.length ≤ 2) (g' : Gate) (h : simpG op (l.map st) = .inr g') :
    okG g' ∧ (∀ j ∈ g'.inputs, ∃ a, st a = .inr j) ∧
      op.eval (l.map val) = g'.op.eval (g'.inputs.map nv) := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;> simp [simpG, simpAnd, simpOr, simpNot] at h
  · rcases hsa : st a with (_ | _) | j <;> rcases hop with rfl | rfl | rfl <;>
      simp [simpG, simpAnd, simpOr, simpNot, hsa] at h
    subst h
    refine ⟨⟨by simp, by simp⟩, ?_, by simp [GateOp.eval, hw a j hsa]⟩
    intro j' hj'
    rw [List.mem_singleton] at hj'
    exact ⟨a, hj' ▸ hsa⟩
  · rcases hop with rfl | rfl | rfl
    · rcases hsa : st a with (_ | _) | j <;> rcases hsb : st b with (_ | _) | k <;>
        simp [simpG, simpAnd, hsa, hsb] at h
      subst h
      refine ⟨⟨by simp, by simp⟩, ?_, by simp [GateOp.eval, hw a j hsa, hw b k hsb]⟩
      intro j' hj'
      rw [List.mem_cons, List.mem_singleton] at hj'
      rcases hj' with hj' | hj'
      · exact ⟨a, hj' ▸ hsa⟩
      · exact ⟨b, hj' ▸ hsb⟩
    · rcases hsa : st a with (_ | _) | j <;> rcases hsb : st b with (_ | _) | k <;>
        simp [simpG, simpOr, hsa, hsb] at h
      subst h
      refine ⟨⟨by simp, by simp⟩, ?_, by simp [GateOp.eval, hw a j hsa, hw b k hsb]⟩
      intro j' hj'
      rw [List.mem_cons, List.mem_singleton] at hj'
      rcases hj' with hj' | hj'
      · exact ⟨a, hj' ▸ hsa⟩
      · exact ⟨b, hj' ▸ hsb⟩
    · rcases hsa : st a with (_ | _) | j <;> simp [simpG, simpNot, hsa] at h
      subst h
      refine ⟨⟨by simp, by simp⟩, ?_, by simp [GateOp.eval, hw a j hsa]⟩
      intro j' hj'
      rw [List.mem_singleton] at hj'
      exact ⟨a, hj' ▸ hsa⟩
  · simp only [List.length_cons] at hl
    omega

def ostep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun a => w.getD a false)]

def sstep (m : ℕ) (acc : List St × List Gate) (g : Gate) : List St × List Gate :=
  match simpG g.op (g.inputs.map fun a => acc.1.getD a (.inl false)) with
  | .inl s => (acc.1 ++ [s], acc.2)
  | .inr g' => (acc.1 ++ [.inr (m + acc.2.length)], acc.2 ++ [g'])

lemma difP {α : Type} {p : Prop} [Decidable p] (h : p) (a : p → α) (b : ¬p → α) : dite p a b = a h := by
  simp [h]

lemma difN {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a : p → α) (b : ¬p → α) : dite p a b = b h := by
  simp [h]

lemma getD_big {α : Type} (l : List α) (d : α) (a : ℕ) (h : l.length ≤ a) : l.getD a d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

lemma getD_snoc_lt {α : Type} (l : List α) (v d : α) (a : ℕ) (h : a < l.length) :
    (l ++ [v]).getD a d = l.getD a d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma getD_snoc_eq {α : Type} (l : List α) (v d : α) (a : ℕ) (h : a = l.length) :
    (l ++ [v]).getD a d = v := by
  subst h
  simp [List.getD_eq_getElem?_getD]

lemma getD_snoc_gt {α : Type} (l : List α) (v d : α) (a : ℕ) (h : l.length < a) :
    (l ++ [v]).getD a d = d :=
  getD_big _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)

lemma getD_fn {α : Type} {m : ℕ} (F : Fin m → α) (d : α) (a : ℕ) :
    (List.ofFn F).getD a d = if h : a < m then F ⟨a, h⟩ else d := by
  by_cases h : a < m
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [difN h]
    exact getD_big _ _ _ (by simpa using h)

lemma ostep_len (G : List Gate) : ∀ Y : List Bool, (G.foldl ostep Y).length = Y.length + G.length := by
  induction G with
  | nil => intro Y; simp
  | cons g G ih =>
    intro Y
    simp only [List.foldl_cons, ih, ostep, List.length_append, List.length_cons, List.length_nil]
    omega

lemma ostep_length (w : List Bool) (g : Gate) : (ostep w g).length = w.length + 1 := by
  simp [ostep]

lemma ostep_lt (w : List Bool) (g : Gate) (a : ℕ) (h : a < w.length) :
    (ostep w g).getD a false = w.getD a false := getD_snoc_lt _ _ _ _ h

lemma ostep_eq (w : List Bool) (g : Gate) (a : ℕ) (h : a = w.length) :
    (ostep w g).getD a false = g.op.eval (g.inputs.map fun a => w.getD a false) :=
  getD_snoc_eq _ _ _ _ h

lemma ostep_gt (w : List Bool) (g : Gate) (a : ℕ) (h : w.length < a) :
    (ostep w g).getD a false = false := getD_snoc_gt _ _ _ _ h

def Inv (c0 m : ℕ) (A : Prop) (Y w : List Bool) (S : List St) (G : List Gate) : Prop :=
  Y.length = m ∧ S.length = w.length ∧ c0 + G.length ≤ w.length ∧ (∀ g ∈ G, okG g) ∧
  (∀ a j, S.getD a (.inl false) = .inr j → j < m + G.length) ∧
  ((w.length = c0 + G.length ∨ A) → ∀ a j, S.getD a (.inl false) = .inr j →
      w.getD a false = (G.foldl ostep Y).getD j false) ∧
  (A → ∀ a b, S.getD a (.inl false) = .inl b → w.getD a false = b)

lemma inv_step {c0 m : ℕ} {A : Prop} {Y w : List Bool} {S : List St} {G : List Gate} (g : Gate)
    (hg : okG g) (h : Inv c0 m A Y w S G) :
    Inv c0 m A Y (ostep w g) (sstep m (S, G) g).1 (sstep m (S, G) g).2 := by
  obtain ⟨hY, hlen, hcnt, hok, hval, hw, hc⟩ := h
  have hnl : (G.foldl ostep Y).length = m + G.length := by rw [ostep_len, hY]
  have hol := ostep_length w g
  unfold sstep
  cases hs : simpG g.op (g.inputs.map fun a => S.getD a (.inl false)) with
  | inl s =>
    dsimp only
    have h1 := fun nv => simpG_inl nv hg.1 _ (by simpa using hg.2) s hs
    have hsj : ∀ j, s = .inr j → j < m + G.length := by
      intro j hj
      obtain ⟨a, _, ha⟩ := List.mem_map.1 ((h1 (fun _ => false)).2 j hj)
      exact hval a j ha
    have hA : A → (g.op.eval (g.inputs.map fun a => w.getD a false)) =
        sv (fun j => (G.foldl ostep Y).getD j false) s := by
      intro hA
      have hv : ∀ a, sv (fun j => (G.foldl ostep Y).getD j false) (S.getD a (.inl false)) =
          w.getD a false := by
        intro a
        rcases hsa : S.getD a (.inl false) with b | j
        · exact (hc hA a b hsa).symm
        · exact (hw (Or.inr hA) a j hsa).symm
      rw [← (h1 _).1, List.map_map]
      congr 1
      apply List.map_congr_left
      intro a _
      exact (hv a).symm
    refine ⟨hY, ?_, ?_, hok, ?_, ?_, ?_⟩
    · simp [ostep, hlen]
    · show c0 + G.length ≤ (ostep w g).length
      omega
    · intro a j ha
      rcases Nat.lt_trichotomy a S.length with h2 | h2 | h2
      · rw [getD_snoc_lt _ _ _ _ h2] at ha
        exact hval a j ha
      · rw [getD_snoc_eq _ _ _ _ h2] at ha
        exact hsj j ha
      · rw [getD_snoc_gt _ _ _ _ h2] at ha
        exact absurd ha (by simp)
    · intro hP a j ha
      have hA' : A := by
        rcases hP with hP | hP
        · exfalso
          have hP' : (ostep w g).length = c0 + G.length := hP
          omega
        · exact hP
      rcases Nat.lt_trichotomy a S.length with h2 | h2 | h2
      · rw [getD_snoc_lt _ _ _ _ h2] at ha
        rw [ostep_lt w g a (by omega)]
        exact hw (Or.inr hA') a j ha
      · rw [getD_snoc_eq _ _ _ _ h2] at ha
        rw [ostep_eq w g a (by omega), hA hA', ha]
        rfl
      · rw [getD_snoc_gt _ _ _ _ h2] at ha
        exact absurd ha (by simp)
    · intro hA' a b ha
      rcases Nat.lt_trichotomy a S.length with h2 | h2 | h2
      · rw [getD_snoc_lt _ _ _ _ h2] at ha
        rw [ostep_lt w g a (by omega)]
        exact hc hA' a b ha
      · rw [getD_snoc_eq _ _ _ _ h2] at ha
        rw [ostep_eq w g a (by omega), hA hA', ha]
        rfl
      · rw [getD_snoc_gt _ _ _ _ h2] at ha
        rw [ostep_gt w g a (by omega)]
        exact Sum.inl.inj ha
  | inr g' =>
    dsimp only
    obtain ⟨hg'ok, hg'in, _⟩ := simpG_inr (fun _ => false) (fun _ => false)
      (fun a => S.getD a (.inl false)) (fun _ _ _ => rfl) hg.1 g.inputs hg.2 g' hs
    refine ⟨hY, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [ostep, hlen]
    · show c0 + (G ++ [g']).length ≤ (ostep w g).length
      rw [List.length_append, List.length_singleton]
      omega
    · intro g2 hg2
      rcases List.mem_append.1 hg2 with h2 | h2
      · exact hok g2 h2
      · rw [List.mem_singleton] at h2
        rw [h2]
        exact hg'ok
    · intro a j ha
      show j < m + (G ++ [g']).length
      rw [List.length_append, List.length_singleton]
      rcases Nat.lt_trichotomy a S.length with h2 | h2 | h2
      · rw [getD_snoc_lt _ _ _ _ h2] at ha
        have := hval a j ha
        omega
      · rw [getD_snoc_eq _ _ _ _ h2] at ha
        have := Sum.inr.inj ha
        omega
      · rw [getD_snoc_gt _ _ _ _ h2] at ha
        exact absurd ha (by simp)
    · intro hP a j ha
      have hP' : w.length = c0 + G.length ∨ A := by
        rcases hP with hP | hP
        · left
          have hP2 : (ostep w g).length = c0 + (G ++ [g']).length := hP
          rw [List.length_append, List.length_singleton] at hP2
          omega
        · exact Or.inr hP
      have hev := (simpG_inr (fun j => (G.foldl ostep Y).getD j false) (fun a => w.getD a false)
        (fun a => S.getD a (.inl false)) (hw hP') hg.1 g.inputs hg.2 g' hs).2.2
      show (ostep w g).getD a false = ((G ++ [g']).foldl ostep Y).getD j false
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases Nat.lt_trichotomy a S.length with h2 | h2 | h2
      · rw [getD_snoc_lt _ _ _ _ h2] at ha
        have := hval a j ha
        rw [ostep_lt w g a (by omega), ostep_lt (G.foldl ostep Y) g' j (by omega)]
        exact hw hP' a j ha
      · rw [getD_snoc_eq _ _ _ _ h2] at ha
        have := Sum.inr.inj ha
        rw [ostep_eq w g a (by omega), ostep_eq (G.foldl ostep Y) g' j (by omega)]
        exact hev
      · rw [getD_snoc_gt _ _ _ _ h2] at ha
        exact absurd ha (by simp)
    · intro hA' a b ha
      rcases Nat.lt_trichotomy a S.length with h2 | h2 | h2
      · rw [getD_snoc_lt _ _ _ _ h2] at ha
        rw [ostep_lt w g a (by omega)]
        exact hc hA' a b ha
      · rw [getD_snoc_eq _ _ _ _ h2] at ha
        exact absurd ha (by simp)
      · rw [getD_snoc_gt _ _ _ _ h2] at ha
        rw [ostep_gt w g a (by omega)]
        exact Sum.inl.inj ha

lemma inv_run {c0 m : ℕ} {A : Prop} {Y : List Bool} : ∀ (gs : List Gate) (w : List Bool) (S : List St)
    (G : List Gate), (∀ g ∈ gs, okG g) → Inv c0 m A Y w S G →
    Inv c0 m A Y (gs.foldl ostep w) (gs.foldl (sstep m) (S, G)).1 (gs.foldl (sstep m) (S, G)).2
  | [], _, _, _, _, h => h
  | g :: gs, w, S, G, hg, h => by
    simp only [List.foldl_cons]
    exact inv_run gs _ _ _ (fun g' hg' => hg g' (by simp [hg'])) (inv_step g (hg g (by simp)) h)

def st0 (i : ℕ) (c : Bool) (a : ℕ) : St :=
  if a = i then .inl c else if a < i then .inr a else .inr (a - 1)

lemma st0_lt (i : ℕ) (c : Bool) (a : ℕ) (h : a < i) : st0 i c a = .inr a := by
  simp [st0, Nat.ne_of_lt h, h]

lemma st0_eq (i : ℕ) (c : Bool) : st0 i c i = .inl c := by
  simp [st0]

lemma st0_gt (i : ℕ) (c : Bool) (a : ℕ) (h : i < a) : st0 i c a = .inr (a - 1) := by
  simp [st0, Nat.ne_of_gt h, Nat.not_lt_of_gt h]

lemma succAbove_val {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val + 1 := by
  unfold Fin.succAbove
  by_cases h : j.val < i.val
  · simp [Fin.lt_def, h]
  · simp [Fin.lt_def, h]

lemma inv_start {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin (n + 1) → Bool) :
    Inv (n + 1) n (x i = c) (List.ofFn fun j => x (i.succAbove j)) (List.ofFn x)
      (List.ofFn fun k : Fin (n + 1) => st0 i.val c k.val) [] := by
  have hi := i.isLt
  refine ⟨by simp, by simp, by simp, by simp, ?_, ?_, ?_⟩
  · intro a j ha
    rw [getD_fn] at ha
    by_cases h1 : a < n + 1
    · rw [difP h1] at ha
      change st0 i.val c a = .inr j at ha
      rcases Nat.lt_trichotomy a i.val with h2 | h2 | h2
      · rw [st0_lt _ _ _ h2] at ha
        have := Sum.inr.inj ha
        simp only [List.length_nil]
        omega
      · rw [h2, st0_eq] at ha
        exact absurd ha (by simp)
      · rw [st0_gt _ _ _ h2] at ha
        have := Sum.inr.inj ha
        simp only [List.length_nil]
        omega
    · rw [difN h1] at ha
      exact absurd ha (by simp)
  · intro _ a j ha
    rw [getD_fn] at ha
    rw [List.foldl_nil, getD_fn, getD_fn]
    by_cases h1 : a < n + 1
    · rw [difP h1] at ha
      change st0 i.val c a = .inr j at ha
      rw [difP h1]
      rcases Nat.lt_trichotomy a i.val with h2 | h2 | h2
      · rw [st0_lt _ _ _ h2] at ha
        have hj := Sum.inr.inj ha
        subst hj
        rw [difP (by omega)]
        congr 1
        apply Fin.ext
        rw [succAbove_val]
        simp [h2]
      · rw [h2, st0_eq] at ha
        exact absurd ha (by simp)
      · rw [st0_gt _ _ _ h2] at ha
        have hj := Sum.inr.inj ha
        subst hj
        rw [difP (by omega)]
        congr 1
        apply Fin.ext
        rw [succAbove_val]
        have h3 : ¬ (a - 1 < i.val) := by omega
        simp only [h3, ite_false]
        omega
    · rw [difN h1] at ha
      exact absurd ha (by simp)
  · intro hA a b ha
    rw [getD_fn] at ha
    rw [getD_fn]
    by_cases h1 : a < n + 1
    · rw [difP h1] at ha
      change st0 i.val c a = .inl b at ha
      rw [difP h1]
      rcases Nat.lt_trichotomy a i.val with h2 | h2 | h2
      · rw [st0_lt _ _ _ h2] at ha
        exact absurd ha (by simp)
      · subst h2
        rw [st0_eq] at ha
        have hb := Sum.inl.inj ha
        rw [← hb, ← hA]
      · rw [st0_gt _ _ _ h2] at ha
        exact absurd ha (by simp)
    · rw [difN h1] at ha
      rw [difN h1]
      exact Sum.inl.inj ha

theorem elim_one {n : ℕ} (i : Fin (n + 1)) (c : Bool) {f : (Fin (n + 1) → Bool) → Bool} {t : ℕ}
    (h : HasCircuitSize (n + 1) f t)
    (yd : Fin n → Bool) (hdep : f (i.insertNth true yd) ≠ f (i.insertNth false yd))
    (y0 : Fin n → Bool) (hy0 : f (i.insertNth c y0) = false) :
    HasCircuitSize n (fun y => f (i.insertNth c y)) (t - 1) := by
  obtain ⟨C, hfan, hsize, hcomp⟩ := h
  have hok : ∀ g ∈ C.gates, okG g := by
    intro g hg
    have := hfan g hg
    simpa [okG] using this
  have hrem : ∀ (b : Bool) (y : Fin n → Bool),
      (fun j => (i.insertNth b y : Fin (n + 1) → Bool) (i.succAbove j)) = y := by
    intro b y
    funext j
    simp
  have hinv := fun x : Fin (n + 1) → Bool => inv_run C.gates _ _ _ hok (inv_start i c x)
  generalize hR : C.gates.foldl (sstep n) (List.ofFn fun k : Fin (n + 1) => st0 i.val c k.val, []) = res
    at hinv
  have hwl : ∀ x : Fin (n + 1) → Bool, (C.gates.foldl ostep (List.ofFn x)).length = n + 1 + C.gates.length := by
    intro x
    rw [ostep_len]
    simp
  have hev : ∀ x : Fin (n + 1) → Bool, (C.gates.foldl ostep (List.ofFn x)).getD C.output false = f x :=
    fun x => hcomp x
  change C.gates.length ≤ t at hsize
  rcases hst : res.1.getD C.output (.inl false) with b | j
  · have hconst : ∀ y : Fin n → Bool, f (i.insertNth c y) = b := by
      intro y
      obtain ⟨_, _, _, _, _, _, hc⟩ := hinv (i.insertNth c y)
      rw [← hev]
      exact hc (by simp) _ _ hst
    cases b
    · refine ⟨⟨[], n⟩, by simp [FanInTwo], by simp [Circuit.size], ?_⟩
      intro y
      show (List.ofFn y).getD n false = f (i.insertNth c y)
      rw [hconst y]
      exact getD_big _ _ _ (by simp)
    · rw [hconst y0] at hy0
      exact absurd hy0 (by simp)
  · have hlt : res.2.length < C.gates.length := by
      obtain ⟨_, _, hcnt, _, _, _, _⟩ := hinv (i.insertNth c y0)
      rw [hwl] at hcnt
      by_contra hge
      have heq : res.2.length = C.gates.length := by omega
      apply hdep
      obtain ⟨_, _, _, _, _, hw1, _⟩ := hinv (i.insertNth true yd)
      obtain ⟨_, _, _, _, _, hw0, _⟩ := hinv (i.insertNth false yd)
      rw [hwl] at hw1 hw0
      have e1 := hw1 (Or.inl (by omega)) _ _ hst
      have e0 := hw0 (Or.inl (by omega)) _ _ hst
      rw [hev, hrem] at e1 e0
      rw [e1, e0]
    refine ⟨⟨res.2, j⟩, ?_, by simp only [Circuit.size]; omega, ?_⟩
    · obtain ⟨_, _, _, hokr, _, _, _⟩ := hinv (i.insertNth c y0)
      intro g hg
      have := hokr g hg
      simpa [okG] using this
    · intro y
      obtain ⟨_, _, _, _, _, hw, _⟩ := hinv (i.insertNth c y)
      have e := hw (Or.inr (by simp)) _ _ hst
      rw [hev, hrem] at e
      exact e.symm

end elim
end AntonEklund_V_meta_127040
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower0 (s : ℕ) (h : HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348697834584586 : ℕ).testBit (tableIndex x)) s) : 13 ≤ s := by
  let i : Fin 6 := 3
  have drop := AntonEklund_V_meta_127040.elim_one i false h (fun a => Nat.testBit 4 a.val) (by decide +kernel) (fun a => Nat.testBit 0 a.val) (by decide +kernel)
  obtain ⟨C, hf, hs, hc⟩ := drop
  have res : ∀ y, (fun x : Fin 6 → Bool => (3689348697834584586 : ℕ).testBit (tableIndex x)) (i.insertNth false y) = (fun x : Fin 5 → Bool => (857209354 : ℕ).testBit (tableIndex x)) y := by decide +kernel
  have lower := PEqualNP.Outside.V_meta_127641__k13.Coach007_V_meta_127671.lower (s - 1) ⟨C, hf, hs, fun y => (hc y).trans (res y)⟩
  omega
def witness : Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [12, 0]⟩, ⟨.and, [13, 11]⟩, ⟨.and, [12, 2]⟩, ⟨.or, [15, 10]⟩, ⟨.not, [14]⟩, ⟨.and, [17, 16]⟩], 18⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348697834584586 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness, by simp [FanInTwo, witness], by decide, by decide +kernel⟩
end PEqualNP.Outside.V_meta_127641__k13.Proof

theorem PEqualNP.Outside.V_meta_127641__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348697834584586 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348697834584586 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127641__k13.Proof.upper, PEqualNP.Outside.V_meta_127641__k13.Proof.lower0⟩
