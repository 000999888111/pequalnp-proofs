import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134515_aux.Lanes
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
theorem nilH {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem each {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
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
structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq
structure St where
  ls : ℕ
  pz : ℕ
  ws : List W
  deriving DecidableEq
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
theorem tight_weight {M target : Nat} (f : Nat → Nat)
    (hb : ∀ a b, ∀ z ∈ bopM M a b, f z ≤ f a + f b)
    {zs : List Nat} {s : Finset Nat} (tr : liveTrace (bopM M) (uopM M) target zs s)
    (ht : s.card = zs.length + 1) :
    f target ≤ ∑ w ∈ s, f w := by
  induction zs generalizing s with
  | nil => change s = {target} at tr; simp [tr]
  | cons z zs ih =>
    rcases tr with ⟨_,⟨A,R,op,hz,rfl,rfl⟩,tail⟩
    have nz : z ∉ R := fun h => hz (Finset.mem_union_right _ h)
    have len := liveTrace_card tail
    rw [Finset.card_insert_of_notMem nz] at len
    have hu := Finset.card_union_le A R
    simp only [List.length_cons] at ht
    rcases op with ⟨a,b,hab,rfl,ok⟩ | ⟨a,rfl,_⟩
    · have hpair : ({a,b} : Finset Nat).card = 2 := by simp [hab]
      rw [hpair] at hu
      have hdis : Disjoint ({a,b} : Finset Nat) R :=
        Finset.card_union_eq_card_add_card.mp (by rw [hpair]; omega)
      have lc : (insert z R).card = zs.length + 1 := by rw [Finset.card_insert_of_notMem nz]; omega
      have h := ih tail lc
      rw [Finset.sum_insert nz] at h
      rw [Finset.sum_union hdis, Finset.sum_insert (by simpa using hab), Finset.sum_singleton]
      have sub := hb a b z ok
      omega
    · simp only [Finset.card_singleton] at hu
      omega
def bits6 (a b c d e f : Bool) : Fin 64 :=
  ⟨a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat + 32*f.toNat, by
    have h (q : Bool) : q.toNat ≤ 1 := by cases q <;> decide
    have := h a; have := h b; have := h c; have := h d; have := h e; have := h f
    omega⟩
def sample6 (p q r s t u w : Nat) : Fin 64 :=
  bits6 (w.testBit p) (w.testBit q) (w.testBit r) (w.testBit s) (w.testBit t) (w.testBit u)
def weight6 (x : Fin 64) : Nat :=
  let w := x.val
  let a := w.testBit 0
  let b := !(w.testBit 3)
  let left := a && (!(w.testBit 4) || !(w.testBit 5))
  let right := b && (w.testBit 1 || w.testBit 2)
  let ll := a && !(w.testBit 4) && !(w.testBit 5)
  let rr := b && w.testBit 1 && w.testBit 2
  (left || right).toNat + (ll || rr).toNat + (ll && rr).toNat
theorem weight6_bin : ∀ x y : Fin 64,
  weight6 (x &&& y) ≤ weight6 x + weight6 y ∧ weight6 (x ||| y) ≤ weight6 x + weight6 y := by decide +kernel
theorem bits_gates : ∀ a b c d e f g h i j k l : Bool,
  bits6 (a && g) (b && h) (c && i) (d && j) (e && k) (f && l) =
    bits6 a b c d e f &&& bits6 g h i j k l ∧
  bits6 (a || g) (b || h) (c || i) (d || j) (e || k) (f || l) =
    bits6 a b c d e f ||| bits6 g h i j k l := by decide +kernel
def boxScore (p q r s t u w : Nat) : Nat := weight6 (sample6 p q r s t u w)
theorem box_sub (M p q r s t u a b z : Nat) (hz : z ∈ bopM M a b) :
    boxScore p q r s t u z ≤ boxScore p q r s t u a + boxScore p q r s t u b := by
  have bitrule := bits_gates (a.testBit p) (a.testBit q) (a.testBit r)
    (a.testBit s) (a.testBit t) (a.testBit u) (b.testBit p) (b.testBit q)
    (b.testBit r) (b.testBit s) (b.testBit t) (b.testBit u)
  have sub := weight6_bin (sample6 p q r s t u a) (sample6 p q r s t u b)
  rcases Finset.mem_insert.mp (Finset.mem_filter.mp hz).1 with eq | rest
  · subst z; simpa only [boxScore, sample6, Nat.testBit_land, bitrule.1] using sub.1
  · have eq := Finset.mem_singleton.mp rest
    subst z; simpa only [boxScore, sample6, Nat.testBit_lor, bitrule.2] using sub.2
def sumBox (a b c d e f : Nat) (ws : List W) : Nat :=
  (ws.map (fun w => boxScore a b c d e f w.tt)).sum
theorem sumBox_fin {ws : List W} (nd : (ws.map W.tt).Nodup) (a b c d e f : Nat) :
    sumBox a b c d e f ws = ∑ w ∈ (ws.map W.tt).toFinset, boxScore a b c d e f w := by
  induction ws with
  | nil => simp [sumBox]
  | cons w l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have nf : w.tt ∉ (l.map W.tt).toFinset := by simpa using fresh
    change boxScore a b c d e f w.tt + sumBox a b c d e f l = _
    rw [ih tail, List.map_cons, List.toFinset_cons, Finset.sum_insert nf]
structure BoxSample where
  p : Nat
  q : Nat
  r : Nat
  s : Nat
  t : Nat
  u : Nat
def boxRule (target : Nat) (ws : List W) (h : BoxSample) : Bool :=
  Nat.ble (boxScore h.p h.q h.r h.s h.t h.u target) (sumBox h.p h.q h.r h.s h.t h.u ws)
theorem boxRule_sound {M target k : Nat} {zs : List Nat} {ws : List W}
    (nd : (ws.map W.tt).Nodup) (tr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (len : zs.length ≤ k) (tight : ws.length = k+1) (h : BoxSample) : boxRule target ws h = true := by
  have card := liveTrace_card tr
  have lc : (ws.map W.tt).toFinset.card = ws.length := by rw [List.toFinset_card_of_nodup nd, List.length_map]
  have bound := tight_weight (boxScore h.p h.q h.r h.s h.t h.u)
    (box_sub M h.p h.q h.r h.s h.t h.u) tr (by omega)
  exact Nat.ble_eq.mpr (by simpa only [sumBox_fin nd] using bound)
namespace BoxMask0
def boxPos : List Nat := [0, 1, 4, 8, 13, 19, 20, 22, 30, 31]
def boxNeg : List Nat := [2, 6, 7, 10, 12, 14, 16, 18, 24, 25, 26, 28, 32, 34]
def lineMask : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x400 58) 0x40010004001000) 58) 0x100040010004001)
def highMask : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x800200 58) 0x20008002000800) 58) 0x80020008002000)
def lowMask : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7ffdff 58) 0x3dfff7ffdfff7ff) 58) 0x37ffdfff7ffdfff)
def colsHit (a : Nat) : Nat :=
  let a := a ||| (a >>> 14)
  let a := a ||| (a >>> 28)
  let a := a ||| (a >>> 56)
  let a := a ||| (a >>> 112)
  a &&& 16383
structure EdgeBox where
  ex : Nat
  rows : Nat
  cols : Nat
def packBox (ex : Nat) : EdgeBox :=
  ⟨ex,(((ex &&& lowMask) + lowMask) ||| ex) &&& highMask,colsHit ex⟩
def boxFind (a : EdgeBox) : List EdgeBox → Option BoxSample
  | [] => none
  | b :: rest =>
    let rc := a.rows &&& b.rows
    let cc := a.cols &&& b.cols
    if rc == 0 || cc == 0 then boxFind a rest else
    let row := rc.log2 / 14
    let col := cc.log2
    let marked := lineMask <<< col
    let u := ((a.ex &&& marked).log2 / 14)
    let v := ((b.ex &&& marked).log2 / 14)
    let shift := row * 14
    let l := ((a.ex >>> shift) &&& 16383).log2
    let j := ((b.ex >>> shift) &&& 16383).log2
    some ⟨boxPos.getD row 0,boxPos.getD u 0,boxPos.getD v 0,
          boxNeg.getD col 0,boxNeg.getD l 0,boxNeg.getD j 0⟩
def findBoxes (exmask : Nat) : List W → List EdgeBox → Option BoxSample
  | [], _ => none
  | w :: tail, prev =>
    let ex := w.s0 &&& exmask
    if ex == 0 then findBoxes exmask tail prev else
    let b := packBox ex
    match boxFind b prev with
    | some h => some h
    | none => findBoxes exmask tail (b::prev)
def repeats : List W → Nat → Nat → Nat
  | [], _, common => common
  | w::ws, seen, common => repeats ws (seen ||| w.s0) (common ||| (seen &&& w.s0))
def rectAllows (M target mask k : Nat) (ws : List W) : Bool :=
  if M != 25088062935 || target != 3227001107 || ws.length != k+1 then true else
  match findBoxes (mask ^^^ repeats ws 0 0) ws [] with
  | none => true
  | some sample => boxRule target ws sample
theorem rectAllows_sound {M target mask k : Nat} {zs : List Nat} {ws : List W}
    (nd : (ws.map W.tt).Nodup) (tr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (len : zs.length ≤ k) : rectAllows M target mask k ws = true := by
  unfold rectAllows
  split
  · rfl
  · rename_i h
    have ht : ws.length = k+1 := by
      by_contra hn
      simp [hn] at h
    split
    · rfl
    · exact boxRule_sound nd tr len ht _
end BoxMask0
namespace BoxMask1
def boxPos : List Nat := [1, 3, 4, 8, 9, 13, 19, 20, 22, 31, 33]
def boxNeg : List Nat := [2, 7, 10, 14, 15, 16, 21, 25, 26, 27, 28, 32, 34]
def lineMask : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4002 58) 0x400200100080) 58) 0x10008004002001)
def highMask : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4002001 58) 0x200100080040) 58) 0x8004002001000)
def lowMask : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffdffe 58) 0x3ffdffefff7ffbf) 58) 0x3f7ffbffdffefff)
def colsHit (a : Nat) : Nat :=
  let a := a ||| (a >>> 13)
  let a := a ||| (a >>> 26)
  let a := a ||| (a >>> 52)
  let a := a ||| (a >>> 104)
  a &&& 8191
structure EdgeBox where
  ex : Nat
  rows : Nat
  cols : Nat
def packBox (ex : Nat) : EdgeBox :=
  ⟨ex,(((ex &&& lowMask) + lowMask) ||| ex) &&& highMask,colsHit ex⟩
def boxFind (a : EdgeBox) : List EdgeBox → Option BoxSample
  | [] => none
  | b :: rest =>
    let rc := a.rows &&& b.rows
    let cc := a.cols &&& b.cols
    if rc == 0 || cc == 0 then boxFind a rest else
    let row := rc.log2 / 13
    let col := cc.log2
    let marked := lineMask <<< col
    let u := ((a.ex &&& marked).log2 / 13)
    let v := ((b.ex &&& marked).log2 / 13)
    let shift := row * 13
    let l := ((a.ex >>> shift) &&& 8191).log2
    let j := ((b.ex >>> shift) &&& 8191).log2
    some ⟨boxPos.getD row 0,boxPos.getD u 0,boxPos.getD v 0,
          boxNeg.getD col 0,boxNeg.getD l 0,boxNeg.getD j 0⟩
def findBoxes (exmask : Nat) : List W → List EdgeBox → Option BoxSample
  | [], _ => none
  | w :: tail, prev =>
    let ex := w.s0 &&& exmask
    if ex == 0 then findBoxes exmask tail prev else
    let b := packBox ex
    match boxFind b prev with
    | some h => some h
    | none => findBoxes exmask tail (b::prev)
def repeats : List W → Nat → Nat → Nat
  | [], _, common => common
  | w::ws, seen, common => repeats ws (seen ||| w.s0) (common ||| (seen &&& w.s0))
def rectAllows (M target mask k : Nat) (ws : List W) : Bool :=
  if M != 32723560350 || target != 10743194394 || ws.length != k+1 then true else
  match findBoxes (mask ^^^ repeats ws 0 0) ws [] with
  | none => true
  | some sample => boxRule target ws sample
theorem rectAllows_sound {M target mask k : Nat} {zs : List Nat} {ws : List W}
    (nd : (ws.map W.tt).Nodup) (tr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (len : zs.length ≤ k) : rectAllows M target mask k ws = true := by
  unfold rectAllows
  split
  · rfl
  · rename_i h
    have ht : ws.length = k+1 := by
      by_contra hn
      simp [hn] at h
    split
    · rfl
    · exact boxRule_sound nd tr len ht _
end BoxMask1
namespace BoxMask2
def boxPos : List Nat := [0, 1, 3, 4, 8, 9, 13, 19, 20, 22, 30, 31, 33]
def boxNeg : List Nat := [2, 6, 7, 10, 12, 14, 15, 16, 18, 21, 32, 34]
def lineMask : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10010010 58) 0x4004004004004) 58) 0x1001001001001)
def highMask : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8008008008 58) 0x2002002002002) 58) 0x800800800800)
def lowMask : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7ff7ff7ff7 58) 0x3fdffdffdffdffd) 58) 0x3ff7ff7ff7ff7ff)
def colsHit (a : Nat) : Nat :=
  let a := a ||| (a >>> 12)
  let a := a ||| (a >>> 24)
  let a := a ||| (a >>> 48)
  let a := a ||| (a >>> 96)
  a &&& 4095
structure EdgeBox where
  ex : Nat
  rows : Nat
  cols : Nat
def packBox (ex : Nat) : EdgeBox :=
  ⟨ex,(((ex &&& lowMask) + lowMask) ||| ex) &&& highMask,colsHit ex⟩
def boxFind (a : EdgeBox) : List EdgeBox → Option BoxSample
  | [] => none
  | b :: rest =>
    let rc := a.rows &&& b.rows
    let cc := a.cols &&& b.cols
    if rc == 0 || cc == 0 then boxFind a rest else
    let row := rc.log2 / 12
    let col := cc.log2
    let marked := lineMask <<< col
    let u := ((a.ex &&& marked).log2 / 12)
    let v := ((b.ex &&& marked).log2 / 12)
    let shift := row * 12
    let l := ((a.ex >>> shift) &&& 4095).log2
    let j := ((b.ex >>> shift) &&& 4095).log2
    some ⟨boxPos.getD row 0,boxPos.getD u 0,boxPos.getD v 0,
          boxNeg.getD col 0,boxNeg.getD l 0,boxNeg.getD j 0⟩
def findBoxes (exmask : Nat) : List W → List EdgeBox → Option BoxSample
  | [], _ => none
  | w :: tail, prev =>
    let ex := w.s0 &&& exmask
    if ex == 0 then findBoxes exmask tail prev else
    let b := packBox ex
    match boxFind b prev with
    | some h => some h
    | none => findBoxes exmask tail (b::prev)
def repeats : List W → Nat → Nat → Nat
  | [], _, common => common
  | w::ws, seen, common => repeats ws (seen ||| w.s0) (common ||| (seen &&& w.s0))
def rectAllows (M target mask k : Nat) (ws : List W) : Bool :=
  if M != 33294251999 || target != 11816936219 || ws.length != k+1 then true else
  match findBoxes (mask ^^^ repeats ws 0 0) ws [] with
  | none => true
  | some sample => boxRule target ws sample
theorem rectAllows_sound {M target mask k : Nat} {zs : List Nat} {ws : List W}
    (nd : (ws.map W.tt).Nodup) (tr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (len : zs.length ≤ k) : rectAllows M target mask k ws = true := by
  unfold rectAllows
  split
  · rfl
  · rename_i h
    have ht : ws.length = k+1 := by
      by_contra hn
      simp [hn] at h
    split
    · rfl
    · exact boxRule_sound nd tr len ht _
end BoxMask2
def rectAllows (M target mask k : Nat) (ws : List W) : Bool :=
  if M == 25088062935 then BoxMask0.rectAllows M target mask k ws else if M == 32723560350 then BoxMask1.rectAllows M target mask k ws else if M == 33294251999 then BoxMask2.rectAllows M target mask k ws else true
theorem rectAllows_sound {M target mask k : Nat} {zs : List Nat} {ws : List W}
    (nd : (ws.map W.tt).Nodup) (tr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (len : zs.length ≤ k) : rectAllows M target mask k ws = true := by
  unfold rectAllows
  split
  · exact BoxMask0.rectAllows_sound nd tr len
  split
  · exact BoxMask1.rectAllows_sound nd tr len
  split
  · exact BoxMask2.rectAllows_sound nd tr len
  rfl
def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ ls pz ws => rectAllows cell target m60 (k2+3) ws && stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws)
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
  change Bool.not (rectAllows cell target m60 (k+3) s.ws && stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) = true
  cases rectAllows cell target m60 (k+3) s.ws <;> first | rfl | skip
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
        change (rectAllows M target (2 ^ pairs.length - 1) (k+3) ws && stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws) = true
        refine Bool.and_eq_true_iff.mpr ⟨rectAllows_sound hnd (livePor_to_trace hpor) hle, ?_⟩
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
def TARGET_FULL : ℕ := 11825324827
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
lemma hGOAL_eq : enc (allCells.map (fun p => (11825324827 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
theorem refute_core {k : Nat} (main_refute : SubRefute 68719476735 k) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ k)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (11825324827 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
end PEqualNP.Outside.L_meta_134515_aux.Lanes
namespace PEqualNP.Outside.L_meta_134515_aux.Lanes

def rootCover (pool : List W) : Nat := ncuts true pool ||| ncuts false pool

theorem rootCover_of_ok {m g b k : Nat} {ys pool : List W}
    (sub : ∀ w ∈ ys, w ∈ pool) (ok : okRoot m g b k ys = true) :
    m &&& rootCover pool = m := by
  have cut : ncuts (!Nat.beq ys.length (k+1)) ys = m := by
    unfold okRoot at ok
    simp only [Bool.and_eq_true, Nat.beq_eq] at ok
    exact ok.1.2
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, rootCover, Nat.testBit_or]
  cases hi : m.testBit i with
  | false => rfl
  | true =>
    simp only [Bool.true_and, Bool.or_eq_true]
    have hit : (ncuts (!Nat.beq ys.length (k+1)) ys).testBit i = true := by rw [cut,hi]
    rw [testBit_ncuts] at hit
    obtain ⟨w,hw,hbit⟩ := List.any_eq_true.mp hit
    cases h : (!Nat.beq ys.length (k+1)) with
    | true =>
      left
      rw [testBit_ncuts]
      exact List.any_eq_true.mpr ⟨w,sub w hw,by simpa only [h] using hbit⟩
    | false =>
      right
      rw [testBit_ncuts]
      exact List.any_eq_true.mpr ⟨w,sub w hw,by simpa only [h] using hbit⟩

def scanRoots (m g b k : Nat) : List W → List W → List (List W)
  | [], picked => if okRoot m g b k picked then [picked] else []
  | x::xs, picked =>
    if (m &&& rootCover ((x::xs) ++ picked)) == m then
      scanRoots m g b k xs picked ++ scanRoots m g b k xs (x::picked)
    else []

theorem scanRoots_mem (m g b k : Nat) (todo picked pre : List W)
    (hp : pre ∈ todo.reverse.sublists) (ok : okRoot m g b k (pre ++ picked) = true) :
    pre ++ picked ∈ scanRoots m g b k todo picked := by
  induction todo generalizing pre picked with
  | nil =>
    have hn : pre = [] := by simpa using hp
    subst pre
    simp only [List.nil_append] at ok ⊢
    simp [scanRoots,ok]
  | cons x xs ih =>
    have sub : ∀ w ∈ pre ++ picked, w ∈ (x::xs) ++ picked := by
      intro w hw
      rcases List.mem_append.mp hw with h | h
      · exact List.mem_append_left _ (List.mem_reverse.mp ((List.mem_sublists.mp hp).subset h))
      · exact List.mem_append_right _ h
    have bound := rootCover_of_ok sub ok
    simp only [scanRoots,bound,beq_self_eq_true,if_true,List.mem_append]
    rw [List.reverse_cons,List.sublists_concat,List.mem_append] at hp
    rcases hp with prev | take
    · exact Or.inl (ih picked pre prev ok)
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp take
      apply Or.inr
      simpa only [List.append_assoc,List.singleton_append] using
        ih (x::picked) z hz (by simpa only [List.append_assoc,List.singleton_append] using ok)

theorem fastRoots_complete {m g b k : Nat} {ws l : List W} (sub : l ∈ ws.sublists)
    (ok : okRoot m g b k l = true) : l ∈ scanRoots m g b k ws.reverse [] := by
  simpa using scanRoots_mem m g b k ws.reverse [] l (by simpa using sub) (by simpa using ok)

end PEqualNP.Outside.L_meta_134515_aux.Lanes

namespace PEqualNP.Outside.L_meta_134515_aux.Banked
open PEqualNP.Outside.L_meta_134515_aux.Lanes
def stock (bank : List Nat) (M : ℕ) : Finset ℕ :=
  (bank.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def Excluded (bank : List Nat) (M k : ℕ) : Prop :=
  ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (stock bank M)
def under (M : Nat) (banks : List (List Nat)) (ws : List W) : Bool :=
  banks.any (fun b => ws.all (fun w => decide (w.tt ∈ stock b M)))
theorem weaker {a b : List Nat} {M i k : Nat} (sub : stock a M ⊆ stock b M)
    (le : i ≤ k) (ex : Excluded b M k) : Excluded a M i :=
  fun h => ex (build_mono (build_subset h sub) le)
def checkNodeB (bank : List Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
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
  bank.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (bank.map (fun x => Nat.land x M)).contains w.tt)
theorem prove {bank : List Nat} {banks : List (List Nat)} {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNodeB bank M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, Excluded bank p.1 (p.2 - 1))
    (hBanks : ∀ b ∈ banks, Excluded b M K)
    (hRoots : ((scanRoots m60 guard binit K inpw.reverse []).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => under M banks s.ws || !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    Excluded bank M K := by
  unfold checkNodeB at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) ((stock bank) p.1) := by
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
      simp only [stock, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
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
  have hbi := packedBInit_props K lanes (by omega) (fun v hv => ⟨(hL_bnd v hv).1, by have := (hL_bnd v hv).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (stock bank) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, (stock bank) (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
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
  have hl_root : l ∈ scanRoots m60 guard binit K inpw.reverse [] := fastRoots_complete hl_sub hok
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change (under M banks l || !noptF M target ngoal m60 guard K 0 (binit - sumC l) l) = true at h2
  simp only [Bool.or_eq_true] at h2
  cases h2 with
  | inr hx => rw [h1] at hx; exact Bool.noConfusion hx
  | inl hx =>
    obtain ⟨b, hbmem, hsup⟩ := List.any_eq_true.mp hx
    apply hBanks b hbmem
    rw [← ht_eq]
    apply build_subset (build_mono (liveTrace_to_build htr') hzs_le)
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    exact of_decide_eq_true (List.all_eq_true.mp hsup v hv)
end PEqualNP.Outside.L_meta_134515_aux.Banked
namespace PEqualNP.Outside.L_meta_134515_aux.Compact
open PEqualNP.Outside.L_meta_134515_aux.Lanes
open PEqualNP.Outside.L_meta_134515_aux.Banked
def bank (bits : Nat) : List Nat :=
  (List.range 12).filterMap (fun i => if bits.testBit i then some (INP_ALL.getD i 0) else none)
def repeatBlock (scale word : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => word + scale * repeatBlock scale word k

def rowBlocks (w scale : Nat) : List Nat → Nat
  | [] => 0
  | i::rest => (if w.testBit i then scale-1 else 0) + scale * rowBlocks w scale rest

theorem encAppend (a b : List Bool) : enc (a++b) = enc a + 2^a.length * enc b := by
  induction a with
  | nil => simp [enc]
  | cons x a ih => simp only [List.cons_append,enc,List.length_cons,pow_succ,ih]; ring

theorem encConst (q : List Nat) (b : Bool) :
    enc (q.map (fun _ => b)) = if b then 2^q.length - 1 else 0 := by
  induction q with
  | nil => cases b <;> rfl
  | cons a q ih =>
    simp only [List.map_cons,enc,List.length_cons,pow_succ,ih]
    have p : 0 < 2^q.length := by positivity
    cases b <;> simp <;> omega

def boardPairs (ps qs : List Nat) : List (Nat × Nat) := ps.flatMap (fun i => qs.map (fun j => (i,j)))

theorem boardPacked (ps qs : List Nat) (w : Nat) :
    loOf (boardPairs ps qs) w = rowBlocks w (2^qs.length) ps ∧
    hiOf (boardPairs ps qs) w = repeatBlock (2^qs.length) (enc (qs.map w.testBit)) ps.length ∧
    (boardPairs ps qs).length = ps.length * qs.length := by
  induction ps with
  | nil => simp [boardPairs,loOf,hiOf,enc,rowBlocks,repeatBlock]
  | cons i ps ih =>
    have eq : boardPairs (i::ps) qs = qs.map (fun j => (i,j)) ++ boardPairs ps qs := rfl
    obtain ⟨lo,hi,len⟩ := ih
    refine ⟨?_,?_,?_⟩
    · change enc ((boardPairs (i::ps) qs).map _) = _
      rw [eq,List.map_append,encAppend,List.map_map]
      change enc (qs.map (fun _ => w.testBit i)) + 2^(qs.map (fun _ => w.testBit i)).length * loOf (boardPairs ps qs) w = _
      rw [lo,encConst,List.length_map]; rfl
    · change enc ((boardPairs (i::ps) qs).map _) = _
      rw [eq,List.map_append,encAppend,List.map_map]
      change enc (qs.map w.testBit) + 2^(qs.map w.testBit).length * hiOf (boardPairs ps qs) w = _
      rw [hi,List.length_map]; rfl
    · rw [eq,List.length_append,List.length_map,len,List.length_cons,Nat.succ_mul,Nat.add_comm]

def boardPos (M : Nat) := (List.range NM).filter (fun i => M.testBit i && (TARGET_FULL &&& M).testBit i)
def boardNeg (M : Nat) := (List.range NM).filter (fun i => M.testBit i && !(TARGET_FULL &&& M).testBit i)

def packedInput (ps qs : List Nat) (cuts : List (Nat × Nat)) (w : Nat) : W :=
  let scale := 2^qs.length
  let lo := rowBlocks w scale ps
  let hi := repeatBlock scale (enc (qs.map w.testBit)) ps.length
  let s1 := Nat.xor lo hi
  let a := packFlatA w cuts
  let b := packFlatB w cuts
  ⟨w,lo,hi,Nat.land lo s1,s1,a,b,Nat.lor a b⟩

theorem packedInput_eq (M : Nat) (cuts : List (Nat × Nat)) (w : Nat) :
    packedInput (boardPos M) (boardNeg M) cuts w =
    mkW (mkPairs M (TARGET_FULL &&& M) (List.range NM)) cuts w := by
  change _ = mkW (boardPairs (boardPos M) (boardNeg M)) cuts w
  have h := boardPacked (boardPos M) (boardNeg M) w
  simp only [mkW,packedInput,h.1,h.2.1]

theorem numBoardPairs (M : Nat) :
    (mkPairs M (TARGET_FULL &&& M) (List.range NM)).length = (boardPos M).length * (boardNeg M).length :=
  (boardPacked (boardPos M) (boardNeg M) 0).2.2

def inputs (b M : Nat) (cuts : List (Nat × Nat)) : List W :=
  let projected := ((bank b).map (fun w => w &&& M)).filter (fun w => !Nat.beq w 0 && !Nat.beq w M)
  (dedupNat projected []).map (packedInput (boardPos M) (boardNeg M) cuts)
def pairsMask (M : Nat) : Nat := 2^((boardPos M).length * (boardNeg M).length)-1
def initialStates (k mask guard init : Nat) (ws : List W) : List St :=
  (scanRoots mask guard init k ws.reverse []).map (fun l => ⟨0, init-sumC l, l⟩)
def good (M k mask guard : Nat) (others : List (List Nat)) (s : St) : Bool :=
  under M others s.ws || !noptF M (TARGET_FULL &&& M) (M ^^^ (TARGET_FULL &&& M)) mask guard k s.ls s.pz s.ws
def structuralCheck (M k : Nat) (cuts : List (Nat × Nat)) : Bool :=
  Nat.beq (Nat.land M CELL_FULL) M && !Nat.beq (TARGET_FULL &&& M) 0 &&
  !Nat.beq (TARGET_FULL &&& M) M && Nat.ble k 13 &&
  cuts.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (18 + k))

theorem dedupNat_mem (xs acc : List Nat) (x : Nat) :
    x ∈ dedupNat xs acc ↔ x ∈ xs ∨ x ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [dedupNat]
  | cons y ys ih =>
    simp only [dedupNat]
    split
    · rename_i hh
      have mem : y ∈ acc := List.contains_iff_mem.mp hh
      rw [ih]; simp only [List.mem_cons]
      constructor
      · tauto
      · rintro ((rfl | hy) | hx)
        · exact Or.inr mem
        · exact Or.inl hy
        · exact Or.inr hx
    · rw [ih]; simp only [List.mem_cons]; tauto

theorem dedupNat_nd (xs acc : List Nat) (nd : acc.Nodup) : (dedupNat xs acc).Nodup := by
  induction xs generalizing acc with
  | nil => simpa [dedupNat] using nd
  | cons y ys ih =>
    simp only [dedupNat]
    split
    · exact ih _ nd
    · rename_i hh
      exact ih _ (List.nodup_cons.mpr ⟨fun hm => hh (List.contains_iff_mem.mpr hm), nd⟩)

theorem byConstruction (b M k : Nat) (cuts : List (Nat × Nat)) (h : structuralCheck M k cuts = true) :
    checkNodeB (bank b) M (TARGET_FULL &&& M) (M ^^^ (TARGET_FULL &&& M))
      (pairsMask M) (packedGuard cuts.length) (packedBInit k cuts) k cuts (inputs b M cuts) = true := by
  let proj := ((bank b).map (fun w => w &&& M)).filter (fun w => !Nat.beq w 0 && !Nat.beq w M)
  let ds := dedupNat proj []
  let pairs := mkPairs M (TARGET_FULL &&& M) (List.range NM)
  have negBEq (a b : Nat) : a.beq b = false ↔ a ≠ b := by
    cases e : a.beq b with
    | false => simp only [true_iff]; rintro rfl; simp at e
    | true => simp [Nat.beq_eq.mp e]
  have raw (w : Nat) : w ∈ ds ↔ w ∈ (bank b).map (fun v => v &&& M) ∧ w ≠ 0 ∧ w ≠ M := by
    simp [ds,proj,dedupNat_mem,List.mem_filter,Nat.beq_eq,negBEq]
  have ws : inputs b M cuts = ds.map (mkW pairs cuts) := by
    change ds.map (packedInput (boardPos M) (boardNeg M) cuts) = ds.map (mkW pairs cuts)
    apply List.map_congr_left
    intro w _
    exact packedInput_eq M cuts w
  have vals : (inputs b M cuts).map W.tt = ds := by
    rw [ws,List.map_map]; exact List.map_id ds
  have nd : ds.Nodup := dedupNat_nd proj [] (by simp)
  have checked : (inputs b M cuts).all (checkW M pairs cuts) = true := by
    apply List.all_eq_true.mpr
    intro v hv
    rw [ws] at hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    obtain ⟨inbank,r0,r1⟩ := (raw w).mp hw
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp inbank
    simp [checkW,mkW,land_eq,lor_eq,xor_eq,Nat.and_assoc,r0,r1,Nat.beq_eq,negBEq]
  have forward : (bank b).all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || ((inputs b M cuts).map W.tt).contains y) = true := by
    apply List.all_eq_true.mpr
    intro w hw
    rw [vals]
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem,land_eq]
    by_cases z : w &&& M = 0
    · exact Or.inl (Or.inl z)
    by_cases u : w &&& M = M
    · exact Or.inl (Or.inr u)
    exact Or.inr ((raw _).mpr ⟨List.mem_map.mpr ⟨w,hw,rfl⟩,z,u⟩)
  have back : (inputs b M cuts).all (fun w => ((bank b).map (fun x => Nat.land x M)).contains w.tt) = true := by
    apply List.all_eq_true.mpr
    intro w hw
    have mem : w.tt ∈ (inputs b M cuts).map W.tt := List.mem_map.mpr ⟨w,hw,rfl⟩
    rw [vals] at mem
    exact List.contains_iff_mem.mpr ((raw _).mp mem).1
  unfold structuralCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hm,h0⟩,h1⟩,hk⟩,hc⟩ := h
  unfold checkNodeB
  dsimp only
  rw [forward,back,show (inputs b M cuts).all (checkW M (mkPairs M (TARGET_FULL &&& M) (List.range NM)) cuts) = true from checked,vals]
  simp only [land_eq] at hc
  have masked : (M &&& CELL_FULL).beq M = true := hm
  simp only [hm,masked,h0,h1,hk,hc,nd,decide_true,pairsMask,numBoardPairs,land_eq,xor_eq,Nat.beq_refl,Bool.and_self]

def audit (b M k : Nat) (cuts : List (Nat × Nat)) (others : List Nat) : Bool :=
  let ws := inputs b M cuts
  let lo := TARGET_FULL &&& M
  let mask := pairsMask M
  let guard := packedGuard cuts.length
  let init := packedBInit k cuts
  structuralCheck M k cuts &&
    (initialStates k mask guard init ws).all (good M k mask guard (others.map bank))
def No (b M k : Nat) : Prop := Excluded (bank b) M k
theorem fromAudit {b M k : Nat} {cuts : List (Nat × Nat)} {others : List Nat}
    (passed : audit b M k cuts others = true)
    (hc : ∀ item ∈ cuts, No b item.1 (item.2-1))
    (hb : ∀ e ∈ others, No e M k) : No b M k := by
  unfold audit at passed
  simp only [Bool.and_eq_true] at passed
  apply Banked.prove (byConstruction b M k cuts passed.1) hc (banks := others.map bank)
  · intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact hb e he
  · exact passed.2
theorem weaken {b a M i j : Nat} (sub : stock (bank a) M ⊆ stock (bank b) M)
    (le : i ≤ j) (h : No b M j) : No a M i := Banked.weaker sub le h
end PEqualNP.Outside.L_meta_134515_aux.Compact
namespace PEqualNP.Outside.L_meta_134515_aux.Lanes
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
end PEqualNP.Outside.L_meta_134515_aux.Lanes
namespace PEqualNP.Outside.L_meta_134515_aux.Compact
open PEqualNP.Outside.L_meta_134515_aux.Lanes PEqualNP.Outside.L_meta_134515_aux.Banked
theorem transported {s t src dst k j : Nat} (swaps : List (Nat × Nat))
    (hm : permGateWord swaps src = dst)
    (hg : permGateWord swaps (TARGET_FULL &&& src) = TARGET_FULL &&& dst)
    (hsub : (stock (bank s) src).image (permGateWord swaps) ⊆ stock (bank t) dst)
    (hle : k ≤ j) (h : No t dst j) : No s src k := by
  intro run
  have old := permGateWord_build swaps src (TARGET_FULL &&& src) k _ run
  rw [hm,hg] at old
  exact h (build_mono (build_subset old hsub) hle)
theorem finish {k : Nat} (hc : No 4095 68719476735 k) : Lanes.SubRefute 68719476735 k := by
  have hb : bank 4095 = INP_ALL := by decide +kernel
  unfold No Excluded at hc
  rw [hb] at hc
  exact hc
end PEqualNP.Outside.L_meta_134515_aux.Compact
namespace PEqualNP.Outside.L_meta_134515_aux.Compact
open PEqualNP.Outside.L_meta_134515_aux.Lanes PEqualNP.Outside.L_meta_134515_aux.Banked
def starting (b M k : Nat) (cs : List (Nat × Nat)) (bs : List Nat) : List St :=
  (initialStates k (pairsMask M) (packedGuard cs.length) (packedBInit k cs) (inputs b M cs)).filter
    (fun s => !under M (bs.map bank) s.ws)
def baseCheck (_b M k : Nat) (cs : List (Nat × Nat)) : Bool := structuralCheck M k cs
def testF (M guard k : Nat) (s : St) : Bool :=
  !noptF M (TARGET_FULL &&& M) (M ^^^ (TARGET_FULL &&& M)) (pairsMask M) guard k s.ls s.pz s.ws
theorem assembleAudit {b M k : Nat} {cs : List (Nat × Nat)} {bs : List Nat}
    (ck : baseCheck b M k cs = true)
    (h : (starting b M k cs bs).all (testF M (packedGuard cs.length) k) = true) :
    audit b M k cs bs = true := by
  apply Bool.and_eq_true_iff.mpr ⟨ck, ?_⟩
  apply List.all_eq_true.mpr
  intro s hs
  unfold good
  cases u : under M (bs.map bank) s.ws
  · exact (List.all_eq_true.mp h) s (List.mem_filter.mpr ⟨hs,by simp [u]⟩)
  · rfl
theorem across {M guard k : Nat} (ss : List St)
    (ng : ss.all (fun s => !isGoalW (TARGET_FULL &&& M) s.ws) = true)
    (ok : (ss.flatMap (kidsL M (pairsMask M) guard (k+2))).all (testF M guard (k+2)) = true) :
    ss.all (testF M guard (k+3)) = true :=
  expand_refute M _ _ _ _ k ss ng ok
theorem catAll {α : Type} (ss : List α) (f : α → Bool) (j width : Nat)
    (h : ((ss.drop j).take width).all f = true)
    (t : (ss.drop (j + width)).all f = true) : (ss.drop j).all f = true :=
  all_next ss f j width h t
end PEqualNP.Outside.L_meta_134515_aux.Compact
namespace PEqualNP.Outside.L_meta_134515_aux.Construction
def upperCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [6, 9]⟩,
      ⟨.or, [5, 0]⟩,
      ⟨.and, [10, 0]⟩,
      ⟨.or, [12, 1]⟩,
      ⟨.or, [3, 7]⟩,
      ⟨.or, [14, 15]⟩,
      ⟨.or, [16, 17]⟩,
      ⟨.or, [17, 4]⟩,
      ⟨.not, [19]⟩,
      ⟨.or, [8, 13]⟩,
      ⟨.or, [20, 21]⟩,
      ⟨.and, [9, 1]⟩,
      ⟨.and, [22, 18]⟩,
      ⟨.or, [23, 24]⟩], 25⟩
theorem upperFan : PEqualNP.MetaComplexity.FanInTwo upperCircuit := by
  intro g hg
  simp only [upperCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩
theorem upperBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 upperCircuit := by
  decide +kernel
theorem upperSize : upperCircuit.size ≤ 14 := by
  decide +kernel
theorem upperRep : PEqualNP.Represents.Represents
    (fun (i j : Fin 6) => Nat.testBit 11825324827 (6 * i.val + j.val)) upperCircuit := by
  decide +kernel
theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    C.size ≤ 14 ∧
    PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11825324827 (6 * i.val + j.val)) C :=
  ⟨upperCircuit, upperFan, upperBack, upperSize, upperRep⟩
end PEqualNP.Outside.L_meta_134515_aux.Construction
namespace PEqualNP.Outside.L_meta_134515_aux.Certificate
open PEqualNP.Outside.L_meta_134515_aux.Lanes PEqualNP.Outside.L_meta_134515_aux.Banked PEqualNP.Outside.L_meta_134515_aux.Compact
def wire (t l h a b : Nat) : W := ⟨t,l,h,l &&& (l ^^^ h),l ^^^ h,a,b,a ||| b⟩
def andW (u v : W) : W := wire (u.tt &&& v.tt) (u.lo &&& v.lo) (u.hi &&& v.hi) (u.a ||| v.a) (u.b &&& v.b)
def orW (u v : W) : W := wire (u.tt ||| v.tt) (u.lo ||| v.lo) (u.hi ||| v.hi) (u.a &&& v.a) (u.b ||| v.b)
def notW (m mask : Nat) (u : W) : W := wire (m ^^^ u.tt) (mask ^^^ u.lo) (mask ^^^ u.hi) u.b u.a
abbrev win (ss : List St) (f : St → Bool) (j w : Nat) := ((ss.drop j).take w).all f = true
theorem joinWin {ss : List St} {f : St → Bool} {j : Nat} (w : Nat) (h : win ss f j w) (t : (ss.drop (j+w)).all f = true) : (ss.drop j).all f = true := catAll ss f j w h t
theorem joinRange {ss : List St} {f : St → Bool} {i : Nat} (a b : Nat)
    (l : win ss f i a) (r : win ss f (i+a) b) : win ss f i (a+b) := by
  unfold win at *
  rw [List.take_add,List.all_append,List.drop_drop,l,r]
  rfl
theorem fiveRanges {ss : List St} {f : St → Bool} {i : Nat} (q r : Nat)
    (a : win ss f i q := by decide +kernel)
    (b : win ss f (i+q) q := by decide +kernel)
    (c : win ss f (i+q+q) q := by decide +kernel)
    (d : win ss f (i+q+q+q) q := by decide +kernel)
    (e : win ss f (i+q+q+q+q) r := by decide +kernel) :
    win ss f i (q+(q+(q+(q+r)))) :=
  joinRange q _ a (joinRange q _ b (joinRange q _ c (joinRange q r d e)))
theorem prependWin {ss : List St} {f : St → Bool} {i : Nat} (w : Nat)
    (t : (ss.drop (i+w)).all f = true) (h : win ss f i w := by decide +kernel) :
    (ss.drop i).all f = true := joinWin w h t
def CutEvidence (b : Nat) (cs : List (Nat × Nat)) : Prop := ∀ x ∈ cs, No b x.1 (x.2 - 1)
def StockEvidence (m k : Nat) (bs : List Nat) : Prop := ∀ b ∈ bs, No b m k
theorem startCuts {b : Nat} : CutEvidence b [] := nilH
theorem startStocks {m k : Nat} : StockEvidence m k [] := nilH
theorem addCut {b m k : Nat} {t : List (Nat × Nat)}
    (h : No b m k) (rest : CutEvidence b t) : CutEvidence b ((m,k+1)::t) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | ht
  · exact h
  · exact rest _ ht
theorem addStock {b m k : Nat} {t : List Nat}
    (h : No b m k) (rest : StockEvidence m k t) : StockEvidence m k (b::t) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | ht
  · exact h
  · exact rest _ ht
theorem testCuts {b m k : Nat} {cs : List (Nat × Nat)} {bs : List Nat}
    (cuts : CutEvidence b cs) (stocks : StockEvidence m k bs)
    (cert : audit b m k cs bs = true := by decide +kernel) : No b m k :=
  fromAudit cert cuts stocks
theorem plain {b M k : Nat} (h : audit b M k [] [] = true) : No b M k := fromAudit h nilH nilH
theorem fromProjection {b src h k : Nat}
    (sub : h &&& src = h) (zero : TARGET_FULL &&& h ≠ 0) (full : TARGET_FULL &&& h ≠ h)
    (excluded : No b h k) : No b src k := by
  intro run
  obtain ⟨zs,budget,s,hs,trace⟩ := compress_trace run
  have tgt : (TARGET_FULL &&& src) &&& h = TARGET_FULL &&& h := by
    rw [Nat.and_assoc, Nat.and_comm src h, sub]
  have avail : ∀ w ∈ s, inAvailM h (stock (bank b) h) (w &&& h) := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp (hs hw)).1)
    rw [Nat.and_assoc, Nat.and_comm src h, sub]
    by_cases hz : v &&& h = 0
    · exact Or.inl hz
    by_cases hh : v &&& h = h
    · exact Or.inr (Or.inl hh)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩),hz,hh⟩))
  obtain ⟨n,hn,c⟩ := liveTrace_proj_submat sub (tgt ▸ zero) (tgt ▸ full) zs s _ trace avail
  rw [tgt] at c
  exact excluded (build_mono c (by omega))

theorem reuseStock {a b M i j : Nat} (prior : No b M j)
    (sub : stock (bank a) M ⊆ stock (bank b) M := by decide +kernel) (le : i ≤ j := by decide) :
    No a M i := weaken sub le prior
theorem reusePerm {s t src dst k j : Nat} (sw : List (Nat × Nat)) (prior : No t dst j)
    (hm : permGateWord sw src = dst := by decide +kernel)
    (hg : permGateWord sw (TARGET_FULL &&& src) = TARGET_FULL &&& dst := by decide +kernel)
    (hs : (stock (bank s) src).image (permGateWord sw) ⊆ stock (bank t) dst := by decide +kernel)
    (le : k ≤ j := by decide) : No s src k := transported sw hm hg hs le prior
theorem submatrixOf {b t M h k j : Nat} (prev : No t h j)
    (sub : h &&& M = h := by decide +kernel) (nz : TARGET_FULL &&& h ≠ 0 := by decide +kernel)
    (nf : TARGET_FULL &&& h ≠ h := by decide +kernel) (le : k ≤ j := by decide)
    (cover : stock (bank b) h ⊆ stock (bank t) h := by decide +kernel) : No b M k :=
  fromProjection sub nz nf (weaken cover le prev)

theorem embeddedIn {b t M dst k j : Nat} (h : Nat) (sw : List (Nat × Nat)) (prev : No t dst j)
    (sub : h &&& M = h := by decide +kernel) (nz : TARGET_FULL &&& h ≠ 0 := by decide +kernel)
    (nf : TARGET_FULL &&& h ≠ h := by decide +kernel)
    (hm : permGateWord sw h = dst := by decide +kernel)
    (hg : permGateWord sw (TARGET_FULL &&& h) = TARGET_FULL &&& dst := by decide +kernel)
    (cover : (stock (bank b) h).image (permGateWord sw) ⊆ stock (bank t) dst := by decide +kernel)
    (le : k ≤ j := by decide) : No b M k := fromProjection sub nz nf (transported sw hm hg cover le prev)
def invariantBound (m g k : Nat) (stock : Finset Nat) : Prop := (∃ P : Nat → Finset Nat → Prop,
  (∀ s, g ∈ s → P 0 s) ∧
  (∀ j s, P j s → P (j+1) s) ∧
  (∀ j s a v z, a ∈ s → v ∈ s → a ≠ v → z ≠ 0 → z ≠ m →
    (z = a &&& v ∨ z = a ||| v) → P j (insert z s) → P (j+1) s) ∧
  (∀ j s a, a ∈ s → m ^^^ a ≠ 0 → m ^^^ a ≠ m →
    P j (insert (m ^^^ a) s) → P (j+1) s) ∧ ¬P k stock)
theorem invariant_iff (m g k : Nat) (bank : Finset Nat) :
    invariantBound m g k bank ↔ ¬build (bopM m) (uopM m) g k bank := by
  constructor
  · rintro ⟨P,p0,step,bin,neg,denied⟩ run
    apply denied
    have sound (j : Nat) (s : Finset Nat) : build (bopM m) (uopM m) g j s → P j s := by
      induction j generalizing s with
      | zero => exact p0 s
      | succ j ih =>
        rintro (h | ⟨a,ha,v,hv,ne,z,hz,hr⟩ | ⟨a,ha,z,hz,hr⟩)
        · exact step j s (ih s h)
        · simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
          exact bin j s a v z ha hv ne hz.2.1 hz.2.2 hz.1 (ih _ hr)
        · simp only [uopM,Finset.mem_filter,Finset.mem_singleton] at hz
          rcases hz with ⟨rfl,h0,hM⟩
          exact neg j s a ha h0 hM (ih _ hr)
    exact sound k bank run
  · intro denied
    refine ⟨build (bopM m) (uopM m) g, (fun s h => h), (fun j s h => Or.inl h), ?_, ?_, denied⟩
    · intro j s a v z ha hv ne h0 hM op run
      exact Or.inr (Or.inl ⟨a,ha,v,hv,ne,z,by simpa only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] using And.intro op (And.intro h0 hM),run⟩)
    · intro j s a ha h0 hM run
      exact Or.inr (Or.inr ⟨a,ha,m ^^^ a,by simp [uopM,h0,hM],run⟩)
theorem link518 : (∃ P : Nat → Finset Nat → Prop,
  (∀ s, 3227001107 ∈ s → P 0 s) ∧
  (∀ j s, P j s → P (j+1) s) ∧
  (∀ j s a v z, a ∈ s → v ∈ s → a ≠ v → z ≠ 0 → z ≠ 25088062935 →
    (z = a &&& v ∨ z = a ||| v) → P j (insert z s) → P (j+1) s) ∧
  (∀ j s a, a ∈ s → 25088062935 ^^^ a ≠ 0 → 25088062935 ^^^ a ≠ 25088062935 →
    P j (insert (25088062935 ^^^ a) s) → P (j+1) s) ∧ ¬P 11 ([23,1472,94208,6029312,1090785345,2181570690,4363141380,17452565520,24696061952] : List Nat).toFinset) ↔ No 2031 25088062935 11 := by
  change invariantBound 25088062935 3227001107 11 (([23,1472,94208,6029312,1090785345,2181570690,4363141380,17452565520,24696061952] : List Nat).toFinset) ↔ No 2031 25088062935 11
  have eq : (([23,1472,94208,6029312,1090785345,2181570690,4363141380,17452565520,24696061952] : List Nat).toFinset) = stock (bank 2031) 25088062935 := by decide +kernel
  rw [eq]
  exact invariant_iff 25088062935 3227001107 11 _
lemma s518 (h : No 2031 25088062935 11) : No 2031 25088062935 11 := h
lemma s0 (h : No 2031 25088062935 11) : No 4095 23628088726 6 := plain (by decide +kernel)
lemma s1 (h : No 2031 25088062935 11) : No 4095 27924104858 6 := plain (by decide +kernel)
lemma s2 (h : No 2031 25088062935 11) : No 4095 32220120960 6 := plain (by decide +kernel)
lemma s3 (h : No 2031 25088062935 11) : No 4095 32220119070 6 := plain (by decide +kernel)
lemma s4 (h : No 2031 25088062935 11) : No 4095 32212256670 6 := plain (by decide +kernel)
lemma s5 (h : No 2031 25088062935 11) : No 4095 30072112924 6 := plain (by decide +kernel)
lemma s6 (h : No 2031 25088062935 11) : No 4095 3670926 5 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s7 (h : No 2031 25088062935 11) : No 4095 32220120990 8 := testCuts (addCut (s0 h) (addCut (s1 h) (addCut (s2 h) (addCut (s3 h) (addCut (s4 h) (addCut (s5 h) (addCut (s6 h) startCuts))))))) startStocks
lemma s8 (h : No 2031 25088062935 11) : No 2031 7341852 5 := plain (by decide +kernel)
abbrev r9 := starting 2031 7989150 8 [(7341852,6)] []
abbrev f9 := testF 7989150 (packedGuard 1)
abbrev c9 := kidsL 7989150 (pairsMask 7989150) (packedGuard 1)
abbrev a9 := r9.flatMap (c9 7)
set_option maxRecDepth 100000 in
lemma z9ax0 : win a9 (f9 7) 0 54 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z9ax54 : win a9 (f9 7) 54 54 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z9ax108 : win a9 (f9 7) 108 54 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z9ax162 : win a9 (f9 7) 162 54 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z9ax216 : win a9 (f9 7) 216 54 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z9ax270 : win a9 (f9 7) 270 54 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z9ax324 : win a9 (f9 7) 324 54 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z9ax378 : win a9 (f9 7) 378 47 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u9a : (a9.drop 0).all (f9 7) = true := (catAll a9 (f9 7) 0 54 z9ax0 (catAll a9 (f9 7) 54 54 z9ax54 (catAll a9 (f9 7) 108 54 z9ax108 (catAll a9 (f9 7) 162 54 z9ax162 (catAll a9 (f9 7) 216 54 z9ax216 (catAll a9 (f9 7) 270 54 z9ax270 (catAll a9 (f9 7) 324 54 z9ax324 (catAll a9 (f9 7) 378 47 z9ax378 (by decide +kernel)))))))))
set_option maxRecDepth 100000 in
lemma checked9 : audit 2031 7989150 8 [(7341852,6)] [] = true := assembleAudit (by decide +kernel) (across r9 (by decide +kernel) u9a)
lemma s9 (h : No 2031 25088062935 11) : No 2031 7989150 8 := testCuts (addCut (s8 h) startCuts) startStocks checked9
lemma s10 (h : No 2031 25088062935 11) : No 4095 7989150 8 := reuseStock (s9 h)
lemma s11 (h : No 2031 25088062935 11) : No 4095 32220243870 9 := testCuts (addCut (s7 h) (addCut (s10 h) startCuts)) startStocks
lemma s12 (h : No 2031 25088062935 11) : No 4095 26850100800 5 := plain (by decide +kernel)
lemma s13 (h : No 2031 25088062935 11) : No 4095 13962052416 5 := plain (by decide +kernel)
lemma s14 (h : No 2031 25088062935 11) : No 4095 30072112896 5 := plain (by decide +kernel)
lemma s15 (h : No 2031 25088062935 11) : No 4095 22554084672 5 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s16 (h : No 2031 25088062935 11) : No 4095 31146116928 7 := testCuts (addCut (s12 h) (addCut (s13 h) (addCut (s14 h) (addCut (s15 h) startCuts)))) startStocks
lemma s17 (h : No 2031 25088062935 11) : No 4095 22554084693 7 := reusePerm [(10,34),(4,22),(22,9),(10,2),(9,33),(10,21),(10,6),(9,0),(4,30),(6,18),(4,8),(2,32),(0,20)] (s16 h)
set_option maxRecDepth 100000 in
lemma s18 (h : No 2031 25088062935 11) : No 4095 7518028231 6 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s19 (h : No 2031 25088062935 11) : No 4095 24702092759 8 := testCuts (addCut (s17 h) (addCut (s18 h) startCuts)) startStocks
set_option maxRecDepth 100000 in
lemma s20 (h : No 2031 25088062935 11) : No 4095 30072225820 6 := plain (by decide +kernel)
lemma s21 (h : No 2031 25088062935 11) : No 4095 32220241950 7 := testCuts (addCut (s20 h) startCuts) startStocks
lemma s22 (h : No 2031 25088062935 11) : No 4079 32220241950 7 := reuseStock (s21 h)
lemma s23 (h : No 2031 25088062935 11) : No 4095 24702185495 7 := reusePerm [(30,33),(18,21),(12,15),(0,3)] (s22 h)
lemma s24 (h : No 2031 25088062935 11) : No 4095 24696157655 7 := plain (by decide +kernel)
lemma s25 (h : No 2031 25088062935 11) : No 4095 6125015 7 := plain (by decide +kernel)
lemma s26 (h : No 2031 25088062935 11) : No 4095 7516221888 5 := plain (by decide +kernel)
lemma s27 (h : No 2031 25088062935 11) : No 4095 7518056903 7 := testCuts (addCut (s18 h) (addCut (s26 h) startCuts)) startStocks
set_option maxRecDepth 100000 in
lemma s28 (h : No 2031 25088062935 11) : No 495 22906406229 8 := plain (by decide +kernel)
lemma s29 (h : No 2031 25088062935 11) : No 491 22554170709 8 := reusePerm [(16,28),(14,26),(12,24)] (s28 h)
lemma s30 (h : No 2031 25088062935 11) : No 491 24702186967 9 := testCuts (addCut (s29 h) startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s31 (h : No 2031 25088062935 11) : No 4095 24702186967 9 := testCuts (addCut (s19 h) (addCut (s23 h) (addCut (s24 h) (addCut (s25 h) (addCut (s27 h) startCuts))))) (addStock (s30 h) startStocks)
lemma s32 (h : No 2031 25088062935 11) : No 4095 33294125023 9 := testCuts (addCut (s7 h) (addCut (s17 h) startCuts)) startStocks
set_option maxRecDepth 100000 in
lemma s33 (h : No 2031 25088062935 11) : No 4095 7722845 7 := plain (by decide +kernel)
lemma s34 (h : No 2031 25088062935 11) : No 4079 30072225820 6 := reuseStock (s20 h)
lemma s35 (h : No 2031 25088062935 11) : No 4095 3994560 6 := reusePerm [(19,13),(19,12),(13,34),(13,4),(19,22),(18,16),(16,9),(12,32),(12,2),(13,20),(12,14),(9,33),(4,3),(3,21),(2,15),(4,8),(3,7),(2,6)] (s34 h)
lemma s36 (h : No 2031 25088062935 11) : No 4095 6923904 5 := plain (by decide +kernel)
lemma s37 (h : No 2031 25088062935 11) : No 4095 8255424 7 := testCuts (addCut (s35 h) (addCut (s36 h) startCuts)) startStocks
lemma s38 (h : No 2031 25088062935 11) : No 4095 29127 5 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s39 (h : No 2031 25088062935 11) : No 4095 8255455 9 := testCuts (addCut (s10 h) (addCut (s33 h) (addCut (s25 h) (addCut (s37 h) (addCut (s38 h) startCuts))))) startStocks
lemma s40 (h : No 2031 25088062935 11) : No 4095 32212379520 6 := reusePerm [(16,34),(22,31),(13,10),(16,14),(10,2),(14,32),(13,20),(10,15),(4,3),(3,33),(2,21),(4,9),(3,8),(2,7)] (s34 h)
lemma s41 (h : No 2031 25088062935 11) : No 4095 33286125504 7 := testCuts (addCut (s40 h) (addCut (s26 h) startCuts)) startStocks
lemma s42 (h : No 2031 25088062935 11) : No 4095 7518056896 6 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s43 (h : No 2031 25088062935 11) : No 4095 33294251968 9 := testCuts (addCut (s16 h) (addCut (s37 h) (addCut (s41 h) (addCut (s36 h) (addCut (s42 h) startCuts))))) startStocks
lemma s44 (h : No 2031 25088062935 11) : No 4095 31146116957 8 := testCuts (addCut (s17 h) (addCut (s16 h) startCuts)) startStocks
set_option maxRecDepth 100000 in
lemma s45 (h : No 2031 25088062935 11) : No 4095 16110060495 7 := plain (by decide +kernel)
lemma s46 (h : No 2031 25088062935 11) : No 4095 16110121935 8 := testCuts (addCut (s45 h) startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s47 (h : No 2031 25088062935 11) : No 4095 31146233885 7 := testCuts (addCut (s20 h) startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s48 (h : No 2031 25088062935 11) : No 4095 33294250015 8 := testCuts (addCut (s47 h) startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s49 (h : No 2031 25088062935 11) : No 4095 33286125535 8 := plain (by decide +kernel)
lemma s50 (h : No 2031 25088062935 11) : No 4095 31146235741 8 := submatrixOf (s44 h)
set_option maxRecDepth 100000 in
lemma s51 (h : No 2031 25088062935 11) : No 4095 28998108891 7 := plain (by decide +kernel)
lemma s52 (h : No 2031 25088062935 11) : No 4095 32220243840 7 := plain (by decide +kernel)
lemma s53 (h : No 2031 25088062935 11) : No 4095 16110121920 7 := plain (by decide +kernel)
lemma s54 (h : No 2031 25088062935 11) : No 4095 32212379550 7 := plain (by decide +kernel)
lemma s55 (h : No 2031 25088062935 11) : No 4095 15267267470 5 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s56 (h : No 2031 25088062935 11) : No 4095 32715573150 7 := testCuts (addCut (s4 h) (addCut (s55 h) startCuts)) startStocks
lemma s57 (h : No 2031 25088062935 11) : No 4095 31138633565 7 := reusePerm [(30,31),(16,28),(15,27),(14,26),(12,25),(6,7),(0,1)] (s56 h)
lemma s58 (h : No 2031 25088062935 11) : No 3839 23622321558 6 := plain (by decide +kernel)
lemma s59 (h : No 2031 25088062935 11) : No 1187 23628088726 7 := plain (by decide +kernel)
lemma s60 (h : No 2031 25088062935 11) : No 3839 23628088726 7 := testCuts (addCut (s58 h) startCuts) (addStock (s59 h) startStocks)
lemma s61 (h : No 2031 25088062935 11) : No 1007 26850100825 7 := reusePerm [(2,1),(2,33),(1,30),(30,4),(1,8),(4,7),(4,21),(2,18),(18,10),(10,32),(8,31),(8,9),(7,6),(6,34),(4,20),(2,19),(2,3),(1,0),(0,22)] (s60 h)
lemma s62 (h : No 2031 25088062935 11) : No 1007 22554084693 7 := reuseStock (s17 h)
lemma s63 (h : No 2031 25088062935 11) : No 1007 31146116928 7 := reuseStock (s16 h)
lemma s64 (h : No 2031 25088062935 11) : No 1007 26850100800 6 := plain (by decide +kernel)
lemma s65 (h : No 2031 25088062935 11) : No 1007 30072112924 6 := plain (by decide +kernel)
lemma s66 (h : No 2031 25088062935 11) : No 1007 31146115101 6 := plain (by decide +kernel)
lemma s67 (h : No 2031 25088062935 11) : No 1007 31138514781 6 := plain (by decide +kernel)
lemma s68 (h : No 2031 25088062935 11) : No 1007 7604061 6 := plain (by decide +kernel)
lemma s69 (h : No 2031 25088062935 11) : No 1007 25776095256 4 := plain (by decide +kernel)
lemma s70 (h : No 2031 25088062935 11) : No 1007 5244180 4 := plain (by decide +kernel)
lemma s71 (h : No 2031 25088062935 11) : No 1007 30072112896 5 := plain (by decide +kernel)
lemma s72 (h : No 2031 25088062935 11) : No 1007 22554084672 5 := plain (by decide +kernel)
lemma s73 (h : No 2031 25088062935 11) : No 1007 22554083349 5 := plain (by decide +kernel)
lemma s74 (h : No 2031 25088062935 11) : No 1007 22548579669 5 := plain (by decide +kernel)
lemma s75 (h : No 2031 25088062935 11) : No 1007 6555225 5 := plain (by decide +kernel)
lemma s76 (h : No 2031 25088062935 11) : No 1007 18258067456 3 := plain (by decide +kernel)
lemma s77 (h : No 2031 25088062935 11) : No 1007 7604032 5 := plain (by decide +kernel)
lemma s78 (h : No 2031 25088062935 11) : No 1007 6292992 3 := plain (by decide +kernel)
lemma s79 (h : No 2031 25088062935 11) : No 1007 1820 4 := plain (by decide +kernel)
lemma s80 (h : No 2031 25088062935 11) : No 1007 30072111132 5 := plain (by decide +kernel)
lemma s81 (h : No 2031 25088062935 11) : No 1007 26850099225 5 := plain (by decide +kernel)
lemma s82 (h : No 2031 25088062935 11) : No 1007 7341852 5 := plain (by decide +kernel)
lemma s83 (h : No 2031 25088062935 11) : No 1007 5506389 5 := plain (by decide +kernel)
lemma s84 (h : No 2031 25088062935 11) : No 1007 18258067473 4 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s85 (h : No 2031 25088062935 11) : No 1007 31146116957 9 := testCuts (addCut (s61 h) (addCut (s62 h) (addCut (s63 h) (addCut (s64 h) (addCut (s65 h) (addCut (s66 h) (addCut (s67 h) (addCut (s68 h) (addCut (s69 h) (addCut (s70 h) (addCut (s71 h) (addCut (s72 h) (addCut (s73 h) (addCut (s74 h) (addCut (s75 h) (addCut (s76 h) (addCut (s77 h) (addCut (s78 h) (addCut (s79 h) (addCut (s80 h) (addCut (s81 h) (addCut (s82 h) (addCut (s83 h) (addCut (s84 h) startCuts)))))))))))))))))))))))) startStocks
lemma s86 (h : No 2031 25088062935 11) : No 1455 15270937472 7 := plain (by decide +kernel)
lemma s87 (h : No 2031 25088062935 11) : No 1455 15270993920 6 := plain (by decide +kernel)
lemma s88 (h : No 2031 25088062935 11) : No 1455 15267324800 6 := plain (by decide +kernel)
lemma s89 (h : No 2031 25088062935 11) : No 1455 238609280 6 := plain (by decide +kernel)
lemma s90 (h : No 2031 25088062935 11) : No 1455 10907853440 5 := plain (by decide +kernel)
lemma s91 (h : No 2031 25088062935 11) : No 1455 15036113792 6 := plain (by decide +kernel)
lemma s106 (h : No 2031 25088062935 11) : No 1455 12888047616 3 := plain (by decide +kernel)
lemma s92 (h : No 2031 25088062935 11) : No 1455 13089374208 3 := submatrixOf (s106 h)
lemma s259 (h : No 2031 25088062935 11) : No 4091 41600 3 := plain (by decide +kernel)
lemma s93 (h : No 2031 25088062935 11) : No 1455 170394240 3 := embeddedIn 2622080 [(15,21),(9,19),(9,13)] (s259 h)
lemma s108 (h : No 2031 25088062935 11) : No 1455 10737459840 4 := plain (by decide +kernel)
lemma s94 (h : No 2031 25088062935 11) : No 1455 10905232000 4 := submatrixOf (s108 h)
lemma s95 (h : No 2031 25088062935 11) : No 1455 15267267456 4 := plain (by decide +kernel)
lemma s103 (h : No 2031 25088062935 11) : No 1455 12888048384 4 := plain (by decide +kernel)
lemma s96 (h : No 2031 25088062935 11) : No 1455 13089374976 4 := submatrixOf (s103 h)
lemma s104 (h : No 2031 25088062935 11) : No 1455 10740040320 4 := plain (by decide +kernel)
lemma s97 (h : No 2031 25088062935 11) : No 1455 10907812480 4 := submatrixOf (s104 h)
lemma s105 (h : No 2031 25088062935 11) : No 1455 15036055552 4 := plain (by decide +kernel)
lemma s98 (h : No 2031 25088062935 11) : No 1455 15270936576 4 := submatrixOf (s105 h)
lemma s99 (h : No 2031 25088062935 11) : No 1455 170435200 4 := plain (by decide +kernel)
lemma s261 (h : No 2031 25088062935 11) : No 4091 1597824 4 := plain (by decide +kernel)
lemma s100 (h : No 2031 25088062935 11) : No 1455 238551936 4 := embeddedIn 3670912 [(14,21),(9,13),(8,19)] (s261 h)
lemma s101 (h : No 2031 25088062935 11) : No 1455 167813760 3 := embeddedIn 41600 [(9,13)] (s259 h)
lemma s102 (h : No 2031 25088062935 11) : No 1455 15036056448 5 := plain (by decide +kernel)
lemma s107 (h : No 2031 25088062935 11) : No 1455 15032443776 5 := plain (by decide +kernel)
lemma s109 (h : No 2031 25088062935 11) : No 1455 3728256 5 := plain (by decide +kernel)
abbrev r110 := starting 1455 15270994816 9 [(15270937472,8),(15270993920,7),(15267324800,7),(238609280,7),(10907853440,6),(15036113792,7),(13089374208,4),(170394240,4),(10905232000,5),(15267267456,5),(13089374976,5),(10907812480,5),(15270936576,5),(170435200,5),(238551936,5),(167813760,4),(15036056448,6),(12888048384,5),(10740040320,5),(15036055552,5),(12888047616,4),(15032443776,6),(10737459840,5),(3728256,6)] []
abbrev f110 := testF 15270994816 (packedGuard 24)
abbrev c110 := kidsL 15270994816 (pairsMask 15270994816) (packedGuard 24)
abbrev a110 := r110.flatMap (c110 8)
set_option maxRecDepth 100000 in
lemma z110ax0 : win a110 (f110 8) 0 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z110ax3 : win a110 (f110 8) 3 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z110ax6 : win a110 (f110 8) 6 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z110ax9 : win a110 (f110 8) 9 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z110ax12 : win a110 (f110 8) 12 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z110ax15 : win a110 (f110 8) 15 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z110ax18 : win a110 (f110 8) 18 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z110ax21 : win a110 (f110 8) 21 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z110ax24 : win a110 (f110 8) 24 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z110ax27 : win a110 (f110 8) 27 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z110ax30 : win a110 (f110 8) 30 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z110ax33 : win a110 (f110 8) 33 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u110a : (a110.drop 0).all (f110 8) = true := (catAll a110 (f110 8) 0 3 z110ax0 (catAll a110 (f110 8) 3 3 z110ax3 (catAll a110 (f110 8) 6 3 z110ax6 (catAll a110 (f110 8) 9 3 z110ax9 (catAll a110 (f110 8) 12 3 z110ax12 (catAll a110 (f110 8) 15 3 z110ax15 (catAll a110 (f110 8) 18 3 z110ax18 (catAll a110 (f110 8) 21 3 z110ax21 (catAll a110 (f110 8) 24 3 z110ax24 (catAll a110 (f110 8) 27 3 z110ax27 (catAll a110 (f110 8) 30 3 z110ax30 (catAll a110 (f110 8) 33 1 z110ax33 (by decide +kernel)))))))))))))
set_option maxRecDepth 100000 in
lemma checked110 : audit 1455 15270994816 9 [(15270937472,8),(15270993920,7),(15267324800,7),(238609280,7),(10907853440,6),(15036113792,7),(13089374208,4),(170394240,4),(10905232000,5),(15267267456,5),(13089374976,5),(10907812480,5),(15270936576,5),(170435200,5),(238551936,5),(167813760,4),(15036056448,6),(12888048384,5),(10740040320,5),(15036055552,5),(12888047616,4),(15032443776,6),(10737459840,5),(3728256,6)] [] = true := assembleAudit (by decide +kernel) (across r110 (by decide +kernel) u110a)
lemma s110 (h : No 2031 25088062935 11) : No 1455 15270994816 9 := testCuts (addCut (s86 h) (addCut (s87 h) (addCut (s88 h) (addCut (s89 h) (addCut (s90 h) (addCut (s91 h) (addCut (s92 h) (addCut (s93 h) (addCut (s94 h) (addCut (s95 h) (addCut (s96 h) (addCut (s97 h) (addCut (s98 h) (addCut (s99 h) (addCut (s100 h) (addCut (s101 h) (addCut (s102 h) (addCut (s103 h) (addCut (s104 h) (addCut (s105 h) (addCut (s106 h) (addCut (s107 h) (addCut (s108 h) (addCut (s109 h) startCuts)))))))))))))))))))))))) startStocks checked110
lemma s111 (h : No 2031 25088062935 11) : No 3567 15270994816 9 := reuseStock (s110 h)
lemma s112 (h : No 2031 25088062935 11) : No 875 30072227612 9 := reusePerm [(15,13),(15,14),(13,34),(14,22),(14,16),(15,10),(22,9),(10,7),(9,4),(16,27),(15,25),(14,26),(13,3),(10,21),(9,19),(8,20),(7,2),(4,33),(3,31),(2,32)] (s111 h)
lemma s113 (h : No 2031 25088062935 11) : No 875 31146235741 10 := testCuts (addCut (s112 h) startCuts) startStocks
lemma s114 (h : No 2031 25088062935 11) : No 1007 31146235741 10 := testCuts (addCut (s85 h) startCuts) (addStock (s113 h) startStocks)
lemma s115 (h : No 2031 25088062935 11) : No 1007 33294251999 11 := testCuts (addCut (s114 h) startCuts) startStocks
lemma s116 (h : No 2031 25088062935 11) : No 4063 13962052416 6 := plain (by decide +kernel)
lemma s117 (h : No 2031 25088062935 11) : No 4063 7518028224 6 := plain (by decide +kernel)
lemma s118 (h : No 2031 25088062935 11) : No 4063 7518027776 4 := plain (by decide +kernel)
lemma s119 (h : No 2031 25088062935 11) : No 4063 15036055552 4 := plain (by decide +kernel)
lemma s120 (h : No 2031 25088062935 11) : No 4063 15032386432 4 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s121 (h : No 2031 25088062935 11) : No 4063 16110060480 8 := testCuts (addCut (s116 h) (addCut (s117 h) (addCut (s118 h) (addCut (s119 h) (addCut (s120 h) startCuts))))) startStocks
lemma s122 (h : No 2031 25088062935 11) : No 1519 30072112924 8 := reusePerm [(18,6),(6,34),(30,22),(22,20),(18,32),(20,8),(18,10),(18,4),(10,21),(8,33),(8,9),(6,3),(6,2),(4,19),(3,31),(2,7)] (s121 h)
lemma s123 (h : No 2031 25088062935 11) : No 1323 30072227584 7 := plain (by decide +kernel)
lemma s124 (h : No 2031 25088062935 11) : No 1323 30072225820 7 := plain (by decide +kernel)
lemma s125 (h : No 2031 25088062935 11) : No 1323 30072112924 8 := reusePerm [(18,6),(6,34),(30,22),(22,20),(18,32),(20,8),(18,10),(18,4),(10,21),(8,33),(8,9),(6,3),(6,2),(4,19),(3,31),(2,7)] (s121 h)
lemma s126 (h : No 2031 25088062935 11) : No 1323 7456540 7 := plain (by decide +kernel)
lemma s127 (h : No 2031 25088062935 11) : No 1323 30064887580 6 := plain (by decide +kernel)
lemma s128 (h : No 2031 25088062935 11) : No 1323 25776195096 5 := plain (by decide +kernel)
lemma s129 (h : No 2031 25088062935 11) : No 1323 12888097548 5 := plain (by decide +kernel)
lemma s130 (h : No 2031 25088062935 11) : No 1323 25776193536 3 := embeddedIn 25776095232 [(32,34),(20,22)] (s106 h)
lemma s131 (h : No 2031 25088062935 11) : No 1323 3194892 3 := embeddedIn 3145740 [(3,33),(2,32)] (s106 h)
lemma s132 (h : No 2031 25088062935 11) : No 1323 12888097536 4 := submatrixOf (s103 h)
lemma s133 (h : No 2031 25088062935 11) : No 1323 30064887552 4 := plain (by decide +kernel)
lemma s134 (h : No 2031 25088062935 11) : No 1323 30064885788 4 := plain (by decide +kernel)
lemma s135 (h : No 2031 25088062935 11) : No 1323 6391320 4 := embeddedIn 6293016 [(9,33),(10,34),(10,21),(9,22),(3,4)] (s69 h)
lemma s136 (h : No 2031 25088062935 11) : No 1323 7456512 4 := embeddedIn 7341824 [(8,22),(14,21),(10,7),(7,13),(8,19),(7,9)] (s261 h)
lemma s137 (h : No 2031 25088062935 11) : No 1323 116508 4 := plain (by decide +kernel)
lemma s138 (h : No 2031 25088062935 11) : No 1323 25776195072 4 := plain (by decide +kernel)
lemma s139 (h : No 2031 25088062935 11) : No 1323 25776193560 4 := embeddedIn 25776095256 [(22,33),(21,34),(3,4)] (s69 h)
lemma s140 (h : No 2031 25088062935 11) : No 1323 12888096780 4 := plain (by decide +kernel)
lemma s195 (h : No 2031 25088062935 11) : No 1963 22554083328 4 := plain (by decide +kernel)
lemma s141 (h : No 2031 25088062935 11) : No 1323 30072225792 4 := embeddedIn 30072111104 [(30,33),(18,21)] (s195 h)
lemma s142 (h : No 2031 25088062935 11) : No 1323 12888096768 3 := submatrixOf (s106 h)
lemma s143 (h : No 2031 25088062935 11) : No 1323 3195660 4 := embeddedIn 3146508 [(3,33),(2,32)] (s103 h)
lemma s144 (h : No 2031 25088062935 11) : No 1323 6391296 3 := embeddedIn 6292992 [(10,21),(9,22)] (s78 h)
lemma s145 (h : No 2031 25088062935 11) : No 1323 7454748 4 := embeddedIn 7340060 [(9,10),(10,22),(9,21),(8,20),(3,4)] (s79 h)
lemma s146 (h : No 2031 25088062935 11) : No 1323 30072112896 6 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s147 (h : No 2031 25088062935 11) : No 1323 30072227612 9 := testCuts (addCut (s123 h) (addCut (s124 h) (addCut (s125 h) (addCut (s126 h) (addCut (s127 h) (addCut (s128 h) (addCut (s129 h) (addCut (s130 h) (addCut (s131 h) (addCut (s132 h) (addCut (s133 h) (addCut (s134 h) (addCut (s135 h) (addCut (s136 h) (addCut (s137 h) (addCut (s138 h) (addCut (s139 h) (addCut (s140 h) (addCut (s141 h) (addCut (s142 h) (addCut (s143 h) (addCut (s144 h) (addCut (s145 h) (addCut (s146 h) startCuts)))))))))))))))))))))))) startStocks
lemma s148 (h : No 2031 25088062935 11) : No 1519 30072227612 9 := testCuts (addCut (s122 h) startCuts) (addStock (s147 h) startStocks)
lemma s149 (h : No 2031 25088062935 11) : No 1519 33294251999 11 := testCuts (addCut (s148 h) startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s150 (h : No 2031 25088062935 11) : No 2029 22548665685 7 := plain (by decide +kernel)
lemma s151 (h : No 2031 25088062935 11) : No 2029 23622321558 6 := plain (by decide +kernel)
lemma s152 (h : No 2031 25088062935 11) : No 2029 91542 6 := plain (by decide +kernel)
lemma s153 (h : No 2031 25088062935 11) : No 2029 7516221888 6 := plain (by decide +kernel)
lemma s154 (h : No 2031 25088062935 11) : No 2029 29127 6 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s155 (h : No 2031 25088062935 11) : No 2029 24696157655 9 := testCuts (addCut (s150 h) (addCut (s151 h) (addCut (s152 h) (addCut (s153 h) (addCut (s154 h) startCuts))))) startStocks
lemma s156 (h : No 2031 25088062935 11) : No 3839 24696157655 9 := reusePerm [(12,34),(10,14),(6,32),(4,13),(2,7),(0,31)] (s155 h)
lemma s157 (h : No 2031 25088062935 11) : No 1775 24696157655 9 := reuseStock (s156 h)
lemma s158 (h : No 2031 25088062935 11) : No 3839 22554084693 7 := reuseStock (s17 h)
lemma s159 (h : No 2031 25088062935 11) : No 1775 7518028224 6 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s160 (h : No 2031 25088062935 11) : No 1775 7518028231 7 := testCuts (addCut (s159 h) startCuts) startStocks
lemma s161 (h : No 2031 25088062935 11) : No 3839 7518028231 7 := reuseStock (s160 h)
set_option maxRecDepth 100000 in
lemma s162 (h : No 2031 25088062935 11) : No 2029 15032443790 7 := plain (by decide +kernel)
lemma s163 (h : No 2031 25088062935 11) : No 3839 6030807 7 := reusePerm [(20,19),(22,33),(20,9),(19,3),(15,18),(3,10),(3,6),(10,32),(9,4),(6,14),(4,31),(3,0),(2,7),(0,13)] (s162 h)
set_option maxRecDepth 100000 in
lemma s164 (h : No 2031 25088062935 11) : No 3839 24702092736 7 := plain (by decide +kernel)
lemma s165 (h : No 2031 25088062935 11) : No 3839 22548579669 6 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s166 (h : No 2031 25088062935 11) : No 3839 24702092759 9 := testCuts (addCut (s60 h) (addCut (s158 h) (addCut (s161 h) (addCut (s163 h) (addCut (s164 h) (addCut (s165 h) startCuts)))))) startStocks
lemma s167 (h : No 2031 25088062935 11) : No 1775 24702092759 9 := reuseStock (s166 h)
lemma s168 (h : No 2031 25088062935 11) : No 1775 24702186967 10 := testCuts (addCut (s157 h) (addCut (s167 h) startCuts)) startStocks
lemma s169 (h : No 2031 25088062935 11) : No 1775 33294251999 11 := testCuts (addCut (s168 h) startCuts) startStocks
lemma s170 (h : No 2031 25088062935 11) : No 1903 15036113792 8 := reusePerm [(19,33),(15,14),(15,18),(14,6),(6,30),(9,20),(7,32),(6,13)] (s121 h)
lemma s171 (h : No 2031 25088062935 11) : No 1903 3728270 8 := reusePerm [(15,14),(14,13),(13,3),(3,33),(15,2),(15,18),(14,6),(13,30),(9,20),(2,32),(6,1),(3,19),(2,7),(1,31)] (s121 h)
lemma s172 (h : No 2031 25088062935 11) : No 1903 32220243870 10 := testCuts (addCut (s170 h) (addCut (s171 h) startCuts)) startStocks
lemma s173 (h : No 2031 25088062935 11) : No 1903 33294251999 11 := testCuts (addCut (s172 h) startCuts) startStocks
lemma s174 (h : No 2031 25088062935 11) : No 1963 22554084693 7 := reuseStock (s17 h)
set_option maxRecDepth 100000 in
lemma s175 (h : No 2031 25088062935 11) : No 1963 7604061 7 := plain (by decide +kernel)
lemma s176 (h : No 2031 25088062935 11) : No 1963 31146116928 7 := reuseStock (s16 h)
lemma s177 (h : No 2031 25088062935 11) : No 1963 22554084672 6 := plain (by decide +kernel)
lemma s178 (h : No 2031 25088062935 11) : No 1963 22554083349 6 := plain (by decide +kernel)
lemma s179 (h : No 2031 25088062935 11) : No 1963 26850100825 6 := plain (by decide +kernel)
lemma s180 (h : No 2031 25088062935 11) : No 1963 13962052429 6 := plain (by decide +kernel)
lemma s181 (h : No 2031 25088062935 11) : No 1963 31138514781 6 := plain (by decide +kernel)
lemma s182 (h : No 2031 25088062935 11) : No 1963 26850100800 5 := plain (by decide +kernel)
lemma s183 (h : No 2031 25088062935 11) : No 1963 13962052416 5 := plain (by decide +kernel)
lemma s184 (h : No 2031 25088062935 11) : No 1963 31146115101 6 := submatrixOf (s178 h)
lemma s185 (h : No 2031 25088062935 11) : No 1963 22548579669 5 := plain (by decide +kernel)
lemma s186 (h : No 2031 25088062935 11) : No 1963 5506389 5 := plain (by decide +kernel)
lemma s187 (h : No 2031 25088062935 11) : No 1963 3408717 5 := plain (by decide +kernel)
lemma s188 (h : No 2031 25088062935 11) : No 1963 18258067456 3 := plain (by decide +kernel)
lemma s189 (h : No 2031 25088062935 11) : No 1963 31138514752 5 := plain (by decide +kernel)
lemma s190 (h : No 2031 25088062935 11) : No 1963 5368709440 3 := plain (by decide +kernel)
lemma s191 (h : No 2031 25088062935 11) : No 1963 1310725 3 := plain (by decide +kernel)
lemma s192 (h : No 2031 25088062935 11) : No 1963 5370019840 3 := plain (by decide +kernel)
lemma s193 (h : No 2031 25088062935 11) : No 1963 325 3 := plain (by decide +kernel)
lemma s194 (h : No 2031 25088062935 11) : No 1963 18258067473 4 := plain (by decide +kernel)
lemma s196 (h : No 2031 25088062935 11) : No 1963 22548579648 4 := plain (by decide +kernel)
lemma s197 (h : No 2031 25088062935 11) : No 1963 13958644544 4 := plain (by decide +kernel)
lemma s198 (h : No 2031 25088062935 11) : No 1803 18258068544 4 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s199 (h : No 2031 25088062935 11) : No 1803 22554084672 7 := testCuts (addCut (s198 h) startCuts) startStocks
lemma s200 (h : No 2031 25088062935 11) : No 1803 31146116957 9 := testCuts (addCut (s199 h) startCuts) startStocks
lemma s201 (h : No 2031 25088062935 11) : No 1833 31146116957 9 := reusePerm [(18,32),(8,22),(6,34),(4,9),(2,21),(0,33)] (s85 h)
lemma s202 (h : No 2031 25088062935 11) : No 2030 7604061 8 := reusePerm [(22,10),(10,3),(22,19),(19,2),(10,7),(7,0),(4,31),(3,33),(2,32),(0,30)] (s121 h)
lemma s203 (h : No 2031 25088062935 11) : No 1834 7604061 8 := reuseStock (s202 h)
lemma s204 (h : No 2031 25088062935 11) : No 1834 31146116957 9 := testCuts (addCut (s203 h) startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s205 (h : No 2031 25088062935 11) : No 1963 31146116957 9 := testCuts (addCut (s174 h) (addCut (s175 h) (addCut (s176 h) (addCut (s177 h) (addCut (s178 h) (addCut (s179 h) (addCut (s180 h) (addCut (s181 h) (addCut (s182 h) (addCut (s183 h) (addCut (s184 h) (addCut (s185 h) (addCut (s186 h) (addCut (s187 h) (addCut (s188 h) (addCut (s189 h) (addCut (s190 h) (addCut (s191 h) (addCut (s192 h) (addCut (s193 h) (addCut (s194 h) (addCut (s195 h) (addCut (s196 h) (addCut (s197 h) startCuts)))))))))))))))))))))))) (addStock (s200 h) (addStock (s201 h) (addStock (s204 h) startStocks)))
lemma s206 (h : No 2031 25088062935 11) : No 1967 31146116957 9 := reuseStock (s205 h)
set_option maxRecDepth 100000 in
lemma s207 (h : No 2031 25088062935 11) : No 1835 22554170709 8 := plain (by decide +kernel)
lemma s208 (h : No 2031 25088062935 11) : No 1835 31146116957 9 := reuseStock (s205 h)
lemma s209 (h : No 2031 25088062935 11) : No 1835 22554169365 7 := plain (by decide +kernel)
lemma s210 (h : No 2031 25088062935 11) : No 1835 13962105677 7 := plain (by decide +kernel)
lemma s211 (h : No 2031 25088062935 11) : No 1835 31146235712 7 := submatrixOf (s16 h)
lemma s212 (h : No 2031 25088062935 11) : No 1835 31138633565 7 := plain (by decide +kernel)
lemma s213 (h : No 2031 25088062935 11) : No 1835 7722845 7 := submatrixOf (s175 h)
lemma s214 (h : No 2031 25088062935 11) : No 1835 22554170688 6 := submatrixOf (s177 h)
lemma s215 (h : No 2031 25088062935 11) : No 1835 13962105664 6 := plain (by decide +kernel)
lemma s216 (h : No 2031 25088062935 11) : No 1835 31146233885 7 := submatrixOf (s209 h)
lemma s217 (h : No 2031 25088062935 11) : No 1835 22548665685 6 := plain (by decide +kernel)
lemma s218 (h : No 2031 25088062935 11) : No 1835 5592405 6 := plain (by decide +kernel)
lemma s219 (h : No 2031 25088062935 11) : No 1835 3461965 6 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s220 (h : No 2031 25088062935 11) : No 2031 15270994816 7 := plain (by decide +kernel)
lemma s221 (h : No 2031 25088062935 11) : No 2031 238609294 7 := reusePerm [(3,33),(2,32),(1,31)] (s220 h)
lemma s222 (h : No 2031 25088062935 11) : No 2031 30541874972 7 := reusePerm [(15,14),(14,27),(27,25),(25,34),(13,9),(9,33),(15,32),(14,28),(13,22),(7,21),(9,19),(8,20),(7,10),(3,1),(1,4)] (s221 h)
lemma s223 (h : No 2031 25088062935 11) : No 1835 30072227612 7 := reusePerm [(16,28),(15,27),(14,26)] (s222 h)
lemma s224 (h : No 2031 25088062935 11) : No 1835 26850203225 6 := submatrixOf (s179 h)
lemma s225 (h : No 2031 25088062935 11) : No 1835 5370040645 5 := plain (by decide +kernel)
lemma s226 (h : No 2031 25088062935 11) : No 1835 26850203200 5 := submatrixOf (s12 h)
lemma s227 (h : No 2031 25088062935 11) : No 1835 18258137088 3 := submatrixOf (s188 h)
lemma s228 (h : No 2031 25088062935 11) : No 1835 13958697805 5 := plain (by decide +kernel)
lemma s229 (h : No 2031 25088062935 11) : No 1835 31138633536 5 := submatrixOf (s189 h)
lemma s230 (h : No 2031 25088062935 11) : No 1835 5368729920 3 := submatrixOf (s190 h)
lemma s231 (h : No 2031 25088062935 11) : No 1835 1331205 3 := submatrixOf (s191 h)
lemma s232 (h : No 2031 25088062935 11) : No 1835 5370040320 3 := submatrixOf (s192 h)
lemma s233 (h : No 2031 25088062935 11) : No 1835 20805 3 := submatrixOf (s193 h)
abbrev r234 := starting 1835 31146235741 10 [(22554170709,9),(31146116957,10),(22554169365,8),(13962105677,8),(31146235712,8),(31138633565,8),(7722845,8),(22554170688,7),(13962105664,7),(31146233885,8),(22548665685,7),(5592405,7),(3461965,7),(30072227612,8),(26850203225,7),(5370040645,6),(26850203200,6),(18258137088,4),(13958697805,6),(31138633536,6),(5368729920,4),(1331205,4),(5370040320,4),(20805,4)] []
abbrev f234 := testF 31146235741 (packedGuard 24)
abbrev c234 := kidsL 31146235741 (pairsMask 31146235741) (packedGuard 24)
abbrev a234 := r234.flatMap (c234 9)
set_option maxRecDepth 100000 in
lemma z234ax0 : win a234 (f234 9) 0 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax1 : win a234 (f234 9) 1 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax2 : win a234 (f234 9) 2 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax3 : win a234 (f234 9) 3 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax4 : win a234 (f234 9) 4 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax5 : win a234 (f234 9) 5 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax6 : win a234 (f234 9) 6 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax7 : win a234 (f234 9) 7 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax8 : win a234 (f234 9) 8 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax9 : win a234 (f234 9) 9 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax10 : win a234 (f234 9) 10 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax11 : win a234 (f234 9) 11 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax12 : win a234 (f234 9) 12 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax13 : win a234 (f234 9) 13 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax14 : win a234 (f234 9) 14 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax15 : win a234 (f234 9) 15 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax16 : win a234 (f234 9) 16 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax17 : win a234 (f234 9) 17 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax18 : win a234 (f234 9) 18 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax19 : win a234 (f234 9) 19 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax20 : win a234 (f234 9) 20 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax21 : win a234 (f234 9) 21 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax22 : win a234 (f234 9) 22 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax23 : win a234 (f234 9) 23 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax24 : win a234 (f234 9) 24 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax25 : win a234 (f234 9) 25 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax26 : win a234 (f234 9) 26 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax27 : win a234 (f234 9) 27 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax28 : win a234 (f234 9) 28 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax29 : win a234 (f234 9) 29 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax30 : win a234 (f234 9) 30 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax31 : win a234 (f234 9) 31 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax32 : win a234 (f234 9) 32 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax33 : win a234 (f234 9) 33 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax34 : win a234 (f234 9) 34 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax35 : win a234 (f234 9) 35 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z234ax36 : win a234 (f234 9) 36 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u234a : (a234.drop 0).all (f234 9) = true := (catAll a234 (f234 9) 0 1 z234ax0 (catAll a234 (f234 9) 1 1 z234ax1 (catAll a234 (f234 9) 2 1 z234ax2 (catAll a234 (f234 9) 3 1 z234ax3 (catAll a234 (f234 9) 4 1 z234ax4 (catAll a234 (f234 9) 5 1 z234ax5 (catAll a234 (f234 9) 6 1 z234ax6 (catAll a234 (f234 9) 7 1 z234ax7 (catAll a234 (f234 9) 8 1 z234ax8 (catAll a234 (f234 9) 9 1 z234ax9 (catAll a234 (f234 9) 10 1 z234ax10 (catAll a234 (f234 9) 11 1 z234ax11 (catAll a234 (f234 9) 12 1 z234ax12 (catAll a234 (f234 9) 13 1 z234ax13 (catAll a234 (f234 9) 14 1 z234ax14 (catAll a234 (f234 9) 15 1 z234ax15 (catAll a234 (f234 9) 16 1 z234ax16 (catAll a234 (f234 9) 17 1 z234ax17 (catAll a234 (f234 9) 18 1 z234ax18 (catAll a234 (f234 9) 19 1 z234ax19 (catAll a234 (f234 9) 20 1 z234ax20 (catAll a234 (f234 9) 21 1 z234ax21 (catAll a234 (f234 9) 22 1 z234ax22 (catAll a234 (f234 9) 23 1 z234ax23 (catAll a234 (f234 9) 24 1 z234ax24 (catAll a234 (f234 9) 25 1 z234ax25 (catAll a234 (f234 9) 26 1 z234ax26 (catAll a234 (f234 9) 27 1 z234ax27 (catAll a234 (f234 9) 28 1 z234ax28 (catAll a234 (f234 9) 29 1 z234ax29 (catAll a234 (f234 9) 30 1 z234ax30 (catAll a234 (f234 9) 31 1 z234ax31 (catAll a234 (f234 9) 32 1 z234ax32 (catAll a234 (f234 9) 33 1 z234ax33 (catAll a234 (f234 9) 34 1 z234ax34 (catAll a234 (f234 9) 35 1 z234ax35 (catAll a234 (f234 9) 36 1 z234ax36 (by decide +kernel))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
lemma checked234 : audit 1835 31146235741 10 [(22554170709,9),(31146116957,10),(22554169365,8),(13962105677,8),(31146235712,8),(31138633565,8),(7722845,8),(22554170688,7),(13962105664,7),(31146233885,8),(22548665685,7),(5592405,7),(3461965,7),(30072227612,8),(26850203225,7),(5370040645,6),(26850203200,6),(18258137088,4),(13958697805,6),(31138633536,6),(5368729920,4),(1331205,4),(5370040320,4),(20805,4)] [] = true := assembleAudit (by decide +kernel) (across r234 (by decide +kernel) u234a)
lemma s234 (h : No 2031 25088062935 11) : No 1835 31146235741 10 := testCuts (addCut (s207 h) (addCut (s208 h) (addCut (s209 h) (addCut (s210 h) (addCut (s211 h) (addCut (s212 h) (addCut (s213 h) (addCut (s214 h) (addCut (s215 h) (addCut (s216 h) (addCut (s217 h) (addCut (s218 h) (addCut (s219 h) (addCut (s223 h) (addCut (s224 h) (addCut (s225 h) (addCut (s226 h) (addCut (s227 h) (addCut (s228 h) (addCut (s229 h) (addCut (s230 h) (addCut (s231 h) (addCut (s232 h) (addCut (s233 h) startCuts)))))))))))))))))))))))) startStocks checked234
lemma s235 (h : No 2031 25088062935 11) : No 1967 31146235741 10 := testCuts (addCut (s206 h) startCuts) (addStock (s234 h) startStocks)
lemma s236 (h : No 2031 25088062935 11) : No 1967 33294251999 11 := testCuts (addCut (s235 h) startCuts) startStocks
lemma s237 (h : No 2031 25088062935 11) : No 1739 44034165312 6 := plain (by decide +kernel)
lemma s238 (h : No 2031 25088062935 11) : No 1739 42960158720 3 := plain (by decide +kernel)
lemma s239 (h : No 2031 25088062935 11) : No 1739 37590138880 4 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s240 (h : No 2031 25088062935 11) : No 1739 46182173376 8 := testCuts (addCut (s237 h) (addCut (s238 h) (addCut (s239 h) startCuts))) startStocks
lemma s241 (h : No 2031 25088062935 11) : No 970 28998108864 8 := reusePerm [(34,35),(22,23),(10,11)] (s240 h)
lemma s242 (h : No 2031 25088062935 11) : No 970 33294124992 9 := testCuts (addCut (s241 h) startCuts) startStocks
lemma s243 (h : No 2031 25088062935 11) : No 4063 33294124992 9 := testCuts (addCut (s121 h) startCuts) (addStock (s242 h) startStocks)
lemma s244 (h : No 2031 25088062935 11) : No 1999 33294124992 9 := reuseStock (s243 h)
lemma s245 (h : No 2031 25088062935 11) : No 1999 33294251999 11 := testCuts (addCut (s244 h) startCuts) startStocks
lemma s246 (h : No 2031 25088062935 11) : No 2023 33294124992 9 := reusePerm [(22,30),(21,32),(20,33),(19,31),(18,34),(8,9),(6,10)] (s243 h)
lemma s247 (h : No 2031 25088062935 11) : No 2023 33294251999 11 := testCuts (addCut (s246 h) startCuts) startStocks
lemma s248 (h : No 2031 25088062935 11) : No 907 3728270 7 := reusePerm [(19,3),(15,18),(6,0),(0,14),(9,20),(0,2),(6,13),(0,7),(3,22),(2,10),(0,4),(0,1)] (s175 h)
lemma s249 (h : No 2031 25088062935 11) : No 4091 3728270 7 := reuseStock (s248 h)
lemma s250 (h : No 2031 25088062935 11) : No 4091 7989120 6 := plain (by decide +kernel)
lemma s251 (h : No 2031 25088062935 11) : No 4091 124830 6 := plain (by decide +kernel)
lemma s252 (h : No 2031 25088062935 11) : No 4091 6923930 6 := plain (by decide +kernel)
lemma s253 (h : No 2031 25088062935 11) : No 4091 5858710 6 := plain (by decide +kernel)
lemma s254 (h : No 2031 25088062935 11) : No 4091 7456540 6 := plain (by decide +kernel)
lemma s255 (h : No 2031 25088062935 11) : No 4091 6923904 5 := plain (by decide +kernel)
lemma s256 (h : No 2031 25088062935 11) : No 4091 3728256 5 := plain (by decide +kernel)
lemma s257 (h : No 2031 25088062935 11) : No 4091 91542 5 := plain (by decide +kernel)
lemma s258 (h : No 2031 25088062935 11) : No 4091 58254 5 := plain (by decide +kernel)
lemma s260 (h : No 2031 25088062935 11) : No 4091 24960 3 := plain (by decide +kernel)
lemma s262 (h : No 2031 25088062935 11) : No 4091 41610 4 := plain (by decide +kernel)
lemma s263 (h : No 2031 25088062935 11) : No 4091 7987230 5 := plain (by decide +kernel)
lemma s264 (h : No 2031 25088062935 11) : No 4091 124800 4 := plain (by decide +kernel)
lemma s265 (h : No 2031 25088062935 11) : No 4091 7456512 4 := plain (by decide +kernel)
lemma s266 (h : No 2031 25088062935 11) : No 4091 7454748 4 := plain (by decide +kernel)
lemma s267 (h : No 2031 25088062935 11) : No 4091 116508 4 := plain (by decide +kernel)
lemma s268 (h : No 2031 25088062935 11) : No 4091 5858688 4 := submatrixOf (s261 h)
lemma s269 (h : No 2031 25088062935 11) : No 4091 108186 4 := submatrixOf (s262 h)
lemma s270 (h : No 2031 25088062935 11) : No 4091 91520 3 := submatrixOf (s260 h)
lemma s271 (h : No 2031 25088062935 11) : No 4091 58240 3 := submatrixOf (s259 h)
lemma s272 (h : No 2031 25088062935 11) : No 4091 108160 3 := submatrixOf (s259 h)
lemma s273 (h : No 2031 25088062935 11) : No 907 7456540 7 := plain (by decide +kernel)
lemma s274 (h : No 2031 25088062935 11) : No 907 6923930 6 := plain (by decide +kernel)
lemma s275 (h : No 2031 25088062935 11) : No 907 5858710 6 := plain (by decide +kernel)
lemma s276 (h : No 2031 25088062935 11) : No 907 7989120 6 := plain (by decide +kernel)
lemma s277 (h : No 2031 25088062935 11) : No 907 124830 6 := plain (by decide +kernel)
lemma s278 (h : No 2031 25088062935 11) : No 907 6923904 5 := plain (by decide +kernel)
lemma s279 (h : No 2031 25088062935 11) : No 907 91542 5 := plain (by decide +kernel)
lemma s280 (h : No 2031 25088062935 11) : No 907 7987230 5 := plain (by decide +kernel)
lemma s281 (h : No 2031 25088062935 11) : No 907 6391320 4 := embeddedIn 6293016 [(10,34),(9,33)] (s69 h)
lemma s282 (h : No 2031 25088062935 11) : No 907 5326100 4 := submatrixOf (s70 h)
lemma s283 (h : No 2031 25088062935 11) : No 907 7456512 4 := embeddedIn 7341824 [(2,3),(8,9),(4,22),(3,21),(2,20)] (s79 h)
lemma s284 (h : No 2031 25088062935 11) : No 907 5858688 4 := submatrixOf (s261 h)
lemma s285 (h : No 2031 25088062935 11) : No 907 7454748 4 := plain (by decide +kernel)
lemma s286 (h : No 2031 25088062935 11) : No 907 116508 4 := submatrixOf (s79 h)
lemma s287 (h : No 2031 25088062935 11) : No 907 108186 4 := submatrixOf (s262 h)
lemma s288 (h : No 2031 25088062935 11) : No 907 124800 4 := plain (by decide +kernel)
lemma s289 (h : No 2031 25088062935 11) : No 907 6391296 3 := submatrixOf (s78 h)
lemma s290 (h : No 2031 25088062935 11) : No 907 83220 3 := embeddedIn 1300 [(6,10),(0,4)] (s193 h)
lemma s291 (h : No 2031 25088062935 11) : No 907 108160 3 := submatrixOf (s259 h)
lemma s292 (h : No 2031 25088062935 11) : No 907 91520 3 := submatrixOf (s260 h)
lemma s293 (h : No 2031 25088062935 11) : No 907 3728256 5 := plain (by decide +kernel)
lemma s294 (h : No 2031 25088062935 11) : No 907 1597824 4 := plain (by decide +kernel)
lemma s295 (h : No 2031 25088062935 11) : No 907 7341852 5 := plain (by decide +kernel)
abbrev r296 := starting 907 7989150 9 [(7456540,8),(6923930,7),(5858710,7),(3728270,8),(7989120,7),(124830,7),(6923904,6),(91542,6),(7987230,6),(6391320,5),(5326100,5),(7456512,5),(5858688,5),(7454748,5),(116508,5),(108186,5),(124800,5),(6391296,4),(83220,4),(108160,4),(91520,4),(3728256,6),(1597824,5),(7341852,6)] []
abbrev f296 := testF 7989150 (packedGuard 24)
abbrev c296 := kidsL 7989150 (pairsMask 7989150) (packedGuard 24)
abbrev a296 := r296.flatMap (c296 8)
set_option maxRecDepth 100000 in
lemma z296ax0 : win a296 (f296 8) 0 4 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z296ax4 : win a296 (f296 8) 4 4 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z296ax8 : win a296 (f296 8) 8 4 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z296ax12 : win a296 (f296 8) 12 4 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z296ax16 : win a296 (f296 8) 16 4 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z296ax20 : win a296 (f296 8) 20 4 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z296ax24 : win a296 (f296 8) 24 4 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z296ax28 : win a296 (f296 8) 28 4 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z296ax32 : win a296 (f296 8) 32 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u296a : (a296.drop 0).all (f296 8) = true := (catAll a296 (f296 8) 0 4 z296ax0 (catAll a296 (f296 8) 4 4 z296ax4 (catAll a296 (f296 8) 8 4 z296ax8 (catAll a296 (f296 8) 12 4 z296ax12 (catAll a296 (f296 8) 16 4 z296ax16 (catAll a296 (f296 8) 20 4 z296ax20 (catAll a296 (f296 8) 24 4 z296ax24 (catAll a296 (f296 8) 28 4 z296ax28 (catAll a296 (f296 8) 32 1 z296ax32 (by decide +kernel))))))))))
set_option maxRecDepth 100000 in
lemma checked296 : audit 907 7989150 9 [(7456540,8),(6923930,7),(5858710,7),(3728270,8),(7989120,7),(124830,7),(6923904,6),(91542,6),(7987230,6),(6391320,5),(5326100,5),(7456512,5),(5858688,5),(7454748,5),(116508,5),(108186,5),(124800,5),(6391296,4),(83220,4),(108160,4),(91520,4),(3728256,6),(1597824,5),(7341852,6)] [] = true := assembleAudit (by decide +kernel) (across r296 (by decide +kernel) u296a)
lemma s296 (h : No 2031 25088062935 11) : No 907 7989150 9 := testCuts (addCut (s273 h) (addCut (s274 h) (addCut (s275 h) (addCut (s248 h) (addCut (s276 h) (addCut (s277 h) (addCut (s278 h) (addCut (s279 h) (addCut (s280 h) (addCut (s281 h) (addCut (s282 h) (addCut (s283 h) (addCut (s284 h) (addCut (s285 h) (addCut (s286 h) (addCut (s287 h) (addCut (s288 h) (addCut (s289 h) (addCut (s290 h) (addCut (s291 h) (addCut (s292 h) (addCut (s293 h) (addCut (s294 h) (addCut (s295 h) startCuts)))))))))))))))))))))))) startStocks checked296
lemma s297 (h : No 2031 25088062935 11) : No 1675 7456540 7 := plain (by decide +kernel)
lemma s298 (h : No 2031 25088062935 11) : No 1675 5858710 7 := plain (by decide +kernel)
lemma s299 (h : No 2031 25088062935 11) : No 1675 3728270 7 := plain (by decide +kernel)
lemma s300 (h : No 2031 25088062935 11) : No 1675 124830 7 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s301 (h : No 2031 25088062935 11) : No 1675 7989150 9 := testCuts (addCut (s297 h) (addCut (s298 h) (addCut (s299 h) (addCut (s300 h) startCuts)))) startStocks
lemma s302 (h : No 2031 25088062935 11) : No 1419 7989150 9 := reusePerm [(14,15),(8,9),(4,22),(3,20),(2,21),(1,19)] (s301 h)
lemma s303 (h : No 2031 25088062935 11) : No 1803 3728270 8 := reuseStock (s171 h)
lemma s304 (h : No 2031 25088062935 11) : No 1803 7989150 9 := testCuts (addCut (s303 h) startCuts) startStocks
abbrev r305 := starting 4091 7989150 9 [(3728270,8),(7989120,7),(124830,7),(6923930,7),(5858710,7),(7456540,7),(6923904,6),(3728256,6),(91542,6),(58254,6),(41600,4),(24960,4),(1597824,5),(41610,5),(7987230,6),(124800,5),(7456512,5),(7454748,5),(116508,5),(5858688,5),(108186,5),(91520,4),(58240,4),(108160,4)] [907, 1419, 1675, 1803]
abbrev f305 := testF 7989150 (packedGuard 24)
abbrev c305 := kidsL 7989150 (pairsMask 7989150) (packedGuard 24)
abbrev a305 := r305.flatMap (c305 8)
set_option maxRecDepth 100000 in
lemma z305ax0 : win a305 (f305 8) 0 5 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z305ax5 : win a305 (f305 8) 5 5 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z305ax10 : win a305 (f305 8) 10 5 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z305ax15 : win a305 (f305 8) 15 5 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z305ax20 : win a305 (f305 8) 20 5 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z305ax25 : win a305 (f305 8) 25 5 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z305ax30 : win a305 (f305 8) 30 5 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z305ax35 : win a305 (f305 8) 35 5 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z305ax40 : win a305 (f305 8) 40 5 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z305ax45 : win a305 (f305 8) 45 5 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z305ax50 : win a305 (f305 8) 50 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u305a : (a305.drop 0).all (f305 8) = true := (catAll a305 (f305 8) 0 5 z305ax0 (catAll a305 (f305 8) 5 5 z305ax5 (catAll a305 (f305 8) 10 5 z305ax10 (catAll a305 (f305 8) 15 5 z305ax15 (catAll a305 (f305 8) 20 5 z305ax20 (catAll a305 (f305 8) 25 5 z305ax25 (catAll a305 (f305 8) 30 5 z305ax30 (catAll a305 (f305 8) 35 5 z305ax35 (catAll a305 (f305 8) 40 5 z305ax40 (catAll a305 (f305 8) 45 5 z305ax45 (catAll a305 (f305 8) 50 1 z305ax50 (by decide +kernel))))))))))))
set_option maxRecDepth 100000 in
lemma checked305 : audit 4091 7989150 9 [(3728270,8),(7989120,7),(124830,7),(6923930,7),(5858710,7),(7456540,7),(6923904,6),(3728256,6),(91542,6),(58254,6),(41600,4),(24960,4),(1597824,5),(41610,5),(7987230,6),(124800,5),(7456512,5),(7454748,5),(116508,5),(5858688,5),(108186,5),(91520,4),(58240,4),(108160,4)] [907, 1419, 1675, 1803] = true := assembleAudit (by decide +kernel) (across r305 (by decide +kernel) u305a)
lemma s305 (h : No 2031 25088062935 11) : No 4091 7989150 9 := testCuts (addCut (s249 h) (addCut (s250 h) (addCut (s251 h) (addCut (s252 h) (addCut (s253 h) (addCut (s254 h) (addCut (s255 h) (addCut (s256 h) (addCut (s257 h) (addCut (s258 h) (addCut (s259 h) (addCut (s260 h) (addCut (s261 h) (addCut (s262 h) (addCut (s263 h) (addCut (s264 h) (addCut (s265 h) (addCut (s266 h) (addCut (s267 h) (addCut (s268 h) (addCut (s269 h) (addCut (s270 h) (addCut (s271 h) (addCut (s272 h) startCuts)))))))))))))))))))))))) (addStock (s296 h) (addStock (s302 h) (addStock (s301 h) (addStock (s304 h) startStocks)))) checked305
lemma s306 (h : No 2031 25088062935 11) : No 1963 33294251999 11 := reuseStock (s236 h)
lemma s307 (h : No 2031 25088062935 11) : No 4091 33294251999 11 := testCuts (addCut (s305 h) startCuts) (addStock (s306 h) startStocks)
lemma s308 (h : No 2031 25088062935 11) : No 2027 33294251999 11 := reuseStock (s307 h)
lemma s309 (h : No 2031 25088062935 11) : No 1453 30072111132 6 := plain (by decide +kernel)
lemma s310 (h : No 2031 25088062935 11) : No 1321 30072225820 7 := plain (by decide +kernel)
lemma s311 (h : No 2031 25088062935 11) : No 1453 30072225820 7 := testCuts (addCut (s309 h) startCuts) (addStock (s310 h) startStocks)
lemma s312 (h : No 2031 25088062935 11) : No 2029 32212379520 7 := reusePerm [(16,34),(22,31),(13,10),(16,14),(10,2),(14,32),(13,20),(10,15),(4,3),(3,33),(2,21),(4,9),(3,8),(2,7)] (s311 h)
lemma s313 (h : No 2031 25088062935 11) : No 2029 32212256670 7 := reusePerm [(22,33),(10,32),(9,20),(4,31),(3,19),(2,7)] (s60 h)
set_option maxRecDepth 100000 in
lemma s314 (h : No 2031 25088062935 11) : No 2029 124830 7 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s315 (h : No 2031 25088062935 11) : No 2029 23622411670 7 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s316 (h : No 2031 25088062935 11) : No 2029 32212379550 9 := testCuts (addCut (s312 h) (addCut (s313 h) (addCut (s314 h) (addCut (s315 h) (addCut (s162 h) startCuts))))) startStocks
lemma s317 (h : No 2031 25088062935 11) : No 2029 33286125535 10 := testCuts (addCut (s155 h) (addCut (s316 h) startCuts)) startStocks
lemma s318 (h : No 2031 25088062935 11) : No 2029 33294251999 11 := testCuts (addCut (s317 h) startCuts) startStocks
lemma s319 (h : No 2031 25088062935 11) : No 2030 3933135 8 := reusePerm [(3,33),(2,32),(1,31),(0,30)] (s121 h)
lemma s320 (h : No 2031 25088062935 11) : No 2030 8255455 10 := testCuts (addCut (s202 h) (addCut (s319 h) startCuts)) startStocks
lemma s321 (h : No 2031 25088062935 11) : No 2030 33294251999 11 := testCuts (addCut (s320 h) startCuts) startStocks
abbrev r322 := starting 4095 33294251999 11 [(32220243870,10),(24702186967,10),(33294125023,10),(8255455,10),(33294251968,10),(24702092759,9),(7989150,9),(32220120990,9),(31146116957,9),(22554084693,8),(31146116928,8),(16110121935,9),(33294250015,9),(33286125535,9),(31146235741,9),(28998108891,8),(32220243840,8),(16110121920,8),(32220241950,8),(31146233885,8),(24702185495,8),(16110060495,8),(32212379550,8),(31138633565,8)] [1007, 1519, 1775, 1903, 1967, 1999, 2023, 2027, 2029, 2030]
abbrev f322 := testF 33294251999 (packedGuard 24)
abbrev c322 := kidsL 33294251999 (pairsMask 33294251999) (packedGuard 24)
abbrev a322 := r322.flatMap (c322 10)
set_option maxRecDepth 100000 in
lemma z322ax0 : win a322 (f322 10) 0 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z322ax7 : win a322 (f322 10) 7 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z322ax14 : win a322 (f322 10) 14 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z322ax21 : win a322 (f322 10) 21 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z322ax28 : win a322 (f322 10) 28 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z322ax35 : win a322 (f322 10) 35 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z322ax42 : win a322 (f322 10) 42 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z322ax49 : win a322 (f322 10) 49 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z322ax56 : win a322 (f322 10) 56 5 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u322a : (a322.drop 0).all (f322 10) = true := (catAll a322 (f322 10) 0 7 z322ax0 (catAll a322 (f322 10) 7 7 z322ax7 (catAll a322 (f322 10) 14 7 z322ax14 (catAll a322 (f322 10) 21 7 z322ax21 (catAll a322 (f322 10) 28 7 z322ax28 (catAll a322 (f322 10) 35 7 z322ax35 (catAll a322 (f322 10) 42 7 z322ax42 (catAll a322 (f322 10) 49 7 z322ax49 (catAll a322 (f322 10) 56 5 z322ax56 (by decide +kernel))))))))))
set_option maxRecDepth 100000 in
lemma checked322 : audit 4095 33294251999 11 [(32220243870,10),(24702186967,10),(33294125023,10),(8255455,10),(33294251968,10),(24702092759,9),(7989150,9),(32220120990,9),(31146116957,9),(22554084693,8),(31146116928,8),(16110121935,9),(33294250015,9),(33286125535,9),(31146235741,9),(28998108891,8),(32220243840,8),(16110121920,8),(32220241950,8),(31146233885,8),(24702185495,8),(16110060495,8),(32212379550,8),(31138633565,8)] [1007, 1519, 1775, 1903, 1967, 1999, 2023, 2027, 2029, 2030] = true := assembleAudit (by decide +kernel) (across r322 (by decide +kernel) u322a)
lemma s322 (h : No 2031 25088062935 11) : No 4095 33294251999 11 := testCuts (addCut (s11 h) (addCut (s31 h) (addCut (s32 h) (addCut (s39 h) (addCut (s43 h) (addCut (s19 h) (addCut (s10 h) (addCut (s7 h) (addCut (s44 h) (addCut (s17 h) (addCut (s16 h) (addCut (s46 h) (addCut (s48 h) (addCut (s49 h) (addCut (s50 h) (addCut (s51 h) (addCut (s52 h) (addCut (s53 h) (addCut (s21 h) (addCut (s47 h) (addCut (s23 h) (addCut (s45 h) (addCut (s54 h) (addCut (s57 h) startCuts)))))))))))))))))))))))) (addStock (s115 h) (addStock (s149 h) (addStock (s169 h) (addStock (s173 h) (addStock (s236 h) (addStock (s245 h) (addStock (s247 h) (addStock (s308 h) (addStock (s318 h) (addStock (s321 h) startStocks)))))))))) checked322
set_option maxRecDepth 100000 in
lemma s325 (h : No 2031 25088062935 11) : No 2031 30534534940 6 := plain (by decide +kernel)
lemma s326 (h : No 2031 25088062935 11) : No 2031 15270993920 6 := reusePerm [(31,4),(31,2),(31,3),(25,28),(25,27),(8,9),(4,34),(3,32),(2,33),(10,21),(9,20),(8,19),(4,15),(3,14),(2,13)] (s325 h)
lemma s327 (h : No 2031 25088062935 11) : No 4079 15270993920 6 := reuseStock (s326 h)
lemma s328 (h : No 2031 25088062935 11) : No 2031 7635496960 6 := reusePerm [(30,20),(24,27),(24,26),(21,18),(20,33),(19,31),(18,32),(12,15),(12,14)] (s327 h)
lemma s329 (h : No 2031 25088062935 11) : No 2031 20724920320 6 := reusePerm [(32,34),(26,28),(20,22),(14,16)] (s328 h)
set_option maxRecDepth 100000 in
lemma s323 (h : No 2031 25088062935 11) : No 2031 32723435550 7 := plain (by decide +kernel)
lemma s324 (h : No 2031 25088062935 11) : No 4079 32723435550 7 := reuseStock (s323 h)
lemma s330 (h : No 2031 25088062935 11) : No 4079 28360417280 6 := reusePerm [(30,33),(24,27),(18,21),(12,15)] (s329 h)
lemma s331 (h : No 2031 25088062935 11) : No 4079 28360417306 7 := testCuts (addCut (s330 h) startCuts) startStocks
lemma s332 (h : No 2031 25088062935 11) : No 4079 15270993934 7 := testCuts (addCut (s327 h) startCuts) startStocks
lemma s333 (h : No 2031 25088062935 11) : No 4079 30541873180 6 := reusePerm [(16,28),(15,27),(14,26)] (s34 h)
lemma s334 (h : No 2031 25088062935 11) : No 2031 238608398 6 := reusePerm [(3,33),(2,32),(1,31)] (s327 h)
lemma s335 (h : No 2031 25088062935 11) : No 4079 238608398 6 := reuseStock (s334 h)
lemma s336 (h : No 2031 25088062935 11) : No 4079 32715694110 6 := plain (by decide +kernel)
lemma s337 (h : No 2031 25088062935 11) : No 4079 32723558400 6 := submatrixOf (s326 h)
lemma s338 (h : No 2031 25088062935 11) : No 4079 511303710 6 := submatrixOf (s334 h)
lemma s339 (h : No 2031 25088062935 11) : No 4079 15270936590 5 := plain (by decide +kernel)
lemma s340 (h : No 2031 25088062935 11) : No 4079 30541987868 6 := submatrixOf (s20 h)
lemma s341 (h : No 2031 25088062935 11) : No 4079 28360310810 5 := plain (by decide +kernel)
lemma s342 (h : No 2031 25088062935 11) : No 4079 15270936576 4 := plain (by decide +kernel)
lemma s343 (h : No 2031 25088062935 11) : No 4079 238551054 4 := plain (by decide +kernel)
lemma s344 (h : No 2031 25088062935 11) : No 4079 28360310784 4 := plain (by decide +kernel)
lemma s345 (h : No 2031 25088062935 11) : No 4079 477102108 4 := plain (by decide +kernel)
lemma s346 (h : No 2031 25088062935 11) : No 4079 23997276182 5 := plain (by decide +kernel)
lemma s347 (h : No 2031 25088062935 11) : No 4079 32715571230 4 := plain (by decide +kernel)
lemma s348 (h : No 2031 25088062935 11) : No 4079 369188886 3 := plain (by decide +kernel)
lemma s349 (h : No 2031 25088062935 11) : No 4079 28353601562 4 := plain (by decide +kernel)
lemma s350 (h : No 2031 25088062935 11) : No 4079 15267323918 4 := plain (by decide +kernel)
lemma s351 (h : No 2031 25088062935 11) : No 4079 443129882 4 := plain (by decide +kernel)
lemma s352 (h : No 2031 25088062935 11) : No 495 25087967255 7 := plain (by decide +kernel)
lemma s353 (h : No 2031 25088062935 11) : No 495 20724920320 6 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s354 (h : No 2031 25088062935 11) : No 495 25088061463 9 := testCuts (addCut (s352 h) (addCut (s353 h) startCuts)) startStocks
lemma s355 (h : No 2031 25088062935 11) : No 941 32723558430 9 := reusePerm [(30,33),(24,27),(18,21),(12,15),(0,3)] (s354 h)
lemma s356 (h : No 2031 25088062935 11) : No 2031 988520506 7 := plain (by decide +kernel)
lemma s357 (h : No 2031 25088062935 11) : No 2031 45812981760 6 := plain (by decide +kernel)
lemma s358 (h : No 2031 25088062935 11) : No 2031 61083746360 6 := plain (by decide +kernel)
lemma s359 (h : No 2031 25088062935 11) : No 2031 54525952050 3 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s360 (h : No 2031 25088062935 11) : No 2031 63265546298 9 := testCuts (addCut (s356 h) (addCut (s357 h) (addCut (s358 h) (addCut (s359 h) startCuts)))) startStocks
lemma s361 (h : No 2031 25088062935 11) : No 1709 32723558430 9 := reusePerm [(32,35),(26,29),(20,23),(14,17),(2,5)] (s360 h)
set_option maxRecDepth 100000 in
lemma s362 (h : No 2031 25088062935 11) : No 4079 32723558430 9 := testCuts (addCut (s324 h) (addCut (s331 h) (addCut (s332 h) (addCut (s330 h) (addCut (s333 h) (addCut (s327 h) (addCut (s335 h) (addCut (s336 h) (addCut (s22 h) (addCut (s337 h) (addCut (s338 h) (addCut (s339 h) (addCut (s340 h) (addCut (s341 h) (addCut (s342 h) (addCut (s343 h) (addCut (s344 h) (addCut (s345 h) (addCut (s346 h) (addCut (s347 h) (addCut (s348 h) (addCut (s349 h) (addCut (s350 h) (addCut (s351 h) startCuts)))))))))))))))))))))))) (addStock (s355 h) (addStock (s361 h) startStocks))
lemma s370 (h : No 2031 25088062935 11) : No 2031 28360312448 6 := reusePerm [(31,4),(26,25),(25,28),(20,19),(19,22),(4,32),(3,33),(2,34),(4,10),(3,9),(2,7)] (s333 h)
lemma s371 (h : No 2031 25088062935 11) : No 2031 7635468736 6 := reusePerm [(32,21),(30,22),(26,24),(26,27),(24,28),(22,20),(21,18),(20,33),(19,31),(18,34),(8,6),(8,9),(6,10)] (s370 h)
lemma s376 (h : No 2031 25088062935 11) : No 2031 23997187478 6 := submatrixOf (s0 h)
lemma s382 (h : No 2031 25088062935 11) : No 2031 23991420310 5 := embeddedIn 23622321558 [(12,14),(12,13),(14,34),(13,32),(12,31),(6,10),(0,4)] (s38 h)
lemma s396 (h : No 2031 25088062935 11) : No 2031 23991510422 6 := plain (by decide +kernel)
lemma s404 (h : No 2031 25088062935 11) : No 2031 7635497408 7 := testCuts (addCut (s371 h) startCuts) startStocks
lemma s519 (h : No 2031 25088062935 11) : No 2031 32723558430 9 := reuseStock (s362 h)
lemma s520 (h : No 2031 25088062935 11) : No 2031 32715573150 7 := reuseStock (s56 h)
lemma s521 (h : No 2031 25088062935 11) : No 1935 477103900 6 := plain (by decide +kernel)
lemma s522 (h : No 2031 25088062935 11) : No 1935 238551950 6 := plain (by decide +kernel)
lemma s591 (h : No 2031 25088062935 11) : No 911 477103900 7 := plain (by decide +kernel)
lemma s523 (h : No 2031 25088062935 11) : No 779 511182750 7 := submatrixOf (s591 h)
lemma s524 (h : No 2031 25088062935 11) : No 1935 511182750 7 := testCuts (addCut (s521 h) (addCut (s522 h) startCuts)) (addStock (s523 h) startStocks)
lemma s525 (h : No 2031 25088062935 11) : No 2031 511182750 7 := reuseStock (s524 h)
lemma s526 (h : No 2031 25088062935 11) : No 4079 15270937472 6 := plain (by decide +kernel)
lemma s527 (h : No 2031 25088062935 11) : No 4079 15270937486 7 := testCuts (addCut (s526 h) startCuts) startStocks
lemma s528 (h : No 2031 25088062935 11) : No 2031 15270937486 7 := reuseStock (s527 h)
set_option maxRecDepth 100000 in
lemma s529 (h : No 2031 25088062935 11) : No 2031 32723437470 9 := testCuts (addCut (s323 h) (addCut (s520 h) (addCut (s525 h) (addCut (s222 h) (addCut (s528 h) (addCut (s370 h) (addCut (s376 h) startCuts))))))) startStocks
lemma s530 (h : No 2031 25088062935 11) : No 2031 15267324800 6 := reusePerm [(27,34),(16,26),(15,32),(10,25),(9,31),(8,13)] (s40 h)
lemma s531 (h : No 2031 25088062935 11) : No 2031 234939278 6 := reusePerm [(3,33),(2,32),(1,31)] (s530 h)
lemma s532 (h : No 2031 25088062935 11) : No 2031 15267324814 7 := testCuts (addCut (s531 h) startCuts) startStocks
lemma s533 (h : No 2031 25088062935 11) : No 2031 32715694110 6 := plain (by decide +kernel)
lemma s534 (h : No 2031 25088062935 11) : No 2031 32212379550 7 := plain (by decide +kernel)
lemma s535 (h : No 2031 25088062935 11) : No 2031 32715696000 6 := submatrixOf (s40 h)
lemma s536 (h : No 2031 25088062935 11) : No 2031 503441310 6 := submatrixOf (s531 h)
lemma s537 (h : No 2031 25088062935 11) : No 2031 15267267470 5 := plain (by decide +kernel)
lemma s538 (h : No 2031 25088062935 11) : No 2031 369190294 5 := embeddedIn 91542 [(12,16),(6,10),(0,4)] (s38 h)
lemma s539 (h : No 2031 25088062935 11) : No 2031 30534649628 6 := submatrixOf (s325 h)
lemma s540 (h : No 2031 25088062935 11) : No 2031 15267267456 4 := plain (by decide +kernel)
lemma s541 (h : No 2031 25088062935 11) : No 2031 234881934 4 := plain (by decide +kernel)
lemma s542 (h : No 2031 25088062935 11) : No 2031 469763868 4 := plain (by decide +kernel)
lemma s543 (h : No 2031 25088062935 11) : No 2031 28353603226 5 := plain (by decide +kernel)
lemma s544 (h : No 2031 25088062935 11) : No 2031 32715571230 4 := plain (by decide +kernel)
lemma s545 (h : No 2031 25088062935 11) : No 2031 28353601536 3 := plain (by decide +kernel)
lemma s546 (h : No 2031 25088062935 11) : No 2031 15267323918 4 := plain (by decide +kernel)
lemma s547 (h : No 2031 25088062935 11) : No 2031 28353496730 4 := plain (by decide +kernel)
lemma s548 (h : No 2031 25088062935 11) : No 2031 23991509014 4 := plain (by decide +kernel)
lemma s549 (h : No 2031 25088062935 11) : No 2031 32715573120 4 := submatrixOf (s540 h)
lemma s550 (h : No 2031 25088062935 11) : No 935 32715573150 7 := plain (by decide +kernel)
lemma s551 (h : No 2031 25088062935 11) : No 935 30534534940 6 := plain (by decide +kernel)
lemma s552 (h : No 2031 25088062935 11) : No 935 23991510422 6 := plain (by decide +kernel)
lemma s553 (h : No 2031 25088062935 11) : No 935 15267324814 7 := reuseStock (s532 h)
lemma s554 (h : No 2031 25088062935 11) : No 935 32715696000 6 := submatrixOf (s40 h)
lemma s555 (h : No 2031 25088062935 11) : No 935 32715694110 6 := plain (by decide +kernel)
lemma s556 (h : No 2031 25088062935 11) : No 935 32212379550 7 := plain (by decide +kernel)
lemma s557 (h : No 2031 25088062935 11) : No 935 503441310 6 := submatrixOf (s531 h)
lemma s558 (h : No 2031 25088062935 11) : No 935 30534649628 6 := submatrixOf (s325 h)
lemma s559 (h : No 2031 25088062935 11) : No 935 23991420310 5 := embeddedIn 23622321558 [(30,31),(6,7),(0,1)] (s74 h)
lemma s560 (h : No 2031 25088062935 11) : No 935 369190294 5 := embeddedIn 91542 [(12,16),(6,10),(0,4)] (s38 h)
lemma s561 (h : No 2031 25088062935 11) : No 935 335545620 3 := embeddedIn 1300 [(6,10),(0,4)] (s193 h)
lemma s562 (h : No 2031 25088062935 11) : No 935 469763868 4 := submatrixOf (s79 h)
lemma s563 (h : No 2031 25088062935 11) : No 935 28353603226 5 := embeddedIn 27917395610 [(16,22),(22,34),(16,33),(4,31),(4,10),(16,15),(15,21),(10,9),(4,3),(10,14),(9,20),(4,13),(3,19),(2,7)] (s263 h)
lemma s564 (h : No 2031 25088062935 11) : No 935 28353601536 3 := plain (by decide +kernel)
lemma s565 (h : No 2031 25088062935 11) : No 935 23991509014 4 := plain (by decide +kernel)
lemma s566 (h : No 2031 25088062935 11) : No 935 28353496730 4 := plain (by decide +kernel)
lemma s567 (h : No 2031 25088062935 11) : No 935 32715573120 4 := submatrixOf (s540 h)
lemma s568 (h : No 2031 25088062935 11) : No 935 32715571230 4 := plain (by decide +kernel)
lemma s569 (h : No 2031 25088062935 11) : No 935 28353603200 4 := embeddedIn 27917395584 [(14,34),(8,33),(20,31),(14,13),(13,22),(10,15),(8,7),(7,21)] (s265 h)
lemma s570 (h : No 2031 25088062935 11) : No 935 28353601562 4 := plain (by decide +kernel)
lemma s571 (h : No 2031 25088062935 11) : No 935 30534534912 3 := plain (by decide +kernel)
lemma s572 (h : No 2031 25088062935 11) : No 935 28353496704 3 := plain (by decide +kernel)
lemma s573 (h : No 2031 25088062935 11) : No 935 30534533148 3 := plain (by decide +kernel)
abbrev r574 := starting 935 32715696030 9 [(32715573150,8),(30534534940,7),(23991510422,7),(15267324814,8),(32715696000,7),(32715694110,7),(32212379550,8),(503441310,7),(30534649628,7),(23991420310,6),(369190294,6),(335545620,4),(469763868,5),(28353603226,6),(28353601536,4),(23991509014,5),(28353496730,5),(32715573120,5),(32715571230,5),(28353603200,5),(28353601562,5),(30534534912,4),(28353496704,4),(30534533148,4)] []
abbrev f574 := testF 32715696030 (packedGuard 24)
abbrev c574 := kidsL 32715696030 (pairsMask 32715696030) (packedGuard 24)
abbrev a574 := r574.flatMap (c574 8)
set_option maxRecDepth 100000 in
lemma z574ax0 : win a574 (f574 8) 0 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z574ax3 : win a574 (f574 8) 3 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z574ax6 : win a574 (f574 8) 6 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z574ax9 : win a574 (f574 8) 9 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z574ax12 : win a574 (f574 8) 12 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z574ax15 : win a574 (f574 8) 15 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z574ax18 : win a574 (f574 8) 18 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z574ax21 : win a574 (f574 8) 21 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z574ax24 : win a574 (f574 8) 24 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z574ax27 : win a574 (f574 8) 27 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z574ax30 : win a574 (f574 8) 30 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z574ax33 : win a574 (f574 8) 33 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u574a : (a574.drop 0).all (f574 8) = true := (catAll a574 (f574 8) 0 3 z574ax0 (catAll a574 (f574 8) 3 3 z574ax3 (catAll a574 (f574 8) 6 3 z574ax6 (catAll a574 (f574 8) 9 3 z574ax9 (catAll a574 (f574 8) 12 3 z574ax12 (catAll a574 (f574 8) 15 3 z574ax15 (catAll a574 (f574 8) 18 3 z574ax18 (catAll a574 (f574 8) 21 3 z574ax21 (catAll a574 (f574 8) 24 3 z574ax24 (catAll a574 (f574 8) 27 3 z574ax27 (catAll a574 (f574 8) 30 3 z574ax30 (catAll a574 (f574 8) 33 2 z574ax33 (by decide +kernel)))))))))))))
set_option maxRecDepth 100000 in
lemma checked574 : audit 935 32715696030 9 [(32715573150,8),(30534534940,7),(23991510422,7),(15267324814,8),(32715696000,7),(32715694110,7),(32212379550,8),(503441310,7),(30534649628,7),(23991420310,6),(369190294,6),(335545620,4),(469763868,5),(28353603226,6),(28353601536,4),(23991509014,5),(28353496730,5),(32715573120,5),(32715571230,5),(28353603200,5),(28353601562,5),(30534534912,4),(28353496704,4),(30534533148,4)] [] = true := assembleAudit (by decide +kernel) (across r574 (by decide +kernel) u574a)
lemma s574 (h : No 2031 25088062935 11) : No 935 32715696030 9 := testCuts (addCut (s550 h) (addCut (s551 h) (addCut (s552 h) (addCut (s553 h) (addCut (s554 h) (addCut (s555 h) (addCut (s556 h) (addCut (s557 h) (addCut (s558 h) (addCut (s559 h) (addCut (s560 h) (addCut (s561 h) (addCut (s562 h) (addCut (s563 h) (addCut (s564 h) (addCut (s565 h) (addCut (s566 h) (addCut (s567 h) (addCut (s568 h) (addCut (s569 h) (addCut (s570 h) (addCut (s571 h) (addCut (s572 h) (addCut (s573 h) startCuts)))))))))))))))))))))))) startStocks checked574
abbrev r575 := starting 2031 32715696030 9 [(32715573150,8),(15267324814,8),(30534534940,7),(15267324800,7),(234939278,7),(32715694110,7),(32212379550,8),(23991510422,7),(32715696000,7),(503441310,7),(23991420310,6),(15267267470,6),(369190294,6),(30534649628,7),(15267267456,5),(234881934,5),(469763868,5),(28353603226,6),(32715571230,5),(28353601536,4),(15267323918,5),(28353496730,5),(23991509014,5),(32715573120,5)] [935]
abbrev f575 := testF 32715696030 (packedGuard 24)
abbrev c575 := kidsL 32715696030 (pairsMask 32715696030) (packedGuard 24)
abbrev a575 := r575.flatMap (c575 8)
set_option maxRecDepth 100000 in
lemma z575ax0 : win a575 (f575 8) 0 6 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z575ax6 : win a575 (f575 8) 6 6 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z575ax12 : win a575 (f575 8) 12 6 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z575ax18 : win a575 (f575 8) 18 6 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z575ax24 : win a575 (f575 8) 24 6 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z575ax30 : win a575 (f575 8) 30 6 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z575ax36 : win a575 (f575 8) 36 6 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z575ax42 : win a575 (f575 8) 42 6 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z575ax48 : win a575 (f575 8) 48 6 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z575ax54 : win a575 (f575 8) 54 6 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z575ax60 : win a575 (f575 8) 60 6 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z575ax66 : win a575 (f575 8) 66 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u575a : (a575.drop 0).all (f575 8) = true := (catAll a575 (f575 8) 0 6 z575ax0 (catAll a575 (f575 8) 6 6 z575ax6 (catAll a575 (f575 8) 12 6 z575ax12 (catAll a575 (f575 8) 18 6 z575ax18 (catAll a575 (f575 8) 24 6 z575ax24 (catAll a575 (f575 8) 30 6 z575ax30 (catAll a575 (f575 8) 36 6 z575ax36 (catAll a575 (f575 8) 42 6 z575ax42 (catAll a575 (f575 8) 48 6 z575ax48 (catAll a575 (f575 8) 54 6 z575ax54 (catAll a575 (f575 8) 60 6 z575ax60 (catAll a575 (f575 8) 66 2 z575ax66 (by decide +kernel)))))))))))))
set_option maxRecDepth 100000 in
lemma checked575 : audit 2031 32715696030 9 [(32715573150,8),(15267324814,8),(30534534940,7),(15267324800,7),(234939278,7),(32715694110,7),(32212379550,8),(23991510422,7),(32715696000,7),(503441310,7),(23991420310,6),(15267267470,6),(369190294,6),(30534649628,7),(15267267456,5),(234881934,5),(469763868,5),(28353603226,6),(32715571230,5),(28353601536,4),(15267323918,5),(28353496730,5),(23991509014,5),(32715573120,5)] [935] = true := assembleAudit (by decide +kernel) (across r575 (by decide +kernel) u575a)
lemma s575 (h : No 2031 25088062935 11) : No 2031 32715696030 9 := testCuts (addCut (s520 h) (addCut (s532 h) (addCut (s325 h) (addCut (s530 h) (addCut (s531 h) (addCut (s533 h) (addCut (s534 h) (addCut (s396 h) (addCut (s535 h) (addCut (s536 h) (addCut (s382 h) (addCut (s537 h) (addCut (s538 h) (addCut (s539 h) (addCut (s540 h) (addCut (s541 h) (addCut (s542 h) (addCut (s543 h) (addCut (s544 h) (addCut (s545 h) (addCut (s546 h) (addCut (s547 h) (addCut (s548 h) (addCut (s549 h) startCuts)))))))))))))))))))))))) (addStock (s574 h) startStocks) checked575
lemma s577 (h : No 2031 25088062935 11) : No 2031 238609280 6 := reusePerm [(12,18),(18,27),(14,21),(12,26),(9,13),(8,19),(6,25)] (s35 h)
lemma s576 (h : No 2031 25088062935 11) : No 2031 477103900 6 := plain (by decide +kernel)
lemma s578 (h : No 2031 25088062935 11) : No 2031 238551950 6 := plain (by decide +kernel)
lemma s579 (h : No 2031 25088062935 11) : No 2031 374957462 6 := embeddedIn 5858710 [(16,34),(14,32),(13,31)] (s0 h)
lemma s759 (h : No 2031 25088062935 11) : No 2031 6923930 6 := plain (by decide +kernel)
lemma s580 (h : No 2031 25088062935 11) : No 2031 443131546 6 := submatrixOf (s759 h)
lemma s581 (h : No 2031 25088062935 11) : No 2031 511305600 6 := submatrixOf (s577 h)
lemma s582 (h : No 2031 25088062935 11) : No 2031 511303710 6 := submatrixOf (s334 h)
lemma s583 (h : No 2031 25088062935 11) : No 2031 477218588 6 := submatrixOf (s521 h)
lemma s584 (h : No 2031 25088062935 11) : No 2031 443131520 5 := submatrixOf (s36 h)
lemma s585 (h : No 2031 25088062935 11) : No 2031 238551936 4 := plain (by decide +kernel)
lemma s586 (h : No 2031 25088062935 11) : No 2031 238551054 4 := plain (by decide +kernel)
lemma s587 (h : No 2031 25088062935 11) : No 2031 477103872 4 := plain (by decide +kernel)
lemma s588 (h : No 2031 25088062935 11) : No 2031 477102108 4 := plain (by decide +kernel)
lemma s589 (h : No 2031 25088062935 11) : No 2031 443129882 4 := plain (by decide +kernel)
lemma s590 (h : No 2031 25088062935 11) : No 2031 443025050 4 := plain (by decide +kernel)
lemma s592 (h : No 2031 25088062935 11) : No 911 511305630 9 := testCuts (addCut (s591 h) startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s593 (h : No 2031 25088062935 11) : No 2031 511305630 9 := testCuts (addCut (s525 h) (addCut (s9 h) (addCut (s221 h) (addCut (s576 h) (addCut (s577 h) (addCut (s334 h) (addCut (s578 h) (addCut (s531 h) (addCut (s579 h) (addCut (s580 h) (addCut (s581 h) (addCut (s582 h) (addCut (s536 h) (addCut (s538 h) (addCut (s583 h) (addCut (s584 h) (addCut (s585 h) (addCut (s586 h) (addCut (s541 h) (addCut (s587 h) (addCut (s588 h) (addCut (s542 h) (addCut (s589 h) (addCut (s590 h) startCuts)))))))))))))))))))))))) (addStock (s592 h) startStocks)
lemma s594 (h : No 2031 25088062935 11) : No 2031 32723437440 7 := reusePerm [(6,8),(8,10),(6,9),(6,14),(9,16),(8,15),(8,0),(0,2),(9,4),(2,3),(10,34),(16,33),(15,32),(14,31),(12,28),(10,18),(9,20),(8,22),(0,21),(6,27),(4,26),(3,25),(2,19),(0,7)] (s33 h)
lemma s595 (h : No 2031 25088062935 11) : No 2031 32723560320 8 := testCuts (addCut (s594 h) startCuts) startStocks
lemma s596 (h : No 2031 25088062935 11) : No 2031 32220243870 9 := reuseStock (s11 h)
lemma s597 (h : No 2031 25088062935 11) : No 2031 15270994830 8 := testCuts (addCut (s578 h) startCuts) startStocks
lemma s598 (h : No 2031 25088062935 11) : No 2031 28360418970 8 := testCuts (addCut (s370 h) startCuts) startStocks
lemma s599 (h : No 2031 25088062935 11) : No 2031 28360418944 7 := reusePerm [(18,34),(20,33),(24,26),(26,28),(24,27),(20,30),(18,32),(20,22),(19,31),(18,21),(12,14),(14,16),(12,15),(6,8),(8,10),(6,9)] (s404 h)
lemma s600 (h : No 2031 25088062935 11) : No 2031 28360417306 7 := reuseStock (s331 h)
lemma s601 (h : No 2031 25088062935 11) : No 2031 28360312474 7 := testCuts (addCut (s370 h) startCuts) startStocks
lemma s602 (h : No 2031 25088062935 11) : No 2031 15270993934 7 := testCuts (addCut (s334 h) startCuts) startStocks
lemma s603 (h : No 2031 25088062935 11) : No 943 30541874972 9 := reusePerm [(15,13),(15,14),(13,34),(27,25),(25,28),(15,7),(9,22),(15,10),(14,4),(13,3),(10,21),(9,19),(8,20),(7,2),(4,33),(3,31),(2,32)] (s111 h)
lemma s604 (h : No 2031 25088062935 11) : No 943 32723560350 11 := testCuts (addCut (s603 h) startCuts) startStocks
lemma s605 (h : No 2031 25088062935 11) : No 1455 15270994830 10 := testCuts (addCut (s110 h) startCuts) startStocks
lemma s606 (h : No 2031 25088062935 11) : No 1455 32723560350 11 := testCuts (addCut (s605 h) startCuts) startStocks
lemma s607 (h : No 2031 25088062935 11) : No 1711 15270994816 9 := reusePerm [(26,27),(21,32),(20,33),(19,31),(14,15),(8,9)] (s111 h)
lemma s608 (h : No 2031 25088062935 11) : No 1711 15270994830 10 := testCuts (addCut (s607 h) startCuts) startStocks
lemma s609 (h : No 2031 25088062935 11) : No 1711 32723560350 11 := testCuts (addCut (s608 h) startCuts) startStocks
lemma s610 (h : No 2031 25088062935 11) : No 1839 15270994816 9 := reusePerm [(31,4),(4,2),(31,3),(4,16),(16,14),(2,15),(4,27),(2,10),(4,9),(16,26),(15,34),(14,32),(3,33),(10,25),(9,22),(8,20),(2,21),(4,19),(3,13),(2,7)] (s147 h)
lemma s611 (h : No 2031 25088062935 11) : No 1839 15270994830 10 := testCuts (addCut (s610 h) startCuts) startStocks
lemma s612 (h : No 2031 25088062935 11) : No 1839 32723560350 11 := testCuts (addCut (s611 h) startCuts) startStocks
abbrev r613 := starting 2031 32723560350 11 [(32723558430,10),(32723437470,10),(32715696030,10),(511305630,10),(32723560320,9),(32220243870,10),(15270994830,9),(28360418970,9),(32723437440,8),(32723435550,8),(32715573150,8),(511182750,8),(15270993920,7),(234939278,7),(30541874972,8),(15270937486,8),(15267324800,7),(238609280,7),(238608398,7),(28360418944,8),(28360417306,8),(28360312474,8),(15270994816,8),(15270993934,8)] [943, 1455, 1711, 1839]
def f613 (k : Nat) (s : St) := !noptF 32723560350 10743194394 21980365956 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffff 60) 0xfffffffffffffff) 60) 0xfffffffffffffff) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820820 60) 0x820820820820820) 60) 0x820820820820820) k s.ls s.pz s.ws
abbrev c613 := kidsL 32723560350 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffff 60) 0xfffffffffffffff) 60) 0xfffffffffffffff) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820820 60) 0x820820820820820) 60) 0x820820820820820)
namespace P613
def w0 : W := wire 0x1e 0x7fffffffff (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x400 60) 0x200100080040020) 60) 0x10008004002001) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1000 60) 0x40041000001000) 60) 0x1000001000000) 0x0
def w1 : W := wire 0x780 (Nat.lor (Nat.shiftLeft 0x1f 60) 0xfffff8000000000) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1800 60) 0xc006003001800c0) 60) 0x6003001800c006) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40001 60) 0x1000000001000) 60) 0x40000000000001) 0x0
def w2 : W := wire 0x1e000 (Nat.lor (Nat.shiftLeft 0x3ffe0 60) 0x0) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe007 60) 0x3801c00e00700) 60) 0x3801c00e0070038) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40 60) 0x41000041) 60) 0x41000000000040) 0x0
def w3 : W := wire 0x780000 (Nat.lor (Nat.shiftLeft 0x1fffffffffc0000 60) 0x0) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10008 60) 0x4002001000800) 60) 0x400200100080040) (Nat.lor (Nat.shiftLeft 0x1000040001 60) 0x1000) 0x0
def w4 : W := wire 0x780000000 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffff 60) 0xe00000000000000) 60) 0x0) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x600300 60) 0x1800c0060030018) 60) 0xc006003001800) (Nat.lor (Nat.shiftLeft 0x1040000040040 60) 0x40000) 0x0
def w5 : W := wire 0x82082082 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ff 60) 0xe0000007fffffe0) 60) 0x1fff) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20810 60) 0x408204102081040) 60) 0x820410208104082) (Nat.lor (Nat.shiftLeft 0x1000000 60) 0x0) 0x0
def w6 : W := wire 0x104104104 (Nat.lor (Nat.shiftLeft 0xfff80000000 60) 0xfff8000000000) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x242521 60) 0x2909484a4252129) 60) 0x9484a425212909) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x41 60) 0x40000000000000) 60) 0x40000000000) 0x0
def w7 : W := wire 0x208208208 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7ffc00 60) 0x1f) 60) 0xff0000003ffe000) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9404a 60) 0x25012809404a02) 60) 0x5012809404a0250) 0x0 0x0
def w8 : W := wire 0x410410410 (Nat.lor (Nat.shiftLeft 0x1fff00000000000 60) 0x7ffc000000) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x509284 60) 0x9424a1250928494) 60) 0x24a125092849424) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x41000 60) 0x1041040041000) 60) 0x1000000000) 0x0
def w9 : W := orW w1 w0
def w10 : W := orW w2 w0
def w11 : W := orW w3 w0
def w12 : W := orW w4 w0
def w13 : W := orW w5 w0
def w14 : W := orW w6 w0
def w15 : W := orW w7 w0
def w16 : W := orW w8 w0
def w17 : W := orW w5 w1
def w18 : W := orW w8 w1
def w19 : W := orW w6 w2
def w20 : W := orW w7 w2
def w21 : W := orW w8 w2
def w22 : W := orW w7 w3
def w23 : W := orW w6 w4
def w24 : W := orW w8 w4
def w25 : W := orW w6 w5
def w26 : W := orW w7 w5
def w27 : W := orW w8 w5
def w28 : W := orW w7 w6
def w29 : W := orW w8 w6
def w30 : W := orW w8 w7
def w31 : W := notW 32723560350 (pairsMask 32723560350) w0
def w32 : W := notW 32723560350 (pairsMask 32723560350) w5
def w33 : W := notW 32723560350 (pairsMask 32723560350) w6
def w34 : W := notW 32723560350 (pairsMask 32723560350) w7
def w35 : W := notW 32723560350 (pairsMask 32723560350) w8
def z0 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x860861 60) 0x821820861860861) 60) 0x860861860820820)
def z1 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x860861 60) 0x821820860860861) 60) 0x860861860820820)
def z2 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x861861 60) 0x861861861861861) 60) 0x861861861820820)
def z3 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x861820 60) 0x821861861861861) 60) 0x861821861820820)
def z4 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x861861 60) 0x861861860861861) 60) 0x861861861820820)
def z5 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820861 60) 0x860820821820861) 60) 0x861860861820820)
def z6 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x861820 60) 0x821861860861861) 60) 0x861821861820820)
def z7 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820861 60) 0x860820820820861) 60) 0x861860861820820)
def z8 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820820 60) 0x820820821820861) 60) 0x861820861820820)
def states : List St := [⟨1950,z0,[w9,w0,w2,w3,w4,w5,w6,w7,w8]⟩,⟨122910,z0,[w10,w0,w1,w3,w4,w5,w6,w7,w8]⟩,⟨7864350,z0,[w11,w0,w1,w2,w4,w5,w6,w7,w8]⟩,⟨32212254750,z0,[w12,w0,w1,w2,w3,w5,w6,w7,w8]⟩,⟨2181570718,z0,[w13,w0,w1,w2,w3,w4,w6,w7,w8]⟩,⟨2181570718,z1,[w13,w0,w5,w1,w2,w3,w4,w6,w7,w8]⟩,⟨4363141406,z2,[w14,w1,w2,w3,w4,w5,w7,w8]⟩,⟨4363141406,z0,[w14,w0,w1,w2,w3,w4,w5,w7,w8]⟩,⟨4363141406,z3,[w14,w6,w1,w2,w3,w4,w5,w7,w8]⟩,⟨8726282782,z0,[w15,w0,w1,w2,w3,w4,w5,w6,w8]⟩,⟨8726282782,z0,[w15,w0,w7,w1,w2,w3,w4,w5,w6,w8]⟩,⟨17452565534,z0,[w16,w0,w1,w2,w3,w4,w5,w6,w7]⟩,⟨2181572482,z2,[w17,w0,w2,w3,w4,w6,w7,w8]⟩,⟨2181572482,z4,[w17,w5,w0,w2,w3,w4,w6,w7,w8]⟩,⟨17452566416,z2,[w18,w0,w2,w3,w4,w5,w6,w7]⟩,⟨17452566416,z5,[w18,w8,w0,w2,w3,w4,w5,w6,w7]⟩,⟨4363247876,z2,[w19,w0,w1,w3,w4,w5,w7,w8]⟩,⟨4363247876,z3,[w19,w6,w0,w1,w3,w4,w5,w7,w8]⟩,⟨8726372872,z2,[w20,w0,w1,w3,w4,w5,w6,w8]⟩,⟨8726372872,z2,[w20,w7,w0,w1,w3,w4,w5,w6,w8]⟩,⟨17452622864,z2,[w21,w0,w1,w3,w4,w5,w6,w7]⟩,⟨17452622864,z5,[w21,w8,w0,w1,w3,w4,w5,w6,w7]⟩,⟨8732049928,z2,[w22,w0,w1,w2,w4,w5,w6,w8]⟩,⟨8732049928,z2,[w22,w7,w0,w1,w2,w4,w5,w6,w8]⟩,⟨32280428804,z2,[w23,w0,w1,w2,w3,w5,w7,w8]⟩,⟨32280428804,z3,[w23,w6,w0,w1,w2,w3,w5,w7,w8]⟩,⟨32484951056,z2,[w24,w0,w1,w2,w3,w5,w6,w7]⟩,⟨32484951056,z5,[w24,w8,w0,w1,w2,w3,w5,w6,w7]⟩,⟨6544712070,z4,[w25,w5,w0,w1,w2,w3,w4,w7,w8]⟩,⟨6544712070,z3,[w25,w6,w0,w1,w2,w3,w4,w7,w8]⟩,⟨6544712070,z6,[w25,w5,w6,w0,w1,w2,w3,w4,w7,w8]⟩,⟨10907853450,z4,[w26,w5,w0,w1,w2,w3,w4,w6,w8]⟩,⟨10907853450,z2,[w26,w7,w0,w1,w2,w3,w4,w6,w8]⟩,⟨10907853450,z4,[w26,w5,w7,w0,w1,w2,w3,w4,w6,w8]⟩,⟨19634136210,z4,[w27,w5,w0,w1,w2,w3,w4,w6,w7]⟩,⟨19634136210,z5,[w27,w8,w0,w1,w2,w3,w4,w6,w7]⟩,⟨19634136210,z7,[w27,w5,w8,w0,w1,w2,w3,w4,w6,w7]⟩,⟨13089424140,z3,[w28,w6,w0,w1,w2,w3,w4,w5,w8]⟩,⟨13089424140,z2,[w28,w7,w0,w1,w2,w3,w4,w5,w8]⟩,⟨13089424140,z3,[w28,w6,w7,w0,w1,w2,w3,w4,w5,w8]⟩,⟨21815706900,z3,[w29,w6,w0,w1,w2,w3,w4,w5,w7]⟩,⟨21815706900,z5,[w29,w8,w0,w1,w2,w3,w4,w5,w7]⟩,⟨21815706900,z8,[w29,w6,w8,w0,w1,w2,w3,w4,w5,w7]⟩,⟨26178848280,z2,[w30,w7,w0,w1,w2,w3,w4,w5,w6]⟩,⟨26178848280,z5,[w30,w8,w0,w1,w2,w3,w4,w5,w6]⟩,⟨26178848280,z5,[w30,w7,w8,w0,w1,w2,w3,w4,w5,w6]⟩,⟨32723560320,z0,[w31,w1,w2,w3,w4,w5,w6,w7,w8]⟩,⟨30541989660,z4,[w32,w0,w1,w2,w3,w4,w6,w7,w8]⟩,⟨28360418970,z3,[w33,w0,w1,w2,w3,w4,w5,w7,w8]⟩,⟨23997277590,z2,[w34,w0,w1,w2,w3,w4,w5,w6,w8]⟩,⟨23997277590,z2,[w34,w7,w0,w1,w2,w3,w4,w5,w6,w8]⟩,⟨15270994830,z5,[w35,w0,w1,w2,w3,w4,w5,w6,w7]⟩]
end P613
abbrev a613 := P613.states
set_option maxRecDepth 100000 in
lemma eq613 : r613.flatMap (c613 10) = a613 := by decide +kernel
abbrev d613_0 := (a613.drop 0).take 2
abbrev e613_0 := d613_0.flatMap (c613 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_0 : (e613_0.drop 0).all (f613 9) = true := (prependWin 10 (prependWin 9 (prependWin 2 (prependWin 1 (prependWin 3 (prependWin 8 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
lemma b613_0 : d613_0.all (f613 10) = true := across d613_0 (by decide +kernel) u613_0
abbrev d613_2 := (a613.drop 2).take 2
abbrev e613_2 := d613_2.flatMap (c613 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_2 : (e613_2.drop 0).all (f613 9) = true := (prependWin 10 (prependWin 3 (by decide +kernel)))
set_option maxRecDepth 100000 in
lemma b613_2 : d613_2.all (f613 10) = true := across d613_2 (by decide +kernel) u613_2
abbrev d613_4 := (a613.drop 4).take 2
abbrev e613_4 := d613_4.flatMap (c613 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_4 : (e613_4.drop 0).all (f613 9) = true := (prependWin 12 (prependWin 13 (prependWin 11 (by decide +kernel))))
set_option maxRecDepth 100000 in
lemma b613_4 : d613_4.all (f613 10) = true := across d613_4 (by decide +kernel) u613_4
abbrev d613_6 := (a613.drop 6).take 2
abbrev e613_6 := d613_6.flatMap (c613 9)
abbrev desc613_6_9 := ((e613_6.drop 9).take 1).flatMap (c613 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allchild613_6_9 : (desc613_6_9.drop 0).all (f613 8) = true := (prependWin 5 (prependWin 5 (prependWin 8 (by decide +kernel))))
set_option maxRecDepth 100000 in
lemma child613_6_9 : win e613_6 (f613 9) 9 1 :=
  across ((e613_6.drop 9).take 1) (by decide +kernel) allchild613_6_9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_6 : (e613_6.drop 0).all (f613 9) = true := (prependWin 1 (prependWin 5 (prependWin 1 (prependWin 2 (prependWin 1 (prependWin 6 (prependWin 13 (prependWin 5 (prependWin 8 (by decide +kernel))))) (h := child613_6_9))))))
set_option maxRecDepth 100000 in
lemma b613_6 : d613_6.all (f613 10) = true := across d613_6 (by decide +kernel) u613_6
abbrev d613_8 := (a613.drop 8).take 2
abbrev e613_8 := d613_8.flatMap (c613 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_8 : (e613_8.drop 0).all (f613 9) = true := (prependWin 5 (prependWin 6 (prependWin 2 (prependWin 19 (prependWin 5 (by decide +kernel))))))
set_option maxRecDepth 100000 in
lemma b613_8 : d613_8.all (f613 10) = true := across d613_8 (by decide +kernel) u613_8
abbrev d613_10 := (a613.drop 10).take 2
abbrev e613_10 := d613_10.flatMap (c613 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_10 : (e613_10.drop 0).all (f613 9) = true := (prependWin 20 (prependWin 2 (by decide +kernel)))
set_option maxRecDepth 100000 in
lemma b613_10 : d613_10.all (f613 10) = true := across d613_10 (by decide +kernel) u613_10
abbrev d613_12 := (a613.drop 12).take 2
abbrev e613_12 := d613_12.flatMap (c613 9)
abbrev desc613_12_12 := ((e613_12.drop 12).take 1).flatMap (c613 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allchild613_12_12 : (desc613_12_12.drop 0).all (f613 8) = true := (prependWin 7 (prependWin 4 (prependWin 2 (prependWin 10 (by decide +kernel)))))
set_option maxRecDepth 100000 in
lemma child613_12_12 : win e613_12 (f613 9) 12 1 :=
  across ((e613_12.drop 12).take 1) (by decide +kernel) allchild613_12_12
abbrev desc613_12_23 := ((e613_12.drop 23).take 1).flatMap (c613 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma allchild613_12_23 : (desc613_12_23.drop 0).all (f613 8) = true := (prependWin 4 (prependWin 2 (prependWin 8 (prependWin 6 (prependWin 7 (by decide +kernel))))))
set_option maxRecDepth 100000 in
lemma child613_12_23 : win e613_12 (f613 9) 23 1 :=
  across ((e613_12.drop 23).take 1) (by decide +kernel) allchild613_12_23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_12 : (e613_12.drop 0).all (f613 9) = true := (prependWin 2 (prependWin 3 (prependWin 4 (prependWin 3 (prependWin 1 (prependWin 1 (prependWin 2 (prependWin 2 (prependWin 1 (prependWin 1 (prependWin 1 (prependWin 1 (prependWin 1 (prependWin 1 (prependWin 1 (prependWin 1 (prependWin 11 (prependWin 8 (prependWin 14 (prependWin 1 (prependWin 5 (prependWin 3 (prependWin 3 (prependWin 2 (prependWin 14 (by decide +kernel)))))))))))) (h := child613_12_23)))))))))) (h := child613_12_12))))))
set_option maxRecDepth 100000 in
lemma b613_12 : d613_12.all (f613 10) = true := across d613_12 (by decide +kernel) u613_12
abbrev d613_14 := (a613.drop 14).take 2
abbrev e613_14 := d613_14.flatMap (c613 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_14 : (e613_14.drop 0).all (f613 9) = true := (prependWin 16 (prependWin 14 (by decide +kernel)))
set_option maxRecDepth 100000 in
lemma b613_14 : d613_14.all (f613 10) = true := across d613_14 (by decide +kernel) u613_14
abbrev d613_16 := (a613.drop 16).take 2
abbrev e613_16 := d613_16.flatMap (c613 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_16 : (e613_16.drop 0).all (f613 9) = true := (prependWin 9 (prependWin 7 (prependWin 7 (prependWin 12 (prependWin 11 (prependWin 7 (prependWin 6 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
lemma b613_16 : d613_16.all (f613 10) = true := across d613_16 (by decide +kernel) u613_16
abbrev d613_18 := (a613.drop 18).take 2
abbrev e613_18 := d613_18.flatMap (c613 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_18 : (e613_18.drop 0).all (f613 9) = true := (prependWin 15 (prependWin 10 (prependWin 13 (prependWin 7 (prependWin 15 (prependWin 17 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
lemma b613_18 : d613_18.all (f613 10) = true := across d613_18 (by decide +kernel) u613_18
abbrev d613_20 := (a613.drop 20).take 2
abbrev e613_20 := d613_20.flatMap (c613 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_20 : (e613_20.drop 0).all (f613 9) = true := (prependWin 12 (prependWin 6 (prependWin 15 (prependWin 3 (by decide +kernel)))))
set_option maxRecDepth 100000 in
lemma b613_20 : d613_20.all (f613 10) = true := across d613_20 (by decide +kernel) u613_20
abbrev d613_22 := (a613.drop 22).take 2
abbrev e613_22 := d613_22.flatMap (c613 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_22 : (e613_22.drop 0).all (f613 9) = true := (prependWin 2 (prependWin 2 (prependWin 3 (prependWin 4 (prependWin 2 (prependWin 1 (prependWin 1 (prependWin 4 (prependWin 8 (prependWin 10 (prependWin 13 (prependWin 8 (prependWin 11 (by decide +kernel))))))))))))))
set_option maxRecDepth 100000 in
lemma b613_22 : d613_22.all (f613 10) = true := across d613_22 (by decide +kernel) u613_22
abbrev d613_24 := (a613.drop 24).take 2
abbrev e613_24 := d613_24.flatMap (c613 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_24 : (e613_24.drop 0).all (f613 9) = true := (prependWin 7 (prependWin 6 (prependWin 1 (prependWin 15 (by decide +kernel)))))
set_option maxRecDepth 100000 in
lemma b613_24 : d613_24.all (f613 10) = true := across d613_24 (by decide +kernel) u613_24
abbrev d613_26 := (a613.drop 26).take 2
abbrev e613_26 := d613_26.flatMap (c613 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_26 : (e613_26.drop 0).all (f613 9) = true := (prependWin 12 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma b613_26 : d613_26.all (f613 10) = true := across d613_26 (by decide +kernel) u613_26
abbrev d613_28 := (a613.drop 28).take 2
abbrev e613_28 := d613_28.flatMap (c613 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_28 : (e613_28.drop 0).all (f613 9) = true := (prependWin 14 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma b613_28 : d613_28.all (f613 10) = true := across d613_28 (by decide +kernel) u613_28
abbrev d613_30 := (a613.drop 30).take 2
abbrev e613_30 := d613_30.flatMap (c613 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_30 : (e613_30.drop 0).all (f613 9) = true := (prependWin 24 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma b613_30 : d613_30.all (f613 10) = true := across d613_30 (by decide +kernel) u613_30
abbrev d613_32 := (a613.drop 32).take 2
abbrev e613_32 := d613_32.flatMap (c613 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_32 : (e613_32.drop 0).all (f613 9) = true := (prependWin 26 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma b613_32 : d613_32.all (f613 10) = true := across d613_32 (by decide +kernel) u613_32
abbrev d613_34 := (a613.drop 34).take 2
abbrev e613_34 := d613_34.flatMap (c613 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_34 : (e613_34.drop 0).all (f613 9) = true := (prependWin 20 (prependWin 6 (by decide +kernel)))
set_option maxRecDepth 100000 in
lemma b613_34 : d613_34.all (f613 10) = true := across d613_34 (by decide +kernel) u613_34
abbrev d613_36 := (a613.drop 36).take 2
abbrev e613_36 := d613_36.flatMap (c613 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_36 : (e613_36.drop 0).all (f613 9) = true := (prependWin 15 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma b613_36 : d613_36.all (f613 10) = true := across d613_36 (by decide +kernel) u613_36
abbrev d613_38 := (a613.drop 38).take 2
abbrev e613_38 := d613_38.flatMap (c613 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_38 : (e613_38.drop 0).all (f613 9) = true := (prependWin 22 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma b613_38 : d613_38.all (f613 10) = true := across d613_38 (by decide +kernel) u613_38
abbrev d613_40 := (a613.drop 40).take 2
abbrev e613_40 := d613_40.flatMap (c613 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_40 : (e613_40.drop 0).all (f613 9) = true := (prependWin 7 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma b613_40 : d613_40.all (f613 10) = true := across d613_40 (by decide +kernel) u613_40
abbrev d613_42 := (a613.drop 42).take 2
abbrev e613_42 := d613_42.flatMap (c613 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_42 : (e613_42.drop 0).all (f613 9) = true := (prependWin 12 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma b613_42 : d613_42.all (f613 10) = true := across d613_42 (by decide +kernel) u613_42
abbrev d613_44 := (a613.drop 44).take 2
abbrev e613_44 := d613_44.flatMap (c613 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_44 : (e613_44.drop 0).all (f613 9) = true := (prependWin 10 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma b613_44 : d613_44.all (f613 10) = true := across d613_44 (by decide +kernel) u613_44
abbrev d613_46 := (a613.drop 46).take 2
abbrev e613_46 := d613_46.flatMap (c613 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_46 : (e613_46.drop 0).all (f613 9) = true := (prependWin 7 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma b613_46 : d613_46.all (f613 10) = true := across d613_46 (by decide +kernel) u613_46
abbrev d613_48 := (a613.drop 48).take 2
abbrev e613_48 := d613_48.flatMap (c613 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_48 : (e613_48.drop 0).all (f613 9) = true := (prependWin 15 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma b613_48 : d613_48.all (f613 10) = true := across d613_48 (by decide +kernel) u613_48
abbrev d613_50 := (a613.drop 50).take 2
abbrev e613_50 := d613_50.flatMap (c613 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u613_50 : (e613_50.drop 0).all (f613 9) = true := (prependWin 12 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma b613_50 : d613_50.all (f613 10) = true := across d613_50 (by decide +kernel) u613_50
set_option maxRecDepth 100000 in
lemma v613 : (a613.drop 52).all (f613 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma v613_50 : (a613.drop 50).all (f613 10) = true := catAll _ _ 50 2 b613_50 v613
set_option maxRecDepth 100000 in
lemma v613_48 : (a613.drop 48).all (f613 10) = true := catAll _ _ 48 2 b613_48 v613_50
set_option maxRecDepth 100000 in
lemma v613_46 : (a613.drop 46).all (f613 10) = true := catAll _ _ 46 2 b613_46 v613_48
set_option maxRecDepth 100000 in
lemma v613_44 : (a613.drop 44).all (f613 10) = true := catAll _ _ 44 2 b613_44 v613_46
set_option maxRecDepth 100000 in
lemma v613_42 : (a613.drop 42).all (f613 10) = true := catAll _ _ 42 2 b613_42 v613_44
set_option maxRecDepth 100000 in
lemma v613_40 : (a613.drop 40).all (f613 10) = true := catAll _ _ 40 2 b613_40 v613_42
set_option maxRecDepth 100000 in
lemma v613_38 : (a613.drop 38).all (f613 10) = true := catAll _ _ 38 2 b613_38 v613_40
set_option maxRecDepth 100000 in
lemma v613_36 : (a613.drop 36).all (f613 10) = true := catAll _ _ 36 2 b613_36 v613_38
set_option maxRecDepth 100000 in
lemma v613_34 : (a613.drop 34).all (f613 10) = true := catAll _ _ 34 2 b613_34 v613_36
set_option maxRecDepth 100000 in
lemma v613_32 : (a613.drop 32).all (f613 10) = true := catAll _ _ 32 2 b613_32 v613_34
set_option maxRecDepth 100000 in
lemma v613_30 : (a613.drop 30).all (f613 10) = true := catAll _ _ 30 2 b613_30 v613_32
set_option maxRecDepth 100000 in
lemma v613_28 : (a613.drop 28).all (f613 10) = true := catAll _ _ 28 2 b613_28 v613_30
set_option maxRecDepth 100000 in
lemma v613_26 : (a613.drop 26).all (f613 10) = true := catAll _ _ 26 2 b613_26 v613_28
set_option maxRecDepth 100000 in
lemma v613_24 : (a613.drop 24).all (f613 10) = true := catAll _ _ 24 2 b613_24 v613_26
set_option maxRecDepth 100000 in
lemma v613_22 : (a613.drop 22).all (f613 10) = true := catAll _ _ 22 2 b613_22 v613_24
set_option maxRecDepth 100000 in
lemma v613_20 : (a613.drop 20).all (f613 10) = true := catAll _ _ 20 2 b613_20 v613_22
set_option maxRecDepth 100000 in
lemma v613_18 : (a613.drop 18).all (f613 10) = true := catAll _ _ 18 2 b613_18 v613_20
set_option maxRecDepth 100000 in
lemma v613_16 : (a613.drop 16).all (f613 10) = true := catAll _ _ 16 2 b613_16 v613_18
set_option maxRecDepth 100000 in
lemma v613_14 : (a613.drop 14).all (f613 10) = true := catAll _ _ 14 2 b613_14 v613_16
set_option maxRecDepth 100000 in
lemma v613_12 : (a613.drop 12).all (f613 10) = true := catAll _ _ 12 2 b613_12 v613_14
set_option maxRecDepth 100000 in
lemma v613_10 : (a613.drop 10).all (f613 10) = true := catAll _ _ 10 2 b613_10 v613_12
set_option maxRecDepth 100000 in
lemma v613_8 : (a613.drop 8).all (f613 10) = true := catAll _ _ 8 2 b613_8 v613_10
set_option maxRecDepth 100000 in
lemma v613_6 : (a613.drop 6).all (f613 10) = true := catAll _ _ 6 2 b613_6 v613_8
set_option maxRecDepth 100000 in
lemma v613_4 : (a613.drop 4).all (f613 10) = true := catAll _ _ 4 2 b613_4 v613_6
set_option maxRecDepth 100000 in
lemma v613_2 : (a613.drop 2).all (f613 10) = true := catAll _ _ 2 2 b613_2 v613_4
set_option maxRecDepth 100000 in
lemma v613_0 : (a613.drop 0).all (f613 10) = true := catAll _ _ 0 2 b613_0 v613_2
set_option maxRecDepth 100000 in
lemma checked613 : audit 2031 32723560350 11 [(32723558430,10),(32723437470,10),(32715696030,10),(511305630,10),(32723560320,9),(32220243870,10),(15270994830,9),(28360418970,9),(32723437440,8),(32723435550,8),(32715573150,8),(511182750,8),(15270993920,7),(234939278,7),(30541874972,8),(15270937486,8),(15267324800,7),(238609280,7),(238608398,7),(28360418944,8),(28360417306,8),(28360312474,8),(15270994816,8),(15270993934,8)] [943, 1455, 1711, 1839] = true := assembleAudit (by decide +kernel) (across r613 (by decide +kernel) (by change (r613.flatMap (c613 10)).all (f613 10) = true; rw [eq613]; exact v613_0))
lemma s613 (h : No 2031 25088062935 11) : No 2031 32723560350 11 := testCuts (addCut (s519 h) (addCut (s529 h) (addCut (s575 h) (addCut (s593 h) (addCut (s595 h) (addCut (s596 h) (addCut (s597 h) (addCut (s598 h) (addCut (s594 h) (addCut (s323 h) (addCut (s520 h) (addCut (s525 h) (addCut (s326 h) (addCut (s531 h) (addCut (s222 h) (addCut (s528 h) (addCut (s530 h) (addCut (s577 h) (addCut (s334 h) (addCut (s599 h) (addCut (s600 h) (addCut (s601 h) (addCut (s220 h) (addCut (s602 h) startCuts)))))))))))))))))))))))) (addStock (s604 h) (addStock (s606 h) (addStock (s609 h) (addStock (s612 h) startStocks)))) checked613
lemma s614 (h : No 2031 25088062935 11) : No 2031 33814345695 12 := testCuts (addCut (s518 h) (addCut (s613 h) startCuts)) startStocks
lemma s615 (h : No 2031 25088062935 11) : No 4095 33814345695 12 := testCuts (addCut (s322 h) startCuts) (addStock (s614 h) startStocks)
lemma s616 (h : No 2031 25088062935 11) : No 2031 44034165312 6 := plain (by decide +kernel)
lemma s617 (h : No 2031 25088062935 11) : No 2031 10750569 6 := plain (by decide +kernel)
lemma s618 (h : No 2031 25088062935 11) : No 2031 61218229881 8 := testCuts (addCut (s616 h) (addCut (s617 h) startCuts)) startStocks
lemma s620 (h : No 2031 25088062935 11) : No 714 46182173419 8 := submatrixOf (s240 h)
lemma s621 (h : No 2031 25088062935 11) : No 2031 46182173419 8 := testCuts (addCut (s616 h) (addCut (s617 h) startCuts)) (addStock (s620 h) startStocks)
lemma s622 (h : No 2031 25088062935 11) : No 2031 15470331 8 := testCuts (addCut (s617 h) startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s623 (h : No 2031 25088062935 11) : No 2031 46182173376 7 := plain (by decide +kernel)
lemma s624 (h : No 2031 25088062935 11) : No 2031 11274987 7 := reusePerm [(5,35),(3,33),(1,31),(0,30)] (s623 h)
lemma s625 (h : No 2031 25088062935 11) : No 2031 14945913 7 := reusePerm [(19,22),(7,10),(1,4)] (s624 h)
lemma s626 (h : No 2031 25088062935 11) : No 2031 62292233914 7 := plain (by decide +kernel)
lemma s627 (h : No 2031 25088062935 11) : No 2031 54774205683 7 := plain (by decide +kernel)
lemma s628 (h : No 2031 25088062935 11) : No 2031 63366234171 7 := plain (by decide +kernel)
lemma s629 (h : No 2031 25088062935 11) : No 2031 52626197617 6 := plain (by decide +kernel)
lemma s630 (h : No 2031 25088062935 11) : No 2031 60144222264 5 := plain (by decide +kernel)
lemma s631 (h : No 2031 25088062935 11) : No 2031 63366237888 7 := submatrixOf (s623 h)
lemma s632 (h : No 2031 25088062935 11) : No 2031 54774202419 6 := plain (by decide +kernel)
lemma s633 (h : No 2031 25088062935 11) : No 2031 15208122 6 := plain (by decide +kernel)
lemma s634 (h : No 2031 25088062935 11) : No 2031 44034165353 6 := submatrixOf (s616 h)
lemma s635 (h : No 2031 25088062935 11) : No 2031 45108166656 4 := plain (by decide +kernel)
lemma s636 (h : No 2031 25088062935 11) : No 2031 15466555 6 := plain (by decide +kernel)
lemma s637 (h : No 2031 25088062935 11) : No 2031 12845105 4 := plain (by decide +kernel)
lemma s638 (h : No 2031 25088062935 11) : No 2031 61218229824 6 := submatrixOf (s616 h)
lemma s639 (h : No 2031 25088062935 11) : No 2031 62292230202 6 := plain (by decide +kernel)
lemma s640 (h : No 2031 25088062935 11) : No 2031 61218226233 6 := plain (by decide +kernel)
lemma s641 (h : No 2031 25088062935 11) : No 2031 14683704 5 := plain (by decide +kernel)
lemma s642 (h : No 2031 25088062935 11) : No 1739 63366237947 10 := testCuts (addCut (s240 h) startCuts) startStocks
lemma s643 (h : No 2031 25088062935 11) : No 1769 44034165353 7 := plain (by decide +kernel)
lemma s644 (h : No 2031 25088062935 11) : No 1769 14945913 7 := plain (by decide +kernel)
lemma s645 (h : No 2031 25088062935 11) : No 1769 44034165312 6 := plain (by decide +kernel)
lemma s646 (h : No 2031 25088062935 11) : No 1769 10750569 6 := plain (by decide +kernel)
lemma s647 (h : No 2031 25088062935 11) : No 1769 52626197617 6 := plain (by decide +kernel)
lemma s648 (h : No 2031 25088062935 11) : No 1769 61218229824 6 := submatrixOf (s616 h)
lemma s649 (h : No 2031 25088062935 11) : No 1769 14683704 5 := plain (by decide +kernel)
lemma s650 (h : No 2031 25088062935 11) : No 1769 10488320 3 := plain (by decide +kernel)
lemma s651 (h : No 2031 25088062935 11) : No 1769 10750528 4 := plain (by decide +kernel)
lemma s652 (h : No 2031 25088062935 11) : No 1769 26850100825 6 := plain (by decide +kernel)
lemma s653 (h : No 2031 25088062935 11) : No 1769 61218226233 6 := plain (by decide +kernel)
lemma s654 (h : No 2031 25088062935 11) : No 1769 60144225848 5 := submatrixOf (s630 h)
lemma s655 (h : No 2031 25088062935 11) : No 1769 35442133089 4 := plain (by decide +kernel)
lemma s656 (h : No 2031 25088062935 11) : No 1769 12848241 4 := submatrixOf (s637 h)
lemma s657 (h : No 2031 25088062935 11) : No 1769 35442133056 3 := embeddedIn 35442130944 [(34,35),(22,23)] (s76 h)
lemma s658 (h : No 2031 25088062935 11) : No 1769 8652897 3 := embeddedIn 8650785 [(22,23),(18,21),(5,10),(0,9)] (s78 h)
lemma s659 (h : No 2031 25088062935 11) : No 1769 14945856 4 := submatrixOf (s651 h)
lemma s660 (h : No 2031 25088062935 11) : No 1769 42960161280 3 := submatrixOf (s650 h)
lemma s661 (h : No 2031 25088062935 11) : No 1769 10488360 3 := submatrixOf (s650 h)
lemma s662 (h : No 2031 25088062935 11) : No 1769 14683648 3 := submatrixOf (s650 h)
lemma s663 (h : No 2031 25088062935 11) : No 1769 26850100800 5 := plain (by decide +kernel)
lemma s664 (h : No 2031 25088062935 11) : No 1769 60144222264 5 := plain (by decide +kernel)
lemma s665 (h : No 2031 25088062935 11) : No 1769 52626194481 5 := plain (by decide +kernel)
lemma s666 (h : No 2031 25088062935 11) : No 1769 44034162688 4 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s667 (h : No 2031 25088062935 11) : No 1769 61218229881 9 := testCuts (addCut (s643 h) (addCut (s644 h) (addCut (s645 h) (addCut (s646 h) (addCut (s647 h) (addCut (s648 h) (addCut (s649 h) (addCut (s650 h) (addCut (s651 h) (addCut (s652 h) (addCut (s653 h) (addCut (s654 h) (addCut (s655 h) (addCut (s656 h) (addCut (s657 h) (addCut (s658 h) (addCut (s659 h) (addCut (s660 h) (addCut (s661 h) (addCut (s662 h) (addCut (s663 h) (addCut (s664 h) (addCut (s665 h) (addCut (s666 h) startCuts)))))))))))))))))))))))) startStocks
lemma s668 (h : No 2031 25088062935 11) : No 1769 63366237947 10 := testCuts (addCut (s667 h) startCuts) startStocks
lemma s669 (h : No 2031 25088062935 11) : No 1770 14945913 8 := reusePerm [(22,10),(10,5),(10,4),(22,19),(19,3),(10,7),(7,0),(5,35),(4,31),(3,33),(0,30)] (s240 h)
lemma s670 (h : No 2031 25088062935 11) : No 1770 63366237947 10 := testCuts (addCut (s669 h) startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s671 (h : No 2031 25088062935 11) : No 2031 63366237947 10 := testCuts (addCut (s618 h) (addCut (s621 h) (addCut (s622 h) (addCut (s617 h) (addCut (s623 h) (addCut (s625 h) (addCut (s624 h) (addCut (s616 h) (addCut (s626 h) (addCut (s627 h) (addCut (s628 h) (addCut (s629 h) (addCut (s630 h) (addCut (s631 h) (addCut (s632 h) (addCut (s633 h) (addCut (s634 h) (addCut (s635 h) (addCut (s636 h) (addCut (s637 h) (addCut (s638 h) (addCut (s639 h) (addCut (s640 h) (addCut (s641 h) startCuts)))))))))))))))))))))))) (addStock (s642 h) (addStock (s668 h) (addStock (s670 h) startStocks)))
set_option maxRecDepth 100000 in
lemma s672 (h : No 2031 25088062935 11) : No 2031 15445690 8 := plain (by decide +kernel)
lemma s673 (h : No 2031 25088062935 11) : No 1771 15445690 8 := reuseStock (s672 h)
lemma s674 (h : No 2031 25088062935 11) : No 1771 62292471482 9 := testCuts (addCut (s673 h) startCuts) startStocks
lemma s675 (h : No 2031 25088062935 11) : No 1771 60144455224 7 := plain (by decide +kernel)
lemma s676 (h : No 2031 25088062935 11) : No 1771 44034333289 7 := plain (by decide +kernel)
lemma s677 (h : No 2031 25088062935 11) : No 1771 61218459705 7 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s678 (h : No 2031 25088062935 11) : No 1771 61218463353 9 := testCuts (addCut (s675 h) (addCut (s676 h) (addCut (s677 h) startCuts))) startStocks
set_option maxRecDepth 100000 in
lemma s679 (h : No 2031 25088062935 11) : No 1771 46182349504 8 := plain (by decide +kernel)
lemma s680 (h : No 2031 25088062935 11) : No 1771 46182349547 9 := testCuts (addCut (s679 h) startCuts) startStocks
lemma s681 (h : No 2031 25088062935 11) : No 1771 63366237947 10 := reuseStock (s671 h)
lemma s682 (h : No 2031 25088062935 11) : No 1771 62277267130 7 := plain (by decide +kernel)
lemma s683 (h : No 2031 25088062935 11) : No 1771 46171077355 7 := plain (by decide +kernel)
lemma s684 (h : No 2031 25088062935 11) : No 1771 245499 7 := plain (by decide +kernel)
lemma s685 (h : No 2031 25088062935 11) : No 1771 46171077312 6 := plain (by decide +kernel)
lemma s686 (h : No 2031 25088062935 11) : No 1771 241338 6 := plain (by decide +kernel)
lemma s687 (h : No 2031 25088062935 11) : No 1771 178923 6 := plain (by decide +kernel)
lemma s688 (h : No 2031 25088062935 11) : No 1771 61203521145 6 := plain (by decide +kernel)
lemma s689 (h : No 2031 25088062935 11) : No 1771 54761045235 6 := plain (by decide +kernel)
lemma s690 (h : No 2031 25088062935 11) : No 1771 45097331370 5 := plain (by decide +kernel)
lemma s691 (h : No 2031 25088062935 11) : No 1771 63351013056 6 := submatrixOf (s685 h)
lemma s692 (h : No 2031 25088062935 11) : No 1771 174720 3 := submatrixOf (s259 h)
lemma s693 (h : No 2031 25088062935 11) : No 1771 45097331328 4 := embeddedIn 10737459840 [(3,33),(1,31)] (s262 h)
lemma s694 (h : No 2031 25088062935 11) : No 1771 174762 4 := submatrixOf (s262 h)
lemma s695 (h : No 2031 25088062935 11) : No 1771 28991141595 6 := plain (by decide +kernel)
lemma s696 (h : No 2031 25088062935 11) : No 1771 63351009339 5 := plain (by decide +kernel)
lemma s697 (h : No 2031 25088062935 11) : No 1771 60129771576 3 := plain (by decide +kernel)
lemma s698 (h : No 2031 25088062935 11) : No 1771 44023585385 4 := plain (by decide +kernel)
lemma s699 (h : No 2031 25088062935 11) : No 1771 37581109475 4 := plain (by decide +kernel)
lemma s700 (h : No 2031 25088062935 11) : No 1771 54761041971 4 := plain (by decide +kernel)
lemma s701 (h : No 2031 25088062935 11) : No 1771 237177 4 := plain (by decide +kernel)
lemma s702 (h : No 2031 25088062935 11) : No 1771 212211 4 := plain (by decide +kernel)
lemma s703 (h : No 2031 25088062935 11) : No 1771 60129775160 4 := plain (by decide +kernel)
lemma s704 (h : No 2031 25088062935 11) : No 1771 62277267072 4 := submatrixOf (s693 h)
lemma s705 (h : No 2031 25088062935 11) : No 1771 44023585344 3 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s706 (h : No 2031 25088062935 11) : No 1771 63351013115 9 := testCuts (addCut (s682 h) (addCut (s683 h) (addCut (s684 h) (addCut (s685 h) (addCut (s686 h) (addCut (s687 h) (addCut (s688 h) (addCut (s689 h) (addCut (s690 h) (addCut (s691 h) (addCut (s692 h) (addCut (s693 h) (addCut (s694 h) (addCut (s695 h) (addCut (s696 h) (addCut (s697 h) (addCut (s698 h) (addCut (s699 h) (addCut (s700 h) (addCut (s701 h) (addCut (s702 h) (addCut (s703 h) (addCut (s704 h) (addCut (s705 h) startCuts)))))))))))))))))))))))) startStocks
lemma s707 (h : No 2031 25088062935 11) : No 1771 15711995 9 := testCuts (addCut (s673 h) startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s708 (h : No 2031 25088062935 11) : No 1771 11451115 8 := plain (by decide +kernel)
lemma s709 (h : No 2031 25088062935 11) : No 1771 54774414579 8 := plain (by decide +kernel)
lemma s710 (h : No 2031 25088062935 11) : No 1771 63366475835 8 := plain (by decide +kernel)
lemma s711 (h : No 2031 25088062935 11) : No 1771 60144451640 6 := plain (by decide +kernel)
lemma s712 (h : No 2031 25088062935 11) : No 1771 45108341418 7 := plain (by decide +kernel)
lemma s713 (h : No 2031 25088062935 11) : No 1771 63366479552 8 := submatrixOf (s679 h)
lemma s714 (h : No 2031 25088062935 11) : No 1771 54774411315 7 := plain (by decide +kernel)
lemma s715 (h : No 2031 25088062935 11) : No 1771 15179385 7 := submatrixOf (s625 h)
lemma s716 (h : No 2031 25088062935 11) : No 1771 11184768 5 := plain (by decide +kernel)
lemma s717 (h : No 2031 25088062935 11) : No 1771 44034333248 6 := submatrixOf (s616 h)
lemma s718 (h : No 2031 25088062935 11) : No 1771 62292467770 7 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s719 (h : No 2031 25088062935 11) : No 1771 63366479611 11 := testCuts (addCut (s674 h) (addCut (s678 h) (addCut (s680 h) (addCut (s681 h) (addCut (s706 h) (addCut (s707 h) (addCut (s679 h) (addCut (s673 h) (addCut (s708 h) (addCut (s709 h) (addCut (s710 h) (addCut (s711 h) (addCut (s712 h) (addCut (s676 h) (addCut (s713 h) (addCut (s714 h) (addCut (s682 h) (addCut (s683 h) (addCut (s715 h) (addCut (s716 h) (addCut (s684 h) (addCut (s675 h) (addCut (s717 h) (addCut (s718 h) startCuts)))))))))))))))))))))))) startStocks
lemma s720 (h : No 2031 25088062935 11) : No 2031 63366479611 11 := testCuts (addCut (s671 h) startCuts) (addStock (s719 h) startStocks)
lemma s721 (h : No 2031 25088062935 11) : No 2031 67662512127 12 := testCuts (addCut (s720 h) startCuts) startStocks
lemma s722 (h : No 2031 25088062935 11) : No 4095 67662512127 12 := testCuts (addCut (s322 h) startCuts) (addStock (s721 h) startStocks)
lemma s723 (h : No 2031 25088062935 11) : No 2031 63265550010 10 := testCuts (addCut (s360 h) startCuts) startStocks
lemma s724 (h : No 2031 25088062935 11) : No 2031 715827882 7 := plain (by decide +kernel)
lemma s725 (h : No 2031 25088062935 11) : No 2031 732695275 7 := submatrixOf (s624 h)
lemma s726 (h : No 2031 25088062935 11) : No 2031 596520995 6 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s727 (h : No 2031 25088062935 11) : No 2031 732871403 9 := testCuts (addCut (s724 h) (addCut (s725 h) (addCut (s726 h) startCuts))) startStocks
lemma s728 (h : No 2031 25088062935 11) : No 2031 46903769792 9 := reusePerm [(5,35),(3,33),(1,31),(0,30)] (s727 h)
lemma s729 (h : No 2031 25088062935 11) : No 2031 46903769835 10 := testCuts (addCut (s728 h) startCuts) startStocks
lemma s730 (h : No 2031 25088062935 11) : No 2031 64356331579 10 := testCuts (addCut (s360 h) startCuts) startStocks
lemma s731 (h : No 2031 25088062935 11) : No 2031 61083749944 7 := plain (by decide +kernel)
lemma s732 (h : No 2031 25088062935 11) : No 2031 45812812458 7 := plain (by decide +kernel)
lemma s733 (h : No 2031 25088062935 11) : No 2031 63265308730 7 := plain (by decide +kernel)
lemma s734 (h : No 2031 25088062935 11) : No 2031 988286650 7 := plain (by decide +kernel)
lemma s735 (h : No 2031 25088062935 11) : No 2031 45812812416 6 := plain (by decide +kernel)
lemma s736 (h : No 2031 25088062935 11) : No 2031 954207800 6 := plain (by decide +kernel)
lemma s737 (h : No 2031 25088062935 11) : No 2031 715655850 6 := plain (by decide +kernel)
lemma s738 (h : No 2031 25088062935 11) : No 2031 63250108090 6 := plain (by decide +kernel)
lemma s739 (h : No 2031 25088062935 11) : No 2031 43631249960 5 := plain (by decide +kernel)
lemma s740 (h : No 2031 25088062935 11) : No 2031 63265312384 6 := submatrixOf (s370 h)
lemma s741 (h : No 2031 25088062935 11) : No 2031 45812809770 5 := plain (by decide +kernel)
lemma s742 (h : No 2031 25088062935 11) : No 2031 43631247360 3 := embeddedIn 42960158720 [(34,35),(30,33),(22,23),(18,21)] (s76 h)
lemma s743 (h : No 2031 25088062935 11) : No 2031 988282938 5 := plain (by decide +kernel)
lemma s744 (h : No 2031 25088062935 11) : No 2031 681576960 3 := embeddedIn 10488320 [(22,23),(10,11)] (s78 h)
lemma s745 (h : No 2031 25088062935 11) : No 2031 681574440 3 := embeddedIn 10485800 [(22,23),(5,10),(3,9)] (s78 h)
lemma s746 (h : No 2031 25088062935 11) : No 2031 43631249920 4 := plain (by decide +kernel)
lemma s747 (h : No 2031 25088062935 11) : No 2031 43631247400 4 := plain (by decide +kernel)
lemma s748 (h : No 2031 25088062935 11) : No 2031 45812809728 4 := submatrixOf (s635 h)
lemma s749 (h : No 2031 25088062935 11) : No 2031 681577000 4 := plain (by decide +kernel)
lemma s750 (h : No 2031 25088062935 11) : No 2031 954204216 4 := embeddedIn 14680120 [(18,21),(0,3)] (s637 h)
lemma s751 (h : No 2031 25088062935 11) : No 2031 715653162 4 := embeddedIn 11010090 [(5,35),(3,33),(1,31)] (s635 h)
set_option maxRecDepth 100000 in
lemma s752 (h : No 2031 25088062935 11) : No 2031 63265312442 9 := testCuts (addCut (s731 h) (addCut (s732 h) (addCut (s733 h) (addCut (s734 h) (addCut (s735 h) (addCut (s358 h) (addCut (s736 h) (addCut (s737 h) (addCut (s601 h) (addCut (s738 h) (addCut (s626 h) (addCut (s739 h) (addCut (s740 h) (addCut (s741 h) (addCut (s742 h) (addCut (s743 h) (addCut (s744 h) (addCut (s745 h) (addCut (s746 h) (addCut (s747 h) (addCut (s748 h) (addCut (s749 h) (addCut (s750 h) (addCut (s751 h) startCuts)))))))))))))))))))))))) startStocks
lemma s753 (h : No 2031 25088062935 11) : No 2031 64356093691 10 := submatrixOf (s671 h)
lemma s754 (h : No 2031 25088062935 11) : No 2031 715825194 6 := plain (by decide +kernel)
lemma s770 (h : No 2031 25088062935 11) : No 2031 241338 6 := reusePerm [(16,11),(16,10),(17,27),(16,15),(15,21),(10,5),(7,3),(11,26),(10,14),(9,20),(7,2),(5,25),(2,13),(3,19),(2,4)] (s335 h)
lemma s756 (h : No 2031 25088062935 11) : No 2031 973319866 6 := submatrixOf (s770 h)
lemma s757 (h : No 2031 25088062935 11) : No 2031 954437176 6 := submatrixOf (s736 h)
lemma s758 (h : No 2031 25088062935 11) : No 2031 715827840 5 := embeddedIn 11184768 [(22,23),(16,17),(10,11)] (s36 h)
lemma s760 (h : No 2031 25088062935 11) : No 2031 839065650 3 := plain (by decide +kernel)
lemma s761 (h : No 2031 25088062935 11) : No 2031 988524160 5 := submatrixOf (s584 h)
lemma s762 (h : No 2031 25088062935 11) : No 2031 704817834 4 := embeddedIn 174762 [(17,15),(17,26),(15,2),(13,8),(8,25),(8,11),(2,27),(2,5),(1,9)] (s541 h)
lemma s763 (h : No 2031 25088062935 11) : No 2031 973082298 4 := plain (by decide +kernel)
lemma s764 (h : No 2031 25088062935 11) : No 2031 681740840 4 := submatrixOf (s749 h)
lemma s765 (h : No 2031 25088062935 11) : No 2031 954433592 4 := submatrixOf (s750 h)
set_option maxRecDepth 100000 in
lemma s766 (h : No 2031 25088062935 11) : No 2031 988524218 9 := testCuts (addCut (s724 h) (addCut (s356 h) (addCut (s734 h) (addCut (s672 h) (addCut (s754 h) (addCut (s736 h) (addCut (s737 h) (addCut (s756 h) (addCut (s757 h) (addCut (s758 h) (addCut (s744 h) (addCut (s743 h) (addCut (s745 h) (addCut (s749 h) (addCut (s750 h) (addCut (s751 h) (addCut (s580 h) (addCut (s759 h) (addCut (s760 h) (addCut (s761 h) (addCut (s762 h) (addCut (s763 h) (addCut (s764 h) (addCut (s765 h) startCuts)))))))))))))))))))))))) startStocks
lemma s767 (h : No 2031 25088062935 11) : No 2031 1005567739 10 := testCuts (addCut (s766 h) startCuts) startStocks
lemma s768 (h : No 2031 25088062935 11) : No 2031 55630049331 9 := reusePerm [(30,33),(24,27),(18,21),(12,15),(0,3)] (s360 h)
lemma s769 (h : No 2031 25088062935 11) : No 2031 62174531193 9 := reusePerm [(17,29),(16,28),(15,27),(12,24)] (s678 h)
lemma s755 (h : No 2031 25088062935 11) : No 2031 46892497600 6 := embeddedIn 46171077312 [(5,3),(5,1),(3,35),(3,16),(1,33),(1,10),(5,31),(4,30),(3,12),(1,6)] (s770 h)
lemma s771 (h : No 2031 25088062935 11) : No 2031 63250345658 7 := testCuts (addCut (s770 h) startCuts) startStocks
lemma s772 (h : No 2031 25088062935 11) : No 2031 990101243 7 := testCuts (addCut (s770 h) startCuts) startStocks
lemma s773 (h : No 2031 25088062935 11) : No 2031 55616679987 6 := plain (by decide +kernel)
lemma s774 (h : No 2031 25088062935 11) : No 2031 62159588985 6 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s775 (h : No 2031 25088062935 11) : No 2031 64340868859 9 := testCuts (addCut (s771 h) (addCut (s772 h) (addCut (s755 h) (addCut (s773 h) (addCut (s774 h) startCuts))))) startStocks
lemma s776 (h : No 2031 25088062935 11) : No 2031 62174764665 9 := submatrixOf (s769 h)
lemma s777 (h : No 2031 25088062935 11) : No 2031 55630052595 9 := submatrixOf (s768 h)
lemma s778 (h : No 2031 25088062935 11) : No 2031 45812984490 8 := plain (by decide +kernel)
lemma s779 (h : No 2031 25088062935 11) : No 2031 64356335296 9 := submatrixOf (s728 h)
lemma s780 (h : No 2031 25088062935 11) : No 2031 46903767083 8 := plain (by decide +kernel)
lemma s781 (h : No 2031 25088062935 11) : No 2031 46903593707 8 := submatrixOf (s621 h)
lemma s782 (h : No 2031 25088062935 11) : No 2031 44722031168 6 := submatrixOf (s616 h)
lemma s783 (h : No 2031 25088062935 11) : No 2031 64356089915 8 := plain (by decide +kernel)
abbrev r784 := starting 2031 64356335355 12 [(63265550010,11),(46903769835,11),(64356331579,11),(64356093691,11),(63366479611,12),(1005567739,11),(46903769792,10),(63265546298,10),(55630049331,10),(63265312442,10),(62174531193,10),(988524218,10),(732871403,10),(64340868859,10),(62174764665,10),(55630052595,10),(45812984490,9),(64356335296,10),(46903767083,9),(45812981760,7),(46903593707,9),(44722031168,7),(64356089915,9),(61083746360,7)] []
abbrev f784 := testF 64356335355 (packedGuard 24)
abbrev c784 := kidsL 64356335355 (pairsMask 64356335355) (packedGuard 24)
abbrev a784 := r784.flatMap (c784 11)
set_option maxRecDepth 100000 in
lemma z784ax0 : win a784 (f784 11) 0 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z784ax1 : win a784 (f784 11) 1 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z784ax2 : win a784 (f784 11) 2 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z784ax3 : win a784 (f784 11) 3 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z784ax4 : win a784 (f784 11) 4 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z784ax5 : win a784 (f784 11) 5 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z784ax6 : win a784 (f784 11) 6 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z784ax7 : win a784 (f784 11) 7 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z784ax8 : win a784 (f784 11) 8 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z784ax9 : win a784 (f784 11) 9 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z784ax10 : win a784 (f784 11) 10 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z784ax11 : win a784 (f784 11) 11 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z784ax12 : win a784 (f784 11) 12 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z784ax13 : win a784 (f784 11) 13 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u784a : (a784.drop 0).all (f784 11) = true := (catAll a784 (f784 11) 0 1 z784ax0 (catAll a784 (f784 11) 1 1 z784ax1 (catAll a784 (f784 11) 2 1 z784ax2 (catAll a784 (f784 11) 3 1 z784ax3 (catAll a784 (f784 11) 4 1 z784ax4 (catAll a784 (f784 11) 5 1 z784ax5 (catAll a784 (f784 11) 6 1 z784ax6 (catAll a784 (f784 11) 7 1 z784ax7 (catAll a784 (f784 11) 8 1 z784ax8 (catAll a784 (f784 11) 9 1 z784ax9 (catAll a784 (f784 11) 10 1 z784ax10 (catAll a784 (f784 11) 11 1 z784ax11 (catAll a784 (f784 11) 12 1 z784ax12 (catAll a784 (f784 11) 13 1 z784ax13 (by decide +kernel)))))))))))))))
set_option maxRecDepth 100000 in
lemma checked784 : audit 2031 64356335355 12 [(63265550010,11),(46903769835,11),(64356331579,11),(64356093691,11),(63366479611,12),(1005567739,11),(46903769792,10),(63265546298,10),(55630049331,10),(63265312442,10),(62174531193,10),(988524218,10),(732871403,10),(64340868859,10),(62174764665,10),(55630052595,10),(45812984490,9),(64356335296,10),(46903767083,9),(45812981760,7),(46903593707,9),(44722031168,7),(64356089915,9),(61083746360,7)] [] = true := assembleAudit (by decide +kernel) (across r784 (by decide +kernel) u784a)
lemma s784 (h : No 2031 25088062935 11) : No 2031 64356335355 12 := testCuts (addCut (s723 h) (addCut (s729 h) (addCut (s730 h) (addCut (s753 h) (addCut (s720 h) (addCut (s767 h) (addCut (s728 h) (addCut (s360 h) (addCut (s768 h) (addCut (s752 h) (addCut (s769 h) (addCut (s766 h) (addCut (s727 h) (addCut (s775 h) (addCut (s776 h) (addCut (s777 h) (addCut (s778 h) (addCut (s779 h) (addCut (s780 h) (addCut (s357 h) (addCut (s781 h) (addCut (s782 h) (addCut (s783 h) (addCut (s358 h) startCuts)))))))))))))))))))))))) startStocks checked784
lemma s785 (h : No 2031 25088062935 11) : No 2031 68719476735 13 := testCuts (addCut (s784 h) startCuts) startStocks
lemma s786 (h : No 2031 25088062935 11) : No 4095 68719476735 13 := testCuts (addCut (s615 h) (addCut (s722 h) startCuts)) (addStock (s785 h) startStocks)
end PEqualNP.Outside.L_meta_134515_aux.Certificate
namespace PEqualNP.Outside.L_meta_134515_aux
open PEqualNP.Outside.L_meta_134515_aux.Certificate PEqualNP.Outside.L_meta_134515_aux.Compact in
theorem archivedPart : (∃ P : Nat → Finset Nat → Prop,
  (∀ s, 3227001107 ∈ s → P 0 s) ∧
  (∀ j s, P j s → P (j+1) s) ∧
  (∀ j s a v z, a ∈ s → v ∈ s → a ≠ v → z ≠ 0 → z ≠ 25088062935 →
    (z = a &&& v ∨ z = a ||| v) → P j (insert z s) → P (j+1) s) ∧
  (∀ j s a, a ∈ s → 25088062935 ^^^ a ≠ 0 → 25088062935 ^^^ a ≠ 25088062935 →
    P j (insert (25088062935 ^^^ a) s) → P (j+1) s) ∧ ¬P 11 ([23,1472,94208,6029312,1090785345,2181570690,4363141380,17452565520,24696061952] : List Nat).toFinset) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11825324827 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  intro a0
  have h : No 2031 25088062935 11 := link518.mp a0
  intro C hf _ rep
  by_contra! small
  apply PEqualNP.Outside.L_meta_134515_aux.Lanes.refute_core
    (PEqualNP.Outside.L_meta_134515_aux.Compact.finish (PEqualNP.Outside.L_meta_134515_aux.Certificate.s786 h)) C _ (by omega) rep
  intro g hg
  exact hf g hg
end PEqualNP.Outside.L_meta_134515_aux

namespace PEqualNP.Outside.L_meta_134515_aux.Lanes
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem restrictedGate {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ)
    (g : Gate) (hg : okGateN g) (hinv : ∀ i ∈ g.inputs, inAvailM CELL_FULL av (beh W i)) :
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
  change ∀ i ∈ inputs, _ at hinv
  match inputs, hlen, hinv with
  | [], _, hinv =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _, hinv =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i (by simp)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i (by simp)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i (by simp) with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _, hinv =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i (by simp) with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j (by simp)
            · rcases hinv j (by simp) with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i (by simp)
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j (by simp)
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i (by simp) with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j (by simp)
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j (by simp) with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i (by simp)
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j (by simp)
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i (by simp) with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h, hinv => simp at h
theorem restrictedBuild (ws : List Nat) (t : Nat) (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (uses : ∀ g ∈ gs, ∀ i ∈ g.inputs, i < 12 → i ∈ ws)
    (ht0 : t ≠ 0) (ht1 : t ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, (12 ≤ i ∨ i ∈ ws) → inAvailM CELL_FULL av (beh W i)) → ∀ o, (12 ≤ o ∨ o ∈ ws) → beh (stepAll gs W) o = t →
      build (bopM CELL_FULL) (uopM CELL_FULL) t gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o hallow ho
    rcases (ho ▸ hinv o hallow) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o hallow ho
    obtain ⟨z, hz, hbz⟩ := restrictedGate hl hN av g (hg g (by simp)) (fun i hi => hinv i (by by_cases h : i < 12; exact Or.inr (uses g (by simp) i hi h); exact Or.inl (by omega)))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, (12 ≤ i ∨ i ∈ ws) → inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i ok; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i ok
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (fun g hg => uses g (List.mem_cons_of_mem _ hg)) (L + 1) _ av hl' hN' hinv' o hallow ho)
    · have hinv' : ∀ i, (12 ≤ i ∨ i ∈ ws) → inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i ok; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i ok with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (fun g hg => uses g (List.mem_cons_of_mem _ hg)) (L + 1) _ (insert z av) hl' hN' hinv' o hallow ho⟩)
    · have hinv' : ∀ i, (12 ≤ i ∨ i ∈ ws) → inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i ok; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i ok with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (fun g hg => uses g (List.mem_cons_of_mem _ hg)) (L + 1) _ (insert z av) hl' hN' hinv' o hallow ho⟩)
end PEqualNP.Outside.L_meta_134515_aux.Lanes
namespace PEqualNP.Outside.L_meta_134515_aux.Certificate
open PEqualNP.Outside.L_meta_134515_aux.Lanes PEqualNP.Outside.L_meta_134515_aux.Banked PEqualNP.Outside.L_meta_134515_aux.Compact PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def circuitBound (t m : Nat) (ws : List Nat) (k : Nat) : Prop :=
  ∀ C : Circuit, FanInTwo C → PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
    ((C.output < 12 → C.output ∈ ws) ∧ (∀ g ∈ C.gates, ∀ i ∈ g.inputs, i < 12 → i ∈ ws)) →
    (∀ r c : Fin 6, m.testBit (6*r.val+c.val) = true →
      C.eval (PEqualNP.Represents.oneEach r c) = t.testBit (6*r.val+c.val)) → k ≤ C.size

theorem outputMask {C : Circuit} {m t : Nat} (hm : m &&& CELL_FULL = m)
    (agrees : ∀ r c : Fin 6, m.testBit (6*r.val+c.val) = true →
      C.eval (PEqualNP.Represents.oneEach r c) = t.testBit (6*r.val+c.val)) :
    beh (stepAll C.gates X_FULL) C.output &&& m = t &&& m := by
  have encOut : beh (stepAll C.gates X_FULL) C.output =
      enc (allCells.map (fun p => C.eval (oneRow p))) := by
    rw [beh, stepAll_eq, X_FULL, List.map_map, List.map_map]; rfl
  rw [encOut]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  cases sel : m.testBit i with
  | false => simp
  | true =>
    have cf := congrArg (fun w : Nat => w.testBit i) hm
    simp only [Nat.testBit_and, testBit_CELL, sel, Bool.true_and] at cf
    have hi : i < 36 := of_decide_eq_true cf
    have len : allCells.length = 36 := by decide
    have hi' : i < allCells.length := by omega
    have indices : ∀ j : Fin 36, 6 * (allCells.getD j.val (0,0)).1.val + (allCells.getD j.val (0,0)).2.val = j.val := by decide +kernel
    have id := indices ⟨i,hi⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',Option.getD_some] at id
    have val := agrees allCells[i].1 allCells[i].2 (id ▸ sel)
    rw [id] at val
    simpa only [Bool.and_true,testBit_enc,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi',Option.map_some,Option.getD_some,oneRow] using val

theorem bound_of_No {b m k : Nat} {ws : List Nat}
    (hm : m &&& CELL_FULL = m) (hp : TARGET_FULL &&& m ≠ 0 ∧ TARGET_FULL &&& m ≠ m)
    (covers : ∀ i ∈ ws, beh X_FULL i &&& m = 0 ∨ beh X_FULL i &&& m = m ∨ beh X_FULL i &&& m ∈ stock (bank b) m)
    (hn : No b m k) : circuitBound TARGET_FULL m ws (k+1) := by
  intro C fan _ allow agrees
  by_contra bad
  have hlen : C.gates.length ≤ k := by change ¬k+1 ≤ C.gates.length at bad; omega
  let z := beh (stepAll C.gates X_FULL) C.output
  have eq : z &&& m = TARGET_FULL &&& m := outputMask hm agrees
  have z0 : z ≠ 0 := by intro hz; rw [hz,Nat.zero_and] at eq; exact hp.1 eq.symm
  have z1 : z ≠ CELL_FULL := by intro hz; rw [hz,Nat.and_comm,hm] at eq; exact hp.2 eq.symm
  let av := (ws.map (beh X_FULL)).toFinset
  have init : ∀ i, (12 ≤ i ∨ i ∈ ws) → inAvailM CELL_FULL av (beh X_FULL i) := by
    intro i hi
    rcases hi with h | h
    · exact Or.inl (beh_beyond hX_wlen h)
    · exact Or.inr (Or.inr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,h,rfl⟩)))
  have ho : 12 ≤ C.output ∨ C.output ∈ ws := by
    by_cases h : C.output < 12
    · exact Or.inr (allow.1 h)
    · exact Or.inl (by omega)
  have run := restrictedBuild ws z C.gates fan allow.2 z0 z1 12 X_FULL av hX_wlen hX_len init C.output ho rfl
  obtain ⟨zs,hzs,s,hsub,tr⟩ := compress_trace run
  obtain ⟨j,hj,subrun⟩ := liveTrace_proj_submat hm (eq ▸ hp.1) (eq ▸ hp.2) zs s (stock (bank b) m) tr (by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hsub ha))
    exact covers i hi)
  rw [eq] at subrun
  exact hn (build_mono subrun (by omega))

open PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Represents

def wireOK (ws : List Nat) (n i : Nat) : Prop := i < 12+n ∧ (i < 12 → i ∈ ws)
def gateListOK (ws : List Nat) (gs : List Gate) : Prop :=
  FanInTwo ⟨gs,0⟩ ∧ ReadsBack 12 ⟨gs,0⟩ ∧ ∀ g ∈ gs, ∀ i ∈ g.inputs, i < 12 → i ∈ ws

theorem appendOK {ws : List Nat} {gs : List Gate} {g : Gate} (hg : gateListOK ws gs)
    (hf : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hi : ∀ i ∈ g.inputs, wireOK ws gs.length i) : gateListOK ws (gs++[g]) := by
  refine ⟨?_,?_,?_⟩
  · intro v hv
    change v ∈ gs++[g] at hv
    rcases List.mem_append.mp hv with h|h
    · exact hg.1 v h
    · simpa [(List.mem_singleton.mp h)] using hf
  · intro j hj i h
    change j < (gs++[g]).length at hj
    change i ∈ ((gs++[g]).getD j _).inputs at h
    by_cases old : j < gs.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left old] at h
      exact hg.2.1 j old i h
    · have ej : j = gs.length := by simp at hj; omega
      subst j
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right] at h
      exact (hi i h).1
  · intro v hv i h small
    rcases List.mem_append.mp hv with old|last
    · exact hg.2.2 v old i h small
    · exact (hi i (List.mem_singleton.mp last ▸ h)).2 small

def wireValue (gs : List Gate) (i : Nat) (r c : Fin 6) : Bool :=
  (Circuit.mk gs i).eval (oneEach r c)
def wireRep (m : Nat) (ws : List Nat) (gs : List Gate) (w : Nat) : Prop :=
  ∃ i, wireOK ws gs.length i ∧ ∀ r c : Fin 6, m.testBit (6*r.val+c.val) = true →
    wireValue gs i r c = w.testBit (6*r.val+c.val)

theorem wireLen (gs : List Gate) (x : List Bool) :
    ((Circuit.mk gs 0).wires x).length = x.length+gs.length := by
  induction gs generalizing x with
  | nil => simp [Circuit.wires]
  | cons a gs ih =>
    change ((Circuit.mk gs 0).wires (x++[_])).length = _
    rw [ih]
    simp
    omega

theorem appendValue (gs : List Gate) (g : Gate) (r c : Fin 6) :
    ((Circuit.mk (gs++[g]) 0).wires (oneEach r c)) =
      ((Circuit.mk gs 0).wires (oneEach r c)) ++ [g.op.eval (g.inputs.map (fun i => wireValue gs i r c))] := by
  simp [Circuit.wires,List.foldl_append,wireValue,Circuit.eval]

theorem extendOld {m ws gs w} (h : wireRep m ws gs w) (g : Gate) : wireRep m ws (gs++[g]) w := by
  obtain ⟨i,hi,v⟩ := h
  refine ⟨i,⟨?_,hi.2⟩,?_⟩
  · have := hi.1; simp; omega
  · intro r c sel
    change ((Circuit.mk (gs++[g]) 0).wires (oneEach r c)).getD i false = _
    rw [appendValue]
    have len : i < ((Circuit.mk gs 0).wires (oneEach r c)).length := by
      rw [wireLen]; simpa [oneEach] using hi.1
    have val := v r c sel
    change ((Circuit.mk gs 0).wires (oneEach r c)).getD i false = _ at val
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left len] using val

theorem extendNew {m ws gs z} (g : Gate)
    (h : ∀ r c : Fin 6, m.testBit (6*r.val+c.val) = true →
      g.op.eval (g.inputs.map (fun i => wireValue gs i r c)) = z.testBit (6*r.val+c.val)) :
    wireRep m ws (gs++[g]) z := by
  refine ⟨12+gs.length,⟨by simp,by omega⟩,?_⟩
  intro r c sel
  change ((Circuit.mk (gs++[g]) 0).wires (oneEach r c)).getD _ false = _
  rw [appendValue]
  have len : ((Circuit.mk gs 0).wires (oneEach r c)).length = 12+gs.length := by simp [wireLen,oneEach]
  simpa [List.getD_eq_getElem?_getD,List.getElem?_append_right (show ((Circuit.mk gs 0).wires (oneEach r c)).length ≤ 12+gs.length from len.le),len] using h r c sel

theorem realizeBuild {m goal : Nat} {ws : List Nat} {k : Nat} {av : Finset Nat} {gs : List Gate}
    (run : build (bopM m) (uopM m) goal k av)
    (ok : gateListOK ws gs) (stocked : ∀ w ∈ av, wireRep m ws gs w) :
    ∃ ys : List Gate, gateListOK ws ys ∧ wireRep m ws ys goal ∧ ys.length ≤ gs.length+k := by
  induction k generalizing av gs with
  | zero => exact ⟨gs,ok,stocked _ run,by simp⟩
  | succ k ih =>
    rcases run with skip|⟨a,ha,b,hb,_,z,hz,next⟩|⟨a,ha,z,hz,next⟩
    · obtain ⟨ys,ysok,rep,sz⟩ := ih skip ok stocked
      exact ⟨ys,ysok,rep,by omega⟩
    · obtain ⟨i,hi,vi⟩ := stocked a ha
      obtain ⟨j,hj,vj⟩ := stocked b hb
      have ops : z = a &&& b ∨ z = a ||| b := by
        have := (Finset.mem_filter.mp hz).1
        simpa using this
      have go (g : Gate) (hg : gateListOK ws (gs++[g])) (rep : wireRep m ws (gs++[g]) z) :
          ∃ ys : List Gate, gateListOK ws ys ∧ wireRep m ws ys goal ∧ ys.length ≤ gs.length+(k+1) := by
        obtain ⟨ys,yok,yrep,sz⟩ := ih next hg (fun w hw => by
          rcases Finset.mem_insert.mp hw with rfl|h
          · exact rep
          · exact extendOld (stocked _ h) _)
        exact ⟨ys,yok,yrep,by simp at sz; omega⟩
      have inp : ∀ x ∈ [i,j], wireOK ws gs.length x := by simpa using And.intro hi hj
      rcases ops with rfl|rfl
      · let g : Gate := ⟨.and,[i,j]⟩
        apply go g (appendOK ok (by simp [g]) inp)
        apply extendNew
        intro r c sel
        simp [g,GateOp.eval,vi r c sel,vj r c sel,Nat.testBit_and]
      · let g : Gate := ⟨.or,[i,j]⟩
        apply go g (appendOK ok (by simp [g]) inp)
        apply extendNew
        intro r c sel
        simp [g,GateOp.eval,vi r c sel,vj r c sel,Nat.testBit_or]
    · obtain ⟨i,hi,vi⟩ := stocked a ha
      have ez : z = m ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      let g : Gate := ⟨.not,[i]⟩
      have hg : gateListOK ws (gs++[g]) := appendOK ok (by simp [g]) (by simpa [g] using hi)
      have rep : wireRep m ws (gs++[g]) z := by
        apply extendNew
        intro r c sel
        simp [g,ez,GateOp.eval,vi r c sel,Nat.testBit_xor,sel]
      obtain ⟨ys,yok,yrep,sz⟩ := ih next hg (fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl|h
        · exact rep
        · exact extendOld (stocked _ h) _)
      exact ⟨ys,yok,yrep,by simp at sz; omega⟩

theorem no_of_bound {m b k : Nat} {ws : List Nat}
    (supply : ∀ w ∈ stock (bank b) m, ∃ i : Fin 12, i.val ∈ ws ∧ ∀ r c : Fin 6, m.testBit (6*r.val+c.val) = true →
      wireValue [] i r c = w.testBit (6*r.val+c.val))
    (bound : circuitBound TARGET_FULL m ws (k+1)) : No b m k := by
  intro run
  have initial : gateListOK ws [] := by
    simp [gateListOK, FanInTwo, ReadsBack]
  obtain ⟨ys,good,⟨out,ho,v⟩,sz⟩ := realizeBuild run initial (fun w hw => by
    obtain ⟨i,hws,val⟩ := supply w hw
    exact ⟨i.val,⟨i.isLt,fun _ => hws⟩,val⟩)
  let C : Circuit := ⟨ys,out⟩
  have floor := bound C good.1 good.2.1 ⟨ho.2, good.2.2⟩ (fun r c cell => by
    simpa [Nat.testBit_and,cell,wireValue,C] using v r c cell)
  change k+1 ≤ ys.length at floor
  simp at sz
  omega

end PEqualNP.Outside.L_meta_134515_aux.Certificate
open PEqualNP.Outside.L_meta_134515_aux.Certificate PEqualNP.Outside.L_meta_134515_aux.Compact PEqualNP.Outside.L_meta_134515_aux.Lanes PEqualNP.Outside.L_meta_134515_aux.Banked in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_134515 :
  let lower (t : Nat) : Prop :=
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
      PEqualNP.Represents.Represents (fun (r c : Fin 6) => Nat.testBit t (6 * r.val + c.val)) C →
      14 ≤ C.size
  let allowed (ws : List Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) : Prop :=
    (C.output < 12 → C.output ∈ ws) ∧
    (∀ g ∈ C.gates, ∀ i ∈ g.inputs, i < 12 → i ∈ ws)
  let agrees (t m : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) : Prop :=
    ∀ r c : Fin 6, Nat.testBit m (6 * r.val + c.val) = true →
      C.eval (PEqualNP.Represents.oneEach r c) = Nat.testBit t (6 * r.val + c.val)
  let bound (t m : Nat) (ws : List Nat) (k : Nat) : Prop :=
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
      allowed ws C → agrees t m C → k ≤ C.size
  bound 11825324827 25088062935 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10] 12 →
  lower 11825324827 := by
  dsimp only
  intro h
  apply PEqualNP.Outside.L_meta_134515_aux.archivedPart
  exact link518.mpr (no_of_bound (by decide +kernel) h)
