import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134507_aux.Lanes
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
def boxPos : List Nat := [0, 13, 15, 18, 19, 21, 22, 27, 28]
def boxNeg : List Nat := [1, 3, 4, 5, 12, 16, 17, 23, 24, 25, 29]
def lineMask : Nat := (Nat.lor (Nat.shiftLeft 0x40080100 58) 0x80100200400801)
def highMask : Nat := (Nat.lor (Nat.shiftLeft 0x10020040080 58) 0x40080100200400)
def lowMask : Nat := (Nat.lor (Nat.shiftLeft 0xffdffbff7f 58) 0x3bff7feffdffbff)
def colsHit (a : Nat) : Nat :=
  let a := a ||| (a >>> 11)
  let a := a ||| (a >>> 22)
  let a := a ||| (a >>> 44)
  let a := a ||| (a >>> 88)
  a &&& 2047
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
    let row := rc.log2 / 11
    let col := cc.log2
    let marked := lineMask <<< col
    let u := ((a.ex &&& marked).log2 / 11)
    let v := ((b.ex &&& marked).log2 / 11)
    let shift := row * 11
    let l := ((a.ex >>> shift) &&& 2047).log2
    let j := ((b.ex >>> shift) &&& 2047).log2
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
  if M != 1005563963 || target != 409772033 || ws.length != k+1 then true else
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
def boxPos : List Nat := [0, 13, 15, 18, 19, 21, 22, 27, 28, 31]
def boxNeg : List Nat := [1, 3, 4, 5, 12, 16, 17, 23, 24, 25, 29, 30, 33, 34, 35]
def lineMask : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80010 58) 0x800100020004) 58) 0x200040008001)
def highMask : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x200040008 58) 0x400080010002) 58) 0x100020004000)
def lowMask : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fffbfff7 58) 0x3ffbfff7ffefffd) 58) 0x3ffefffdfffbfff)
def colsHit (a : Nat) : Nat :=
  let a := a ||| (a >>> 15)
  let a := a ||| (a >>> 30)
  let a := a ||| (a >>> 60)
  let a := a ||| (a >>> 120)
  a &&& 32767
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
    let row := rc.log2 / 15
    let col := cc.log2
    let marked := lineMask <<< col
    let u := ((a.ex &&& marked).log2 / 15)
    let v := ((b.ex &&& marked).log2 / 15)
    let shift := row * 15
    let l := ((a.ex >>> shift) &&& 32767).log2
    let j := ((b.ex >>> shift) &&& 32767).log2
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
  if M != 64356331579 || target != 2557255681 || ws.length != k+1 then true else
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
def rectAllows (M target mask k : Nat) (ws : List W) : Bool :=
  if M == 1005563963 then BoxMask0.rectAllows M target mask k ws else if M == 64356331579 then BoxMask1.rectAllows M target mask k ws else true
theorem rectAllows_sound {M target mask k : Nat} {zs : List Nat} {ws : List W}
    (nd : (ws.map W.tt).Nodup) (tr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (len : zs.length ≤ k) : rectAllows M target mask k ws = true := by
  unfold rectAllows
  split
  · exact BoxMask0.rectAllows_sound nd tr len
  split
  · exact BoxMask1.rectAllows_sound nd tr len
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
def TARGET_FULL : ℕ := 6852223361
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
lemma hGOAL_eq : enc (allCells.map (fun p => (6852223361 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
theorem refute_core {k : Nat} (main_refute : SubRefute 68719476735 k) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ k)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (6852223361 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
end PEqualNP.Outside.L_meta_134507_aux.Lanes
namespace PEqualNP.Outside.L_meta_134507_aux.Lanes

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

end PEqualNP.Outside.L_meta_134507_aux.Lanes

namespace PEqualNP.Outside.L_meta_134507_aux.Banked
open PEqualNP.Outside.L_meta_134507_aux.Lanes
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
end PEqualNP.Outside.L_meta_134507_aux.Banked
namespace PEqualNP.Outside.L_meta_134507_aux.Compact
open PEqualNP.Outside.L_meta_134507_aux.Lanes
open PEqualNP.Outside.L_meta_134507_aux.Banked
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
end PEqualNP.Outside.L_meta_134507_aux.Compact
namespace PEqualNP.Outside.L_meta_134507_aux.Lanes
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
end PEqualNP.Outside.L_meta_134507_aux.Lanes
namespace PEqualNP.Outside.L_meta_134507_aux.Compact
open PEqualNP.Outside.L_meta_134507_aux.Lanes PEqualNP.Outside.L_meta_134507_aux.Banked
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
end PEqualNP.Outside.L_meta_134507_aux.Compact
namespace PEqualNP.Outside.L_meta_134507_aux.Compact
open PEqualNP.Outside.L_meta_134507_aux.Lanes PEqualNP.Outside.L_meta_134507_aux.Banked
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
end PEqualNP.Outside.L_meta_134507_aux.Compact
namespace PEqualNP.Outside.L_meta_134507_aux.Construction
def upperCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [3, 2]⟩,
      ⟨.or, [9, 7]⟩,
      ⟨.and, [12, 13]⟩,
      ⟨.or, [5, 1]⟩,
      ⟨.or, [8, 7]⟩,
      ⟨.and, [15, 16]⟩,
      ⟨.or, [4, 3]⟩,
      ⟨.or, [10, 9]⟩,
      ⟨.and, [18, 19]⟩,
      ⟨.or, [3, 0]⟩,
      ⟨.and, [21, 6]⟩,
      ⟨.or, [14, 17]⟩,
      ⟨.or, [23, 20]⟩,
      ⟨.or, [24, 22]⟩], 25⟩
theorem upperFan : PEqualNP.MetaComplexity.FanInTwo upperCircuit := by
  intro g hg
  simp only [upperCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩
theorem upperBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 upperCircuit := by
  decide +kernel
theorem upperSize : upperCircuit.size ≤ 14 := by
  decide +kernel
theorem upperRep : PEqualNP.Represents.Represents
    (fun (i j : Fin 6) => Nat.testBit 6852223361 (6 * i.val + j.val)) upperCircuit := by
  decide +kernel
theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    C.size ≤ 14 ∧
    PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6852223361 (6 * i.val + j.val)) C :=
  ⟨upperCircuit, upperFan, upperBack, upperSize, upperRep⟩
end PEqualNP.Outside.L_meta_134507_aux.Construction
namespace PEqualNP.Outside.L_meta_134507_aux.Certificate
open PEqualNP.Outside.L_meta_134507_aux.Lanes PEqualNP.Outside.L_meta_134507_aux.Banked PEqualNP.Outside.L_meta_134507_aux.Compact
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
theorem fiveParts {ss : List St} {f : St → Bool} {i : Nat} (a b c d e : Nat)
    (p : win ss f i a := by decide +kernel)
    (q : win ss f (i+a) b := by decide +kernel)
    (r : win ss f (i+a+b) c := by decide +kernel)
    (s : win ss f (i+a+b+c) d := by decide +kernel)
    (t : win ss f (i+a+b+c+d) e := by decide +kernel) :
    win ss f i (a+(b+(c+(d+e)))) :=
  joinRange a _ p (joinRange b _ q (joinRange c _ r (joinRange d e s t)))
theorem prependWin {ss : List St} {f : St → Bool} {i : Nat} (w : Nat)
    (t : (ss.drop (i+w)).all f = true) (h : win ss f i w := by decide +kernel) :
    (ss.drop i).all f = true := joinWin w h t
theorem fourWin {ss : List St} {f : St → Bool} {i : Nat} (w : Nat)
    (t : (ss.drop (i+w+w+w+w)).all f = true)
    (a : win ss f i w := by decide +kernel) (b : win ss f (i+w) w := by decide +kernel)
    (c : win ss f (i+w+w) w := by decide +kernel) (d : win ss f (i+w+w+w) w := by decide +kernel) :
    (ss.drop i).all f = true :=
  joinWin w a (joinWin w b (joinWin w c (joinWin w d t)))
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
theorem link1060 : (∃ P : Nat → Finset Nat → Prop,
  (∀ s, 2557255681 ∈ s → P 0 s) ∧
  (∀ j s, P j s → P (j+1) s) ∧
  (∀ j s a v z, a ∈ s → v ∈ s → a ≠ v → z ≠ 0 → z ≠ 64356331579 →
    (z = a &&& v ∨ z = a ||| v) → P j (insert z s) → P (j+1) s) ∧
  (∀ j s a, a ∈ s → 64356331579 ^^^ a ≠ 0 → 64356331579 ^^^ a ≠ 64356331579 →
    P j (insert (64356331579 ^^^ a) s) → P (j+1) s) ∧ ¬P 11 ([59,241664,15466496,989855744,1090785281,2181570562,8726282248,17452564496,63350767616] : List Nat).toFinset) ↔ No 1789 64356331579 11 := by
  change invariantBound 64356331579 2557255681 11 (([59,241664,15466496,989855744,1090785281,2181570562,8726282248,17452564496,63350767616] : List Nat).toFinset) ↔ No 1789 64356331579 11
  have eq : (([59,241664,15466496,989855744,1090785281,2181570562,8726282248,17452564496,63350767616] : List Nat).toFinset) = stock (bank 1789) 64356331579 := by decide +kernel
  rw [eq]
  exact invariant_iff 64356331579 2557255681 11 _
lemma s109 : No 4095 419532825 5 := plain (by decide +kernel)
lemma s46 : No 4095 391905303 5 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s60 : No 4095 869216307 7 := plain (by decide +kernel)
lemma s61 : No 4095 391999511 7 := reusePerm [(26,29),(20,23),(14,17),(2,5)] s60
lemma s185 : No 1269 10907811840 4 := plain (by decide +kernel)
lemma s186 : No 1269 153354249 4 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s187 : No 1269 11998593035 8 := testCuts (addCut s185 (addCut s186 startCuts)) startStocks
lemma s188 : No 2805 20724842515 8 := reusePerm [(33,34),(27,28),(21,22),(3,4)] s187
lemma s68 : No 4095 184595147 6 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s69 : No 4095 251720640 6 := plain (by decide +kernel)
lemma s70 : No 4095 62415 6 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s71 : No 4095 234939278 6 := plain (by decide +kernel)
lemma s72 : No 4095 45771 5 := plain (by decide +kernel)
lemma s73 : No 4095 234939264 5 := plain (by decide +kernel)
lemma s74 : No 4095 184594443 5 := plain (by decide +kernel)
lemma s75 : No 4095 29127 5 := plain (by decide +kernel)
lemma s76 : No 4095 218157901 5 := plain (by decide +kernel)
lemma s77 : No 4095 251659215 5 := plain (by decide +kernel)
lemma s78 : No 4095 117469639 5 := submatrixOf s75
lemma s79 : No 4095 251719695 5 := submatrixOf s74
lemma s80 : No 4095 54093 4 := plain (by decide +kernel)
lemma s81 : No 4095 184595136 4 := plain (by decide +kernel)
lemma s82 : No 4095 218104653 4 := plain (by decide +kernel)
lemma s83 : No 4095 184550091 4 := plain (by decide +kernel)
lemma s84 : No 4095 58254 4 := plain (by decide +kernel)
lemma s85 : No 4095 201327360 2 := plain (by decide +kernel)
lemma s86 : No 4095 36873 2 := plain (by decide +kernel)
lemma s87 : No 4095 325 2 := plain (by decide +kernel)
lemma s88 : No 4095 58240 3 := plain (by decide +kernel)
lemma s89 : No 4095 167813760 3 := plain (by decide +kernel)
lemma s90 : No 4095 12483 3 := plain (by decide +kernel)
lemma s91 : No 4095 150994953 2 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s92 : No 4095 251720655 8 := testCuts (addCut s68 (addCut s69 (addCut s70 (addCut s71 (addCut s72 (addCut s73 (addCut s74 (addCut s75 (addCut s76 (addCut s77 (addCut s78 (addCut s79 (addCut s80 (addCut s81 (addCut s82 (addCut s83 (addCut s84 (addCut s85 (addCut s86 (addCut s87 (addCut s88 (addCut s89 (addCut s90 (addCut s91 startCuts)))))))))))))))))))))))) startStocks
lemma s93 : No 4095 29444124699 8 := reusePerm [(25,27),(27,24),(27,8),(27,7),(26,34),(25,9),(24,6),(6,14),(14,33),(13,15),(9,31),(8,30),(7,28),(6,16),(2,4),(1,3)] s92
set_option maxRecDepth 100000 in
lemma s94 : No 1789 29444124672 6 := plain (by decide +kernel)
lemma s95 : No 1789 29451202560 7 := testCuts (addCut s94 startCuts) startStocks
lemma s96 : No 4095 29451202560 7 := reuseStock s95
lemma s97 : No 4095 11814088715 6 := plain (by decide +kernel)
lemma s98 : No 4095 426086425 6 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s99 : No 4095 29451202587 9 := testCuts (addCut s93 (addCut s96 (addCut s97 (addCut s98 startCuts)))) startStocks
lemma s102 : No 4095 460173339 7 := plain (by decide +kernel)
lemma s103 : No 4095 187478027 6 := plain (by decide +kernel)
lemma s104 : No 4095 3993615 5 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s105 : No 4095 255651855 7 := testCuts (addCut s103 (addCut s104 startCuts)) startStocks
lemma s106 : No 4095 494141469 5 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s107 : No 4095 494260253 7 := testCuts (addCut s98 (addCut s106 startCuts)) startStocks
lemma s108 : No 4095 453095451 6 := plain (by decide +kernel)
lemma s110 : No 4095 528347136 6 := plain (by decide +kernel)
lemma s111 : No 4095 528220191 6 := plain (by decide +kernel)
lemma s112 : No 4095 8253471 6 := plain (by decide +kernel)
lemma s113 : No 4095 520220703 6 := submatrixOf s108
lemma s114 : No 4095 323825683 5 := plain (by decide +kernel)
lemma s115 : No 4095 391999488 5 := plain (by decide +kernel)
lemma s116 : No 4095 255590415 5 := plain (by decide +kernel)
lemma s117 : No 4095 6123543 5 := plain (by decide +kernel)
lemma s118 : No 4095 7720989 5 := plain (by decide +kernel)
lemma s119 : No 4095 486658077 5 := submatrixOf s109
lemma s120 : No 4095 289669137 3 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s121 : No 1789 15175737 6 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s122 : No 1789 869216256 6 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s123 : No 1789 732692523 6 := plain (by decide +kernel)
lemma s124 : No 1789 988520506 6 := plain (by decide +kernel)
lemma s125 : No 1789 990097467 6 := submatrixOf s108
set_option maxRecDepth 100000 in
lemma s126 : No 1789 1005563963 9 := testCuts (addCut s121 (addCut s122 (addCut s123 (addCut s124 (addCut s125 startCuts))))) startStocks
lemma s127 : No 1757 528347167 9 := reusePerm [(26,29),(20,23),(14,17),(2,5)] s126
set_option maxRecDepth 100000 in
lemma s128 : No 3797 323825683 7 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s129 : No 1237 869216307 8 := plain (by decide +kernel)
lemma s130 : No 3797 869216307 8 := testCuts (addCut s128 startCuts) (addStock s129 startStocks)
set_option maxRecDepth 100000 in
lemma s131 : No 1237 426086425 7 := plain (by decide +kernel)
lemma s132 : No 1237 460173339 8 := testCuts (addCut s131 startCuts) startStocks
lemma s133 : No 3797 460173339 8 := testCuts (addCut s128 startCuts) (addStock s132 startStocks)
lemma s134 : No 3797 1005563963 9 := testCuts (addCut s130 (addCut s133 startCuts)) startStocks
lemma s135 : No 2005 528347167 9 := reusePerm [(26,29),(20,23),(14,17),(2,5)] s134
set_option maxRecDepth 100000 in
lemma s136 : No 973 391999488 7 := plain (by decide +kernel)
lemma s137 : No 973 528347167 9 := testCuts (addCut s136 startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s138 : No 985 318844947 7 := plain (by decide +kernel)
lemma s139 : No 985 528347167 9 := testCuts (addCut s138 startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s140 : No 1869 318844947 7 := plain (by decide +kernel)
lemma s141 : No 1869 528347167 9 := testCuts (addCut s140 startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s142 : No 1881 391999488 7 := plain (by decide +kernel)
lemma s143 : No 1881 528347167 9 := testCuts (addCut s142 startCuts) startStocks
abbrev cuts144 : List (Nat × Nat) := [(460173339,8),(255651855,8),(391999511,8),(494260253,8),(187478027,7),(426086425,7),(453095451,7),(419532825,6),(184594443,6),(528347136,7),(528220191,7),(8253471,7),(520220703,7),(323825683,6),(391999488,6),(391905303,6),(255590415,6),(494141469,6),(6123543,6),(3993615,6),(7720989,6),(251719695,6),(486658077,6),(289669137,4)]
abbrev banks144 : List Nat := [1757,2005,973,985,1869,1881]
abbrev r144 := starting 4095 528347167 9 cuts144 banks144
abbrev a144 := r144.flatMap (kidsL 528347167 (pairsMask 528347167) (packedGuard 24) 8)
set_option maxRecDepth 100000 in
lemma blocks144 : (a144.drop 0).all (testF 528347167 (packedGuard 24) 8) = true := (fourWin 13 (fourWin 13 (fourWin 13 (fourWin 13 (prependWin 6 (by decide +kernel))))))
set_option maxRecDepth 100000 in
lemma checked144 : audit 4095 528347167 9 cuts144 banks144 = true := assembleAudit (by decide +kernel) (across r144 (by decide +kernel) blocks144)
set_option maxRecDepth 100000 in
lemma s144 : No 4095 528347167 9 := testCuts (addCut s102 (addCut s105 (addCut s61 (addCut s107 (addCut s103 (addCut s98 (addCut s108 (addCut s109 (addCut s74 (addCut s110 (addCut s111 (addCut s112 (addCut s113 (addCut s114 (addCut s115 (addCut s46 (addCut s116 (addCut s106 (addCut s117 (addCut s104 (addCut s118 (addCut s79 (addCut s119 (addCut s120 startCuts)))))))))))))))))))))))) (addStock s127 (addStock s135 (addStock s137 (addStock s139 (addStock s141 (addStock s143 startStocks)))))) checked144
lemma s205 : No 991 369190272 6 := plain (by decide +kernel)
lemma s213 : No 991 302063616 3 := plain (by decide +kernel)
lemma s214 : No 991 285212689 3 := plain (by decide +kernel)
lemma s264 : No 1934 443129856 5 := plain (by decide +kernel)
lemma s269 : No 1934 306783360 5 := plain (by decide +kernel)
lemma s270 : No 1934 170435200 5 := plain (by decide +kernel)
lemma s271 : No 1934 302063616 3 := plain (by decide +kernel)
lemma s272 : No 1934 167772800 3 := plain (by decide +kernel)
lemma s274 : No 1934 301991040 3 := plain (by decide +kernel)
lemma s276 : No 1934 436314112 4 := plain (by decide +kernel)
lemma s277 : No 1934 306782208 4 := plain (by decide +kernel)
lemma s278 : No 1934 306709632 4 := plain (by decide +kernel)
lemma s279 : No 1934 170394240 4 := plain (by decide +kernel)
lemma s280 : No 1934 302064768 4 := plain (by decide +kernel)
lemma s339 : No 2013 30534647808 6 := plain (by decide +kernel)
lemma s344 : No 1789 22554083349 6 := plain (by decide +kernel)
lemma s345 : No 1789 22906404864 6 := plain (by decide +kernel)
lemma s346 : No 1789 22900899861 5 := plain (by decide +kernel)
lemma s347 : No 1789 21810380800 3 := plain (by decide +kernel)
lemma s348 : No 1789 5370019840 3 := plain (by decide +kernel)
lemma s349 : No 1789 21480079360 3 := plain (by decide +kernel)
lemma s350 : No 1789 22548578325 4 := plain (by decide +kernel)
lemma s351 : No 1789 22900899840 4 := plain (by decide +kernel)
lemma s352 : No 1789 22554083328 4 := plain (by decide +kernel)
lemma s353 : No 1789 5368709125 3 := plain (by decide +kernel)
lemma s354 : No 1789 21815623700 4 := plain (by decide +kernel)
lemma s355 : No 1789 5453905925 4 := plain (by decide +kernel)
lemma s356 : No 1789 357826581 4 := plain (by decide +kernel)
lemma s357 : No 1789 21815623680 3 := submatrixOf s347
lemma s358 : No 1789 5453905920 3 := submatrixOf s348
lemma s359 : No 1789 21810380820 3 := submatrixOf s347
lemma s360 : No 1789 5452595205 3 := submatrixOf s353
lemma s361 : No 1789 21480079380 3 := submatrixOf s349
lemma s362 : No 1789 5370019845 3 := submatrixOf s348
set_option maxRecDepth 100000 in
lemma s363 : No 1129 22900899861 7 := plain (by decide +kernel)
lemma s364 : No 1129 22906404885 8 := testCuts (addCut s363 startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s365 : No 1144 22900899861 7 := plain (by decide +kernel)
lemma s366 : No 1144 22906404885 8 := testCuts (addCut s365 startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s367 : No 1789 22906404885 8 := testCuts (addCut s344 (addCut s345 (addCut s346 (addCut s347 (addCut s348 (addCut s349 (addCut s350 (addCut s351 (addCut s352 (addCut s353 (addCut s354 (addCut s355 (addCut s356 (addCut s357 (addCut s358 (addCut s359 (addCut s360 (addCut s361 (addCut s362 startCuts))))))))))))))))))) (addStock s364 (addStock s366 startStocks))
lemma s384 : No 1852 443129856 5 := plain (by decide +kernel)
lemma s387 : No 1852 503439360 5 := plain (by decide +kernel)
lemma s420 : No 1852 23628177430 6 := plain (by decide +kernel)
lemma s423 : No 1852 32212377630 6 := plain (by decide +kernel)
lemma s424 : No 1852 27924209690 5 := plain (by decide +kernel)
lemma s425 : No 1852 15036055566 4 := plain (by decide +kernel)
lemma s426 : No 1852 5857302 4 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s427 : No 1852 32220241950 8 := testCuts (addCut s420 (addCut s423 (addCut s424 (addCut s425 (addCut s426 startCuts))))) startStocks
lemma s612 : No 2013 49920 3 := plain (by decide +kernel)
lemma s456 : No 3829 28360417280 6 := plain (by decide +kernel)
lemma s457 : No 3829 11998638080 6 := plain (by decide +kernel)
lemma s458 : No 3829 29451091968 5 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s459 : No 3829 29444124672 6 := plain (by decide +kernel)
lemma s460 : No 3829 460173312 5 := plain (by decide +kernel)
lemma s461 : No 3829 27269632000 5 := plain (by decide +kernel)
lemma s462 : No 3829 20724920320 5 := plain (by decide +kernel)
lemma s463 : No 3829 20724842496 4 := plain (by decide +kernel)
lemma s464 : No 3829 11998593024 4 := plain (by decide +kernel)
lemma s465 : No 3829 323825664 4 := plain (by decide +kernel)
lemma s466 : No 3829 28360310784 4 := plain (by decide +kernel)
lemma s467 : No 3829 19634135040 4 := plain (by decide +kernel)
lemma s468 : No 3829 19634061312 3 := plain (by decide +kernel)
lemma s469 : No 3829 10907811840 3 := plain (by decide +kernel)
lemma s470 : No 3829 306782208 3 := plain (by decide +kernel)
lemma s471 : No 3829 28998217728 4 := plain (by decide +kernel)
lemma s472 : No 3829 27924209664 3 := plain (by decide +kernel)
lemma s473 : No 3829 11814088704 3 := plain (by decide +kernel)
lemma s474 : No 3829 187478016 3 := plain (by decide +kernel)
lemma s475 : No 3829 26850201600 3 := plain (by decide +kernel)
lemma s476 : No 3829 426086400 3 := plain (by decide +kernel)
lemma s477 : No 3829 18543349760 3 := plain (by decide +kernel)
lemma s478 : No 3829 9817067520 3 := plain (by decide +kernel)
lemma s479 : No 3829 3272355840 3 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s480 : No 756 28360417280 7 := plain (by decide +kernel)
lemma s481 : No 756 29451202560 8 := testCuts (addCut s480 startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s482 : No 1268 11998638080 7 := plain (by decide +kernel)
lemma s483 : No 1268 29451202560 8 := testCuts (addCut s482 startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s484 : No 1972 11998638080 7 := plain (by decide +kernel)
lemma s485 : No 1716 11998638080 7 := reuseStock s484
lemma s486 : No 1716 29451202560 8 := testCuts (addCut s485 startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s487 : No 3829 29451202560 8 := testCuts (addCut s456 (addCut s457 (addCut s458 (addCut s459 (addCut s460 (addCut s461 (addCut s462 (addCut s463 (addCut s464 (addCut s465 (addCut s466 (addCut s467 (addCut s468 (addCut s469 (addCut s470 (addCut s471 (addCut s472 (addCut s473 (addCut s474 (addCut s475 (addCut s476 (addCut s477 (addCut s478 (addCut s479 startCuts)))))))))))))))))))))))) (addStock s481 (addStock s483 (addStock s486 startStocks)))
lemma s604 : No 2044 453095451 8 := reusePerm [(27,25),(25,16),(27,22),(25,15),(25,4),(16,34),(22,13),(15,12),(15,3),(16,24),(15,18),(13,0),(12,30),(4,26),(3,20),(1,2),(0,32)] s367
lemma s738 : No 4095 1005563963 9 := reusePerm [(26,29),(20,23),(14,17),(2,5)] s144
set_option maxRecDepth 100000 in
lemma s751 : No 4095 28353601562 6 := plain (by decide +kernel)
lemma s752 : No 1724 63250341946 6 := submatrixOf s751
lemma s753 : No 1724 62292467770 6 := plain (by decide +kernel)
lemma s754 : No 1724 988520506 6 := plain (by decide +kernel)
lemma s755 : No 1724 53700198450 3 := plain (by decide +kernel)
lemma s756 : No 1724 715653162 3 := plain (by decide +kernel)
lemma s784 : No 1789 852172800 4 := plain (by decide +kernel)
lemma s757 : No 1724 852172850 4 := submatrixOf s784
set_option maxRecDepth 100000 in
lemma s758 : No 1724 63265546298 8 := testCuts (addCut s752 (addCut s753 (addCut s754 (addCut s755 (addCut s756 (addCut s757 startCuts)))))) startStocks
lemma s760 : No 4095 11448363 5 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s761 : No 4095 732868651 7 := testCuts (addCut s103 (addCut s760 startCuts)) startStocks
lemma s762 : No 4095 46903767083 8 := testCuts (addCut s761 startCuts) startStocks
lemma s763 : No 4095 64340865083 8 := submatrixOf s93
set_option maxRecDepth 100000 in
lemma s764 : No 4095 46182346795 7 := testCuts (addCut s97 (addCut s760 startCuts)) startStocks
lemma s765 : No 4095 971477049 7 := reusePerm [(26,29),(20,23),(14,17),(2,5)] s107
lemma s768 : No 4095 11811205131 5 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s958 : No 3829 20724842515 7 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s959 : No 3829 11998593035 7 := plain (by decide +kernel)
lemma s961 : No 241 29451091995 8 := submatrixOf s187
lemma s962 : No 3829 29451091995 8 := testCuts (addCut s958 (addCut s959 startCuts)) (addStock s961 startStocks)
set_option maxRecDepth 100000 in
lemma s963 : No 3829 323825683 7 := plain (by decide +kernel)
lemma s964 : No 3829 460173339 8 := testCuts (addCut s963 startCuts) (addStock s132 startStocks)
lemma s965 : No 3829 26850201625 6 := plain (by decide +kernel)
lemma s966 : No 3829 426086425 6 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s967 : No 3829 27269632025 8 := testCuts (addCut s965 (addCut s966 startCuts)) startStocks
lemma s968 : No 3829 20724920339 8 := testCuts (addCut s958 startCuts) startStocks
lemma s969 : No 3829 11998638091 8 := testCuts (addCut s959 startCuts) startStocks
lemma s970 : No 3829 29444124699 8 := reusePerm [(25,27),(27,24),(27,8),(27,7),(26,34),(25,9),(24,6),(6,14),(14,33),(13,15),(9,31),(8,30),(7,28),(6,16),(2,4),(1,3)] s92
lemma s971 : No 3829 28998217755 7 := plain (by decide +kernel)
lemma s972 : No 3829 28360417306 7 := plain (by decide +kernel)
lemma s973 : No 3829 11814088715 6 := plain (by decide +kernel)
lemma s974 : No 3829 187478027 6 := plain (by decide +kernel)
lemma s975 : No 3829 460062747 5 := plain (by decide +kernel)
lemma s976 : No 3829 7188507 5 := plain (by decide +kernel)
lemma s977 : No 3829 28360310810 5 := plain (by decide +kernel)
lemma s978 : No 757 20724842515 8 := reuseStock s188
lemma s979 : No 757 29451202587 10 := testCuts (addCut s978 startCuts) startStocks
lemma s980 : No 1269 29451202587 10 := testCuts (addCut s187 startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s981 : No 3829 29451202587 10 := testCuts (addCut s487 (addCut s962 (addCut s964 (addCut s967 (addCut s968 (addCut s969 (addCut s958 (addCut s963 (addCut s959 (addCut s970 (addCut s971 (addCut s972 (addCut s457 (addCut s973 (addCut s974 (addCut s456 (addCut s965 (addCut s966 (addCut s458 (addCut s460 (addCut s975 (addCut s976 (addCut s461 (addCut s977 startCuts)))))))))))))))))))))))) (addStock s979 (addStock s980 startStocks))
lemma s982 : No 1623 971477049 8 := reusePerm [(29,28),(29,27),(27,24),(29,3),(28,15),(27,21),(24,33),(3,1),(15,13),(21,19),(3,23),(19,18),(18,31),(15,22),(4,17),(13,12),(12,34),(4,14),(3,20),(2,5),(1,0),(0,32)] s427
lemma s983 : No 1623 971480697 9 := testCuts (addCut s982 startCuts) startStocks
lemma s984 : No 1653 62174761017 9 := reusePerm [(11,35),(10,34),(9,33),(6,30)] s983
lemma s985 : No 3829 62174761017 9 := testCuts (addCut s967 startCuts) (addStock s984 startStocks)
lemma s986 : No 3829 869216307 8 := reuseStock s130
lemma s987 : No 3829 55630049331 9 := testCuts (addCut s986 startCuts) startStocks
lemma s988 : No 3829 46903590955 8 := reusePerm [(29,28),(25,24),(29,17),(28,35),(25,16),(24,12),(12,33),(12,19),(19,22),(17,31),(16,30),(13,27),(12,21),(3,1),(1,4)] s130
lemma s989 : No 3829 46903767083 9 := testCuts (addCut s988 startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s769 : No 1789 63265546240 7 := plain (by decide +kernel)
lemma s770 : No 1789 1005563904 7 := testCuts (addCut s122 startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s771 : No 1789 55629840384 6 := plain (by decide +kernel)
lemma s772 : No 1789 64356089856 7 := testCuts (addCut s771 startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s773 : No 1789 46903590912 6 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s774 : No 1789 63250341888 6 := plain (by decide +kernel)
lemma s775 : No 1789 62174760960 6 := plain (by decide +kernel)
lemma s776 : No 1789 55630049280 6 := submatrixOf s122
lemma s777 : No 1789 46903767040 6 := submatrixOf s773
lemma s778 : No 1789 63265308672 5 := plain (by decide +kernel)
lemma s779 : No 1789 64340865024 6 := submatrixOf s94
lemma s780 : No 1789 988520448 5 := plain (by decide +kernel)
lemma s781 : No 1789 54539059200 4 := plain (by decide +kernel)
lemma s782 : No 1789 45812809728 4 := plain (by decide +kernel)
lemma s783 : No 1789 45801971712 4 := plain (by decide +kernel)
lemma s785 : No 1789 63366475776 5 := plain (by decide +kernel)
lemma s786 : No 1789 61083975680 4 := plain (by decide +kernel)
lemma s787 : No 1789 44034330624 3 := plain (by decide +kernel)
lemma s788 : No 1789 62174527488 4 := plain (by decide +kernel)
lemma s789 : No 1789 62292467712 4 := plain (by decide +kernel)
lemma s790 : No 1789 971476992 4 := plain (by decide +kernel)
lemma s791 : No 2013 46903767040 7 := plain (by decide +kernel)
lemma s792 : No 2013 55629840384 6 := plain (by decide +kernel)
lemma s793 : No 2013 63250341888 6 := plain (by decide +kernel)
lemma s794 : No 2013 60144451584 3 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s795 : No 2013 64356331520 9 := testCuts (addCut s791 (addCut s792 (addCut s793 (addCut s794 startCuts)))) startStocks
lemma s796 : No 1756 64356331520 9 := reuseStock s795
lemma s797 : No 1784 63265546240 7 := plain (by decide +kernel)
lemma s798 : No 1784 1005563904 7 := plain (by decide +kernel)
lemma s799 : No 1784 63250341888 6 := plain (by decide +kernel)
lemma s800 : No 1784 869216256 6 := plain (by decide +kernel)
lemma s801 : No 1784 62174760960 6 := plain (by decide +kernel)
lemma s802 : No 1784 46903767040 6 := submatrixOf s773
lemma s803 : No 1784 29451202560 7 := plain (by decide +kernel)
lemma s804 : No 1784 64356089856 7 := reuseStock s772
lemma s805 : No 1784 55630049280 6 := submatrixOf s122
lemma s806 : No 1784 64340865024 6 := submatrixOf s94
lemma s807 : No 1784 988520448 5 := embeddedIn 443129856 [(22,27),(16,25),(15,19)] s384
lemma s808 : No 1784 839065600 3 := embeddedIn 302063616 [(13,28)] s213
lemma s809 : No 1784 45801971712 4 := plain (by decide +kernel)
lemma s810 : No 1784 852172800 4 := embeddedIn 306782208 [(19,22),(16,25),(13,28)] s277
lemma s811 : No 1784 973316096 4 := embeddedIn 436314112 [(16,25),(15,27),(13,28)] s276
lemma s812 : No 1784 63366475776 5 := plain (by decide +kernel)
lemma s813 : No 1784 60144451584 3 := plain (by decide +kernel)
lemma s814 : No 1784 46182346752 4 := plain (by decide +kernel)
lemma s815 : No 1784 971476992 4 := plain (by decide +kernel)
lemma s816 : No 1784 732868608 4 := plain (by decide +kernel)
lemma s817 : No 1784 42949836800 1 := plain (by decide +kernel)
lemma s818 : No 1784 61083975680 4 := plain (by decide +kernel)
lemma s819 : No 1784 54539264000 4 := submatrixOf s781
lemma s820 : No 1784 45812981760 4 := submatrixOf s782
set_option maxRecDepth 100000 in
lemma s821 : No 1784 64356331520 9 := testCuts (addCut s797 (addCut s798 (addCut s799 (addCut s800 (addCut s801 (addCut s802 (addCut s803 (addCut s804 (addCut s805 (addCut s806 (addCut s807 (addCut s808 (addCut s809 (addCut s810 (addCut s811 (addCut s812 (addCut s813 (addCut s814 (addCut s815 (addCut s816 (addCut s817 (addCut s818 (addCut s819 (addCut s820 startCuts)))))))))))))))))))))))) startStocks
set_option maxRecDepth 100000 in
lemma s822 : No 1789 64356331520 9 := testCuts (addCut s769 (addCut s770 (addCut s772 (addCut s122 (addCut s771 (addCut s773 (addCut s774 (addCut s775 (addCut s95 (addCut s776 (addCut s777 (addCut s778 (addCut s779 (addCut s780 (addCut s781 (addCut s782 (addCut s783 (addCut s784 (addCut s785 (addCut s786 (addCut s787 (addCut s788 (addCut s789 (addCut s790 startCuts)))))))))))))))))))))))) (addStock s796 (addStock s821 startStocks))
lemma s990 : No 1780 64356331520 9 := reuseStock s822
lemma s991 : No 3829 64356331520 9 := testCuts (addCut s487 startCuts) (addStock s990 startStocks)
lemma s992 : No 3829 55629840435 8 := reusePerm [(29,17),(28,13),(25,16),(24,12),(19,22),(17,35),(16,34),(13,31),(12,30),(1,4)] s130
lemma s993 : No 3829 64356089915 9 := testCuts (addCut s962 (addCut s992 startCuts)) startStocks
lemma s994 : No 3829 1005563963 9 := reuseStock s134
set_option maxRecDepth 100000 in
lemma s995 : No 3829 63265546240 7 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s996 : No 3829 61218459705 7 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s997 : No 3829 64356331579 11 := testCuts (addCut s981 (addCut s985 (addCut s987 (addCut s989 (addCut s991 (addCut s993 (addCut s994 (addCut s995 (addCut s996 startCuts))))))))) startStocks
lemma s1029 : No 3806 453095451 8 := reusePerm [(27,25),(25,16),(27,22),(25,15),(25,4),(16,34),(22,13),(15,12),(15,3),(16,24),(15,18),(13,0),(12,30),(4,26),(3,20),(1,2),(0,32)] s367
set_option maxRecDepth 100000 in
lemma s1030 : No 1756 971477049 8 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s999 : No 1483 869010675 8 := plain (by decide +kernel)
lemma s1031 : No 1756 869216307 8 := reusePerm [(19,18),(18,22),(11,5),(10,1),(7,0),(6,4),(11,17),(10,16),(7,13),(6,12),(5,29),(4,25),(1,24),(0,28)] s999
set_option maxRecDepth 100000 in
lemma s1032 : No 1758 11451115 8 := plain (by decide +kernel)
lemma s1033 : No 1756 732868651 8 := reusePerm [(7,9),(19,21),(13,15),(11,29),(9,27),(7,25),(6,24),(1,3)] s1032
lemma s1034 : No 1756 453095451 8 := reusePerm [(27,25),(25,16),(27,22),(25,15),(25,4),(16,34),(22,13),(15,12),(15,3),(16,24),(15,18),(13,0),(12,30),(4,26),(3,20),(1,2),(0,32)] s367
lemma s1035 : No 1756 460173339 9 := testCuts (addCut s1034 startCuts) startStocks
lemma s1036 : No 1756 990097467 8 := submatrixOf s604
lemma s1037 : No 1756 1005322299 7 := plain (by decide +kernel)
lemma s1038 : No 1756 15708219 7 := plain (by decide +kernel)
lemma s1039 : No 1756 869007411 6 := plain (by decide +kernel)
lemma s1040 : No 1756 732692523 6 := plain (by decide +kernel)
lemma s1041 : No 1756 956534841 6 := embeddedIn 419532825 [(24,12),(12,4),(24,3),(24,26),(12,0),(12,14),(4,34),(3,33),(0,32)] s339
lemma s1042 : No 1756 855846963 6 := plain (by decide +kernel)
lemma s1043 : No 1756 721596459 6 := embeddedIn 184594443 [(27,8),(24,26),(8,15),(15,7),(14,12),(12,25),(8,1),(7,0),(3,10),(1,16),(0,28)] s205
lemma s1044 : No 1756 15175737 6 := plain (by decide +kernel)
lemma s1045 : No 1756 13578291 6 := plain (by decide +kernel)
lemma s1046 : No 1756 988520506 6 := plain (by decide +kernel)
lemma s1047 : No 1756 1005563904 7 := reuseStock s770
lemma s1048 : No 1756 835129393 5 := embeddedIn 289738769 [(24,22),(24,16),(22,27),(18,15),(16,26),(15,12),(12,4),(12,14),(4,25),(0,13)] s387
lemma s1049 : No 1756 698781737 5 := embeddedIn 153391113 [(27,13),(13,24),(24,16),(21,19),(19,18),(18,22),(16,15),(15,7),(13,12),(12,10),(10,3),(7,0),(3,25),(0,28)] s269
lemma s1050 : No 1756 596520995 5 := embeddedIn 51130371 [(18,26),(24,14),(19,27),(18,15),(15,1),(14,0),(0,28),(12,16),(1,25),(0,13)] s387
lemma s1051 : No 1756 971243577 5 := plain (by decide +kernel)
lemma s1052 : No 1756 822083633 3 := embeddedIn 285212689 [(0,28)] s214
lemma s1053 : No 1756 11448363 5 := plain (by decide +kernel)
lemma s1054 : No 1756 167977 3 := embeddedIn 36873 [(12,14),(3,9),(0,8)] s612
abbrev cuts1055 : List (Nat × Nat) := [(971477049,9),(869216307,9),(732868651,9),(460173339,10),(990097467,9),(1005322299,8),(15708219,8),(869007411,7),(732692523,7),(956534841,7),(855846963,7),(721596459,7),(15175737,7),(13578291,7),(453095451,9),(988520506,7),(1005563904,8),(835129393,6),(698781737,6),(596520995,6),(971243577,6),(822083633,4),(11448363,6),(167977,4)]
abbrev banks1055 : List Nat := []
abbrev r1055 := starting 1756 1005563963 10 cuts1055 banks1055
abbrev a1055 := r1055.flatMap (kidsL 1005563963 (pairsMask 1005563963) (packedGuard 24) 9)
set_option maxRecDepth 100000 in
lemma blocks1055 : (a1055.drop 0).all (testF 1005563963 (packedGuard 24) 9) = true := (prependWin 1 (fourWin 1 (fourWin 1 (fourWin 1 (fourWin 1 (fourWin 1 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
lemma checked1055 : audit 1756 1005563963 10 cuts1055 banks1055 = true := assembleAudit (by decide +kernel) (across r1055 (by decide +kernel) blocks1055)
set_option maxRecDepth 100000 in
lemma s1055 : No 1756 1005563963 10 := testCuts (addCut s1030 (addCut s1031 (addCut s1033 (addCut s1035 (addCut s1036 (addCut s1037 (addCut s1038 (addCut s1039 (addCut s1040 (addCut s1041 (addCut s1042 (addCut s1043 (addCut s1044 (addCut s1045 (addCut s1034 (addCut s1046 (addCut s1047 (addCut s1048 (addCut s1049 (addCut s1050 (addCut s1051 (addCut s1052 (addCut s1053 (addCut s1054 startCuts)))))))))))))))))))))))) startStocks checked1055
lemma s1056 : No 3806 1005563963 10 := testCuts (addCut s1029 startCuts) (addStock s1055 startStocks)
lemma s1057 : No 3806 1005567739 11 := testCuts (addCut s1056 startCuts) startStocks
lemma s1058 : No 3836 64356331579 11 := reusePerm [(11,35),(10,34),(9,33),(7,31),(6,30)] s1057
lemma s823 : No 1789 46182346795 7 := reuseStock s764
lemma s824 : No 1789 15708219 7 := testCuts (addCut s121 startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s825 : No 1789 54774202419 6 := plain (by decide +kernel)
lemma s826 : No 1789 63366234171 7 := testCuts (addCut s825 startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s827 : No 1789 13578291 6 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s828 : No 1789 46182170667 6 := plain (by decide +kernel)
lemma s829 : No 1789 62292467770 6 := plain (by decide +kernel)
lemma s830 : No 1789 61218459705 6 := submatrixOf s121
lemma s831 : No 1789 54774411315 6 := submatrixOf s825
lemma s832 : No 1789 46171074603 5 := submatrixOf s768
lemma s833 : No 1789 11448363 5 := plain (by decide +kernel)
lemma s834 : No 1789 37590138915 4 := plain (by decide +kernel)
lemma s835 : No 1789 10915881 4 := plain (by decide +kernel)
lemma s836 : No 1789 9318435 4 := plain (by decide +kernel)
lemma s837 : No 1789 28998217755 6 := submatrixOf s97
lemma s838 : No 1789 45108338730 4 := plain (by decide +kernel)
lemma s839 : No 1789 60144451584 3 := plain (by decide +kernel)
lemma s840 : No 1789 46182346752 4 := plain (by decide +kernel)
lemma s841 : No 1789 62292230202 4 := plain (by decide +kernel)
lemma s842 : No 1789 61218226233 4 := plain (by decide +kernel)
lemma s843 : No 1789 63351009339 5 := submatrixOf s832
lemma s844 : No 1789 15441978 4 := plain (by decide +kernel)
lemma s845 : No 2013 46182346795 7 := plain (by decide +kernel)
lemma s846 : No 2013 63366234171 7 := plain (by decide +kernel)
lemma s847 : No 2013 54774202419 6 := plain (by decide +kernel)
lemma s848 : No 2013 46182170667 6 := plain (by decide +kernel)
lemma s849 : No 2013 62292467770 6 := plain (by decide +kernel)
lemma s850 : No 2013 61218459705 6 := submatrixOf s121
lemma s851 : No 2013 15708219 7 := reuseStock s824
lemma s852 : No 2013 54774411315 6 := submatrixOf s825
lemma s853 : No 2013 46171074603 5 := submatrixOf s768
lemma s854 : No 2013 37580963875 3 := embeddedIn 3221225475 [(31,32),(2,1),(1,30)] s353
lemma s1278 : No 3805 3222011907 4 := plain (by decide +kernel)
lemma s855 : No 2013 37590138915 4 := submatrixOf s1278
lemma s856 : No 2013 28998217755 6 := submatrixOf s97
lemma s857 : No 2013 63366475776 5 := plain (by decide +kernel)
lemma s858 : No 2013 45108338730 4 := plain (by decide +kernel)
lemma s859 : No 2013 44034330665 4 := submatrixOf s835
lemma s860 : No 2013 46182346752 4 := plain (by decide +kernel)
lemma s861 : No 2013 62292230202 4 := plain (by decide +kernel)
lemma s862 : No 2013 61218226233 4 := plain (by decide +kernel)
lemma s863 : No 2013 63351009339 5 := submatrixOf s832
lemma s864 : No 2013 37590282275 4 := submatrixOf s834
lemma s865 : No 2013 62292467712 4 := plain (by decide +kernel)
lemma s866 : No 2013 61218459648 4 := plain (by decide +kernel)
lemma s867 : No 2013 44034330624 3 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s868 : No 2013 63366475835 9 := testCuts (addCut s845 (addCut s846 (addCut s847 (addCut s848 (addCut s849 (addCut s850 (addCut s851 (addCut s852 (addCut s853 (addCut s854 (addCut s855 (addCut s856 (addCut s857 (addCut s794 (addCut s858 (addCut s859 (addCut s860 (addCut s861 (addCut s862 (addCut s863 (addCut s864 (addCut s865 (addCut s866 (addCut s867 startCuts)))))))))))))))))))))))) startStocks
lemma s869 : No 1741 63366475835 9 := reuseStock s868
lemma s870 : No 1769 61218459705 7 := plain (by decide +kernel)
lemma s871 : No 1769 46182346795 7 := plain (by decide +kernel)
lemma s872 : No 1769 15708219 7 := plain (by decide +kernel)
lemma s873 : No 1769 46171074603 6 := plain (by decide +kernel)
lemma s874 : No 1769 15175737 6 := plain (by decide +kernel)
lemma s875 : No 1769 13578291 6 := plain (by decide +kernel)
lemma s876 : No 1769 62292467770 6 := plain (by decide +kernel)
lemma s877 : No 1769 28998217755 7 := plain (by decide +kernel)
lemma s878 : No 1769 63366234171 7 := reuseStock s826
lemma s879 : No 1769 54774411315 6 := submatrixOf s825
lemma s880 : No 1769 44034330665 5 := embeddedIn 9666072585 [(14,26),(26,33),(14,30),(26,21),(14,18),(21,15),(18,27),(14,12),(15,13),(14,3),(13,0),(12,25),(3,16),(0,28)] s387
lemma s881 : No 1769 63351009339 6 := submatrixOf s873
lemma s882 : No 1769 11448363 5 := plain (by decide +kernel)
lemma s883 : No 1769 167977 3 := embeddedIn 36873 [(15,28),(12,4),(4,3),(3,24)] s214
lemma s884 : No 1769 143395 3 := embeddedIn 12291 [(13,28),(12,4),(4,1),(1,24)] s214
lemma s885 : No 1769 45097328682 4 := plain (by decide +kernel)
lemma s886 : No 1769 44023582761 4 := embeddedIn 9663713289 [(33,34),(15,32),(4,2),(4,12),(2,30),(2,3)] s350
lemma s887 : No 1769 10915881 4 := embeddedIn 2396169 [(21,15),(21,19),(19,12),(15,31),(12,30),(1,3)] s1278
lemma s888 : No 1769 9318435 4 := embeddedIn 798723 [(13,31),(12,30)] s1278
lemma s889 : No 1769 176171 4 := plain (by decide +kernel)
lemma s890 : No 1769 63366475776 5 := plain (by decide +kernel)
lemma s891 : No 1769 60144451584 3 := plain (by decide +kernel)
lemma s892 : No 1769 46182346752 4 := plain (by decide +kernel)
lemma s893 : No 1769 15441978 4 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s894 : No 1769 63366475835 9 := testCuts (addCut s870 (addCut s871 (addCut s872 (addCut s873 (addCut s874 (addCut s875 (addCut s876 (addCut s877 (addCut s878 (addCut s879 (addCut s880 (addCut s881 (addCut s882 (addCut s883 (addCut s884 (addCut s885 (addCut s886 (addCut s887 (addCut s888 (addCut s889 (addCut s890 (addCut s891 (addCut s892 (addCut s893 startCuts)))))))))))))))))))))))) startStocks
abbrev cuts895 : List (Nat × Nat) := [(46182346795,8),(15708219,8),(63366234171,8),(15175737,7),(13578291,7),(54774202419,7),(46182170667,7),(62292467770,7),(61218459705,7),(54774411315,7),(46171074603,6),(11448363,6),(37590138915,5),(10915881,5),(9318435,5),(28998217755,7),(63366475776,6),(45108338730,5),(60144451584,4),(46182346752,5),(62292230202,5),(61218226233,5),(63351009339,6),(15441978,5)]
abbrev banks895 : List Nat := [1741,1769]
abbrev r895 := starting 1789 63366475835 9 cuts895 banks895
abbrev a895 := r895.flatMap (kidsL 63366475835 (pairsMask 63366475835) (packedGuard 24) 8)
set_option maxRecDepth 100000 in
lemma blocks895 : (a895.drop 0).all (testF 63366475835 (packedGuard 24) 8) = true := (prependWin 1 (prependWin 1 (prependWin 1 (fourWin 1 (fourWin 1 (fourWin 1 (fourWin 1 (fourWin 1 (fourWin 1 (fourWin 1 (fourWin 1 (fourWin 1 (fourWin 1 (fourWin 1 (fourWin 1 (by decide +kernel))))))))))))))))
set_option maxRecDepth 100000 in
lemma checked895 : audit 1789 63366475835 9 cuts895 banks895 = true := assembleAudit (by decide +kernel) (across r895 (by decide +kernel) blocks895)
set_option maxRecDepth 100000 in
lemma s895 : No 1789 63366475835 9 := testCuts (addCut s823 (addCut s824 (addCut s826 (addCut s121 (addCut s827 (addCut s825 (addCut s828 (addCut s829 (addCut s830 (addCut s831 (addCut s832 (addCut s833 (addCut s834 (addCut s835 (addCut s836 (addCut s837 (addCut s785 (addCut s838 (addCut s839 (addCut s840 (addCut s841 (addCut s842 (addCut s843 (addCut s844 startCuts)))))))))))))))))))))))) (addStock s869 (addStock s894 startStocks)) checked895
lemma s896 : No 1789 63265546298 8 := testCuts (addCut s769 startCuts) (addStock s758 startStocks)
set_option maxRecDepth 100000 in
lemma s897 : No 1789 55629840435 7 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s898 : No 1789 55630049331 8 := testCuts (addCut s897 startCuts) startStocks
lemma s899 : No 1789 46903767083 8 := reuseStock s762
lemma s900 : No 1789 29451202587 9 := reuseStock s99
lemma s901 : No 1789 64356089915 8 := testCuts (addCut s897 startCuts) startStocks
lemma s902 : No 1789 64340865083 8 := reuseStock s763
set_option maxRecDepth 100000 in
lemma s903 : No 1789 46903590955 7 := plain (by decide +kernel)
lemma s904 : No 1789 971477049 7 := reuseStock s765
set_option maxRecDepth 100000 in
lemma s905 : No 1789 869216307 7 := plain (by decide +kernel)
lemma s906 : No 1789 732868651 7 := reuseStock s761
set_option maxRecDepth 100000 in
lemma s907 : No 1789 869007411 6 := plain (by decide +kernel)
lemma s908 : No 1789 1005322299 7 := testCuts (addCut s907 startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s909 : No 2013 46903590955 8 := plain (by decide +kernel)
lemma s910 : No 2013 46903767083 9 := testCuts (addCut s909 startCuts) startStocks
set_option maxRecDepth 100000 in
lemma s911 : No 2013 55629840435 8 := plain (by decide +kernel)
lemma s912 : No 2013 64356089915 9 := testCuts (addCut s911 startCuts) startStocks
lemma s913 : No 2013 46892494891 7 := plain (by decide +kernel)
lemma s914 : No 2013 64340623419 7 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s915 : No 2013 64340865083 9 := testCuts (addCut s913 (addCut s914 (addCut s793 startCuts))) startStocks
lemma s916 : No 2013 63265546298 8 := plain (by decide +kernel)
lemma s917 : No 2013 29451202587 9 := reuseStock s99
lemma s918 : No 2013 1005563963 9 := reuseStock s738
lemma s919 : No 2013 55630049331 8 := submatrixOf s911
lemma s920 : No 2013 64356089856 7 := plain (by decide +kernel)
lemma s921 : No 2013 63265546240 7 := plain (by decide +kernel)
lemma s922 : No 2013 46903590912 6 := plain (by decide +kernel)
lemma s923 : No 2013 63250341946 7 := plain (by decide +kernel)
lemma s924 : No 2013 55616471091 6 := plain (by decide +kernel)
lemma s925 : No 2013 46892318763 6 := plain (by decide +kernel)
abbrev cuts926 : List (Nat × Nat) := [(46903767083,10),(64356331520,10),(64356089915,10),(64340865083,10),(63366475835,10),(55629840435,9),(46903590955,9),(63265546298,9),(29451202587,10),(1005563963,10),(63250341888,7),(55630049331,9),(46903767040,8),(64356089856,8),(46892494891,8),(64340623419,8),(46182346795,8),(63366234171,8),(63265546240,8),(55629840384,7),(46903590912,7),(63250341946,8),(55616471091,7),(46892318763,7)]
abbrev banks926 : List Nat := []
abbrev r926 := starting 2013 64356331579 11 cuts926 banks926
abbrev a926 := r926.flatMap (kidsL 64356331579 (pairsMask 64356331579) (packedGuard 24) 10)
set_option maxRecDepth 100000 in
lemma blocks926 : (a926.drop 0).all (testF 64356331579 (packedGuard 24) 10) = true := (prependWin 1 (prependWin 1 (prependWin 1 (fourWin 1 (fourWin 1 (fourWin 1 (fourWin 1 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
lemma checked926 : audit 2013 64356331579 11 cuts926 banks926 = true := assembleAudit (by decide +kernel) (across r926 (by decide +kernel) blocks926)
set_option maxRecDepth 100000 in
lemma s926 : No 2013 64356331579 11 := testCuts (addCut s910 (addCut s795 (addCut s912 (addCut s915 (addCut s868 (addCut s911 (addCut s909 (addCut s916 (addCut s917 (addCut s918 (addCut s793 (addCut s919 (addCut s791 (addCut s920 (addCut s913 (addCut s914 (addCut s845 (addCut s846 (addCut s921 (addCut s792 (addCut s922 (addCut s923 (addCut s924 (addCut s925 startCuts)))))))))))))))))))))))) startStocks checked926
lemma s927 : No 1757 64356331579 11 := reuseStock s926
lemma s928 : No 1743 988524160 8 := plain (by decide +kernel)
lemma s929 : No 1743 973319808 7 := plain (by decide +kernel)
lemma s930 : No 1743 869219520 7 := plain (by decide +kernel)
lemma s931 : No 1743 732871360 7 := plain (by decide +kernel)
lemma s932 : No 1743 436315776 6 := plain (by decide +kernel)
lemma s933 : No 1670 453097152 7 := plain (by decide +kernel)
lemma s934 : No 1743 453097152 7 := testCuts (addCut s932 startCuts) (addStock s933 startStocks)
lemma s935 : No 1743 460175040 8 := testCuts (addCut s934 startCuts) startStocks
lemma s936 : No 1743 1005563904 7 := plain (by decide +kernel)
lemma s937 : No 1743 1005326016 7 := plain (by decide +kernel)
lemma s938 : No 1743 869216256 6 := plain (by decide +kernel)
lemma s939 : No 1743 869010624 6 := plain (by decide +kernel)
lemma s940 : No 1743 732695232 6 := plain (by decide +kernel)
lemma s941 : No 1743 990101184 7 := submatrixOf s929
lemma s942 : No 1743 971480640 6 := plain (by decide +kernel)
lemma s943 : No 1743 852176000 5 := submatrixOf s269
lemma s944 : No 1743 715827840 5 := submatrixOf s270
lemma s945 : No 1743 988520448 5 := submatrixOf s264
lemma s946 : No 1743 988286592 5 := plain (by decide +kernel)
lemma s947 : No 1743 839065600 3 := submatrixOf s271
lemma s948 : No 1743 704645760 3 := submatrixOf s272
lemma s949 : No 1743 838864000 3 := submatrixOf s274
lemma s950 : No 1743 939757056 4 := plain (by decide +kernel)
lemma s951 : No 1743 852172800 4 := submatrixOf s277
lemma s952 : No 1743 851971200 4 := submatrixOf s278
lemma s953 : No 1743 715655808 4 := submatrixOf s279
lemma s954 : No 1743 839068800 4 := submatrixOf s280
abbrev cuts955 : List (Nat × Nat) := [(988524160,9),(973319808,8),(869219520,8),(732871360,8),(460175040,9),(1005563904,8),(1005326016,8),(869216256,7),(869010624,7),(732695232,7),(990101184,8),(971480640,7),(852176000,6),(715827840,6),(988520448,6),(988286592,6),(839065600,4),(704645760,4),(838864000,4),(939757056,5),(852172800,5),(851971200,5),(715655808,5),(839068800,5)]
abbrev banks955 : List Nat := []
abbrev r955 := starting 1743 1005567680 10 cuts955 banks955
abbrev a955 := r955.flatMap (kidsL 1005567680 (pairsMask 1005567680) (packedGuard 24) 9)
abbrev tail955 (i : Nat) := (a955.drop i).all (testF 1005567680 (packedGuard 24) 9) = true
set_option maxRecDepth 100000 in
lemma y955p32 : tail955 32 := (fourWin 1 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma y955p24 : tail955 24 := (fourWin 1 (fourWin 1 y955p32))
set_option maxRecDepth 100000 in
lemma y955p16 : tail955 16 := (fourWin 1 (fourWin 1 y955p24))
set_option maxRecDepth 100000 in
lemma y955p8 : tail955 8 := (fourWin 1 (fourWin 1 y955p16))
set_option maxRecDepth 100000 in
lemma blocks955 : tail955 0 := (fourWin 1 (fourWin 1 y955p8))
set_option maxRecDepth 100000 in
lemma checked955 : audit 1743 1005567680 10 cuts955 banks955 = true := assembleAudit (by decide +kernel) (across r955 (by decide +kernel) blocks955)
set_option maxRecDepth 100000 in
lemma s955 : No 1743 1005567680 10 := testCuts (addCut s928 (addCut s929 (addCut s930 (addCut s931 (addCut s935 (addCut s936 (addCut s937 (addCut s938 (addCut s939 (addCut s940 (addCut s941 (addCut s942 (addCut s943 (addCut s944 (addCut s945 (addCut s946 (addCut s947 (addCut s948 (addCut s949 (addCut s950 (addCut s951 (addCut s952 (addCut s953 (addCut s954 startCuts)))))))))))))))))))))))) startStocks checked955
lemma s956 : No 1773 64356331520 10 := reusePerm [(11,35),(10,34),(9,33),(7,31),(6,30)] s955
lemma s957 : No 1773 64356331579 11 := testCuts (addCut s956 startCuts) startStocks
lemma s998 : No 1781 64356331579 11 := reuseStock s997
lemma s1000 : No 1755 869216307 8 := reusePerm [(19,22),(11,29),(10,25),(7,28),(6,24),(11,17),(10,16),(7,13),(6,12),(1,4)] s999
set_option maxRecDepth 100000 in
lemma s1001 : No 2013 50466058287 8 := plain (by decide +kernel)
lemma s1002 : No 1755 990097467 8 := reusePerm [(28,25),(29,17),(28,15),(27,13),(25,14),(24,12),(17,35),(14,33),(15,31),(14,16),(13,32),(12,30),(3,1),(1,4),(1,2)] s1001
lemma s1003 : No 1755 988520506 7 := plain (by decide +kernel)
lemma s1004 : No 1755 971477049 7 := plain (by decide +kernel)
lemma s1005 : No 1755 732868651 7 := plain (by decide +kernel)
lemma s1006 : No 1755 1005563904 7 := plain (by decide +kernel)
lemma s1007 : No 1755 15708219 7 := plain (by decide +kernel)
lemma s1008 : No 1755 869216256 6 := plain (by decide +kernel)
lemma s1009 : No 1755 973316154 6 := plain (by decide +kernel)
lemma s1010 : No 1755 855846963 6 := plain (by decide +kernel)
lemma s1011 : No 1755 721596459 6 := plain (by decide +kernel)
lemma s1012 : No 1755 15175737 6 := plain (by decide +kernel)
lemma s1013 : No 1755 13578291 6 := plain (by decide +kernel)
lemma s1014 : No 1755 460173339 7 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s1015 : No 1755 869007411 6 := plain (by decide +kernel)
lemma s1016 : No 1755 1005322299 7 := testCuts (addCut s1015 startCuts) startStocks
lemma s1017 : No 1755 852172850 5 := embeddedIn 306782226 [(22,27),(19,15),(16,25),(15,4),(4,26),(1,14)] s387
lemma s1018 : No 1755 596520995 5 := embeddedIn 51130371 [(24,19),(24,18),(19,14),(24,26),(19,15),(18,27),(15,12),(15,1),(14,0),(12,25),(1,16),(0,28)] s387
lemma s1019 : No 1755 988520448 5 := embeddedIn 443129856 [(22,27),(16,25),(15,19)] s384
lemma s1020 : No 1755 956534841 5 := submatrixOf s109
lemma s1021 : No 1755 839065600 3 := embeddedIn 302063616 [(13,28)] s213
lemma s1022 : No 1755 11448363 5 := plain (by decide +kernel)
lemma s1023 : No 1755 167977 3 := embeddedIn 36873 [(15,28),(12,4),(4,3),(3,24)] s214
lemma s1024 : No 1755 143395 3 := embeddedIn 12291 [(13,28),(12,4),(4,1),(1,24)] s214
lemma s1025 : No 1755 704815146 4 := plain (by decide +kernel)
abbrev cuts1026 : List (Nat × Nat) := [(869216307,9),(990097467,9),(988520506,8),(971477049,8),(732868651,8),(1005563904,8),(15708219,8),(869216256,7),(973316154,7),(855846963,7),(721596459,7),(15175737,7),(13578291,7),(460173339,8),(1005322299,8),(852172850,6),(596520995,6),(988520448,6),(956534841,6),(839065600,4),(11448363,6),(167977,4),(143395,4),(704815146,5)]
abbrev banks1026 : List Nat := []
abbrev r1026 := starting 1755 1005563963 10 cuts1026 banks1026
abbrev a1026 := r1026.flatMap (kidsL 1005563963 (pairsMask 1005563963) (packedGuard 24) 9)
set_option maxRecDepth 100000 in
lemma blocks1026 : (a1026.drop 0).all (testF 1005563963 (packedGuard 24) 9) = true := (prependWin 1 (fourWin 1 (fourWin 1 (fourWin 1 (fourWin 1 (fourWin 1 (fourWin 1 (fourWin 1 (fourWin 1 (fourWin 1 (by decide +kernel)))))))))))
set_option maxRecDepth 100000 in
lemma checked1026 : audit 1755 1005563963 10 cuts1026 banks1026 = true := assembleAudit (by decide +kernel) (across r1026 (by decide +kernel) blocks1026)
set_option maxRecDepth 100000 in
lemma s1026 : No 1755 1005563963 10 := testCuts (addCut s1000 (addCut s1002 (addCut s1003 (addCut s1004 (addCut s1005 (addCut s1006 (addCut s1007 (addCut s1008 (addCut s1009 (addCut s1010 (addCut s1011 (addCut s1012 (addCut s1013 (addCut s1014 (addCut s1016 (addCut s1017 (addCut s1018 (addCut s1019 (addCut s1020 (addCut s1021 (addCut s1022 (addCut s1023 (addCut s1024 (addCut s1025 startCuts)))))))))))))))))))))))) startStocks checked1026
lemma s1027 : No 1755 1005567739 11 := testCuts (addCut s1026 startCuts) startStocks
lemma s1028 : No 1785 64356331579 11 := reusePerm [(11,35),(10,34),(9,33),(7,31),(6,30)] s1027
lemma s1059 : No 1788 64356331579 11 := reuseStock s1058
abbrev r1060 := starting 1789 64356331579 11 [(64356331520,10),(63366475835,10),(1005563963,10),(63265546298,9),(55630049331,9),(46903767083,9),(29451202587,10),(64356089915,9),(64340865083,9),(63265546240,8),(55629840435,8),(46903590955,8),(971477049,8),(869216307,8),(732868651,8),(46182346795,8),(64356089856,8),(1005563904,8),(1005322299,8),(63366234171,8),(15708219,8),(55629840384,7),(46903590912,7),(63250341888,7)] [1757, 1773, 1781, 1785, 1788]
def f1060 (k : Nat) (s : St) := !noptF 64356331579 2557255681 61799075898 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffffff 60) 0xfffffffffffffff) 60) 0xfffffffffffffff) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820820 60) 0x820820820820820) 60) 0x820820820820820) k s.ls s.pz s.ws
abbrev c1060 := kidsL 64356331579 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffffff 60) 0xfffffffffffffff) 60) 0xfffffffffffffff) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820820 60) 0x820820820820820) 60) 0x820820820820820)
namespace P1060
def w0 : W := wire 0x3b 0x7fff (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7800f 60) 0x1e003c007800f) 60) 0x1e003c007800f) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x41040 60) 0x41000000000) 60) 0x40000000000001) 0x0
def w1 : W := wire 0x3b000 0x1fffffff8000 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x380070 60) 0xe001c00380070) 60) 0xe001c00380070) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1040 60) 0x41001000000041) 60) 0x40000000000) 0x0
def w2 : W := wire 0xec0000 (Nat.lor (Nat.shiftLeft 0x1fffffffffff 60) 0xfffe00000000000) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x400080 60) 0x10002000400080) 60) 0x10002000400080) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40000 60) 0x0) 60) 0x1000000000000) 0x0
def w3 : W := wire 0x3b000000 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fff 60) 0xfffe00000000000) 60) 0x0) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3800700 60) 0xe001c003800700) 60) 0xe001c003800700) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0x40000040000000) 60) 0x40) 0x0
def w4 : W := wire 0xec0000000 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fff8000 60) 0x0) 60) 0x0) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3c007800 60) 0xf001e003c007800) 60) 0xf001e003c007800) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0x1040001041000) 60) 0x1000) 0x0
def w5 : W := wire 0x41041001 0xfffe00000007fff (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4880910 60) 0x122024404880910) 60) 0x122024404880910) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40000 60) 0x0) 60) 0x40000000040000) 0x0
def w6 : W := wire 0x82082002 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fff8000 60) 0x7fff) 60) 0x3fff8000) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1008201 60) 0x40208041008201) 60) 0x40208041008201) (Nat.lor (Nat.shiftLeft 0x1000 60) 0x0) 0x0
def w7 : W := wire 0x208208008 (Nat.lor (Nat.shiftLeft 0xfffe0003fff8000 60) 0x1fffc0000000) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8011002 60) 0x200440088011002) 60) 0x200440088011002) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40 60) 0x40001) 60) 0x1000000) 0x0
def w8 : W := wire 0x410410010 (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fff 60) 0x1fffc0000000) 60) 0x0) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10122024 60) 0x404880910122024) 60) 0x404880910122024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1000 60) 0x41000040) 60) 0x40000000) 0x0
def w9 : W := orW w1 w0
def w10 : W := orW w2 w0
def w11 : W := orW w5 w0
def w12 : W := orW w6 w0
def w13 : W := orW w7 w0
def w14 : W := orW w8 w0
def w15 : W := orW w2 w1
def w16 : W := orW w3 w1
def w17 : W := orW w4 w1
def w18 : W := orW w5 w1
def w19 : W := orW w6 w1
def w20 : W := orW w7 w1
def w21 : W := orW w8 w1
def w22 : W := orW w3 w2
def w23 : W := orW w4 w2
def w24 : W := orW w5 w2
def w25 : W := orW w6 w2
def w26 : W := orW w7 w2
def w27 : W := orW w8 w2
def w28 : W := orW w5 w3
def w29 : W := orW w6 w3
def w30 : W := orW w7 w3
def w31 : W := orW w8 w3
def w32 : W := orW w5 w4
def w33 : W := orW w6 w4
def w34 : W := orW w7 w4
def w35 : W := orW w8 w4
def w36 : W := orW w6 w5
def w37 : W := orW w7 w5
def w38 : W := orW w8 w5
def w39 : W := orW w7 w6
def w40 : W := orW w8 w6
def w41 : W := orW w8 w7
def w42 : W := notW 64356331579 (pairsMask 64356331579) w1
def w43 : W := notW 64356331579 (pairsMask 64356331579) w2
def w44 : W := notW 64356331579 (pairsMask 64356331579) w5
def w45 : W := notW 64356331579 (pairsMask 64356331579) w6
def w46 : W := notW 64356331579 (pairsMask 64356331579) w7
def w47 : W := notW 64356331579 (pairsMask 64356331579) w8
def z0 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x860821 60) 0x820860861861820) 60) 0x861821861860820)
def z1 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x821861 60) 0x861861861861861) 60) 0x860861861860820)
def z2 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x821861 60) 0x861861861861861) 60) 0x821861861820820)
def z3 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x861861 60) 0x861861861861861) 60) 0x861861861860820)
def z4 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x861861 60) 0x861861861860861) 60) 0x861861861860820)
def z5 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x861821 60) 0x861861861821860) 60) 0x861861860860820)
def z6 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x860861 60) 0x861861820861821) 60) 0x861861821860820)
def z7 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820821 60) 0x820860861861820) 60) 0x860821861860820)
def z8 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820821 60) 0x820860861861820) 60) 0x821821861820820)
def z9 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x860821 60) 0x820860861860820) 60) 0x861821861860820)
def z10 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x821861 60) 0x861861861860861) 60) 0x860861861860820)
def z11 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x821821 60) 0x861861861821860) 60) 0x860861860860820)
def z12 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820861 60) 0x861861820861821) 60) 0x860861821860820)
def z13 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x821861 60) 0x861861861860861) 60) 0x821861861820820)
def z14 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x821821 60) 0x861861861821860) 60) 0x821861860820820)
def z15 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820861 60) 0x861861820861821) 60) 0x821861821820820)
def z16 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x861821 60) 0x861861861820860) 60) 0x861861860860820)
def z17 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x860861 60) 0x861861820860821) 60) 0x861861821860820)
def z18 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x860821 60) 0x861861820821820) 60) 0x861861820860820)
def states : List St := [⟨241723,z0,[w9,w1,w2,w3,w4,w5,w6,w7,w8]⟩,⟨15466555,z1,[w10,w2,w1,w3,w4,w5,w6,w7,w8]⟩,⟨1090785339,z2,[w11,w5,w1,w2,w3,w4,w6,w7,w8]⟩,⟨2181570619,z3,[w12,w1,w2,w3,w4,w5,w7,w8]⟩,⟨2181570619,z4,[w12,w6,w1,w2,w3,w4,w5,w7,w8]⟩,⟨8726282299,z3,[w13,w1,w2,w3,w4,w5,w6,w8]⟩,⟨8726282299,z5,[w13,w7,w1,w2,w3,w4,w5,w6,w8]⟩,⟨17452564539,z3,[w14,w1,w2,w3,w4,w5,w6,w7]⟩,⟨17452564539,z6,[w14,w8,w1,w2,w3,w4,w5,w6,w7]⟩,⟨15708160,z0,[w15,w1,w0,w3,w4,w5,w6,w7,w8]⟩,⟨15708160,z1,[w15,w2,w0,w3,w4,w5,w6,w7,w8]⟩,⟨15708160,z7,[w15,w1,w2,w0,w3,w4,w5,w6,w7,w8]⟩,⟨990097408,z0,[w16,w1,w0,w2,w4,w5,w6,w7,w8]⟩,⟨63351009280,z0,[w17,w1,w0,w2,w3,w5,w6,w7,w8]⟩,⟨1091022849,z3,[w18,w0,w2,w3,w4,w6,w7,w8]⟩,⟨1091022849,z0,[w18,w1,w0,w2,w3,w4,w6,w7,w8]⟩,⟨1091022849,z2,[w18,w5,w0,w2,w3,w4,w6,w7,w8]⟩,⟨1091022849,z8,[w18,w1,w5,w0,w2,w3,w4,w6,w7,w8]⟩,⟨2181804034,z4,[w19,w6,w0,w2,w3,w4,w5,w7,w8]⟩,⟨2181804034,z9,[w19,w1,w6,w0,w2,w3,w4,w5,w7,w8]⟩,⟨8726491144,z5,[w20,w7,w0,w2,w3,w4,w5,w6,w8]⟩,⟨17452740624,z3,[w21,w0,w2,w3,w4,w5,w6,w7]⟩,⟨17452740624,z0,[w21,w1,w0,w2,w3,w4,w5,w6,w7]⟩,⟨17452740624,z6,[w21,w8,w0,w2,w3,w4,w5,w6,w7]⟩,⟨1005322240,z1,[w22,w2,w0,w1,w4,w5,w6,w7,w8]⟩,⟨63366234112,z1,[w23,w2,w0,w1,w3,w5,w6,w7,w8]⟩,⟨1105989633,z2,[w24,w5,w0,w1,w3,w4,w6,w7,w8]⟩,⟨2196512770,z4,[w25,w6,w0,w1,w3,w4,w5,w7,w8]⟩,⟨2196512770,z10,[w25,w2,w6,w0,w1,w3,w4,w5,w7,w8]⟩,⟨8739651592,z5,[w26,w7,w0,w1,w3,w4,w5,w6,w8]⟩,⟨8739651592,z11,[w26,w2,w7,w0,w1,w3,w4,w5,w6,w8]⟩,⟨17463836688,z6,[w27,w8,w0,w1,w3,w4,w5,w6,w7]⟩,⟨17463836688,z12,[w27,w2,w8,w0,w1,w3,w4,w5,w6,w7]⟩,⟨2063863809,z3,[w28,w0,w1,w2,w4,w6,w7,w8]⟩,⟨2063863809,z2,[w28,w5,w0,w1,w2,w4,w6,w7,w8]⟩,⟨3137871874,z3,[w29,w0,w1,w2,w4,w5,w7,w8]⟩,⟨3137871874,z4,[w29,w6,w0,w1,w2,w4,w5,w7,w8]⟩,⟨9581920264,z5,[w30,w7,w0,w1,w2,w4,w5,w6,w8]⟩,⟨18173984784,z6,[w31,w8,w0,w1,w2,w4,w5,w6,w7]⟩,⟨63367811073,z3,[w32,w0,w1,w2,w3,w6,w7,w8]⟩,⟨63367811073,z2,[w32,w5,w0,w1,w2,w3,w6,w7,w8]⟩,⟨63384854530,z4,[w33,w6,w0,w1,w2,w3,w5,w7,w8]⟩,⟨63487115272,z3,[w34,w0,w1,w2,w3,w5,w6,w8]⟩,⟨63487115272,z5,[w34,w7,w0,w1,w2,w3,w5,w6,w8]⟩,⟨63623462928,z3,[w35,w0,w1,w2,w3,w5,w6,w7]⟩,⟨63623462928,z6,[w35,w8,w0,w1,w2,w3,w5,w6,w7]⟩,⟨3272355843,z2,[w36,w5,w0,w1,w2,w3,w4,w7,w8]⟩,⟨3272355843,z4,[w36,w6,w0,w1,w2,w3,w4,w7,w8]⟩,⟨3272355843,z13,[w36,w5,w6,w0,w1,w2,w3,w4,w7,w8]⟩,⟨9817067529,z2,[w37,w5,w0,w1,w2,w3,w4,w6,w8]⟩,⟨9817067529,z5,[w37,w7,w0,w1,w2,w3,w4,w6,w8]⟩,⟨9817067529,z14,[w37,w5,w7,w0,w1,w2,w3,w4,w6,w8]⟩,⟨18543349777,z2,[w38,w5,w0,w1,w2,w3,w4,w6,w7]⟩,⟨18543349777,z6,[w38,w8,w0,w1,w2,w3,w4,w6,w7]⟩,⟨18543349777,z15,[w38,w5,w8,w0,w1,w2,w3,w4,w6,w7]⟩,⟨10907852810,z4,[w39,w6,w0,w1,w2,w3,w4,w5,w8]⟩,⟨10907852810,z5,[w39,w7,w0,w1,w2,w3,w4,w5,w8]⟩,⟨10907852810,z16,[w39,w6,w7,w0,w1,w2,w3,w4,w5,w8]⟩,⟨19634135058,z4,[w40,w6,w0,w1,w2,w3,w4,w5,w7]⟩,⟨19634135058,z6,[w40,w8,w0,w1,w2,w3,w4,w5,w7]⟩,⟨19634135058,z17,[w40,w6,w8,w0,w1,w2,w3,w4,w5,w7]⟩,⟨26178846744,z5,[w41,w7,w0,w1,w2,w3,w4,w5,w6]⟩,⟨26178846744,z6,[w41,w8,w0,w1,w2,w3,w4,w5,w6]⟩,⟨26178846744,z18,[w41,w7,w8,w0,w1,w2,w3,w4,w5,w6]⟩,⟨64356089915,z0,[w42,w0,w2,w3,w4,w5,w6,w7,w8]⟩,⟨64340865083,z1,[w43,w0,w1,w3,w4,w5,w6,w7,w8]⟩,⟨63265546298,z2,[w44,w0,w1,w2,w3,w4,w6,w7,w8]⟩,⟨62174761017,z4,[w45,w0,w1,w2,w3,w4,w5,w7,w8]⟩,⟨55630049331,z5,[w46,w0,w1,w2,w3,w4,w5,w6,w8]⟩,⟨46903767083,z6,[w47,w0,w1,w2,w3,w4,w5,w6,w7]⟩]
end P1060
abbrev a1060 := P1060.states
set_option maxRecDepth 100000 in
lemma eq1060 : r1060.flatMap (c1060 10) = a1060 := by decide +kernel
abbrev d1060_0 := (a1060.drop 0).take 2
abbrev e1060_0 := d1060_0.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_0x0 : win e1060_0 (f1060 9) 0 25 := fiveParts 11 3 2 1 8
set_option maxRecDepth 100000 in
lemma z1060_0x25 : win e1060_0 (f1060 9) 25 22 := fiveParts 3 1 3 6 9
set_option maxRecDepth 100000 in
lemma u1060_0 : (e1060_0.drop 0).all (f1060 9) = true := (joinWin 25 z1060_0x0 (joinWin 22 z1060_0x25 (by decide +kernel)))
set_option maxRecDepth 100000 in
lemma b1060_0 : d1060_0.all (f1060 10) = true := across d1060_0 (by decide +kernel) u1060_0
abbrev d1060_2 := (a1060.drop 2).take 2
abbrev e1060_2 := d1060_2.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_2x0 : win e1060_2 (f1060 9) 0 25 := fiveParts 4 5 5 5 6
set_option maxRecDepth 100000 in
lemma z1060_2x25 : win e1060_2 (f1060 9) 25 25 := fiveParts 7 7 5 1 5
set_option maxRecDepth 100000 in
lemma z1060_2x50 : win e1060_2 (f1060 9) 50 22 := fiveParts 3 4 6 3 6
set_option maxRecDepth 100000 in
lemma u1060_2 : (e1060_2.drop 0).all (f1060 9) = true := (joinWin 25 z1060_2x0 (joinWin 25 z1060_2x25 (joinWin 22 z1060_2x50 (by decide +kernel))))
set_option maxRecDepth 100000 in
lemma b1060_2 : d1060_2.all (f1060 10) = true := across d1060_2 (by decide +kernel) u1060_2
abbrev d1060_4 := (a1060.drop 4).take 2
abbrev e1060_4 := d1060_4.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_4x0 : win e1060_4 (f1060 9) 0 25 := fiveParts 9 5 1 3 7
set_option maxRecDepth 100000 in
lemma z1060_4x25 : win e1060_4 (f1060 9) 25 25 := fiveParts 3 3 8 6 5
set_option maxRecDepth 100000 in
lemma z1060_4x50 : win e1060_4 (f1060 9) 50 25 := fiveParts 7 3 5 3 7
set_option maxRecDepth 100000 in
lemma z1060_4x75 : win e1060_4 (f1060 9) 75 4 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u1060_4 : (e1060_4.drop 0).all (f1060 9) = true := (joinWin 25 z1060_4x0 (joinWin 25 z1060_4x25 (joinWin 25 z1060_4x50 (joinWin 4 z1060_4x75 (by decide +kernel)))))
set_option maxRecDepth 100000 in
lemma b1060_4 : d1060_4.all (f1060 10) = true := across d1060_4 (by decide +kernel) u1060_4
abbrev d1060_6 := (a1060.drop 6).take 2
abbrev e1060_6 := d1060_6.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_6x0 : win e1060_6 (f1060 9) 0 25 := fiveParts 4 4 4 6 7
set_option maxRecDepth 100000 in
lemma z1060_6x25 : win e1060_6 (f1060 9) 25 25 := fiveParts 7 6 4 3 5
set_option maxRecDepth 100000 in
lemma z1060_6x50 : win e1060_6 (f1060 9) 50 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u1060_6 : (e1060_6.drop 0).all (f1060 9) = true := (joinWin 25 z1060_6x0 (joinWin 25 z1060_6x25 (joinWin 1 z1060_6x50 (by decide +kernel))))
set_option maxRecDepth 100000 in
lemma b1060_6 : d1060_6.all (f1060 10) = true := across d1060_6 (by decide +kernel) u1060_6
abbrev d1060_8 := (a1060.drop 8).take 2
abbrev e1060_8 := d1060_8.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_8x0 : win e1060_8 (f1060 9) 0 25 := fiveParts 5 5 6 6 3
set_option maxRecDepth 100000 in
lemma z1060_8x25 : win e1060_8 (f1060 9) 25 22 := fiveParts 5 4 2 3 8
set_option maxRecDepth 100000 in
lemma u1060_8 : (e1060_8.drop 0).all (f1060 9) = true := (joinWin 25 z1060_8x0 (joinWin 22 z1060_8x25 (by decide +kernel)))
set_option maxRecDepth 100000 in
lemma b1060_8 : d1060_8.all (f1060 10) = true := across d1060_8 (by decide +kernel) u1060_8
abbrev d1060_10 := (a1060.drop 10).take 2
abbrev e1060_10 := d1060_10.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_10x0 : win e1060_10 (f1060 9) 0 25 := fiveParts 8 4 4 2 7
set_option maxRecDepth 100000 in
lemma z1060_10x25 : win e1060_10 (f1060 9) 25 25 := fiveParts 5 7 6 3 4
set_option maxRecDepth 100000 in
lemma z1060_10x50 : win e1060_10 (f1060 9) 50 9 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u1060_10 : (e1060_10.drop 0).all (f1060 9) = true := (joinWin 25 z1060_10x0 (joinWin 25 z1060_10x25 (joinWin 9 z1060_10x50 (by decide +kernel))))
set_option maxRecDepth 100000 in
lemma b1060_10 : d1060_10.all (f1060 10) = true := across d1060_10 (by decide +kernel) u1060_10
abbrev d1060_12 := (a1060.drop 12).take 2
abbrev e1060_12 := d1060_12.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_12x0 : win e1060_12 (f1060 9) 0 15 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u1060_12 : (e1060_12.drop 0).all (f1060 9) = true := (joinWin 15 z1060_12x0 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma b1060_12 : d1060_12.all (f1060 10) = true := across d1060_12 (by decide +kernel) u1060_12
abbrev d1060_14 := (a1060.drop 14).take 2
abbrev e1060_14 := d1060_14.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_14x0 : win e1060_14 (f1060 9) 0 25 := fiveParts 11 2 1 4 7 (q := joinRange 1 1 (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
lemma z1060_14x25 : win e1060_14 (f1060 9) 25 25 := fiveParts 4 7 3 4 7
set_option maxRecDepth 100000 in
lemma z1060_14x50 : win e1060_14 (f1060 9) 50 23 := fiveParts 6 2 3 4 8
set_option maxRecDepth 100000 in
lemma u1060_14 : (e1060_14.drop 0).all (f1060 9) = true := (joinWin 25 z1060_14x0 (joinWin 25 z1060_14x25 (joinWin 23 z1060_14x50 (by decide +kernel))))
set_option maxRecDepth 100000 in
lemma b1060_14 : d1060_14.all (f1060 10) = true := across d1060_14 (by decide +kernel) u1060_14
abbrev d1060_16 := (a1060.drop 16).take 2
abbrev e1060_16 := d1060_16.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_16x0 : win e1060_16 (f1060 9) 0 25 := fiveParts 8 5 3 3 6
set_option maxRecDepth 100000 in
lemma z1060_16x25 : win e1060_16 (f1060 9) 25 25 := fiveParts 5 7 6 4 3
set_option maxRecDepth 100000 in
lemma z1060_16x50 : win e1060_16 (f1060 9) 50 5 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u1060_16 : (e1060_16.drop 0).all (f1060 9) = true := (joinWin 25 z1060_16x0 (joinWin 25 z1060_16x25 (joinWin 5 z1060_16x50 (by decide +kernel))))
set_option maxRecDepth 100000 in
lemma b1060_16 : d1060_16.all (f1060 10) = true := across d1060_16 (by decide +kernel) u1060_16
abbrev d1060_18 := (a1060.drop 18).take 2
abbrev e1060_18 := d1060_18.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_18x0 : win e1060_18 (f1060 9) 0 25 := fiveParts 5 4 4 5 7
set_option maxRecDepth 100000 in
lemma z1060_18x25 : win e1060_18 (f1060 9) 25 25 := fiveParts 6 6 4 2 7
set_option maxRecDepth 100000 in
lemma u1060_18 : (e1060_18.drop 0).all (f1060 9) = true := (joinWin 25 z1060_18x0 (joinWin 25 z1060_18x25 (by decide +kernel)))
set_option maxRecDepth 100000 in
lemma b1060_18 : d1060_18.all (f1060 10) = true := across d1060_18 (by decide +kernel) u1060_18
abbrev d1060_20 := (a1060.drop 20).take 2
abbrev e1060_20 := d1060_20.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_20x0 : win e1060_20 (f1060 9) 0 25 := fiveParts 5 3 7 7 3
set_option maxRecDepth 100000 in
lemma z1060_20x25 : win e1060_20 (f1060 9) 25 16 := fiveParts 5 2 3 3 3
set_option maxRecDepth 100000 in
lemma u1060_20 : (e1060_20.drop 0).all (f1060 9) = true := (joinWin 25 z1060_20x0 (joinWin 16 z1060_20x25 (by decide +kernel)))
set_option maxRecDepth 100000 in
lemma b1060_20 : d1060_20.all (f1060 10) = true := across d1060_20 (by decide +kernel) u1060_20
abbrev d1060_22 := (a1060.drop 22).take 2
abbrev e1060_22 := d1060_22.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_22x0 : win e1060_22 (f1060 9) 0 25 := fiveParts 4 5 5 5 6
set_option maxRecDepth 100000 in
lemma z1060_22x25 : win e1060_22 (f1060 9) 25 4 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u1060_22 : (e1060_22.drop 0).all (f1060 9) = true := (joinWin 25 z1060_22x0 (joinWin 4 z1060_22x25 (by decide +kernel)))
set_option maxRecDepth 100000 in
lemma b1060_22 : d1060_22.all (f1060 10) = true := across d1060_22 (by decide +kernel) u1060_22
abbrev d1060_24 := (a1060.drop 24).take 2
abbrev e1060_24 := d1060_24.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_24x0 : win e1060_24 (f1060 9) 0 25 := fiveParts 10 4 3 3 5
set_option maxRecDepth 100000 in
lemma z1060_24x25 : win e1060_24 (f1060 9) 25 25 := fiveParts 3 4 4 6 8
set_option maxRecDepth 100000 in
lemma z1060_24x50 : win e1060_24 (f1060 9) 50 6 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u1060_24 : (e1060_24.drop 0).all (f1060 9) = true := (joinWin 25 z1060_24x0 (joinWin 25 z1060_24x25 (joinWin 6 z1060_24x50 (by decide +kernel))))
set_option maxRecDepth 100000 in
lemma b1060_24 : d1060_24.all (f1060 10) = true := across d1060_24 (by decide +kernel) u1060_24
abbrev d1060_26 := (a1060.drop 26).take 2
abbrev e1060_26 := d1060_26.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_26x0 : win e1060_26 (f1060 9) 0 25 := fiveParts 5 4 4 6 6
set_option maxRecDepth 100000 in
lemma z1060_26x25 : win e1060_26 (f1060 9) 25 25 := fiveParts 7 5 4 4 5
set_option maxRecDepth 100000 in
lemma z1060_26x50 : win e1060_26 (f1060 9) 50 11 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u1060_26 : (e1060_26.drop 0).all (f1060 9) = true := (joinWin 25 z1060_26x0 (joinWin 25 z1060_26x25 (joinWin 11 z1060_26x50 (by decide +kernel))))
set_option maxRecDepth 100000 in
lemma b1060_26 : d1060_26.all (f1060 10) = true := across d1060_26 (by decide +kernel) u1060_26
abbrev d1060_28 := (a1060.drop 28).take 2
abbrev e1060_28 := d1060_28.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_28x0 : win e1060_28 (f1060 9) 0 25 := fiveParts 3 7 3 4 8
set_option maxRecDepth 100000 in
lemma z1060_28x25 : win e1060_28 (f1060 9) 25 25 := fiveParts 6 5 3 4 7
set_option maxRecDepth 100000 in
lemma z1060_28x50 : win e1060_28 (f1060 9) 50 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u1060_28 : (e1060_28.drop 0).all (f1060 9) = true := (joinWin 25 z1060_28x0 (joinWin 25 z1060_28x25 (joinWin 2 z1060_28x50 (by decide +kernel))))
set_option maxRecDepth 100000 in
lemma b1060_28 : d1060_28.all (f1060 10) = true := across d1060_28 (by decide +kernel) u1060_28
abbrev d1060_30 := (a1060.drop 30).take 2
abbrev e1060_30 := d1060_30.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_30x0 : win e1060_30 (f1060 9) 0 25 := fiveParts 4 7 4 5 5
set_option maxRecDepth 100000 in
lemma z1060_30x25 : win e1060_30 (f1060 9) 25 14 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u1060_30 : (e1060_30.drop 0).all (f1060 9) = true := (joinWin 25 z1060_30x0 (joinWin 14 z1060_30x25 (by decide +kernel)))
set_option maxRecDepth 100000 in
lemma b1060_30 : d1060_30.all (f1060 10) = true := across d1060_30 (by decide +kernel) u1060_30
abbrev d1060_32 := (a1060.drop 32).take 2
abbrev e1060_32 := d1060_32.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_32x0 : win e1060_32 (f1060 9) 0 25 := fiveParts 7 7 5 3 3
set_option maxRecDepth 100000 in
lemma z1060_32x25 : win e1060_32 (f1060 9) 25 25 := fiveParts 7 2 1 6 9
set_option maxRecDepth 100000 in
lemma z1060_32x50 : win e1060_32 (f1060 9) 50 18 := fiveParts 5 4 2 2 5
set_option maxRecDepth 100000 in
lemma u1060_32 : (e1060_32.drop 0).all (f1060 9) = true := (joinWin 25 z1060_32x0 (joinWin 25 z1060_32x25 (joinWin 18 z1060_32x50 (by decide +kernel))))
set_option maxRecDepth 100000 in
lemma b1060_32 : d1060_32.all (f1060 10) = true := across d1060_32 (by decide +kernel) u1060_32
abbrev d1060_34 := (a1060.drop 34).take 2
abbrev e1060_34 := d1060_34.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_34x0 : win e1060_34 (f1060 9) 0 25 := fiveParts 9 4 2 2 8
set_option maxRecDepth 100000 in
lemma z1060_34x25 : win e1060_34 (f1060 9) 25 25 := fiveParts 6 7 4 4 4
set_option maxRecDepth 100000 in
lemma z1060_34x50 : win e1060_34 (f1060 9) 50 25 := fiveParts 2 4 5 5 9
set_option maxRecDepth 100000 in
lemma z1060_34x75 : win e1060_34 (f1060 9) 75 8 := fiveParts 1 1 3 1 2
set_option maxRecDepth 100000 in
lemma u1060_34 : (e1060_34.drop 0).all (f1060 9) = true := (joinWin 25 z1060_34x0 (joinWin 25 z1060_34x25 (joinWin 25 z1060_34x50 (joinWin 8 z1060_34x75 (by decide +kernel)))))
set_option maxRecDepth 100000 in
lemma b1060_34 : d1060_34.all (f1060 10) = true := across d1060_34 (by decide +kernel) u1060_34
abbrev d1060_36 := (a1060.drop 36).take 2
abbrev e1060_36 := d1060_36.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_36x0 : win e1060_36 (f1060 9) 0 25 := fiveParts 9 4 2 4 6
set_option maxRecDepth 100000 in
lemma z1060_36x25 : win e1060_36 (f1060 9) 25 25 := fiveParts 3 5 6 5 6
set_option maxRecDepth 100000 in
lemma z1060_36x50 : win e1060_36 (f1060 9) 50 16 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u1060_36 : (e1060_36.drop 0).all (f1060 9) = true := (joinWin 25 z1060_36x0 (joinWin 25 z1060_36x25 (joinWin 16 z1060_36x50 (by decide +kernel))))
set_option maxRecDepth 100000 in
lemma b1060_36 : d1060_36.all (f1060 10) = true := across d1060_36 (by decide +kernel) u1060_36
abbrev d1060_38 := (a1060.drop 38).take 2
abbrev e1060_38 := d1060_38.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_38x0 : win e1060_38 (f1060 9) 0 25 := fiveParts 6 4 7 2 6
set_option maxRecDepth 100000 in
lemma z1060_38x25 : win e1060_38 (f1060 9) 25 10 := fiveParts 5 1 1 1 2
set_option maxRecDepth 100000 in
lemma u1060_38 : (e1060_38.drop 0).all (f1060 9) = true := (joinWin 25 z1060_38x0 (joinWin 10 z1060_38x25 (by decide +kernel)))
set_option maxRecDepth 100000 in
lemma b1060_38 : d1060_38.all (f1060 10) = true := across d1060_38 (by decide +kernel) u1060_38
abbrev d1060_40 := (a1060.drop 40).take 2
abbrev e1060_40 := d1060_40.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_40x0 : win e1060_40 (f1060 9) 0 22 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u1060_40 : (e1060_40.drop 0).all (f1060 9) = true := (joinWin 22 z1060_40x0 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma b1060_40 : d1060_40.all (f1060 10) = true := across d1060_40 (by decide +kernel) u1060_40
abbrev d1060_42 := (a1060.drop 42).take 2
abbrev e1060_42 := d1060_42.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_42x0 : win e1060_42 (f1060 9) 0 20 := fiveParts 6 3 2 3 6
set_option maxRecDepth 100000 in
lemma u1060_42 : (e1060_42.drop 0).all (f1060 9) = true := (joinWin 20 z1060_42x0 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma b1060_42 : d1060_42.all (f1060 10) = true := across d1060_42 (by decide +kernel) u1060_42
abbrev d1060_44 := (a1060.drop 44).take 2
abbrev e1060_44 := d1060_44.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_44x0 : win e1060_44 (f1060 9) 0 22 := fiveParts 4 7 2 1 8
set_option maxRecDepth 100000 in
lemma u1060_44 : (e1060_44.drop 0).all (f1060 9) = true := (joinWin 22 z1060_44x0 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma b1060_44 : d1060_44.all (f1060 10) = true := across d1060_44 (by decide +kernel) u1060_44
abbrev d1060_46 := (a1060.drop 46).take 2
abbrev e1060_46 := d1060_46.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_46x0 : win e1060_46 (f1060 9) 0 19 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u1060_46 : (e1060_46.drop 0).all (f1060 9) = true := (joinWin 19 z1060_46x0 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma b1060_46 : d1060_46.all (f1060 10) = true := across d1060_46 (by decide +kernel) u1060_46
abbrev d1060_48 := (a1060.drop 48).take 2
abbrev e1060_48 := d1060_48.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_48x0 : win e1060_48 (f1060 9) 0 25 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z1060_48x25 : win e1060_48 (f1060 9) 25 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u1060_48 : (e1060_48.drop 0).all (f1060 9) = true := (joinWin 25 z1060_48x0 (joinWin 8 z1060_48x25 (by decide +kernel)))
set_option maxRecDepth 100000 in
lemma b1060_48 : d1060_48.all (f1060 10) = true := across d1060_48 (by decide +kernel) u1060_48
abbrev d1060_50 := (a1060.drop 50).take 2
abbrev e1060_50 := d1060_50.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_50x0 : win e1060_50 (f1060 9) 0 25 := fiveParts 5 3 7 5 5
set_option maxRecDepth 100000 in
lemma z1060_50x25 : win e1060_50 (f1060 9) 25 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u1060_50 : (e1060_50.drop 0).all (f1060 9) = true := (joinWin 25 z1060_50x0 (joinWin 2 z1060_50x25 (by decide +kernel)))
set_option maxRecDepth 100000 in
lemma b1060_50 : d1060_50.all (f1060 10) = true := across d1060_50 (by decide +kernel) u1060_50
abbrev d1060_52 := (a1060.drop 52).take 2
abbrev e1060_52 := d1060_52.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_52x0 : win e1060_52 (f1060 9) 0 12 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u1060_52 : (e1060_52.drop 0).all (f1060 9) = true := (joinWin 12 z1060_52x0 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma b1060_52 : d1060_52.all (f1060 10) = true := across d1060_52 (by decide +kernel) u1060_52
abbrev d1060_54 := (a1060.drop 54).take 2
abbrev e1060_54 := d1060_54.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_54x0 : win e1060_54 (f1060 9) 0 22 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u1060_54 : (e1060_54.drop 0).all (f1060 9) = true := (joinWin 22 z1060_54x0 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma b1060_54 : d1060_54.all (f1060 10) = true := across d1060_54 (by decide +kernel) u1060_54
abbrev d1060_56 := (a1060.drop 56).take 2
abbrev e1060_56 := d1060_56.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_56x0 : win e1060_56 (f1060 9) 0 25 := fiveParts 3 4 5 7 6
set_option maxRecDepth 100000 in
lemma z1060_56x25 : win e1060_56 (f1060 9) 25 5 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u1060_56 : (e1060_56.drop 0).all (f1060 9) = true := (joinWin 25 z1060_56x0 (joinWin 5 z1060_56x25 (by decide +kernel)))
set_option maxRecDepth 100000 in
lemma b1060_56 : d1060_56.all (f1060 10) = true := across d1060_56 (by decide +kernel) u1060_56
abbrev d1060_58 := (a1060.drop 58).take 2
abbrev e1060_58 := d1060_58.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_58x0 : win e1060_58 (f1060 9) 0 10 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u1060_58 : (e1060_58.drop 0).all (f1060 9) = true := (joinWin 10 z1060_58x0 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma b1060_58 : d1060_58.all (f1060 10) = true := across d1060_58 (by decide +kernel) u1060_58
abbrev d1060_60 := (a1060.drop 60).take 2
abbrev e1060_60 := d1060_60.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_60x0 : win e1060_60 (f1060 9) 0 25 := fiveParts 5 7 5 3 5
set_option maxRecDepth 100000 in
lemma z1060_60x25 : win e1060_60 (f1060 9) 25 13 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u1060_60 : (e1060_60.drop 0).all (f1060 9) = true := (joinWin 25 z1060_60x0 (joinWin 13 z1060_60x25 (by decide +kernel)))
set_option maxRecDepth 100000 in
lemma b1060_60 : d1060_60.all (f1060 10) = true := across d1060_60 (by decide +kernel) u1060_60
abbrev d1060_62 := (a1060.drop 62).take 2
abbrev e1060_62 := d1060_62.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_62x0 : win e1060_62 (f1060 9) 0 25 := fiveParts 3 5 5 5 7
set_option maxRecDepth 100000 in
lemma z1060_62x25 : win e1060_62 (f1060 9) 25 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u1060_62 : (e1060_62.drop 0).all (f1060 9) = true := (joinWin 25 z1060_62x0 (joinWin 7 z1060_62x25 (by decide +kernel)))
set_option maxRecDepth 100000 in
lemma b1060_62 : d1060_62.all (f1060 10) = true := across d1060_62 (by decide +kernel) u1060_62
abbrev d1060_64 := (a1060.drop 64).take 2
abbrev e1060_64 := d1060_64.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_64x0 : win e1060_64 (f1060 9) 0 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u1060_64 : (e1060_64.drop 0).all (f1060 9) = true := (joinWin 3 z1060_64x0 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma b1060_64 : d1060_64.all (f1060 10) = true := across d1060_64 (by decide +kernel) u1060_64
abbrev d1060_66 := (a1060.drop 66).take 2
abbrev e1060_66 := d1060_66.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_66x0 : win e1060_66 (f1060 9) 0 18 := fiveParts 4 3 4 3 4
set_option maxRecDepth 100000 in
lemma u1060_66 : (e1060_66.drop 0).all (f1060 9) = true := (joinWin 18 z1060_66x0 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma b1060_66 : d1060_66.all (f1060 10) = true := across d1060_66 (by decide +kernel) u1060_66
abbrev d1060_68 := (a1060.drop 68).take 2
abbrev e1060_68 := d1060_68.flatMap (c1060 9)
set_option maxRecDepth 100000 in
lemma z1060_68x0 : win e1060_68 (f1060 9) 0 19 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u1060_68 : (e1060_68.drop 0).all (f1060 9) = true := (joinWin 19 z1060_68x0 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma b1060_68 : d1060_68.all (f1060 10) = true := across d1060_68 (by decide +kernel) u1060_68
set_option maxRecDepth 100000 in
lemma v1060 : (a1060.drop 70).all (f1060 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma v1060_68 : (a1060.drop 68).all (f1060 10) = true := catAll _ _ 68 2 b1060_68 v1060
set_option maxRecDepth 100000 in
lemma v1060_66 : (a1060.drop 66).all (f1060 10) = true := catAll _ _ 66 2 b1060_66 v1060_68
set_option maxRecDepth 100000 in
lemma v1060_64 : (a1060.drop 64).all (f1060 10) = true := catAll _ _ 64 2 b1060_64 v1060_66
set_option maxRecDepth 100000 in
lemma v1060_62 : (a1060.drop 62).all (f1060 10) = true := catAll _ _ 62 2 b1060_62 v1060_64
set_option maxRecDepth 100000 in
lemma v1060_60 : (a1060.drop 60).all (f1060 10) = true := catAll _ _ 60 2 b1060_60 v1060_62
set_option maxRecDepth 100000 in
lemma v1060_58 : (a1060.drop 58).all (f1060 10) = true := catAll _ _ 58 2 b1060_58 v1060_60
set_option maxRecDepth 100000 in
lemma v1060_56 : (a1060.drop 56).all (f1060 10) = true := catAll _ _ 56 2 b1060_56 v1060_58
set_option maxRecDepth 100000 in
lemma v1060_54 : (a1060.drop 54).all (f1060 10) = true := catAll _ _ 54 2 b1060_54 v1060_56
set_option maxRecDepth 100000 in
lemma v1060_52 : (a1060.drop 52).all (f1060 10) = true := catAll _ _ 52 2 b1060_52 v1060_54
set_option maxRecDepth 100000 in
lemma v1060_50 : (a1060.drop 50).all (f1060 10) = true := catAll _ _ 50 2 b1060_50 v1060_52
set_option maxRecDepth 100000 in
lemma v1060_48 : (a1060.drop 48).all (f1060 10) = true := catAll _ _ 48 2 b1060_48 v1060_50
set_option maxRecDepth 100000 in
lemma v1060_46 : (a1060.drop 46).all (f1060 10) = true := catAll _ _ 46 2 b1060_46 v1060_48
set_option maxRecDepth 100000 in
lemma v1060_44 : (a1060.drop 44).all (f1060 10) = true := catAll _ _ 44 2 b1060_44 v1060_46
set_option maxRecDepth 100000 in
lemma v1060_42 : (a1060.drop 42).all (f1060 10) = true := catAll _ _ 42 2 b1060_42 v1060_44
set_option maxRecDepth 100000 in
lemma v1060_40 : (a1060.drop 40).all (f1060 10) = true := catAll _ _ 40 2 b1060_40 v1060_42
set_option maxRecDepth 100000 in
lemma v1060_38 : (a1060.drop 38).all (f1060 10) = true := catAll _ _ 38 2 b1060_38 v1060_40
set_option maxRecDepth 100000 in
lemma v1060_36 : (a1060.drop 36).all (f1060 10) = true := catAll _ _ 36 2 b1060_36 v1060_38
set_option maxRecDepth 100000 in
lemma v1060_34 : (a1060.drop 34).all (f1060 10) = true := catAll _ _ 34 2 b1060_34 v1060_36
set_option maxRecDepth 100000 in
lemma v1060_32 : (a1060.drop 32).all (f1060 10) = true := catAll _ _ 32 2 b1060_32 v1060_34
set_option maxRecDepth 100000 in
lemma v1060_30 : (a1060.drop 30).all (f1060 10) = true := catAll _ _ 30 2 b1060_30 v1060_32
set_option maxRecDepth 100000 in
lemma v1060_28 : (a1060.drop 28).all (f1060 10) = true := catAll _ _ 28 2 b1060_28 v1060_30
set_option maxRecDepth 100000 in
lemma v1060_26 : (a1060.drop 26).all (f1060 10) = true := catAll _ _ 26 2 b1060_26 v1060_28
set_option maxRecDepth 100000 in
lemma v1060_24 : (a1060.drop 24).all (f1060 10) = true := catAll _ _ 24 2 b1060_24 v1060_26
set_option maxRecDepth 100000 in
lemma v1060_22 : (a1060.drop 22).all (f1060 10) = true := catAll _ _ 22 2 b1060_22 v1060_24
set_option maxRecDepth 100000 in
lemma v1060_20 : (a1060.drop 20).all (f1060 10) = true := catAll _ _ 20 2 b1060_20 v1060_22
set_option maxRecDepth 100000 in
lemma v1060_18 : (a1060.drop 18).all (f1060 10) = true := catAll _ _ 18 2 b1060_18 v1060_20
set_option maxRecDepth 100000 in
lemma v1060_16 : (a1060.drop 16).all (f1060 10) = true := catAll _ _ 16 2 b1060_16 v1060_18
set_option maxRecDepth 100000 in
lemma v1060_14 : (a1060.drop 14).all (f1060 10) = true := catAll _ _ 14 2 b1060_14 v1060_16
set_option maxRecDepth 100000 in
lemma v1060_12 : (a1060.drop 12).all (f1060 10) = true := catAll _ _ 12 2 b1060_12 v1060_14
set_option maxRecDepth 100000 in
lemma v1060_10 : (a1060.drop 10).all (f1060 10) = true := catAll _ _ 10 2 b1060_10 v1060_12
set_option maxRecDepth 100000 in
lemma v1060_8 : (a1060.drop 8).all (f1060 10) = true := catAll _ _ 8 2 b1060_8 v1060_10
set_option maxRecDepth 100000 in
lemma v1060_6 : (a1060.drop 6).all (f1060 10) = true := catAll _ _ 6 2 b1060_6 v1060_8
set_option maxRecDepth 100000 in
lemma v1060_4 : (a1060.drop 4).all (f1060 10) = true := catAll _ _ 4 2 b1060_4 v1060_6
set_option maxRecDepth 100000 in
lemma v1060_2 : (a1060.drop 2).all (f1060 10) = true := catAll _ _ 2 2 b1060_2 v1060_4
set_option maxRecDepth 100000 in
lemma v1060_0 : (a1060.drop 0).all (f1060 10) = true := catAll _ _ 0 2 b1060_0 v1060_2
set_option maxRecDepth 100000 in
lemma checked1060 : audit 1789 64356331579 11 [(64356331520,10),(63366475835,10),(1005563963,10),(63265546298,9),(55630049331,9),(46903767083,9),(29451202587,10),(64356089915,9),(64340865083,9),(63265546240,8),(55629840435,8),(46903590955,8),(971477049,8),(869216307,8),(732868651,8),(46182346795,8),(64356089856,8),(1005563904,8),(1005322299,8),(63366234171,8),(15708219,8),(55629840384,7),(46903590912,7),(63250341888,7)] [1757, 1773, 1781, 1785, 1788] = true := assembleAudit (by decide +kernel) (across r1060 (by decide +kernel) (by change (r1060.flatMap (c1060 10)).all (f1060 10) = true; rw [eq1060]; exact v1060_0))
lemma s1060 : No 1789 64356331579 11 := testCuts (addCut s822 (addCut s895 (addCut s126 (addCut s896 (addCut s898 (addCut s899 (addCut s900 (addCut s901 (addCut s902 (addCut s769 (addCut s897 (addCut s903 (addCut s904 (addCut s905 (addCut s906 (addCut s823 (addCut s772 (addCut s770 (addCut s908 (addCut s826 (addCut s824 (addCut s771 (addCut s773 (addCut s774 startCuts)))))))))))))))))))))))) (addStock s927 (addStock s957 (addStock s998 (addStock s1028 (addStock s1059 startStocks))))) checked1060
end PEqualNP.Outside.L_meta_134507_aux.Certificate
namespace PEqualNP.Outside.L_meta_134507_aux
open PEqualNP.Outside.L_meta_134507_aux.Certificate PEqualNP.Outside.L_meta_134507_aux.Compact in
theorem archivedPart : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6852223361 (6 * i.val + j.val)) C) ∧ (∃ P : Nat → Finset Nat → Prop,
  (∀ s, 2557255681 ∈ s → P 0 s) ∧
  (∀ j s, P j s → P (j+1) s) ∧
  (∀ j s a v z, a ∈ s → v ∈ s → a ≠ v → z ≠ 0 → z ≠ 64356331579 →
    (z = a &&& v ∨ z = a ||| v) → P j (insert z s) → P (j+1) s) ∧
  (∀ j s a, a ∈ s → 64356331579 ^^^ a ≠ 0 → 64356331579 ^^^ a ≠ 64356331579 →
    P j (insert (64356331579 ^^^ a) s) → P (j+1) s) ∧ ¬P 11 ([59,241664,15466496,989855744,1090785281,2181570562,8726282248,17452564496,63350767616] : List Nat).toFinset) := by
  refine ⟨PEqualNP.Outside.L_meta_134507_aux.Construction.upper, ?_⟩
  exact link1060.mpr s1060
end PEqualNP.Outside.L_meta_134507_aux

namespace PEqualNP.Outside.L_meta_134507_aux.Lanes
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
end PEqualNP.Outside.L_meta_134507_aux.Lanes
namespace PEqualNP.Outside.L_meta_134507_aux.Certificate
open PEqualNP.Outside.L_meta_134507_aux.Lanes PEqualNP.Outside.L_meta_134507_aux.Banked PEqualNP.Outside.L_meta_134507_aux.Compact PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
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

end PEqualNP.Outside.L_meta_134507_aux.Certificate
open PEqualNP.Outside.L_meta_134507_aux.Certificate PEqualNP.Outside.L_meta_134507_aux.Compact PEqualNP.Outside.L_meta_134507_aux.Lanes PEqualNP.Outside.L_meta_134507_aux.Banked in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_134507 :
  let upper (t : Nat) : Prop :=
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧ C.size ≤ 14 ∧
      PEqualNP.Represents.Represents (fun (r c : Fin 6) => Nat.testBit t (6 * r.val + c.val)) C
  let allowed (ws : List Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) : Prop :=
    (C.output < 12 → C.output ∈ ws) ∧
    (∀ g ∈ C.gates, ∀ i ∈ g.inputs, i < 12 → i ∈ ws)
  let agrees (t m : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) : Prop :=
    ∀ r c : Fin 6, Nat.testBit m (6 * r.val + c.val) = true →
      C.eval (PEqualNP.Represents.oneEach r c) = Nat.testBit t (6 * r.val + c.val)
  let bound (t m : Nat) (ws : List Nat) (k : Nat) : Prop :=
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
      allowed ws C → agrees t m C → k ≤ C.size
  (upper 6852223361 ∧ bound 6852223361 64356331579 [0, 2, 3, 4, 5, 6, 7, 9, 10] 12) := by
  dsimp only
  refine ⟨PEqualNP.Outside.L_meta_134507_aux.Construction.upper, ?_⟩
  apply bound_of_No (b := 1789) (m := 64356331579) (k := 11) (ws := [0, 2, 3, 4, 5, 6, 7, 9, 10]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact s1060
