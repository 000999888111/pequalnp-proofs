import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125472__k13_aux.Lanes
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
def TARGET_FULL : ℕ := 17607436889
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
lemma hGOAL_eq : enc (allCells.map (fun p => (17607436889 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
theorem refute_core {k : Nat} (main_refute : SubRefute 68719476735 k) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ k)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (17607436889 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
end PEqualNP.Outside.V_meta_125472__k13_aux.Lanes
namespace PEqualNP.Outside.V_meta_125472__k13_aux.Banked
open PEqualNP.Outside.V_meta_125472__k13_aux.Lanes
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
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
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
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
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
end PEqualNP.Outside.V_meta_125472__k13_aux.Banked
namespace PEqualNP.Outside.V_meta_125472__k13_aux.Compact
open PEqualNP.Outside.V_meta_125472__k13_aux.Lanes
open PEqualNP.Outside.V_meta_125472__k13_aux.Banked
def bank (bits : Nat) : List Nat :=
  (List.range 12).filterMap (fun i => if bits.testBit i then some (INP_ALL.getD i 0) else none)
def inputs (b M : Nat) (cuts : List (Nat × Nat)) : List W :=
  let pairs := mkPairs M (TARGET_FULL &&& M) (List.range NM)
  let projected := ((bank b).map (fun w => w &&& M)).filter (fun w => !Nat.beq w 0 && !Nat.beq w M)
  (dedupNat projected []).map (mkW pairs cuts)
def pairsMask (M : Nat) : Nat := 2^(mkPairs M (TARGET_FULL &&& M) (List.range NM)).length-1
def initialStates (k mask guard init : Nat) (ws : List W) : List St :=
  (ws.sublists.filter (okRoot mask guard init k)).map (fun l => ⟨0, init-sumC l, l⟩)
def good (M k mask guard : Nat) (others : List (List Nat)) (s : St) : Bool :=
  under M others s.ws || !noptF M (TARGET_FULL &&& M) (M ^^^ (TARGET_FULL &&& M)) mask guard k s.ls s.pz s.ws
def audit (b M k : Nat) (cuts : List (Nat × Nat)) (others : List Nat) : Bool :=
  let ws := inputs b M cuts
  let lo := TARGET_FULL &&& M
  let mask := pairsMask M
  let guard := packedGuard cuts.length
  let init := packedBInit k cuts
  checkNodeB (bank b) M lo (M ^^^ lo) mask guard init k cuts ws &&
    (initialStates k mask guard init ws).all (good M k mask guard (others.map bank))
def No (b M k : Nat) : Prop := Excluded (bank b) M k
theorem fromAudit {b M k : Nat} {cuts : List (Nat × Nat)} {others : List Nat}
    (passed : audit b M k cuts others = true)
    (hc : ∀ item ∈ cuts, No b item.1 (item.2-1))
    (hb : ∀ e ∈ others, No e M k) : No b M k := by
  unfold audit at passed
  simp only [Bool.and_eq_true] at passed
  apply Banked.prove passed.1 hc (banks := others.map bank)
  · intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact hb e he
  · exact passed.2
theorem weaken {b a M i j : Nat} (sub : stock (bank a) M ⊆ stock (bank b) M)
    (le : i ≤ j) (h : No b M j) : No a M i := Banked.weaker sub le h
end PEqualNP.Outside.V_meta_125472__k13_aux.Compact
namespace PEqualNP.Outside.V_meta_125472__k13_aux.Lanes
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
end PEqualNP.Outside.V_meta_125472__k13_aux.Lanes
namespace PEqualNP.Outside.V_meta_125472__k13_aux.Compact
open PEqualNP.Outside.V_meta_125472__k13_aux.Lanes PEqualNP.Outside.V_meta_125472__k13_aux.Banked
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
end PEqualNP.Outside.V_meta_125472__k13_aux.Compact
namespace PEqualNP.Outside.V_meta_125472__k13_aux.Compact
open PEqualNP.Outside.V_meta_125472__k13_aux.Lanes PEqualNP.Outside.V_meta_125472__k13_aux.Banked
def starting (b M k : Nat) (cs : List (Nat × Nat)) (bs : List Nat) : List St :=
  (initialStates k (pairsMask M) (packedGuard cs.length) (packedBInit k cs) (inputs b M cs)).filter
    (fun s => !under M (bs.map bank) s.ws)
def baseCheck (b M k : Nat) (cs : List (Nat × Nat)) : Bool :=
  checkNodeB (bank b) M (TARGET_FULL &&& M) (M ^^^ (TARGET_FULL &&& M)) (pairsMask M)
    (packedGuard cs.length) (packedBInit k cs) k cs (inputs b M cs)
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
end PEqualNP.Outside.V_meta_125472__k13_aux.Compact
namespace PEqualNP.Outside.V_meta_125472__k13_aux.Construction
def upperCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or,[5,0]⟩,⟨.or,[11,2]⟩,⟨.or,[5,13]⟩,⟨.not,[14]⟩,⟨.or,[3,6]⟩,⟨.or,[12,4]⟩,⟨.or,[15,1]⟩,⟨.or,[9,13]⟩,⟨.or,[16,19]⟩,⟨.or,[7,18]⟩,⟨.and,[10,17]⟩,⟨.and,[20,21]⟩,⟨.or,[22,23]⟩],24⟩
theorem upperFan : PEqualNP.MetaComplexity.FanInTwo upperCircuit := by
  intro g hg
  simp only [upperCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩
theorem upperBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 upperCircuit := by
  decide +kernel
theorem upperSize : upperCircuit.size ≤ 13 := by
  decide +kernel
theorem upperRep : PEqualNP.Represents.Represents
    (fun (i j : Fin 6) => Nat.testBit 17607436889 (6 * i.val + j.val)) upperCircuit := by
  decide +kernel
theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    C.size ≤ 13 ∧
    PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17607436889 (6 * i.val + j.val)) C :=
  ⟨upperCircuit, upperFan, upperBack, upperSize, upperRep⟩
end PEqualNP.Outside.V_meta_125472__k13_aux.Construction
namespace PEqualNP.Outside.V_meta_125472__k13_aux.Certificate
open PEqualNP.Outside.V_meta_125472__k13_aux.Lanes PEqualNP.Outside.V_meta_125472__k13_aux.Banked PEqualNP.Outside.V_meta_125472__k13_aux.Compact
def wire (t l h a b : Nat) : W := ⟨t,l,h,l &&& (l ^^^ h),l ^^^ h,a,b,a ||| b⟩
def andW (u v : W) : W := wire (u.tt &&& v.tt) (u.lo &&& v.lo) (u.hi &&& v.hi) (u.a ||| v.a) (u.b &&& v.b)
def orW (u v : W) : W := wire (u.tt ||| v.tt) (u.lo ||| v.lo) (u.hi ||| v.hi) (u.a &&& v.a) (u.b ||| v.b)
def notW (m mask : Nat) (u : W) : W := wire (m ^^^ u.tt) (mask ^^^ u.lo) (mask ^^^ u.hi) u.b u.a
abbrev win (ss : List St) (f : St → Bool) (j w : Nat) := ((ss.drop j).take w).all f = true
theorem joinWin {ss : List St} {f : St → Bool} {j : Nat} (w : Nat) (h : win ss f j w) (t : (ss.drop (j+w)).all f = true) : (ss.drop j).all f = true := catAll ss f j w h t
abbrev r264 := starting 3502 63250345600 10 [(61069299200,8),(28353603200,8),(63250108032,8),(973319808,8),(61069069824,7),(45801974400,7),(63250341888,7),(167813120,4),(26172556800,6),(45801971712,6),(28353601536,6),(28353496704,6),(939757056,6),(704817792,6),(436315776,6),(973082240,6),(26172458496,5),(939527680,5),(10905231360,5),(704815104,5)] []
def f264 (k : Nat) (s : St) := !noptF 63250345600 17582533120 45667812480 0xfffffffffffffff (Nat.lor (Nat.shiftLeft 0x820820820820820 60) 0x820820820820820) k s.ls s.pz s.ws
abbrev c264 := kidsL 63250345600 0xfffffffffffffff (Nat.lor (Nat.shiftLeft 0x820820820820820 60) 0x820820820820820)
namespace P264
def w0 : W := wire 0xe80 0xfffff 0xc0300c0300c03 (Nat.lor (Nat.shiftLeft 0x41000000000001 60) 0x40041000000000) 0x0
def w1 : W := wire 0x3a000 0x3ff00000 0x701c0701c0701c (Nat.lor (Nat.shiftLeft 0x41040000040 60) 0x1001000) 0x0
def w2 : W := wire 0xe80000000 0xffc000000000000 0xe0380e0380e0380 (Nat.lor (Nat.shiftLeft 0x40040041041000 60) 0x40000040000) 0x0
def w3 : W := wire 0x82002080 0x3ff00000 0x284a1284a1284a1 (Nat.lor (Nat.shiftLeft 0x41000001000 60) 0x1000001000001) 0x0
def w4 : W := wire 0x410010400 0xfffff0000000000 0x280a0280a0280a (Nat.lor (Nat.shiftLeft 0x41000000040000 60) 0x40040040000000) 0x0
def w5 : W := wire 0x820020800 0xffc00 0x942509425094250 (Nat.lor (Nat.shiftLeft 0x1001001000041 60) 0x1040000000040) 0x0
def w6 : W := orW w1 w0
def w7 : W := orW w2 w0
def w8 : W := orW w3 w0
def w9 : W := andW w4 w0
def w10 : W := orW w4 w0
def w11 : W := orW w5 w0
def w12 : W := orW w2 w1
def w13 : W := orW w4 w1
def w14 : W := orW w5 w1
def w15 : W := orW w3 w2
def w16 : W := orW w4 w2
def w17 : W := orW w5 w2
def w18 : W := orW w4 w3
def w19 : W := orW w5 w3
def w20 : W := orW w5 w4
def w21 : W := notW 63250345600 (pairsMask 63250345600) w0
def w22 : W := notW 63250345600 (pairsMask 63250345600) w1
def w23 : W := notW 63250345600 (pairsMask 63250345600) w2
def w24 : W := notW 63250345600 (pairsMask 63250345600) w3
def w25 : W := notW 63250345600 (pairsMask 63250345600) w4
def w26 : W := notW 63250345600 (pairsMask 63250345600) w5
def z0 : Nat := (Nat.lor (Nat.shiftLeft 0x8618a28a28a28a1 60) 0x8628618a1861861)
def z1 : Nat := (Nat.lor (Nat.shiftLeft 0x8a28618628a2862 60) 0x8a28a28a0860861)
def z2 : Nat := (Nat.lor (Nat.shiftLeft 0x8618618628a2861 60) 0x8628618a0860861)
def z3 : Nat := (Nat.lor (Nat.shiftLeft 0x8628628618618a2 60) 0x8a28628a1821861)
def z4 : Nat := (Nat.lor (Nat.shiftLeft 0x8218628618618a1 60) 0x8628218a1821861)
def z5 : Nat := (Nat.lor (Nat.shiftLeft 0x8a28618a28a18a2 60) 0x8a18a28a0861860)
def z6 : Nat := (Nat.lor (Nat.shiftLeft 0x8618618a28a18a1 60) 0x8618618a0861860)
def z7 : Nat := (Nat.lor (Nat.shiftLeft 0x8208a28a28228a0 60) 0x822820821861861)
def z8 : Nat := (Nat.lor (Nat.shiftLeft 0x8208a28a28628a1 60) 0x822821861861861)
def z9 : Nat := (Nat.lor (Nat.shiftLeft 0x8608a18a18a2860 60) 0x8618218a1861821)
def z10 : Nat := (Nat.lor (Nat.shiftLeft 0x862821821861862 60) 0x8a28628a0820861)
def z11 : Nat := (Nat.lor (Nat.shiftLeft 0x861861862862862 60) 0x862862860860861)
def z12 : Nat := (Nat.lor (Nat.shiftLeft 0x8a28a28a28a28a2 60) 0x8a28a28a1861861)
def z13 : Nat := (Nat.lor (Nat.shiftLeft 0x8a18a18a18a2861 60) 0x8a18628a1861821)
def z14 : Nat := (Nat.lor (Nat.shiftLeft 0x8a18608618a2821 60) 0x8a18628a0860821)
def z15 : Nat := (Nat.lor (Nat.shiftLeft 0x8628218618608a2 60) 0x8a18628a0821860)
def z16 : Nat := (Nat.lor (Nat.shiftLeft 0x8618a28a28628a2 60) 0x862862861861861)
def z17 : Nat := (Nat.lor (Nat.shiftLeft 0x8218628618218a2 60) 0x862822861821861)
def z18 : Nat := (Nat.lor (Nat.shiftLeft 0x861861860861861 60) 0x8a18228a1821821)
def z19 : Nat := (Nat.lor (Nat.shiftLeft 0x8618618a28618a2 60) 0x861862860861860)
def z20 : Nat := (Nat.lor (Nat.shiftLeft 0x8a18608a18a1861 60) 0x8a08628a0861820)
def z21 : Nat := (Nat.lor (Nat.shiftLeft 0x8608a18a1862861 60) 0x861822861861821)
def z22 : Nat := (Nat.lor (Nat.shiftLeft 0x8208a28a28a28a0 60) 0x8228208a1861861)
def z23 : Nat := (Nat.lor (Nat.shiftLeft 0x8208a28a28228a2 60) 0x822822821861861)
def states : List St := [⟨241280,z0,[w6,w0,w2,w3,w4,w5]⟩,⟨241280,z1,[w6,w1,w2,w3,w4,w5]⟩,⟨241280,z2,[w6,w0,w1,w2,w3,w4,w5]⟩,⟨62277029504,z0,[w7,w0,w1,w3,w4,w5]⟩,⟨62277029504,z3,[w7,w2,w1,w3,w4,w5]⟩,⟨62277029504,z4,[w7,w0,w2,w1,w3,w4,w5]⟩,⟨2181049984,z5,[w8,w3,w1,w2,w4,w5]⟩,⟨2181049984,z6,[w8,w0,w3,w1,w2,w4,w5]⟩,⟨1024,z7,[w9,w0,w4,w1,w2,w3,w5]⟩,⟨17448373888,z8,[w10,w0,w4,w1,w2,w3,w5]⟩,⟨34896744064,z0,[w11,w0,w1,w2,w3,w4]⟩,⟨34896744064,z9,[w11,w0,w5,w1,w2,w3,w4]⟩,⟨62277263360,z1,[w12,w1,w0,w3,w4,w5]⟩,⟨62277263360,z3,[w12,w2,w0,w3,w4,w5]⟩,⟨62277263360,z10,[w12,w1,w2,w0,w3,w4,w5]⟩,⟨17448543232,z1,[w13,w1,w0,w2,w3,w5]⟩,⟨17448543232,z11,[w13,w1,w4,w0,w2,w3,w5]⟩,⟨34896848896,z12,[w14,w0,w2,w3,w4]⟩,⟨34896848896,z1,[w14,w1,w0,w2,w3,w4]⟩,⟨34896848896,z13,[w14,w5,w0,w2,w3,w4]⟩,⟨34896848896,z14,[w14,w1,w5,w0,w2,w3,w4]⟩,⟨62310588544,z12,[w15,w0,w1,w4,w5]⟩,⟨62310588544,z3,[w15,w2,w0,w1,w4,w5]⟩,⟨62310588544,z5,[w15,w3,w0,w1,w4,w5]⟩,⟨62310588544,z15,[w15,w2,w3,w0,w1,w4,w5]⟩,⟨62545527808,z16,[w16,w4,w0,w1,w3,w5]⟩,⟨62545527808,z17,[w16,w2,w4,w0,w1,w3,w5]⟩,⟨62814029824,z12,[w17,w0,w1,w3,w4]⟩,⟨62814029824,z3,[w17,w2,w0,w1,w3,w4]⟩,⟨62814029824,z13,[w17,w5,w0,w1,w3,w4]⟩,⟨62814029824,z18,[w17,w2,w5,w0,w1,w3,w4]⟩,⟨19629417600,z5,[w18,w3,w0,w1,w2,w5]⟩,⟨19629417600,z16,[w18,w4,w0,w1,w2,w5]⟩,⟨19629417600,z19,[w18,w3,w4,w0,w1,w2,w5]⟩,⟨37077788800,z5,[w19,w3,w0,w1,w2,w4]⟩,⟨37077788800,z13,[w19,w5,w0,w1,w2,w4]⟩,⟨37077788800,z20,[w19,w3,w5,w0,w1,w2,w4]⟩,⟨52345113600,z16,[w20,w4,w0,w1,w2,w3]⟩,⟨52345113600,z13,[w20,w5,w0,w1,w2,w3]⟩,⟨52345113600,z21,[w20,w4,w5,w0,w1,w2,w3]⟩,⟨63250341888,z0,[w21,w1,w2,w3,w4,w5]⟩,⟨63250341888,z22,[w21,w0,w1,w2,w3,w4,w5]⟩,⟨63250108032,z1,[w22,w0,w2,w3,w4,w5]⟩,⟨973319808,z3,[w23,w0,w1,w3,w4,w5]⟩,⟨61069299200,z5,[w24,w0,w1,w2,w4,w5]⟩,⟨45801974400,z16,[w25,w0,w1,w2,w3,w5]⟩,⟨45801974400,z23,[w25,w4,w0,w1,w2,w3,w5]⟩,⟨28353603200,z13,[w26,w0,w1,w2,w3,w4]⟩]
end P264
abbrev a264 := P264.states
set_option maxRecDepth 100000 in
lemma eq264 : r264.flatMap (c264 9) = a264 := by decide +kernel
abbrev d264_0 := (a264.drop 0).take 2
abbrev e264_0 := d264_0.flatMap (c264 8)
set_option maxRecDepth 100000 in
lemma z264_0x0 : win e264_0 (f264 8) 0 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_0x8 : win e264_0 (f264 8) 8 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_0x16 : win e264_0 (f264 8) 16 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_0x24 : win e264_0 (f264 8) 24 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_0x32 : win e264_0 (f264 8) 32 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_0x40 : win e264_0 (f264 8) 40 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_0x48 : win e264_0 (f264 8) 48 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_0x56 : win e264_0 (f264 8) 56 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_0x64 : win e264_0 (f264 8) 64 4 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u264_0 : (e264_0.drop 0).all (f264 8) = true := (joinWin 8 z264_0x0 (joinWin 8 z264_0x8 (joinWin 8 z264_0x16 (joinWin 8 z264_0x24 (joinWin 8 z264_0x32 (joinWin 8 z264_0x40 (joinWin 8 z264_0x48 (joinWin 8 z264_0x56 (joinWin 4 z264_0x64 (by decide +kernel))))))))))
set_option maxRecDepth 100000 in
lemma b264_0 : d264_0.all (f264 9) = true := across d264_0 (by decide +kernel) u264_0
abbrev d264_2 := (a264.drop 2).take 2
abbrev e264_2 := d264_2.flatMap (c264 8)
set_option maxRecDepth 100000 in
lemma z264_2x0 : win e264_2 (f264 8) 0 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_2x8 : win e264_2 (f264 8) 8 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_2x16 : win e264_2 (f264 8) 16 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_2x24 : win e264_2 (f264 8) 24 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_2x32 : win e264_2 (f264 8) 32 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_2x40 : win e264_2 (f264 8) 40 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u264_2 : (e264_2.drop 0).all (f264 8) = true := (joinWin 8 z264_2x0 (joinWin 8 z264_2x8 (joinWin 8 z264_2x16 (joinWin 8 z264_2x24 (joinWin 8 z264_2x32 (joinWin 8 z264_2x40 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
lemma b264_2 : d264_2.all (f264 9) = true := across d264_2 (by decide +kernel) u264_2
abbrev d264_4 := (a264.drop 4).take 2
abbrev e264_4 := d264_4.flatMap (c264 8)
set_option maxRecDepth 100000 in
lemma z264_4x0 : win e264_4 (f264 8) 0 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_4x8 : win e264_4 (f264 8) 8 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_4x16 : win e264_4 (f264 8) 16 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u264_4 : (e264_4.drop 0).all (f264 8) = true := (joinWin 8 z264_4x0 (joinWin 8 z264_4x8 (joinWin 8 z264_4x16 (by decide +kernel))))
set_option maxRecDepth 100000 in
lemma b264_4 : d264_4.all (f264 9) = true := across d264_4 (by decide +kernel) u264_4
abbrev d264_6 := (a264.drop 6).take 2
abbrev e264_6 := d264_6.flatMap (c264 8)
set_option maxRecDepth 100000 in
lemma z264_6x0 : win e264_6 (f264 8) 0 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_6x8 : win e264_6 (f264 8) 8 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_6x16 : win e264_6 (f264 8) 16 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_6x24 : win e264_6 (f264 8) 24 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_6x32 : win e264_6 (f264 8) 32 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_6x40 : win e264_6 (f264 8) 40 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_6x48 : win e264_6 (f264 8) 48 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_6x56 : win e264_6 (f264 8) 56 5 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u264_6 : (e264_6.drop 0).all (f264 8) = true := (joinWin 8 z264_6x0 (joinWin 8 z264_6x8 (joinWin 8 z264_6x16 (joinWin 8 z264_6x24 (joinWin 8 z264_6x32 (joinWin 8 z264_6x40 (joinWin 8 z264_6x48 (joinWin 5 z264_6x56 (by decide +kernel)))))))))
set_option maxRecDepth 100000 in
lemma b264_6 : d264_6.all (f264 9) = true := across d264_6 (by decide +kernel) u264_6
abbrev d264_8 := (a264.drop 8).take 2
abbrev e264_8 := d264_8.flatMap (c264 8)
set_option maxRecDepth 100000 in
lemma z264_8x0 : win e264_8 (f264 8) 0 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_8x8 : win e264_8 (f264 8) 8 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_8x16 : win e264_8 (f264 8) 16 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_8x24 : win e264_8 (f264 8) 24 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_8x32 : win e264_8 (f264 8) 32 6 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u264_8 : (e264_8.drop 0).all (f264 8) = true := (joinWin 8 z264_8x0 (joinWin 8 z264_8x8 (joinWin 8 z264_8x16 (joinWin 8 z264_8x24 (joinWin 6 z264_8x32 (by decide +kernel))))))
set_option maxRecDepth 100000 in
lemma b264_8 : d264_8.all (f264 9) = true := across d264_8 (by decide +kernel) u264_8
abbrev d264_10 := (a264.drop 10).take 2
abbrev e264_10 := d264_10.flatMap (c264 8)
set_option maxRecDepth 100000 in
lemma z264_10x0 : win e264_10 (f264 8) 0 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_10x8 : win e264_10 (f264 8) 8 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_10x16 : win e264_10 (f264 8) 16 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_10x24 : win e264_10 (f264 8) 24 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_10x32 : win e264_10 (f264 8) 32 6 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u264_10 : (e264_10.drop 0).all (f264 8) = true := (joinWin 8 z264_10x0 (joinWin 8 z264_10x8 (joinWin 8 z264_10x16 (joinWin 8 z264_10x24 (joinWin 6 z264_10x32 (by decide +kernel))))))
set_option maxRecDepth 100000 in
lemma b264_10 : d264_10.all (f264 9) = true := across d264_10 (by decide +kernel) u264_10
abbrev d264_12 := (a264.drop 12).take 2
abbrev e264_12 := d264_12.flatMap (c264 8)
set_option maxRecDepth 100000 in
lemma z264_12x0 : win e264_12 (f264 8) 0 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_12x8 : win e264_12 (f264 8) 8 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_12x16 : win e264_12 (f264 8) 16 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u264_12 : (e264_12.drop 0).all (f264 8) = true := (joinWin 8 z264_12x0 (joinWin 8 z264_12x8 (joinWin 8 z264_12x16 (by decide +kernel))))
set_option maxRecDepth 100000 in
lemma b264_12 : d264_12.all (f264 9) = true := across d264_12 (by decide +kernel) u264_12
abbrev d264_14 := (a264.drop 14).take 2
abbrev e264_14 := d264_14.flatMap (c264 8)
set_option maxRecDepth 100000 in
lemma z264_14x0 : win e264_14 (f264 8) 0 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_14x8 : win e264_14 (f264 8) 8 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_14x16 : win e264_14 (f264 8) 16 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_14x24 : win e264_14 (f264 8) 24 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_14x32 : win e264_14 (f264 8) 32 5 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u264_14 : (e264_14.drop 0).all (f264 8) = true := (joinWin 8 z264_14x0 (joinWin 8 z264_14x8 (joinWin 8 z264_14x16 (joinWin 8 z264_14x24 (joinWin 5 z264_14x32 (by decide +kernel))))))
set_option maxRecDepth 100000 in
lemma b264_14 : d264_14.all (f264 9) = true := across d264_14 (by decide +kernel) u264_14
abbrev d264_16 := (a264.drop 16).take 2
abbrev e264_16 := d264_16.flatMap (c264 8)
set_option maxRecDepth 100000 in
lemma z264_16x0 : win e264_16 (f264 8) 0 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_16x8 : win e264_16 (f264 8) 8 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_16x16 : win e264_16 (f264 8) 16 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_16x24 : win e264_16 (f264 8) 24 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_16x32 : win e264_16 (f264 8) 32 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_16x40 : win e264_16 (f264 8) 40 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_16x48 : win e264_16 (f264 8) 48 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u264_16 : (e264_16.drop 0).all (f264 8) = true := (joinWin 8 z264_16x0 (joinWin 8 z264_16x8 (joinWin 8 z264_16x16 (joinWin 8 z264_16x24 (joinWin 8 z264_16x32 (joinWin 8 z264_16x40 (joinWin 7 z264_16x48 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
lemma b264_16 : d264_16.all (f264 9) = true := across d264_16 (by decide +kernel) u264_16
abbrev d264_18 := (a264.drop 18).take 2
abbrev e264_18 := d264_18.flatMap (c264 8)
set_option maxRecDepth 100000 in
lemma z264_18x0 : win e264_18 (f264 8) 0 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_18x8 : win e264_18 (f264 8) 8 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_18x16 : win e264_18 (f264 8) 16 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_18x24 : win e264_18 (f264 8) 24 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_18x32 : win e264_18 (f264 8) 32 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_18x40 : win e264_18 (f264 8) 40 6 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u264_18 : (e264_18.drop 0).all (f264 8) = true := (joinWin 8 z264_18x0 (joinWin 8 z264_18x8 (joinWin 8 z264_18x16 (joinWin 8 z264_18x24 (joinWin 8 z264_18x32 (joinWin 6 z264_18x40 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
lemma b264_18 : d264_18.all (f264 9) = true := across d264_18 (by decide +kernel) u264_18
abbrev d264_20 := (a264.drop 20).take 2
abbrev e264_20 := d264_20.flatMap (c264 8)
set_option maxRecDepth 100000 in
lemma z264_20x0 : win e264_20 (f264 8) 0 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_20x8 : win e264_20 (f264 8) 8 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_20x16 : win e264_20 (f264 8) 16 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_20x24 : win e264_20 (f264 8) 24 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_20x32 : win e264_20 (f264 8) 32 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u264_20 : (e264_20.drop 0).all (f264 8) = true := (joinWin 8 z264_20x0 (joinWin 8 z264_20x8 (joinWin 8 z264_20x16 (joinWin 8 z264_20x24 (joinWin 1 z264_20x32 (by decide +kernel))))))
set_option maxRecDepth 100000 in
lemma b264_20 : d264_20.all (f264 9) = true := across d264_20 (by decide +kernel) u264_20
abbrev d264_22 := (a264.drop 22).take 2
abbrev e264_22 := d264_22.flatMap (c264 8)
set_option maxRecDepth 100000 in
lemma z264_22x0 : win e264_22 (f264 8) 0 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_22x8 : win e264_22 (f264 8) 8 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_22x16 : win e264_22 (f264 8) 16 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_22x24 : win e264_22 (f264 8) 24 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u264_22 : (e264_22.drop 0).all (f264 8) = true := (joinWin 8 z264_22x0 (joinWin 8 z264_22x8 (joinWin 8 z264_22x16 (joinWin 1 z264_22x24 (by decide +kernel)))))
set_option maxRecDepth 100000 in
lemma b264_22 : d264_22.all (f264 9) = true := across d264_22 (by decide +kernel) u264_22
abbrev d264_24 := (a264.drop 24).take 2
abbrev e264_24 := d264_24.flatMap (c264 8)
set_option maxRecDepth 100000 in
lemma z264_24x0 : win e264_24 (f264 8) 0 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_24x8 : win e264_24 (f264 8) 8 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_24x16 : win e264_24 (f264 8) 16 6 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u264_24 : (e264_24.drop 0).all (f264 8) = true := (joinWin 8 z264_24x0 (joinWin 8 z264_24x8 (joinWin 6 z264_24x16 (by decide +kernel))))
set_option maxRecDepth 100000 in
lemma b264_24 : d264_24.all (f264 9) = true := across d264_24 (by decide +kernel) u264_24
abbrev d264_26 := (a264.drop 26).take 2
abbrev e264_26 := d264_26.flatMap (c264 8)
set_option maxRecDepth 100000 in
lemma z264_26x0 : win e264_26 (f264 8) 0 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_26x8 : win e264_26 (f264 8) 8 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_26x16 : win e264_26 (f264 8) 16 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u264_26 : (e264_26.drop 0).all (f264 8) = true := (joinWin 8 z264_26x0 (joinWin 8 z264_26x8 (joinWin 7 z264_26x16 (by decide +kernel))))
set_option maxRecDepth 100000 in
lemma b264_26 : d264_26.all (f264 9) = true := across d264_26 (by decide +kernel) u264_26
abbrev d264_28 := (a264.drop 28).take 2
abbrev e264_28 := d264_28.flatMap (c264 8)
set_option maxRecDepth 100000 in
lemma z264_28x0 : win e264_28 (f264 8) 0 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_28x8 : win e264_28 (f264 8) 8 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_28x16 : win e264_28 (f264 8) 16 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u264_28 : (e264_28.drop 0).all (f264 8) = true := (joinWin 8 z264_28x0 (joinWin 8 z264_28x8 (joinWin 8 z264_28x16 (by decide +kernel))))
set_option maxRecDepth 100000 in
lemma b264_28 : d264_28.all (f264 9) = true := across d264_28 (by decide +kernel) u264_28
abbrev d264_30 := (a264.drop 30).take 2
abbrev e264_30 := d264_30.flatMap (c264 8)
set_option maxRecDepth 100000 in
lemma z264_30x0 : win e264_30 (f264 8) 0 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_30x8 : win e264_30 (f264 8) 8 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_30x16 : win e264_30 (f264 8) 16 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_30x24 : win e264_30 (f264 8) 24 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u264_30 : (e264_30.drop 0).all (f264 8) = true := (joinWin 8 z264_30x0 (joinWin 8 z264_30x8 (joinWin 8 z264_30x16 (joinWin 7 z264_30x24 (by decide +kernel)))))
set_option maxRecDepth 100000 in
lemma b264_30 : d264_30.all (f264 9) = true := across d264_30 (by decide +kernel) u264_30
abbrev d264_32 := (a264.drop 32).take 2
abbrev e264_32 := d264_32.flatMap (c264 8)
set_option maxRecDepth 100000 in
lemma z264_32x0 : win e264_32 (f264 8) 0 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_32x8 : win e264_32 (f264 8) 8 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_32x16 : win e264_32 (f264 8) 16 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_32x24 : win e264_32 (f264 8) 24 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_32x32 : win e264_32 (f264 8) 32 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_32x40 : win e264_32 (f264 8) 40 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_32x48 : win e264_32 (f264 8) 48 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_32x56 : win e264_32 (f264 8) 56 6 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u264_32 : (e264_32.drop 0).all (f264 8) = true := (joinWin 8 z264_32x0 (joinWin 8 z264_32x8 (joinWin 8 z264_32x16 (joinWin 8 z264_32x24 (joinWin 8 z264_32x32 (joinWin 8 z264_32x40 (joinWin 8 z264_32x48 (joinWin 6 z264_32x56 (by decide +kernel)))))))))
set_option maxRecDepth 100000 in
lemma b264_32 : d264_32.all (f264 9) = true := across d264_32 (by decide +kernel) u264_32
abbrev d264_34 := (a264.drop 34).take 2
abbrev e264_34 := d264_34.flatMap (c264 8)
set_option maxRecDepth 100000 in
lemma z264_34x0 : win e264_34 (f264 8) 0 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_34x8 : win e264_34 (f264 8) 8 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_34x16 : win e264_34 (f264 8) 16 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_34x24 : win e264_34 (f264 8) 24 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_34x32 : win e264_34 (f264 8) 32 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_34x40 : win e264_34 (f264 8) 40 4 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u264_34 : (e264_34.drop 0).all (f264 8) = true := (joinWin 8 z264_34x0 (joinWin 8 z264_34x8 (joinWin 8 z264_34x16 (joinWin 8 z264_34x24 (joinWin 8 z264_34x32 (joinWin 4 z264_34x40 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
lemma b264_34 : d264_34.all (f264 9) = true := across d264_34 (by decide +kernel) u264_34
abbrev d264_36 := (a264.drop 36).take 2
abbrev e264_36 := d264_36.flatMap (c264 8)
set_option maxRecDepth 100000 in
lemma z264_36x0 : win e264_36 (f264 8) 0 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_36x8 : win e264_36 (f264 8) 8 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_36x16 : win e264_36 (f264 8) 16 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_36x24 : win e264_36 (f264 8) 24 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_36x32 : win e264_36 (f264 8) 32 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_36x40 : win e264_36 (f264 8) 40 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u264_36 : (e264_36.drop 0).all (f264 8) = true := (joinWin 8 z264_36x0 (joinWin 8 z264_36x8 (joinWin 8 z264_36x16 (joinWin 8 z264_36x24 (joinWin 8 z264_36x32 (joinWin 1 z264_36x40 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
lemma b264_36 : d264_36.all (f264 9) = true := across d264_36 (by decide +kernel) u264_36
abbrev d264_38 := (a264.drop 38).take 2
abbrev e264_38 := d264_38.flatMap (c264 8)
set_option maxRecDepth 100000 in
lemma z264_38x0 : win e264_38 (f264 8) 0 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_38x8 : win e264_38 (f264 8) 8 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_38x16 : win e264_38 (f264 8) 16 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_38x24 : win e264_38 (f264 8) 24 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u264_38 : (e264_38.drop 0).all (f264 8) = true := (joinWin 8 z264_38x0 (joinWin 8 z264_38x8 (joinWin 8 z264_38x16 (joinWin 8 z264_38x24 (by decide +kernel)))))
set_option maxRecDepth 100000 in
lemma b264_38 : d264_38.all (f264 9) = true := across d264_38 (by decide +kernel) u264_38
abbrev d264_40 := (a264.drop 40).take 2
abbrev e264_40 := d264_40.flatMap (c264 8)
set_option maxRecDepth 100000 in
lemma z264_40x0 : win e264_40 (f264 8) 0 4 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u264_40 : (e264_40.drop 0).all (f264 8) = true := (joinWin 4 z264_40x0 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma b264_40 : d264_40.all (f264 9) = true := across d264_40 (by decide +kernel) u264_40
abbrev d264_42 := (a264.drop 42).take 2
abbrev e264_42 := d264_42.flatMap (c264 8)
set_option maxRecDepth 100000 in
lemma z264_42x0 : win e264_42 (f264 8) 0 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_42x8 : win e264_42 (f264 8) 8 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_42x16 : win e264_42 (f264 8) 16 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u264_42 : (e264_42.drop 0).all (f264 8) = true := (joinWin 8 z264_42x0 (joinWin 8 z264_42x8 (joinWin 8 z264_42x16 (by decide +kernel))))
set_option maxRecDepth 100000 in
lemma b264_42 : d264_42.all (f264 9) = true := across d264_42 (by decide +kernel) u264_42
abbrev d264_44 := (a264.drop 44).take 2
abbrev e264_44 := d264_44.flatMap (c264 8)
set_option maxRecDepth 100000 in
lemma z264_44x0 : win e264_44 (f264 8) 0 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_44x8 : win e264_44 (f264 8) 8 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_44x16 : win e264_44 (f264 8) 16 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_44x24 : win e264_44 (f264 8) 24 6 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u264_44 : (e264_44.drop 0).all (f264 8) = true := (joinWin 8 z264_44x0 (joinWin 8 z264_44x8 (joinWin 8 z264_44x16 (joinWin 6 z264_44x24 (by decide +kernel)))))
set_option maxRecDepth 100000 in
lemma b264_44 : d264_44.all (f264 9) = true := across d264_44 (by decide +kernel) u264_44
abbrev d264_46 := (a264.drop 46).take 2
abbrev e264_46 := d264_46.flatMap (c264 8)
set_option maxRecDepth 100000 in
lemma z264_46x0 : win e264_46 (f264 8) 0 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_46x8 : win e264_46 (f264 8) 8 8 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z264_46x16 : win e264_46 (f264 8) 16 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u264_46 : (e264_46.drop 0).all (f264 8) = true := (joinWin 8 z264_46x0 (joinWin 8 z264_46x8 (joinWin 7 z264_46x16 (by decide +kernel))))
set_option maxRecDepth 100000 in
lemma b264_46 : d264_46.all (f264 9) = true := across d264_46 (by decide +kernel) u264_46
set_option maxRecDepth 100000 in
lemma v264 : (a264.drop 48).all (f264 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma v264_46 : (a264.drop 46).all (f264 9) = true := catAll _ _ 46 2 b264_46 v264
set_option maxRecDepth 100000 in
lemma v264_44 : (a264.drop 44).all (f264 9) = true := catAll _ _ 44 2 b264_44 v264_46
set_option maxRecDepth 100000 in
lemma v264_42 : (a264.drop 42).all (f264 9) = true := catAll _ _ 42 2 b264_42 v264_44
set_option maxRecDepth 100000 in
lemma v264_40 : (a264.drop 40).all (f264 9) = true := catAll _ _ 40 2 b264_40 v264_42
set_option maxRecDepth 100000 in
lemma v264_38 : (a264.drop 38).all (f264 9) = true := catAll _ _ 38 2 b264_38 v264_40
set_option maxRecDepth 100000 in
lemma v264_36 : (a264.drop 36).all (f264 9) = true := catAll _ _ 36 2 b264_36 v264_38
set_option maxRecDepth 100000 in
lemma v264_34 : (a264.drop 34).all (f264 9) = true := catAll _ _ 34 2 b264_34 v264_36
set_option maxRecDepth 100000 in
lemma v264_32 : (a264.drop 32).all (f264 9) = true := catAll _ _ 32 2 b264_32 v264_34
set_option maxRecDepth 100000 in
lemma v264_30 : (a264.drop 30).all (f264 9) = true := catAll _ _ 30 2 b264_30 v264_32
set_option maxRecDepth 100000 in
lemma v264_28 : (a264.drop 28).all (f264 9) = true := catAll _ _ 28 2 b264_28 v264_30
set_option maxRecDepth 100000 in
lemma v264_26 : (a264.drop 26).all (f264 9) = true := catAll _ _ 26 2 b264_26 v264_28
set_option maxRecDepth 100000 in
lemma v264_24 : (a264.drop 24).all (f264 9) = true := catAll _ _ 24 2 b264_24 v264_26
set_option maxRecDepth 100000 in
lemma v264_22 : (a264.drop 22).all (f264 9) = true := catAll _ _ 22 2 b264_22 v264_24
set_option maxRecDepth 100000 in
lemma v264_20 : (a264.drop 20).all (f264 9) = true := catAll _ _ 20 2 b264_20 v264_22
set_option maxRecDepth 100000 in
lemma v264_18 : (a264.drop 18).all (f264 9) = true := catAll _ _ 18 2 b264_18 v264_20
set_option maxRecDepth 100000 in
lemma v264_16 : (a264.drop 16).all (f264 9) = true := catAll _ _ 16 2 b264_16 v264_18
set_option maxRecDepth 100000 in
lemma v264_14 : (a264.drop 14).all (f264 9) = true := catAll _ _ 14 2 b264_14 v264_16
set_option maxRecDepth 100000 in
lemma v264_12 : (a264.drop 12).all (f264 9) = true := catAll _ _ 12 2 b264_12 v264_14
set_option maxRecDepth 100000 in
lemma v264_10 : (a264.drop 10).all (f264 9) = true := catAll _ _ 10 2 b264_10 v264_12
set_option maxRecDepth 100000 in
lemma v264_8 : (a264.drop 8).all (f264 9) = true := catAll _ _ 8 2 b264_8 v264_10
set_option maxRecDepth 100000 in
lemma v264_6 : (a264.drop 6).all (f264 9) = true := catAll _ _ 6 2 b264_6 v264_8
set_option maxRecDepth 100000 in
lemma v264_4 : (a264.drop 4).all (f264 9) = true := catAll _ _ 4 2 b264_4 v264_6
set_option maxRecDepth 100000 in
lemma v264_2 : (a264.drop 2).all (f264 9) = true := catAll _ _ 2 2 b264_2 v264_4
set_option maxRecDepth 100000 in
lemma v264_0 : (a264.drop 0).all (f264 9) = true := catAll _ _ 0 2 b264_0 v264_2
set_option maxRecDepth 100000 in
lemma checked264 : audit 3502 63250345600 10 [(61069299200,8),(28353603200,8),(63250108032,8),(973319808,8),(61069069824,7),(45801974400,7),(63250341888,7),(167813120,4),(26172556800,6),(45801971712,6),(28353601536,6),(28353496704,6),(939757056,6),(704817792,6),(436315776,6),(973082240,6),(26172458496,5),(939527680,5),(10905231360,5),(704815104,5)] [] = true := assembleAudit (by decide +kernel) (across r264 (by decide +kernel) (by change (r264.flatMap (c264 9)).all (f264 9) = true; rw [eq264]; exact v264_0))
abbrev r280 := starting 3310 57811623232 10 [(57811406144,9),(57797729600,9),(903306560,9),(22906492224,8),(886050048,6),(22900987200,7),(57797512512,7),(889412928,7),(886263040,7),(903089472,7),(40359057728,7),(57811619840,7),(56720837888,7),(22906490880,6),(40358906176,6),(22906406208,6),(630610240,6),(357913920,6),(56720624896,6),(22900985856,5),(22900901184,5),(630458688,5),(872631552,5),(352408896,5)] []
def f280 (k : Nat) (s : St) := !noptF 57811623232 17470588992 40341034240 (Nat.lor (Nat.shiftLeft 0xfffffffff 60) 0xfffffffffffffff) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820820 60) 0x820820820820820) 60) 0x820820820820820) k s.ls s.pz s.ws
abbrev c280 := kidsL 57811623232 (Nat.lor (Nat.shiftLeft 0xfffffffff 60) 0xfffffffffffffff) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820820 60) 0x820820820820820) 60) 0x820820820820820)
namespace P280
def w0 : W := wire 0xd40 0xffffff (Nat.lor (Nat.shiftLeft 0x3003003 60) 0x3003003003003) (Nat.lor (Nat.shiftLeft 0x40000000040040 60) 0x0) 0x0
def w1 : W := wire 0x35000 0x0 (Nat.lor (Nat.shiftLeft 0x3c03c03c 60) 0x3c03c03c03c03c) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x41 60) 0x1000041000000) 60) 0x40001001000001) 0x0
def w2 : W := wire 0xd40000 0xfffffffff000000 (Nat.lor (Nat.shiftLeft 0x40040040 60) 0x40040040040040) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x41001 60) 0x40000000000000) 60) 0x41040000040) 0x0
def w3 : W := wire 0xd40000000 (Nat.lor (Nat.shiftLeft 0xfff000000 60) 0x0) (Nat.lor (Nat.shiftLeft 0xe00e00e00 60) 0xe00e00e00e00e00) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x41040 60) 0x41000000000) 60) 0x41040001001000) 0x0
def w4 : W := wire 0x41041040 (Nat.lor (Nat.shiftLeft 0xfff 60) 0xfff000fff) (Nat.lor (Nat.shiftLeft 0x204204204 60) 0x204204204204204) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1000 60) 0x1000000001000) 60) 0x1000001000000) 0x0
def w5 : W := wire 0x410410400 (Nat.lor (Nat.shiftLeft 0xffffff000 60) 0xfff000000000000) (Nat.lor (Nat.shiftLeft 0x12012012 60) 0x12012012012012) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40 60) 0x1001000001) 60) 0x0) 0x0
def w6 : W := wire 0x820820800 0xfff000 (Nat.lor (Nat.shiftLeft 0x960960960 60) 0x960960960960960) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40001 60) 0x40040040040000) 60) 0x40040000) 0x0
def w7 : W := orW w1 w0
def w8 : W := orW w2 w0
def w9 : W := orW w3 w0
def w10 : W := orW w4 w0
def w11 : W := andW w5 w0
def w12 : W := orW w5 w0
def w13 : W := orW w6 w0
def w14 : W := orW w6 w1
def w15 : W := orW w4 w2
def w16 : W := orW w5 w2
def w17 : W := orW w6 w2
def w18 : W := orW w5 w3
def w19 : W := orW w6 w3
def w20 : W := orW w5 w4
def w21 : W := orW w6 w4
def w22 : W := orW w6 w5
def w23 : W := notW 57811623232 (pairsMask 57811623232) w0
def w24 : W := notW 57811623232 (pairsMask 57811623232) w4
def w25 : W := notW 57811623232 (pairsMask 57811623232) w5
def w26 : W := notW 57811623232 (pairsMask 57811623232) w6
def z0 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8a28a2 60) 0x8628a28a2862862) 60) 0x861861861860820)
def z1 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8a18a2 60) 0x8a18a28a28a18a2) 60) 0x860861860860820)
def z2 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8a18a2 60) 0x8618a28a2861862) 60) 0x860861860860820)
def z3 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8a2822 60) 0x8228a08a0822820) 60) 0x861861861860820)
def z4 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8a2862 60) 0x8628a18a1862861) 60) 0x861861861860820)
def z5 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8628a1 60) 0x822862862822862) 60) 0x861861821820820)
def z6 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8a28a2 60) 0x8a28a28a28a28a2) 60) 0x861861861860820)
def z7 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8628a1 60) 0x8628628628628a2) 60) 0x861861821820820)
def z8 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8a2862 60) 0x8a28a18a18a28a1) 60) 0x861861861860820)
def z9 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8a1862 60) 0x8a18a18a18a18a1) 60) 0x860861860860820)
def z10 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8618a1 60) 0x8618628628618a2) 60) 0x860861820820820)
def z11 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x862861 60) 0x8628618618628a1) 60) 0x861861821820820)
def z12 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8a28a2 60) 0x8228a28a2822822) 60) 0x861861861860820)
def z13 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8a2822 60) 0x8a28a08a08a28a0) 60) 0x861861861860820)
def states : List St := [⟨220480,z0,[w7,w0,w2,w3,w4,w5,w6]⟩,⟨13897024,z0,[w8,w0,w1,w3,w4,w5,w6]⟩,⟨56908320064,z0,[w9,w0,w1,w2,w4,w5,w6]⟩,⟨1090788672,z1,[w10,w4,w1,w2,w3,w5,w6]⟩,⟨1090788672,z2,[w10,w0,w4,w1,w2,w3,w5,w6]⟩,⟨1024,z3,[w11,w0,w5,w1,w2,w3,w4,w6]⟩,⟨17452567872,z0,[w12,w0,w1,w2,w3,w4,w6]⟩,⟨17452567872,z4,[w12,w0,w5,w1,w2,w3,w4,w6]⟩,⟨34905132352,z5,[w13,w0,w6,w1,w2,w3,w4,w5]⟩,⟨34905217024,z6,[w14,w0,w2,w3,w4,w5]⟩,⟨34905217024,z7,[w14,w6,w0,w2,w3,w4,w5]⟩,⟨1104416832,z6,[w15,w0,w1,w3,w5,w6]⟩,⟨1104416832,z1,[w15,w4,w0,w1,w3,w5,w6]⟩,⟨17462264832,z6,[w16,w0,w1,w3,w4,w6]⟩,⟨17462264832,z8,[w16,w5,w0,w1,w3,w4,w6]⟩,⟨34910636032,z7,[w17,w6,w0,w1,w3,w4,w5]⟩,⟨57181012992,z8,[w18,w5,w0,w1,w2,w4,w6]⟩,⟨57453709312,z6,[w19,w0,w1,w2,w4,w5]⟩,⟨57453709312,z7,[w19,w6,w0,w1,w2,w4,w5]⟩,⟨18543350848,z1,[w20,w4,w0,w1,w2,w3,w6]⟩,⟨18543350848,z8,[w20,w5,w0,w1,w2,w3,w6]⟩,⟨18543350848,z9,[w20,w4,w5,w0,w1,w2,w3,w6]⟩,⟨35995916352,z1,[w21,w4,w0,w1,w2,w3,w5]⟩,⟨35995916352,z7,[w21,w6,w0,w1,w2,w3,w5]⟩,⟨35995916352,z10,[w21,w4,w6,w0,w1,w2,w3,w5]⟩,⟨52357696512,z8,[w22,w5,w0,w1,w2,w3,w4]⟩,⟨52357696512,z7,[w22,w6,w0,w1,w2,w3,w4]⟩,⟨52357696512,z11,[w22,w5,w6,w0,w1,w2,w3,w4]⟩,⟨57811619840,z0,[w23,w1,w2,w3,w4,w5,w6]⟩,⟨57811619840,z12,[w23,w0,w1,w2,w3,w4,w5,w6]⟩,⟨56720837888,z1,[w24,w0,w1,w2,w3,w5,w6]⟩,⟨40359057728,z8,[w25,w0,w1,w2,w3,w4,w6]⟩,⟨40359057728,z13,[w25,w5,w0,w1,w2,w3,w4,w6]⟩,⟨22906492224,z7,[w26,w0,w1,w2,w3,w4,w5]⟩]
end P280
abbrev a280 := P280.states
set_option maxRecDepth 100000 in
lemma eq280 : r280.flatMap (c280 9) = a280 := by decide +kernel
abbrev d280_0 := (a280.drop 0).take 2
abbrev e280_0 := d280_0.flatMap (c280 8)
set_option maxRecDepth 100000 in
lemma z280_0x0 : win e280_0 (f280 8) 0 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_0x7 : win e280_0 (f280 8) 7 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_0x14 : win e280_0 (f280 8) 14 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_0x21 : win e280_0 (f280 8) 21 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_0x28 : win e280_0 (f280 8) 28 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_0x35 : win e280_0 (f280 8) 35 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_0x42 : win e280_0 (f280 8) 42 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_0x49 : win e280_0 (f280 8) 49 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_0x56 : win e280_0 (f280 8) 56 5 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u280_0 : (e280_0.drop 0).all (f280 8) = true := (joinWin 7 z280_0x0 (joinWin 7 z280_0x7 (joinWin 7 z280_0x14 (joinWin 7 z280_0x21 (joinWin 7 z280_0x28 (joinWin 7 z280_0x35 (joinWin 7 z280_0x42 (joinWin 7 z280_0x49 (joinWin 5 z280_0x56 (by decide +kernel))))))))))
set_option maxRecDepth 100000 in
lemma b280_0 : d280_0.all (f280 9) = true := across d280_0 (by decide +kernel) u280_0
abbrev d280_2 := (a280.drop 2).take 2
abbrev e280_2 := d280_2.flatMap (c280 8)
set_option maxRecDepth 100000 in
lemma z280_2x0 : win e280_2 (f280 8) 0 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_2x7 : win e280_2 (f280 8) 7 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_2x14 : win e280_2 (f280 8) 14 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_2x21 : win e280_2 (f280 8) 21 5 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u280_2 : (e280_2.drop 0).all (f280 8) = true := (joinWin 7 z280_2x0 (joinWin 7 z280_2x7 (joinWin 7 z280_2x14 (joinWin 5 z280_2x21 (by decide +kernel)))))
set_option maxRecDepth 100000 in
lemma b280_2 : d280_2.all (f280 9) = true := across d280_2 (by decide +kernel) u280_2
abbrev d280_4 := (a280.drop 4).take 2
abbrev e280_4 := d280_4.flatMap (c280 8)
set_option maxRecDepth 100000 in
lemma z280_4x0 : win e280_4 (f280 8) 0 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_4x7 : win e280_4 (f280 8) 7 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_4x14 : win e280_4 (f280 8) 14 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_4x21 : win e280_4 (f280 8) 21 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u280_4 : (e280_4.drop 0).all (f280 8) = true := (joinWin 7 z280_4x0 (joinWin 7 z280_4x7 (joinWin 7 z280_4x14 (joinWin 2 z280_4x21 (by decide +kernel)))))
set_option maxRecDepth 100000 in
lemma b280_4 : d280_4.all (f280 9) = true := across d280_4 (by decide +kernel) u280_4
abbrev d280_6 := (a280.drop 6).take 2
abbrev e280_6 := d280_6.flatMap (c280 8)
set_option maxRecDepth 100000 in
lemma z280_6x0 : win e280_6 (f280 8) 0 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_6x7 : win e280_6 (f280 8) 7 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_6x14 : win e280_6 (f280 8) 14 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_6x21 : win e280_6 (f280 8) 21 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_6x28 : win e280_6 (f280 8) 28 4 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u280_6 : (e280_6.drop 0).all (f280 8) = true := (joinWin 7 z280_6x0 (joinWin 7 z280_6x7 (joinWin 7 z280_6x14 (joinWin 7 z280_6x21 (joinWin 4 z280_6x28 (by decide +kernel))))))
set_option maxRecDepth 100000 in
lemma b280_6 : d280_6.all (f280 9) = true := across d280_6 (by decide +kernel) u280_6
abbrev d280_8 := (a280.drop 8).take 2
abbrev e280_8 := d280_8.flatMap (c280 8)
set_option maxRecDepth 100000 in
lemma z280_8x0 : win e280_8 (f280 8) 0 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_8x7 : win e280_8 (f280 8) 7 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_8x14 : win e280_8 (f280 8) 14 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_8x21 : win e280_8 (f280 8) 21 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_8x28 : win e280_8 (f280 8) 28 4 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u280_8 : (e280_8.drop 0).all (f280 8) = true := (joinWin 7 z280_8x0 (joinWin 7 z280_8x7 (joinWin 7 z280_8x14 (joinWin 7 z280_8x21 (joinWin 4 z280_8x28 (by decide +kernel))))))
set_option maxRecDepth 100000 in
lemma b280_8 : d280_8.all (f280 9) = true := across d280_8 (by decide +kernel) u280_8
abbrev d280_10 := (a280.drop 10).take 2
abbrev e280_10 := d280_10.flatMap (c280 8)
set_option maxRecDepth 100000 in
lemma z280_10x0 : win e280_10 (f280 8) 0 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_10x7 : win e280_10 (f280 8) 7 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_10x14 : win e280_10 (f280 8) 14 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_10x21 : win e280_10 (f280 8) 21 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_10x28 : win e280_10 (f280 8) 28 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_10x35 : win e280_10 (f280 8) 35 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_10x42 : win e280_10 (f280 8) 42 4 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u280_10 : (e280_10.drop 0).all (f280 8) = true := (joinWin 7 z280_10x0 (joinWin 7 z280_10x7 (joinWin 7 z280_10x14 (joinWin 7 z280_10x21 (joinWin 7 z280_10x28 (joinWin 7 z280_10x35 (joinWin 4 z280_10x42 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
lemma b280_10 : d280_10.all (f280 9) = true := across d280_10 (by decide +kernel) u280_10
abbrev d280_12 := (a280.drop 12).take 2
abbrev e280_12 := d280_12.flatMap (c280 8)
set_option maxRecDepth 100000 in
lemma z280_12x0 : win e280_12 (f280 8) 0 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_12x7 : win e280_12 (f280 8) 7 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_12x14 : win e280_12 (f280 8) 14 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_12x21 : win e280_12 (f280 8) 21 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_12x28 : win e280_12 (f280 8) 28 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_12x35 : win e280_12 (f280 8) 35 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_12x42 : win e280_12 (f280 8) 42 4 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u280_12 : (e280_12.drop 0).all (f280 8) = true := (joinWin 7 z280_12x0 (joinWin 7 z280_12x7 (joinWin 7 z280_12x14 (joinWin 7 z280_12x21 (joinWin 7 z280_12x28 (joinWin 7 z280_12x35 (joinWin 4 z280_12x42 (by decide +kernel))))))))
set_option maxRecDepth 100000 in
lemma b280_12 : d280_12.all (f280 9) = true := across d280_12 (by decide +kernel) u280_12
abbrev d280_14 := (a280.drop 14).take 2
abbrev e280_14 := d280_14.flatMap (c280 8)
set_option maxRecDepth 100000 in
lemma z280_14x0 : win e280_14 (f280 8) 0 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_14x7 : win e280_14 (f280 8) 7 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_14x14 : win e280_14 (f280 8) 14 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_14x21 : win e280_14 (f280 8) 21 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_14x28 : win e280_14 (f280 8) 28 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_14x35 : win e280_14 (f280 8) 35 4 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u280_14 : (e280_14.drop 0).all (f280 8) = true := (joinWin 7 z280_14x0 (joinWin 7 z280_14x7 (joinWin 7 z280_14x14 (joinWin 7 z280_14x21 (joinWin 7 z280_14x28 (joinWin 4 z280_14x35 (by decide +kernel)))))))
set_option maxRecDepth 100000 in
lemma b280_14 : d280_14.all (f280 9) = true := across d280_14 (by decide +kernel) u280_14
abbrev d280_16 := (a280.drop 16).take 2
abbrev e280_16 := d280_16.flatMap (c280 8)
set_option maxRecDepth 100000 in
lemma z280_16x0 : win e280_16 (f280 8) 0 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_16x7 : win e280_16 (f280 8) 7 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_16x14 : win e280_16 (f280 8) 14 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u280_16 : (e280_16.drop 0).all (f280 8) = true := (joinWin 7 z280_16x0 (joinWin 7 z280_16x7 (joinWin 7 z280_16x14 (by decide +kernel))))
set_option maxRecDepth 100000 in
lemma b280_16 : d280_16.all (f280 9) = true := across d280_16 (by decide +kernel) u280_16
abbrev d280_18 := (a280.drop 18).take 2
abbrev e280_18 := d280_18.flatMap (c280 8)
set_option maxRecDepth 100000 in
lemma z280_18x0 : win e280_18 (f280 8) 0 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_18x7 : win e280_18 (f280 8) 7 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_18x14 : win e280_18 (f280 8) 14 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_18x21 : win e280_18 (f280 8) 21 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u280_18 : (e280_18.drop 0).all (f280 8) = true := (joinWin 7 z280_18x0 (joinWin 7 z280_18x7 (joinWin 7 z280_18x14 (joinWin 3 z280_18x21 (by decide +kernel)))))
set_option maxRecDepth 100000 in
lemma b280_18 : d280_18.all (f280 9) = true := across d280_18 (by decide +kernel) u280_18
abbrev d280_20 := (a280.drop 20).take 2
abbrev e280_20 := d280_20.flatMap (c280 8)
set_option maxRecDepth 100000 in
lemma z280_20x0 : win e280_20 (f280 8) 0 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_20x7 : win e280_20 (f280 8) 7 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_20x14 : win e280_20 (f280 8) 14 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_20x21 : win e280_20 (f280 8) 21 4 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u280_20 : (e280_20.drop 0).all (f280 8) = true := (joinWin 7 z280_20x0 (joinWin 7 z280_20x7 (joinWin 7 z280_20x14 (joinWin 4 z280_20x21 (by decide +kernel)))))
set_option maxRecDepth 100000 in
lemma b280_20 : d280_20.all (f280 9) = true := across d280_20 (by decide +kernel) u280_20
abbrev d280_22 := (a280.drop 22).take 2
abbrev e280_22 := d280_22.flatMap (c280 8)
set_option maxRecDepth 100000 in
lemma z280_22x0 : win e280_22 (f280 8) 0 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_22x7 : win e280_22 (f280 8) 7 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_22x14 : win e280_22 (f280 8) 14 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_22x21 : win e280_22 (f280 8) 21 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u280_22 : (e280_22.drop 0).all (f280 8) = true := (joinWin 7 z280_22x0 (joinWin 7 z280_22x7 (joinWin 7 z280_22x14 (joinWin 2 z280_22x21 (by decide +kernel)))))
set_option maxRecDepth 100000 in
lemma b280_22 : d280_22.all (f280 9) = true := across d280_22 (by decide +kernel) u280_22
abbrev d280_24 := (a280.drop 24).take 2
abbrev e280_24 := d280_24.flatMap (c280 8)
set_option maxRecDepth 100000 in
lemma z280_24x0 : win e280_24 (f280 8) 0 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_24x7 : win e280_24 (f280 8) 7 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_24x14 : win e280_24 (f280 8) 14 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u280_24 : (e280_24.drop 0).all (f280 8) = true := (joinWin 7 z280_24x0 (joinWin 7 z280_24x7 (joinWin 2 z280_24x14 (by decide +kernel))))
set_option maxRecDepth 100000 in
lemma b280_24 : d280_24.all (f280 9) = true := across d280_24 (by decide +kernel) u280_24
abbrev d280_26 := (a280.drop 26).take 2
abbrev e280_26 := d280_26.flatMap (c280 8)
set_option maxRecDepth 100000 in
lemma z280_26x0 : win e280_26 (f280 8) 0 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_26x7 : win e280_26 (f280 8) 7 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_26x14 : win e280_26 (f280 8) 14 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u280_26 : (e280_26.drop 0).all (f280 8) = true := (joinWin 7 z280_26x0 (joinWin 7 z280_26x7 (joinWin 3 z280_26x14 (by decide +kernel))))
set_option maxRecDepth 100000 in
lemma b280_26 : d280_26.all (f280 9) = true := across d280_26 (by decide +kernel) u280_26
abbrev d280_28 := (a280.drop 28).take 2
abbrev e280_28 := d280_28.flatMap (c280 8)
set_option maxRecDepth 100000 in
lemma z280_28x0 : win e280_28 (f280 8) 0 4 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u280_28 : (e280_28.drop 0).all (f280 8) = true := (joinWin 4 z280_28x0 (by decide +kernel))
set_option maxRecDepth 100000 in
lemma b280_28 : d280_28.all (f280 9) = true := across d280_28 (by decide +kernel) u280_28
abbrev d280_30 := (a280.drop 30).take 2
abbrev e280_30 := d280_30.flatMap (c280 8)
set_option maxRecDepth 100000 in
lemma z280_30x0 : win e280_30 (f280 8) 0 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_30x7 : win e280_30 (f280 8) 7 6 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u280_30 : (e280_30.drop 0).all (f280 8) = true := (joinWin 7 z280_30x0 (joinWin 6 z280_30x7 (by decide +kernel)))
set_option maxRecDepth 100000 in
lemma b280_30 : d280_30.all (f280 9) = true := across d280_30 (by decide +kernel) u280_30
abbrev d280_32 := (a280.drop 32).take 2
abbrev e280_32 := d280_32.flatMap (c280 8)
set_option maxRecDepth 100000 in
lemma z280_32x0 : win e280_32 (f280 8) 0 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z280_32x7 : win e280_32 (f280 8) 7 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u280_32 : (e280_32.drop 0).all (f280 8) = true := (joinWin 7 z280_32x0 (joinWin 1 z280_32x7 (by decide +kernel)))
set_option maxRecDepth 100000 in
lemma b280_32 : d280_32.all (f280 9) = true := across d280_32 (by decide +kernel) u280_32
set_option maxRecDepth 100000 in
lemma v280 : (a280.drop 34).all (f280 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma v280_32 : (a280.drop 32).all (f280 9) = true := catAll _ _ 32 2 b280_32 v280
set_option maxRecDepth 100000 in
lemma v280_30 : (a280.drop 30).all (f280 9) = true := catAll _ _ 30 2 b280_30 v280_32
set_option maxRecDepth 100000 in
lemma v280_28 : (a280.drop 28).all (f280 9) = true := catAll _ _ 28 2 b280_28 v280_30
set_option maxRecDepth 100000 in
lemma v280_26 : (a280.drop 26).all (f280 9) = true := catAll _ _ 26 2 b280_26 v280_28
set_option maxRecDepth 100000 in
lemma v280_24 : (a280.drop 24).all (f280 9) = true := catAll _ _ 24 2 b280_24 v280_26
set_option maxRecDepth 100000 in
lemma v280_22 : (a280.drop 22).all (f280 9) = true := catAll _ _ 22 2 b280_22 v280_24
set_option maxRecDepth 100000 in
lemma v280_20 : (a280.drop 20).all (f280 9) = true := catAll _ _ 20 2 b280_20 v280_22
set_option maxRecDepth 100000 in
lemma v280_18 : (a280.drop 18).all (f280 9) = true := catAll _ _ 18 2 b280_18 v280_20
set_option maxRecDepth 100000 in
lemma v280_16 : (a280.drop 16).all (f280 9) = true := catAll _ _ 16 2 b280_16 v280_18
set_option maxRecDepth 100000 in
lemma v280_14 : (a280.drop 14).all (f280 9) = true := catAll _ _ 14 2 b280_14 v280_16
set_option maxRecDepth 100000 in
lemma v280_12 : (a280.drop 12).all (f280 9) = true := catAll _ _ 12 2 b280_12 v280_14
set_option maxRecDepth 100000 in
lemma v280_10 : (a280.drop 10).all (f280 9) = true := catAll _ _ 10 2 b280_10 v280_12
set_option maxRecDepth 100000 in
lemma v280_8 : (a280.drop 8).all (f280 9) = true := catAll _ _ 8 2 b280_8 v280_10
set_option maxRecDepth 100000 in
lemma v280_6 : (a280.drop 6).all (f280 9) = true := catAll _ _ 6 2 b280_6 v280_8
set_option maxRecDepth 100000 in
lemma v280_4 : (a280.drop 4).all (f280 9) = true := catAll _ _ 4 2 b280_4 v280_6
set_option maxRecDepth 100000 in
lemma v280_2 : (a280.drop 2).all (f280 9) = true := catAll _ _ 2 2 b280_2 v280_4
set_option maxRecDepth 100000 in
lemma v280_0 : (a280.drop 0).all (f280 9) = true := catAll _ _ 0 2 b280_0 v280_2
set_option maxRecDepth 100000 in
lemma checked280 : audit 3310 57811623232 10 [(57811406144,9),(57797729600,9),(903306560,9),(22906492224,8),(886050048,6),(22900987200,7),(57797512512,7),(889412928,7),(886263040,7),(903089472,7),(40359057728,7),(57811619840,7),(56720837888,7),(22906490880,6),(40358906176,6),(22906406208,6),(630610240,6),(357913920,6),(56720624896,6),(22900985856,5),(22900901184,5),(630458688,5),(872631552,5),(352408896,5)] [] = true := assembleAudit (by decide +kernel) (across r280 (by decide +kernel) (by change (r280.flatMap (c280 9)).all (f280 9) = true; rw [eq280]; exact v280_0))
abbrev r288 := starting 4078 67628691328 11 [(67612438400,10),(1056698240,10),(65447120640,10),(32723560320,10),(63265549952,10),(65446874880,9),(32715696000,9),(63265312384,9),(63250345600,9),(28360418944,9),(28353603200,8),(67628687360,9),(906194304,7),(67628437376,9),(63265546240,8),(32723558400,8),(988524160,8),(511305600,8),(65431392000,8),(1022611200,8),(939527680,5),(1040445312,8),(851971200,6),(45812984448,8)] [1966, 2990, 3502, 3758, 3886]
abbrev f288 := testF 67628691328 (packedGuard 24)
abbrev c288 := kidsL 67628691328 (pairsMask 67628691328) (packedGuard 24)
abbrev a288 := r288.flatMap (c288 10)
set_option maxRecDepth 100000 in
lemma z288ax0 : win a288 (f288 10) 0 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z288ax2 : win a288 (f288 10) 2 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z288ax4 : win a288 (f288 10) 4 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z288ax6 : win a288 (f288 10) 6 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z288ax8 : win a288 (f288 10) 8 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z288ax10 : win a288 (f288 10) 10 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z288ax12 : win a288 (f288 10) 12 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z288ax14 : win a288 (f288 10) 14 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z288ax16 : win a288 (f288 10) 16 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z288ax18 : win a288 (f288 10) 18 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z288ax20 : win a288 (f288 10) 20 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z288ax22 : win a288 (f288 10) 22 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z288ax24 : win a288 (f288 10) 24 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z288ax26 : win a288 (f288 10) 26 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z288ax28 : win a288 (f288 10) 28 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z288ax30 : win a288 (f288 10) 30 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z288ax32 : win a288 (f288 10) 32 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z288ax34 : win a288 (f288 10) 34 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u288a : (a288.drop 0).all (f288 10) = true := (catAll a288 (f288 10) 0 2 z288ax0 (catAll a288 (f288 10) 2 2 z288ax2 (catAll a288 (f288 10) 4 2 z288ax4 (catAll a288 (f288 10) 6 2 z288ax6 (catAll a288 (f288 10) 8 2 z288ax8 (catAll a288 (f288 10) 10 2 z288ax10 (catAll a288 (f288 10) 12 2 z288ax12 (catAll a288 (f288 10) 14 2 z288ax14 (catAll a288 (f288 10) 16 2 z288ax16 (catAll a288 (f288 10) 18 2 z288ax18 (catAll a288 (f288 10) 20 2 z288ax20 (catAll a288 (f288 10) 22 2 z288ax22 (catAll a288 (f288 10) 24 2 z288ax24 (catAll a288 (f288 10) 26 2 z288ax26 (catAll a288 (f288 10) 28 2 z288ax28 (catAll a288 (f288 10) 30 2 z288ax30 (catAll a288 (f288 10) 32 2 z288ax32 (catAll a288 (f288 10) 34 1 z288ax34 (by decide +kernel)))))))))))))))))))
set_option maxRecDepth 100000 in
lemma checked288 : audit 4078 67628691328 11 [(67612438400,10),(1056698240,10),(65447120640,10),(32723560320,10),(63265549952,10),(65446874880,9),(32715696000,9),(63265312384,9),(63250345600,9),(28360418944,9),(28353603200,8),(67628687360,9),(906194304,7),(67628437376,9),(63265546240,8),(32723558400,8),(988524160,8),(511305600,8),(65431392000,8),(1022611200,8),(939527680,5),(1040445312,8),(851971200,6),(45812984448,8)] [1966, 2990, 3502, 3758, 3886] = true := assembleAudit (by decide +kernel) (across r288 (by decide +kernel) u288a)
abbrev r243 := starting 3519 62292471424 9 [(60144455168,7),(45108341376,7),(27924211328,7),(62292233856,7),(15445632,7),(25776096768,5),(2663040,5),(27917395584,6),(60144225792,6),(27924104832,6),(11184768,6),(6923904,6),(27917289088,5),(108160,5),(25769805312,4),(41600,4),(53700406400,7),(62292467712,6),(45108169344,5),(62277267072,6),(14913024,5),(25776195072,5),(10740081280,5),(15208064,5)] [3214, 3238, 3242, 3244]
abbrev f243 := testF 62292471424 (packedGuard 24)
abbrev c243 := kidsL 62292471424 (pairsMask 62292471424) (packedGuard 24)
abbrev a243 := r243.flatMap (c243 8)
set_option maxRecDepth 100000 in
lemma z243ax0 : win a243 (f243 8) 0 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z243ax7 : win a243 (f243 8) 7 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z243ax14 : win a243 (f243 8) 14 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z243ax21 : win a243 (f243 8) 21 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z243ax28 : win a243 (f243 8) 28 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z243ax35 : win a243 (f243 8) 35 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z243ax42 : win a243 (f243 8) 42 7 := by decide +kernel
set_option maxRecDepth 100000 in
lemma z243ax49 : win a243 (f243 8) 49 5 := by decide +kernel
set_option maxRecDepth 100000 in
lemma u243a : (a243.drop 0).all (f243 8) = true := (catAll a243 (f243 8) 0 7 z243ax0 (catAll a243 (f243 8) 7 7 z243ax7 (catAll a243 (f243 8) 14 7 z243ax14 (catAll a243 (f243 8) 21 7 z243ax21 (catAll a243 (f243 8) 28 7 z243ax28 (catAll a243 (f243 8) 35 7 z243ax35 (catAll a243 (f243 8) 42 7 z243ax42 (catAll a243 (f243 8) 49 5 z243ax49 (by decide +kernel)))))))))
set_option maxRecDepth 100000 in
lemma checked243 : audit 3519 62292471424 9 [(60144455168,7),(45108341376,7),(27924211328,7),(62292233856,7),(15445632,7),(25776096768,5),(2663040,5),(27917395584,6),(60144225792,6),(27924104832,6),(11184768,6),(6923904,6),(27917289088,5),(108160,5),(25769805312,4),(41600,4),(53700406400,7),(62292467712,6),(45108169344,5),(62277267072,6),(14913024,5),(25776195072,5),(10740081280,5),(15208064,5)] [3214, 3238, 3242, 3244] = true := assembleAudit (by decide +kernel) (across r243 (by decide +kernel) u243a)
theorem plain {b M k : Nat} (h : audit b M k [] [] = true) : No b M k := fromAudit h nilH nilH
set_option maxRecDepth 100000 in
lemma s0 : No 4095 60129775160 6 := plain (by decide +kernel)
lemma s1 : No 4095 60144455168 6 := transported [(5,23),(4,22),(3,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s0
lemma s2 : No 4095 45108341376 6 := transported [(31,16),(19,22),(17,35),(16,13),(15,33),(13,34),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s1
lemma s3 : No 3519 53700406400 6 := plain (by decide +kernel)
lemma s4 : No 4095 53700406400 6 := weaken (by decide +kernel) (by decide) s3
lemma s5 : No 4095 10385856 6 := plain (by decide +kernel)
lemma s6 : No 4095 15445632 6 := transported [(20,22),(18,21),(14,16),(12,15),(8,10),(6,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s5
lemma s7 : No 4095 62292233856 6 := transported [(13,16),(19,22),(17,35),(16,34),(15,33),(13,31),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s6
lemma s8 : No 3310 52626197568 5 := plain (by decide +kernel)
lemma s9 : No 4095 60144225792 5 := transported [(30,33),(18,21),(6,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s8
lemma s10 : No 4095 11184768 5 := transported [(19,17),(19,13),(19,22),(17,35),(15,33),(13,34),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s9
lemma s11 : No 4095 55848209664 5 := plain (by decide +kernel)
lemma s12 : No 4095 53700201600 5 := transported [(31,32),(19,20),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s11
lemma s13 : No 4095 13315200 5 := transported [(16,13),(19,22),(17,35),(16,31),(13,34),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s12
lemma s14 : No 4095 27924211328 5 := plain (by decide +kernel)
lemma s15 : No 4095 62292467712 5 := plain (by decide +kernel)
lemma s16 : No 4095 53687299250 5 := plain (by decide +kernel)
lemma s17 : No 4095 62277267072 5 := transported [(17,31),(11,34),(1,4),(7,16),(5,33),(4,15),(1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s16
lemma s18 : No 4095 53700403200 4 := plain (by decide +kernel)
lemma s19 : No 4095 45108169344 4 := plain (by decide +kernel)
lemma s20 : No 4095 53687299200 4 := plain (by decide +kernel)
lemma s21 : No 4095 27917395584 4 := plain (by decide +kernel)
lemma s22 : No 4095 14913024 4 := plain (by decide +kernel)
lemma s23 : No 4095 15208064 4 := plain (by decide +kernel)
lemma s24 : No 4095 51539610624 2 := plain (by decide +kernel)
lemma s25 : No 4095 19327426560 2 := plain (by decide +kernel)
lemma s26 : No 4095 8915072 2 := plain (by decide +kernel)
lemma s27 : No 4095 41600 2 := plain (by decide +kernel)
lemma s28 : No 4095 14683648 3 := plain (by decide +kernel)
lemma s29 : No 4095 25776096768 3 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s30 : No 4095 62292471424 8 := fromAudit (cuts := [(45108341376,7),(53700406400,7),(15445632,7),(62292233856,7),(60144455168,7),(11184768,6),(60144225792,6),(53700201600,6),(13315200,6),(27924211328,6),(62292467712,6),(62277267072,6),(53700403200,5),(45108169344,5),(53687299200,5),(27917395584,5),(14913024,5),(15208064,5),(51539610624,3),(19327426560,3),(8915072,3),(41600,3),(14683648,4),(25776096768,4)]) (by decide +kernel) (each s2 (each s4 (each s6 (each s7 (each s1 (each s10 (each s9 (each s12 (each s13 (each s14 (each s15 (each s17 (each s18 (each s19 (each s20 (each s21 (each s22 (each s23 (each s24 (each s25 (each s26 (each s27 (each s28 (each s29 nilH)))))))))))))))))))))))) nilH
lemma s31 : No 4095 27917395610 6 := transported [(33,31),(31,35),(15,9),(15,4),(15,3),(15,7),(9,11),(11,1),(10,16),(9,13),(7,17),(4,22),(3,19),(1,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s4
lemma s32 : No 4095 241338 6 := transported [(17,11),(17,5),(17,31),(11,34),(7,16),(5,33),(4,9),(1,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s31
lemma s33 : No 4095 62277029562 6 := transported [(17,31),(11,34),(7,16),(5,33),(4,9),(1,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s0
lemma s34 : No 4095 108186 5 := transported [(15,9),(15,4),(15,3),(15,7),(9,11),(11,1),(10,16),(9,13),(7,17),(4,22),(3,19),(1,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s13
lemma s35 : No 4095 174762 5 := transported [(16,17),(4,11),(4,10),(4,5),(3,9),(1,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s34
lemma s36 : No 4095 27917393946 5 := transported [(9,10),(15,16),(10,34),(9,33),(7,31),(3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s34
lemma s37 : No 4095 60129545784 5 := transported [(5,23),(4,22),(3,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s9
lemma s38 : No 4095 62277263418 5 := plain (by decide +kernel)
lemma s39 : No 4095 45097331370 5 := transported [(17,31),(11,34),(9,4),(4,16),(5,33),(4,7),(1,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s38
lemma s40 : No 4095 208050 4 := plain (by decide +kernel)
lemma s41 : No 4095 27917289114 4 := plain (by decide +kernel)
lemma s42 : No 4095 233016 4 := plain (by decide +kernel)
lemma s43 : No 4095 141440 2 := plain (by decide +kernel)
lemma s44 : No 4095 40970 2 := plain (by decide +kernel)
lemma s45 : No 4095 3640 3 := plain (by decide +kernel)
lemma s46 : No 4095 25769805336 3 := plain (by decide +kernel)
lemma s47 : No 4095 73746 2 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s48 : No 4095 62277267130 8 := fromAudit (cuts := [(27917395610,7),(241338,7),(62277029562,7),(60129775160,7),(174762,6),(27917393946,6),(60129545784,6),(108186,6),(53687299250,6),(62277267072,6),(45097331370,6),(62277263418,6),(208050,5),(53687299200,5),(27917395584,5),(27917289114,5),(233016,5),(51539610624,3),(19327426560,3),(141440,3),(40970,3),(3640,4),(25769805336,4),(73746,3)]) (by decide +kernel) (each s31 (each s32 (each s33 (each s0 (each s35 (each s36 (each s37 (each s34 (each s16 (each s17 (each s39 (each s38 (each s40 (each s20 (each s21 (each s41 (each s42 (each s24 (each s25 (each s43 (each s44 (each s45 (each s46 (each s47 nilH)))))))))))))))))))))))) nilH
lemma s49 : No 4095 62292471482 9 := fromAudit (cuts := [(62292471424,9),(62277267130,9)]) (by decide +kernel) (each s30 (each s48 nilH)) nilH
lemma s50 : No 4095 54774414579 9 := transported [(30,33),(18,21),(12,15),(6,9),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s49
lemma s51 : No 4095 5059795 6 := plain (by decide +kernel)
lemma s52 : No 4095 13897077 6 := transported [(12,6),(6,23),(12,20),(12,8),(11,13),(8,7),(7,5),(6,19),(5,16),(1,10),(1,2),(0,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s51
lemma s53 : No 4095 13048945 5 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s54 : No 4095 14114165 7 := fromAudit (cuts := [(13897077,7),(13048945,6)]) (by decide +kernel) (each s52 (each s53 nilH)) nilH
lemma s55 : No 4095 56922430837 8 := fromAudit (cuts := [(14114165,8)]) (by decide +kernel) (each s54 nilH) nilH
lemma s56 : No 4095 54761045235 8 := transported [(30,33),(12,15),(6,9),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s48
lemma s57 : No 4095 59056029175 8 := fromAudit (cuts := [(54761045235,9)]) (by decide +kernel) (each s56 nilH) nilH
lemma s58 : No 3279 39738149221 6 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s59 : No 3279 56922213749 8 := fromAudit (cuts := [(39738149221,7)]) (by decide +kernel) (each s58 nilH) nilH
lemma s60 : No 3279 56922430837 9 := fromAudit (cuts := [(56922213749,9)]) (by decide +kernel) (each s59 nilH) nilH
lemma s61 : No 3279 59070447095 10 := fromAudit (cuts := [(56922430837,10)]) (by decide +kernel) (each s60 nilH) nilH
set_option maxRecDepth 100000 in
lemma s62 : No 3307 10385895 8 := plain (by decide +kernel)
lemma s63 : No 3307 41886317031 9 := fromAudit (cuts := [(10385895,9)]) (by decide +kernel) (each s62 nilH) nilH
lemma s64 : No 3307 59070447095 10 := fromAudit (cuts := [(41886317031,10)]) (by decide +kernel) (each s63 nilH) nilH
lemma s65 : No 4078 63250345600 8 := transported [(5,29),(4,28),(3,27),(1,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s48
set_option maxRecDepth 100000 in
lemma s66 : No 4078 28353603200 7 := plain (by decide +kernel)
lemma s67 : No 4078 503441280 6 := plain (by decide +kernel)
lemma s68 : No 4078 32715694080 6 := transported [(9,10),(27,28),(15,16),(10,34),(9,33),(8,32),(7,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s67
lemma s69 : No 4078 30534534912 4 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s70 : No 4078 32715696000 8 := fromAudit (cuts := [(28353603200,8),(32715694080,7),(503441280,7),(30534534912,5)]) (by decide +kernel) (each s66 (each s68 (each s67 (each s69 nilH)))) nilH
lemma s71 : No 4078 67612438400 9 := fromAudit (cuts := [(63250345600,9),(32715696000,9)]) (by decide +kernel) (each s65 (each s70 nilH)) nilH
lemma s72 : No 4078 920350080 7 := plain (by decide +kernel)
lemma s73 : No 4078 32723558400 7 := plain (by decide +kernel)
lemma s74 : No 4078 511305600 7 := transported [(10,9),(27,28),(21,22),(15,16),(10,33),(9,34),(8,32),(7,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s73
lemma s75 : No 4078 939527680 4 := plain (by decide +kernel)
lemma s76 : No 4078 167813120 3 := plain (by decide +kernel)
lemma s77 : No 3310 886263040 6 := plain (by decide +kernel)
lemma s78 : No 3310 903089472 6 := plain (by decide +kernel)
lemma s79 : No 3310 889412928 6 := plain (by decide +kernel)
lemma s80 : No 3310 886050048 5 := plain (by decide +kernel)
lemma s81 : No 3310 630610240 5 := plain (by decide +kernel)
lemma s82 : No 3310 357913920 5 := plain (by decide +kernel)
lemma s83 : No 3310 630458688 4 := plain (by decide +kernel)
lemma s84 : No 3310 872631552 4 := plain (by decide +kernel)
lemma s85 : No 3310 352408896 4 := plain (by decide +kernel)
lemma s86 : No 3310 889195840 4 := plain (by decide +kernel)
lemma s87 : No 3310 613419264 3 := plain (by decide +kernel)
lemma s88 : No 3310 872418560 3 := plain (by decide +kernel)
lemma s89 : No 3310 835132480 5 := transported [(23,5),(22,4),(18,0),(5,29),(4,28),(0,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s53
lemma s90 : No 3310 903303168 4 := plain (by decide +kernel)
lemma s91 : No 3310 340869120 2 := plain (by decide +kernel)
lemma s92 : No 3310 630607872 3 := plain (by decide +kernel)
lemma s93 : No 3310 357827904 3 := plain (by decide +kernel)
lemma s94 : No 3310 903086080 3 := plain (by decide +kernel)
lemma s95 : No 3310 620910912 3 := plain (by decide +kernel)
lemma s96 : No 3310 83906560 1 := plain (by decide +kernel)
lemma s97 : No 3310 613566720 3 := plain (by decide +kernel)
lemma s98 : No 3310 340870400 3 := plain (by decide +kernel)
lemma s99 : No 3310 886259712 3 := plain (by decide +kernel)
lemma s100 : No 3310 357912576 3 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s101 : No 3310 903306560 8 := fromAudit (cuts := [(886263040,7),(903089472,7),(889412928,7),(886050048,6),(630610240,6),(357913920,6),(630458688,5),(872631552,5),(352408896,5),(889195840,5),(613419264,4),(872418560,4),(835132480,6),(903303168,5),(340869120,3),(630607872,4),(357827904,4),(903086080,4),(620910912,4),(83906560,2),(613566720,4),(340870400,4),(886259712,4),(357912576,4)]) (by decide +kernel) (each s77 (each s78 (each s79 (each s80 (each s81 (each s82 (each s83 (each s84 (each s85 (each s86 (each s87 (each s88 (each s89 (each s90 (each s91 (each s92 (each s93 (each s94 (each s95 (each s96 (each s97 (each s98 (each s99 (each s100 nilH)))))))))))))))))))))))) nilH
lemma s102 : No 3726 1022611200 8 := transported [(24,27),(18,21),(12,15),(6,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s101
lemma s103 : No 3726 1056698240 9 := fromAudit (cuts := [(1022611200,9)]) (by decide +kernel) (each s102 nilH) nilH
set_option maxRecDepth 100000 in
lemma s104 : No 4078 1056698240 9 := fromAudit (cuts := [(920350080,8),(511305600,8),(939527680,5),(167813120,4)]) (others := [3726]) (by decide +kernel) (each s72 (each s74 (each s75 (each s76 nilH)))) (each s103 nilH)
lemma s105 : No 4078 47994374912 5 := plain (by decide +kernel)
lemma s106 : No 3310 57797512512 6 := plain (by decide +kernel)
lemma s107 : No 3310 40358906176 5 := plain (by decide +kernel)
lemma s108 : No 3310 22906406208 5 := plain (by decide +kernel)
lemma s109 : No 3310 56922213696 6 := plain (by decide +kernel)
lemma s110 : No 3310 56720624896 5 := plain (by decide +kernel)
lemma s111 : No 3310 22900901184 4 := plain (by decide +kernel)
lemma s112 : No 3310 53448281152 5 := plain (by decide +kernel)
lemma s113 : No 3310 57811402752 4 := plain (by decide +kernel)
lemma s114 : No 3310 5453905920 2 := plain (by decide +kernel)
lemma s115 : No 3310 40349206848 3 := plain (by decide +kernel)
lemma s116 : No 3310 39268124928 3 := plain (by decide +kernel)
lemma s117 : No 3310 40358903808 3 := plain (by decide +kernel)
lemma s118 : No 3310 22906404864 3 := plain (by decide +kernel)
lemma s119 : No 3310 56706993408 3 := plain (by decide +kernel)
lemma s120 : No 3310 22900899840 2 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s121 : No 3310 57811406144 8 := fromAudit (cuts := [(57797512512,7),(903089472,7),(886050048,6),(40358906176,6),(22906406208,6),(56922213696,7),(56720624896,6),(22900901184,5),(630458688,5),(889195840,5),(613419264,4),(872418560,4),(53448281152,6),(57811402752,5),(52626197568,6),(5453905920,3),(40349206848,4),(357827904,4),(903086080,4),(39268124928,4),(40358903808,4),(22906404864,4),(56706993408,4),(22900899840,3)]) (by decide +kernel) (each s106 (each s78 (each s80 (each s107 (each s108 (each s109 (each s110 (each s111 (each s83 (each s86 (each s87 (each s88 (each s112 (each s113 (each s8 (each s114 (each s115 (each s93 (each s94 (each s116 (each s117 (each s118 (each s119 (each s120 nilH)))))))))))))))))))))))) nilH
lemma s122 : No 3626 65446874880 8 := transported [(30,33),(24,27),(18,21),(6,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s121
set_option maxRecDepth 100000 in
lemma s123 : No 4078 65446874880 8 := fromAudit (cuts := [(939527680,5),(47994374912,6)]) (others := [3626]) (by decide +kernel) (each s75 (each s105 nilH)) (each s122 nilH)
lemma s124 : No 4078 65447120640 9 := fromAudit (cuts := [(65446874880,9)]) (by decide +kernel) (each s123 nilH) nilH
lemma s125 : No 4078 32723560320 9 := fromAudit (cuts := [(32715696000,9)]) (by decide +kernel) (each s70 nilH) nilH
lemma s126 : No 4078 63265549952 9 := transported [(5,29),(4,28),(3,27),(1,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s49
lemma s127 : No 4078 63265312384 8 := transported [(31,32),(25,26),(19,20),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s123
lemma s128 : No 4078 28360418944 8 := fromAudit (cuts := [(28353603200,8)]) (by decide +kernel) (each s66 nilH) nilH
set_option maxRecDepth 100000 in
lemma s129 : No 4078 67628687360 8 := plain (by decide +kernel)
lemma s130 : No 4078 906194304 6 := plain (by decide +kernel)
lemma s131 : No 4078 67628437376 8 := fromAudit (cuts := [(65446874880,9)]) (by decide +kernel) (each s123 nilH) nilH
lemma s132 : No 4078 63265546240 7 := transported [(14,20),(14,2),(2,8),(2,16),(8,22),(8,4),(4,10),(16,12),(22,18),(2,0),(20,35),(4,6),(18,34),(16,23),(2,5),(14,33),(0,11),(12,31),(11,29),(10,28),(8,27),(6,25),(5,21),(4,19),(2,15),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s54
lemma s133 : No 4078 988524160 7 := plain (by decide +kernel)
lemma s134 : No 4078 65431392000 7 := plain (by decide +kernel)
lemma s135 : No 4078 1022611200 7 := transported [(5,4),(5,2),(4,18),(18,29),(2,12),(12,28),(0,6),(6,27),(5,26),(4,21),(2,15),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s54
lemma s136 : No 4078 1040445312 7 := plain (by decide +kernel)
lemma s137 : No 4078 851971200 5 := plain (by decide +kernel)
lemma s138 : No 4078 45812984448 7 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s139 : No 1966 839068800 7 := plain (by decide +kernel)
lemma s140 : No 1966 973319808 8 := fromAudit (cuts := [(839068800,8)]) (by decide +kernel) (each s139 nilH) nilH
lemma s141 : No 1966 63250345600 9 := fromAudit (cuts := [(973319808,9)]) (by decide +kernel) (each s140 nilH) nilH
lemma s142 : No 1966 63265549952 10 := fromAudit (cuts := [(63250345600,10)]) (by decide +kernel) (each s141 nilH) nilH
lemma s143 : No 1966 67628691328 11 := fromAudit (cuts := [(63265549952,11)]) (by decide +kernel) (each s142 nilH) nilH
lemma s144 : No 3244 45108341376 7 := plain (by decide +kernel)
lemma s145 : No 3244 60144455168 7 := transported [(13,34),(19,22),(17,35),(13,31),(15,33),(13,16),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s144
lemma s146 : No 2542 55616474304 7 := transported [(31,17),(17,33),(17,9),(17,15),(15,21),(23,30),(9,29),(21,28),(17,25),(15,24),(15,7),(11,34),(9,6),(7,16),(6,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s145
lemma s147 : No 2542 57797512512 7 := transported [(31,32),(25,26),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s146
lemma s148 : No 2542 57811406144 8 := fromAudit (cuts := [(57797512512,8)]) (by decide +kernel) (each s147 nilH) nilH
lemma s149 : No 2542 57811623232 9 := fromAudit (cuts := [(57811406144,9)]) (by decide +kernel) (each s148 nilH) nilH
lemma s150 : No 2542 20719940800 7 := transported [(30,33),(24,27),(12,15),(6,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s66
lemma s151 : No 2542 20724921536 8 := fromAudit (cuts := [(20719940800,8)]) (by decide +kernel) (each s150 nilH) nilH
lemma s152 : No 2542 55630052544 9 := fromAudit (cuts := [(20724921536,9)]) (by decide +kernel) (each s151 nilH) nilH
lemma s153 : No 2542 25088062912 9 := fromAudit (cuts := [(20724921536,9)]) (by decide +kernel) (each s151 nilH) nilH
set_option maxRecDepth 100000 in
lemma s154 : No 2542 920346624 7 := plain (by decide +kernel)
lemma s155 : No 2542 59993190400 9 := fromAudit (cuts := [(920346624,8)]) (by decide +kernel) (each s154 nilH) nilH
lemma s156 : No 2542 59992968640 9 := fromAudit (cuts := [(57811406144,9)]) (by decide +kernel) (each s148 nilH) nilH
lemma s157 : No 3054 60144225792 6 := plain (by decide +kernel)
lemma s158 : No 3054 60144455168 7 := fromAudit (cuts := [(60144225792,7)]) (by decide +kernel) (each s157 nilH) nilH
lemma s159 : No 2542 53435636800 7 := transported [(30,33),(23,29),(22,28),(21,24),(12,15),(6,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s158
lemma s160 : No 2542 57797729600 8 := fromAudit (cuts := [(53435636800,8)]) (by decide +kernel) (each s159 nilH) nilH
lemma s161 : No 2542 59978776000 9 := fromAudit (cuts := [(57797729600,9)]) (by decide +kernel) (each s160 nilH) nilH
lemma s162 : No 2542 920350080 8 := fromAudit (cuts := [(920346624,8)]) (by decide +kernel) (each s154 nilH) nilH
lemma s163 : No 2542 937393600 9 := fromAudit (cuts := [(920350080,9)]) (by decide +kernel) (each s162 nilH) nilH
lemma s164 : No 2542 53435436096 6 := transported [(30,33),(23,29),(22,28),(21,24),(6,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s157
lemma s165 : No 2542 55629843648 8 := fromAudit (cuts := [(55616474304,8)]) (by decide +kernel) (each s146 nilH) nilH
lemma s166 : No 2542 59978550720 8 := fromAudit (cuts := [(57797512512,8)]) (by decide +kernel) (each s147 nilH) nilH
lemma s167 : No 2542 55616683200 8 := fromAudit (cuts := [(53435636800,8)]) (by decide +kernel) (each s159 nilH) nilH
lemma s168 : No 2542 25082033600 8 := fromAudit (cuts := [(20719940800,8)]) (by decide +kernel) (each s150 nilH) nilH
lemma s169 : No 3054 64440487680 8 := fromAudit (cuts := [(60144455168,8)]) (by decide +kernel) (each s158 nilH) nilH
lemma s170 : No 3054 66588503936 9 := fromAudit (cuts := [(64440487680,9)]) (by decide +kernel) (each s169 nilH) nilH
lemma s171 : No 2542 59070447040 9 := transported [(30,33),(18,21),(12,15),(6,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s170
set_option maxRecDepth 100000 in
lemma s172 : No 2542 58902405120 7 := plain (by decide +kernel)
lemma s173 : No 2542 58902408576 8 := fromAudit (cuts := [(58902405120,8)]) (by decide +kernel) (each s172 nilH) nilH
lemma s174 : No 2542 22906492224 7 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s175 : No 2542 59993193920 11 := fromAudit (cuts := [(57811623232,10),(55630052544,10),(25088062912,10),(59993190400,10),(59992968640,10),(59978776000,10),(937393600,10),(53435436096,7),(920346624,8),(20719940800,8),(57811406144,9),(55629843648,9),(57797729600,9),(59978550720,9),(20724921536,9),(55616683200,9),(25082033600,9),(920350080,9),(53435636800,8),(57797512512,8),(55616474304,8),(59070447040,10),(58902408576,9),(22906492224,8)]) (by decide +kernel) (each s149 (each s152 (each s153 (each s155 (each s156 (each s161 (each s163 (each s164 (each s154 (each s150 (each s148 (each s165 (each s160 (each s166 (each s151 (each s167 (each s168 (each s162 (each s159 (each s147 (each s146 (each s171 (each s173 (each s174 nilH)))))))))))))))))))))))) nilH
lemma s176 : No 2990 67628691328 11 := transported [(30,33),(24,27),(18,21),(12,15),(6,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s175
lemma s177 : No 3519 60144455168 6 := weaken (by decide +kernel) (by decide) s1
lemma s178 : No 3519 45108341376 6 := weaken (by decide +kernel) (by decide) s2
lemma s179 : No 3519 27924211328 6 := plain (by decide +kernel)
lemma s180 : No 3519 62292233856 6 := weaken (by decide +kernel) (by decide) s7
lemma s181 : No 3519 15445632 6 := weaken (by decide +kernel) (by decide) s6
lemma s182 : No 3519 2663040 4 := plain (by decide +kernel)
lemma s183 : No 3519 25776096768 4 := transported [(13,19),(19,34),(15,33),(13,22),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s182
lemma s184 : No 3238 27917395584 5 := plain (by decide +kernel)
lemma s185 : No 3519 27917395584 5 := weaken (by decide +kernel) (by decide) s184
lemma s186 : No 3519 60144225792 5 := weaken (by decide +kernel) (by decide) s9
lemma s187 : No 3519 6923904 5 := plain (by decide +kernel)
lemma s188 : No 3519 27924104832 5 := transported [(13,16),(19,22),(16,34),(15,33),(13,31),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s187
lemma s189 : No 3519 11184768 5 := weaken (by decide +kernel) (by decide) s10
lemma s190 : No 3519 27917289088 4 := plain (by decide +kernel)
lemma s191 : No 3519 108160 4 := plain (by decide +kernel)
lemma s192 : No 3519 25769805312 3 := plain (by decide +kernel)
lemma s193 : No 3519 41600 3 := plain (by decide +kernel)
lemma s194 : No 3519 62292467712 5 := plain (by decide +kernel)
lemma s195 : No 3519 45108169344 4 := plain (by decide +kernel)
lemma s196 : No 3519 62277267072 5 := transported [(33,35),(15,17),(9,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s17
lemma s197 : No 3519 14913024 4 := plain (by decide +kernel)
lemma s198 : No 3519 25776195072 4 := plain (by decide +kernel)
lemma s199 : No 3519 10740081280 4 := plain (by decide +kernel)
lemma s200 : No 3519 15208064 4 := plain (by decide +kernel)
lemma s201 : No 3214 27917395584 7 := transported [(28,29),(29,34),(28,33),(25,31),(15,17),(9,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s139
lemma s202 : No 3214 27924211328 8 := fromAudit (cuts := [(27917395584,8)]) (by decide +kernel) (each s201 nilH) nilH
lemma s203 : No 3214 62292471424 9 := fromAudit (cuts := [(27924211328,9)]) (by decide +kernel) (each s202 nilH) nilH
lemma s204 : No 3238 25776195072 5 := plain (by decide +kernel)
lemma s205 : No 3238 10740081280 5 := plain (by decide +kernel)
lemma s206 : No 3238 27924104832 5 := plain (by decide +kernel)
lemma s207 : No 3238 6923904 5 := plain (by decide +kernel)
lemma s208 : No 3238 25776096768 4 := plain (by decide +kernel)
lemma s209 : No 3238 2663040 4 := plain (by decide +kernel)
lemma s210 : No 3238 27924209664 4 := plain (by decide +kernel)
lemma s211 : No 3238 25776193536 3 := plain (by decide +kernel)
lemma s212 : No 3238 10740080640 3 := plain (by decide +kernel)
lemma s213 : No 3238 27917289088 4 := plain (by decide +kernel)
lemma s214 : No 3238 25769805312 3 := plain (by decide +kernel)
lemma s215 : No 3238 108160 4 := plain (by decide +kernel)
lemma s216 : No 3238 41600 3 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s217 : No 3238 27924211328 8 := fromAudit (cuts := [(25776195072,6),(10740081280,6),(27924104832,6),(6923904,6),(25776096768,5),(2663040,5),(27924209664,5),(27917395584,6),(25776193536,4),(10740080640,4),(27917289088,5),(25769805312,4),(108160,5),(41600,4)]) (by decide +kernel) (each s204 (each s205 (each s206 (each s207 (each s208 (each s209 (each s210 (each s184 (each s211 (each s212 (each s213 (each s214 (each s215 (each s216 nilH)))))))))))))) nilH
lemma s218 : No 3238 62292471424 9 := fromAudit (cuts := [(27924211328,9)]) (by decide +kernel) (each s217 nilH) nilH
lemma s219 : No 3242 62292471424 9 := transported [(19,22),(17,35),(16,31),(15,33),(13,34),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s203
lemma s220 : No 3244 15445632 7 := plain (by decide +kernel)
lemma s221 : No 3244 62292233856 7 := transported [(13,16),(19,22),(17,35),(16,34),(15,33),(13,31),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s220
lemma s222 : No 3244 60144225792 6 := transported [(23,33),(11,34),(9,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s157
lemma s223 : No 3244 11184768 6 := transported [(19,17),(19,13),(19,22),(17,35),(15,33),(13,34),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s222
lemma s224 : No 3244 53700406400 7 := plain (by decide +kernel)
lemma s225 : No 3244 27924211328 6 := plain (by decide +kernel)
lemma s226 : No 3244 25769903616 4 := plain (by decide +kernel)
lemma s227 : No 3244 10740081280 5 := plain (by decide +kernel)
lemma s228 : No 3244 14913024 5 := plain (by decide +kernel)
lemma s229 : No 3244 45108169344 5 := transported [(17,15),(15,35),(15,22),(17,33),(16,31),(15,19),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s228
lemma s230 : No 3244 27924104832 5 := plain (by decide +kernel)
lemma s231 : No 3244 6923904 5 := plain (by decide +kernel)
lemma s232 : No 3244 15208064 5 := plain (by decide +kernel)
lemma s233 : No 3244 41600 3 := plain (by decide +kernel)
lemma s234 : No 3244 25776195072 5 := plain (by decide +kernel)
lemma s235 : No 3244 25776096768 4 := plain (by decide +kernel)
lemma s236 : No 3244 27917395584 5 := plain (by decide +kernel)
lemma s237 : No 3244 27917289088 4 := plain (by decide +kernel)
lemma s238 : No 3244 14683648 4 := plain (by decide +kernel)
lemma s239 : No 3244 11012736 4 := plain (by decide +kernel)
lemma s240 : No 3244 10737459840 4 := plain (by decide +kernel)
lemma s241 : No 3244 25769805312 3 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s242 : No 3244 62292471424 9 := fromAudit (cuts := [(60144455168,8),(45108341376,8),(62292233856,8),(15445632,8),(60144225792,7),(11184768,7),(53700406400,8),(27924211328,7),(25769903616,5),(10740081280,6),(45108169344,6),(27924104832,6),(14913024,6),(6923904,6),(15208064,6),(41600,4),(25776195072,6),(25776096768,5),(27917395584,6),(27917289088,5),(14683648,5),(11012736,5),(10737459840,5),(25769805312,4)]) (by decide +kernel) (each s145 (each s144 (each s221 (each s220 (each s222 (each s223 (each s224 (each s225 (each s226 (each s227 (each s229 (each s230 (each s228 (each s231 (each s232 (each s233 (each s234 (each s235 (each s236 (each s237 (each s238 (each s239 (each s240 (each s241 nilH)))))))))))))))))))))))) nilH
lemma s243 : No 3519 62292471424 9 := fromAudit (cuts := [(60144455168,7),(45108341376,7),(27924211328,7),(62292233856,7),(15445632,7),(25776096768,5),(2663040,5),(27917395584,6),(60144225792,6),(27924104832,6),(11184768,6),(6923904,6),(27917289088,5),(108160,5),(25769805312,4),(41600,4),(53700406400,7),(62292467712,6),(45108169344,5),(62277267072,6),(14913024,5),(25776195072,5),(10740081280,5),(15208064,5)]) (others := [3214,3238,3242,3244]) checked243 (each s177 (each s178 (each s179 (each s180 (each s181 (each s183 (each s182 (each s185 (each s186 (each s188 (each s189 (each s187 (each s190 (each s191 (each s192 (each s193 (each s3 (each s194 (each s195 (each s196 (each s197 (each s198 (each s199 (each s200 nilH)))))))))))))))))))))))) (each s203 (each s218 (each s219 (each s242 nilH))))
lemma s244 : No 3502 61069299200 7 := plain (by decide +kernel)
lemma s245 : No 3502 28353603200 7 := weaken (by decide +kernel) (by decide) s66
lemma s246 : No 3502 63250108032 7 := transported [(29,33),(17,31),(15,25),(15,7),(11,34),(9,28),(7,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s244
lemma s247 : No 3502 973319808 7 := transported [(29,17),(17,11),(29,33),(17,31),(15,25),(11,34),(9,28),(7,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s245
lemma s248 : No 3502 61069069824 6 := plain (by decide +kernel)
lemma s249 : No 3502 45801974400 6 := plain (by decide +kernel)
lemma s250 : No 3502 63250341888 6 := plain (by decide +kernel)
lemma s251 : No 3502 167813120 3 := plain (by decide +kernel)
lemma s252 : No 3502 26172556800 5 := plain (by decide +kernel)
lemma s253 : No 3502 45801971712 5 := plain (by decide +kernel)
lemma s254 : No 3502 28353601536 5 := plain (by decide +kernel)
lemma s255 : No 3502 939757056 5 := transported [(10,29),(11,28),(9,27),(16,17),(11,22),(10,23),(9,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s228
lemma s256 : No 3502 28353496704 5 := transported [(11,29),(11,17),(29,34),(17,33),(11,31),(15,25),(11,7),(9,28),(7,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s255
lemma s257 : No 3502 704817792 5 := plain (by decide +kernel)
lemma s258 : No 3502 436315776 5 := plain (by decide +kernel)
lemma s259 : No 3502 973082240 5 := plain (by decide +kernel)
lemma s260 : No 3502 26172458496 4 := plain (by decide +kernel)
lemma s261 : No 3502 939527680 4 := plain (by decide +kernel)
lemma s262 : No 3502 10905231360 4 := plain (by decide +kernel)
lemma s263 : No 3502 704815104 4 := plain (by decide +kernel)
lemma s264 : No 3502 63250345600 10 := fromAudit (cuts := [(61069299200,8),(28353603200,8),(63250108032,8),(973319808,8),(61069069824,7),(45801974400,7),(63250341888,7),(167813120,4),(26172556800,6),(45801971712,6),(28353601536,6),(28353496704,6),(939757056,6),(704817792,6),(436315776,6),(973082240,6),(26172458496,5),(939527680,5),(10905231360,5),(704815104,5)]) checked264 (each s244 (each s245 (each s246 (each s247 (each s248 (each s249 (each s250 (each s251 (each s252 (each s253 (each s254 (each s256 (each s255 (each s257 (each s258 (each s259 (each s260 (each s261 (each s262 (each s263 nilH)))))))))))))))))))) nilH
lemma s265 : No 3502 63265549952 11 := fromAudit (cuts := [(63250345600,11)]) (by decide +kernel) (each s264 nilH) nilH
lemma s266 : No 3502 63265549952 10 := weaken (by decide +kernel) (by decide) s265
lemma s267 : No 3503 63265549952 10 := weaken (by decide +kernel) (by decide) s266
lemma s268 : No 3246 63265549952 10 := weaken (by decide +kernel) (by decide) s267
lemma s269 : No 3519 63265549952 10 := fromAudit (cuts := [(62292471424,10)]) (others := [3246]) (by decide +kernel) (each s243 nilH) (each s268 nilH)
lemma s270 : No 3519 67628691328 11 := fromAudit (cuts := [(63265549952,11)]) (by decide +kernel) (each s269 nilH) nilH
lemma s271 : No 3502 67628691328 11 := weaken (by decide +kernel) (by decide) s270
lemma s272 : No 3310 22900987200 6 := plain (by decide +kernel)
lemma s273 : No 3310 22900985856 4 := plain (by decide +kernel)
set_option maxRecDepth 100000 in
lemma s274 : No 3310 57797729600 8 := fromAudit (cuts := [(22900987200,7),(57797512512,7),(889412928,7),(22900985856,5)]) (by decide +kernel) (each s272 (each s106 (each s79 (each s273 nilH)))) nilH
set_option maxRecDepth 100000 in
lemma s275 : No 3310 22906492224 7 := plain (by decide +kernel)
lemma s276 : No 3310 40359057728 6 := plain (by decide +kernel)
lemma s277 : No 3310 57811619840 6 := plain (by decide +kernel)
lemma s278 : No 3310 56720837888 6 := plain (by decide +kernel)
lemma s279 : No 3310 22906490880 5 := plain (by decide +kernel)
lemma s280 : No 3310 57811623232 10 := fromAudit (cuts := [(57811406144,9),(57797729600,9),(903306560,9),(22906492224,8),(886050048,6),(22900987200,7),(57797512512,7),(889412928,7),(886263040,7),(903089472,7),(40359057728,7),(57811619840,7),(56720837888,7),(22906490880,6),(40358906176,6),(22906406208,6),(630610240,6),(357913920,6),(56720624896,6),(22900985856,5),(22900901184,5),(630458688,5),(872631552,5),(352408896,5)]) checked280 (each s121 (each s274 (each s101 (each s275 (each s80 (each s272 (each s106 (each s79 (each s77 (each s78 (each s276 (each s277 (each s278 (each s279 (each s107 (each s108 (each s81 (each s82 (each s110 (each s273 (each s111 (each s83 (each s84 (each s85 nilH)))))))))))))))))))))))) nilH
lemma s281 : No 3758 65447120640 10 := transported [(30,33),(24,27),(18,21),(12,15),(6,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s280
lemma s282 : No 3758 67628691328 11 := fromAudit (cuts := [(65447120640,11)]) (by decide +kernel) (each s281 nilH) nilH
lemma s283 : No 3886 839068800 7 := transported [(25,29),(11,13),(10,16),(7,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s139
lemma s284 : No 3886 973319808 8 := fromAudit (cuts := [(839068800,8)]) (by decide +kernel) (each s283 nilH) nilH
lemma s285 : No 3886 63250345600 9 := fromAudit (cuts := [(973319808,9)]) (by decide +kernel) (each s284 nilH) nilH
lemma s286 : No 3886 63265549952 10 := fromAudit (cuts := [(63250345600,10)]) (by decide +kernel) (each s285 nilH) nilH
lemma s287 : No 3886 67628691328 11 := fromAudit (cuts := [(63265549952,11)]) (by decide +kernel) (each s286 nilH) nilH
lemma s288 : No 4078 67628691328 11 := fromAudit (cuts := [(67612438400,10),(1056698240,10),(65447120640,10),(32723560320,10),(63265549952,10),(65446874880,9),(32715696000,9),(63265312384,9),(63250345600,9),(28360418944,9),(28353603200,8),(67628687360,9),(906194304,7),(67628437376,9),(63265546240,8),(32723558400,8),(988524160,8),(511305600,8),(65431392000,8),(1022611200,8),(939527680,5),(1040445312,8),(851971200,6),(45812984448,8)]) (others := [1966,2990,3502,3758,3886]) checked288 (each s71 (each s104 (each s124 (each s125 (each s126 (each s123 (each s70 (each s127 (each s65 (each s128 (each s66 (each s129 (each s130 (each s131 (each s132 (each s73 (each s133 (each s74 (each s134 (each s135 (each s75 (each s136 (each s137 (each s138 nilH)))))))))))))))))))))))) (each s143 (each s176 (each s271 (each s282 (each s287 nilH)))))
lemma s289 : No 4078 59993193920 11 := transported [(30,33),(24,27),(18,21),(12,15),(6,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s288
lemma s290 : No 3310 59070447095 10 := transported [(5,29),(4,28),(2,26),(1,25),(0,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s289
set_option maxRecDepth 100000 in
lemma s291 : No 4095 59070447095 10 := fromAudit (cuts := [(54774414579,10),(56922430837,9),(59056029175,9),(55848209664,6),(10385856,7),(5059795,7)]) (others := [3279,3307,3310]) (by decide +kernel) (each s50 (each s55 (each s57 (each s11 (each s5 (each s51 nilH)))))) (each s61 (each s64 (each s290 nilH)))
lemma s292 : No 4095 59993193920 10 := transported [(5,29),(4,28),(2,26),(1,25),(0,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s291
lemma s293 : No 4095 67628691328 10 := transported [(30,33),(24,27),(18,21),(12,15),(6,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s292
lemma s294 : No 4095 66588503998 10 := transported [(30,33),(18,21),(12,15),(6,9),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s291
lemma s295 : No 3519 68719476672 11 := fromAudit (cuts := [(67628691328,12)]) (by decide +kernel) (each s270 nilH) nilH
lemma s296 : No 3519 67662512127 11 := transported [(5,29),(4,28),(3,27),(2,26),(1,25),(0,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s295
lemma s297 : No 3502 63265550010 11 := fromAudit (cuts := [(63265549952,12)]) (by decide +kernel) (each s265 nilH) nilH
lemma s298 : No 3502 67628691390 12 := fromAudit (cuts := [(63265550010,12)]) (by decide +kernel) (each s297 nilH) nilH
lemma s299 : No 3502 68719476735 12 := fromAudit (cuts := [(67628691390,13)]) (by decide +kernel) (each s298 nilH) nilH
lemma s300 : No 3519 68719476735 12 := fromAudit (cuts := [(68719476672,12),(67662512127,12)]) (others := [3502]) (by decide +kernel) (each s295 (each s296 nilH)) (each s299 nilH)
lemma s301 : No 4078 59993193975 11 := fromAudit (cuts := [(59993193920,12)]) (by decide +kernel) (each s289 nilH) nilH
lemma s302 : No 4078 67628691390 11 := transported [(30,33),(24,27),(18,21),(12,15),(6,9),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) s301
lemma s303 : No 4078 68719476735 12 := fromAudit (cuts := [(67628691390,12),(59993193975,12)]) (others := [3502]) (by decide +kernel) (each s302 (each s301 nilH)) (each s299 nilH)
lemma s304 : No 4095 68719476735 12 := fromAudit (cuts := [(67628691328,11),(59070447095,11),(59993193920,11),(66588503998,11)]) (others := [3519,4078]) (by decide +kernel) (each s293 (each s291 (each s292 (each s294 nilH)))) (each s300 (each s303 nilH))
end PEqualNP.Outside.V_meta_125472__k13_aux.Certificate
theorem PEqualNP.Outside.V_meta_125472__k13 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17607436889 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17607436889 (6 * i.val + j.val)) C →
  13 ≤ C.size)) := by
  constructor
  · exact PEqualNP.Outside.V_meta_125472__k13_aux.Construction.upper
  · intro C hf _ rep
    by_contra! small
    apply PEqualNP.Outside.V_meta_125472__k13_aux.Lanes.refute_core
      (PEqualNP.Outside.V_meta_125472__k13_aux.Compact.finish PEqualNP.Outside.V_meta_125472__k13_aux.Certificate.s304) C _ (by omega) rep
    intro g hg
    exact hf g hg
