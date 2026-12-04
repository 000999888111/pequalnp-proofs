import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_125443__k15_aux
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
abbrev W : Type := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))
abbrev W.tt (w : W) : ℕ := w.1.1.1
abbrev W.lo (w : W) : ℕ := w.1.1.2
abbrev W.hi (w : W) : ℕ := w.1.2.1
abbrev W.s0 (w : W) : ℕ := w.1.2.2
abbrev W.s1 (w : W) : ℕ := w.2.1.1
abbrev W.a (w : W) : ℕ := w.2.1.2
abbrev W.b (w : W) : ℕ := w.2.2.1
abbrev W.c (w : W) : ℕ := w.2.2.2
section Wmk
variable (x0 x1 x2 x3 x4 x5 x6 x7 : ℕ)
theorem W.tt_mk : W.tt (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x0 := rfl
theorem W.lo_mk : W.lo (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x1 := rfl
theorem W.hi_mk : W.hi (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x2 := rfl
theorem W.s0_mk : W.s0 (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x3 := rfl
theorem W.s1_mk : W.s1 (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x4 := rfl
theorem W.a_mk : W.a (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x5 := rfl
theorem W.b_mk : W.b (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x6 := rfl
theorem W.c_mk : W.c (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x7 := rfl
end Wmk
abbrev St : Type := ℕ × ℕ × List W
abbrev St.ls (s : St) : ℕ := s.1
abbrev St.pz (s : St) : ℕ := s.2.1
abbrev St.ws (s : St) : List W := s.2.2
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
def bOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))
def bOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (bOneG m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (bOneL cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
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
def uOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))
def uOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (uOneG m60 guard d maxNext sz next a preCut pre post tt pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (uOneL cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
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
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩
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
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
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
  unfold bOne bOneL bOneG kidsBOne rOfW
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
  unfold uOne uOneL uOneG kidsUOne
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
      (fun (s : St) => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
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
def WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop :=
  (w.tt &&& M = w.tt) ∧ (w.lo = loOf pairs w.tt) ∧ (w.hi = hiOf pairs w.tt) ∧ (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) ∧
  bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) ∧
  (w.c = w.a ||| w.b)
section WWFacc
variable {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W}
theorem WWF.sub (h : WWF M pairs lanes w) : w.tt &&& M = w.tt := h.1
theorem WWF.hlo (h : WWF M pairs lanes w) : w.lo = loOf pairs w.tt := h.2.1
theorem WWF.hhi (h : WWF M pairs lanes w) : w.hi = hiOf pairs w.tt := h.2.2.1
theorem WWF.hs1 (h : WWF M pairs lanes w) : w.s1 = w.lo ^^^ w.hi := h.2.2.2.1
theorem WWF.hs0 (h : WWF M pairs lanes w) : w.s0 = w.lo &&& w.s1 := h.2.2.2.2.1
theorem WWF.ha (h : WWF M pairs lanes w) : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) := h.2.2.2.2.2.1
theorem WWF.hb (h : WWF M pairs lanes w) : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := h.2.2.2.2.2.2.1
theorem WWF.hc (h : WWF M pairs lanes w) : w.c = w.a ||| w.b := h.2.2.2.2.2.2.2
end WWFacc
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
    WWF M pairs lanes ⟨⟨⟨tt, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, xa⟩, ⟨xb, xa ||| xb⟩⟩⟩ := by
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
    WWF M pairs lanes ⟨⟨⟨tt, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, xa⟩, ⟨xb, xa ||| xb⟩⟩⟩ := by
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
    WWF M pairs lanes ⟨⟨⟨M ^^^ a.tt, lo⟩, ⟨hi, a.hi &&& a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [W.tt_mk, W.lo_mk, W.hi_mk, W.s0_mk, W.s1_mk, W.a_mk, W.b_mk, W.c_mk]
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
        let nw : W := ⟨⟨⟨z, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, za⟩, ⟨zb, zc⟩⟩⟩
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
          have hnw_eq : (⟨⟨⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt, if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo⟩, ⟨if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi, Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))⟩⟩, ⟨⟨Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi), if isOr then Nat.land a.a b.a else Nat.lor a.a b.a⟩, ⟨if isOr then Nat.lor a.b b.b else Nat.land a.b b.b, Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩⟩⟩ : W) = nw := by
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
      let nw : W := ⟨⟨⟨z, m60 ^^^ a.lo⟩, ⟨m60 ^^^ a.hi, a.hi &&& a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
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
        have hnw_eq : (⟨⟨⟨Nat.xor M a.tt, Nat.xor m60 a.lo⟩, ⟨Nat.xor m60 a.hi, Nat.land a.hi a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ : W) = nw := by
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
def TARGET_FULL : ℕ := 15323271515
lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]
def allCells : List (Fin 6 × Fin 6) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5)]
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
  ⟨⟨⟨w, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, a⟩, ⟨b, Nat.lor a b⟩⟩⟩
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
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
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
lemma hGOAL_eq : enc (allCells.map (fun p => (15323271515 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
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
def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefuteFrom (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avMA M A)
def maskList : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: maskList xs (am / 2) else maskList xs (am / 2)
def inpA (am : ℕ) : List ℕ := maskList INP_ALL am
theorem subRefuteFrom_all {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M INP_ALL k := h
theorem subRefute_of_all {M k : ℕ} (h : SubRefuteFrom M INP_ALL k) : SubRefute M k := h
theorem avMA_mono {M : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A') : avMA M A ⊆ avMA M A' := by
  intro x hx
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hx
  exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩
theorem subRefuteFrom_mono' {M k : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  fun hb => h' (build_subset hb (avMA_mono h))
theorem subRefuteFrom_mono {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  subRefuteFrom_mono' (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem maskList_sub (L : List ℕ) : ∀ (am a : ℕ), a ∈ maskList L am → a ∈ L := by
  induction L with
  | nil => intro am a ha; simp [maskList] at ha
  | cons x xs ih =>
    intro am a ha
    simp only [maskList] at ha
    split_ifs at ha
    · rcases List.mem_cons.mp ha with rfl | h'
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
    · exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem subRefuteFrom_of_full (am : ℕ) {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M (inpA am) k :=
  subRefuteFrom_mono' (fun a ha => maskList_sub INP_ALL am a ha) h
theorem ball_full (am : ℕ) {lanes : List (ℕ × ℕ)} (h : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1)) :
    ∀ p ∈ lanes, SubRefuteFrom p.1 (inpA am) (p.2 - 1) :=
  fun p hp => subRefuteFrom_of_full am (h p hp)
def RootFree (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : RootFree M A K []) :
    SubRefuteFrom M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
theorem rootFree_split (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
    (hA : A.all (fun a => a == w || A'.contains a) = true)
    (h1 : RootFree M A' K req) (h2 : RootFree M A K (w :: req)) : RootFree M A K req := by
  intro zs S hle hS hreq hpor
  by_cases hw : w &&& M ∈ S
  · refine h2 zs S hle hS ?_ hpor
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hw
    · exact hreq r hr'
  · refine h1 zs S hle ?_ hreq hpor
    intro x hx
    have hxA := hS hx
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hxA ⊢
    obtain ⟨⟨a, ha, rfl⟩, h0, h1'⟩ := hxA
    refine ⟨⟨a, ?_, rfl⟩, h0, h1'⟩
    have hb := List.all_eq_true.mp hA a ha
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hb
    rcases hb with rfl | hmem
    · exact absurd hx hw
    · exact hmem
def reqIn (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def mkInpwA (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)
def checkNodeA (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem transportA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : permGateWord xs M = M')
    (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMA M A).image (permGateWord xs) = avMA M' A')
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  intro hb
  have hb' := permGateWord_build xs M (TARGET_FULL &&& M) k (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'
def checkNodeS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    checkNodeA M target ngoal m60 guard binit K lanes inpw A =
      (checkNodeS M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem dedupNat_mem : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ dedupNat xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [dedupNat]
  | cons x xs ih =>
    intro acc y
    by_cases hc : acc.contains x = true
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      rw [dedupNat, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [dedupNat, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto
theorem dedupNat_nodup : ∀ (xs acc : List ℕ), acc.Nodup → (dedupNat xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [dedupNat]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [dedupNat, if_pos hc]; exact ih acc h
    · rw [dedupNat, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)
theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl
theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
    ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]
theorem mkInpwA_tt (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (mkInpwA M target lanes A).map W.tt =
      dedupNat ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _
theorem checkW_mkW {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    checkW M pairs lanes (mkW pairs lanes y) = true := by
  have e : checkW M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (packFlatA y lanes) (packFlatA y lanes) && Nat.beq (packFlatB y lanes) (packFlatB y lanes) &&
      Nat.beq (Nat.lor (packFlatA y lanes) (packFlatB y lanes))
        (Nat.lor (packFlatA y lanes) (packFlatB y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]
theorem mem_mkInpwA {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ mkInpwA M target lanes A) :
    ∃ x ∈ A, w = mkW (mkPairs M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [mkInpwA, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (dedupNat_mem _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩
theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : checkNodeS M target ngoal m60 guard binit K lanes = true) :
    checkNodeA M target ngoal m60 guard binit K lanes (mkInpwA M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((mkInpwA M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [mkInpwA_tt]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (dedupNat_mem _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl
theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)

def unpackSwF : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, h =>
    if Nat.beq (Nat.mod h 4096) 0 then []
    else (Nat.div (Nat.sub (Nat.mod h 4096) 1) 64, Nat.mod (Nat.sub (Nat.mod h 4096) 1) 64) :: unpackSwF n (Nat.div h 4096)
abbrev unpackSw (h : ℕ) : List (ℕ × ℕ) := unpackSwF 96 h

def chkTr (xs : List (ℕ × ℕ)) (M M' : ℕ) (A A' : List ℕ) : Bool :=
  Nat.beq (permGateWord xs M) M' &&
  Nat.beq (permGateWord xs (Nat.land TARGET_FULL M)) (Nat.land TARGET_FULL M') &&
  decide ((avMA M A).image (permGateWord xs) = avMA M' A')
theorem transportP (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (h : chkTr xs M M' A A' = true) (hs : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  unfold chkTr at h
  simp only [Bool.and_eq_true, Nat.beq_eq, land_eq, decide_eq_true_eq] at h
  exact transportA xs h.1.1 h.1.2 h.2 hs

theorem andL {a b : Bool} (h : (a && b) = true) : a = true := (Bool.and_eq_true a b).mp h |>.1
theorem andR {a b : Bool} (h : (a && b) = true) : b = true := (Bool.and_eq_true a b).mp h |>.2

theorem weakA {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (hs : SubRefuteFrom M A' k) : SubRefuteFrom M A k := subRefuteFrom_mono h hs

theorem expandR (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun (s : St) => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true :=
  expand_refute cell target ngoal m60 guard k L h1 h2
theorem rootFree_reqMono {M K : ℕ} {A req req' : List ℕ} (h : req.all (fun r => req'.contains r) = true)
    (h1 : RootFree M A K req) : RootFree M A K req' :=
  fun zs S hle hS hreq hpor =>
    h1 zs S hle hS (fun r hr => hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp h r hr))) hpor
theorem maskList_sublist : ∀ (L : List ℕ) (am : ℕ), (maskList L am).Sublist L
  | [], _ => List.Sublist.slnil
  | x :: xs, am => by
    simp only [maskList]
    split_ifs
    · exact (maskList_sublist xs (am / 2)).cons₂ x
    · exact (maskList_sublist xs (am / 2)).cons x
lemma inpAll_cell_nodup : (INP_ALL.map (· &&& CELL_FULL)).Nodup := by decide +kernel
def chkKill (Ms Ks K : ℕ) (A : List ℕ) : Bool :=
  Nat.beq (Nat.land Ms CELL_FULL) Ms && !Nat.beq (Nat.land TARGET_FULL Ms) 0 &&
  !Nat.beq (Nat.land TARGET_FULL Ms) Ms &&
  Nat.ble K ((A.filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks)
theorem killP {Ms Ks K m : ℕ} (h : chkKill Ms Ks K (inpA m) = true) (hL : SubRefuteFrom Ms (inpA m) Ks) :
    RootFree CELL_FULL (inpA m) K (inpA m) := by
  unfold chkKill at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsubb, ht0b⟩, ht1b⟩, hlenb⟩ := h
  have hsub : Ms &&& CELL_FULL = Ms := Nat.eq_of_beq_eq_true hsubb
  have ht0 : TARGET_FULL &&& Ms ≠ 0 := fun he => by simp [land_eq, he] at ht0b
  have ht1 : TARGET_FULL &&& Ms ≠ Ms := fun he => by simp [land_eq, he] at ht1b
  have hlen : K ≤ ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks :=
    Nat.le_of_ble_eq_true hlenb
  have hcm : ∀ u : ℕ, (u &&& CELL_FULL) &&& Ms = u &&& Ms := fun u => by
    rw [Nat.and_assoc, Nat.and_comm CELL_FULL Ms, hsub]
  intro zs S hzs hS hreq hpor
  have htr := livePor_to_trace hpor
  have hinv : ∀ w ∈ S, inAvailM Ms (avMA Ms (inpA m)) (w &&& Ms) := by
    intro w hw
    have hav := hS hw
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hav
    obtain ⟨⟨u, hu, rfl⟩, _, _⟩ := hav
    rw [hcm u]
    by_cases h0 : u &&& Ms = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& Ms = Ms
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩), h0, h1⟩))
  obtain ⟨mc, hmc, hb⟩ := liveTrace_proj_submat (M := CELL_FULL) (M' := Ms)
    (target := TARGET_FULL &&& CELL_FULL) hsub (by rw [hcm]; exact ht0) (by rw [hcm]; exact ht1)
    zs S (avMA Ms (inpA m)) htr hinv
  have hcard : ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length ≤
      (S.filter (fun w => isFlatOn Ms w = true)).card := by
    have hsl : (((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).map
        (· &&& CELL_FULL)).Sublist (INP_ALL.map (· &&& CELL_FULL)) :=
      (List.filter_sublist.trans (maskList_sublist INP_ALL m)).map _
    have hnd := inpAll_cell_nodup.sublist hsl
    rw [← List.length_map (f := (· &&& CELL_FULL)), ← List.toFinset_card_of_nodup hnd]
    apply Finset.card_le_card
    intro y hy
    rw [List.mem_toFinset] at hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hu1, hu2⟩ := List.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hreq u hu1, (isFlatOn_iff _ _).mpr ?_⟩
    rw [hcm u]
    simp only [Bool.or_eq_true] at hu2
    rcases hu2 with h2 | h2
    · exact Or.inl (Nat.eq_of_beq_eq_true h2)
    · exact Or.inr (Nat.eq_of_beq_eq_true h2)
  have hmcK : mc ≤ Ks := by omega
  have hb2 := build_mono hb hmcK
  rw [hcm] at hb2
  exact hL hb2
theorem rootFree_roots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hR : ∀ l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K →
        ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) 0 zs (l.map W.tt).toFinset) :
    RootFree M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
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
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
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
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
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
    rw [hguard]
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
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
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  rw [ht_eq] at hpor'
  exact hR l hl_root zs hzs_le hpor'
def m60F : ℕ := 2 ^ (mkPairs CELL_FULL TARGET_FULL (List.range NM)).length - 1
theorem coverTop {K : ℕ} {masks : List ℕ}
    (hcov : (checkNodeS CELL_FULL TARGET_FULL (Nat.xor CELL_FULL TARGET_FULL) m60F 0 0 K [] &&
      (((mkInpwA CELL_FULL TARGET_FULL [] INP_ALL).sublists.filter (okRoot m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all
      (fun (s : St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& CELL_FULL)))) = true)
    (every : ∀ m ∈ masks, RootFree CELL_FULL (inpA m) K (inpA m)) : SubRefuteFrom CELL_FULL INP_ALL K := by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS, hc⟩ := hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req := []) (checkNodeA_mk (A := INP_ALL) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl' := List.mem_filter.mp hl
  have hok : okRoot m60F 0 0 K l = true := ((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub := List.mem_sublists.mp hl'.1
  have hmem : (⟨0, Nat.sub 0 (sumC l), l⟩ : St) ∈
      (((mkInpwA CELL_FULL TARGET_FULL [] INP_ALL).sublists.filter (okRoot m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))) :=
    List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl'.1, hok⟩, rfl⟩
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ hmem)
  have e : l.map W.tt = (inpA m).map (· &&& CELL_FULL) := beq_iff_eq.mp he
  refine every m hm zs _ hzs ?_ ?_ hpor
  · intro x hx
    rw [List.mem_toFinset] at hx
    have hx' := hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, _, hwy, h0, h1⟩ := mem_mkInpwA (hlsub.subset hw)
    have htt : w.tt = y &&& CELL_FULL := by rw [hwy]; rfl
    rw [e] at hx'
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx', ?_, ?_⟩
    · rw [htt]; intro hz; rw [land_eq, hz] at h0; exact absurd h0 (by decide)
    · rw [htt]; intro hz; rw [land_eq, hz] at h1; simp at h1
  · intro r hr
    rw [List.mem_toFinset, e]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
abbrev bank (m a k:Nat):=SubRefuteFrom m (inpA a) k
abbrev root (a:Nat):=RootFree CELL_FULL (inpA a) 14 (inpA a)
def cases935:List Nat:=[2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈cases935,root a):SubRefute CELL_FULL 14 :=
 subRefute_of_all (coverTop (masks:=cases935) (by decide +kernel) ha)
theorem refute_core (main_refute:SubRefute CELL_FULL 14) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (15323271515 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (main_refute:SubRefute CELL_FULL 14) (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (15323271515 : ℕ).testBit (6 * u.val + v.val)) C) : 15 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125443__k15_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125443__k15_aux
namespace PEqualNP.Outside.V_meta_125443__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma ext_gate {M E : Nat} (sub:M &&& E=M) {a:Finset Nat} {z:Nat}
    (h: stepOk (bopM M) (uopM M) a z) (f:Nat → Nat)
    (ok:∀x∈a,f x &&& M=x) :
    ∃ w, w &&& M=z ∧ stepOk (bopM E) (uopM E) (a.image f) w := by
  have nonflat (w:Nat) (hw:w &&& M=z) (nz:z≠0 ∧ z≠M): w≠0 ∧ w≠E := by
    constructor
    · intro e;subst w;simp at hw;exact nz.1 hw.symm
    · intro e;subst w;rw [Nat.and_comm,sub] at hw;exact nz.2 hw.symm
  rcases h with ⟨x,y,ne,rfl,h⟩ | ⟨x,rfl,h⟩
  · have hx :=ok x (by simp)
    have hy :=ok y (by simp)
    have diff:f x≠f y := by intro eq;rw [eq,hy] at hx;exact ne hx.symm
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    have go (w:Nat) (hw:w &&& M=z) (hh:w=f x &&& f y ∨ w=f x ||| f y):
        ∃ w,w &&& M=z ∧ stepOk (bopM E) (uopM E) (({x,y}:Finset Nat).image f) w :=
      ⟨w,hw,Or.inl ⟨f x,f y,diff,by simp,Finset.mem_filter.mpr
         ⟨by simpa only [Finset.mem_insert,Finset.mem_singleton] using hh,nonflat w hw nf⟩⟩⟩
    rcases hm with h1|h2
    · exact go _ (by rw [restrict_and,hx,hy,h1]) (Or.inl rfl)
    · exact go _ (by rw [restrict_or,hx,hy,h2]) (Or.inr rfl)
  · have hx:=ok x (by simp)
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    have hw:(E ^^^ f x) &&& M=z:=by rw [restrict_xor sub,hx,Finset.mem_singleton.mp hm]
    exact ⟨_,hw,Or.inr ⟨f x,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ hw nf⟩⟩⟩
lemma ext_trace {M E t:Nat} (sub:M &&& E=M) (zs:List Nat):
    ∀ (s:Finset Nat) (f:Nat → Nat), liveTrace (bopM M) (uopM M) t zs s →
      (∀x∈s,f x &&& M=x) →
      ∃ y vs,y &&& M=t ∧ vs.length=zs.length ∧ liveTrace (bopM E) (uopM E) y vs (s.image f) := by
  induction zs with
  | nil =>
    intro s f tr ok
    change s={t} at tr
    subst s
    exact ⟨f t,[],ok t (by simp),rfl,by simp [liveTrace]⟩
  | cons z zs ih =>
    intro s f tr ok
    obtain ⟨s',⟨a,r,h,fresh,eq,rfl⟩,tr⟩:=tr
    have hr : r ⊆ s := by rw [eq]; exact Finset.subset_union_right
    obtain ⟨w,hw,hs⟩:=ext_gate sub h f (fun x hx=>ok x (eq ▸ Finset.mem_union_left _ hx))
    have hn:w∉s.image f:=by
      rintro hh
      obtain ⟨x,hx,he⟩:=Finset.mem_image.mp hh
      have ee:=ok x hx
      rw [he,hw] at ee
      exact fresh (ee.symm ▸ hx)
    let g:=fun x=>if x=z then w else f x
    have gz:g z=w:=by simp [g]
    have gr:∀x∈r,g x=f x:=by
      intro x hx
      have hne:x≠z:=fun hh=>fresh (hh ▸ hr hx)
      simp [g,hne]
    have hg:∀x∈insert z r,g x &&& M=x:=by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|he
      · rw [gz,hw]
      · rw [gr _ he,ok _ (hr he)]
    obtain ⟨y,vs,hy,hl,hv⟩:=ih _ g tr hg
    have ee:r.image g=r.image f:=Finset.image_congr gr
    rw [Finset.image_insert,gz,ee] at hv
    exact ⟨y,w::vs,hy,by simp [hl],_,⟨a.image f,r.image f,hs,hn,by rw [eq,Finset.image_union],rfl⟩,hv⟩
def Ext (d:Nat):Nat:=2^(36+d)-1
def Y (j:Nat):Nat:=15323271515+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& CELL_FULL=TARGET_FULL) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [hCELL_def,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=15323271515 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=15323271515+68719476736*j
  have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
  have hb:=Nat.mod_lt y (show 0<68719476736*2^d by positivity)
  refine ⟨y%(68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
section
variable {Q:Nat}
def SubRefuteFromV (Q:Nat) (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ build (bopM M) (uopM M) (Q &&& M) k (avMA M A)
def RootFreeV (Q:Nat) (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (Q &&& M) 0 zs S
theorem subRefuteFrom_of_rootFreeV {M K : ℕ} {A : List ℕ} (h : RootFreeV Q M A K []) :
    SubRefuteFromV Q M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def checkNodeAV (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_rootFreeV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeAV Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFromV Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFreeV Q M A K req := by
  unfold checkNodeAV at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = Q &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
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
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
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
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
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
    rw [hguard]
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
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
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem filter_reqIn_nilV (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => reqIn M [] l && p l) = L.filter p := by
  have h : (fun l => reqIn M [] l && p l) = p := by
    funext l; simp [reqIn]
  rw [h]
theorem prove_submatAV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : checkNodeAV Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFromV Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFromV Q M A K := by
  refine subRefuteFrom_of_rootFreeV (prove_rootFreeV (req := []) hchk hL ?_)
  rw [filter_reqIn_nilV]; exact hRoots
def checkNodeSV (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqSV (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    checkNodeAV Q M target ngoal m60 guard binit K lanes inpw A =
      (checkNodeSV Q M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem checkNodeA_mkV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : checkNodeSV Q M target ngoal m60 guard binit K lanes = true) :
    checkNodeAV Q M target ngoal m60 guard binit K lanes (mkInpwA M target lanes A) A = true := by
  rw [checkNodeA_eqSV, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((mkInpwA M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [mkInpwA_tt]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (dedupNat_mem _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem prove_submatASV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeSV Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFromV Q p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFromV Q M A K :=
  prove_submatAV (checkNodeA_mkV hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125443__k15_aux
namespace PEqualNP.Outside.V_meta_125443__k15_aux
abbrev V (M T : Nat) (A:List Nat) (k:Nat) :=
 ¬build (bopM M) (uopM M) T k (avMA M A)
def vt (code M M' T T':Nat) (A A':List Nat):Bool :=
 let f:=permGateWord (unpackSw code)
 f M == M' && f T == T' && decide ((avMA M A).image f = avMA M' A')
lemma vtr (code:Nat) {M M' T T' k:Nat} {A A':List Nat} (h:vt code M M' T T' A A'=true)
   (l:V M' T' A' k):V M T A k:=by
 simp only [vt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
 intro hb
 have t:=permGateWord_build (unpackSw code) M T k (avMA M A) hb
 rw [h.1.1,h.1.2,h.2] at t
 exact l t
def Cut (d j:Nat) (U:List Nat):Prop :=
 ∀ y zs,y &&& Ext d=Y j → zs.length≤14 →
 ¬liveTrace (bopM (Ext d)) (uopM (Ext d)) y zs U.toFinset
def vkill (d j m k:Nat) (U:List Nat):Bool:=
 (m &&& Ext d == m) && (Y j &&& m != 0) && (Y j &&& m != m) &&
 decide (14≤k+(U.toFinset.filter (fun w=>isFlatOn m w=true)).card)
lemma vcut {d j m k:Nat} {U:List Nat} (h:vkill d j m k U=true) (l:V m (Y j &&& m) U k):Cut d j U:=by
 simp only [vkill,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
 obtain ⟨⟨⟨sub,h0⟩,h1⟩,len⟩:=h
 intro y zs hy hl tr
 have eq:y &&& m=Y j &&& m:=by rw [←hy,Nat.and_assoc,Nat.and_comm (Ext d),sub]
 have hinv : ∀ w ∈ U.toFinset, inAvailM m (avMA m U) (w &&& m) := by
   intro w hw
   by_cases e:w &&& m=0
   · exact Or.inl e
   by_cases e':w &&& m=m
   · exact Or.inr (Or.inl e')
   exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
     ⟨w,List.mem_toFinset.mp hw,rfl⟩),e,e'⟩))
 obtain ⟨n,hn,hb⟩:=liveTrace_proj_submat sub (by rw [eq];exact h0) (by rw [eq];exact h1) zs _ _ tr hinv
 rw [eq] at hb
 exact l (build_mono hb (by omega))
lemma extension (a d:Nat) (U:List Nat) (f:Nat → Nat)
    (sub:CELL_FULL &&& Ext d=CELL_FULL)
    (ok:(inpA a).all (fun w=> f (w &&& CELL_FULL) &&& CELL_FULL == w &&& CELL_FULL)=true)
    (eq: (avMA CELL_FULL (inpA a)).image f=U.toFinset)
    (all:∀j∈List.range (2^d),Cut d j U):root a:=by
 intro zs S hl hS req tr
 have es : S = avMA CELL_FULL (inpA a) := by
   apply Finset.Subset.antisymm hS
   intro x hx
   simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx
   obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hx
   exact req w hw
 have hok:∀x∈S,f x &&& CELL_FULL=x:=by
   intro x hx
   have hu:=hS hx
   simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hu
   obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hu
   exact beq_iff_eq.mp (List.all_eq_true.mp ok w hw)
 obtain ⟨y,vs,hy,hv,ht⟩:=ext_trace sub zs S f (livePor_to_trace tr) hok
 have et:TARGET_FULL &&& CELL_FULL=TARGET_FULL:=by decide +kernel
 rw [et] at hy
 obtain ⟨j,hj,e⟩:=ext_range d y hy
 rw [es,eq] at ht
 exact all j (List.mem_range.mpr hj) y vs e (by omega) ht
end PEqualNP.Outside.V_meta_125443__k15_aux
namespace PEqualNP.Outside.V_meta_125443__k15_aux
abbrev Entry:=Nat × Nat × List Nat
def validB (M T:Nat) (b:Entry):Prop:=
 b.1 &&& M=b.1 ∧ T &&& b.1≠0 ∧ T &&& b.1≠b.1 ∧ SubRefuteFromV T b.1 b.2.2 b.2.1
def verifyB (M T:Nat) (b:Entry):Bool:=
 let m:=b.1
 let t:=T &&& m
 let k:=b.2.1
 let q:=2^(mkPairs m t (List.range NM)).length-1
 (m &&& M == m) && (t != 0) && (t != m) && checkNodeSV T m t (m ^^^ t) q 0 0 k [] &&
 (((mkInpwA m t [] b.2.2).sublists.filter (okRoot q 0 0 k)).map
   (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))).all (fun (s:St)=> !noptF m t (m ^^^ t) q 0 k s.ls s.pz s.ws)
lemma verifiedB {M T} {b:Entry} (h:verifyB M T b=true):validB M T b:=by
 simp only [verifyB,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
 obtain ⟨⟨⟨⟨hs,h0⟩,h1⟩,hk⟩,hv⟩:=h
 exact ⟨hs,h0,h1,prove_submatASV hk ball_nil hv⟩
def evB (b:Entry) (k:Nat) (ws:List W):Bool:=
 let words:=ws.map W.tt
 (Nat.ble k (b.2.1+(words.filter (isFlatOn b.1)).length)) &&
 words.all (fun x=>isFlatOn b.1 x || b.2.2.contains (x &&& b.1))
def Safe (M T:Nat) (f:Nat → List W → Bool):Prop:=
 ∀ k ws zs,(ws.map W.tt).Nodup → liveTrace (bopM M) (uopM M) T zs (ws.map W.tt).toFinset →
 zs.length≤k → f k ws=false
lemma safeB {M T} {b:Entry} (h:validB M T b):Safe M T (evB b):=by
 intro k ws zs nd tr hl
 cases he:evB b k ws with
 | false=>rfl
 | true=>
  exfalso
  simp only [evB,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at he
  obtain ⟨hs,h0,h1,hb⟩:=h
  let xs:=ws.map W.tt
  have inv:∀x∈xs.toFinset,inAvailM b.1 (avMA b.1 b.2.2) (x &&& b.1):=by
   intro x hx
   by_cases e:x &&& b.1=0
   · exact Or.inl e
   by_cases g:x &&& b.1=b.1
   · exact Or.inr (Or.inl g)
   rcases he.2 x (List.mem_toFinset.mp hx) with a|a
   · rcases (isFlatOn_iff _ _).mp a with a|a <;> contradiction
   · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
       (List.mem_map.mpr ⟨_,a,by rw [Nat.and_assoc,Nat.and_self]⟩),e,g⟩))
  have eq: (xs.filter (isFlatOn b.1)).toFinset=xs.toFinset.filter (fun w=>isFlatOn b.1 w=true):=by
    ext y;simp
  have cnt:= List.toFinset_card_of_nodup (nd.filter (isFlatOn b.1))
  change (xs.filter (isFlatOn b.1)).toFinset.card=_ at cnt
  rw [eq] at cnt
  obtain ⟨n,hn,hv⟩:=liveTrace_proj_submat hs h0 h1 zs xs.toFinset _ tr inv
  rw [cnt] at hn
  exact hb (build_mono hv (by omega))
inductive TreeB where
| leaf : Entry → TreeB
| branch : Nat → TreeB → TreeB → TreeB
def treeOK (M T:Nat):TreeB → Bool
| .leaf b => verifyB M T b
| .branch _ l r => treeOK M T l && treeOK M T r
def pickB (x:Nat):TreeB → Entry
| .leaf b => b
| .branch n l r => if x < Nat.shiftLeft 1 n then pickB x l else pickB x r
lemma goodPick {M T} (t:TreeB) (x:Nat) (h:treeOK M T t=true):validB M T (pickB x t):=by
 induction t with
 | leaf b=>exact verifiedB h
 | branch a l r il ir =>
  simp only [treeOK,Bool.and_eq_true] at h
  simp only [pickB];split
  · exact il h.1
  · exact ir h.2
def selectB (t:TreeB) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=> if x=0 then false else evB (pickB x t) k ws
lemma safePick {M T} {t:TreeB} (key:Nat → List W → Nat) (h:treeOK M T t=true):
 Safe M T (selectB t key):=by
 intro k ws zs nd tr hl
 unfold selectB
 rw [st_eq]
 split
 · rfl
 · exact safeB (goodPick t _ h) k ws zs nd tr hl
def packedB (rep mask p q r s lb:Nat) (k:Nat) (ws:List W):Nat:=
 stT (Nat.shiftLeft rep 39) fun hi=>
 stT (Nat.shiftLeft rep 10) fun gate=>
 Nat.land gate (List.rec (motive:=fun _=>Nat)
   (Nat.add lb (Nat.mul rep (Nat.sub 1024 k)))
   (fun w _ prev =>
    stT (Nat.land mask (Nat.mul w.tt rep)) fun v=>
    stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
    stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun allowed=>
    Nat.sub (Nat.add prev (Nat.shiftRight (Nat.land hi flat) 39))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor flat allowed))) 34)) ws)
def listB : TreeB → List Entry
 | .leaf x => [x]
 | .branch _ a b => listB a ++ listB b
def packB (f: Entry → Nat) (l:List Entry):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 40)) l
def marker (t:TreeB):Nat → List W → Nat:=
 let a:=listB t
 let col:=fun (i:Nat)=>packB (fun b=>b.2.2.getD i 0) a
 stT (packB (fun _=>1) a) fun rep=>
 stT (packB Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>
 stT (packB (fun b=>b.2.1) a) fun k=>packedB rep m p q r s k
def vetoF (f:Nat → List W → Bool) (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ ls pz ws => Bool.rec (motive:=fun _=>Bool) (stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws) false (f (k2+3) ws))
            k1)
        k)
theorem vetoF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {f:Nat → List W → Bool} (safe:Safe M target f) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes k pz ws →
      livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vetoF f M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [vetoF, isGoalW_eq, hx]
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
        change Bool.rec (motive:=fun _=>Bool) (stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (vetoF f M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws) false (f (k+3) ws) = true
        rw [safe _ _ _ hnd (livePor_to_trace hpor) hle]
        dsimp only
        have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (vetoF f M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
section
variable {Q:Nat}
theorem prove_rootFreeVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : checkNodeAV Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFromV Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vetoF f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFreeV Q M A K req := by
  unfold checkNodeAV at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = Q &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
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
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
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
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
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
    rw [hguard]
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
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
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := vetoF_complete (avM_fn := fun M' => avMA M' A) safe ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vetoF f M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submatAVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : checkNodeAV Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFromV Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vetoF f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFromV Q M A K := by
  refine subRefuteFrom_of_rootFreeV (prove_rootFreeVX (req := []) safe hchk hL ?_)
  rw [filter_reqIn_nilV]; exact hRoots
theorem prove_submatASVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : checkNodeSV Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFromV Q p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vetoF f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFromV Q M A K :=
  prove_submatAVX safe (checkNodeA_mkV hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125443__k15_aux
namespace PEqualNP.Outside.V_meta_125443__k15_aux
abbrev CellC:= Nat × Nat × Nat
def chkC (d:Nat) (U:List Nat) (b:CellC):Bool:=
 (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
 decide (14≤b.2.2+(U.toFinset.filter (fun w=>isFlatOn b.1 w=true)).card)
abbrev qa0:List Nat:=[31,992,31744,1015808,33825,67650,135300,270600]
abbrev qa1:List Nat:=[15,240,3840,273,546,1092]
abbrev qa2:List Nat:=[15,240,3840,61440,8738,17476,34952]
abbrev qa3:List Nat:=[15,240,3840,546,1092,2184]
abbrev qa4:List Nat:=[15,240,3840,61440,4369,8738,17476]
abbrev qa5:List Nat:=[287580416,536953362,206178304,1086497,41943244,4292868,50855970,8527889,1313408,335564864]
abbrev qa6:List Nat:=[15,240,61440,4369,8738,17476]
abbrev qa7:List Nat:=[7,56,448,73,146]
abbrev qa8:List Nat:=[7,56,3584,585,2340]
abbrev qa9:List Nat:=[15,240,61440,4369,8738,34952]
abbrev qa10:List Nat:=[15,240,3840,983040,69905,139810,279620]
abbrev qa11:List Nat:=[15,240,61440,4369,17476,34952]
abbrev qa12:List Nat:=[7,56,448,146,292]
abbrev qa13:List Nat:=[15,240,3840,983040,69905,139810,559240]
abbrev qa14:List Nat:=[15,240,3840,4369,17476,34952]
abbrev qa15:List Nat:=[31,31744,1015808,33825,135300,270600,541200]
abbrev qa16:List Nat:=[31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416]
abbrev qa17:List Nat:=[56,448,73,146]
abbrev qa18:List Nat:=[63,4032,258048,16515072,266305,532610,1065220,4260880,8521760]
abbrev qa19:List Nat:=[31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208]
abbrev qa20:List Nat:=[7,56,448,28672,4681,18724]
abbrev qa21:List Nat:=[15,240,3840,983040,69905,279620,559240]
abbrev qa22:List Nat:=[240,3840,61440,8738,17476,34952]
abbrev qa23:List Nat:=[7,448,3584,1170,2340]
abbrev qa24:List Nat:=[7,448,3584,585,1170]
abbrev qa25:List Nat:=[7,56,448,585,1170]
abbrev qa26:List Nat:=[56,448,3584,1170,2340]
abbrev qa27:List Nat:=[31,992,1015808,33825,67650,135300,270600]
abbrev qa28:List Nat:=[7,448,3584,585,2340]
abbrev qa29:List Nat:=[63,4032,16515072,266305,532610,1065220,4260880,8521760]
abbrev qa30:List Nat:=[7,56,73,146]
abbrev qa31:List Nat:=[3,48,21]
abbrev qa32:List Nat:=[240,3840,61440,4369,17476,34952]
abbrev qa33:List Nat:=[7,448,73,146]
abbrev qa34:List Nat:=[31,992,31744,1015808,1082401,4329604,8659208,17318416]
abbrev qa35:List Nat:=[31,31744,1015808,33825,67650,135300,270600]
abbrev qa36:List Nat:=[15,240,3840,61440,69905,139810,279620]
abbrev qa37:List Nat:=[31,992,1015808,33825,135300,270600,541200]
abbrev qa38:List Nat:=[31,31744,1015808,32505856,1082401,2164802,8659208,17318416]
abbrev qa39:List Nat:=[15,3840,61440,4369,17476,34952]
abbrev qa40:List Nat:=[15,240,61440,983040,69905,139810,279620]
abbrev qa41:List Nat:=[31,31744,1057,4228,8456,16912]
abbrev qa42:List Nat:=[31,992,31744,32505856,2164802,4329604,8659208,17318416]
abbrev qa43:List Nat:=[240,3840,61440,983040,69905,139810,279620]
abbrev qa44:List Nat:=[4032,258048,16515072,532610,1065220,2130440,4260880,8521760]
abbrev qa45:List Nat:=[15,3840,61440,983040,69905,139810,559240]
abbrev qa46:List Nat:=[31,31744,1015808,32505856,1082401,4329604,8659208,17318416]
abbrev qa47:List Nat:=[31,992,31744,1015808,33825,67650,135300,541200]
abbrev qa48:List Nat:=[31,992,31744,1015808,33825,67650,270600,541200]
abbrev qa49:List Nat:=[7,448,73,292]
abbrev qa50:List Nat:=[56,448,73,292]
abbrev qa51:List Nat:=[31,992,1015808,67650,135300,270600,541200]
abbrev qa52:List Nat:=[31,31744,1015808,67650,135300,270600,541200]
abbrev qa53:List Nat:=[240,3840,61440,983040,69905,139810,559240]
abbrev qa54:List Nat:=[15,240,3840,8738,17476,34952]
abbrev qa55:List Nat:=[7,56,448,3584,1170,2340]
abbrev qa56:List Nat:=[31,992,31744,1057,2114,4228,16912]
abbrev qa57:List Nat:=[7,56,448,73,146,292]
abbrev qa58:List Nat:=[7,56,448,3584,585,1170,2340]
abbrev qa59:List Nat:=[7,56,448,28672,4681,9362]
abbrev qa60:List Nat:=[15,240,273,1092,2184]
abbrev qa61:List Nat:=[56,448,3584,585,2340]
abbrev qa62:List Nat:=[15,240,61440,8738,17476,34952]
abbrev qa63:List Nat:=[15,3840,273,546,1092,2184]
abbrev qa64:List Nat:=[15,240,546,1092,2184]
abbrev qa65:List Nat:=[56,448,3584,585,1170]
abbrev qa66:List Nat:=[7,56,448,73,292]
abbrev qa67:List Nat:=[31,992,31744,1057,2114,8456,16912]
abbrev qa68:List Nat:=[7,56,448,585,2340]
abbrev qa69:List Nat:=[15,3840,61440,4369,8738,17476]
abbrev qa70:List Nat:=[240,3840,546,1092,2184]
abbrev qa71:List Nat:=[15,240,273,546,1092]
abbrev qa72:List Nat:=[15,240,3840,273,546,2184]
abbrev qa73:List Nat:=[7,56,448,3584,9362,18724]
abbrev qa74:List Nat:=[240,3840,273,1092,2184]
abbrev qa75:List Nat:=[15,3840,273,546,2184]
abbrev qa76:List Nat:=[15,3840,61440,983040,69905,279620,559240]
abbrev qa77:List Nat:=[7,56,448,3584,585,1170]
abbrev qn0:Nat:=1048575
abbrev qn1:Nat:=34359738367
abbrev qn2:Nat:=34905131040
abbrev qn3:Nat:=1073741823
abbrev qn4:Nat:=331717008
abbrev qn5:Nat:=545392672
abbrev qn6:Nat:=2233928386592
abbrev qn7:Nat:=1056964608
abbrev qn8:Nat:=67645734912
abbrev qn9:Nat:=1090785345
abbrev qn10:Nat:=2181570690
abbrev qn11:Nat:=4363141380
abbrev qn12:Nat:=8726282760
abbrev qn13:Nat:=17452565520
abbrev qn14:Nat:=68719476799
abbrev qn15:Nat:=137438957504
abbrev qn16:Nat:=274878164992
abbrev qn17:Nat:=549772328960
abbrev qn18:Nat:=1100568592384
abbrev qn19:Nat:=2266668990464
abbrev qn20:Nat:=68719476735
abbrev qn21:Nat:=4294967295
abbrev qn22:Nat:=1152921504606846975
abbrev qn23:Nat:=9223372036854775807
abbrev qn24:Nat:=69810262081
abbrev qn25:Nat:=139620524162
abbrev qn26:Nat:=279241048324
abbrev qn27:Nat:=558482096648
abbrev qn28:Nat:=1116964193296
abbrev qn29:Nat:=633825300114114700748351602687
abbrev qn30:Nat:=1267650600228229401496703205375
abbrev qn31:Nat:=1101659242496
abbrev qn32:Nat:=3630119993344
abbrev qn33:Nat:=1924615227136
abbrev qn34:Nat:=1924413817088
abbrev qn35:Nat:=79228162514264337593543950335
abbrev qn36:Nat:=36028797018963967
abbrev qn37:Nat:=3627938947072
abbrev qn38:Nat:=18446744073709551615
abbrev qn39:Nat:=3369993333393829974333376885877453834204643052817571560137951281151
abbrev qn40:Nat:=10549428537975522800823865557780512
abbrev qn41:Nat:=91343852333181432387730302044767688728495783935
abbrev qn42:Nat:=11208688593436703586132185975249253
abbrev qn43:Nat:=22300745198530623141535718272648361505980415
def cvC (d:Nat) (U:List Nat) (L:List CellC):Bool :=
 L.all (chkC d U) && (List.range (2^d)).all (fun j=>L.any (fun b=>Y j &&& b.1 == b.2.1))
lemma coverC {d:Nat} {U:List Nat} {L:List CellC}
 (h:cvC d U L=true) (hs:∀b∈L,V b.1 b.2.1 U b.2.2):
 ∀j∈List.range (2^d),Cut d j U:=by
 simp only [cvC,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at h
 intro j hj
 obtain ⟨b,hb,eq⟩:=h.2 j hj
 have ok:=h.1 b hb
 apply vcut (m:=b.1) (k:=b.2.2)
 · unfold vkill;rw [eq];exact ok
 · rw [eq];exact hs b hb
lemma subroot {a z:Nat} (hh:(inpA a).all (fun x=>(inpA z).contains x)=true)
 (hb:bank CELL_FULL z 14):root a:=rootFree_of_subRefuteFrom _ (subRefuteFrom_mono hh hb)
lemma vlow {m t k n:Nat} {A:List Nat} (h:V m t A n) (le:k≤n):V m t A k:=
 fun x=>h (build_mono x le)
lemma trC (i:Nat) {M T M' T' k} {A A'} (h:V M' T' A' k) (e:vt i M M' T T' A A'=true):
 V M T A k:=vtr i e h
def allowedB (x:Nat):List Nat → Bool :=
 List.rec (motive:=fun _=>Bool) false (fun y _ tail=> Bool.rec (motive:=fun _=>Bool) tail true (Nat.beq x y))
lemma allowedBeq (x:Nat) (ys:List Nat):allowedB x ys=ys.contains x:=by
 induction ys with
 | nil=>rfl
 | cons y t ih=>
   change Bool.rec (motive:=fun _=>Bool) (allowedB x t) true (Nat.beq x y)=_
   by_cases e:x=y
   · subst y; simp
   · have h:Nat.beq x y=false:=by cases hx:Nat.beq x y <;> simp_all [Nat.beq_eq]
     rw [h];simp [ih,e]
def scn (m:Nat) (pool:List Nat) (ws:List W):Nat → Bool :=
 List.rec (motive:=fun _=>Nat → Bool) (fun k=>Nat.beq k 0)
   (fun w _ ih k=> st (Nat.land w.tt m) fun x=>
      Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (ih k) (allowedB x pool))
        (ih (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m))) ws
lemma scn_ok (m:Nat) (pool:List Nat) (ws:List W):∀k,scn m pool ws k=true →
 k≤((ws.map W.tt).filter (isFlatOn m)).length ∧
 (ws.map W.tt).all (fun x=>isFlatOn m x || pool.contains (x &&& m))=true:=by
 induction ws with
 | nil=>intro k h;change Nat.beq k 0=true at h;simp [Nat.eq_of_beq_eq_true h]
 | cons w t ih=>
   intro k h
   change st (Nat.land w.tt m) (fun x=>Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (scn m pool t k) (allowedB x pool))
        (scn m pool t (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m)))=true at h
   rw [st_eq,land_eq] at h
   have hh:orB (Nat.beq (w.tt &&& m) 0) (Nat.beq (w.tt &&& m) m)=isFlatOn m w.tt:=by
     apply Bool.eq_iff_iff.mpr
     simp [orB_eq,isFlatOn]
   rw [hh,allowedBeq] at h
   cases hf:isFlatOn m w.tt with
   | true=>
     rw [hf] at h
     obtain ⟨hl,ok⟩:=ih _ h
     simp only [List.map_cons,List.filter_cons,hf,↓reduceIte,List.length_cons,List.all_cons,Bool.true_or,Bool.true_and,ok,and_true]
     change k - 1 ≤ _ at hl
     omega
   | false=>
     cases hg:pool.contains (w.tt &&& m) <;> rw [hf,hg] at h
     · contradiction
     · obtain ⟨hl,ok⟩:=ih _ h
       simp only [List.map_cons,List.filter_cons,hf,Bool.false_eq_true,↓reduceIte,List.all_cons,hg,Bool.false_or,Bool.true_and,ok,and_true]
       exact hl
def speedB (t:TreeB) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=>Bool.rec (motive:=fun _=>Bool)
   (let b:=pickB x t;scn b.1 b.2.2 ws (Nat.sub k b.2.1)) false (Nat.beq x 0)
lemma speedPick {M T} {t:TreeB} (key:Nat → List W → Nat) (h:treeOK M T t=true):
 Safe M T (speedB t key):=by
 intro k ws zs nd tr hl
 unfold speedB
 rw [st_eq]
 cases Nat.beq (key k ws) 0
 · let b:=pickB (key k ws) t
   change scn b.1 b.2.2 ws (k-b.2.1)=false
   cases hh:scn b.1 b.2.2 ws (k-b.2.1)
   · rfl
   · have hv:=scn_ok _ _ _ _ hh
     have he:evB b k ws=true:=by
       simp only [evB,Bool.and_eq_true,Nat.ble_eq]
       exact ⟨by omega,hv.2⟩
     have hg:=safeB (goodPick t (key k ws) h) k ws zs nd tr hl
     rw [he] at hg;contradiction
 · rfl
def gword (rep mask p q r s t hi w:Nat):Nat:=
 stT (Nat.land mask (Nat.mul w rep)) fun v=>
 stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
 stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun a=>
 Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 39))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat a)))) 34)
def sumgrade (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def packed5 (rep mask p q r s t lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (sumgrade (gword rep mask p q r s t (Nat.shiftLeft rep 39)) ws))
def marker5 (t:TreeB):Nat → List W → Nat:=
 let a:=listB t
 let col:=fun (i:Nat)=>packB (fun b=>b.2.2.getD i 0) a
 stT (packB (fun _=>1) a) fun rep=>
 stT (packB Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (packB (fun b=>b.2.1) a) fun k=>packed5 rep m p q r s t k
abbrev us2047:List Nat:=[63,4032,258048,16515072, qn7, qn8, qn24, qn25, qn26, qn27, qn28]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z0 : V 15 6 [12,5] 3 := prove_submatASV (Q:=6) (M:=15) (A:=[12,5]) (K:=3) (target:=6) (ngoal:=9) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z1 : V 45 12 qa17 3 := trC 0x82144143 z0 (by decide +kernel)
lemma z2 : V 325 68 qa17 3 := trC 0x82204183 z0 (by decide +kernel)
lemma z3 : V 390 132 qa17 3 := trC 0x820812041c3 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z4 : V 511 204 qa17 7 := prove_submatASV (Q:=204) (M:=511) (A:=qa17) (K:=7) (target:=204) (ngoal:=307) (m60:=qn0) (guard:=133152) (binit:=145635) (lanes:=[(45,4),(325,4),(390,4)]) (by decide +kernel) (bc z1 (bc z2 (bc z3 ball_nil))) (by decide +kernel)
lemma z5 : V 3368076446784 2199308468288 us2047 7 := trC 0xa43a029012c6285184749708607 z4 (by decide +kernel)
lemma z6 : V 3070901619456 2211908157696 us2047 7 := trC 0xa439c29812c62452048c9848807 z4 (by decide +kernel)
lemma z7 : V 2652142307712 2205465706752 us2047 7 := trC 0xa439429812c61c52048c97c8807 z4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z8 : V 15 6 [3,5] 3 := prove_submatASV (Q:=6) (M:=15) (A:=[3,5]) (K:=3) (target:=6) (ngoal:=9) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z9 : V 360 96 qa30 3 := trC 0x204183142201 z8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z10 : V 511 98 qa30 7 := prove_submatASV (Q:=98) (M:=511) (A:=qa30) (K:=7) (target:=98) (ngoal:=413) (m60:=262143) (guard:=32) (binit:=35) (lanes:=[(360,4)]) (by decide +kernel) (bc z9 ball_nil) (by decide +kernel)
lemma z11 : V 2611340274048 137439084800 us2047 7 := trC 0xa499889474463853442c3a42981 z10 (by decide +kernel)
lemma z12 : V 3574285418496 275146473472 us2047 7 := trC 0xa49a08987446405384743702681 z10 (by decide +kernel)
lemma z13 : V 3489661132800 qn31 us2047 7 := trC 0xa49948a074463454048c37c2881 z10 (by decide +kernel)
lemma z14 : V 3848305377336 2199027449880 us2047 7 := trC 0xa439c2a015c65455845c9588547 z4 (by decide +kernel)
lemma z15 : V 2405768888355 2199040032771 us2047 7 := trC 0xa43942901746645604749948907 z4 (by decide +kernel)
lemma z16 : V 3573426425088 2199028498688 us2047 7 := trC 0xa43a029812c62852045c9588507 z4 (by decide +kernel)
lemma z17 : V 2543251095552 2199041343488 us2047 7 := trC 0xa439829017466856045c9508487 z4 (by decide +kernel)
lemma z18 : V 3489660928050 2201170739218 us2047 7 := trC 0xa43a029418c68857c48c9888a07 z4 (by decide +kernel)
lemma z19 : V 2818186412073 2199040032777 us2047 7 := trC 0xa439c29017466c5604749608907 z4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z20 : V 63 6 qa31 4 := prove_submatASV (Q:=6) (M:=63) (A:=qa31) (K:=4) (target:=6) (ngoal:=57) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z21 : V 365 12 qa24 4 := trC 0x144206082203185 z20 (by decide +kernel)
lemma z22 : V 54 20 qa24 3 := trC 0x144103102101 z8 (by decide +kernel)
lemma z23 : V 45 12 qa33 3 := trC 0x144143142 z8 (by decide +kernel)
lemma z24 : V 54 20 qa33 3 := trC 0x144103102101 z8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z25 : V 511 156 qa33 6 := prove_submatASV (Q:=156) (M:=511) (A:=qa33) (K:=6) (target:=156) (ngoal:=355) (m60:=qn0) (guard:=2080) (binit:=2210) (lanes:=[(45,4),(54,4)]) (by decide +kernel) (bc z23 (bc z24 ball_nil)) (by decide +kernel)
lemma z26 : V 511 156 qa24 6 := trC 0x0 z25 (by decide +kernel)
lemma z27 : V 3647 540 qa24 6 := trC 0x1040412c9287248 z25 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z28 : V 4095 668 qa24 8 := prove_submatASV (Q:=668) (M:=4095) (A:=qa24) (K:=8) (target:=668) (ngoal:=3427) (m60:=qn1) (guard:=8521760) (binit:=8788259) (lanes:=[(365,5),(54,4),(511,7),(3647,7)]) (by decide +kernel) (bc z21 (bc z22 (bc z26 (bc z27 ball_nil)))) (by decide +kernel)
lemma z29 : V qn32 1378953068544 us2047 8 := trC 0xa467498cc44398468780a381a0570888b402 z28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z30 : V 63 30 qa31 4 := prove_submatASV (Q:=30) (M:=63) (A:=qa31) (K:=4) (target:=30) (ngoal:=33) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z31 : V 2605 556 qa24 4 := trC 0x1442c60822c3245 z30 (by decide +kernel)
lemma z32 : V 438 180 qa24 4 := trC 0x1442060821031c51c1 z30 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z33 : V 4095 700 qa24 8 := prove_submatASV (Q:=700) (M:=4095) (A:=qa24) (K:=8) (target:=700) (ngoal:=3395) (m60:=qn20) (guard:=2080) (binit:=2275) (lanes:=[(2605,5),(438,5)]) (by decide +kernel) (bc z31 (bc z32 ball_nil)) (by decide +kernel)
lemma z34 : V qn32 3577976324096 us2047 8 := trC 0xa467498cc44398468780a381a0570888b402 z33 (by decide +kernel)
lemma z35 : V 3490499993600 3438389886976 us2047 8 := trC 0xa467498cc4439446477ca341a0570888b402 z33 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z36 : V 4095 161 qa25 6 := prove_submatASV (Q:=161) (M:=4095) (A:=qa25) (K:=6) (target:=161) (ngoal:=3934) (m60:=134217727) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z37 : V 48059 641 qa10 6 := trC 0x3cc3c90c31c630a3c710434b308305 z36 (by decide +kernel)
lemma z38 : V 908752 66688 qa10 6 := trC 0x3cc3c94c31c630a3c740110438b3884823c5 z36 (by decide +kernel)
lemma z39 : V 975086 131204 qa10 6 := trC 0x3cc0c94c31c634a0474411c438b4c8482485 z36 (by decide +kernel)
lemma z40 : V 32760 4256 qa59 6 := trC 0x383301342 z36 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z41 : V 15 9 [3,12,5] 3 := prove_submatASV (Q:=9) (M:=15) (A:=[3,12,5]) (K:=3) (target:=9) (ngoal:=6) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z42 : V 45 33 qa7 3 := trC 0x82144143 z41 (by decide +kernel)
lemma z43 : V 54 34 qa7 3 := trC 0x82144081103 z41 (by decide +kernel)
lemma z44 : V 432 160 qa7 3 := trC 0x2021441c1103 z41 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z45 : V 511 163 qa7 6 := prove_submatASV (Q:=163) (M:=511) (A:=qa7) (K:=6) (target:=163) (ngoal:=348) (m60:=qn0) (guard:=133152) (binit:=141474) (lanes:=[(45,4),(54,4),(432,4)]) (by decide +kernel) (bc z42 (bc z43 (bc z44 ball_nil))) (by decide +kernel)
lemma z46 : V 511 163 qa59 6 := trC 0x0 z45 (by decide +kernel)
lemma z47 : V 28735 4131 qa59 6 := trC 0x389347041104308 z45 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z48 : V 32767 4259 qa59 8 := prove_submatASV (Q:=4259) (M:=32767) (A:=qa59) (K:=8) (target:=4259) (ngoal:=28508) (m60:=1125899906842623) (guard:=133152) (binit:=137313) (lanes:=[(32760,7),(511,7),(28735,7)]) (by decide +kernel) (bc z40 (bc z46 (bc z47 ball_nil))) (by decide +kernel)
lemma z49 : V 908765 66693 qa10 8 := trC 0x3cc3c94cf0c31c630a3c740d1044cb4c848e1023c5 z48 (by decide +kernel)
lemma z50 : V 978670 132740 qa10 8 := trC 0x3cc0c94cf3c31c634a04744d3411c44cb3c848e4c24c5 z48 (by decide +kernel)
lemma z51 : V 768955 197249 qa10 8 := trC 0x3cc3c90cf4c31c630a3c700d40110434b40804e442405 z48 (by decide +kernel)
lemma z52 : V 2313 264 qa1 3 := trC 0x2c2201203 z41 (by decide +kernel)
lemma z53 : V 170 40 qa1 3 := trC 0x1c21411c3 z41 (by decide +kernel)
lemma z54 : V 204 72 qa1 3 := trC 0x1c2181 z41 (by decide +kernel)
lemma z55 : V 3003 808 qa1 6 := trC 0x1c92c30c61071c11c4242245 z45 (by decide +kernel)
lemma z56 : V 3822 616 qa1 6 := trC 0x2c91c30c62872811c4248242245 z45 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z57 : V 4095 872 qa1 8 := prove_submatASV (Q:=872) (M:=4095) (A:=qa1) (K:=8) (target:=872) (ngoal:=3223) (m60:=qn1) (guard:=qn5) (binit:=562448676) (lanes:=[(2313,4),(170,4),(204,4),(3003,7),(3822,7)]) (by decide +kernel) (bc z52 (bc z53 (bc z54 (bc z55 (bc z56 ball_nil))))) (by decide +kernel)
lemma z58 : V 987120 198272 qa10 8 := trC 0x1c41011831422c82052872464cc40948b44a z57 (by decide +kernel)
lemma z59 : V 4095 1669 qa10 8 := trC 0x1c414110318218514724924b z57 (by decide +kernel)
lemma z60 : V 983295 196741 qa10 8 := trC 0x1c41411831024cc44948b40a z57 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z61 : V qn0 198277 qa10 10 := prove_submatASV (Q:=198277) (M:=qn0) (A:=qa10) (K:=10) (target:=198277) (ngoal:=850298) (m60:=2475880078570760549798248447) (guard:=9150170671482912) (binit:=9436113504975075) (lanes:=[(48059,7),(908752,7),(975086,7),(908765,9),(978670,9),(768955,9),(987120,9),(4095,9),(983295,9)]) (by decide +kernel) (bc z37 (bc z38 (bc z39 (bc z49 (bc z50 (bc z51 (bc z58 (bc z59 (bc z60 ball_nil))))))))) (by decide +kernel)
lemma z62 : V 3768848179254 6447824914 us2047 10 := trC 0xa505cc1448d444894d8c90417d134598e50a082812386a0f58b9838937c7 z61 (by decide +kernel)
lemma z63 : V 60 36 [3,12,21] 3 := trC 0x142101 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z64 : V 63 36 [3,12,21] 4 := prove_submatASV (Q:=36) (M:=63) (A:=[3,12,21]) (K:=4) (target:=36) (ngoal:=27) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(60,4)]) (by decide +kernel) (bc z63 ball_nil) (by decide +kernel)
lemma z65 : V 3126 2064 qa25 4 := trC 0x2c60822c4285081283 z64 (by decide +kernel)
lemma z66 : V 3462 2176 qa25 4 := trC 0x2c60822042850811c3 z64 (by decide +kernel)
lemma z67 : V 390 258 qa30 3 := trC 0x2021c1084203 z0 (by decide +kernel)
lemma z68 : V 432 272 qa30 3 := trC 0x2021c1144103 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z69 : V 511 339 qa30 6 := prove_submatASV (Q:=339) (M:=511) (A:=qa30) (K:=6) (target:=339) (ngoal:=172) (m60:=qn0) (guard:=2080) (binit:=2210) (lanes:=[(390,4),(432,4)]) (by decide +kernel) (bc z67 (bc z68 ball_nil)) (by decide +kernel)
lemma z70 : V 4088 2712 qa25 6 := trC 0x2c92882472c62852442c3282241 z69 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z71 : V 4095 2713 qa25 8 := prove_submatASV (Q:=2713) (M:=4095) (A:=qa25) (K:=8) (target:=2713) (ngoal:=1382) (m60:=qn20) (guard:=133152) (binit:=137443) (lanes:=[(3126,5),(3462,5),(4088,7)]) (by decide +kernel) (bc z65 (bc z66 (bc z70 ball_nil))) (by decide +kernel)
lemma z72 : V 3574298840320 2474174841088 us2047 8 := trC 0xa4ca437495c6a0ba0270858598a741687504 z71 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2047 : root 2047 := extension 2047 6 us2047 (fun w:Nat=>if w=qn9 then qn24 else if w=qn10 then qn25 else if w=qn11 then qn26 else if w=qn12 then qn27 else if w=qn13 then qn28 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(3368076446784,2199308468288,7),(3070901619456,2211908157696,7),(2652142307712,2205465706752,7),(2611340274048,137439084800,7),(3574285418496,275146473472,7),(3489661132800, qn31,7),(3848305377336,2199027449880,7),(2405768888355,2199040032771,7),(3573426425088,2199028498688,7),(2543251095552,2199041343488,7),(3489660928050,2201170739218,7),(2818186412073,2199040032777,7),(qn32,1378953068544,8),(qn32,3577976324096,8),(3490499993600,3438389886976,8),(3768848179254,6447824914,10),(3574298840320,2474174841088,8)]) (by decide +kernel) (bc z5 (bc z6 (bc z7 (bc z11 (bc z12 (bc z13 (bc z14 (bc z15 (bc z16 (bc z17 (bc z18 (bc z19 (bc z29 (bc z34 (bc z35 (bc z62 (bc z72 ball_nil))))))))))))))))))
abbrev us3071:List Nat:=[63,4032,258048,16515072, qn7, qn8, qn24, qn25, qn26, qn27, qn6]
lemma z73 : V 3436812902400 137707520000 us3071 7 := trC 0xa09a48947706745644403442341 z10 (by decide +kernel)
lemma z74 : V 3908420468736 1108101726208 us3071 7 := trC 0xa03a429c18868c58444094483c7 z4 (by decide +kernel)
lemma z75 : V 3490499788800 2201439174656 us3071 7 := trC 0xa09948a477066457448837c28c1 z10 (by decide +kernel)
lemma z76 : V qn32 3577976324096 us3071 8 := trC 0xa0640988c70398438780a681a454488cb742 z33 (by decide +kernel)
lemma z77 : V 1535450809728 1105954078976 us3071 7 := trC 0xa039429812861c52048897c8807 z4 (by decide +kernel)
lemma z78 : V 1512197588352 137707389184 us3071 7 := trC 0xa09988947706685644283a02981 z10 (by decide +kernel)
lemma z79 : V 3574285418496 275146473472 us3071 7 := trC 0xa09a48987706745684403442381 z10 (by decide +kernel)
lemma z80 : V 3490499993600 3438389886976 us3071 8 := trC 0xa0640988c7039443477ca641a454488cb742 z33 (by decide +kernel)
lemma z81 : V qn33 qn34 us3071 8 := trC 0xa0640928c70398438740a6819c53c840b6c2 z33 (by decide +kernel)
lemma z82 : V 1924615225344 275146375168 us3071 7 := trC 0xa099c89877066c56844033c2381 z10 (by decide +kernel)
lemma z83 : V 1924615112448 550024249600 us3071 7 := trC 0xa099889c77066856c4283a02241 z10 (by decide +kernel)
lemma z84 : V 3367254563904 1099511763008 us3071 7 := trC 0xa03a429012862c5184409448307 z4 (by decide +kernel)
lemma z85 : V 325 257 qa17 3 := trC 0x84003202181 z8 (by decide +kernel)
lemma z86 : V 54 34 qa17 3 := trC 0x84043142101 z8 (by decide +kernel)
lemma z87 : V 390 258 qa17 3 := trC 0x840432021c1 z8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z88 : V 511 299 qa17 7 := prove_submatASV (Q:=299) (M:=511) (A:=qa17) (K:=7) (target:=299) (ngoal:=212) (m60:=qn0) (guard:=133152) (binit:=145635) (lanes:=[(325,4),(54,4),(390,4)]) (by decide +kernel) (bc z85 (bc z86 (bc z87 ball_nil))) (by decide +kernel)
lemma z89 : V 1924622450688 824907399168 us3071 7 := trC 0xa039c29817096c8687586545504 z88 (by decide +kernel)
lemma z90 : V 3647 533 qa8 6 := trC 0x2890431062c7041104248 z45 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z91 : V 4095 533 qa8 6 := prove_submatASV (Q:=533) (M:=4095) (A:=qa8) (K:=6) (target:=533) (ngoal:=3562) (m60:=qn21) (guard:=32) (binit:=31) (lanes:=[(3647,7)]) (by decide +kernel) (bc z90 ball_nil) (by decide +kernel)
lemma z92 : V 61166 8266 qa9 6 := trC 0x28838b0821852c93cc0c338624734a0c1384 z91 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z93 : V 65535 12378 qa9 7 := prove_submatASV (Q:=12378) (M:=65535) (A:=qa9) (K:=7) (target:=12378) (ngoal:=53157) (m60:=qn22) (guard:=32) (binit:=32) (lanes:=[(61166,7)]) (by decide +kernel) (bc z92 ball_nil) (by decide +kernel)
lemma z94 : V 1048560 198048 qa13 7 := trC 0x38b48f1834873cc4d01c44c830940d10140534a44e142446 z93 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z95 : V 511 46 qa30 4 := prove_submatASV (Q:=46) (M:=511) (A:=qa30) (K:=4) (target:=46) (ngoal:=465) (m60:=qn0) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z96 : V 4039 326 qa25 4 := trC 0x2c92c6247244288285 z95 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z97 : V 4095 342 qa25 6 := prove_submatASV (Q:=342) (M:=4095) (A:=qa25) (K:=6) (target:=342) (ngoal:=3753) (m60:=qn1) (guard:=32) (binit:=33) (lanes:=[(4039,5)]) (by decide +kernel) (bc z96 ball_nil) (by decide +kernel)
lemma z98 : V 30583 1318 qa13 6 := trC 0x38c18628930a10428734b345308 z97 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z99 : V 4095 1582 [7,56,3584,585,1170] 7 := prove_submatASV (Q:=1582) (M:=4095) (A:=[7,56,3584,585,1170]) (K:=7) (target:=1582) (ngoal:=2513) (m60:=qn20) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z100 : V 489223 197894 qa13 7 := trC 0x38948c28630740a38434844b405 z99 (by decide +kernel)
lemma z101 : V 56797 4228 qa9 6 := trC 0x28c18938338618a1073013043c2305 z36 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z102 : V 4095 555 qa8 6 := prove_submatASV (Q:=555) (M:=4095) (A:=qa8) (K:=6) (target:=555) (ngoal:=3540) (m60:=qn1) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z103 : V 61166 8358 qa9 6 := trC 0x28838b1850822c93cc3860c324734a384381 z102 (by decide +kernel)
lemma z104 : V 30583 12326 qa9 6 := trC 0x28818b38508238c30600324730a344 z102 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z105 : V 65535 12454 qa9 8 := prove_submatASV (Q:=12454) (M:=65535) (A:=qa9) (K:=8) (target:=12454) (ngoal:=53081) (m60:=qn22) (guard:=133152) (binit:=137313) (lanes:=[(56797,7),(61166,7),(30583,7)]) (by decide +kernel) (bc z101 (bc z103 (bc z104 ball_nil))) (by decide +kernel)
lemma z106 : V 1044735 196774 qa13 8 := trC 0x38b48f30940d3cc4d034a44e z105 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z107 : V 4095 171 qa68 7 := prove_submatASV (Q:=171) (M:=4095) (A:=qa68) (K:=7) (target:=171) (ngoal:=3924) (m60:=qn1) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z108 : V 61166 1190 qa13 7 := trC 0x38b1853880823cc3863c90c334a384347381 z107 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z109 : V 4095 226 qa68 6 := prove_submatASV (Q:=226) (M:=4095) (A:=qa68) (K:=6) (target:=226) (ngoal:=3869) (m60:=qn21) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z110 : V 4095 226 qa20 6 := trC 0x0 z109 (by decide +kernel)
lemma z111 : V 32319 4130 qa20 6 := trC 0x28c1093430460c7301304048382345 z36 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z112 : V 511 26 [7,56,73,292] 4 := prove_submatASV (Q:=26) (M:=511) (A:=[7,56,73,292]) (K:=4) (target:=26) (ngoal:=485) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z113 : V 511 26 qa8 4 := trC 0x0 z112 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z114 : V 4095 538 qa8 6 := prove_submatASV (Q:=538) (M:=4095) (A:=qa8) (K:=6) (target:=538) (ngoal:=3557) (m60:=qn21) (guard:=32) (binit:=33) (lanes:=[(511,5)]) (by decide +kernel) (bc z113 ball_nil) (by decide +kernel)
lemma z115 : V 32711 4290 qa20 6 := trC 0x28834b3452c938c38624730a304 z114 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z116 : V 32767 4322 qa20 8 := prove_submatASV (Q:=4322) (M:=32767) (A:=qa20) (K:=8) (target:=4322) (ngoal:=28445) (m60:=1125899906842623) (guard:=133152) (binit:=137313) (lanes:=[(4095,7),(32319,7),(32711,7)]) (by decide +kernel) (bc z110 (bc z111 (bc z115 ball_nil))) (by decide +kernel)
lemma z117 : V 908765 66948 qa13 8 := trC 0x38b48e1850823883cc4cf4c60c33c930a40d1843c7 z116 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z118 : V qn0 198054 qa13 10 := prove_submatASV (Q:=198054) (M:=qn0) (A:=qa13) (K:=10) (target:=198054) (ngoal:=850521) (m60:=qn35) (guard:=qn2) (binit:=36012697826) (lanes:=[(1048560,8),(30583,7),(489223,8),(1044735,9),(61166,8),(908765,9)]) (by decide +kernel) (bc z94 (bc z98 (bc z100 (bc z106 (bc z108 (bc z117 ball_nil)))))) (by decide +kernel)
lemma z119 : V 4187609088060 12890308632 us3071 10 := trC 0xa0f89340710358ba508d44481445cc98d811a05a015099ce852a46a4254a z118 (by decide +kernel)
lemma z120 : V 360 96 qa33 3 := trC 0x1420c1204183 z0 (by decide +kernel)
lemma z121 : V 438 180 qa33 4 := trC 0x1442060821031c51c1 z30 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z122 : V 511 245 qa33 7 := prove_submatASV (Q:=245) (M:=511) (A:=qa33) (K:=7) (target:=245) (ngoal:=266) (m60:=262143) (guard:=2080) (binit:=2211) (lanes:=[(360,4),(438,5)]) (by decide +kernel) (bc z120 (bc z121 ball_nil)) (by decide +kernel)
lemma z123 : V 1954217459712 1662157586432 us3071 7 := trC 0xa069849c5583501542889807848 z122 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3071 : root 3071 := extension 3071 6 us3071 (fun w:Nat=>if w=qn9 then qn24 else if w=qn10 then qn25 else if w=qn11 then qn26 else if w=qn12 then qn27 else if w=qn2 then qn6 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(3436812902400,137707520000,7),(3908420468736,1108101726208,7),(3490499788800,2201439174656,7),(qn32,3577976324096,8),(1535450809728,1105954078976,7),(1512197588352,137707389184,7),(3574285418496,275146473472,7),(3490499993600,3438389886976,8),(qn33, qn34,8),(1924615225344,275146375168,7),(1924615112448,550024249600,7),(3367254563904,1099511763008,7),(1924622450688,824907399168,7),(4187609088060,12890308632,10),(1954217459712,1662157586432,7)]) (by decide +kernel) (bc z73 (bc z74 (bc z75 (bc z76 (bc z77 (bc z78 (bc z79 (bc z80 (bc z81 (bc z82 (bc z83 (bc z84 (bc z89 (bc z119 (bc z123 ball_nil))))))))))))))))
abbrev us3583:List Nat:=[63,4032,258048,16515072, qn7, qn8, qn24, qn25, qn26, qn28, qn6]
lemma z124 : V 962072732544 137438986496 us3583 7 := trC 0x9c99889473c63853442439c2981 z10 (by decide +kernel)
lemma z125 : V 1924615225344 275146375168 us3583 7 := trC 0x9c9a089873c64053846c3702681 z10 (by decide +kernel)
lemma z126 : V 1924622450688 550029492224 us3583 7 := trC 0x9c3982a016c6685704549508587 z4 (by decide +kernel)
lemma z127 : V 1954210234368 1387274469376 us3583 7 := trC 0x9c3a029813c9408387846885804 z88 (by decide +kernel)
lemma z128 : V 1954217459712 1662157586432 us3583 7 := trC 0x9c6984a05843801882549507588 z122 (by decide +kernel)
lemma z129 : V qn33 qn34 us3583 8 := trC 0x9c66c924c3c39846876ca381a05708402 z33 (by decide +kernel)
lemma z130 : V 1924622452480 824907399424 us3583 8 := trC 0x9cc2436c9546a0ba0270858598a6c1687504 z71 (by decide +kernel)
lemma z131 : V 1924145465088 1099511660800 us3583 7 := trC 0x9c9988a073c63854042439c2281 z10 (by decide +kernel)
lemma z132 : V 3908434919424 2207617384448 us3583 7 := trC 0x9c9a08a478468858c45435825c1 z10 (by decide +kernel)
lemma z133 : V 1911 38 qa60 4 := trC 0x248142145143006287281284 z112 (by decide +kernel)
lemma z134 : V 3003 162 qa60 4 := trC 0x2481450032c70c1244 z112 (by decide +kernel)
lemma z135 : V 3822 166 qa60 4 := trC 0x2491430462872810442c82c22c5 z95 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z136 : V 4095 166 qa60 6 := prove_submatASV (Q:=166) (M:=4095) (A:=qa60) (K:=6) (target:=166) (ngoal:=3929) (m60:=qn21) (guard:=133152) (binit:=137313) (lanes:=[(1911,5),(3003,5),(3822,5)]) (by decide +kernel) (bc z133 (bc z134 (bc z135 ball_nil))) (by decide +kernel)
lemma z137 : V 4095 166 qa11 6 := trC 0x0 z136 (by decide +kernel)
lemma z138 : V 65295 12294 qa11 6 := trC 0x2c90c13463c5308387 z136 (by decide +kernel)
lemma z139 : V 65520 12448 qa11 6 := trC 0x28928c1421811041c33463853083c7 z136 (by decide +kernel)
lemma z140 : V 511 22 qa8 4 := trC 0x1021890c3006 z112 (by decide +kernel)
lemma z141 : V 4039 1542 qa8 4 := trC 0x1c90432862442c5 z95 (by decide +kernel)
lemma z142 : V 4088 1552 qa8 4 := trC 0x1022851432c60c1244 z112 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z143 : V 4095 1558 qa8 6 := prove_submatASV (Q:=1558) (M:=4095) (A:=qa8) (K:=6) (target:=1558) (ngoal:=2537) (m60:=qn1) (guard:=133152) (binit:=137313) (lanes:=[(511,5),(4039,5),(4088,5)]) (by decide +kernel) (bc z140 (bc z141 (bc z142 ball_nil))) (by decide +kernel)
lemma z144 : V 30583 12326 qa11 6 := trC 0x24814534b20714430a34934638c z143 (by decide +kernel)
lemma z145 : V 48059 12450 qa11 6 := trC 0x24804514234b20700414130a2c93033cc z143 (by decide +kernel)
lemma z146 : V 61166 8358 qa11 6 := trC 0x24834514214b14738414108a2c93c638c z143 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z147 : V 65535 12454 qa11 8 := prove_submatASV (Q:=12454) (M:=65535) (A:=qa11) (K:=8) (target:=12454) (ngoal:=53081) (m60:=qn22) (guard:=qn2) (binit:=35995916385) (lanes:=[(4095,7),(65295,7),(65520,7),(30583,7),(48059,7),(61166,7)]) (by decide +kernel) (bc z137 (bc z138 (bc z139 (bc z144 (bc z145 (bc z146 ball_nil)))))) (by decide +kernel)
lemma z148 : V 1048335 199174 qa21 8 := trC 0x34a34644e30930540d38b38748f3cc3c84d0 z147 (by decide +kernel)
lemma z149 : V 489223 197126 qa21 6 := trC 0x34824544b30720440a38944648c z143 (by decide +kernel)
lemma z150 : V 768779 199170 qa21 6 := trC 0x34804524244b30700420140a3c93c62c34cc z143 (by decide +kernel)
lemma z151 : V 978446 133638 qa21 6 := trC 0x34844524224b38748424108a3c94c62c348c z143 (by decide +kernel)
lemma z152 : V 60942 2566 qa14 4 := trC 0x3492430463872812443c82c2245 z95 (by decide +kernel)
lemma z153 : V 30583 534 qa14 6 := trC 0x34b14524224838a18434108730c203349 z109 (by decide +kernel)
lemma z154 : V 48059 2578 qa14 6 := trC 0x34b1452483ca3c43c12c730c3c3 z109 (by decide +kernel)
lemma z155 : V 65295 2566 qa14 6 := trC 0x34a3093cc38b3463053c8387 z136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z156 : V 65535 2582 qa14 8 := prove_submatASV (Q:=2582) (M:=65535) (A:=qa14) (K:=8) (target:=2582) (ngoal:=62953) (m60:=qn36) (guard:=8521760) (binit:=8788067) (lanes:=[(60942,5),(30583,7),(48059,7),(65295,7)]) (by decide +kernel) (bc z152 (bc z153 (bc z154 (bc z155 ball_nil)))) (by decide +kernel)
lemma z157 : V 65535 2582 qa21 8 := trC 0x0 z156 (by decide +kernel)
lemma z158 : V 32319 12302 qa20 6 := trC 0x28c10634304928a104381347302388 z97 (by decide +kernel)
lemma z159 : V 4095 142 qa20 6 := trC 0x1c22ca144201087 z109 (by decide +kernel)
lemma z160 : V 32711 12422 qa20 6 := trC 0x28828534b24724430a2c92c638c z143 (by decide +kernel)
lemma z161 : V 32760 12424 qa20 6 := trC 0x28810b1023452c914c1433862470ca0c1304 z114 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z162 : V 32767 12430 qa20 8 := prove_submatASV (Q:=12430) (M:=32767) (A:=qa20) (K:=8) (target:=12430) (ngoal:=20337) (m60:=18014398509481983) (guard:=8521760) (binit:=8788065) (lanes:=[(32319,7),(4095,7),(32711,7),(32760,7)]) (by decide +kernel) (bc z158 (bc z159 (bc z160 (bc z161 ball_nil)))) (by decide +kernel)
lemma z163 : V 489335 197142 qa21 8 := trC 0x34b14524844e38c18644948f30a18444740d z162 (by decide +kernel)
lemma z164 : V 768955 199186 qa21 8 := trC 0x34b14504844e2423cc2460c94cf3c330a30400740d401 z162 (by decide +kernel)
lemma z165 : V 60942 8198 qa11 4 := trC 0x2483423452c93c30c62873813c4 z112 (by decide +kernel)
lemma z166 : V 30583 12310 qa11 6 := trC 0x24c34304928a18438134704b302388 z97 (by decide +kernel)
lemma z167 : V 48059 12306 qa11 6 := trC 0x24814b3452c924c0c33c624734a304 z114 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z168 : V 65535 12310 qa11 8 := prove_submatASV (Q:=12310) (M:=65535) (A:=qa11) (K:=8) (target:=12310) (ngoal:=53225) (m60:=qn36) (guard:=8521760) (binit:=8788067) (lanes:=[(60942,5),(30583,7),(65295,7),(48059,7)]) (by decide +kernel) (bc z165 (bc z166 (bc z138 (bc z167 ball_nil)))) (by decide +kernel)
lemma z169 : V 1044735 196630 qa21 8 := trC 0x34a44e3cc4d038b48f30940d z168 (by decide +kernel)
lemma z170 : V 1048560 199184 qa21 8 := trC 0x34a44e44238c18849028448b4cf4c330940d401 z168 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z171 : V qn0 199190 qa21 10 := prove_submatASV (Q:=199190) (M:=qn0) (A:=qa21) (K:=10) (target:=199190) (ngoal:=849385) (m60:=2475880078570760549798248447) (guard:=9150170671482912) (binit:=9436113505499361) (lanes:=[(1048335,9),(489223,7),(768779,7),(978446,7),(65535,9),(489335,9),(768955,9),(1044735,9),(1048560,9)]) (by decide +kernel) (bc z148 (bc z149 (bc z150 (bc z151 (bc z157 (bc z163 (bc z164 (bc z169 (bc z170 ball_nil))))))))) (by decide +kernel)
lemma z172 : V 4187593363260 12885066008 us3583 10 := trC 0x9ce2468523ca0c2a0f28789340b103a502c88d484ca4498d205811a09a01 z171 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3583 : root 3583 := extension 3583 6 us3583 (fun w:Nat=>if w=qn9 then qn24 else if w=qn10 then qn25 else if w=qn11 then qn26 else if w=qn13 then qn28 else if w=qn2 then qn6 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(962072732544,137438986496,7),(1924615225344,275146375168,7),(1924622450688,550029492224,7),(1954210234368,1387274469376,7),(1954217459712,1662157586432,7),(qn33, qn34,8),(1924622452480,824907399424,8),(1924145465088,1099511660800,7),(3908434919424,2207617384448,7),(4187593363260,12885066008,10)]) (by decide +kernel) (bc z124 (bc z125 (bc z126 (bc z127 (bc z128 (bc z129 (bc z130 (bc z131 (bc z132 (bc z172 ball_nil)))))))))))
abbrev us3839:List Nat:=[63,4032,258048,16515072, qn7, qn8, qn24, qn25, qn27, qn28, qn6]
lemma z173 : V 2611340274048 137439084800 us3839 7 := trC 0x989a489479862c5a44383442341 z10 (by decide +kernel)
lemma z174 : V 2543241547776 274894819328 us3839 7 := trC 0x983a42901686745604389448307 z4 (by decide +kernel)
lemma z175 : V 907311894528 356482322432 us3839 7 := trC 0x9869c49058038417823893c7308 z122 (by decide +kernel)
lemma z176 : V 3574285208832 2199291691264 us3839 7 := trC 0x989a08a479862852c4683702741 z10 (by decide +kernel)
lemma z177 : V 2542620793152 2473901297984 us3839 7 := trC 0x986904a452031812c2389307448 z122 (by decide +kernel)
lemma z178 : V 3573426425088 3298540126464 us3839 7 := trC 0x983a42a012c82875065c5584 z88 (by decide +kernel)
lemma z179 : V 3629247578112 1103806726144 us3839 7 := trC 0x989a48a078068c5884383442401 z10 (by decide +kernel)
lemma z180 : V qn33 qn34 us3839 8 := trC 0x98668938c6839c46c73ca3c1a0570840b402 z33 (by decide +kernel)
lemma z181 : V 1924152688668 824638963736 us3839 7 := trC 0x986a049c55035815425099c7a08 z122 (by decide +kernel)
lemma z182 : V 1924615112448 550024249600 us3839 7 := trC 0x989a089c79862852446837026c1 z10 (by decide +kernel)
lemma z183 : V 32319 2574 qa73 7 := trC 0x30b0050c824234c24600930338a304387341 z107 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z184 : V 32767 2702 qa73 8 := prove_submatASV (Q:=2702) (M:=32767) (A:=qa73) (K:=8) (target:=2702) (ngoal:=30065) (m60:=18014398509481983) (guard:=32) (binit:=32) (lanes:=[(32319,8)]) (by decide +kernel) (bc z183 ball_nil) (by decide +kernel)
lemma z185 : V 15153614 331852 qa34 8 := trC 0x54d2c70412c440a5cf3492c334648c58e54848254544b z184 (by decide +kernel)
lemma z186 : V 4095 709 qa14 8 := trC 0x2442c12032822882452c720620c28924b z57 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z187 : V 65535 709 qa14 8 := prove_submatASV (Q:=709) (M:=65535) (A:=qa14) (K:=8) (target:=709) (ngoal:=64826) (m60:=qn36) (guard:=32) (binit:=31) (lanes:=[(4095,9)]) (by decide +kernel) (bc z186 ball_nil) (by decide +kernel)
lemma z188 : V 24894487 86021 qa34 8 := trC 0x54e2c640a50d2853c96103882844cc58f50744b z187 (by decide +kernel)
lemma z189 : V 30583 1573 qa14 7 := trC 0x34b04514824230c00624924338a384341 z107 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z190 : V 65535 1573 qa14 8 := prove_submatASV (Q:=1573) (M:=65535) (A:=qa14) (K:=8) (target:=1573) (ngoal:=63962) (m60:=qn36) (guard:=32) (binit:=32) (lanes:=[(30583,8)]) (by decide +kernel) (bc z189 ball_nil) (by decide +kernel)
lemma z191 : V 29197179 327753 qa34 8 := trC 0x54e18640a6101044084cc50d1856095cf18360748b z190 (by decide +kernel)
lemma z192 : V 31488990 20556 qa34 8 := trC 0x54e2c618a5cd5450c161038854418c58f5c758b z187 (by decide +kernel)
lemma z193 : V 32441310 327756 qa34 8 := trC 0x54e18640a6101044084cc58d0814054495cf40344748b z190 (by decide +kernel)
lemma z194 : V 61166 2626 qa14 6 := trC 0x34b1452483ca3c43c12c738c386349 z109 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z195 : V 65535 2626 qa14 7 := prove_submatASV (Q:=2626) (M:=65535) (A:=qa14) (K:=7) (target:=2626) (ngoal:=62909) (m60:=281474976710655) (guard:=32) (binit:=32) (lanes:=[(61166,7)]) (by decide +kernel) (bc z194 ball_nil) (by decide +kernel)
lemma z196 : V 16236000 331840 qa34 7 := trC 0x54e2c618240a50d2852c13c95d05485c448c58f50754344b z195 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z197 : V 33554431 348237 qa34 11 := prove_submatASV (Q:=348237) (M:=33554431) (A:=qa34) (K:=11) (target:=348237) (ngoal:=33206194) (m60:=87112285931760246646623899502532662132735) (guard:=qn2) (binit:=38160443554) (lanes:=[(15153614,9),(24894487,9),(29197179,9),(31488990,9),(32441310,9),(16236000,8)]) (by decide +kernel) (bc z185 (bc z188 (bc z191 (bc z192 (bc z193 (bc z196 ball_nil)))))) (by decide +kernel)
lemma z198 : V 4260624068542 5407002 us3839 11 := trC 0x99638c08220751195534b0811c64d0a5944f1c544a5d4a1894e1c49495939d7a0d1c3448992 z197 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3839 : root 3839 := extension 3839 6 us3839 (fun w:Nat=>if w=qn9 then qn24 else if w=qn10 then qn25 else if w=qn12 then qn27 else if w=qn13 then qn28 else if w=qn2 then qn6 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2611340274048,137439084800,7),(2543241547776,274894819328,7),(907311894528,356482322432,7),(3574285208832,2199291691264,7),(2542620793152,2473901297984,7),(3573426425088,3298540126464,7),(3629247578112,1103806726144,7),(qn33, qn34,8),(1924152688668,824638963736,7),(1924615112448,550024249600,7),(4260624068542,5407002,11)]) (by decide +kernel) (bc z173 (bc z174 (bc z175 (bc z176 (bc z177 (bc z178 (bc z179 (bc z180 (bc z181 (bc z182 (bc z198 ball_nil))))))))))))
abbrev us3967:List Nat:=[63,4032,258048,16515072, qn7, qn8, qn24, qn26, qn27, qn28, qn6]
lemma z199 : V 2405769031680 137455865856 us3967 7 := trC 0x943a42901646745604349448307 z4 (by decide +kernel)
lemma z200 : V 488554364928 212602191872 us3967 7 := trC 0x9469849057c38017824c9507488 z122 (by decide +kernel)
lemma z201 : V 3489661132800 qn31 us3967 7 := trC 0x949a48a077c68c5884343442401 z10 (by decide +kernel)
lemma z202 : V 2442771824640 2201171001344 us3967 7 := trC 0x949908a477c67858c44c34825c1 z10 (by decide +kernel)
lemma z203 : V 2442762649635 2269890215939 us3967 7 := trC 0x943a429017c98c8787a46a45904 z88 (by decide +kernel)
lemma z204 : V 2405181829155 2336462344195 us3967 7 := trC 0x946904a45043942349307448 z122 (by decide +kernel)
lemma z205 : V 767725449216 216895885312 us3967 7 := trC 0x9469c49057c38417823493c7308 z122 (by decide +kernel)
lemma z206 : V 2611340271654 274878038018 us3967 7 := trC 0x949a48987046045084343442381 z10 (by decide +kernel)
lemma z207 : V 1512203355520 412590539008 us3967 8 := trC 0x94c1c36494c6a0ba0270858598a641687504 z71 (by decide +kernel)
lemma z208 : V 2721945907239 6443896835 us3967 10 := trC 0x94f4d33470437cba505d44481448cc98d51194504180990e5d298678a z118 (by decide +kernel)
lemma z209 : V 3489674240000 3438125645824 us3967 8 := trC 0x9463494cc7c3a0440758a881a454485cb8c2 z33 (by decide +kernel)
lemma z210 : V 13056 8448 qa11 3 := trC 0x244203342301 z8 (by decide +kernel)
lemma z211 : V 216 136 qa49 3 := trC 0x1041031c2181 z8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z212 : V 511 141 qa49 6 := prove_submatASV (Q:=141) (M:=511) (A:=qa49) (K:=6) (target:=141) (ngoal:=370) (m60:=qn0) (guard:=32) (binit:=34) (lanes:=[(216,4)]) (by decide +kernel) (bc z211 ball_nil) (by decide +kernel)
lemma z213 : V 48048 8592 qa11 6 := trC 0x2451423482c63433c93c4241307 z212 (by decide +kernel)
lemma z214 : V 60 36 qa31 3 := trC 0x142101 z8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z215 : V 63 39 qa31 4 := prove_submatASV (Q:=39) (M:=63) (A:=qa31) (K:=4) (target:=39) (ngoal:=24) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(60,4)]) (by decide +kernel) (bc z214 ball_nil) (by decide +kernel)
lemma z216 : V 1731 1091 qa8 4 := trC 0x1c4286183245 z215 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z217 : V 63 37 qa31 3 := prove_submatASV (Q:=37) (M:=63) (A:=qa31) (K:=3) (target:=37) (ngoal:=26) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z218 : V 219 137 qa49 3 := trC 0x1041c6103185 z217 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z219 : V 511 397 qa49 5 := prove_submatASV (Q:=397) (M:=511) (A:=qa49) (K:=5) (target:=397) (ngoal:=114) (m60:=qn0) (guard:=32) (binit:=33) (lanes:=[(219,4)]) (by decide +kernel) (bc z218 ball_nil) (by decide +kernel)
lemma z220 : V 4088 3176 qa8 5 := trC 0x1c52061842882c92472822c3241 z219 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z221 : V 4095 3179 qa8 7 := prove_submatASV (Q:=3179) (M:=4095) (A:=qa8) (K:=7) (target:=3179) (ngoal:=916) (m60:=qn1) (guard:=2080) (binit:=2146) (lanes:=[(1731,5),(4088,6)]) (by decide +kernel) (bc z216 (bc z220 ball_nil)) (by decide +kernel)
lemma z222 : V 30583 24915 qa11 7 := trC 0x24814534b34918638c34734430a z221 (by decide +kernel)
lemma z223 : V 61166 24778 qa11 7 := trC 0x24914c04334628728a04138434834b3823c5 z99 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z224 : V 65535 25051 qa11 9 := prove_submatASV (Q:=25051) (M:=65535) (A:=qa11) (K:=9) (target:=25051) (ngoal:=40484) (m60:=qn23) (guard:=8521760) (binit:=8788133) (lanes:=[(13056,4),(48048,7),(30583,8),(61166,8)]) (by decide +kernel) (bc z210 (bc z213 (bc z222 (bc z223 ball_nil)))) (by decide +kernel)
lemma z225 : V 1605250056215 75167432723 us3967 9 := trC 0x94a4c67cea0c58889010498b50780f90948578d z224 (by decide +kernel)
lemma z226 : V 54 34 qa61 3 := trC 0x81104143 z0 (by decide +kernel)
lemma z227 : V 54 34 qa50 3 := trC 0x81104143 z0 (by decide +kernel)
lemma z228 : V 219 139 qa50 4 := trC 0x441061c20031c5181 z30 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z229 : V 511 171 qa50 6 := prove_submatASV (Q:=171) (M:=511) (A:=qa50) (K:=6) (target:=171) (ngoal:=340) (m60:=qn0) (guard:=2080) (binit:=2146) (lanes:=[(54,4),(219,5)]) (by decide +kernel) (bc z227 (bc z228 ball_nil)) (by decide +kernel)
lemma z230 : V 3647 1067 qa61 6 := trC 0x2882c9247 z229 (by decide +kernel)
lemma z231 : V 1731 1091 qa61 4 := trC 0x441c6282003185241 z30 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z232 : V 4095 1131 qa61 8 := prove_submatASV (Q:=1131) (M:=4095) (A:=qa61) (K:=8) (target:=1131) (ngoal:=2964) (m60:=qn20) (guard:=133152) (binit:=145508) (lanes:=[(54,4),(3647,7),(1731,5)]) (by decide +kernel) (bc z226 (bc z230 (bc z231 ball_nil))) (by decide +kernel)
lemma z233 : V 2442771968000 208306311168 us3967 8 := trC 0x9424c83457cba435c94468cc90148730478a z232 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3967 : root 3967 := extension 3967 6 us3967 (fun w:Nat=>if w=qn9 then qn24 else if w=qn11 then qn26 else if w=qn12 then qn27 else if w=qn13 then qn28 else if w=qn2 then qn6 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2405769031680,137455865856,7),(488554364928,212602191872,7),(3489661132800, qn31,7),(2442771824640,2201171001344,7),(2442762649635,2269890215939,7),(2405181829155,2336462344195,7),(767725449216,216895885312,7),(2611340271654,274878038018,7),(1512203355520,412590539008,8),(2721945907239,6443896835,10),(3489674240000,3438125645824,8),(1605250056215,75167432723,9),(2442771968000,208306311168,8)]) (by decide +kernel) (bc z199 (bc z200 (bc z201 (bc z202 (bc z203 (bc z204 (bc z205 (bc z206 (bc z207 (bc z208 (bc z209 (bc z225 (bc z233 ball_nil))))))))))))))
abbrev us4031:List Nat:=[63,4032,258048,16515072, qn7, qn8, qn25, qn26, qn27, qn28, qn6]
lemma z234 : V 488554364928 212602191872 us4031 7 := trC 0x9069849454835014c27898077c8 z122 (by decide +kernel)
lemma z235 : V 907311894528 356482322432 us4031 7 := trC 0x9069c49853033c1382789847808 z122 (by decide +kernel)
lemma z236 : V 481038200832 412318175232 us4031 7 := trC 0x9039429813093483874864c5504 z88 (by decide +kernel)
lemma z237 : V 1326071230464 1101659115520 us4031 7 := trC 0x909948a073063454047837c2881 z10 (by decide +kernel)
lemma z238 : V 2582349086757 2203318222849 us4031 7 := trC 0x909988a470060850047838028c1 z10 (by decide +kernel)
lemma z239 : V 907315249152 631361503232 us4031 7 := trC 0x9069849c5483501542789807848 z122 (by decide +kernel)
lemma z240 : V 488552529927 350039834627 us4031 7 := trC 0x9069449850030417897c7808 z122 (by decide +kernel)
lemma z241 : V 3505549160448 137724301312 us4031 8 := trC 0x906a09a4c94330440744a34160570874b642 z28 (by decide +kernel)
lemma z242 : V 893574709248 824651808768 us4031 7 := trC 0x9039c29816096c8687486545504 z88 (by decide +kernel)
lemma z243 : V 3001108574208 79457062912 us4031 8 := trC 0x90ca439499c678b8c27c884530a4413473c4 z71 (by decide +kernel)
lemma z244 : V 1305675039936 1236955037760 us4031 7 := trC 0x903942a011892874864c5584 z88 (by decide +kernel)
lemma z245 : V 3092388249645 2267744043017 us4031 8 := trC 0x9069899cca43004a4700a90148550854b5c2 z33 (by decide +kernel)
lemma z246 : V 3643021676544 343882731520 us4031 8 := trC 0x906a09a4c98330440744a38160570874b682 z33 (by decide +kernel)
lemma z247 : V 2442771824640 2201171001344 us4031 7 := trC 0x909948a474864c55c47837c28c1 z10 (by decide +kernel)
lemma z248 : V 3642132484149 274878042129 us4031 8 := trC 0x906a49a0c98300490710a98130544840b382 z28 (by decide +kernel)
lemma z249 : V 1993351366464 550041026880 us4031 8 := trC 0x906a0998c9c3184287a0aa0160570868b6c2 z28 (by decide +kernel)
lemma z250 : V 12339 8211 qa22 4 := trC 0x4306102103345301 z30 (by decide +kernel)
lemma z251 : V 13059 8451 qa22 4 := trC 0x4306202203345241 z30 (by decide +kernel)
lemma z252 : V 1563 1035 qa26 4 := trC 0x4246002003285281 z30 (by decide +kernel)
lemma z253 : V 1731 1091 qa26 4 := trC 0x42461821832851c1 z30 (by decide +kernel)
lemma z254 : V 2605 2061 qa26 4 := trC 0x42460022c5241 z30 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z255 : V 4095 3407 qa26 7 := prove_submatASV (Q:=3407) (M:=4095) (A:=qa26) (K:=7) (target:=3407) (ngoal:=688) (m60:=qn21) (guard:=133152) (binit:=141474) (lanes:=[(1563,5),(1731,5),(2605,5)]) (by decide +kernel) (bc z252 (bc z253 (bc z254 ball_nil))) (by decide +kernel)
lemma z256 : V 30583 25879 qa22 7 := trC 0x30a10420734b14530838c206349 z255 (by decide +kernel)
lemma z257 : V 48059 41371 qa22 7 := trC 0x30a20410734b3051482033cc3c63c9 z255 (by decide +kernel)
lemma z258 : V 2885 2117 qa26 4 := trC 0x42461822c5201 z30 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z259 : V 4095 3311 qa26 7 := prove_submatASV (Q:=3311) (M:=4095) (A:=qa26) (K:=7) (target:=3311) (ngoal:=784) (m60:=134217727) (guard:=2080) (binit:=2210) (lanes:=[(1563,5),(2885,5)]) (by decide +kernel) (bc z252 (bc z258 ball_nil)) (by decide +kernel)
lemma z260 : V 56797 50589 qa22 7 := trC 0x30a10420708238b2053882033cc3863c9 z259 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z261 : V 65535 58783 qa22 9 := prove_submatASV (Q:=58783) (M:=65535) (A:=qa22) (K:=9) (target:=58783) (ngoal:=6752) (m60:=qn36) (guard:=qn5) (binit:=562436388) (lanes:=[(12339,5),(13059,5),(30583,8),(48059,8),(56797,8)]) (by decide +kernel) (bc z250 (bc z251 (bc z256 (bc z257 (bc z260 ball_nil))))) (by decide +kernel)
lemma z262 : V 1046902272000 1045825884160 us4031 9 := trC 0x9019429839c43053463873c84894ca50b54c78d7ce80f850 z261 (by decide +kernel)
lemma z263 : V 56797 49301 qa62 7 := trC 0x30c10300628738a2811043083cb302 z99 (by decide +kernel)
lemma z264 : V 30583 24597 qa62 7 := trC 0x20b30530800224c34634900334a384 z107 (by decide +kernel)
lemma z265 : V 48059 41105 qa62 7 := trC 0x20b30500830224c3463093433c43c7 z107 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z266 : V 65535 57493 qa62 9 := prove_submatASV (Q:=57493) (M:=65535) (A:=qa62) (K:=9) (target:=57493) (ngoal:=8042) (m60:=qn23) (guard:=133152) (binit:=137313) (lanes:=[(56797,8),(30583,8),(48059,8)]) (by decide +kernel) (bc z263 (bc z264 (bc z265 ball_nil))) (by decide +kernel)
lemma z267 : V 1046898340800 15032422720 us4031 9 := trC 0x90978d78518194a7ce7c61c298b80f8079039cc850848944 z266 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4031 : root 4031 := extension 4031 6 us4031 (fun w:Nat=>if w=qn10 then qn25 else if w=qn11 then qn26 else if w=qn12 then qn27 else if w=qn13 then qn28 else if w=qn2 then qn6 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(488554364928,212602191872,7),(907311894528,356482322432,7),(481038200832,412318175232,7),(1326071230464,1101659115520,7),(2582349086757,2203318222849,7),(907315249152,631361503232,7),(488552529927,350039834627,7),(3505549160448,137724301312,8),(893574709248,824651808768,7),(3001108574208,79457062912,8),(1305675039936,1236955037760,7),(3092388249645,2267744043017,8),(3643021676544,343882731520,8),(2442771824640,2201171001344,7),(3642132484149,274878042129,8),(1993351366464,550041026880,8),(1046902272000,1045825884160,9),(1046898340800,15032422720,9)]) (by decide +kernel) (bc z234 (bc z235 (bc z236 (bc z237 (bc z238 (bc z239 (bc z240 (bc z241 (bc z242 (bc z243 (bc z244 (bc z245 (bc z246 (bc z247 (bc z248 (bc z249 (bc z262 (bc z267 ball_nil)))))))))))))))))))
abbrev us4063:List Nat:=[qn14, qn15, qn16, qn17, qn18, qn9, qn10, qn11, qn12, qn13, qn2]
lemma z268 : V 2581275492388 73014575104 us4063 7 := trC 0xa498c8807906905084983442381 z10 (by decide +kernel)
lemma z269 : V 3042989121536 277029584896 us4063 7 := trC 0xa498887c79864053449c35824c1 z10 (by decide +kernel)
lemma z270 : V 3034397057024 835371171840 us4063 7 := trC 0xa437c28419c94c85479863453c4 z88 (by decide +kernel)
lemma z271 : V 2838978625556 2272042942480 us4063 7 := trC 0xa468848059038019029c9587508 z122 (by decide +kernel)
lemma z272 : V 2843274641432 2757373198360 us4063 7 := trC 0xa468848459c3581542909847888 z122 (by decide +kernel)
lemma z273 : V 2647847479424 139586568192 us4063 7 := trC 0xa498c87c79462c58c4983442341 z10 (by decide +kernel)
lemma z274 : V 3077357379584 3025808785408 us4063 8 := trC 0xa468898cc7c398440744a3419c55885cb4c2 z33 (by decide +kernel)
lemma z275 : V 3393426817048 3307393253400 us4063 7 := trC 0xa46884845a037016c2909847888 z122 (by decide +kernel)
lemma z276 : V 3609400053760 2199040167936 us4063 7 := trC 0xa438c2781a06745604989448307 z4 (by decide +kernel)
lemma z277 : V 3060173250560 551903428608 us4063 7 := trC 0xa498c87c79c65c54c4983442341 z10 (by decide +kernel)
lemma z278 : V 3029027016704 2478197444608 us4063 7 := trC 0xa467848059833013829c9487508 z122 (by decide +kernel)
lemma z279 : V 3033323048960 2757369303040 us4063 7 := trC 0xa467848459c34815429893073c8 z122 (by decide +kernel)
lemma z280 : V 3947552047132 13158580248 us4063 9 := trC 0xa4988d805841a0a70e6866c290b80f0870c39cc590508544 z266 (by decide +kernel)
lemma z281 : V 3610490576896 qn31 us4063 7 := trC 0xa498c87c7a06745644983442341 z10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4063 : root 4063 := extension 4063 6 us4063 (fun w:Nat=>if w=63 then qn14 else if w=4032 then qn15 else if w=258048 then qn16 else if w=16515072 then qn17 else if w=qn7 then qn18 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2581275492388,73014575104,7),(3042989121536,277029584896,7),(3034397057024,835371171840,7),(2838978625556,2272042942480,7),(2843274641432,2757373198360,7),(2647847479424,139586568192,7),(3077357379584,3025808785408,8),(3393426817048,3307393253400,7),(3609400053760,2199040167936,7),(3060173250560,551903428608,7),(3029027016704,2478197444608,7),(3033323048960,2757369303040,7),(3947552047132,13158580248,9),(3610490576896, qn31,7)]) (by decide +kernel) (bc z268 (bc z269 (bc z270 (bc z271 (bc z272 (bc z273 (bc z274 (bc z275 (bc z276 (bc z277 (bc z278 (bc z279 (bc z280 (bc z281 ball_nil)))))))))))))))
abbrev us4079:List Nat:=[qn14, qn15, qn16, qn17, qn19, qn9, qn10, qn11, qn12, qn13, qn2]
lemma z282 : V 1512633994240 137707520000 us4079 7 := trC 0xa097487079462c5284983442401 z10 (by decide +kernel)
lemma z283 : V 3593042206720 277293826048 us4079 7 := trC 0xa09648707986345404a437c2881 z10 (by decide +kernel)
lemma z284 : V 1443276824586 1099511660554 us4079 7 := trC 0xa036426c19863453c49096483c7 z4 (by decide +kernel)
lemma z285 : V 1443511762968 1374658002968 us4079 7 := trC 0xa066c47059833c14029096c7708 z122 (by decide +kernel)
lemma z286 : V qn37 2476317212672 us4079 8 := trC 0xa0664974c70398434744a401a457c88cb882 z28 (by decide +kernel)
lemma z287 : V 3442516951424 1105954078976 us4079 7 := trC 0xa036426819461c5204a497c8807 z4 (by decide +kernel)
lemma z288 : V 3625757900800 2199291822080 us4079 7 := trC 0xa09748707a468c5884983442401 z10 (by decide +kernel)
lemma z289 : V 3870106320896 3303103528960 us4079 7 := trC 0xa06684705a438018829c9507588 z122 (by decide +kernel)
lemma z290 : V 1512701119744 1512097054976 us4079 8 := trC 0xa0674968c70394468774a28198544838b402 z33 (by decide +kernel)
lemma z291 : V 3617033715712 1108101726208 us4079 7 := trC 0xa037426c1a468c58449894483c7 z4 (by decide +kernel)
lemma z292 : V 3621395808256 3311419949056 us4079 8 := trC 0xa0c6837496c698b3824483c5a4a8018c7844 z71 (by decide +kernel)
lemma z293 : V qn37 3575828840448 us4079 8 := trC 0xa0664974c70398434744a401a457c88cb882 z33 (by decide +kernel)
lemma z294 : V 4239882633260 631361404936 us4079 10 := trC 0xa0fa539879039cb7508d44481445cc68d811a059015096ce85274674254a z118 (by decide +kernel)
lemma z295 : V 65295 9475 qa6 7 := trC 0x2cb2452c82023cc3463893030ca384307 z107 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z296 : V 65535 9491 qa6 8 := prove_submatASV (Q:=9491) (M:=65535) (A:=qa6) (K:=8) (target:=9491) (ngoal:=56044) (m60:=qn22) (guard:=32) (binit:=32) (lanes:=[(65295,8)]) (by decide +kernel) (bc z295 ball_nil) (by decide +kernel)
lemma z297 : V 913275 74787 qa27 8 := trC 0x38c38a34b3493881863473454d040e48f4cd404403 z296 (by decide +kernel)
lemma z298 : V 980925 140449 qa27 8 := trC 0x38c30a34b3491080860c70054d044e48f4cd4c4002443441 z296 (by decide +kernel)
lemma z299 : V 1014750 204930 qa27 8 := trC 0x38e3062c238a10d0852c10c939018418c4cf44740348b z187 (by decide +kernel)
lemma z300 : V 1047583 205827 qa27 8 := trC 0x38d3872c134428a10f0890433464ce4484024853cb z184 (by decide +kernel)
lemma z301 : V 1048544 205984 qa27 8 := trC 0x38d2c738134428a28f2c91c32c64ce4084424853cb z184 (by decide +kernel)
lemma z302 : V 913248 74784 qa27 6 := trC 0x38b2c53423881842011474cc4064833c9 z109 (by decide +kernel)
lemma z303 : V 979997 140289 qa27 6 := trC 0x38b30534238830a0840810874cc4464833c9 z109 (by decide +kernel)
lemma z304 : V 31710 8322 qa27 6 := trC 0x38c30938334610a38704110b382305 z36 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z305 : V qn0 205987 qa27 10 := prove_submatASV (Q:=205987) (M:=qn0) (A:=qa27) (K:=10) (target:=205987) (ngoal:=842588) (m60:=qn35) (guard:=142971416741920) (binit:=156374952974433) (lanes:=[(913275,9),(980925,9),(1014750,9),(1047583,9),(1048544,9),(913248,7),(979997,7),(31710,7)]) (by decide +kernel) (bc z297 (bc z298 (bc z299 (bc z300 (bc z301 (bc z302 (bc z303 (bc z304 ball_nil)))))))) (by decide +kernel)
lemma z306 : V 3742476916544 13170151744 us4079 10 := trC 0xa0f6cd68c70e60b94524320260418198a3c8a074096c6a54852811893790 z305 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4079 : root 4079 := extension 4079 6 us4079 (fun w:Nat=>if w=63 then qn14 else if w=4032 then qn15 else if w=258048 then qn16 else if w=16515072 then qn17 else if w=qn8 then qn19 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(1512633994240,137707520000,7),(3593042206720,277293826048,7),(1443276824586,1099511660554,7),(1443511762968,1374658002968,7),(qn37,2476317212672,8),(3442516951424,1105954078976,7),(3625757900800,2199291822080,7),(3870106320896,3303103528960,7),(1512701119744,1512097054976,8),(3617033715712,1108101726208,7),(3621395808256,3311419949056,8),(qn37,3575828840448,8),(4239882633260,631361404936,10),(3742476916544,13170151744,10)]) (by decide +kernel) (bc z282 (bc z283 (bc z284 (bc z285 (bc z286 (bc z287 (bc z288 (bc z289 (bc z290 (bc z291 (bc z292 (bc z293 (bc z294 (bc z306 ball_nil)))))))))))))))
abbrev us4087:List Nat:=[qn14, qn15, qn16, qn18, qn19, qn9, qn10, qn11, qn12, qn13, qn2]
lemma z307 : V 893362782244 68720656384 us4087 7 := trC 0x9c95c8507906905084983442381 z10 (by decide +kernel)
lemma z308 : V 3042989121536 277029584896 us4087 7 := trC 0x9c94c8587986345404a437c2881 z10 (by decide +kernel)
lemma z309 : V 3034397057024 560493264896 us4087 7 := trC 0x9c34c25419863453c4a497c8847 z4 (by decide +kernel)
lemma z310 : V 3036545073152 837519704064 us4087 7 := trC 0x9c65445059833c1382a49847808 z122 (by decide +kernel)
lemma z311 : V 3045137137664 2478201372672 us4087 7 := trC 0x9c3582501989408387a46885804 z88 (by decide +kernel)
lemma z312 : V 2836830617618 2750930747410 us4087 7 := trC 0x9c64c4585a437c1882909887588 z122 (by decide +kernel)
lemma z313 : V 3122448678940 12890177560 us4087 9 := trC 0x9c954d50558198a3ce38640290b0cf087503a4c850808884 z266 (by decide +kernel)
lemma z314 : V 3075209363456 2199027580928 us4087 7 := trC 0x9c95c8587a468c5884983442401 z10 (by decide +kernel)
lemma z315 : V 893364379690 618475454474 us4087 8 := trC 0x9cc4c35c954698b3424483c590a341547 z71 (by decide +kernel)
lemma z316 : V 3077357379584 3025808785408 us4087 8 := trC 0x9c64c95cc58398434744a401a457c88cb882 z33 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4087 : root 4087 := extension 4087 6 us4087 (fun w:Nat=>if w=63 then qn14 else if w=4032 then qn15 else if w=258048 then qn16 else if w=qn7 then qn18 else if w=qn8 then qn19 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(893362782244,68720656384,7),(3042989121536,277029584896,7),(3034397057024,560493264896,7),(3036545073152,837519704064,7),(3045137137664,2478201372672,7),(2836830617618,2750930747410,7),(3122448678940,12890177560,9),(3075209363456,2199027580928,7),(893364379690,618475454474,8),(3077357379584,3025808785408,8)]) (by decide +kernel) (bc z307 (bc z308 (bc z309 (bc z310 (bc z311 (bc z312 (bc z313 (bc z314 (bc z315 (bc z316 ball_nil)))))))))))
abbrev us4091:List Nat:=[qn14, qn15, qn17, qn18, qn19, qn9, qn10, qn11, qn12, qn13, qn2]
lemma z317 : V 481036486948 68719608064 us4091 7 := trC 0x9893884479060859049439822c1 z10 (by decide +kernel)
lemma z318 : V 481036536880 137439084560 us4091 7 := trC 0x9894084479462852c4903282941 z10 (by decide +kernel)
lemma z319 : V 893358522388 274883149840 us4091 7 := trC 0x9833824019069859849c9508587 z4 (by decide +kernel)
lemma z320 : V 3036545073152 837519704064 us4091 7 := trC 0x9863843c59c3501542a49807848 z122 (by decide +kernel)
lemma z321 : V 481036503592 206158594056 us4091 7 := trC 0x9834423c19492c8247906905 z88 (by decide +kernel)
lemma z322 : V 893359054870 343602626578 us4091 8 := trC 0x98c3433894069cb4c250858590a4c1347584 z71 (by decide +kernel)
lemma z323 : V 893362249762 549755944962 us4091 7 := trC 0x9893484479c64c55c49039c1 z10 (by decide +kernel)
lemma z324 : V 893359587352 824637947928 us4091 7 := trC 0x9864043c59c35815429093c7408 z122 (by decide +kernel)
lemma z325 : V 3156816937020 12890308632 us4091 10 := trC 0x98f98d40c44e3cb905902144141a4a8088878c98469d45125915d3550 z305 (by decide +kernel)
lemma z326 : V 2594160443440 2199023386640 us4091 7 := trC 0x989408447a468858c4903882a41 z10 (by decide +kernel)
lemma z327 : V 1443948077106 343865950226 us4091 8 := trC 0x98234840544ba0364970674c90198740470a z232 (by decide +kernel)
lemma z328 : V qn37 3575828840448 us4091 8 := trC 0x98634940c443a0464770a741a457c888b8c2 z33 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4091 : root 4091 := extension 4091 6 us4091 (fun w:Nat=>if w=63 then qn14 else if w=4032 then qn15 else if w=16515072 then qn17 else if w=qn7 then qn18 else if w=qn8 then qn19 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(481036486948,68719608064,7),(481036536880,137439084560,7),(893358522388,274883149840,7),(3036545073152,837519704064,7),(481036503592,206158594056,7),(893359054870,343602626578,8),(893362249762,549755944962,7),(893359587352,824637947928,7),(3156816937020,12890308632,10),(2594160443440,2199023386640,7),(1443948077106,343865950226,8),(qn37,3575828840448,8)]) (by decide +kernel) (bc z317 (bc z318 (bc z319 (bc z320 (bc z321 (bc z322 (bc z323 (bc z324 (bc z325 (bc z326 (bc z327 (bc z328 ball_nil)))))))))))))
abbrev us4093:List Nat:=[qn14, qn16, qn17, qn18, qn19, qn9, qn10, qn11, qn12, qn13, qn2]
lemma z329 : V 481036486948 68719608064 us4093 7 := trC 0x9492c8947906905084983442381 z10 (by decide +kernel)
lemma z330 : V 481036378762 137438986250 us4093 7 := trC 0x9431c22419863453c49093c7 z4 (by decide +kernel)
lemma z331 : V 481036420372 274877907216 us4093 7 := trC 0x949288947986405384903402901 z10 (by decide +kernel)
lemma z332 : V 2411624137094 212600881410 us4093 7 := trC 0x9461c4205903041902a497c7808 z122 (by decide +kernel)
lemma z333 : V 481036553524 343597515024 us4093 8 := trC 0x9462c928c28390494710a28198544840b382 z28 (by decide +kernel)
lemma z334 : V 481036570168 412317024280 us4093 8 := trC 0x94c94328924690b2421080c598a4414073c4 z71 (by decide +kernel)
lemma z335 : V 1305770721670 1099511628034 us4093 7 := trC 0x949947a06645684903901 z10 (by decide +kernel)
lemma z336 : V 755919488276 206163673360 us4093 7 := trC 0x9462842059032019029c9587508 z122 (by decide +kernel)
lemma z337 : V 481036395406 206158463242 us4093 8 := trC 0x94224520b9833493c638c90194798a z232 (by decide +kernel)
lemma z338 : V 481036553524 481036468496 us4093 8 := trC 0x9462c928c28390494710a28198544840b382 z33 (by decide +kernel)
lemma z339 : V 2981787600473 2757373460569 us4093 9 := trC 0x94a906a4e9c228c10889058494b58784f54358900578d481 z224 (by decide +kernel)
lemma z340 : V 54 34 [7,9,18,36] 3 := trC 0x102144101 z41 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z341 : V 63 43 [7,9,18,36] 4 := prove_submatASV (Q:=43) (M:=63) (A:=[7,9,18,36]) (K:=4) (target:=43) (ngoal:=20) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(54,4)]) (by decide +kernel) (bc z340 ball_nil) (by decide +kernel)
lemma z342 : V 119 83 qa63 4 := trC 0x145186184 z341 (by decide +kernel)
lemma z343 : V 3536 2384 qa63 4 := trC 0x1c51861c42c2283201 z341 (by decide +kernel)
lemma z344 : V 3822 2122 qa63 6 := trC 0x1491c31862472c1284048282285 z45 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z345 : V 4095 2395 qa63 7 := prove_submatASV (Q:=2395) (M:=4095) (A:=qa63) (K:=7) (target:=2395) (ngoal:=1700) (m60:=qn1) (guard:=133152) (binit:=133282) (lanes:=[(119,5),(3536,5),(3822,7)]) (by decide +kernel) (bc z342 (bc z343 (bc z344 ball_nil))) (by decide +kernel)
lemma z346 : V 15855 9387 qa35 7 := trC 0x1862082072052ca34c30b309 z345 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z347 : V 4095 1617 [240,3840,273,546,1092] 6 := prove_submatASV (Q:=1617) (M:=4095) (A:=[240,3840,273,546,1092]) (K:=6) (target:=1617) (ngoal:=2478) (m60:=qn1) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z348 : V 913248 336928 qa35 6 := trC 0x2441822031413882c63472854cc40a48b3c9 z347 (by decide +kernel)
lemma z349 : V 1911 1061 qa69 6 := trC 0x109183107281244288102 z45 (by decide +kernel)
lemma z350 : V 65520 29728 qa69 6 := trC 0x10b1851422c91862433c730a384341 z102 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z351 : V 65535 29733 qa69 8 := prove_submatASV (Q:=29733) (M:=65535) (A:=qa69) (K:=8) (target:=29733) (ngoal:=35802) (m60:=qn23) (guard:=2080) (binit:=2145) (lanes:=[(1911,7),(65520,7)]) (by decide +kernel) (bc z349 (bc z350 ball_nil)) (by decide +kernel)
lemma z352 : V 1014750 467082 qa35 8 := trC 0x24818520724638c38934b30a3840413833824d040d48f44e z351 (by decide +kernel)
lemma z353 : V 754423 196771 qa35 7 := trC 0x24918c1c310704a1c11c44c840b4423c5 z99 (by decide +kernel)
lemma z354 : V 951229 393385 qa35 7 := trC 0x24924c1c31070ca1c11c44c848b4423c5 z99 (by decide +kernel)
lemma z355 : V 980896 402592 qa35 7 := trC 0x24924c1c338734a3012844c848b4423c5 z99 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z356 : V qn0 468139 qa35 10 := prove_submatASV (Q:=468139) (M:=qn0) (A:=qa35) (K:=10) (target:=468139) (ngoal:=580436) (m60:=qn30) (guard:=qn2) (binit:=37086697698) (lanes:=[(15855,8),(913248,7),(1014750,9),(754423,8),(951229,8),(980896,8)]) (by decide +kernel) (bc z346 (bc z348 (bc z352 (bc z353 (bc z354 (bc z355 ball_nil)))))) (by decide +kernel)
lemma z357 : V 2696165782479 15032422731 us4093 10 := trC 0x94a1c794994894698f34c3ce98d98b905a547d1853812790 z356 (by decide +kernel)
lemma z358 : V 1911 1617 qa74 5 := trC 0x45086004248289287082283281 z219 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z359 : V 4095 1617 qa74 6 := prove_submatASV (Q:=1617) (M:=4095) (A:=qa74) (K:=6) (target:=1617) (ngoal:=2478) (m60:=qn1) (guard:=32) (binit:=32) (lanes:=[(1911,6)]) (by decide +kernel) (bc z358 ball_nil) (by decide +kernel)
lemma z360 : V 507360 201760 qa15 6 := trC 0x1822041c314140a48c44b3c9486348307445 z359 (by decide +kernel)
lemma z361 : V 623200 65568 qa15 4 := trC 0x1842462424034c53c1 z20 (by decide +kernel)
lemma z362 : V 360811 65577 qa15 6 := trC 0x1854082060c34894843c7 z212 (by decide +kernel)
lemma z363 : V 642656 82976 qa15 6 := trC 0x1852c24082463834c92442813c7 z212 (by decide +kernel)
lemma z364 : V 1014750 217100 qa15 8 := trC 0x18b2c704f4033450cd48124c0483504c404a4c640e442 z105 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z365 : V qn0 218157 qa15 10 := prove_submatASV (Q:=218157) (M:=qn0) (A:=qa15) (K:=10) (target:=218157) (ngoal:=830418) (m60:=qn29) (guard:=qn5) (binit:=562968931) (lanes:=[(507360,7),(623200,5),(360811,7),(642656,7),(1014750,9)]) (by decide +kernel) (bc z360 (bc z361 (bc z362 (bc z363 (bc z364 ball_nil))))) (by decide +kernel)
lemma z366 : V 2741263113849 2207613358169 us4093 10 := trC 0x9472ca2892c8946a518d489385279090294594494398c84fa4e78d78b z365 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4093 : root 4093 := extension 4093 6 us4093 (fun w:Nat=>if w=63 then qn14 else if w=258048 then qn16 else if w=16515072 then qn17 else if w=qn7 then qn18 else if w=qn8 then qn19 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(481036486948,68719608064,7),(481036378762,137438986250,7),(481036420372,274877907216,7),(2411624137094,212600881410,7),(481036553524,343597515024,8),(481036570168,412317024280,8),(1305770721670,1099511628034,7),(755919488276,206163673360,7),(481036395406,206158463242,8),(481036553524,481036468496,8),(2981787600473,2757373460569,9),(2696165782479,15032422731,10),(2741263113849,2207613358169,10)]) (by decide +kernel) (bc z329 (bc z330 (bc z331 (bc z332 (bc z333 (bc z334 (bc z335 (bc z336 (bc z337 (bc z338 (bc z339 (bc z357 (bc z366 ball_nil))))))))))))))
abbrev us4094:List Nat:=[qn15, qn16, qn17, qn18, qn19, qn9, qn10, qn11, qn12, qn13, qn2]
lemma z367 : V 481036536880 137439084560 us4094 7 := trC 0x9091481079462c5284983442401 z10 (by decide +kernel)
lemma z368 : V 2418066588428 219043332360 us4094 7 := trC 0x906084085943201242a49807848 z122 (by decide +kernel)
lemma z369 : V 481036420372 274877907216 us4094 7 := trC 0x909088107986385404943902281 z10 (by decide +kernel)
lemma z370 : V 481036437016 412316893208 us4094 7 := trC 0x9031020c19492882479864053c4 z88 (by decide +kernel)
lemma z371 : V 2838978625556 2272042942480 us4094 7 := trC 0x906084a438018829c9507588 z122 (by decide +kernel)
lemma z372 : V 893363314726 893354377218 us4094 8 := trC 0x90608990c04398438744a3419c55085cb4c2 z33 (by decide +kernel)
lemma z373 : V 893362249762 549755944962 us4094 7 := trC 0x9091480479c65c54c4983442341 z10 (by decide +kernel)
lemma z374 : V 2978565588374 6447694098 us4094 9 := trC 0x90908d04504194a90e1c62829cb50f4c7583a4c8107c8884 z266 (by decide +kernel)
lemma z375 : V 3105264549900 81605459976 us4094 8 := trC 0x90c9839c9a4698b3825088050ca3c1547844 z71 (by decide +kernel)
lemma z376 : V 2823942569990 624918790146 us4094 7 := trC 0x9060840459c35014c2a498077c8 z122 (by decide +kernel)
lemma z377 : V 2594160443440 2199023386640 us4094 7 := trC 0x909148107a468c5884983442401 z10 (by decide +kernel)
lemma z378 : V 2410550395205 2272037699905 us4094 7 := trC 0x906084005a43801782949947948 z122 (by decide +kernel)
lemma z379 : V 3111708598290 345749061650 us4094 8 := trC 0x9069c9a4c9830444c77ca34158888b402 z33 (by decide +kernel)
lemma z380 : V 2978565588374 2961385193746 us4094 9 := trC 0x9019429c3a449451c64c77c894928a58b88c9cd94e50f810 z261 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4094 : root 4094 := extension 4094 6 us4094 (fun w:Nat=>if w=4032 then qn15 else if w=258048 then qn16 else if w=16515072 then qn17 else if w=qn7 then qn18 else if w=qn8 then qn19 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(481036536880,137439084560,7),(2418066588428,219043332360,7),(481036420372,274877907216,7),(481036437016,412316893208,7),(2838978625556,2272042942480,7),(893363314726,893354377218,8),(893362249762,549755944962,7),(2978565588374,6447694098,9),(3105264549900,81605459976,8),(2823942569990,624918790146,7),(2594160443440,2199023386640,7),(2410550395205,2272037699905,7),(3111708598290,345749061650,8),(2978565588374,2961385193746,9)]) (by decide +kernel) (bc z367 (bc z368 (bc z369 (bc z370 (bc z371 (bc z372 (bc z373 (bc z374 (bc z375 (bc z376 (bc z377 (bc z378 (bc z379 (bc z380 ball_nil)))))))))))))))
lemma z381 : V 56784 22592 qa6 7 := trC 0x2c32022811c61843c9308387 z4 (by decide +kernel)
lemma z382 : V 60942 27148 qa6 7 := trC 0x2c62842452832813c9387348 z122 (by decide +kernel)
lemma z383 : V 47883 14857 qa6 7 := trC 0x2c62042452033c9307348 z122 (by decide +kernel)
lemma z384 : V 4095 2637 qa6 8 := trC 0x2c220828524b20324918618c0c10c7244 z232 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z385 : V 65535 31309 qa6 10 := prove_submatASV (Q:=31309) (M:=65535) (A:=qa6) (K:=10) (target:=31309) (ngoal:=34226) (m60:=qn23) (guard:=8521760) (binit:=8792226) (lanes:=[(56784,8),(60942,8),(47883,8),(4095,9)]) (by decide +kernel) (bc z381 (bc z382 (bc z383 (bc z384 ball_nil)))) (by decide +kernel)
lemma z386 : V 32220241950 15037661210 (inpA 3063) 10 := trC 0x58c4c954b50a4083453c73863440413433428907cd84f80e z385 (by decide +kernel)
lemma sol3063 : root 3063 := killP (Ms:=32220241950) (Ks:=10) (by decide +kernel) z386
lemma z387 : V 236551 201731 qa51 7 := trC 0x2862c43050030413c9407448 z122 (by decide +kernel)
lemma z388 : V 913248 329504 qa51 8 := trC 0x28c3832893463cb4c240848534a3413c4 z71 (by decide +kernel)
lemma z389 : V 1799 773 qa64 4 := trC 0x204286242003005241 z30 (by decide +kernel)
lemma z390 : V 1904 848 qa64 4 := trC 0x204286242103185281 z30 (by decide +kernel)
lemma z391 : V 2992 912 qa64 4 := trC 0x2042c62421031c52c1 z30 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z392 : V 4095 981 qa64 8 := prove_submatASV (Q:=981) (M:=4095) (A:=qa64) (K:=8) (target:=981) (ngoal:=3114) (m60:=qn1) (guard:=133152) (binit:=145635) (lanes:=[(1799,5),(1904,5),(2992,5)]) (by decide +kernel) (bc z389 (bc z390 (bc z391 ball_nil))) (by decide +kernel)
lemma z393 : V 30653 5929 qa51 8 := trC 0x28938c34b30a104103102145308347306 z392 (by decide +kernel)
lemma z394 : V 15855 5419 qa51 8 := trC 0x28934b30a1411843431c2145346 z392 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z395 : V qn0 464683 qa51 11 := prove_submatASV (Q:=464683) (M:=qn0) (A:=qa51) (K:=11) (target:=464683) (ngoal:=583892) (m60:=qn29) (guard:=8521760) (binit:=9054371) (lanes:=[(236551,8),(913248,9),(30653,9),(15855,9)]) (by decide +kernel) (bc z387 (bc z388 (bc z393 (bc z394 ball_nil)))) (by decide +kernel)
lemma z396 : V 50478379055 15033864203 (inpA 4023) 11 := trC 0x48b5cf4cc54e50d14550644a5473c95c87908d47d1853812 z395 (by decide +kernel)
lemma sol4023 : root 4023 := killP (Ms:=50478379055) (Ks:=11) (by decide +kernel) z396
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z397 : V 63 39 [3,48,42] 4 := prove_submatASV (Q:=39) (M:=63) (A:=[3,48,42]) (K:=4) (target:=39) (ngoal:=24) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z398 : V 1563 1035 qa23 4 := trC 0xc3245244286 z397 (by decide +kernel)
lemma z399 : V 2600 2056 qa23 3 := trC 0xc21412442c3 z0 (by decide +kernel)
lemma z400 : V 3647 3083 qa23 6 := trC 0xc92480072c50842c3282281 z69 (by decide +kernel)
lemma z401 : V 4088 3400 qa23 6 := trC 0xc92481062852442832c2241 z69 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z402 : V 4095 3403 qa23 8 := prove_submatASV (Q:=3403) (M:=4095) (A:=qa23) (K:=8) (target:=3403) (ngoal:=692) (m60:=qn1) (guard:=8521760) (binit:=8788259) (lanes:=[(1563,5),(2600,4),(3647,7),(4088,7)]) (by decide +kernel) (bc z398 (bc z399 (bc z400 (bc z401 ball_nil)))) (by decide +kernel)
lemma z403 : V 236775 201763 qa52 8 := trC 0x1443ca28728540b2c82c644c309 z402 (by decide +kernel)
lemma z404 : V 24311 5667 qa52 8 := trC 0x1c918c24300424704a10128530804b382 z33 (by decide +kernel)
lemma z405 : V 885627 66091 qa52 8 := trC 0x14220818524b3c34894064cc0c740440a z232 (by decide +kernel)
lemma z406 : V 980896 144928 qa52 8 := trC 0x14220820524b3c34894464cc24134730438a z232 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z407 : V qn0 210475 qa52 11 := prove_submatASV (Q:=210475) (M:=qn0) (A:=qa52) (K:=11) (target:=210475) (ngoal:=838100) (m60:=qn30) (guard:=8521760) (binit:=9054370) (lanes:=[(236775,9),(24311,9),(885627,9),(980896,9)]) (by decide +kernel) (bc z403 (bc z404 (bc z405 (bc z406 ball_nil)))) (by decide +kernel)
lemma z408 : V 59070443575 6448091155 (inpA 4027) 11 := trC 0x30640938834744a7908938127d18d410430588b58e50d8cc5cf z407 (by decide +kernel)
lemma sol4027 : root 4027 := killP (Ms:=59070443575) (Ks:=11) (by decide +kernel) z408
lemma z409 : V 50466061295 15032553803 (inpA 4029) 11 := trC 0x18b2cf1cc24e20d14520644a4473c97908d47d1853812 z395 (by decide +kernel)
lemma sol4029 : root 4029 := killP (Ms:=50466061295) (Ks:=11) (by decide +kernel) z409
lemma z410 : V 60942 18950 qa9 7 := trC 0x2832c22413893c83472860c52c4 z88 (by decide +kernel)
lemma z411 : V 3549 2068 qa9 7 := trC 0x2892882c70860052c3002281 z10 (by decide +kernel)
lemma z412 : V 56784 18448 qa9 7 := trC 0x2892882c73863053c42c3302281 z10 (by decide +kernel)
lemma z413 : V 30576 16912 qa9 7 := trC 0x289288247386305344243302381 z10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z414 : V 65535 18966 qa9 10 := prove_submatASV (Q:=18966) (M:=65535) (A:=qa9) (K:=10) (target:=18966) (ngoal:=46569) (m60:=qn22) (guard:=8521760) (binit:=9054370) (lanes:=[(60942,8),(3549,8),(56784,8),(30576,8)]) (by decide +kernel) (bc z410 (bc z411 (bc z412 (bc z413 ball_nil)))) (by decide +kernel)
lemma z415 : V 1006882620 268599576 (inpA 3067) 10 := trC 0x40b38944c3ca70f68d7506ce407705448746703701744742 z414 (by decide +kernel)
lemma sol3067 : root 3067 := killP (Ms:=1006882620) (Ks:=10) (by decide +kernel) z415
lemma z416 : V 31146235712 12890444096 (inpA 3551) 10 := trC 0x84c24954b3ca8885455874068043c150338279058d48f58e z385 (by decide +kernel)
lemma sol3551 : root 3551 := killP (Ms:=31146235712) (Ks:=10) (by decide +kernel) z416
lemma z417 : V 24702185495 6447960083 (inpA 3807) 10 := trC 0x80c88978b7ca3884053073465045814834c249040d58f4ce z385 (by decide +kernel)
lemma sol3807 : root 3807 := killP (Ms:=24702185495) (Ks:=10) (by decide +kernel) z417
lemma z418 : V 58902405120 6716260352 (inpA 3039) 10 := trC 0x88b8c97cc80a70f74d65068e4074456887065835c14c4502 z414 (by decide +kernel)
lemma sol3039 : root 3039 := killP (Ms:=58902405120) (Ks:=10) (by decide +kernel) z418
lemma z419 : V 65431392000 13153501440 (inpA 3835) 10 := trC 0x38b40944c3ca40f40d45044e6877057486c68038818c4842 z414 (by decide +kernel)
lemma sol3835 : root 3835 := killP (Ms:=65431392000) (Ks:=10) (by decide +kernel) z419
lemma z420 : V 24702185495 6447960083 (inpA 3935) 10 := trC 0x7cc88978b80a3484053073860444014034024d058d48f50e z385 (by decide +kernel)
lemma sol3935 : root 3935 := killP (Ms:=24702185495) (Ks:=10) (by decide +kernel) z420
lemma z421 : V 460551 393989 qa53 7 := trC 0x86044005483441402289247288 z122 (by decide +kernel)
lemma z422 : V 458871 393269 qa53 7 := trC 0x86044005483441402189487448 z122 (by decide +kernel)
lemma z423 : V 61166 35372 qa53 8 := trC 0x8c38318928604b3423482450ca3c1347384 z71 (by decide +kernel)
lemma z424 : V 855517 264477 qa53 8 := trC 0x8918c48a0c11c41834c21c5406 z392 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z425 : V qn0 432957 qa53 11 := prove_submatASV (Q:=432957) (M:=qn0) (A:=qa53) (K:=11) (target:=432957) (ngoal:=615618) (m60:=qn35) (guard:=8521760) (binit:=9054435) (lanes:=[(460551,8),(458871,8),(61166,9),(855517,9)]) (by decide +kernel) (bc z421 (bc z422 (bc z423 (bc z424 ball_nil)))) (by decide +kernel)
lemma z426 : V 31632656221 13175619929 (inpA 3582) 11 := trC 0xc32476cf54b85310454871058c89410220668e50a81250560d849791 z425 (by decide +kernel)
lemma sol3582 : root 3582 := killP (Ms:=31632656221) (Ks:=11) (by decide +kernel) z426
lemma z427 : V 31138633565 12884939097 (inpA 3837) 10 := trC 0x20c38908b80a08840540788640430130378281080d40f84e z385 (by decide +kernel)
lemma sol3837 : root 3837 := killP (Ms:=31138633565) (Ks:=10) (by decide +kernel) z427
lemma z428 : V 14380470 5374226 (inpA 3838) 10 := trC 0x8b14904c10a14f04d1d008e1474450884065035c14c4582 z414 (by decide +kernel)
lemma sol3838 : root 3838 := killP (Ms:=14380470) (Ks:=10) (by decide +kernel) z428
lemma z429 : V 25087968727 6733168979 (inpA 3966) 11 := trC 0x431c764f4cb7d31044c871058c89420668e50a81288560d7c9791 z425 (by decide +kernel)
lemma sol3966 : root 3966 := killP (Ms:=25087968727) (Ks:=11) (by decide +kernel) z429
lemma z430 : V 31632773149 13175656473 (inpA 3831) 11 := trC 0x50338768f50b81358440871010c8945427066ce58a85280130560d809791 z425 (by decide +kernel)
lemma sol3831 : root 3831 := killP (Ms:=31632773149) (Ks:=11) (by decide +kernel) z430
lemma z431 : V 31146235712 12890444096 (inpA 3579) 10 := trC 0x3cc24954b84a40854558788630458148378239084d50f80e z385 (by decide +kernel)
lemma sol3579 : root 3579 := killP (Ms:=31146235712) (Ks:=10) (by decide +kernel) z431
lemma z432 : V 28791 24657 qa54 7 := trC 0x303342381389348307106304 z88 (by decide +kernel)
lemma z433 : V 30576 24912 qa54 7 := trC 0x303342381248287106284 z88 (by decide +kernel)
lemma z434 : V 47883 41225 qa54 7 := trC 0x3033423c12482c73c6345 z88 (by decide +kernel)
lemma z435 : V 56589 49417 qa54 7 := trC 0x3033823c12882c73c6305 z88 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z436 : V 65535 57689 qa54 10 := prove_submatASV (Q:=57689) (M:=65535) (A:=qa54) (K:=10) (target:=57689) (ngoal:=7846) (m60:=qn38) (guard:=8521760) (binit:=9054370) (lanes:=[(28791,8),(30576,8),(47883,8),(56589,8)]) (by decide +kernel) (bc z432 (bc z433 (bc z434 (bc z435 ball_nil)))) (by decide +kernel)
lemma z437 : V 16361779200 15050510336 (inpA 3999) 10 := trC 0x78d7ce80f85060964a68b6cc7817c28038444854c6507548 z436 (by decide +kernel)
lemma sol3999 : root 3999 := killP (Ms:=16361779200) (Ks:=10) (by decide +kernel) z437
lemma z438 : V 7576800 6329440 qa42 8 := trC 0x3c450a28714140554b2c854244658c309583 z402 (by decide +kernel)
lemma z439 : V 7569639 6324325 qa42 8 := trC 0x3c450a00714140554b04814244658c089443 z402 (by decide +kernel)
lemma z440 : V 913248 312416 qa42 8 := trC 0x3c64c940c4833c42474c128538840b342 z33 (by decide +kernel)
lemma z441 : V 507360 300128 qa42 8 := trC 0x3c644940c4833c41c71ca44128530840b342 z33 (by decide +kernel)
lemma z442 : V 31388672 4510720 qa42 8 := trC 0x3c24c844548b5036095865cc48138730434a z232 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z443 : V 33554431 6607981 qa42 12 := prove_submatASV (Q:=6607981) (M:=33554431) (A:=qa42) (K:=12) (target:=6607981) (ngoal:=26946450) (m60:=qn41) (guard:=qn5) (binit:=596523235) (lanes:=[(7576800,9),(7569639,9),(913248,9),(507360,9),(31388672,9)]) (by decide +kernel) (bc z438 (bc z439 (bc z440 (bc z441 (bc z442 ball_nil))))) (by decide +kernel)
lemma z444 : V 66521915261 13170282841 (inpA 4015) 12 := trC 0x61079518630b7548d92ca18544f71389830918440e69181630708244c6d28576c83038cd z443 (by decide +kernel)
lemma sol4015 : root 4015 := killP (Ms:=66521915261) (Ks:=12) (by decide +kernel) z444
lemma z445 : V 835596 294924 qa43 4 := trC 0x4c63c2485381 z30 (by decide +kernel)
lemma z446 : V 765963 237577 qa43 7 := trC 0xc60440053c33413024c9447408 z122 (by decide +kernel)
lemma z447 : V 45 12 qa65 3 := trC 0x82144143 z0 (by decide +kernel)
lemma z448 : V 3647 2574 qa65 6 := trC 0x820050881430c60092c1244287 z229 (by decide +kernel)
lemma z449 : V 438 278 qa17 4 := trC 0x842022031c1 z30 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z450 : V 511 342 qa17 6 := prove_submatASV (Q:=342) (M:=511) (A:=qa17) (K:=6) (target:=342) (ngoal:=169) (m60:=qn0) (guard:=32) (binit:=33) (lanes:=[(438,5)]) (by decide +kernel) (bc z449 ball_nil) (by decide +kernel)
lemma z451 : V 4039 2694 qa65 6 := trC 0x2061841c52c9247288 z450 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z452 : V 4095 2702 qa65 8 := prove_submatASV (Q:=2702) (M:=4095) (A:=qa65) (K:=8) (target:=2702) (ngoal:=1393) (m60:=qn20) (guard:=133152) (binit:=137316) (lanes:=[(45,4),(3647,7),(4039,7)]) (by decide +kernel) (bc z447 (bc z448 (bc z451 ball_nil))) (by decide +kernel)
lemma z453 : V 61166 42028 qa43 8 := trC 0xc31c62c93cc0c218528838b0c138424734a z452 (by decide +kernel)
lemma z454 : V 921326 394284 qa43 8 := trC 0xcc0c31c94c604b2424c84450ca0c1484 z71 (by decide +kernel)
lemma z455 : V 908557 361485 qa43 8 := trC 0xc94cb3ca4033024054c8487386 z392 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z456 : V qn0 500781 qa43 11 := prove_submatASV (Q:=500781) (M:=qn0) (A:=qa43) (K:=11) (target:=500781) (ngoal:=547794) (m60:=qn30) (guard:=qn5) (binit:=579479782) (lanes:=[(835596,5),(765963,8),(61166,9),(921326,9),(908557,9)]) (by decide +kernel) (bc z445 (bc z446 (bc z453 (bc z454 (bc z455 ball_nil))))) (by decide +kernel)
lemma z457 : V 32220243870 15037661466 (inpA 3070) 11 := trC 0x10428840c8945900412853497d188d28324758b85354f58234654a81250e z456 (by decide +kernel)
lemma sol3070 : root 3070 := killP (Ms:=32220243870) (Ks:=11) (by decide +kernel) z457
lemma z458 : V 986895 198149 qa36 7 := trC 0x4c948c4434060c744a0410444884424c5 z99 (by decide +kernel)
lemma z459 : V 1048320 214528 qa36 7 := trC 0x4cb4854084423cc3863093433ca4c43073c1 z107 (by decide +kernel)
lemma z460 : V 1044495 212997 qa36 7 := trC 0x4cb4854484023cc3863493030ca304407 z107 (by decide +kernel)
lemma z461 : V 975072 147584 qa36 7 := trC 0x4c94884474864454843c3382341 z10 (by decide +kernel)
lemma z462 : V 855504 66688 qa36 7 := trC 0x4c94884074864054042c32824c1 z10 (by decide +kernel)
lemma z463 : V 723899 197249 qa36 8 := trC 0x4c62c90cc1c340440700a10144544804b4c2 z28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z464 : V qn0 214661 qa36 11 := prove_submatASV (Q:=214661) (M:=qn0) (A:=qa36) (K:=11) (target:=214661) (ngoal:=833914) (m60:=qn35) (guard:=qn2) (binit:=37103745251) (lanes:=[(986895,8),(1048320,8),(1044495,8),(975072,8),(855504,8),(723899,9)]) (by decide +kernel) (bc z458 (bc z459 (bc z460 (bc z461 (bc z462 (bc z463 ball_nil)))))) (by decide +kernel)
lemma z465 : V 58902405174 6716260370 (inpA 2015) 11 := trC 0x8d47505cc1444487d164d8c904134581268e50a08238689370f58b6837c7 z464 (by decide +kernel)
lemma sol2015 : root 2015 := killP (Ms:=58902405174) (Ks:=11) (by decide +kernel) z465
lemma z466 : V 57996438966 6447825170 (inpA 2046) 11 := trC 0x1542d05cc8c444805144d1497c134535228e58a88288609388f50b803887 z464 (by decide +kernel)
lemma sol2046 : root 2046 := killP (Ms:=57996438966) (Ks:=11) (by decide +kernel) z466
lemma z467 : V 372064 74784 qa15 6 := trC 0x1852c24082063434894842813c7 z212 (by decide +kernel)
lemma z468 : V 236775 201763 qa15 7 := trC 0x1882c540b18930644c3074043ca z221 (by decide +kernel)
lemma z469 : V 473550 208906 qa15 7 := trC 0x1890434061c730a04144434b442485 z99 (by decide +kernel)
lemma z470 : V 623219 66083 qa15 7 := trC 0x1832421414094c83c7246244 z88 (by decide +kernel)
lemma z471 : V 23254 4610 qa15 7 := trC 0x1892470460850842c3302381 z10 (by decide +kernel)
lemma z472 : V 879424 74240 qa15 7 := trC 0x1891882474064854c42c3342381 z10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z473 : V qn0 210475 qa15 11 := prove_submatASV (Q:=210475) (M:=qn0) (A:=qa15) (K:=11) (target:=210475) (ngoal:=838100) (m60:=qn30) (guard:=qn2) (binit:=38177487076) (lanes:=[(372064,7),(236775,8),(473550,8),(623219,8),(23254,8),(879424,8)]) (by decide +kernel) (bc z467 (bc z468 (bc z469 (bc z470 (bc z471 (bc z472 ball_nil)))))) (by decide +kernel)
lemma z474 : V 59070443575 6448091155 (inpA 3963) 11 := trC 0x34740938844a3067d18938128d47901043058cc58e50d5cf88b z473 (by decide +kernel)
lemma sol3963 : root 3963 := killP (Ms:=59070443575) (Ks:=11) (by decide +kernel) z474
lemma z475 : V 642656 67104 qa37 6 := trC 0x2c51824083862434c92843813c7 z212 (by decide +kernel)
lemma z476 : V 236775 197795 qa37 7 := trC 0x2c818540b3092c644c4074443ca z221 (by decide +kernel)
lemma z477 : V 371723 74755 qa37 7 := trC 0x2c33422814094883c73460c5284 z88 (by decide +kernel)
lemma z478 : V 744150 197250 qa37 7 := trC 0x2cb18504840238c2461894c330a4044c7441 z107 (by decide +kernel)
lemma z479 : V 879424 74240 qa37 7 := trC 0x2c93883474064c54843432422c1 z10 (by decide +kernel)
lemma z480 : V 27482 8706 qa37 7 := trC 0x2c93883470463432422c1 z10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z481 : V qn0 206499 qa37 11 := prove_submatASV (Q:=206499) (M:=qn0) (A:=qa37) (K:=11) (target:=206499) (ngoal:=842076) (m60:=qn29) (guard:=qn2) (binit:=38177487076) (lanes:=[(642656,7),(236775,8),(371723,8),(744150,8),(879424,8),(27482,8)]) (by decide +kernel) (bc z475 (bc z476 (bc z477 (bc z478 (bc z479 (bc z480 ball_nil)))))) (by decide +kernel)
lemma z482 : V 66521915200 13170282816 (inpA 3823) 11 := trC 0x68c74f6cd70e60b2026852436041818118d485289379074784a7888096c6 z481 (by decide +kernel)
lemma sol3823 : root 3823 := killP (Ms:=66521915200) (Ks:=11) (by decide +kernel) z482
lemma z483 : V 65295 13829 qa6 7 := trC 0x2c92432860c700a0410443c830b342385 z99 (by decide +kernel)
lemma z484 : V 56784 5248 qa6 7 := trC 0x2c92c82872c62843c3302381 z10 (by decide +kernel)
lemma z485 : V 3003 641 qa6 7 := trC 0x2c92c82472c62c42c3002 z10 (by decide +kernel)
lemma z486 : V 61166 9860 qa6 8 := trC 0x2c60c93cc1c324404734a3c128538b z28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z487 : V 65535 13957 qa6 10 := prove_submatASV (Q:=13957) (M:=65535) (A:=qa6) (K:=10) (target:=13957) (ngoal:=51578) (m60:=qn23) (guard:=8521760) (binit:=8792226) (lanes:=[(65295,8),(56784,8),(3003,8),(61166,9)]) (by decide +kernel) (bc z483 (bc z484 (bc z485 (bc z486 ball_nil)))) (by decide +kernel)
lemma z488 : V 57996435510 6447824914 (inpA 2039) 10 := trC 0x5cc4c950a58b4483453864073840410823438d07cd80e88f z487 (by decide +kernel)
lemma sol2039 : root 2039 := killP (Ms:=57996435510) (Ks:=10) (by decide +kernel) z488
lemma z489 : V 119 83 qa70 4 := trC 0x4086103185181 z30 (by decide +kernel)
lemma z490 : V 221 89 qa70 4 := trC 0x40860021031851c1 z30 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z491 : V 4095 2395 qa70 7 := prove_submatASV (Q:=2395) (M:=4095) (A:=qa70) (K:=7) (target:=2395) (ngoal:=1700) (m60:=qn1) (guard:=2080) (binit:=2210) (lanes:=[(119,5),(221,5)]) (by decide +kernel) (bc z489 (bc z490 ball_nil)) (by decide +kernel)
lemma z492 : V 62415 37195 qa44 7 := trC 0x30938b34a3cc1853071c6348 z491 (by decide +kernel)
lemma z493 : V 1835463 1573187 qa44 7 := trC 0x60840451832011c24895074c8 z122 (by decide +kernel)
lemma z494 : V 10383399 1708035 qa44 8 := trC 0x300600904c30238544834b4815045c74ca z452 (by decide +kernel)
lemma z495 : V 162279 135491 qa44 8 := trC 0x600908c04318404700a1c130544838b342 z33 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z496 : V 4095 1231 qa26 7 := prove_submatASV (Q:=1231) (M:=4095) (A:=qa26) (K:=7) (target:=1231) (ngoal:=2864) (m60:=qn1) (guard:=32) (binit:=34) (lanes:=[(1563,5)]) (by decide +kernel) (bc z252 ball_nil) (by decide +kernel)
lemma z497 : V 30583 8983 qa22 7 := trC 0x30a10420738c20628934b345308 z496 (by decide +kernel)
lemma z498 : V 4095 2839 qa22 7 := trC 0xca0840471031cc0460491cb1c5 z496 (by decide +kernel)
def tc499:TreeB:=(.branch 560 (.branch 280 (.branch 120 (.branch 40 (.leaf (1652,4,[112,1092,1568])) (.branch 80 (.leaf (3292,5,[208,1092,3072,3208])) (.leaf (3341,4,[1028,2056,3328,3332])))) (.branch 200 (.branch 160 (.leaf (28788,5,[112,8224,16452,28704])) (.leaf (12339,4,[48,8226,8242,12288]))) (.branch 240 (.leaf (3084,3,[1028,3072,3080])) (.leaf (12336,3,[48,8224,12320]))))) (.branch 400 (.branch 320 (.leaf (1652,4,[84,112,1092,1568])) (.branch 360 (.leaf (28788,5,[8224,16452,28672,28676])) (.leaf (12336,3,[8224,12288])))) (.branch 480 (.branch 440 (.leaf (12339,4,[48,4113,12288])) (.leaf (3084,3,[2056,3072]))) (.branch 520 (.leaf (254,5,[34,68,170,240])) (.leaf (3292,5,[208,2184,2200,3072])))))) (.branch 840 (.branch 680 (.branch 600 (.leaf (21845,4,[80,85,1280,17476])) (.branch 640 (.leaf (30583,5,[85,112,10018,17476])) (.leaf (3341,4,[13,1028,2056])))) (.branch 760 (.branch 720 (.leaf (1652,5,[112,560,1568])) (.leaf (3326,6,[34,240,1092,1108,3072]))) (.branch 800 (.leaf (16468,3,[16384,16388,16452])) (.leaf (30068,6,[112,116,1280,8224,17476]))))) (.branch 960 (.branch 880 (.leaf (21845,4,[80,17476,20565,21760])) (.branch 920 (.leaf (28791,4,[112,16452,20565,28706])) (.leaf (3549,5,[208,1092,3464,3536])))) (.branch 1040 (.branch 1000 (.leaf (21844,5,[80,1280,17476,21760])) (.leaf (4080,4,[544,1632,1904,3840]))) (.branch 1080 (.leaf (30583,6,[112,10018,17476,26470,28672])) (.leaf (4095,5,[221,240,1092,3874,4010])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc499:treeOK 65535 11031 tc499=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z499 : V 65535 11031 qa22 9 := prove_submatASVX (Q:=11031) (M:=65535) (A:=qa22) (K:=9) (target:=11031) (ngoal:=54504) (m60:=qn38) (guard:=133152) (binit:=137316) (lanes:=[(12339,5),(30583,8),(4095,8)]) (speedPick (marker5 tc499) oc499) (by decide +kernel) (bc z250 (bc z497 (bc z498 ball_nil))) (by decide +kernel)
lemma z500 : V 15179385 2265177 qa44 9 := trC 0x1441031421852c828724648d5d058f54e48944c40b5ca z499 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z501 : V 16777215 3838299 qa44 12 := prove_submatASV (Q:=3838299) (M:=16777215) (A:=qa44) (K:=12) (target:=3838299) (ngoal:=12938916) (m60:=qn43) (guard:=qn5) (binit:=579746084) (lanes:=[(62415,8),(1835463,8),(10383399,9),(162279,9),(15179385,10)]) (by decide +kernel) (bc z492 (bc z493 (bc z494 (bc z495 (bc z500 ball_nil))))) (by decide +kernel)
lemma z502 : V 67645997055 15032553819 (inpA 4030) 12 := trC 0x7938d88158977d4856 z501 (by decide +kernel)
lemma sol4030 : root 4030 := killP (Ms:=67645997055) (Ks:=12) (by decide +kernel) z502
lemma z503 : V 947100 282636 qa38 6 := trC 0x1cc4463094c410138730b4854c2348 z97 (by decide +kernel)
lemma z504 : V 473536 266304 qa38 7 := trC 0x1c93063452c4443482401 z10 (by decide +kernel)
lemma z505 : V 1563 1546 qa28 4 := trC 0x104046282103005241 z215 (by decide +kernel)
lemma z506 : V 216 136 qa28 3 := trC 0x1041031c2181 z8 (by decide +kernel)
lemma z507 : V 511 394 qa28 6 := trC 0x1060441c50431821c9 z25 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z508 : V 4095 1930 qa28 8 := prove_submatASV (Q:=1930) (M:=4095) (A:=qa28) (K:=8) (target:=1930) (ngoal:=2165) (m60:=qn20) (guard:=133152) (binit:=137507) (lanes:=[(1563,5),(216,4),(511,7)]) (by decide +kernel) (bc z505 (bc z506 (bc z507 ball_nil))) (by decide +kernel)
lemma z509 : V 23091926 6312004 qa38 8 := trC 0x1c508258b30824630360c38918430154a607 z508 (by decide +kernel)
lemma z510 : V 14694862 6295628 qa38 8 := trC 0x1c530258b0882063435cc0c91845c154a307 z508 (by decide +kernel)
lemma z511 : V 27 10 qa28 3 := trC 0x104103 z8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z512 : V 511 225 qa50 5 := prove_submatASV (Q:=225) (M:=511) (A:=qa50) (K:=5) (target:=225) (ngoal:=286) (m60:=qn0) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z513 : V 4088 1800 qa28 5 := trC 0x1021430c11c52061842882c9247 z512 (by decide +kernel)
lemma z514 : V 511 270 qa28 6 := trC 0x1420c80c6203189181 z212 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z515 : V 4095 1806 qa28 8 := prove_submatASV (Q:=1806) (M:=4095) (A:=qa28) (K:=8) (target:=1806) (ngoal:=2289) (m60:=qn20) (guard:=133152) (binit:=137380) (lanes:=[(27,4),(4088,6),(511,7)]) (by decide +kernel) (bc z511 (bc z513 (bc z514 ball_nil))) (by decide +kernel)
lemma z516 : V 15139278 6553676 qa38 8 := trC 0x1c544808258b18440708154a2064894035cc z515 (by decide +kernel)
lemma z517 : V 12339 8211 qa39 4 := trC 0x144346103305 z215 (by decide +kernel)
lemma z518 : V 13104 8976 qa39 4 := trC 0x144346242103305201 z215 (by decide +kernel)
lemma z519 : V 28784 8208 qa39 4 := trC 0x144186102343385301 z20 (by decide +kernel)
def tc520:TreeB:=(.branch 640 (.branch 320 (.branch 160 (.branch 80 (.branch 40 (.leaf (3626,4,[10,1024,2056,3584])) (.leaf (14128,5,[1792,4368,5392,12288]))) (.branch 120 (.leaf (12347,5,[11,4113,4121,12288])) (.leaf (12336,3,[48,4112])))) (.branch 240 (.branch 200 (.leaf (3598,4,[1028,2056,3584])) (.leaf (3598,4,[14,1028,2056]))) (.branch 280 (.leaf (26214,4,[1536,17476,24576,24582])) (.leaf (12336,3,[8224,12288]))))) (.branch 480 (.branch 400 (.branch 360 (.leaf (24622,4,[8,14,16388,24576])) (.leaf (34858,4,[10,32768,34816,34824]))) (.branch 440 (.leaf (61166,6,[14,3584,17476,34952,57344])) (.leaf (47291,6,[11,4113,6161,34952,45056])))) (.branch 560 (.branch 520 (.leaf (30580,6,[1792,4368,4372,17476,28672])) (.leaf (3822,4,[14,1102,2184,3584]))) (.branch 600 (.leaf (61166,6,[3584,17476,34952,57344,57358])) (.leaf (13104,4,[48,4368,12288])))))) (.branch 960 (.branch 800 (.branch 720 (.branch 680 (.leaf (3822,4,[14,1092,3584,3720])) (.leaf (3822,5,[14,2184,3276,3584]))) (.branch 760 (.leaf (3822,5,[14,1092,3276,3584])) (.leaf (12339,4,[48,4113,12288])))) (.branch 880 (.branch 840 (.leaf (61166,6,[14,17476,34952,57344,60928])) (.leaf (12346,5,[4112,4120,4122,12288]))) (.branch 920 (.leaf (45243,6,[11,187,4113,32904])) (.leaf (30324,6,[1536,4112,17476,28672,28676]))))) (.branch 1120 (.branch 1040 (.branch 1000 (.leaf (28720,5,[16384,24608,28672])) (.leaf (47290,6,[10,4112,34952,45056,47104]))) (.branch 1080 (.leaf (65520,7,[3840,4368,21840,34944,61440])) (.leaf (30583,5,[4375,5905,17476,28672,28679])))) (.branch 1200 (.branch 1160 (.leaf (48059,5,[4379,6929,34952,45056,47872])) (.leaf (61680,5,[4112,16448,24672,61440]))) (.branch 1240 (.leaf (41019,5,[11,32793,40960,40977])) (.branch 1280 (.leaf (126,4,[8,14,68,84])) (.leaf (3760,4,[1024,2176,2192,3584]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc520:treeOK 65535 11031 tc520=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z520 : V 65535 11031 qa39 9 := prove_submatASVX (Q:=11031) (M:=65535) (A:=qa39) (K:=9) (target:=11031) (ngoal:=54504) (m60:=qn38) (guard:=133152) (binit:=149796) (lanes:=[(12339,5),(13104,5),(28784,5)]) (speedPick (marker5 tc520) oc520) (by decide +kernel) (bc z517 (bc z518 (bc z519 ball_nil))) (by decide +kernel)
lemma z521 : V 30439357 4215853 qa38 9 := trC 0x1c658e30a0822075cf58b0c33086105cc10430550d589 z520 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z522 : V 33554431 6607981 qa38 12 := prove_submatASV (Q:=6607981) (M:=33554431) (A:=qa38) (K:=12) (target:=6607981) (ngoal:=26946450) (m60:=qn41) (guard:=qn2) (binit:=37103745317) (lanes:=[(947100,7),(473536,8),(23091926,9),(14694862,9),(15139278,9),(30439357,10)]) (by decide +kernel) (bc z503 (bc z504 (bc z509 (bc z510 (bc z516 (bc z521 ball_nil)))))) (by decide +kernel)
lemma z523 : V 66521915261 13170282841 (inpA 3581) 12 := trC 0x2486d20c38573cd2ca7541458d96cf2076910c28166cc28971314489868e2868d07958cb z522 (by decide +kernel)
lemma sol3581 : root 3581 := killP (Ms:=66521915261) (Ks:=12) (by decide +kernel) z523
lemma z524 : V 54 34 qa66 3 := trC 0x102104141 z41 (by decide +kernel)
lemma z525 : V 432 160 qa66 3 := trC 0x1021c4141203 z41 (by decide +kernel)
lemma z526 : V 219 139 qa66 4 := trC 0x1c6044183 z341 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z527 : V 511 171 qa66 6 := prove_submatASV (Q:=171) (M:=511) (A:=qa66) (K:=6) (target:=171) (ngoal:=340) (m60:=qn0) (guard:=133152) (binit:=137378) (lanes:=[(54,4),(432,4),(219,5)]) (by decide +kernel) (bc z524 (bc z525 (bc z526 ball_nil))) (by decide +kernel)
lemma z528 : V 921102 264710 qa45 6 := trC 0x2854880822c64c90c3244447241 z527 (by decide +kernel)
lemma z529 : V 61166 18950 qa45 7 := trC 0x18b18538808238c3863c90c338a384347381 z107 (by decide +kernel)
lemma z530 : V 3549 2068 qa45 7 := trC 0x1891070860c50042832c2 z10 (by decide +kernel)
lemma z531 : V 855504 264208 qa45 7 := trC 0x1891074864c54042832c24c1 z10 (by decide +kernel)
lemma z532 : V 487543 282646 qa45 8 := trC 0x18548238b08844334c48918440130a407 z508 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z533 : V qn0 285206 qa45 11 := prove_submatASV (Q:=285206) (M:=qn0) (A:=qa45) (K:=11) (target:=285206) (ngoal:=763369) (m60:=qn35) (guard:=qn5) (binit:=579746020) (lanes:=[(921102,7),(61166,8),(3549,8),(855504,8),(487543,9)]) (by decide +kernel) (bc z528 (bc z529 (bc z530 (bc z531 (bc z532 ball_nil))))) (by decide +kernel)
lemma z534 : V 1022611260 273842456 (inpA 3069) 11 := trC 0x28740b71310358f2c844c7541445d020558969158150d2465ca6d25c254e z533 (by decide +kernel)
lemma sol3069 : root 3069 := killP (Ms:=1022611260) (Ks:=11) (by decide +kernel) z534
lemma z535 : V 52224 18432 qa40 3 := trC 0x2c22813c4383 z0 (by decide +kernel)
lemma z536 : V 39168 6144 qa40 3 := trC 0x2c22013c4303 z0 (by decide +kernel)
lemma z537 : V 56784 22544 qa40 7 := trC 0x2c32822011c61851843c9388307 z4 (by decide +kernel)
lemma z538 : V 978446 150022 qa40 8 := trC 0x4c33c90c64823884c5441347484 z71 (by decide +kernel)
lemma z539 : V 723899 199186 qa40 8 := trC 0xc31c94c61cb0021084054c7444 z71 (by decide +kernel)
lemma z540 : V 768779 203266 qa40 8 := trC 0xc33c94c63cb002308405347444 z71 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z541 : V qn0 219670 qa40 11 := prove_submatASV (Q:=219670) (M:=qn0) (A:=qa40) (K:=11) (target:=219670) (ngoal:=828905) (m60:=qn29) (guard:=qn2) (binit:=37086706151) (lanes:=[(52224,4),(39168,4),(56784,8),(978446,9),(723899,9),(768779,9)]) (by decide +kernel) (bc z535 (bc z536 (bc z537 (bc z538 (bc z539 (bc z540 ball_nil)))))) (by decide +kernel)
lemma z542 : V 64440487740 12890308888 (inpA 2043) 11 := trC 0x44c4488d45d014440b40789358f1035ca5c685254e5c258958581150d581 z541 (by decide +kernel)
lemma sol2043 : root 2043 := killP (Ms:=64440487740) (Ks:=11) (by decide +kernel) z542
lemma z543 : V 348160 266240 qa13 3 := trC 0x384303482401 z8 (by decide +kernel)
lemma z544 : V 489328 398640 qa13 7 := trC 0x38818528248b34924344c30730434140a z221 (by decide +kernel)
lemma z545 : V 908544 300288 qa13 7 := trC 0x3833c23014894c84072862c5484 z88 (by decide +kernel)
lemma z546 : V 61152 33824 qa13 7 := trC 0x3893483c72862452c43c3282341 z10 (by decide +kernel)
lemma z547 : V 975086 426028 qa13 8 := trC 0x38518848208b3c44c13ca34634944348c z515 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z548 : V qn0 431421 qa13 11 := prove_submatASV (Q:=431421) (M:=qn0) (A:=qa13) (K:=11) (target:=431421) (ngoal:=617154) (m60:=qn29) (guard:=qn5) (binit:=579746023) (lanes:=[(348160,4),(489328,8),(908544,8),(61152,8),(975086,9)]) (by decide +kernel) (bc z543 (bc z544 (bc z545 (bc z546 (bc z547 ball_nil))))) (by decide +kernel)
lemma z549 : V 31625172829 13170151769 (inpA 3567) 11 := trC 0x6cf2473cb8530c371070840c89410468e2066ca81210260d6c5609791 z548 (by decide +kernel)
lemma sol3567 : root 3567 := killP (Ms:=31625172829) (Ks:=11) (by decide +kernel) z549
lemma z550 : V 835584 294912 qa10 3 := trC 0x3c23814c4483 z0 (by decide +kernel)
lemma z551 : V 49344 32832 qa10 3 := trC 0x3c23811c4183 z0 (by decide +kernel)
lemma z552 : V 3264 2112 qa71 3 := trC 0x2c22811c4183 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z553 : V 63 37 [7,9,18] 3 := prove_submatASV (Q:=37) (M:=63) (A:=[7,9,18]) (K:=3) (target:=37) (ngoal:=26) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z554 : V 2827 2057 qa71 3 := trC 0x2c6245204203 z553 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z555 : V 4095 2125 qa71 7 := prove_submatASV (Q:=2125) (M:=4095) (A:=qa71) (K:=7) (target:=2125) (ngoal:=1970) (m60:=qn1) (guard:=2080) (binit:=2275) (lanes:=[(3264,4),(2827,4)]) (by decide +kernel) (bc z552 (bc z554 ball_nil)) (by decide +kernel)
lemma z556 : V 61695 32845 qa10 7 := trC 0x3cc34a30938b z555 (by decide +kernel)
lemma z557 : V 905424 360512 qa10 7 := trC 0x3c33023811c61844c9408487 z4 (by decide +kernel)
lemma z558 : V 978446 428556 qa10 8 := trC 0x3c44ca3c72c134544b0484c238648c089443 z402 (by decide +kernel)
lemma z559 : V 768779 231945 qa10 8 := trC 0x3c44ca2c73c130540b2083c234644c4c93c3 z402 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z560 : V qn0 494157 qa10 11 := prove_submatASV (Q:=494157) (M:=qn0) (A:=qa10) (K:=11) (target:=494157) (ngoal:=554418) (m60:=qn30) (guard:=qn2) (binit:=37086968295) (lanes:=[(835584,4),(49344,4),(61695,8),(905424,8),(978446,9),(768779,9)]) (by decide +kernel) (bc z550 (bc z551 (bc z556 (bc z557 (bc z558 (bc z559 ball_nil)))))) (by decide +kernel)
lemma z561 : V 32723558430 15306096666 (inpA 3055) 11 := trC 0x71040889458c10464d3457d188904168e38681250a0826cf70785354b683 z560 (by decide +kernel)
lemma sol3055 : root 3055 := killP (Ms:=32723558430) (Ks:=11) (by decide +kernel) z561
lemma z562 : V 45243 12418 qa6 6 := trC 0xc93c31c6007301104048342345 z45 (by decide +kernel)
lemma z563 : V 30471 13314 qa6 6 := trC 0x243286007041244308342385 z45 (by decide +kernel)
lemma z564 : V 61152 9344 qa6 7 := trC 0x2c92482872462452843c3342381 z10 (by decide +kernel)
lemma z565 : V 3822 1154 qa6 7 := trC 0x2c9248287246245284283281 z10 (by decide +kernel)
def tc566:TreeB:=(.branch 240 (.branch 120 (.branch 40 (.leaf (1542,3,[6,1028])) (.branch 80 (.leaf (41120,3,[160,8224])) (.leaf (170,3,[34,160])))) (.branch 160 (.leaf (21760,3,[17408,20480])) (.branch 200 (.leaf (61088,5,[160,8736,17408,57344])) (.leaf (48059,6,[176,4379,8738,45056]))))) (.branch 360 (.branch 280 (.leaf (41120,3,[8224,40960])) (.branch 320 (.leaf (26112,3,[8704,24576])) (.leaf (48059,7,[176,187,4369,8738,45056])))) (.branch 440 (.branch 400 (.leaf (56784,6,[208,3328,4368,17472])) (.leaf (65295,6,[15,4353,8706,47883,61440]))) (.branch 480 (.leaf (56720,5,[144,4368,17408,53248])) (.leaf (3758,5,[14,160,546,1028]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc566:treeOK 65535 13442 tc566=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z566 : V 65535 13442 qa6 10 := prove_submatASVX (Q:=13442) (M:=65535) (A:=qa6) (K:=10) (target:=13442) (ngoal:=52093) (m60:=qn36) (guard:=qn5) (binit:=579479779) (lanes:=[(45243,7),(30471,7),(61152,8),(3822,8),(56784,8)]) (speedPick (marker5 tc566) oc566) (by decide +kernel) (bc z562 (bc z563 (bc z564 (bc z565 (bc z484 ball_nil))))) (by decide +kernel)
lemma z567 : V 58888252800 6711017728 (inpA 2031) 10 := trC 0x74c64968a70b4483453864077444416427038d07cd80e88f z566 (by decide +kernel)
lemma sol2031 : root 2031 := killP (Ms:=58888252800) (Ks:=10) (by decide +kernel) z567
lemma z568 : V 906194358 268566802 (inpA 2045) 10 := trC 0x1c928a1cb44834540638774464170268341070d68f z566 (by decide +kernel)
lemma sol2045 : root 2045 := killP (Ms:=906194358) (Ks:=10) (by decide +kernel) z568
lemma z569 : V 27482 2320 qa41 7 := trC 0x1892482c6385344043382341 z10 (by decide +kernel)
lemma z570 : V 15855 6561 qa41 8 := trC 0x1852021cb1482060c30cc00934130a347 z508 (by decide +kernel)
lemma z571 : V 24311 6321 qa41 8 := trC 0x18524814224b2c438724130a38930330c z515 (by decide +kernel)
def tc572:TreeB:=(.branch 160 (.branch 80 (.branch 40 (.leaf (3168,3,[1056,3072])) (.leaf (3168,3,[96,1056]))) (.branch 120 (.leaf (18450,3,[18,16400])) (.leaf (18450,3,[16400,18432])))) (.branch 240 (.branch 200 (.leaf (11627,5,[352,1057,8459,11264])) (.leaf (27482,6,[26,8456,16912,26624]))) (.branch 280 (.leaf (11616,5,[1056,3168,11264])) (.branch 320 (.leaf (20083,6,[19,608,1057,16912])) (.leaf (11625,6,[9,1057,8457,11264,11273]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc572:treeOK 32767 6577 tc572=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z572 : V 32767 6577 qa41 10 := prove_submatASVX (Q:=6577) (M:=32767) (A:=qa41) (K:=10) (target:=6577) (ngoal:=26190) (m60:=72057594037927935) (guard:=133152) (binit:=137314) (lanes:=[(27482,8),(15855,9),(24311,9)]) (speedPick (marker5 tc572) oc572) (by decide +kernel) (bc z569 (bc z570 (bc z571 ball_nil))) (by decide +kernel)
lemma z573 : V 59070443520 6448091136 (inpA 3959) 10 := trC 0x4c75ca5894865087cc8cf88e78b80d8824454048018c3 z572 (by decide +kernel)
lemma sol3959 : root 3959 := killP (Ms:=59070443520) (Ks:=10) (by decide +kernel) z573
lemma z574 : V 61166 25284 qa9 8 := trC 0x28508238b1882c60c33cc18924424134a3c7 z508 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z575 : V 65535 25557 qa9 9 := prove_submatASV (Q:=25557) (M:=65535) (A:=qa9) (K:=9) (target:=25557) (ngoal:=39978) (m60:=qn23) (guard:=32) (binit:=32) (lanes:=[(61166,9)]) (by decide +kernel) (bc z574 ball_nil) (by decide +kernel)
lemma z576 : V 11983725 3168841 qa29 9 := trC 0x3cb0c354f24744c1445d044854a14250e20630948d545 z575 (by decide +kernel)
lemma z577 : V 3822 1700 qa75 7 := trC 0x1831c21411890c80c72862c5244 z88 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z578 : V 4095 1956 qa75 8 := prove_submatASV (Q:=1956) (M:=4095) (A:=qa75) (K:=8) (target:=1956) (ngoal:=2139) (m60:=qn20) (guard:=32) (binit:=32) (lanes:=[(3822,8)]) (by decide +kernel) (bc z577 ball_nil) (by decide +kernel)
lemma z579 : V 7989120 3752448 qa29 8 := trC 0x3c734540838624340128420254b4c958c50a z578 (by decide +kernel)
lemma z580 : V 124830 82458 qa29 8 := trC 0x3c734538840624338120428220b24c34a z578 (by decide +kernel)
lemma z581 : V 4088 1368 qa8 7 := trC 0x1c32021812892c8247106 z88 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z582 : V 4095 1375 qa8 8 := prove_submatASV (Q:=1375) (M:=4095) (A:=qa8) (K:=8) (target:=1375) (ngoal:=2720) (m60:=qn21) (guard:=32) (binit:=32) (lanes:=[(4088,8)]) (by decide +kernel) (bc z581 ball_nil) (by decide +kernel)
lemma z583 : V 56797 18781 qa9 8 := trC 0x28838b1850822c93cc3860c33c730a3c4 z582 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z584 : V 65535 26975 qa9 9 := prove_submatASV (Q:=26975) (M:=65535) (A:=qa9) (K:=9) (target:=26975) (ngoal:=38560) (m60:=qn22) (guard:=32) (binit:=32) (lanes:=[(56797,9)]) (by decide +kernel) (bc z583 ball_nil) (by decide +kernel)
lemma z585 : V 7190235 2691675 qa29 9 := trC 0x3cb24754f0c340c3c859010434a5864ce3094c548d z584 (by decide +kernel)
lemma z586 : V 219 83 [7,448,146,292] 4 := trC 0x1860021031c5 z215 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z587 : V 511 83 [7,448,146,292] 5 := prove_submatASV (Q:=83) (M:=511) (A:=[7,448,146,292]) (K:=5) (target:=83) (ngoal:=428) (m60:=qn0) (guard:=32) (binit:=32) (lanes:=[(219,5)]) (by decide +kernel) (bc z586 ball_nil) (by decide +kernel)
lemma z588 : V 14909496 2162712 qa29 5 := trC 0x3c45473c14465c9443405588402 z587 (by decide +kernel)
lemma z589 : V 219 139 [7,56,146,292] 4 := trC 0x1841860021c3 z215 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z590 : V 511 171 [7,56,146,292] 5 := prove_submatASV (Q:=171) (M:=511) (A:=[7,56,146,292]) (K:=5) (target:=171) (ngoal:=340) (m60:=qn0) (guard:=32) (binit:=32) (lanes:=[(219,5)]) (by decide +kernel) (bc z589 ball_nil) (by decide +kernel)
lemma z591 : V 233016 68120 qa29 5 := trC 0x3c70c12444491432c6408102285 z590 (by decide +kernel)
lemma z592 : V 119 53 [15,17,34,136] 4 := trC 0x184102 z215 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z593 : V 255 53 [15,17,34,136] 5 := prove_submatASV (Q:=53) (M:=255) (A:=[15,17,34,136]) (K:=5) (target:=53) (ngoal:=202) (m60:=65535) (guard:=32) (binit:=32) (lanes:=[(119,5)]) (by decide +kernel) (bc z592 ball_nil) (by decide +kernel)
lemma z594 : V 184365 20489 qa29 5 := trC 0x3c74483863050c3384382 z593 (by decide +kernel)
lemma z595 : V 11717376 3164672 qa29 5 := trC 0x3c75412444495c32c6388502445 z590 (by decide +kernel)
def tc596:TreeB:=(.branch 400 (.branch 200 (.branch 80 (.branch 40 (.leaf (2396160,3,[36864,266240])) (.leaf (2105350,3,[6,2097156]))) (.branch 120 (.leaf (11714604,5,[44,163880,8519712])) (.branch 160 (.leaf (2396160,3,[266240,2359296])) (.leaf (6391552,5,[1792,98304,4260864,6291712]))))) (.branch 280 (.branch 240 (.leaf (3640,4,[1040,2080,3584])) (.leaf (2396160,3,[2129920,2359296]))) (.branch 320 (.leaf (183084,6,[44,2816,16644,133152])) (.branch 360 (.leaf (99840,3,[66560,98304])) (.leaf (6391552,6,[1792,99840,4260864,6291712])))))) (.branch 600 (.branch 480 (.branch 440 (.leaf (14913024,6,[3584,4260864,8521728,14680064])) (.leaf (10784768,5,[8388608,10518528,10747904]))) (.branch 520 (.leaf (51500,6,[2304,2336,2348,16644])) (.branch 560 (.leaf (15179385,7,[3648,4260921,4529785,8521760,14942208])) (.leaf (2396168,5,[266240,2359296,2396160]))))) (.branch 720 (.branch 640 (.leaf (101944,6,[2080,3584,3640,3640,66576])) (.branch 680 (.leaf (6358784,4,[1792,4260864,6291712])) (.leaf (2396928,5,[266240,2359552,2360064,2396160])))) (.branch 760 (.leaf (6391552,6,[1792,4260864,6291712,6389760])) (.branch 800 (.leaf (4792320,3,[4259840,4718592])) (.leaf (10651948,6,[44,2304,8522016,10486020,10488068])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc596:treeOK 16777215 3758683 tc596=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z596 : V 16777215 3758683 qa29 12 := prove_submatASVX (Q:=3758683) (M:=16777215) (A:=qa29) (K:=12) (target:=3758683) (ngoal:=13018532) (m60:=11150372599265311570767859136324180752990207) (guard:=142971416741920) (binit:=169778556319970) (lanes:=[(11983725,10),(7989120,9),(124830,9),(7190235,10),(14909496,6),(233016,6),(184365,6),(11717376,6)]) (speedPick (marker5 tc596) oc596) (by decide +kernel) (bc z576 (bc z579 (bc z580 (bc z585 (bc z588 (bc z591 (bc z594 (bc z595 ball_nil)))))))) (by decide +kernel)
lemma z597 : V 67662508095 15038058523 (inpA 3575) 12 := trC 0x5505d24ce59148d50f8568d87d489779381584a8cc7c888b787809 z596 (by decide +kernel)
lemma sol3575 : root 3575 := killP (Ms:=67662508095) (Ks:=12) (by decide +kernel) z597
lemma z598 : V 14798 6404 qa41 6 := trC 0x1851c22082060c92c4301347 z212 (by decide +kernel)
def tc599:TreeB:=(.branch 600 (.branch 280 (.branch 120 (.branch 40 (.leaf (3168,3,[1056,3072])) (.branch 80 (.leaf (3168,3,[96,1056])) (.leaf (3075,3,[1025,3072])))) (.branch 200 (.branch 160 (.leaf (396,3,[12,264])) (.leaf (792,3,[24,528]))) (.branch 240 (.leaf (792,3,[24,264])) (.leaf (3075,3,[3,1025]))))) (.branch 440 (.branch 360 (.branch 320 (.leaf (5286,5,[6,1056,5120,5252])) (.leaf (11627,6,[11,1057,8459,11264]))) (.branch 400 (.leaf (11616,5,[1056,3168,11264])) (.leaf (3168,3,[2112,3072])))) (.branch 520 (.branch 480 (.leaf (11627,6,[11,363,1057,8456,11264])) (.leaf (5280,3,[1056,5120]))) (.branch 560 (.leaf (3171,5,[3,1057,3075])) (.leaf (924,5,[28,528,792])))))) (.branch 920 (.branch 760 (.branch 680 (.branch 640 (.leaf (29596,6,[28,8456,16912,28672])) (.leaf (5286,5,[1056,5120,5252,5280]))) (.branch 720 (.leaf (11627,6,[1057,8456,11264,11275])) (.leaf (20083,6,[19,627,1057,16912,19456])))) (.branch 840 (.branch 800 (.leaf (18450,3,[16400,18432])) (.leaf (7399,6,[1057,4228,7168,7392]))) (.branch 880 (.leaf (28539,7,[27,8456,16912,26425,27648])) (.leaf (20083,6,[19,1057,3171,19456]))))) (.branch 1080 (.branch 1000 (.branch 960 (.leaf (24311,6,[23,1057,16912,23575,23684])) (.leaf (13775,7,[15,1025,8456,13312,13444]))) (.branch 1040 (.leaf (11627,5,[352,1057,8459,11264])) (.leaf (29596,6,[28,8456,25368,28672])))) (.branch 1160 (.branch 1120 (.leaf (19323,6,[27,264,297,16912,18432])) (.leaf (24311,7,[23,1057,16912,23552,23684]))) (.branch 1200 (.leaf (20082,6,[18,16912,19026,19456])) (.leaf (11627,6,[11,1057,8456,11264,11275])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc599:treeOK 32767 6453 tc599=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z599 : V 32767 6453 qa41 10 := prove_submatASVX (Q:=6453) (M:=32767) (A:=qa41) (K:=10) (target:=6453) (ngoal:=26314) (m60:=72057594037927935) (guard:=2080) (binit:=2211) (lanes:=[(14798,7),(27482,8)]) (speedPick (marker5 tc599) oc599) (by decide +kernel) (bc z598 (bc z569 ball_nil)) (by decide +kernel)
lemma z600 : V 64340865024 11022798848 (inpA 3951) 10 := trC 0x64774a6c87096067cc8cf84d88e78b8824453c3404841 z599 (by decide +kernel)
lemma sol3951 : root 3951 := killP (Ms:=64340865024) (Ks:=10) (by decide +kernel) z600
lemma z601 : V 61166 26698 qa39 8 := trC 0x14524834b18434708138a3862c93433cc z515 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z602 : V 65535 26971 qa39 9 := prove_submatASV (Q:=26971) (M:=65535) (A:=qa39) (K:=9) (target:=26971) (ngoal:=38564) (m60:=qn23) (guard:=32) (binit:=32) (lanes:=[(61166,9)]) (by decide +kernel) (bc z601 ball_nil) (by decide +kernel)
lemma z603 : V 16220655 6586539 qa46 9 := trC 0x18620818520754e5d050d58f40a48c5c944b z602 (by decide +kernel)
lemma z604 : V 65295 26885 qa32 8 := trC 0x450c800208b3443c730138a3862c92c3 z515 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z605 : V 65535 26901 qa32 9 := prove_submatASV (Q:=26901) (M:=65535) (A:=qa32) (K:=9) (target:=26901) (ngoal:=38634) (m60:=qn23) (guard:=32) (binit:=32) (lanes:=[(65295,9)]) (by decide +kernel) (bc z604 ball_nil) (by decide +kernel)
lemma z606 : V 16236000 6587552 qa46 9 := trC 0x1822041c31412c634830728554e5d058f50d40a48c44b5c9 z605 (by decide +kernel)
lemma z607 : V 511 273 qa23 7 := trC 0xc9148107006085044 z10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z608 : V 4095 273 qa23 8 := prove_submatASV (Q:=273) (M:=4095) (A:=qa23) (K:=8) (target:=273) (ngoal:=3822) (m60:=134217727) (guard:=32) (binit:=32) (lanes:=[(511,8)]) (by decide +kernel) (bc z607 ball_nil) (by decide +kernel)
lemma z609 : V 744150 16514 qa46 8 := trC 0x18440a2c70411c544b3080824064cc389303 z608 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z610 : V 4095 1809 qa23 8 := prove_submatASV (Q:=1809) (M:=4095) (A:=qa23) (K:=8) (target:=1809) (ngoal:=2286) (m60:=qn1) (guard:=32) (binit:=32) (lanes:=[(511,8)]) (by decide +kernel) (bc z607 ball_nil) (by decide +kernel)
lemma z611 : V 23091926 6307970 qa46 8 := trC 0x1842c704154a54638910360c1c530830258b z610 (by decide +kernel)
lemma z612 : V 12291 8193 qa32 3 := trC 0x44003342301 z8 (by decide +kernel)
lemma z613 : V 61166 9344 qa32 6 := trC 0x4c14924334628138438b3c5 z36 (by decide +kernel)
lemma z614 : V 30471 9473 qa32 6 := trC 0x45242348086283389004381307 z212 (by decide +kernel)
lemma z615 : V 45243 8337 qa32 6 := trC 0x451423480c63433c9004307 z212 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z616 : V 65535 9617 qa32 9 := prove_submatASV (Q:=9617) (M:=65535) (A:=qa32) (K:=9) (target:=9617) (ngoal:=55918) (m60:=qn22) (guard:=8521760) (binit:=9054373) (lanes:=[(12291,4),(61166,7),(30471,7),(45243,7)]) (by decide +kernel) (bc z612 (bc z613 (bc z614 (bc z615 ball_nil)))) (by decide +kernel)
lemma z617 : V 1048560 153872 qa76 9 := trC 0x14224634a44e18328738b48f1c42c83cc4d010120530940d z616 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z618 : V qn0 153879 qa76 10 := prove_submatASV (Q:=153879) (M:=qn0) (A:=qa76) (K:=10) (target:=153879) (ngoal:=894696) (m60:=qn29) (guard:=32) (binit:=32) (lanes:=[(1048560,10)]) (by decide +kernel) (bc z617 ball_nil) (by decide +kernel)
lemma z619 : V 29224827 2409515 qa46 10 := trC 0x18640e2ca5522c84d038c61410420748f40b5d310320560d409511 z618 (by decide +kernel)
def tc620:TreeB:=(.branch 720 (.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (3145824,3,[1048608,3145728])) (.leaf (3145824,3,[96,1048608]))) (.branch 120 (.leaf (18450,3,[18,16400])) (.leaf (12976128,3,[393216,8650752])))) (.branch 240 (.branch 200 (.leaf (23091904,4,[22528,16794112,23072896])) (.leaf (23091904,4,[19008,22528,16794112]))) (.branch 280 (.leaf (23091904,5,[22528,4198528,16794112,23068672])) (.branch 320 (.leaf (198,3,[6,132])) (.leaf (214,5,[16,22,82])))))) (.branch 520 (.branch 440 (.branch 400 (.leaf (29197152,6,[352,1081376,8651008,17662464])) (.leaf (19948128,6,[24576,1048608,16794112,19922944]))) (.branch 480 (.leaf (19955808,5,[1081376,16809984,19955712])) (.leaf (24141559,6,[20083,1049655,1072183,16794128])))) (.branch 600 (.branch 560 (.leaf (3768947,6,[19,623120,1081377,3145728])) (.leaf (23091904,5,[4198528,16794112,23068672,23069376]))) (.branch 640 (.leaf (23092979,6,[1075,23552,16794128,23072896])) (.branch 680 (.leaf (4294,5,[4096,4228,4288])) (.leaf (8398,5,[14,8200,8332]))))))) (.branch 1080 (.branch 880 (.branch 800 (.branch 760 (.leaf (14123328,6,[360768,1081344,1540096,8651008])) (.leaf (19942992,7,[1049616,1068048,16794128,19922944]))) (.branch 840 (.leaf (27279360,3,[8404992,16793600])) (.leaf (3145952,5,[1048608,3145728,3145824])))) (.branch 960 (.branch 920 (.leaf (4217430,7,[22,16912,19026,22528])) (.leaf (20546163,6,[1081377,17400336,17400339,20546064]))) (.branch 1000 (.leaf (2097350,5,[6,132,198])) (.branch 1040 (.leaf (31710,6,[30,726,16912,31116])) (.leaf (744150,6,[22,6342,22528,742036])))))) (.branch 1240 (.branch 1160 (.branch 1120 (.leaf (20546163,6,[1081377,17400336,17400339,19922944])) (.leaf (3145824,3,[2097216,3145728]))) (.branch 1200 (.leaf (507375,6,[33839,277768,408972,492591])) (.leaf (14066688,5,[425984,1082368,8659968,13762560])))) (.branch 1320 (.branch 1280 (.leaf (24141559,6,[19008,23552,1049655,16794128,24121476])) (.leaf (14123328,6,[360768,1081344,1540096,8651008,13762560]))) (.branch 1360 (.leaf (385072,5,[16400,32816,98352,360448])) (.branch 1400 (.leaf (16220655,6,[360811,491520,8651016,15139264,15859844])) (.leaf (24871671,5,[99,1081377,17531415,24248452]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc620:treeOK 33554431 6603947 tc620=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z620 : V 33554431 6603947 qa46 12 := prove_submatASVX (Q:=6603947) (M:=33554431) (A:=qa46) (K:=12) (target:=6603947) (ngoal:=26950484) (m60:=22835963083295358096932575511191922182123945983) (guard:=qn5) (binit:=562968738) (lanes:=[(16220655,10),(16236000,10),(744150,9),(23091926,9),(29224827,11)]) (speedPick (marker5 tc620) oc620) (by decide +kernel) (bc z603 (bc z606 (bc z609 (bc z611 (bc z619 ball_nil))))) (by decide +kernel)
lemma z621 : V 59978776055 6727799123 (inpA 3965) 12 := trC 0x1c765134c7d634a75444f1458d920869268d81728971364e1448982868d068b795 z620 (by decide +kernel)
lemma sol3965 : root 3965 := killP (Ms:=59978776055) (Ks:=12) (by decide +kernel) z621
abbrev us4095:List Nat:=[qn14, qn15, qn16, qn17, qn18, qn19, qn9, qn10, qn11, qn12, qn13, qn2]
lemma z622 : V 2656437447296 148176535552 us4095 8 := trC 0x9441c12c32429883454473c6a4c7c98cb84a z57 (by decide +kernel)
lemma z623 : V 3047285153792 281325600768 us4095 8 := trC 0x9843414033829c84c5587506a4c7c988b80a z57 (by decide +kernel)
lemma z624 : V 3626848423936 2199308603392 us4095 8 := trC 0xa448818c3782988405447306a0c70974b60a z57 (by decide +kernel)
lemma z625 : V 1443813826602 1099511791626 us4095 8 := trC 0xa047416436c29081456c7a0698c44934b3ca z57 (by decide +kernel)
lemma z626 : V 2566243049494 281320357906 us4095 8 := trC 0x984381403342908405407346a4c80988b7ca z57 (by decide +kernel)
lemma z627 : V 893359054870 274883149842 us4095 8 := trC 0x9843813434029083454073469cc5094cb58a z57 (by decide +kernel)
lemma z628 : V 3068765315072 560493395968 us4095 8 := trC 0x9c44c15c35429883454473c6a4c7c98cb84a z57 (by decide +kernel)
lemma z629 : V 3076283371520 2199027847168 us4095 8 := trC 0xa448818c37829884054473069cc5895cb48a z57 (by decide +kernel)
lemma z630 : V 3619214761984 1110249209856 us4095 8 := trC 0xa046417436c29883454473c6a4c7c98cb84a z57 (by decide +kernel)
lemma z631 : V 816 528 qa3 3 := trC 0x202104241143 z41 (by decide +kernel)
lemma z632 : V 1285 1025 qa3 3 := trC 0x202004281 z41 (by decide +kernel)
lemma z633 : V 2448 2064 qa3 3 := trC 0x2021042c11c3 z41 (by decide +kernel)
lemma z634 : V 1911 1617 qa3 6 := trC 0x205008202246243284247241 z527 (by decide +kernel)
lemma z635 : V 3003 2585 qa3 6 := trC 0x2052080022462490032c42472c1 z527 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z636 : V 4095 3673 qa3 8 := prove_submatASV (Q:=3673) (M:=4095) (A:=qa3) (K:=8) (target:=3673) (ngoal:=422) (m60:=qn1) (guard:=qn5) (binit:=562448676) (lanes:=[(816,4),(1285,4),(2448,4),(1911,7),(3003,7)]) (by decide +kernel) (bc z631 (bc z632 (bc z633 (bc z634 (bc z635 ball_nil))))) (by decide +kernel)
lemma z637 : V 3038693089280 839667187712 us4095 8 := trC 0x9813423833c49c54c6507548a497ca80b84c z636 (by decide +kernel)
lemma z638 : V 893360119834 824637947930 us4095 8 := trC 0x9813424033c49c54c658754890934a9cb3cc z636 (by decide +kernel)
lemma z639 : V 3046211145728 2478201638912 us4095 8 := trC 0x981402383304a458868077889c958a50b48c z636 (by decide +kernel)
lemma z640 : V 3067691307008 2757369434112 us4095 8 := trC 0x9c15c2543484a458c684778898944a3cb30c z636 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z641 : V 4095 1939 qa3 6 := prove_submatASV (Q:=1939) (M:=4095) (A:=qa3) (K:=6) (target:=1939) (ngoal:=2156) (m60:=qn1) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z642 : V 24118007 7340579 qa16 6 := trC 0x1041451c724824650958b60c54a z641 (by decide +kernel)
lemma z643 : V 24141536 7345696 qa16 6 := trC 0x2812c338430214524824650954b60c58a z641 (by decide +kernel)
lemma z644 : V 365 269 qa12 4 := trC 0x1850c6004202003 z341 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z645 : V 511 271 qa12 5 := prove_submatASV (Q:=271) (M:=511) (A:=qa12) (K:=5) (target:=271) (ngoal:=240) (m60:=qn0) (guard:=32) (binit:=32) (lanes:=[(365,5)]) (by decide +kernel) (bc z644 ball_nil) (by decide +kernel)
lemma z646 : V 1911 1047 qa2 5 := trC 0x207104248145289286 z645 (by decide +kernel)
lemma z647 : V 219 83 qa12 4 := trC 0xc51860040021c3 z341 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z648 : V 511 83 qa12 5 := prove_submatASV (Q:=83) (M:=511) (A:=qa12) (K:=5) (target:=83) (ngoal:=428) (m60:=qn0) (guard:=32) (binit:=32) (lanes:=[(219,5)]) (by decide +kernel) (bc z647 ball_nil) (by decide +kernel)
lemma z649 : V 56589 5125 qa2 5 := trC 0x2043072c63c93c32853883c2 z648 (by decide +kernel)
lemma z650 : V 61695 12439 qa2 6 := trC 0x3013833c434230938b3cc34a z641 (by decide +kernel)
lemma z651 : V 45 33 [7,56,18,36] 3 := trC 0xc2004141 z41 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z652 : V 63 33 [7,56,18,36] 4 := prove_submatASV (Q:=33) (M:=63) (A:=[7,56,18,36]) (K:=4) (target:=33) (ngoal:=30) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(45,4)]) (by decide +kernel) (bc z651 ball_nil) (by decide +kernel)
lemma z653 : V 119 65 qa3 4 := trC 0x104145186 z652 (by decide +kernel)
lemma z654 : V 63 33 qa12 4 := trC 0x0 z652 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z655 : V 63 25 [3,12,48,42] 3 := prove_submatASV (Q:=25) (M:=63) (A:=[3,12,48,42]) (K:=3) (target:=25) (ngoal:=38) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z656 : V 365 97 qa12 3 := trC 0xc3185144142206 z655 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z657 : V 511 225 qa12 5 := prove_submatASV (Q:=225) (M:=511) (A:=qa12) (K:=5) (target:=225) (ngoal:=286) (m60:=qn0) (guard:=2080) (binit:=2144) (lanes:=[(63,5),(365,4)]) (by decide +kernel) (bc z654 (bc z656 ball_nil)) (by decide +kernel)
lemma z658 : V 1911 833 qa3 5 := trC 0x104207145248206289 z657 (by decide +kernel)
lemma z659 : V 3536 320 qa3 4 := trC 0x2012c22831041c5186 z652 (by decide +kernel)
lemma z660 : V 3549 329 qa3 5 := trC 0x1042012071c52c2206283289 z657 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z661 : V 4095 841 qa3 7 := prove_submatASV (Q:=841) (M:=4095) (A:=qa3) (K:=7) (target:=841) (ngoal:=3254) (m60:=qn1) (guard:=8521760) (binit:=8792162) (lanes:=[(119,5),(1911,6),(3536,5),(3549,6)]) (by decide +kernel) (bc z653 (bc z658 (bc z659 (bc z660 ball_nil)))) (by decide +kernel)
lemma z662 : V 65520 13456 qa2 7 := trC 0x2052462c82872012422c428330934a3cc38b z661 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z663 : V 65535 13463 qa2 8 := prove_submatASV (Q:=13463) (M:=65535) (A:=qa2) (K:=8) (target:=13463) (ngoal:=52072) (m60:=qn38) (guard:=8521760) (binit:=8525986) (lanes:=[(1911,6),(56589,6),(61695,7),(65520,8)]) (by decide +kernel) (bc z646 (bc z649 (bc z650 (bc z662 ball_nil)))) (by decide +kernel)
lemma z664 : V 29197179 3408427 qa16 8 := trC 0x3c950d1454cc61014424840a54e18648b5cf183607 z663 (by decide +kernel)
lemma z665 : V 31389600 5518880 qa16 8 := trC 0x3c950d2811454cc61038424844a58e50244648b5cf583607 z663 (by decide +kernel)
lemma z666 : V 61695 28819 qa2 6 := trC 0x30938b3cc34a z641 (by decide +kernel)
lemma z667 : V 65520 30096 qa2 6 := trC 0x2012432c428214730934b3cc38a z641 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z668 : V 4095 1427 qa3 7 := prove_submatASV (Q:=1427) (M:=4095) (A:=qa3) (K:=7) (target:=1427) (ngoal:=2668) (m60:=qn20) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z669 : V 4095 1427 qa2 7 := trC 0x0 z668 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z670 : V 65535 30099 qa2 8 := prove_submatASV (Q:=30099) (M:=65535) (A:=qa2) (K:=8) (target:=30099) (ngoal:=35436) (m60:=qn23) (guard:=133152) (binit:=133217) (lanes:=[(61695,7),(65520,7),(4095,8)]) (by decide +kernel) (bc z666 (bc z667 (bc z669 ball_nil))) (by decide +kernel)
lemma z671 : V 24141559 7345699 qa16 8 := trC 0x28950d14538c14461024838a54e18650b58f587 z670 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z672 : V 511 43 qa12 4 := prove_submatASV (Q:=43) (M:=511) (A:=qa12) (K:=4) (target:=43) (ngoal:=468) (m60:=qn0) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z673 : V 30471 1283 qa2 4 := trC 0x307204348245389286 z672 (by decide +kernel)
lemma z674 : V 45243 147 qa2 4 := trC 0x3071043481453c9346343 z672 (by decide +kernel)
lemma z675 : V 56784 1424 qa2 4 := trC 0x3071042013883052823c93862c3 z672 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z676 : V 65535 1427 qa2 8 := prove_submatASV (Q:=1427) (M:=65535) (A:=qa2) (K:=8) (target:=1427) (ngoal:=64108) (m60:=qn22) (guard:=8521760) (binit:=8534243) (lanes:=[(30471,5),(45243,5),(56784,5),(4095,8)]) (by decide +kernel) (bc z673 (bc z674 (bc z675 (bc z669 ball_nil)))) (by decide +kernel)
lemma z677 : V 777975 5667 qa16 8 := trC 0x3cd14528940e1862ca44f1c73cb4d02c844c444 z676 (by decide +kernel)
lemma z678 : V 28340091 3155499 qa16 8 := trC 0x28950150d14538c60415024838a54254e18654b5c360f547 z670 (by decide +kernel)
lemma z679 : V 30439357 5256745 qa16 8 := trC 0x950128d14514c60439024808a58228e08660b5c360f507 z670 (by decide +kernel)
lemma z680 : V 20565 16405 qa2 4 := trC 0x305306004382183181 z341 (by decide +kernel)
lemma z681 : V 21840 17680 qa2 4 := trC 0x305306204382183281 z341 (by decide +kernel)
lemma z682 : V 4095 1431 qa2 6 := trC 0x2012432c4282147 z641 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z683 : V 65535 17815 qa2 8 := prove_submatASV (Q:=17815) (M:=65535) (A:=qa2) (K:=8) (target:=17815) (ngoal:=47720) (m60:=qn38) (guard:=133152) (binit:=137443) (lanes:=[(20565,5),(21840,5),(4095,7)]) (by decide +kernel) (bc z680 (bc z681 (bc z682 ball_nil))) (by decide +kernel)
lemma z684 : V 913275 271915 qa16 8 := trC 0x3cd28914540e2ca1864d038c38818448f40b407403 z683 (by decide +kernel)
lemma z685 : V 980925 276009 qa16 8 := trC 0x3cd00914528144e08a1c63c24d01cc08838448f48b487443 z683 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z686 : V 4095 1871 qa55 5 := prove_submatASV (Q:=1871) (M:=4095) (A:=qa55) (K:=5) (target:=1871) (ngoal:=2224) (m60:=qn21) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z687 : V 48059 14619 qa2 5 := trC 0x10420730a14530834b3062c93cc303 z686 (by decide +kernel)
lemma z688 : V 56797 23833 qa2 5 := trC 0x10400730a20120508838b3820863cc3c3 z686 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z689 : V 511 331 qa12 4 := prove_submatASV (Q:=331) (M:=511) (A:=qa12) (K:=4) (target:=331) (ngoal:=180) (m60:=qn0) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z690 : V 1911 1299 qa3 4 := trC 0x104207145248206289 z689 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z691 : V 4095 3355 qa3 6 := prove_submatASV (Q:=3355) (M:=4095) (A:=qa3) (K:=6) (target:=3355) (ngoal:=740) (m60:=qn1) (guard:=32) (binit:=33) (lanes:=[(1911,5)]) (by decide +kernel) (bc z690 ball_nil) (by decide +kernel)
lemma z692 : V 4095 3355 qa2 6 := trC 0x0 z691 (by decide +kernel)
lemma z693 : V 61695 28699 qa2 6 := trC 0x1c60c230938b3ca34c z691 (by decide +kernel)
lemma z694 : V 65520 32016 qa2 6 := trC 0x1471c62012432c228430934b3ca38c z691 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z695 : V 65535 32027 qa2 8 := prove_submatASV (Q:=32027) (M:=65535) (A:=qa2) (K:=8) (target:=32027) (ngoal:=33508) (m60:=qn22) (guard:=qn5) (binit:=562436258) (lanes:=[(48059,6),(56797,6),(4095,7),(61695,7),(65520,7)]) (by decide +kernel) (bc z687 (bc z688 (bc z692 (bc z693 (bc z694 ball_nil))))) (by decide +kernel)
lemma z696 : V 15744495 7353387 qa16 8 := trC 0x14528950d1862ca54e1c750b58f50854c5d0 z695 (by decide +kernel)
lemma z697 : V 365 101 qa12 4 := trC 0xc5186004182203201 z341 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z698 : V 511 229 qa12 5 := prove_submatASV (Q:=229) (M:=511) (A:=qa12) (K:=5) (target:=229) (ngoal:=282) (m60:=qn0) (guard:=32) (binit:=32) (lanes:=[(365,5)]) (by decide +kernel) (bc z697 ball_nil) (by decide +kernel)
lemma z699 : V 48048 14480 qa2 5 := trC 0x2041013072451423482c63433c9 z698 (by decide +kernel)
lemma z700 : V 2885 773 qa55 4 := trC 0x1852460042022c32c1 z341 (by decide +kernel)
lemma z701 : V 2920 808 qa55 4 := trC 0x1852462022c3241 z341 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z702 : V 4095 1839 qa55 6 := prove_submatASV (Q:=1839) (M:=4095) (A:=qa55) (K:=6) (target:=1839) (ngoal:=2256) (m60:=qn21) (guard:=2080) (binit:=2145) (lanes:=[(2885,5),(2920,5)]) (by decide +kernel) (bc z700 (bc z701 ball_nil)) (by decide +kernel)
lemma z703 : V 48059 14491 qa2 6 := trC 0x20710430a30814534b2c93063cc303 z702 (by decide +kernel)
lemma z704 : V 56589 22537 qa2 5 := trC 0x2043072850823882c62033c9 z698 (by decide +kernel)
lemma z705 : V 56797 22745 qa2 6 := trC 0x20700430a10128808538b2022c90863cc383 z702 (by decide +kernel)
lemma z706 : V 1911 83 qa3 4 := trC 0x207104248145289286 z672 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z707 : V 4095 2267 qa3 5 := prove_submatASV (Q:=2267) (M:=4095) (A:=qa3) (K:=5) (target:=2267) (ngoal:=1828) (m60:=qn1) (guard:=32) (binit:=32) (lanes:=[(1911,5)]) (by decide +kernel) (bc z706 ball_nil) (by decide +kernel)
lemma z708 : V 4095 2267 qa2 5 := trC 0x0 z707 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z709 : V 65535 30939 qa2 8 := prove_submatASV (Q:=30939) (M:=65535) (A:=qa2) (K:=8) (target:=30939) (ngoal:=34596) (m60:=qn22) (guard:=qn5) (binit:=579217506) (lanes:=[(48048,6),(48059,7),(56589,6),(56797,7),(4095,6)]) (by decide +kernel) (bc z699 (bc z703 (bc z704 (bc z705 (bc z708 ball_nil))))) (by decide +kernel)
lemma z710 : V 16235535 7615499 qa16 8 := trC 0x3c928550d40a2c654e44b50758f48c5485d0 z709 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z711 : V 33554431 7616043 qa16 11 := prove_submatASV (Q:=7616043) (M:=33554431) (A:=qa16) (K:=11) (target:=7616043) (ngoal:=25938388) (m60:=qn41) (guard:=2398662340505216616480) (binit:=2548578736786792655140) (lanes:=[(24118007,7),(24141536,7),(29197179,9),(31389600,9),(24141559,9),(777975,9),(28340091,9),(30439357,9),(913275,9),(980925,9),(15744495,9),(16235535,9)]) (by decide +kernel) (bc z642 (bc z643 (bc z664 (bc z665 (bc z671 (bc z677 (bc z678 (bc z679 (bc z684 (bc z685 (bc z696 (bc z710 ball_nil)))))))))))) (by decide +kernel)
lemma z712 : V 4250790486070 3099092713490 us4095 11 := trC 0xa109cb901a559867545cf9858d944a65174c7d6347692a4d8175c871380e984898649 z711 (by decide +kernel)
lemma z713 : V 3287811845558 3098824278290 us4095 11 := trC 0x9509cba419159862d45cf8c599944a1d17c27d63479d258d8838d721390e804898889 z711 (by decide +kernel)
lemma z714 : V 913248 353568 qa47 6 := trC 0x2012431841424854c74083c634938b38a z641 (by decide +kernel)
lemma z715 : V 980896 419104 qa47 6 := trC 0x2012431c41424854c74483c634938b30c38a z641 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z716 : V 511 429 qa7 4 := prove_submatASV (Q:=429) (M:=511) (A:=qa7) (K:=4) (target:=429) (ngoal:=82) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z717 : V 3003 2713 qa1 4 := trC 0xc31c62c91c52482442c7 z716 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z718 : V 4095 3741 qa1 6 := prove_submatASV (Q:=3741) (M:=4095) (A:=qa1) (K:=6) (target:=3741) (ngoal:=354) (m60:=qn21) (guard:=32) (binit:=33) (lanes:=[(3003,5)]) (by decide +kernel) (bc z717 ball_nil) (by decide +kernel)
lemma z719 : V 492015 459053 qa47 6 := trC 0x20818620720548c40a44b3c9 z718 (by decide +kernel)
lemma z720 : V 3822 3142 qa72 4 := trC 0x1842870811452482462c9283 z689 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z721 : V 511 294 qa7 3 := prove_submatASV (Q:=294) (M:=511) (A:=qa7) (K:=3) (target:=294) (ngoal:=217) (m60:=qn0) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z722 : V 1911 1094 qa72 3 := trC 0x186289104287285248 z721 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z723 : V 4095 3142 qa72 6 := prove_submatASV (Q:=3142) (M:=4095) (A:=qa72) (K:=6) (target:=3142) (ngoal:=953) (m60:=qn1) (guard:=2080) (binit:=2209) (lanes:=[(3822,5),(1911,4)]) (by decide +kernel) (bc z720 (bc z722 ball_nil)) (by decide +kernel)
lemma z724 : V 31710 24844 qa47 6 := trC 0x2072052482460c304120420234b2c938c30a z723 (by decide +kernel)
lemma z725 : V 28539 11049 qa56 6 := trC 0xc11030443453872c828624b38c z641 (by decide +kernel)
lemma z726 : V 31710 15116 qa56 6 := trC 0xc10431042052482463492cb38c30a z641 (by decide +kernel)
lemma z727 : V 15855 14637 qa56 6 := trC 0x20818620720534c34a30b309 z718 (by decide +kernel)
lemma z728 : V 30653 13101 qa56 6 := trC 0x34838628730530200320c38b349 z718 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z729 : V 32767 15149 qa56 8 := prove_submatASV (Q:=15149) (M:=32767) (A:=qa56) (K:=8) (target:=15149) (ngoal:=17618) (m60:=18014398509481983) (guard:=8521760) (binit:=8788065) (lanes:=[(28539,7),(31710,7),(15855,7),(30653,7)]) (by decide +kernel) (bc z725 (bc z726 (bc z727 (bc z728 ball_nil)))) (by decide +kernel)
lemma z730 : V 1047583 484365 qa47 8 := trC 0x3492c738a30828648e40c4cf44d3cb z729 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z731 : V qn0 484653 qa47 9 := prove_submatASV (Q:=484653) (M:=qn0) (A:=qa47) (K:=9) (target:=484653) (ngoal:=563922) (m60:=qn29) (guard:=qn5) (binit:=545925282) (lanes:=[(913248,7),(980896,7),(492015,7),(31710,7),(1047583,9)]) (by decide +kernel) (bc z714 (bc z715 (bc z719 (bc z724 (bc z730 ball_nil))))) (by decide +kernel)
lemma z732 : V 8255455 3773005 qa18 9 := trC 0x2491c728a2882863ce3cc40f40d40b5534d1594512550 z731 (by decide +kernel)
lemma z733 : V 12516335 3709517 qa18 9 := trC 0x3c934744a38830630544e38c3cd44b5534d15d4512550 z731 (by decide +kernel)
lemma z734 : V 241338 100872 qa18 6 := trC 0xc70450482430412842c23cb34940c44a z723 (by decide +kernel)
lemma z735 : V 506895 209925 qa48 6 := trC 0x810c30444454874083c630934b34a z641 (by decide +kernel)
lemma z736 : V 754423 197285 qa48 6 := trC 0x811030441024454c74083c640924b4cc3ca z641 (by decide +kernel)
lemma z737 : V 31710 12932 qa48 6 := trC 0x870450c80460c30c120424230b2c934c38a z723 (by decide +kernel)
lemma z738 : V 984030 197252 qa48 6 := trC 0x870c50480c604320104424244b48940c4ca z723 (by decide +kernel)
lemma z739 : V 1014720 209536 qa48 7 := trC 0x1c11832042423052c734838644940b48c4ca z668 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z740 : V qn0 210597 qa48 9 := prove_submatASV (Q:=210597) (M:=qn0) (A:=qa48) (K:=9) (target:=210597) (ngoal:=837978) (m60:=qn30) (guard:=qn5) (binit:=562702498) (lanes:=[(506895,7),(754423,7),(31710,7),(984030,7),(1014720,8)]) (by decide +kernel) (bc z735 (bc z736 (bc z737 (bc z738 (bc z739 ball_nil))))) (by decide +kernel)
lemma z741 : V 15711995 2726473 qa18 9 := trC 0xc31041455525935d45d15902482892ca2c72c658d5ce54f5cc58b z740 (by decide +kernel)
lemma z742 : V 15445632 2722304 qa18 7 := trC 0x2411c32842c23c53474084465494cb58c5ca z668 (by decide +kernel)
lemma z743 : V 249660 100876 qa18 7 := trC 0xc11031441022452872c82063c940b44c38a z668 (by decide +kernel)
lemma z744 : V 15978240 3246592 qa18 7 := trC 0x2412032842c23c538740844654950b58c5ca z668 (by decide +kernel)
lemma z745 : V 8253471 3772429 qa18 8 := trC 0x3c934740a38830654e4cc58f50d48b z729 (by decide +kernel)
lemma z746 : V 12323823 3672653 qa18 8 := trC 0x1452491c72ca2c82c654e4cc5cf50d48b z729 (by decide +kernel)
lemma z747 : V 23254 6790 qa67 4 := trC 0x3061c91023852483812c4 z716 (by decide +kernel)
lemma z748 : V 24311 7814 qa67 6 := trC 0x811041c514724830938c38a z641 (by decide +kernel)
lemma z749 : V 30653 5764 qa67 6 := trC 0x870c50080c600320124230b34930c38a z723 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z750 : V 32767 7814 qa67 8 := prove_submatASV (Q:=7814) (M:=32767) (A:=qa67) (K:=8) (target:=7814) (ngoal:=24953) (m60:=72057594037927935) (guard:=133152) (binit:=137315) (lanes:=[(23254,5),(24311,7),(30653,7)]) (by decide +kernel) (bc z747 (bc z748 (bc z749 ball_nil))) (by decide +kernel)
lemma z751 : V 16256958 3672588 qa18 8 := trC 0xc31040411451422482892462ca28754d58e4cb5cf50c z750 (by decide +kernel)
lemma z752 : V 16506942 3768332 qa18 8 := trC 0xc31440411423c844934640a38754d5ce4cb58f50c z750 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z753 : V 16777215 3775053 qa18 11 := prove_submatASV (Q:=3775053) (M:=16777215) (A:=qa18) (K:=11) (target:=3775053) (ngoal:=13002162) (m60:=qn43) (guard:=37479099070394009632) (binit:=39821542832103376993) (lanes:=[(8255455,10),(12516335,10),(241338,7),(15711995,10),(15445632,8),(249660,8),(15978240,8),(8253471,9),(12323823,9),(16256958,9),(16506942,9)]) (by decide +kernel) (bc z732 (bc z733 (bc z734 (bc z741 (bc z742 (bc z743 (bc z744 (bc z745 (bc z746 (bc z751 (bc z752 ball_nil))))))))))) (by decide +kernel)
lemma z754 : V 3770830519744 3717579542848 us4095 11 := trC 0x9441c22852c620318198a34840b44c389307a1064e71175268f60da567d48978d8815793 z753 (by decide +kernel)
lemma z755 : V 390 132 qa7 3 := trC 0x2020841c1203 z41 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z756 : V 511 141 qa7 5 := prove_submatASV (Q:=141) (M:=511) (A:=qa7) (K:=5) (target:=141) (ngoal:=370) (m60:=qn0) (guard:=32) (binit:=33) (lanes:=[(390,4)]) (by decide +kernel) (bc z755 ball_nil) (by decide +kernel)
lemma z757 : V 47883 8457 qa4 5 := trC 0x2c63c90c32453483c4307 z756 (by decide +kernel)
lemma z758 : V 3822 1068 qa4 5 := trC 0x2c61c90c32452c8284281 z756 (by decide +kernel)
lemma z759 : V 54 20 [7,56,9,18] 3 := trC 0x142084101143 z41 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z760 : V 63 29 [7,56,9,18] 4 := prove_submatASV (Q:=29) (M:=63) (A:=[7,56,9,18]) (K:=4) (target:=29) (ngoal:=34) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(54,4)]) (by decide +kernel) (bc z759 ball_nil) (by decide +kernel)
lemma z761 : V 187 57 qa1 4 := trC 0xc31c61c51c4 z760 (by decide +kernel)
lemma z762 : V 63 29 qa7 4 := trC 0x0 z760 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z763 : V 63 22 [3,12,48,21] 3 := prove_submatASV (Q:=22) (M:=63) (A:=[3,12,48,21]) (K:=3) (target:=22) (ngoal:=41) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z764 : V 438 148 qa7 3 := trC 0x1442060821031c51c1 z763 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z765 : V 511 157 qa7 5 := prove_submatASV (Q:=157) (M:=511) (A:=qa7) (K:=5) (target:=157) (ngoal:=354) (m60:=qn0) (guard:=2080) (binit:=2144) (lanes:=[(63,5),(438,4)]) (by decide +kernel) (bc z762 (bc z764 ball_nil)) (by decide +kernel)
lemma z766 : V 3003 569 qa1 5 := trC 0x2c91c60c32c7104248245 z765 (by decide +kernel)
lemma z767 : V 3598 1548 qa1 4 := trC 0xc30c12c6245284 z760 (by decide +kernel)
lemma z768 : V 3822 1580 qa1 5 := trC 0x1c92c60c32842812c8245 z765 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z769 : V 4095 1597 qa1 7 := prove_submatASV (Q:=1597) (M:=4095) (A:=qa1) (K:=7) (target:=1597) (ngoal:=2498) (m60:=qn1) (guard:=8521760) (binit:=8792162) (lanes:=[(187,5),(3003,6),(3598,5),(3822,6)]) (by decide +kernel) (bc z761 (bc z766 (bc z767 (bc z768 ball_nil)))) (by decide +kernel)
lemma z770 : V 61695 24637 qa4 7 := trC 0x3cc38b30934a z769 (by decide +kernel)
def tc771:TreeB:=(.branch 1200 (.branch 600 (.branch 280 (.branch 120 (.branch 40 (.leaf (12466,3,[176,4112,8226,12288])) (.branch 80 (.leaf (170,3,[10,34])) (.leaf (52544,3,[64,3328,17472,49408])))) (.branch 200 (.branch 160 (.leaf (170,3,[2,34,160])) (.leaf (12291,3,[8194,12288]))) (.branch 240 (.leaf (23888,4,[80,3328,4368,17472,20480])) (.leaf (1632,3,[96,544]))))) (.branch 440 (.branch 360 (.branch 320 (.leaf (1632,3,[544,1536])) (.leaf (40970,3,[10,8194]))) (.branch 400 (.leaf (23952,4,[3328,4368,17552,20480])) (.leaf (13056,3,[768,8704])))) (.branch 520 (.branch 480 (.leaf (1632,3,[96,1088])) (.leaf (13056,3,[8704,12288]))) (.branch 560 (.leaf (13056,3,[4352,12288])) (.leaf (47883,6,[11,2816,4353,8706])))))) (.branch 880 (.branch 720 (.branch 640 (.leaf (3822,5,[14,546,1092,3598])) (.branch 680 (.leaf (3822,6,[14,546,1092,3584])) (.leaf (40970,3,[8194,40960])))) (.branch 800 (.branch 760 (.leaf (6408,3,[2304,4096,4352])) (.leaf (65520,7,[240,3840,4368,8736,17472]))) (.branch 840 (.leaf (14768,4,[176,4240,4368,10528,12288])) (.leaf (102,3,[34,96]))))) (.branch 1040 (.branch 960 (.branch 920 (.leaf (40970,3,[32776,40960])) (.leaf (65520,7,[240,4368,8736,17472,61440]))) (.branch 1000 (.leaf (57582,4,[14,204,8226,16612,57344])) (.leaf (47883,5,[4353,8706,8715,45056])))) (.branch 1120 (.branch 1080 (.leaf (57582,5,[8226,8238,16612,57344])) (.leaf (65520,7,[3840,4368,8736,17472,61440]))) (.branch 1160 (.leaf (20560,3,[80,16448])) (.leaf (12976,3,[128,176,8736,12304]))))))) (.branch 1800 (.branch 1480 (.branch 1320 (.branch 1240 (.leaf (21840,4,[80,4368,20480])) (.branch 1280 (.leaf (57450,4,[72,96,8234,16448,57344])) (.leaf (20560,3,[4112,20480])))) (.branch 1400 (.branch 1360 (.leaf (57582,6,[224,8226,16452,57344])) (.leaf (21840,4,[80,17472,20480]))) (.branch 1440 (.leaf (45243,5,[176,4113,8226,8235,45056])) (.leaf (45243,5,[11,170,176,8226]))))) (.branch 1640 (.branch 1560 (.branch 1520 (.leaf (45243,6,[176,4113,8226,45056])) (.leaf (170,3,[10,34,162]))) (.branch 1600 (.leaf (3834,6,[26,240,546,1088,3824])) (.leaf (40970,3,[10,8194,40962])))) (.branch 1720 (.branch 1680 (.leaf (47883,6,[11,4353,13059,45056])) (.leaf (45211,5,[11,4113,8194,45056]))) (.branch 1760 (.leaf (3822,5,[224,546,558,1092])) (.leaf (49390,5,[14,34,224,16452])))))) (.branch 2120 (.branch 1960 (.branch 1880 (.branch 1840 (.leaf (52560,4,[80,3328,17472,49152,49424])) (.leaf (57582,5,[14,8226,8418,16612,57344]))) (.branch 1920 (.leaf (40970,3,[10,32776])) (.leaf (3822,5,[14,224,546,1252])))) (.branch 2040 (.branch 2000 (.leaf (20560,3,[16448,20480])) (.leaf (65520,7,[240,8736,13104,17472,61440]))) (.branch 2080 (.leaf (56797,6,[208,3328,4369,17476,53248])) (.leaf (3818,6,[224,546,1088,3808]))))) (.branch 2280 (.branch 2200 (.branch 2160 (.leaf (64266,6,[4352,8706,16394,61440])) (.leaf (45243,5,[11,176,8226,45073,45090]))) (.branch 2240 (.leaf (65520,7,[240,8736,17472,21840,61440])) (.leaf (170,3,[10,136])))) (.branch 2360 (.branch 2320 (.leaf (20560,3,[80,4112])) (.leaf (57442,3,[96,8226,16448,57344]))) (.branch 2400 (.leaf (47883,5,[11,2827,4353,8706])) (.leaf (47882,6,[4352,8706,45056,47872]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc771:treeOK 65535 25917 tc771=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z771 : V 65535 25917 qa4 9 := prove_submatASVX (Q:=25917) (M:=65535) (A:=qa4) (K:=9) (target:=25917) (ngoal:=39618) (m60:=qn23) (guard:=133152) (binit:=137443) (lanes:=[(47883,6),(3822,6),(61695,8)]) (speedPick (marker5 tc771) oc771) (by decide +kernel) (bc z757 (bc z758 (bc z770 ball_nil))) (by decide +kernel)
lemma z772 : V 2694018290509 81604415817 us4095 9 := trC 0x98ca5094890438a80e20608230978d185a4b84f847903 z771 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z773 : V 511 139 qa7 4 := prove_submatASV (Q:=139) (M:=511) (A:=qa7) (K:=4) (target:=139) (ngoal:=372) (m60:=qn0) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z774 : V 3003 531 qa1 4 := trC 0x2c91c60c32c7104248245 z773 (by decide +kernel)
lemma z775 : V 3549 1105 qa1 4 := trC 0x2c90c61c32c70041012882852c2 z773 (by decide +kernel)
lemma z776 : V 3822 1602 qa1 4 := trC 0x1c90c62c30c70442410482c5282 z773 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z777 : V 4095 1619 qa1 6 := prove_submatASV (Q:=1619) (M:=4095) (A:=qa1) (K:=6) (target:=1619) (ngoal:=2476) (m60:=qn20) (guard:=133152) (binit:=137313) (lanes:=[(3003,5),(3549,5),(3822,5)]) (by decide +kernel) (bc z774 (bc z775 (bc z776 ball_nil))) (by decide +kernel)
lemma z778 : V 597762334 58786064 qa5 6 := trC 0x54434360220174810760640554c5cb64a349 z777 (by decide +kernel)
lemma z779 : V 547693468 8716688 qa5 6 := trC 0x54434348220174810724640554c5cb74a349 z777 (by decide +kernel)
lemma z780 : V 683870876 12650640 qa5 6 := trC 0x7442431024016c82c744658574c6cb5ca5c9 z777 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z781 : V 511 11 qa7 3 := prove_submatASV (Q:=11) (M:=511) (A:=qa7) (K:=3) (target:=11) (ngoal:=500) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z782 : V 3549 21 qa1 3 := trC 0x2c91c60c32881850c22c72c4 z781 (by decide +kernel)
lemma z783 : V 3003 561 qa1 4 := trC 0x2c90c61c32c7004101248045 z773 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z784 : V 4095 565 qa1 6 := prove_submatASV (Q:=565) (M:=4095) (A:=qa1) (K:=6) (target:=565) (ngoal:=3530) (m60:=qn1) (guard:=2080) (binit:=2146) (lanes:=[(3549,4),(3003,5)]) (by decide +kernel) (bc z782 (bc z783 ball_nil)) (by decide +kernel)
lemma z785 : V 815882588 276889872 qa5 6 := trC 0xcc18b0895ca748387405406544703701342 z784 (by decide +kernel)
lemma z786 : V 545379421 8491024 qa5 6 := trC 0xcc18b0895ca7483874054063843033c13c2 z784 (by decide +kernel)
lemma z787 : V 717946910 46202896 qa5 6 := trC 0x6cc4cb44958a7480474066435c1642 z784 (by decide +kernel)
lemma z788 : V 60859693 58753280 qa5 6 := trC 0x28c00b1493ca5483476055c36415c2 z784 (by decide +kernel)
lemma z789 : V 578913343 42041360 qa5 6 := trC 0x28c14b0093ca7480474066435c1642 z784 (by decide +kernel)
lemma z790 : V 709429902 37816448 qa5 6 := trC 0x74c04b24940a6c84c77455866436c1642 z784 (by decide +kernel)
lemma z791 : V 3003 35 qa1 3 := trC 0x2c91c60c32c80022472c4 z781 (by decide +kernel)
lemma z792 : V 3549 1029 qa1 3 := trC 0x1c92c60c3108002284281 z781 (by decide +kernel)
lemma z793 : V 3822 1062 qa1 4 := trC 0x2c91c60c32471c4041288245282 z773 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z794 : V 4095 1063 qa1 6 := prove_submatASV (Q:=1063) (M:=4095) (A:=qa1) (K:=6) (target:=1063) (ngoal:=3032) (m60:=qn1) (guard:=133152) (binit:=137378) (lanes:=[(3003,4),(3549,4),(3822,5)]) (by decide +kernel) (bc z791 (bc z792 (bc z793 ball_nil))) (by decide +kernel)
lemma z795 : V 490478624 285480960 qa5 6 := trC 0x6c84c56872c628c28930b50a544601703482 z794 (by decide +kernel)
lemma z796 : V 526909772 322961664 qa5 6 := trC 0x6c86854c75860cc4c964b08a5447016034c2 z794 (by decide +kernel)
lemma z797 : V 807748556 268763520 qa5 6 := trC 0x7483852474060cc24974b08a544701483482 z794 (by decide +kernel)
lemma z798 : V 946204 139276 qa0 4 := trC 0x3894c6103307444101348485442 z773 (by decide +kernel)
lemma z799 : V 61695 8215 qa4 6 := trC 0x1851473cc38934b30a081043 z794 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z800 : V 65535 9495 qa4 7 := prove_submatASV (Q:=9495) (M:=65535) (A:=qa4) (K:=7) (target:=9495) (ngoal:=56040) (m60:=qn23) (guard:=32) (binit:=32) (lanes:=[(61695,7)]) (by decide +kernel) (bc z799 ball_nil) (by decide +kernel)
lemma z801 : V 913275 74795 qa0 7 := trC 0x2484d038c10420748f34b10320640e48a2054cd409 z800 (by decide +kernel)
lemma z802 : V 1014750 204942 qa0 7 := trC 0x2483904cc1044cf40b04320648a102485449481 z800 (by decide +kernel)
lemma z803 : V 511 19 qa77 3 := trC 0x1880c5002 z781 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z804 : V 4095 1555 qa77 4 := prove_submatASV (Q:=1555) (M:=4095) (A:=qa77) (K:=4) (target:=1555) (ngoal:=2540) (m60:=qn1) (guard:=32) (binit:=32) (lanes:=[(511,4)]) (by decide +kernel) (bc z803 ball_nil) (by decide +kernel)
lemma z805 : V 61166 24646 qa4 4 := trC 0x2c91c60c33cc2471c404134a28834528238b z804 (by decide +kernel)
lemma z806 : V 45243 8211 qa4 4 := trC 0x3c91c60c3307104348345 z773 (by decide +kernel)
lemma z807 : V 56589 16645 qa4 4 := trC 0x3c92c60c33073c43882853c2 z773 (by decide +kernel)
lemma z808 : V 65520 24912 qa4 6 := trC 0x24b2491471453c4343381302 z784 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z809 : V 65535 24919 qa4 7 := prove_submatASV (Q:=24919) (M:=65535) (A:=qa4) (K:=7) (target:=24919) (ngoal:=40616) (m60:=qn38) (guard:=8521760) (binit:=8530082) (lanes:=[(61166,5),(45243,5),(56589,5),(65520,7)]) (by decide +kernel) (bc z805 (bc z806 (bc z807 (bc z808 ball_nil)))) (by decide +kernel)
lemma z810 : V 777975 197799 qa0 7 := trC 0x38c2484d010438a18640e30b38744f3094454cd z809 (by decide +kernel)
lemma z811 : V 980925 140461 qa0 7 := trC 0x4cc24839010448a20610238b207003449485 z809 (by decide +kernel)
lemma z812 : V 777952 197792 qa0 6 := trC 0x38c38b30938a3883854c44034413c2 z784 (by decide +kernel)
lemma z813 : V 31710 8334 qa0 6 := trC 0x24818520724638c38934b30a384041383382 z794 (by decide +kernel)
lemma z814 : V 885627 65579 qa0 6 := trC 0x2482054cc48940b3ca484481043482 z794 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z815 : V qn0 205999 qa0 9 := prove_submatASV (Q:=205999) (M:=qn0) (A:=qa0) (K:=9) (target:=205999) (ngoal:=842576) (m60:=qn30) (guard:=142971416741920) (binit:=151907113244772) (lanes:=[(946204,5),(913275,8),(1014750,8),(777975,8),(980925,8),(777952,7),(31710,7),(885627,7)]) (by decide +kernel) (bc z798 (bc z801 (bc z802 (bc z810 (bc z811 (bc z812 (bc z813 (bc z814 ball_nil)))))))) (by decide +kernel)
lemma z816 : V 528260588 323262848 qa5 9 := trC 0x6ca4c76892c858628f58c30e50d3cb0d46510d3592090545602704703681 z815 (by decide +kernel)
lemma z817 : V 913275 329003 qa0 7 := trC 0x38c2484d010438a18640e40b20748f1034094054cd z809 (by decide +kernel)
lemma z818 : V 3549 1284 qa1 3 := trC 0x1c90c62c31080050022c4281 z781 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z819 : V 4095 1796 qa1 4 := prove_submatASV (Q:=1796) (M:=4095) (A:=qa1) (K:=4) (target:=1796) (ngoal:=2299) (m60:=qn21) (guard:=32) (binit:=32) (lanes:=[(3549,4)]) (by decide +kernel) (bc z818 ball_nil) (by decide +kernel)
lemma z820 : V 65520 28736 qa4 4 := trC 0x2c82052462872c42012422833cc30934a38b z819 (by decide +kernel)
lemma z821 : V 56797 20549 qa4 4 := trC 0x2c91c60c33cc3c710430a2883c53c238b z804 (by decide +kernel)
lemma z822 : V 45243 12289 qa4 3 := trC 0x1c90c63c30c8045342347004301 z781 (by decide +kernel)
lemma z823 : V 47883 12289 qa4 3 := trC 0x2c90c63c32480453422c7004301 z781 (by decide +kernel)
lemma z824 : V 3549 69 qa4 3 := trC 0x2c91c60c32c8002287284281 z781 (by decide +kernel)
lemma z825 : V 60942 24580 qa4 3 := trC 0x2c90c63c32480453422873c4381 z781 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z826 : V 65535 28741 qa4 6 := prove_submatASV (Q:=28741) (M:=65535) (A:=qa4) (K:=6) (target:=28741) (ngoal:=36794) (m60:=qn22) (guard:=qn2) (binit:=37086701665) (lanes:=[(65520,5),(56797,5),(45243,4),(47883,4),(3549,4),(60942,4)]) (by decide +kernel) (bc z820 (bc z821 (bc z822 (bc z823 (bc z824 (bc z825 ball_nil)))))) (by decide +kernel)
lemma z827 : V 1014750 459018 qa0 6 := trC 0x38c2481044d030a30608244e38918508140d44b38738348f z826 (by decide +kernel)
lemma z828 : V 754423 196643 qa0 6 := trC 0x24c1cb18914a1080870450064c44434013c2 z784 (by decide +kernel)
lemma z829 : V 777239 197635 qa0 6 := trC 0x38c30b38930a1080870450064c44434013c2 z784 (by decide +kernel)
lemma z830 : V 913248 328992 qa0 6 := trC 0x38c38b34938a3883454c44034813c2 z784 (by decide +kernel)
lemma z831 : V 979997 394249 qa0 6 := trC 0x38c30b34930a1080870c50064c44434813c2 z784 (by decide +kernel)
lemma z832 : V 980896 394528 qa0 6 := trC 0x38c30b34930a3083073454c44434813c2 z784 (by decide +kernel)
def tc833:TreeB:=(.branch 320 (.branch 160 (.branch 80 (.branch 40 (.leaf (8538,3,[26,66,320,8456])) (.leaf (8538,3,[26,320,8258,8456]))) (.branch 120 (.leaf (8986,3,[26,770,8192,8456])) (.leaf (795424,3,[800,8192,270592,786464])))) (.branch 240 (.branch 200 (.leaf (163845,3,[32769,163840])) (.leaf (98400,3,[32800,98304]))) (.branch 280 (.leaf (304928,4,[800,9216,33824,270592,294912])) (.leaf (795673,4,[25,8216,9216,270344,787457]))))) (.branch 480 (.branch 400 (.branch 360 (.leaf (27482,4,[832,2114,8456,26624])) (.leaf (168960,3,[33792,163840]))) (.branch 440 (.leaf (101376,3,[33792,98304])) (.leaf (115731,4,[19,32785,33793,82946,98304])))) (.branch 560 (.branch 520 (.leaf (980896,6,[33824,160896,270592,950272])) (.leaf (98867,4,[19,32801,66082,98304]))) (.branch 600 (.leaf (979997,6,[33793,160772,270344,950272])) (.branch 640 (.leaf (913248,6,[33824,93248,270592,884736])) (.leaf (304128,3,[33792,294912])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc833:treeOK qn0 460075 tc833=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z833 : V qn0 460075 qa0 9 := prove_submatASVX (Q:=460075) (M:=qn0) (A:=qa0) (K:=9) (target:=460075) (ngoal:=588500) (m60:=qn29) (guard:=qn6) (binit:=2373548910753) (lanes:=[(913275,8),(1014750,7),(754423,7),(777239,7),(913248,7),(979997,7),(980896,7)]) (speedPick (marker5 tc833) oc833) (by decide +kernel) (bc z817 (bc z827 (bc z828 (bc z829 (bc z830 (bc z831 (bc z832 ball_nil))))))) (by decide +kernel)
lemma z834 : V 201239981 63211904 qa5 9 := trC 0x28f00d14c50e3cb6ca4484c71495865455036024845814945d26515d3510 z833 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z835 : V 63 37 [3,12,48,21,42] 3 := prove_submatASV (Q:=37) (M:=63) (A:=[3,12,48,21,42]) (K:=3) (target:=37) (ngoal:=26) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z836 : V 219 137 qa57 3 := trC 0x1041c6103185 z835 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z837 : V 511 141 qa57 5 := prove_submatASV (Q:=141) (M:=511) (A:=qa57) (K:=5) (target:=141) (ngoal:=370) (m60:=qn0) (guard:=32) (binit:=33) (lanes:=[(219,4)]) (by decide +kernel) (bc z836 ball_nil) (by decide +kernel)
lemma z838 : V 1911 533 qa1 5 := trC 0x186185184289248287 z837 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z839 : V 4095 533 qa1 5 := prove_submatASV (Q:=533) (M:=4095) (A:=qa1) (K:=5) (target:=533) (ngoal:=3562) (m60:=qn21) (guard:=32) (binit:=31) (lanes:=[(1911,6)]) (by decide +kernel) (bc z838 ball_nil) (by decide +kernel)
lemma z840 : V 885627 65577 qa0 5 := trC 0x2482072062054cc48b40a3c93c43c3 z839 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z841 : V 4095 1335 qa1 5 := prove_submatASV (Q:=1335) (M:=4095) (A:=qa1) (K:=5) (target:=1335) (ngoal:=2760) (m60:=qn1) (guard:=32) (binit:=32) (lanes:=[(3822,5)]) (by decide +kernel) (bc z793 ball_nil) (by decide +kernel)
lemma z842 : V 30653 9389 qa0 5 := trC 0x24820724624538c34b30a349304303302 z841 (by decide +kernel)
lemma z843 : V 980896 140448 qa0 6 := trC 0x4cc48b3c944a4483c7145446384343481302 z784 (by decide +kernel)
lemma z844 : V 777239 197637 qa0 6 := trC 0x38c38b30938a1080470850064c44034413c2 z784 (by decide +kernel)
lemma z845 : V 1013790 204812 qa0 6 := trC 0x38c38b30934a1080470850c64c4403441482 z784 (by decide +kernel)
def tc846:TreeB:=(.branch 440 (.branch 200 (.branch 80 (.branch 40 (.leaf (169632,4,[672,5120,33824,135296,163840])) (.leaf (660128,3,[672,4096,135296,655392]))) (.branch 120 (.leaf (12700,4,[28,384,4228,8456,12420])) (.branch 160 (.leaf (885627,6,[864,32801,65602,262408,884736])) (.leaf (885627,6,[27,864,32801,65602,262408]))))) (.branch 320 (.branch 240 (.leaf (98400,3,[32800,98304])) (.branch 280 (.leaf (777952,6,[23552,33824,89152,135296,753664])) (.leaf (744128,4,[67648,153728,720896,743424])))) (.branch 360 (.leaf (12672,3,[4224,12288])) (.branch 400 (.leaf (667676,4,[28,4116,12288,135172,663560])) (.leaf (33081,3,[25,264,288,32801])))))) (.branch 640 (.branch 520 (.branch 480 (.leaf (33081,3,[25,288,32801,33032])) (.leaf (169120,4,[5120,135296,163840]))) (.branch 560 (.leaf (852826,4,[66370,262408,851968])) (.branch 600 (.leaf (24988,4,[28,384,8456,24576,24708])) (.leaf (660501,4,[21,5120,135172,656385,660481]))))) (.branch 760 (.branch 680 (.leaf (1014720,6,[68544,135296,270592,983040])) (.branch 720 (.leaf (644320,6,[4224,21504,33824,69824,622592])) (.leaf (885627,5,[27,32801,65602,263016,884736])))) (.branch 800 (.leaf (913248,6,[864,33824,67648,270592,884736])) (.branch 840 (.leaf (980896,6,[29696,33824,135296,950272,958720])) (.leaf (169120,4,[5120,33824,163840])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc846:treeOK qn0 205997 tc846=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z846 : V qn0 205997 qa0 9 := prove_submatASVX (Q:=205997) (M:=qn0) (A:=qa0) (K:=9) (target:=205997) (ngoal:=842578) (m60:=qn29) (guard:=qn6) (binit:=2373548906723) (lanes:=[(885627,6),(30653,6),(980925,8),(980896,7),(777239,7),(777952,7),(1013790,7)]) (speedPick (marker5 tc846) oc846) (by decide +kernel) (bc z840 (bc z842 (bc z811 (bc z843 (bc z844 (bc z812 (bc z845 ball_nil))))))) (by decide +kernel)
lemma z847 : V 485932493 281319808 qa5 9 := trC 0x6ca4476892c858628f00c30e50d3cb0d45d1453012090545502704003681 z846 (by decide +kernel)
lemma z848 : V 642067 66563 qa0 4 := trC 0x4c93861033c72844082c5 z773 (by decide +kernel)
lemma z849 : V 688821 131109 qa0 4 := trC 0x4c92461033c7244448445442 z773 (by decide +kernel)
lemma z850 : V 777975 201767 qa0 7 := trC 0x24c3884d010418a18640e38b30744f3094454cd z809 (by decide +kernel)
lemma z851 : V 777952 201760 qa0 6 := trC 0x24c18b1c914a3881473054c44034413c2 z784 (by decide +kernel)
lemma z852 : V 912411 66571 qa0 6 := trC 0x3883452c72864cc48940b3ca344341043342 z794 (by decide +kernel)
lemma z853 : V 951229 131117 qa0 6 := trC 0x2482052474cc48944b3ca484481482 z794 (by decide +kernel)
def tc854:TreeB:=(.branch 440 (.branch 200 (.branch 80 (.branch 40 (.leaf (6294,3,[22,2050,4228,6144])) (.leaf (20630,3,[22,128,4228,20482]))) (.branch 120 (.leaf (6294,3,[22,2178,4228,6144])) (.branch 160 (.leaf (23254,4,[704,2114,4228,22528])) (.leaf (20636,3,[28,128,4228,20488]))))) (.branch 320 (.branch 240 (.leaf (101376,3,[33792,98304])) (.branch 280 (.leaf (777216,5,[33792,67584,202752,753664])) (.leaf (164000,3,[32800,163840])))) (.branch 360 (.leaf (852826,4,[832,65602,262408,851968])) (.branch 400 (.leaf (710304,5,[33824,135296,688128,688800])) (.leaf (185504,4,[160,21504,33824,135296,163840])))))) (.branch 640 (.branch 520 (.branch 480 (.leaf (777344,6,[33792,56320,67584,135296,753664])) (.leaf (947100,5,[896,135300,270600,917504,917532]))) (.branch 560 (.leaf (98400,3,[32800,98304])) (.branch 600 (.leaf (820025,4,[25,792,800,262408])) (.leaf (98867,4,[19,32785,32801,66082,98304]))))) (.branch 760 (.branch 680 (.leaf (101376,3,[67584,98304])) (.branch 720 (.leaf (101376,3,[3072,33792])) (.leaf (777952,6,[33824,67648,68320,135296,753664])))) (.branch 800 (.leaf (777952,6,[33824,34528,67648,135296,753664])) (.branch 840 (.leaf (458908,4,[28,65664,131204,327816,458752])) (.leaf (777952,6,[23552,24288,33824,67648,135296])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc854:treeOK qn0 201775 tc854=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z854 : V qn0 201775 qa0 9 := prove_submatASVX (Q:=201775) (M:=qn0) (A:=qa0) (K:=9) (target:=201775) (ngoal:=846800) (m60:=qn29) (guard:=qn6) (binit:=2373548906788) (lanes:=[(642067,5),(688821,5),(777975,8),(777952,7),(885627,7),(912411,7),(951229,7)]) (speedPick (marker5 tc854) oc854) (by decide +kernel) (bc z848 (bc z849 (bc z850 (bc z851 (bc z814 (bc z852 (bc z853 ball_nil))))))) (by decide +kernel)
lemma z855 : V 1064127438 323291520 qa5 9 := trC 0x74a3890477484066cf68e4cc4cd58b0d40536517520905457046026036c1 z854 (by decide +kernel)
lemma z856 : V 24118007 6291619 qa19 6 := trC 0x10424824724624560c58b54a509 z777 (by decide +kernel)
lemma z857 : V 11895136 2392096 qa19 5 := trC 0x2061852045c95485074834023c1 z837 (by decide +kernel)
lemma z858 : V 459214 262282 qa19 5 := trC 0x406445484189043481 z837 (by decide +kernel)
lemma z859 : V 30409661 4194473 qa19 6 := trC 0x60c5cb50958a588507145586584583582 z784 (by decide +kernel)
lemma z860 : V 31359904 4489376 qa19 6 := trC 0x60c5cb50958a5885071455864c44833c1442 z784 (by decide +kernel)
lemma z861 : V 24140823 6292483 qa19 6 := trC 0x38c30b38930a108087045006604583541502 z784 (by decide +kernel)
lemma z862 : V 24141536 6292640 qa19 6 := trC 0x38c38b30938a388385604543581502 z784 (by decide +kernel)
lemma z863 : V 24870935 6324227 qa19 6 := trC 0x4cc44b4093ca108087045006604583541502 z784 (by decide +kernel)
lemma z864 : V 28312443 2097195 qa19 6 := trC 0x24820560c5c954b50a5c45c10435c2 z794 (by decide +kernel)
lemma z865 : V 28339227 2098187 qa19 6 := trC 0x3883452c728660c5c954b50a344341043342 z794 (by decide +kernel)
lemma z866 : V 438 148 qa57 3 := trC 0x1422040861011c31c5 z835 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z867 : V 511 213 qa57 5 := prove_submatASV (Q:=213) (M:=511) (A:=qa57) (K:=5) (target:=213) (ngoal:=298) (m60:=qn0) (guard:=32) (binit:=33) (lanes:=[(438,4)]) (by decide +kernel) (bc z866 ball_nil) (by decide +kernel)
lemma z868 : V 3647 1557 qa58 5 := trC 0x2c9247288 z867 (by decide +kernel)
lemma z869 : V 4039 1797 qa58 5 := trC 0x1c61842050490070882832412c2 z867 (by decide +kernel)
lemma z870 : V 511 277 qa58 5 := trC 0x1861c5204003 z837 (by decide +kernel)
lemma z871 : V 4088 1808 qa58 5 := trC 0xc60c51891882432c2281 z837 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z872 : V 4095 1813 qa58 7 := prove_submatASV (Q:=1813) (M:=4095) (A:=qa58) (K:=7) (target:=1813) (ngoal:=2282) (m60:=qn20) (guard:=8521760) (binit:=8788065) (lanes:=[(3647,6),(4039,6),(511,6),(4088,6)]) (by decide +kernel) (bc z868 (bc z869 (bc z870 (bc z871 ball_nil)))) (by decide +kernel)
lemma z873 : V 15139278 6553738 qa19 7 := trC 0x40740404154a44844508258b4894864035cc z872 (by decide +kernel)
def tc874:TreeB:=(.branch 800 (.branch 400 (.branch 200 (.branch 80 (.branch 40 (.leaf (18876442,3,[26,2099202,2099218,18874376])) (.leaf (20977280,3,[640,5760,4198528,20972544]))) (.branch 120 (.leaf (5248000,3,[1049600,5242880])) (.branch 160 (.leaf (18876442,3,[26,2066,2099202,18874376])) (.leaf (23070738,3,[2048,2099202,4194322,23068672]))))) (.branch 280 (.branch 240 (.leaf (3148800,3,[1049600,3145728])) (.leaf (28141594,4,[26,870418,2164738,27262976,27533320]))) (.branch 320 (.leaf (335898,3,[26,65538,270344,327682])) (.branch 360 (.leaf (24140823,6,[1049601,2099202,4198423,24117248])) (.leaf (335898,3,[26,65538,270344,327680])))))) (.branch 600 (.branch 480 (.branch 440 (.leaf (22042272,4,[672,4198528,22020096,22021152])) (.leaf (28339227,4,[27,19475,2099202,28312577,28319752]))) (.branch 520 (.leaf (28339227,6,[27,1049601,2099202,28319752])) (.branch 560 (.leaf (984030,6,[30,65602,131204,262408,983040])) (.leaf (24120342,6,[1049600,1049622,2099202,4194308,24117248]))))) (.branch 680 (.branch 640 (.leaf (27034400,4,[800,787200,819200,8651008])) (.leaf (3148800,3,[2099200,3145728]))) (.branch 720 (.leaf (22041600,3,[20480,4198400,22020096])) (.branch 760 (.leaf (11290,3,[26,2050,3090,9224])) (.leaf (19202074,4,[26,65554,327680,2162690,19136520]))))))) (.branch 1200 (.branch 1000 (.branch 880 (.branch 840 (.leaf (984030,6,[960,65602,131204,262408,983040])) (.leaf (32441280,6,[2163648,4325504,8651008,31457280]))) (.branch 920 (.leaf (23074944,3,[4224,2099328,4198528,23068672])) (.branch 960 (.leaf (3148819,5,[19,1049601,1049617,3145728])) (.leaf (24123072,6,[1049600,1050304,2097216,4198528,24117248]))))) (.branch 1080 (.branch 1040 (.leaf (10487834,4,[26,2074,2099202,8388616])) (.leaf (794650,3,[26,270344,786434,794648]))) (.branch 1120 (.leaf (5243569,4,[672,1048609,4194449,5242880,5243025])) (.branch 1160 (.leaf (32471070,6,[2164738,5181444,8658952,31457280,31457310])) (.leaf (24894487,5,[1082369,2164738,4348951,4952087,24117248])))))) (.branch 1400 (.branch 1280 (.branch 1240 (.leaf (794650,3,[26,270344,524306,786434])) (.leaf (721622,4,[22,131204,720962]))) (.branch 1320 (.leaf (28339227,5,[27,2099202,28311552,28312577,28319752])) (.branch 1360 (.leaf (31359904,6,[1081376,4325504,8651008,30408704,30409632])) (.leaf (24141536,6,[1049632,2099264,2099936,4198528,24117248]))))) (.branch 1520 (.branch 1440 (.leaf (24141536,6,[736,1049632,2099264,6297792,24117248])) (.branch 1480 (.leaf (721622,4,[704,65602,721028])) (.leaf (30278528,5,[896,918400,4325504,8651008])))) (.branch 1560 (.leaf (24140823,5,[23575,1049601,2099202,4198423,24117248])) (.branch 1600 (.leaf (1876992,3,[9216,819200,1082368,1318912])) (.leaf (24138944,6,[192,2097216,4198528,23089344,24117248]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc874:treeOK 33554431 6587563 tc874=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z874 : V 33554431 6587563 qa19 10 := prove_submatASVX (Q:=6587563) (M:=33554431) (A:=qa19) (K:=10) (target:=6587563) (ngoal:=26966868) (m60:=1427247692705959881058285969449495136382746623) (guard:=37479099070394009632) (binit:=39839843103636605219) (lanes:=[(24118007,7),(11895136,6),(459214,6),(30409661,7),(31359904,7),(24140823,7),(24141536,7),(24870935,7),(28312443,7),(28339227,7),(15139278,8)]) (speedPick (marker5 tc874) oc874) (by decide +kernel) (bc z856 (bc z857 (bc z858 (bc z859 (bc z860 (bc z861 (bc z862 (bc z863 (bc z864 (bc z865 (bc z873 ball_nil))))))))))) (by decide +kernel)
lemma z875 : V 1072428415 331452688 qa5 10 := trC 0x6cf74a2940d954528c0471516560c268e6c93130d870444d64801271768370b6956c1 z874 (by decide +kernel)
lemma z876 : V 980925 172173 qa0 7 := trC 0x2483904cc10414728f00320648a102485449 z800 (by decide +kernel)
lemma z877 : V 777975 229509 qa0 6 := trC 0x38c2481044d038a18640e2891854cd4cb38744f z826 (by decide +kernel)
lemma z878 : V 912411 106505 qa0 6 := trC 0x38c38b38934a1080470050c64c44033c1482 z784 (by decide +kernel)
lemma z879 : V 30653 8333 qa0 6 := trC 0x24814520724638c28934b30a304303302 z794 (by decide +kernel)
def tc880:TreeB:=(.branch 1000 (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (294969,3,[25,32801,262152,294912])) (.branch 80 (.leaf (557113,3,[25,32,32801,557064])) (.leaf (622641,3,[32,32801,65553,622592])))) (.branch 160 (.leaf (692384,3,[160,32800,135296,688128])) (.branch 200 (.leaf (725184,3,[192,69696,135296,720896])) (.leaf (558105,3,[25,33793,557064]))))) (.branch 360 (.branch 280 (.leaf (29596,4,[28,8456,28672,28804])) (.branch 320 (.leaf (692384,3,[160,36896,135296,688128])) (.leaf (294969,3,[25,32801,262184,294912])))) (.branch 400 (.leaf (754400,4,[32800,65600,164000,753664])) (.branch 440 (.leaf (622689,3,[97,32801,65601,622592])) (.leaf (12672,3,[4224,12288])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (622627,3,[3,32801,65538,622592])) (.branch 560 (.leaf (30133,6,[21,1057,4228,8448,29717])) (.leaf (845625,5,[25600,25625,33825,270600,819200])))) (.branch 640 (.leaf (30653,6,[29,1057,4228,8456,29729])) (.branch 680 (.leaf (623633,3,[17,33793,66577,622592])) (.leaf (710325,4,[693,21525,33825,135300,688128]))))) (.branch 840 (.branch 760 (.leaf (557113,4,[25,32,49,32801])) (.branch 800 (.leaf (1014720,6,[960,30720,67648,135296,270592])) (.leaf (12700,4,[28,384,4228,8456,12288])))) (.branch 920 (.branch 880 (.leaf (622641,3,[17,32801,65553,622592])) (.leaf (622816,3,[224,32928,65728,622592]))) (.branch 960 (.leaf (29596,5,[4228,8456,28672,29568])) (.leaf (557113,3,[25,32801,557064,557096]))))))) (.branch 1520 (.branch 1240 (.branch 1120 (.branch 1040 (.leaf (337920,3,[270336,327680])) (.branch 1080 (.leaf (885627,6,[27,864,32801,65602,262408])) (.leaf (4277,3,[21,160,4129,4228])))) (.branch 1160 (.leaf (557113,3,[25,57,32801,557064])) (.branch 1200 (.leaf (12696,4,[4248,8456,12288,12416])) (.leaf (294969,4,[25,262152,262168,294912]))))) (.branch 1360 (.branch 1280 (.leaf (727044,3,[67588,71684,135172,720896])) (.branch 1320 (.leaf (1014720,5,[30720,68544,135296,270592,983040])) (.leaf (4764,3,[28,648,4228])))) (.branch 1440 (.branch 1400 (.leaf (623713,4,[97,33825,66624,66625,622592])) (.leaf (623713,5,[1024,33825,66625,622592]))) (.branch 1480 (.leaf (754400,4,[32800,65600,196800,753664])) (.leaf (885627,5,[27,65602,98403,262408,884736])))))) (.branch 1760 (.branch 1640 (.branch 1560 (.leaf (4277,3,[21,33,160,4228])) (.branch 1600 (.leaf (980896,5,[29696,34720,135296,270592,950272])) (.leaf (304128,3,[270336,294912])))) (.branch 1680 (.leaf (9497,3,[25,1025,8456,9217])) (.branch 1720 (.leaf (622627,3,[3,32801,65570,622592])) (.leaf (14265,6,[25,953,1057,4224,8456]))))) (.branch 1880 (.branch 1800 (.leaf (623623,4,[7,1028,33793,66566,622592])) (.branch 1840 (.leaf (724999,4,[7,4097,69635,135172,720896])) (.leaf (623637,4,[21,1028,33793,66581,622592])))) (.branch 1960 (.branch 1920 (.leaf (30653,6,[29,4228,8456,29696,29729])) (.leaf (885627,6,[32801,66402,262408,884736]))) (.branch 2000 (.leaf (319513,4,[25,57345,262168,270344,294912])) (.leaf (623651,5,[1024,1027,33825,65538,622592]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc880:treeOK qn0 237709 tc880=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z880 : V qn0 237709 qa0 9 := prove_submatASVX (Q:=237709) (M:=qn0) (A:=qa0) (K:=9) (target:=237709) (ngoal:=810866) (m60:=qn35) (guard:=qn5) (binit:=579479713) (lanes:=[(980925,8),(777975,7),(912411,7),(1013790,7),(30653,7)]) (speedPick (marker5 tc880) oc880) (by decide +kernel) (bc z876 (bc z877 (bc z878 (bc z845 (bc z879 ball_nil))))) (by decide +kernel)
lemma z881 : V 532561129 327424128 qa5 9 := trC 0x6ca4474c66892c828f00c4cb30e50d5455026017044837145d1650453612 z880 (by decide +kernel)
lemma z882 : V 1068395226 327420048 qa5 9 := trC 0x6ca6874c64492c874f74c04b10e6cd0c56826415c47435547116105d35d2 z880 (by decide +kernel)
theorem expandV (f:Nat → List W → Bool) (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun (s : St) => !vetoF f cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !vetoF f cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !(Bool.rec (motive:=fun _=> Bool) (stepF cell target m60 guard (k + 2) (vetoF f cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) false (f (k+3) s.ws)) = true
  cases f (k+3) s.ws
  swap; rfl
  change !stepF cell target m60 guard (k+2) (vetoF f cell target ngoal m60 guard (k+2)) s.ls s.pz s.ws=true
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL cell m60 guard (k + 2) s).any (fun c => vetoF f cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (kidsL cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
lemma glueSlice {α:Type} {xs:List α} {p:α → Bool} {n d:Nat}
 (x:((xs.drop d).take n).all p=true) (y:(xs.drop (d+n)).all p=true):
 (xs.drop d).all p=true:=by
 rw [←List.take_append_drop n (xs.drop d),List.all_append,x,List.drop_drop,y];rfl
namespace Layer883
def packC (f: Entry → Nat) (l:List Entry):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 31)) l
def gword (rep mask p q r s t hi w:Nat):Nat:=
 stT (Nat.land mask (Nat.mul w rep)) fun v=>
 stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
 stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun a=>
 Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 30))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat a)))) 25)
def sumgrade (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def packed5 (rep mask p q r s t lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (sumgrade (gword rep mask p q r s t (Nat.shiftLeft rep 30)) ws))
def marker5 (t:TreeB):Nat → List W → Nat:=
 let a:=listB t
 let col:=fun (i:Nat)=>packC (fun b=>b.2.2.getD i 0) a
 stT (packC (fun _=>1) a) fun rep=>
 stT (packC Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (packC (fun b=>b.2.1) a) fun k=>packed5 rep m p q r s t k
lemma joinTree {t u:TreeB} {a:Nat} (x:treeOK qn3 qn4 t=true) (y:treeOK qn3 qn4 u=true):
 treeOK qn3 qn4 (.branch a t u)=true:=by rw [treeOK,x,y];rfl
def stg0:TreeB:=(.branch 155 (.branch 62 (.branch 31 (.leaf (545267864,3,[8192,8388744,8396816,536871056])) (.leaf (808744465,6,[8209,1053697,1311232,268455936,270802944]))) (.branch 93 (.leaf (119872,3,[20544,37888,81920,98368])) (.branch 124 (.leaf (20711424,3,[526336,1312768,17301504,19136512])) (.leaf (739401233,6,[131089,1051136,67129344,201459712,536887824]))))) (.branch 248 (.branch 186 (.leaf (739401233,6,[131089,1051136,1053697,67129344,536887824])) (.branch 217 (.leaf (739401233,6,[131089,1051136,1053697,67129344,201459712])) (.leaf (808744465,6,[8209,1053697,1311232,268455936,536887824])))) (.branch 279 (.leaf (320864352,3,[32,50331680,287309824,301989952])) (.branch 310 (.leaf (20672,3,[192,16512])) (.leaf (52953352,3,[524288,18874624,33554696,50855936]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg0:treeOK qn3 qn4 stg0=true:=by decide +kernel
def stg11:TreeB:=(.branch 496 (.branch 403 (.branch 372 (.leaf (61341704,3,[18874368,27787264,41943048,50855936])) (.leaf (555754547,4,[9265,16777250,536870930]))) (.branch 434 (.leaf (808744465,6,[8209,1316353,268455936,270802944])) (.branch 465 (.leaf (672271889,4,[1051136,1180689,536871440])) (.leaf (37952,3,[4160,32832]))))) (.branch 589 (.branch 527 (.leaf (545379421,7,[20544,98308,8388625,8388684,536952848])) (.branch 558 (.leaf (536990796,4,[20544,37888,536892416,536952832])) (.leaf (139495556,4,[132,1050752,1081344,4227076,138414080])))) (.branch 620 (.leaf (825513506,4,[17830946,268455936,287571968,538198530,825508354])) (.branch 651 (.leaf (71341120,3,[37888,4227136,67113024,71303168])) (.leaf (545379421,6,[20544,8388625,8388684,8486988,536952848]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg11:treeOK qn3 qn4 stg11=true:=by decide +kernel
def stg22:TreeB:=(.branch 837 (.branch 744 (.branch 713 (.leaf (545379421,5,[37889,8388625,8409164,8486988,536952848])) (.leaf (675350660,4,[132,4259844,138414080,536938624,536938628]))) (.branch 775 (.leaf (547422484,4,[65796,8388612,10486032,10486036,536936464])) (.branch 806 (.leaf (75501632,3,[8388672,75497472])) (.leaf (545379421,5,[37889,98308,8388625,536952848,536970257]))))) (.branch 930 (.branch 868 (.leaf (20711424,3,[526336,1312768,18350080,19136512])) (.branch 899 (.leaf (675350536,3,[4259848,138414080,536938496,536938504])) (.leaf (808744465,5,[8209,1316353,268455936,270802944,536887824])))) (.branch 961 (.leaf (683868188,5,[4259844,8388620,8519696,146931724])) (.branch 992 (.leaf (57147656,4,[524288,4718592,18874624,37749000,50855936])) (.leaf (597762334,7,[65796,8396816,18882816,41943052,50331650]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg22:treeOK qn3 qn4 stg22=true:=by decide +kernel
def stg33:TreeB:=(.branch 1209 (.branch 1116 (.branch 1054 (.leaf (57147400,4,[23592960,37748744,38273032,50855936])) (.branch 1085 (.leaf (206609612,6,[1050752,4227276,67113024,205522944,206609408])) (.leaf (356259872,6,[1312768,17301536,287571968,288624672,335548416])))) (.branch 1147 (.leaf (675350532,4,[4,4259844,138412036,138414080])) (.branch 1178 (.leaf (546309785,4,[1049216,9438225,536871440,537921041])) (.leaf (713687066,4,[34078722,41943048,536870930,570425354]))))) (.branch 1302 (.branch 1240 (.leaf (675350532,3,[4,4259844,138414080,536938496])) (.branch 1271 (.leaf (545345617,5,[4097,8388625,8409152,8474688,536952848])) (.leaf (154404864,3,[1048576,1312768,19136512,150996992])))) (.branch 1333 (.leaf (473177088,5,[1312768,201328640,202382336,335548416])) (.branch 1364 (.leaf (690891282,4,[264704,17301506,19275792,134875136,536871442])) (.leaf (747790041,5,[1053697,8388808,75518152,209848337,537938576]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg33:treeOK qn3 qn4 stg33=true:=by decide +kernel
def stg45:TreeB:=(.branch 1550 (.branch 1457 (.branch 1426 (.leaf (690752002,3,[17301506,19136512,134744064,537135618])) (.leaf (60817418,4,[2,33554442,41943048,50331650]))) (.branch 1488 (.leaf (690891282,6,[139280,264704,17301506,19144704,134875136])) (.branch 1519 (.leaf (61341704,3,[27262976,27787264,41943048,50855936])) (.leaf (683870876,7,[2688,4259844,8388748,8519696,536936976]))))) (.branch 1643 (.branch 1581 (.leaf (683870876,7,[2688,4259844,8388748,8519696,138545152])) (.branch 1612 (.leaf (402669584,3,[16400,134217744])) (.leaf (19663360,3,[264704,526336,17302016,19136512])))) (.branch 1674 (.leaf (538040012,5,[20544,98308,1086464,538002048,538039808])) (.branch 1705 (.leaf (1027366434,7,[17301538,201852928,287571968,335564800,538200578])) (.leaf (33574976,3,[33554496,33570816]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg45:treeOK qn3 qn4 stg45=true:=by decide +kernel
def stg56:TreeB:=(.branch 1922 (.branch 1829 (.branch 1767 (.leaf (271863808,3,[1052672,1327104,268455936,270794752])) (.branch 1798 (.leaf (536957968,4,[5136,20480,86016,536952848])) (.leaf (490478624,5,[1312768,18355232,287571968,335548416,489424896])))) (.branch 1860 (.leaf (1010204177,6,[1313280,270934033,335564800,472262673,536887824])) (.branch 1891 (.leaf (683737108,4,[4259844,8388612,146800656,146800660,536936464])) (.leaf (490215456,6,[1050624,17301536,202905632,335548416,489162752]))))) (.branch 2015 (.branch 1953 (.leaf (824210483,5,[8209,16782371,268455936,287318016,536887314])) (.branch 1984 (.leaf (320868448,4,[4128,18874400,50331680,287309824,301994048])) (.leaf (60817448,4,[32,18874400,27262976,50331680])))) (.branch 2046 (.leaf (679676436,6,[2560,65540,8519696,142739460,671287824])) (.branch 2077 (.leaf (824210483,6,[13361,16777250,268455936,536887314])) (.leaf (683870876,7,[2688,4259844,8388748,8519696,545325724]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg56:treeOK qn3 qn4 stg56=true:=by decide +kernel
def stg68:TreeB:=(.branch 2263 (.branch 2170 (.branch 2139 (.leaf (338972672,4,[1052672,1327104,271859712,335564800,337903616])) (.leaf (709429902,6,[2688,4259844,34078722,172492940,570491534]))) (.branch 2201 (.leaf (545379421,5,[37889,8388625,8388684,8486988,536957008])) (.branch 2232 (.leaf (690891282,6,[139280,264704,17301506,134875136,536871442])) (.leaf (139500548,5,[1050624,1086464,4227076,138414080,139496448]))))) (.branch 2356 (.branch 2294 (.leaf (808744465,4,[1061905,1311232,268455936,270802944,536887824])) (.branch 2325 (.leaf (691940915,5,[1313280,19144704,20325425,151652386,536871442])) (.leaf (61341704,4,[27787264,41943048,42467336,50855936])))) (.branch 2387 (.leaf (1009150480,6,[264704,201467920,335560704,536887824])) (.branch 2418 (.leaf (743562956,5,[1086464,4292812,71422156,205522944,538004096])) (.leaf (52461864,4,[32800,18874400,18874624,33587464,50331680]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg68:treeOK qn3 qn4 stg68=true:=by decide +kernel
def stg79:TreeB:=(.branch 2635 (.branch 2542 (.branch 2480 (.leaf (191399212,5,[18908448,33554444,37781772,50855968,157810944])) (.branch 2511 (.leaf (490478624,6,[1312768,201852928,219683872,287571968,335548416])) (.leaf (1026192435,6,[17301538,201990161,335564800,489299985,536887314])))) (.branch 2573 (.leaf (320869440,4,[5120,33554496,50336768,268439616,287309824])) (.branch 2604 (.leaf (545346645,6,[65540,8388625,8388676,8409156,536952848])) (.leaf (339820876,4,[81920,4260172,71303168,339738880]))))) (.branch 2728 (.branch 2666 (.leaf (570545262,5,[20544,37920,98308,536990754,570507298])) (.branch 2697 (.leaf (134238224,3,[16400,134217744])) (.leaf (154930208,4,[17301536,19136512,134744064,153616384])))) (.branch 2759 (.leaf (490617889,5,[1312768,17301536,201984000,335548416,489564161])) (.branch 2790 (.leaf (743562956,6,[1086464,4292812,67129408,205522944,538004096])) (.leaf (683737108,4,[4259844,8388612,146800656,536936452,536936464]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg79:treeOK qn3 qn4 stg79=true:=by decide +kernel
def tc883:TreeB:=(.branch 1395 (.branch 682 (.branch 341 stg0 stg11) (.branch 1023 stg22 stg33)) (.branch 2108 (.branch 1736 stg45 stg56) (.branch 2449 stg68 stg79)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc883:treeOK qn3 qn4 tc883=true:=(joinTree (a:=1395) (joinTree (a:=682) (joinTree (a:=341) ostg0 ostg11) (joinTree (a:=1023) ostg22 ostg33)) (joinTree (a:=2108) (joinTree (a:=1736) ostg45 ostg56) (joinTree (a:=2449) ostg68 ostg79)))
abbrev coreR : List St := (((mkInpwA qn3 qn4 [(597762334,7),(547693468,7),(683870876,7),(815882588,7),(545379421,7),(717946910,7),(60859693,7),(578913343,7),(709429902,7),(490478624,7),(526909772,7),(807748556,7),(528260588,10),(201239981,10),(485932493,10),(1064127438,10),(1072428415,11),(532561129,10),(1068395226,10)] qa5).sublists.filter (okRoot qn39 qn40 qn42 12)).map (fun l=>⟨0,Nat.sub qn42 (sumC l),l⟩))
abbrev kidsR := coreR.flatMap (kidsL qn3 qn39 qn40 11)
abbrev funR (i:Nat) (z:St):Bool:= !vetoF (speedB tc883 (marker5 tc883)) qn3 qn4 742024815 qn39 qn40 i z.ls z.pz z.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece0:((kidsR.drop 0).take 66).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece66:((kidsR.drop 66).take 30).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece96:((kidsR.drop 96).take 14).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece110:((kidsR.drop 110).take 10).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece120:((kidsR.drop 120).take 1).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece121:(kidsR.drop 121).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wholer:coreR.all (funR 12)=true:=expandV (speedB tc883 (marker5 tc883)) qn3 qn4 742024815 qn39 qn40 9 coreR (by decide +kernel) (glueSlice (xs:=kidsR) (p:=funR 11) (d:=0) piece0 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=66) piece66 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=96) piece96 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=110) piece110 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=120) piece120 piece121)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z883 : V qn3 qn4 qa5 12 := prove_submatASVX (Q:=qn4) (M:=qn3) (A:=qa5) (K:=12) (target:=qn4) (ngoal:=742024815) (m60:=qn39) (guard:=qn40) (binit:=qn42) (lanes:=[(597762334,7),(547693468,7),(683870876,7),(815882588,7),(545379421,7),(717946910,7),(60859693,7),(578913343,7),(709429902,7),(490478624,7),(526909772,7),(807748556,7),(528260588,10),(201239981,10),(485932493,10),(1064127438,10),(1072428415,11),(532561129,10),(1068395226,10)]) (speedPick (marker5 tc883) oc883) (by decide +kernel) (bc z778 (bc z779 (bc z780 (bc z785 (bc z786 (bc z787 (bc z788 (bc z789 (bc z790 (bc z795 (bc z796 (bc z797 (bc z816 (bc z834 (bc z847 (bc z855 (bc z875 (bc z881 (bc z882 ball_nil))))))))))))))))))) wholer
end Layer883
open Layer883 (z883)
lemma z884 : V 3813377439711 15317635419 us4095 12 := trC 0x99c35441b3923cc31795e1c228f205191a0b64670d181995610a447da88781884878391685921d78ea53889 z883 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4095 : root 4095 := extension 4095 6 us4095 (fun w:Nat=>if w=63 then qn14 else if w=4032 then qn15 else if w=258048 then qn16 else if w=16515072 then qn17 else if w=qn7 then qn18 else if w=qn8 then qn19 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2656437447296,148176535552,8),(3047285153792,281325600768,8),(3626848423936,2199308603392,8),(1443813826602,1099511791626,8),(2566243049494,281320357906,8),(893359054870,274883149842,8),(3068765315072,560493395968,8),(3076283371520,2199027847168,8),(3619214761984,1110249209856,8),(3038693089280,839667187712,8),(893360119834,824637947930,8),(3046211145728,2478201638912,8),(3067691307008,2757369434112,8),(4250790486070,3099092713490,11),(3287811845558,3098824278290,11),(3770830519744,3717579542848,11),(2694018290509,81604415817,9),(3813377439711,15317635419,12)]) (by decide +kernel) (bc z622 (bc z623 (bc z624 (bc z625 (bc z626 (bc z627 (bc z628 (bc z629 (bc z630 (bc z637 (bc z638 (bc z639 (bc z640 (bc z712 (bc z713 (bc z754 (bc z772 (bc z884 ball_nil)))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma all13 : SubRefute CELL_FULL 14 := finish (bc sol2015 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3039 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3551 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3807 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3935 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3999 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4063 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))
end PEqualNP.Outside.V_meta_125443__k15_aux
namespace PEqualNP.Outside.V_meta_125443__k15_aux
namespace Wit
open PEqualNP.CircuitLowerBounds
def wit:Circuit:=⟨[⟨.or,[0,10]⟩,⟨.or,[2,6]⟩,⟨.or,[11,4]⟩,⟨.or,[12,13]⟩,⟨.or,[15,14]⟩,⟨.or,[5,8]⟩,⟨.or,[15,17]⟩,⟨.or,[11,1]⟩,⟨.or,[12,7]⟩,⟨.or,[19,2]⟩,⟨.and,[17,16]⟩,⟨.and,[20,21]⟩,⟨.or,[23,22]⟩,⟨.not,[24]⟩,⟨.and,[25,18]⟩],26⟩
lemma legal:PEqualNP.MetaComplexity.FanInTwo wit:=by
 simp[PEqualNP.MetaComplexity.FanInTwo,wit]
lemma earlier:PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit:=by decide
end Wit
section
open Wit in
lemma upper14:(∃ C:PEqualNP.CircuitLowerBounds.Circuit,
 PEqualNP.MetaComplexity.FanInTwo C ∧
 PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
 C.size≤15 ∧
 PEqualNP.Represents.Represents (fun (i j:Fin 6) => Nat.testBit 15323271515 (6 * i.val+j.val)) C):=by
 exact ⟨wit,legal,earlier,by decide,by decide +kernel⟩
end
end PEqualNP.Outside.V_meta_125443__k15_aux
theorem PEqualNP.Outside.V_meta_125443__k15 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15323271515 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15323271515 (6 * i.val + j.val)) C →
  15 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_125443__k15_aux.upper14, ?_⟩
  intro C hf rb hr
  exact PEqualNP.Outside.V_meta_125443__k15_aux.lower PEqualNP.Outside.V_meta_125443__k15_aux.all13 C hf rb hr
