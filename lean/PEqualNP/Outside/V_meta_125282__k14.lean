import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_125282__k14_aux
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
def TARGET_FULL : ℕ := 3334316428
lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]
def allCells : List (Fin 6 × Fin 6) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5)]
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
lemma hGOAL_eq : enc (allCells.map (fun p => (3334235788 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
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
abbrev root (a:Nat):=RootFree CELL_FULL (inpA a) 13 (inpA a)
def cases935:List Nat:=[2015, 2029, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3053, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3565, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3821, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3949, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4013, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4077, 4079, 4087, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈cases935,root a):SubRefute CELL_FULL 13 :=
 subRefute_of_all (coverTop (masks:=cases935) (by decide +kernel) ha)
def rot1:List (Nat × Nat):=[(6, 24), (7, 25), (8, 26), (9, 27), (10, 28), (11, 29)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iso4093 (h:bank CELL_FULL 4079 13):root 4093:=
 rootFree_of_subRefuteFrom _ (transportP rot1 (M:=CELL_FULL) (A:=inpA 4093) (by decide +kernel) h)
theorem refute_core (main_refute:SubRefute CELL_FULL 13) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (3334235788 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
theorem lower (main_refute:SubRefute CELL_FULL 13) (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (3334235788 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125282__k14_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125282__k14_aux
namespace PEqualNP.Outside.V_meta_125282__k14_aux
def duplicate (x:Nat):Nat:= (x &&& 68719472703) ||| ((x >>> 18) &&& 4032)
lemma dupbit (x i:Nat): (duplicate x).testBit i =
    if Nat.testBit 4032 i then x.testBit (18+i) else x.testBit i && Nat.testBit 68719472703 i:=by
  have hh:4032 &&& 68719472703=0:=by decide +kernel
  have t:=congrArg (fun y:Nat=>y.testBit i) hh
  simp only [Nat.testBit_land] at t
  unfold duplicate
  simp only [Nat.testBit_lor,Nat.testBit_land,Nat.testBit_shiftRight]
  cases h:Nat.testBit 4032 i <;> cases h': Nat.testBit 68719472703 i <;> simp_all [Nat.add_comm]
lemma dupA (x y:Nat):duplicate (x &&& y)=duplicate x &&& duplicate y:=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [dupbit,Nat.testBit_land]
 cases Nat.testBit 4032 i <;> cases Nat.testBit 68719472703 i <;> simp
lemma dupO (x y:Nat):duplicate (x ||| y)=duplicate x ||| duplicate y:=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [dupbit,Nat.testBit_lor]
 cases Nat.testBit 4032 i <;> cases Nat.testBit 68719472703 i <;> simp
lemma dupX (x y:Nat):duplicate (x ^^^ y)=duplicate x ^^^ duplicate y:=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [dupbit,Nat.testBit_xor]
 cases Nat.testBit 4032 i <;> cases Nat.testBit 68719472703 i <;> simp
lemma dupF:duplicate CELL_FULL=CELL_FULL:=by decide +kernel
lemma dupT:duplicate (TARGET_FULL &&& CELL_FULL)=TARGET_FULL &&& CELL_FULL:=by decide +kernel
lemma dupSub (x:Nat):duplicate x &&& CELL_FULL=duplicate x:=by
 unfold duplicate
 rw [restrict_or,Nat.and_assoc,Nat.and_assoc]
 rw [show 68719472703 &&& CELL_FULL=68719472703 by decide +kernel,show 4032 &&& CELL_FULL=4032 by decide +kernel]
abbrev Bd:=build (bopM CELL_FULL) (uopM CELL_FULL) (TARGET_FULL &&& CELL_FULL)
lemma dupBuild (k:Nat):∀ (av av':Finset Nat),Bd k av →
 (∀x∈av,inAvailM CELL_FULL av' (duplicate x)) → Bd k av':=by
 induction k with
 | zero =>
   intro av av' h inv
   have hh:=inv _ h
   rw [dupT] at hh
   rcases hh with hh|hh|hh
   · exact absurd hh (by decide +kernel)
   · exact absurd hh (by decide +kernel)
   · exact hh
 | succ k ih =>
   intro av av' h inv
   have cont (z:Nat) (hv:Bd k (insert z av))
       (step: inAvailM CELL_FULL av' (duplicate z) ∨
       (∃ a∈av',∃ b∈av',a≠b ∧ duplicate z∈bopM CELL_FULL a b) ∨
       (∃ a∈av',duplicate z∈uopM CELL_FULL a)):Bd (k+1) av':=by
     have more:Bd k (insert (duplicate z) av'):=by
       apply ih _ _ hv
       intro x hx
       rcases Finset.mem_insert.mp hx with rfl|he
       · exact Or.inr (Or.inr (by simp))
       · rcases inv x he with g|g|g
         · exact Or.inl g
         · exact Or.inr (Or.inl g)
         · exact Or.inr (Or.inr (Finset.mem_insert_of_mem g))
     rcases step with g|⟨a,ha,b,hb,ne,hm⟩|⟨a,ha,hm⟩
     · left;apply ih _ _ hv
       intro x hx
       rcases Finset.mem_insert.mp hx with rfl|he
       · exact g
       · exact inv x he
     · exact Or.inr (Or.inl ⟨a,ha,b,hb,ne,_,hm,more⟩)
     · exact Or.inr (Or.inr ⟨a,ha,_,hm,more⟩)
   rcases h with h|⟨a,ha,b,hb,_,z,hz,h⟩|⟨a,ha,z,hz,h⟩
   · exact Or.inl (ih _ _ h inv)
   · apply cont z h
     by_cases h0:duplicate z=0
     · exact Or.inl (Or.inl h0)
     by_cases h1:duplicate z=CELL_FULL
     · exact Or.inl (Or.inr (Or.inl h1))
     have hm:duplicate z∈bopM CELL_FULL (duplicate a) (duplicate b):=by
       simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz ⊢
       refine ⟨?_,h0,h1⟩
       rcases hz.1 with eq|eq
       · left;rw [eq,dupA]
       · right;rw [eq,dupO]
     have hv:=restrict_step_bop (M':=CELL_FULL) av' (by rw [dupSub];exact inv a ha)
       (by rw [dupSub];exact inv b hb) hm
     rw [dupSub] at hv
     exact hv.imp_right Or.inl
   · apply cont z h
     by_cases h0:duplicate z=0
     · exact Or.inl (Or.inl h0)
     by_cases h1:duplicate z=CELL_FULL
     · exact Or.inl (Or.inr (Or.inl h1))
     have hm:duplicate z∈uopM CELL_FULL (duplicate a):=by
       simp only [uopM,Finset.mem_filter,Finset.mem_singleton] at hz ⊢
       exact ⟨by rw [hz.1,dupX,dupF],h0,h1⟩
     have hv:=restrict_step_uop (Nat.and_self CELL_FULL) av' (by rw [dupSub];exact inv a ha) hm
     rw [dupSub] at hv
     exact hv.imp_right Or.inr
lemma dupB (h:bank CELL_FULL 4077 13):bank CELL_FULL 4079 13:=by
  intro hb
  apply h (dupBuild _ _ _ hb ?_)
  have e:(avMA CELL_FULL (inpA 4079)).image duplicate ⊆ insert 0 (avMA CELL_FULL (inpA 4077)):=by decide +kernel
  intro x hx
  rcases Finset.mem_insert.mp (e (Finset.mem_image.mpr ⟨x,hx,rfl⟩)) with z|hm
  · exact Or.inl z
  · exact Or.inr (Or.inr hm)
theorem coverDup {K : ℕ} {masks : List ℕ}
    (hcov : (checkNodeS CELL_FULL TARGET_FULL (Nat.xor CELL_FULL TARGET_FULL) m60F 0 0 K [] &&
      (((mkInpwA CELL_FULL TARGET_FULL [] (inpA 4077)).sublists.filter (okRoot m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all
      (fun (s : St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& CELL_FULL)))) = true)
    (every : ∀ m ∈ masks, RootFree CELL_FULL (inpA m) K (inpA m)) : SubRefuteFrom CELL_FULL (inpA 4077) K := by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS, hc⟩ := hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req := []) (checkNodeA_mk (A := (inpA 4077)) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl' := List.mem_filter.mp hl
  have hok : okRoot m60F 0 0 K l = true := ((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub := List.mem_sublists.mp hl'.1
  have hmem : (⟨0, Nat.sub 0 (sumC l), l⟩ : St) ∈
      (((mkInpwA CELL_FULL TARGET_FULL [] (inpA 4077)).sublists.filter (okRoot m60F 0 0 K)).map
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
end PEqualNP.Outside.V_meta_125282__k14_aux
namespace PEqualNP.Outside.V_meta_125282__k14_aux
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
def Y (j:Nat):Nat:=3334316428+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& CELL_FULL=TARGET_FULL) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [hCELL_def,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=3334316428 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=3334316428+68719476736*j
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
end PEqualNP.Outside.V_meta_125282__k14_aux
namespace PEqualNP.Outside.V_meta_125282__k14_aux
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
 ∀ y zs,y &&& Ext d=Y j → zs.length≤13 →
 ¬liveTrace (bopM (Ext d)) (uopM (Ext d)) y zs U.toFinset
def vkill (d j m k:Nat) (U:List Nat):Bool:=
 (m &&& Ext d == m) && (Y j &&& m != 0) && (Y j &&& m != m) &&
 decide (13≤k+(U.toFinset.filter (fun w=>isFlatOn m w=true)).card)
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
end PEqualNP.Outside.V_meta_125282__k14_aux
namespace PEqualNP.Outside.V_meta_125282__k14_aux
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
end PEqualNP.Outside.V_meta_125282__k14_aux
namespace PEqualNP.Outside.V_meta_125282__k14_aux
abbrev CellC:= Nat × Nat × Nat
def chkC (d:Nat) (U:List Nat) (b:CellC):Bool:=
 (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
 decide (13≤b.2.2+(U.toFinset.filter (fun w=>isFlatOn b.1 w=true)).card)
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
 (hb:bank CELL_FULL z 13):root a:=rootFree_of_subRefuteFrom _ (subRefuteFrom_mono hh hb)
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
abbrev qa0:List Nat:=[15,240,3840,273,546,1092]
abbrev qa1:List Nat:=[7,56,448,73,146]
abbrev qa2:List Nat:=[15,3840,273,546,1092]
abbrev qa3:List Nat:=[15,240,3840,4369,8738,17476]
abbrev qa4:List Nat:=[7,448,73,146]
abbrev qa5:List Nat:=[15,240,3840,61440,4369,8738,17476]
abbrev qa6:List Nat:=[31,992,31744,1015808,33825,67650,135300,270600]
abbrev qa7:List Nat:=[7,56,448,585,1170]
abbrev qa8:List Nat:=[15,3840,61440,4369,8738,34952]
abbrev qa9:List Nat:=[31,31744,1057,2114,4228,8456]
abbrev qa10:List Nat:=[7,56,3584,585,1170]
abbrev qa11:List Nat:=[7,56,73,146]
abbrev qa12:List Nat:=[15,240,273,546,1092]
abbrev qa13:List Nat:=[15,240,3840,983040,69905,139810,279620,559240]
abbrev qa14:List Nat:=[31,31744,1015808,33825,67650,135300,270600]
abbrev qa15:List Nat:=[240,3840,273,546,1092]
abbrev qa16:List Nat:=[63,4032,258048,16515072,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520]
abbrev qa17:List Nat:=[31,31744,1015808,32505856,1082401,4329604,8659208,17318416]
abbrev qa18:List Nat:=[31,31744,1015808,32505856,1082401,2164802,8659208,17318416]
abbrev qa19:List Nat:=[31,992,1015808,33825,67650,135300,270600]
abbrev qa20:List Nat:=[3,12,21]
abbrev qa21:List Nat:=[15,3840,273,546,2184]
abbrev qa22:List Nat:=[7,56,448,3584,1170,2340]
abbrev qa23:List Nat:=[31,992,31744,33825,67650,135300,270600]
abbrev qa24:List Nat:=[31,31744,1015808,67650,135300,270600,541200]
abbrev qa25:List Nat:=[31,31744,1015808,32505856,1082401,2164802,4329604,17318416]
abbrev qa26:List Nat:=[3,12,48,21]
abbrev qa27:List Nat:=[31,992,31744,32505856,1082401,2164802,4329604,8659208]
abbrev qa28:List Nat:=[15,240,273,546,1092,2184]
abbrev qa29:List Nat:=[56,448,3584,585,1170,2340]
abbrev qa30:List Nat:=[7,56,448,585,1170,2340]
abbrev qa31:List Nat:=[15,240,3840,983040,69905,139810,279620]
abbrev qa32:List Nat:=[4737027,263632,10650144,138240,524456,2162753,25104,294918]
abbrev qa33:List Nat:=[56,448,73,146]
abbrev qa34:List Nat:=[7,56,9,18]
abbrev qa35:List Nat:=[15,240,61440,4369,8738,17476]
abbrev qa36:List Nat:=[15,3840,61440,4369,17476,34952]
abbrev qa37:List Nat:=[31,992,31744,32505856,2164802,4329604,8659208,17318416]
abbrev qa38:List Nat:=[56,448,146,292]
abbrev qa39:List Nat:=[240,3840,273,1092,2184]
abbrev qa40:List Nat:=[7,448,3584,585,2340]
abbrev qa41:List Nat:=[240,3840,546,1092,2184]
abbrev qa42:List Nat:=[15,3840,61440,8738,17476,34952]
abbrev qa43:List Nat:=[240,3840,61440,4369,8738,34952]
abbrev qa44:List Nat:=[7,448,146,292]
abbrev qa45:List Nat:=[15,240,61440,4369,8738,17476,34952]
abbrev qa46:List Nat:=[7,56,448,3584,585,1170]
abbrev qa47:List Nat:=[7,56,448,73,146,292]
abbrev qa48:List Nat:=[15,3840,546,1092,2184]
abbrev qa49:List Nat:=[240,3840,273,546,2184]
abbrev qa50:List Nat:=[56,448,3584,585,1170]
abbrev qa51:List Nat:=[7,448,3584,585,1170]
abbrev qn0:Nat:=2162752
abbrev qn1:Nat:=16777215
abbrev qn2:Nat:=1048575
abbrev qn3:Nat:=34359738367
abbrev qn4:Nat:=10616864
abbrev qn5:Nat:=68719476735
abbrev qn6:Nat:=13958697792
abbrev qn7:Nat:=43556142965880123323311949751266331066367
abbrev qn8:Nat:=1534377153856
abbrev qn9:Nat:=18446744073709551615
abbrev qn10:Nat:=1152921504606846975
abbrev qn11:Nat:=9223372036854775807
abbrev qn12:Nat:=633825300114114700748351602687
abbrev qn13:Nat:=91343852333181432387730302044767688728495783935
abbrev qn14:Nat:=79228162514264337593543950335
abbrev us4077:List Nat:=[68719476799,274878164992,549772328960,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z0 : V 15 9 [3,5] 3 := prove_submatASV (Q:=9) (M:=15) (A:=[3,5]) (K:=3) (target:=9) (ngoal:=6) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z1 : V 45 33 qa4 3 := trC 0x144143142 z0 (by decide +kernel)
lemma z2 : V 360 96 qa4 3 := trC 0x144143202181 z0 (by decide +kernel)
lemma z3 : V 432 160 qa4 3 := trC 0x1441032021c1 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z4 : V 511 225 qa4 7 := prove_submatASV (Q:=225) (M:=511) (A:=qa4) (K:=7) (target:=225) (ngoal:=286) (m60:=qn2) (guard:=133152) (binit:=145635) (lanes:=[(45,4),(360,4),(432,4)]) (by decide +kernel) (bc z1 (bc z2 (bc z3 ball_nil))) (by decide +kernel)
lemma z5 : V 481036437016 137439051784 us4077 7 := trC 0x9462852449032822419894083c7 z4 (by decide +kernel)
lemma z6 : V 1796372431424 138515054592 us4077 7 := trC 0x946245184a038427819c9548487 z4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z7 : V 15 9 [12,5] 3 := prove_submatASV (Q:=9) (M:=15) (A:=[12,5]) (K:=3) (target:=9) (ngoal:=6) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z8 : V 54 34 qa33 3 := trC 0x82081144103 z7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z9 : V 511 98 qa33 7 := prove_submatASV (Q:=98) (M:=511) (A:=qa33) (K:=7) (target:=98) (ngoal:=413) (m60:=262143) (guard:=32) (binit:=35) (lanes:=[(54,4)]) (by decide +kernel) (bc z8 ball_nil) (by decide +kernel)
lemma z10 : V 1517197218112 275951649024 us4077 7 := trC 0x943181202986304385a09787808 z9 (by decide +kernel)
lemma z11 : V 1524713440000 1099511660800 us4077 7 := trC 0x943241202a068448059893c7388 z9 (by decide +kernel)
lemma z12 : V 755916603977 137441312776 us4077 7 := trC 0x9461852449030022419c9488547 z4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z13 : V 63 34 [56,9,18] 4 := prove_submatASV (Q:=34) (M:=63) (A:=[56,9,18]) (K:=4) (target:=34) (ngoal:=29) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z14 : V 187 130 qa15 4 := trC 0xc31c61041c5 z13 (by decide +kernel)
lemma z15 : V 2570 2050 qa15 3 := trC 0xc20c12c4243 z7 (by decide +kernel)
lemma z16 : V 390 258 qa33 3 := trC 0x820812041c3 z7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z17 : V 511 354 qa33 6 := prove_submatASV (Q:=354) (M:=511) (A:=qa33) (K:=6) (target:=354) (ngoal:=157) (m60:=qn2) (guard:=2080) (binit:=2210) (lanes:=[(54,4),(390,4)]) (by decide +kernel) (bc z8 (bc z16 ball_nil)) (by decide +kernel)
lemma z18 : V 3003 2434 qa15 6 := trC 0xc31c62c91c52482442c7 z17 (by decide +kernel)
lemma z19 : V 3822 2242 qa15 6 := trC 0xc32c61c92452c80c1284 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z20 : V 4095 2498 qa15 8 := prove_submatASV (Q:=2498) (M:=4095) (A:=qa15) (K:=8) (target:=2498) (ngoal:=1597) (m60:=qn3) (guard:=8521760) (binit:=8788259) (lanes:=[(187,5),(2570,4),(3003,7),(3822,7)]) (by decide +kernel) (bc z14 (bc z15 (bc z18 (bc z19 ball_nil)))) (by decide +kernel)
lemma z21 : V qn8 1375463342336 us4077 8 := trC 0x944181283202988305407386a0c78988b80a z20 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z22 : V 63 30 [3,48,21] 4 := prove_submatASV (Q:=30) (M:=63) (A:=[3,48,21]) (K:=4) (target:=30) (ngoal:=33) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z23 : V 365 108 qa4 4 := trC 0x144206082203185 z22 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z24 : V 511 238 qa4 7 := prove_submatASV (Q:=238) (M:=511) (A:=qa4) (K:=7) (target:=238) (ngoal:=273) (m60:=262143) (guard:=2080) (binit:=2211) (lanes:=[(432,4),(365,5)]) (by decide +kernel) (bc z3 (bc z23 ball_nil)) (by decide +kernel)
lemma z25 : V 481036378762 206158471304 us4077 7 := trC 0x9462451c49031c21c19893c8347 z24 (by decide +kernel)
lemma z26 : V 481036387084 412316893452 us4077 7 := trC 0x9462452049833c2381909908987 z24 (by decide +kernel)
lemma z27 : V 755916866186 206161051784 us4077 7 := trC 0x9462451c49031c21c19c95484c7 z24 (by decide +kernel)
lemma z28 : V 153 24 qa2 3 := trC 0x1c2101103 z7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z29 : V 511 141 qa4 5 := prove_submatASV (Q:=141) (M:=511) (A:=qa4) (K:=5) (target:=141) (ngoal:=370) (m60:=qn2) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z30 : V 3822 1066 qa2 5 := trC 0x1c61851c42c9288247283282281 z29 (by decide +kernel)
lemma z31 : V 45 12 qa4 3 := trC 0x1420c1084 z7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z32 : V 511 204 qa4 6 := prove_submatASV (Q:=204) (M:=511) (A:=qa4) (K:=6) (target:=204) (ngoal:=307) (m60:=qn2) (guard:=32) (binit:=34) (lanes:=[(45,4)]) (by decide +kernel) (bc z31 ball_nil) (by decide +kernel)
lemma z33 : V 3549 1304 qa2 6 := trC 0x1c62c90c31852880c21842c7 z32 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z34 : V 4095 1338 qa2 8 := prove_submatASV (Q:=1338) (M:=4095) (A:=qa2) (K:=8) (target:=1338) (ngoal:=2757) (m60:=qn5) (guard:=133152) (binit:=137380) (lanes:=[(153,4),(3822,6),(3549,7)]) (by decide +kernel) (bc z28 (bc z30 (bc z33 ball_nil))) (by decide +kernel)
lemma z35 : V 481036428694 68719550852 us4077 8 := trC 0x94828794520690494304194298c40b34938a z34 (by decide +kernel)
lemma z36 : V 2448 384 qa2 3 := trC 0x1c41032c2201 z0 (by decide +kernel)
lemma z37 : V 438 180 qa4 4 := trC 0x1442060821031c51c1 z22 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z38 : V 511 244 qa4 6 := prove_submatASV (Q:=244) (M:=511) (A:=qa4) (K:=6) (target:=244) (ngoal:=267) (m60:=qn2) (guard:=2080) (binit:=2146) (lanes:=[(360,4),(438,5)]) (by decide +kernel) (bc z2 (bc z37 ball_nil)) (by decide +kernel)
lemma z39 : V 3003 936 qa2 6 := trC 0x1c62c90c31042c71c5248 z38 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z40 : V 511 110 qa4 6 := prove_submatASV (Q:=110) (M:=511) (A:=qa4) (K:=6) (target:=110) (ngoal:=401) (m60:=qn2) (guard:=32) (binit:=33) (lanes:=[(365,5)]) (by decide +kernel) (bc z23 ball_nil) (by decide +kernel)
lemma z41 : V 3822 684 qa2 6 := trC 0x1c61851c42c9288247283282281 z40 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z42 : V 4095 940 qa2 8 := prove_submatASV (Q:=940) (M:=4095) (A:=qa2) (K:=8) (target:=940) (ngoal:=3155) (m60:=qn5) (guard:=133152) (binit:=137316) (lanes:=[(2448,4),(3003,7),(3822,7)]) (by decide +kernel) (bc z36 (bc z39 (bc z41 ball_nil))) (by decide +kernel)
lemma z43 : V 1317481218763 209379655816 us4077 8 := trC 0x948185247946904903a0c78984b7ca z42 (by decide +kernel)
lemma z44 : V 2827 2314 qa15 4 := trC 0x62c3205241 z22 (by decide +kernel)
lemma z45 : V 238 202 qa15 4 := trC 0x861c31851c1 z22 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z46 : V 4095 2506 qa15 8 := prove_submatASV (Q:=2506) (M:=4095) (A:=qa15) (K:=8) (target:=2506) (ngoal:=1589) (m60:=qn5) (guard:=2080) (binit:=2275) (lanes:=[(2827,5),(238,5)]) (by decide +kernel) (bc z44 (bc z45 ball_nil)) (by decide +kernel)
lemma z47 : V qn8 1512902295808 us4077 8 := trC 0x944181283202988305407386a0c78988b80a z46 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z48 : V 4095 1555 qa2 6 := prove_submatASV (Q:=1555) (M:=4095) (A:=qa2) (K:=6) (target:=1555) (ngoal:=2540) (m60:=qn3) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z49 : V 31710 12358 qa9 6 := trC 0x24820724620520420320220138c34b30a389 z48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z50 : V 4095 1334 qa2 7 := prove_submatASV (Q:=1334) (M:=4095) (A:=qa2) (K:=7) (target:=1334) (ngoal:=2761) (m60:=qn5) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z51 : V 24311 5222 qa9 7 := trC 0x24824714524624438c30b30938a z50 (by decide +kernel)
def tc52:TreeB:=(.branch 600 (.branch 280 (.branch 120 (.branch 40 (.leaf (28820,3,[128,4228,8212,28672])) (.branch 80 (.leaf (165,3,[5,33])) (.leaf (165,3,[5,132])))) (.branch 200 (.branch 160 (.leaf (18017,3,[1,608,1057,17472])) (.leaf (10560,3,[2112,10240]))) (.branch 240 (.leaf (6336,3,[4224,6144])) (.leaf (3698,4,[18,608,1074,2114,3072]))))) (.branch 440 (.branch 360 (.branch 320 (.leaf (6336,3,[2112,6144])) (.leaf (3683,4,[3,608,1057,2114,3072]))) (.branch 400 (.leaf (18017,4,[1,1057,17409,17472])) (.leaf (6358,4,[22,192,2114,4228,6144])))) (.branch 520 (.branch 480 (.leaf (759,5,[23,33,132,693])) (.leaf (22197,5,[21,693,1057,4228]))) (.branch 560 (.leaf (3171,4,[3,2114,3072])) (.leaf (3698,4,[608,1074,2114,3072,3090])))))) (.branch 920 (.branch 760 (.branch 680 (.branch 640 (.leaf (28513,6,[1,1057,2112,8449,27648])) (.leaf (24311,7,[23,1057,3171,4228,23552]))) (.branch 720 (.leaf (24288,5,[2112,4224,23232,23552])) (.leaf (31168,5,[6336,10560,30720])))) (.branch 840 (.branch 800 (.leaf (3829,6,[21,132,1057,2112,3072])) (.leaf (18019,4,[3,608,1057,17411,17474]))) (.branch 880 (.leaf (24311,7,[23,759,1057,2114,4228])) (.leaf (28539,6,[27,1057,2114,9531,27648]))))) (.branch 1080 (.branch 1000 (.branch 960 (.leaf (27482,5,[26,2114,8456,26650])) (.leaf (24309,7,[1057,2112,2133,4228,23552]))) (.branch 1040 (.leaf (28512,5,[2112,8448,9504,27648])) (.leaf (28513,6,[1,1057,2112,8448,27648])))) (.branch 1160 (.branch 1120 (.leaf (24311,7,[23,2114,3171,4228,23552])) (.leaf (23254,5,[2114,4228,22528,23232]))) (.branch 1200 (.leaf (30125,6,[13,1057,4228,8456,29696])) (.leaf (6742,4,[22,2114,4676,6144])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc52:treeOK 32767 13414 tc52=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z52 : V 32767 13414 qa9 9 := prove_submatASVX (Q:=13414) (M:=32767) (A:=qa9) (K:=9) (target:=13414) (ngoal:=19353) (m60:=72057594037927935) (guard:=2080) (binit:=2146) (lanes:=[(31710,7),(24311,8)]) (speedPick (marker5 tc52) oc52) (by decide +kernel) (bc z49 (bc z51 ball_nil)) (by decide +kernel)
lemma z53 : V 481036461982 106892 us4077 9 := trC 0x94a28994894628790590490304190298f40e3cd40b98c z52 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4077 : root 4077 := extension 4077 5 us4077 (fun w:Nat=>if w=63 then 68719476799 else if w=258048 then 274878164992 else if w=16515072 then 549772328960 else if w=67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(481036437016,137439051784,7),(1796372431424,138515054592,7),(1517197218112,275951649024,7),(1524713440000,1099511660800,7),(755916603977,137441312776,7),(qn8,1375463342336,8),(481036378762,206158471304,7),(481036387084,412316893452,7),(755916866186,206161051784,7),(481036428694,68719550852,8),(1317481218763,209379655816,8),(qn8,1512902295808,8),(481036461982,106892,9)]) (by decide +kernel) (bc z5 (bc z6 (bc z10 (bc z11 (bc z12 (bc z21 (bc z25 (bc z26 (bc z27 (bc z35 (bc z43 (bc z47 (bc z53 ball_nil))))))))))))))
abbrev us4095:List Nat:=[68719476799,137438957504,274878164992,549772328960,1056964608,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z54 : V 15 6 [3,12,5] 3 := prove_submatASV (Q:=6) (M:=15) (A:=[3,12,5]) (K:=3) (target:=6) (ngoal:=9) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z55 : V 325 68 qa1 3 := trC 0x204082183 z54 (by decide +kernel)
lemma z56 : V 360 96 qa1 3 := trC 0x204142183201 z54 (by decide +kernel)
lemma z57 : V 51 18 qa26 3 := trC 0x144103 z54 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z58 : V 63 30 qa26 4 := prove_submatASV (Q:=30) (M:=63) (A:=qa26) (K:=4) (target:=30) (ngoal:=33) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(51,4)]) (by decide +kernel) (bc z57 ball_nil) (by decide +kernel)
lemma z59 : V 438 180 qa1 4 := trC 0x2060822041c50811c3 z58 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z60 : V 511 244 qa1 6 := prove_submatASV (Q:=244) (M:=511) (A:=qa1) (K:=6) (target:=244) (ngoal:=267) (m60:=qn2) (guard:=133152) (binit:=137378) (lanes:=[(325,4),(360,4),(438,5)]) (by decide +kernel) (bc z55 (bc z56 (bc z59 ball_nil))) (by decide +kernel)
lemma z61 : V 893353996291 343598178304 us4095 6 := trC 0x9c99039864873044c8345 z60 (by decide +kernel)
lemma z62 : V 962079065600 687196962816 us4095 6 := trC 0x9899439c64072815843c8242545 z60 (by decide +kernel)
lemma z63 : V 1455993962508 1374389567500 us4095 6 := trC 0x909a03986a078013843888423c5 z60 (by decide +kernel)
lemma z64 : V 893357989906 618475888640 us4095 6 := trC 0x9899039c64071015843484c5 z60 (by decide +kernel)
lemma z65 : V 1308891283651 209379655808 us4095 6 := trC 0xa099039467877847c87c5 z60 (by decide +kernel)
lemma z66 : V 1825370540288 1236960018688 us4095 6 := trC 0x9c9a039465c78c12c45088029c5 z60 (by decide +kernel)
lemma z67 : V 1949921542144 1649269637120 us4095 6 := trC 0x989a039c64078815843c8842545 z60 (by decide +kernel)
lemma z68 : V 45 12 qa1 3 := trC 0x144082143 z54 (by decide +kernel)
lemma z69 : V 54 20 qa1 3 := trC 0x144082103101 z54 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z70 : V 511 92 qa1 6 := prove_submatASV (Q:=92) (M:=511) (A:=qa1) (K:=6) (target:=92) (ngoal:=419) (m60:=qn2) (guard:=133152) (binit:=141474) (lanes:=[(45,4),(325,4),(54,4)]) (by decide +kernel) (bc z68 (bc z55 (bc z69 ball_nil))) (by decide +kernel)
lemma z71 : V 1796372431424 138515054592 us4095 6 := trC 0xa099c6943848545242787484781 z70 (by decide +kernel)
lemma z72 : V 1308891283651 71940702336 us4095 6 := trC 0x949a069031887850027c4 z70 (by decide +kernel)
lemma z73 : V 1825370540288 1099521065216 us4095 6 := trC 0x9499c6a032c85c58c2947504801 z70 (by decide +kernel)
lemma z74 : V 1929515388928 275952959488 us4095 6 := trC 0xa099c6983808505382787484301 z70 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z75 : V 4095 2506 qa0 7 := prove_submatASV (Q:=2506) (M:=4095) (A:=qa0) (K:=7) (target:=2506) (ngoal:=1589) (m60:=qn5) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z76 : V 1465657675797 1444182818820 us4095 7 := trC 0x904103102988305407386a0c78988b80a z75 (by decide +kernel)
lemma z77 : V 45 12 qa34 3 := trC 0x144082143 z54 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z78 : V 63 12 qa34 4 := prove_submatASV (Q:=12) (M:=63) (A:=qa34) (K:=4) (target:=12) (ngoal:=51) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(45,4)]) (by decide +kernel) (bc z77 ball_nil) (by decide +kernel)
lemma z79 : V 2992 384 qa0 4 := trC 0x1c31421012c6245204 z78 (by decide +kernel)
lemma z80 : V 504 96 qa1 4 := trC 0x1431020c12061c5184 z78 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z81 : V 63 26 qa26 3 := prove_submatASV (Q:=26) (M:=63) (A:=qa26) (K:=3) (target:=26) (ngoal:=37) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z82 : V 365 100 qa1 3 := trC 0x206082204185203 z81 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z83 : V 511 102 qa1 5 := prove_submatASV (Q:=102) (M:=511) (A:=qa1) (K:=5) (target:=102) (ngoal:=409) (m60:=qn2) (guard:=2080) (binit:=2144) (lanes:=[(504,5),(365,4)]) (by decide +kernel) (bc z80 (bc z82 ball_nil)) (by decide +kernel)
lemma z84 : V 3003 394 qa0 5 := trC 0x2c91c60c32482452c7244 z83 (by decide +kernel)
lemma z85 : V 3341 264 qa0 4 := trC 0xc30c22c6285204 z78 (by decide +kernel)
lemma z86 : V 3549 456 qa0 5 := trC 0x2c90c61c32882851822c7004281 z83 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z87 : V 4095 458 qa0 7 := prove_submatASV (Q:=458) (M:=4095) (A:=qa0) (K:=7) (target:=458) (ngoal:=3637) (m60:=qn3) (guard:=8521760) (binit:=8792162) (lanes:=[(2992,5),(3003,6),(3341,5),(3549,6)]) (by decide +kernel) (bc z79 (bc z84 (bc z85 (bc z86 ball_nil)))) (by decide +kernel)
lemma z88 : V qn8 413390668032 us4095 7 := trC 0xa0c88b80a789944883782181988407386305 z87 (by decide +kernel)
lemma z89 : V 54 34 qa34 3 := trC 0x84142143101 z54 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z90 : V 63 43 qa34 4 := prove_submatASV (Q:=43) (M:=63) (A:=qa34) (K:=4) (target:=43) (ngoal:=20) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(54,4)]) (by decide +kernel) (bc z89 ball_nil) (by decide +kernel)
lemma z91 : V 2992 2352 qa0 4 := trC 0x2c62452041c32c2241 z90 (by decide +kernel)
lemma z92 : V 504 344 qa1 4 := trC 0x2061c51842031c2181 z90 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z93 : V 63 37 qa26 3 := prove_submatASV (Q:=37) (M:=63) (A:=qa26) (K:=3) (target:=37) (ngoal:=26) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z94 : V 438 274 qa1 3 := trC 0x821442060811031c5 z93 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z95 : V 511 346 qa1 5 := prove_submatASV (Q:=346) (M:=511) (A:=qa1) (K:=5) (target:=346) (ngoal:=165) (m60:=qn2) (guard:=2080) (binit:=2144) (lanes:=[(504,5),(438,4)]) (by decide +kernel) (bc z92 (bc z94 ball_nil)) (by decide +kernel)
lemma z96 : V 3003 2354 qa0 5 := trC 0xc31c62c91042c71c5248 z95 (by decide +kernel)
lemma z97 : V 3598 3078 qa0 4 := trC 0x2c6245284283281 z90 (by decide +kernel)
lemma z98 : V 3822 3110 qa0 5 := trC 0x1c30c62c91811c42871c21c5248 z95 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z99 : V 4095 3382 qa0 7 := prove_submatASV (Q:=3382) (M:=4095) (A:=qa0) (K:=7) (target:=3382) (ngoal:=713) (m60:=qn3) (guard:=8521760) (binit:=8792162) (lanes:=[(2992,5),(3003,6),(3598,5),(3822,6)]) (by decide +kernel) (bc z91 (bc z96 (bc z97 (bc z98 ball_nil)))) (by decide +kernel)
lemma z100 : V 481036395406 274877948300 us4095 7 := trC 0x90404190390294894524720698c3493cb38a z99 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z101 : V 511 202 qa1 4 := prove_submatASV (Q:=202) (M:=511) (A:=qa1) (K:=4) (target:=202) (ngoal:=309) (m60:=qn2) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z102 : V 47883 12546 qa5 4 := trC 0xc32c63c93c4307245348 z101 (by decide +kernel)
lemma z103 : V 53469 20500 qa5 4 := trC 0xc31c63c9104307102305388 z101 (by decide +kernel)
lemma z104 : V 61152 25632 qa5 4 := trC 0x2c31c63c92411c4347282345388 z101 (by decide +kernel)
lemma z105 : V 3003 306 qa0 4 := trC 0xc32c61c91c41072452c8 z101 (by decide +kernel)
lemma z106 : V 3549 1300 qa0 4 := trC 0xc31c62c91042c71022c5288 z101 (by decide +kernel)
lemma z107 : V 3822 1062 qa0 4 := trC 0x2c31c60c92411c40472822852c8 z101 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z108 : V 4095 1334 qa0 6 := prove_submatASV (Q:=1334) (M:=4095) (A:=qa0) (K:=6) (target:=1334) (ngoal:=2761) (m60:=qn5) (guard:=133152) (binit:=137313) (lanes:=[(3003,5),(3549,5),(3822,5)]) (by decide +kernel) (bc z105 (bc z106 (bc z107 ball_nil))) (by decide +kernel)
lemma z109 : V 4095 1334 qa5 6 := trC 0x0 z108 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z110 : V 65535 30006 qa5 7 := prove_submatASV (Q:=30006) (M:=65535) (A:=qa5) (K:=7) (target:=30006) (ngoal:=35529) (m60:=qn11) (guard:=8521760) (binit:=8530082) (lanes:=[(47883,5),(53469,5),(61152,5),(4095,7)]) (by decide +kernel) (bc z102 (bc z103 (bc z104 (bc z109 ball_nil)))) (by decide +kernel)
lemma z111 : V 777975 234598 qa6 7 := trC 0x10438c2484d02891454cd38a18640e4cb38744f z110 (by decide +kernel)
lemma z112 : V 744128 200768 qa6 4 := trC 0x3832464c92c11844073021c5448 z101 (by decide +kernel)
lemma z113 : V 24311 5222 qa6 6 := trC 0x10424814524724638c28930b38a z108 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z114 : V 511 200 qa1 3 := prove_submatASV (Q:=200) (M:=511) (A:=qa1) (K:=3) (target:=200) (ngoal:=311) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z115 : V 3549 1296 qa0 3 := trC 0xc31c62c90c21852881842c7 z114 (by decide +kernel)
lemma z116 : V 3822 1538 qa0 3 := trC 0x1c30c62c91821c52880c1184247 z114 (by decide +kernel)
lemma z117 : V 3003 786 qa0 4 := trC 0xc31c62c91042c71c5248 z101 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z118 : V 4095 1810 qa0 6 := prove_submatASV (Q:=1810) (M:=4095) (A:=qa0) (K:=6) (target:=1810) (ngoal:=2285) (m60:=qn3) (guard:=133152) (binit:=137378) (lanes:=[(3549,4),(3822,4),(3003,5)]) (by decide +kernel) (bc z115 (bc z116 (bc z117 ball_nil))) (by decide +kernel)
lemma z119 : V 912411 361474 qa6 6 := trC 0x1041033883472852c64cc48b3c940a z118 (by decide +kernel)
lemma z120 : V 951229 426020 qa6 6 := trC 0x1041031022482071452464cc48b3c944a z118 (by decide +kernel)
lemma z121 : V 1014720 462912 qa6 6 := trC 0x2442031c11823883473052c64cc48b44940a z118 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z122 : V qn2 496742 qa6 9 := prove_submatASV (Q:=496742) (M:=qn2) (A:=qa6) (K:=9) (target:=496742) (ngoal:=551833) (m60:=1267650600228229401496703205375) (guard:=34905131040) (binit:=37086701857) (lanes:=[(777975,8),(744128,5),(24311,7),(912411,7),(951229,7),(1014720,7)]) (by decide +kernel) (bc z111 (bc z112 (bc z113 (bc z119 (bc z120 (bc z121 ball_nil)))))) (by decide +kernel)
lemma z123 : V 1030804401070 12099980 us4095 9 := trC 0x90514404114314294a2c91c69482c798f44e44b3cd98c9d45d39d0552511 z122 (by decide +kernel)
lemma z124 : V 811008 532480 qa6 3 := trC 0x3844c2343481 z54 (by decide +kernel)
lemma z125 : V 432 272 qa1 3 := trC 0x1442021031c1 z54 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z126 : V 511 337 qa1 5 := prove_submatASV (Q:=337) (M:=511) (A:=qa1) (K:=5) (target:=337) (ngoal:=174) (m60:=qn2) (guard:=32) (binit:=33) (lanes:=[(432,4)]) (by decide +kernel) (bc z125 ball_nil) (by decide +kernel)
lemma z127 : V 878618 598018 qa6 5 := trC 0x1033864c90c23454880c12c4407 z126 (by decide +kernel)
lemma z128 : V 879424 598080 qa6 5 := trC 0x2433864c94c23454881812c4407 z126 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z129 : V 4095 2834 qa0 5 := prove_submatASV (Q:=2834) (M:=4095) (A:=qa0) (K:=5) (target:=2834) (ngoal:=1261) (m60:=qn3) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z130 : V 951229 688164 qa6 5 := trC 0x1041031022482071452464cc48b3c944a z129 (by decide +kernel)
lemma z131 : V 511 90 qa46 4 := trC 0x2061841c5 z101 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z132 : V 4095 3674 qa46 5 := prove_submatASV (Q:=3674) (M:=4095) (A:=qa46) (K:=5) (target:=3674) (ngoal:=421) (m60:=qn3) (guard:=32) (binit:=32) (lanes:=[(511,5)]) (by decide +kernel) (bc z131 ball_nil) (by decide +kernel)
lemma z133 : V 48059 45362 qa5 5 := trC 0xc32c91c63cc3c710430a30830534b z132 (by decide +kernel)
lemma z134 : V 56797 54548 qa5 5 := trC 0xc31c92c63cc1071c430a1c210828538b z132 (by decide +kernel)
lemma z135 : V 61166 58406 qa5 5 := trC 0x2c31c90c63cc2410c704434a2822883c538b z132 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z136 : V 65535 62774 qa5 7 := prove_submatASV (Q:=62774) (M:=65535) (A:=qa5) (K:=7) (target:=62774) (ngoal:=2761) (m60:=qn10) (guard:=8521760) (binit:=8525921) (lanes:=[(48059,6),(56797,6),(61166,6),(4095,7)]) (by decide +kernel) (bc z133 (bc z134 (bc z135 (bc z109 ball_nil)))) (by decide +kernel)
lemma z137 : V 777975 758886 qa6 7 := trC 0x10438c2484d02891454cd38a18640e4cb38744f z136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z138 : V 4095 1330 qa0 6 := prove_submatASV (Q:=1330) (M:=4095) (A:=qa0) (K:=6) (target:=1330) (ngoal:=2765) (m60:=qn3) (guard:=2080) (binit:=2146) (lanes:=[(3549,4),(3003,5)]) (by decide +kernel) (bc z115 (bc z105 ball_nil)) (by decide +kernel)
lemma z139 : V 28539 9314 qa6 6 := trC 0x10410324820714520638c34b34938a z138 (by decide +kernel)
lemma z140 : V 30653 13348 qa6 6 := trC 0x10410310224820714524638c34b34930a z118 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z141 : V qn2 767078 qa6 9 := prove_submatASV (Q:=767078) (M:=qn2) (A:=qa6) (K:=9) (target:=767078) (ngoal:=281497) (m60:=qn12) (guard:=2233928386592) (binit:=2373532399845) (lanes:=[(811008,4),(878618,6),(879424,6),(951229,6),(777975,8),(28539,7),(30653,7)]) (by decide +kernel) (bc z124 (bc z127 (bc z128 (bc z130 (bc z137 (bc z139 (bc z140 ball_nil))))))) (by decide +kernel)
lemma z142 : V 1030800140190 549759590796 us4095 9 := trC 0x90590404190390294a2891c694828798f40e40b3cd98c9d45939d0552511 z141 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4095 : root 4095 := extension 4095 5 us4095 (fun w:Nat=>if w=63 then 68719476799 else if w=4032 then 137438957504 else if w=258048 then 274878164992 else if w=16515072 then 549772328960 else if w=67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(893353996291,343598178304,6),(962079065600,687196962816,6),(1455993962508,1374389567500,6),(893357989906,618475888640,6),(1308891283651,209379655808,6),(1825370540288,1236960018688,6),(1949921542144,1649269637120,6),(1796372431424,138515054592,6),(1308891283651,71940702336,6),(1825370540288,1099521065216,6),(1929515388928,275952959488,6),(1465657675797,1444182818820,7),(qn8,413390668032,7),(481036395406,274877948300,7),(1030804401070,12099980,9),(1030800140190,549759590796,9)]) (by decide +kernel) (bc z61 (bc z62 (bc z63 (bc z64 (bc z65 (bc z66 (bc z67 (bc z71 (bc z72 (bc z73 (bc z74 (bc z76 (bc z88 (bc z100 (bc z123 (bc z142 ball_nil)))))))))))))))))
abbrev us2047:List Nat:=[63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,558482096648,1116964193296]
lemma z143 : V 3848305377336 1099522113544 us2047 6 := trC 0xa469c9a03a450c8a425c4547581 z32 (by decide +kernel)
lemma z144 : V 3419880554496 3299617275904 us2047 6 := trC 0xa46909a038c47878815c5488582 z38 (by decide +kernel)
lemma z145 : V 3161095932846 687194767756 us2047 7 := trC 0xa489879459c69c40419c220ba49 z50 (by decide +kernel)
lemma z146 : V 3161096121216 824633762176 us2047 7 := trC 0xa489479c59862c4a4324120244c34b3c938a z50 (by decide +kernel)
lemma z147 : V 3848305377336 3298545369096 us2047 6 := trC 0xa469c9a03a44a471015c5548582 z38 (by decide +kernel)
lemma z148 : V 51 33 qa20 3 := trC 0x144103 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z149 : V 63 37 qa20 4 := prove_submatASV (Q:=37) (M:=63) (A:=qa20) (K:=4) (target:=37) (ngoal:=26) (m60:=511) (guard:=32) (binit:=32) (lanes:=[(51,4)]) (by decide +kernel) (bc z148 ball_nil) (by decide +kernel)
lemma z150 : V 365 265 qa11 4 := trC 0x206082204185203 z149 (by decide +kernel)
lemma z151 : V 60 36 qa20 3 := trC 0x144103142101 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z152 : V 63 36 qa20 4 := prove_submatASV (Q:=36) (M:=63) (A:=qa20) (K:=4) (target:=36) (ngoal:=27) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(60,4)]) (by decide +kernel) (bc z151 ball_nil) (by decide +kernel)
lemma z153 : V 438 272 qa11 4 := trC 0x2060822041c50811c3 z152 (by decide +kernel)
lemma z154 : V 455 257 qa11 4 := trC 0x2061c21840851c11c3 z152 (by decide +kernel)
lemma z155 : V 504 280 qa11 4 := trC 0x2061821c42051c1203 z149 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z156 : V 511 281 qa11 6 := prove_submatASV (Q:=281) (M:=511) (A:=qa11) (K:=6) (target:=281) (ngoal:=230) (m60:=qn2) (guard:=8521760) (binit:=8788065) (lanes:=[(365,5),(438,5),(455,5),(504,5)]) (by decide +kernel) (bc z150 (bc z153 (bc z154 (bc z155 ball_nil)))) (by decide +kernel)
lemma z157 : V 3848290926648 2199023353864 us2047 6 := trC 0xa49a089c71431020c14464053c4 z156 (by decide +kernel)
lemma z158 : V 3489661132800 2201170812928 us2047 6 := trC 0xa49a089478c38827c1446405344 z156 (by decide +kernel)
lemma z159 : V 3161096118318 412316901388 us2047 7 := trC 0xa489c794598698498304198244c3cb34938a z50 (by decide +kernel)
lemma z160 : V 3001108574208 621696557056 us2047 7 := trC 0xa489479059c64443433013c28cc7cb78984a z50 (by decide +kernel)
lemma z161 : V 3419880554496 1100594020352 us2047 6 := trC 0xa46909a038c57888825c4487581 z32 (by decide +kernel)
lemma z162 : V 3573426634752 3298544386048 us2047 6 := trC 0xa46985a044493884075c3502581 z40 (by decide +kernel)
lemma z163 : V 3456 2176 qa7 3 := trC 0x2c42832021c1 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z164 : V 63 52 qa20 3 := prove_submatASV (Q:=52) (M:=63) (A:=qa20) (K:=3) (target:=52) (ngoal:=11) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z165 : V 2605 2568 qa7 3 := trC 0x2c60822c42452c3 z164 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z166 : V 4095 2760 qa7 7 := prove_submatASV (Q:=2760) (M:=4095) (A:=qa7) (K:=7) (target:=2760) (ngoal:=1335) (m60:=qn3) (guard:=2080) (binit:=2275) (lanes:=[(3456,4),(2605,4)]) (by decide +kernel) (bc z163 (bc z165 ball_nil)) (by decide +kernel)
lemma z167 : V 3435974044850 2336462282880 us2047 7 := trC 0xa4c143a46449a0b102a0540894aa01404347 z166 (by decide +kernel)
lemma z168 : V 2885 2561 qa7 3 := trC 0x2c6202084245181183 z164 (by decide +kernel)
lemma z169 : V 2920 2568 qa7 3 := trC 0x2c62022c42451812c3 z164 (by decide +kernel)
lemma z170 : V 3126 3074 qa7 3 := trC 0x2c62c20842852812c3 z164 (by decide +kernel)
lemma z171 : V 3504 3200 qa7 3 := trC 0x2c62c22042852811c3 z164 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z172 : V 4095 3723 qa7 7 := prove_submatASV (Q:=3723) (M:=4095) (A:=qa7) (K:=7) (target:=3723) (ngoal:=372) (m60:=qn3) (guard:=8521760) (binit:=9320675) (lanes:=[(2885,4),(2920,4),(3126,4),(3504,4)]) (by decide +kernel) (bc z168 (bc z169 (bc z170 (bc z171 ball_nil)))) (by decide +kernel)
lemma z173 : V 3023657159468 3023657009420 us2047 7 := trC 0xa4c449a46a4398a387444a419cb3c8985442 z172 (by decide +kernel)
lemma z174 : V 61152 10816 qa3 5 := trC 0x3c63853441c91883c72c3282241 z29 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z175 : V 511 202 qa11 4 := prove_submatASV (Q:=202) (M:=511) (A:=qa11) (K:=4) (target:=202) (ngoal:=309) (m60:=qn2) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z176 : V 3003 786 qa12 4 := trC 0x2c92c72480c3246104245 z175 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z177 : V 4095 850 qa12 6 := prove_submatASV (Q:=850) (M:=4095) (A:=qa12) (K:=6) (target:=850) (ngoal:=3245) (m60:=qn3) (guard:=32) (binit:=33) (lanes:=[(3003,5)]) (by decide +kernel) (bc z176 ball_nil) (by decide +kernel)
lemma z178 : V 61695 12370 qa3 6 := trC 0x3cc38b30934a z177 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z179 : V 65535 15186 qa3 8 := prove_submatASV (Q:=15186) (M:=65535) (A:=qa3) (K:=8) (target:=15186) (ngoal:=50349) (m60:=qn9) (guard:=2080) (binit:=2146) (lanes:=[(61152,6),(61695,7)]) (by decide +kernel) (bc z174 (bc z178 ball_nil)) (by decide +kernel)
lemma z180 : V 3710866120758 412326895620 us2047 8 := trC 0xa50a0f94d98e144103041102448407985a065cc58b4c950a z179 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z181 : V 4095 868 qa12 7 := prove_submatASV (Q:=868) (M:=4095) (A:=qa12) (K:=7) (target:=868) (ngoal:=3227) (m60:=qn3) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z182 : V 2954937675819 206158471176 us2047 7 := trC 0xa4c9cb90994a1441434483c7305346 z181 (by decide +kernel)
lemma z183 : V 3092376637485 343597416460 us2047 7 := trC 0xa4c9cb90998a4443c33013821484473053c6 z181 (by decide +kernel)
lemma z184 : V 52236 18432 qa3 4 := trC 0x3c30c12c23863c4285 z13 (by decide +kernel)
lemma z185 : V 54 20 [7,9,18] 3 := trC 0x142101084143 z7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z186 : V 63 29 [7,9,18] 4 := prove_submatASV (Q:=29) (M:=63) (A:=[7,9,18]) (K:=4) (target:=29) (ngoal:=34) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(54,4)]) (by decide +kernel) (bc z185 ball_nil) (by decide +kernel)
lemma z187 : V 56576 22784 qa3 4 := trC 0x3c63853042c3282201 z186 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z188 : V 511 194 qa11 4 := prove_submatASV (Q:=194) (M:=511) (A:=qa11) (K:=4) (target:=194) (ngoal:=317) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z189 : V 3003 770 qa12 4 := trC 0x2c92c7248246104245243 z188 (by decide +kernel)
lemma z190 : V 3549 1344 qa12 4 := trC 0x2c92c72880c60040852832812c2 z188 (by decide +kernel)
lemma z191 : V 3822 1602 qa12 4 := trC 0x2c92872480c30c1246284245 z175 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z192 : V 4095 1858 qa12 6 := prove_submatASV (Q:=1858) (M:=4095) (A:=qa12) (K:=6) (target:=1858) (ngoal:=2237) (m60:=qn3) (guard:=133152) (binit:=137313) (lanes:=[(3003,5),(3549,5),(3822,5)]) (by decide +kernel) (bc z189 (bc z190 (bc z191 ball_nil))) (by decide +kernel)
lemma z193 : V 61695 28738 qa3 6 := trC 0x3cc30938b34a z192 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z194 : V 65535 31554 qa3 8 := prove_submatASV (Q:=31554) (M:=65535) (A:=qa3) (K:=8) (target:=31554) (ngoal:=33981) (m60:=qn9) (guard:=133152) (binit:=137443) (lanes:=[(52236,5),(56576,5),(61695,7)]) (by decide +kernel) (bc z184 (bc z187 (bc z193 ball_nil))) (by decide +kernel)
lemma z195 : V 3642146377781 1443118776324 us2047 8 := trC 0xa5090da0f98e144103102448905407a065cc48958b50a z194 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z196 : V 4095 292 qa2 6 := prove_submatASV (Q:=292) (M:=4095) (A:=qa2) (K:=6) (target:=292) (ngoal:=3803) (m60:=134217727) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z197 : V 30653 1160 qa9 6 := trC 0x24814520724624424324238c28934b30a z196 (by decide +kernel)
lemma z198 : V 7399 3202 qa9 6 := trC 0x1491861c30080450022872c4301 z70 (by decide +kernel)
lemma z199 : V 14798 2186 qa9 6 := trC 0x1861c33482c53020c7304341 z70 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z200 : V 32767 3210 qa9 8 := prove_submatASV (Q:=3210) (M:=32767) (A:=qa9) (K:=8) (target:=3210) (ngoal:=29557) (m60:=1125899906842623) (guard:=133152) (binit:=137313) (lanes:=[(30653,7),(7399,7),(14798,7)]) (by decide +kernel) (bc z197 (bc z198 (bc z199 ball_nil))) (by decide +kernel)
lemma z201 : V 3838627246080 278099206144 us2047 8 := trC 0xa4a906a099479884453014043423838cf78b88e7cc80d z200 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z202 : V 4095 345 qa7 6 := prove_submatASV (Q:=345) (M:=4095) (A:=qa7) (K:=6) (target:=345) (ngoal:=3750) (m60:=qn3) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z203 : V 61166 2658 qa3 6 := trC 0x3cc0c31c63c938b0c218538834a0c1384347 z202 (by decide +kernel)
lemma z204 : V 61695 4210 qa3 6 := trC 0x3cc3833463090cb38238500800a181344387 z202 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z205 : V 65535 7026 qa3 8 := prove_submatASV (Q:=7026) (M:=65535) (A:=qa3) (K:=8) (target:=7026) (ngoal:=58509) (m60:=qn9) (guard:=2080) (binit:=2145) (lanes:=[(61166,7),(61695,7)]) (by decide +kernel) (bc z203 (bc z204 ball_nil)) (by decide +kernel)
lemma z206 : V 3985745092666 137450070024 us2047 8 := trC 0xa50a0f9ce94d1441031421415cc58b54a4c9448407a469c5 z205 (by decide +kernel)
lemma z207 : V 3985745096320 549766930560 us2047 8 := trC 0xa50a0f94e9cd2c42831c22415cc58b4ca549448407946a45 z205 (by decide +kernel)
lemma z208 : V 30583 12388 qa35 6 := trC 0x20400310130224830714534628c34b30938a z138 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z209 : V 65535 12388 qa35 6 := prove_submatASV (Q:=12388) (M:=65535) (A:=qa35) (K:=6) (target:=12388) (ngoal:=53147) (m60:=36028797018963967) (guard:=32) (binit:=31) (lanes:=[(30583,7)]) (by decide +kernel) (bc z208 ball_nil) (by decide +kernel)
lemma z210 : V 46892494891 3221266440 qa16 6 := trC 0x74c60964a6cb1441434483053463c78d078d7ce84f z209 (by decide +kernel)
lemma z211 : V 30583 12386 qa35 6 := trC 0x20400310130228810738624c30b38934a z118 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z212 : V 65535 12386 qa35 6 := prove_submatASV (Q:=12386) (M:=65535) (A:=qa35) (K:=6) (target:=12386) (ngoal:=53149) (m60:=36028797018963967) (guard:=32) (binit:=31) (lanes:=[(30583,7)]) (by decide +kernel) (bc z211 ball_nil) (by decide +kernel)
lemma z213 : V 46892497600 3221266560 qa16 6 := trC 0x74c6096cb64a7441816431c24483053c73468d078d84f7ce z212 (by decide +kernel)
lemma z214 : V 30583 1334 qa3 6 := trC 0x30420310234824738c z108 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z215 : V 65535 1334 qa3 6 := prove_submatASV (Q:=1334) (M:=65535) (A:=qa3) (K:=6) (target:=1334) (ngoal:=64201) (m60:=qn10) (guard:=32) (binit:=31) (lanes:=[(30583,7)]) (by decide +kernel) (bc z214 ball_nil) (by decide +kernel)
lemma z216 : V 771943342 41356 qa16 6 := trC 0x75064d6cf68e1440411431422c82c524720644c68974b6ca z215 (by decide +kernel)
lemma z217 : V 54539264000 2156470272 qa16 6 := trC 0x74c8c34465c970b88240558864a7c13444c7 z202 (by decide +kernel)
lemma z218 : V 852176000 8986752 qa16 6 := trC 0x74c7434465c970b70240558864a5813444c7 z202 (by decide +kernel)
lemma z219 : V 954433592 10584072 qa16 6 := trC 0x74c1434465c970b1024055886ca0c13c4547 z202 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z220 : V 511 26 qa11 3 := prove_submatASV (Q:=26) (M:=511) (A:=qa11) (K:=3) (target:=26) (ngoal:=485) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z221 : V 3647 26 qa7 3 := trC 0x2c9247288 z220 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z222 : V 4095 474 qa7 4 := prove_submatASV (Q:=474) (M:=4095) (A:=qa7) (K:=4) (target:=474) (ngoal:=3621) (m60:=qn5) (guard:=32) (binit:=32) (lanes:=[(3647,4)]) (by decide +kernel) (bc z221 ball_nil) (by decide +kernel)
lemma z223 : V 48059 2866 qa3 4 := trC 0x3cc0c31c63c930a1043c734b1c5308 z222 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z224 : V 65535 2866 qa3 6 := prove_submatASV (Q:=2866) (M:=65535) (A:=qa3) (K:=6) (target:=2866) (ngoal:=62669) (m60:=qn10) (guard:=32) (binit:=33) (lanes:=[(48059,5)]) (by decide +kernel) (bc z223 ball_nil) (by decide +kernel)
lemma z225 : V 913275 19554 qa27 6 := trC 0x4d010424838c48f10320734b4cd14534940e40648a z224 (by decide +kernel)
lemma z226 : V 29224800 1068128 qa27 6 := trC 0x4d060424838c48f5c320734b40d5412054894ce5024ca z224 (by decide +kernel)
lemma z227 : V 1014750 22598 qa27 6 := trC 0x4d024410838c48f20324734b44d10120544940e24224648a z224 (by decide +kernel)
lemma z228 : V 623219 98 qa27 3 := trC 0x4c93c74081032462443c5 z220 (by decide +kernel)
lemma z229 : V 7569639 1048678 qa27 6 := trC 0x4445831c15824085475455863cc50b58940a z138 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z230 : V 33554431 1072230 qa27 9 := prove_submatASV (Q:=1072230) (M:=33554431) (A:=qa27) (K:=9) (target:=1072230) (ngoal:=32482201) (m60:=22300745198530623141535718272648361505980415) (guard:=545392672) (binit:=580266146) (lanes:=[(913275,7),(29224800,7),(1014750,7),(623219,4),(7569639,7)]) (by decide +kernel) (bc z225 (bc z226 (bc z227 (bc z228 (bc z229 ball_nil))))) (by decide +kernel)
lemma z231 : V 67628437438 2159542668 qa16 9 := trC 0x7548d92ca1455cf71389828914458e6d28572c814354d69181628714250c6507d57c67c174b z230 (by decide +kernel)
lemma z232 : V 61166 2668 qa13 6 := trC 0x3440412431423882452872863cc3493cb38a z108 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z233 : V 63 22 [3,12,48,21,42] 3 := prove_submatASV (Q:=22) (M:=63) (A:=[3,12,48,21,42]) (K:=3) (target:=22) (ngoal:=41) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z234 : V 438 148 qa47 3 := trC 0x1442060821031c51c1 z233 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z235 : V 511 212 qa47 5 := prove_submatASV (Q:=212) (M:=511) (A:=qa47) (K:=5) (target:=212) (ngoal:=299) (m60:=qn2) (guard:=32) (binit:=33) (lanes:=[(438,4)]) (by decide +kernel) (bc z234 ball_nil) (by decide +kernel)
lemma z236 : V 460551 197124 qa13 5 := trC 0x204286245407489448 z235 (by decide +kernel)
lemma z237 : V 721083 196648 qa13 5 := trC 0x1041c61c51c34074c9448 z235 (by decide +kernel)
lemma z238 : V 852189 65612 qa13 5 := trC 0x1c41061854c14034821c74c9408 z235 (by decide +kernel)
lemma z239 : V 975086 131180 qa13 6 := trC 0x3c44c31c13c23884874854c634c44b4c93ca z138 (by decide +kernel)
lemma z240 : V 978446 133644 qa13 6 := trC 0x3844832814823c84c72c538634c44b24948a z138 (by decide +kernel)
lemma z241 : V 487543 196708 qa13 6 := trC 0x30400310140234840714544638c44b40948a z138 (by decide +kernel)
lemma z242 : V 768779 199176 qa13 6 := trC 0x3040032014023484072454463cc30b3c94ca z138 (by decide +kernel)
lemma z243 : V 978656 133728 qa13 6 := trC 0x3844832811823c84c72c53c634c44b2493ca z118 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z244 : V qn2 199276 qa13 9 := prove_submatASV (Q:=199276) (M:=qn2) (A:=qa13) (K:=9) (target:=199276) (ngoal:=849299) (m60:=qn14) (guard:=9150170671482912) (binit:=9722056338716898) (lanes:=[(61166,7),(460551,6),(721083,6),(852189,6),(975086,7),(978446,7),(487543,7),(768779,7),(978656,7)]) (by decide +kernel) (bc z232 (bc z236 (bc z237 (bc z238 (bc z239 (bc z240 (bc z241 (bc z242 (bc z243 ball_nil))))))))) (by decide +kernel)
lemma z245 : V 16357848015 3221266828 qa16 9 := trC 0x60d60918579168f68b6078136d06cc24885464e64a6467d2 z244 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z246 : V qn5 3233653132 qa16 12 := prove_submatASV (Q:=3233653132) (M:=qn5) (A:=qa16) (K:=12) (target:=3233653132) (ngoal:=65485823603) (m60:=521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728255) (guard:=142971416741920) (binit:=151910402644325) (lanes:=[(46892494891,7),(46892497600,7),(771943342,7),(54539264000,7),(852176000,7),(954433592,7),(67628437438,10),(16357848015,10)]) (by decide +kernel) (bc z210 (bc z213 (bc z216 (bc z217 (bc z218 (bc z219 (bc z231 (bc z245 ball_nil)))))))) (by decide +kernel)
lemma z247 : V 4396989546495 3233653132 us2047 12 := trC 0xa5ea1d9199dc99b95a z246 (by decide +kernel)
lemma z248 : V 771 258 qa28 3 := trC 0x244202203 z54 (by decide +kernel)
lemma z249 : V 1285 260 qa28 3 := trC 0x284202 z54 (by decide +kernel)
lemma z250 : V 2448 384 qa28 3 := trC 0x2c42021c3101 z54 (by decide +kernel)
lemma z251 : V 1911 294 qa28 6 := trC 0x289246283188245242287244 z70 (by decide +kernel)
lemma z252 : V 3003 418 qa28 6 := trC 0x2c92462c30c80450020c7244 z70 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z253 : V 4095 422 qa28 8 := prove_submatASV (Q:=422) (M:=4095) (A:=qa28) (K:=8) (target:=422) (ngoal:=3673) (m60:=qn3) (guard:=545392672) (binit:=562448676) (lanes:=[(771,4),(1285,4),(2448,4),(1911,7),(3003,7)]) (by decide +kernel) (bc z248 (bc z249 (bc z250 (bc z251 (bc z252 ball_nil))))) (by decide +kernel)
lemma z254 : V 1580548060608 68719550848 us2047 8 := trC 0xa0c98b94a9099849031c2181408387346305 z253 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2047 : root 2047 := extension 2047 6 us2047 (fun w:Nat=>if w=1090785345 then 69810262081 else if w=2181570690 then 139620524162 else if w=4363141380 then 279241048324 else if w=8726282760 then 558482096648 else if w=17452565520 then 1116964193296 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(3848305377336,1099522113544,6),(3419880554496,3299617275904,6),(3161095932846,687194767756,7),(3161096121216,824633762176,7),(3848305377336,3298545369096,6),(3848290926648,2199023353864,6),(3489661132800,2201170812928,6),(3161096118318,412316901388,7),(3001108574208,621696557056,7),(3419880554496,1100594020352,6),(3573426634752,3298544386048,6),(3435974044850,2336462282880,7),(3023657159468,3023657009420,7),(3710866120758,412326895620,8),(2954937675819,206158471176,7),(3092376637485,343597416460,7),(3642146377781,1443118776324,8),(3838627246080,278099206144,8),(3985745092666,137450070024,8),(3985745096320,549766930560,8),(4396989546495,3233653132,12),(1580548060608,68719550848,8)]) (by decide +kernel) (bc z143 (bc z144 (bc z145 (bc z146 (bc z147 (bc z157 (bc z158 (bc z159 (bc z160 (bc z161 (bc z162 (bc z167 (bc z173 (bc z180 (bc z182 (bc z183 (bc z195 (bc z201 (bc z206 (bc z207 (bc z247 (bc z254 ball_nil)))))))))))))))))))))))
lemma z255 : V 195 66 qa38 3 := trC 0x21841c3 z7 (by decide +kernel)
lemma z256 : V 45 12 qa38 3 := trC 0x2081143 z7 (by decide +kernel)
lemma z257 : V 325 68 qa38 3 := trC 0x2081184203 z7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z258 : V 511 94 qa38 7 := prove_submatASV (Q:=94) (M:=511) (A:=qa38) (K:=7) (target:=94) (ngoal:=417) (m60:=qn2) (guard:=133152) (binit:=145635) (lanes:=[(195,4),(45,4),(325,4)]) (by decide +kernel) (bc z255 (bc z256 (bc z257 ball_nil))) (by decide +kernel)
lemma z259 : V 15267266574 2248146956 (inpA 3966) 7 := trC 0x410c30c27c78498086446c6685 z258 (by decide +kernel)
lemma sol3966 : root 3966 := killP (Ms:=15267266574) (Ks:=7) (by decide +kernel) z259
lemma z260 : V 13958696973 1073774604 (inpA 3999) 7 := trC 0x7868058443033823c13c9308847 z4 (by decide +kernel)
lemma sol3999 : root 3999 := killP (Ms:=13958696973) (Ks:=7) (by decide +kernel) z260
lemma z261 : V 13844532 9502724 (inpA 3067) 7 := trC 0x4064453844434024415895c8507 z4 (by decide +kernel)
lemma sol3067 : root 3067 := killP (Ms:=13844532) (Ks:=7) (by decide +kernel) z261
lemma z262 : V 23622410262 2147557380 (inpA 3838) 7 := trC 0x860448038827c1389408347 z4 (by decide +kernel)
lemma sol3838 : root 3838 := killP (Ms:=23622410262) (Ks:=7) (by decide +kernel) z262
lemma z263 : V 234938382 100704268 (inpA 3579) 7 := trC 0x3c63853443433423416c9688647 z24 (by decide +kernel)
lemma sol3579 : root 3579 := killP (Ms:=234938382) (Ks:=7) (by decide +kernel) z263
lemma z264 : V 234938382 100704268 (inpA 3963) 7 := trC 0x3463853c46436826c16896483c7 z24 (by decide +kernel)
lemma sol3963 : root 3963 := killP (Ms:=234938382) (Ks:=7) (by decide +kernel) z264
lemma z265 : V 234938382 100704268 (inpA 3582) 7 := trC 0xc60450843c33423816c9648687 z24 (by decide +kernel)
lemma sol3582 : root 3582 := killP (Ms:=234938382) (Ks:=7) (by decide +kernel) z265
lemma z266 : V qn6 1073774848 (inpA 3551) 7 := trC 0x8438017823c6384305249247248 z9 (by decide +kernel)
lemma sol3551 : root 3551 := killP (Ms:=qn6) (Ks:=7) (by decide +kernel) z266
lemma z267 : V 22900985856 1140916224 (inpA 3039) 7 := trC 0x883801782406384305709687608 z9 (by decide +kernel)
lemma sol3039 : root 3039 := killP (Ms:=22900985856) (Ks:=7) (by decide +kernel) z267
lemma z268 : V qn6 1073774848 (inpA 3835) 7 := trC 0x3833013c2206184245809787848 z9 (by decide +kernel)
lemma sol3835 : root 3835 := killP (Ms:=qn6) (Ks:=7) (by decide +kernel) z268
lemma z269 : V 22548664341 1073807364 (inpA 3070) 7 := trC 0x103102406304385889787808 z9 (by decide +kernel)
lemma sol3070 : root 3070 := killP (Ms:=22548664341) (Ks:=7) (by decide +kernel) z269
lemma z270 : V qn6 1073774848 (inpA 4027) 7 := trC 0x3033813c2786804845189248 z9 (by decide +kernel)
lemma sol4027 : root 4027 := killP (Ms:=qn6) (Ks:=7) (by decide +kernel) z270
lemma z271 : V qn6 1073774848 (inpA 3807) 7 := trC 0x8038417822062441853893c7308 z9 (by decide +kernel)
lemma sol3807 : root 3807 := killP (Ms:=qn6) (Ks:=7) (by decide +kernel) z271
lemma z272 : V 22548664341 1073807364 (inpA 4030) 7 := trC 0x3101102786884805309407388 z9 (by decide +kernel)
lemma sol4030 : root 4030 := killP (Ms:=22548664341) (Ks:=7) (by decide +kernel) z272
lemma z273 : V 195 66 qa29 3 := trC 0x41831c1 z54 (by decide +kernel)
lemma z274 : V 1539 514 qa29 3 := trC 0x4243281 z54 (by decide +kernel)
lemma z275 : V 45 12 qa29 3 := trC 0x4082003141 z54 (by decide +kernel)
lemma z276 : V 3647 542 qa29 6 := trC 0x90462472c1284288 z60 (by decide +kernel)
lemma z277 : V 4039 838 qa29 6 := trC 0x90430462472812c4248242285 z60 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z278 : V 4095 862 qa29 8 := prove_submatASV (Q:=862) (M:=4095) (A:=qa29) (K:=8) (target:=862) (ngoal:=3233) (m60:=qn3) (guard:=545392672) (binit:=562448676) (lanes:=[(195,4),(1539,4),(45,4),(3647,7),(4039,7)]) (by decide +kernel) (bc z273 (bc z274 (bc z275 (bc z276 (bc z277 ball_nil))))) (by decide +kernel)
lemma z279 : V 15032443790 2147525004 (inpA 4094) 8 := trC 0x8280b3882050c384c3c92460c17ca347384 z278 (by decide +kernel)
lemma sol4094 : root 4094 := killP (Ms:=15032443790) (Ks:=8) (by decide +kernel) z279
lemma z280 : V 119 54 qa21 4 := trC 0x186184002 z186 (by decide +kernel)
lemma z281 : V 204 132 qa21 3 := trC 0x1821c1084 z7 (by decide +kernel)
lemma z282 : V 3549 404 qa21 6 := trC 0x1831c61091820c50082812c42c7 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z283 : V 4095 438 qa21 8 := prove_submatASV (Q:=438) (M:=4095) (A:=qa21) (K:=8) (target:=438) (ngoal:=3657) (m60:=qn5) (guard:=133152) (binit:=137507) (lanes:=[(119,5),(204,4),(3549,7)]) (by decide +kernel) (bc z280 (bc z281 (bc z282 ball_nil))) (by decide +kernel)
lemma z284 : V 61218459648 1084588032 (inpA 3063) 8 := trC 0x5875c854648588b8cc84a7894034443c2301 z283 (by decide +kernel)
lemma sol3063 : root 3063 := killP (Ms:=61218459648) (Ks:=8) (by decide +kernel) z284
lemma z285 : V 1728 640 qa30 3 := trC 0x2842421c3181 z54 (by decide +kernel)
lemma z286 : V 2565 516 qa30 3 := trC 0x2c4242 z54 (by decide +kernel)
lemma z287 : V 2600 544 qa30 3 := trC 0x2c42421432c1 z54 (by decide +kernel)
lemma z288 : V 3647 550 qa30 6 := trC 0x2892c62431082c50c20c7244 z70 (by decide +kernel)
lemma z289 : V 4039 646 qa30 6 := trC 0x2c92862432c82c5182247244 z70 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z290 : V 4095 678 qa30 8 := prove_submatASV (Q:=678) (M:=4095) (A:=qa30) (K:=8) (target:=678) (ngoal:=3417) (m60:=qn3) (guard:=545392672) (binit:=562448676) (lanes:=[(1728,4),(2565,4),(2600,4),(3647,7),(4039,7)]) (by decide +kernel) (bc z285 (bc z286 (bc z287 (bc z288 (bc z289 ball_nil))))) (by decide +kernel)
lemma z291 : V 14176800781 1140883468 (inpA 4063) 8 := trC 0x78a30460780b38568808284c3c66c9303 z290 (by decide +kernel)
lemma sol4063 : root 4063 := killP (Ms:=14176800781) (Ks:=8) (by decide +kernel) z291
lemma z292 : V 503439390 100769804 (inpA 3839) 8 := trC 0x8210b0880c568370c6496c638140a3473c4 z278 (by decide +kernel)
lemma sol3839 : root 3839 := killP (Ms:=503439390) (Ks:=8) (by decide +kernel) z292
lemma z293 : V 16106189760 3221266816 (inpA 3935) 8 := trC 0x7c484180378224520720634c3c938b30a z46 (by decide +kernel)
lemma sol3935 : root 3935 := killP (Ms:=16106189760) (Ks:=8) (by decide +kernel) z293
lemma z294 : V 14180208640 1144291328 (inpA 4023) 8 := trC 0x48430160378250838568780654c3c96cb84a z46 (by decide +kernel)
lemma sol4023 : root 4023 := killP (Ms:=14180208640) (Ks:=8) (by decide +kernel) z294
lemma z295 : V 2885 836 qa10 4 := trC 0x2042c6082183245 z22 (by decide +kernel)
lemma z296 : V 438 404 qa10 4 := trC 0x2040821c31c1 z22 (by decide +kernel)
lemma z297 : V 3462 1412 qa10 4 := trC 0x2042c60821c32851c1 z22 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z298 : V 4095 2004 qa10 8 := prove_submatASV (Q:=2004) (M:=4095) (A:=qa10) (K:=8) (target:=2004) (ngoal:=2091) (m60:=qn3) (guard:=133152) (binit:=145635) (lanes:=[(2885,5),(438,5),(3462,5)]) (by decide +kernel) (bc z295 (bc z296 (bc z297 ball_nil))) (by decide +kernel)
lemma z299 : V 7518056455 3223068676 (inpA 3831) 8 := trC 0x50938680c48730478a4c83457cb z298 (by decide +kernel)
lemma sol3831 : root 3831 := killP (Ms:=7518056455) (Ks:=8) (by decide +kernel) z299
lemma z300 : V 11814044363 3224109192 (inpA 3575) 8 := trC 0x54924684c0c348748478a4c84c57cb z298 (by decide +kernel)
lemma sol3575 : root 3575 := killP (Ms:=11814044363) (Ks:=8) (by decide +kernel) z300
lemma z301 : V 22554169365 1075118084 (inpA 4091) 8 := trC 0x40a10488758130b58578848238c086809503 z290 (by decide +kernel)
lemma sol4091 : root 4091 := killP (Ms:=22554169365) (Ks:=8) (by decide +kernel) z301
lemma z302 : V 219 90 qa22 4 := trC 0x61821851c1183 z58 (by decide +kernel)
lemma z303 : V 1563 538 qa22 4 := trC 0x6242245281243 z58 (by decide +kernel)
lemma z304 : V 365 332 qa22 4 := trC 0x60c2184085203 z58 (by decide +kernel)
lemma z305 : V 2885 836 qa22 4 := trC 0x62421840852c1203 z58 (by decide +kernel)
lemma z306 : V 3647 542 qa22 6 := trC 0x92430c62472c1048282 z60 (by decide +kernel)
lemma z307 : V 4039 838 qa22 6 := trC 0x92431860472811c42482c2285 z60 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z308 : V 4095 862 qa22 8 := prove_submatASV (Q:=862) (M:=4095) (A:=qa22) (K:=8) (target:=862) (ngoal:=3233) (m60:=qn3) (guard:=34905131040) (binit:=35996448995) (lanes:=[(219,5),(1563,5),(365,5),(2885,5),(3647,7),(4039,7)]) (by decide +kernel) (bc z302 (bc z303 (bc z304 (bc z305 (bc z306 (bc z307 ball_nil)))))) (by decide +kernel)
lemma z309 : V 15032443790 2147525004 (inpA 3967) 8 := trC 0x417ca3471c408280b38820538384c3c97c6 z308 (by decide +kernel)
lemma sol3967 : root 3967 := killP (Ms:=15032443790) (Ks:=8) (by decide +kernel) z309
lemma z310 : V 2885 321 qa10 3 := trC 0x2062c2084185241243 z164 (by decide +kernel)
lemma z311 : V 438 400 qa10 3 := trC 0x2060822041c50811c3 z164 (by decide +kernel)
lemma z312 : V 3504 400 qa10 3 := trC 0x2062c22041c52811c3 z164 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z313 : V 4095 465 qa10 6 := prove_submatASV (Q:=465) (M:=4095) (A:=qa10) (K:=6) (target:=465) (ngoal:=3630) (m60:=qn3) (guard:=133152) (binit:=141474) (lanes:=[(2885,4),(438,4),(3504,4)]) (by decide +kernel) (bc z310 (bc z311 (bc z312 ball_nil))) (by decide +kernel)
lemma z314 : V 978656 58400 qa31 6 := trC 0x3c94cc4c61c334744a4444c138848b485342 z313 (by decide +kernel)
lemma z315 : V 838656 50176 qa31 3 := trC 0x3c64c22c4385481283 z164 (by decide +kernel)
lemma z316 : V 61166 58406 qa31 7 := trC 0x3cc3c91c60c334a3471c404138b388345382 z172 (by decide +kernel)
lemma z317 : V 908557 120068 qa31 7 := trC 0x3cc0c94c63c330a00740440138b3c8485382 z172 (by decide +kernel)
lemma z318 : V 766139 110642 qa31 7 := trC 0x3cc0c94c61c330a00740410134b0484454c2 z172 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z319 : V qn2 128310 qa31 10 := prove_submatASV (Q:=128310) (M:=qn2) (A:=qa31) (K:=10) (target:=128310) (ngoal:=920265) (m60:=qn12) (guard:=545392672) (binit:=579479971) (lanes:=[(978656,7),(838656,4),(61166,8),(908557,8),(766139,8)]) (by decide +kernel) (bc z314 (bc z315 (bc z316 (bc z317 (bc z318 ball_nil))))) (by decide +kernel)
lemma z320 : V 49404373934 2159583628 (inpA 2039) 10 := trC 0x5d08d444c44814450e81238a20608254f8535cb5472038cd7d1509805501 z319 (by decide +kernel)
lemma sol2039 : root 2039 := killP (Ms:=49404373934) (Ks:=10) (by decide +kernel) z320
lemma z321 : V 22554169365 1075118084 (inpA 3071) 8 := trC 0x10c88b58a409004783482301788807506385 z253 (by decide +kernel)
lemma sol3071 : root 3071 := killP (Ms:=22554169365) (Ks:=8) (by decide +kernel) z321
lemma z322 : V 14176800781 1140883468 (inpA 4031) 8 := trC 0x30c60b00a7893846836828013c86c7386845 z253 (by decide +kernel)
lemma sol4031 : root 4031 := killP (Ms:=14176800781) (Ks:=8) (by decide +kernel) z322
lemma z323 : V 3276 2124 qa5 4 := trC 0x1c62c2185281 z58 (by decide +kernel)
lemma z324 : V 43530 10760 qa5 4 := trC 0x3c60c22c43452c1243 z58 (by decide +kernel)
lemma z325 : V 2730 2600 qa5 4 := trC 0x1c60c22c41c52c1243 z58 (by decide +kernel)
lemma z326 : V 47883 14856 qa5 6 := trC 0x3c90c32c63073c4348245 z60 (by decide +kernel)
lemma z327 : V 45243 12328 qa5 6 := trC 0x1c93c60c31083050023c7344 z70 (by decide +kernel)
def tc328:TreeB:=(.branch 440 (.branch 200 (.branch 80 (.branch 40 (.leaf (24582,3,[6,8194])) (.leaf (20485,3,[4097,20480]))) (.branch 120 (.leaf (170,3,[10,34])) (.branch 160 (.leaf (3264,3,[1088,3072])) (.leaf (56784,6,[208,3328,4368,17472]))))) (.branch 320 (.branch 240 (.leaf (3264,3,[192,1088])) (.branch 280 (.leaf (39168,3,[2304,4352])) (.leaf (170,3,[34,160])))) (.branch 360 (.leaf (56784,6,[3328,4368,17472,53248])) (.branch 400 (.leaf (3590,5,[6,514,1542])) (.leaf (56784,6,[4368,7440,17472,53248])))))) (.branch 680 (.branch 560 (.branch 480 (.leaf (45243,5,[11,8226,12467,45056])) (.branch 520 (.leaf (3822,6,[14,224,546,1092,3598])) (.leaf (40970,3,[8194,40960])))) (.branch 600 (.leaf (39177,5,[9,4353,36873])) (.branch 640 (.leaf (47883,5,[11,4353,15107,45056])) (.leaf (3822,6,[224,546,558,1092,3584]))))) (.branch 800 (.branch 720 (.leaf (41130,5,[8226,40960,40970])) (.branch 760 (.leaf (3822,6,[14,546,738,1092])) (.leaf (20485,3,[5,4097])))) (.branch 840 (.leaf (39168,3,[4352,36864])) (.branch 880 (.leaf (56784,7,[3328,4368,17472,53248])) (.leaf (56589,5,[3328,4353,17421,53248])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc328:treeOK 65535 14956 tc328=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z328 : V 65535 14956 qa5 9 := prove_submatASVX (Q:=14956) (M:=65535) (A:=qa5) (K:=9) (target:=14956) (ngoal:=50579) (m60:=qn9) (guard:=545392672) (binit:=579488036) (lanes:=[(3276,5),(43530,5),(2730,5),(47883,7),(45243,7)]) (speedPick (marker5 tc328) oc328) (by decide +kernel) (bc z323 (bc z324 (bc z325 (bc z326 (bc z327 ball_nil))))) (by decide +kernel)
lemma z329 : V 16106189775 3221266828 (inpA 3583) 9 := trC 0x24885084c18578d78978780f80b2467ce7ca z328 (by decide +kernel)
lemma sol3583 : root 3583 := killP (Ms:=16106189775) (Ks:=9) (by decide +kernel) z329
lemma z330 : V 23254 18628 qa18 6 := trC 0x1c63092443871013852c8 z38 (by decide +kernel)
lemma z331 : V 216 136 qa44 3 := trC 0x1031821c1 z0 (by decide +kernel)
lemma z332 : V 360 264 qa44 3 := trC 0x143182201 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z333 : V 511 395 qa44 6 := prove_submatASV (Q:=395) (M:=511) (A:=qa44) (K:=6) (target:=395) (ngoal:=116) (m60:=qn2) (guard:=2080) (binit:=2210) (lanes:=[(216,4),(360,4)]) (by decide +kernel) (bc z331 (bc z332 ball_nil)) (by decide +kernel)
lemma z334 : V 29596 24716 qa18 6 := trC 0x1c4307081246389103385348342 z333 (by decide +kernel)
lemma z335 : V 14680526 2097356 qa18 6 := trC 0x1c62051845895c8547542541 z40 (by decide +kernel)
lemma z336 : V 14798 10444 qa18 7 := trC 0x1c62051841821813093482c7 z24 (by decide +kernel)
lemma z337 : V 15729135 3145932 qa18 8 := trC 0x14520720608458c5095cb54a z42 (by decide +kernel)
lemma z338 : V 119 66 qa39 4 := trC 0x46002084005183 z152 (by decide +kernel)
lemma z339 : V 170 130 qa39 3 := trC 0x440431421c1 z0 (by decide +kernel)
lemma z340 : V 3822 1730 qa39 6 := trC 0x441472410461c92c32c5048282 z333 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z341 : V 4095 1986 qa39 8 := prove_submatASV (Q:=1986) (M:=4095) (A:=qa39) (K:=8) (target:=1986) (ngoal:=2109) (m60:=qn5) (guard:=133152) (binit:=137507) (lanes:=[(119,5),(170,4),(3822,7)]) (by decide +kernel) (bc z338 (bc z339 (bc z340 ball_nil))) (by decide +kernel)
lemma z342 : V 980896 450688 qa18 8 := trC 0x1c214124420330628538834744a3c94cc48b z341 (by decide +kernel)
lemma z343 : V 432 272 qa40 3 := trC 0x1041431c2201 z0 (by decide +kernel)
lemma z344 : V 511 346 qa40 6 := trC 0x1061c90431041c7041 z38 (by decide +kernel)
lemma z345 : V 1563 538 qa40 4 := trC 0x104286103245 z22 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z346 : V 4095 858 qa40 8 := prove_submatASV (Q:=858) (M:=4095) (A:=qa40) (K:=8) (target:=858) (ngoal:=3237) (m60:=qn5) (guard:=133152) (binit:=145508) (lanes:=[(432,4),(511,7),(1563,5)]) (by decide +kernel) (bc z343 (bc z344 (bc z345 ball_nil))) (by decide +kernel)
lemma z347 : V 23091926 2115780 qa18 8 := trC 0x1c558b30808224660c38930318454a607301 z346 (by decide +kernel)
def tc348:TreeB:=(.branch 240 (.branch 120 (.branch 40 (.leaf (21120,3,[16896,20480])) (.branch 80 (.leaf (29568,5,[16896,21120,28672])) (.leaf (675840,3,[540672,655360])))) (.branch 160 (.leaf (6150,3,[2050,6144])) (.branch 200 (.leaf (23238,6,[6,2114,6342,22528])) (.leaf (29596,6,[28,924,8456,16912]))))) (.branch 360 (.branch 280 (.leaf (807808,6,[541184,786688,806912])) (.branch 320 (.leaf (6342,4,[6,2114,6144])) (.leaf (262538,5,[10,262146,262410])))) (.branch 440 (.branch 400 (.leaf (6150,3,[6,2050])) (.leaf (744128,5,[541184,723008,743488]))) (.branch 480 (.leaf (20500,3,[16400,20480])) (.leaf (15744495,6,[7399,1063969,1063983,2099266]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc348:treeOK 33554431 3664076 tc348=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z348 : V 33554431 3664076 qa18 12 := prove_submatASVX (Q:=3664076) (M:=33554431) (A:=qa18) (K:=12) (target:=3664076) (ngoal:=29890355) (m60:=qn13) (guard:=2233928386592) (binit:=2443359443301) (lanes:=[(23254,7),(29596,7),(14680526,7),(14798,8),(15729135,9),(980896,9),(23091926,9)]) (speedPick (marker5 tc348) oc348) (by decide +kernel) (bc z330 (bc z334 (bc z335 (bc z336 (bc z337 (bc z342 (bc z347 ball_nil))))))) (by decide +kernel)
lemma z349 : V 33294251999 3225264524 (inpA 3821) 12 := trC 0x20881738d51228a89940f81418679540b49040985848e5534077d67cc811 z348 (by decide +kernel)
lemma sol3821 : root 3821 := killP (Ms:=33294251999) (Ks:=12) (by decide +kernel) z349
lemma z350 : V 330 72 qa17 3 := trC 0x184203181 z0 (by decide +kernel)
lemma z351 : V 28539 26696 qa17 7 := trC 0x18c14324604b0020c818a384347 z166 (by decide +kernel)
lemma z352 : V 3341 1281 qa41 3 := trC 0x60c20842052c1283 z164 (by decide +kernel)
lemma z353 : V 119 83 qa41 4 := trC 0x4086103185181 z22 (by decide +kernel)
lemma z354 : V 187 147 qa41 4 := trC 0x40061031c5 z22 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z355 : V 4095 2003 qa41 7 := prove_submatASV (Q:=2003) (M:=4095) (A:=qa41) (K:=7) (target:=2003) (ngoal:=2092) (m60:=4294967295) (guard:=133152) (binit:=141475) (lanes:=[(3341,4),(119,5),(187,5)]) (by decide +kernel) (bc z352 (bc z353 (bc z354 ball_nil))) (by decide +kernel)
lemma z356 : V 1014720 485568 qa17 7 := trC 0x1812442031c24094cc48b44a4c5388347306 z355 (by decide +kernel)
lemma z357 : V 14798 10444 qa17 7 := trC 0x1862051c42c33423013492c7 z24 (by decide +kernel)
lemma z358 : V 15729135 3145932 qa17 8 := trC 0x1882051475445c150358258c5495cb50a z42 (by decide +kernel)
lemma z359 : V 24141536 3164352 qa17 8 := trC 0x1841412431c22c828538730654c50960b58a z46 (by decide +kernel)
lemma z360 : V 15744480 3156160 qa17 8 := trC 0x1841412031c22c828534730654c5095cb58a z46 (by decide +kernel)
lemma z361 : V 102 36 qa36 3 := trC 0x144183181 z0 (by decide +kernel)
lemma z362 : V 4095 3620 qa36 7 := trC 0x14c1031c618904b0020c50c8181 z166 (by decide +kernel)
lemma z363 : V 61695 28708 qa36 7 := trC 0x14c1c310618904b0c200534a3c1304387 z166 (by decide +kernel)
lemma z364 : V 65520 32288 qa36 7 := trC 0x14c1091c61831071c428134b3083c5382 z172 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z365 : V 65535 32292 qa36 9 := prove_submatASV (Q:=32292) (M:=65535) (A:=qa36) (K:=9) (target:=32292) (ngoal:=33243) (m60:=qn9) (guard:=8521760) (binit:=8788069) (lanes:=[(102,4),(4095,8),(61695,8),(65520,8)]) (by decide +kernel) (bc z361 (bc z362 (bc z363 (bc z364 ball_nil)))) (by decide +kernel)
lemma z366 : V 913275 387144 qa17 9 := trC 0x1862ca40e1852893cd2c818438c4d028728340b48f z365 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z367 : V 33554431 3664076 qa17 12 := prove_submatASV (Q:=3664076) (M:=33554431) (A:=qa17) (K:=12) (target:=3664076) (ngoal:=29890355) (m60:=qn13) (guard:=142971416741920) (binit:=151976940816680) (lanes:=[(330,4),(28539,8),(1014720,8),(14798,8),(15729135,9),(24141536,9),(15744480,9),(913275,10)]) (by decide +kernel) (bc z350 (bc z351 (bc z356 (bc z357 (bc z358 (bc z359 (bc z360 (bc z366 ball_nil)))))))) (by decide +kernel)
lemma z368 : V 33294251999 3225264524 (inpA 3949) 12 := trC 0x1c77d64d134c28a89959458f1c679549030b20881779280d8098587d37ce z367 (by decide +kernel)
lemma sol3949 : root 3949 := killP (Ms:=33294251999) (Ks:=12) (by decide +kernel) z368
lemma z369 : V 187 57 qa48 4 := trC 0x1041c61c20031c1 z22 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z370 : V 4095 381 qa48 7 := prove_submatASV (Q:=381) (M:=4095) (A:=qa48) (K:=7) (target:=381) (ngoal:=3714) (m60:=qn3) (guard:=32) (binit:=34) (lanes:=[(187,5)]) (by decide +kernel) (bc z369 ball_nil) (by decide +kernel)
lemma z371 : V 16235520 1291264 qa37 7 := trC 0x3c54884064475095cc54a58b5813445c2303 z370 (by decide +kernel)
lemma z372 : V 22729749 1741828 qa37 7 := trC 0x3c50085062874c93cc60a38b441084582303 z370 (by decide +kernel)
lemma z373 : V 710325 693284 qa37 7 := trC 0x3c50082874c93cc38b441084442303 z370 (by decide +kernel)
lemma z374 : V 20546163 1671266 qa37 7 := trC 0x3c50085065074c93cc60a60b401044542503 z370 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z375 : V 33554431 1815654 qa37 11 := prove_submatASV (Q:=1815654) (M:=33554431) (A:=qa37) (K:=11) (target:=1815654) (ngoal:=31738777) (m60:=qn13) (guard:=8521760) (binit:=9320675) (lanes:=[(16235520,8),(22729749,8),(710325,8),(20546163,8)]) (by decide +kernel) (bc z371 (bc z372 (bc z373 (bc z374 ball_nil)))) (by decide +kernel)
lemma z376 : V 66588503998 2159649164 (inpA 3959) 11 := trC 0x4d00417d51c634b5d41c58d92ca44f5931c489834940e5521c38572c888d7d12c28167c780c z375 (by decide +kernel)
lemma sol3959 : root 3959 := killP (Ms:=66588503998) (Ks:=11) (by decide +kernel) z376
lemma z377 : V 1040441406 100769804 (inpA 2046) 9 := trC 0x14a1090480c60877457046436c168244f40e40d3cb44c z52 (by decide +kernel)
lemma sol2046 : root 2046 := killP (Ms:=1040441406) (Ks:=9) (by decide +kernel) z377
lemma z378 : V 980896 41088 qa23 6 := trC 0x4c84854473c62442014c33c238c34930b30a z196 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z379 : V 4095 804 qa12 6 := prove_submatASV (Q:=804) (M:=4095) (A:=qa12) (K:=6) (target:=804) (ngoal:=3291) (m60:=4294967295) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z380 : V 885627 98376 qa23 6 := trC 0x4cc48b3c940a4083c71453c63c43c3 z379 (by decide +kernel)
lemma z381 : V 912411 108552 qa23 7 := trC 0x4cc48b3c940a1041033883474854c6 z181 (by decide +kernel)
lemma z382 : V 754423 98500 qa23 7 := trC 0x4cc44b3c940a104408407145406 z181 (by decide +kernel)
lemma z383 : V 473550 75980 qa23 7 := trC 0x4443011c31c248834520744640c40940b48a z99 (by decide +kernel)
lemma z384 : V 439725 41100 qa23 8 := trC 0x3ca28414744b30508248c346443 z290 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z385 : V qn2 108748 qa23 10 := prove_submatASV (Q:=108748) (M:=qn2) (A:=qa23) (K:=10) (target:=108748) (ngoal:=939827) (m60:=qn14) (guard:=34905131040) (binit:=36012959971) (lanes:=[(980896,7),(885627,7),(912411,8),(754423,8),(473550,8),(439725,9)]) (by decide +kernel) (bc z378 (bc z380 (bc z381 (bc z382 (bc z383 (bc z384 ball_nil)))))) (by decide +kernel)
lemma z386 : V 50466061295 3221266828 (inpA 2015) 10 := trC 0x8d48538127907d12ca2c92c81862c780f78e80d80b78c785 z385 (by decide +kernel)
lemma sol2015 : root 2015 := killP (Ms:=50466061295) (Ks:=10) (by decide +kernel) z386
lemma z387 : V 3549 2369 qa2 6 := trC 0x1c61091830c50081822c42c7281 z32 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z388 : V 4095 2913 qa2 7 := prove_submatASV (Q:=2913) (M:=4095) (A:=qa2) (K:=7) (target:=2913) (ngoal:=1182) (m60:=qn5) (guard:=32) (binit:=32) (lanes:=[(3549,7)]) (by decide +kernel) (bc z387 ball_nil) (by decide +kernel)
lemma z389 : V 1014720 733248 qa19 7 := trC 0x3882c53473062443412033824cc40948b44a z388 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z390 : V 4095 2915 qa2 7 := prove_submatASV (Q:=2915) (M:=4095) (A:=qa2) (K:=7) (target:=2915) (ngoal:=1180) (m60:=qn3) (guard:=32) (binit:=32) (lanes:=[(3549,7)]) (by decide +kernel) (bc z387 ball_nil) (by decide +kernel)
lemma z391 : V 1013790 733190 qa19 7 := trC 0x3882c53473062c40412c32c24cc40948b44a z390 (by decide +kernel)
lemma z392 : V 3462 2176 qa10 4 := trC 0x2032012c21c62c4285 z13 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z393 : V 4095 2753 qa10 6 := prove_submatASV (Q:=2753) (M:=4095) (A:=qa10) (K:=6) (target:=2753) (ngoal:=1342) (m60:=qn3) (guard:=32) (binit:=33) (lanes:=[(3462,5)]) (by decide +kernel) (bc z392 ball_nil) (by decide +kernel)
lemma z394 : V 947100 667652 qa19 6 := trC 0x3892461034cc3483850c248b30734438144a z393 (by decide +kernel)
lemma z395 : V 845625 566304 qa19 6 := trC 0x3891062434cc3480c538248b4870043ca z393 (by decide +kernel)
lemma z396 : V 24311 5222 qa19 7 := trC 0x3882c728530628404324c24b30938a z50 (by decide +kernel)
lemma z397 : V 31710 12358 qa19 7 := trC 0x38c38b34930a3041833411c2108107305306 z181 (by decide +kernel)
lemma z398 : V 28539 9314 qa19 7 := trC 0x38c38b34938a104043101102388345 z181 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z399 : V qn2 767078 qa19 10 := prove_submatASV (Q:=767078) (M:=qn2) (A:=qa19) (K:=10) (target:=767078) (ngoal:=281497) (m60:=qn12) (guard:=2233928386592) (binit:=2373549176994) (lanes:=[(1014720,8),(1013790,8),(947100,7),(845625,7),(24311,8),(31710,8),(28539,8)]) (by decide +kernel) (bc z389 (bc z391 (bc z394 (bc z395 (bc z396 (bc z397 (bc z398 ball_nil))))))) (by decide +kernel)
lemma z400 : V 16510910 12165516 (inpA 2043) 10 := trC 0x44f44c40e40b3cd14508214408114344a2074091c64485d45115935d0552 z399 (by decide +kernel)
lemma sol2043 : root 2043 := killP (Ms:=16510910) (Ks:=10) (by decide +kernel) z400
lemma z401 : V 30653 24716 qa24 6 := trC 0x14824720620500420300220128c38b34a309 z48 (by decide +kernel)
lemma z402 : V 28791 12324 qa42 5 := trC 0x106185184009088047303382341 z29 (by decide +kernel)
lemma z403 : V 56589 7172 qa42 6 := trC 0x90063030c82c53c2307284381 z70 (by decide +kernel)
lemma z404 : V 4095 3620 qa42 6 := trC 0x10c1c318618900b0c21c50c818a0c1 z202 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z405 : V 65535 15908 qa42 8 := prove_submatASV (Q:=15908) (M:=65535) (A:=qa42) (K:=8) (target:=15908) (ngoal:=49627) (m60:=qn11) (guard:=133152) (binit:=137314) (lanes:=[(28791,6),(56589,7),(4095,7)]) (by decide +kernel) (bc z402 (bc z403 (bc z404 ball_nil))) (by decide +kernel)
lemma z406 : V 913275 125000 qa24 8 := trC 0x1452893cd24814438c4d028714334b48f34648a40e z405 (by decide +kernel)
lemma z407 : V 710304 49280 qa24 7 := trC 0x1432411c23c64c4445289387308 z9 (by decide +kernel)
lemma z408 : V 439712 41088 qa24 7 := trC 0x1432011c23c6484445289347308 z9 (by decide +kernel)
lemma z409 : V 492015 98508 qa24 8 := trC 0x1482071452063c448344140244c3cb48940a z34 (by decide +kernel)
lemma z410 : V 32767 26828 qa24 9 := trC 0x14a14914818600500400304128f28e28d2cb z52 (by decide +kernel)
def tc411:TreeB:=(.branch 320 (.branch 160 (.branch 80 (.branch 40 (.leaf (12672,3,[4224,12288])) (.leaf (21120,3,[4224,20480]))) (.branch 120 (.leaf (543744,3,[526336,540672])) (.leaf (12672,3,[8448,12288])))) (.branch 240 (.branch 200 (.leaf (30592,5,[9472,12672,21120,29696])) (.leaf (607232,3,[17408,540672]))) (.branch 280 (.leaf (439712,6,[13312,33824,135296,425984])) (.leaf (507360,6,[13728,15360,135296,405888]))))) (.branch 480 (.branch 400 (.branch 360 (.leaf (845625,6,[25,25600,270600,541200,819200])) (.leaf (710304,6,[21504,33824,135296,688128]))) (.branch 440 (.leaf (21120,3,[16896,20480])) (.leaf (30592,6,[12672,21120,29696])))) (.branch 560 (.branch 520 (.leaf (777952,6,[22176,23552,135296,676480])) (.leaf (372075,6,[11,270600,362562,371778]))) (.branch 600 (.leaf (12736,5,[4224,12288,12672])) (.leaf (372075,6,[11,297,270600,362562]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc411:treeOK qn2 125132 tc411=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z411 : V qn2 125132 qa24 11 := prove_submatASVX (Q:=125132) (M:=qn2) (A:=qa24) (K:=11) (target:=125132) (ngoal:=923443) (m60:=qn12) (guard:=34905131040) (binit:=36013226148) (lanes:=[(30653,7),(913275,9),(710304,8),(439712,8),(492015,9),(32767,10)]) (speedPick (marker5 tc411) oc411) (by decide +kernel) (bc z401 (bc z406 (bc z407 (bc z408 (bc z409 (bc z410 ball_nil)))))) (by decide +kernel)
lemma z412 : V 33286125535 3221332364 (inpA 4013) 11 := trC 0x18628a2892882877908948538127d130b7cf78e7cd78c z411 (by decide +kernel)
lemma sol4013 : root 4013 := killP (Ms:=33286125535) (Ks:=11) (by decide +kernel) z412
lemma z413 : V 48059 4994 qa45 7 := trC 0xcb3ca1c91c40033021013c8307346345 z87 (by decide +kernel)
lemma z414 : V 30583 5954 qa45 7 := trC 0x20410110330224814530734628c30934b38a z75 (by decide +kernel)
def tc415:TreeB:=(.branch 800 (.branch 400 (.branch 200 (.branch 80 (.branch 40 (.leaf (170,3,[34,160])) (.leaf (20560,3,[80,4112]))) (.branch 120 (.leaf (2448,3,[144,272,2192])) (.branch 160 (.leaf (170,3,[136,160])) (.leaf (13059,4,[3,4353,12288]))))) (.branch 280 (.branch 240 (.leaf (13059,4,[3,8706,12288])) (.leaf (20560,3,[80,16448]))) (.branch 320 (.leaf (21840,4,[80,4368,4432,20480])) (.branch 360 (.leaf (102,3,[34,96])) (.leaf (56784,6,[208,4368,34944,53248])))))) (.branch 600 (.branch 480 (.branch 440 (.leaf (12291,3,[4097,12288])) (.leaf (2448,3,[272,2304]))) (.branch 520 (.leaf (56784,6,[208,17472,34944,53248])) (.branch 560 (.leaf (2720,3,[160,544,2208])) (.leaf (3822,6,[14,224,1092,2184]))))) (.branch 680 (.branch 640 (.leaf (3822,6,[14,224,546,2184])) (.leaf (12291,3,[3,8194]))) (.branch 720 (.leaf (1126,5,[34,96,102])) (.branch 760 (.leaf (30471,5,[4353,8711,17412,28672])) (.leaf (2730,5,[10,170,546,2184]))))))) (.branch 1200 (.branch 1000 (.branch 880 (.branch 840 (.leaf (37008,3,[144,4112,32912])) (.leaf (39312,5,[4368,34944,36864,37008]))) (.branch 920 (.leaf (3814,5,[224,546,1092,2182])) (.branch 960 (.leaf (1638,4,[6,64,96,546])) (.leaf (48048,6,[176,4368,4528,8736,45056]))))) (.branch 1080 (.branch 1040 (.leaf (3003,6,[11,176,273,546,690])) (.leaf (21584,5,[80,4112,20560]))) (.branch 1120 (.leaf (48048,5,[176,2720,8736,34944])) (.branch 1160 (.leaf (15105,4,[1,4353,8704,12288])) (.leaf (3003,5,[176,273,555,690,2184])))))) (.branch 1400 (.branch 1280 (.branch 1240 (.leaf (2448,3,[144,2176])) (.leaf (30471,5,[7,8706,17412,28929]))) (.branch 1320 (.leaf (21840,4,[80,4432,17472,20480])) (.branch 1360 (.leaf (1638,4,[6,96,610,1092])) (.leaf (54736,5,[208,4368,17472,53376]))))) (.branch 1520 (.branch 1440 (.leaf (30576,5,[4368,8736,17520,21872,28672])) (.branch 1480 (.leaf (2720,3,[160,2176])) (.leaf (3822,5,[14,224,546,2280])))) (.branch 1560 (.leaf (4025,6,[273,553,1200,2184])) (.branch 1600 (.leaf (3003,5,[176,273,555,819])) (.leaf (3814,6,[6,224,546,1638]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc415:treeOK 65535 6082 tc415=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z415 : V 65535 6082 qa45 9 := prove_submatASVX (Q:=6082) (M:=65535) (A:=qa45) (K:=9) (target:=6082) (ngoal:=59453) (m60:=qn11) (guard:=2080) (binit:=2145) (lanes:=[(48059,8),(30583,8)]) (speedPick (marker5 tc415) oc415) (by decide +kernel) (bc z413 (bc z414 ball_nil)) (by decide +kernel)
lemma z416 : V 31146235712 1077248256 (inpA 4087) 9 := trC 0x58c54b48950a54450318148289084f78d80e408887785846 z415 (by decide +kernel)
lemma sol4087 : root 4087 := killP (Ms:=31146235712) (Ks:=9) (by decide +kernel) z416
lemma z417 : V 1911 322 qa49 7 := trC 0x186104185289287248 z9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z418 : V 4095 322 qa49 8 := prove_submatASV (Q:=322) (M:=4095) (A:=qa49) (K:=8) (target:=322) (ngoal:=3773) (m60:=134217727) (guard:=32) (binit:=32) (lanes:=[(1911,8)]) (by decide +kernel) (bc z417 ball_nil) (by decide +kernel)
lemma z419 : V 61695 4162 qa43 8 := trC 0x38b3cc30934a z418 (by decide +kernel)
lemma z420 : V 3647 546 qa50 7 := trC 0x2c9247288 z9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z421 : V 4095 738 qa50 8 := prove_submatASV (Q:=738) (M:=4095) (A:=qa50) (K:=8) (target:=738) (ngoal:=3357) (m60:=qn3) (guard:=32) (binit:=32) (lanes:=[(3647,8)]) (by decide +kernel) (bc z420 ball_nil) (by decide +kernel)
lemma z422 : V 30583 4930 qa43 8 := trC 0x38c28918634b24818530a347344 z421 (by decide +kernel)
lemma z423 : V 3822 2626 qa43 6 := trC 0x862891830c52c82c22c4247241 z32 (by decide +kernel)
def tc424:TreeB:=(.branch 1120 (.branch 560 (.branch 280 (.branch 120 (.branch 40 (.leaf (3264,3,[192,2176])) (.branch 80 (.leaf (20560,3,[4112,20480])) (.leaf (12291,3,[8194,12288])))) (.branch 200 (.branch 160 (.leaf (12291,3,[4097,12288])) (.leaf (20560,3,[80,4112]))) (.branch 240 (.leaf (56797,6,[208,3328,4369,34952,53248])) (.leaf (56797,6,[208,3328,4369,53248,55432]))))) (.branch 400 (.branch 320 (.leaf (102,3,[34,96])) (.branch 360 (.leaf (3264,3,[2176,3072])) (.leaf (118,5,[16,84,112])))) (.branch 480 (.branch 440 (.leaf (8294,5,[8192,8198,8226])) (.leaf (3536,5,[208,272,1360,3328]))) (.branch 520 (.leaf (3549,5,[208,2184,3276,3328])) (.leaf (3816,5,[224,736,2184,3616])))))) (.branch 840 (.branch 680 (.branch 600 (.leaf (3822,5,[204,224,546,2184])) (.branch 640 (.leaf (56797,6,[3328,4369,34952,53248,56589])) (.leaf (12374,5,[4112,4176,8194,12288])))) (.branch 760 (.branch 720 (.leaf (28791,6,[112,119,8226,12339])) (.leaf (3822,6,[224,546,1638,3584]))) (.branch 800 (.leaf (64783,5,[3328,4353,8194,63496])) (.leaf (56797,7,[208,3536,4369,34952,53248]))))) (.branch 960 (.branch 880 (.leaf (20566,5,[80,4112,20480,20482])) (.branch 920 (.leaf (3310,6,[34,224,2184,3072,3276])) (.leaf (11776,3,[8704,10240])))) (.branch 1040 (.branch 1000 (.leaf (238,4,[170,204,224])) (.leaf (56797,6,[208,4369,34952,53248,56576]))) (.branch 1080 (.leaf (1911,6,[112,273,546,1792,1799])) (.leaf (28759,5,[80,4113,8194,28672]))))))) (.branch 1680 (.branch 1400 (.branch 1240 (.branch 1160 (.leaf (56797,7,[3328,4369,34952,53248,53456])) (.branch 1200 (.leaf (28791,6,[7,112,4113,8226])) (.leaf (56797,6,[208,1365,3328,4369])))) (.branch 1320 (.branch 1280 (.leaf (12403,5,[112,4113,8226,12288])) (.leaf (3822,5,[224,546,1092,3584]))) (.branch 1360 (.leaf (28791,6,[112,8226,16452,28672])) (.leaf (4304,3,[4112,4224]))))) (.branch 1520 (.branch 1440 (.leaf (56669,6,[80,3328,4369,34824,53248])) (.branch 1480 (.leaf (56797,6,[208,3328,3549,4369,34952])) (.leaf (255,5,[51,170,240])))) (.branch 1600 (.branch 1560 (.leaf (56797,7,[208,3328,4369,34952,53456])) (.leaf (40405,6,[208,3328,4369,39040,39120]))) (.branch 1640 (.leaf (48399,6,[3328,4353,8194,34824,45056])) (.leaf (102,3,[68,96])))))) (.branch 1960 (.branch 1800 (.branch 1720 (.leaf (65503,7,[3840,4369,8914,34952,61440])) (.branch 1760 (.leaf (1908,6,[272,368,544,1824])) (.leaf (1632,3,[96,544])))) (.branch 1880 (.branch 1840 (.leaf (28791,6,[112,4113,12339,28784])) (.leaf (28786,5,[112,4112,8226,28672]))) (.branch 1920 (.leaf (56797,6,[208,3328,4369,39321,53456])) (.leaf (28791,6,[112,8226,12288,12339]))))) (.branch 2080 (.branch 2000 (.leaf (28791,6,[8226,12339,28672,28679])) (.branch 2040 (.leaf (449,3,[192,384])) (.leaf (28791,6,[112,8226,12339,28672,28706])))) (.branch 2160 (.branch 2120 (.leaf (28791,6,[112,12339,20565,28672])) (.leaf (3822,5,[224,2184,3276,3618]))) (.branch 2200 (.leaf (20560,3,[80,16448])) (.leaf (36950,4,[80,4112,36866,36880]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc424:treeOK 65535 6978 tc424=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z424 : V 65535 6978 qa43 10 := prove_submatASVX (Q:=6978) (M:=65535) (A:=qa43) (K:=10) (target:=6978) (ngoal:=58557) (m60:=qn10) (guard:=133152) (binit:=145505) (lanes:=[(61695,9),(30583,9),(3822,7)]) (speedPick (marker5 tc424) oc424) (by decide +kernel) (bc z419 (bc z422 (bc z423 ball_nil))) (by decide +kernel)
lemma z425 : V 56922430784 1083506944 (inpA 3053) 10 := trC 0x28388f58b4072c48d05cc44820280e50a88640178d489785 z424 (by decide +kernel)
lemma sol3053 : root 3053 := killP (Ms:=56922430784) (Ks:=10) (by decide +kernel) z425
lemma z426 : V 330 72 qa25 3 := trC 0x202181203 z7 (by decide +kernel)
lemma z427 : V 1365 1300 qa8 4 := trC 0x186085284002201 z186 (by decide +kernel)
lemma z428 : V 20565 20500 qa8 4 := trC 0x186085384002301 z186 (by decide +kernel)
lemma z429 : V 1638 1062 qa8 4 := trC 0x186285084183242241 z186 (by decide +kernel)
lemma z430 : V 26208 25632 qa8 4 := trC 0x186285384183242341 z186 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z431 : V 65535 32054 qa8 8 := prove_submatASV (Q:=32054) (M:=65535) (A:=qa8) (K:=8) (target:=32054) (ngoal:=33481) (m60:=qn10) (guard:=8521760) (binit:=9320675) (lanes:=[(1365,5),(20565,5),(1638,5),(26208,5)]) (by decide +kernel) (bc z427 (bc z428 (bc z429 (bc z430 ball_nil)))) (by decide +kernel)
lemma z432 : V 1014750 485580 qa25 8 := trC 0x2070c348f34b2481044d048c20504140d48924648244e40a z431 (by decide +kernel)
lemma z433 : V 13645216 1056896 qa25 7 := trC 0x2031411c23462843055c9507588 z9 (by decide +kernel)
lemma z434 : V 15729135 3145932 qa25 8 := trC 0x2081471452060030415cc50b54958a z34 (by decide +kernel)
lemma z435 : V 3647 534 qa51 5 := trC 0xc52c9248287002 z29 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z436 : V 4095 982 qa51 6 := prove_submatASV (Q:=982) (M:=4095) (A:=qa51) (K:=6) (target:=982) (ngoal:=3113) (m60:=qn3) (guard:=32) (binit:=32) (lanes:=[(3647,6)]) (by decide +kernel) (bc z435 ball_nil) (by decide +kernel)
lemma z437 : V 30583 5926 qa8 6 := trC 0x18638c28910430a28728534b308 z436 (by decide +kernel)
lemma z438 : V 1911 294 qa21 5 := trC 0x186184289288247002 z29 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z439 : V 4095 294 qa21 6 := prove_submatASV (Q:=294) (M:=4095) (A:=qa21) (K:=6) (target:=294) (ngoal:=3801) (m60:=4294967295) (guard:=32) (binit:=32) (lanes:=[(1911,6)]) (by decide +kernel) (bc z438 ball_nil) (by decide +kernel)
lemma z440 : V 61695 4134 qa8 6 := trC 0x38b3cc30934a z439 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z441 : V 65535 5926 qa8 8 := prove_submatASV (Q:=5926) (M:=65535) (A:=qa8) (K:=8) (target:=5926) (ngoal:=59609) (m60:=qn11) (guard:=2080) (binit:=2145) (lanes:=[(30583,7),(61695,7)]) (by decide +kernel) (bc z437 (bc z440 ball_nil)) (by decide +kernel)
lemma z442 : V 31359933 1474700 qa25 8 := trC 0x2075cf0c348b2486101044cc14550d60924658e24244a z441 (by decide +kernel)
lemma z443 : V 1638 1572 qa8 4 := trC 0x186085284183241 z186 (by decide +kernel)
lemma z444 : V 24678 24612 qa8 4 := trC 0x186085384183341 z186 (by decide +kernel)
lemma z445 : V 119 36 qa8 4 := trC 0x183101142186104185 z13 (by decide +kernel)
def tc446:TreeB:=(.branch 720 (.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (52544,4,[256,3328,34816,49152])) (.leaf (56576,4,[3328,4352,34816,55296]))) (.branch 120 (.leaf (1894,5,[6,546,802,1792])) (.leaf (51272,4,[8,2056,34824,49152])))) (.branch 240 (.branch 200 (.leaf (102,3,[6,68])) (.leaf (102,3,[34,96]))) (.branch 280 (.leaf (57446,5,[6,8226,40994,57344])) (.branch 320 (.leaf (56576,4,[4352,34816,53248])) (.leaf (5441,4,[1,1280,4097,4353])))))) (.branch 520 (.branch 440 (.branch 400 (.leaf (56797,6,[13,3328,4369,34952,53248])) (.leaf (56797,6,[13,3341,4369,34952,53248]))) (.branch 480 (.leaf (61166,6,[14,8738,11810,34952,57344])) (.leaf (61166,6,[14,3598,8738,34952,57344])))) (.branch 600 (.branch 560 (.leaf (30583,6,[7,1792,4369,29218])) (.leaf (56784,5,[3328,34944,39312,53248]))) (.branch 640 (.leaf (56784,4,[3328,4368,36224,53248])) (.branch 680 (.leaf (57452,5,[12,8236,41000,57344])) (.leaf (1894,5,[6,550,802,1792]))))))) (.branch 1080 (.branch 880 (.branch 800 (.branch 760 (.leaf (110,5,[8,14,76])) (.leaf (24678,4,[6,96,8226]))) (.branch 840 (.leaf (3341,3,[257,2056,3328])) (.leaf (1794,3,[2,514,770])))) (.branch 960 (.branch 920 (.leaf (56797,6,[13,3328,4369,34952,53261])) (.leaf (56784,4,[3328,34944,53248,53520]))) (.branch 1000 (.leaf (53261,3,[4097,32776,53248])) (.branch 1040 (.leaf (3822,5,[14,2184,2730,3598])) (.leaf (30583,5,[7,4369,10018,28679,29218])))))) (.branch 1280 (.branch 1160 (.branch 1120 (.leaf (30583,6,[7,1792,4369,8738,28679])) (.leaf (56784,5,[3328,4368,39312,53248]))) (.branch 1200 (.leaf (16486,5,[6,34,102])) (.branch 1240 (.leaf (56797,6,[3328,4369,34952,34957,53248])) (.leaf (61166,5,[14,11810,11822,34952,57344]))))) (.branch 1360 (.branch 1320 (.leaf (1638,4,[6,96,546])) (.leaf (53360,4,[4112,4144,32768,53248]))) (.branch 1400 (.leaf (255,5,[15,34,136,204])) (.branch 1440 (.leaf (3552,4,[256,2176,2208,3328])) (.leaf (2190,3,[14,2050,2186]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc446:treeOK 65535 32292 tc446=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z446 : V 65535 32292 qa8 9 := prove_submatASVX (Q:=32292) (M:=65535) (A:=qa8) (K:=9) (target:=32292) (ngoal:=33243) (m60:=qn9) (guard:=133152) (binit:=149796) (lanes:=[(1638,5),(24678,5),(119,5)]) (speedPick (marker5 tc446) oc446) (by decide +kernel) (bc z443 (bc z444 (bc z445 ball_nil))) (by decide +kernel)
lemma z447 : V 913275 387144 qa25 9 := trC 0x2070c334b48f1453493cd24814448c4d034648a40e z446 (by decide +kernel)
def tc448:TreeB:=(.branch 1400 (.branch 680 (.branch 320 (.branch 160 (.branch 80 (.branch 40 (.leaf (5242885,3,[1048577,5242880])) (.leaf (330,3,[66,320]))) (.branch 120 (.leaf (330,3,[10,264])) (.leaf (11535360,3,[1049600,2098176])))) (.branch 240 (.branch 200 (.leaf (29568,5,[16896,21120,28672])) (.leaf (5243040,3,[160,1048608]))) (.branch 280 (.leaf (4206976,5,[4194304,4194688,4198528])) (.leaf (1003520,4,[86016,135168,540672]))))) (.branch 480 (.branch 400 (.branch 360 (.leaf (947072,6,[28672,541184,811776,917504])) (.leaf (439725,5,[13312,33825,135309,430221]))) (.branch 440 (.leaf (5243040,3,[1048608,5242880])) (.leaf (5243360,5,[1048608,1048672,4194432,5242880])))) (.branch 560 (.branch 520 (.leaf (27060025,6,[304425,819200,1082425,1106977])) (.leaf (13696,5,[1024,9472,13312]))) (.branch 600 (.leaf (18874698,5,[2097218,18874368,18874378])) (.branch 640 (.leaf (372075,5,[11,33825,76866,371778])) (.leaf (15744480,6,[416,1049632,2112576,4198528]))))))) (.branch 1040 (.branch 840 (.branch 760 (.branch 720 (.leaf (1003904,6,[86016,135296,540672,1003520])) (.leaf (1014720,6,[96320,135296,541184,983040]))) (.branch 800 (.leaf (852298,5,[10,65602,589890,851968])) (.leaf (27034425,6,[25,295209,819200,1081377])))) (.branch 920 (.branch 880 (.leaf (14798,6,[14,4228,6342,14336])) (.leaf (29197179,7,[27,360811,884736,1081377,3244131]))) (.branch 960 (.leaf (5255552,5,[1052672,1060864,5242880,5247104])) (.branch 1000 (.leaf (12672,3,[4224,12288])) (.leaf (31359933,6,[426413,1081377,4325533,5144733])))))) (.branch 1200 (.branch 1120 (.branch 1080 (.leaf (15744480,6,[1049632,2112576,5248160,15744064])) (.leaf (16220655,7,[1081377,3244131,4325519,4685967,15728640]))) (.branch 1160 (.leaf (27060000,5,[25600,819200,1082400,26755584])) (.leaf (11535360,3,[2098176,10485760])))) (.branch 1280 (.branch 1240 (.leaf (7340271,5,[1048609,3145827,4194447,7340032])) (.leaf (32472000,6,[983040,2193472,4329600,12976512,31457280]))) (.branch 1320 (.leaf (262474,5,[10,66,330])) (.branch 1360 (.leaf (27060000,5,[25600,304416,819200,1082400])) (.leaf (28115802,6,[26,2162754,27787792,28115472])))))))) (.branch 2120 (.branch 1760 (.branch 1560 (.branch 1480 (.branch 1440 (.leaf (29197179,7,[360811,884736,1081377,1081403,2162754])) (.leaf (12680,5,[4224,12288,12672]))) (.branch 1520 (.leaf (852298,6,[65602,524288,851968,851978])) (.leaf (30439328,6,[13728,29696,4198528,29389696])))) (.branch 1640 (.branch 1600 (.leaf (346,5,[16,26,280])) (.leaf (33522656,7,[1015808,3244128,5406880,20546144,32505856]))) (.branch 1680 (.leaf (14798,6,[14,2114,4228,14350])) (.branch 1720 (.leaf (7355631,5,[1049633,2112578,4198543,7340032])) (.leaf (16220655,7,[1081377,2162754,4325519,11534688,15728640])))))) (.branch 1920 (.branch 1840 (.branch 1800 (.leaf (27060000,6,[25600,819200,1082400,26755584])) (.leaf (902144,4,[33792,82944,540672]))) (.branch 1880 (.leaf (879450,6,[26,92226,541200,787224,851968])) (.leaf (342346,6,[10,14336,67650,331776])))) (.branch 2000 (.branch 1960 (.leaf (15740396,5,[1049632,2108480,4194444,15728640])) (.leaf (856448,5,[4224,69632,593920,856064]))) (.branch 2040 (.leaf (17843200,3,[17408,1049600])) (.branch 2080 (.leaf (30439328,6,[13728,29696,1049632,30429824])) (.leaf (845592,7,[33816,58368,541200,819200]))))))) (.branch 2480 (.branch 2280 (.branch 2200 (.branch 2160 (.leaf (439725,6,[13312,33825,135309,430221])) (.leaf (15744480,6,[2112576,4198528,14694848,15744064]))) (.branch 2240 (.leaf (29224800,6,[884736,1082400,2190400,28929600])) (.leaf (836864,5,[17408,33792,574464,819200])))) (.branch 2360 (.branch 2320 (.leaf (32441310,6,[983040,2162754,4325534,31982096,32113310])) (.leaf (16236015,7,[1082401,2178114,4329615,6798543,15728640]))) (.branch 2400 (.leaf (18882826,5,[2105346,18874368,18874378,18882562])) (.branch 2440 (.leaf (32538592,6,[2128960,5248160,19955296,32505856])) (.leaf (17855904,7,[29696,1049632,17842176,17846400])))))) (.branch 2640 (.branch 2560 (.branch 2520 (.leaf (11797504,5,[1049600,2098176,11535360])) (.leaf (1844480,5,[786432,1049600,1057792,1572864,1582080]))) (.branch 2600 (.leaf (27034425,6,[819200,1081377,1081401,26739216])) (.leaf (17178,4,[26,792,16914])))) (.branch 2720 (.branch 2680 (.leaf (14798,6,[14,2114,6342,14336])) (.leaf (473550,6,[14,67650,79938,462980]))) (.branch 2760 (.leaf (14798,6,[2114,4228,14336,14350])) (.branch 2800 (.leaf (913275,6,[33851,126051,618066,884736])) (.leaf (28312443,6,[27,3145827,28312080,28312113])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc448:treeOK 33554431 3664076 tc448=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z448 : V 33554431 3664076 qa25 12 := prove_submatASVX (Q:=3664076) (M:=33554431) (A:=qa25) (K:=12) (target:=3664076) (ngoal:=29890355) (m60:=qn13) (guard:=34905131040) (binit:=37103749352) (lanes:=[(330,4),(1014750,9),(13645216,8),(15729135,9),(31359933,9),(913275,10)]) (speedPick (marker5 tc448) oc448) (by decide +kernel) (bc z426 (bc z432 (bc z433 (bc z434 (bc z442 (bc z447 ball_nil)))))) (by decide +kernel)
lemma z449 : V 33294251999 3225264524 (inpA 3565) 12 := trC 0x2498585533ce28a89959440f18679555030b30881779240d4077d68117cc z448 (by decide +kernel)
lemma sol3565 : root 3565 := killP (Ms:=33294251999) (Ks:=12) (by decide +kernel) z449
lemma z450 : V 24311 3268 qa9 6 := trC 0x24c14b1891ca104003041388147385306 z177 (by decide +kernel)
lemma z451 : V 31710 2252 qa9 6 := trC 0x24c20b1c918a384343301182108387345386 z177 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z452 : V 32767 3276 qa9 8 := prove_submatASV (Q:=3276) (M:=32767) (A:=qa9) (K:=8) (target:=3276) (ngoal:=29491) (m60:=18014398509481983) (guard:=2080) (binit:=2145) (lanes:=[(24311,7),(31710,7)]) (by decide +kernel) (bc z450 (bc z451 ball_nil)) (by decide +kernel)
lemma z453 : V 16480809 213033 qa32 8 := trC 0x50a3063490c74085852c13844c22c35cf44b50e30c54d z452 (by decide +kernel)
lemma z454 : V 777952 36928 qa14 6 := trC 0x2481452472463842813032c24cc3c944b40a z196 (by decide +kernel)
lemma z455 : V 913248 41024 qa14 6 := trC 0x2481452072063842813432c24cc3c948b40a z196 (by decide +kernel)
lemma z456 : V 31710 12358 qa14 6 := trC 0x24820724620520420320220138c34b30a389 z48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z457 : V qn2 45126 qa14 9 := prove_submatASV (Q:=45126) (M:=qn2) (A:=qa14) (K:=9) (target:=45126) (ngoal:=1003449) (m60:=19342813113834066795298815) (guard:=133152) (binit:=141474) (lanes:=[(777952,7),(913248,7),(31710,7)]) (by decide +kernel) (bc z454 (bc z455 (bc z456 ball_nil))) (by decide +kernel)
lemma z458 : V 16252759 475153 qa32 9 := trC 0x50a0893483064075d43d35125105515850443832c12c250e58d54c z457 (by decide +kernel)
lemma z459 : V 6119903 344217 qa32 9 := trC 0x50a0893480c64075850443834c14c248e58d48b40c z52 (by decide +kernel)
lemma z460 : V 984030 65740 qa14 6 := trC 0x24c20b1c918a4c44834414021084c7485406 z177 (by decide +kernel)
lemma z461 : V 980896 41088 qa14 6 := trC 0x2481452072463842813433024cc3c948b44a z196 (by decide +kernel)
lemma z462 : V 31710 10444 qa14 7 := trC 0x24820720524620420304120238c34b38930a z50 (by decide +kernel)
lemma z463 : V 1016831 98508 qa14 8 := trC 0x4cf3cb48e40c44d z452 (by decide +kernel)
def tc464:TreeB:=(.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (164000,3,[131200,163840])) (.branch 80 (.leaf (12672,3,[8448,12288])) (.leaf (330,3,[10,66])))) (.branch 160 (.leaf (12672,3,[4224,12288])) (.branch 200 (.leaf (330,3,[10,264])) (.leaf (168576,4,[36864,135296,163840]))))) (.branch 360 (.branch 280 (.leaf (164000,3,[32800,163840])) (.branch 320 (.leaf (947072,4,[21120,28672,135296])) (.leaf (31646,7,[30,2050,4228,8456,30722])))) (.branch 400 (.leaf (6342,4,[6,4228,6144])) (.branch 440 (.leaf (31710,7,[30,2114,4228,8456,30750])) (.leaf (144000,4,[12288,135296,139264])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (31706,7,[2114,4224,4250,8456,30720])) (.branch 560 (.leaf (196806,4,[6,65602,196608])) (.leaf (31710,6,[30,2114,4228,8456,30720])))) (.branch 640 (.leaf (31710,7,[30,2114,8456,27482,30720])) (.branch 680 (.leaf (31710,7,[30,2114,4228,23254,30720])) (.leaf (980896,6,[29696,135296,270592,304416,950272]))))) (.branch 840 (.branch 760 (.leaf (31710,7,[30,4228,6342,8456,30720])) (.branch 800 (.leaf (754402,6,[32802,65602,131200,753664])) (.leaf (710304,5,[21504,22176,33824,135296])))) (.branch 920 (.branch 880 (.leaf (31710,7,[30,2114,6342,8456,30720])) (.leaf (777975,7,[56353,56375,67650,135300,753664]))) (.branch 960 (.leaf (984030,6,[30,65602,131204,262408,983370])) (.leaf (710304,4,[135296,656000,688128])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc464:treeOK qn2 108748 tc464=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z464 : V qn2 108748 qa14 10 := prove_submatASVX (Q:=108748) (M:=qn2) (A:=qa14) (K:=10) (target:=108748) (ngoal:=939827) (m60:=qn14) (guard:=8521760) (binit:=8792291) (lanes:=[(984030,7),(980896,7),(31710,8),(1016831,9)]) (speedPick (marker5 tc464) oc464) (by decide +kernel) (bc z460 (bc z461 (bc z462 (bc z463 ball_nil)))) (by decide +kernel)
lemma z465 : V 16482297 213177 qa32 10 := trC 0x50a3063494080c734f10e0cd40c5854015844034c25d4450513552591 z464 (by decide +kernel)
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
def packC (f: Entry → Nat) (l:List Entry):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 25)) l
def gword6 (rep mask p q r s t u hi w:Nat):Nat:=
 stT (Nat.land mask (Nat.mul w rep)) fun v=>
 stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
 stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun a=>
 Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 24))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor (Nat.sub hi (Nat.xor v u)) (Nat.lor flat a))))) 19)
def sumgrade6 (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def packed6 (rep mask p q r s t u lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (sumgrade6 (gword6 rep mask p q r s t u (Nat.shiftLeft rep 24)) ws))
def marker6 (t:TreeB):Nat → List W → Nat:=
 let a:=listB t
 let col:=fun (i:Nat)=>packC (fun b=>b.2.2.getD i 0) a
 stT (packC (fun _=>1) a) fun rep=>
 stT (packC Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>stT (col 5) fun u=>
 stT (packC (fun b=>b.2.1) a) fun k=>packed6 rep m p q r s t u k
lemma joinTree {t u:TreeB} {a:Nat} (x:treeOK qn1 475321 t=true) (y:treeOK qn1 475321 u=true):
 treeOK qn1 475321 (.branch a t u)=true:= by rw [treeOK,x,y];rfl
def stg0:TreeB:=(.branch 75 (.branch 25 (.leaf (2297856,3,[2162688,2228224])) (.branch 50 (.leaf (548872,3,[524296,540672])) (.leaf (327748,3,[65600,262208])))) (.branch 125 (.branch 100 (.leaf (73808,3,[80,8208])) (.leaf (73808,3,[80,65600]))) (.branch 150 (.leaf (3342400,4,[131136, qn0,2228224])) (.leaf (12259368,6,[524288,524328,659456,2162688, qn4])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg0:treeOK qn1 475321 stg0=true:=by decide +kernel
def stg7:TreeB:=(.branch 275 (.branch 225 (.branch 200 (.leaf (548872,3,[24576,540672])) (.leaf (2297856,3,[135168,2228224]))) (.branch 250 (.leaf (12259368,6,[135168,524288,524328,2162688, qn4])) (.leaf (2687017,4,[524289,2097184,2162689])))) (.branch 325 (.branch 300 (.leaf (2687017,4,[524289,524328,2097184])) (.leaf (327748,3,[262148,262208]))) (.branch 350 (.leaf (5595479,7,[24592,65601,262150,4210691,4473171])) (.leaf (12259360,6,[135168,524288,524320,2162688,11141152])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg7:treeOK qn1 475321 stg7=true:=by decide +kernel
def stg15:TreeB:=(.branch 450 (.branch 400 (.leaf (12031300,7,[263488,294916, qn0,2298944,10649600])) (.branch 425 (.leaf (12124608,6,[524288,524736, qn0,11010176])) (.leaf (16334888,6,[524328,2162688,4734976,10502176,11026472])))) (.branch 500 (.branch 475 (.leaf (12031300,7,[136192,263488, qn0,2457668,10649600])) (.leaf (11745104,7,[1360,8720,144912, qn0,10617344]))) (.branch 525 (.leaf (12031300,6,[263488,398656, qn0,2457668,10649600])) (.leaf (15956481,7,[25088,137216,2162689,4212737,14830081])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg15:treeOK qn1 475321 stg15=true:=by decide +kernel
def stg22:TreeB:=(.branch 650 (.branch 600 (.branch 575 (.leaf (3211344,4,[80,2097168, qn0])) (.leaf (5857753,7,[464,24592,65601,524424,549336,4734977]))) (.branch 625 (.leaf (15405065,6,[524296,659464,2162689,4718593,10616832])) (.leaf (12031300,7,[136192,263488,431108, qn0,10649600])))) (.branch 700 (.branch 675 (.leaf (11210793,7,[135168,524289,2162689,2687017, qn4])) (.leaf (12259520,7,[524288,524416,659648, qn0,10616832]))) (.branch 725 (.leaf (6029773,7,[65,262148,262592,524424,4981185])) (.leaf (11745104,6,[1360,136528, qn0,2171472,10617344])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg22:treeOK qn1 475321 stg22=true:=by decide +kernel
def stg30:TreeB:=(.branch 825 (.branch 775 (.leaf (11736384,5,[1344,136192,1119552, qn0])) (.branch 800 (.leaf (12031300,6,[136192,263488,294916,9868548,10649600])) (.leaf (11745104,7,[1360,136192, qn0,2171472,10617344])))) (.branch 875 (.branch 850 (.leaf (1901004,6,[65600,262592,524288,524424,786436])) (.leaf (11736384,5,[1344,136192, qn0,10618176]))) (.branch 900 (.leaf (3342400,4,[131136,1179648,2228224])) (.leaf (6095311,7,[65601,262150,524424,4718595,4981187])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg30:treeOK qn1 475321 stg30=true:=by decide +kernel
def stg37:TreeB:=(.branch 1025 (.branch 975 (.branch 950 (.leaf (16343593,7,[25088,524328,2687017,4734977,10486304])) (.leaf (3473472,4,[262208, qn0,2359296]))) (.branch 1000 (.leaf (1638600,4,[192,65600,524288,524424])) (.leaf (12031300,7,[263488,294916,431108, qn0,10649600])))) (.branch 1075 (.branch 1050 (.leaf (5791758,5,[6,24582,524296,4734978])) (.leaf (15957841,7,[25104,138576,2162753,6375489,10617344]))) (.branch 1100 (.leaf (2162768,3,[80,2097168])) (.leaf (6054302,6,[24592,262150,262544,524424,4734978])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg37:treeOK qn1 475321 stg37=true:=by decide +kernel
def stg45:TreeB:=(.branch 1200 (.branch 1150 (.leaf (12259360,6,[524288,524320,659456,2162688,11141152])) (.branch 1175 (.leaf (1900996,6,[65600,262148,524288,524416,786880])) (.leaf (15405065,6,[524296,2162689,4718593,4853769,10616832])))) (.branch 1250 (.branch 1225 (.leaf (614408,5,[524296,540672,548872])) (.leaf (12386784,7,[262592,524288,524448, qn0,11272352]))) (.branch 1275 (.leaf (5857753,7,[464,24592,65601,590025,4800577])) (.leaf (16343593,6,[25088,524328,2162689,4734977,10510880,15229473])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg45:treeOK qn1 475321 stg45=true:=by decide +kernel
def stg52:TreeB:=(.branch 1400 (.branch 1350 (.branch 1325 (.leaf (16480809,7,[25088,661544,2162689,4737025,11141672])) (.leaf (336212,6,[73808,262480,327748]))) (.branch 1375 (.leaf (1901004,6,[65600,262148,262592,524288,524424])) (.leaf (786816,3,[524416,786432])))) (.branch 1450 (.branch 1425 (.leaf (1663448,7,[464,24592,524424,540672,1597848])) (.leaf (15956481,7,[25088,162304,2162689,4212737,10617344]))) (.branch 1475 (.leaf (16114519,7,[262480,294918,2162753,4210691,5570887,10543632])) (.leaf (16455721,7,[137216,524328,2162689,4720641,15337505])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg52:treeOK qn1 475321 stg52=true:=by decide +kernel
def stg60:TreeB:=(.branch 1575 (.branch 1525 (.leaf (1401170,7,[24592,65600,262146,262480,1384784])) (.branch 1550 (.leaf (1663065,7,[80,24592,90193,90193,524296,540673])) (.leaf (5595479,7,[24592,262150,262480,327751,4210691])))) (.branch 1625 (.branch 1600 (.leaf (5005710,6,[24576,262150,262528,524424,4997506])) (.leaf (16449577,6,[524328,2162689,2687017,4849665, qn4]))) (.branch 1650 (.leaf (16227655,7,[400704,2162753,4196355,4491271,10649600])) (.leaf (10981728,7,[135168,262464,294912, qn0,2162784,10649632])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg60:treeOK qn1 475321 stg60=true:=by decide +kernel
def stg67:TreeB:=(.branch 1775 (.branch 1725 (.branch 1700 (.leaf (12031300,6,[263488, qn0,2298944,2457668,10649600])) (.leaf (2297920,5,[64,69696, qn0]))) (.branch 1750 (.leaf (12259336,6,[135168,524288,524296,10096648,10616832])) (.leaf (5595479,7,[24592,65601,4210691,4472839,4473171])))) (.branch 1825 (.branch 1800 (.leaf (5857689,7,[24592,65937,524424,524696,4734977])) (.leaf (4284497,5,[80,65601,4210689,4259905]))) (.branch 1850 (.leaf (6119903,7,[24592,65601,262608,786904,811166,4734979])) (.leaf (16114519,7,[25104,262480,2162753,6373443,10781190])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg67:treeOK qn1 475321 stg67=true:=by decide +kernel
def stg75:TreeB:=(.branch 1950 (.branch 1900 (.leaf (5857681,7,[24592,524416,524688,590225,4734977])) (.branch 1925 (.leaf (6054168,6,[24592,262416,524296,4997120])) (.leaf (12259560,7,[135360,524288,524456, qn0, qn4])))) (.branch 2000 (.branch 1975 (.leaf (2593860,6,[263232, qn0,2260992,2457668])) (.leaf (7693138,7,[25104,262480,2359810,4210690,5530386]))) (.branch 2025 (.leaf (10686656,5,[135360, qn0,2162880,10616832])) (.leaf (4981069,6,[65,262464,524296,786444,4981057])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg75:treeOK qn1 475321 stg75=true:=by decide +kernel
def stg82:TreeB:=(.branch 2150 (.branch 2100 (.branch 2075 (.leaf (16343593,7,[25088,549416,2162689,4734977,10486304])) (.leaf (16343593,6,[524328,4734977,10510880,14180904]))) (.branch 2125 (.leaf (1662984,5,[24576,90112,524296,540672])) (.leaf (16114519,7,[262480,2162753,4210691,4505607,10543632])))) (.branch 2200 (.branch 2175 (.leaf (16327673,7,[464,524456,2162753,4718593,10494512])) (.leaf (16453865,7,[135360,524456,2162753,2687209,4718593, qn4]))) (.branch 2225 (.leaf (11745104,6,[1360,144912, qn0,2171472,10617344])) (.leaf (6119903,7,[65601,786574,786904,811166,4734979])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg82:treeOK qn1 475321 stg82=true:=by decide +kernel
def stg90:TreeB:=(.branch 2325 (.branch 2275 (.leaf (5857753,7,[464,65601,90193,590025,4734977])) (.branch 2300 (.leaf (6119903,8,[24592,65601,262608,524424,811166,4734979])) (.leaf (5857753,7,[464,24592,65601,524424,1122776])))) (.branch 2375 (.branch 2350 (.leaf (5333464,7,[464,24592,65600,4276288,4276424])) (.leaf (16344057,7,[524792,2162753,4734977,11035320]))) (.branch 2400 (.leaf (6095311,6,[65601,262150,262592,524424,4784195])) (.leaf (614617,6,[208,65601,540673,590025])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg90:treeOK qn1 475321 stg90=true:=by decide +kernel
def stg97:TreeB:=(.branch 2525 (.branch 2475 (.branch 2450 (.leaf (524481,3,[192,524416])) (.leaf (16455721,7,[137216,524328,1118216,2162689,4720641]))) (.branch 2500 (.leaf (5857752,7,[464,24592,65600,524424,4800576])) (.leaf (16455721,6,[661544,2162689,4720641,4720681, qn4])))) (.branch 2575 (.branch 2550 (.leaf (16344057,8,[464,2162753,2687209,4734977,10510896])) (.leaf (16453704,7,[135232,524296, qn0,6881344,10616832]))) (.branch 2600 (.leaf (16455721,6,[137216,2162689,4720681,6883329, qn4])) (.leaf (15294960,7,[464,524448,540672, qn0,11010208,11034800])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg97:treeOK qn1 475321 stg97=true:=by decide +kernel
def stg105:TreeB:=(.branch 2725 (.branch 2675 (.branch 2650 (.leaf (6095311,7,[65601,262150,590025,4718595,4981187])) (.leaf (5857752,7,[464,24592,65600,524424,1057176]))) (.branch 2700 (.leaf (12031468,7,[136192,263656,294916, qn0,2162920,10649632])) (.leaf (6095311,7,[65601,262592,327751,524424,4981187])))) (.branch 2775 (.branch 2750 (.leaf (16455721,6,[2162689,4720641,4720681,4855849, qn4])) (.leaf (5857289,5,[24576,524296,4734977,5791752]))) (.branch 2800 (.leaf (12260800,7,[524416,525760,660480, qn0,10616832])) (.leaf (16613871,7,[262592,524456,2162753,4718595,5833161])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg105:treeOK qn1 475321 stg105=true:=by decide +kernel
def stg113:TreeB:=(.branch 2925 (.branch 2875 (.branch 2850 (.leaf (16482233,8,[25104,138640,524456,2162689,4737025,10617376])) (.leaf (16457193,7,[524456,2164161,4720641,4857281, qn4]))) (.branch 2900 (.leaf (2593860,6,[263232, qn0,2260992,2298944])) (.leaf (6119903,8,[24592,65601,262608,524424,786574,4997587])))) (.branch 2975 (.branch 2950 (.leaf (16455721,6,[2162689,2299905,2687017,4720641, qn4])) (.leaf (12031468,8,[136192,136360,263616,294916, qn0,10649632]))) (.branch 3000 (.leaf (9044000,3,[524320,655360])) (.leaf (16227655,7,[263488,2162753,4196355,4332547,10911750])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg113:treeOK qn1 475321 stg113=true:=by decide +kernel
def stg121:TreeB:=(.branch 3100 (.branch 3050 (.leaf (11745104,7,[1360,136192,144912, qn0,10617344])) (.branch 3075 (.leaf (5333465,7,[464,24592,65601,4210825,4276289])) (.leaf (16455721,6,[524328,2162689,4855809,6883329, qn4])))) (.branch 3150 (.branch 3125 (.leaf (6095311,7,[262150,262592,327751,524424,4718595])) (.leaf (12259552,7,[135360,524288,524448, qn0,11141280]))) (.branch 3175 (.leaf (10696528,7,[1360,2171472,2298944,10617344])) (.leaf (1638793,5,[65921,524289,524424,524673])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg121:treeOK qn1 475321 stg121=true:=by decide +kernel
def stg128:TreeB:=(.branch 3300 (.branch 3250 (.branch 3225 (.leaf (6119903,8,[65601,262608,524424,786574,811166,4734979])) (.leaf (11878722,6,[16386,262464,1114432, qn0,10502144]))) (.branch 3275 (.leaf (5857753,7,[464,90193,524424,549016,4734977])) (.leaf (5857753,6,[464,90193,4800577,4800713])))) (.branch 3350 (.branch 3325 (.leaf (16457193,7,[1472,662696,2162753,2687209,4720641, qn4])) (.leaf (16343993,7,[25104,524456,524728,2162689,4734977,10486304]))) (.branch 3375 (.leaf (11767852,6,[32772,32812,135168,2162688,10649632])) (.leaf (12386792,7,[262592,524288,524456,10224040,10747936])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg128:treeOK qn1 475321 stg128=true:=by decide +kernel
def stg136:TreeB:=(.branch 3475 (.branch 3425 (.leaf (4546898,6,[24592,65600,262146,262480,4276290])) (.branch 3450 (.leaf (5857753,7,[464,24592,90193,4734977,4735113])) (.leaf (5857753,7,[464,65601,90193,524424,4735441])))) (.branch 3525 (.branch 3500 (.leaf (5857752,7,[464,24592,66000,524424,4800576])) (.leaf (5857752,7,[464,24592,65600,524424,4734976]))) (.branch 3550 (.leaf (14319544,7,[1424,25104,138240,524456,4737024,8521648])) (.leaf (5857753,7,[464,24592,65601,524424,590297,4734977])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg136:treeOK qn1 475321 stg136=true:=by decide +kernel
def stg143:TreeB:=(.branch 3675 (.branch 3625 (.branch 3600 (.leaf (11745104,6,[1360,8720,136192,9582352,10617344])) (.leaf (15957841,7,[25104,138240,2164049,4212737,4214097,10617344]))) (.branch 3650 (.leaf (11895108,5,[294916, qn0,10518528,11632644])) (.leaf (6307841,3,[2097153,2113536])))) (.branch 3725 (.branch 3700 (.leaf (3342400,4,[131136,1114176, qn0])) (.leaf (2424896,3,[262208,2359296]))) (.branch 3750 (.leaf (3473472,4,[qn0,2359296,3211264])) (.leaf (548872,3,[8200,524296])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg143:treeOK qn1 475321 stg143=true:=by decide +kernel
def stg151:TreeB:=(.branch 3850 (.branch 3800 (.leaf (2621473,3,[524289,2097153])) (.branch 3825 (.leaf (8590336,4,[66560,136192,8520704])) (.leaf (11878722,6,[16386,262464, qn0,10502144,10764290])))) (.branch 3900 (.branch 3875 (.leaf (10813792,5,[262464, qn0,2162784,10747936])) (.leaf (614617,6,[208,24592,524424,540673]))) (.branch 3925 (.leaf (11735080,5,[135168,2162688, qn4,11735040])) (.leaf (12031300,6,[263488,294916, qn0,10649600,11895108])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg151:treeOK qn1 475321 stg151=true:=by decide +kernel
def stg158:TreeB:=(.branch 4050 (.branch 4000 (.branch 3975 (.leaf (16343593,6,[25088,524328,2162689,4734977,11010600])) (.leaf (7954472,6,[24576,524328,2097184,2162688,4734976]))) (.branch 4025 (.leaf (16455721,6,[524328,2162689,7018497, qn4])) (.leaf (16114519,7,[25104,262480,2162753,4210691,5333329])))) (.branch 4100 (.branch 4075 (.leaf (12031300,6,[136192,263488, qn0,10649600,11736384])) (.leaf (12031300,6,[136192,263488,294916,1118212, qn0]))) (.branch 4125 (.leaf (8590336,4,[66560,69632,136192])) (.leaf (2711593,5,[524328,540673,2121760,2162689])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg158:treeOK qn1 475321 stg158=true:=by decide +kernel
def stg166:TreeB:=(.branch 4250 (.branch 4200 (.branch 4175 (.leaf (1376716,5,[65600,262148,262592,1376580])) (.leaf (5595472,6,[24592,65600,262480,4210688,4472832]))) (.branch 4225 (.leaf (2824233,6,[526337,2162689,2228256,2687017])) (.leaf (2424900,5,[2097152,2162692, qn0])))) (.branch 4300 (.branch 4275 (.leaf (2307664,6,[1104, qn0,2171472,2228736])) (.leaf (2712105,6,[25088,540673,549416,2097696]))) (.branch 4325 (.leaf (548888,5,[524296,540672,548872])) (.leaf (12031300,6,[263488, qn0,2298944,10911748])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg166:treeOK qn1 475321 stg166=true:=by decide +kernel
def stg174:TreeB:=(.branch 4450 (.branch 4400 (.branch 4375 (.leaf (14319544,7,[1424,25104,524456,4873216,8521648])) (.leaf (1900876,6,[262148,262464,524288,524296,1835276]))) (.branch 4425 (.leaf (6095311,6,[65601,262150,262592,524424,4718595,4981187])) (.leaf (15431688,7,[24576,524296,661512,2162688,6899712,10616832])))) (.branch 4500 (.branch 4475 (.leaf (263552,3,[1152,263168])) (.leaf (16457193,7,[138688,524456,2162753,2301377,4720641, qn4]))) (.branch 4525 (.leaf (16581099,7,[262592,524456,2162753,4718595,10747938,15466979])) (.leaf (6054302,6,[8344,24592,262150,262544])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg174:treeOK qn1 475321 stg174=true:=by decide +kernel
def stg182:TreeB:=(.branch 4625 (.branch 4575 (.leaf (6054302,7,[24592,262150,262544,549016,4734978])) (.branch 4600 (.leaf (5857753,7,[24592,25040,65601,524424,524760,4734977])) (.leaf (16513583,8,[25088,524328,2162689,4737027,4872195,10650150])))) (.branch 4675 (.branch 4650 (.leaf (12386784,7,[524288,524448,786912, qn0,10747936])) (.leaf (15405099,6,[135168,524328,2162689,4718595,10616866,15335459]))) (.branch 4700 (.leaf (11745104,6,[1360,8720,136192, qn0,10617344])) (.leaf (2822152,6,[524288,524296,659464,2228224])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg182:treeOK qn1 475321 stg182=true:=by decide +kernel
def stg189:TreeB:=(.branch 4825 (.branch 4775 (.branch 4750 (.leaf (12031300,6,[136192,263488,294916, qn0,10649600])) (.leaf (5595478,6,[24592,65600,262150,262480,4210690]))) (.branch 4800 (.leaf (16455721,6,[137216,524328,2162689,6883329, qn4])) (.leaf (12386792,7,[262592,524288,524456, qn0,10747936])))) (.branch 4875 (.branch 4850 (.leaf (5791768,5,[24592,524296,4734976,5791752])) (.leaf (5791817,6,[64,65,24576,524296,4735041]))) (.branch 4900 (.leaf (16343593,6,[524328,549416,2687017,4734977,10486304])) (.leaf (5833161,5,[448,65601,524424,4718729,4719041])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg189:treeOK qn1 475321 stg189=true:=by decide +kernel
def stg197:TreeB:=(.branch 5000 (.branch 4950 (.leaf (5857753,7,[24592,65601,524424,4734977,4735441])) (.branch 4975 (.leaf (5857753,7,[464,24592,90193,524424,524760,4734977])) (.leaf (14318120,7,[25088,137216,524328,8520224,13257248])))) (.branch 5050 (.branch 5025 (.leaf (16114519,7,[262480,294918,2162753,4210691,10543632,14737939])) (.leaf (5857753,7,[464,24592,65601,524424,4734977,4800713]))) (.branch 5075 (.leaf (5857288,6,[524296,548872,4734976,5791752])) (.leaf (16480809,7,[524328,549416,661544,2162689,4737025,10617376])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg197:treeOK qn1 475321 stg197=true:=by decide +kernel
def stg204:TreeB:=(.branch 5200 (.branch 5150 (.branch 5125 (.leaf (5857753,7,[24592,524424,524760,4734977,5792152])) (.leaf (5857753,7,[464,24592,65601,524424,4735441,4735449]))) (.branch 5175 (.leaf (5857753,7,[464,24592,65601,524424,1122312])) (.leaf (549264,5,[24576,24592,524416,540672])))) (.branch 5250 (.branch 5225 (.leaf (12282408,7,[524328,542720,549416,673792,2162688,10617376])) (.leaf (16343593,5,[524328,4734977,10510880,10576417,15229473]))) (.branch 5275 (.leaf (286994,3,[16386,24592,262146,262416])) (.leaf (5857753,7,[464,65601,90193,524424,4734977,4743185])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg204:treeOK qn1 475321 stg204=true:=by decide +kernel
def stg212:TreeB:=(.branch 5375 (.branch 5325 (.leaf (8978624,5,[524288,524480,8913024])) (.branch 5350 (.leaf (5333465,7,[464,24592,65601,4210689,4210825])) (.leaf (11736552,6,[136640, qn0, qn4,11736384])))) (.branch 5425 (.branch 5400 (.leaf (14319544,7,[1424,25104,138240,524456,4737024,5797896])) (.leaf (11862352,6,[262480, qn0,10485776,11600208]))) (.branch 5450 (.leaf (5857753,7,[24592,65601,524424,1122312,4734977])) (.leaf (15269921,5,[524320,2162689,4718593,15204385])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg212:treeOK qn1 475321 stg212=true:=by decide +kernel
def stg219:TreeB:=(.branch 5575 (.branch 5525 (.branch 5500 (.leaf (4522307,5,[65601,262146,4194307,4456771])) (.leaf (16449576,6,[524328,2162688,4849664, qn4,14286888]))) (.branch 5550 (.leaf (5857753,7,[464,24592,65601,524424,4734977,5833161])) (.leaf (11862274,5,[2,262402,2162688,10747906,10748162])))) (.branch 5625 (.branch 5600 (.leaf (6373441,5,[64,2162753,4210689,4259905])) (.leaf (5857753,6,[65601,524760,549016,590297,4734977]))) (.branch 5650 (.leaf (12259424,6,[135232,524288,659552, qn0,11141152])) (.leaf (5857353,6,[64,24576,65601,524296,4734977])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg219:treeOK qn1 475321 stg219=true:=by decide +kernel
def stg227:TreeB:=(.branch 5775 (.branch 5725 (.branch 5700 (.leaf (5857753,7,[464,90193,524424,4734977,5833161])) (.leaf (5857753,7,[464,24592,65601,549016,590025,4734977]))) (.branch 5750 (.leaf (7421961,5,[2113536,2162689,4210689,4210697,6307841])) (.leaf (5595479,7,[24592,262150,4210691,4473171,5529878])))) (.branch 5825 (.branch 5800 (.leaf (10684240,5,[528,1360,132096,10618704])) (.leaf (5857753,7,[464,24592,90193,524424,1122776]))) (.branch 5850 (.leaf (5857753,6,[464,24592,65601,524424,4734977,4735441])) (.leaf (265344,3,[2176,264192])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg227:treeOK qn1 475321 stg227=true:=by decide +kernel
def stg235:TreeB:=(.branch 5975 (.branch 5925 (.branch 5900 (.leaf (16453737,7,[135232,524328,2162753,4718593, qn4,16318505])) (.leaf (5857753,7,[464,24592,66001,524424,590025,4734977]))) (.branch 5950 (.leaf (5857752,7,[464,24592,524424,4800576,5792152])) (.leaf (5857753,7,[464,24592,524424,1122776,5792152])))) (.branch 6025 (.branch 6000 (.leaf (15819601,6,[336,2162753,5308737,6373441,10510864])) (.leaf (7692627,7,[24592,262480,2162753,2359298,2424899,4210691]))) (.branch 6050 (.leaf (12419428,7,[262464,524320,819204, qn0,11042848])) (.leaf (15956481,7,[25088,137216,4212737,13793792,14830081])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg235:treeOK qn1 475321 stg235=true:=by decide +kernel
def tc466:TreeB:=(.branch 3025 (.branch 1500 (.branch 750 (.branch 375 (.branch 175 stg0 stg7) (.branch 550 stg15 stg22)) (.branch 1125 (.branch 925 stg30 stg37) (.branch 1300 stg45 stg52))) (.branch 2250 (.branch 1875 (.branch 1675 stg60 stg67) (.branch 2050 stg75 stg82)) (.branch 2625 (.branch 2425 stg90 stg97) (.branch 2825 stg105 stg113)))) (.branch 4550 (.branch 3775 (.branch 3400 (.branch 3200 stg121 stg128) (.branch 3575 stg136 stg143)) (.branch 4150 (.branch 3950 stg151 stg158) (.branch 4350 stg166 stg174))) (.branch 5300 (.branch 4925 (.branch 4725 stg182 stg189) (.branch 5100 stg197 stg204)) (.branch 5675 (.branch 5475 stg212 stg219) (.branch 5875 stg227 stg235)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc466:treeOK qn1 475321 tc466=true:=(joinTree (a:=3025) (joinTree (a:=1500) (joinTree (a:=750) (joinTree (a:=375) (joinTree (a:=175) ostg0 ostg7) (joinTree (a:=550) ostg15 ostg22)) (joinTree (a:=1125) (joinTree (a:=925) ostg30 ostg37) (joinTree (a:=1300) ostg45 ostg52))) (joinTree (a:=2250) (joinTree (a:=1875) (joinTree (a:=1675) ostg60 ostg67) (joinTree (a:=2050) ostg75 ostg82)) (joinTree (a:=2625) (joinTree (a:=2425) ostg90 ostg97) (joinTree (a:=2825) ostg105 ostg113)))) (joinTree (a:=4550) (joinTree (a:=3775) (joinTree (a:=3400) (joinTree (a:=3200) ostg121 ostg128) (joinTree (a:=3575) ostg136 ostg143)) (joinTree (a:=4150) (joinTree (a:=3950) ostg151 ostg158) (joinTree (a:=4350) ostg166 ostg174))) (joinTree (a:=5300) (joinTree (a:=4925) (joinTree (a:=4725) ostg182 ostg189) (joinTree (a:=5100) ostg197 ostg204)) (joinTree (a:=5675) (joinTree (a:=5475) ostg212 ostg219) (joinTree (a:=5875) ostg227 ostg235)))))
def litLookup: Nat → List W → Nat := packed6 0x4000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001000000800000400000200000100000080000040000020000010000008000004000002000001 0x3cde8057b02c875615378b1a89658764b2c3b05961d97d88348103200b2c3b25961d95183a8155855ce280125961d92cb0ec96581257620c05961d930a020ad40408b2c3b2fb00282280a1ba40084b2c3b2b501506d3fdc2cc57a0a2c3b28900c02cb0ec8118449f2c452bb6a280430c81658764b2c3b25961d97dbd149658020b2c3b2f5e3576d3d141658764b2c3b25901c97cb1149618124b0c030bd01e87d8c1495585596f2a882b1008599ba83ac40ad7a03c0fbfa2f2cb0ec9718678b8c33cfd01eb7d8ef48101601d6f0105d01cf0e80a6369fee16f2a8808601814b11488cd9404a00882b18292ab0a8054073052c0528314005bcaa22de5511ebc6aefb18293cb0143e588a56f2a88b3102804b06ca9405816a828483140014001082180206a008025004019802018100056b0288f37f51599ba81658765b4ff705961d82cb0ec1658764b2c3b24561525e80f42ce40b1f2c772fb1de92cb0ec96587656a82845d61df0c80c4a8cdd417621c05d01cf7d8c149458765666ea0f79d474500102de57b1f630525d61df13ca223ec77a5f6ff72fd81ef5d8ae01658025f630525d01cf5bcaf61658760ba039ee961f07d8c14bec4121f2c7f2fb18292cb0ec3ec60a41001820960d92e80e7be58fe4a2c3b05961d92eb0ef9658764bac3beb337507d8874be48fe5ebc6ae1960087cb114be588a498029aa310c03ab1a909e51117621d05c61182cb0c8bd78d5cbac3be4160512cb0cc955855d7620102310405bcaa229e4581ef3a8efb00292630c7155855c32c0b21561527d8c14bd78d5de6f4021961d80600c007407300a42a8fb7a297cb11496587657a03c009600875880487407117620405c619e1080283cdfd44b0c01cb795440c80640d40101f2c4525d01cf1980202cc55003a0398b337505bcaa22cc5501666ea05c01cd5d88602ac40a56f2a88eb10092cb0ec8c40141e6f402b79544599ba82de5511f28050b901c05bcaa22ec4080aac2ae0500441480148a400a57620502310000430042ec40a0660080012050009028014011010c010231000 0x188000802800060100000a800007400003a00001d001082000022000003a00001d000010800180404080000001d00000e8000010004208001004100002000000080003a0080028008020820008000c0200401500002c800857000003a00800000000e8001000810005008002800300000007400003a000601004001402000200003a0040150003100000074000c0200001c0040014000010000c0200401c0010c0000180400428000800000002a8008400010000000620000300800180400041300401c0010ee0000120000c0000100410200020001640080a8008000800310000011404000000808010030080040100100050010400010a00008500000c4200800280030000018800080a800210000000680100500008004010400040000800802042008004004001002008000040900080062100002a80000740000b200001d00000e800007400003a00060100200e0002001000c4200005c00000e800007400080040100410080c080015400421800400060400140000740000aa0040540040010008500042000200601002022002002a000c4200401c00400400018000420002010041010a0000007400200820001d0010c0000841000003a00a18280000e800860000001800000d000802082007e00003a00001d0003008000074002008200055001086000007400802a000600004001400188000000820210c00031080101100042180006010003008001884000c02000005000300800180400420000000400202a000840000c3a8008002800300000180400000a0006010010c00010054000c4000001d004004000401000240a000620000310000007400803800800080400040040100100000006010000028001884000000c040540000060010010000c4000100410100200001500020080000550010a000001500000aa000004104000000840000428000800080000e8000014000c4000405400002a800850001000500800000202a0008400000c020040004040000820000404200002100000300002000000400800000500000280040100100010210000 0x86000100040040150108020801804000c020006010040014010200000c0200060100002a8010001842000200601000b02880180001000000801d8108020810040800c0202100000200010840004020082210040003108084010000c0200800c00080208018040908002084800003008001804000c020080088043114021802000c020048006010c00001804002008201004104311400001041000100800000400140040100080a8008000800110802000a01001400800280030e8010001800c0200800a804005401010001000100400060200a00018840420080084000042000884010042000821000100802001000101080020110000202a001015000802a021000104001402000a0090008210000003008084010008028002140010000082000204800002400000880200810000420080021c00001108001804000c420006010003008004010400c02001004004000000200b01001500a1ca800b02880581440802800401d004000088489401000000401c0108000801804004280021004105000000852a04630020100411080200841704043b200800a80402e002000209010020401c00202f4001804008000c0800a0108000820002042008221000100300802000a0100100010041020003084010400c020006010008020804010418011c02361004005402002a042008201600024200082188a00802802100400200a8084010010000004011004004001005400200820100410080c880401041000000110401080200100500420082210001020003010001800c020010040040014012001804f40000601006000001000100802a00a182804001400180401000000840001080008100010100040040006100008008754000c00c048004008020084010010005004000609000000850000803800214000202a00085000042aa00400040400400200004080a800a1008003008080004004300006154000110801015004200000801c00240020200000020082040040040014080008010000022000004200002000a04200800100400010080100100108000220000 0x10120041900082100412880a082002201001100101d11080208000000020082016051010200101000c80800201004104004400401041420c008609820200088400000200824a00002000019200004100110a00010010e00288008002008288008000b028810000940c44008622804004000401040200820801d8050c141210000020082210041040014005814410011008008814801480180009080000800a810800081000180900080a1008010a0008400041803c0210001008020810064008000c21004110802080000001430100401c004000002002a046288008600804311408489404200802200200200a8010070040c04002140002400208401004200826b18011000100840004420080a20020040044084018042008082040000000000000006200000000001080200000001410000210551010a0000401040438000100400080e8005814402c0a2040002040054008400010037021004124a020820022022028008008804004408c5100100140050047250c008040104046c2040080300000001017005200520401d01140001202004100150210041050a001210004901052050047024002004010012019208400024041488401005201d248080100802004440200000000840010200e012100040200800100410200e800581441803b0210040108020884010480800608000850311008400041000102100c012010108a00001001500800080400c808401040803a0404001040044101000c100010210040118a2001200008010062900290200c0010054002c0a2040002108000884010442000208008800000001007000a00882100011080008040104100140086008240000820000014200004019000000008401041000100694040400000900000520052080088110000084010010000021004002400204455004200800401c005086008400040d28082100010080208840100420002210040011b080840100908000210040108020020008008000c000000100010084000410005000000000000002840004400000000000000000000000000000000000 0x349e80042008024000230a020844876092808008008824000080000001001100800885103a8111054c80801208609824200082000204200800901d9208020a900008100110a200202200a1ba00084224010b101500400542cc5500808002000000040044010044142c4420a48000420000200220100110484001108000961802010011040400341011002002209080024800892420008200020b0c0102100403484008100540420080220000108020120000c4200804848030400440218260080320480003118ee0800000042000008008804000412970014d00080000001001100880800000000290029202000054051042000200000008880228a0000808006a200201080001210005450000b31000042000a90008140800000000000000000000000000000000000000000000001630008404801491b88020022010015008008804004402002209080020401504e00d408400004200022900e924a06482182604200800c008e0400c0a8808004200800800883484009010224420080421c030000000120010901002080088118a201287704420002480003108020161802094305208008810802002002209000062100403484009a4010090800248082904004408400040000000900c90400442a18ae0828080080088040044024032418c13c212250148074920000489800e0840006c31141210004180018a2000020200109601104200804c40000480c8985010c1803b04100410400cc111001d34201000000012c022084010089100e4a0001040044014011c02c0a2040150240400901000c8090020840000000000200000000000484801242000824032442008000000025080482002004200000800880000001852104908004210040040044000000090800248000300000028815001001102122504b4a8208401004244a00800881080200a400a442008048000104004400000008090022580441080200960111408040a80080118a200840000808006000000000000000000042000000000000000008400000000000000000000000000000000000000000 0x38928055100402500435031081618660b0c3300900c951001000000009080021121d80000001518458c080020900c92c80e492100055400404840010000002900408908002da0028000000000000090800200000024240000000008081120000002420008000001d0c44221000000000004480209083a25861982424008000000908002a0e21065251002007609083a24801c15001101210104000000a40020510010101000945000000000051010028800894800404a58030400ec1210008000000a400222404008000000d290004800030e00862081ec0000000000000000000000000000000000000022200000000000000000000001080202cc5500a2c2a20000002420002a008a16b0288000000000000000000148800400000000000000000000000000000000000000000000000000404d51510100024076490900048400024a020121074490811241404252001028a008090800248080100000012100054080000c609e00000000000015401404800035100101050105440400a6800600000008401014400400c008e00000028800809090025901c951000000000014400404c01c31080740408660980386a800a0510010288000140c460a2002024a020120200400000000000024802180000008281901121d806304f1210004908006a20200240000a8088c141c42000000000000028008809802820000002a31890000001440040000000242000a92081818c13c000000242000911054d4400000000005140000840181450000a200202620c1101000c100010152150750410954051d4404001861980000000200220000000aa0228503110125010558014000000051000003007015400404840020000002880800000000a2800000000000000014004404c01c30000000000000180008a2020051400000000014404004c01c15100002880081450000a200000430ec0000001c49402a2800051010028a00015080500000005140002a800808882a6000000000000000000144004000000000000028800800000000000000000000000000000000000000 0x40400300000000000000000004840017c801480000009083a2000000000000000000000000048400100000000000000000000000000000000000000b2039200000000000000000000000000000002c3c0400000000000000000002430088000000000000a2022000000000000009083b20000005101100000000928192e0e2130000001210004000000000000000000000000000000000000000000000000000000000000000000003a8008c000000a282262420008000000000000ec01e351001000000014400004c01c300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a202000000001210005040f6000000000000000000000000000000000000000000001400440a2002000000000000000000004840030000000000000000000000000000000000000000000000000000000028a00800000004c41d3000000000000144044000000000000000000000000000000005140100000000000000a860b000000000000000000000000000000000000000000000000000000000000000000000000000024200180000000000000000005100100000000000000000000000000000000000000000000000000000000000000000000000000000000000908006000000000000000000000000000000000000028a00800000000000000000000000000108002000000000000283884000000000000000000000000000000000000007431108000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000242000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x1c00000e000007000003000001c00000e000007000003800000c00000c000007000002800001c00000a000007000003800001800000c000006000002800001400000e000006000002800001400000e000006000003800001800000e000005000003800000c00000a000007000002800001c00000e000007000003800001800000e000007000003800001c00000e000005000003000001800000a000007000003000001800000c000006000003000001800000e000008000003800001c00000c000007000003800000c00000e000006000003000001c00000c000005000003000001800000a000006000003000001400000a000004000003000001800000e000006000003000001800000c000005000003000001400000c000004000001800000c000008000003000002000000c00000a000007000003000001c00000e000007000003800001c00000e000006000003800001800000e000007000003000001c00000c000008000002800001c00000e000007000003000001c00000e000007000001800002000000c000008000003000001c000010000007000003800001400000c000007000003800001c00000e000007000003000001c000010000006000003800001c000006000006000003000001c00000e000007000004000001c00000e000006000003800001c00000e000005000003000001c00000c000005000003800001800000e000006000003800001c00000e000005000003800001c00000c000005000003000001c00000e000006000003000001c00000e000007000003800001c00000e000007000001800001800000c000007000003000001c00000e000005000003000001800000c000006000001800001c00000a000007000002000001000000e000007000002000001400000c000007000003000001400000c000007000003800001c00000e000006000003800001000000e000006000003800001c00000c000006000003800001800000e000003000002000001000000c0000030000018000018000008000003000001800000c000006000003
abbrev coreR : List St := (((mkInpwA qn1 475321 [(16480809,9),(16252759,10),(6119903,10),(16482297,11)] qa32).sublists.filter (okRoot qn7 8521760 8792227 12)).map (fun l=>⟨0,Nat.sub 8792227 (sumC l),l⟩))
abbrev kidsR := coreR.flatMap (kidsL qn1 qn7 8521760 11)
abbrev funR (i:Nat) (z:St):Bool:= !vetoF (speedB tc466 litLookup) qn1 475321 16301894 qn7 8521760 i z.ls z.pz z.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece0:((kidsR.drop 0).take 4).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece4:((kidsR.drop 4).take 1).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece5:((kidsR.drop 5).take 1).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece6:((kidsR.drop 6).take 5).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece11:((kidsR.drop 11).take 5).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev grand16 := ((kidsR.drop 16).take 1).flatMap (kidsL qn1 qn7 8521760 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p16b40:(grand16.drop 40).all (funR 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p16b32:((grand16.drop 32).take 8).all (funR 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p16b24:((grand16.drop 24).take 8).all (funR 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p16b16:((grand16.drop 16).take 8).all (funR 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p16b8:((grand16.drop 8).take 8).all (funR 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p16b0:((grand16.drop 0).take 8).all (funR 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece16:((kidsR.drop 16).take 1).all (funR 11)=true:=expandV (speedB tc466 litLookup) qn1 475321 16301894 qn7 8521760 8 ((kidsR.drop 16).take 1) (by decide +kernel) (glueSlice (xs:=grand16) (p:=funR 10) (d:=0) p16b0 (glueSlice (xs:=grand16) (p:=funR 10) (d:=8) p16b8 (glueSlice (xs:=grand16) (p:=funR 10) (d:=16) p16b16 (glueSlice (xs:=grand16) (p:=funR 10) (d:=24) p16b24 (glueSlice (xs:=grand16) (p:=funR 10) (d:=32) p16b32 p16b40)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece17:((kidsR.drop 17).take 1).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece18:((kidsR.drop 18).take 1).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece19:((kidsR.drop 19).take 1).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece20:((kidsR.drop 20).take 2).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece22:((kidsR.drop 22).take 4).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece26:((kidsR.drop 26).take 1).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece27:((kidsR.drop 27).take 1).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece28:((kidsR.drop 28).take 3).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece31:((kidsR.drop 31).take 2).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece33:((kidsR.drop 33).take 2).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece35:((kidsR.drop 35).take 2).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece37:((kidsR.drop 37).take 3).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece40:((kidsR.drop 40).take 1).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece41:((kidsR.drop 41).take 1).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece42:(kidsR.drop 42).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wholer:coreR.all (funR 12)=true:=expandV (speedB tc466 litLookup) qn1 475321 16301894 qn7 8521760 9 coreR (by decide +kernel) (glueSlice (xs:=kidsR) (p:=funR 11) (d:=0) piece0 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=4) piece4 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=5) piece5 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=6) piece6 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=11) piece11 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=16) piece16 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=17) piece17 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=18) piece18 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=19) piece19 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=20) piece20 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=22) piece22 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=26) piece26 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=27) piece27 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=28) piece28 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=31) piece31 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=33) piece33 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=35) piece35 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=37) piece37 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=40) piece40 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=41) piece41 piece42))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z466 : V qn1 475321 qa32 12 := prove_submatASVX (Q:=475321) (M:=qn1) (A:=qa32) (K:=12) (target:=475321) (ngoal:=16301894) (m60:=qn7) (guard:=8521760) (binit:=8792227) (lanes:=[(16480809,9),(16252759,10),(6119903,10),(16482297,11)]) (speedPick litLookup oc466) (by decide +kernel) (bc z453 (bc z458 (bc z459 (bc z465 ball_nil)))) wholer
lemma z467 : V 67645997055 3221332364 (inpA 2029) 12 := trC 0x2d528318d24e1c421115710200c1cf1142818d889079284a7c681678979318b885848847 z466 (by decide +kernel)
lemma sol2029 : root 2029 := killP (Ms:=67645997055) (Ks:=12) (by decide +kernel) z467
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4079 : bank CELL_FULL 4079 13 := dupB (coverDup (masks:=[2029,3053,3565,3821,3949,4013,4077]) (by decide +kernel) (bc sol2029 (bc sol3053 (bc sol3565 (bc sol3821 (bc sol3949 (bc sol4013 (bc sol4077 ball_nil))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4093 : bank CELL_FULL 4093 13 := transportP rot1 (M:=CELL_FULL) (A:=inpA 4093) (by decide +kernel) h4079
lemma sol2031 : root 2031 := subroot (z:=4079) (by decide +kernel) h4079
lemma sol2045 : root 2045 := subroot (z:=4093) (by decide +kernel) h4093
lemma sol3055 : root 3055 := subroot (z:=4079) (by decide +kernel) h4079
lemma sol3069 : root 3069 := subroot (z:=4093) (by decide +kernel) h4093
lemma sol3567 : root 3567 := subroot (z:=4079) (by decide +kernel) h4079
lemma sol3581 : root 3581 := subroot (z:=4093) (by decide +kernel) h4093
lemma sol3823 : root 3823 := subroot (z:=4079) (by decide +kernel) h4079
lemma sol3837 : root 3837 := subroot (z:=4093) (by decide +kernel) h4093
lemma sol3951 : root 3951 := subroot (z:=4079) (by decide +kernel) h4079
lemma sol3965 : root 3965 := subroot (z:=4093) (by decide +kernel) h4093
lemma sol4015 : root 4015 := subroot (z:=4079) (by decide +kernel) h4079
lemma sol4029 : root 4029 := subroot (z:=4093) (by decide +kernel) h4093
lemma sol4079 : root 4079 := subroot (z:=4079) (by decide +kernel) h4079
lemma sol4093 : root 4093 := subroot (z:=4093) (by decide +kernel) h4093
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma all13 : SubRefute CELL_FULL 13 := finish (bc sol2015 (bc sol2029 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3039 (bc sol3053 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3551 (bc sol3565 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3807 (bc sol3821 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3935 (bc sol3949 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3999 (bc sol4013 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4063 (bc sol4077 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 ball_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end PEqualNP.Outside.V_meta_125282__k14_aux
namespace PEqualNP.Outside.V_meta_125282__k14_aux
namespace Wit
open PEqualNP.CircuitLowerBounds
def wit:Circuit:=⟨[⟨.or,[10,5]⟩,⟨.or,[1,12]⟩,⟨.or,[1,6]⟩,⟨.and,[12,14]⟩,⟨.not,[0]⟩,⟨.or,[9,15]⟩,⟨.and,[7,16]⟩,⟨.or,[0,14]⟩,⟨.and,[17,19]⟩,⟨.not,[13]⟩,⟨.or,[3,8]⟩,⟨.and,[21,22]⟩,⟨.or,[18,20]⟩,⟨.or,[23,24]⟩],25⟩
lemma legal:PEqualNP.MetaComplexity.FanInTwo wit:=by
 simp[PEqualNP.MetaComplexity.FanInTwo,wit]
lemma earlier:PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit:=by decide
end Wit
section
open Wit in
lemma upper14:(∃ C:PEqualNP.CircuitLowerBounds.Circuit,
 PEqualNP.MetaComplexity.FanInTwo C ∧
 PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
 C.size≤14 ∧
 PEqualNP.Represents.Represents (fun (i j:Fin 6) => Nat.testBit 3334235788 (6 * i.val+j.val)) C):=by
 exact ⟨wit,legal,earlier,by decide,by decide +kernel⟩
end
end PEqualNP.Outside.V_meta_125282__k14_aux
theorem PEqualNP.Outside.V_meta_125282__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3334235788 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3334235788 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_125282__k14_aux.upper14, ?_⟩
  intro C hf rb hr
  exact PEqualNP.Outside.V_meta_125282__k14_aux.lower PEqualNP.Outside.V_meta_125282__k14_aux.all13 C hf rb hr
