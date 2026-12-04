import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_125436__k14_aux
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
def TARGET_FULL : ℕ := 14621637090
lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]
def allCells : List (Fin 6 × Fin 6) := [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5)]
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
lemma hGOAL_eq : enc (allCells.map (fun p => (14514288807 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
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
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (14514288807 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
      (14514288807 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125436__k14_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125436__k14_aux
namespace PEqualNP.Outside.V_meta_125436__k14_aux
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
end PEqualNP.Outside.V_meta_125436__k14_aux
namespace PEqualNP.Outside.V_meta_125436__k14_aux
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
def Y (j:Nat):Nat:=14621637090+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& CELL_FULL=TARGET_FULL) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [hCELL_def,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=14621637090 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=14621637090+68719476736*j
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
end PEqualNP.Outside.V_meta_125436__k14_aux
namespace PEqualNP.Outside.V_meta_125436__k14_aux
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
end PEqualNP.Outside.V_meta_125436__k14_aux
namespace PEqualNP.Outside.V_meta_125436__k14_aux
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
end PEqualNP.Outside.V_meta_125436__k14_aux
namespace PEqualNP.Outside.V_meta_125436__k14_aux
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
abbrev qa0:List Nat:=[15,3840,61440,4369,8738,17476]
abbrev qa1:List Nat:=[7,448,3584,585,1170]
abbrev qa2:List Nat:=[15,240,3840,273,546,1092]
abbrev qa3:List Nat:=[56,448,73,146]
abbrev qa4:List Nat:=[15,240,3840,61440,4369,8738,17476]
abbrev qa5:List Nat:=[31,31744,1015808,32505856,1082401,2164802,4329604,8659208]
abbrev qa6:List Nat:=[31,31744,1015808,33825,67650,135300,270600]
abbrev qa7:List Nat:=[7,448,73,146]
abbrev qa8:List Nat:=[240,3840,61440,4369,8738,17476]
abbrev qa9:List Nat:=[15,240,61440,4369,8738,34952]
abbrev qa10:List Nat:=[31,992,31744,1015808,33825,67650,135300,270600]
abbrev qa11:List Nat:=[31,31744,1015808,32505856,1082401,2164802,4329604,17318416]
abbrev qa12:List Nat:=[15,240,3840,4369,8738,34952]
abbrev qa13:List Nat:=[7,56,448,73,146]
abbrev qa14:List Nat:=[31,992,31744,33825,67650,135300,541200]
abbrev qa15:List Nat:=[63,4032,258048,16515072,67645734912,1090785345,2181570690,4363141380,8726282760,34905131040]
abbrev qa16:List Nat:=[31,992,1057,2114,4228,16912]
abbrev qa17:List Nat:=[63,258048,16515072,266305,532610,1065220,2130440,8521760]
abbrev qa18:List Nat:=[31,31744,1015808,33825,67650,135300,541200]
abbrev qa19:List Nat:=[15,3840,61440,983040,69905,139810,279620]
abbrev qa20:List Nat:=[3,12,42]
abbrev qa21:List Nat:=[15,240,3840,983040,69905,139810,559240]
abbrev qa22:List Nat:=[7,56,73,146]
abbrev qa23:List Nat:=[31,992,31744,32505856,1082401,2164802,4329604,8659208]
abbrev qa24:List Nat:=[240,3840,61440,4369,8738,34952]
abbrev qa25:List Nat:=[15,3840,61440,4369,17476,34952]
abbrev qa26:List Nat:=[63,258048,16515072,1056964608,17043521,34087042,68174084,136348168,545392672]
abbrev qa27:List Nat:=[240,3840,273,546,1092]
abbrev qa28:List Nat:=[992,31744,1015808,33825,67650,135300,270600]
abbrev qa29:List Nat:=[7,56,73,292]
abbrev qa30:List Nat:=[992,31744,1057,2114,4228,16912]
abbrev qa31:List Nat:=[15,240,3840,61440,4369,17476,34952]
abbrev qa32:List Nat:=[15,3840,61440,983040,139810,279620,559240]
abbrev qa33:List Nat:=[15,3840,273,546,2184]
abbrev qa34:List Nat:=[15,240,3840,4369,8738,17476]
abbrev qa35:List Nat:=[15,240,3840,61440,69905,139810,559240]
abbrev qa36:List Nat:=[15,3840,273,546,1092,2184]
abbrev qa37:List Nat:=[15,3840,273,546,1092]
abbrev qa38:List Nat:=[7,448,3584,28672,4681,9362]
abbrev qa39:List Nat:=[7,56,448,585,1170,2340]
abbrev qa40:List Nat:=[15,240,273,546,1092,2184]
abbrev qa41:List Nat:=[56,448,3584,585,1170,2340]
abbrev qa42:List Nat:=[15,3840,61440,8738,17476,34952]
abbrev qa43:List Nat:=[992,31744,1015808,33825,67650,135300,541200]
abbrev qa44:List Nat:=[56,448,3584,585,1170]
abbrev qa45:List Nat:=[7,56,146,292]
abbrev qa46:List Nat:=[7,56,9,18]
abbrev qa47:List Nat:=[7,56,448,3584,585,1170]
abbrev qa48:List Nat:=[7,56,448,1170,2340]
abbrev qa49:List Nat:=[7,56,73,146,292]
abbrev qa50:List Nat:=[7,448,73,146,292]
abbrev qa51:List Nat:=[7,56,448,3584,585,2340]
abbrev qa52:List Nat:=[7,448,3584,585,2340]
abbrev qa53:List Nat:=[15,240,273,546,2184]
abbrev qa54:List Nat:=[7,56,3584,585,1170,2340]
abbrev qa55:List Nat:=[31,31744,1057,2114,4228,16912]
abbrev qa56:List Nat:=[15,3840,61440,4369,8738,34952]
abbrev qa57:List Nat:=[7,56,448,28672,4681,9362,18724]
abbrev qa58:List Nat:=[7,56,3584,585,1170]
abbrev qa59:List Nat:=[31,992,31744,1057,2114,4228,8456]
abbrev qa60:List Nat:=[7,56,448,3584,1170,2340]
abbrev qn0:Nat:=1048575
abbrev qn1:Nat:=34359738367
abbrev qn2:Nat:=1073741823
abbrev qn3:Nat:=226785762
abbrev qn4:Nat:=34905131040
abbrev qn5:Nat:=1006632960
abbrev qn6:Nat:=9223372036854775807
abbrev qn7:Nat:=18446744073709551615
abbrev qn8:Nat:=2233928386592
abbrev qn9:Nat:=1793150419328
abbrev qn10:Nat:=68719476735
abbrev qn11:Nat:=633825300114114700748351602687
abbrev qn12:Nat:=142971416741920
abbrev qn13:Nat:=68719476799
abbrev qn14:Nat:=1167157362688
abbrev qn15:Nat:=67645734912
abbrev qn16:Nat:=139620524162
abbrev qn17:Nat:=13967325666
abbrev qn18:Nat:=2442762649635
abbrev qn19:Nat:=36028797018963967
abbrev qn20:Nat:=1653562409344
abbrev qn21:Nat:=1152921504606846975
abbrev qn22:Nat:=1116964193296
abbrev qn23:Nat:=1930589396992
abbrev qn24:Nat:=79228162514264337593543950335
abbrev qn25:Nat:=18014398509481983
abbrev qn26:Nat:=26959946667150639794667015087019630673637144422540572481103610249215
abbrev qn27:Nat:=1267650600228229401496703205375
abbrev qn28:Nat:=22835963083295358096932575511191922182123945983
abbrev us4077:List Nat:=[qn13,274878164992,549772328960, qn14,1090785345,2181570690,4363141380,8726282760,17452565520, qn4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z0 : V 15 9 [12,5] 3 := prove_submatASV (Q:=9) (M:=15) (A:=[12,5]) (K:=3) (target:=9) (ngoal:=6) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z1 : V 360 264 qa7 3 := trC 0x1420c1204183 z0 (by decide +kernel)
lemma z2 : V 54 20 qa7 3 := trC 0x142101084143 z0 (by decide +kernel)
lemma z3 : V 432 272 qa7 3 := trC 0x1421012041c3 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z4 : V 511 285 qa7 7 := prove_submatASV (Q:=285) (M:=511) (A:=qa7) (K:=7) (target:=285) (ngoal:=226) (m60:=qn0) (guard:=133152) (binit:=145635) (lanes:=[(360,4),(54,4),(432,4)]) (by decide +kernel) (bc z1 (bc z2 (bc z3 ball_nil))) (by decide +kernel)
lemma z5 : V 755915817350 618475291010 us4077 7 := trC 0x9462051c49c95084c7903902901 z4 (by decide +kernel)
lemma z6 : V 1548335851648 1374389545088 us4077 7 := trC 0x9462c51c4a098c87c7983442341 z4 (by decide +kernel)
lemma z7 : V qn9 qn20 us4077 7 := trC 0x9461c52049c94c8507a037c2801 z4 (by decide +kernel)
lemma z8 : V 54 34 qa3 3 := trC 0x82081144103 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z9 : V 511 98 qa3 7 := prove_submatASV (Q:=98) (M:=511) (A:=qa3) (K:=7) (target:=98) (ngoal:=413) (m60:=262143) (guard:=32) (binit:=35) (lanes:=[(54,4)]) (by decide +kernel) (bc z8 ball_nil) (by decide +kernel)
lemma z10 : V 1554778327552 283467843584 us4077 7 := trC 0x9432412c29863c4445a098478c8 z9 (by decide +kernel)
lemma z11 : V 1797446435456 558345748608 us4077 7 := trC 0x9432411c29c65444c5a098477c8 z9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z12 : V 63 33 [12,48,21] 4 := prove_submatASV (Q:=33) (M:=63) (A:=[12,48,21]) (K:=4) (target:=33) (ngoal:=30) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z13 : V 2885 2049 qa44 4 := trC 0x822042c6183245 z12 (by decide +kernel)
lemma z14 : V 3078 2050 qa44 3 := trC 0x820812c4283 z0 (by decide +kernel)
lemma z15 : V 325 257 qa3 3 := trC 0x82204183 z0 (by decide +kernel)
lemma z16 : V 390 258 qa3 3 := trC 0x820812041c3 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z17 : V 511 267 qa3 6 := prove_submatASV (Q:=267) (M:=511) (A:=qa3) (K:=6) (target:=267) (ngoal:=244) (m60:=qn0) (guard:=2080) (binit:=2210) (lanes:=[(325,4),(390,4)]) (by decide +kernel) (bc z15 (bc z16 ball_nil)) (by decide +kernel)
lemma z18 : V 3647 2059 qa44 6 := trC 0x2c9288247 z17 (by decide +kernel)
lemma z19 : V 4039 2179 qa44 6 := trC 0x22c92482872c6285244 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z20 : V 4095 2187 qa44 8 := prove_submatASV (Q:=2187) (M:=4095) (A:=qa44) (K:=8) (target:=2187) (ngoal:=1908) (m60:=qn1) (guard:=8521760) (binit:=8788259) (lanes:=[(2885,5),(3078,4),(3647,7),(4039,7)]) (by decide +kernel) (bc z13 (bc z14 (bc z18 (bc z19 ball_nil)))) (by decide +kernel)
lemma z21 : V 2098100578432 1099520026752 us4077 8 := trC 0x9439c9986a0c1c14c73447caa025c84458cb z20 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z22 : V 63 26 [12,48,21] 3 := prove_submatASV (Q:=26) (M:=63) (A:=[12,48,21]) (K:=3) (target:=26) (ngoal:=37) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z23 : V 438 164 qa3 3 := trC 0x822062040811c51c3 z22 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z24 : V 511 165 qa3 5 := prove_submatASV (Q:=165) (M:=511) (A:=qa3) (K:=5) (target:=165) (ngoal:=346) (m60:=qn0) (guard:=32) (binit:=33) (lanes:=[(438,4)]) (by decide +kernel) (bc z23 ball_nil) (by decide +kernel)
lemma z25 : V 56784 18576 qa0 5 := trC 0x1c31821012c62852043c9388307 z24 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z26 : V 15 6 [12,5] 3 := prove_submatASV (Q:=6) (M:=15) (A:=[12,5]) (K:=3) (target:=6) (ngoal:=9) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z27 : V 432 160 qa7 3 := trC 0x1421012041c3 z26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z28 : V 63 30 [3,48,21] 4 := prove_submatASV (Q:=30) (M:=63) (A:=[3,48,21]) (K:=4) (target:=30) (ngoal:=33) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z29 : V 365 108 qa7 4 := trC 0x144206082203185 z28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z30 : V 511 236 qa7 6 := prove_submatASV (Q:=236) (M:=511) (A:=qa7) (K:=6) (target:=236) (ngoal:=275) (m60:=qn0) (guard:=2080) (binit:=2146) (lanes:=[(432,4),(365,5)]) (by decide +kernel) (bc z27 (bc z29 ball_nil)) (by decide +kernel)
lemma z31 : V 57582 24744 qa0 6 := trC 0x1c63c90c31853880c2384347381 z30 (by decide +kernel)
lemma z32 : V 61152 26784 qa0 6 := trC 0x1c63c92c3185388282384347241 z30 (by decide +kernel)
lemma z33 : V 3126 1076 qa1 4 := trC 0x1442c6082103285281 z28 (by decide +kernel)
lemma z34 : V 3504 1328 qa1 4 := trC 0x1442c62021032851c1 z28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z35 : V 4095 1341 qa1 7 := prove_submatASV (Q:=1341) (M:=4095) (A:=qa1) (K:=7) (target:=1341) (ngoal:=2754) (m60:=qn1) (guard:=2080) (binit:=2210) (lanes:=[(3126,5),(3504,5)]) (by decide +kernel) (bc z33 (bc z34 ball_nil)) (by decide +kernel)
lemma z36 : V 48059 10425 qa0 7 := trC 0x1c63cc3c90c310430a3c71c534b308 z35 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z37 : V 65535 26809 qa0 9 := prove_submatASV (Q:=26809) (M:=65535) (A:=qa0) (K:=9) (target:=26809) (ngoal:=38726) (m60:=qn7) (guard:=8521760) (binit:=8792227) (lanes:=[(56784,6),(57582,7),(61152,7),(48059,8)]) (by decide +kernel) (bc z25 (bc z31 (bc z32 (bc z36 ball_nil)))) (by decide +kernel)
lemma z38 : V 1870461928334 768799146370 us4077 9 := trC 0x948a109cc90424784f54b9039457cd4c90414c680e50a902 z37 (by decide +kernel)
lemma z39 : V 365 297 qa1 4 := trC 0x144086202005181 z28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z40 : V 4095 1337 qa1 8 := prove_submatASV (Q:=1337) (M:=4095) (A:=qa1) (K:=8) (target:=1337) (ngoal:=2758) (m60:=qn10) (guard:=2080) (binit:=2275) (lanes:=[(365,5),(3504,5)]) (by decide +kernel) (bc z39 (bc z34 ball_nil)) (by decide +kernel)
lemma z41 : V 1861869896070 691489735042 us4077 8 := trC 0x946a0c9039c91c47ca0414c79c580b902508 z40 (by decide +kernel)
lemma z42 : V 2098100578432 1236958980224 us4077 8 := trC 0x9469cc983a091c44ca3417c79c55cb4428c8 z40 (by decide +kernel)
lemma z43 : V 365 108 qa1 4 := trC 0x144206082203185 z28 (by decide +kernel)
lemma z44 : V 2605 556 qa1 4 := trC 0x1442c60822c3245 z28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z45 : V 4095 1660 qa1 8 := prove_submatASV (Q:=1660) (M:=4095) (A:=qa1) (K:=8) (target:=1660) (ngoal:=2435) (m60:=qn1) (guard:=133152) (binit:=145635) (lanes:=[(365,5),(2605,5),(3126,5)]) (by decide +kernel) (bc z43 (bc z44 (bc z33 ball_nil))) (by decide +kernel)
lemma z46 : V 1860795892037 211527401792 us4077 8 := trC 0x9469c9a0c9039c550880b90218448778a z45 (by decide +kernel)
lemma z47 : V 1891942008994 1236958972066 us4077 8 := trC 0x9469c990ca031c54c804b7c29045c794a8c1 z45 (by decide +kernel)
lemma z48 : V 1617055328418 1236950591650 us4077 8 := trC 0x94698990ca0390544894b8c24443478ca7c1 z45 (by decide +kernel)
lemma z49 : V 153 24 qa37 3 := trC 0x1c2101103 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z50 : V 511 86 qa7 5 := prove_submatASV (Q:=86) (M:=511) (A:=qa7) (K:=5) (target:=86) (ngoal:=425) (m60:=qn0) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z51 : V 3822 588 qa37 5 := trC 0x1c61c41852c9247288283041282 z50 (by decide +kernel)
lemma z52 : V 45 12 qa7 3 := trC 0x1420c1084 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z53 : V 511 204 qa7 6 := prove_submatASV (Q:=204) (M:=511) (A:=qa7) (K:=6) (target:=204) (ngoal:=307) (m60:=qn0) (guard:=32) (binit:=34) (lanes:=[(45,4)]) (by decide +kernel) (bc z52 ball_nil) (by decide +kernel)
lemma z54 : V 3003 792 qa37 6 := trC 0x1c62c90c31c52482442c7 z53 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z55 : V 4095 860 qa37 8 := prove_submatASV (Q:=860) (M:=4095) (A:=qa37) (K:=8) (target:=860) (ngoal:=3235) (m60:=qn10) (guard:=133152) (binit:=137380) (lanes:=[(153,4),(3822,6),(3003,7)]) (by decide +kernel) (bc z49 (bc z51 (bc z54 ball_nil))) (by decide +kernel)
lemma z56 : V 1349693475433 78383155296 us4077 8 := trC 0x9482461852c7904902243a0c84a7898cb z55 (by decide +kernel)
lemma z57 : V 41120 8320 qa0 3 := trC 0x1c21413c4343 z26 (by decide +kernel)
lemma z58 : V 3120 1056 qa1 3 := trC 0x1421012c4283 z26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z59 : V 63 28 [3,48,21] 3 := prove_submatASV (Q:=28) (M:=63) (A:=[3,48,21]) (K:=3) (target:=28) (ngoal:=35) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z60 : V 365 104 qa1 3 := trC 0x144082206203185 z59 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z61 : V 4095 1640 qa1 7 := prove_submatASV (Q:=1640) (M:=4095) (A:=qa1) (K:=7) (target:=1640) (ngoal:=2455) (m60:=qn1) (guard:=2080) (binit:=2275) (lanes:=[(3120,4),(365,4)]) (by decide +kernel) (bc z58 (bc z60 ball_nil)) (by decide +kernel)
lemma z62 : V 48059 12688 qa0 7 := trC 0x1c60c32c93cc1c524834b2443c730a z61 (by decide +kernel)
lemma z63 : V 2605 552 qa1 3 := trC 0x1440822c62c3245 z59 (by decide +kernel)
lemma z64 : V 3126 50 qa1 3 := trC 0x1442c20861032812c5 z59 (by decide +kernel)
lemma z65 : V 3504 176 qa1 3 := trC 0x1442c22061032811c5 z59 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z66 : V 4095 762 qa1 7 := prove_submatASV (Q:=762) (M:=4095) (A:=qa1) (K:=7) (target:=762) (ngoal:=3333) (m60:=qn1) (guard:=8521760) (binit:=9320675) (lanes:=[(365,4),(2605,4),(3126,4),(3504,4)]) (by decide +kernel) (bc z60 (bc z63 (bc z64 (bc z65 ball_nil)))) (by decide +kernel)
lemma z67 : V 56797 5588 qa0 7 := trC 0x1c60c33cc3c910430a3c73c53c238b388 z66 (by decide +kernel)
def tc68:TreeB:=(.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (19584,3,[3072,16384,17408])) (.branch 80 (.leaf (41120,3,[160,8224])) (.leaf (16524,3,[12,16384,16388])))) (.branch 160 (.leaf (41120,3,[32896,40960])) (.branch 200 (.leaf (61152,5,[8736,17472,57344,60928])) (.leaf (2433,3,[1,257,2304]))))) (.branch 360 (.branch 280 (.leaf (45243,6,[11,4113,12339,45056])) (.branch 320 (.leaf (2433,3,[1,257,2305])) (.leaf (48059,6,[2816,4369,11051,45056])))) (.branch 400 (.leaf (56797,6,[13,3328,4369,17476,53248])) (.branch 440 (.leaf (57582,5,[8226,16452,57344,57358])) (.leaf (48059,5,[2816,4369,8747,45056,47915])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (57582,5,[14,8226,16452,57344,57378])) (.branch 560 (.leaf (48059,5,[3003,4369,11042,11051,45056])) (.leaf (43936,5,[2816,8736,8992,40960])))) (.branch 640 (.leaf (27812,4,[3200,8228,17412,24576,24740])) (.branch 680 (.leaf (20565,4,[5,4113,20480])) (.leaf (48059,6,[11,4369,11051,45056]))))) (.branch 840 (.branch 760 (.leaf (57582,6,[8226,16452,57344,57358])) (.branch 800 (.leaf (61152,5,[3584,8736,17472,57344,57888])) (.leaf (48059,6,[4369,8747,11051,45056])))) (.branch 920 (.branch 880 (.leaf (48059,6,[4369,11042,11051,45056])) (.leaf (47361,3,[1,4353,10496,45056]))) (.branch 960 (.leaf (61152,5,[224,8736,17472,57344])) (.leaf (61166,4,[14,204,11810,58436])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc68:treeOK 65535 13780 tc68=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z68 : V 65535 13780 qa0 9 := prove_submatASVX (Q:=13780) (M:=65535) (A:=qa0) (K:=9) (target:=13780) (ngoal:=51755) (m60:=qn7) (guard:=133152) (binit:=137317) (lanes:=[(41120,4),(48059,8),(56797,8)]) (speedPick (marker5 tc68) oc68) (by decide +kernel) (bc z57 (bc z62 (bc z67 ball_nil))) (by decide +kernel)
lemma z69 : V 1899460037225 147111282784 us4077 9 := trC 0x9482461852c79049022439cc54a4895cba1084e78d8cf z68 (by decide +kernel)
lemma z70 : V 3276 1224 qa0 4 := trC 0x1c42c61c2183285181 z28 (by decide +kernel)
lemma z71 : V 52416 33984 qa0 4 := trC 0x1c42c63c2183285381 z28 (by decide +kernel)
lemma z72 : V 438 180 qa1 4 := trC 0x1442060821031c51c1 z28 (by decide +kernel)
lemma z73 : V 3504 2224 qa1 4 := trC 0x1442062c21031c5281 z28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z74 : V 4095 2812 qa1 7 := prove_submatASV (Q:=2812) (M:=4095) (A:=qa1) (K:=7) (target:=2812) (ngoal:=1283) (m60:=4294967295) (guard:=133152) (binit:=141474) (lanes:=[(365,5),(438,5),(3504,5)]) (by decide +kernel) (bc z43 (bc z72 (bc z73 ball_nil))) (by decide +kernel)
lemma z75 : V 56797 38360 qa0 7 := trC 0x1c62c90c33cc1852880c238b1843c730a z74 (by decide +kernel)
lemma z76 : V 61166 34538 qa0 7 := trC 0x1c62c93c30cc1852883823cb3c424734138a z74 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z77 : V 4095 2814 qa1 7 := prove_submatASV (Q:=2814) (M:=4095) (A:=qa1) (K:=7) (target:=2814) (ngoal:=1281) (m60:=134217727) (guard:=2080) (binit:=2210) (lanes:=[(365,5),(3504,5)]) (by decide +kernel) (bc z43 (bc z73 ball_nil)) (by decide +kernel)
lemma z78 : V 48059 37818 qa0 7 := trC 0x1c62c90c33cc1043c730a1c530834b z77 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z79 : V 65535 38906 qa0 9 := prove_submatASV (Q:=38906) (M:=65535) (A:=qa0) (K:=9) (target:=38906) (ngoal:=26629) (m60:=qn19) (guard:=545392672) (binit:=562436388) (lanes:=[(3276,5),(52416,5),(56797,8),(61166,8),(48059,8)]) (by decide +kernel) (bc z70 (bc z71 (bc z75 (bc z76 (bc z78 ball_nil))))) (by decide +kernel)
lemma z80 : V 1030794015175 755914535362 us4077 9 := trC 0x9482072059469049d050f48d4ce98c50b4894ca z79 (by decide +kernel)
lemma z81 : V 45067 40969 qa8 4 := trC 0x460023c3345301 z28 (by decide +kernel)
lemma z82 : V 3276 1164 qa8 4 := trC 0x2c61c2285181 z28 (by decide +kernel)
lemma z83 : V 438 278 qa3 4 := trC 0x842022031c1 z28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z84 : V 511 342 qa3 6 := prove_submatASV (Q:=342) (M:=511) (A:=qa3) (K:=6) (target:=342) (ngoal:=169) (m60:=qn0) (guard:=32) (binit:=33) (lanes:=[(438,5)]) (by decide +kernel) (bc z83 ball_nil) (by decide +kernel)
lemma z85 : V 60942 41996 qa8 6 := trC 0xc30410c22c62442853c9347388 z84 (by decide +kernel)
lemma z86 : V 61695 41117 qa8 7 := trC 0xc604c0890031c41ca1013c534b388302 z35 (by decide +kernel)
lemma z87 : V 56797 33949 qa8 7 := trC 0xc63c91c30043ca3071011c5388302 z35 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z88 : V 65535 42141 qa8 9 := prove_submatASV (Q:=42141) (M:=65535) (A:=qa8) (K:=9) (target:=42141) (ngoal:=23394) (m60:=qn7) (guard:=545392672) (binit:=562440484) (lanes:=[(45067,5),(3276,5),(60942,7),(61695,8),(56797,8)]) (by decide +kernel) (bc z81 (bc z82 (bc z85 (bc z86 (bc z87 ball_nil))))) (by decide +kernel)
lemma z89 : V 2106692643456 1520426821760 us4077 9 := trC 0x9442421c12c39cc54a4c95cb9883c6345447a1084e7cd8cf z88 (by decide +kernel)
lemma z90 : V 20525 16425 qa38 4 := trC 0x144086382005301 z28 (by decide +kernel)
lemma z91 : V 24630 16434 qa38 4 := trC 0x144086382103385341 z28 (by decide +kernel)
lemma z92 : V 29183 16763 qa38 7 := trC 0x8938338c04834234b00730130a z74 (by decide +kernel)
lemma z93 : V 32319 19515 qa38 7 := trC 0x893830c500830224b307341 z74 (by decide +kernel)
lemma z94 : V 4095 3451 qa38 7 := trC 0x892c3007241048282 z77 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z95 : V 32767 19835 qa38 9 := prove_submatASV (Q:=19835) (M:=32767) (A:=qa38) (K:=9) (target:=19835) (ngoal:=12932) (m60:=1125899906842623) (guard:=545392672) (binit:=562436388) (lanes:=[(20525,5),(24630,5),(29183,8),(32319,8),(4095,8)]) (by decide +kernel) (bc z90 (bc z91 (bc z92 (bc z93 (bc z94 ball_nil))))) (by decide +kernel)
lemma z96 : V 2166820055202 2061592701090 us4077 9 := trC 0x946903a0f9cc9891c40417cd4ca3479c59428ce5cb448 z95 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z97 : V 4095 1141 qa37 5 := prove_submatASV (Q:=1141) (M:=4095) (A:=qa37) (K:=5) (target:=1141) (ngoal:=2954) (m60:=qn10) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z98 : V 4095 1141 qa0 5 := trC 0x0 z97 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z99 : V 511 19 qa3 4 := prove_submatASV (Q:=19) (M:=511) (A:=qa3) (K:=4) (target:=19) (ngoal:=492) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z100 : V 56784 1104 qa0 4 := trC 0x1c31011823c93073882c63c4285 z99 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z101 : V 511 90 qa7 4 := prove_submatASV (Q:=90) (M:=511) (A:=qa7) (K:=4) (target:=90) (ngoal:=421) (m60:=qn0) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z102 : V 57582 8292 qa0 4 := trC 0x1c61c41851c30411c23c9347388 z101 (by decide +kernel)
lemma z103 : V 511 25 qa1 4 := trC 0x1431010c21c7 z99 (by decide +kernel)
lemma z104 : V 3647 1049 qa1 4 := trC 0x1040412c9287248 z101 (by decide +kernel)
lemma z105 : V 4088 1048 qa1 4 := trC 0x1430c11022c6244285 z99 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z106 : V 4095 1049 qa1 6 := prove_submatASV (Q:=1049) (M:=4095) (A:=qa1) (K:=6) (target:=1049) (ngoal:=3046) (m60:=4294967295) (guard:=133152) (binit:=137313) (lanes:=[(511,5),(3647,5),(4088,5)]) (by decide +kernel) (bc z103 (bc z104 (bc z105 ball_nil))) (by decide +kernel)
lemma z107 : V 48059 8241 qa0 6 := trC 0x1c62c93cc0c31043c730a1c530834b z106 (by decide +kernel)
lemma z108 : V 3003 515 qa27 4 := trC 0xc31c91071482c62c4245 z99 (by decide +kernel)
lemma z109 : V 3549 69 qa27 4 := trC 0xc30c22c92c72882861042c5 z99 (by decide +kernel)
lemma z110 : V 3822 582 qa27 4 := trC 0xc60440851c30411822c9247288 z101 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z111 : V 4095 583 qa27 6 := prove_submatASV (Q:=583) (M:=4095) (A:=qa27) (K:=6) (target:=583) (ngoal:=3512) (m60:=qn1) (guard:=133152) (binit:=137313) (lanes:=[(3003,5),(3549,5),(3822,5)]) (by decide +kernel) (bc z108 (bc z109 (bc z110 ball_nil))) (by decide +kernel)
lemma z112 : V 65520 9328 qa0 6 := trC 0x1c41011421832c82052462873cc30934a38b z111 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z113 : V 65535 9333 qa0 8 := prove_submatASV (Q:=9333) (M:=65535) (A:=qa0) (K:=8) (target:=9333) (ngoal:=56202) (m60:=qn6) (guard:=545392672) (binit:=562444514) (lanes:=[(4095,6),(56784,5),(57582,5),(48059,7),(65520,7)]) (by decide +kernel) (bc z98 (bc z100 (bc z102 (bc z107 (bc z112 ball_nil))))) (by decide +kernel)
lemma z114 : V 1044735 147573 qa19 8 := trC 0x3cc30934a38b4d040d44e48f z113 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z115 : V qn0 148341 qa19 9 := prove_submatASV (Q:=148341) (M:=qn0) (A:=qa19) (K:=9) (target:=148341) (ngoal:=900234) (m60:=qn11) (guard:=32) (binit:=32) (lanes:=[(1044735,9)]) (by decide +kernel) (bc z114 ball_nil) (by decide +kernel)
lemma z116 : V 32472030 4463050 qa5 9 := trC 0x2484d061410438c18540d55104138924644e59208254a38748f5d35c358b z115 (by decide +kernel)
lemma z117 : V 1014750 139470 qa28 8 := trC 0x1080450c60874cc40948a44b3904cd4cf484081402403 z113 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z118 : V qn0 173295 qa28 9 := prove_submatASV (Q:=173295) (M:=qn0) (A:=qa28) (K:=9) (target:=173295) (ngoal:=875280) (m60:=qn11) (guard:=32) (binit:=32) (lanes:=[(1014750,9)]) (by decide +kernel) (bc z117 ball_nil) (by decide +kernel)
lemma z119 : V 33554400 5545440 qa5 9 := trC 0x2451822041c31416145515d359251060f54c5ce58d50b60a5475c9588506 z118 (by decide +kernel)
lemma z120 : V 45243 4146 qa0 4 := trC 0x1c61041c51c33c9307348 z101 (by decide +kernel)
lemma z121 : V 3549 340 qa0 4 := trC 0x1c61041851831822c92c7288 z101 (by decide +kernel)
lemma z122 : V 61152 608 qa0 4 := trC 0x1c31811423c93873482c6284245 z99 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z123 : V 65535 4982 qa0 7 := prove_submatASV (Q:=4982) (M:=65535) (A:=qa0) (K:=7) (target:=4982) (ngoal:=60553) (m60:=qn7) (guard:=133152) (binit:=141474) (lanes:=[(45243,5),(3549,5),(61152,5)]) (by decide +kernel) (bc z120 (bc z121 (bc z122 ball_nil))) (by decide +kernel)
lemma z124 : V 28340091 1052010 qa5 7 := trC 0x2482072062056105cf54e50d5cc54b5ca549544543 z123 (by decide +kernel)
lemma z125 : V 31359933 5538216 qa5 7 := trC 0x24824720521008f00e0cd4cc44b20a4896045835025c1 z123 (by decide +kernel)
lemma z126 : V 61152 16992 qa0 4 := trC 0x1c61841c52c32812423c9387348 z101 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z127 : V 65535 21366 qa0 7 := prove_submatASV (Q:=21366) (M:=65535) (A:=qa0) (K:=7) (target:=21366) (ngoal:=44169) (m60:=qn6) (guard:=133152) (binit:=141474) (lanes:=[(45243,5),(3549,5),(61152,5)]) (by decide +kernel) (bc z120 (bc z121 (bc z126 ball_nil))) (by decide +kernel)
lemma z128 : V 913275 298346 qa6 7 := trC 0x24814520720620420338c28934b38a4d04cd48f40e z127 (by decide +kernel)
lemma z129 : V 980925 300456 qa6 7 := trC 0x24824720521008f00e0cd4cc44b20a489084442 z123 (by decide +kernel)
lemma z130 : V 1014750 268746 qa6 7 := trC 0x2482472462054d044f40e48d20c08b04a0c9444483442401 z123 (by decide +kernel)
lemma z131 : V 26425 1320 qa6 4 := trC 0x246244205203242389287348 z101 (by decide +kernel)
lemma z132 : V 879424 264512 qa6 4 := trC 0x2462041853833412c24c9487408 z101 (by decide +kernel)
lemma z133 : V 754423 32994 qa6 6 := trC 0x2441c11421831081851864cc4493ca40b z111 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z134 : V qn0 302570 qa6 9 := prove_submatASV (Q:=302570) (M:=qn0) (A:=qa6) (K:=9) (target:=302570) (ngoal:=746005) (m60:=qn11) (guard:=qn4) (binit:=37120776289) (lanes:=[(913275,8),(980925,8),(1014750,8),(26425,5),(879424,5),(754423,7)]) (by decide +kernel) (bc z128 (bc z129 (bc z130 (bc z131 (bc z132 (bc z133 ball_nil)))))) (by decide +kernel)
lemma z135 : V qn0 302570 qa5 9 := trC 0x0 z134 (by decide +kernel)
lemma z136 : V 65535 21366 qa19 7 := trC 0x0 z127 (by decide +kernel)
lemma z137 : V 987135 66422 qa19 7 := trC 0x4d048f44e40d z123 (by decide +kernel)
lemma z138 : V 1044735 86134 qa19 7 := trC 0x1474d044f48e40d4cc48b44a409043 z123 (by decide +kernel)
lemma z139 : V 721083 65586 qa19 4 := trC 0x1c61041c51c34c9407448 z101 (by decide +kernel)
lemma z140 : V 3549 340 qa19 4 := trC 0x1c61041851831822c92c7288 z101 (by decide +kernel)
lemma z141 : V 978656 16992 qa19 6 := trC 0x1c64c93cc3c31c444734a34144548838b382 z106 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z142 : V qn0 86902 qa19 9 := prove_submatASV (Q:=86902) (M:=qn0) (A:=qa19) (K:=9) (target:=86902) (ngoal:=961673) (m60:=qn27) (guard:=qn4) (binit:=37120776289) (lanes:=[(65535,8),(987135,8),(1044735,8),(721083,5),(3549,5),(978656,7)]) (by decide +kernel) (bc z136 (bc z137 (bc z138 (bc z139 (bc z140 (bc z141 ball_nil)))))) (by decide +kernel)
lemma z143 : V 29224827 1346922 qa5 9 := trC 0x24861461038c10418655240e38a2075d35cf40b10320551160d509 z142 (by decide +kernel)
lemma z144 : V 24871671 5275874 qa5 8 := trC 0x2482451864cc44940a3cb41008d04e00f604581542503 z113 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z145 : V 33554431 5545450 qa5 11 := prove_submatASV (Q:=5545450) (M:=33554431) (A:=qa5) (K:=11) (target:=5545450) (ngoal:=28008981) (m60:=91343852333181432387730302044767688728495783935) (guard:=qn8) (binit:=2372458657889) (lanes:=[(32472030,10),(33554400,10),(28340091,8),(31359933,8),(qn0,10),(29224827,10),(24871671,9)]) (by decide +kernel) (bc z116 (bc z119 (bc z124 (bc z125 (bc z135 (bc z143 (bc z144 ball_nil))))))) (by decide +kernel)
lemma z146 : V 2172190095847 5377391074 us4077 11 := trC 0x94a1c72082c92c69d49d15125d35d0a197d68178d87959052c498f34c98d78e98b z145 (by decide +kernel)
lemma z147 : V 688149 655377 qa28 4 := trC 0x1040860024c34453c1 z28 (by decide +kernel)
lemma z148 : V 917532 655384 qa28 4 := trC 0x1040861024c3445481 z28 (by decide +kernel)
lemma z149 : V 951229 655929 qa28 7 := trC 0x10608c0c90032441ca1c71014c544b4883c2 z35 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z150 : V 511 423 qa3 4 := prove_submatASV (Q:=423) (M:=511) (A:=qa3) (K:=4) (target:=423) (ngoal:=88) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z151 : V 47883 43019 qa8 4 := trC 0xc32c62042453c9307348 z150 (by decide +kernel)
lemma z152 : V 53469 32925 qa8 4 := trC 0xc30c10c23c63843051c9308 z150 (by decide +kernel)
lemma z153 : V 56589 35853 qa8 4 := trC 0xc30c23c63043852c92c7288 z150 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z154 : V 65535 44223 qa8 7 := prove_submatASV (Q:=44223) (M:=65535) (A:=qa8) (K:=7) (target:=44223) (ngoal:=21312) (m60:=qn19) (guard:=133152) (binit:=141474) (lanes:=[(47883,5),(53469,5),(56589,5)]) (by decide +kernel) (bc z151 (bc z152 (bc z153 ball_nil))) (by decide +kernel)
lemma z155 : V 913275 615035 qa28 7 := trC 0x1041034d04cd48f40e48c28940b48a488145407406 z154 (by decide +kernel)
lemma z156 : V 3341 3081 qa27 4 := trC 0x860022c3285201 z28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z157 : V 4095 3723 qa27 7 := prove_submatASV (Q:=3723) (M:=4095) (A:=qa27) (K:=7) (target:=3723) (ngoal:=372) (m60:=qn1) (guard:=32) (binit:=34) (lanes:=[(3341,5)]) (by decide +kernel) (bc z156 ball_nil) (by decide +kernel)
lemma z158 : V 777239 737299 qa28 7 := trC 0x1043883072852c64cc44b3c940a z157 (by decide +kernel)
def tc159:TreeB:=(.branch 1280 (.branch 640 (.branch 320 (.branch 160 (.branch 80 (.branch 40 (.leaf (819496,4,[288,32800,262408,819200])) (.leaf (230048,4,[32800,131200,229376]))) (.branch 120 (.leaf (836609,4,[17409,33793,279552,819200])) (.leaf (787072,3,[262144,786432,786560])))) (.branch 240 (.branch 200 (.leaf (393228,3,[131076,393216])) (.leaf (787340,5,[896,262408,786432,786564]))) (.branch 280 (.leaf (946176,4,[135168,270336,917504])) (.leaf (786696,3,[256,264,262408]))))) (.branch 480 (.branch 400 (.branch 360 (.leaf (163845,3,[131076,163840])) (.leaf (918428,5,[131204,131972,262408,917504]))) (.branch 440 (.leaf (819976,4,[776,33536,262408,819200])) (.leaf (688800,4,[32800,131200,688128,688160])))) (.branch 560 (.branch 520 (.leaf (163845,3,[32769,163840,163844])) (.leaf (917532,4,[28,131076,262152]))) (.branch 600 (.leaf (979997,5,[25625,33793,291848,950272])) (.leaf (950285,5,[163845,393228,950272])))))) (.branch 960 (.branch 800 (.branch 720 (.branch 680 (.leaf (19458,3,[1024,17408,19456])) (.leaf (19457,3,[2048,18432,19456]))) (.branch 760 (.leaf (878592,4,[67584,270336,851968])) (.leaf (9513,4,[288,1057,9216])))) (.branch 880 (.branch 840 (.leaf (576513,4,[17409,19456,33793,559104])) (.leaf (229383,4,[32769,131076,229376]))) (.branch 920 (.leaf (979997,6,[33793,135172,422924,950272])) (.leaf (946204,4,[135172,290824,917504,946184]))))) (.branch 1120 (.branch 1040 (.branch 1000 (.leaf (17280,3,[128,640,896])) (.leaf (918428,4,[896,924,262408,917636]))) (.branch 1080 (.leaf (642049,5,[19456,19457,33793,67584])) (.leaf (951200,4,[800,32800,262400,950272])))) (.branch 1200 (.branch 1160 (.leaf (163861,5,[32769,163840,163845])) (.leaf (709633,5,[33793,152576,688128,692224]))) (.branch 1240 (.leaf (836609,5,[33793,557057,819200])) (.leaf (918408,5,[131968,262408,917504,917632]))))))) (.branch 1920 (.branch 1600 (.branch 1440 (.branch 1360 (.branch 1320 (.leaf (559106,3,[32768,557056,559104])) (.leaf (951229,6,[131204,132004,164773,262408,950272]))) (.branch 1400 (.leaf (979997,6,[29725,33793,135172,291848,950272])) (.leaf (983046,3,[131076,262144,983040])))) (.branch 1520 (.branch 1480 (.leaf (918428,4,[792,896,262408,917504])) (.leaf (164000,3,[131200,163840]))) (.branch 1560 (.leaf (819976,4,[33536,33544,262408,819200])) (.leaf (1013790,6,[67586,135172,161796,270344,983040]))))) (.branch 1760 (.branch 1680 (.branch 1640 (.leaf (979997,6,[33793,291848,950272,954372])) (.leaf (576513,4,[19456,33793,557056,559104]))) (.branch 1720 (.leaf (951200,5,[131200,262400,918400,950272])) (.leaf (951180,6,[33664,131204,262408,950272,951168])))) (.branch 1840 (.branch 1800 (.leaf (951229,5,[825,33697,262408,950272,950404])) (.leaf (951229,7,[32801,131204,132004,262408,950272]))) (.branch 1880 (.leaf (979997,5,[21,33793,135172,291848,950272])) (.leaf (21505,3,[4096,20480,21504])))))) (.branch 2240 (.branch 2080 (.branch 2000 (.branch 1960 (.leaf (979997,6,[33793,291848,844825,950272])) (.leaf (185349,5,[21504,33793,135172,163840]))) (.branch 2040 (.leaf (808960,4,[262144,786432,788480,790528])) (.leaf (576513,4,[19456,19457,33793,559104])))) (.branch 2160 (.branch 2120 (.leaf (979997,5,[33793,135172,291848,294912,950272])) (.leaf (777239,5,[19475,23552,33793,202758,753664]))) (.branch 2200 (.leaf (918412,5,[896,131204,262408,917504,917636])) (.leaf (709653,5,[33793,135172,557073,688128]))))) (.branch 2400 (.branch 2320 (.branch 2280 (.leaf (979997,5,[28700,33793,135172,291848,950272])) (.leaf (753856,3,[32768,131200,753664]))) (.branch 2360 (.leaf (558081,3,[1024,1025,33793])) (.leaf (836609,5,[279552,802816,819200])))) (.branch 2480 (.branch 2440 (.leaf (1016831,6,[99299,131204,164005,262408,1015808])) (.leaf (951229,7,[928,131204,164005,262408,950272]))) (.branch 2520 (.leaf (847648,6,[33824,270592,819200,822048,846848])) (.leaf (951229,6,[825,928,32801,262408,950272]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc159:treeOK qn0 746107 tc159=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z159 : V qn0 746107 qa28 10 := prove_submatASVX (Q:=746107) (M:=qn0) (A:=qa28) (K:=10) (target:=746107) (ngoal:=302468) (m60:=qn24) (guard:=545392672) (binit:=579479909) (lanes:=[(688149,5),(917532,5),(951229,8),(913275,8),(777239,8)]) (speedPick (marker5 tc159) oc159) (by decide +kernel) (bc z147 (bc z148 (bc z149 (bc z155 (bc z158 ball_nil))))) (by decide +kernel)
lemma z160 : V 2110988675968 2074477619584 us4077 10 := trC 0x9452431c12022c49cf54d4cb50c5ce98a3c85c69c7449a148527d08118d3 z159 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4077 : root 4077 := extension 4077 5 us4077 (fun w:Nat=>if w=63 then qn13 else if w=258048 then 274878164992 else if w=16515072 then 549772328960 else if w=qn15 then qn14 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(755915817350,618475291010,7),(1548335851648,1374389545088,7),(qn9, qn20,7),(1554778327552,283467843584,7),(1797446435456,558345748608,7),(2098100578432,1099520026752,8),(1870461928334,768799146370,9),(1861869896070,691489735042,8),(2098100578432,1236958980224,8),(1860795892037,211527401792,8),(1891942008994,1236958972066,8),(1617055328418,1236950591650,8),(1349693475433,78383155296,8),(1899460037225,147111282784,9),(1030794015175,755914535362,9),(2106692643456,1520426821760,9),(2166820055202,2061592701090,9),(2172190095847,5377391074,11),(2110988675968,2074477619584,10)]) (by decide +kernel) (bc z5 (bc z6 (bc z7 (bc z10 (bc z11 (bc z21 (bc z38 (bc z41 (bc z42 (bc z46 (bc z47 (bc z48 (bc z56 (bc z69 (bc z80 (bc z89 (bc z96 (bc z146 (bc z160 ball_nil))))))))))))))))))))
abbrev us3071:List Nat:=[63,4032,258048,16515072,1056964608, qn15,69810262081, qn16,279241048324,558482096648, qn8]
lemma z161 : V 3629260999936 3577716148480 us3071 7 := trC 0xa0658388c28998450180a287a455c28cb888 z66 (by decide +kernel)
lemma z162 : V 3768848179200 2615643496448 us3071 8 := trC 0xa08945a4698788c7c98ca80b5904cd5ce50f4045c1442503 z113 (by decide +kernel)
lemma z163 : V 3367254563953 3367254366304 us3071 7 := trC 0xa0610340c28990430aa45a0244b408 z66 (by decide +kernel)
lemma z164 : V 51 33 [3,12,21] 3 := trC 0x142101144103 z26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z165 : V 63 37 [3,12,21] 4 := prove_submatASV (Q:=37) (M:=63) (A:=[3,12,21]) (K:=4) (target:=37) (ngoal:=26) (m60:=511) (guard:=32) (binit:=32) (lanes:=[(51,4)]) (by decide +kernel) (bc z164 ball_nil) (by decide +kernel)
lemma z166 : V 219 137 qa29 4 := trC 0x1c6104185183 z165 (by decide +kernel)
lemma z167 : V 60 24 qa20 3 := trC 0x102141084 z26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z168 : V 63 24 qa20 4 := prove_submatASV (Q:=24) (M:=63) (A:=qa20) (K:=4) (target:=24) (ngoal:=39) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(60,4)]) (by decide +kernel) (bc z167 ball_nil) (by decide +kernel)
lemma z169 : V 438 160 qa29 4 := trC 0x1c50411c32061c2204 z168 (by decide +kernel)
lemma z170 : V 455 129 qa29 4 := trC 0x1c5201183046182204 z168 (by decide +kernel)
lemma z171 : V 504 168 qa29 4 := trC 0x1c61822042011c3 z165 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z172 : V 511 169 qa29 6 := prove_submatASV (Q:=169) (M:=511) (A:=qa29) (K:=6) (target:=169) (ngoal:=342) (m60:=qn0) (guard:=8521760) (binit:=8788065) (lanes:=[(219,5),(438,5),(455,5),(504,5)]) (by decide +kernel) (bc z166 (bc z169 (bc z170 (bc z171 ball_nil)))) (by decide +kernel)
lemma z173 : V 3367267405824 1099520282624 us3071 6 := trC 0xa08a499074024433015855c6484 z172 (by decide +kernel)
lemma z174 : V 1954210234368 1112396546048 us3071 6 := trC 0xa089c99874023c3381885846804 z172 (by decide +kernel)
lemma z175 : V 3435974041650 1099511636002 us3071 6 := trC 0xa08a49947402443341404 z172 (by decide +kernel)
lemma z176 : V 390 132 qa29 3 := trC 0x1c22011c4 z26 (by decide +kernel)
lemma z177 : V 432 160 qa29 3 := trC 0x1c2201104143 z26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z178 : V 511 236 qa29 6 := prove_submatASV (Q:=236) (M:=511) (A:=qa29) (K:=6) (target:=236) (ngoal:=275) (m60:=qn0) (guard:=2080) (binit:=2210) (lanes:=[(390,4),(432,4)]) (by decide +kernel) (bc z176 (bc z177 ball_nil)) (by decide +kernel)
lemma z179 : V 3367267205169 1168239755296 us3071 6 := trC 0xa08a499071021435855c6484 z178 (by decide +kernel)
lemma z180 : V 1954210121472 1662152343808 us3071 6 := trC 0xa089899c7282983241885806844 z178 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z181 : V 4095 922 qa53 7 := prove_submatASV (Q:=922) (M:=4095) (A:=qa53) (K:=7) (target:=922) (ngoal:=3173) (m60:=qn10) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z182 : V 3504706682931 206167080994 us3071 7 := trC 0xa0ba4c90994a1031445875c84854c6 z181 (by decide +kernel)
lemma z183 : V 3504693522483 2267742744610 us3071 7 := trC 0xa0b94c909a4a103044142407348305446 z181 (by decide +kernel)
lemma z184 : V 3699054477312 2479278522368 us3071 7 := trC 0xa0b90c989a4a5834845015c28877888058c6 z181 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z185 : V 4095 659 qa33 7 := prove_submatASV (Q:=659) (M:=4095) (A:=qa33) (K:=7) (target:=659) (ngoal:=3436) (m60:=qn1) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z186 : V 3768834023424 2340757200896 us3071 7 := trC 0xa07986a4894588b80a8cc7c9403382444341 z185 (by decide +kernel)
lemma z187 : V 3642146160693 343606034464 us3071 7 := trC 0xa07a4698890590ba4a08c0095835c2504481 z185 (by decide +kernel)
lemma z188 : V 3710865899574 412325249058 us3071 7 := trC 0xa07a4698894558b5ca50c4c9943a42944a41 z185 (by decide +kernel)
lemma z189 : V 3917025116217 618483941408 us3071 7 := trC 0xa07a469c890590ba4a0cc0095835c2544481 z185 (by decide +kernel)
lemma z190 : V 3917010411072 2748779075648 us3071 7 := trC 0xa079069c8a4540b30a3cc449403a023043c1 z185 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z191 : V 4095 536 qa33 6 := prove_submatASV (Q:=536) (M:=4095) (A:=qa33) (K:=6) (target:=536) (ngoal:=3559) (m60:=134217727) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z192 : V 65520 8576 qa9 6 := trC 0x2872462c82052832422c420138b34a3cc309 z191 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z193 : V 4095 539 qa33 6 := prove_submatASV (Q:=539) (M:=4095) (A:=qa33) (K:=6) (target:=539) (ngoal:=3556) (m60:=qn1) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z194 : V 65295 8459 qa9 6 := trC 0x2872c824620538b3cc34a309 z193 (by decide +kernel)
lemma z195 : V 4095 395 qa9 6 := trC 0x2872482c6205044 z193 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z196 : V 65535 8587 qa9 8 := prove_submatASV (Q:=8587) (M:=65535) (A:=qa9) (K:=8) (target:=8587) (ngoal:=56948) (m60:=qn21) (guard:=133152) (binit:=137313) (lanes:=[(65520,7),(65295,7),(4095,7)]) (by decide +kernel) (bc z192 (bc z194 (bc z195 ball_nil))) (by decide +kernel)
lemma z197 : V 3768847961472 141742311808 us3071 8 := trC 0xa0b98aa4c9495875065c84c588f80e8d07cda03942a445c1 z196 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z198 : V 15 9 [3,5,10] 3 := prove_submatASV (Q:=9) (M:=15) (A:=[3,5,10]) (K:=3) (target:=9) (ngoal:=6) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z199 : V 1560 1032 qa39 3 := trC 0x243284281102 z198 (by decide +kernel)
lemma z200 : V 3078 1028 qa39 3 := trC 0x2c32842c1 z198 (by decide +kernel)
lemma z201 : V 3456 1280 qa39 3 := trC 0x2c32842011c2 z198 (by decide +kernel)
lemma z202 : V 195 129 qa49 3 := trC 0x1831c4 z198 (by decide +kernel)
lemma z203 : V 216 136 qa49 3 := trC 0x1831c41c1102 z198 (by decide +kernel)
lemma z204 : V 390 132 qa49 3 := trC 0x2031c4201 z198 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z205 : V 511 141 qa49 6 := prove_submatASV (Q:=141) (M:=511) (A:=qa49) (K:=6) (target:=141) (ngoal:=370) (m60:=qn0) (guard:=133152) (binit:=141474) (lanes:=[(195,4),(216,4),(390,4)]) (by decide +kernel) (bc z202 (bc z203 (bc z204 ball_nil))) (by decide +kernel)
lemma z206 : V 3647 1037 qa39 6 := trC 0x2c9247288 z205 (by decide +kernel)
lemma z207 : V 4039 1285 qa39 6 := trC 0x2492c72882c6244285003 z205 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z208 : V 4095 1293 qa39 8 := prove_submatASV (Q:=1293) (M:=4095) (A:=qa39) (K:=8) (target:=1293) (ngoal:=2802) (m60:=qn1) (guard:=545392672) (binit:=562448676) (lanes:=[(1560,4),(3078,4),(3456,4),(3647,7),(4039,7)]) (by decide +kernel) (bc z199 (bc z200 (bc z201 (bc z206 (bc z207 ball_nil))))) (by decide +kernel)
lemma z209 : V 2886229207680 549764212864 us3071 8 := trC 0x9cb5483c524294a4c7344541a4c5c9446a43 z208 (by decide +kernel)
lemma z210 : V 48048 10288 qa9 6 := trC 0x2472c83063443c53c33012c2 z205 (by decide +kernel)
lemma z211 : V 65295 10251 qa9 6 := trC 0x2872082462c538b30c34a3c9004 z193 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z212 : V 65535 10299 qa9 8 := prove_submatASV (Q:=10299) (M:=65535) (A:=qa9) (K:=8) (target:=10299) (ngoal:=55236) (m60:=qn6) (guard:=2080) (binit:=2145) (lanes:=[(48048,7),(65295,7)]) (by decide +kernel) (bc z210 (bc z211 ball_nil)) (by decide +kernel)
lemma z213 : V 3768834026880 2203318249856 us3071 8 := trC 0xa0b94998aa4c88f7cd80e8d0407805886448a03441942a44 z212 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z214 : V 511 88 qa13 3 := prove_submatASV (Q:=88) (M:=511) (A:=qa13) (K:=3) (target:=88) (ngoal:=423) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z215 : V 3549 336 qa2 3 := trC 0xc32c91c60c22881852c72c4 z214 (by decide +kernel)
lemma z216 : V 3822 98 qa2 3 := trC 0x2c30c91c62822c81852412872c4 z214 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z217 : V 511 90 qa13 4 := prove_submatASV (Q:=90) (M:=511) (A:=qa13) (K:=4) (target:=90) (ngoal:=421) (m60:=qn0) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z218 : V 3003 306 qa2 4 := trC 0xc32c91c62c7104248245 z217 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z219 : V 4095 370 qa2 6 := prove_submatASV (Q:=370) (M:=4095) (A:=qa2) (K:=6) (target:=370) (ngoal:=3725) (m60:=qn1) (guard:=133152) (binit:=137378) (lanes:=[(3549,4),(3822,4),(3003,5)]) (by decide +kernel) (bc z215 (bc z216 (bc z218 ball_nil))) (by decide +kernel)
lemma z220 : V 4095 370 qa34 6 := trC 0x0 z219 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z221 : V 65535 370 qa34 6 := prove_submatASV (Q:=370) (M:=65535) (A:=qa34) (K:=6) (target:=370) (ngoal:=65165) (m60:=qn19) (guard:=32) (binit:=31) (lanes:=[(4095,7)]) (by decide +kernel) (bc z220 ball_nil) (by decide +kernel)
lemma z222 : V 391999511 290818 qa15 6 := trC 0x71010458c40868f50b68760d48960564e4ca646 z221 (by decide +kernel)
lemma z223 : V 511 44 qa54 3 := trC 0x1c31891860080050c7 z214 (by decide +kernel)
lemma z224 : V 4088 1576 qa54 4 := trC 0x1c31861012822c8245 z217 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z225 : V 4095 1580 qa54 6 := prove_submatASV (Q:=1580) (M:=4095) (A:=qa54) (K:=6) (target:=1580) (ngoal:=2515) (m60:=qn1) (guard:=2080) (binit:=2146) (lanes:=[(511,4),(4088,5)]) (by decide +kernel) (bc z223 (bc z224 ball_nil)) (by decide +kernel)
lemma z226 : V 32319 12332 qa57 6 := trC 0x28834b24730a2c938c z225 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z227 : V 32767 12396 qa57 7 := prove_submatASV (Q:=12396) (M:=32767) (A:=qa57) (K:=7) (target:=12396) (ngoal:=20371) (m60:=qn25) (guard:=32) (binit:=32) (lanes:=[(32319,7)]) (by decide +kernel) (bc z226 ball_nil) (by decide +kernel)
lemma z228 : V 47983020844 12884920608 qa15 7 := trC 0x6cb3c80c224584e74c4491437468cf68a8c774144480d z227 (by decide +kernel)
lemma z229 : V 47994555136 12893309184 qa15 7 := trC 0x6cb3c854224584e74c4495c37468cf68a8c750144480d z227 (by decide +kernel)
lemma z230 : V 48059 4154 qa9 6 := trC 0x2c83c22c50cb2473411443ca3032c634c z225 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z231 : V 65535 4154 qa9 6 := prove_submatASV (Q:=4154) (M:=65535) (A:=qa9) (K:=6) (target:=4154) (ngoal:=61381) (m60:=qn19) (guard:=32) (binit:=31) (lanes:=[(48059,7)]) (by decide +kernel) (bc z230 ball_nil) (by decide +kernel)
lemma z232 : V 55616679987 1073754146 qa15 6 := trC 0x70b74c64a60988f8d07ce78d4074487c67857837c4 z231 (by decide +kernel)
lemma z233 : V 55629840435 1082392610 qa15 6 := trC 0x70b64c74a60988f7d08ce78d5874c85c64854830445c2 z231 (by decide +kernel)
lemma z234 : V 55630049280 1082404864 qa15 6 := trC 0x71074464c60888f8c37cb78740d44134940558e5c24ca486 z221 (by decide +kernel)
lemma z235 : V 1048560 67888 qa21 6 := trC 0x39038434c30848f4c344b40740d40114944e442 z221 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z236 : V 511 11 qa22 3 := prove_submatASV (Q:=11) (M:=511) (A:=qa22) (K:=3) (target:=11) (ngoal:=500) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z237 : V 4039 67 [7,56,448,585,1170] 3 := trC 0x2c92882472c6285244 z236 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z238 : V 4095 91 [7,56,448,585,1170] 4 := prove_submatASV (Q:=91) (M:=4095) (A:=[7,56,448,585,1170]) (K:=4) (target:=91) (ngoal:=4004) (m60:=qn1) (guard:=32) (binit:=32) (lanes:=[(4039,4)]) (by decide +kernel) (bc z237 ball_nil) (by decide +kernel)
lemma z239 : V 30583 307 qa21 4 := trC 0x38c28918634b24818530a347344 z238 (by decide +kernel)
lemma z240 : V 511 11 qa58 3 := trC 0x0 z236 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z241 : V 4095 523 qa58 4 := prove_submatASV (Q:=523) (M:=4095) (A:=qa58) (K:=4) (target:=523) (ngoal:=3572) (m60:=4294967295) (guard:=32) (binit:=32) (lanes:=[(511,4)]) (by decide +kernel) (bc z240 ball_nil) (by decide +kernel)
lemma z242 : V 489223 65795 qa21 4 := trC 0x38928648c34824544b30738440a z241 (by decide +kernel)
lemma z243 : V 56784 2320 qa21 3 := trC 0x3893c83073063c53c42832c2381 z236 (by decide +kernel)
lemma z244 : V 905229 65545 qa21 3 := trC 0x3893c83074864c5404402 z236 (by decide +kernel)
lemma z245 : V 60942 2058 qa21 3 := trC 0x3893483c72862452c42c1 z236 (by decide +kernel)
lemma z246 : V 30583 307 qa12 4 := trC 0x38c28918634b24818530a347344 z238 (by decide +kernel)
lemma z247 : V 56797 2329 qa12 4 := trC 0x38c1892863cb0c238530a387384 z238 (by decide +kernel)
lemma z248 : V 3647 13 [7,56,448,585,2340] 3 := trC 0x2892c8247106043 z236 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z249 : V 4095 269 [7,56,448,585,2340] 4 := prove_submatASV (Q:=269) (M:=4095) (A:=[7,56,448,585,2340]) (K:=4) (target:=269) (ngoal:=3826) (m60:=4294967295) (guard:=32) (binit:=32) (lanes:=[(3647,4)]) (by decide +kernel) (bc z248 ball_nil) (by decide +kernel)
lemma z250 : V 61166 2090 qa12 4 := trC 0x38b38818508234a3471440813cc3c9386383 z249 (by decide +kernel)
lemma z251 : V 61695 59 qa12 4 := trC 0x38c3c930334618b10234530a0c7344 z238 (by decide +kernel)
lemma z252 : V 65295 2315 qa12 4 := trC 0x38c3493033c624834238530a347 z238 (by decide +kernel)
lemma z253 : V 65520 2352 qa12 4 := trC 0x38b3c834530218a3c714434138c3893c6383 z249 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z254 : V 65535 2363 qa12 6 := prove_submatASV (Q:=2363) (M:=65535) (A:=qa12) (K:=6) (target:=2363) (ngoal:=63172) (m60:=qn6) (guard:=qn4) (binit:=35995916385) (lanes:=[(30583,5),(56797,5),(61166,5),(61695,5),(65295,5),(65520,5)]) (by decide +kernel) (bc z246 (bc z247 (bc z250 (bc z251 (bc z252 (bc z253 ball_nil)))))) (by decide +kernel)
lemma z255 : V 65535 2363 qa21 6 := trC 0x0 z254 (by decide +kernel)
lemma z256 : V 30576 4144 qa9 3 := trC 0x289248287386345304283382341 z236 (by decide +kernel)
lemma z257 : V 3549 25 qa9 3 := trC 0x2892c82872862c52c42c2 z236 (by decide +kernel)
lemma z258 : V 56589 4105 qa9 3 := trC 0x2892c82873863c5304302 z236 (by decide +kernel)
lemma z259 : V 3822 42 qa9 3 := trC 0x2892c82472462c5244242241 z236 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z260 : V 65535 4155 qa9 6 := prove_submatASV (Q:=4155) (M:=65535) (A:=qa9) (K:=6) (target:=4155) (ngoal:=61380) (m60:=qn21) (guard:=8521760) (binit:=9054370) (lanes:=[(30576,4),(3549,4),(56589,4),(3822,4)]) (by decide +kernel) (bc z256 (bc z257 (bc z258 (bc z259 ball_nil)))) (by decide +kernel)
lemma z261 : V 1044735 65595 qa21 6 := trC 0x38b3cc34a30948f4d044e40d z260 (by decide +kernel)
lemma z262 : V 1048335 67851 qa21 6 := trC 0x38b34c3ca30948f4504ce40d4874484c6405044 z260 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z263 : V qn0 67899 qa21 8 := prove_submatASV (Q:=67899) (M:=qn0) (A:=qa21) (K:=8) (target:=67899) (ngoal:=980676) (m60:=qn24) (guard:=9150170671482912) (binit:=9436116777318625) (lanes:=[(1048560,7),(30583,5),(489223,5),(56784,4),(905229,4),(60942,4),(65535,7),(1044735,7),(1048335,7)]) (by decide +kernel) (bc z235 (bc z239 (bc z242 (bc z243 (bc z244 (bc z245 (bc z255 (bc z261 (bc z262 ball_nil))))))))) (by decide +kernel)
lemma z264 : V 55630052544 1082407104 qa15 8 := trC 0x70f89358b40758364e7d24ca6461c27508d45cc7c85c460d791889605781 z263 (by decide +kernel)
lemma z265 : V 1048335 37640 qa35 6 := trC 0x48b44c40a4c908f05000e0cd0870080c60454834044c2441 z231 (by decide +kernel)
lemma z266 : V 489328 4912 qa35 4 := trC 0x48c38918328644b34844224540a307401384 z238 (by decide +kernel)
lemma z267 : V 855504 400 qa35 3 := trC 0x4894c84072862c54844034c22c1 z236 (by decide +kernel)
lemma z268 : V 921312 672 qa35 3 := trC 0x4894c84472862c52444434c2281 z236 (by decide +kernel)
lemma z269 : V 1044735 37048 qa35 6 := trC 0x48b44c40a4c908f05000e0cd0870080c6045 z260 (by decide +kernel)
lemma z270 : V 1048560 37808 qa35 6 := trC 0x48f4d044e40d2872c824620548b4cc44a4094834c4442401 z254 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z271 : V qn0 37816 qa35 8 := prove_submatASV (Q:=37816) (M:=qn0) (A:=qa35) (K:=8) (target:=37816) (ngoal:=1010759) (m60:=qn24) (guard:=qn4) (binit:=35996715233) (lanes:=[(1048335,7),(489328,5),(855504,4),(921312,4),(1044735,7),(1048560,7)]) (by decide +kernel) (bc z265 (bc z266 (bc z267 (bc z268 (bc z269 (bc z270 ball_nil)))))) (by decide +kernel)
lemma z272 : V 903306613 8673632 qa15 8 := trC 0x71310358f40b40769210250e58a20661170d7096057547045d068c688 z271 (by decide +kernel)
lemma z273 : V 920350134 8415650 qa15 8 := trC 0x71358310f40b40769250258e10a2066514c150d5891c57545c459068c688 z271 (by decide +kernel)
lemma z274 : V 55616683251 1073756386 qa15 8 := trC 0x71388340f10b1077528c274e14a2c66517c174d8c91c56147847507cc z271 (by decide +kernel)
lemma z275 : V 777975 1250 qa23 6 := trC 0x4d010438c24844f30b2474cd4c914540e44a446 z221 (by decide +kernel)
lemma z276 : V 29197179 9437282 qa23 6 := trC 0x4cb48c3ca40910f0d000e04d0c74080c56035c4502541 z231 (by decide +kernel)
lemma z277 : V 29224800 9438304 qa23 6 := trC 0x4d048440c4c834340b40724d20140914560e5c254a506 z221 (by decide +kernel)
lemma z278 : V 32441310 12583106 qa23 6 := trC 0x4cb48c44a40910f0d008e04d4474084064456035c4582541 z231 (by decide +kernel)
lemma z279 : V 710304 1184 qa23 3 := trC 0x4c94483c7386305284243442381 z236 (by decide +kernel)
lemma z280 : V 22729728 5243904 qa23 3 := trC 0x4c94483c7386305284603582501 z236 (by decide +kernel)
lemma z281 : V 23790272 4194496 qa23 3 := trC 0x4c9408447606545584243442401 z236 (by decide +kernel)
lemma z282 : V 27034400 9437216 qa23 3 := trC 0x4c94883c72464c52446035c2501 z236 (by decide +kernel)
lemma z283 : V 31389600 13632672 qa23 6 := trC 0x4cb48c44a3c935030e4cd4474c84c64c56035c4582501 z260 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z284 : V 33554431 13632738 qa23 9 := prove_submatASV (Q:=13632738) (M:=33554431) (A:=qa23) (K:=9) (target:=13632738) (ngoal:=19921693) (m60:=87112285931760246646623899502532662132735) (guard:=9150170671482912) (binit:=9735459907971234) (lanes:=[(777975,7),(29197179,7),(29224800,7),(32441310,7),(710304,4),(22729728,4),(23790272,4),(27034400,4),(31389600,7)]) (by decide +kernel) (bc z275 (bc z276 (bc z277 (bc z278 (bc z279 (bc z280 (bc z281 (bc z282 (bc z283 ball_nil))))))))) (by decide +kernel)
lemma z285 : V 33814218719 13958906306 qa15 9 := trC 0x71458f28a8996d354e28985869250d28881765170c2877d68906cb6c6795 z284 (by decide +kernel)
lemma z286 : V 33814343711 13958934530 qa15 9 := trC 0x71458f40a8996d354e3c985869250d58881765170c5477d68906cb506795 z284 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z287 : V qn10 qn17 qa15 12 := prove_submatASV (Q:=qn17) (M:=qn10) (A:=qa15) (K:=12) (target:=qn17) (ngoal:=54752151069) (m60:=521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728255) (guard:=2398662340505216616480) (binit:=2548597037130317187365) (lanes:=[(391999511,7),(47983020844,8),(47994555136,8),(55616679987,7),(55629840435,7),(55630049280,7),(55630052544,9),(903306613,9),(920350134,9),(55616683251,9),(33814218719,10),(33814343711,10)]) (by decide +kernel) (bc z222 (bc z228 (bc z229 (bc z232 (bc z233 (bc z234 (bc z264 (bc z272 (bc z273 (bc z274 (bc z285 (bc z286 ball_nil)))))))))))) (by decide +kernel)
lemma z288 : V 4396989546495 qn17 us3071 12 := trC 0xa1d9dc99b95a919a5e z287 (by decide +kernel)
lemma z289 : V 1014750 6866 qa14 6 := trC 0x48f4504ce40d0c70881060454cb40c48a409403404482401 z254 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z290 : V 4095 314 qa53 6 := prove_submatASV (Q:=314) (M:=4095) (A:=qa53) (K:=6) (target:=314) (ngoal:=3781) (m60:=qn1) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z291 : V 912411 35858 qa14 6 := trC 0x48b4cc40a3c93473884c64850c3484 z290 (by decide +kernel)
lemma z292 : V 492015 32994 qa14 6 := trC 0x4874484063c50cb08c04a009003444482401 z193 (by decide +kernel)
lemma z293 : V 951229 33456 qa14 6 := trC 0x4874484c63c50cb08c3ca0090034443c24c1 z193 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z294 : V qn0 40690 qa14 9 := prove_submatASV (Q:=40690) (M:=qn0) (A:=qa14) (K:=9) (target:=40690) (ngoal:=1007885) (m60:=qn27) (guard:=8521760) (binit:=9054370) (lanes:=[(1014750,7),(912411,7),(492015,7),(951229,7)]) (by decide +kernel) (bc z289 (bc z291 (bc z292 (bc z293 ball_nil)))) (by decide +kernel)
lemma z295 : V 3779571449335 68719507938 us3071 9 := trC 0xa13992a5495191010414594e38d98f94c98b98998894a987986 z294 (by decide +kernel)
lemma z296 : V 1360 1040 qa40 3 := trC 0x203284101182 z198 (by decide +kernel)
lemma z297 : V 1542 1026 qa40 3 := trC 0x243284041242 z198 (by decide +kernel)
lemma z298 : V 3084 1032 qa40 3 := trC 0x2c32842812c2 z198 (by decide +kernel)
lemma z299 : V 3549 1176 qa40 6 := trC 0x2c72880060852812c2 z205 (by decide +kernel)
lemma z300 : V 3822 1162 qa40 6 := trC 0x2492c72882842c5043281 z205 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z301 : V 4095 1178 qa40 8 := prove_submatASV (Q:=1178) (M:=4095) (A:=qa40) (K:=8) (target:=1178) (ngoal:=2917) (m60:=qn1) (guard:=545392672) (binit:=562448676) (lanes:=[(1360,4),(1542,4),(3084,4),(3549,7),(3822,7)]) (by decide +kernel) (bc z296 (bc z297 (bc z298 (bc z299 (bc z300 ball_nil))))) (by decide +kernel)
lemma z302 : V 2680069816359 274886557730 us3071 8 := trC 0x90994aa4c98b1444854c65c8507 z301 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3071 : root 3071 := extension 3071 6 us3071 (fun w:Nat=>if w=1090785345 then 69810262081 else if w=2181570690 then qn16 else if w=4363141380 then 279241048324 else if w=8726282760 then 558482096648 else if w=qn4 then qn8 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(3629260999936,3577716148480,7),(3768848179200,2615643496448,8),(3367254563953,3367254366304,7),(3367267405824,1099520282624,6),(1954210234368,1112396546048,6),(3435974041650,1099511636002,6),(3367267205169,1168239755296,6),(1954210121472,1662152343808,6),(3504706682931,206167080994,7),(3504693522483,2267742744610,7),(3699054477312,2479278522368,7),(3768834023424,2340757200896,7),(3642146160693,343606034464,7),(3710865899574,412325249058,7),(3917025116217,618483941408,7),(3917010411072,2748779075648,7),(3768847961472,141742311808,8),(2886229207680,549764212864,8),(3768834026880,2203318249856,8),(4396989546495, qn17,12),(3779571449335,68719507938,9),(2680069816359,274886557730,8)]) (by decide +kernel) (bc z161 (bc z162 (bc z163 (bc z173 (bc z174 (bc z175 (bc z179 (bc z180 (bc z182 (bc z183 (bc z184 (bc z186 (bc z187 (bc z188 (bc z189 (bc z190 (bc z197 (bc z209 (bc z213 (bc z288 (bc z295 (bc z302 ball_nil)))))))))))))))))))))))
abbrev us3583:List Nat:=[63,4032,258048,16515072,1056964608, qn15,69810262081, qn16,279241048324, qn22, qn8]
lemma z303 : V 45108341376 8598333568 us3583 8 := trC 0x5493ca3cc84b4c13421c47c35c54463c88c7 z301 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3583 : root 3583 := extension 3583 6 us3583 (fun w:Nat=>if w=1090785345 then 69810262081 else if w=2181570690 then qn16 else if w=4363141380 then 279241048324 else if w=17452565520 then qn22 else if w=qn4 then qn8 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(45108341376,8598333568,8)]) (by decide +kernel) (bc z303 ball_nil))
abbrev us3839:List Nat:=[63,4032,258048,16515072,1056964608, qn15,69810262081, qn16,558482096648, qn22, qn8]
lemma z304 : V 2652142460966 4294991906 us3839 7 := trC 0x987086808385a4b08a8cc4499437c4341 z185 (by decide +kernel)
lemma z305 : V 2652142305318 141733920802 us3839 6 := trC 0x986089803a459888c29448c77c1 z53 (by decide +kernel)
lemma z306 : V 2542630338597 274886557728 us3839 6 := trC 0x988909a470820031415054865c4 z172 (by decide +kernel)
lemma z307 : V 2542630338597 343606034464 us3839 6 := trC 0x988a499070821435055c6484 z178 (by decide +kernel)
lemma z308 : V 3070901796864 2211908173824 us3839 6 := trC 0x983382801a494488c79c63c5844 z17 (by decide +kernel)
lemma z309 : V 3070901616684 2486786064416 us3839 6 := trC 0x9839c1a429869858098478c8 z84 (by decide +kernel)
lemma z310 : V 3023668690944 2748787474432 us3839 6 := trC 0x9839c2a413893c84475065455c4 z17 (by decide +kernel)
lemma z311 : V 3023657159468 3023656995104 us3839 7 := trC 0x9843812029c89873c5246a4c24b449a4a z157 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3839 : root 3839 := extension 3839 6 us3839 (fun w:Nat=>if w=1090785345 then 69810262081 else if w=2181570690 then qn16 else if w=8726282760 then 558482096648 else if w=17452565520 then qn22 else if w=qn4 then qn8 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2652142460966,4294991906,7),(2652142305318,141733920802,6),(2542630338597,274886557728,6),(2542630338597,343606034464,6),(3070901796864,2211908173824,6),(3070901616684,2486786064416,6),(3023668690944,2748787474432,6),(3023657159468,3023656995104,7)]) (by decide +kernel) (bc z304 (bc z305 (bc z306 (bc z307 (bc z308 (bc z309 (bc z310 (bc z311 ball_nil)))))))))
abbrev us4031:List Nat:=[63,4032,258048,16515072,1056964608, qn15, qn16,279241048324,558482096648, qn22, qn8]
lemma z312 : V 2442762792995 1073754146 us4031 7 := trC 0x907006788305a4b00a8cc4499437c4341 z185 (by decide +kernel)
lemma z313 : V 2405190860835 68728127522 us4031 6 := trC 0x9080094879429434c1a455c4 z178 (by decide +kernel)
lemma z314 : V qn18 138512695330 us4031 6 := trC 0x906009783a459088c29448c77c1 z53 (by decide +kernel)
lemma z315 : V qn18 207232172066 us4031 6 := trC 0x906009783a459088c29448c77c1 z30 (by decide +kernel)
lemma z316 : V 2861522128896 2208686936064 us4031 6 := trC 0x903302781a494488c79c63c5844 z17 (by decide +kernel)
lemma z317 : V 2542620790821 2267742752800 us4031 6 := trC 0x903981a42986904985309387448 z84 (by decide +kernel)
lemma z318 : V 2861521961001 2277406408736 us4031 6 := trC 0x9039c1a429c69c57898478c8 z84 (by decide +kernel)
lemma z319 : V qn18 2200096997410 us4031 6 := trC 0x9060097839450487c2a449078c1 z53 (by decide +kernel)
lemma z320 : V 488554364928 142807924736 us4031 6 := trC 0x9034827819494c87c7986505804 z17 (by decide +kernel)
lemma z321 : V qn18 2268816474146 us4031 6 := trC 0x9060097839450487c2a449078c1 z30 (by decide +kernel)
lemma z322 : V 767728287755 765578182658 us4031 7 := trC 0x90600c4897839c49ca54784194504b4c87c2 z35 (by decide +kernel)
lemma z323 : V 60 36 qa20 3 := trC 0x102141084 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z324 : V 63 39 qa20 4 := prove_submatASV (Q:=39) (M:=63) (A:=qa20) (K:=4) (target:=39) (ngoal:=24) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(60,4)]) (by decide +kernel) (bc z323 ball_nil) (by decide +kernel)
lemma z325 : V 219 139 qa45 4 := trC 0x1850c31c6184 z324 (by decide +kernel)
lemma z326 : V 51 33 qa20 3 := trC 0x102141144103 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z327 : V 63 37 qa20 4 := prove_submatASV (Q:=37) (M:=63) (A:=qa20) (K:=4) (target:=37) (ngoal:=26) (m60:=511) (guard:=32) (binit:=32) (lanes:=[(51,4)]) (by decide +kernel) (bc z326 ball_nil) (by decide +kernel)
lemma z328 : V 365 265 qa45 4 := trC 0x1850c32060c2204 z327 (by decide +kernel)
lemma z329 : V 455 387 qa45 4 := trC 0x1852031c11c6204 z324 (by decide +kernel)
lemma z330 : V 504 392 qa45 4 := trC 0x1851c12030c6182 z327 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z331 : V 511 395 qa45 6 := prove_submatASV (Q:=395) (M:=511) (A:=qa45) (K:=6) (target:=395) (ngoal:=116) (m60:=qn0) (guard:=8521760) (binit:=8788065) (lanes:=[(219,5),(365,5),(455,5),(504,5)]) (by decide +kernel) (bc z325 (bc z328 (bc z329 (bc z330 ball_nil)))) (by decide +kernel)
lemma z332 : V 755917128384 687195029696 us4031 6 := trC 0x9079c99484845464c5901243942 z331 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4031 : root 4031 := extension 4031 6 us4031 (fun w:Nat=>if w=2181570690 then qn16 else if w=4363141380 then 279241048324 else if w=8726282760 then 558482096648 else if w=17452565520 then qn22 else if w=qn4 then qn8 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2442762792995,1073754146,7),(2405190860835,68728127522,6),(qn18,138512695330,6),(qn18,207232172066,6),(2861522128896,2208686936064,6),(2542620790821,2267742752800,6),(2861521961001,2277406408736,6),(qn18,2200096997410,6),(488554364928,142807924736,6),(qn18,2268816474146,6),(767728287755,765578182658,7),(755917128384,687195029696,6)]) (by decide +kernel) (bc z312 (bc z313 (bc z314 (bc z315 (bc z316 (bc z317 (bc z318 (bc z319 (bc z320 (bc z321 (bc z322 (bc z332 ball_nil)))))))))))))
abbrev us4087:List Nat:=[qn13,137438957504,274878164992,1056964608, qn14,1090785345,2181570690,4363141380,8726282760,17452565520, qn4]
lemma z333 : V 893362516003 8663074 us4087 7 := trC 0x9cb4cc4895ca903044142987348305446 z181 (by decide +kernel)
lemma z334 : V 893354528773 68719759360 us4087 6 := trC 0x9c6989903505388902484307 z53 (by decide +kernel)
lemma z335 : V 1962809638912 279181279232 us4087 6 := trC 0x9c65095c3a058088c2984387441 z53 (by decide +kernel)
lemma z336 : V qn9 554050781568 us4087 6 := trC 0x9c84c9507a027c38019459c64c4 z172 (by decide +kernel)
lemma z337 : V 1799594443520 700079669504 us4087 6 := trC 0x9c8a09947542843241505806a04 z178 (by decide +kernel)
lemma z338 : V 1960661622784 1374397931520 us4087 6 := trC 0x9c3a029815c98c84474c67c5344 z17 (by decide +kernel)
lemma z339 : V qn23 1653562433536 us4087 6 := trC 0x9c8989a074c23437c1505386804 z178 (by decide +kernel)
lemma z340 : V qn9 qn20 us4087 6 := trC 0x9c8949a074c29c37c1505946804 z178 (by decide +kernel)
lemma z341 : V 893362516003 893361860642 us4087 7 := trC 0x9c64c94835cc9040479ca98534830244b z77 (by decide +kernel)
lemma z342 : V 325 257 qa22 3 := trC 0x202181084183 z26 (by decide +kernel)
lemma z343 : V 438 418 qa22 4 := trC 0x2040860821c31c51c1 z28 (by decide +kernel)
lemma z344 : V 504 424 qa22 4 := trC 0x2041861c2183205201 z28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z345 : V 511 427 qa22 6 := prove_submatASV (Q:=427) (M:=511) (A:=qa22) (K:=6) (target:=427) (ngoal:=84) (m60:=262143) (guard:=133152) (binit:=137314) (lanes:=[(325,4),(438,5),(504,5)]) (by decide +kernel) (bc z342 (bc z343 (bc z344 ball_nil))) (by decide +kernel)
lemma z346 : V 893362249762 824642117666 us4087 6 := trC 0x9c94c75c8986344445903041982 z345 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4087 : root 4087 := extension 4087 5 us4087 (fun w:Nat=>if w=63 then qn13 else if w=4032 then 137438957504 else if w=258048 then 274878164992 else if w=qn15 then qn14 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(893362516003,8663074,7),(893354528773,68719759360,6),(1962809638912,279181279232,6),(qn9,554050781568,6),(1799594443520,700079669504,6),(1960661622784,1374397931520,6),(qn23,1653562433536,6),(qn9, qn20,6),(893362516003,893361860642,7),(893362249762,824642117666,6)]) (by decide +kernel) (bc z333 (bc z334 (bc z335 (bc z336 (bc z337 (bc z338 (bc z339 (bc z340 (bc z341 (bc z346 ball_nil)))))))))))
abbrev us4091:List Nat:=[qn13,137438957504,549772328960,1056964608, qn14,1090785345,2181570690,4363141380,8726282760,17452565520, qn4]
lemma z347 : V 893363048485 8671264 us4091 7 := trC 0x98744638830590b44a08c0099c35c2504481 z185 (by decide +kernel)
lemma z348 : V 893354528773 68719759360 us4091 6 := trC 0x9833823019099883079c6505484 z17 (by decide +kernel)
lemma z349 : V 893361983521 274886561824 us4091 6 := trC 0x9884493079021439c55c6484 z178 (by decide +kernel)
lemma z350 : V 1452772724745 353261064192 us4091 6 := trC 0x986a099033c58480c2304787 z30 (by decide +kernel)
lemma z351 : V qn23 554050805760 us4091 6 := trC 0x9833423819c94c8507a067c5804 z17 (by decide +kernel)
lemma z352 : V 893362249762 824642117666 us4091 6 := trC 0x9894473489c65c44c59039c1 z345 (by decide +kernel)
lemma z353 : V qn23 1653562433536 us4091 6 := trC 0x9873493889c44c6505a017c3802 z331 (by decide +kernel)
lemma z354 : V 481036474465 343597389920 us4091 6 := trC 0x9894473089069040059432c1442 z345 (by decide +kernel)
lemma z355 : V 893361983521 343606038560 us4091 6 := trC 0x9894473089069040059c35c1482 z345 (by decide +kernel)
lemma z356 : V 45 12 [7,9,18,36] 3 := trC 0x143141142 z198 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z357 : V 63 30 [7,9,18,36] 4 := prove_submatASV (Q:=30) (M:=63) (A:=[7,9,18,36]) (K:=4) (target:=30) (ngoal:=33) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(45,4)]) (by decide +kernel) (bc z356 ball_nil) (by decide +kernel)
lemma z358 : V 187 58 qa36 4 := trC 0x1c61041c51c3 z357 (by decide +kernel)
lemma z359 : V 2992 2352 qa36 4 := trC 0x1c61c42c3241202 z357 (by decide +kernel)
lemma z360 : V 3536 2384 qa36 4 := trC 0x1c61842c3281202 z357 (by decide +kernel)
lemma z361 : V 238 106 qa36 4 := trC 0x1c61841c5183181 z357 (by decide +kernel)
lemma z362 : V 45 12 qa50 3 := trC 0x143141142 z198 (by decide +kernel)
lemma z363 : V 54 20 qa50 3 := trC 0x143104141 z198 (by decide +kernel)
lemma z364 : V 504 344 qa50 4 := trC 0x1042031c1182 z357 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z365 : V 511 348 qa50 6 := prove_submatASV (Q:=348) (M:=511) (A:=qa50) (K:=6) (target:=348) (ngoal:=163) (m60:=qn0) (guard:=133152) (binit:=137378) (lanes:=[(45,4),(54,4),(504,5)]) (by decide +kernel) (bc z362 (bc z363 (bc z364 ball_nil))) (by decide +kernel)
lemma z366 : V 3549 2392 qa36 6 := trC 0x1c61851841831822c92882c7 z365 (by decide +kernel)
lemma z367 : V 3822 2154 qa36 6 := trC 0x1c61851c42c32822411c92c8287 z365 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z368 : V 4095 2426 qa36 8 := prove_submatASV (Q:=2426) (M:=4095) (A:=qa36) (K:=8) (target:=2426) (ngoal:=1669) (m60:=qn1) (guard:=qn4) (binit:=35996448995) (lanes:=[(187,5),(2992,5),(3536,5),(238,5),(3549,7),(3822,7)]) (by decide +kernel) (bc z358 (bc z359 (bc z360 (bc z361 (bc z366 (bc z367 ball_nil)))))) (by decide +kernel)
lemma z369 : V 10383399 8679458 us4091 8 := trC 0x4483873053463445cc50b4894ca z368 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4091 : root 4091 := extension 4091 5 us4091 (fun w:Nat=>if w=63 then qn13 else if w=4032 then 137438957504 else if w=16515072 then 549772328960 else if w=qn15 then qn14 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(893363048485,8671264,7),(893354528773,68719759360,6),(893361983521,274886561824,6),(1452772724745,353261064192,6),(qn23,554050805760,6),(893362249762,824642117666,6),(qn23,1653562433536,6),(481036474465,343597389920,6),(893361983521,343606038560,6),(10383399,8679458,8)]) (by decide +kernel) (bc z347 (bc z348 (bc z349 (bc z350 (bc z351 (bc z352 (bc z353 (bc z354 (bc z355 (bc z369 ball_nil)))))))))))
abbrev us4095:List Nat:=[qn13,137438957504,274878164992,549772328960,1056964608, qn14,1090785345,2181570690,4363141380,8726282760,17452565520, qn4]
lemma z370 : V 893354528773 68719759360 us4095 6 := trC 0x9c9987908506384085483301302 z205 (by decide +kernel)
lemma z371 : V qn9 554050781568 us4095 6 := trC 0xa099479c87c69c44c5803a01502 z205 (by decide +kernel)
lemma z372 : V 1799594443520 700079669504 us4095 6 := trC 0xa069c5944843542241809508807 z365 (by decide +kernel)
lemma z373 : V 1479616372770 1099511636002 us4095 6 := trC 0x989907a084464448c53430417c2 z205 (by decide +kernel)
lemma z374 : V 1479616372770 1374389542946 us4095 6 := trC 0x906a059849038c24418c97c8347 z365 (by decide +kernel)
lemma z375 : V 1727652954121 78383415296 us4095 6 := trC 0x9c9a07908546844845483781782 z205 (by decide +kernel)
lemma z376 : V 893354795014 618475315202 us4095 6 := trC 0x9869c59043835023813494c8507 z365 (by decide +kernel)
lemma z377 : V 755915555141 68719739200 us4095 6 := trC 0x9c99479085069c4085483941942 z205 (by decide +kernel)
lemma z378 : V qn9 qn20 us4095 6 := trC 0x9469c5a041c34c27c1508807 z365 (by decide +kernel)
lemma z379 : V 54 20 qa46 3 := trC 0x143144101 z198 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z380 : V 63 29 qa46 4 := prove_submatASV (Q:=29) (M:=63) (A:=qa46) (K:=4) (target:=29) (ngoal:=34) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(54,4)]) (by decide +kernel) (bc z379 ball_nil) (by decide +kernel)
lemma z381 : V 3536 1424 qa2 4 := trC 0x1c31821012c6285204 z380 (by decide +kernel)
lemma z382 : V 504 232 qa13 4 := trC 0x1431020c12061c5184 z380 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z383 : V 63 25 [3,12,48,21] 3 := prove_submatASV (Q:=25) (M:=63) (A:=[3,12,48,21]) (K:=3) (target:=25) (ngoal:=38) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z384 : V 438 162 qa13 3 := trC 0x822062040811c51c3 z383 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z385 : V 511 234 qa13 5 := prove_submatASV (Q:=234) (M:=511) (A:=qa13) (K:=5) (target:=234) (ngoal:=277) (m60:=qn0) (guard:=2080) (binit:=2144) (lanes:=[(504,5),(438,4)]) (by decide +kernel) (bc z382 (bc z384 ball_nil)) (by decide +kernel)
lemma z386 : V 3549 1428 qa2 5 := trC 0xc32c91c62c71041022882c5 z385 (by decide +kernel)
lemma z387 : V 238 166 qa2 4 := trC 0x1c31821410c61c5184 z380 (by decide +kernel)
lemma z388 : V 3822 1190 qa2 5 := trC 0x2c30c91c62410471c42822c8285 z385 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z389 : V 4095 1462 qa2 7 := prove_submatASV (Q:=1462) (M:=4095) (A:=qa2) (K:=7) (target:=1462) (ngoal:=2633) (m60:=qn1) (guard:=8521760) (binit:=8792162) (lanes:=[(3536,5),(3549,6),(238,5),(3822,6)]) (by decide +kernel) (bc z381 (bc z386 (bc z387 (bc z388 ball_nil)))) (by decide +kernel)
lemma z390 : V 893362516003 274886570018 us4095 7 := trC 0x9041439cc4894ca5cb988305346447 z389 (by decide +kernel)
lemma z391 : V 54 34 qa46 3 := trC 0x144041102 z198 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z392 : V 63 34 qa46 4 := prove_submatASV (Q:=34) (M:=63) (A:=qa46) (K:=4) (target:=34) (ngoal:=29) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(54,4)]) (by decide +kernel) (bc z391 ball_nil) (by decide +kernel)
lemma z393 : V 3536 2112 qa2 4 := trC 0x2c62042851c3281182 z392 (by decide +kernel)
lemma z394 : V 504 272 qa13 4 := trC 0x2061841c52031811c2 z392 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z395 : V 63 38 [3,12,48,21] 3 := prove_submatASV (Q:=38) (M:=63) (A:=[3,12,48,21]) (K:=3) (target:=38) (ngoal:=25) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z396 : V 438 276 qa13 3 := trC 0x1440822061031011c5 z395 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z397 : V 511 277 qa13 5 := prove_submatASV (Q:=277) (M:=511) (A:=qa13) (K:=5) (target:=277) (ngoal:=234) (m60:=qn0) (guard:=2080) (binit:=2144) (lanes:=[(504,5),(438,4)]) (by decide +kernel) (bc z394 (bc z396 ball_nil)) (by decide +kernel)
lemma z398 : V 3549 2121 qa2 5 := trC 0x1c62c90c31042c72c52882c2 z397 (by decide +kernel)
lemma z399 : V 238 72 qa2 4 := trC 0xc60440851c3041182 z392 (by decide +kernel)
lemma z400 : V 3822 2632 qa2 5 := trC 0x1c60c92c31c40472410452c8282 z397 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z401 : V 4095 2633 qa2 7 := prove_submatASV (Q:=2633) (M:=4095) (A:=qa2) (K:=7) (target:=2633) (ngoal:=1462) (m60:=qn1) (guard:=8521760) (binit:=8792162) (lanes:=[(3536,5),(3549,6),(238,5),(3822,6)]) (by decide +kernel) (bc z393 (bc z398 (bc z399 (bc z400 ball_nil)))) (by decide +kernel)
lemma z402 : V 1969253687296 1382987866112 us4095 7 := trC 0x9c85464c55c79843c2341443a0c84a7c98cb z401 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z403 : V 4095 2761 qa2 7 := prove_submatASV (Q:=2761) (M:=4095) (A:=qa2) (K:=7) (target:=2761) (ngoal:=1334) (m60:=qn10) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z404 : V 1969253687296 1932743680000 us4095 7 := trC 0x9843c24433419c85465c74c5a0c84a8cb7c9 z403 (by decide +kernel)
lemma z405 : V 918428 131464 qa10 4 := trC 0x1034c92461014471c41c24884c5 z217 (by decide +kernel)
lemma z406 : V 4095 370 qa4 6 := trC 0x0 z219 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z407 : V 65535 20850 qa4 7 := prove_submatASV (Q:=20850) (M:=65535) (A:=qa4) (K:=7) (target:=20850) (ngoal:=44685) (m60:=qn6) (guard:=32) (binit:=32) (lanes:=[(4095,7)]) (by decide +kernel) (bc z406 ball_nil) (by decide +kernel)
lemma z408 : V 777975 165090 qa10 7 := trC 0x38c1044d024830b44f24744a40e4463094cd445 z407 (by decide +kernel)
lemma z409 : V 1014750 139722 qa10 7 := trC 0x38c4c411024838b40304f30a44240e3064094814cd405 z407 (by decide +kernel)
lemma z410 : V 4039 131 qa47 3 := trC 0x2c32c6242188005281244 z214 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z411 : V 4095 155 qa47 4 := prove_submatASV (Q:=155) (M:=4095) (A:=qa47) (K:=4) (target:=155) (ngoal:=3940) (m60:=qn1) (guard:=32) (binit:=32) (lanes:=[(4039,4)]) (by decide +kernel) (bc z410 ball_nil) (by decide +kernel)
lemma z412 : V 61166 1126 qa4 4 := trC 0x3cc3c90c31c634a3470411c438b388382345 z411 (by decide +kernel)
lemma z413 : V 3003 306 qa4 4 := trC 0xc32c91c62c7104248245 z217 (by decide +kernel)
lemma z414 : V 53469 4180 qa4 4 := trC 0xc33c91c6307104102388305 z217 (by decide +kernel)
lemma z415 : V 65295 5382 qa4 6 := trC 0x3c834238530b2c724130420a30934334630c z225 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z416 : V 65535 5494 qa4 7 := prove_submatASV (Q:=5494) (M:=65535) (A:=qa4) (K:=7) (target:=5494) (ngoal:=60041) (m60:=qn7) (guard:=8521760) (binit:=8530082) (lanes:=[(61166,5),(3003,5),(53469,5),(65295,7)]) (by decide +kernel) (bc z412 (bc z413 (bc z414 (bc z415 ball_nil)))) (by decide +kernel)
lemma z417 : V 913275 42346 qa10 7 := trC 0x4d038c10424840e38a18648f40b1032074cd409405 z416 (by decide +kernel)
lemma z418 : V 980925 173480 qa10 7 := trC 0x11038c4c424808e30a44230600f1033074cd109481 z416 (by decide +kernel)
lemma z419 : V 979997 173064 qa10 6 := trC 0x1080820050cb38730134a4c94433c648c z225 (by decide +kernel)
lemma z420 : V 1014720 139712 qa10 6 := trC 0x3842c33013424cc40b44948a488485446 z219 (by decide +kernel)
lemma z421 : V 24311 1250 qa10 6 := trC 0x10438c30b30938a388387145386 z219 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z422 : V qn0 173546 qa10 9 := prove_submatASV (Q:=173546) (M:=qn0) (A:=qa10) (K:=9) (target:=173546) (ngoal:=875029) (m60:=qn27) (guard:=qn12) (binit:=151907113244772) (lanes:=[(918428,5),(777975,8),(1014750,8),(913275,8),(980925,8),(979997,7),(1014720,7),(24311,7)]) (by decide +kernel) (bc z405 (bc z408 (bc z409 (bc z417 (bc z418 (bc z419 (bc z420 (bc z421 ball_nil)))))))) (by decide +kernel)
lemma z423 : V 1897312029159 5377362402 us4095 9 := trC 0x9cf50d4cc48b5ce905144a148127d17908d394a208207206a09 z422 (by decide +kernel)
lemma z424 : V 390 132 qa13 3 := trC 0x2032041c1 z198 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z425 : V 511 141 qa13 5 := prove_submatASV (Q:=141) (M:=511) (A:=qa13) (K:=5) (target:=141) (ngoal:=370) (m60:=qn0) (guard:=32) (binit:=33) (lanes:=[(390,4)]) (by decide +kernel) (bc z424 ball_nil) (by decide +kernel)
lemma z426 : V 3549 1049 qa2 5 := trC 0x1c62c90c31852880c21842c7 z425 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z427 : V 4095 1595 qa2 6 := prove_submatASV (Q:=1595) (M:=4095) (A:=qa2) (K:=6) (target:=1595) (ngoal:=2500) (m60:=qn1) (guard:=32) (binit:=32) (lanes:=[(3549,6)]) (by decide +kernel) (bc z426 ball_nil) (by decide +kernel)
lemma z428 : V 777952 200288 qa10 6 := trC 0x3883072852c64cc44b3c940a4043834c1302 z427 (by decide +kernel)
lemma z429 : V 3549 1169 qa2 5 := trC 0xc62c91c31c52881820042c7281 z425 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z430 : V 4095 1713 qa2 6 := prove_submatASV (Q:=1713) (M:=4095) (A:=qa2) (K:=6) (target:=1713) (ngoal:=2382) (m60:=qn10) (guard:=32) (binit:=32) (lanes:=[(3549,6)]) (by decide +kernel) (bc z429 ball_nil) (by decide +kernel)
lemma z431 : V 61695 24753 qa4 6 := trC 0x3cc38b34a309 z430 (by decide +kernel)
lemma z432 : V 65520 25520 qa4 6 := trC 0x2c82872052463cc38b30934a3c4383301342 z427 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z433 : V 65535 25521 qa4 7 := prove_submatASV (Q:=25521) (M:=65535) (A:=qa4) (K:=7) (target:=25521) (ngoal:=40014) (m60:=qn7) (guard:=2080) (binit:=2080) (lanes:=[(61695,7),(65520,7)]) (by decide +kernel) (bc z431 (bc z432 ball_nil)) (by decide +kernel)
lemma z434 : V 777975 200289 qa10 7 := trC 0x10438c4d024830b44f24744a40e4463094cd445 z433 (by decide +kernel)
lemma z435 : V 48048 8592 qa4 5 := trC 0x2c63c91c32453482c23c4307241 z425 (by decide +kernel)
lemma z436 : V 57582 8388 qa4 5 := trC 0xc63c91c30453480c2344387381 z425 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z437 : V 65535 8661 qa4 7 := prove_submatASV (Q:=8661) (M:=65535) (A:=qa4) (K:=7) (target:=8661) (ngoal:=56874) (m60:=qn6) (guard:=2080) (binit:=2145) (lanes:=[(48048,6),(57582,6)]) (by decide +kernel) (bc z435 (bc z436 ball_nil)) (by decide +kernel)
lemma z438 : V 980925 132905 qa10 7 := trC 0x38c1044d024830a08244e30644b10348f2074494cd4c5 z437 (by decide +kernel)
lemma z439 : V 984030 197448 qa10 6 := trC 0x1041014cc44b40a489408407406485 z430 (by decide +kernel)
lemma z440 : V 28539 2153 qa59 6 := trC 0x3883422852cb2472011442c91432c634c z225 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z441 : V 32767 6249 qa59 7 := prove_submatASV (Q:=6249) (M:=32767) (A:=qa59) (K:=7) (target:=6249) (ngoal:=26518) (m60:=qn25) (guard:=32) (binit:=32) (lanes:=[(28539,7)]) (by decide +kernel) (bc z440 ball_nil) (by decide +kernel)
lemma z442 : V 1047583 199689 qa10 7 := trC 0x38a3083492c72864cf44d48e40c3cb z441 (by decide +kernel)
lemma z443 : V 4039 1217 qa47 4 := trC 0x2c32c92c6241247244282288285 z217 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z444 : V 4095 1273 qa47 5 := prove_submatASV (Q:=1273) (M:=4095) (A:=qa47) (K:=5) (target:=1273) (ngoal:=2822) (m60:=qn1) (guard:=32) (binit:=32) (lanes:=[(4039,5)]) (by decide +kernel) (bc z443 ball_nil) (by decide +kernel)
lemma z445 : V 48059 9137 qa4 5 := trC 0x3cc0c33c91c630a3c710434b308305 z444 (by decide +kernel)
lemma z446 : V 65295 8965 qa4 6 := trC 0x3c838230534b2c734120434638c z225 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z447 : V 65535 9205 qa4 7 := prove_submatASV (Q:=9205) (M:=65535) (A:=qa4) (K:=7) (target:=9205) (ngoal:=56330) (m60:=qn6) (guard:=2080) (binit:=2081) (lanes:=[(48059,6),(65295,7)]) (by decide +kernel) (bc z445 (bc z446 ball_nil)) (by decide +kernel)
lemma z448 : V 913275 69481 qa10 7 := trC 0x4d038c10424848f34b1032074cd34914540e48a406 z447 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z449 : V qn0 200553 qa10 9 := prove_submatASV (Q:=200553) (M:=qn0) (A:=qa10) (K:=9) (target:=200553) (ngoal:=848022) (m60:=qn27) (guard:=qn4) (binit:=35996178530) (lanes:=[(777952,7),(777975,8),(980925,8),(984030,7),(1047583,8),(913275,8)]) (by decide +kernel) (bc z428 (bc z434 (bc z438 (bc z439 (bc z442 (bc z448 ball_nil)))))) (by decide +kernel)
lemma z450 : V 1629940280238 150323882402 us4095 9 := trC 0x98f3cd44e98c44b9050c3144142141a148528d38117d094a948989987946 z449 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4095 : root 4095 := extension 4095 5 us4095 (fun w:Nat=>if w=63 then qn13 else if w=4032 then 137438957504 else if w=258048 then 274878164992 else if w=16515072 then 549772328960 else if w=qn15 then qn14 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(893354528773,68719759360,6),(qn9,554050781568,6),(1799594443520,700079669504,6),(1479616372770,1099511636002,6),(1479616372770,1374389542946,6),(1727652954121,78383415296,6),(893354795014,618475315202,6),(755915555141,68719739200,6),(qn9, qn20,6),(893362516003,274886570018,7),(1969253687296,1382987866112,7),(1969253687296,1932743680000,7),(1897312029159,5377362402,9),(1629940280238,150323882402,9)]) (by decide +kernel) (bc z370 (bc z371 (bc z372 (bc z373 (bc z374 (bc z375 (bc z376 (bc z377 (bc z378 (bc z390 (bc z402 (bc z404 (bc z423 (bc z450 ball_nil)))))))))))))))
lemma z451 : V 61695 12440 qa12 7 := trC 0x3873c634830508b0ca04c0093833423c4301 z185 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z452 : V 65535 15256 qa12 8 := prove_submatASV (Q:=15256) (M:=65535) (A:=qa12) (K:=8) (target:=15256) (ngoal:=50279) (m60:=qn7) (guard:=32) (binit:=32) (lanes:=[(61695,8)]) (by decide +kernel) (bc z451 ball_nil) (by decide +kernel)
lemma z453 : V 913275 118320 qa14 8 := trC 0x48f4d040e4cd0c310420724820620540b48c48a409 z452 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z454 : V 65535 14744 qa12 8 := prove_submatASV (Q:=14744) (M:=65535) (A:=qa12) (K:=8) (target:=14744) (ngoal:=50791) (m60:=qn6) (guard:=32) (binit:=32) (lanes:=[(61695,8)]) (by decide +kernel) (bc z451 ball_nil) (by decide +kernel)
lemma z455 : V 980925 181808 qa14 8 := trC 0x48f4d044e4cd0c310410220724824624544b48c4ca449 z454 (by decide +kernel)
lemma z456 : V 65295 14600 qa12 7 := trC 0x3873c634830508b0ca04c009 z185 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z457 : V 65535 14728 qa12 8 := prove_submatASV (Q:=14728) (M:=65535) (A:=qa12) (K:=8) (target:=14728) (ngoal:=50807) (m60:=qn21) (guard:=32) (binit:=32) (lanes:=[(65295,8)]) (by decide +kernel) (bc z456 ball_nil) (by decide +kernel)
lemma z458 : V 1014750 215568 qa14 8 := trC 0x48f4d044e40d0c310410210120724824620544b48c40a489 z457 (by decide +kernel)
lemma z459 : V 28539 3632 qa16 7 := trC 0x3473862c82850cb0ca04c0090030c2344381 z185 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z460 : V 32767 7728 qa16 8 := prove_submatASV (Q:=7728) (M:=32767) (A:=qa16) (K:=8) (target:=7728) (ngoal:=25039) (m60:=qn25) (guard:=32) (binit:=32) (lanes:=[(28539,8)]) (by decide +kernel) (bc z459 ball_nil) (by decide +kernel)
lemma z461 : V 1016831 229936 qa14 8 := trC 0x48e4cf40c44d3cb z460 (by decide +kernel)
lemma z462 : V 30653 5680 qa16 7 := trC 0x3473863082850cb0ca08c0090030c2304381 z185 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z463 : V 32767 7792 qa16 8 := prove_submatASV (Q:=7792) (M:=32767) (A:=qa16) (K:=8) (target:=7792) (ngoal:=24975) (m60:=72057594037927935) (guard:=32) (binit:=32) (lanes:=[(30653,8)]) (by decide +kernel) (bc z462 ball_nil) (by decide +kernel)
lemma z464 : V 1047583 248848 qa14 8 := trC 0x48e4cf44d3cb40c4894ca4483c6407 z463 (by decide +kernel)
lemma z465 : V 31710 6736 qa16 7 := trC 0x3473863082c50cb2ca08c049043304341 z185 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z466 : V 32767 7793 qa16 8 := prove_submatASV (Q:=7793) (M:=32767) (A:=qa16) (K:=8) (target:=7793) (ngoal:=24974) (m60:=72057594037927935) (guard:=32) (binit:=32) (lanes:=[(31710,8)]) (by decide +kernel) (bc z465 ball_nil) (by decide +kernel)
lemma z467 : V 1048544 249376 qa14 8 := trC 0x48e4cf44d40c3cb2042451c31821414894ca4484073c6 z466 (by decide +kernel)
lemma z468 : V 45243 12304 qa34 4 := trC 0x3c33413020c9307348346344 z99 (by decide +kernel)
lemma z469 : V 56589 20736 qa34 4 := trC 0x3c33813020c93c73882c6284285 z99 (by decide +kernel)
lemma z470 : V 61152 25088 qa34 4 := trC 0x3c33813421c91482c6284245 z99 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z471 : V 65535 29456 qa34 7 := prove_submatASV (Q:=29456) (M:=65535) (A:=qa34) (K:=7) (target:=29456) (ngoal:=36079) (m60:=qn21) (guard:=133152) (binit:=141474) (lanes:=[(45243,5),(56589,5),(61152,5)]) (by decide +kernel) (bc z468 (bc z469 (bc z470 ball_nil))) (by decide +kernel)
lemma z472 : V 507375 232480 qa14 7 := trC 0x49044f40e48d20820720620540c48b40a489 z471 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z473 : V qn0 249392 qa14 10 := prove_submatASV (Q:=249392) (M:=qn0) (A:=qa14) (K:=10) (target:=249392) (ngoal:=799183) (m60:=qn11) (guard:=qn8) (binit:=2372458125409) (lanes:=[(913275,9),(980925,9),(1014750,9),(1016831,9),(1047583,9),(1048544,9),(507375,8)]) (by decide +kernel) (bc z453 (bc z455 (bc z458 (bc z461 (bc z464 (bc z467 (bc z472 ball_nil))))))) (by decide +kernel)
lemma z474 : V 66537652285 14588051488 (inpA 3039) 10 := trC 0x8938d48528117901041451431425895ca54850788670e74f6cd68c60b z473 (by decide +kernel)
lemma sol3039 : root 3039 := killP (Ms:=66537652285) (Ks:=10) (by decide +kernel) z474
lemma z475 : V 37590138915 1082392610 (inpA 4030) 7 := trC 0x60450047897c88c74834c25c1 z4 (by decide +kernel)
lemma sol4030 : root 4030 := killP (Ms:=37590138915) (Ks:=7) (by decide +kernel) z475
lemma z476 : V 44023417449 9663678560 (inpA 2015) 7 := trC 0x8c68457848c97880072c3242 z4 (by decide +kernel)
lemma sol2015 : root 2015 := killP (Ms:=44023417449) (Ks:=7) (by decide +kernel) z476
lemma z477 : V 11995709451 9714008066 (inpA 3935) 7 := trC 0x7c68457840497880076436c2601 z4 (by decide +kernel)
lemma sol3935 : root 3935 := killP (Ms:=11995709451) (Ks:=7) (by decide +kernel) z477
lemma z478 : V 40802344998 4294991906 (inpA 3838) 7 := trC 0x860850448098c87c7383442341 z4 (by decide +kernel)
lemma sol3838 : root 3838 := killP (Ms:=40802344998) (Ks:=7) (by decide +kernel) z478
lemma z479 : V 9850917 8671264 (inpA 2043) 7 := trC 0x4463853044490880075c3502481 z4 (by decide +kernel)
lemma sol2043 : root 2043 := killP (Ms:=9850917) (Ks:=7) (by decide +kernel) z479
lemma z480 : V 45 12 qa3 3 := trC 0x82144143 z26 (by decide +kernel)
lemma z481 : V 325 68 qa3 3 := trC 0x82204183 z26 (by decide +kernel)
lemma z482 : V 390 132 qa3 3 := trC 0x820812041c3 z26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z483 : V 511 204 qa3 7 := prove_submatASV (Q:=204) (M:=511) (A:=qa3) (K:=7) (target:=204) (ngoal:=307) (m60:=qn0) (guard:=133152) (binit:=145635) (lanes:=[(45,4),(325,4),(390,4)]) (by decide +kernel) (bc z480 (bc z481 (bc z482 ball_nil))) (by decide +kernel)
lemma z484 : V 44023582761 9663680544 (inpA 2046) 7 := trC 0x1430c24463c53048c9848787 z483 (by decide +kernel)
lemma sol2046 : root 2046 := killP (Ms:=44023582761) (Ks:=7) (by decide +kernel) z484
lemma z485 : V 45097328682 8589942818 (inpA 3551) 7 := trC 0x8438c27c13c64453443493c88c7 z483 (by decide +kernel)
lemma sol3551 : root 3551 := killP (Ms:=45097328682) (Ks:=7) (by decide +kernel) z485
lemma z486 : V 40812150822 4303355938 (inpA 3807) 7 := trC 0x8037c28c15064c55c48097c8507 z483 (by decide +kernel)
lemma sol3807 : root 3807 := killP (Ms:=40812150822) (Ks:=7) (by decide +kernel) z486
lemma z487 : V 7518027783 5368971266 (inpA 3966) 7 := trC 0x434c65054847c9808787 z483 (by decide +kernel)
lemma sol3966 : root 3966 := killP (Ms:=7518027783) (Ks:=7) (by decide +kernel) z487
lemma z488 : V 432 272 qa22 3 := trC 0x2021c1144103 z26 (by decide +kernel)
lemma z489 : V 365 332 qa22 4 := trC 0x204082183205 z28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z490 : V 511 350 qa22 7 := prove_submatASV (Q:=350) (M:=511) (A:=qa22) (K:=7) (target:=350) (ngoal:=161) (m60:=262143) (guard:=2080) (binit:=2211) (lanes:=[(432,4),(365,5)]) (by decide +kernel) (bc z488 (bc z489 ball_nil)) (by decide +kernel)
lemma z491 : V 9318435 8663074 (inpA 2039) 7 := trC 0x5c94c8487143446345304 z490 (by decide +kernel)
lemma sol2039 : root 2039 := killP (Ms:=9318435) (Ks:=7) (by decide +kernel) z491
lemma z492 : V 9318435 8663074 (inpA 4023) 7 := trC 0x4894c85c7303342441446345444 z490 (by decide +kernel)
lemma sol4023 : root 4023 := killP (Ms:=9318435) (Ks:=7) (by decide +kernel) z492
lemma z493 : V 9318435 8663074 (inpA 4027) 7 := trC 0x3094483474835c24c14c64c55c4 z490 (by decide +kernel)
lemma sol4027 : root 4027 := killP (Ms:=9318435) (Ks:=7) (by decide +kernel) z493
lemma z494 : V 9318435 8663074 (inpA 3963) 7 := trC 0x3494483070431424c65c5484 z490 (by decide +kernel)
lemma sol3963 : root 3963 := killP (Ms:=9318435) (Ks:=7) (by decide +kernel) z494
lemma z495 : V 45108338688 8598331392 (inpA 3959) 7 := trC 0x4c35415c23463c44457c98478c8 z9 (by decide +kernel)
lemma sol3959 : root 3959 := killP (Ms:=45108338688) (Ks:=7) (by decide +kernel) z495
lemma z496 : V 45108338688 8598331392 (inpA 3575) 7 := trC 0x5434c15c28467c48c53c9347448 z9 (by decide +kernel)
lemma sol3575 : root 3575 := killP (Ms:=45108338688) (Ks:=7) (by decide +kernel) z496
lemma z497 : V 45108338688 8598331392 (inpA 3579) 7 := trC 0x3c34413428468c47c55495c74c8 z9 (by decide +kernel)
lemma sol3579 : root 3579 := killP (Ms:=45108338688) (Ks:=7) (by decide +kernel) z497
lemma z498 : V 45108338730 8598331426 (inpA 3582) 8 := trC 0xc35493c684c0414c73447ca3c25c84458cb z20 (by decide +kernel)
lemma sol3582 : root 3582 := killP (Ms:=45108338730) (Ks:=8) (by decide +kernel) z498
lemma z499 : V 49404370944 12893315072 (inpA 3831) 8 := trC 0x5035494c65cc3813c734444a8028487c58cb z20 (by decide +kernel)
lemma sol3831 : root 3831 := killP (Ms:=49404370944) (Ks:=8) (by decide +kernel) z499
lemma z500 : V 4095 2362 qa24 7 := trC 0x8b00c0c904a1831041c1142108 z181 (by decide +kernel)
lemma z501 : V 61695 4154 qa24 7 := trC 0x870060c804538b30a3cc349 z185 (by decide +kernel)
lemma z502 : V 65295 6410 qa24 7 := trC 0x870060480c538b30a34c3c93833c2304341 z185 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z503 : V 65535 6458 qa24 9 := prove_submatASV (Q:=6458) (M:=65535) (A:=qa24) (K:=9) (target:=6458) (ngoal:=59077) (m60:=qn6) (guard:=133152) (binit:=137313) (lanes:=[(4095,8),(61695,8),(65295,8)]) (by decide +kernel) (bc z500 (bc z501 (bc z502 ball_nil))) (by decide +kernel)
lemma z504 : V 54774411315 1082404898 (inpA 3070) 9 := trC 0x10314488f78d8d07ce4077854487c658b4895cc4ca z503 (by decide +kernel)
lemma sol3070 : root 3070 := killP (Ms:=54774411315) (Ks:=9) (by decide +kernel) z504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z505 : V 63 30 qa20 4 := prove_submatASV (Q:=30) (M:=63) (A:=qa20) (K:=4) (target:=30) (ngoal:=33) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z506 : V 1563 538 qa48 4 := trC 0x2450c3286244 z505 (by decide +kernel)
lemma z507 : V 2565 516 qa48 3 := trC 0x2422c12c4 z26 (by decide +kernel)
lemma z508 : V 3647 542 qa48 6 := trC 0x2480090c72c21412852c6284 z178 (by decide +kernel)
lemma z509 : V 4039 838 qa48 6 := trC 0x2480092822832412c5286244 z178 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z510 : V 4095 862 qa48 8 := prove_submatASV (Q:=862) (M:=4095) (A:=qa48) (K:=8) (target:=862) (ngoal:=3233) (m60:=qn1) (guard:=8521760) (binit:=8788259) (lanes:=[(1563,5),(2565,4),(3647,7),(4039,7)]) (by decide +kernel) (bc z506 (bc z507 (bc z508 (bc z509 ball_nil)))) (by decide +kernel)
lemma z511 : V 37590282275 1082404898 (inpA 3999) 8 := trC 0x78a4873047cb4c83458cc1435c9446 z510 (by decide +kernel)
lemma sol3999 : root 3999 := killP (Ms:=37590282275) (Ks:=8) (by decide +kernel) z511
lemma z512 : V 10383399 8679458 (inpA 3835) 8 := trC 0x38a44130734408b14244814550c5c34894c6 z510 (by decide +kernel)
lemma sol3835 : root 3835 := killP (Ms:=10383399) (Ks:=8) (by decide +kernel) z512
lemma z513 : V 195 66 qa41 3 := trC 0x30441811c2 z198 (by decide +kernel)
lemma z514 : V 1539 514 qa41 3 := trC 0x3044241282 z198 (by decide +kernel)
lemma z515 : V 45 12 qa41 3 := trC 0x3004142 z198 (by decide +kernel)
lemma z516 : V 3647 542 qa41 6 := trC 0x60850442432c22812c9288247 z365 (by decide +kernel)
lemma z517 : V 4039 838 qa41 6 := trC 0x60450842432822c1189 z365 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z518 : V 4095 862 qa41 8 := prove_submatASV (Q:=862) (M:=4095) (A:=qa41) (K:=8) (target:=862) (ngoal:=3233) (m60:=qn1) (guard:=545392672) (binit:=562448676) (lanes:=[(195,4),(1539,4),(45,4),(3647,7),(4039,7)]) (by decide +kernel) (bc z513 (bc z514 (bc z515 (bc z516 (bc z517 ball_nil))))) (by decide +kernel)
lemma z519 : V 37590282275 1082404898 (inpA 4094) 8 := trC 0x7cb4c83451438cc5c944678a487304 z518 (by decide +kernel)
lemma sol4094 : root 4094 := killP (Ms:=37590282275) (Ks:=8) (by decide +kernel) z519
lemma z520 : V 45812981760 9168756736 (inpA 4063) 8 := trC 0x84b5483c56c27ca4c73446418cc5c9446743 z208 (by decide +kernel)
lemma sol4063 : root 4063 := killP (Ms:=45812981760) (Ks:=8) (by decide +kernel) z520
lemma z521 : V 49404370944 12893315072 (inpA 2047) 8 := trC 0x5cb5484c550244a3c73443818cc8497c6803 z208 (by decide +kernel)
lemma sol2047 : root 2047 := killP (Ms:=49404370944) (Ks:=8) (by decide +kernel) z521
lemma z522 : V 1911 561 qa33 4 := trC 0x186184041289247288 z101 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z523 : V 4095 569 qa33 6 := prove_submatASV (Q:=569) (M:=4095) (A:=qa33) (K:=6) (target:=569) (ngoal:=3526) (m60:=qn1) (guard:=32) (binit:=33) (lanes:=[(1911,5)]) (by decide +kernel) (bc z522 ball_nil) (by decide +kernel)
lemma z524 : V 14159286 1048994 qa17 6 := trC 0x2872c82c520658b5cc4c950a5c34c40415c2 z523 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z525 : V 4095 643 [240,3840,273,546,2184] 6 := prove_submatASV (Q:=643) (M:=4095) (A:=[240,3840,273,546,2184]) (K:=6) (target:=643) (ngoal:=3452) (m60:=4294967295) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z526 : V 14380416 1180032 qa17 6 := trC 0x2832c41c120258b5cc4c950a407448345386 z525 (by decide +kernel)
lemma z527 : V 95703 4546 qa17 6 := trC 0x2842011821c310820640c38930a34b z111 (by decide +kernel)
lemma z528 : V 212211 135394 qa17 7 := trC 0x1891ca103144407448305346 z181 (by decide +kernel)
lemma z529 : V 220533 135520 qa17 7 := trC 0x2872c62082852ca08c009403442384301 z185 (by decide +kernel)
lemma z530 : V 6125015 1315266 qa17 8 := trC 0x28820528640c38934a30b39008d04e00f5845014c2483 z113 (by decide +kernel)
lemma z531 : V 28539 2563 qa30 6 := trC 0xc310434b38c34938a347388145346 z525 (by decide +kernel)
lemma z532 : V 30653 4609 qa30 6 := trC 0xc708610800520300224420134b30a38c349 z191 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z533 : V 4095 1539 qa27 6 := prove_submatASV (Q:=1539) (M:=4095) (A:=qa27) (K:=6) (target:=1539) (ngoal:=2556) (m60:=4294967295) (guard:=32) (binit:=33) (lanes:=[(3003,5)]) (by decide +kernel) (bc z108 ball_nil) (by decide +kernel)
lemma z534 : V 15855 6147 qa30 6 := trC 0x20820714520634c30b30934a z533 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z535 : V 32767 6659 qa30 8 := prove_submatASV (Q:=6659) (M:=32767) (A:=qa30) (K:=8) (target:=6659) (ngoal:=26108) (m60:=1125899906842623) (guard:=133152) (binit:=137313) (lanes:=[(28539,7),(30653,7),(15855,7)]) (by decide +kernel) (bc z531 (bc z532 (bc z534 ball_nil))) (by decide +kernel)
lemma z536 : V 16510848 3277184 qa17 8 := trC 0x2842432c51c12024093c844a34638758e54d5cf4cb50c z535 (by decide +kernel)
lemma z537 : V 15855 6241 qa55 6 := trC 0x2072050cb08c04900a343304341302 z523 (by decide +kernel)
lemma z538 : V 28539 2161 qa55 6 := trC 0x20724814520634b38c34938a0c3344 z523 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z539 : V 32767 6257 qa55 8 := prove_submatASV (Q:=6257) (M:=32767) (A:=qa55) (K:=8) (target:=6257) (ngoal:=26510) (m60:=qn25) (guard:=2080) (binit:=2145) (lanes:=[(15855,7),(28539,7)]) (by decide +kernel) (bc z537 (bc z538 ball_nil)) (by decide +kernel)
lemma z540 : V 16256958 3146146 qa17 8 := trC 0x2892482ca2872c61041032c52c22c158e54d5cf50c4cb z539 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z541 : V 16777215 3543522 qa17 11 := prove_submatASV (Q:=3543522) (M:=16777215) (A:=qa17) (K:=11) (target:=3543522) (ngoal:=13233693) (m60:=1393796574908163946345982392040522594123775) (guard:=qn12) (binit:=151907147335972) (lanes:=[(14159286,7),(14380416,7),(95703,7),(212211,8),(220533,8),(6125015,9),(16510848,9),(16256958,9)]) (by decide +kernel) (bc z524 (bc z526 (bc z527 (bc z528 (bc z529 (bc z530 (bc z536 (bc z540 ball_nil)))))))) (by decide +kernel)
lemma z542 : V 67662508095 13967323170 (inpA 3067) 11 := trC 0x40b3ca44c3893483075915505d250f4ce48d8978568d88157d4793 z541 (by decide +kernel)
lemma sol3067 : root 3067 := killP (Ms:=67662508095) (Ks:=11) (by decide +kernel) z542
lemma z543 : V 187 147 [15,240,17,68,136] 4 := trC 0x430c21c51c4 z380 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z544 : V 255 215 [15,240,17,68,136] 5 := prove_submatASV (Q:=215) (M:=255) (A:=[15,240,17,68,136]) (K:=5) (target:=215) (ngoal:=40) (m60:=4095) (guard:=32) (binit:=32) (lanes:=[(187,5)]) (by decide +kernel) (bc z543 ball_nil) (by decide +kernel)
lemma z545 : V 61680 53360 qa31 5 := trC 0x1421c41011833463c8305387 z544 (by decide +kernel)
lemma z546 : V 12291 4098 qa31 3 := trC 0x343044301302 z198 (by decide +kernel)
lemma z547 : V 771 258 qa31 3 := trC 0x243044201202 z198 (by decide +kernel)
lemma z548 : V 819 306 qa31 4 := trC 0x246044245203242 z357 (by decide +kernel)
lemma z549 : V 219 90 qa51 4 := trC 0x1c6044183 z357 (by decide +kernel)
lemma z550 : V 3126 2098 qa51 4 := trC 0x2860442c32c1282 z357 (by decide +kernel)
lemma z551 : V 4039 2626 qa51 6 := trC 0x1c92870480462c4085283241242 z205 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z552 : V 4095 2682 qa51 7 := prove_submatASV (Q:=2682) (M:=4095) (A:=qa51) (K:=7) (target:=2682) (ngoal:=1413) (m60:=qn1) (guard:=133152) (binit:=133282) (lanes:=[(219,5),(3126,5),(4039,7)]) (by decide +kernel) (bc z549 (bc z550 (bc z551 ball_nil))) (by decide +kernel)
lemma z553 : V 30583 20850 qa31 7 := trC 0x24834b14534938c18634730a344 z552 (by decide +kernel)
lemma z554 : V 45243 36914 qa31 6 := trC 0x3460453443c33421c1309347 z365 (by decide +kernel)
lemma z555 : V 47883 37122 qa31 6 := trC 0x2493470482c63c43c5243301302 z205 (by decide +kernel)
lemma z556 : V 3647 3097 qa60 6 := trC 0x2460052c32c22412892c8247 z365 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z557 : V 4095 3097 qa60 7 := prove_submatASV (Q:=3097) (M:=4095) (A:=qa60) (K:=7) (target:=3097) (ngoal:=998) (m60:=qn1) (guard:=32) (binit:=32) (lanes:=[(3647,7)]) (by decide +kernel) (bc z556 ball_nil) (by decide +kernel)
lemma z558 : V 61166 49250 qa31 7 := trC 0x24734a0411442c93cc1431c628838b382345 z557 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z559 : V 65535 53618 qa31 9 := prove_submatASV (Q:=53618) (M:=65535) (A:=qa31) (K:=9) (target:=53618) (ngoal:=11917) (m60:=qn7) (guard:=qn12) (binit:=147509067536739) (lanes:=[(61680,6),(12291,4),(771,4),(819,5),(30583,8),(45243,7),(47883,7),(61166,8)]) (by decide +kernel) (bc z545 (bc z546 (bc z547 (bc z548 (bc z553 (bc z554 (bc z555 (bc z558 ball_nil)))))))) (by decide +kernel)
lemma z560 : V 16110060495 13958906306 (inpA 3967) 9 := trC 0x4ca7ce1c654c8504c850b80f20748978d485 z559 (by decide +kernel)
lemma sol3967 : root 3967 := killP (Ms:=16110060495) (Ks:=9) (by decide +kernel) z560
lemma z561 : V 15855 1250 qa16 6 := trC 0x3473082c62850cb08c04a009003304342 z193 (by decide +kernel)
lemma z562 : V 28539 17522 qa16 7 := trC 0x34b34938a0c3044102347348145386 z181 (by decide +kernel)
def tc563:TreeB:=(.branch 560 (.branch 280 (.branch 120 (.branch 40 (.leaf (19008,3,[576,16896])) (.branch 80 (.leaf (21120,3,[640,16896])) (.leaf (2506,3,[138,448,2048,2114])))) (.branch 200 (.branch 160 (.leaf (3075,3,[3,2050])) (.leaf (3075,3,[3,1025]))) (.branch 240 (.leaf (26145,4,[1,545,1057,16928])) (.leaf (19008,3,[576,2112]))))) (.branch 400 (.branch 320 (.leaf (2502,3,[6,132,448,2114])) (.branch 360 (.leaf (26168,5,[544,568,1080,16912])) (.leaf (19034,4,[26,576,2114,16976,18432])))) (.branch 480 (.branch 440 (.leaf (30625,6,[928,1057,4225,16896])) (.leaf (29596,5,[28,924,4228,16912]))) (.branch 520 (.leaf (17969,4,[17,544,16912])) (.leaf (28507,7,[27,1025,1857,2114,16912])))))) (.branch 840 (.branch 680 (.branch 600 (.leaf (28203,6,[11,544,1057,2050,16896])) (.branch 640 (.leaf (26161,4,[17,544,1057,16912,25600])) (.leaf (23488,5,[960,19008,21120])))) (.branch 760 (.branch 720 (.leaf (17969,4,[17,544,1057])) (.leaf (28539,7,[864,891,1057,2114,16912]))) (.branch 800 (.leaf (26161,5,[17,561,1057,16944])) (.leaf (11627,5,[11,1057,2114,11275]))))) (.branch 960 (.branch 880 (.leaf (30625,6,[1,928,1057,4224,16896])) (.branch 920 (.leaf (27482,5,[832,2114,16912,27456])) (.leaf (28523,7,[864,1057,2114,16896,16907])))) (.branch 1040 (.branch 1000 (.leaf (26273,5,[129,672,673,1057,16896])) (.leaf (31710,5,[960,990,2114,4254,16912]))) (.branch 1080 (.leaf (28538,7,[26,864,1082,2114,16912])) (.leaf (28539,6,[27,1057,2114,17264,27675])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc563:treeOK 32767 17650 tc563=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z563 : V 32767 17650 qa16 9 := prove_submatASVX (Q:=17650) (M:=32767) (A:=qa16) (K:=9) (target:=17650) (ngoal:=15117) (m60:=72057594037927935) (guard:=2080) (binit:=2146) (lanes:=[(15855,7),(28539,8)]) (speedPick (marker5 tc563) oc563) (by decide +kernel) (bc z561 (bc z562 ball_nil)) (by decide +kernel)
lemma z564 : V 14643255 8679458 (inpA 3063) 9 := trC 0x58e50d4cc48b5cf1041454095c858750644a z563 (by decide +kernel)
lemma sol3063 : root 3063 := killP (Ms:=14643255) (Ks:=9) (by decide +kernel) z564
lemma z565 : V 41120 32800 qa25 3 := trC 0x1421c13443c3 z26 (by decide +kernel)
lemma z566 : V 24678 16482 qa25 4 := trC 0x144346183385181 z28 (by decide +kernel)
lemma z567 : V 3120 2064 qa52 3 := trC 0x1021412842c3 z26 (by decide +kernel)
lemma z568 : V 3647 2586 qa52 6 := trC 0x1062890432c8247 z30 (by decide +kernel)
lemma z569 : V 219 90 qa52 4 := trC 0x1041c6103185 z28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z570 : V 4095 2650 qa52 8 := prove_submatASV (Q:=2650) (M:=4095) (A:=qa52) (K:=8) (target:=2650) (ngoal:=1445) (m60:=qn10) (guard:=133152) (binit:=145508) (lanes:=[(3120,4),(3647,7),(219,5)]) (by decide +kernel) (bc z567 (bc z568 (bc z569 ball_nil))) (by decide +kernel)
lemma z571 : V 48059 37170 qa25 8 := trC 0x14524834b2462c93cc0c32443c730a z570 (by decide +kernel)
lemma z572 : V 30583 20850 qa25 8 := trC 0x24934c04318528838b18424730a z45 (by decide +kernel)
def tc573:TreeB:=(.branch 560 (.branch 280 (.branch 120 (.branch 40 (.leaf (24582,3,[6,16388])) (.branch 80 (.leaf (24582,3,[16388,24576])) (.leaf (41120,3,[160,32896])))) (.branch 200 (.branch 160 (.leaf (209,3,[1,17,145])) (.leaf (57582,6,[14,238,16452,32904,57344]))) (.branch 240 (.leaf (1365,3,[5,273,1280])) (.leaf (771,3,[257,768]))))) (.branch 400 (.branch 320 (.leaf (803,5,[3,257,771])) (.branch 360 (.leaf (41130,5,[10,32904,40970])) (.leaf (57574,6,[6,16452,24678,57344])))) (.branch 480 (.branch 440 (.leaf (12339,4,[3,4113,12288])) (.leaf (61695,7,[15,4113,37017,53469,61440]))) (.branch 520 (.leaf (47883,5,[11,4353,35592,45056])) (.leaf (57582,6,[14,224,16452,32904])))))) (.branch 840 (.branch 680 (.branch 600 (.leaf (57582,6,[16452,32904,57344,57568])) (.branch 640 (.leaf (41137,6,[1,17,32913,32913,40960])) (.leaf (2331,4,[11,273,2312])))) (.branch 760 (.branch 720 (.leaf (57568,4,[8224,32896,57344])) (.leaf (41120,3,[8224,40960]))) (.branch 800 (.leaf (28679,5,[7,16388,24582,28672])) (.leaf (45243,6,[4113,37017,45056,45067]))))) (.branch 1000 (.branch 920 (.branch 880 (.leaf (57582,6,[14,32904,41130,57344])) (.leaf (771,3,[3,257]))) (.branch 960 (.leaf (57582,6,[224,16452,32904,57344])) (.leaf (41158,5,[32896,32964,40960,41152])))) (.branch 1080 (.branch 1040 (.leaf (1351,5,[7,257,1280,1348])) (.leaf (47409,6,[1,4369,35072,45056]))) (.branch 1120 (.leaf (41121,5,[1,32897,40961,40961])) (.leaf (1863,5,[257,1092,1792,1856])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc573:treeOK 65535 53618 tc573=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z573 : V 65535 53618 qa25 10 := prove_submatASVX (Q:=53618) (M:=65535) (A:=qa25) (K:=10) (target:=53618) (ngoal:=11917) (m60:=qn7) (guard:=8521760) (binit:=8788326) (lanes:=[(41120,4),(24678,5),(48059,9),(30583,9)]) (speedPick (marker5 tc573) oc573) (by decide +kernel) (bc z565 (bc z566 (bc z571 (bc z572 ball_nil)))) (by decide +kernel)
lemma z574 : V 16110060495 13958906306 (inpA 3949) 10 := trC 0x1c64ca7ce4c854c85020750b80f20548978d z573 (by decide +kernel)
lemma sol3949 : root 3949 := killP (Ms:=16110060495) (Ks:=10) (by decide +kernel) z574
lemma z575 : V qn0 564978 qa11 9 := trC 0x20a0c549434f z134 (by decide +kernel)
lemma z576 : V 49344 16512 qa56 3 := trC 0x1821c13843c3 z0 (by decide +kernel)
lemma z577 : V 1911 304 qa56 4 := trC 0x183141102189107148286244 z99 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z578 : V 65535 31160 qa56 8 := prove_submatASV (Q:=31160) (M:=65535) (A:=qa56) (K:=8) (target:=31160) (ngoal:=34375) (m60:=qn6) (guard:=2080) (binit:=2276) (lanes:=[(49344,4),(1911,5)]) (by decide +kernel) (bc z576 (bc z577 ball_nil)) (by decide +kernel)
lemma z579 : V 31359933 14189232 qa11 8 := trC 0x2071c61c52480c30c224448b44a3c94cc5cf58e50d610 z578 (by decide +kernel)
lemma z580 : V 28142400 8915520 qa11 8 := trC 0x2034893465cc1814075c454a5424c838560b z20 (by decide +kernel)
lemma z581 : V 43680 32800 qa0 4 := trC 0x1c22c43c63c1243345 z12 (by decide +kernel)
lemma z582 : V 45232 36912 qa0 4 := trC 0x1c51431c13c6344302 z324 (by decide +kernel)
def tc583:TreeB:=(.branch 720 (.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (1489,4,[1,273,1088,1280])) (.leaf (41120,3,[160,8224]))) (.branch 120 (.leaf (740,4,[68,512,544,548])) (.leaf (41120,3,[32896,40960])))) (.branch 240 (.branch 200 (.leaf (40970,3,[8194,8202,40960])) (.leaf (24678,4,[6,8226,24576]))) (.branch 280 (.leaf (57582,5,[14,8226,16452,57344,57378])) (.branch 320 (.leaf (819,4,[3,546,768])) (.leaf (3003,4,[273,546,555,2816])))))) (.branch 520 (.branch 440 (.branch 400 (.leaf (57582,4,[14,8192,8226,57412])) (.leaf (58592,5,[8224,17472,57344,58368]))) (.branch 480 (.leaf (3003,5,[273,546,2816,2859])) (.leaf (4095,6,[15,273,546,1092,3840])))) (.branch 600 (.branch 560 (.leaf (41130,5,[10,8226,40970])) (.leaf (45243,5,[11,4113,8226,45056,45090]))) (.branch 640 (.leaf (41632,5,[512,672,8736])) (.branch 680 (.leaf (45235,6,[3,8226,12339,45056])) (.leaf (1365,3,[5,273,1280]))))))) (.branch 1080 (.branch 880 (.branch 800 (.branch 760 (.leaf (41188,5,[8224,8228,8292,40960])) (.leaf (4095,5,[255,273,546,559,1092]))) (.branch 840 (.leaf (61408,6,[3840,8736,17472,57344,57600])) (.leaf (3003,5,[273,546,2816,2827])))) (.branch 960 (.branch 920 (.leaf (4095,6,[273,546,559,1092,3840])) (.leaf (57574,6,[6,8226,24678,57344]))) (.branch 1000 (.leaf (945,4,[1,273,544,768])) (.branch 1040 (.leaf (43449,6,[273,2304,10528,10537,40960])) (.leaf (41137,5,[8224,8225,8241,40960])))))) (.branch 1280 (.branch 1160 (.branch 1120 (.leaf (61166,6,[3584,8738,17476,52416,57344])) (.leaf (65520,5,[3840,8736,62528,62800]))) (.branch 1200 (.leaf (3549,4,[13,273,1092,3345])) (.branch 1240 (.leaf (41184,5,[8224,40960,41120])) (.leaf (61152,6,[3584,17472,52416,57344]))))) (.branch 1360 (.branch 1320 (.leaf (45243,5,[11,4113,8192,8226,45056])) (.leaf (58592,5,[8224,17472,57376,58368]))) (.branch 1400 (.leaf (42464,5,[1280,8224,41216,41248,42304])) (.branch 1440 (.leaf (45243,4,[4113,8235,45056,45090])) (.leaf (65520,6,[3840,8736,17472,62800]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc583:treeOK 65535 53618 tc583=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z583 : V 65535 53618 qa0 9 := prove_submatASVX (Q:=53618) (M:=65535) (A:=qa0) (K:=9) (target:=53618) (ngoal:=11917) (m60:=qn7) (guard:=2080) (binit:=2340) (lanes:=[(43680,5),(45232,5)]) (speedPick (marker5 tc583) oc583) (by decide +kernel) (bc z581 (bc z582 ball_nil)) (by decide +kernel)
lemma z584 : V 16220655 13664482 qa11 9 := trC 0x20820720620548c44b40a3c95d058f54e50d z583 (by decide +kernel)
def tc585:TreeB:=(.branch 1320 (.branch 640 (.branch 320 (.branch 160 (.branch 80 (.branch 40 (.leaf (25166592,3,[16777728,25165824])) (.leaf (25166592,3,[768,16777728]))) (.branch 120 (.leaf (10496000,3,[2099200,10485760])) (.leaf (25165848,3,[16777232,25165824])))) (.branch 240 (.branch 200 (.leaf (608832,4,[18432,67648,589824])) (.leaf (25952256,3,[17301504,25165824]))) (.branch 280 (.leaf (6291654,4,[6,2097218,6291456])) (.leaf (25952256,3,[786432,17301504]))))) (.branch 480 (.branch 400 (.branch 360 (.leaf (3145827,4,[3,2097218,3145728])) (.leaf (10496000,3,[10240,2099200]))) (.branch 440 (.leaf (947072,5,[135296,541184,917504,946176])) (.leaf (10513152,6,[16896,2099200,10485760,10512384])))) (.branch 560 (.branch 520 (.leaf (25182976,5,[16384,17152,16794112])) (.leaf (27290368,6,[2099200,2123776,16794112,27262976]))) (.branch 600 (.leaf (27290432,6,[26624,2099264,18893376,27262976])) (.leaf (27263808,5,[16777728,25166592,27262976])))))) (.branch 960 (.branch 800 (.branch 720 (.branch 680 (.leaf (98403,4,[3,65602,98304])) (.leaf (29361052,6,[4194436,16777744,29360128,29360156]))) (.branch 760 (.leaf (27290432,6,[26624,27456,2099264,16794112,27262976])) (.leaf (14680518,6,[6,2097218,6291654,14680064])))) (.branch 880 (.branch 840 (.leaf (360811,5,[32801,65602,360448,360523])) (.leaf (30278528,6,[4325504,17302016,29360128,30277632]))) (.branch 920 (.leaf (27290432,6,[26624,2099264,16794112,27262976,27265088])) (.leaf (27290432,6,[832,2099264,16794112,27262976]))))) (.branch 1120 (.branch 1040 (.branch 1000 (.leaf (27290432,6,[2099264,18893376,27262976,27289600])) (.leaf (25166592,3,[8388864,25165824]))) (.branch 1080 (.leaf (25821568,5,[17301504,25165824,25297024,25821184])) (.leaf (25953024,5,[786432,17302016,25952256])))) (.branch 1200 (.branch 1160 (.leaf (25330560,6,[163840,16777728,25198592,25329792])) (.leaf (25191168,4,[25344,16794112,25190400]))) (.branch 1240 (.leaf (879450,5,[67674,92226,541200,851968])) (.branch 1280 (.leaf (27282176,6,[2099200,2115584,18893312,27262976])) (.leaf (608832,4,[18432,541184,589824])))))))) (.branch 2000 (.branch 1640 (.branch 1480 (.branch 1400 (.branch 1360 (.leaf (28115776,6,[832,2162752,17302016,27262976])) (.leaf (27273216,5,[16777216,25174016,27262976]))) (.branch 1440 (.leaf (25192192,5,[25344,25600,16794112,25165824])) (.leaf (31359904,6,[950272,4325504,17302016,30408704,30441504])))) (.branch 1560 (.branch 1520 (.leaf (25166720,5,[16777728,25165824,25166592])) (.leaf (11534691,6,[3,2097218,3145827,11534336]))) (.branch 1600 (.leaf (25195264,5,[25344,28672,16794112,25165824])) (.leaf (26215225,6,[25,1048633,16777744,26214400]))))) (.branch 1800 (.branch 1720 (.branch 1680 (.leaf (10513152,6,[16896,27392,2099200,10512384])) (.leaf (31359933,7,[29,950272,17302032,30441505,30539908]))) (.branch 1760 (.leaf (25185024,5,[16796160,25165824,25167872,25184256])) (.leaf (6291590,5,[2097154,6291456,6291462])))) (.branch 1880 (.branch 1840 (.leaf (29596,5,[4228,16912,28672,28700])) (.leaf (27290368,6,[2123776,16794112,27262976,27265024]))) (.branch 1920 (.leaf (25952384,5,[17301504,25165824,25952256])) (.branch 1960 (.leaf (26215201,6,[1,1048609,9437473,26214400])) (.leaf (30278528,6,[917504,5111936,17302016,29360128]))))))) (.branch 2320 (.branch 2160 (.branch 2080 (.branch 2040 (.leaf (26215217,6,[17,16777744,17826353,26214400])) (.leaf (28050240,6,[2883648,17302016,27262976,28049408]))) (.branch 2120 (.leaf (27290432,5,[26624,18893376,27262976,27265088])) (.leaf (1014720,6,[30720,67648,541184,879424,983040])))) (.branch 2240 (.branch 2200 (.leaf (25166624,5,[16777728,25165824,25166592])) (.leaf (26425,5,[25,1057,16912,25625]))) (.branch 2280 (.leaf (28246464,7,[2162752,17301504,27262976,27394176,28246016])) (.leaf (27290432,6,[25344,26624,2099264,16794112,27262976]))))) (.branch 2480 (.branch 2400 (.branch 2360 (.leaf (837409,6,[33825,541184,819201,836608])) (.leaf (29361044,6,[20,4194436,20972180,29360128]))) (.branch 2440 (.leaf (29361044,6,[20,16777744,20972180,29360128])) (.leaf (28142400,7,[851968,2164800,17318400,27262976,27263808])))) (.branch 2560 (.branch 2520 (.leaf (28142400,7,[26624,851968,19483200,27262976,27330624])) (.leaf (26215217,6,[17,1048609,17826353,26214400]))) (.branch 2600 (.leaf (27289626,6,[2099202,16793616,27262976,27289600])) (.branch 2640 (.leaf (31359904,6,[918400,950272,4325504,17302016,30441504])) (.leaf (25165880,5,[16777232,25165824,25165848])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc585:treeOK 33554431 14196466 tc585=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z585 : V 33554431 14196466 qa11 12 := prove_submatASVX (Q:=14196466) (M:=33554431) (A:=qa11) (K:=12) (target:=14196466) (ngoal:=19357965) (m60:=qn28) (guard:=8521760) (binit:=9058530) (lanes:=[(qn0,10),(31359933,9),(28142400,9),(16220655,10)]) (speedPick (marker5 tc585) oc585) (by decide +kernel) (bc z575 (bc z579 (bc z580 (bc z584 ball_nil)))) (by decide +kernel)
lemma z586 : V 50478382063 qn17 (inpA 3565) 12 := trC 0x2492482472462ca5535124d15505d42c58588177d67958d97ce38d7cc38b78f z585 (by decide +kernel)
lemma sol3565 : root 3565 := killP (Ms:=50478382063) (Ks:=12) (by decide +kernel) z586
lemma z587 : V 61152 26784 qa25 6 := trC 0x1431811c22462842c53493873c8 z84 (by decide +kernel)
lemma z588 : V 57582 24744 qa25 6 := trC 0x1431811c21c61c41c53493873c8 z84 (by decide +kernel)
lemma z589 : V 48059 10425 qa25 8 := trC 0x24904c34324800b3022443073c1 z45 (by decide +kernel)
def tc590:TreeB:=(.branch 2000 (.branch 1000 (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (12291,3,[4097,12288])) (.branch 80 (.leaf (43520,3,[34816,40960])) (.leaf (291,3,[256,257,259])))) (.branch 160 (.leaf (41002,5,[32776,40960,40970])) (.branch 200 (.leaf (49344,3,[32896,49152])) (.leaf (819,3,[3,273,768]))))) (.branch 360 (.branch 280 (.leaf (12291,3,[3,4097])) (.branch 320 (.leaf (2848,3,[256,2304,2816])) (.leaf (49376,5,[32896,49152,49344])))) (.branch 400 (.leaf (43520,3,[2560,34816])) (.branch 440 (.leaf (35088,3,[2304,32768,34816])) (.leaf (43552,5,[34816,40960,43520])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (12339,4,[3,4113,12288])) (.branch 560 (.leaf (2851,5,[3,257,2305,2816])) (.leaf (20581,5,[5,4097,20480,20549])))) (.branch 640 (.leaf (43680,4,[2560,34944,40960])) (.branch 680 (.leaf (47376,4,[2304,4368,34816,45056])) (.leaf (28784,4,[112,4112,16448,28688]))))) (.branch 840 (.branch 760 (.leaf (2866,4,[274,546,2320,2816])) (.branch 800 (.leaf (12323,5,[4097,12288,12291])) (.leaf (28784,4,[16,4112,16448,28672])))) (.branch 920 (.branch 880 (.leaf (49344,3,[192,32896])) (.leaf (20592,5,[4112,20480,20560]))) (.branch 960 (.leaf (28791,5,[7,51,4113,28672])) (.leaf (3003,5,[273,2457,2459,2816]))))))) (.branch 1480 (.branch 1240 (.branch 1120 (.branch 1040 (.leaf (43520,3,[8704,40960])) (.branch 1080 (.leaf (28789,5,[4113,16453,28672,28677])) (.leaf (20560,3,[4096,16448,20480])))) (.branch 1160 (.leaf (43552,4,[34816,40960,43008,43520])) (.branch 1200 (.leaf (52224,3,[34816,49152])) (.leaf (12291,3,[8194,12288]))))) (.branch 1360 (.branch 1280 (.leaf (57582,5,[32904,32910,57344,57412])) (.branch 1320 (.leaf (12595,5,[3,256,307,4369,4403])) (.leaf (28791,5,[7,119,4113,28740])))) (.branch 1400 (.leaf (20816,5,[256,336,4368])) (.branch 1440 (.leaf (30005,6,[5,4369,17669,28672])) (.leaf (49344,3,[16448,49152])))))) (.branch 1720 (.branch 1600 (.branch 1520 (.leaf (57582,5,[16452,24672,32904,57344])) (.branch 1560 (.leaf (20594,4,[98,4114,16448,20480])) (.leaf (61152,5,[2720,3584,34944,57344])))) (.branch 1640 (.leaf (43690,6,[2560,2720,34952,40960])) (.branch 1680 (.leaf (60064,5,[18944,34944,57344,57344])) (.leaf (28791,5,[7,4113,28679,28740]))))) (.branch 1840 (.branch 1760 (.leaf (28787,6,[3,4113,12339,28672])) (.branch 1800 (.leaf (28791,5,[4119,16452,28672,28689])) (.leaf (28791,6,[7,16452,20565,28672])))) (.branch 1920 (.branch 1880 (.leaf (43690,6,[10,170,34952,40960])) (.leaf (20579,5,[3,4097,20480,20481,20544]))) (.branch 1960 (.leaf (64480,6,[2816,16448,25184,34944,61440])) (.leaf (20579,5,[3,4097,4099,16448,20480])))))))) (.branch 3000 (.branch 2480 (.branch 2240 (.branch 2120 (.branch 2040 (.leaf (30583,6,[4369,18244,18247,28672])) (.branch 2080 (.leaf (30583,6,[7,1911,4369,18244])) (.leaf (28787,6,[4113,16448,28672,28784])))) (.branch 2160 (.leaf (28791,6,[7,4113,16452,28679])) (.branch 2200 (.leaf (61152,5,[3584,3808,34944,58432])) (.leaf (57582,5,[16452,32910,57344,57480]))))) (.branch 2360 (.branch 2280 (.leaf (28785,5,[4113,16449,28672,28737])) (.branch 2320 (.leaf (28768,3,[4096,16448,28672])) (.leaf (30583,6,[1792,1911,4369,17479,28672])))) (.branch 2400 (.leaf (60128,6,[2560,34944,43680,57344])) (.branch 2440 (.leaf (30583,6,[1799,4369,17479,28672])) (.leaf (48059,6,[2816,8738,34955,45056])))))) (.branch 2720 (.branch 2600 (.branch 2520 (.leaf (57576,5,[16456,32904,49352,57344])) (.branch 2560 (.leaf (60576,5,[19456,34944,57344,60416])) (.leaf (28791,5,[4113,4119,28672,28740])))) (.branch 2640 (.leaf (30583,6,[7,1799,4369,28672,29764])) (.branch 2680 (.leaf (35088,3,[32768,34816,35072])) (.leaf (28791,6,[7,4113,16452,28672,28679]))))) (.branch 2840 (.branch 2760 (.leaf (47883,6,[4353,34824,45056,47872])) (.branch 2800 (.leaf (43680,4,[2560,8736,40960,43136])) (.leaf (20594,5,[4112,4114,4146,20480])))) (.branch 2920 (.branch 2880 (.leaf (20560,3,[4112,20480,20544])) (.leaf (45243,5,[170,4123,32904,45056]))) (.branch 2960 (.leaf (48059,7,[11,2816,4369,34952,45056])) (.leaf (47888,5,[2816,2832,4368,34816]))))))) (.branch 3520 (.branch 3240 (.branch 3120 (.branch 3040 (.leaf (21847,4,[4369,17732,20480])) (.branch 3080 (.leaf (28784,4,[4112,16448,28672,28688])) (.leaf (12291,3,[4097,4099,12288])))) (.branch 3160 (.leaf (2851,4,[3,257,546,2816])) (.branch 3200 (.leaf (41130,4,[10,32904,40960,41096])) (.leaf (30583,6,[7,1911,4369,18244,28672]))))) (.branch 3360 (.branch 3280 (.leaf (29040,5,[256,272,368,4368,16448])) (.branch 3320 (.leaf (49376,4,[32768,32896,49152,49344])) (.leaf (57582,5,[16452,24678,32910,57344])))) (.branch 3440 (.branch 3400 (.leaf (61152,6,[224,3584,17472,34944])) (.leaf (65520,6,[4080,4368,20288,34944]))) (.branch 3480 (.leaf (30583,6,[4369,4375,18244,28672])) (.leaf (48059,6,[34955,39321,45056,47872])))))) (.branch 3760 (.branch 3640 (.branch 3560 (.leaf (35362,5,[32768,34818,35328])) (.branch 3600 (.leaf (40970,3,[8194,40960])) (.leaf (65520,6,[3840,13104,39312,61440])))) (.branch 3680 (.leaf (43690,5,[170,34952,40960,40970])) (.branch 3720 (.leaf (20579,5,[4097,20480,20544,20576])) (.leaf (47616,5,[4096,12800,45056]))))) (.branch 3880 (.branch 3800 (.leaf (48059,6,[11,2730,2816,39321,45056])) (.branch 3840 (.leaf (2866,5,[274,2320,2816])) (.leaf (61152,5,[17472,34944,36352,57344])))) (.branch 3960 (.branch 3920 (.leaf (65520,6,[3840,21840,26208,61440])) (.leaf (32938,3,[10,32768,32904]))) (.branch 4000 (.leaf (28791,5,[7,119,16452,24678])) (.leaf (30583,6,[7,4096,4369,18244,28672])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc590:treeOK 65535 26809 tc590=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z590 : V 65535 26809 qa25 10 := prove_submatASVX (Q:=26809) (M:=65535) (A:=qa25) (K:=10) (target:=26809) (ngoal:=38726) (m60:=qn7) (guard:=133152) (binit:=137443) (lanes:=[(61152,7),(57582,7),(48059,9)]) (speedPick (marker5 tc590) oc590) (by decide +kernel) (bc z587 (bc z588 (bc z589 ball_nil))) (by decide +kernel)
lemma z591 : V 49404185518 12893292962 (inpA 3821) 10 := trC 0x2062471c52c850a54b4c95cc80e84f7cd8d00820c30c14c4 z590 (by decide +kernel)
lemma sol3821 : root 3821 := killP (Ms:=49404185518) (Ks:=10) (by decide +kernel) z591
lemma z592 : V 2457 408 qa32 4 := trC 0x1040062021c32c1 z28 (by decide +kernel)
lemma z593 : V 12339 4146 qa32 4 := trC 0x104006302003305341 z28 (by decide +kernel)
lemma z594 : V 48059 37818 qa32 7 := trC 0x10600930300c1040473411c53c234b z77 (by decide +kernel)
lemma z595 : V 852189 327832 qa32 6 := trC 0x1031811c21861044094874c8 z84 (by decide +kernel)
lemma z596 : V 458871 327730 qa32 6 := trC 0x103181142186104185409487448 z84 (by decide +kernel)
lemma z597 : V 219 90 [7,448,146,292] 4 := trC 0x61821031851c1 z28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z598 : V 511 382 [7,448,146,292] 5 := prove_submatASV (Q:=382) (M:=511) (A:=[7,448,146,292]) (K:=5) (target:=382) (ngoal:=129) (m60:=16383) (guard:=32) (binit:=32) (lanes:=[(219,5)]) (by decide +kernel) (bc z597 ball_nil) (by decide +kernel)
lemma z599 : V 3003 2490 qa42 5 := trC 0x1041451c62072482c9243 z598 (by decide +kernel)
lemma z600 : V 48059 6586 qa42 7 := trC 0x10600930300c04834224b3443473c13ca z74 (by decide +kernel)
lemma z601 : V 28791 20530 qa42 6 := trC 0x103181142186104185309387348 z84 (by decide +kernel)
lemma z602 : V 53469 20632 qa42 6 := trC 0x1031811c21861043093873c8 z84 (by decide +kernel)
lemma z603 : V 65520 22960 qa42 7 := trC 0x10618c1091c310428a28728130538b3483c2 z35 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z604 : V 65535 22970 qa42 9 := prove_submatASV (Q:=22970) (M:=65535) (A:=qa42) (K:=9) (target:=22970) (ngoal:=42565) (m60:=qn6) (guard:=545392672) (binit:=562702435) (lanes:=[(3003,6),(48059,8),(28791,7),(53469,7),(65520,8)]) (by decide +kernel) (bc z599 (bc z600 (bc z601 (bc z602 (bc z603 ball_nil))))) (by decide +kernel)
lemma z605 : V 1044735 364730 qa32 9 := trC 0x30940d38b48f34a44e3cc4d0 z604 (by decide +kernel)
lemma z606 : V 987135 328634 qa32 9 := trC 0x40d48f1c60c22ca4ce450 z604 (by decide +kernel)
lemma z607 : V 768955 103354 qa32 9 := trC 0x10600340f30c10404144d34a3471c51c24ce3cb448 z95 (by decide +kernel)
def tc608:TreeB:=(.branch 1800 (.branch 880 (.branch 440 (.branch 200 (.branch 80 (.branch 40 (.leaf (196611,3,[131074,196608])) (.leaf (2313,3,[9,2056]))) (.branch 120 (.leaf (12291,3,[3,8194])) (.branch 160 (.leaf (393328,5,[131104,393216,393312])) (.leaf (460544,4,[131584,263168,458752]))))) (.branch 320 (.branch 240 (.leaf (43680,4,[2560,8736,40960])) (.branch 280 (.leaf (43680,4,[2560,34944,40960])) (.leaf (723584,4,[133632,526464,720896])))) (.branch 360 (.leaf (786624,3,[524416,786432])) (.branch 400 (.leaf (905216,4,[278528,557056,851968])) (.leaf (723584,4,[2560,131584,526464,720896])))))) (.branch 640 (.branch 520 (.branch 480 (.leaf (196611,3,[3,131074])) (.leaf (589849,5,[524296,589824,589833]))) (.branch 560 (.leaf (786640,5,[524416,786432,786624])) (.branch 600 (.leaf (12291,3,[8194,12288])) (.leaf (2313,3,[2056,2304]))))) (.branch 760 (.branch 680 (.leaf (458864,4,[131104,262208,458752,458784])) (.branch 720 (.leaf (394752,3,[131584,393216])) (.leaf (835584,3,[557056,786432])))) (.branch 800 (.leaf (789952,5,[3328,526464,786432,787520])) (.branch 840 (.leaf (2457,4,[9,273,2304])) (.leaf (589833,3,[524296,524297,589824]))))))) (.branch 1320 (.branch 1080 (.branch 960 (.branch 920 (.leaf (2195,5,[2050,2176,2179])) (.leaf (12339,4,[3,4113,12288]))) (.branch 1000 (.leaf (393312,3,[96,131104])) (.branch 1040 (.leaf (855517,6,[13,263245,265549,526472,851968])) (.leaf (761888,4,[139296,565248,720896]))))) (.branch 1200 (.branch 1120 (.leaf (12291,3,[3,4097])) (.branch 1160 (.leaf (421984,5,[28672,139296,393216,409664])) (.leaf (2459,5,[11,11,2184,2306])))) (.branch 1240 (.leaf (393222,3,[131074,393216])) (.branch 1280 (.leaf (2313,3,[9,257])) (.leaf (196627,5,[131074,196608,196611])))))) (.branch 1560 (.branch 1440 (.branch 1360 (.leaf (487543,6,[7,139298,278599,290887,458752])) (.branch 1400 (.leaf (8233,3,[8200,8224])) (.leaf (905224,5,[278536,557064,851968])))) (.branch 1480 (.leaf (4080,5,[1360,1632,3840])) (.branch 1520 (.leaf (460546,5,[131586,263170,458752])) (.leaf (12347,5,[11,11,8226,12296]))))) (.branch 1680 (.branch 1600 (.leaf (852176,4,[208,262208,524416])) (.branch 1640 (.leaf (852176,4,[262208,524416,851968,852096])) (.leaf (395008,5,[131584,393216,394752])))) (.branch 1720 (.leaf (460374,6,[6,132610,263238,458752])) (.branch 1760 (.leaf (460544,4,[1792,131584,263168])) (.leaf (458864,4,[112,131104,262208])))))))) (.branch 2720 (.branch 2240 (.branch 2000 (.branch 1880 (.branch 1840 (.leaf (855517,6,[3341,263245,526472,851968])) (.leaf (852189,6,[13,262212,524424,851981]))) (.branch 1920 (.leaf (421984,5,[28672,139296,401440,409664])) (.branch 1960 (.leaf (839680,5,[557056,786432,835584])) (.leaf (40979,5,[8194,40960,40963]))))) (.branch 2120 (.branch 2040 (.leaf (458867,6,[131106,262208,458752,458864])) (.branch 2080 (.leaf (45233,5,[4113,32897,45056])) (.leaf (48059,6,[11,2827,8738,34952,45067])))) (.branch 2160 (.leaf (2329,5,[2056,2304,2313])) (.branch 2200 (.leaf (723611,6,[11,2704,133634,526472,720896])) (.leaf (458871,5,[131106,262212,327760,458752])))))) (.branch 2480 (.branch 2360 (.branch 2280 (.leaf (48059,6,[11,8738,11042,34952,45067])) (.branch 2320 (.leaf (852188,5,[262220,524424,851968,851980])) (.leaf (48059,6,[11,2827,8738,34952,47240])))) (.branch 2400 (.leaf (788672,5,[2048,2240,526464])) (.branch 2440 (.leaf (487543,7,[7,28679,139298,278596,458752])) (.leaf (48059,7,[11,2827,8738,34952,45056]))))) (.branch 2600 (.branch 2520 (.leaf (48059,7,[11,2816,8738,34952,45067])) (.branch 2560 (.leaf (986880,5,[131584,263168,657920,983040])) (.leaf (852184,5,[262216,524424,786632,851968])))) (.branch 2640 (.leaf (855517,7,[13,3341,263236,526472,851968])) (.branch 2680 (.leaf (720907,5,[11,131074,196611,720896])) (.leaf (48059,6,[2816,8738,34952,43691,45056]))))))) (.branch 3160 (.branch 2920 (.branch 2800 (.branch 2760 (.leaf (901212,6,[12,278604,573448,851968])) (.leaf (852185,6,[262208,524424,851968,852176]))) (.branch 2840 (.leaf (789952,5,[3328,526464,787520,788608])) (.branch 2880 (.leaf (1044480,5,[278528,557056,696320,983040])) (.leaf (196611,3,[131074,131075,196608]))))) (.branch 3040 (.branch 2960 (.leaf (487543,6,[28679,139298,278599,458752])) (.branch 3000 (.leaf (401504,5,[8192,8288,139296])) (.leaf (852189,6,[13,262212,524424,851968,851981])))) (.branch 3080 (.leaf (47776,5,[6656,34944,45056])) (.branch 3120 (.leaf (460551,6,[7,131586,263172,458759])) (.leaf (852189,5,[262212,327765,524429,851968])))))) (.branch 3400 (.branch 3280 (.branch 3200 (.leaf (43936,5,[2816,8736,41216])) (.branch 3240 (.leaf (1044720,6,[61440,208944,696480,983040])) (.leaf (761915,6,[11,41008,139298,565256,720896])))) (.branch 3320 (.leaf (789952,5,[3328,263232,263488,786432])) (.branch 3360 (.leaf (761915,6,[11,51,139298,565256,720896])) (.leaf (2585,4,[2056,2560,2568,2569]))))) (.branch 3520 (.branch 3440 (.leaf (393312,3,[262208,393216])) (.branch 3480 (.leaf (2441,5,[9,257,2313])) (.leaf (458866,5,[131106,262210,458752,458818])))) (.branch 3560 (.leaf (458870,5,[131106,262214,458752,458758])) (.branch 3600 (.leaf (12291,3,[4097,12288])) (.leaf (786624,3,[262208,786432])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc608:treeOK qn0 365498 tc608=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z608 : V qn0 365498 qa32 11 := prove_submatASVX (Q:=365498) (M:=qn0) (A:=qa32) (K:=11) (target:=365498) (ngoal:=683077) (m60:=qn11) (guard:=qn12) (binit:=147439324641702) (lanes:=[(2457,5),(12339,5),(48059,8),(852189,7),(458871,7),(1044735,10),(987135,10),(768955,10)]) (speedPick (marker5 tc608) oc608) (by decide +kernel) (bc z592 (bc z593 (bc z594 (bc z595 (bc z596 (bc z605 (bc z606 (bc z607 ball_nil)))))))) (by decide +kernel)
lemma z609 : V 46182349547 9672341730 (inpA 4013) 11 := trC 0x18548d4897912470c354f3cb8531c64ce4ca7d22c82c45d07cc8d4 z608 (by decide +kernel)
lemma sol4013 : root 4013 := killP (Ms:=46182349547) (Ks:=11) (by decide +kernel) z609
lemma z610 : V 913275 116336 qa18 7 := trC 0x2082450d004f00e24d00c00b00a0494844034824c1 z123 (by decide +kernel)
lemma z611 : V 11627 1120 qa18 4 := trC 0x2031811420c91471483462c4285 z99 (by decide +kernel)
lemma z612 : V 951229 164400 qa18 6 := trC 0x2071452460cb08c0094834443c14c2 z523 (by decide +kernel)
lemma z613 : V 1014720 213568 qa18 6 := trC 0x20720524634b30c30938a4834444014c2 z523 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z614 : V qn0 247408 qa18 9 := prove_submatASV (Q:=247408) (M:=qn0) (A:=qa18) (K:=9) (target:=247408) (ngoal:=801167) (m60:=qn11) (guard:=8521760) (binit:=9054497) (lanes:=[(913275,8),(11627,5),(951229,7),(1014720,7)]) (by decide +kernel) (bc z610 (bc z611 (bc z612 (bc z613 ball_nil)))) (by decide +kernel)
lemma z615 : V 33522687 7897712 qa11 9 := trC 0x48e44d40c3cb4cf5d3592551510614 z614 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z616 : V 33554431 7900784 qa11 10 := prove_submatASV (Q:=7900784) (M:=33554431) (A:=qa11) (K:=10) (target:=7900784) (ngoal:=25653647) (m60:=qn28) (guard:=32) (binit:=32) (lanes:=[(33522687,10)]) (by decide +kernel) (bc z615 ball_nil) (by decide +kernel)
lemma z617 : V 1039654781 226777440 qa26 10 := trC 0x2892482872862ca1041031022855935525115905d450e58d38c58b54f7186d7696615759 z616 (by decide +kernel)
lemma z618 : V 913275 36466 qa18 7 := trC 0x2082472462454904cf40e48d40c4cb40a4c9403 z123 (by decide +kernel)
lemma z619 : V 26425 1584 qa18 4 := trC 0x206204245203242349287388 z101 (by decide +kernel)
lemma z620 : V 492015 163938 qa18 6 := trC 0x2071452060cb08c00904a4834443c1402 z523 (by decide +kernel)
lemma z621 : V 1014720 133696 qa18 6 := trC 0x2031c424118234b30c38930a4874484c5406 z525 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z622 : V qn0 167538 qa18 9 := prove_submatASV (Q:=167538) (M:=qn0) (A:=qa18) (K:=9) (target:=167538) (ngoal:=881037) (m60:=qn11) (guard:=545392672) (binit:=579479841) (lanes:=[(913275,8),(26425,5),(492015,7),(951229,7),(1014720,7)]) (by decide +kernel) (bc z618 (bc z619 (bc z620 (bc z612 (bc z621 ball_nil))))) (by decide +kernel)
lemma z623 : V 15711995 2373858 qa17 9 := trC 0x2892482ca1862c740e3cd44f3cb40c1041034055935525d45905d1 z622 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z624 : V 16777215 3439074 qa17 10 := prove_submatASV (Q:=3439074) (M:=16777215) (A:=qa17) (K:=10) (target:=3439074) (ngoal:=13338141) (m60:=22300745198530623141535718272648361505980415) (guard:=32) (binit:=32) (lanes:=[(15711995,10)]) (by decide +kernel) (bc z623 ball_nil) (by decide +kernel)
lemma z625 : V 1057226751 218135010 qa26 10 := trC 0x7176d6613695758654 z624 (by decide +kernel)
lemma z626 : V 14646775 8681954 qa26 9 := trC 0x28a2081862072c92c45945124905915d358f58d58b34c50e z134 (by decide +kernel)
lemma z627 : V 920350080 75524480 qa26 8 := trC 0x2882852c620770c64974a68b5904cd5ce50f4045c1442503 z113 (by decide +kernel)
lemma z628 : V 937393655 92568034 qa26 11 := trC 0x28a1c72082c92c65945915125d35d07196566977587152c468f34c68d70e68b z145 (by decide +kernel)
lemma z629 : V 1013790 213010 qa43 6 := trC 0xc708804504634b30c30938a4834444014c2 z523 (by decide +kernel)
lemma z630 : V 951229 131121 qa43 6 := trC 0xc310110220b1cc24914a4874484c53c6 z525 (by decide +kernel)
lemma z631 : V 3549 2073 qa24 4 := trC 0x860051831c11c22892c7288 z101 (by decide +kernel)
lemma z632 : V 61695 8217 qa24 6 := trC 0x4404118b14c1c910a3873483c5306 z525 (by decide +kernel)
lemma z633 : V 65295 10249 qa24 6 := trC 0x4424c3873483053c6 z525 (by decide +kernel)
lemma z634 : V 56797 2073 qa24 6 := trC 0x8638928c18300430738a1013c83c2 z106 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z635 : V 65535 10265 qa24 8 := prove_submatASV (Q:=10265) (M:=65535) (A:=qa24) (K:=8) (target:=10265) (ngoal:=55270) (m60:=qn19) (guard:=8521760) (binit:=8788067) (lanes:=[(3549,5),(61695,7),(65295,7),(56797,7)]) (by decide +kernel) (bc z631 (bc z632 (bc z633 (bc z634 ball_nil)))) (by decide +kernel)
lemma z636 : V 980925 147505 qa43 8 := trC 0xc30c21042071c624824534b30a38c34948f44e4d04cd z635 (by decide +kernel)
lemma z637 : V 31710 6674 qa30 6 := trC 0xc708804504620b08c0c9343304341382 z523 (by decide +kernel)
lemma z638 : V 30653 4625 qa30 6 := trC 0xc310220b1cc149347308145386 z525 (by decide +kernel)
lemma z639 : V 28539 2579 qa30 6 := trC 0x10320814518624734c28934a38b z111 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z640 : V 32767 6675 qa30 8 := prove_submatASV (Q:=6675) (M:=32767) (A:=qa30) (K:=8) (target:=6675) (ngoal:=26092) (m60:=qn25) (guard:=8521760) (binit:=8788065) (lanes:=[(31710,7),(30653,7),(28539,7),(15855,7)]) (by decide +kernel) (bc z637 (bc z638 (bc z639 (bc z534 ball_nil)))) (by decide +kernel)
lemma z641 : V 1047583 213011 qa43 8 := trC 0x3493082862c738a48e44d3cb40c4cf z640 (by decide +kernel)
lemma z642 : V 913275 82035 qa43 8 := trC 0xc800500604748c3c94ca40b35040d38e48f4844c24c3 z113 (by decide +kernel)
def tc643:TreeB:=(.branch 880 (.branch 440 (.branch 200 (.branch 80 (.branch 40 (.leaf (2650,4,[528,576,2048,2114])) (.leaf (163845,3,[32769,163840]))) (.branch 120 (.leaf (18442,3,[2050,2058,18432])) (.branch 160 (.leaf (27482,5,[2114,16912,26624,27456])) (.leaf (655380,3,[524304,655360]))))) (.branch 320 (.branch 240 (.leaf (27482,4,[832,2114,16912,27152])) (.branch 280 (.leaf (19026,4,[576,16912,18432])) (.leaf (655888,3,[131584,655360])))) (.branch 360 (.leaf (1015839,6,[32769,98307,131076,524304,1015808])) (.branch 400 (.leaf (17969,4,[544,16912,17408])) (.leaf (32793,3,[9,32768,32769])))))) (.branch 640 (.branch 520 (.branch 480 (.leaf (1013790,6,[30,67586,135172,540688,983040])) (.leaf (951229,6,[32801,132004,524816,950272]))) (.branch 560 (.leaf (918428,5,[896,924,131204,524816])) (.branch 600 (.leaf (164865,3,[1024,132096,163840])) (.leaf (950301,5,[32769,131076,425997,950272]))))) (.branch 760 (.branch 680 (.leaf (33336,4,[544,32768,32800,33296])) (.branch 720 (.leaf (608266,5,[67586,540672,589824,606208,608256])) (.leaf (985118,6,[2048,67586,133124,524304,983040])))) (.branch 800 (.leaf (1593,4,[528,544,1024,1057])) (.branch 840 (.leaf (1014750,7,[30720,67650,136132,541200,983040])) (.leaf (506895,6,[15360,33793,67586,146436,491520]))))))) (.branch 1320 (.branch 1080 (.branch 960 (.branch 920 (.leaf (493583,6,[2048,32769,67586,131076,491520])) (.leaf (951229,6,[32801,33697,131204,524816,950272]))) (.branch 1000 (.leaf (912411,6,[27648,33793,67586,540688,884736])) (.branch 1040 (.leaf (491535,5,[32769,131076,196614,491520])) (.leaf (17969,4,[544,1057,17408]))))) (.branch 1200 (.branch 1120 (.leaf (329729,3,[2048,67584,327680])) (.branch 1160 (.leaf (28539,6,[864,2114,16912,27482,27648])) (.leaf (912411,6,[11275,27648,33793,67586,884736])))) (.branch 1240 (.leaf (330080,3,[352,2048,67648,327712])) (.branch 1280 (.leaf (20320,5,[1888,2112,16896,17952,19456])) (.leaf (845625,5,[800,825,25600,33825,836112])))))) (.branch 1560 (.branch 1440 (.branch 1360 (.leaf (979997,7,[29696,33793,168965,540688,950272])) (.branch 1400 (.leaf (950301,5,[131076,524304,917532,950272])) (.leaf (439309,5,[13312,13325,33793,135172])))) (.branch 1480 (.leaf (591898,4,[2048,67586,589840,591872])) (.branch 1520 (.leaf (506895,6,[15360,48129,67586,135172,491520])) (.leaf (1013790,6,[67586,135172,540688,555024,983040]))))) (.branch 1680 (.branch 1600 (.leaf (912411,6,[27648,33793,67586,885761,901136])) (.branch 1640 (.leaf (979997,6,[29696,160772,193541,540688,950272])) (.leaf (507375,6,[15360,33825,67650,146575,491520])))) (.branch 1720 (.leaf (33336,4,[528,32768,32800,33312])) (.branch 1760 (.leaf (912411,6,[27648,67586,540688,884736,885761])) (.leaf (912411,6,[27648,33793,67586,884736,901136]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc643:treeOK qn0 213107 tc643=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z643 : V qn0 213107 qa43 10 := prove_submatASVX (Q:=213107) (M:=qn0) (A:=qa43) (K:=10) (target:=213107) (ngoal:=835468) (m60:=qn24) (guard:=545392672) (binit:=562436323) (lanes:=[(1013790,7),(951229,7),(980925,9),(1047583,9),(913275,9)]) (speedPick (marker5 tc643) oc643) (by decide +kernel) (bc z629 (bc z630 (bc z636 (bc z641 (bc z642 ball_nil))))) (by decide +kernel)
lemma z644 : V 1056698240 209742208 qa26 10 := trC 0x2842431c12022c558e54d4cb50c5cf4093c85865c744a7136d2650691754 z643 (by decide +kernel)
lemma z645 : V 913275 560754 qa11 7 := trC 0x20814524724624334c28938b34a49048d4cf40e z127 (by decide +kernel)
lemma z646 : V 15729135 5242978 qa11 6 := trC 0x2071452060cb08c00904a5c3584501542 z523 (by decide +kernel)
lemma z647 : V 30409661 5243440 qa11 6 := trC 0x2071452460cb08c0095c3584501602 z523 (by decide +kernel)
lemma z648 : V 32538623 5246578 qa11 9 := trC 0x5d3592614510551 z622 (by decide +kernel)
lemma z649 : V 33522687 5800562 qa11 9 := trC 0x18a48e44d40f3cb4cc0455d3592554510611 z622 (by decide +kernel)
lemma z650 : V 29224827 1609330 qa11 9 := trC 0x2085d449034c18655240e40a4076135cf5cb10340551160d5c9 z142 (by decide +kernel)
lemma z651 : V 32472000 4721216 qa11 8 := trC 0x2031c22441813473063882c548b44a4cc4095cf58e61054d z635 (by decide +kernel)
def tc652:TreeB:=(.branch 880 (.branch 440 (.branch 200 (.branch 80 (.branch 40 (.leaf (17969,4,[17,16912,17408])) (.leaf (18209,4,[1,1057,16896,17408]))) (.branch 120 (.leaf (98403,4,[3,65602,98304])) (.branch 160 (.leaf (98657,4,[1,32801,65600,98304])) (.leaf (6291648,3,[2097216,6291456]))))) (.branch 320 (.branch 240 (.leaf (608832,4,[18432,67648,589824])) (.branch 280 (.leaf (608832,4,[18432,541184,589824])) (.leaf (20972160,3,[16777728,20971520])))) (.branch 360 (.leaf (26215225,5,[1048609,16777744,26214400,26214425])) (.branch 400 (.leaf (801,3,[1,33,289])) (.leaf (26425,5,[25,1057,16912,25625])))))) (.branch 640 (.branch 520 (.branch 480 (.leaf (20988416,3,[4210688,20971520])) (.leaf (30409661,6,[1048609,4194461,16777744,30408704]))) (.branch 560 (.leaf (26425,4,[1057,16912,16921,25600])) (.branch 600 (.leaf (12648512,3,[4259840,12582912])) (.leaf (11534699,5,[1048609,2097218,11534336,11534347]))))) (.branch 760 (.branch 680 (.leaf (15729135,6,[1048609,2097218,4194436,4194447,15728640])) (.branch 720 (.leaf (30439357,7,[29,1049633,4224132,16794128,30408704])) (.leaf (885627,6,[27,32801,65602,360811,884736])))) (.branch 800 (.leaf (28539,6,[27,1057,16912,26425,27648])) (.branch 840 (.leaf (360811,5,[11,32801,65602,360459])) (.leaf (15729135,6,[1048609,2097218,2097231,4194436,15728640]))))))) (.branch 1320 (.branch 1080 (.branch 960 (.branch 920 (.leaf (26425,5,[1057,16912,25600,25625])) (.leaf (16220655,7,[15,1081377,2162754,4685956,15728640]))) (.branch 1000 (.leaf (28539,5,[1057,2139,16912,27714])) (.branch 1040 (.leaf (28539,5,[27,1057,16912,19026,27714])) (.leaf (360811,5,[32801,65602,360448,360459]))))) (.branch 1200 (.branch 1120 (.leaf (879424,4,[26624,67648,541184,851968])) (.branch 1160 (.leaf (885627,5,[32801,65602,524827,885264])) (.leaf (28312443,6,[27,1048609,16777744,28311618,28312080])))) (.branch 1240 (.leaf (29389696,5,[28672,29568,4198528,16794112])) (.branch 1280 (.leaf (879424,5,[67648,541184,851968,878592])) (.leaf (879424,5,[26624,67648,541184,878592])))))) (.branch 1560 (.branch 1440 (.branch 1360 (.leaf (15139264,5,[458752,459200,2162752,4325504])) (.branch 1400 (.leaf (28340091,6,[27,1049633,2099266,28328464,28339266])) (.leaf (11534699,5,[1048609,11534336,11534402,11534411])))) (.branch 1480 (.leaf (16220655,7,[15,2162754,3244131,4685956,15728640])) (.branch 1520 (.leaf (15729123,6,[480,1048609,2097218,4194432,15728640])) (.leaf (30439357,7,[1049633,4224132,16794128,16794141,30408704]))))) (.branch 1680 (.branch 1600 (.leaf (15729135,6,[2097218,2097231,3145839,4194436,15728640])) (.branch 1640 (.leaf (16220655,7,[1081377,2162754,2162767,4685956,15728640])) (.leaf (29197179,6,[27,891,1081377,17302032,28377154])))) (.branch 1720 (.leaf (884849,5,[17,32801,65600,589904,884752])) (.branch 1760 (.leaf (15729135,6,[15,1048609,4194436,13631917,15728640])) (.leaf (16220655,7,[1081377,2162754,4685956,4685967,15728640]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc652:treeOK 33554431 5803634 tc652=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z652 : V 33554431 5803634 qa11 11 := prove_submatASVX (Q:=5803634) (M:=33554431) (A:=qa11) (K:=11) (target:=5803634) (ngoal:=27750797) (m60:=qn28) (guard:=qn8) (binit:=2372458137891) (lanes:=[(913275,8),(15729135,7),(30409661,7),(32538623,10),(33522687,10),(29224827,10),(32472000,9)]) (speedPick (marker5 tc652) oc652) (by decide +kernel) (bc z645 (bc z646 (bc z647 (bc z648 (bc z649 (bc z650 (bc z651 ball_nil))))))) (by decide +kernel)
lemma z653 : V 1005567739 159660258 qa26 11 := trC 0x2892482ca2c72c640e3cd44f40c3cb5935525d45d15901041035c57186d7759656755 z652 (by decide +kernel)
lemma z654 : V 24311 1250 qa6 6 := trC 0x2441c114218310818518638c30928a38b z111 (by decide +kernel)
lemma z655 : V 1014720 393408 qa6 6 := trC 0x2442031811c23883472c53064cc48b40944a z533 (by decide +kernel)
lemma z656 : V 777975 165090 qa6 8 := trC 0x24824518638c30938a39008d04e00f4c4441402443 z113 (by decide +kernel)
lemma z657 : V 3003 49 qa0 4 := trC 0x1c31411022c92472c80c6104 z99 (by decide +kernel)
lemma z658 : V 61695 24625 qa0 6 := trC 0x1c71450cb08c04900a3c3384341302 z523 (by decide +kernel)
lemma z659 : V 65520 24624 qa0 6 := trC 0x1c41831011422c82872052463cc38b30934a z533 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z660 : V 65535 24625 qa0 8 := prove_submatASV (Q:=24625) (M:=65535) (A:=qa0) (K:=8) (target:=24625) (ngoal:=40910) (m60:=qn19) (guard:=8521760) (binit:=8788067) (lanes:=[(3003,5),(61695,7),(48059,7),(65520,7)]) (by decide +kernel) (bc z657 (bc z658 (bc z107 (bc z659 ball_nil)))) (by decide +kernel)
lemma z661 : V 1014750 393410 qa6 8 := trC 0x24820724620538c34b30a3893843833823814d048f44e40d z660 (by decide +kernel)
def tc662:TreeB:=(.branch 1120 (.branch 560 (.branch 280 (.branch 120 (.branch 40 (.leaf (3681,4,[1,1057,2112,3072])) (.branch 80 (.leaf (328000,3,[65600,327680])) (.leaf (20083,5,[19,1057,2114,19475])))) (.branch 200 (.branch 160 (.leaf (5793,4,[1,1057,4224,5120])) (.leaf (3683,4,[3,608,1057,2114,3072]))) (.branch 240 (.leaf (98403,4,[3,65602,98304])) (.leaf (885601,6,[1,32801,65600,262401,884736]))))) (.branch 400 (.branch 320 (.leaf (609,3,[1,33,545])) (.branch 360 (.leaf (885601,6,[1,32801,65600,262400,884736])) (.leaf (196806,4,[6,65602,196608])))) (.branch 480 (.branch 440 (.leaf (885627,6,[32801,65602,65627,262408,884736])) (.leaf (660160,3,[704,135296,655424,659456]))) (.branch 520 (.leaf (24288,4,[2112,4224,5280,23552])) (.leaf (20083,5,[1057,2114,19456,19475])))))) (.branch 840 (.branch 680 (.branch 600 (.leaf (24311,6,[23,1057,2114,4247,23552])) (.branch 640 (.leaf (328000,3,[262400,327680])) (.leaf (885627,6,[27,891,32801,65602,262408])))) (.branch 760 (.branch 720 (.leaf (1014720,6,[67648,135296,293120,983040])) (.leaf (4800,3,[4096,4224,4736]))) (.branch 800 (.leaf (984030,6,[30,65602,131230,262408,983040])) (.leaf (196806,4,[6,131204,196608,196674]))))) (.branch 960 (.branch 880 (.leaf (24311,5,[759,1057,2114,2135,4228])) (.branch 920 (.leaf (24311,6,[23,1079,2114,4228,23552])) (.leaf (852826,5,[26,65602,262408,851994])))) (.branch 1040 (.branch 1000 (.leaf (623219,5,[32801,65602,622592,622611])) (.leaf (201408,4,[65600,135296,196608,200704]))) (.branch 1080 (.leaf (24311,6,[1057,2114,2135,4228,23552])) (.leaf (885600,5,[65600,262400,295200,884736]))))))) (.branch 1680 (.branch 1400 (.branch 1240 (.branch 1160 (.leaf (3171,4,[3,2114,3072])) (.branch 1200 (.leaf (885627,6,[27,32801,262408,820025,884736])) (.leaf (24311,6,[23,1057,4228,23552,23618])))) (.branch 1320 (.branch 1280 (.leaf (673,3,[1,33,545])) (.leaf (660160,4,[4096,135296,655360,655424]))) (.branch 1360 (.leaf (24311,6,[23,2114,4228,5285,23552])) (.leaf (921984,4,[135296,262400,917504,921600]))))) (.branch 1520 (.branch 1440 (.leaf (980925,6,[957,33825,135300,270621,950272])) (.branch 1480 (.leaf (2752,3,[2048,2112,2624])) (.leaf (660160,4,[4096,135296,655424,659456])))) (.branch 1600 (.branch 1560 (.leaf (929920,3,[135296,270464,917504])) (.leaf (3075,3,[3,2050]))) (.branch 1640 (.leaf (24311,6,[23,1057,4228,22197,23552])) (.leaf (984000,5,[65600,262400,393600,983040])))))) (.branch 1960 (.branch 1800 (.branch 1720 (.leaf (885600,5,[65600,262400,852800,884736])) (.branch 1760 (.leaf (984006,7,[6,65602,196806,262400,983040])) (.leaf (197318,4,[6,704,65602,131204,196608])))) (.branch 1880 (.branch 1840 (.leaf (3171,4,[3,1057,3072])) (.leaf (913275,7,[27,33825,67650,290056,884736]))) (.branch 1920 (.leaf (987968,6,[4096,65600,135168,262400,987136])) (.leaf (1014720,6,[30720,135296,270592,947072,983040]))))) (.branch 2080 (.branch 2000 (.leaf (24311,6,[23,1057,2114,23552,23684])) (.branch 2040 (.leaf (983492,6,[65600,65604,196804,262400,983040])) (.leaf (885627,6,[27,32801,65602,623219,884736])))) (.branch 2160 (.branch 2120 (.leaf (984030,6,[65602,131204,328030,983040])) (.leaf (24311,5,[1057,2114,4247,23552,24288]))) (.branch 2200 (.leaf (913275,7,[33825,67650,290056,290075,884736])) (.leaf (201412,5,[4,708,65600,135300,196672]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc662:treeOK qn0 427234 tc662=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z662 : V qn0 427234 qa6 10 := prove_submatASVX (Q:=427234) (M:=qn0) (A:=qa6) (K:=10) (target:=427234) (ngoal:=621341) (m60:=qn24) (guard:=8521760) (binit:=8788195) (lanes:=[(24311,7),(1014720,7),(777975,9),(1014750,9)]) (speedPick (marker5 tc662) oc662) (by decide +kernel) (bc z654 (bc z655 (bc z656 (bc z661 ball_nil)))) (by decide +kernel)
lemma z663 : V 528222175 218366402 qa26 10 := trC 0x28a28928828728658f54e50d4cc48b7146d3692651610 z662 (by decide +kernel)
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
namespace Layer664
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
lemma joinTree {t u:TreeB} {a:Nat} (x:treeOK qn2 qn3 t=true) (y:treeOK qn2 qn3 u=true):
 treeOK qn2 qn3 (.branch a t u)=true:=by rw [treeOK,x,y];rfl
def stg0:TreeB:=(.branch 93 (.branch 31 (.leaf (150788,4,[4,16644,133120,147456])) (.branch 62 (.leaf (100663686,4,[6,33554562,100663296])) (.leaf (1312065,4,[1,262209,1048832,1310720])))) (.branch 155 (.branch 124 (.leaf (167772800,3,[33554560,167772160])) (.leaf (13847808,5,[1065216,8521728,13631488,13844480]))) (.branch 186 (.leaf (9054336,4,[139264,532608,8912896])) (.leaf (786627,4,[3,524418,786432])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg0:treeOK qn2 qn3 stg0=true:=by decide +kernel
def stg7:TreeB:=(.branch 341 (.branch 279 (.branch 248 (.leaf (671221760,3,[134348800,671088640])) (.leaf (822086769,5,[16777281,536872992,822083584,822083633]))) (.branch 310 (.leaf (203889,5,[49,4161,133152,200753])) (.leaf (3332,3,[4,260,1284])))) (.branch 403 (.branch 372 (.leaf (1006636860,6,[60,67109124,134218248,536872992, qn5])) (.leaf (939757056,5,[229376,232960,134251008,537004032]))) (.branch 434 (.leaf (6030807,6,[23,262209,524418,1048836,6029312])) (.leaf (4981971,5,[262209,524418,4980736,4980755])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg7:treeOK qn2 qn3 stg7=true:=by decide +kernel
def stg15:TreeB:=(.branch 589 (.branch 527 (.branch 496 (.leaf (956305017,6,[16777281,134218297,536872992,956301312])) (.leaf (1199360,4,[133120,147456,1048576,1065216]))) (.branch 558 (.leaf (203889,5,[4161,133152,200704,200753])) (.leaf (33557632,3,[1152,33554432,33554560])))) (.branch 651 (.branch 620 (.leaf (168296576,3,[134742016,167772160])) (.leaf (956538489,7,[57,16781377,134451720,537004064,956301312]))) (.branch 682 (.leaf (167813120,3,[33562624,167772160])) (.leaf (138305,4,[1,4161,133120,135168])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg15:treeOK qn2 qn3 stg15=true:=by decide +kernel
def stg23:TreeB:=(.branch 837 (.branch 775 (.branch 744 (.leaf (886050100,6,[52,3380,68157700,545261600,872415232])) (.leaf (956304993,6,[3648,16777281,134218240,536872992,956301312]))) (.branch 806 (.leaf (12983393,6,[266305,8521760,12845056,12845089,12980224])) (.leaf (666752,4,[133120,139264,524288,532608])))) (.branch 899 (.branch 868 (.leaf (1360,3,[80,272])) (.leaf (525574,4,[6,524288,524290,524548]))) (.branch 930 (.leaf (212211,6,[51,4161,133152,203889,208896])) (.leaf (9054336,4,[139264,8521728,8912896])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg23:treeOK qn2 qn3 stg23=true:=by decide +kernel
def stg31:TreeB:=(.branch 1085 (.branch 1023 (.branch 992 (.leaf (553649249,5,[16777281,553648128,553648160,553648161])) (.leaf (212211,5,[4161,8371,133152,209026]))) (.branch 1054 (.leaf (886050048,5,[68157696,545261568,872415232,886046720])) (.leaf (671091200,3,[536872960,671088640])))) (.branch 1147 (.branch 1116 (.leaf (956305017,6,[3705,16777281,134218248,536872992,956301369])) (.leaf (786435,3,[524290,786432]))) (.branch 1178 (.leaf (13897077,6,[53,262209,1048836,5506389,13893632])) (.leaf (150576,5,[48,16432,133152,147504])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg31:treeOK qn2 qn3 stg31=true:=by decide +kernel
def stg39:TreeB:=(.branch 1333 (.branch 1271 (.branch 1240 (.leaf (613418240,4,[1280,68157696,603979776,612368384])) (.leaf (1007685376,6,[1048576,68157696,135266816,536872960, qn5]))) (.branch 1302 (.leaf (1006636800,5,[134218240,201327360, qn5,1006635008])) (.leaf (13048945,5,[3185,266305,8521760,12845056,12845105])))) (.branch 1395 (.branch 1364 (.leaf (167772800,3,[640,33554560])) (.leaf (1020267264,6,[13631488,68157696,134218240,545261568, qn5]))) (.branch 1426 (.leaf (102236550,5,[6,34078850,100663296,102236160])) (.leaf (855641331,6,[51,16777281,33554562,855638146,855640096])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg39:treeOK qn2 qn3 stg39=true:=by decide +kernel
def stg47:TreeB:=(.branch 1581 (.branch 1519 (.branch 1488 (.leaf (905973174,6,[54,1430,33554562,67109124,905969664])) (.leaf (4981971,5,[19,262209,524418,4980755]))) (.branch 1550 (.leaf (6029591,5,[262145,524290,6029312,6029335])) (.leaf (4981971,5,[262209,524418,4980736,4980883])))) (.branch 1643 (.branch 1612 (.leaf (212211,6,[4161,8371,133152,209026])) (.leaf (553650273,4,[33,536872992,553648128]))) (.branch 1674 (.leaf (503318406,7,[6,33554562,100663686,134218240,503316480])) (.leaf (1006636800,5,[134218240,201327360,536872960, qn5])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg47:treeOK qn2 qn3 stg47=true:=by decide +kernel
def stg55:TreeB:=(.branch 1829 (.branch 1767 (.branch 1736 (.leaf (1006882620,7,[67125508,134464008,134464060,537004064, qn5])) (.leaf (13847808,5,[212992,1065216,8521728,13844480]))) (.branch 1798 (.leaf (167813120,3,[134250496,167772160])) (.leaf (6030807,6,[1495,262209,524418,1048836,6029335])))) (.branch 1891 (.branch 1860 (.leaf (13847860,6,[52,216372,1065220,8521760,13844480])) (.leaf (1345,3,[1,65,1088]))) (.branch 1922 (.leaf (1006636804,6,[4,67109124,134218244,536872960, qn5])) (.leaf (872418612,4,[1280,67109124,872415232,872417312])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg55:treeOK qn2 qn3 stg55=true:=by decide +kernel
def stg63:TreeB:=(.branch 2077 (.branch 2015 (.branch 1984 (.leaf (1022611200,7,[15728640,68174080,136561152,545392640, qn5])) (.leaf (939757056,4,[232960,134447616,537004032]))) (.branch 2046 (.leaf (168370176,4,[34086912,134742016,167772160])) (.leaf (1836487,6,[1472,262209,524418,1048836,1835008])))) (.branch 2139 (.branch 2108 (.leaf (613420288,5,[9437184,68157696,612370432,613416960])) (.leaf (12733440,5,[8521728,12582912,12599296,12730368]))) (.branch 2170 (.leaf (1006882620,7,[67125508,134464008,537004064, qn5,1006633020])) (.leaf (167772864,5,[33554560,167772160,167772800])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg63:treeOK qn2 qn3 stg63=true:=by decide +kernel
def stg71:TreeB:=(.branch 2325 (.branch 2263 (.branch 2232 (.leaf (613418240,5,[68157696,603979776,612368384,613416960])) (.leaf (1006882620,7,[67125508,134251068,134464060,537004064, qn5]))) (.branch 2294 (.leaf (4457539,5,[262209,4456448,4456450,4456451])) (.leaf (6030807,6,[23,262209,524418,6029312,6029572])))) (.branch 2387 (.branch 2356 (.leaf (6030807,6,[23,262209,1048836,6029312,6029442])) (.leaf (971244089,5,[17039361,136315449,545259552,956301312,958399033]))) (.branch 2418 (.leaf (704645760,5,[33554560,167772800,704643072])) (.leaf (9052160,3,[532480,663552,8912896])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg71:treeOK qn2 qn3 stg71=true:=by decide +kernel
def stg79:TreeB:=(.branch 2573 (.branch 2511 (.branch 2480 (.leaf (786499,5,[524290,786432,786435])) (.leaf (956538489,7,[233472,237177,16781377,134251065,537004064]))) (.branch 2542 (.leaf (537398400,5,[524288,525440,537395328])) (.leaf (1836375,7,[262209,524290,1048836,1835008,1835031])))) (.branch 2635 (.branch 2604 (.leaf (920128896,6,[5768576,14155776,34078848,68157696,905969664])) (.leaf (10119552,6,[155648,532608,9054336,9961472]))) (.branch 2666 (.leaf (13578291,7,[266241,532482,8519712,13369344,13369395])) (.leaf (12725248,5,[8521728,12582912,12591104,12722176])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg79:treeOK qn2 qn3 stg79=true:=by decide +kernel
def stg87:TreeB:=(.branch 2821 (.branch 2759 (.branch 2728 (.leaf (6030807,6,[262209,524418,524439,1048836,6029312])) (.leaf (14380416,6,[221184,1065216,8521728,13847808,14155776]))) (.branch 2790 (.leaf (146497,5,[4161,8193,8193,141312,143360])) (.leaf (6030807,5,[23,1495,262209,524418,1048836])))) (.branch 2883 (.branch 2852 (.leaf (14421440,6,[786624,1048832,8915072,14417920])) (.leaf (671221760,3,[133120,134348800]))) (.branch 2914 (.leaf (1006636860,6,[60,67109124,536872992,872418612, qn5])) (.leaf (5506389,4,[21,262209,1048853,5505024])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg87:treeOK qn2 qn3 stg87=true:=by decide +kernel
def stg95:TreeB:=(.branch 3069 (.branch 3007 (.branch 2976 (.leaf (503439902,5,[33562626,67125252,134251038,503316480,503349790])) (.leaf (537013248,4,[139264,536870912,536879104,537004032]))) (.branch 3038 (.leaf (1006636800,5,[134218240,536872960,805309440, qn5])) (.leaf (100663686,4,[6,67109124,100663296])))) (.branch 3131 (.branch 3100 (.leaf (956304993,6,[16777281,134218273,536872992,956301312,956301857])) (.leaf (1006636860,6,[60,67109180,134218248,536872992, qn5]))) (.branch 3162 (.leaf (1006636860,7,[67109124,134218248,536872992, qn5,1006633020])) (.leaf (167773056,5,[33554560,167772160,167772800])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg95:treeOK qn2 qn3 stg95=true:=by decide +kernel
def stg103:TreeB:=(.branch 3317 (.branch 3255 (.branch 3224 (.leaf (956305017,5,[16777281,536872992,822086720,956301312])) (.leaf (14380416,6,[221184,532608,8521728,14164096,14172416]))) (.branch 3286 (.leaf (220533,6,[4213,16693,133152,217088])) (.leaf (956538489,7,[57,16781377,537004064,822086769,956301312])))) (.branch 3379 (.branch 3348 (.leaf (536874276,4,[36,260,536870912,536872992])) (.leaf (6030807,6,[23,262209,1048836,5506389,6029312]))) (.branch 3410 (.leaf (1006882620,7,[60,249660,67125508,134464008,537004064])) (.leaf (167772800,3,[134218240,167772160])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg103:treeOK qn2 qn3 stg103=true:=by decide +kernel
def stg111:TreeB:=(.branch 3565 (.branch 3503 (.branch 3472 (.leaf (6030807,6,[262209,524418,6029335,6029572])) (.leaf (14114112,5,[217088,1065216,1331520,8521728,13893632]))) (.branch 3534 (.leaf (9054208,5,[532480,8912896,9052160])) (.leaf (973319808,6,[241280,33562752,134251008,537004032,973316096])))) (.branch 3627 (.branch 3596 (.leaf (503439360,5,[33562624,134250496,201375744,503316480])) (.leaf (6030807,6,[262209,524439,1048836,5506389,6029312]))) (.branch 3658 (.leaf (14159286,5,[54,1573254,8915106,14155776])) (.leaf (234881926,6,[6,33554562,100663686,234881024])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg111:treeOK qn2 qn3 stg111=true:=by decide +kernel
def stg119:TreeB:=(.branch 3813 (.branch 3751 (.branch 3720 (.leaf (14110773,7,[53,266241,1064964,8519712,13893632])) (.leaf (704817792,6,[172032,33562752,570566784,704643072]))) (.branch 3782 (.leaf (1022365440,7,[15728640,68157696,136315392,545261568,1022361600])) (.leaf (939757056,4,[134447616,537004032,939524096])))) (.branch 3875 (.branch 3844 (.leaf (453095424,5,[33562624,134250496,151031808,452984832])) (.leaf (613420308,6,[1049856,9437184,68157700,603979776,612370432]))) (.branch 3906 (.leaf (973319808,6,[237568,33562752,134251008,537004032,973078528])) (.leaf (855850227,6,[51,16781377,33562754,855771168,855846912])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg119:treeOK qn2 qn3 stg119=true:=by decide +kernel
def tc664:TreeB:=(.branch 1953 (.branch 961 (.branch 465 (.branch 217 stg0 stg7) (.branch 713 stg15 stg23)) (.branch 1457 (.branch 1209 stg31 stg39) (.branch 1705 stg47 stg55))) (.branch 2945 (.branch 2449 (.branch 2201 stg63 stg71) (.branch 2697 stg79 stg87)) (.branch 3441 (.branch 3193 stg95 stg103) (.branch 3689 stg111 stg119))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc664:treeOK qn2 qn3 tc664=true:=(joinTree (a:=1953) (joinTree (a:=961) (joinTree (a:=465) (joinTree (a:=217) ostg0 ostg7) (joinTree (a:=713) ostg15 ostg23)) (joinTree (a:=1457) (joinTree (a:=1209) ostg31 ostg39) (joinTree (a:=1705) ostg47 ostg55))) (joinTree (a:=2945) (joinTree (a:=2449) (joinTree (a:=2201) ostg63 ostg71) (joinTree (a:=2697) ostg79 ostg87)) (joinTree (a:=3441) (joinTree (a:=3193) ostg95 ostg103) (joinTree (a:=3689) ostg111 ostg119))))
abbrev coreR : List St := (((mkInpwA qn2 qn3 [(1039654781,11),(1057226751,11),(14646775,10),(920350080,9),(937393655,12),(1056698240,11),(1005567739,12),(528222175,11)] qa26).sublists.filter (okRoot qn26 qn12 151838394562722 13)).map (fun l=>⟨0,Nat.sub 151838394562722 (sumC l),l⟩))
abbrev kidsR := coreR.flatMap (kidsL qn2 qn26 qn12 12)
abbrev funR (i:Nat) (z:St):Bool:= !vetoF (speedB tc664 (marker5 tc664)) qn2 qn3 846956061 qn26 qn12 i z.ls z.pz z.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece0:((kidsR.drop 0).take 1).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece1:((kidsR.drop 1).take 1).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece2:((kidsR.drop 2).take 1).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece3:((kidsR.drop 3).take 1).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece4:((kidsR.drop 4).take 1).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece5:((kidsR.drop 5).take 1).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece6:((kidsR.drop 6).take 1).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece7:((kidsR.drop 7).take 1).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece8:((kidsR.drop 8).take 3).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece11:((kidsR.drop 11).take 2).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece13:((kidsR.drop 13).take 1).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece14:((kidsR.drop 14).take 1).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece15:((kidsR.drop 15).take 1).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece16:((kidsR.drop 16).take 2).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece18:((kidsR.drop 18).take 1).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece19:((kidsR.drop 19).take 1).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece20:((kidsR.drop 20).take 1).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece21:(kidsR.drop 21).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wholer:coreR.all (funR 13)=true:=expandV (speedB tc664 (marker5 tc664)) qn2 qn3 846956061 qn26 qn12 10 coreR (by decide +kernel) (glueSlice (xs:=kidsR) (p:=funR 12) (d:=0) piece0 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=1) piece1 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=2) piece2 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=3) piece3 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=4) piece4 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=5) piece5 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=6) piece6 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=7) piece7 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=8) piece8 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=11) piece11 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=13) piece13 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=14) piece14 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=15) piece15 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=16) piece16 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=18) piece18 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=19) piece19 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=20) piece20 piece21)))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z664 : V qn2 qn3 qa26 13 := prove_submatASVX (Q:=qn3) (M:=qn2) (A:=qa26) (K:=13) (target:=qn3) (ngoal:=846956061) (m60:=qn26) (guard:=qn12) (binit:=151838394562722) (lanes:=[(1039654781,11),(1057226751,11),(14646775,10),(920350080,9),(937393655,12),(1056698240,11),(1005567739,12),(528222175,11)]) (speedPick (marker5 tc664) oc664) (by decide +kernel) (bc z617 (bc z625 (bc z626 (bc z627 (bc z628 (bc z644 (bc z653 (bc z663 ball_nil)))))))) wholer
end Layer664
open Layer664
lemma z665 : V 67662512127 qn17 (inpA 3053) 13 := trC 0x89d85c81b7da7998de z664 (by decide +kernel)
lemma sol3053 : root 3053 := killP (Ms:=67662512127) (Ks:=13) (by decide +kernel) z665
lemma z666 : V 53469 20632 qa0 6 := trC 0x1c63c90c31853880c2184307 z30 (by decide +kernel)
lemma z667 : V 48059 14776 qa0 7 := trC 0x1c63c90c31c534824b3443073ca z74 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z668 : V 65535 31160 qa0 9 := prove_submatASV (Q:=31160) (M:=65535) (A:=qa0) (K:=9) (target:=31160) (ngoal:=34375) (m60:=qn6) (guard:=8521760) (binit:=8792226) (lanes:=[(53469,7),(57582,7),(61152,7),(48059,8)]) (by decide +kernel) (bc z666 (bc z31 (bc z32 (bc z667 ball_nil)))) (by decide +kernel)
lemma z669 : V 980925 444080 qa6 9 := trC 0x2484d010438c20748f10334b24644e10230a3054cd449 z668 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z670 : V qn0 444146 qa6 10 := prove_submatASV (Q:=444146) (M:=qn0) (A:=qa6) (K:=10) (target:=444146) (ngoal:=604429) (m60:=qn11) (guard:=32) (binit:=32) (lanes:=[(980925,10)]) (by decide +kernel) (bc z669 ball_nil) (by decide +kernel)
lemma z671 : V 33522687 14189298 qa5 10 := trC 0x4cf48e44d40c3cb6145d3592551510 z670 (by decide +kernel)
lemma z672 : V 777975 564978 qa6 9 := trC 0x2482471452462444d044f4cd40e44c4cb4c944a z79 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z673 : V qn0 564978 qa6 10 := prove_submatASV (Q:=564978) (M:=qn0) (A:=qa6) (K:=10) (target:=564978) (ngoal:=483597) (m60:=qn11) (guard:=32) (binit:=32) (lanes:=[(777975,10)]) (by decide +kernel) (bc z672 ball_nil) (by decide +kernel)
lemma z674 : V qn0 564978 qa5 10 := trC 0x0 z673 (by decide +kernel)
lemma z675 : V 61166 25256 qa0 8 := trC 0x1c52c83cb0c21863c938c18424734a341 z570 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z676 : V 65535 25529 qa0 9 := prove_submatASV (Q:=25529) (M:=65535) (A:=qa0) (K:=9) (target:=25529) (ngoal:=40006) (m60:=qn6) (guard:=32) (binit:=32) (lanes:=[(61166,9)]) (by decide +kernel) (bc z675 ball_nil) (by decide +kernel)
lemma z677 : V 31488990 12589778 qa5 9 := trC 0x24838c61010420734b5cf1032055c954d04124654a58e5c2 z676 (by decide +kernel)
lemma z678 : V 61166 26666 qa8 8 := trC 0xc53cb2c208618938c3c33843c734a341 z570 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z679 : V 65535 31035 qa8 9 := prove_submatASV (Q:=31035) (M:=65535) (A:=qa8) (K:=9) (target:=31035) (ngoal:=34500) (m60:=qn21) (guard:=32) (binit:=32) (lanes:=[(61166,9)]) (by decide +kernel) (bc z678 ball_nil) (by decide +kernel)
lemma z680 : V 31389600 14194336 qa5 9 := trC 0x2443886104cc2033475cf48b5c230658e44a30148550d609 z679 (by decide +kernel)
lemma z681 : V 28340091 9440882 qa5 9 := trC 0x24838c61010420734b5cf1032055c954d04134a50e z676 (by decide +kernel)
lemma z682 : V 61166 18542 qa8 8 := trC 0xc63c91cc1c30453480cb24234438738a341 z45 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z683 : V 65535 22911 qa8 9 := prove_submatASV (Q:=22911) (M:=65535) (A:=qa8) (K:=9) (target:=22911) (ngoal:=42624) (m60:=qn19) (guard:=32) (binit:=32) (lanes:=[(61166,9)]) (by decide +kernel) (bc z682 ball_nil) (by decide +kernel)
lemma z684 : V 24895200 5807840 qa5 9 := trC 0x2441821c31414cc40a44b3c961054e58f50d5884c6507445 z683 (by decide +kernel)
lemma z685 : V 56797 23000 qa0 7 := trC 0x1c63c90c31853880c21843073ca z74 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z686 : V 65535 23034 qa0 8 := prove_submatASV (Q:=23034) (M:=65535) (A:=qa0) (K:=8) (target:=23034) (ngoal:=42501) (m60:=qn21) (guard:=32) (binit:=32) (lanes:=[(56797,8)]) (by decide +kernel) (bc z685 ball_nil) (by decide +kernel)
lemma z687 : V 24871671 5800690 qa5 8 := trC 0x2482472462454cc44b40a3c940461058f54e50d z686 (by decide +kernel)
lemma z688 : V 22708896 5800608 qa5 5 := trC 0x2441c54c74483c9601582503 z598 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z689 : V 511 252 qa7 5 := prove_submatASV (Q:=252) (M:=511) (A:=qa7) (K:=5) (target:=252) (ngoal:=259) (m60:=262143) (guard:=32) (binit:=32) (lanes:=[(365,5)]) (by decide +kernel) (bc z29 ball_nil) (by decide +kernel)
lemma z690 : V 22020789 5243568 qa5 5 := trC 0x2462441c51c31c2609507588 z689 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z691 : V 33554431 14196466 qa5 12 := prove_submatASV (Q:=14196466) (M:=33554431) (A:=qa5) (K:=12) (target:=14196466) (ngoal:=19357965) (m60:=qn28) (guard:=9150170671482912) (binit:=10865617150814305) (lanes:=[(33522687,11),(qn0,11),(31488990,10),(31389600,10),(28340091,10),(24895200,10),(24871671,9),(22708896,6),(22020789,6)]) (by decide +kernel) (bc z671 (bc z674 (bc z677 (bc z680 (bc z681 (bc z684 (bc z687 (bc z688 (bc z690 ball_nil))))))))) (by decide +kernel)
lemma z692 : V 50478382063 qn17 (inpA 2029) 12 := trC 0x2ca44f8d95d41452c93ce8585531c73cc7d68513c844d8175123c650b7957d0 z691 (by decide +kernel)
lemma sol2029 : root 2029 := killP (Ms:=50478382063) (Ks:=12) (by decide +kernel) z692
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
end PEqualNP.Outside.V_meta_125436__k14_aux
namespace PEqualNP.Outside.V_meta_125436__k14_aux
namespace Wit
open PEqualNP.CircuitLowerBounds
def wit:Circuit:=⟨[⟨.or,[10,9]⟩,⟨.or,[8,5]⟩,⟨.and,[9,13]⟩,⟨.or,[3,7]⟩,⟨.or,[13,15]⟩,⟨.or,[7,1]⟩,⟨.or,[13,6]⟩,⟨.and,[17,18]⟩,⟨.or,[19,12]⟩,⟨.or,[11,4]⟩,⟨.and,[21,16]⟩,⟨.or,[22,20]⟩,⟨.not,[23]⟩,⟨.or,[24,14]⟩],25⟩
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
 PEqualNP.Represents.Represents (fun (i j:Fin 6) => Nat.testBit 14514288807 (6 * i.val+j.val)) C):=by
 exact ⟨wit,legal,earlier,by decide,by decide +kernel⟩
end
end PEqualNP.Outside.V_meta_125436__k14_aux
theorem PEqualNP.Outside.V_meta_125436__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14514288807 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14514288807 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_125436__k14_aux.upper14, ?_⟩
  intro C hf rb hr
  exact PEqualNP.Outside.V_meta_125436__k14_aux.lower PEqualNP.Outside.V_meta_125436__k14_aux.all13 C hf rb hr
