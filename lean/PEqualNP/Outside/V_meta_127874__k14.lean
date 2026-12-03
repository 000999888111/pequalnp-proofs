import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127874__k14_aux
namespace A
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
-- Gate masks need not be forced until a surviving branch inspects them.
def st (n : ℕ) (f : ℕ → Bool) : Bool := f n
def stT {α : Type} (n : ℕ) (f : ℕ → α) : α := f n
theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := rfl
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
def NM : ℕ := 64
def CELL_FULL : ℕ := 18446744073709551615
def TARGET_FULL : ℕ := 12655339255444607317
lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]
def allCells : List Nat := List.range 64
def point (p : Nat) : Fin 6 → Bool := fun i => p.testBit i.val
def oneRow (p : Nat) : List Bool := List.ofFn (point p)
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
lemma hGOAL_eq : enc (allCells.map (fun p => (12655339255444607317 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (point p)))) = TARGET_FULL := by decide +kernel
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
end CircP
end A
namespace A
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem refute_core {K : Nat} (main_refute : SubRefute CELL_FULL K) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ K)
    (hrep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (12655339255444607317 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) : False := by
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
    apply List.map_congr_left; intro p _; exact hrep (point p)
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 6 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb
theorem lower {K : Nat} (h : SubRefute CELL_FULL K) (C : Circuit) (hf : FanInTwo C)
    (hr : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (12655339255444607317 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) : K+1 ≤ C.size := by
  by_contra! hlt
  exact refute_core h C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end A
namespace A.Bank
def avM (stock : List ℕ) (M : ℕ) : Finset ℕ := (stock.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefute (stock : List ℕ) (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM stock M)
def mkInpw (stock : List ℕ) (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (stock.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)
def checkNode (stock : List ℕ) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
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
  stock.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (stock.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_submat {stock : List ℕ} {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode stock M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute stock p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute stock M K := by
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
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM stock p.1) := by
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
  have hinv_l : LaneInv (avM stock) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avM stock (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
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
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
def runNode (stock : List ℕ) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let inpw := mkInpw stock M target lanes
  checkNode stock M target ngoal m60 guard binit K lanes inpw &&
  ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
    (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws)
theorem prove_node {stock : List ℕ} {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    (hL : ∀ p ∈ lanes, SubRefute stock p.1 (p.2 - 1))
    (h : runNode stock M target ngoal m60 guard binit K lanes = true) : SubRefute stock M K := by
  unfold runNode at h
  simp only [Bool.and_eq_true] at h
  exact prove_submat h.1 hL h.2
end A.Bank
namespace A
namespace Supports
structure Claim where
  mask : Nat
  stock : List Nat
  budget : Nat
  deriving Inhabited
def Valid (c : Claim) : Prop := Bank.SubRefute c.stock c.mask c.budget
def compatible (c : Claim) (w : Nat) := inAvailM c.mask (Bank.avM c.stock c.mask) (w &&& c.mask)
instance (c : Claim) (w : Nat) : Decidable (compatible c w) := by unfold compatible inAvailM; infer_instance
def fits (M T K : Nat) (ws : List Nat) (c : Claim) : Bool := decide (
  c.mask &&& M = c.mask ∧ T &&& c.mask = TARGET_FULL &&& c.mask ∧
  T &&& c.mask ≠ 0 ∧ T &&& c.mask ≠ c.mask ∧
  (∀ w ∈ ws, compatible c w) ∧ K ≤ c.budget + (ws.toFinset.filter (isFlatOn c.mask · = true)).card)
theorem denied {M T K : Nat} {ws : List Nat} {c : Claim} (ok : fits M T K ws c = true)
    (valid : Valid c) {zs : List Nat} (len : zs.length ≤ K)
    (tr : liveTrace (bopM M) (uopM M) T zs ws.toFinset) : False := by
  have ⟨sm,eq,p0,p1,co,sz⟩ := of_decide_eq_true ok
  obtain ⟨n,hn,bu⟩ := liveTrace_proj_submat sm p0 p1 zs _ (Bank.avM c.stock c.mask) tr
    (fun w hw => co _ (List.mem_toFinset.mp hw))
  rw [eq] at bu
  exact valid (build_mono bu (by omega))
def badPair (M T : Nat) (ws : List Nat) (p n : Nat) : Bool :=
  M.testBit p && M.testBit n && (T.testBit p != T.testBit n) && ws.all (fun w => w.testBit p == w.testBit n)
def flatCount874 (m : Nat) : List Nat → Nat
  | [] => 0
  | w :: ws => if isFlatOn m w then (flatCount874 m ws).succ else flatCount874 m ws
theorem flatCount874_spec (m : Nat) (ws : List Nat) (nd : ws.Nodup) :
    flatCount874 m ws = (ws.toFinset.filter (isFlatOn m · = true)).card := by
  induction ws with
  | nil => simp [flatCount874]
  | cons w ws ih =>
    obtain ⟨hm,ht⟩ := List.nodup_cons.mp nd
    cases hw : isFlatOn m w <;> simp [flatCount874,hw,ih ht,Finset.filter_insert,hm]
def fits874 (M T K : Nat) (ws : List Nat) (c : Claim) : Bool :=
  let m := c.mask
  let t := T &&& m
  let stock := c.stock.map (· &&& m)
  (m &&& M == m) && (t == TARGET_FULL &&& m) && (t != 0) && (t != m) &&
    ws.all (fun w => let x := w &&& m; (x == 0) || (x == m) || stock.contains x) &&
    decide (K ≤ c.budget + flatCount874 m ws)
theorem fits874_eq (M T K : Nat) (ws : List Nat) (c : Claim) (nd : ws.Nodup) :
    fits874 M T K ws c = fits M T K ws c := by
  apply Bool.eq_iff_iff.mpr
  simp [fits874,fits,flatCount874_spec _ _ nd,compatible,inAvailM,Bank.avM]
  constructor
  · rintro ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩
    refine ⟨a,b,c,d,?_,f⟩
    intro w hw
    specialize e w hw
    tauto
  · rintro ⟨a,b,c,d,e,f⟩
    refine ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,?_⟩,f⟩
    intro w hw
    specialize e w hw
    tauto
end Supports
end A
namespace A.Tree
open Supports
inductive Plan where
 | bad (p n : Nat)
 | cut (i : Nat)
 | branch (off on_ : Plan)
def check (M T K : Nat) (cuts : List Claim) : Plan → List Nat → List Nat → Bool
 | .bad p n, lo, rem => badPair M T (lo ++ rem) p n
 | .cut i, lo, [] => if h : i < cuts.length then fits M T K lo cuts[i] else false
 | .branch off on_, lo, w :: rem => check M T K cuts off lo rem && check M T K cuts on_ (w :: lo) rem
 | _, _, _ => false
theorem sound {M T K : Nat} {cuts : List Claim} (hv : ∀ c ∈ cuts, Valid c) (p : Plan) (lo rem : List Nat)
  (ok : check M T K cuts p lo rem = true) {s : Finset Nat} (hle : lo.toFinset ⊆ s) (hhi : s ⊆ (lo ++ rem).toFinset)
  {zs : List Nat} (len : zs.length ≤ K) (tr : liveTrace (bopM M) (uopM M) T zs s) : False := by
  induction p generalizing lo rem with
  | bad p n =>
    simp only [check,badPair,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨hp,hn⟩,ne⟩,re⟩ := ok
    obtain ⟨w,hw,sep⟩ := liveTrace_separates (fun w : Nat => w.testBit p ≠ w.testBit n) ne
      (bopM_sep M p n) (uopM_sep M p n hp hn) tr
    exact sep (re _ (List.mem_toFinset.mp (hhi hw)))
  | cut i =>
    cases rem with
    | cons w rs => contradiction
    | nil =>
      simp only [check] at ok
      split at ok
      · have eq : lo.toFinset = s := Finset.Subset.antisymm hle (by simpa using hhi)
        rw [← eq] at tr
        exact denied ok (hv _ (List.getElem_mem _)) len tr
      · contradiction
  | branch off on_ iho ihn =>
    cases rem with
    | nil => contradiction
    | cons w rs =>
      obtain ⟨aa,bb⟩ := Bool.and_eq_true_iff.mp ok
      by_cases hw : w ∈ s
      · apply ihn (w::lo) rs bb
        · simpa [Finset.insert_subset_iff] using And.intro hw hle
        · simpa [List.toFinset_append, Finset.union_comm,Finset.union_left_comm,Finset.union_assoc] using hhi
      · apply iho lo rs aa hle
        intro u hu
        have hh := hhi hu
        simp only [List.mem_toFinset,List.mem_append,List.mem_cons] at hh ⊢
        rcases hh with h|h|h
        · exact Or.inl h
        · exact False.elim (hw (h ▸ hu))
        · exact Or.inr h
theorem close {K : Nat} {cuts : List Claim} {p : Plan} (hv : ∀ c ∈ cuts, Valid c)
    (ok : check CELL_FULL (TARGET_FULL &&& CELL_FULL) K cuts p [] INP_ALL = true)
    (cov : avM CELL_FULL ⊆ INP_ALL.toFinset) : SubRefute CELL_FULL K := by
  intro hb
  obtain ⟨zs,len,s,sub,tr⟩ := compress_trace hb
  exact sound hv p [] INP_ALL ok (by simp) (sub.trans cov) len tr
end A.Tree
namespace A.Dispatch
open Supports
def Exact (M T K : Nat) (ws : List Nat) := ∀ {zs : List Nat}, zs.length ≤ K → ¬livePor (bopM M) (uopM M) T 0 zs ws.toFinset
inductive Entry where
  | cut (c : Claim)
  | exact (stock : List Nat)
  deriving Inhabited
def Valid (M T K : Nat) : Entry → Prop
  | .cut c => Supports.Valid c
  | .exact stock => Exact M T K stock
def accepts (M T K : Nat) (ws : List Nat) : Entry → Bool
  | .cut c => fits M T K ws c
  | .exact stock => decide (ws.toFinset = stock.toFinset)
theorem leaf {M T K : Nat} {ws : List Nat} (e : Entry) (h : Valid M T K e) (ok : accepts M T K ws e = true) : Exact M T K ws := by
  intro zs len tr
  cases e with
  | cut c => exact denied ok h len (livePor_to_trace tr)
  | exact stock => apply h len; rwa [← of_decide_eq_true ok]
def check (M T K : Nat) (cs : List Entry) : Tree.Plan → List Nat → List Nat → Bool
 | .bad p n, lo, rem => badPair M T (lo ++ rem) p n
 | .cut i, lo, [] => if h : i < cs.length then accepts M T K lo cs[i] else false
 | .branch off on_, lo, w :: rem => check M T K cs off lo rem && check M T K cs on_ (w :: lo) rem
 | _, _, _ => false
theorem sound {M T K : Nat} {cs : List Entry} (hv : ∀ c ∈ cs, Valid M T K c) (p : Tree.Plan) (lo rem : List Nat)
  (ok : check M T K cs p lo rem = true) {s : Finset Nat} (hle : lo.toFinset ⊆ s) (hhi : s ⊆ (lo ++ rem).toFinset)
  {zs : List Nat} (len : zs.length ≤ K) (tr : livePor (bopM M) (uopM M) T 0 zs s) : False := by
  induction p generalizing lo rem with
  | bad p n =>
    simp only [check,badPair,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨hp,hn⟩,ne⟩,re⟩ := ok
    obtain ⟨w,hw,sep⟩ := liveTrace_separates (fun w : Nat => w.testBit p ≠ w.testBit n) ne
      (bopM_sep M p n) (uopM_sep M p n hp hn) (livePor_to_trace tr)
    exact sep (re _ (List.mem_toFinset.mp (hhi hw)))
  | cut i =>
    cases rem with
    | cons w rs => contradiction
    | nil =>
      simp only [check] at ok
      split at ok
      · have eq : lo.toFinset = s := Finset.Subset.antisymm hle (by simpa using hhi)
        exact leaf _ (hv _ (List.getElem_mem _)) ok len (eq ▸ tr)
      · contradiction
  | branch off on_ iho ihn =>
    cases rem with
    | nil => contradiction
    | cons w rs =>
      obtain ⟨aa,bb⟩ := Bool.and_eq_true_iff.mp ok
      by_cases hw : w ∈ s
      · apply ihn (w::lo) rs bb
        · simpa [Finset.insert_subset_iff] using And.intro hw hle
        · simpa [List.toFinset_append, Finset.union_comm,Finset.union_left_comm,Finset.union_assoc] using hhi
      · apply iho lo rs aa hle
        intro u hu
        have hh := hhi hu
        simp only [List.mem_toFinset,List.mem_append,List.mem_cons] at hh ⊢
        rcases hh with h|h|h
        · exact Or.inl h
        · exact False.elim (hw (h ▸ hu))
        · exact Or.inr h
theorem close {K : Nat} {cs : List Entry} {p : Tree.Plan} (hv : ∀ c ∈ cs, Valid CELL_FULL (TARGET_FULL &&& CELL_FULL) K c)
    (ok : check CELL_FULL (TARGET_FULL &&& CELL_FULL) K cs p [] INP_ALL = true)
    (cov : avM CELL_FULL ⊆ INP_ALL.toFinset) : SubRefute CELL_FULL K := by
  intro hb
  obtain ⟨zs,len,s,sub,tr⟩ := exists_min_por hb
  exact sound hv p [] INP_ALL ok (by simp) (sub.trans cov) len tr
end A.Dispatch
namespace A.Slice
structure Cfg where
 m : Nat
 t : Nat
 ng : Nat
 f : Nat
 gd : Nat
 bi : Nat
 k : Nat
 ls : List (Nat × Nat)
def ww (w : W) := [w.tt,w.lo,w.hi,w.s0,w.s1,w.a,w.b,w.c]
theorem wordInj : Function.Injective ww := by
  rintro ⟨t,l,h,p,q,a,b,c⟩ ⟨u,v,w,x,y,g,z,r⟩ e
  simpa [ww] using e
def ss (s : St) := (s.ls,s.pz,s.ws.map ww)
theorem stInj : Function.Injective ss := by
  rintro ⟨i,j,l⟩ ⟨a,b,q⟩ h
  simp [ss] at h
  obtain ⟨rfl,rfl,h⟩ := h
  obtain rfl := List.map_injective_iff.mpr wordInj h
  rfl
def test (p : Cfg) (k : Nat) (s : St) := !noptF p.m p.t p.ng p.f p.gd k s.ls s.pz s.ws
abbrev Deny (p : Cfg) (k : Nat) (xs : List St) := xs.all (test p k) = true
theorem branch (p : Cfg) {k} (s : St) {xs : List St} (hd : Deny p (k+2) xs)
    (eq : (kidsL p.m p.f p.gd (k+2) s).map ss = xs.map ss)
    (hg : isGoalW p.t s.ws = false) : Deny p (k+3) [s] := by
  have eq' := List.map_injective_iff.mpr stInj eq
  rw [← eq'] at hd
  exact expand_refute p.m p.t p.ng p.f p.gd k [s] (by simp [hg]) (by simpa [Deny,test] using hd)
def roots (p : Cfg) (stock : List Nat) := ((Bank.mkInpw stock p.m p.t p.ls).sublists.filter (okRoot p.f p.gd p.bi p.k)).map fun l => (⟨0,p.bi-sumC l,l⟩ : St)
theorem close (p : Cfg) {stock : List Nat} {xs : List St}
    (hs : ∀ q ∈ p.ls, Bank.SubRefute stock q.1 (q.2-1)) (hd : Deny p p.k xs)
    (eq : (roots p stock).all (fun s => (xs.map ss).contains (ss s)) = true)
    (ck : Bank.checkNode stock p.m p.t p.ng p.f p.gd p.bi p.k p.ls (Bank.mkInpw stock p.m p.t p.ls) = true) :
    Bank.SubRefute stock p.m p.k := by
  apply Bank.prove_submat ck hs
  apply List.all_eq_true.mpr
  intro s hm
  obtain ⟨j,hj,he⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp eq s hm))
  exact stInj he ▸ List.all_eq_true.mp hd j hj
end A.Slice
namespace A.Bank
theorem semantic {stock : List ℕ} {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode stock M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute stock p.1 (p.2 - 1))
    (hRoots : ∀ l ∈ inpw.sublists.filter (okRoot m60 guard binit K), ∀ zs : List Nat,
      (l.map W.tt).Nodup → (∀ w ∈ l, WWF M (mkPairs M target (List.range NM)) lanes w) →
      LaneInv (avM stock) lanes K (binit - sumC l) l →
      livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset → zs.length ≤ K → False) : SubRefute stock M K := by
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
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM stock p.1) := by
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
  have hinv_l : LaneInv (avM stock) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avM stock (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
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
  exact hRoots l hl_root zs hl_nd hwf_l hinv_l hpor' hzs_le
end A.Bank
namespace A
namespace FrontPlan
structure Chart where
  stock : List Nat
  m : Nat
  mask : Nat
  guard : Nat
  init : Nat
  lanes : List (Nat × Nat)
def tgt (c : Chart) := TARGET_FULL &&& c.m
def prs (c : Chart) := mkPairs c.m (tgt c) (List.range NM)
structure Good (c : Chart) : Prop where
  nonzero : tgt c ≠ 0
  nonfull : tgt c ≠ c.m
  f : c.mask = 2 ^ (prs c).length - 1
  g : c.guard = packedGuard c.lanes.length
  ls : ∀ p ∈ c.lanes, p.1 &&& c.m = p.1 ∧ tgt c &&& p.1 ≠ 0 ∧ tgt c &&& p.1 ≠ p.1 ∧ 1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (tgt c &&& p.1) (p.2 - 1) (Bank.avM c.stock p.1)
def Alive (c : Chart) (k : Nat) (s : St) : Prop := (s.ws.map W.tt).Nodup ∧ (∀ w ∈ s.ws, WWF c.m (prs c) c.lanes w) ∧ LaneInv (Bank.avM c.stock) c.lanes k s.pz s.ws ∧ ∃ zs : List Nat, livePor (bopM c.m) (uopM c.m) (tgt c) s.ls zs (s.ws.map W.tt).toFinset ∧ zs.length ≤ k
def common (m k : Nat) (ws : List Nat) : Bool :=
  let t := TARGET_FULL &&& m
  let f := 2 ^ (mkPairs m t (List.range NM)).length - 1
  Bank.runNode ws m t (m ^^^ t) f 0 0 k []
def probe (c : Chart) (k m : Nat) (ws : List Nat) :=
  let leaves := (ws.filter (isFlatOn m)).length
  Nat.beq (Nat.land m c.m) m && !(Nat.beq (Nat.land (tgt c) m) 0) && !(Nat.beq (Nat.land (tgt c) m) m) && common m (k-leaves) ws
theorem probe_sound {c : Chart} {k m : Nat} {s : St} (h : probe c k m (s.ws.map W.tt) = true) : ¬ Alive c k s := by
  rintro ⟨nd,_,_,zs,tr,le⟩
  simp only [probe,Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,land_eq] at h
  obtain ⟨⟨⟨sub,z⟩,u⟩,hc⟩ := h
  have np : tgt c &&& m ≠ 0 := fun q => by simp [q] at z
  have nf : tgt c &&& m ≠ m := fun q => by simp [q] at u
  let ws := s.ws.map W.tt
  have av : ∀ w ∈ ws.toFinset, inAvailM m (Bank.avM ws m) (w &&& m) := by
    intro w hw
    by_cases a : w &&& m = 0
    · exact Or.inl a
    by_cases b : w &&& m = m
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,List.mem_toFinset.mp hw,rfl⟩),a,b⟩))
  obtain ⟨j,sz,b⟩ := liveTrace_proj_submat sub np nf zs _ _ (livePor_to_trace tr) av
  have ef : (ws.toFinset.filter (fun w => isFlatOn m w = true)) = (ws.filter (isFlatOn m)).toFinset := by ext; simp
  rw [ef,List.toFinset_card_of_nodup (nd.filter _)] at sz
  have te : tgt c &&& m = TARGET_FULL &&& m := by simp [tgt,Nat.and_assoc,Nat.and_comm c.m m,sub]
  rw [te] at b
  exact Bank.prove_node ball_nil hc (build_mono b (by omega))
inductive Plan where
  | endp
  | cut (m : Nat)
  | known (p : Supports.Claim) (proof : Supports.Valid p)
  | split (ls : List Plan)
def fact (m k : Nat) (ws : List Nat) (h : common m k ws = true := by decide +kernel) : Plan :=
  .known ⟨m,ws,k⟩ (Bank.prove_node ball_nil h)
def both {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x::xs, y::ys => f x y && both f xs ys
  | _, _ => false
theorem both_ok {α β : Type} {f : α → β → Bool} {xs : List α} {ys : List β} (h : both f xs ys = true) : ∀ y ∈ ys, ∃ x ∈ xs, f x y = true := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [both]
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys =>
      obtain ⟨ab,tail⟩ := Bool.and_eq_true_iff.mp h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | mem
      · exact ⟨a,by simp,ab⟩
      · obtain ⟨x,hx,v⟩ := ih tail y mem; exact ⟨x,List.mem_cons_of_mem _ hx,v⟩
def leaf (c : Chart) (k : Nat) (s : St) := !noptF c.m (tgt c) (c.m ^^^ tgt c) c.mask c.guard k s.ls s.pz s.ws
def eval (c : Chart) : Nat → Plan → St → Bool
  | k, .endp, s => leaf c k s
  | k, .cut m, s => probe c k m (s.ws.map W.tt)
  | k, .known p _, s => Supports.fits874 c.m (tgt c) k (s.ws.map W.tt) p
  | n+3, .split xs, s => !isGoalW (tgt c) s.ws && both (eval c (n+2)) xs (kidsL c.m c.mask c.guard (n+2) s)
  | _, .split _, _ => false
theorem sound {c : Chart} (g : Good c) : ∀ (k : Nat) (x : Plan) (s : St), eval c k x s = true → ¬ Alive c k s := by
  have hp : ∀ pq ∈ prs c, c.m.testBit pq.1 = true ∧ (tgt c).testBit pq.1 = true ∧ c.m.testBit pq.2 = true ∧ (tgt c).testBit pq.2 = false := valid_mkPairs c.m (tgt c) (List.range NM)
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x s h al
    obtain ⟨nd,wf,inv,zs,tr,le⟩ := al
    cases x with
    | endp =>
      simp only [eval,leaf] at h
      rw [g.f,g.g,noptF_complete g.nonzero g.nonfull hp g.ls k s.ls s.pz zs s.ws nd wf inv tr le] at h
      contradiction
    | cut m =>
      simp only [eval] at h
      exact probe_sound (s:=s) h ⟨nd,wf,inv,zs,tr,le⟩
    | known p hP =>
      simp only [eval] at h
      rw [Supports.fits874_eq _ _ _ _ _ nd] at h
      exact Supports.denied h hP le (livePor_to_trace tr)
    | split xs =>
      cases k with
      | zero => contradiction
      | succ k => cases k with
        | zero => contradiction
        | succ k => cases k with
          | zero => contradiction
          | succ n =>
            obtain ⟨ng,ok⟩ := Bool.and_eq_true_iff.mp h
            have notg : s.ws.map W.tt ≠ [tgt c] := by
              intro one; simp [isGoalW_eq,one] at ng
            obtain ⟨child,hch,zs',le',nd',wf',inv',tr'⟩ := step_kidsL hp g.ls nd wf inv tr le notg
            rw [←g.g,←g.f] at hch
            obtain ⟨p,_,cert⟩ := both_ok ok child hch
            exact ih (n+2) (by omega) p child cert ⟨nd',wf',inv',zs',tr',le'⟩
def initial (c : Chart) (k : Nat) := ((Bank.mkInpw c.stock c.m (tgt c) c.lanes).sublists.filter (okRoot c.mask c.guard c.init k)).map fun l => (⟨0,c.init - sumC l,l⟩ : St)
theorem closeNode {c : Chart} {k : Nat} (prev : ∀ p ∈ c.lanes, Bank.SubRefute c.stock p.1 (p.2-1))
    (hc : Bank.checkNode c.stock c.m (tgt c) (c.m ^^^ tgt c) c.mask c.guard c.init k c.lanes (Bank.mkInpw c.stock c.m (tgt c) c.lanes) = true)
    (ds : ∀ s ∈ initial c k, ¬ Alive c k s) : Bank.SubRefute c.stock c.m k := by
  apply Bank.semantic hc prev
  intro l mem zs nd wf inv tr le
  exact ds ⟨0,c.init - sumC l,l⟩ (List.mem_map.mpr ⟨l,mem,rfl⟩) ⟨nd,wf,inv,zs,tr,le⟩
theorem good {c : Chart} (prev : ∀ p ∈ c.lanes, Bank.SubRefute c.stock p.1 (p.2-1))
    (a : decide (tgt c ≠ 0 ∧ tgt c ≠ c.m ∧ c.mask = 2 ^ (prs c).length - 1 ∧ c.guard = packedGuard c.lanes.length ∧ ∀ p ∈ c.lanes, p.1 &&& c.m = p.1 ∧ tgt c &&& p.1 ≠ 0 ∧ tgt c &&& p.1 ≠ p.1 ∧ 1 ≤ p.2) = true) : Good c := by
  obtain ⟨z,u,m,g,ps⟩ := of_decide_eq_true a
  refine ⟨z,u,m,g,?_⟩
  intro p hp
  obtain ⟨sub,zn,un,le⟩ := ps p hp
  have eq : tgt c &&& p.1 = TARGET_FULL &&& p.1 := by simp [tgt,Nat.and_assoc,Nat.and_comm c.m p.1,sub]
  exact ⟨sub,zn,un,le,eq ▸ prev _ hp⟩
end FrontPlan
end A
namespace A.FrontPlan
abbrev Safe (c : Chart) (k : Nat) (s : St) := Good c → ¬ Alive c k s
abbrev SafeList (c : Chart) (k : Nat) (l : List St) := ∀ s ∈ l, Safe c k s
theorem chain {c : Chart} {k : Nat} {l : List St} {i : Nat} (n : Nat)
    (a : SafeList c k ((l.drop i).take n)) (b : SafeList c k (l.drop (i+n))) : SafeList c k (l.drop i) := by
  intro s hs; rw [← List.take_append_drop n (l.drop i),List.mem_append] at hs
  rcases hs with h | h
  · exact a s h
  · exact b s (by simpa [List.drop_drop] using h)
theorem group {c : Chart} {k : Nat} {l : List St} {i : Nat} (xs : List Plan) (b : SafeList c k (l.drop (i+xs.length)))
    (ok : both (eval c k) xs ((l.drop i).take xs.length) = true := by decide +kernel) : SafeList c k (l.drop i) := by
  apply chain xs.length _ b
  intro s hs g
  obtain ⟨p,_,h⟩ := both_ok ok s hs
  exact sound g k p s h
theorem one {c : Chart} {k : Nat} {l : List St} {i : Nat} {s : St} (h : Safe c k s) (b : SafeList c k (l.drop (i+1)))
    (eq : ((l.drop i).take 1).map Slice.ss = [Slice.ss s] := by decide +kernel) : SafeList c k (l.drop i) := by
  apply chain 1 _ b
  have eql : (l.drop i).take 1 = [s] := List.map_injective_iff.mpr Slice.stInj eq
  simpa [SafeList,eql] using h
theorem done {c : Chart} {k : Nat} {l : List St} {i : Nat}
    (e : (l.drop i).isEmpty = true := by decide +kernel) : SafeList c k (l.drop i) := by
  simpa [SafeList,List.isEmpty_iff.mp e]
def childList (c : Chart) (n : Nat) (s : St) := kidsL c.m c.mask c.guard n s
theorem childSafe {c : Chart} {n : Nat} {s : St} (a : SafeList c (n+2) (childList c (n+2) s))
    (ng : isGoalW (tgt c) s.ws = false := by decide +kernel) : Safe c (n+3) s := by
  rintro g ⟨nd,wf,inv,zs,tr,le⟩
  have hp : ∀ pq ∈ prs c, c.m.testBit pq.1 = true ∧ (tgt c).testBit pq.1 = true ∧ c.m.testBit pq.2 = true ∧ (tgt c).testBit pq.2 = false := valid_mkPairs c.m (tgt c) (List.range NM)
  have notg : s.ws.map W.tt ≠ [tgt c] := by intro one; simp [isGoalW_eq,one] at ng
  obtain ⟨child,hch,zz,cz,nd',wf',inv',tr'⟩ := step_kidsL hp g.ls nd wf inv tr le notg
  rw [←g.g,←g.f] at hch
  exact a child hch g ⟨nd',wf',inv',zz,tr',cz⟩
theorem rootsBound {c : Chart} {k : Nat} {rr : List St}
    (a : SafeList c k rr) (prev : ∀ p ∈ c.lanes, Bank.SubRefute c.stock p.1 (p.2-1))
    (eq : (initial c k).all (fun s => (rr.map Slice.ss).contains (Slice.ss s)) = true := by decide +kernel)
    (hc : Bank.checkNode c.stock c.m (tgt c) (c.m ^^^ tgt c) c.mask c.guard c.init k c.lanes (Bank.mkInpw c.stock c.m (tgt c) c.lanes) = true := by decide +kernel)
    (gg : decide (tgt c ≠ 0 ∧ tgt c ≠ c.m ∧ c.mask = 2 ^ (prs c).length - 1 ∧ c.guard = packedGuard c.lanes.length ∧ ∀ p ∈ c.lanes, p.1 &&& c.m = p.1 ∧ tgt c &&& p.1 ≠ 0 ∧ tgt c &&& p.1 ≠ p.1 ∧ 1 ≤ p.2) = true := by decide +kernel) : Bank.SubRefute c.stock c.m k := by
  apply closeNode prev hc
  intro s hs
  obtain ⟨j,hj,he⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp eq s hs))
  exact Slice.stInj he ▸ a j hj (good prev gg)
end A.FrontPlan
namespace A.FrontPlan
def subStock957 {α : Type} : List α → List (List α)
  | [] => [[]]
  | a::xs => let z := subStock957 xs; z ++ z.map (a :: ·)
def rootStock957 (c : Chart) (k : Nat) : List St := ((subStock957 (Bank.mkInpw c.stock c.m (tgt c) c.lanes)).filter (okRoot c.mask c.guard c.init k)).map fun l => ⟨0,c.init - sumC l,l⟩
end A.FrontPlan
namespace A
open FrontPlan
private theorem fdSmall (m k : Nat) (ws : List Nat) (h : common m k ws = true := by decide +kernel) : Bank.SubRefute ws m k := Bank.prove_node ball_nil h
private theorem fdSub {m k : Nat} {old : List Nat} (h : Bank.SubRefute old m k) (ws : List Nat) (le : Bank.avM ws m ⊆ Bank.avM old m := by decide +kernel) : Bank.SubRefute ws m k := fun a => h (build_subset a le)
private theorem fdNode (m k : Nat) (ws : List Nat) (ls : List (Nat × Nat)) (ok : ∀ p ∈ ls, Bank.SubRefute ws p.1 (p.2-1))
    (hc : Bank.runNode ws m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) (2^(mkPairs m (TARGET_FULL &&& m) (List.range NM)).length-1) (packedGuard ls.length) (packedBInit k ls) k ls = true := by decide +kernel) : Bank.SubRefute ws m k := Bank.prove_node ok hc
private def fdW0 : List Nat := [11529390970613309440,13835269164735971328,17293822573129236480,17294086451893370880]
private def fdW1 : List Nat := [9223512776490647552,13835058058503389184,13835269161514696704]
set_option maxHeartbeats 1600000 in
private theorem fdC0 : Bank.SubRefute fdW1 13835269164735971328 3 := fdSmall 13835269164735971328 3 fdW1
private def fdW2 : List Nat := [11529390967928913920,13835269161514696704,17293822569102704640]
set_option maxHeartbeats 1600000 in
private theorem fdC1 : Bank.SubRefute fdW2 17294086451893370880 3 := fdSmall 17294086451893370880 3 fdW2
private def fdW3 : List Nat := [70368744194048,87960930222080]
set_option maxHeartbeats 1600000 in
private theorem fdC2 : Bank.SubRefute fdW3 87960930242560 3 := fdSmall 87960930242560 3 fdW3
private def fdW4 : List Nat := [4611756388245323776,5764607524376412160,5764695483964456960]
theorem F941 : Bank.SubRefute INP_ALL 5764695485306654720 5 := fdSmall 5764695485306654720 5 INP_ALL
set_option maxHeartbeats 1600000 in
private theorem fdC3 : Bank.SubRefute fdW4 5764695485306654720 5 := fdSub F941 fdW4
private def fdW5 : List Nat := [2305878194122661888,3458764514625847296,3458817290378674176]
theorem F943 : Bank.SubRefute INP_ALL 3458817291183992832 5 := fdSmall 3458817291183992832 5 INP_ALL
set_option maxHeartbeats 1600000 in
private theorem fdC4 : Bank.SubRefute fdW5 3458817291183992832 5 := fdSub F943 fdW5
private def fdW6 : List Nat := [2684395520,3221274624,4026531840]
theorem F938 : Bank.SubRefute INP_ALL 4026593280 5 := fdSmall 4026593280 5 INP_ALL
set_option maxHeartbeats 1600000 in
private theorem fdC5 : Bank.SubRefute fdW6 4026593280 5 := fdSub F938 fdW6
set_option maxHeartbeats 1600000 in
private theorem fdC6 : Bank.SubRefute fdW0 17294086455919964160 9 := fdNode 17294086455919964160 9 fdW0 [(4026593280,6),(3458817291183992832,6),(5764695485306654720,6),(87960930242560,4),(17294086451893370880,4),(13835269164735971328,4)] (ball_cons (fdSub fdC5 fdW0) (ball_cons (fdSub fdC4 fdW0) (ball_cons (fdSub fdC3 fdW0) (ball_cons (fdSub fdC2 fdW0) (ball_cons (fdSub fdC1 fdW0) (ball_cons (fdSub fdC0 fdW0) ball_nil))))))
theorem F930 : Bank.SubRefute INP_ALL 17294086455919964160 9 := fdSub fdC6 INP_ALL
private def fdW7 : List Nat := [9259542123273814144,13835269164735971328,13889101254044418048,13889313181676863488]
private def fdW8 : List Nat := [9259542121117908992,13835269161514696704,13889101250810609664]
set_option maxHeartbeats 1600000 in
private theorem fdC7 : Bank.SubRefute fdW8 13889313181676863488 3 := fdSmall 13889313181676863488 3 fdW8
private def fdW9 : List Nat := [2155905152,3221274624,3233808384]
set_option maxHeartbeats 1600000 in
private theorem fdC8 : Bank.SubRefute fdW9 3233857728 3 := fdSmall 3233857728 3 fdW9
private def fdW10 : List Nat := [36029346783166592,54043195541028864,54044020162166784]
set_option maxHeartbeats 1600000 in
private theorem fdC9 : Bank.SubRefute fdW10 54044020174749888 3 := fdSmall 54044020174749888 3 fdW10
private def fdW11 : List Nat := [70368744194048,70643622084608]
set_option maxHeartbeats 1600000 in
private theorem fdC10 : Bank.SubRefute fdW11 70643622101056 3 := fdSmall 70643622101056 3 fdW11
private def fdW12 : List Nat := [141287244202112,211106232582144,211930866253824]
set_option maxHeartbeats 1600000 in
private theorem fdC11 : Bank.SubRefute fdW12 211930866303168 4 := fdSmall 211930866303168 4 fdW12
private def fdW13 : List Nat := [4611756388245323776,4629700418014806016,4629771060558954496]
theorem F937 : Bank.SubRefute INP_ALL 4629771061636907072 5 := fdSmall 4629771061636907072 5 INP_ALL
set_option maxHeartbeats 1600000 in
private theorem fdC12 : Bank.SubRefute fdW13 4629771061636907072 5 := fdSub F937 fdW13
set_option maxHeartbeats 1600000 in
private theorem fdC13 : Bank.SubRefute fdW7 13889313184910721216 8 := fdNode 13889313184910721216 8 fdW7 [(4629771061636907072,6),(211930866303168,5),(70643622101056,4),(54044020174749888,4),(3233857728,4),(13889313181676863488,4),(13835269164735971328,4)] (ball_cons (fdSub fdC12 fdW7) (ball_cons (fdSub fdC11 fdW7) (ball_cons (fdSub fdC10 fdW7) (ball_cons (fdSub fdC9 fdW7) (ball_cons (fdSub fdC8 fdW7) (ball_cons (fdSub fdC7 fdW7) (ball_cons (fdSub fdC0 fdW7) ball_nil)))))))
theorem F931 : Bank.SubRefute INP_ALL 13889313184910721216 8 := fdSub fdC13 INP_ALL
private def fdW14 : List Nat := [9232520113186439200,13835269164735971328,13848568857388646400,13848780166555238400]
private def fdW15 : List Nat := [9223512776490647552,9232379238259097600,9232520111036825600]
set_option maxHeartbeats 1600000 in
private theorem fdC14 : Bank.SubRefute fdW15 9232520113186439200 3 := fdSmall 9232520113186439200 3 fdW15
private def fdW16 : List Nat := [2149580800,3221225472]
set_option maxHeartbeats 1600000 in
private theorem fdC15 : Bank.SubRefute fdW16 3224371200 3 := fdSmall 3224371200 3 fdW16
private def fdW17 : List Nat := [70368744194048,70437463654400]
set_option maxHeartbeats 1600000 in
private theorem fdC16 : Bank.SubRefute fdW17 70437463670800 3 := fdSmall 70437463670800 3 fdW17
private def fdW18 : List Nat := [9007199256838144,13510798882111488]
set_option maxHeartbeats 1600000 in
private theorem fdC17 : Bank.SubRefute fdW18 13510798885257216 3 := fdSmall 13510798885257216 3 fdW18
private def fdW19 : List Nat := [4611756388245323776,4616189619129548800,4616260055518412800]
theorem F944 : Bank.SubRefute INP_ALL 4616260056593219600 5 := fdSmall 4616260056593219600 5 INP_ALL
set_option maxHeartbeats 1600000 in
private theorem fdC18 : Bank.SubRefute fdW19 4616260056593219600 5 := fdSub F944 fdW19
set_option maxHeartbeats 1600000 in
private theorem fdC19 : Bank.SubRefute fdW14 13848780169779658800 9 := fdNode 13848780169779658800 9 fdW14 [(4616260056593219600,6),(13510798885257216,4),(70437463670800,4),(3224371200,4),(9232520113186439200,4)] (ball_cons (fdSub fdC18 fdW14) (ball_cons (fdSub fdC17 fdW14) (ball_cons (fdSub fdC16 fdW14) (ball_cons (fdSub fdC15 fdW14) (ball_cons (fdSub fdC14 fdW14) ball_nil)))))
theorem F932 : Bank.SubRefute INP_ALL 13848780169779658800 9 := fdSub fdC19 INP_ALL
private def fdW20 : List Nat := [11529390967939399840,13835269161527279808,17293822569118433280,17294086451893370880]
private def fdW21 : List Nat := [9223512774351519872,11529215046078955520,11529390967928913920]
set_option maxHeartbeats 1600000 in
private theorem fdC20 : Bank.SubRefute fdW21 11529390967939399840 3 := fdSmall 11529390967939399840 3 fdW21
private def fdW22 : List Nat := [175921860444320,211106232533184,263882790666240]
set_option maxHeartbeats 1600000 in
private theorem fdC21 : Bank.SubRefute fdW22 263882790666480 3 := fdSmall 263882790666480 3 fdW22
private def fdW23 : List Nat := [2305843009215791104,3458764513820540928]
set_option maxHeartbeats 1600000 in
private theorem fdC22 : Bank.SubRefute fdW23 3458764513823686656 3 := fdSmall 3458764513823686656 3 fdW23
private def fdW24 : List Nat := [2305878193587879968,3458764513823686656,3458817290378674176]
set_option maxHeartbeats 1600000 in
private theorem fdC23 : Bank.SubRefute fdW24 3458817290381819952 4 := fdSmall 3458817290381819952 4 fdW24
private def fdW25 : List Nat := [9223512774351519872,13835058055294746624,13835269161514696704]
theorem F952 : Bank.SubRefute INP_ALL 13835269161527279808 5 := fdSmall 13835269161527279808 5 INP_ALL
set_option maxHeartbeats 1600000 in
private theorem fdC24 : Bank.SubRefute fdW25 13835269161527279808 5 := fdSub F952 fdW25
set_option maxHeartbeats 1600000 in
private theorem fdC25 : Bank.SubRefute fdW20 17294086451909099760 9 := fdNode 17294086451909099760 9 fdW20 [(13835269161527279808,6),(3458817290381819952,5),(3458764513823686656,4),(263882790666480,4),(17294086451893370880,4),(11529390967939399840,4)] (ball_cons (fdSub fdC24 fdW20) (ball_cons (fdSub fdC23 fdW20) (ball_cons (fdSub fdC22 fdW20) (ball_cons (fdSub fdC21 fdW20) (ball_cons (fdSub fdC1 fdW20) (ball_cons (fdSub fdC20 fdW20) ball_nil))))))
theorem F933 : Bank.SubRefute INP_ALL 17294086451909099760 9 := fdSub fdC25 INP_ALL
theorem F934 : Bank.SubRefute INP_ALL 5787213827046133840 7 := fdSmall 5787213827046133840 7 INP_ALL
private def fdW26 : List Nat := [9259542121656885280,13835269162320015360,13889101251619061760,13889313181676863488]
private def fdW27 : List Nat := [9223512774880010240,13835058056087470080,13835269161514696704]
set_option maxHeartbeats 1600000 in
private theorem fdC26 : Bank.SubRefute fdW27 13835269162320015360 3 := fdSmall 13835269162320015360 3 fdW27
private def fdW28 : List Nat := [36028797021061120,54043195528445952]
set_option maxHeartbeats 1600000 in
private theorem fdC27 : Bank.SubRefute fdW28 54043195531591680 3 := fdSmall 54043195531591680 3 fdW28
private def fdW29 : List Nat := [4611756387440005120,4629700417206353920,4629771060558954496]
set_option maxHeartbeats 1600000 in
private theorem fdC28 : Bank.SubRefute fdW29 4629771060828442640 4 := fdSmall 4629771060828442640 4 fdW29
set_option maxHeartbeats 1600000 in
private theorem fdC29 : Bank.SubRefute fdW26 13889313182485327920 9 := fdNode 13889313182485327920 9 fdW26 [(4629771060828442640,5),(54043195531591680,4),(13889313181676863488,4),(13835269162320015360,4)] (ball_cons (fdSub fdC28 fdW26) (ball_cons (fdSub fdC27 fdW26) (ball_cons (fdSub fdC7 fdW26) (ball_cons (fdSub fdC26 fdW26) ball_nil))))
theorem F935 : Bank.SubRefute INP_ALL 13889313182485327920 9 := fdSub fdC29 INP_ALL
theorem F936 : Bank.SubRefute INP_ALL 11574339349564641360 7 := fdSmall 11574339349564641360 7 INP_ALL
theorem F939 : Bank.SubRefute INP_ALL 4042322160 6 := fdSmall 4042322160 6 INP_ALL
theorem F940 : Bank.SubRefute INP_ALL 3472328296227680304 6 := fdSmall 3472328296227680304 6 INP_ALL
theorem F942 : Bank.SubRefute INP_ALL 11529303009683066880 6 := fdSmall 11529303009683066880 6 INP_ALL
theorem F945 : Bank.SubRefute INP_ALL 11551909312352788560 7 := fdSmall 11551909312352788560 7 INP_ALL
theorem F946 : Bank.SubRefute INP_ALL 10416984888683040912 7 := fdSmall 10416984888683040912 7 INP_ALL
theorem F947 : Bank.SubRefute INP_ALL 264913582878960 5 := fdSmall 264913582878960 5 INP_ALL
theorem F948 : Bank.SubRefute INP_ALL 88304527626320 4 := fdSmall 88304527626320 4 INP_ALL
theorem F949 : Bank.SubRefute INP_ALL 67553994426286080 4 := fdSmall 67553994426286080 4 INP_ALL
theorem F950 : Bank.SubRefute INP_ALL 263882790727680 4 := fdSmall 263882790727680 4 INP_ALL
theorem F951 : Bank.SubRefute INP_ALL 13511005043687472 4 := fdSmall 13511005043687472 4 INP_ALL
end A
namespace A.Pivot
open A
open FrontPlan
def ct : Chart := ⟨INP_ALL,17361641481138401520,(2^247-1),packedGuard 23,packedBInit 12 [(17294086455919964160,10),(13889313184910721216,9),(13848780169779658800,10),(17294086451909099760,10),(5787213827046133840,8),(13889313182485327920,10),(11574339349564641360,8),(4629771061636907072,6),(4026593280,6),(4042322160,7),(3472328296227680304,7),(5764695485306654720,6),(11529303009683066880,7),(3458817291183992832,6),(4616260056593219600,6),(11551909312352788560,8),(10416984888683040912,8),(264913582878960,6),(88304527626320,5),(67553994426286080,5),(263882790727680,5),(13511005043687472,5),(13835269161527279808,6)],[(17294086455919964160,10),(13889313184910721216,9),(13848780169779658800,10),(17294086451909099760,10),(5787213827046133840,8),(13889313182485327920,10),(11574339349564641360,8),(4629771061636907072,6),(4026593280,6),(4042322160,7),(3472328296227680304,7),(5764695485306654720,6),(11529303009683066880,7),(3458817291183992832,6),(4616260056593219600,6),(11551909312352788560,8),(10416984888683040912,8),(264913582878960,6),(88304527626320,5),(67553994426286080,5),(263882790727680,5),(13511005043687472,5),(13835269161527279808,6)]⟩
abbrev ends (n : Nat) := List.replicate n Plan.endp
end A.Pivot
namespace A.Pivot
open FrontPlan
abbrev blank : St := ⟨0,0,[]⟩
theorem g {k i : Nat} {l : List St} (n : Nat) (tail : SafeList ct k (l.drop (i+n)))
    (ok : both (eval ct k) (ends n) ((l.drop i).take n) = true := by decide +kernel) : SafeList ct k (l.drop i) := by
  apply group (ends n) _ _
  · simpa [ends] using tail
  · simpa [ends] using ok
end A.Pivot
namespace A.Pivot
open FrontPlan
def rb : St := ⟨0,((10089764441 * 4503599627370496 + 1769275577148562) * 4503599627370496 + 1286740585883809),[⟨(2570 * 4503599627370496 + 176611750092960),((((549755813887 * 4503599627370496 + 4503599627370495) * 4503599627370496 + 4222125187530751) * 4503599627370496 + 4494803534348288) * 4503599627370496 + 0),((((22740511086 * 4503599627370496 + 372580533634379) * 4503599627370496 + 1981967978650666) * 4503599627370496 + 1610048871241441) * 4503599627370496 + 1457688910779575),((((527015302801 * 4503599627370496 + 4131019093736116) * 4503599627370496 + 2251800328348629) * 4503599627370496 + 2885118511284224) * 4503599627370496 + 0),((((527015302801 * 4503599627370496 + 4131019093736116) * 4503599627370496 + 2263443447817173) * 4503599627370496 + 2885482359461601) * 4503599627370496 + 1457688910779575),(72057598332911616 * 4503599627370496 + 4398063288320),0,(72057598332911616 * 4503599627370496 + 4398063288320)⟩,⟨(3084 * 4503599627370496 + 211934100111552),((((549754765313 * 4503599627370496 + 4503582447534079) * 4503599627370496 + 4503599627370495) * 4503599627370496 + 4503599610593280) * 4503599627370496 + 274877382656),((((350336201269 * 4503599627370496 + 1236308694225297) * 4503599627370496 + 2994121902156428) * 4503599627370496 + 2486103611482964) * 4503599627370496 + 1766540598122778),((((199419232256 * 4503599627370496 + 3267284701294190) * 4503599627370496 + 1509477725214067) * 4503599627370496 + 2017496009801728) * 4503599627370496 + 99709616128),((((199419900468 * 4503599627370496 + 3267295649279598) * 4503599627370496 + 1509477725214067) * 4503599627370496 + 2017496020493140) * 4503599627370496 + 1766465139972378),((4194304 * 4503599627370496 + 67109120) * 4503599627370496 + 0),((268435456 * 4503599627370496 + 0) * 4503599627370496 + 4398046511168),((272629760 * 4503599627370496 + 67109120) * 4503599627370496 + 4398046511168)⟩,⟨(3840 * 4503599627370496 + 263886817259520),((((549755813886 * 4503599627370496 + 32767) * 4503599627370496 + 4503599627369472) * 4503599627370496 + 31) * 4503599627370496 + 4503324749463552),((((438586622905 * 4503599627370496 + 2682203602314781) * 4503599627370496 + 3602256071455536) * 4503599627370496 + 4193957664537497) * 4503599627370496 + 2382860990702044),((((111169190982 * 4503599627370496 + 6626) * 4503599627370496 + 901343555914752) * 4503599627370496 + 6) * 4503599627370496 + 2120683052072960),((((111169190983 * 4503599627370496 + 2682203602295266) * 4503599627370496 + 901343555915568) * 4503599627370496 + 4193957664537478) * 4503599627370496 + 2120902345384412),((4195328 * 4503599627370496 + 0) * 4503599627370496 + 0),((65536 * 4503599627370496 + 68173824) * 4503599627370496 + 281474976710657),((4260864 * 4503599627370496 + 68173824) * 4503599627370496 + 281474976710657)⟩,⟨(3855 * 4503599627370496 + 4042260480),((((549755813887 * 4503599627370496 + 4503599627337728) * 4503599627370496 + 536870911) * 4503599627370496 + 4503599627370464) * 4503599627370496 + 0),((((515900376001 * 4503599627370496 + 3948912133044254) * 4503599627370496 + 264140992512960) * 4503599627370496 + 4230379056675870) * 4503599627370496 + 132199345521120),((((33855437886 * 4503599627370496 + 554687494324224) * 4503599627370496 + 33061951) * 4503599627370496 + 273220570694624) * 4503599627370496 + 0),((((33855437886 * 4503599627370496 + 554687494354974) * 4503599627370496 + 264140521765951) * 4503599627370496 + 273220570694654) * 4503599627370496 + 132199345521120),((65552 * 4503599627370496 + 1125899906842624) * 4503599627370496 + 0),(4611686018427387904 * 4503599627370496 + 0),((66576 * 4503599627370496 + 1125899906842624) * 4503599627370496 + 0)⟩,⟨(3855 * 4503599627370496 + 264913582817280),((((549755813887 * 4503599627370496 + 4503599627370495) * 4503599627370496 + 4503599090499584) * 4503599627370496 + 0) * 4503599627370496 + 0),((((549219990529 * 4503599627370496 + 4494820697472992) * 4503599627370496 + 281200635151359) * 4503599627370496 + 8787519848479) * 4503599627370496 + 4363136749010432),((((535823358 * 4503599627370496 + 8778929897503) * 4503599627370496 + 4222398991695872) * 4503599627370496 + 0) * 4503599627370496 + 0),((((535823358 * 4503599627370496 + 8778929897503) * 4503599627370496 + 4222399528043519) * 4503599627370496 + 8787519848479) * 4503599627370496 + 4363136749010432),18295873486192640,0,18295873486192640⟩]⟩
abbrev rk := childList ct 11 rb
abbrev zeroW : W := ⟨0,0,0,0,0,0,0,0⟩
def mv (s : St) (code : Nat) : St :=
  let i := code % 16
  let j := code / 16 % 16
  let op := code / 256 % 4
  let keep := code / 1024
  let a := s.ws.getD i zeroW
  let b := s.ws.getD j zeroW
  let rest := ((s.ws.zipIdx.filter (fun z => z.2 != i && z.2 != j)).map Prod.fst)
  let rem := (if keep.testBit 0 then [a] else []) ++ (if keep.testBit 1 then [b] else []) ++ rest
  if op == 2 then
    let tt := ct.m ^^^ a.tt
    let w : W := ⟨tt,ct.mask ^^^ a.lo,ct.mask ^^^ a.hi,a.hi &&& a.s1,a.s1,a.b,a.a,a.c⟩
    ⟨tt,s.pz - a.c - (if keep.testBit 0 then a.c else 0),w :: rem⟩
  else
    let comb := fun (x y : Nat) => if op == 0 then x &&& y else x ||| y
    let tt := comb a.tt b.tt
    let lo := comb a.lo b.lo
    let hi := comb a.hi b.hi
    let s1 := lo ^^^ hi
    let na := if op == 0 then a.a ||| b.a else a.a &&& b.a
    let nb := comb a.b b.b
    let c := na ||| nb
    let w : W := ⟨tt,lo,hi,lo &&& s1,s1,na,nb,c⟩
    let p := s.pz + (a.c &&& b.c) - c - (if keep.testBit 0 then a.c else 0) - (if keep.testBit 1 then b.c else 0)
    ⟨tt,p,w :: rem⟩
theorem branch {n : Nat} {s : St} (h : SafeList ct (n+2) ((childList ct (n+2) s).drop 0))
    (ng : isGoalW (tgt ct) s.ws = false := by decide +kernel) : Safe ct (n+3) s := childSafe h ng
end A.Pivot
namespace A.Pivot
open FrontPlan
abbrev e := Plan.endp
def layer (n : Nat) (xs : List (Nat × Plan)) : Plan := .split ((List.range n).map fun i => (xs.findSome? fun (m,p) => if m.testBit i then some p else none).getD .endp)
def u (n b : Nat) (p : Plan) : Plan := layer n [(b,p)]
theorem viaPlan {n : Nat} {s : St} (p : Plan) (ok : eval ct n p s = true := by decide +kernel) : Safe ct n s := fun good => sound good n p s ok
private theorem rb874sm (m b : Nat) (ws : List Nat) (ok : common m b ws = true := by decide +kernel) : Bank.SubRefute ws m b := Bank.prove_node ball_nil ok
private theorem rb874sub {m b : Nat} {old : List Nat} (h : Bank.SubRefute old m b) (ws : List Nat) (sub : Bank.avM ws m ⊆ Bank.avM old m := by decide +kernel) : Bank.SubRefute ws m b := fun hb => h (build_subset hb sub)
private theorem rb874typed (m b : Nat) (ws : List Nat) (ls : List (Nat × Nat)) (ll : ∀ p ∈ ls, Bank.SubRefute ws p.1 (p.2-1))
    (hr : Bank.runNode ws m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) (2^(mkPairs m (TARGET_FULL &&& m) (List.range NM)).length-1) (packedGuard ls.length) (packedBInit b ls) b ls = true := by decide +kernel) : Bank.SubRefute ws m b :=
  Bank.prove_node ll hr
private def v0 : List Nat := [2314885530818453536,4629771061636907072,8070573679429316608,8101975731525910528,8102099355978170368]
private def v1 : List Nat := [2305878194122661888,4611756388245323776,8070450534126977024,8070573677550239744]
private def v2 : List Nat := [2305878194122661888,3458764514625847296,3458817290378674176]
private theorem c86 : Bank.SubRefute v2 3458817291183992832 5 := rb874sub F943 v2
private def v3 : List Nat := [4611756388245323776,5764607524376412160,5764695483964456960]
private theorem cAN : Bank.SubRefute v3 5764695485306654720 5 := rb874sub F941 v3
private def v4 : List Nat := [35184372097024,70368744194048,123145302310912]
private theorem cuH : Bank.SubRefute v4 123145302339584 4 := rb874sm 123145302339584 4 v4
private def v5 : List Nat := [70368744194048,87960930222080]
private theorem cu8 : Bank.SubRefute v5 87960930242560 3 := rb874sm 87960930242560 3 v5
private def v6 : List Nat := [2305878193585782784,4611756387171565568,8070450532247928832]
private theorem cuI : Bank.SubRefute v6 8070573677550239744 3 := rb874sm 8070573677550239744 3 v6
private def v7 : List Nat := [536879104,1073758208,1879048192]
private theorem cuJ : Bank.SubRefute v7 1879076864 2 := rb874sm 1879076864 2 v7
set_option maxHeartbeats 1200000 in
private theorem cCA : Bank.SubRefute v1 8070573679429316608 8 := rb874typed 8070573679429316608 8 v1 [(3458817291183992832,6),(5764695485306654720,6),(123145302339584,5),(87960930242560,4),(8070573677550239744,4),(1879076864,3)] (ball_cons (rb874sub c86 v1) (ball_cons (rb874sub cAN v1) (ball_cons (rb874sub cuH v1) (ball_cons (rb874sub cu8 v1) (ball_cons (rb874sub cuI v1) (ball_cons (rb874sub cuJ v1) ball_nil))))))
private def v8 : List Nat := [4629771061636907072,5764695485306654720,5787125522518507520,5787213825698693120]
private theorem cBB : Bank.SubRefute v8 5787213827046133840 7 := rb874sub F934 v8
private def v9 : List Nat := [4611756388245323776,4629700418014806016,4629771060558954496]
private theorem c9s : Bank.SubRefute v9 4629771061636907072 5 := rb874sub F937 v9
private def vA : List Nat := [35321811050528,70643622101056,123145302339584,123626338648064]
private theorem cuK : Bank.SubRefute vA 123626338676848 5 := rb874sm 123626338676848 5 vA
private def vB : List Nat := [70643622101056,87960930242560,88304527605760]
private theorem c4e : Bank.SubRefute vB 88304527626320 4 := rb874sub F948 vB
private def vC : List Nat := [2314850209007403008,3458764514625847296,3472275312702652416]
private theorem c8L : Bank.SubRefute vC 3472275313511104512 4 := rb874sm 3472275313511104512 4 vC
set_option maxHeartbeats 1200000 in
private theorem cuG : Bank.SubRefute v0 8102099357864587376 10 := rb874typed 8102099357864587376 10 v0 [(8070573679429316608,9),(5787213827046133840,8),(3458817291183992832,6),(4629771061636907072,6),(123626338676848,6),(88304527626320,5),(3472275313511104512,5)] (ball_cons (rb874sub cCA v0) (ball_cons (rb874sub cBB v0) (ball_cons (rb874sub c86 v0) (ball_cons (rb874sub c9s v0) (ball_cons (rb874sub cuK v0) (ball_cons (rb874sub c4e v0) (ball_cons (rb874sub c8L v0) ball_nil)))))))
def q0 : Plan := .known ⟨8102099357864587376,v0,10⟩ cuG
set_option maxHeartbeats 1200000 in
def cd874TransferCheck (stock other : List Nat) (m k l : Nat) : Bool :=
  let avail := other.map (· &&& m)
  decide (k ≤ l) && stock.all (fun w => let y := w &&& m; y == 0 || y == m || avail.contains y)

theorem cd874Transfer {other stock : List Nat} {m k l : Nat} (src : Bank.SubRefute other m l)
    (h : cd874TransferCheck stock other m k l = true := by decide +kernel) : Bank.SubRefute stock m k := by
  have ⟨le,cov⟩ := Bool.and_eq_true_iff.mp h
  apply fun hb => src (build_mono (build_subset hb ?_) (of_decide_eq_true le))
  intro x hx
  obtain ⟨hw,hx0,hxm⟩ := Finset.mem_filter.mp hx
  obtain ⟨w,hwstock,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  have mem := List.all_eq_true.mp cov w hwstock
  simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at mem
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem.resolve_left (not_or.mpr ⟨hx0,hxm⟩)),hx0,hxm⟩
private theorem cd874Small {m b : Nat} {ws : List Nat} (h : common m b ws = true := by decide +kernel) : Bank.SubRefute ws m b := Bank.prove_node ball_nil h
private structure CQL (ws : List Nat) where
  m : Nat
  b : Nat
  valid : Bank.SubRefute ws m b
private def cqPairs {ws : List Nat} (xs : List (CQL ws)) := xs.map (fun x => (x.m,x.b+1))
private def cl {h b : Nat} {ws other : List Nat} (src : Bank.SubRefute other h b)
    (chk : cd874TransferCheck ws other h b b = true := by decide +kernel) : CQL ws :=
  ⟨h,b,cd874Transfer src chk⟩
private def cs (h b : Nat) {ws : List Nat} (chk : common h b ws = true := by decide +kernel) : CQL ws :=
  ⟨h,b,Bank.prove_node ball_nil chk⟩
private theorem cdL {m b : Nat} {ws : List Nat} (xs : List (CQL ws))
    (hr : Bank.runNode ws m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m))
      (2^(mkPairs m (TARGET_FULL &&& m) (List.range NM)).length-1)
      (packedGuard xs.length) (packedBInit b (cqPairs xs)) b (cqPairs xs) = true := by decide +kernel) :
    Bank.SubRefute ws m b := by
  apply Bank.prove_node (lanes:=cqPairs xs) ?_ hr
  intro p hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  exact x.valid
private abbrev CQ := Bank.SubRefute
private def cqP {m b : Nat} {ws : List Nat} (h : Bank.SubRefute ws m b) : Plan := .known ⟨m,ws,b⟩ h
private def cqF (m b : Nat) (ws : List Nat) (h : Bank.SubRefute ws m b) : Plan := cqP h
private abbrev lcWord_0 : Nat := 4026593280
private abbrev lcWord_1 : Nat := 3458817291183992832
private abbrev lcWord_2 : Nat := 3233857728
private abbrev lcWord_3 : Nat := 4629771061636907072
private abbrev lcWord_4 : Nat := 70643622101056
private abbrev lcWord_5 : Nat := 13835269164735971328
private abbrev lcWord_6 : Nat := 11529390970613309440
private abbrev lcWord_7 : Nat := 13889313181676863488
private abbrev lcWord_8 : Nat := 211930866303168
private abbrev lcWord_9 : Nat := 5764695485306654720
private abbrev lcWord_A : Nat := 13889313184910721216
private abbrev lcWord_B : Nat := 263882790727680
private abbrev lcWord_C : Nat := 87960930242560
private abbrev lcWord_D : Nat := 9259542123273814144
private abbrev lcWord_E : Nat := 5787213827046133840
private abbrev lcWord_F : Nat := 13510798885257216
private abbrev lcWord_G : Nat := 88304527626320
private abbrev lcWord_H : Nat := 17361376567555522560
private abbrev lcWord_I : Nat := 11574427654092267680
private abbrev lcWord_J : Nat := 13889101254044418048
private abbrev lcWord_K : Nat := 54044020174749888
private abbrev lcWord_L : Nat := 3472275313511104512
private abbrev lcWord_M : Nat := 211106232582144
private abbrev lcWord_N : Nat := 3472328296227680304
private abbrev lcWord_O : Nat := 3458764514625847296
private abbrev lcWord_P : Nat := 17294086451893370880
private abbrev lcWord_Q : Nat := 13835269161514696704
private abbrev lcWord_R : Nat := 70368744194048
private abbrev lcWord_S : Nat := 67553994426286080
private abbrev lcWord_T : Nat := 13835269161514745856
private abbrev lcWord_U : Nat := 13511005043687472
private abbrev lcWord_V : Nat := 2305878194122661888
private abbrev lcWord_W : Nat := 264913582878960
private abbrev lcWord_X : Nat := 17294086454577766400
private abbrev lcWord_Y : Nat := 5787213825698693120
private abbrev lcWord_Z : Nat := 4611756388245323776
private abbrev lcWord_a : Nat := 17294086455919964160
private abbrev lcWord_b : Nat := 11574251045037015040
private abbrev lcWord_c : Nat := 11574427651397386240
private abbrev lcWord_d : Nat := 4629771060558954496
private abbrev lcWord_e : Nat := 211930866253824
private abbrev lcWord_f : Nat := 3458817290378674176
private abbrev lcWord_g : Nat := 5764695483964456960
private abbrev lcWord_h : Nat := 54255126407332032
private abbrev lcWord_i : Nat := 5787125522518507520
private abbrev lcWord_j : Nat := 17361641477096079360
private abbrev lcWord_k : Nat := 13510798882111488
private abbrev lcWord_l : Nat := 13511005040541696
private abbrev lcWord_m : Nat := 11529390967928913920
private abbrev lcWord_n : Nat := 11574427654092226560
private abbrev lcWord_o : Nat := 13889101250810609664
private abbrev lcWord_p : Nat := 54044020162166784
private abbrev lcWord_q : Nat := 4611756390392840192
private abbrev lcWord_r : Nat := 3459028397416574976
private abbrev lcWord_s : Nat := 2314885530818453536
private abbrev lcWord_t : Nat := 45035996284190720
private abbrev lcWord_u : Nat := 54043195541028864
private abbrev lcWord_v : Nat := 36029346783166592
private abbrev lcWord_w : Nat := 4665800407333732352
private abbrev lcWord_x : Nat := 17294086451893432320
private abbrev lcWord_y : Nat := 45300909867069680
private abbrev lcWord_z : Nat := 45300909856522240
private abbrev lcWord_10 : Nat := 9223512776490647552
private abbrev lcWord_11 : Nat := 17361641481138401520
private theorem laneBound0 : CQ [4503599628419072,9007199256838144,lcWord_k] lcWord_F 3 := cd874Small
private theorem laneBound1 : CQ [lcWord_R,87960930222080] lcWord_C 3 := cd874Small
private theorem laneBound2 : CQ [9007199256838144,lcWord_k] lcWord_F 3 := cd874Small
private theorem laneBound3 : CQ [4611686018427387904,4611756387171581952,4611756662049472512] 4611756662049488960 5 := cd874Small
private theorem laneBound4 : CQ [lcWord_R,70643622084608] lcWord_4 3 := cd874Small
private theorem laneBound5 : CQ [16448,lcWord_R,70643622084608] lcWord_4 3 := cd874Small
private theorem laneBound6 : CQ [lcWord_I,13889313183832768640,16141147357784875008,16203951461973884928,16204198711956340736] 16204198714651222176 7 := cdL [cs 16141147357784875008 6]
private theorem laneBound7 : CQ [lcWord_D,11529390970881748992,11574251045306499072,lcWord_c,lcWord_I] 11574427654361755824 8 := cdL [cs 11529390970881748992 6]
private theorem laneBound8 : CQ [20480,lcWord_R,87960930222080] lcWord_C 3 := cd874Small
private theorem laneBound9 : CQ [4611756388245307392,4629700418014806016,lcWord_d] 4629771061636890624 4 := cd874Small
private theorem laneBoundA : CQ [2314850209007403008,lcWord_O,3472275312702652416] lcWord_L 4 := cd874Small
private theorem laneBoundB : CQ [3145728,9007199256838144,lcWord_k] lcWord_F 3 := cd874Small
private theorem laneBoundC : CQ [4503599628419072,lcWord_k] lcWord_F 3 := cd874Small
private theorem laneBoundD : CQ [16448,lcWord_R] lcWord_4 3 := cd874Small
private theorem laneBoundE : CQ [3145728,9007199256838144] lcWord_F 3 := cd874Small
private theorem laneBoundF : CQ [lcWord_M,22588641764196416,45177283528392832,lcWord_h,lcWord_S,67765925276811264] 67765925292589248 8 := cdL [cl laneBound4,cl laneBound0,cs lcWord_h 6,cs 45177283528392832 3]
private theorem laneBoundG : CQ [4611756663123230784,13835058058503389184,lcWord_5,13835269986148417536] 13835269989369692352 8 := cdL [cl laneBound4,cs 4611756663123230784 5]
private theorem laneBoundH : CQ [3145728,4503599628419072] lcWord_F 3 := cd874Small
def q1 : Plan := cqF 13511006398468336 8 [1086341312,1342197760,4503669694287952,9007336704180384,13510800240017408,lcWord_l] (cdL [cl laneBound0,cs 1357926640 5,cs 13511005312127024 6])
private def vD : List Nat := [9007336695791648,1152939097061330944,1166432303760539648,1166450101833433088]
private theorem cuR : Bank.SubRefute vD 1166450102105018416 6 := rb874sm 1166450102105018416 6 vD
def q2 : Plan := .known ⟨1166450102105018416,vD,6⟩ cuR
def q3 : Plan := cqF 17294086451893391360 7 [lcWord_m,13835269161514713088,17293822569102704640,lcWord_P] (cdL [cl laneBound1,cs 5764695483964477440 5])
private def vE : List Nat := [lcWord_6,lcWord_5,16140901068253954048,16141147355100479488]
private theorem cvE : Bank.SubRefute vE 16141147358858633216 6 := rb874sm 16141147358858633216 6 vE
def q4 : Plan := .known ⟨16141147358858633216,vE,6⟩ cvE
private def vF : List Nat := [269504592,lcWord_4,1153009465805524992,1157425104503701504,1157513408761823232]
private theorem cwk : Bank.SubRefute vF 1157513409031327824 6 := rb874sm 1157513409031327824 6 vF
def q5 : Plan := .known ⟨1157513409031327824,vF,6⟩ cwk
def q6 : Plan := fact 11574427655439646720 7 [9259542124351717376,11529390971955445760,11574251046384435200,lcWord_c,lcWord_n]
private def vG : List Nat := [1342197760,2684395520,3221274624,4026531840]
private theorem cy3 : Bank.SubRefute vG lcWord_0 5 := rb874sm lcWord_0 5 vG
def q7 : Plan := .known ⟨lcWord_0,vG,5⟩ cy3
private def vH : List Nat := [lcWord_6,13835269163662213120,17293822571787059200,lcWord_P]
private theorem cy2 : Bank.SubRefute vH lcWord_X 6 := rb874sm lcWord_X 6 vH
def q8 : Plan := .known ⟨lcWord_X,vH,6⟩ cy2
set_option maxHeartbeats 1200000 in
def q9 : Plan := cqF 12731817436784918656 8 [lcWord_D,11574392332281217152,12682277291116494848,12731676149540716544,12731817433820561408] (cdL [cl laneBound2])
def qA : Plan := fact 194272925102256 7 [2964324352,141289400074368,176611750092960,193516999323648,194269960732672]
def qB : Plan := fact 11596945995831705600 7 [9277556796665364480,11529390970613268480,lcWord_n,11596769043179110400,11596945993131622400]
set_option maxHeartbeats 1200000 in
def qC : Plan := cqF 13835269988295950528 8 [9223513326246461568,13835058057429647360,13835269163662229504,13835269986148417536] (cdL [cl laneBound3,cl laneBound4])
def qD : Plan := .known ⟨17294086451909099760,INP_ALL,9⟩ F933
private def vI : List Nat := [9007199256838144,lcWord_k]
private theorem cuV : Bank.SubRefute vI lcWord_F 3 := rb874sm lcWord_F 3 vI
def qE : Plan := .known ⟨lcWord_F,vI,3⟩ cuV
private def vJ : List Nat := [10485920,1086341312,1342197760,1357905920]
private theorem cuQ : Bank.SubRefute vJ 1357926640 6 := rb874sm 1357926640 6 vJ
def qF : Plan := .known ⟨1357926640,vJ,6⟩ cuQ
def qG : Plan := cqF lcWord_A 7 [1077952576,lcWord_D,lcWord_5,lcWord_J,lcWord_7] (cdL [cl laneBound5])
def qH : Plan := cqF 13889313181676912832 7 [49344,9259542121117941888,lcWord_T,lcWord_o,lcWord_7] (cdL [cl laneBound5])
private def vK : List Nat := [9259542121117941888,lcWord_T,lcWord_o,lcWord_7]
private def vL : List Nat := [4611756387171581952,4629700416936869888,lcWord_d]
private theorem cxw : Bank.SubRefute vL 4629771060558970944 5 := rb874sm 4629771060558970944 5 vL
private def vM : List Nat := [141287244202112,lcWord_M,lcWord_e]
private theorem c50 : Bank.SubRefute vM lcWord_8 4 := rb874sm lcWord_8 4 vM
private def vN : List Nat := [lcWord_R,70643622084608]
private theorem cuC : Bank.SubRefute vN lcWord_4 3 := rb874sm lcWord_4 3 vN
private def vO : List Nat := [36029346774777984,54043195528445952,lcWord_p]
private theorem cxx : Bank.SubRefute vO 54044020162166976 3 := rb874sm 54044020162166976 3 vO
private def vP : List Nat := [9259542121117908992,lcWord_Q,lcWord_o]
private theorem cw1 : Bank.SubRefute vP lcWord_7 3 := rb874sm lcWord_7 3 vP
private def vQ : List Nat := [9223512774343163904,13835058055282163712,lcWord_Q]
private theorem cxy : Bank.SubRefute vQ lcWord_T 2 := rb874sm lcWord_T 2 vQ
set_option maxHeartbeats 1200000 in
private theorem cFd : Bank.SubRefute vK 13889313181676912832 8 := rb874typed 13889313181676912832 8 vK [(4629771060558970944,6),(lcWord_8,5),(lcWord_4,4),(54044020162166976,4),(lcWord_7,4),(lcWord_T,3)] (ball_cons (rb874sub cxw vK) (ball_cons (rb874sub c50 vK) (ball_cons (rb874sub cuC vK) (ball_cons (rb874sub cxx vK) (ball_cons (rb874sub cw1 vK) (ball_cons (rb874sub cxy vK) ball_nil))))))
def qI : Plan := .known ⟨13889313181676912832,vK,8⟩ cFd
def qJ : Plan := .known ⟨11529303009683066880,INP_ALL,6⟩ F942
private def vR : List Nat := [2155905152,lcWord_q,4629700420170678272,lcWord_d]
private def vS : List Nat := [32896,70368744226816,70643622084608]
private theorem cuB : Bank.SubRefute vS 70643622133952 4 := rb874sm 70643622133952 4 vS
private def vT : List Nat := [2155905152,3221274624,3233808384]
private theorem cuD : Bank.SubRefute vT lcWord_2 3 := rb874sm lcWord_2 3 vT
private def vU : List Nat := [8388736,18014398522064896,18014673387388928]
private theorem cuE : Bank.SubRefute vU 18014673399972032 3 := rb874sm 18014673399972032 3 vU
private def vV : List Nat := [2147516416,4611686021648613376,4611756387171565568]
private theorem cu9 : Bank.SubRefute vV lcWord_q 3 := rb874sm lcWord_q 3 vV
set_option maxHeartbeats 1200000 in
private theorem c9x : Bank.SubRefute vR 4629771063792812224 8 := rb874typed 4629771063792812224 8 vR [(lcWord_3,6),(70643622133952,5),(lcWord_4,4),(lcWord_2,4),(18014673399972032,4),(lcWord_q,4)] (ball_cons (rb874sub c9s vR) (ball_cons (rb874sub cuB vR) (ball_cons (rb874sub cuC vR) (ball_cons (rb874sub cuD vR) (ball_cons (rb874sub cuE vR) (ball_cons (rb874sub cu9 vR) ball_nil))))))
def qK : Plan := .known ⟨4629771063792812224,vR,8⟩ c9x
def qL : Plan := cqF 67642986148679920 7 [45036683478958240,54114388918943936,lcWord_S,67572617404485872,67642986132930560] (cdL [cs lcWord_4 3,cl F951])
private def vW : List Nat := [lcWord_3,lcWord_9,5787125521171087360,lcWord_i,lcWord_Y]
private theorem cw3 : Bank.SubRefute vW lcWord_E 7 := rb874sm lcWord_E 7 vW
def qM : Plan := .known ⟨lcWord_E,vW,7⟩ cw3
private def vX : List Nat := [808513776,lcWord_8,2315026818062655648,lcWord_r,lcWord_L,3472540226285469696]
private def vY : List Nat := [805367808,lcWord_M,2306018931611049984,lcWord_O,3459028396611207168]
private theorem cwj : Bank.SubRefute vY lcWord_r 7 := rb874sm lcWord_r 7 vY
private def vZ : List Nat := [808464432,lcWord_s,lcWord_1,lcWord_L,3472328295419215872]
private theorem cwl : Bank.SubRefute vZ lcWord_N 6 := rb874sm lcWord_N 6 vZ
private def va : List Nat := [3145776,9007336695791648,lcWord_F,lcWord_l]
private theorem cwm : Bank.SubRefute va lcWord_U 4 := rb874sm lcWord_U 4 va
private def vb : List Nat := [808452096,2314850209007403008,lcWord_O,3472275312702652416]
private theorem cwV : Bank.SubRefute vb lcWord_L 4 := rb874sm lcWord_L 4 vb
private def vc : List Nat := [49344,141287244202112,lcWord_M,lcWord_e]
private theorem cwn : Bank.SubRefute vc lcWord_8 4 := rb874sm lcWord_8 4 vc
private def vd : List Nat := [61440,175921860485120,lcWord_M,263882790666240]
private theorem cwL : Bank.SubRefute vd lcWord_B 4 := rb874sm lcWord_B 4 vd
set_option maxHeartbeats 1200000 in
private theorem cwi : Bank.SubRefute vX 3472540227093983472 9 := rb874typed 3472540227093983472 9 vX [(lcWord_r,8),(1157513409031327824,7),(lcWord_N,7),(lcWord_U,5),(lcWord_L,5),(lcWord_8,5),(lcWord_B,5)] (ball_cons (rb874sub cwj vX) (ball_cons (rb874sub cwk vX) (ball_cons (rb874sub cwl vX) (ball_cons (rb874sub cwm vX) (ball_cons (rb874sub cwV vX) (ball_cons (rb874sub cwn vX) (ball_cons (rb874sub cwL vX) ball_nil)))))))
def qN : Plan := .known ⟨3472540227093983472,vX,9⟩ cwi
def qO : Plan := fact 16204198715729117184 7 [lcWord_n,13889313184910671872,16141147358858575872,16203951463051821056,16204198711956340736]
def qP : Plan := fact 1157513409031327808 7 [lcWord_4,88304527626304,1153009465805524992,1157513408761823232]
set_option maxHeartbeats 1200000 in
def qQ : Plan := fact 45124988006584560 8 [10506480,lcWord_C,36099990405267648,lcWord_t,45036683478958240,45124987996078080]
private def ve : List Nat := [20480,lcWord_R,87960930222080]
private theorem cwB : Bank.SubRefute ve lcWord_C 3 := rb874sm lcWord_C 3 ve
def qR : Plan := .known ⟨lcWord_C,ve,3⟩ cwB
def qS : Plan := .known ⟨4629771060558970944,vL,5⟩ cxw
def qT : Plan := cqF 13889313181676912832 7 [lcWord_8,9259542121117941888,lcWord_T,lcWord_7] (cdL [cl laneBound4,cs 54044020162166976 4])
private def vf : List Nat := [805318656,lcWord_V,lcWord_O,lcWord_f]
private theorem cw8 : Bank.SubRefute vf lcWord_1 5 := rb874sm lcWord_1 5 vf
def qU : Plan := .known ⟨lcWord_1,vf,5⟩ cw8
private def vg : List Nat := [2694881440,4629771063792812224,5764695487991050240,5787125525213347840,lcWord_Y]
private def vh : List Nat := [2684395520,lcWord_q,5764607527060766720,lcWord_g]
private def vi : List Nat := [2684395520,3221274624,4026531840]
private theorem c4Q : Bank.SubRefute vi lcWord_0 5 := rb874sub F938 vi
private def vj : List Nat := [40960,70368744226816,87960930222080]
private theorem cu7 : Bank.SubRefute vj 87960930283520 4 := rb874sm 87960930283520 4 vj
private def vk : List Nat := [536879104,1152921505412153344,1152939096792891392]
private theorem cuA : Bank.SubRefute vk 1152939097598210048 2 := rb874sm 1152939097598210048 2 vk
set_option maxHeartbeats 1200000 in
private theorem cAV : Bank.SubRefute vh 5764695487991050240 8 := rb874typed 5764695487991050240 8 vh [(lcWord_0,6),(lcWord_9,6),(87960930283520,5),(lcWord_C,4),(lcWord_q,4),(1152939097598210048,3)] (ball_cons (rb874sub c4Q vh) (ball_cons (rb874sub cAN vh) (ball_cons (rb874sub cu7 vh) (ball_cons (rb874sub cu8 vh) (ball_cons (rb874sub cu9 vh) (ball_cons (rb874sub cuA vh) ball_nil))))))
private def vl : List Nat := [2694881440,lcWord_2,lcWord_0,4042260480]
private theorem c4S : Bank.SubRefute vl 4042322160 6 := rb874sub F939 vl
private def vm : List Nat := [41120,70643622133952,87960930283520,88304527605760]
private theorem cuF : Bank.SubRefute vm 88304527667440 5 := rb874sm 88304527667440 5 vm
set_option maxHeartbeats 1200000 in
private theorem cu6 : Bank.SubRefute vg 5787213829741015280 10 := rb874typed 5787213829741015280 10 vg [(5764695487991050240,9),(4629771063792812224,9),(lcWord_E,8),(4042322160,7),(lcWord_3,6),(lcWord_9,6),(88304527667440,6),(lcWord_G,5)] (ball_cons (rb874sub cAV vg) (ball_cons (rb874sub c9x vg) (ball_cons (rb874sub cBB vg) (ball_cons (rb874sub c4S vg) (ball_cons (rb874sub c9s vg) (ball_cons (rb874sub cAN vg) (ball_cons (rb874sub cuF vg) (ball_cons (rb874sub c4e vg) ball_nil))))))))
def qV : Plan := .known ⟨5787213829741015280,vg,10⟩ cu6
private def vn : List Nat := [9259542124351766720,11529390971955507200,11574251046384435200,lcWord_c,lcWord_I]
private def vo : List Nat := [9223512777564405760,11529215050095001600,lcWord_m,lcWord_6]
private theorem cD6 : Bank.SubRefute vo 11529390971955507200 7 := rb874sm 11529390971955507200 7 vo
private def vp : List Nat := [9223512777564405760,9259400837107548160,9259542121117908992,lcWord_D]
private theorem cwq : Bank.SubRefute vp 9259542124351766720 5 := rb874sm 9259542124351766720 5 vp
private def vq : List Nat := [141287244218560,175921860505600,176609055211520,176609055252640]
private theorem cwr : Bank.SubRefute vq 176609055273200 4 := rb874sm 176609055273200 4 vq
private def vr : List Nat := [2305878194391101440,2314850209276887040,2314885530279477248,lcWord_s]
private theorem cws : Bank.SubRefute vr 2314885531087941680 4 := rb874sm 2314885531087941680 4 vr
private def vs : List Nat := [9259400837107548160,11529215050095001600,11574251042342174720,lcWord_b]
private theorem cwt : Bank.SubRefute vs 11574251046384435200 4 := rb874sm 11574251046384435200 4 vs
private def vt : List Nat := [lcWord_D,lcWord_6,lcWord_b,lcWord_c]
private theorem cvk : Bank.SubRefute vt lcWord_I 4 := rb874sm lcWord_I 4 vt
private def vu : List Nat := [2305843010019000320,2305878193585782784,lcWord_V]
private theorem cwu : Bank.SubRefute vu 2305878194391101440 3 := rb874sm 2305878194391101440 3 vu
private def vv : List Nat := [140737488404480,175921860444160,175921860485120]
private theorem cwv : Bank.SubRefute vv 175921860505600 3 := rb874sm 175921860505600 3 vv
set_option maxHeartbeats 1200000 in
private theorem cDs : Bank.SubRefute vn 11574427655439708400 9 := rb874typed 11574427655439708400 9 vn [(11529390971955507200,8),(4042322160,7),(lcWord_0,6),(9259542124351766720,6),(176609055273200,5),(2314885531087941680,5),(11574251046384435200,5),(lcWord_I,5),(2305878194391101440,4),(175921860505600,4)] (ball_cons (rb874sub cD6 vn) (ball_cons (rb874sub c4S vn) (ball_cons (rb874sub c4Q vn) (ball_cons (rb874sub cwq vn) (ball_cons (rb874sub cwr vn) (ball_cons (rb874sub cws vn) (ball_cons (rb874sub cwt vn) (ball_cons (rb874sub cvk vn) (ball_cons (rb874sub cwu vn) (ball_cons (rb874sub cwv vn) ball_nil))))))))))
def qW : Plan := .known ⟨11574427655439708400,vn,9⟩ cDs
def qX : Plan := cqF lcWord_A 7 [lcWord_2,lcWord_D,lcWord_5,lcWord_J,13889313183832768640] (cdL [cl laneBound5])
def qY : Plan := .known ⟨lcWord_4,vN,3⟩ cuC
def qZ : Plan := cqF lcWord_E 7 [lcWord_d,lcWord_3,lcWord_9,lcWord_i,lcWord_Y] (cdL [cl F937,cs lcWord_9 4,cl laneBound4])
def qa : Plan := cqF lcWord_E 7 [lcWord_3,lcWord_g,lcWord_9,lcWord_i,lcWord_Y] (cdL [cl F941,cs lcWord_3 4,cl laneBound1])
def qb : Plan := cqF 16204198714651222176 6 [lcWord_I,13889313183832768640,16141147357784875008,16203951461973884928,16204198711956340736] (cd874Transfer laneBound6)
private def vw : List Nat := [lcWord_M,36170084271554688,lcWord_u,54255126394699776]
private theorem cwp : Bank.SubRefute vw lcWord_h 6 := rb874sm lcWord_h 6 vw
def qc : Plan := .known ⟨lcWord_h,vw,6⟩ cwp
def qd : Plan := fact 13511007996489776 7 [2147483648,2952802304,9007339380154400,13510801838047232,lcWord_l]
def qe : Plan := .known ⟨lcWord_r,vY,7⟩ cwj
def qf : Plan := cqF 11574427654361755824 7 [lcWord_D,11529390970881748992,11574251045306499072,lcWord_c,lcWord_I] (cd874Transfer laneBound7)
private def vx : List Nat := [lcWord_v,lcWord_Z,4665729215042158592,lcWord_w]
private def vy : List Nat := [549755814016,lcWord_R,71193377898496]
private theorem cuM : Bank.SubRefute vy 71193377915072 4 := rb874sm 71193377915072 4 vy
private def vz : List Nat := [8388736,1073758208,1086324736]
private theorem cuP : Bank.SubRefute vz 1086341312 3 := rb874sm 1086341312 3 vz
private def v10 : List Nat := [36029346774777856,4611756387171565568,4665729213955833856]
private theorem cuN : Bank.SubRefute v10 lcWord_w 3 := rb874sm lcWord_w 3 v10
private def v11 : List Nat := [lcWord_v,lcWord_u,lcWord_p]
private theorem cuO : Bank.SubRefute v11 lcWord_K 3 := rb874sm lcWord_K 3 v11
set_option maxHeartbeats 1200000 in
private theorem cAH : Bank.SubRefute vx 4665800408420073664 8 := rb874typed 4665800408420073664 8 vx [(lcWord_3,6),(71193377915072,5),(lcWord_4,4),(1086341312,4),(lcWord_w,4),(lcWord_K,4)] (ball_cons (rb874sub c9s vx) (ball_cons (rb874sub cuM vx) (ball_cons (rb874sub cuC vx) (ball_cons (rb874sub cuP vx) (ball_cons (rb874sub cuN vx) (ball_cons (rb874sub cuO vx) ball_nil))))))
def qg : Plan := .known ⟨4665800408420073664,vx,8⟩ cAH
set_option maxHeartbeats 1200000 in
def qh : Plan := cqF 8138181139755958272 8 [176609055211520,2351055617237450752,4665870504433811456,8070626458134904832,8138004530700746752,8138181135713697792] (cdL [cl laneBound2])
def qi : Plan := cqF 3458887659928186880 7 [lcWord_R,123145302339584,lcWord_V,lcWord_O,3458887659122851840] (cdL [cl laneBound1,cs lcWord_1 5])
private def v12 : List Nat := [4026531840,175924544839680,211109453807616,263882790666240]
private theorem c5G : Bank.SubRefute v12 263886817259520 7 := rb874sm 263886817259520 7 v12
def qj : Plan := .known ⟨263886817259520,v12,7⟩ c5G
private def v13 : List Nat := [17660905525264,lcWord_C,88304527605760]
private theorem cul : Bank.SubRefute v13 lcWord_G 5 := rb874sm lcWord_G 5 v13
def qk : Plan := .known ⟨lcWord_G,v13,5⟩ cul
def ql : Plan := .known ⟨13889313182485327920,INP_ALL,9⟩ F935
def qm : Plan := cqF lcWord_E 7 [20560,lcWord_3,lcWord_9,lcWord_i,lcWord_Y] (cdL [cl laneBound8,cs lcWord_3 5,cl laneBound9])
set_option maxHeartbeats 1200000 in
def qn : Plan := fact lcWord_a 8 [1342197760,lcWord_6,lcWord_5,17293822573129236480,lcWord_P]
def qo : Plan := cqF lcWord_E 7 [lcWord_3,lcWord_9,lcWord_i,lcWord_Y,5787213827046113280] (cdL [cs 4611773979357630464 5,cl laneBound3,cl F948])
private def v14 : List Nat := [11529390967928954880,lcWord_T,17293822569102704640,lcWord_P]
private def v15 : List Nat := [4611756387171581952,5764607523034234880,lcWord_g]
private theorem cxf : Bank.SubRefute v15 5764695483964477440 5 := rb874sm 5764695483964477440 5 v15
private def v16 : List Nat := [175921860485120,lcWord_M,263882790666240]
private theorem c5F : Bank.SubRefute v16 lcWord_B 4 := rb874sub F950 v16
private def v17 : List Nat := [2305878193585790976,3458764513820540928,lcWord_f]
private theorem czU : Bank.SubRefute v17 3458817290378686464 3 := rb874sm 3458817290378686464 3 v17
private def v18 : List Nat := [lcWord_m,lcWord_Q,17293822569102704640]
private theorem cvu : Bank.SubRefute v18 lcWord_P 3 := rb874sm lcWord_P 3 v18
set_option maxHeartbeats 1200000 in
private theorem cH7 : Bank.SubRefute v14 lcWord_x 8 := rb874typed lcWord_x 8 v14 [(5764695483964477440,6),(lcWord_B,5),(lcWord_C,4),(3458817290378686464,4),(lcWord_P,4),(lcWord_T,3)] (ball_cons (rb874sub cxf v14) (ball_cons (rb874sub c5F v14) (ball_cons (rb874sub cu8 v14) (ball_cons (rb874sub czU v14) (ball_cons (rb874sub cvu v14) (ball_cons (rb874sub cxy v14) ball_nil))))))
def qp : Plan := .known ⟨lcWord_x,v14,8⟩ cH7
def qq : Plan := cqF 4629788722811916368 7 [4611773980699807744,4629700418014806016,4629700418284290048,lcWord_3,4629788721464475648] (cdL [cs 4611773980699807744 5,cl F937,cl F948])
private def v19 : List Nat := [lcWord_Z,5764607524376412160,5764677893120606208,lcWord_g]
private theorem czO : Bank.SubRefute v19 lcWord_9 5 := rb874sm lcWord_9 5 v19
def qr : Plan := .known ⟨lcWord_9,v19,5⟩ czO
def qs : Plan := cqF 67554342050222160 7 [4026552320,45035998968545280,54043473640177728,67553998452817920,67554338007941120] (cdL [cl F949])
set_option maxHeartbeats 1200000 in
def qt : Plan := fact 17294086454577786880 8 [lcWord_6,13835269163662229504,17293822571787059200,lcWord_P,lcWord_X]
private def v1A : List Nat := [1347440720,lcWord_G,lcWord_3,lcWord_9,lcWord_Y]
private theorem cwP : Bank.SubRefute v1A lcWord_E 7 := rb874sm lcWord_E 7 v1A
def qu : Plan := .known ⟨lcWord_E,v1A,7⟩ cwP
def qv : Plan := cqF 4629788654091391040 7 [1346392128,18014673391583296,4629700418283241472,lcWord_3,4629788652744998912] (cdL [cl laneBound8,cs lcWord_4 3,cs 88235808149568 5])
def qw : Plan := cqF 17361376567555543120 7 [lcWord_b,13889101254044434496,17293822573129256960,17361376563513262080,lcWord_H] (cdL [cl F949])
def qx : Plan := cqF 17361464868849324048 7 [11574251042881142784,13889171894432694272,17293910530838237184,17361376564321714176,17361464868040867840] (cdL [cl laneBoundA])
private def v1B : List Nat := [343597383760,lcWord_4,88304527605760]
private theorem cut : Bank.SubRefute v1B lcWord_G 5 := rb874sm lcWord_G 5 v1B
def qy : Plan := .known ⟨lcWord_G,v1B,5⟩ cut
def qz : Plan := fact 9183808320499952 7 [141287252607168,175921860505600,9007199265226752,9183808309952512,9183808320479392]
def q10 : Plan := fact 11574427654092288240 7 [20560,9259542123273830592,11529390970613329920,lcWord_b,lcWord_c]
private def v1C : List Nat := [4629771060558970944,5764695484232912896,5787125521440571392,lcWord_Y]
private theorem cxz : Bank.SubRefute v1C 5787213825968197712 7 := rb874sm 5787213825968197712 7 v1C
def q11 : Plan := .known ⟨5787213825968197712,v1C,7⟩ cxz
private def v1D : List Nat := [4611756388245307392,4629700418014806016,lcWord_d]
private theorem cwH : Bank.SubRefute v1D 4629771061636890624 4 := rb874sm 4629771061636890624 4 v1D
def q12 : Plan := .known ⟨4629771061636890624,v1D,4⟩ cwH
def q13 : Plan := .known ⟨5764695483964477440,v15,5⟩ cxf
def q14 : Plan := cqF 17293910534059479040 7 [11529215048752824320,13835128427247583232,17293822573129236480,17293910530032926720] (cdL [cl F941,cl laneBound1])
set_option maxHeartbeats 1200000 in
def q15 : Plan := cqF lcWord_y 8 [lcWord_G,lcWord_B,36240727893655744,lcWord_t,lcWord_z] (cdL [cl laneBound4,cl laneBound1])
private def v1E : List Nat := [20480,17592186048512,87960930222080]
private theorem cyL : Bank.SubRefute v1E lcWord_C 3 := rb874sm lcWord_C 3 v1E
def q16 : Plan := .known ⟨lcWord_C,v1E,3⟩ cyL
private def v1F : List Nat := [274877907008,70643622084608]
private theorem cuz : Bank.SubRefute v1F lcWord_4 3 := rb874sm lcWord_4 3 v1F
def q17 : Plan := .known ⟨lcWord_4,v1F,3⟩ cuz
private def v1G : List Nat := [4503599628419072,lcWord_k]
private theorem cvi : Bank.SubRefute v1G lcWord_F 3 := rb874sm lcWord_F 3 v1G
def q18 : Plan := .known ⟨lcWord_F,v1G,3⟩ cvi
set_option maxHeartbeats 1200000 in
def q19 : Plan := cqF lcWord_y 8 [lcWord_B,lcWord_W,36240727893655744,45212605339443360,lcWord_z] (cdL [cl laneBound4,cs 9007405415268400 4,cl F950,cs 10547440 5])
def q1A : Plan := cqF 17361517854799724672 7 [4042293376,11574392332281217152,13889242541288620160,17293963310617624576,lcWord_H,17361517850757431296] (cdL [cl laneBoundB])
private def v1H : List Nat := [lcWord_L,lcWord_b,17293822573129236480,17361376563513262080]
private theorem cIn : Bank.SubRefute v1H lcWord_H 6 := rb874sm lcWord_H 6 v1H
def q1B : Plan := .known ⟨lcWord_H,v1H,6⟩ cIn
private def v1I : List Nat := [4042260480,176611750092960,211934100111552,263886817259520,264913582817280]
private def v1J : List Nat := [3233808384,141289400074368,211109453807616,lcWord_e]
private theorem cvo : Bank.SubRefute v1J 211934100111552 6 := rb874sm 211934100111552 6 v1J
private def v1K : List Nat := [176609055252640,lcWord_8,lcWord_B,264913582817280]
private theorem c5P : Bank.SubRefute v1K lcWord_W 5 := rb874sub F947 v1K
private def v1L : List Nat := [1347420160,70644700037184,87962272419840,88304527605760]
private theorem cvp : Bank.SubRefute v1L 88305875046480 5 := rb874sm 88305875046480 5 v1L
private def v1M : List Nat := [1342177280,70369817935872,87960930222080]
private theorem cvq : Bank.SubRefute v1M 87962272419840 4 := rb874sm 87962272419840 4 v1M
set_option maxHeartbeats 1200000 in
private theorem cvn : Bank.SubRefute v1I 264917625139440 9 := rb874typed 264917625139440 9 v1I [(263886817259520,8),(4042322160,7),(211934100111552,7),(lcWord_0,6),(lcWord_W,6),(88305875046480,6),(lcWord_G,5),(lcWord_B,5),(87962272419840,5),(lcWord_8,5)] (ball_cons (rb874sub c5G v1I) (ball_cons (rb874sub c4S v1I) (ball_cons (rb874sub cvo v1I) (ball_cons (rb874sub c4Q v1I) (ball_cons (rb874sub c5P v1I) (ball_cons (rb874sub cvp v1I) (ball_cons (rb874sub c4e v1I) (ball_cons (rb874sub c5F v1I) (ball_cons (rb874sub cvq v1I) (ball_cons (rb874sub c50 v1I) ball_nil))))))))))
def q1C : Plan := .known ⟨264917625139440,v1I,9⟩ cvn
set_option maxHeartbeats 1200000 in
def q1D : Plan := fact 2306018935100731392 8 [lcWord_0,140740709629952,2305843013240225792,2306018933758533632]
def q1E : Plan := fact lcWord_H 6 [4042260480,lcWord_b,lcWord_J,17293822573129236480]
private def v1N : List Nat := [61680,2694881440,lcWord_2,lcWord_0]
private theorem cvB : Bank.SubRefute v1N 4042322160 7 := rb874sm 4042322160 7 v1N
def q1F : Plan := .known ⟨4042322160,v1N,7⟩ cvB
private def v1O : List Nat := [175921860485120,lcWord_10,lcWord_m]
private theorem cv6 : Bank.SubRefute v1O lcWord_6 4 := rb874sm lcWord_6 4 v1O
def q1G : Plan := .known ⟨lcWord_6,v1O,4⟩ cv6
private def v1P : List Nat := [2684395520,175921860485120,lcWord_10,11529215048752824320]
private theorem cxU : Bank.SubRefute v1P lcWord_6 4 := rb874sm lcWord_6 4 v1P
def q1H : Plan := .known ⟨lcWord_6,v1P,4⟩ cxU
private def v1Q : List Nat := [2684395520,lcWord_V,11529215048752824320,lcWord_m]
private theorem cyK : Bank.SubRefute v1Q lcWord_6 4 := rb874sm lcWord_6 4 v1Q
def q1I : Plan := .known ⟨lcWord_6,v1Q,4⟩ cyK
set_option maxHeartbeats 1200000 in
def q1J : Plan := cqF 12731852758595969184 8 [1157425104503701504,lcWord_D,12682312475488591872,12731676149540716544,12731852755631603712] (cdL [cl laneBoundC,cs lcWord_6 3])
def q1K : Plan := cqF lcWord_y 7 [10547440,lcWord_G,lcWord_B,36240727893655744,lcWord_t,lcWord_z] (cdL [cl laneBound5,cl laneBound8])
private def v1R : List Nat := [1152939097061330944,lcWord_V,lcWord_O,lcWord_f]
private theorem cyt : Bank.SubRefute v1R lcWord_1 5 := rb874sm lcWord_1 5 v1R
def q1L : Plan := .known ⟨lcWord_1,v1R,5⟩ cyt
def q1M : Plan := cqF 3472540227093921792 7 [lcWord_e,2315026818062614528,3459028397416513536,lcWord_L,3472540226285469696] (cdL [cl laneBoundA])
def q1N : Plan := fact 13889313181689495744 7 [9259542121126330496,13835058055282163712,lcWord_T,13889101250823192576,lcWord_7,13889313181685284992]
private def v1S : List Nat := [805318656,1152939097061330944,lcWord_O,lcWord_f]
private theorem cyA : Bank.SubRefute v1S lcWord_1 5 := rb874sm lcWord_1 5 v1S
def q1O : Plan := .known ⟨lcWord_1,v1S,5⟩ cyA
def q1P : Plan := cqF 17361588498421809280 7 [11574392332281217152,13889313184910704768,17294033679361802240,lcWord_H,17361588494379515904,17361588497074389120] (cdL [cs 13889313184910704768 6])
private def v1T : List Nat := [1152939097061330944,lcWord_O,lcWord_f,3458817290915553280]
private theorem czq : Bank.SubRefute v1T lcWord_1 5 := rb874sm lcWord_1 5 v1T
def q1Q : Plan := .known ⟨lcWord_1,v1T,5⟩ czq
def q1R : Plan := cqF lcWord_y 7 [10547440,lcWord_B,lcWord_W,36240727893655744,45212605339443360,lcWord_z] (cdL [cl laneBound5])
private def v1U : List Nat := [61440,2684395520,3221274624,4026531840]
private theorem cx1 : Bank.SubRefute v1U lcWord_0 5 := rb874sm lcWord_0 5 v1U
def q1S : Plan := .known ⟨lcWord_0,v1U,5⟩ cx1
def q1T : Plan := cqF 8133765841161289728 7 [547356672,2351055615089967104,4665941144830476288,8070714415575465984,8133500927578472448] (cdL [cs 8070573678087110656 5])
private def v1V : List Nat := [61680,15728880,2694881440,lcWord_2,4042260480]
private theorem cx4 : Bank.SubRefute v1V 4042322160 7 := rb874sm 4042322160 7 v1V
def q1U : Plan := .known ⟨4042322160,v1V,7⟩ cx4
private def v1W : List Nat := [lcWord_g,13835269163662213120,17293822571787059200,lcWord_P]
private theorem czp : Bank.SubRefute v1W lcWord_X 6 := rb874sm lcWord_X 6 v1W
def q1V : Plan := .known ⟨lcWord_X,v1W,6⟩ czp
set_option maxHeartbeats 1200000 in
def q1W : Plan := fact 17361641203039207424 8 [5787213551094464512,11574427651944742912,lcWord_Q,13889312906811539456,17294086452698677248,17361376564334297088,17361641202218172416]
private def v1X : List Nat := [2684395520,lcWord_6,13835269163662213120,17293822571787059200]
private theorem cxX : Bank.SubRefute v1X lcWord_X 7 := rb874sm lcWord_X 7 v1X
def q1X : Plan := .known ⟨lcWord_X,v1X,7⟩ cxX
set_option maxHeartbeats 1200000 in
def q1Y : Plan := fact 17361641481138339840 8 [4042260480,lcWord_n,13889313184910671872,17294086455919902720,lcWord_H,lcWord_j]
def q1Z : Plan := fact 4042281152 7 [808456192,1347440704,4026552320,4042260480]
private def v1Y : List Nat := [808464432,2694881440,lcWord_0,4042260480]
private theorem cui : Bank.SubRefute v1Y 4042322160 7 := rb874sm 4042322160 7 v1Y
def q1a : Plan := .known ⟨4042322160,v1Y,7⟩ cui
def q1b : Plan := cqF 4629788654091391040 7 [1346392128,17592454483968,4611773980699807744,4629700418283241472] (cdL [cl laneBoundD,cs 4611773980699807744 5])
def q1c : Plan := cqF 16204198714651222176 7 [lcWord_s,lcWord_I,16141147357784875008,16203951461973884928,16204198711956340736] (cdL [cs 16141147357784875008 6])
private def v1Z : List Nat := [206158430208,9007336695791616,lcWord_l]
private theorem cxN : Bank.SubRefute v1Z 13511005043687424 5 := rb874sm 13511005043687424 5 v1Z
def q1d : Plan := .known ⟨13511005043687424,v1Z,5⟩ cxN
private def v1a : List Nat := [61440,1342197760,3221274624,4026531840]
private theorem czd : Bank.SubRefute v1a lcWord_0 5 := rb874sm lcWord_0 5 v1a
def q1e : Plan := .known ⟨lcWord_0,v1a,5⟩ czd
private def v1b : List Nat := [lcWord_8,lcWord_D,lcWord_5,lcWord_7]
private def v1c : List Nat := [49344,2155905152,3221274624]
private theorem cv8 : Bank.SubRefute v1c lcWord_2 4 := rb874sm lcWord_2 4 v1c
private def v1d : List Nat := [824633721024,lcWord_v,lcWord_p]
private theorem cv9 : Bank.SubRefute v1d lcWord_K 4 := rb874sm lcWord_K 4 v1d
private def v1e : List Nat := [lcWord_M,lcWord_10,lcWord_Q]
private theorem cvA : Bank.SubRefute v1e lcWord_5 3 := rb874sm lcWord_5 3 v1e
set_option maxHeartbeats 1200000 in
private theorem cv7 : Bank.SubRefute v1b lcWord_A 8 := rb874typed lcWord_A 8 v1b [(lcWord_2,5),(lcWord_K,5),(lcWord_4,4),(lcWord_5,4)] (ball_cons (rb874sub cv8 v1b) (ball_cons (rb874sub cv9 v1b) (ball_cons (rb874sub cuC v1b) (ball_cons (rb874sub cvA v1b) ball_nil))))
def q1f : Plan := .known ⟨lcWord_A,v1b,8⟩ cv7
def q1g : Plan := cqF 17361376567555543120 7 [20560,lcWord_b,13889101254044434496,17293822573129256960,17361376563513262080] (cdL [cl laneBoundA])
private def v1f : List Nat := [1879076864,lcWord_V,lcWord_Z,8070450534126977024,8070573677550239744]
private def v1g : List Nat := [28672,35184372097024,lcWord_R,123145302310912]
private theorem cw9 : Bank.SubRefute v1g 123145302339584 4 := rb874sm 123145302339584 4 v1g
private def v1h : List Nat := [1342197760,lcWord_Z,5764607524376412160,lcWord_g]
private theorem cwA : Bank.SubRefute v1h lcWord_9 4 := rb874sm lcWord_9 4 v1h
set_option maxHeartbeats 1200000 in
private theorem cw7 : Bank.SubRefute v1f 8070573679429316608 8 := rb874typed 8070573679429316608 8 v1f [(lcWord_1,6),(123145302339584,5),(lcWord_9,5),(8070573677550239744,4),(lcWord_C,4),(1879076864,3)] (ball_cons (rb874sub cw8 v1f) (ball_cons (rb874sub cw9 v1f) (ball_cons (rb874sub cwA v1f) (ball_cons (rb874sub cuI v1f) (ball_cons (rb874sub cwB v1f) (ball_cons (rb874sub cuJ v1f) ball_nil))))))
def q1h : Plan := .known ⟨8070573679429316608,v1f,8⟩ cw7
def q1i : Plan := cqF 17361587673788104704 7 [11574391782525403136,13889312360277000192,16186148170770726912,17294033679361818624,lcWord_H,17361587669745795072] (cdL [cl laneBoundA,cl F949])
def q1j : Plan := cqF 13853283838127554624 7 [lcWord_10,lcWord_5,13853072457017065472,13853283834902085632] (cdL [cl F937,cl laneBound4])
def q1k : Plan := fact 17361641477365567504 7 [lcWord_c,lcWord_7,17294086452161810432,17361376563782746112,lcWord_j]
def q1l : Plan := cqF 13835269165541289984 7 [9223512777027526656,13835058059308695552,lcWord_Q,lcWord_5] (cdL [cl F938])
def q1m : Plan := cqF lcWord_A 7 [lcWord_D,lcWord_5,13871228142774943872,lcWord_J,lcWord_7] (cdL [cl laneBound4])
def q1n : Plan := cqF 3526318509052145904 7 [54043195541029056,2350879006034763936,3458764514625859584,3526318508231098368,3526318509052133376] (cdL [cl laneBoundA,cl F949])
private def v1i : List Nat := [808464432,52982716575792,lcWord_s,lcWord_1,3472328295419215872]
private theorem cwO : Bank.SubRefute v1i lcWord_N 7 := rb874sm lcWord_N 7 v1i
def q1o : Plan := .known ⟨lcWord_N,v1i,7⟩ cwO
set_option maxHeartbeats 1200000 in
def q1p : Plan := fact 67553998452879600 8 [61680,lcWord_0,45035998968586400,54043198762303680,67553994410557440,67553998452817920]
def q1q : Plan := fact 13889313181689495744 7 [9259542121126330496,lcWord_Q,lcWord_T,13889101250823192576,lcWord_7]
set_option maxHeartbeats 1200000 in
def q1r : Plan := cqF 17361641477904531456 8 [808452096,11574427651936354304,lcWord_7,17294086452698677248,17361376564321714176] (cdL [cl laneBoundE])
private def v1j : List Nat := [3145728,9007199256838144]
private theorem cxG : Bank.SubRefute v1j lcWord_F 3 := rb874sm lcWord_F 3 v1j
def q1s : Plan := .known ⟨lcWord_F,v1j,3⟩ cxG
def q1t : Plan := fact 13848780166558384176 7 [9232520111038922784,lcWord_Q,13848568854167420928,13848780166555238400]
def q1u : Plan := cqF 17294086452698689536 7 [11529390968465793024,lcWord_Q,17293822569908011008,lcWord_P] (cdL [cl F943])
def q1v : Plan := cqF 67765925292589248 7 [lcWord_M,22588641764196416,lcWord_h,lcWord_S,67765925276811264] (cd874Transfer laneBoundF)
set_option maxHeartbeats 1200000 in
def q1w : Plan := fact 3458887659928186880 8 [lcWord_V,lcWord_O,lcWord_1,3458887659122851840]
private def v1k : List Nat := [lcWord_8,lcWord_K,lcWord_D,lcWord_J,lcWord_7]
private def v1l : List Nat := [824633721024,141287244202112,lcWord_e]
private theorem cuy : Bank.SubRefute v1l lcWord_8 4 := rb874sm lcWord_8 4 v1l
private def v1m : List Nat := [lcWord_4,18014673391583296,4629700418014806016,lcWord_d]
private theorem cx6 : Bank.SubRefute v1m lcWord_3 4 := rb874sm lcWord_3 4 v1m
private def v1n : List Nat := [824633721024,lcWord_v,lcWord_u,lcWord_p]
private theorem cx7 : Bank.SubRefute v1n lcWord_K 3 := rb874sm lcWord_K 3 v1n
private def v1o : List Nat := [49344,12583104,2155905152,3233808384]
private theorem cx8 : Bank.SubRefute v1o lcWord_2 3 := rb874sm lcWord_2 3 v1o
private def v1p : List Nat := [lcWord_e,lcWord_p,9259542121117908992,lcWord_o]
private theorem cx9 : Bank.SubRefute v1p lcWord_7 3 := rb874sm lcWord_7 3 v1p
private theorem cG0 : Bank.SubRefute v1k lcWord_A 7 := rb874typed lcWord_A 7 v1k [(lcWord_8,5),(lcWord_4,4),(lcWord_3,5),(lcWord_K,4),(lcWord_2,4),(lcWord_7,4)] (ball_cons (rb874sub cuy v1k) (ball_cons (rb874sub cuz v1k) (ball_cons (rb874sub cx6 v1k) (ball_cons (rb874sub cx7 v1k) (ball_cons (rb874sub cx8 v1k) (ball_cons (rb874sub cx9 v1k) ball_nil))))))
def q1x : Plan := .known ⟨lcWord_A,v1k,7⟩ cG0
private def v1q : List Nat := [61440,805318656,2684395520,4026531840]
private theorem cxl : Bank.SubRefute v1q lcWord_0 5 := rb874sm lcWord_0 5 v1q
def q1y : Plan := .known ⟨lcWord_0,v1q,5⟩ cxl
private def v1r : List Nat := [1152921504875282432,lcWord_V,lcWord_O,lcWord_f]
private theorem cz4 : Bank.SubRefute v1r lcWord_1 5 := rb874sm lcWord_1 5 v1r
def q1z : Plan := .known ⟨lcWord_1,v1r,5⟩ cz4
set_option maxHeartbeats 1200000 in
def q20 : Plan := fact 3472487244377407680 8 [2314991496251605120,3458975620858429440,lcWord_L,3472487243568906240]
def q21 : Plan := cqF 13563781614465264 7 [12632256,52776558194688,9042521076310176,13510798897840128,13563781598674944] (cdL [cl F951])
def q22 : Plan := cqF 17361588498421776384 7 [5787196166140592128,13889313184910671872,17294033679361769472,lcWord_H,17361588494379515904] (cdL [cl laneBoundC])
def q23 : Plan := cqF 3472275316744974576 7 [lcWord_2,2314850211163316384,2314850211163336944,3458764517847134208,3472275312702652416,3472275316744912896] (cdL [cl laneBoundA,cs lcWord_0 4])
def q24 : Plan := cqF lcWord_A 7 [lcWord_8,lcWord_3,lcWord_5,lcWord_J,lcWord_7] (cdL [cl laneBound4])
set_option maxHeartbeats 1200000 in
def q25 : Plan := fact 87964956815360 8 [4026531840,70371965452288,87960930222080,87962272419840]
def q26 : Plan := cqF 229595814035456 7 [4042260480,141289939009536,211934100062208,228702445109248] (cdL [cs 70644700020736 3])
def q27 : Plan := cqF 264917625077760 7 [176611750051840,211934100062208,263886817198080,264913582817280] (cdL [cs 70644700020736 3])
def q28 : Plan := cqF 67553994426347760 7 [61440,45035996284231840,54043195541078208,67553994410557440,lcWord_S] (cdL [cl laneBound2])
set_option maxHeartbeats 1200000 in
def q29 : Plan := cqF 17361641481138339840 8 [67555025218437120,lcWord_n,13889313184910671872,lcWord_H,lcWord_j] (cdL [cl laneBound2,cs 4629771061636890624 4])
private def v1s : List Nat := [lcWord_U,45036683478958240,lcWord_S,67555025202708480]
private theorem cuk : Bank.SubRefute v1s 67555025218437360 6 := rb874sm 67555025218437360 6 v1s
def q2A : Plan := .known ⟨67555025218437360,v1s,6⟩ cuk
set_option maxHeartbeats 1200000 in
def q2B : Plan := cqF 17361641481138339840 8 [3472328296227667968,lcWord_n,17294086455919902720,lcWord_H,lcWord_j] (cdL [cs lcWord_H 6,cl laneBound9,cl laneBound2,cs 4042260480 4])
def q2C : Plan := cqF 4665800408420073664 7 [lcWord_Z,lcWord_3,4665729215042158592,lcWord_w] (cdL [cl F937,cl laneBound4])
set_option maxHeartbeats 1200000 in
def q2D : Plan := fact 3458887659928186880 8 [lcWord_R,1153009465805524992,lcWord_O,3458887659122851840]
private def v1t : List Nat := [lcWord_3,lcWord_D,lcWord_5,lcWord_J,lcWord_7]
private def v1u : List Nat := [lcWord_4,141287244202112,lcWord_M,lcWord_e]
private theorem cyX : Bank.SubRefute v1u lcWord_8 4 := rb874sm lcWord_8 4 v1u
private def v1v : List Nat := [18014673391583296,lcWord_v,lcWord_u,lcWord_p]
private theorem cyY : Bank.SubRefute v1v lcWord_K 3 := rb874sm lcWord_K 3 v1v
private def v1w : List Nat := [1077952576,2155905152,3221274624,3233808384]
private theorem cyZ : Bank.SubRefute v1w lcWord_2 3 := rb874sm lcWord_2 3 v1w
private def v1x : List Nat := [lcWord_Z,lcWord_10,13835058058503389184,lcWord_Q]
private theorem cya : Bank.SubRefute v1x lcWord_5 3 := rb874sm lcWord_5 3 v1x
private def v1y : List Nat := [lcWord_d,9259542121117908992,lcWord_Q,lcWord_o]
private theorem cyb : Bank.SubRefute v1y lcWord_7 3 := rb874sm lcWord_7 3 v1y
set_option maxHeartbeats 1200000 in
private theorem cyW : Bank.SubRefute v1t lcWord_A 8 := rb874typed lcWord_A 8 v1t [(lcWord_3,6),(lcWord_4,4),(lcWord_8,5),(lcWord_K,4),(lcWord_2,4),(lcWord_5,4),(lcWord_7,4)] (ball_cons (rb874sub c9s v1t) (ball_cons (rb874sub cuC v1t) (ball_cons (rb874sub cyX v1t) (ball_cons (rb874sub cyY v1t) (ball_cons (rb874sub cyZ v1t) (ball_cons (rb874sub cya v1t) (ball_cons (rb874sub cyb v1t) ball_nil)))))))
def q2E : Plan := .known ⟨lcWord_A,v1t,8⟩ cyW
def q2F : Plan := cqF 13835269989369692352 7 [4611756663123230784,13835058058503389184,lcWord_5,13835269986148417536] (cd874Transfer laneBoundG)
def q2G : Plan := cqF 11574462975903318208 7 [9259612766895915200,11529426154985406464,lcWord_b,11574392332281217152,11574462973208428544] (cdL [cl laneBound4])
private def v1z : List Nat := [1342177280,2684395520,3221274624,4026531840]
private theorem cz5 : Bank.SubRefute v1z lcWord_0 5 := rb874sm lcWord_0 5 v1z
def q2H : Plan := .known ⟨lcWord_0,v1z,5⟩ cz5
private def v20 : List Nat := [1157442765409226768,lcWord_9,lcWord_i,lcWord_Y]
private theorem cB0 : Bank.SubRefute v20 lcWord_E 7 := rb874sm lcWord_E 7 v20
def q2I : Plan := .known ⟨lcWord_E,v20,7⟩ cB0
def q2J : Plan := cqF lcWord_y 7 [10547440,lcWord_B,9060181973413936,lcWord_t,45212605339443360,lcWord_z] (cdL [cs 88235808149568 5])
def q2K : Plan := cqF 12731852758595969184 7 [2964365472,49540283107377312,lcWord_D,lcWord_I,12731676149540716544,12731852755631603712] (cdL [cl laneBoundB])
private def v21 : List Nat := [lcWord_U,lcWord_s,lcWord_L,3472328295419215872]
private theorem cur : Bank.SubRefute v21 lcWord_N 7 := rb874sm lcWord_N 7 v21
def q2L : Plan := .known ⟨lcWord_N,v21,7⟩ cur
def q2M : Plan := cqF 4042322160 7 [15728880,808464432,2694881440,4042260480] (cdL [cs lcWord_0 5])
private def v22 : List Nat := [lcWord_W,lcWord_I,lcWord_A,lcWord_a,lcWord_j]
private def v23 : List Nat := [lcWord_B,lcWord_6,lcWord_5,lcWord_P]
private def v24 : List Nat := [61440,2684395520,3221274624]
private theorem c4N : Bank.SubRefute v24 lcWord_0 5 := rb874sm lcWord_0 5 v24
private def v25 : List Nat := [52776558145536,lcWord_V,lcWord_f]
private theorem cv4 : Bank.SubRefute v25 lcWord_1 5 := rb874sm lcWord_1 5 v25
private def v26 : List Nat := [lcWord_C,lcWord_Z,lcWord_g]
private theorem cv5 : Bank.SubRefute v26 lcWord_9 4 := rb874sm lcWord_9 4 v26
set_option maxHeartbeats 1200000 in
private theorem cc2 : Bank.SubRefute v23 lcWord_a 8 := rb874typed lcWord_a 8 v23 [(lcWord_0,6),(lcWord_1,6),(lcWord_B,5),(lcWord_9,5),(lcWord_6,5),(lcWord_C,4)] (ball_cons (rb874sub c4N v23) (ball_cons (rb874sub cv4 v23) (ball_cons (rb874sub c5F v23) (ball_cons (rb874sub cv5 v23) (ball_cons (rb874sub cv6 v23) (ball_cons (rb874sub cu8 v23) ball_nil))))))
private def v27 : List Nat := [52982716575792,lcWord_s,lcWord_1,3472328295419215872]
private theorem cvC : Bank.SubRefute v27 lcWord_N 7 := rb874sm lcWord_N 7 v27
private def v28 : List Nat := [lcWord_G,lcWord_3,lcWord_9,lcWord_Y]
private theorem cAw : Bank.SubRefute v28 lcWord_E 7 := rb874sm lcWord_E 7 v28
private def v29 : List Nat := [206158430256,9007336695791648,lcWord_l]
private theorem c5d : Bank.SubRefute v29 lcWord_U 5 := rb874sm lcWord_U 5 v29
private def v2A : List Nat := [lcWord_t,lcWord_u,67553994410557440]
private theorem c6q : Bank.SubRefute v2A lcWord_S 4 := rb874sub F949 v2A
set_option maxHeartbeats 1200000 in
private theorem cv3 : Bank.SubRefute v22 lcWord_11 11 := rb874typed lcWord_11 11 v22 [(lcWord_a,9),(lcWord_A,9),(4042322160,8),(lcWord_N,8),(lcWord_E,8),(lcWord_U,6),(lcWord_0,6),(lcWord_1,6),(lcWord_W,6),(lcWord_G,5),(lcWord_B,5),(lcWord_S,5),(lcWord_9,5),(lcWord_2,5),(lcWord_K,5),(lcWord_L,5),(lcWord_6,5),(lcWord_4,4),(lcWord_F,4),(lcWord_C,4)] (ball_cons (rb874sub cc2 v22) (ball_cons (rb874sub cv7 v22) (ball_cons (rb874sub cvB v22) (ball_cons (rb874sub cvC v22) (ball_cons (rb874sub cAw v22) (ball_cons (rb874sub c5d v22) (ball_cons (rb874sub c4N v22) (ball_cons (rb874sub cv4 v22) (ball_cons (rb874sub c5P v22) (ball_cons (rb874sub c4e v22) (ball_cons (rb874sub c5F v22) (ball_cons (rb874sub c6q v22) (ball_cons (rb874sub cv5 v22) (ball_cons (rb874sub cv8 v22) (ball_cons (rb874sub cv9 v22) (ball_cons (rb874sub c8L v22) (ball_cons (rb874sub cv6 v22) (ball_cons (rb874sub cuC v22) (ball_cons (rb874sub cuV v22) (ball_cons (rb874sub cu8 v22) ball_nil))))))))))))))))))))
def q2N : Plan := .known ⟨lcWord_11,v22,11⟩ cv3
private def v2B : List Nat := [lcWord_8,lcWord_D,lcWord_5,lcWord_J,lcWord_7]
private def v2C : List Nat := [lcWord_4,lcWord_Z,4629700418014806016,lcWord_d]
private theorem cyj : Bank.SubRefute v2C lcWord_3 4 := rb874sm lcWord_3 4 v2C
private def v2D : List Nat := [49344,2155905152,3221274624,3233808384]
private theorem cyk : Bank.SubRefute v2D lcWord_2 3 := rb874sm lcWord_2 3 v2D
private def v2E : List Nat := [9259400836029612032,13835058058503389184,lcWord_o]
private theorem cyl : Bank.SubRefute v2E lcWord_J 2 := rb874sm lcWord_J 2 v2E
private theorem cG3 : Bank.SubRefute v2B lcWord_A 7 := rb874typed lcWord_A 7 v2B [(lcWord_8,5),(lcWord_4,4),(lcWord_3,5),(lcWord_K,4),(lcWord_2,4),(lcWord_J,3)] (ball_cons (rb874sub c50 v2B) (ball_cons (rb874sub cuC v2B) (ball_cons (rb874sub cyj v2B) (ball_cons (rb874sub cx7 v2B) (ball_cons (rb874sub cyk v2B) (ball_cons (rb874sub cyl v2B) ball_nil))))))
def q2O : Plan := .known ⟨lcWord_A,v2B,7⟩ cG3
set_option maxHeartbeats 1200000 in
def q2P : Plan := fact 17343503456290242560 8 [4042293248,141287244201984,11574392332281217024,13871228142779138048,17293963310617624576,17343503452247949312]
def q2Q : Plan := cqF 3472487244377358336 7 [lcWord_e,2314991496251572224,3458975620858380288,3472487243568906240] (cdL [cl laneBound2])
def q2R : Plan := .known ⟨lcWord_2,v1c,4⟩ cv8
private def v2F : List Nat := [49152,2684395520,3221274624,4026531840]
private theorem cyg : Bank.SubRefute v2F lcWord_0 5 := rb874sm lcWord_0 5 v2F
def q2S : Plan := .known ⟨lcWord_0,v2F,5⟩ cyg
def q2T : Plan := cqF 17361587673788104704 7 [lcWord_M,11574391782525403136,13889312360277000192,17294033679361818624,17361587669745795072] (cdL [cl laneBoundA])
private def v2G : List Nat := [lcWord_0,lcWord_B,lcWord_6,lcWord_5,lcWord_P]
private def v2H : List Nat := [805318656,52776558145536,lcWord_V,lcWord_f]
private theorem cwK : Bank.SubRefute v2H lcWord_1 5 := rb874sm lcWord_1 5 v2H
private def v2I : List Nat := [1342197760,lcWord_C,lcWord_Z,lcWord_g]
private theorem cwM : Bank.SubRefute v2I lcWord_9 4 := rb874sm lcWord_9 4 v2I
private def v2J : List Nat := [2684395520,175921860485120,lcWord_10,lcWord_m]
private theorem cwN : Bank.SubRefute v2J lcWord_6 4 := rb874sm lcWord_6 4 v2J
set_option maxHeartbeats 1200000 in
private theorem cwJ : Bank.SubRefute v2G lcWord_a 8 := rb874typed lcWord_a 8 v2G [(lcWord_0,6),(lcWord_1,6),(lcWord_B,5),(lcWord_9,5),(lcWord_6,5),(lcWord_C,4)] (ball_cons (rb874sub c4N v2G) (ball_cons (rb874sub cwK v2G) (ball_cons (rb874sub cwL v2G) (ball_cons (rb874sub cwM v2G) (ball_cons (rb874sub cwN v2G) (ball_cons (rb874sub cwB v2G) ball_nil))))))
def q2U : Plan := .known ⟨lcWord_a,v2G,8⟩ cwJ
set_option maxHeartbeats 1200000 in
def q2V : Plan := fact 263886817259520 8 [175924544839680,211109453807616,263882790666240,lcWord_B]
def q2W : Plan := fact lcWord_y 7 [lcWord_G,lcWord_B,lcWord_W,36240727893655744,lcWord_z]
def q2X : Plan := fact 17361641481138339840 7 [264913582817280,5787213827046113280,13889313184910671872,17294086455919902720,lcWord_j]
set_option maxHeartbeats 1200000 in
def q2Y : Plan := fact lcWord_r 8 [lcWord_M,lcWord_B,2306018931611049984,3459028396611207168]
set_option maxHeartbeats 1200000 in
def q2Z : Plan := fact 87964956815360 8 [2684395520,4026531840,lcWord_0,70371965452288]
set_option maxHeartbeats 1200000 in
def q2a : Plan := cqF 17361553176610734080 8 [4042260480,lcWord_i,13889242541288587264,17293998494989680640,lcWord_H] (cdL [cs lcWord_L 5,cl laneBoundH])
def q2b : Plan := cqF lcWord_A 7 [lcWord_2,lcWord_3,lcWord_5,lcWord_J,lcWord_7] (cdL [cl laneBound5])
def q2c : Plan := .known ⟨lcWord_8,vc,4⟩ cwn
set_option maxHeartbeats 1200000 in
def q2d : Plan := cqF 13511009082863856 8 [lcWord_2,lcWord_0,4042322160,9007201949581312,9007339388575904,13510802924371968] (cdL [cs lcWord_0 4,cl laneBoundE,cs 13510802924371968 6])
def q2e : Plan := cqF lcWord_A 7 [lcWord_2,lcWord_3,lcWord_D,lcWord_5,lcWord_J] (cdL [cl laneBoundD])
def q2f : Plan := cqF 13511005312135184 7 [268447744,271593488,4503668616335376,13510799153692672] (cdL [cs 13510799153692672 5,cl laneBoundH])
def q2g : Plan := fact lcWord_A 7 [lcWord_2,lcWord_8,lcWord_D,lcWord_5,lcWord_J]
def q2h : Plan := cqF 67766131451019504 7 [15778032,lcWord_M,45177420967346336,lcWord_h,lcWord_S] (cdL [cl laneBoundE])
def q2i : Plan := cqF 13902824186733134064 7 [15728880,9268549457822089376,lcWord_Q,13889313181689446592,13902612049708449792] (cdL [cl laneBoundE])
private def v2K : List Nat := [61440,11529390967928954880,lcWord_T,17293822569102704640]
private theorem cwZ : Bank.SubRefute v2K lcWord_x 7 := rb874sm lcWord_x 7 v2K
def q2j : Plan := .known ⟨lcWord_x,v2K,7⟩ cwZ
def q2k : Plan := fact 16204198711971021024 7 [14680288,4629771060563148864,13889313181689446592,16141147355100479488,16203951459293724672]
set_option maxHeartbeats 1200000 in
def q2l : Plan := fact 12731852758595969184 8 [2964365472,lcWord_D,lcWord_I,12682312475488591872,12731676149540716544]
def q2m : Plan := fact 4665800408420073664 6 [1086341312,lcWord_v,lcWord_Z,4665729215042158592,lcWord_w]
private def v2L : List Nat := [808452096,2694840320,4026531840]
private theorem cun : Bank.SubRefute v2L 4042260480 4 := rb874sm 4042260480 4 v2L
def q2n : Plan := .known ⟨4042260480,v2L,4⟩ cun
private def v2M : List Nat := [4042322160,lcWord_W,lcWord_I,lcWord_A,lcWord_a,lcWord_j]
private def v2N : List Nat := [61680,176609055252640,lcWord_8,lcWord_B,264913582817280]
private theorem cwQ : Bank.SubRefute v2N lcWord_W 5 := rb874sm lcWord_W 5 v2N
private def v2O : List Nat := [4042260480,lcWord_b,lcWord_J,17293822573129236480,17361376563513262080]
private theorem cwR : Bank.SubRefute v2O lcWord_H 5 := rb874sm lcWord_H 5 v2O
private def v2P : List Nat := [2694881440,176609055252640,lcWord_D,lcWord_6,lcWord_c]
private theorem cwS : Bank.SubRefute v2P lcWord_I 5 := rb874sm lcWord_I 5 v2P
private def v2Q : List Nat := [3145776,206158430256,9007336695791648,lcWord_l]
private theorem cwT : Bank.SubRefute v2Q lcWord_U 4 := rb874sm lcWord_U 4 v2Q
private def v2R : List Nat := [15728640,lcWord_t,lcWord_u,67553994410557440]
private theorem cwU : Bank.SubRefute v2R lcWord_S 4 := rb874sm lcWord_S 4 v2R
private def v2S : List Nat := [20560,lcWord_4,lcWord_C,88304527605760]
private theorem cwW : Bank.SubRefute v2S lcWord_G 4 := rb874sm lcWord_G 4 v2S
set_option maxHeartbeats 1200000 in
private theorem cwI : Bank.SubRefute v2M lcWord_11 10 := rb874typed lcWord_11 10 v2M [(lcWord_a,9),(4042322160,8),(lcWord_N,8),(lcWord_E,8),(lcWord_0,6),(lcWord_2,5),(lcWord_W,6),(lcWord_H,6),(lcWord_I,6),(lcWord_U,5),(lcWord_S,5),(lcWord_L,5),(lcWord_G,5)] (ball_cons (rb874sub cwJ v2M) (ball_cons (rb874sub cvB v2M) (ball_cons (rb874sub cwO v2M) (ball_cons (rb874sub cwP v2M) (ball_cons (rb874sub c4N v2M) (ball_cons (rb874sub cv8 v2M) (ball_cons (rb874sub cwQ v2M) (ball_cons (rb874sub cwR v2M) (ball_cons (rb874sub cwS v2M) (ball_cons (rb874sub cwT v2M) (ball_cons (rb874sub cwU v2M) (ball_cons (rb874sub cwV v2M) (ball_cons (rb874sub cwW v2M) ball_nil)))))))))))))
def q2o : Plan := .known ⟨lcWord_11,v2M,10⟩ cwI
private def v2T : List Nat := [805318656,lcWord_V,lcWord_O,3458817290915553280]
private theorem cxY : Bank.SubRefute v2T lcWord_1 5 := rb874sm lcWord_1 5 v2T
def q2p : Plan := .known ⟨lcWord_1,v2T,5⟩ cxY
def q2q : Plan := cqF lcWord_A 7 [lcWord_D,lcWord_5,lcWord_J,13889101254044467392,lcWord_7] (cdL [cl laneBound5,cs lcWord_3 4])
def d0 : Plan := (.split [qH,e,qZ,q3,q6,e])
def d1 : Plan := (u 2 1 qE)
def d2 : Plan := (.split [q14,e,q8,e,e,qE,qS,e,qQ])
def d3 : Plan := (.split [ql,q12,ql,e,e,q12])
def d4 : Plan := (.split [e,qW,q7,qF,q5,e,e,e,e,qF])
def d5 : Plan := (.split [qU,qK,q7,e,e])
def d6 : Plan := (.split [qU,q8,qH,q8,qE,q8])
def d7 : Plan := (.split [qH,qS,e,e,e,e,q1p])
def d8 : Plan := (layer 8 [(20,qS),(1,q9)])
def d9 : Plan := (u 3 7 qE)
def dA : Plan := (layer 16 [(66,qS),(1,q1F),(8,qR)])
def dB : Plan := (.split [qA,qS,q3,e])
def dC : Plan := (.split [qU,q1,e,ql,qU,ql,qU,q0,q9,qU,e,q1n,e,qU])
def dD : Plan := (.split [e,e,e,qr,e,q1W,q1z,qf,q18,q1Q,e])
def dE : Plan := (.split [e,qS,qS,qS,qz,qY,qY,e])
def dF : Plan := (.split [q6,q5,qY,qR,q7,qY,e])
def dG : Plan := (.split [q8,q7,e,qS,q1L,q7,qS,q7,q7,e,e,qS])
def dH : Plan := (.split [qU,e,qU,qE,qE,qE])
def dI : Plan := (.split [qi,e,q1d,q1S,q1d])
def dJ : Plan := (.split [e,q2O,qY,qi,e,e])
def dK : Plan := (.split [q1X,qU,qQ,qQ,qH])
def dL : Plan := (.split [qR,e,q2d,e,e,e,e,e,q5,e])
def dM : Plan := (.split [qV,e,qU,qH,qH,e,qX,q1T,q7])
def dN : Plan := (.split [q8,q7,qU,qF,q7,qH,e])
def dO : Plan := (.split [e,e,qU,e,qU,q1Y,e,q1T,q1s,qU,qU,q7,q1S])
end A.Pivot
namespace A.Pivot.R0
open FrontPlan
def s1 := mv rb 3088
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := viaPlan q0
end A.Pivot.R0
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part0 : FrontPlan.Safe ct 11 (rk.getD 0 blank) := R0.h1
end A.Pivot
namespace A.Pivot.R1
open FrontPlan
def t3 : Plan := .split [q3,q4,q5,q4,q6,q4,q7,q4,q8,q4,q9,e,qA,qB,q4,q4]
def t2 : Plan := .split [q1,q2,t3,q4,qC,q2,qC,q4,q1,q2,qD,q4,qC,(layer 15 [(23216,qE),(8,q6),(1,q5),(256,q2)]),(.split [qF,e,e,q8,q8,e,q2,e,qH,qE,q8,qG]),qI,qI,(.split [q2,e,e,e,qJ,e,q2,q7,e,e,qL,e,e,qE,e,e,e,qE,qK,e,e]),q2]
def t5 : Plan := .split [qM,q5,qN,q5,qC,q5,qI,q5,qI,qI,(.split [qQ,qO,e,q5,q5,qP]),e,qC,qC,qI,qI,qI,(.split [q5,q5,q8,e,q5,qO,e,e,e,q3,e,q5]),(layer 16 [(8,q3),(3,q7),(64,qR),(1024,qS)]),(.split [q5,qS,qS,qU,qQ,e,q7,q5,qS,q5,e,qT,e,q5,e,e,q5]),q5]
def t6 : Plan := .split [qV,q7,qW,qW,q1,q7,qI,q7,qI,qI,qW,qW,q7,q7,qI,(.split [q7,e,e,q6,e,e,q7,e,e,e,qE,q6]),qC,(layer 19 [(499001,q7),(66,qS),(4,qV),(512,qX)]),q7]
def t8 : Plan := .split [qN,q9,(.split [e,e,e,q2,e,q5]),q9,(.split [qY,e,e,q5,e,qS,qY]),qY,(.split [e,qS,e,e,e,e,e,qY]),qY,qO,q9,(.split [e,qS,e,q6,qZ]),e,q9,qY]
def t9 : Plan := .split [qW,qW,(.split [e,qU,e,e,qU,e,e,qZ,e,qA,e,q2,e,qG,qU]),e,(.split [qa,e,qS,qF,e,qY,e,e]),e,qH,(.split [qS,q5,e,e]),qO,qb,(u 5 7 qS),qG,qb]
def t13 : Plan := .split [q1,q7,qS,qa,(.split [e,qS,q1,e,q9,e,qY,q9,e]),e,qc,qd,e,e,e,e,e,(.split [qY,q9,qe,e]),(.split [qd,e,e,e,e,e,qf,qY,qd,e,e,e,e]),qd]
def s1 := mv rb 3344
def s2 := mv s1 2096
def s5 := mv s1 2112
def s6 := mv s1 2128
def s8 := mv s1 3393
def s9 := mv s1 3409
def s13 := mv s1 3155
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h5 : Safe ct 10 s5 := viaPlan t5
set_option maxHeartbeats 1200000 in
theorem h6 : Safe ct 10 s6 := viaPlan t6
set_option maxHeartbeats 1200000 in
theorem h8 : Safe ct 10 s8 := viaPlan t8
set_option maxHeartbeats 1200000 in
theorem h9 : Safe ct 10 s9 := viaPlan t9
set_option maxHeartbeats 1200000 in
theorem h13 : Safe ct 10 s13 := viaPlan t13
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h5 (one h6 (one h8 (one h9 (group [qC] (one h13 (group [qI,qI] done))))))))
end A.Pivot.R1
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part1 : FrontPlan.Safe ct 11 (rk.getD 1 blank) := R1.h1
end A.Pivot
namespace A.Pivot.R2
open FrontPlan
def t2 : Plan := .split [qh,e,qi,qg,qK,qg,(.split [q7,e,qj,e,e,e,e,e,qM,e,e,qS,q7]),e,qh,e,e,qg,e,(.split [qj,e,q8,e,e,qM,qM,e,qE,q8,e]),qg,(.split [e,qS,qJ,qU,qS,q7,qS,e,e,qE,e,e,e,e,qk,qE]),e]
def t3 : Plan := .split [qW,q8,ql,qF,qK,q8,qI,qF,qh,q8,q8,qg,(.split [qD,qH,e,q8,e,e,q2,qS,qm]),qn,q8]
def t6 : Plan := .split [q2,qZ,qp,qM,qo,q8,qo,qn,q8]
def t9 : Plan := .split [qV,(.split [qH,e,qD,e,qj,qU,e,e,e,qS,e,qS,qF]),qF,qF,qM,q5,qq,qF,qS,qS,qp,qF,qF,(.split [e,qS,e,e,qq,e]),qS,qF,qF,qF,qS,qF]
def t10 : Plan := .split [q1,qo,qh,q6,qo,qo,q2,qE,qS,qm]
def s1 := mv rb 3104
def s2 := mv s1 2368
def s3 := mv s1 2384
def s6 := mv s1 3409
def s9 := mv s1 3156
def s10 := mv s1 3412
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h3 : Safe ct 10 s3 := viaPlan t3
set_option maxHeartbeats 1200000 in
theorem h6 : Safe ct 10 s6 := viaPlan t6
set_option maxHeartbeats 1200000 in
theorem h9 : Safe ct 10 s9 := viaPlan t9
set_option maxHeartbeats 1200000 in
theorem h10 : Safe ct 10 s10 := viaPlan t10
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (group [q0,qK,qg,qg] (one h2 (group [qg,qV] (one h3 (group [qg,qg,(.split [q5,qF,qo,e,e])] (one h6 (group [qg,qg,q1,qg] (one h9 (one h10 (group [qg] done))))))))))
end A.Pivot.R2
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part2 : FrontPlan.Safe ct 11 (rk.getD 2 blank) := R2.h1
end A.Pivot
namespace A.Pivot.R3
open FrontPlan
def t5 : Plan := .split [q5,(.split [qC,qC,e,e,qr,qs,e,e,e,qY,qH,qE,e,e]),qZ,qC,qH,e,e,(.split [qC,e,e,e,qY]),qY,qS,qS,qa]
def t6 : Plan := .split [(.split [qU,e,q8,e,qo,e]),qt,qC,qj,qp,qC]
def t7 : Plan := .split [qp,(u 4 5 qo),e,qM,qo]
def t13 : Plan := .split [q5,qS,q5,q7,e,qS,qH,q7,e,qU,qH,qS,qH,qD,e,e,qH,qH,qH,qH,qH,qH,e,e,qH,q5,qH,e,qH,qH,qH,qH,qH,e,qu,e,qH,qH,qv]
def t14 : Plan := .split [qS,q5,qS,q6,qS,e,qH,qS,e,e,qH,qH,qH,qH,e,qH,qH,qH,e,qu,qH,qv]
def t9 : Plan := .split [qW,d0,qI,qI,qI,qI,ql,qI,qK,qH,qD,qp,d0,qI,qH,qH,t13,t14]
def t16 : Plan := .split [q7,e,qR,qS,qS,qw,qx,e,qH,qH,e,e,qR,e,e,qS,q5,qu,e,qv]
def t15 : Plan := .split [e,e,qM,qM,qo,qo,qZ,qZ,qa,qa,e,qo,t16,e]
def t17 : Plan := .split [e,e,qQ,e,(u 2 2 qm),e,e,e,(layer 8 [(56,qE),(1,qo)]),e,(.split [e,e,qJ,e,qJ,e,e,e,e,qE,e,e,qu,e,qk,qE,qy]),e]
def t18 : Plan := .split [q5,qQ,qM,qo,qo,(.split [qM,e,qo,e,e,e,e,qE,qE,e,e]),qo,qo,(layer 12 [(896,qE),(97,qM),(4,q8)]),(.split [qJ,qY,qR,qz,e,e,e,qY,e,q6,qY,qR])]
def t19 : Plan := .split [q5,(.split [e,e,q4,q4,qR,qr,qs,e,e,e,qY,e,e,qH,e]),qZ,(.split [q5,qS,qY]),(.split [qZ,qZ,e,qS,e,e]),qC,qH,(.split [e,q4,e,e,qY]),qY,qS,qS,qa]
def t21 : Plan := .split [q5,qS,q5,e,e,e,q10,qw,e,e,e,e,q7,e,e,e,e,e,e,e,e,q5,e,e,e,e,qM,e,e,e,e,qu,e,e,e,qv]
def t22 : Plan := .split [qS,q5,qS,e,e,e,qS,e,e,qS,e,e,e,e,e,e,q7,e,e,e,e,qu,e,qv]
def t20 : Plan := .split [(.split [qM,e,q5,qS,e,e,e,e,e,e,qS,e]),(.split [e,qS,e,qm,qE]),(.split [e,qS,e,qm]),e,(.split [qq,e,qS]),e,(.split [e,qo,e,e,e,qS,e,e,qm]),(.split [e,qM,qq,e,qS,e]),t21,t22]
def t24 : Plan := .split [q10,qR,qS,(layer 9 [(1,qV),(2,qS)]),e,qS,qw,qx,e,e,e,e,e,qG,q8,e,qS,q5,qu,e,qv]
def t23 : Plan := .split [qM,qM,qo,qo,qZ,qZ,qa,qa,qo,t24,(.split [qz,qS,e,q8])]
def t25 : Plan := .split [q0,qU,qK,qK,q5,(.split [qM,q11,e,e,q5,q5,e,q5]),q5,q5,q5,q5,q11,q5,e,e,q5,(.split [qS,qU,e,qS,e,e]),(u 4 8 q12),e,qK,q5,(.split [qS,qS,e,qH,e,e,qK,e]),qe,q5,qI,q5,(layer 11 [(194,q11),(1025,q5)]),q5,e,q5]
def t27 : Plan := .split [e,qY,(u 4 1 qr),qC,qC,e,e,e,e,qS,qS,qS,qH,e,e,e]
def t28 : Plan := .split [q13,qr,qr,qC,qC,(layer 8 [(65,qS),(6,qr)]),e,qs,e,e,e,qS,qH,e,e]
def t26 : Plan := .split [t27,t28,(layer 13 [(268,qH),(1,qS),(64,qs)]),qS,qH,e]
def t29 : Plan := .split [qC,qC,(.split [q14,q13,q3,e,e]),qQ,qQ,e,qQ,qz,qQ,qz,qQ,(.split [q13,qz,e,e,e,e]),e,e,(.split [qR,e,q13,qY]),qQ,qz]
def t30 : Plan := .split [q1,qc,qC,qC,(.split [q14,qS,q3,e,e]),(.split [q14,e,qY,e,e,qY,e,e,e,qY,q15]),qQ,e,q5,qS,qY,qQ,(layer 14 [(6299,qS),(96,qH),(8192,qQ)]),qQ,qQ,qQ,e,qY,(.split [qS,q3,qz,e,qY,qS,q3,e]),e,e,qp,(.split [qS,e,qz]),e,e,qY,qQ]
def t31 : Plan := .split [qV,q7,qI,qI,qM,(.split [qM,qM,e,e,e,qS,qM,qS,q15]),(.split [qM,e,e,e,e,qS]),qM,q5,qq,(.split [e,e,qH,qH,e,qS]),qS,qS,qQ,(.split [q13,q3,q13,e,e,qY]),(u 4 6 q3),e,(.split [e,e,qS,q13,e]),e,(.split [e,e,qq,e,q14]),qM,qS,qS,qI,qI,qM,qM,e,qM,qS,(.split [qw,qS,q7,qS,q5,qY,qQ,e,qY,e,e,e,qY,q7,qY])]
def t33 : Plan := .split [qS,qS,qS,qS,q0,qS,qH,qH,qS,e,q12,qS,e,qS,qS,qH,qS,qS,qE,qS,e,qH,e,qU,qS,q12]
def t32 : Plan := .split [(u 2 2 qm),e,qo,q12,t33,q12,qS,qS,(layer 19 [(51467,q13),(65728,q3),(8240,qS)]),(.split [q13,q3,e]),qm,q12]
def t37 : Plan := .split [q13,q13,e,e,qr,e,e,e,e,e,(layer 8 [(5,qY),(2,qC)]),qY,e,e,e]
def t38 : Plan := .split [q13,qr,q13,qS,e,e,qr,e,e,q12,e,(u 5 10 qE),e,e]
def t39 : Plan := .split [qY,(layer 13 [(132,qY),(32,qC)]),e,qY,e,qC,qC,(.split [e,e,q3,e,e,qY]),qY,e,e,qY,qY,e,e,(u 2 1 q13),e,e,e,e,qY]
def t40 : Plan := .split [qS,qY,qS,qY,qC,qY,qY,(layer 8 [(6,qS),(64,qY)]),qY,qY,qS,qY,e,qY,qY,e,e,qY,qp,e,qY]
def t42 : Plan := .split [q16,qR,q17,qS,e,qU,e,qS,e,e,qR,e,e,e,qx,qU,q16,e,e,q17,e,e,e,e,qS,e,e]
def t35 : Plan := .split [q0,qU,qC,qC,t37,e,e,e,(.split [q13,e,qR,qr,e,e,e,e,e,e]),e,q5,(.split [qC,e,e,e,qC,e,qY]),t38,(.split [q13,qS,e,e,e]),e,e,(.split [q13,qS,e,e,e,e,e,e,e,qS,q12,e,e]),e,(.split [q13,q13,qU,e,e,e,e,e,qC,qC,e,e,qI,e]),(.split [q13,qK,e,e,e,qY,qC,e,e]),(.split [qs,q13,qH,e,e,qC,e,e]),(.split [q13,qR]),t39,t40,qI,e,(.split [e,qr,qR,e,qY,e,e]),e,(.split [qR,qr,qR,qY,qr]),e,e,(.split [e,qS,qS,qH,e,e,e]),e,t42,e]
def t43 : Plan := .split [qV,q7,qI,qI,qZ,qZ,(layer 17 [(4354,qZ),(24576,qz),(4,qM)]),e,qZ,qZ,q5,(.split [qH,e,e,e,qH,qz]),(.split [qS,qS,qS,e,e,e,e,e,qH,e,q12]),e,e,e,e,qI,qZ,e,qZ,(layer 9 [(263,qS),(8,qH)]),e,(.split [qs,qS,e,e,e]),qC,qZ,qZ,(u 8 160 qE),qZ,(layer 10 [(12,q7),(1,qR)]),(.split [qR,qS,qS,q7,e,e]),(.split [e,qx,e,qS,qS,e,q7,e,qS,e,e,qS,qw,e,e,qH,e,e,e,e,e,qE,e,qS,e,e]),(.split [qx,qS,qS,qS,qH,e])]
def t45 : Plan := .split [qM,qq,(.split [q13,e,e,qC,qC,e,e,qR,e,qH,e,qE,e]),qS]
def t46 : Plan := .split [qV,q7,qp,qp,qa,qa,e,e,qa,qa,qQ,qs,(.split [q13,e,e,e,e,qS,q3,e,e]),e,e,qs,qS,d1,qp,qa,e,qa,(layer 8 [(129,q13),(2,q3)]),e,(u 1 1 q13),qa,e,qa,e,(.split [e,e,qR,qS,e,q7,e,qS,qs,e,qR,e,e,qS,e,e,qE,e,e,q13,e,e,e]),qs]
def t48 : Plan := .split [qQ,q0,qg,qg,qV,(.split [qJ,qJ,qo,q18,q18,e]),(layer 9 [(76,qo),(2,qM)]),q5,q19,(.split [qJ,e,qS,e,e]),qM,qo,(.split [qU,qE,e,e,qr,e,e,e,e,qY,q18,e,e]),qZ,qa]
def s1 := mv rb 3120
def s5 := mv s1 3376
def s6 := mv s1 320
def s7 := mv s1 1344
def s9 := mv s1 2384
def s15 := mv s1 3408
def s17 := mv s1 2337
def s18 := mv s1 3361
def s19 := mv s1 3377
def s20 := mv s1 2385
def s23 := mv s1 3409
def s25 := mv s1 3122
def s26 := mv s1 3378
def s29 := mv s1 2114
def s30 := mv s1 3138
def s31 := mv s1 3154
def s32 := mv s1 3410
def s35 := mv s1 3139
def s43 := mv s1 3155
def s45 := mv s1 3411
def s46 := mv s1 3156
def s48 := mv s1 512
set_option maxHeartbeats 1200000 in
theorem h5 : Safe ct 10 s5 := viaPlan t5
set_option maxHeartbeats 1200000 in
theorem h6 : Safe ct 10 s6 := viaPlan t6
set_option maxHeartbeats 1200000 in
theorem h7 : Safe ct 10 s7 := viaPlan t7
set_option maxHeartbeats 1200000 in
theorem h9 : Safe ct 10 s9 := viaPlan t9
set_option maxHeartbeats 1200000 in
theorem h15 : Safe ct 10 s15 := viaPlan t15
set_option maxHeartbeats 1200000 in
theorem h17 : Safe ct 10 s17 := viaPlan t17
set_option maxHeartbeats 1200000 in
theorem h18 : Safe ct 10 s18 := viaPlan t18
set_option maxHeartbeats 1200000 in
theorem h19 : Safe ct 10 s19 := viaPlan t19
set_option maxHeartbeats 1200000 in
theorem h20 : Safe ct 10 s20 := viaPlan t20
set_option maxHeartbeats 1200000 in
theorem h23 : Safe ct 10 s23 := viaPlan t23
set_option maxHeartbeats 1200000 in
theorem h25 : Safe ct 10 s25 := viaPlan t25
set_option maxHeartbeats 1200000 in
theorem h26 : Safe ct 10 s26 := viaPlan t26
set_option maxHeartbeats 1200000 in
theorem h29 : Safe ct 10 s29 := viaPlan t29
set_option maxHeartbeats 1200000 in
theorem h30 : Safe ct 10 s30 := viaPlan t30
set_option maxHeartbeats 1200000 in
theorem h31 : Safe ct 10 s31 := viaPlan t31
set_option maxHeartbeats 1200000 in
theorem h32 : Safe ct 10 s32 := viaPlan t32
set_option maxHeartbeats 1200000 in
theorem h35 : Safe ct 10 s35 := viaPlan t35
set_option maxHeartbeats 1200000 in
theorem h43 : Safe ct 10 s43 := viaPlan t43
set_option maxHeartbeats 1200000 in
theorem h45 : Safe ct 10 s45 := viaPlan t45
set_option maxHeartbeats 1200000 in
theorem h46 : Safe ct 10 s46 := viaPlan t46
set_option maxHeartbeats 1200000 in
theorem h48 : Safe ct 10 s48 := viaPlan t48
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (group [q0,qK] (one h5 (group [qg] (one h6 (one h7 (group [qV] (one h9 (one h15 (group [(.split [q5,qQ,qQ,qM,qo,qu,e])] (one h17 (one h18 (one h19 (one h20 (one h23 (one h25 (one h26 (one h29 (one h30 (one h31 (one h32 (one h35 (one h43 (one h45 (one h46 (one h48 done)))))))))))))))))))))))))
end A.Pivot.R3
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part3 : FrontPlan.Safe ct 11 (rk.getD 3 blank) := R3.h1
end A.Pivot
namespace A.Pivot.R4
open FrontPlan
def t2 : Plan := .split [q0,qU,qN,q5,qK,qU,q0,qi,qi,qU,qi,qU,ql,qi,(u 5 1 q2),q9,qU,qh,(.split [qU,e,q8,e,e,qE,e,qE,q3,q5]),qi,(.split [e,qq,qq,qU,e,e]),qh,qi,qi,qU]
def t3 : Plan := .split [qM,q9,e,q1A,qQ,e,(.split [qq,e,q8,e,e,qE,q11,qq,e,qE,qE,e,e]),e,qh,q6,(.split [qU,q14,e,e,e]),(u 5 6 qq),qh,qE,q9,q1A,qE,e,qE,qE,(.split [qS,qE,e,e,q1B,qE,qE])]
def t7 : Plan := .split [q1,qQ,(.split [q3,q14,q3,e,qU,qS,qY,e,q8,e,e,qY,e,qY,e]),qQ,qC,qQ,qg,qQ,qi,qQ,qK,qQ,q1,qQ,qD,qQ,qh,(.split [qF,e,q8,q8,e,qQ,e,e,qE,qY,q8,e]),q9,(.split [q7,q14,e,qY,e,e]),qh,(.split [qQ,e,e,qR,e,qR,qS]),qQ,qQ]
def t8 : Plan := .split [qM,(.split [q14,qS,e,qY,e]),qQ,e,qQ,(.split [q14,q6,qE,e,qS]),qE,qQ,d2,qQ,qh,(.split [q7,q14,qY,e,e]),qh,e,qY,qQ]
def t10 : Plan := .split [q7,q7,qV,q7,qS,qV,qU,q7,qS,q7,q1D,q7,q1E,q7,q7,qY,qY,q7,q7,q7,q1F,qk,qY,q7]
def t9 : Plan := .split [qV,q7,q1C,qW,qI,q7,qV,qh,qi,q7,ql,e,q1,q7,qW,qW,qh,qh,(.split [qS,qR,q7,qS]),qh,q9,t10,q7]
def t11 : Plan := .split [qM,(.split [q6,qM,e,e,qS]),(.split [qq,e,q14,e,e,qS]),q6,e,(.split [qq,q6,qq,qE,qS]),qY,qQ,qh,q6,qh,q6,qh,qY,(.split [q6,e,qR]),e,q6,q6,qY,qY,(.split [qS,qE,qE,e,q1E,q1A,qY,qY,qR])]
def t12 : Plan := .split [ql,qh,qK,q8,qD,q8,qh,q8]
def t18 : Plan := .split [e,q6,qR,qS,qS,q8,qS,q7,q7,qE,qS,q6,e,qE,qE,qS,qE,e,e,e,q7,qR,q8,q5,qG,e,q6,e,q1H,e,q1G,q1I,qv]
def t19 : Plan := .split [q6,qS,qS,q7,q6,e,q8,e,e]
def t16 : Plan := .split [q1C,qW,(.split [q6,qM,e,e,qS]),e,qh,q8,q6,q6,(.split [qM,e,e,qM,q8,e,qS,qS,qS,q19]),(.split [e,e,q8,e,e,e,e,qS,q1G]),(.split [qM,q6,e,q14,e,qS,e,qS]),e,q6,q6,q9,(.split [e,q6,e,e,qE,e,qb,e]),(.split [qq,qR,qq,e,qE,qS]),(.split [qq,qq,qS]),(.split [q6,qE,qM,qF,e,e,q8,e,e,e,qE,qE,e,q7,e,qE,qE]),(.split [e,q8,qF,e,e,e]),q8,q6,q6,(.split [qM,qM,qq,qq,qS]),t18,t19]
def t22 : Plan := .split [(.split [q7,e,ql,e,qq,e,qK,e,q6,e,qQ,e,qq,e,e,e,e]),(.split [qR,q11,qR,qq,e,e,qE,e,e,qR]),qM,(.split [qR,e,e,qR,e,q3,e,qq,e,qR]),(.split [qR,q11,qR,qE,e,qR,e,qR]),(.split [qE,e,qQ,e,e,q8,qE,qE,e,qE,qE,q7,qE,qE]),d3,e,(.split [q11,e,qS,qS,e])]
def t28 : Plan := .split [q7,q7,qE,qS,qS,qE,qE,q6,qE,qE,qE,e,qS,qE,qS,qE,qE]
def t29 : Plan := .split [qU,qE,qE,qE,qE,qk,qk,qY,qk,qS,qE,qS,qY,qk,qk,qY,qE,qE,qY,qk,qE,qY,qE,qE,q6,qk,qE,qk,qY]
def t30 : Plan := .split [qy,qy,qR,qy,qy,qy,qE,qy,qR,qy,qy,qR,qE,qy,qR,qy,qE,qR,qE,q17,qy,qy,qR,e,qE]
def t23 : Plan := .split [qh,qQ,qh,qu,qM,qh,qh,q6,qK,qh,qh,q6,qh,q6,q3,qh,qu,(layer 13 [(3,qJ),(512,qE)]),(.split [qJ,qY,e,q6,e,e,e]),q6,q9,q9,e,e,(.split [q7,q7,qE,qS,qS,e,e,qE,qE,qY,qE,e]),e,q1A,e,(.split [qS,e,qY,e,e]),q6,(.split [qU,e,q9,e,qK,e,qS]),t28,(.split [q6,qE,qR,e,qR,qE]),(.split [q7,q13,q6,e,e]),qh,q6,q1J,(.split [qE,qE,q6,q1K,qY,e]),qh,qh,t29,(layer 17 [(16892,qE),(1,qU),(45056,qS),(1024,qY)]),t30]
def s1 := mv rb 3376
def s2 := mv s1 2096
def s3 := mv s1 3120
def s7 := mv s1 2112
def s8 := mv s1 3136
def s9 := mv s1 2128
def s11 := mv s1 3152
def s12 := mv s1 2384
def s16 := mv s1 3409
def s22 := mv s1 3411
def s23 := mv s1 512
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h3 : Safe ct 10 s3 := viaPlan t3
set_option maxHeartbeats 1200000 in
theorem h7 : Safe ct 10 s7 := viaPlan t7
set_option maxHeartbeats 1200000 in
theorem h8 : Safe ct 10 s8 := viaPlan t8
set_option maxHeartbeats 1200000 in
theorem h9 : Safe ct 10 s9 := viaPlan t9
set_option maxHeartbeats 1200000 in
theorem h11 : Safe ct 10 s11 := viaPlan t11
set_option maxHeartbeats 1200000 in
theorem h12 : Safe ct 10 s12 := viaPlan t12
set_option maxHeartbeats 1200000 in
theorem h16 : Safe ct 10 s16 := viaPlan t16
set_option maxHeartbeats 1200000 in
theorem h22 : Safe ct 10 s22 := viaPlan t22
set_option maxHeartbeats 1200000 in
theorem h23 : Safe ct 10 s23 := viaPlan t23
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h3 (group [qK,qh] (one h7 (one h8 (one h9 (one h11 (one h12 (group [qh] (one h16 (group [q9,qh] (one h22 (one h23 (group [qh] done))))))))))))))
end A.Pivot.R4
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part4 : FrontPlan.Safe ct 11 (rk.getD 4 blank) := R4.h1
end A.Pivot
namespace A.Pivot.R5
open FrontPlan
def s1 := mv rb 3136
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := viaPlan qV
end A.Pivot.R5
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part5 : FrontPlan.Safe ct 11 (rk.getD 5 blank) := R5.h1
end A.Pivot
namespace A.Pivot.R6
open FrontPlan
def t8 : Plan := .split [qU,qU,q0,qU,q7,qS,qU,q0,qU,qS,qE,qU,qG,qG,qU,qG,e,e,qE,e,qE,qE,e,qE,qE,qU,q1O,q1L]
def t2 : Plan := .split [q0,qU,qW,(.split [qZ,e,ql,q8,qE,e,qE,qZ,q9,e,e,e,q1L]),ql,qU,q0,ql,q1,qU,qI,qU,q9,q9,(.split [q2,e,qZ,e,e,e,qA,e,e]),ql,q9,(.split [q8,e,qE,e,qE,e,q8]),q9,(.split [q7,ql,qE,qE,ql,e,qS,q8,qE,qE,q3,e,e,e,qE,qE,qE]),(.split [q7,qE,ql,qA,ql,qE,ql,qA,qS,e,qE,qU,e,e,e,e,e,e,e,qA]),(.split [qU,qE,qE,q6,e,qE,qE,q1M,qE,qS,qE,qE,qE]),(.split [qU,qE,q1N,e,qE,q1N,qE,qS,e,qE,q1N,e,qE,q3,q1N,qE]),t8,qU]
def t10 : Plan := .split [q1N,q1P,q1N,q8,qE,q8,q8,qM,q1P,qS,q6,q1N,q1P,q7,q6,e,qE,e,q1P]
def t11 : Plan := .split [qU,qR,qE,q1N,e,q1N,qE,q1N,e,qS,e,qA,qZ,qE,qU,e,e,e,e,e,e,e,e,q3,e,e]
def t12 : Plan := .split [qS,qG,qS,q1I,q8,qS,q7,qS,qS,e,qS,e,qG,q1I,qE,e,qE,q1I,e,e,e,e,e,e,q8,q1Q]
def t9 : Plan := .split [qM,qZ,qW,e,(layer 12 [(2444,q7),(512,qH),(2,qb)]),(u 3 1 qZ),(layer 10 [(162,q3),(64,q6)]),e,d4,e,(.split [qS,q5,e,q3,e,q3,q5,q8,q5,qR,e,e,qE,q5]),(.split [qZ,q8,e,e,e]),t10,(.split [q1N,qE,q1N,e,e,e]),(u 2 1 q8),q8,(.split [qU,qE,q8,e,qE,e,e,qS,q8,qE,q8,qE,qE,q3,qE,e,qE,qE]),q8,t11,(.split [q5,q1N,e,e,q8,q8,e,e,e]),q9,q8,e,e,e,(.split [e,q6,e,qE,qb,e,e]),(.split [q7,e,e,q3,e,e]),(.split [q7,q1N,e,e,q8,e]),(.split [qZ,q6,qZ,qE,q1N,e]),(.split [q5,q1N,qE,q8,q1N,e,q8]),t12,(.split [qS,q8,e])]
def t15 : Plan := .split [q8,qt,q8,q8,(.split [q3,qS,qS,e,e])]
def t17 : Plan := .split [q1,qF,qW,q8,qD,qD,qD,qD,q1,qF,qK,q8,qC,qF,qt,q8,q8,(.split [qF,e,e,q8,e,e,q7,e,qE,qE,qE,qM,qE]),(.split [qD,e,q13,q3]),qF,(.split [qD,e,e,q8,e,e,q13,e,qE,qE,qE]),(.split [qF,e,e,q13,q7,qE,qS]),q1,q8]
def t22 : Plan := .split [qM,q8,q8,q8,qt,q8,q8,q8,d4,q8,q8,q8,qt,q8,q8,q8,q8,q8,qt,q8,q8,q8,(.split [e,q8,qF,e,e]),(u 3 6 q3),qF,(.split [e,q8,q3,e,e]),e,q8,q8]
def t28 : Plan := .split [q1R,qS,qS,q7,q7,e,qS,qU,qY,qS,q1,e,q1,qR,q19,qT,e,qT,qY,q1R,e,qY,e,qY,e,e,qH,e,qk,qY,qy]
def t26 : Plan := .split [qM,qM,q1C,(.split [qM,q8,qS,qM,e,qj,e,qS]),qI,qI,qI,qI,qI,qI,qK,qH,qC,qC,qC,qC,(.split [q8,e,qS,qS,qQ,qM,qM,e,e,qS,e]),(.split [e,qS,e,qS,q6,e,q14]),qI,qI,qH,qH,qt,qH,t28,(.split [qS,e,qY,qQ,qR,e,qY,e,e,qY,qY,qR])]
def t30 : Plan := .split [qw,e,e,q1G,qS,qS,q7,e,q7,q7,qS,e,qS,e,e,(.split [e,q7,e,qE]),e,q1G,e,e,qY,e,e,q1G,e,e,e,e,q8,e,qk,qy]
def t29 : Plan := .split [(.split [e,e,qS,qM,qM,qo,e,e,e,e,qM,qo,q5,qS,qz,qz,qZ,qS,e,e,qM]),(.split [qM,e,qM,e,q5,qS,e,e,e,e,e,e,qS,qz,qM]),qM,qM,qW,e,(.split [e,qS,e,q7,qq,q7,qS,q7,q8,e,e,q3,e,e,q7]),e,(.split [q8,q6,q3,e,e,qZ,qS,e,qS,e,e,e]),(u 3 3 q3),(.split [qS,e,q7,q3,e,q3,q5,q8,q5,qE,e,e,qE,q5]),e,q1N,e,qt,qt,qt,qt,qt,q8,qt,q8,qH,q8,(layer 9 [(1,q8),(16,qS)]),e,(.split [e,q8,e,e,e,e,qS,q3,e]),(.split [qH,e,q3,e]),e,e,(u 5 7 q3),t30,(.split [e,qS,qz,e,e,e,e])]
def t31 : Plan := .split [ql,qh,qK,q8,qD,q8,qh,q8]
def t37 : Plan := .split [qU,qE,q8,q8,q8,q8,q5,q1P,qS,qb,q7,q3,q8,q8,q8,q1P,qb,e,e,qE,qE,e]
def t36 : Plan := .split [t37,q8,q8,q8,q8,q8,q8,q8]
def t42 : Plan := .split [q7,q3,q3,q3,qH,qR,q3,q8,q3,q8,qM,qq,qq,q3,q3,q3,q3,q3,q3,q3,qq,e]
def t40 : Plan := .split [q0,(layer 8 [(73,q3),(16,q6)]),(layer 15 [(12240,q3),(16396,qM)]),qM,(.split [e,qD,e,e,q8,e,q8,q8,q3,e,qH,qE,e]),t42,(layer 10 [(240,qS),(522,q12),(1,q3)]),(.split [q3,e,qS,qS,qS]),d3,(u 2 1 q3)]
def t45 : Plan := .split [q7,q3,q12,q3,q5,e,qU,qE,qZ,q8,q12,q8,qS,qb,e,e,e,e,qH,e,e,e,qH,qE,qE,e]
def t46 : Plan := .split [q3,q8,q3,qD,qE,qF,q8,q3,q8,qS,q8,e,qS,q3,e,q3,q3,q3,qE,qO,e]
def t47 : Plan := .split [q6,qS,q1F,q7,qS,qE,qS,qS,qH,qS,qS,q8,q6,q8,q6,qS,q6,q1F,e,q1S,q12,q12,qH,qH,e,qE,qm,qE,qH,qE,q6,q1T,q1F,e,qm,e,q1U]
def t43 : Plan := .split [qI,qI,(.split [q8,q6,q3,e,e,qZ,qS,e,e,e,qS,e]),(.split [q3,q6,e]),qh,q6,q8,q6,(.split [e,e,qM,q6,qS,q3,q6,qZ,qS,e,q3,q6,e,q5,qS,q3,e,e,e,q3,qM]),(.split [e,qo,e,q6,e,e,e,qS,q3,e,q3,qS,e,e,qo]),qM,qo,q8,q6,t45,(.split [q12,qE,q12,q6,qH,qE,e,e,qH]),q1N,q6,t46,(u 5 6 q3),q6,q6,t47,q6]
def t49 : Plan := .split [q7,q7,q7,q7,q7,q7,e,q7,q7,q8,q7,q7,q8,q8,q7,q7,q7,q7,q7,q7,e,e,q7,q7,q7,q7,q7]
def t51 : Plan := .split [q5,q7,q7,e,q7,q7,e,q7,q5,q5,q7,e,q6,q7,qb,e,q7,q7]
def t52 : Plan := .split [q5,q5,qR,q5,qR,q5,qR,qR,qR,q5,qR,qS,q5]
def t54 : Plan := .split [q7,q7,q7,e,q5,e,q5,q8,e,q5,q5,e,e,q5,qS]
def t61 : Plan := .split [qw,qS,qw,q7,qE,q7,qw,qS,qE,qU,qE,qS,qE,q1,qE,q6,qE,q6,qE,q1A,qE,q8,e,qw,qE]
def t62 : Plan := .split [e,e,q5,q7,q7,q5,e,qG,q8,q8,e,e,e,e,e,q8]
def t63 : Plan := .split [e,q7,e,q7,q7,q7,q7,qS,q5,q7,q7,q7,q7,e,e,q7,q5,e,q7,q7,q7,q7]
def t64 : Plan := .split [e,e,qG,e,q7,q7,e,e,qS,qR,q7,q7,q7,e,e,qS]
def t65 : Plan := .split [e,e,e,q7,e,e,e,qw,e,e,e,q5,e,e,e,q5,qS,q5,e,e,e,e,e,e,qM,e]
def t66 : Plan := .split [qS,qS,q8,q7,qE,q7,e,qR,q7,q8,q5,qG,e,qR,qS,e,q6]
def t67 : Plan := .split [qS,qS,e,q7,qb,q7,q7,e,qG,q7,qS,e,q7,qE,q7,q7]
def t69 : Plan := .split [e,q7,e,q7,q7,e,q7,qG,q7,qG,q7,q8,q7,q7,e,qS,qR,qw,q7,q7]
def t70 : Plan := .split [qS,qS,q8,qS,qS,q5,e,e,q5,q8,e,qG,e,e]
def t72 : Plan := .split [qS,qS,q5,e,q5,e,q5,q5,q7,e,q5,e,q5,qG,qE,qR,qS,q5,q5]
def t76 : Plan := .split [q7,q7,e,q1V,q10,q10,q5,qS,q5,qS,q1V,q1J,q1V,q7,e,q7,q7,e,q1V,q5,e,q1V,q8,q1V,q1V]
def t78 : Plan := .split [q5,q7,q7,e,q7,q7,e,q7,q5,q7,q5,q7,q7,q1H,q7,e,q7,q7,q1T,q7,q7,qH,q1Y,e,q7,q7,e,q7,qu]
def t79 : Plan := .split [qU,qG,q1I,qG,qG,q1Z,q1a,q1I,q1b,qS,q1c,q1B,q1c,q1b,q1Z,e,q1I,q1I,e,e,q1I,e,e,e,e,q8,q1a,q1I,q1Z,q1I]
def t82 : Plan := .split [q1d,q1G,qT,e,qu,e,q1G,e,e,e,e,e,q1e,q1F,q1G,qu,qu,qu,q1f,e,qu,q1e,qu,q1G,qu,q1G,q1G,e,e,e,e,q8,e,q1F,q1G,qu,q1G,e,e,e]
def t83 : Plan := .split [q8,qE,q8,e,qR,e,q5,q10,e,e,q7,e,e,qG,e,q1g,qE,e,qu,e,qu,q1G,e,e,e,e,e,q1e,q1S,qR,qR,qY,qR,q1e,e,e,e,e]
def t48 : Plan := .split [t49,qW,t51,t52,q3,t54,ql,q8,qK,qG,qD,q8,qH,q8,t61,t62,(.split [e,e,q7,e,e,qR,qR,qS,e]),t63,t64,q8,(.split [e,e,e,e,e,e,qG,e,qS,qE,e]),qG,qn,t65,(.split [e,e,e,qG,q8,e,q10,e,e,qw,e,e,qS,e]),t66,t67,qG,qn,t69,t70,qn,t72,qG,qn,qW,q8,t76,(.split [q7,e,e,e,q7,q7,q1V,e,e,e,qS,q1W,qS]),q1X,t78,t79,qG,qn,t82,t83]
def t93 : Plan := .split [qH,e,q8,qM,e,qS,q7,q7,qS,(.split [e,qS,e,e,qE]),qS,q8,q8,qE,q8,q6,q6,q1P,q8,e]
def t94 : Plan := .split [qS,qS,q8,q5,qb,q7,e,q8,q5,e,qb,e,e,q8,qS,qE,qG,q8]
def t96 : Plan := .split [qw,e,q8,e,e,q5,e,q7,e,q5,qG,q8,q8,q8,e,e,e,e,qR,qS,e,q8]
def t98 : Plan := .split [e,e,e,q7,e,e,e,e,e,qS,q5,qS,qS,e,e,e,e]
def t103 : Plan := .split [q1G,e,e,q1G,q1G,q1F,q1G,q1F,qu,q1G,qu,e,e,q1G,q1G,q1G,qu,q8,q1G,e,q1G]
def t104 : Plan := .split [q8,e,e,q8,e,e,e,q1G,qu,q1S,qR]
def t84 : Plan := .split [qW,q8,qW,q8,q3,q8,q3,q8,q8,q8,q1N,q8,q8,q8,q8,q8,t93,q8,t94,q8,q8,q8,q8,q8,t96,q8,q8,q8,e,(layer 16 [(304,qS),(32906,q7),(64,q5)]),(.split [e,q7,qS]),(.split [e,qf,qS]),qb,q8,t98,(.split [e,q8,qz,qS]),(.split [qS,q7,e,q8,e,qS]),(u 3 5 qS),(u 3 1 q8),q8,(.split [e,q7,e,q8,qS]),(.split [qS,qS,e,q8,e]),q8,(.split [qS,e,q5,q8,e,qS]),(.split [q8,e,e,e,e,qS]),q8,q1V,(.split [q7,q7,qS]),q1X,(.split [q5,q7,q5,q7,q7]),q1c,(.split [e,q8,e,e,qS]),q8,t103,t104]
def s1 := mv rb 3392
def s2 := mv s1 2096
def s9 := mv s1 3120
def s15 := mv s1 3376
def s17 := mv s1 2112
def s22 := mv s1 3136
def s26 := mv s1 2128
def s29 := mv s1 3152
def s31 := mv s1 2384
def s36 := mv s1 3408
def s40 := mv s1 3378
def s43 := mv s1 3410
def s48 := mv s1 512
def s84 := mv s1 1536
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h9 : Safe ct 10 s9 := viaPlan t9
set_option maxHeartbeats 1200000 in
theorem h15 : Safe ct 10 s15 := viaPlan t15
set_option maxHeartbeats 1200000 in
theorem h17 : Safe ct 10 s17 := viaPlan t17
set_option maxHeartbeats 1200000 in
theorem h22 : Safe ct 10 s22 := viaPlan t22
set_option maxHeartbeats 1200000 in
theorem h26 : Safe ct 10 s26 := viaPlan t26
set_option maxHeartbeats 1200000 in
theorem h29 : Safe ct 10 s29 := viaPlan t29
set_option maxHeartbeats 1200000 in
theorem h31 : Safe ct 10 s31 := viaPlan t31
set_option maxHeartbeats 1200000 in
theorem h36 : Safe ct 10 s36 := viaPlan t36
set_option maxHeartbeats 1200000 in
theorem h40 : Safe ct 10 s40 := viaPlan t40
set_option maxHeartbeats 1200000 in
theorem h43 : Safe ct 10 s43 := viaPlan t43
set_option maxHeartbeats 1200000 in
theorem h48 : Safe ct 10 s48 := viaPlan t48
set_option maxHeartbeats 1200000 in
theorem h84 : Safe ct 10 s84 := viaPlan t84
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h9 (group [qK] (one h15 (one h17 (one h22 (one h26 (one h29 (one h31 (one h36 (one h40 (one h43 (one h48 (one h84 done))))))))))))))
end A.Pivot.R6
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part6 : FrontPlan.Safe ct 11 (rk.getD 6 blank) := R6.h1
end A.Pivot
namespace A.Pivot.R7
open FrontPlan
def t5 : Plan := .split [q13,q9,e,e,q4,q4,q4,q7,q4,q8,q4,q9,e,qA,e,e]
def t6 : Plan := .split [e,e,qS,q9,qU,qA,e,q4,q4,q4,e,q4,e,e,e]
def t7 : Plan := .split [ql,q8,qU,q8,qH,q8,q8,q8,e,q8,q8]
def t8 : Plan := .split [q1,qW,q9,q8,q8,q4,q9,e,qU,e,qB,q8,e]
def t9 : Plan := .split [q1O,qU,q1L,q7,q1L,q4,qJ,q4,qh,q4,q7,q4,q1k,q4,e,q1O,q1L,e,e,e,e,e,q1L,q1L,e,e,q4,q4,q1J,e,e]
def t4 : Plan := .split [qp,t5,qp,(.split [q1i,e,e,qE,q7,e]),qC,t6,qh,q4,qW,(.split [qS,q9,e,qA,e,q4,e,q4,q6,e,e]),t7,q4,q9,t8,(.split [q7,qA,q4,qA,q4,qS,e,qU,q1j,qA,e,e,e,e,qA]),(.split [e,qB,e,q8,q4,e,qB,qS,qB,e,qB,qU,e,e,qB]),t9,q4]
def t13 : Plan := .split [q7,qK,q7,qK,qS,qU,qK,q7,q7,qE,q1l,q7,q1l,e,q7,q4,e,e,q7]
def t14 : Plan := .split [qC,qC,q1j,q6,q4,q1j,q1i,qS,q4,q4,q1i,q1j,q1i,e,q1i,e,e,q1i]
def t15 : Plan := .split [qK,q1l,q1j,q8,e,q4,q1j,e,qS,q4,e,q1i,e,e,e]
def t16 : Plan := .split [q1j,e,q4,q1j,e,q1j,e,e,e,e,e,e,(u 7 72 q8),q4,e,e,e,e]
def t17 : Plan := .split [qS,q4,qS,q18,qE,qK,q4,qS,q4,qJ,qE,q7,e,q1O,q1L,q4,q1L,e,q1L,e,q1O,q1L,e,q1L,e,e,qU,q1L,q1O,q1L]
def t11 : Plan := .split [qp,e,qC,(.split [qU,q1j,e,qU,q4,e,e,e]),d5,q4,t13,(u 6 6 q1j),d6,q4,t14,(.split [qC,q1j,q1j]),t15,(.split [qK,e,e,q1j]),(.split [qU,e,q4,qU,e,e]),(.split [qU,q8,e,q4,qU]),e,t16,(.split [q7,q4,e,e,q1j]),(.split [e,qU,q1i,e,qU,e]),t17,q4]
def t19 : Plan := .split [(.split [q4,e,qC,q7,e,e,e,e,qY,q1m,q1L]),qI,qI,qC,qC,(.split [qR,qz,e,e,e,q1L]),(.split [qR,qR,e,qU]),qc,q1n,qC,(.split [q8,e,q3])]
def t22 : Plan := .split [qC,qr,e,e,e,qC,qC,q4,q7,q1i,q1i,qC,e,e,q1B]
def t25 : Plan := .split [qr,qr,qE,qr,e,q1i,qr,q13,qr,q13,qS,q1i,e,q12,e,qR,e,qY,e,qr]
def t27 : Plan := .split [e,e,e,q8,q8,qE,qC,e,qC,qE,e,e,qE,q6,e,(.split [q8,qE,e,qC,e,e,e,e,e])]
def t28 : Plan := .split [q1d,qU,q7,q1i,qS,qh,q1i,q7,qh,q1i,e,q1d,qE,e,e,e,e,qE,qE,e,e,e,qC,q1o,q1B,e,e]
def t20 : Plan := .split [qp,t22,qC,qC,qK,qC,qM,t25,qh,q1i,(.split [q7,q1,q7,q7,ql,q7,qV,qW,q7,e,e,q7,e,q7,q7]),(.split [e,qE,qC,e,qr,e,e,q1i,q1i,e,e,e]),qh,q1i,(.split [q1,q6,e,qE,e,qr]),qC,t27,t28,q1i]
def t31 : Plan := .split [q0,qC,qS,qC,qS,qU,qS,q3,q1j,qS,q1j,e,qR,qr,qs,e,qR,e,qY,qS,qS]
def t32 : Plan := .split [qj,q1l,qC,q6,q1M,qC,e,qC,qC,e,qr,e,q1M,e,e]
def t29 : Plan := .split [qp,(.split [e,qC,q7,q1i,e,qC]),qK,qC,t31,(.split [qC,qE,q13,qS,q1i,e,e,e]),d5,(.split [q7,qj,q7,qj,q7,qK,q7,qS,e,q1l,q7,e,e,e,q1i,q7]),(u 3 3 qC),q1W,t32,(.split [qj,e,qC]),qC,(.split [e,qE,qE,e,qC,qE]),(.split [qi,e,e,q1W,e,q1i,e,q1d,q1d,qE,e,qE,q18])]
def t33 : Plan := .split [qV,qW,q1,qj,d7,q1,e,(u 4 8 q7),q1p,e,q1]
def t35 : Plan := .split [q1q,q1q,q1q,e,e,(u 5 2 q1l),(u 4 8 q1l),e,e]
def t34 : Plan := .split [(.split [q4,e,q8,qC,e,e,e,e,e,q1L]),(.split [qC,q1q,qS,e,e,e,e]),(.split [q1l,e,e,q1n,qU,qU]),(.split [e,e,qF,e,q1n,q1l,qU]),e,(.split [q1q,qs,e]),e,e,t35]
def t39 : Plan := .split [q7,ql,e,ql,qU,ql,e,e,e,e,e,e,e,e,e,e,e]
def t40 : Plan := .split [qU,qU,qU,q7,qU,qS,e,qf,e,qS,e,q1n,e,qU,qU,e,e,e,q1T,e,qU,qU,e,e,ql,e,q1r,e,e,e,e,q1o,e]
def t41 : Plan := .split [qU,qU,qU,q7,q1k,e,(u 3 3 qE),q1n,qU,e,e,e,e,qU,e,e,e,e,q1o]
def t36 : Plan := .split [ql,ql,qM,e,t7,e,qI,t39,qh,q1W,q1W,q1W,t40,t41]
def t43 : Plan := .split [q0,qK,qS,qK,qS,qU,qK,qS,qS,qE,q1j,qS,q1j,q3,qF,e,qR,qr,qS,qR,qY,qS]
def t45 : Plan := .split [q7,e,q7,qU,qE,q7,qU,qS,e,qS,e,qS,qE,qU,qU,e,qU,e,qU,e,e,q1s,qU,qU,e,e,qU,qU,qU,qU,q1O,q1o]
def t42 : Plan := .split [qK,e,t43,e,d6,e,qI,(layer 8 [(5,qU),(2,q1l)]),q1W,q1W,e,q1W,q1W,t45,(.split [q7,qE,q7,q1t,e,qU])]
def t47 : Plan := .split [qC,qK,qK,qC,qK,e,qI,e,qC,qC,(.split [qU,qc,qC,e,e,e]),qp,qe,(.split [e,qR,q1l,e,e,q1u]),e,qi]
def t46 : Plan := .split [qp,qe,qp,qe,qe,qp,qe,(.split [qK,qC,qR,e,e,e,e,e]),(.split [qC,e,e,e,q1d]),e,t47,e,(.split [qK,qC,qC,qR,qI,e,e,qR,qI,e]),e,e,(.split [q1l,e,qR,qR,e,q1u,q1u,qU]),(.split [qU,e,e,qR,qE,e,q3,q3,e,e]),qe]
def t48 : Plan := .split [qe,qC,(.split [qK,qE,q4,e,q7,e,e,qY,e,q1L]),qI,qC,qC,qC,qE,qI,qE,(.split [q4,e,qR,qE,e,e,q9,e,q1L]),(.split [ql,e,qR,qE,qS,e,ql,ql,qE,qU]),(.split [q8,e,q3])]
def t49 : Plan := .split [q1,ql,(.split [q8,q4,e,qH,qE,e,e,q1N,q1L]),qI,ql,ql,e,qE,(.split [q4,e,e,qC,qE,q9,e,q1L]),qC,qC,qE]
def t51 : Plan := .split [q3,q13,q1l,q13,q13,qR,q3,q13,e,q13,qR,e,e,qR,q13,qR,qr,qr,qC,q13]
def t50 : Plan := .split [t51,qp,qI]
def t56 : Plan := .split [qC,e,qC,qY,qY,qY,q1j,e,e,qY,qY,q1N,e,qY,e,(.split [e,e,q14,e,e,e,qY,e]),e,qY,e,e,q1m,e,qY]
def t58 : Plan := .split [qH,qY,qY,qC,qY,qC,qE,qc,qY,qY,qY,qp,qY,e,qH,qH,qY,qY,qY]
def t59 : Plan := .split [e,e,e,qY,qc,e,qY,e,(u 7 72 q8),e,e,e,e,e,e]
def t62 : Plan := .split [qE,q1N,q8,q1N,qC,qt,qY,qE,qE,e,(u 7 72 q8),q8,(layer 14 [(16,qE),(256,q1N),(2,q3)]),e,qE,q1N,e,q1N,qn]
def t63 : Plan := .split [qc,qU,qc,qS,qc,qY,qc,qc,qS,e,e,qi,e,qY,qY,e,e,qi,qc,qY,e,qc,qL,qc,q1v,qY]
def t53 : Plan := .split [qc,qK,qC,qK,qC,qc,qC,qc,t56,(.split [qC,qY,qY,e,qi,qY,q1N,e,e,qY,e,e,qY,qY]),qc,qI,(.split [qY,e,qc,qc,qY,q1N,e]),qC,qC,qC,(.split [qi,qE,qY,e,qY]),t58,(.split [e,qE,qY]),t59,qC,t62,t63,qc]
def t65 : Plan := .split [q1m,qY,qc,qK,qh,qK,e,qt,e,e,e,qY,e,e,e]
def t64 : Plan := .split [qi,qQ,qU,qh,q6,d5,qi,(.split [qE,q6,e,e,e,e,qR,e,qE]),qU,qE,t65,(.split [qY,q6,e,q6,qY,qY]),(.split [qS,qj,q7,q7,q1l,e,q1n,q7,qK,e,e,e,e,e,q7]),e,q1W,(.split [qj,qE,e,qE,e,e,qE]),(.split [q0,q6,qM,e,q14,qE,q1A,e,e]),(.split [e,e,e,q8,q1M,e,e,qR,qE,q1M,e]),e,e,(.split [qJ,qU,e,qK,qS,e,q9,qE,e,e,e,qE])]
def t68 : Plan := .split [qU,qU,q3,qU,ql,qU,qU,qU,qE,q8,q9,qU,qE,ql,qU,e,qE,e,qE,(layer 11 [(16,q1N),(512,q3)]),qU]
def t70 : Plan := .split [q0,ql,qF,q8,e,q8,qF,e,qS,q8,q8,q3,q6,e,q1M,e]
def t66 : Plan := .split [q1,d4,qU,e,t7,q8,d6,q8,t68,(layer 16 [(92,q8),(1024,qE),(1,q13),(2,q3)]),qU,e,qI,qt,q1W,q8,t70,(.split [qU,q8,q3,q1N,e]),(u 8 23 q3),(.split [qH,qE,q3,e,q6,e,e]),qn,q8]
def t75 : Plan := .split [qH,qE,q8,qU,qR,qE,q4,e,q4,qU,qR,qE,e,e,e,e]
def t73 : Plan := .split [qj,qU,qC,qj,qC,qj,qU,qK,qI,qK,t75,qj,qI,qI,qI,(.split [e,q7,e,q7,qH,e,qS,e,e,qC,e,e,e]),(.split [q7,qH,qC]),(.split [qR,e,qR,qY,e,e]),(.split [qR,e,q7,qS,e,e,e]),e,qI,e,qj]
def t78 : Plan := .split [qU,qI,qU,ql,qU,qU,qU,qU,qI,e,(.split [e,e,qH,e,e,q3]),ql,ql,qU,qU,e,e,qU,qU]
def t79 : Plan := .split [qc,qH,qp,qK,qD,qK,q1q,qt,(u 4 4 qE),qp,e,qD,qD,q1W,q1W,q1q,e,e]
def t80 : Plan := .split [qS,qS,qH,q0,q1j,qS,q1j,qU,qS,q3,e,qS,e,qR,qr,qR,qY,qs,q1W,qS,qS]
def t77 : Plan := .split [(.split [qU,q1,e,ql,qU,ql,qU,q0,q9,qU,q1n,e,e,qU]),q1W,qU,qh,q6,q1W,t78,q1W,qU,qE,t79,q1W,t80,q1W,q1W,q1W]
def t82 : Plan := .split [q1x,qL,qL,(layer 9 [(1,qU),(128,q17)]),q17,e,qL,qL,q17,(.split [e,q17,q1y,q17,e,e,e]),e,qL]
def t83 : Plan := .split [qS,e,qU,e,qU,e,e,e,e,e,e,q16,e,q17,qx,e,e,qS]
def t84 : Plan := .split [q1J,q1O,qS,e,e,e,q18,e,e,q1O,q1O,q1O,e,e,e,q18,qU,q1L,q1O]
def t85 : Plan := .split [q4,e,q1L,q0,e,q2,e,q1z,qE,e,e,q1O,q1L,q1O,e,q18,e,q1Q,q1L,q1L,q1L,e,q17,qS]
def t81 : Plan := .split [q1w,q3,q1x,q0,(.split [e,e,e,qR,qF,e,e,q17,q1L,q1L]),q9,qC,(.split [q1x,e,q1n,e,qL,e,q18]),(.split [q0,q0,q7,e,e]),q1l,e,ql,q1w,q1w,e,t82,t83,(.split [qQ,qU,qU,qL,q1n,e]),(.split [qV,e,qU,e,e,e,e,qE,e,e,e,e,e,e,q16,q17,e,qS]),e,(layer 13 [(522,q1n),(1,q7),(4,qU)]),e,qK,t84,t85]
def t86 : Plan := .split [q3,qK,q1j,qC,q1l,(.split [q0,e,e,e,e,e,e,q1L]),(.split [qe,e,e,q1n,e]),(.split [q7,q7,e,e,e,e,q1n,e,qU]),(u 3 1 q7),e,e,e,e,q1n,q1O,q1L]
def s1 := mv rb 3105
def s4 := mv s1 2352
def s11 := mv s1 3376
def s19 := mv s1 3136
def s20 := mv s1 2368
def s29 := mv s1 3392
def s33 := mv s1 2128
def s34 := mv s1 3152
def s36 := mv s1 2384
def s42 := mv s1 3408
def s46 := mv s1 2113
def s48 := mv s1 3137
def s49 := mv s1 3153
def s50 := mv s1 2385
def s53 := mv s1 2114
def s64 := mv s1 3395
def s66 := mv s1 3411
def s73 := mv s1 3156
def s77 := mv s1 3412
def s81 := mv s1 512
def s86 := mv s1 1536
set_option maxHeartbeats 1200000 in
theorem h4 : Safe ct 10 s4 := viaPlan t4
set_option maxHeartbeats 1200000 in
theorem h11 : Safe ct 10 s11 := viaPlan t11
set_option maxHeartbeats 1200000 in
theorem h19 : Safe ct 10 s19 := viaPlan t19
set_option maxHeartbeats 1200000 in
theorem h20 : Safe ct 10 s20 := viaPlan t20
set_option maxHeartbeats 1200000 in
theorem h29 : Safe ct 10 s29 := viaPlan t29
set_option maxHeartbeats 1200000 in
theorem h33 : Safe ct 10 s33 := viaPlan t33
set_option maxHeartbeats 1200000 in
theorem h34 : Safe ct 10 s34 := viaPlan t34
set_option maxHeartbeats 1200000 in
theorem h36 : Safe ct 10 s36 := viaPlan t36
set_option maxHeartbeats 1200000 in
theorem h42 : Safe ct 10 s42 := viaPlan t42
set_option maxHeartbeats 1200000 in
theorem h46 : Safe ct 10 s46 := viaPlan t46
set_option maxHeartbeats 1200000 in
theorem h48 : Safe ct 10 s48 := viaPlan t48
set_option maxHeartbeats 1200000 in
theorem h49 : Safe ct 10 s49 := viaPlan t49
set_option maxHeartbeats 1200000 in
theorem h50 : Safe ct 10 s50 := viaPlan t50
set_option maxHeartbeats 1200000 in
theorem h53 : Safe ct 10 s53 := viaPlan t53
set_option maxHeartbeats 1200000 in
theorem h64 : Safe ct 10 s64 := viaPlan t64
set_option maxHeartbeats 1200000 in
theorem h66 : Safe ct 10 s66 := viaPlan t66
set_option maxHeartbeats 1200000 in
theorem h73 : Safe ct 10 s73 := viaPlan t73
set_option maxHeartbeats 1200000 in
theorem h77 : Safe ct 10 s77 := viaPlan t77
set_option maxHeartbeats 1200000 in
theorem h81 : Safe ct 10 s81 := viaPlan t81
set_option maxHeartbeats 1200000 in
theorem h86 : Safe ct 10 s86 := viaPlan t86
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (group [q0,q1h] (one h4 (one h11 (group [qN] (one h19 (one h20 (one h29 (one h33 (one h34 (one h36 (one h42 (one h46 (one h48 (one h49 (one h50 (one h53 (one h64 (one h66 (one h73 (one h77 (one h81 (one h86 done))))))))))))))))))))))
end A.Pivot.R7
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part7 : FrontPlan.Safe ct 11 (rk.getD 7 blank) := R7.h1
end A.Pivot
namespace A.Pivot.R8
open FrontPlan
def t4 : Plan := .split [q5,qU,qU,qY,qS,qS,qB,qR,q7,q5,qS,q5,q5,q5,q1L,q1L,e,e,q5,q5,qk]
def t3 : Plan := .split [qi,q5,qK,q5,qh,q9,qQ,q5,qW,q5,qt,(.split [qU,e,e,q5]),q9,(.split [q5,e,q8,e,e,qU,e,e,e,q5]),qQ,(.split [q7,qq,qq,qe,e,e]),(.split [qK,q1M,q8,e,e,q5,q1M,e,qU,e,q1M]),(.split [q7,e,q8,e,e,e,e,qR,e,e,qE,qe]),t4,q5]
def t8 : Plan := .split [ql,ql,qK,qI,qI,qI,qM,q11,qt,(.split [qU,qH,e,q3,q12,q12]),qD,qp,qI,qN,qN]
def t15 : Plan := .split [qI,ql,qI,qI,(.split [qK,q5,qO,e,qR,e,e,e,q1L]),ql,ql,qI,qE,e,(.split [qO,e,q7,e,qK,qE,q9,e,q1L]),qE]
def t16 : Plan := .split [qU,(.split [qU,q14,e,e]),e,q1M,qE,e,qE,(u 3 6 q11),(.split [qK,e,q8,e,e,qq,e,qE,q11,qE,qE,e,e]),e,(layer 7 [(110,qE),(1,qS)])]
def t17 : Plan := .split [qe,qc,qK,qC,qK,qK,qC,q5,(.split [qU,qU,q14,q1N,e]),(u 4 6 qK),qI,e,qC,(.split [qU,qc,qH,qH,q3]),qE,qp,qe,(.split [q1N,q8,q3]),qi]
def t18 : Plan := .split [qI,q7,qU,qK,qI,qK,qU,qK,qI,qK,(.split [q5,qU,qq,e,e]),(u 4 6 qK),qe,(u 3 6 q3),qI,qI,qI,qI,qI,e,qI,qI,qI,qI,e,(.split [qE,qS,e,qU,qE,e,e,e,e,e,qY])]
def t19 : Plan := .split [qU,qE,q5,q1M,q1M,qE,(.split [e,qE,qH,qU,q3,e,e,qS,e,e,q3,qE]),qE,q1M,qE]
def t22 : Plan := .split [q0,ql,q3,q3,q12,q3,qS,qS,q12,q12,q3,q12,q3,q12,e,q12]
def t23 : Plan := .split [q0,ql,q3,q8,q12,q8,q3,q3,qS,q8,e,q3,q6,q3,q12,q12,e]
def t24 : Plan := .split [e,q5,qR,qS,qS,q5,qS,e,e,q5,qE,qS,qE,qE,qR,q5,q5,q5,q5,q7,e,e,q5,q5,qG,e,q5,q5,q5,q5,qG,e,e]
def t21 : Plan := .split [qI,(.split [qS,e,q7,q3,e,q3,q5,q8,q5,e,qE,e,q5]),qU,q5,qt,q8,e,e,qU,(.split [q5,q8,e,e,e]),qI,(.split [q5,q5,q8,qq,e,e,q8,e,q3]),q1M,e,(.split [qS,e,qE,q5,qU,qE,q8,e,e,qE,e,q3,qE,qE]),(.split [q5,q8,e,q3]),t22,t23,(.split [qU,qU,q5,e,e,q5]),(.split [qU,e,q5,e]),(u 3 5 q5),t24,(.split [e,qS,qS,e,q5,q8,e])]
def t25 : Plan := .split [qj,q7,qp,qp,qe,(.split [q7,qK,qK,qR,e]),(.split [qU,e,qS,e,q3,qE]),qE,qK,(.split [qU,q5,qU,e,q8,e,e,qR,e,q3,e,e]),e,qp,qe,(.split [qU,q3,e,e,e,e]),qE,(.split [qE,e,q3]),e,qE,qe]
def s1 := mv rb 3121
def s3 := mv s1 2352
def s8 := mv s1 2384
def s15 := mv s1 3153
def s16 := mv s1 3378
def s17 := mv s1 3138
def s18 := mv s1 3154
def s19 := mv s1 3410
def s21 := mv s1 3411
def s25 := mv s1 3156
set_option maxHeartbeats 1200000 in
theorem h3 : Safe ct 10 s3 := viaPlan t3
set_option maxHeartbeats 1200000 in
theorem h8 : Safe ct 10 s8 := viaPlan t8
set_option maxHeartbeats 1200000 in
theorem h15 : Safe ct 10 s15 := viaPlan t15
set_option maxHeartbeats 1200000 in
theorem h16 : Safe ct 10 s16 := viaPlan t16
set_option maxHeartbeats 1200000 in
theorem h17 : Safe ct 10 s17 := viaPlan t17
set_option maxHeartbeats 1200000 in
theorem h18 : Safe ct 10 s18 := viaPlan t18
set_option maxHeartbeats 1200000 in
theorem h19 : Safe ct 10 s19 := viaPlan t19
set_option maxHeartbeats 1200000 in
theorem h21 : Safe ct 10 s21 := viaPlan t21
set_option maxHeartbeats 1200000 in
theorem h25 : Safe ct 10 s25 := viaPlan t25
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (group [q0,qe] (one h3 (group [qN,qN,qe,q1C,qe] (one h8 (group [qN,q20] (one h15 (one h16 (one h17 (one h18 (one h19 (one h21 (one h25 (group [qN,qe] done)))))))))))))
end A.Pivot.R8
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part8 : FrontPlan.Safe ct 11 (rk.getD 8 blank) := R8.h1
end A.Pivot
namespace A.Pivot.R9
open FrontPlan
def t2 : Plan := .split [qM,q0,qM,q1,qV,(.split [q8,e,qH,q3,q6,e,qD,e,e,q6,qG,e]),qM,q9,qM,(.split [qM,q1A,e,e,qo,qG,e]),qM,qC,qI,qI,qa,qM]
def t5 : Plan := .split [q9,e,qC,e,qC,(u 6 3 qS),q1A,e,e,e,d8,e,(layer 9 [(5,qS),(16,q4)]),e,e,e,e,e,e,e,e]
def t6 : Plan := .split [qH,e,q1i,e,qS,e,d8,e,e,e,e]
def t8 : Plan := .split [e,e,d8,e,q9,e,qH,e,qH,e,q1A,q1P,e,e,qG,e]
def t9 : Plan := .split [e,e,e,e,e,e,e,e,e,e,(u 7 80 q17),e,e,e,qK,e,e,e]
def t10 : Plan := .split [qC,e,qS,e,e,e,e,q1t,qL,e,qL,e,e,e,e,e,e,e,e,e,e,e,e,e]
def t3 : Plan := .split [qC,qC,qg,t5,e,t6,q9,qI,qI,t8,t9,t10]
def t12 : Plan := .split [qK,q4,q3,q4,q3,q4,q3,q4,q6,q4,q7,q4,q8,q4,e,e,e,qB,q4,q4]
def t13 : Plan := .split [qK,q1j,q9,e,qC,e,qC,e,e,e,e,e]
def t15 : Plan := .split [q1q,qK,qD,qK,qc,(.split [q1i,q1t,qS,e]),qS,(.split [e,qS,e,e,e,qC,e,qY,e]),e,qD,e,e,e,e,e,e,e]
def t16 : Plan := .split [qF,qF,qE,q8,q8,e,e,e,q9,e,qH,e,qH,e,qE,e,qG]
def t11 : Plan := .split [qC,qC,qC,qC,q1,qg,t12,t13,q1,e,qD,(.split [qK,e,qH,qS,e,e]),t15,q9,qI,qI,t16,(.split [q1x,q7,qU,qS,e,e,q7,e,e,qL,qL,e,e,e,e,e,e,e,qK,e,e]),(u 6 3 qS)]
def t19 : Plan := .split [q7,qS,q7,qS,q7,q7,qV,q7,q7,q7,qH,q7,qX,q7,e,q1A,q7,q7,q7,q1F,q1S,q7,q7,q7]
def t17 : Plan := .split [qI,q7,qI,qI,qV,q7,qW,(.split [q1N,e,e,qH,q1A,q7,e,e,q7]),q1,q7,qI,qI,(.split [e,q1A,e,e,qG,e]),(.split [qH,e,q7,e,q7]),t19,q7]
def t23 : Plan := .split [qW,q1N,q7,q1N,q3,q1N,qH,e,q1A,q1P,qF,e,q1N,e,qG,e]
def t22 : Plan := .split [t23,(.split [e,q1N,qb,q1N,e,q7,q3,q8,q1P,e,e,e]),q9,e,qH,e,qH,(u 6 9 qS),q1A,q1P,(.split [e,e,qS,qF,e,qE,qE,q7,qE]),e,(u 5 7 qS),qG,(.split [e,qS,q8,q1P,e,e,e,e,e,e])]
def s1 := mv rb 3377
def s2 := mv s1 2096
def s3 := mv s1 64
def s11 := mv s1 2112
def s17 := mv s1 2128
def s22 := mv s1 3411
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h3 : Safe ct 10 s3 := viaPlan t3
set_option maxHeartbeats 1200000 in
theorem h11 : Safe ct 10 s11 := viaPlan t11
set_option maxHeartbeats 1200000 in
theorem h17 : Safe ct 10 s17 := viaPlan t17
set_option maxHeartbeats 1200000 in
theorem h22 : Safe ct 10 s22 := viaPlan t22
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h3 (one h11 (one h17 (group [qI] (one h22 done))))))
end A.Pivot.R9
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part9 : FrontPlan.Safe ct 11 (rk.getD 9 blank) := R9.h1
end A.Pivot
namespace A.Pivot.R10
open FrontPlan
def t4 : Plan := .split [qZ,e,qS,q1,qU,q7,qZ,qF,e,e,e,qb,e,qH,q5,e,e,qz,e]
def t5 : Plan := .split [q7,q7,q7,qU,q1L,qS,q7,qS,e,q1,q1,qS,qb,qw,e,q1O,q1L,q7,q7,qb,q1,e,e,e,q7,q1L,q1L,q7,q7,e,e,q1,q1,q1,q1,qG]
def t6 : Plan := .split [q7,q7,q7,qU,qS,qS,q1,qS,q9,q1L,q7,qb,q1,e,qb,q1L,q7,e,q1,q1I]
def t2 : Plan := .split [ql,(.split [qZ,q9,ql,e,e,e]),ql,qW,qW,qW,q1,q1,qI,t4,qh,q9,qW,q9,q1,(.split [qW,e,qW,q1N,e,e,e]),(.split [qH,qH,qZ,q8,e,e,qZ,q6,e,e,qU,e,q6]),(.split [q5,e,q1N,qz,qb,e,e,q1N,e,q8,qz]),t5,t6]
def t7 : Plan := .split [(.split [qH,e,e,q7]),e,qF,qF,qI,(.split [q7,qZ,qZ,e,e,e]),(u 4 10 qE),e,(.split [qH,qH,qZ,q6,e,e,qZ,e,e,e,q6,q21,e,e,e,e]),q1,e,e,e,e,q21,q1,q1]
def t9 : Plan := .split [qV,qW,q1,qj,(.split [qH,e,qS,e,q6,e,e,e,e,q1p,qE]),q1,e,(u 4 8 q7),q1p,(.split [q7,qE,q6,e,e,e,e,qE,qE,e,qE]),q1]
def t12 : Plan := .split [q1F,q7,qE,qU,qE,qS,qE,qS,qH,qS,qE,qz,q12,q1t,qE,qH,qE,q1F,qH,qE,q12,qE,qE,qE,qH,qE,qE,q1S,e,qE,qE,qH,qE,q1F,qE,qH,q22,q12,q1U]
def t13 : Plan := .split [q7,qE,q7,qE,qS,qS,qS,q12,qE,qE,qH,qE,q12,qE,qE,qE,qH,qH,qE,qE,q18,qE]
def t11 : Plan := .split [ql,qI,ql,qI,qI,qI,qM,(layer 19 [(265773,qS),(16,qH),(8192,qE)]),qh,(layer 7 [(89,qE),(2,q7)]),(.split [qc,q1,e,qD,e,qS,e,q21,e,qE,e,e,q21]),(.split [e,e,qH,qS,e,e,e,e,qE]),qI,qI,(.split [qH,e,qH,q8,e,e,qH,e,qH,e,qE,qE,q6,e,e,e]),t12,t13]
def t15 : Plan := .split [qS,qE,qS,qE,q7,qS,qS,q23,qE,q1F,qE,qE,qE,e,qE,qH,q7,qE,qE,qE,q18,qE]
def t14 : Plan := .split [qI,qE,qZ,e,(u 4 10 qE),qE,q21,qE,qE,qI,e,t15,qE]
def t17 : Plan := .split [e,qS,q7,q7,qS,e,qS,qE,q7,qS,qE,q7,q7,qG,q7,q7,q7,qb,e,q7,q7,e,q7,q7,q7,q7,qG,q7,e]
def t16 : Plan := .split [qU,e,qF,qF,qI,(layer 8 [(21,q7),(2,qZ)]),d9,e,e,e,(.split [qH,e,qZ]),t17,(.split [qS,q7,qS,q7,e])]
def t18 : Plan := .split [qI,ql,ql,(.split [qH,qE,qW,e,qE,e,q7]),qC,qI,e,qI,qI,e]
def t20 : Plan := .split [qE,qS,qE,q7,qS,qE,qS,qE,qS,q23,qE,qE,qH,qE,qE,qE,q6,qE,q7,q1s,qE,qE,qE,q18,qE]
def t19 : Plan := .split [qU,qE,qZ,(.split [e,qH,e,q6]),d9,qE,(.split [q7,q7,qD,e,qS,e,qE,qE]),qE,t20,qE]
def t22 : Plan := .split [qE,q23,qE,qS,q7,qE,q7,qS,qE,qS,qE,q7,qS,qE,e,qE,qE,q6,qE,qE,qE,e,qE,q18,qE,qE,qE,qE]
def t21 : Plan := .split [qi,(layer 8 [(220,qE),(2,qR)]),q7,qE,qh,q6,(u 4 10 qE),qE,qU,qE,q7,(u 5 18 q6),d9,qE,(.split [qS,q21,q7,qE,q7,qE,e,e,e,e,qE,e,qE]),qE,e,(.split [qV,e,qE,q6,e,e,qM,qE,e,e,qE,q1A,qE,qE,e,e,qE]),qE,qE,e,t22,qE]
def t23 : Plan := .split [qj,qc,qI,q21,qI,qI,q21,qF,(.split [q7,e,q7,qE,q7,qR,q1N,e,q21,q1N,e,q1m,e]),q21,(.split [e,qR,e,qH,e,qE]),qE,qE,qE,qC,(.split [qE,q1N,qC,q1N]),q21]
def t24 : Plan := .split [q1,ql,qH,ql,qV,q1,q1,(.split [qS,qS,e,qE,q7,q7]),qH,qH,q1,(u 1 1 ql),(.split [qS,qS,qH,qE,e,q7]),(.split [qS,e,e,qE,e]),qF,(.split [qS,e,q7,e,qH,e,e,e,e,qE,e,e,qw,e,e,e,qS]),(layer 9 [(1,qS),(352,qE)]),q21,ql,q1,q1]
def s1 := mv rb 3137
def s2 := mv s1 2352
def s7 := mv s1 3376
def s9 := mv s1 2112
def s11 := mv s1 2384
def s14 := mv s1 3408
def s16 := mv s1 3378
def s18 := mv s1 3154
def s19 := mv s1 3410
def s21 := mv s1 3411
def s23 := mv s1 3156
def s24 := mv s1 512
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h7 : Safe ct 10 s7 := viaPlan t7
set_option maxHeartbeats 1200000 in
theorem h9 : Safe ct 10 s9 := viaPlan t9
set_option maxHeartbeats 1200000 in
theorem h11 : Safe ct 10 s11 := viaPlan t11
set_option maxHeartbeats 1200000 in
theorem h14 : Safe ct 10 s14 := viaPlan t14
set_option maxHeartbeats 1200000 in
theorem h16 : Safe ct 10 s16 := viaPlan t16
set_option maxHeartbeats 1200000 in
theorem h18 : Safe ct 10 s18 := viaPlan t18
set_option maxHeartbeats 1200000 in
theorem h19 : Safe ct 10 s19 := viaPlan t19
set_option maxHeartbeats 1200000 in
theorem h21 : Safe ct 10 s21 := viaPlan t21
set_option maxHeartbeats 1200000 in
theorem h23 : Safe ct 10 s23 := viaPlan t23
set_option maxHeartbeats 1200000 in
theorem h24 : Safe ct 10 s24 := viaPlan t24
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (group [qV,qK] (one h2 (one h7 (one h9 (group [q1,q1C,q1] (one h11 (one h14 (group [(u 1 1 qI)] (one h16 (group [q1] (one h18 (one h19 (one h21 (one h23 (one h24 (group [q1] done))))))))))))))))
end A.Pivot.R10
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part10 : FrontPlan.Safe ct 11 (rk.getD 10 blank) := R10.h1
end A.Pivot
namespace A.Pivot.R11
open FrontPlan
def t4 : Plan := .split [q1l,q13,e,q13,e,e,qR,qr,qr,qC,q3,q13,qR,q3,q13,qR,qR,q13,e,e]
def t2 : Plan := .split [qV,q0,qM,q1,qM,qh,qM,(.split [q3,q3,e,q3,q3,qG,e]),qM,qM,t4,qa,qI,qI,qC,qM]
def t6 : Plan := .split [q3,q8,q7,q8,q8,q8,q3,q8,q8,q8,q8,e,e,qB,q8,q8]
def t5 : Plan := .split [qD,qD,ql,qD,q1,qg,t6,(.split [q1l,e,q7,e,qC,qE,e,e,e]),qC,qC,qC,qC,(.split [qD,e,e,q8,q8,e,q1u,e,qH,qE,e,qG]),qI,qI,(.split [qQ,e,e,q8,qE,qE,e,qE,q7,qE,qE,e,qE]),(.split [q1x,q7,e,e,e,e,e,q13,e,q1n,e,e,e,e,qE,e,qE,qK,e,e]),(.split [qS,q7,qS,qE,e,e,qE,e])]
def t10 : Plan := .split [qH,q3,qR,q8,q8,q3,qR,q3,q3,q3,q3,q3,q3,q3,q3,q3,q3,qG]
def t11 : Plan := .split [q1f,qS,qR,(layer 13 [(2700,qR),(1,q1f)]),q7,e,qS,qR,qS,qR,qJ,qR,qQ,qR,qR,qT,e,qR,e,qR,(u 8 193 qR),qR,(.split [qR,e,e,e,qR,e,qR,e,qT,e,q16,qR]),qR,e,e,qR,qK,qR,q24,qR,qy]
def t12 : Plan := .split [qS,qR,qS,(layer 17 [(108864,qR),(12,qS)]),qR,e,qS,qS,qR,qR,qR,e,qR,qR,qR,e,qR,qR,qR,qR,qR]
def t8 : Plan := .split [qI,qI,ql,qI,qM,qq,(.split [qK,qR,q6,e,q7,qR,q8,e,qQ,e,e,e,e,e,qR]),(.split [e,qq,e,e,qR,q3,qR,e,e,e,qR]),qC,qC,qI,qI,e,(.split [qR,e,qR,e,q11,qR]),t10,t11,t12]
def s1 := mv rb 3393
def s2 := mv s1 2096
def s5 := mv s1 2112
def s8 := mv s1 2128
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h5 : Safe ct 10 s5 := viaPlan t5
set_option maxHeartbeats 1200000 in
theorem h8 : Safe ct 10 s8 := viaPlan t8
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h5 (one h8 (group [qI] done))))
end A.Pivot.R11
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part11 : FrontPlan.Safe ct 11 (rk.getD 11 blank) := R11.h1
end A.Pivot
namespace A.Pivot.R12
open FrontPlan
def t5 : Plan := .split [q1K,qJ,q7,e,qS,qU,qY,qS,q7,e,qS,e,q15,qY,e,e,qY,e,e,qY,q1m,q15,qk,qY]
def t3 : Plan := .split [qC,(.split [q14,e,qY,e,q4,qY,q7,q8,e,e,qY,q19]),qC,(.split [q14,qY,e,q14,qY,q8,qY,e]),qh,e,qi,e,qK,q1m,qW,(u 4 9 qY),qt,e,e,(.split [qj,e,q8,q8,e,qQ,e,e,e,qY,q8,e]),q1m,(.split [q7,q14,q1m,qY,e,e]),(.split [q14,qB,q8,e,q14,e,e,e,qY,qB]),q1m,t5,(.split [qJ,e,qY,qz,e,qY,e,qY,qY])]
def t6 : Plan := .split [qC,qQ,qC,qQ,qi,qc,qY,(.split [q7,q14,qY,e,e,qY]),qt,e,q1m,qY,(.split [q14,e,q8,q3,e,q14,e,e,e,q21,qY,q3,qQ]),qQ,e,qY,e,qY,(.split [qS,e,qE,q7,e,qY,e,q1K,qY,qY])]
def t15 : Plan := .split [qH,qS,qH,qS,qH,q7,q1S,qS,e,qz,e,qU,qH,qS,qH,qH,qH,qH,e,q1S,e,qH,qH,qH,qH,qQ,qQ,qH,qH,qH,qH,qD,qH,qH,qH,e,e,e,e,qH,qH]
def t16 : Plan := .split [qS,qH,qS,qS,q7,qS,qz,qH,qS,qH,qH,e,e,qH,qH,qH,e,qH,qH,qH,e,e,qH]
def t12 : Plan := .split [qI,qI,qI,qI,qM,(layer 17 [(120937,qS),(8320,q3)]),qt,(.split [qH,e,qH,e,q1N,qS,q3,qS,e]),ql,qI,qK,qH,qI,t15,t16]
def t17 : Plan := .split [qC,qp,qp,qp,(.split [qS,q14,qc,qY,q14,q3,qS,qS,qY]),e,qt,e,q21,q21,qc,qc,qp,qQ,qQ]
def t19 : Plan := .split [qi,qc,(.split [q7,q14,qY,e,e]),qt,e,d2,qQ,qY,e]
def t21 : Plan := .split [qj,qc,qI,qI,qC,qj,qQ,qj,qC,qj,qc,qY,qp,qp,qp,qY,qI,qI,qp,qp,e,qY,qj]
def t23 : Plan := .split [qE,q7,q3,qU,qH,qE,qE,qE,qz,q1u,qH,qE,e,e,qE,qH,e,qE]
def t22 : Plan := .split [(.split [q13,q3,qS,q14,qY,q3,q14,qS,qS,qY]),(.split [q13,qB,e]),qt,t23,qE,qc,(.split [qR,q7,qz,e,q1S,e,qH,qB,e,e,e,e])]
def t26 : Plan := .split [qE,qz,q7,q3,qU,qE,q1N,qE,qE,qE,qE,q1N,q1N,q1N,qE,qE,e,qE,q1N,qE]
def t24 : Plan := .split [qC,qt,qc,qz,qt,q8,qt,q8,qC,qt,qC,qt,qt,q8,t26,(.split [q5,q1N,q8,qE,q8,e,q1N]),qc,q8,(.split [qD,e,qF,q8,q3,q8,qF,q3,e,q8,q8,e,q1N,qS,e,e]),(.split [qc,q8,q3,q3]),(u 3 5 q3),q1N,qn,q8]
def t33 : Plan := .split [qQ,qi,q3,qi,qM,qQ,qQ,qc,qN,qc,qK,qc,q1C,qQ,qD,qc,(.split [qc,qS,e,e,e,e,qi,qc,qS,qY,e,qL,qc]),qQ,qQ,qQ,qi,qc,(.split [q7,qS,qc,qY,e]),(.split [q7,qE]),qi,qc,(.split [qV,qc,qY,e,qY]),(.split [e,e,qz,qS,qS,e,qz,qE,qE,qY,e]),q21,qc,qC,qc,q15,(.split [e,qS,e,qE,q1S,q1K,q1K,qY,e,qY]),(.split [qU,qk,qS,qk,qY,qE,qY,qE,qY,qk,e,qk,qk,qY]),qc]
def s1 := mv rb 3122
def s3 := mv s1 2352
def s6 := mv s1 3376
def s12 := mv s1 2384
def s17 := mv s1 3408
def s19 := mv s1 3378
def s21 := mv s1 3154
def s22 := mv s1 3410
def s24 := mv s1 3411
def s33 := mv s1 512
set_option maxHeartbeats 1200000 in
theorem h3 : Safe ct 10 s3 := viaPlan t3
set_option maxHeartbeats 1200000 in
theorem h6 : Safe ct 10 s6 := viaPlan t6
set_option maxHeartbeats 1200000 in
theorem h12 : Safe ct 10 s12 := viaPlan t12
set_option maxHeartbeats 1200000 in
theorem h17 : Safe ct 10 s17 := viaPlan t17
set_option maxHeartbeats 1200000 in
theorem h19 : Safe ct 10 s19 := viaPlan t19
set_option maxHeartbeats 1200000 in
theorem h21 : Safe ct 10 s21 := viaPlan t21
set_option maxHeartbeats 1200000 in
theorem h22 : Safe ct 10 s22 := viaPlan t22
set_option maxHeartbeats 1200000 in
theorem h24 : Safe ct 10 s24 := viaPlan t24
set_option maxHeartbeats 1200000 in
theorem h33 : Safe ct 10 s33 := viaPlan t33
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (group [qg,qQ] (one h3 (one h6 (group [qN,qQ,qK,qC,q1C,qQ] (one h12 (one h17 (one h19 (group [qC] (one h21 (one h22 (one h24 (group [qC] (one h33 (group [qQ] done))))))))))))))
end A.Pivot.R12
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part12 : FrontPlan.Safe ct 11 (rk.getD 12 blank) := R12.h1
end A.Pivot
namespace A.Pivot.R13
open FrontPlan
def t2 : Plan := .split [qD,qW,qW,q8,(.split [q0,q1,qU,e,q0,qU,qU,q1A,qE,e,e,q9,e,qE,e,qE,qU]),e,qK,q8,qC,qt,qh,q8,q8,(.split [qj,qR,e,q8,e,q7,e,e,q6,q6,q6]),(u 5 23 q3),(.split [q8,e,qW,e,e,e,e]),(layer 12 [(37,q3),(3074,q6),(8,q8)]),(.split [e,e,qa,e,e,q7,qS]),qn,q8]
def t7 : Plan := .split [qt,q8,(.split [q7,q3,q7,q3,e,qE,q1u,e,e,qE,q8,qE]),e,q1q,q8,qp,qt,qt,q8,(.split [q3,e,e,e,q3,qS,qE]),q1,(.split [q3,q3,q3,q8,e,q3,e,e,e,q6,e,e,q3,q1p]),q1,q8,e,e,q1p,e,q1,q8]
def t9 : Plan := .split [qV,qW,q1,qj,d7,q1,e,(u 4 8 q7),q1p,e,q1]
def t13 : Plan := .split [q3,q3,q3,q8,q8,qE,q3,q3,q3,qE,qE,e,q6,e,e]
def t14 : Plan := .split [q1F,q7,q7,qS,e,qS,qz,e,qU,qS,qE,q1F,q1S,e,qE,q1S,e,qE,e,qE,e,q3,q1F,e,e,q1B,qE]
def t12 : Plan := .split [qD,qp,qI,qp,qM,(.split [e,e,q3,qE,e,e,e,q13,e,e,qS,q3,q13,q13]),qh,e,(.split [qU,q1,e,q7,ql,qU,q0,q9,qU,e,e,e,e,e,e,e,qU]),(layer 13 [(4104,qE),(4,q3),(64,qU)]),qK,e,qp,t13,(.split [q3,q3,q3,e,q13,qS]),t14,(.split [q7,q13,e,qE,q1S,e,qE,q1S,q18,qE])]
def t15 : Plan := .split [qp,qa,e,qt,(.split [q7,q3,e,qd,e,e,e,e,e]),qE,q1q,e,e,q1p]
def t16 : Plan := .split [(layer 20 [(952200,qE),(8256,ql),(48,q7),(65536,q8),(1,q3)]),(.split [q3,q7,e,e,e,e]),q1q,q8,qp,qt,qt,q8,(u 5 23 q3),e,e,qn,q8]
def t18 : Plan := .split [qa,qp,e]
def t19 : Plan := .split [qj,qD,(.split [q3,qE,q8,e,qE,e,e,q7]),(.split [q1q,q1q,e,e,q1a]),q1q,qp,e,qp,qp,e,e]
def t20 : Plan := .split [qa,e,qt,(layer 16 [(45138,qE),(8,ql),(128,qd),(4,q7)]),qE,q1q,q1p]
def t21 : Plan := .split [q1,qQ,q7,qh,q6,qt,q7,e,qt,qi,qE,q1q,e,(.split [qV,q8,qM,e,e,qE]),e,(.split [qJ,q7,q13,e,e,e,q6,e,q18,qE])]
def t22 : Plan := .split [q1,q7,e,q7,qa,(.split [q1,e,e,qS]),(u 3 2 qE)]
def t23 : Plan := .split [q1,qe,qD,qV,q1,q1,q1u,q1,ql,q3,q1,q1,(.split [q13,e,qE,e,e,qE,e,q7]),(u 3 1 qU),q1p,q1h,e,(.split [qS,e,q7,e,e,qE,e,e,e,e,qw,qS,e,q13]),(.split [q13,q7,qE]),qe,e,qD,q1,q1,q1a,e]
def s1 := mv rb 3138
def s2 := mv s1 2352
def s7 := mv s1 3376
def s9 := mv s1 2112
def s12 := mv s1 2384
def s15 := mv s1 3408
def s16 := mv s1 3378
def s18 := mv s1 3394
def s19 := mv s1 3154
def s20 := mv s1 3410
def s21 := mv s1 3411
def s22 := mv s1 3412
def s23 := mv s1 512
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h7 : Safe ct 10 s7 := viaPlan t7
set_option maxHeartbeats 1200000 in
theorem h9 : Safe ct 10 s9 := viaPlan t9
set_option maxHeartbeats 1200000 in
theorem h12 : Safe ct 10 s12 := viaPlan t12
set_option maxHeartbeats 1200000 in
theorem h15 : Safe ct 10 s15 := viaPlan t15
set_option maxHeartbeats 1200000 in
theorem h16 : Safe ct 10 s16 := viaPlan t16
set_option maxHeartbeats 1200000 in
theorem h18 : Safe ct 10 s18 := viaPlan t18
set_option maxHeartbeats 1200000 in
theorem h19 : Safe ct 10 s19 := viaPlan t19
set_option maxHeartbeats 1200000 in
theorem h20 : Safe ct 10 s20 := viaPlan t20
set_option maxHeartbeats 1200000 in
theorem h21 : Safe ct 10 s21 := viaPlan t21
set_option maxHeartbeats 1200000 in
theorem h22 : Safe ct 10 s22 := viaPlan t22
set_option maxHeartbeats 1200000 in
theorem h23 : Safe ct 10 s23 := viaPlan t23
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (group [qV,q1] (one h2 (one h7 (one h9 (group [q1,qK,(.split [qa,qp,e,e,e,qE,qE]),q1C,q1] (one h12 (one h15 (one h16 (one h18 (one h19 (one h20 (one h21 (one h22 (one h23 (group [q1] done)))))))))))))))
end A.Pivot.R13
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part13 : FrontPlan.Safe ct 11 (rk.getD 13 blank) := R13.h1
end A.Pivot
namespace A.Pivot.R14
open FrontPlan
def t5 : Plan := .split [q7,q7,qS,qS,q7,q7,qS,qU,qY,qS,q1,qR,q15,q7,e,qY,e,qY,q7,qY,q7,e,qj,q25,e,qk,qY,qy]
def t3 : Plan := .split [qI,(.split [qM,qM,e,qj,qM,q8,qS,e,qS]),qh,(.split [e,qS,q6,e]),qW,qW,qW,qW,qi,e,qK,(.split [q7,e,qS]),q1,qQ,(.split [e,qS,q6,e]),qW,(.split [qM,q6,q8,e,e,qM,q6,e,e,qS,e,q6]),e,(.split [qM,qR,qM,e,qR,e,qS]),t5,(.split [q7,q7,qY,qR,e,qY,qY,qR])]
def t9 : Plan := .split [ql,q1N,qH,e,e,e,qF,qF,e,e,qG,e]
def t7 : Plan := .split [qK,ql,qK,qK,qI,t9,qK]
def t15 : Plan := .split [qp,qt,qC]
def t16 : Plan := .split [q26,q26,qI,qH,qp,q26,q26]
def t18 : Plan := .split [q27,q27,qI,qH,qp,q1F,q27]
def t22 : Plan := .split [q1F,q7,qR,qS,dA,e,q1S,qS,e,qH,qS,q1S,qH,e,e,qH,qH,q1S,qR,e,qE,qH,q1S,q6,qE,qH,qH,qH,e,q1S,q7,q1F,qH,q1S,q1e,qH,q1S]
def t20 : Plan := .split [qM,(.split [qS,e,e,qS,q6,e,e,e,q6,qS,q13]),dB,e,qI,qI,qH,qH,qp,qp,t22,(.split [q7,qS,e,qH,e])]
def t23 : Plan := .split [q7,dB,e,(.split [e,qq,e,qq,e,qU]),qH,qY,(.split [q7,q14,e,qS,e,e,qY]),e,e,e,qY,e,(layer 9 [(256,qk),(131,qq)]),e,(.split [qq,qq,q1A,qE,qS]),qY,(.split [q8,e,e,e,qY]),e,qY,(.split [qS,q7,qY,qR,e,e,qY,e,qY,qR])]
def t27 : Plan := .split [q3,qS,q7,q7,qE,ql,ql,qA,qR,e,qF,e,qA,ql,qA,e,e,qE,e,qE,qU,qA,e]
def t28 : Plan := .split [qR,qS,q7,q7,e,e,q7,qS,qw,qA,qS,q7,q7,q7,e,q7,q7,q7,q7,e,e,q7,qG,q7,qG,q7,q8,q7,q7,q7,q7,q7,e,e,q7]
def t26 : Plan := .split [qI,(.split [e,qM,q7,e,e,e,q8]),dB,e,t27,(.split [q7,q7,q1N,e,e,q8]),qH,e,qF,qF,e,(layer 9 [(80,q3),(1,qH)]),(.split [qH,e,q3,e]),e,t28,(.split [qS,q7,e,q7,e,q8])]
def s1 := mv rb 3139
def s3 := mv s1 2352
def s7 := mv s1 320
def s15 := mv s1 336
def s16 := mv s1 1313
def s18 := mv s1 2337
def s20 := mv s1 3361
def s23 := mv s1 3377
def s26 := mv s1 3378
set_option maxHeartbeats 1200000 in
theorem h3 : Safe ct 10 s3 := viaPlan t3
set_option maxHeartbeats 1200000 in
theorem h7 : Safe ct 10 s7 := viaPlan t7
set_option maxHeartbeats 1200000 in
theorem h15 : Safe ct 10 s15 := viaPlan t15
set_option maxHeartbeats 1200000 in
theorem h16 : Safe ct 10 s16 := viaPlan t16
set_option maxHeartbeats 1200000 in
theorem h18 : Safe ct 10 s18 := viaPlan t18
set_option maxHeartbeats 1200000 in
theorem h20 : Safe ct 10 s20 := viaPlan t20
set_option maxHeartbeats 1200000 in
theorem h23 : Safe ct 10 s23 := viaPlan t23
set_option maxHeartbeats 1200000 in
theorem h26 : Safe ct 10 s26 := viaPlan t26
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (group [qV,qj] (one h3 (group [q1C,q1C,qj] (one h7 (group [q1C,qK,qI,q1C,qj] (one h15 (group [q1C] (one h16 (one h18 (one h20 (one h23 (group [qI] (one h26 (group [qI,q1C,qj] done))))))))))))))
end A.Pivot.R14
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part14 : FrontPlan.Safe ct 11 (rk.getD 14 blank) := R14.h1
end A.Pivot
namespace A.Pivot.R15
open FrontPlan
def t2 : Plan := .split [qM,qV,qM,qV,qI,qM,q0,qK,qS,q1,qh,qM,e,qM,qS,qM,qh,q5,qS,(.split [qS,q14,q14,qS,qS,q3,q3]),qZ,qS,qa,(.split [e,q1j,q1j,qS,e,e,qS,qR,e,e,q1W,qR,qS,qY,qH,e,e]),qM]
def t5 : Plan := .split [q0,qS,qH,qH,qS,qO,q12,qS,qS,qS,qS,qS,q1W,qH,qS,qS,qS,qS,qE,qH,qE,e,q12]
def t4 : Plan := .split [qo,q6,q6,qo,qI,qo,qo,qH,qS,qo,qh,q6,qh,q12,t5,q12,qS,qS,(.split [qS,q3,q3,q13,q3,e,q13,qR,q13,q13,qS,q1W,qS,q3,q3,e,e]),qh,q6,q6,(layer 9 [(192,qS),(2,q6)]),qo,qS,q26,q27,(.split [qS,q6,q6,qS,q13,e,e,e,e,e]),q1M,qS,e,(.split [e,qH,q6,e]),qS,e,q1W,qo]
def t6 : Plan := .split [ql,qh,qK,q8,qD,q8,qh,q8]
def t12 : Plan := .split [qU,qU,qK,qO,q6,q12,q7,qO,q8,q12,q2,q2,q9,qb,qA,q12,qz,qd,qO,q12]
def t14 : Plan := .split [qU,qZ,qE,q8,q8,q12,qE,qH,e,qH,qE,qE,q3,q3,q12,e,e,(.split [e,qS,qE,e,e])]
def t15 : Plan := .split [qU,qU,qS,qE,q7,qS,qU,qS,q0,qU,qU,qU,qH,qH,qH,qU,qH,qE,q12,qE,qE,q12,e,qE,qE,qU,q1O,q12]
def t10 : Plan := .split [qK,qU,qI,qI,ql,qU,ql,ql,q0,qU,t12,(layer 13 [(5536,q12),(5,qH),(72,qE),(16,ql)]),dC,qU,qI,ql,qI,qI,qI,qh,(.split [qU,qH,e,qE,qH,e,qE,qH,qS,e,e,q3,q1u,qE]),t14,(.split [q7,ql,e,qE,e,e,qE,qE,qS,e,e,e,qE]),t15,qU]
def t17 : Plan := .split [qS,qE,qS,qE,qE,qS,q7,qS,qS,qS,qE,qE,qH,qE,q12,qE,qE,qE,qH,qH,qE,qE,qH,qE,q18]
def t16 : Plan := .split [qI,qE,qI,qE,qI,qE,qI,qI,qo,qE,qO,q12,q1W,qE,qI,qI,qh,qE,(.split [qU,qH,e,qE,qH,e,qE,qE,qE,qH,qS,e,q3,e,e,qE]),qE,qI,qI,qI,qI,qI,qI,qE,qE,(.split [qE,q12,qH,qE,e,qH,q12,e,q6]),qE,t17,qE]
def t23 : Plan := .split [q29,q7,q7,q7,q1S,qS,qS,q28,qz,qU,qE,qS,e,q1S,e,qE,q1S,e,qE,e,qE,e,qD,e,e,q2A,qE]
def t20 : Plan := .split [qC,qp,qp,qp,qD,qD,qD,qD,q1,q28,qt,(.split [q3,e,q3,q7,q3,qE,qO,q3,q3,e,e]),dC,q28,qK,q1q,qp,qp,qh,q1q,(.split [qD,e,e,q8,q8,q3,q3,q3,q3,e,qE,qO,q3,e,e]),q1q,t23,q28]
def t24 : Plan := .split [qp,qp,qp,qI,qp,qo,(.split [q3,q3,q3,q8,e,q3,q3,e,e,q3,qE,qS,e,qB,e,e,e]),e,q1W,qH,qE,qh,qh,qp,qp,qp,(u 5 6 q3),(.split [qE,q3,qE,q3,qS]),(.split [q7,q7,qS,qE,e,qE,e,e,e])]
def t30 : Plan := .split [qS,q12,q7,q6,qV,q12,qS,q8,qU,q12,qS,q12,e,q12,q6,q6,q8,q8,q12,e,q12,q1M,q12,qz,q23,q12,e,q1W,qz,q12]
def t33 : Plan := .split [dA,q1S,e,q1S,q6,qE,qH,qH,qH,e,q1S,qH,q7,q1F,e,qH,qS,qR,e,qH,q1S,q7]
def t35 : Plan := .split [qS,qS,qE,qS,qS,qH,qH,e,qH,qE,qE,qH,qE,q12,e,q6]
def t25 : Plan := .split [q1F,q1p,qh,qH,qH,qH,q3,q6,t30,qh,ql,q6,qK,qH,qD,q6,q26,q1F,t33,q6,qm,q6,q1M,qH,(.split [q7,qH,qB,e,q1S,qR]),qm,t35,(layer 16 [(2236,qE),(1,qS),(8192,q7),(64,q6)]),qH,q1p,qm,qH,qm,q1W,qI,q6,qh,qh,q1r,q1Y,q1W,qm,q2B,qH,q29]
def s1 := mv rb 3395
def s2 := mv s1 2096
def s4 := mv s1 3120
def s6 := mv s1 2352
def s10 := mv s1 2112
def s16 := mv s1 3136
def s20 := mv s1 2128
def s24 := mv s1 3152
def s25 := mv s1 512
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h4 : Safe ct 10 s4 := viaPlan t4
set_option maxHeartbeats 1200000 in
theorem h6 : Safe ct 10 s6 := viaPlan t6
set_option maxHeartbeats 1200000 in
theorem h10 : Safe ct 10 s10 := viaPlan t10
set_option maxHeartbeats 1200000 in
theorem h16 : Safe ct 10 s16 := viaPlan t16
set_option maxHeartbeats 1200000 in
theorem h20 : Safe ct 10 s20 := viaPlan t20
set_option maxHeartbeats 1200000 in
theorem h24 : Safe ct 10 s24 := viaPlan t24
set_option maxHeartbeats 1200000 in
theorem h25 : Safe ct 10 s25 := viaPlan t25
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h4 (one h6 (group [qh] (one h10 (one h16 (group [qK,qI] (one h20 (one h24 (one h25 (group [qh] done)))))))))))
end A.Pivot.R15
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part15 : FrontPlan.Safe ct 11 (rk.getD 15 blank) := R15.h1
end A.Pivot
namespace A.Pivot.R16
open FrontPlan
def t2 : Plan := .split [q1J,q1O,q1J,q1O,(.split [q2C,q7,qS]),q1,q1O,(.split [q2C,qq,qS]),q2D,q1J,(.split [q7,e,q18,qS,qS,e]),q1O,q1O,q1O,q2D,q2D,(layer 17 [(28862,qS),(65792,qY),(512,q1O)]),(layer 11 [(65,q1O),(1664,q18),(312,qS)]),q1J,q0]
def t6 : Plan := .split [q18,q1,q2F,q18,q2D,q18,e,q18,q1,q18,e,q2D,q18,q18,q2C,q25,q25,q18,e,q18]
def t4 : Plan := .split [q1J,q2D,q2F,q15,(.split [qR,qr,qR,qS,q7,q13,e,q13,q18,q18,q18,qR]),(.split [q1O,q7,q18,q18,e]),q1,q1,q25,(.split [q1K,e,qr,e,q7,q13,e,qa,qR]),q25,t6,q1,q2D,q2C,q1,q2C,q25,(.split [q10,q18,q18,q13,q18,q13,e,q18,q18,qS,q18]),(.split [qS,q1J,q1V,e,e,qR,q18,q7,e,q7,q18]),qg]
def t9 : Plan := .split [q10,q12,qM,qo,qo,q12,q1O,q12,qS,qS,e,e,q12,qS,qm,q12]
def t10 : Plan := .split [q5,q18,qR,q2F,q2F,e,q1J,qM,e,qR,e,e,e,e,q2F,e,qR,e,qY,e,q18,e,e]
def t7 : Plan := .split [q1J,q1K,q2E,q15,q2F,q15,q15,q1K,q25,q1K,t9,q15,qJ,q10,e,(.split [q5,q2F,e,q11,q2F,e]),e,q1K,(.split [q7,qM,e,qq,e,e,e,e,e]),(.split [q10,e,e,e,qS,e,qm]),t10,(layer 19 [(516,qR),(3,q7),(64,q10),(8192,q2F)]),(.split [q1K,e,qq,qR,e]),(layer 17 [(3,q7),(516,qR),(64,q10),(4096,qS)]),q15,q1K,qQ]
def t12 : Plan := .split [q2D,(.split [q1K,q1O,q7,q1,qR,q18]),q25,qo]
def t14 : Plan := .split [q10,q12,q7,q7,qo,q18,q1O,q18,qS,qS,e,q18,q18,qS,qS,qm,q18]
def t16 : Plan := .split [q7,q1V,q7,q7,qS,q1O,q7,qS,q7,qS,q7,q7,q7,q7,q7,q7,q5,e,q7,q7]
def t13 : Plan := .split [q1,q7,q2F,(.split [q7,qq,qS]),q1,q7,q25,q7,t14,(.split [q10,e,e,qS,q7,e,q1e]),q25,q7,(.split [q7,qq,qS]),q7,q7,(.split [q10,e,qS,q7,q1e]),q25,(layer 17 [(66600,q5),(148,q11),(66,q7)]),(u 6 13 q7),q25,t16,q7,qV]
def t17 : Plan := .split [q2D,(.split [q1,q2C,e,qM,qo,qv]),q25,(.split [q7,qo,qo,q5,e,e,q1K,qo,e,e]),qo]
def t19 : Plan := .split [q25,(.split [e,qR,e,q2F,e,qR,q7,e,e,e]),q1O,q18,q2F,q2F,q1J,e,qS,q18,q7,e,q22,q18,q18,q2F,qr,e,q18]
def t20 : Plan := .split [q1O,q1O,e,e,qS,e,q2F,e,q22,q1W,q1W,q1W,e,e]
def t22 : Plan := .split [qY,q2F,q2F,q2F,q18,qY,q2F,q1v,qY,qY,qY,e,q1v,q2F,q2F,q18,e,qY,qY,q18,e,q2F,qY,q1v,qY]
def t24 : Plan := .split [q1O,q7,q1O,q1J,q1O,qS,q2F,q18,q1O,q7,q1O,q1O,e,q1O,e,e,e,e,q18,e,e,e,q18,q1O,qU,q1L]
def t18 : Plan := .split [q1J,q1O,qM,q2D,q2D,q1O,t19,(.split [q1O,q18,q2F,q18,e,qS,q7,q18,e,q2F,q18]),q1,q1O,t20,(.split [q2F,e,e,qS,q2F,q18,e,q18,q1O]),q2D,q2D,q1O,q1O,q2E,t22,(.split [q1O,e,q1O,q2C,q7,q18,e]),q25,q25,q1W,t24,q1O]
def t30 : Plan := .split [q1O,q18,q7,q7,qo,q18,q10,q12,qS,qS,e,q18,q18,e,qS,q22,q18]
def t29 : Plan := .split [q1,q7,qM,q1,q1,q7,q1,q7,t30,q1,q2E,qZ,q7,q7,(.split [q18,e,qS,q7,q18]),qZ,(.split [q7,e,e,e,e,e,q18,qS,e,e,q7,q18]),q1,q7]
def t34 : Plan := .split [q2F,e,qo,e,q10,e,qS,qS,q1O,e,qS,qS,e,e,e]
def t33 : Plan := .split [q15,q1K,qM,q15,q2D,q1K,q2F,q2F,q1,q1K,t34,q15,e,(.split [e,q7,q18,qS]),q2F,q25,(.split [e,q18,qY,q18]),q25,q2F,q15,q1K]
def t35 : Plan := .split [q1,q7,qM,q1,q1,q7,q2F,q1,q1,q7,(.split [q7,q7,qo,e,q10,e,qS,q18,q1O,q18,qS,q18,e,e,e,e,q18]),q1,qa,e,q7,(u 5 30 q18),qa,(.split [q7,e,e,q7,e,q18]),q1,q7]
def t40 : Plan := .split [q1K,q10,qo,q12,q7,q10,qo,q12,q1O,q12,qS,qS,q10,q10,qo,qo,e,q12,e,qS,e,e,qS,e,q1W,q10,q12,qz]
def t41 : Plan := .split [q5,q18,q1,q18,q7,q18,q2D,q1O,q1O,q18,qS,qS,q1O,q18,q22,e,e,q18,qS,q18,qS,q18,q1O,q18]
def t42 : Plan := .split [q1K,q18,q1,q18,q7,q7,q15,e,q10,q18,qS,q13,q1O,q18,qS,q18,q7,q18,q18,q18,q13,e,e,q18]
def t39 : Plan := .split [t40,q1W,qM,qo,t41,q1W,q2F,q22,t42,q1W,q1W,q22]
def t48 : Plan := .split [q7,q1O,q1V,q1V,q1V,qM,q1V,q1V,q1V,qo,q1V,q1V]
def t47 : Plan := .split [q2F,q1J,t48,q2E,q5,q1,(.split [e,qJ,qS,q1V]),q1,qM,qo]
def s1 := mv rb 512
def s2 := mv s1 3088
def s4 := mv s1 3104
def s7 := mv s1 3120
def s12 := mv s1 3376
def s13 := mv s1 3136
def s17 := mv s1 3392
def s18 := mv s1 3105
def s29 := mv s1 3137
def s33 := mv s1 3122
def s35 := mv s1 3138
def s39 := mv s1 3395
def s47 := mv s1 1536
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h4 : Safe ct 10 s4 := viaPlan t4
set_option maxHeartbeats 1200000 in
theorem h7 : Safe ct 10 s7 := viaPlan t7
set_option maxHeartbeats 1200000 in
theorem h12 : Safe ct 10 s12 := viaPlan t12
set_option maxHeartbeats 1200000 in
theorem h13 : Safe ct 10 s13 := viaPlan t13
set_option maxHeartbeats 1200000 in
theorem h17 : Safe ct 10 s17 := viaPlan t17
set_option maxHeartbeats 1200000 in
theorem h18 : Safe ct 10 s18 := viaPlan t18
set_option maxHeartbeats 1200000 in
theorem h29 : Safe ct 10 s29 := viaPlan t29
set_option maxHeartbeats 1200000 in
theorem h33 : Safe ct 10 s33 := viaPlan t33
set_option maxHeartbeats 1200000 in
theorem h35 : Safe ct 10 s35 := viaPlan t35
set_option maxHeartbeats 1200000 in
theorem h39 : Safe ct 10 s39 := viaPlan t39
set_option maxHeartbeats 1200000 in
theorem h47 : Safe ct 10 s47 := viaPlan t47
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (group [q2E] (one h4 (one h7 (one h12 (one h13 (one h17 (one h18 (group [q2D,q2E] (one h29 (group [q2E] (one h33 (one h35 (group [q25] (one h39 (group [qV] (one h47 done)))))))))))))))))
end A.Pivot.R16
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part16 : FrontPlan.Safe ct 11 (rk.getD 16 blank) := R16.h1
end A.Pivot
namespace A.Pivot.R17
open FrontPlan
def t3 : Plan := .split [q2F,dD,q5,q1,(.split [qU,qE,qE,e]),(.split [qU,e,qE,qS,qS,e,e,qY]),qf,q1J,(.split [q7,e,e,q1O,e,q18,qS,qS,e]),qY,qa,qS,qS]
def t5 : Plan := .split [q25,q3,q1h,qB,qK,qQ,qB,q14,q1,q1,qD,qg,q1,qg,(.split [qJ,e,e,e,qE,qE]),(.split [q7,e,qF,e,qE,e,qE,e]),qg,qg,q1,qg,(.split [q7,q7,q13,q7,e,q7,qq,e,qS,e,e,qR,q7,q7]),qB,qp,q25]
def t8 : Plan := .split [q25,dD,dE,q1,qQ,(layer 9 [(297,q7),(16,qE)]),(.split [qE,e,qr,q1,qR,q1O,q18,e,e]),q1,q2C,(.split [q1K,e,e,e,e,q18,qR]),(.split [q7,e,e,q1,e,q18,e,q18,q1V]),qR,q1,qR,q13]
def t12 : Plan := .split [q7,qz,qz,qz,qz,qz,qz,qz,e,e,e,e,e,q10,e]
def t13 : Plan := .split [qU,qE,qR,qC,qC,qJ,qR,e,e,q1z,e,q2H,e,q1z,qK,qJ,qR,e,qY,q18,qE,qH,q18,e,q1z]
def t14 : Plan := .split [q7,q7,qR,qH,qH,e,qR,e,qz,q2H,qz,q2H,q2H,qK,e,qH,q2H,q18,qE,q18,q2H]
def t15 : Plan := .split [q7,q7,qR,q3,q3,qJ,qR,e,qz,q2H,qz,q2H,qS,q3,q2H,q18,qE,q18,q2H]
def t9 : Plan := .split [q1J,qh,qQ,qe,qJ,qK,qQ,qK,qQ,qQ,qJ,qj,qJ,qI,qQ,q1J,qQ,(.split [qU,qK,qJ,q11,qK,qH,e]),q2G,qz,(.split [q7,qH,qJ,qq,e,qJ,e,qH,qH,e]),(.split [qz,e,e,q1z,qS,e,qm]),q2G,t12,(.split [q7,q7,q8,e,e,qJ,qz,e,qZ,qa,e]),t13,t14,(.split [qJ,qR,qq,qR,e]),t15,qQ,qJ,q15]
def t17 : Plan := .split [q1J,q1J,q5,q2E,(u 3 2 qS),(.split [e,qS,qS,qS,qY,qz,qY,e]),qM,qo,qo,qz,q1J,qo,(.split [q5,q5,e,q10,qS]),(.split [q7,q7,q1V,q1V,e,qz,e,qM,e,qZ,e,q10]),(.split [qR,qr,q1z,e,q18]),qZ,qa,dF]
def t19 : Plan := .split [q0,q14,qV,qh]
def t24 : Plan := .split [(.split [q7,q1O,e,q1V,e,qM,q1V,q1V,q1V,qo,q1V,q1V]),(.split [qZ,q7,q10,e,q7]),q1,q7,q1,q7,qM,q7,qo,qo,(.split [qZ,q7,q10,e,q7]),q7,q7,q7,qo,(.split [q7,e,q7,q7,e,q5,qS]),(.split [q7,q7,q1V,q18,e,qz,q7,e,e,q5,e,q10]),(.split [q7,e,qf,e,q1V]),q5,(.split [qS,qz,e,e,q1V]),dG,q7]
def t25 : Plan := .split [q0,qD,qD,qI,q3]
def t29 : Plan := .split [q2F,(.split [q5,e,q1V,e,q18,e]),(.split [q1O,e,qM,q1V,q1V,e,qo,q1V,q1V]),q5,q1,qM,qo]
def t30 : Plan := .split [q2F,q25,(.split [qM,qM,qo,e,q1O,qZ,q1,e,e,e,e]),q5,q15,q15,qM,qo,(.split [q2F,q2F,qR,qr,e,e,e,qR,e,qY,e,e]),qZ,qa]
def t31 : Plan := .split [q1J,q15,q1J,q2D,q1J,q2F,q1J,(.split [q1K,q1,q1K,e,qS,qY,e,q1V,e,qY,q18,qY,e]),q1J,q25,q1J,q1J,q1J,(.split [qM,q1J,e,q18,e,qS]),(.split [qM,e,q1V,e,q18,qz,q18,qo,q18,qS,q18,e,q18]),(.split [qq,qR,qq,e,q18,qS]),q1J,q1J]
def t33 : Plan := .split [qQ,qQ,q5,(.split [e,qJ,qS,e]),qM,qo,qo,(layer 13 [(1680,q18),(2060,q1V),(99,qM),(256,q6)]),qo,(.split [q1K,qY,qR,q7,qY,e,qE,qE,q6,qY,qR])]
def t35 : Plan := .split [q7,q18,qM,q1O,q7,q18,q1O,q18,q5,q18,q22,q18,e,e,q18,e,q18,q18,q1O,q18]
def t38 : Plan := .split [qM,qo,qM,q1V,q18,q1V,q1V,e,q1V,q1Q,qS,e,q18,qm]
def t39 : Plan := .split [q5,qS,q5,q1O,q1V,qS,q1V,q1V,q1V,qS,q1V,q1J,q1V,q7,q7,q7,e,q7,q7,e,e,q1V,q10,q10,q1V,q5,e,q1V,q1V,q1V,e,q7,q8,q1Z,e,q1V,qu,e]
def t34 : Plan := .split [qW,q25,(.split [e,e,q7,qo,qZ,q7,q10,e,q7]),t35,(.split [q7,qM,e,e,q5,e,q1V,q1V,q18,e,q18,e,e,q1Q]),q2F,q1V,q1,q1V,(.split [q7,qM,qM,q7,q5,qS,qS,q1K,q2F,e,e,e,qS,qS,qS,e]),(.split [q7,qM,q7,qz,q7,q5,qS,e,q1V,q1V,q1V,q1V,e,e,e,qS,e]),q1J,q1V,(.split [qM,qM,q1V,e,qq,qS,qS]),t38,t39,q1V]
def t43 : Plan := .split [q7,q7,qR,qS,q1L,q1,qS,q1W,q1V,e,e,q7,e,e,e,qS,q5,q1I,qv,q1G]
def t41 : Plan := .split [qV,qW,qZ,qZ,q1,qa,qM,qM,qo,qo,qo,t43,(.split [q7,qS,q7])]
def t45 : Plan := .split [q1J,e,q1O,q1L,qU,q1O,q1L,q5,e,q1J,e,q7,e,q1V,e,e,e,q1J,e]
def t46 : Plan := .split [q13,qr,q13,qS,e,e,e,qr,qS,qE,qS,qr,q1J,q18,qr,q7,q12,e,qr,e,e]
def t47 : Plan := .split [q13,qf,e,e,qS,q1k,qS,e,q1V,e,e,qS,q12,q1W,e]
def t48 : Plan := .split [qS,qY,qS,qY,qc,qE,qY,qY,qY,e,qY,qY,qS,qY,e,q14,qE,qY,e,qY,qY,e,qY]
def t49 : Plan := .split [q5,qR,q18,q1J,q18,q18,q1O,qR,q18,e,qY,q18,e,q7,q18,q18,e,e,q18]
def t50 : Plan := .split [q1O,q1V,q18,q1V,q1V,q1V,q1O,q1V,q18,q7,q7,e,q18,e,e,q1V]
def t51 : Plan := .split [q1L,q7,q1L,q4,q1L,e,q0,qS,q1L,q1O,q1L,qR,q1L,q7,q1L,e,q1O,q1L,e,q2,e,q17,q1z,qE,e,e,e,q18,e,q1Q,qS]
def t44 : Plan := .split [q1h,qU,dD,q1L,qM,q1j,q1,q1O,t45,(.split [q1O,e,e,e,q2F,q18,q7,q1V,e,e,e,e,q1O]),(.split [q13,e,qU,qU,qR,qr,q7,e,e,e,e]),e,q5,q1L,t46,(.split [q13,qS,q1z,qS,qS,q18]),q1,q1L,t47,(.split [qS,e,qS,qS,q1V]),qK,(.split [q13,qR,q13,q13,qR,q1O,e,q13,qR,e,qE,qR,qR,q1L,qR,q1Q,qR]),q1L,q1L,q2E,t48,q14,q3,t49,(.split [qR,qr,qR,qY,qJ]),t50,(.split [q1L,e,q1L,q7]),(layer 7 [(52,qS),(9,q7)]),q1W,t51,q1L]
def t52 : Plan := .split [qe,qU,q5,qM,q5,qM,q5,(layer 12 [(2355,q5),(128,q1V),(4,qM)]),q5,q5,q5,q5,q11,q5,q2E,q1L,q5,e,e,q5,(.split [q5,q5,q1V,q1V,e,q18,e,e,q5,q18,q11,q11,q5,q5]),q5,(.split [q7,q13,qE,qS,qS,q1Q]),q5]
def t57 : Plan := .split [q1O,q1L,q7,q7,q1V,qZ,q7,q7,q7,q1,q1,q5,e,q1J,e,q7,q7,e,e,q1,q1]
def t58 : Plan := .split [qS,qS,qS,qz,q12,qS,qS,qS,qS,qS,q1J,q18,qS,e,qS,qS,e,q12]
def t56 : Plan := .split [qK,q7,q1,q7,qM,q1,q1,q7,t57,q1,qZ,q1,q1,q7,q5,q7,t58,q1,q2E,qZ,(layer 9 [(270,q7),(1,q18)]),qZ,q7,q7,(.split [q2H,qS,qS,e]),qZ,(layer 15 [(23120,q18),(129,q7),(8,q1J),(1024,qZ)]),qZ,(.split [q7,qS,qE,qS,qS,e,e]),q1,q7]
def t63 : Plan := .split [qS,qz,qz,qS,qS,qS,qS,qS,q1V,e,qS,qS,qS,e]
def t61 : Plan := .split [qQ,qc,dE,qM,q14,q1,q1K,(.split [q2F,e,q2F,e,e,q1K,e,qS,qY,e,q1V,e,qY,e,qY,q15]),(.split [q1K,qY,e,qY,e]),(.split [q13,qJ,qS,e]),q5,qS,qY,q1,t63,(u 2 1 qz),q14,q14,e,qY,e,q3,(.split [q1K,e,q1V,q1V,e,q1K,q1V,e,e,q7,q18,qY,e,q1V]),(.split [qS,q7]),qY,(.split [e,qS,qS,q1K,qY,q7,qY,e,q1K,qE,q1S,qY,e,qY])]
def t65 : Plan := .split [q7,q7,q1V,q1V,q7,q7,q7,q1O,q1V,qS,q1V,q15,q1V,q1V,q1V,e,q7,e,e,q1V,q1V]
def t66 : Plan := .split [q7,qS,qz,e,q13,qS,qE,qS,q13,q1V,q18,q13,q1L,qS,q13,e,e]
def t64 : Plan := .split [q1,q7,q1,q7,q3,q3,q1,q7,t65,q1,qa,q1,q1,q7,qS,q1,q1,q7,t66,q1,q3,(.split [e,q7,q18,e,e,e,e,q7]),qa,e,q7,(.split [q2H,qE,q13,e]),qa,(layer 14 [(15632,q18),(65,q7),(8,q1V),(512,qa)]),qa,e,q1,q7]
def t68 : Plan := .split [qj,q7,qM,qM,qM,qM,q7,(.split [qM,qM,q7,q1V,qM,q7,q7,e,qS,qS,q1,e,qS,qS,q25]),(u 6 10 qS),qM,q5,q2E,(u 5 17 qS),qS,qS,q1,(.split [q13,q13,q1V,q13,qY]),e,e,e,(u 2 1 q2H),qM,(.split [e,qS,e,qq,e,e]),qS,q3,(u 9 294 q7),qM,qS,(.split [q7,e,qV,qS,q7,q5,qY,q1,q7,q7,q7,qY,q7,qY,qY,e])]
def t70 : Plan := .split [qJ,qz,qh,q12,qV,qz,qH,q12,q1V,q8,q12,qU,q12,qS,qS,qz,qz,q2H,q12,qz,qz,e,qS,qz,q1V,qz,q2H,qS,q2H,qS,q1W,qz,q12,q10]
def t71 : Plan := .split [qS,qS,qS,qS,qU,qE,qS,qS,qS,qS,qS,e,q12,qS,q1L,qS,qS,e,qS,qS,q18,qS,q1Q,q12]
def t72 : Plan := .split [qR,q13,q7,qS,qz,qE,q13,qS,q13,qS,q18,q1V,e,q13,q1L,qS,qE,q18,q13,e,e]
def t69 : Plan := .split [t70,q1W,qo,q12,q3,q6,qM,qo,q1J,q22,qo,q12,t71,q12,qS,qS,t72,q1W,qm,q12]
def s1 := mv rb 1536
def s3 := mv s1 3104
def s5 := mv s1 2096
def s8 := mv s1 3120
def s9 := mv s1 2112
def s17 := mv s1 3136
def s19 := mv s1 2368
def s24 := mv s1 3152
def s25 := mv s1 2384
def s29 := mv s1 2097
def s30 := mv s1 2113
def s31 := mv s1 2369
def s33 := mv s1 3393
def s34 := mv s1 2385
def s41 := mv s1 3409
def s44 := mv s1 3122
def s52 := mv s1 3138
def s56 := mv s1 3154
def s61 := mv s1 3139
def s64 := mv s1 3155
def s68 := mv s1 3156
def s69 := mv s1 3412
set_option maxHeartbeats 1200000 in
theorem h3 : Safe ct 10 s3 := viaPlan t3
set_option maxHeartbeats 1200000 in
theorem h5 : Safe ct 10 s5 := viaPlan t5
set_option maxHeartbeats 1200000 in
theorem h8 : Safe ct 10 s8 := viaPlan t8
set_option maxHeartbeats 1200000 in
theorem h9 : Safe ct 10 s9 := viaPlan t9
set_option maxHeartbeats 1200000 in
theorem h17 : Safe ct 10 s17 := viaPlan t17
set_option maxHeartbeats 1200000 in
theorem h19 : Safe ct 10 s19 := viaPlan t19
set_option maxHeartbeats 1200000 in
theorem h24 : Safe ct 10 s24 := viaPlan t24
set_option maxHeartbeats 1200000 in
theorem h25 : Safe ct 10 s25 := viaPlan t25
set_option maxHeartbeats 1200000 in
theorem h29 : Safe ct 10 s29 := viaPlan t29
set_option maxHeartbeats 1200000 in
theorem h30 : Safe ct 10 s30 := viaPlan t30
set_option maxHeartbeats 1200000 in
theorem h31 : Safe ct 10 s31 := viaPlan t31
set_option maxHeartbeats 1200000 in
theorem h33 : Safe ct 10 s33 := viaPlan t33
set_option maxHeartbeats 1200000 in
theorem h34 : Safe ct 10 s34 := viaPlan t34
set_option maxHeartbeats 1200000 in
theorem h41 : Safe ct 10 s41 := viaPlan t41
set_option maxHeartbeats 1200000 in
theorem h44 : Safe ct 10 s44 := viaPlan t44
set_option maxHeartbeats 1200000 in
theorem h52 : Safe ct 10 s52 := viaPlan t52
set_option maxHeartbeats 1200000 in
theorem h56 : Safe ct 10 s56 := viaPlan t56
set_option maxHeartbeats 1200000 in
theorem h61 : Safe ct 10 s61 := viaPlan t61
set_option maxHeartbeats 1200000 in
theorem h64 : Safe ct 10 s64 := viaPlan t64
set_option maxHeartbeats 1200000 in
theorem h68 : Safe ct 10 s68 := viaPlan t68
set_option maxHeartbeats 1200000 in
theorem h69 : Safe ct 10 s69 := viaPlan t69
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (group [q0] (one h3 (group [qK] (one h5 (one h8 (one h9 (one h17 (one h19 (group [qV] (one h24 (one h25 (group [q2D,q2E,q2E] (one h29 (one h30 (one h31 (one h33 (group [q25] (one h34 (one h41 (one h44 (one h52 (group [q2E] (one h56 (group [q2E] (one h61 (one h64 (one h68 (one h69 done))))))))))))))))))))))))))))
end A.Pivot.R17
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part17 : FrontPlan.Safe ct 11 (rk.getD 17 blank) := R17.h1
end A.Pivot
namespace A.Pivot.R18
open FrontPlan
def t2 : Plan := .split [q1w,q1w,q1w,qK,(.split [qH,qH,qE]),(.split [qU,e,e,qS,qS,e,qE,qE]),(.split [qU,q1I,e,qS,qS,q1I,q1I]),qC,q1w,qI,qI,q2E]
def t5 : Plan := .split [qS,e,qS,qY,qE,qY,qE,qY,e,q1d,qE,q1O,qY]
def t3 : Plan := .split [q2I,q1w,q1w,qC,q1a,qI,qI,(.split [q1a,qk,qK,qE,e]),q1B,qI,(.split [qH,e,e,e,e,qY,qE,qE,e,qG]),t5]
def t6 : Plan := .split [qK,qK,(.split [qH,qH,qE]),(.split [q1a,qS,qk,e,e,qE,qE]),qI,qI,qI,(.split [qK,e,e,qU,q1I,qE,qH,qE,q1I,e,qG]),qI,(.split [qS,e,q1B,e,e,e,qE,e,qE,qU,qU,q1O,e,q1d,qE])]
def t9 : Plan := .split [q1w,q2I,qC,q2I,qK,qI,q2I,q2I,(.split [e,e,e,q1B,e,qE,qk,e,qk,qE]),qk,e,q2I,(.split [qY,qS,e,e,qS,e,qH,e,qY]),(layer 16 [(17974,qk),(33160,qY),(1,qC)]),qk,qk,(.split [q1B,e,e,e,e,q12]),(.split [qU,qS,qS,qS,e,e,qH,e,e]),e,q2I,qM]
def t13 : Plan := .split [qk,qk,qY,qk,qS,qE,qU,qE,q1B,qE,q1a,qE,qS,qY,qk,qk,qY,qE,qE,qE,qY,qk,qE,qE,qY,qE,qE,qE,qk,qE,qk,qY,qk,qE,q6,e]
def t11 : Plan := .split [q1w,q1B,(layer 22 [(1082452,qk),(2951202,qE),(131080,qY),(1,qS),(256,qU)]),qk,q1a,qk,q2B,q1B,(.split [qk,qk,qY,q1B,e,e,qk,qk,qY,e,qE,qE,e,q1I]),q1B,(layer 11 [(2016,qE),(1,qk)]),t13,qk]
def t16 : Plan := .split [qS,qE,q1a,q1I,q1a,qE,q2I,q1I,qU,qE,qk,qE,q1B,qE,q1I,qE,qE,q1y,qE,qE,q2A,qE]
def t18 : Plan := .split [q1Z,q1a,q1I,q1b,qS,q1c,qU,qG,q2A,q1I,qS,q1I,q1B,q1c,q1b,q1Z,e,q1I,q1I,q1I,e,e,q1I,qG,e,e,e,qG,e,q1a,q1I,q1Z,q1I,q1b,e,q8,e,e,e]
def t15 : Plan := .split [(.split [qU,qH,qU,qH,e,e,qE,qU]),q1c,t16,(layer 11 [(1112,q1I),(2,q1a),(128,qE)]),qI,(layer 17 [(82458,qk),(33,q2I),(9216,q1c),(4,qS)]),q2B,q1c,(layer 14 [(3,qH),(68,q2I),(8,q1B)]),t18,q1c]
def t21 : Plan := .split [qC,qk,qk,qY,qk,qY,qU,qY,qk,qY,q1c,qk,qY,qk,qY,qY,qk,q1m,qk,qY]
def t22 : Plan := .split [qk,qk,qU,qE,qU,qS,qY,qk,q1a,qk,qS,qk,qY,qE,qY,qE,qY,qk,qk,qc,qk,qY]
def t20 : Plan := .split [qC,qc,q2I,qk,t21,qk,q1a,qk,qI,(.split [e,e,qY,qk,q2J]),qC,qk,qk,(.split [e,qY,e,qE]),qC,(.split [qk,e,e,q1c,q1I,qk,qk,qk,qY,e,qE,q1N,e]),t22,qk]
def t24 : Plan := .split [q1a,q1a,q1a,q1a,qU,q1I,qk,e,q1B,q1I,q1a,q1I,q1a,q1a,q1a,e,e,q1I]
def t23 : Plan := .split [(.split [q1a,qS,qk,q1a,e,qE,qE]),q1a,qK,q1a,t24,q1a,q1a,q1a,(.split [q1a,q1a,qH,e,qU,e,qS,q1B,q1B,e,e,qE,q1a,q1B,qE]),q1a,q1a,q1a,q1a,q1a,q1w,(.split [qk,e,e,q1B,e,e,q1a,e,qE,qE,qE]),q1a,q1a]
def t27 : Plan := .split [qH,qY,qk,qY,qk,qY,q1a,qk,qU,qY,qk,qY,qY,qk,qk,q1a,qk,qY]
def t25 : Plan := .split [q1w,q1a,qI,q1a,qK,qk,t27,qk,q1a,qk,qC,q1a,qI,q1a,q1a,qI,qk,q1a,q1a,q1a,qk]
def t30 : Plan := .split [qk,qE,q1a,qE,q1a,qE,qH,q2A,qU,qE,qS,qE,e,q2A,q1y,qE,qE,qE,qE,e,q2A,qE]
def t29 : Plan := .split [qI,qI,q2I,q2B,q2B,q1B,t30,q2B,q2B,q1B]
def t35 : Plan := .split [e,qk,q1O,qY,qk,qY,qk,qY,e,qk,qk,qk,qk,qY,qY,qY,qk,e,e,qk,qY,qk,q1K]
def t38 : Plan := .split [e,q12,qS,qS,q1O,q18,e,q18,e,q18]
def t34 : Plan := .split [q2I,(.split [q1O,qk,qk,e,q1Z,e,e,qk,q1I,e,q18,q18,qk,q18,e,e,q13]),t35,q2I,q1Z,q2I,q2E,q2E,(.split [qk,qY,qS,e,q1O,e,qk,qY,e,e,e,e,e,qY,e,qY,q18,qk,qY]),q1Z,q1Z,t38,qK,q2I,q25]
def t40 : Plan := .split [qk,qk,qY,q1w,qk,qU,qY,qk,qY,qk,qY,qH,qk,qk,qY,qY,qY,qY,qk,e,qk,q1z,e,qk,qY,qk,qJ]
def t42 : Plan := .split [qk,qk,qY,q1O,qY,qk,qY,qk,qY,e,qk,qk,q18,qk,qY]
def t43 : Plan := .split [q1a,q2I,q1I,q1O,q1I,e,q1I,qk,qk,e,q1I,e,q1Z,q1I]
def t39 : Plan := .split [q2I,qg,q2I,t40,qk,q2I,qK,q2I,q2I,q2E,q2I,q2I,t42,qk,q2I,t43,q2I,q2E,q2E,qk,(.split [q1a,qE,q1I,qS,e,qS,e,e,e,q1I,e,qY,e,e,e,qE,q18,e]),qk,(layer 13 [(1596,qS),(4098,q12)]),qM]
def s1 := mv rb 529
def s2 := mv s1 3344
def s3 := mv s1 3376
def s6 := mv s1 3392
def s9 := mv s1 3121
def s11 := mv s1 3377
def s15 := mv s1 3393
def s20 := mv s1 3122
def s23 := mv s1 3138
def s25 := mv s1 3139
def s29 := mv s1 3395
def s34 := mv s1 529
def s39 := mv s1 1553
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h3 : Safe ct 10 s3 := viaPlan t3
set_option maxHeartbeats 1200000 in
theorem h6 : Safe ct 10 s6 := viaPlan t6
set_option maxHeartbeats 1200000 in
theorem h9 : Safe ct 10 s9 := viaPlan t9
set_option maxHeartbeats 1200000 in
theorem h11 : Safe ct 10 s11 := viaPlan t11
set_option maxHeartbeats 1200000 in
theorem h15 : Safe ct 10 s15 := viaPlan t15
set_option maxHeartbeats 1200000 in
theorem h20 : Safe ct 10 s20 := viaPlan t20
set_option maxHeartbeats 1200000 in
theorem h23 : Safe ct 10 s23 := viaPlan t23
set_option maxHeartbeats 1200000 in
theorem h25 : Safe ct 10 s25 := viaPlan t25
set_option maxHeartbeats 1200000 in
theorem h29 : Safe ct 10 s29 := viaPlan t29
set_option maxHeartbeats 1200000 in
theorem h34 : Safe ct 10 s34 := viaPlan t34
set_option maxHeartbeats 1200000 in
theorem h39 : Safe ct 10 s39 := viaPlan t39
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h3 (one h6 (group [qg] (one h9 (one h11 (group [qK] (one h15 (one h20 (one h23 (one h25 (one h29 (group [qV] (one h34 (one h39 done)))))))))))))))
end A.Pivot.R18
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part18 : FrontPlan.Safe ct 11 (rk.getD 18 blank) := R18.h1
end A.Pivot
namespace A.Pivot.R19
open FrontPlan
def t2 : Plan := .split [q2I,qg,qN,qh,qK,ql,q9,(.split [qU,q8,e,e,e,qS,qS,q8,qG]),qC,qd,qI,qI,q0]
def t3 : Plan := .split [q1w,q0,(.split [e,qH,qS,e,e]),qh,qC,qI,qI,ql,q9,qI,(.split [qH,e,e,e,e,qY,qE,qU,e,qE,q6,qG]),qN]
def t9 : Plan := .split [qk,e,q1B,q1I,q1a,e,q1c,q1I,q1I,q1I,e,e,e,q1I]
def t8 : Plan := .split [q3,q2I,t9,(.split [qC,qE,e,e,e,e,q2A,q1L]),qC,qC,qC,q1a,(.split [qS,e,q1c,e,qH,e,q1B,e,e,e,e,e]),(.split [qS,e,qH,qE,qE,qU]),qC,q1u,(.split [qU,e,q1B,qE,qE,q2A,qE,e,qE,qE,e,qE,qE]),(.split [qU,e,q1c,e,e,qH,qE,e,qG]),qI,qI,q1w]
def t14 : Plan := .split [qK,q1a,q1a,q1a,q2,q2,qH,q1c,q1B,q1I,q1a,q1I,q1a,q1a,q1a,q1N,qG,q1I]
def t13 : Plan := .split [ql,qK,t14,q1a,q1a,q1a,qI,q1a,ql,q1a,q1a,q1a,q1a,(.split [qU,e,q1B,e,e,q1a,e,qE,qE,e,e,qE]),qC,q1a]
def t15 : Plan := .split [(layer 7 [(7,qU),(48,qS)]),q2I,qC,qH,e,e,(.split [e,qY,qS,e,e,qS,qH,e,qY]),qk,(layer 8 [(152,qY),(1,qU)]),qY,qS,qS,(.split [qU,qS,qS,qS,e,qx,e,qH,e,qx]),(.split [qC,qC,e,e,qY,q1B,qR,e,e,e,e,qY,qH,qE,e,e,e]),(.split [qH,qH,e,e,qS,qS,e,e,e,e,e,qU,qE,e,e]),e]
def t17 : Plan := .split [qE,qY,qE,qS,qU,qE,qU,qE,qE,qE,qS,qE,qE,qE,qE,qE,qE,qE,qE,qS,qY,qE,qE]
def t16 : Plan := .split [qh,q6,q1w,qk,(.split [qY,qE,qS,qU,e,qU,e,qE,qS,qE,qE,qE]),qE,(.split [qS,qS,qS,qU,e,qU,qY,qE,e,e,e,qY]),qY,dH,qE,(.split [qS,qS,e,qE,qE]),qE,(layer 12 [(3744,qE),(1,q11)]),t17,qE]
def t18 : Plan := .split [ql,q8,(.split [q1a,e,qU,q2I,e,e,qU,qU,q1B,e,q1N,qE,e,qE,e,qE,qU,qE,qU]),(.split [q1a,e,q2I,e,e,qk,e,e,e,qE,e,qE,e,e,q1c]),(layer 12 [(3970,qE),(40,qU),(4,qS)]),(.split [q8,e,qE]),qH,(.split [e,e,qk,e,e,q8]),dH,e,(.split [qS,qS,e,q6,e]),qG,(.split [e,qS,e,q1I,q8,e])]
def t21 : Plan := .split [q1u,q1u,q1a,q1a,qS,(.split [qU,qS,qU,q8,qU,e,qY,qE,e,qd,e]),e,qc,(.split [qU,qS,qU,e,qU,e,qS,qE,qE,qE]),qE,q1u,e,(.split [qE,qU,e,e]),qE,qd,qE,(.split [e,q7,qU,e,e,e])]
def s1 := mv rb 1553
def s2 := mv s1 2336
def s3 := mv s1 2368
def s8 := mv s1 2097
def s13 := mv s1 2129
def s15 := mv s1 3138
def s16 := mv s1 3394
def s18 := mv s1 3410
def s21 := mv s1 3155
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h3 : Safe ct 10 s3 := viaPlan t3
set_option maxHeartbeats 1200000 in
theorem h8 : Safe ct 10 s8 := viaPlan t8
set_option maxHeartbeats 1200000 in
theorem h13 : Safe ct 10 s13 := viaPlan t13
set_option maxHeartbeats 1200000 in
theorem h15 : Safe ct 10 s15 := viaPlan t15
set_option maxHeartbeats 1200000 in
theorem h16 : Safe ct 10 s16 := viaPlan t16
set_option maxHeartbeats 1200000 in
theorem h18 : Safe ct 10 s18 := viaPlan t18
set_option maxHeartbeats 1200000 in
theorem h21 : Safe ct 10 s21 := viaPlan t21
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h3 (group [ql,q1w] (one h8 (group [q1w] (one h13 (group [qg] (one h15 (one h16 (group [qK] (one h18 (group [qC] (one h21 (group [qI,qI,q2E,q2E] done))))))))))))))
end A.Pivot.R19
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part19 : FrontPlan.Safe ct 11 (rk.getD 19 blank) := R19.h1
end A.Pivot
namespace A.Pivot.R20
open FrontPlan
def t3 : Plan := .split [(layer 16 [(24965,qy),(33834,qR),(16,q7),(64,q3)]),q1U,(.split [qy,qR,qy,e,qy,q2K,qy]),(.split [q2L,q1U,q2L,e,qy,q2K,qv]),(layer 8 [(134,qy),(1,q7)]),e]
def t4 : Plan := .split [(layer 13 [(328,qy),(50,qv),(4096,q1)]),qv,qe,q1x,qv,qj,qp,qv,qv,(u 6 40 qy),qy,qv,(layer 9 [(384,qv),(1,qy)]),qv,qy,e,qy,e,e,(.split [qy,qR]),qv]
def t6 : Plan := .split [qy,qy,qR,qy,qy,qU,qy,qE,q7,qy,qR,qy,qy,qR,qE,qy,qR,qy,qE,qR,qE,q17,qy,qy,qR,qy,e,qE]
def t5 : Plan := .split [qi,qy,q1x,q2K,q1U,qy,q29,q2K,(.split [qy,qy,qR,q8,e,e,qy,qy,qR,e,qE,q17,e,qv]),(u 4 3 qy),(.split [qy,q8,qy,e,qE]),(.split [qy,qR,e,qy,e,e]),t6,qy]
def t7 : Plan := .split [qi,q1x,qv,qj,(.split [qy,e,q3,e,qU,qE,e,e,e,e,qE,qy,q17,qy,qE]),qy,qv,q1U,qv,qv,qy,q1U,q1U,qy,e,qv]
def t8 : Plan := .split [q2L,e,q1x,q8,qp,qt,q29,q8,(.split [q3,q3,q3,e,qy,e,e]),(layer 14 [(199,q3),(8192,q1U),(8,q8)]),qn,q8]
def t12 : Plan := .split [qe,(.split [qy,qR,qy,e,q7,qR,q8,e,e,qy,qR,qy,qy,qR]),qy,qj,qp,qe,(u 3 4 qy),qy,qy,(.split [qR,e,qE]),(.split [qU,qy,q8,e,e,qR,e,q3,q3,qy,e]),qe]
def t13 : Plan := .split [qv,q1U,(.split [q2L,q2L,qy]),(.split [e,e,q2L,e,e,e,qy,qE,e])]
def t14 : Plan := .split [qi,(.split [q8,e,qy,e,q2K,e,e,q2K,q1U,e,e]),q2L,qj,(.split [q3,e,qy,e,q2K,e,e,e,q1U,q1U,qE]),q2L,q1U,q1U,q1U,(.split [q7,e,q2K,e,e,e,qE,e,qE]),q2L]
def t15 : Plan := .split [qv,qp,(.split [q3,q3,q2L,e,q17,e,q1U])]
def t16 : Plan := .split [(.split [e,qj,qj,qp,qy,e,q1U,q1U,qj]),qj,qj,(.split [qy,qR,qy,e,q8,e,qU,qR,q4,e,e,e,qy,qy,q17,qy,qR]),qy,qj,(.split [qy,qy,q1U,qv,q1x]),qj,q1x,qj,qp,qp,qp,qy,(u 2 1 qR),q1U,q1U,qj]
def t17 : Plan := .split [qv,q29,q29,q29,q2L,q29,q1x,q29,q29,q29]
def t20 : Plan := .split [q1O,qR,e,qy,e,qy,q7,qR,e,qy,qy,qy,qy,qR,qy,qR,qy,e,q17,qy,qR,qy]
def t19 : Plan := .split [q2D,qv,t20,qv,q25,qv,q2D,(.split [e,q7,q18]),(.split [q7,qy,e,q7,e,e,e,e,e,q18,q7]),(u 3 2 qy),q25,(.split [e,e,qy,q18,q1O,q18,e,e,e,q18]),qp,qv]
def t22 : Plan := .split [qy,qy,qR,qU,qR,q1x,qy,q1x,qy,q7,qR,q3,qy,qy,qR,qR,qy,qR,qy,qy,e,qy,q2H,q17,qy,qR,qy]
def t23 : Plan := .split [q7,q7,q7,q1O,q1V,q1V,q1V,qy,qy,q1V,q1V,e,e,q1V,q1V]
def t21 : Plan := .split [q2L,qv,qv,t22,qy,qv,q1U,qv,q3,qv,(.split [q1O,qy,q7,qy,e]),qv,qv,(.split [qy,qy,qR,q1O,qR,e,q18,q7,qR,q1V,q18,q18,q18,e,qy,qR]),qy,qv,t23,qv,qy,(.split [e,qy,q7,e]),(.split [q7,q7,qy,e,q7,e,e,e,q7,e,e,e,q7,qE,q18,q7]),(.split [e,qy,qR]),qy,(.split [e,e,qy,qy,qE,qy,e,q1V,e,qy,q1L,q17,e])]
def t25 : Plan := .split [qU,e,q1I,e,q1y,q1I,e,q1O,e,e,q1I,e,e,q1I,q1L,q1L,q17,e,qy]
def t24 : Plan := .split [q2L,q2L,q2L,e,(.split [qU,e,q1y,q17,e,e,q1I,qE,qE,e,qE]),q2M,e,q2M,e,qp,e,t25]
def t26 : Plan := .split [q2L,q2L,q2L,q2L,q2L,q2L,e,(.split [qU,e,qU,e,q17,qE,qE,qE]),(.split [e,qU,qE,e,e,e,q17]),(.split [qU,q8,qU,e,q17,qE,e]),(layer 12 [(2160,q17),(5,qU)]),(.split [qU,e,qU,e,q17,qE,qE]),(.split [q1O,e,q17,e,q1O,q1O,q1O,q1O,q17,q18,qU]),(.split [qU,e,q17,e,e,q1O,q18,q1Q,q1L,q1L,q1L,q1L])]
def s1 := mv rb 546
def s3 := mv s1 3361
def s4 := mv s1 3121
def s5 := mv s1 3377
def s7 := mv s1 3137
def s8 := mv s1 3393
def s12 := mv s1 3122
def s13 := mv s1 3378
def s14 := mv s1 3138
def s15 := mv s1 3394
def s16 := mv s1 3139
def s17 := mv s1 3395
def s19 := mv s1 529
def s21 := mv s1 1553
def s24 := mv s1 546
def s26 := mv s1 1570
set_option maxHeartbeats 1200000 in
theorem h3 : Safe ct 10 s3 := viaPlan t3
set_option maxHeartbeats 1200000 in
theorem h4 : Safe ct 10 s4 := viaPlan t4
set_option maxHeartbeats 1200000 in
theorem h5 : Safe ct 10 s5 := viaPlan t5
set_option maxHeartbeats 1200000 in
theorem h7 : Safe ct 10 s7 := viaPlan t7
set_option maxHeartbeats 1200000 in
theorem h8 : Safe ct 10 s8 := viaPlan t8
set_option maxHeartbeats 1200000 in
theorem h12 : Safe ct 10 s12 := viaPlan t12
set_option maxHeartbeats 1200000 in
theorem h13 : Safe ct 10 s13 := viaPlan t13
set_option maxHeartbeats 1200000 in
theorem h14 : Safe ct 10 s14 := viaPlan t14
set_option maxHeartbeats 1200000 in
theorem h15 : Safe ct 10 s15 := viaPlan t15
set_option maxHeartbeats 1200000 in
theorem h16 : Safe ct 10 s16 := viaPlan t16
set_option maxHeartbeats 1200000 in
theorem h17 : Safe ct 10 s17 := viaPlan t17
set_option maxHeartbeats 1200000 in
theorem h19 : Safe ct 10 s19 := viaPlan t19
set_option maxHeartbeats 1200000 in
theorem h21 : Safe ct 10 s21 := viaPlan t21
set_option maxHeartbeats 1200000 in
theorem h24 : Safe ct 10 s24 := viaPlan t24
set_option maxHeartbeats 1200000 in
theorem h26 : Safe ct 10 s26 := viaPlan t26
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (group [q1h] (one h3 (one h4 (one h5 (one h7 (one h8 (one h12 (one h13 (one h14 (one h15 (one h16 (one h17 (one h19 (one h21 (one h24 (one h26 done))))))))))))))))
end A.Pivot.R20
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part20 : FrontPlan.Safe ct 11 (rk.getD 20 blank) := R20.h1
end A.Pivot
namespace A.Pivot.R21
open FrontPlan
def s1 := mv rb 563
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := viaPlan q2N
end A.Pivot.R21
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part21 : FrontPlan.Safe ct 11 (rk.getD 21 blank) := R21.h1
end A.Pivot
namespace A.Pivot.R22
open FrontPlan
def t3 : Plan := .split [q8,q3,q7,q3,q8,q6,qU,qZ,qS,qS,qD,q3,q3,q6,q6,qS,q1Y,q1Y]
def t2 : Plan := .split [qM,qh,qM,q0,qK,qS,q1,qV,t3,qM,qM,qM,qM,qS,qM,q5,qS,q14,q14,qM,qh,q14,qZ,qS,qa,qM,qM,qu,(.split [qJ,e,q1g,e,e,qE]),q2I,qS,qv]
def t4 : Plan := .split [qh,qh,qh,qi,q2O,qE,e,q1p,(.split [qw,qw,e,e,e,q1F,q27,q1d,e,qE,qY,e,q1d,q1d,e]),e,qJ,e,qJ,(.split [q0,q2O,qh,qY,qS,e,e,e,qE,qY]),qS,(.split [qS,qi,qJ,qR,e,e,e,e,e,e,e,qR,e,qE]),qw,qS,qu,e,qh,qY,e,qP,q2P,(u 4 8 q1d),e,qh,qE,qY,e,(.split [e,e,qY,e,q18]),qk,qE,qy]
def t12 : Plan := .split [qh,qW,qz,qz,qz,qz,qz,q6,q6,e,e,e,qz,q6,e,q10,e]
def t13 : Plan := .split [qh,qW,qz,qS,qS,qJ,qz,q6,q9,qY,e,qS,e]
def t14 : Plan := .split [qU,qJ,qJ,qJ,qR,q9,e,q9,e,q23,e,e,e,qY,qS,e,e]
def t15 : Plan := .split [q7,q7,q23,qS,qS,qR,qR,qz,q23,qz,qR,e,q23,e,qS,e,qE,q23]
def t5 : Plan := .split [qu,qM,qQ,qN,qQ,qN,qQ,qK,qJ,(.split [qS,qJ,qS,q7,qU,qS,q7,e,qc,qJ,qc,e,e,qE,qc,e]),qJ,q1C,qQ,qH,qJ,qh,qh,q2G,t12,t13,(.split [q0,qS,qJ,e,e]),q2G,qz,(.split [qV,qS,qJ,e,qY,qJ,e,e]),qh,t14,t15,e,(.split [q7,qJ,q8,q8,e,qz,e,qz,e,q23,qY,q8,e,e]),qQ,qJ]
def t18 : Plan := .split [qU,qE,qi,qY,q1d,q2Q,qE,qE,qE,qY,qJ,e,qP,q19,e,q1d,e,q1d,qE,qE,qk,qE]
def t19 : Plan := .split [qU,qE,qE,qi,qE,qY,q1d,qE,q1f,qE,qE,qE,qE,qY,qi,qY,q1d,qE,q2Q,qE,qE,qE,qY,qY,qY,qY,qE,qE,qY,qE,qE]
def t20 : Plan := .split [q7,q7,qE,e,q1S,qh,q1S,qh,q1F,q1F,q1d,q1S,qE,qE,qY,qE,e,q1S,q1S,e,q1F,q1F,q1S,qJ,e,q19,e,q2R,q1S,q1S]
def t21 : Plan := .split [qh,e,qh,qh,e,qE,qz,e,qh,q1G,qE,e,e]
def t17 : Plan := .split [qu,qu,(.split [qJ,qY,qi,e,e,qY,e,e]),t18,(.split [e,qY,qP,e,q1R,e,e,qY]),t19,qY,q2O,dI,t20,(.split [qh,qh,qh,e,q1R]),(.split [e,qi,qE,qT]),(.split [qi,q9,q23,e]),(.split [e,qS,e,qY,e]),qh,qh,qh,qY,t21,(.split [qh,qh,q1G]),qP,q2P,qY,q1R,(.split [q1F,q1R,q1R,e,qY,e,e]),qh,qh,e,(.split [qE,qR,q23,qR,e,qR,e,qE]),qY,(u 3 1 q23),(.split [qS,q2O,qY,e,q1R,e,qY,e])]
def t23 : Plan := .split [qe,q2G,qU,qU,qS,qY,qS,qY,q2,q2,q7,q2G,qS,qY,q6,qY,e,e,qU,qU,qU,qY,qY,q6,qd,q2G,qY]
def t24 : Plan := .split [qU,qC,q0,qh,qU,qh,qU,q7,ql,qU,qc,qU,qU,e,e,q1n,q2S,e,qU,qU,q1d,q1O,q1L]
def t27 : Plan := .split [q2G,qY,qY,qU,qE,qU,qY,qY,e,qY,qS,qY,qY,e,qY,e,qS,qY,qY,qS]
def t28 : Plan := .split [qU,e,qE,qS,qS,qY,qU,e,qE,qY,qE,qE,e,e]
def t29 : Plan := .split [qU,qU,qU,qS,qE,e,qU,qS,qU,qY,qE,qE,qY,qE,qE,qY,e,qE,qU,q1O,qY]
def t32 : Plan := .split [qU,qY,qE,qS,qY,qE,q5,qY,qE,qE,q2S,qY,e,qY,qY,q5,qY,qY,qY,qY,qY,q1Q,qY,qS,qS,qY,qS]
def t22 : Plan := .split [q1f,qK,q2O,q0,qU,t23,(layer 13 [(3284,qY),(4609,qU),(8,q2S)]),t24,qU,q1,qU,ql,(.split [q2O,e,qY,qY,qY,e,qU]),qe,qU,qi,qU,qU,qU,(.split [e,q5,q1M]),t27,(.split [q0,qS,qU,e,qY,qS,qY]),(.split [qC,qY,e,qY,qY,qY]),(.split [qS,qS,qY,qE,q2O,qY,qY,qY,qU,e,e,qS,qY,qY,qS,e,qY,qY]),(.split [q7,qS,qU,qE,qY]),q2,(.split [qV,qE,e,e,qY,qE,q2O,e,qY,qE,qE,e,e,qY,e,e,e,qS,qY,qS]),t28,qd,qK,qU,t29,q1f,(.split [e,qY,e,q1f,q1d,qE,qY,qY,qY,qY,qY,qE,qY]),q2D,t32,q2L]
def t36 : Plan := .split [q2O,qY,qJ,qY,qi,qY,qE,qu,qY,q1f,qY,q1S,qY,qY,qh,qY,e,qY,qY,qY,qY,q1d,qY]
def t37 : Plan := .split [q2O,qY,qS,qS,qR,qE,q1F,qY,qR,q1d,qY,qR,qY,qS,q1d,q1d,qY]
def t34 : Plan := .split [q1f,q1f,q2O,qi,t36,qY,(.split [q2T,qh,qh,qh,q1d,qi,e,e,q1d,qE,e,e,e,qE,q18]),q1p,t37,qY,(.split [qU,q5,e,qS,e,e,qK]),(.split [q1d,q1f]),(layer 15 [(32336,qY),(1,qU),(32,q2S),(4,qE)]),qY,(.split [qU,qi,qi,e,e,e,e,qE,e,e,e,e,e,q18]),(.split [q7,q2O,q2O,e,e,qh,e,e,qh,qE,qE,q18]),(layer 8 [(252,qY),(1,qE)]),qY,qi,q1d,qi,qE,qi,qE,qE,(.split [e,qR,qR,q1d]),qP,qY,q2P,q1d,(.split [qT,qY,qY,e,e,qE,q1f,qY,qY,qY,qi,e,qY,e,e,qY,qY,qY]),qY,q1d,qY,(layer 7 [(85,qE),(42,qY)]),(.split [qS,qE,qR,qY,qS,qY]),q1B,(.split [qY,qY,qY,qY,qY,q24,qY,qY,qY,q24,e,qP,qY,qY,qY,qY,q18,qE,qY]),qY,(.split [q1x,qy,q17,qy,qy,e,q1d,qE,q17,qy,qy,qE,q18])]
def t41 : Plan := .split [qi,qi,(.split [qS,qi,q1d,qh,e,e,qu,qE,qE]),dI,(layer 20 [(920132,qE),(3,q7),(128,q1d),(49152,q1F),(8,qS)]),qS,q2P,(.split [q1d,qT]),e,qT,qE,d9,qE]
def t43 : Plan := .split [qJ,qS,q7,qe,qJ,qU,qJ,qS,q7,qJ,q8,qJ,qR,q9,q9,e,e,q1A,q6,e,e,qJ]
def t44 : Plan := .split [qU,qC,q0,qh,qU,qh,qU,q7,ql,qU,qU,qU,e,qc,e,q1n,q2S,e,qU,qU,q1d,q1O,q1L]
def t46 : Plan := .split [qF,qF,qE,q8,q8,qR,qQ,e,qR,qE,qE,e,qc,e,e,e]
def t47 : Plan := .split [q1J,qR,qS,qR,e,qR,e,qR,q18,qR,q1e,qR,q1e,q7,qR,qS,qR,q13,qR,q1K,qR,q18,qR,q18,q18,e,qi,qR,q25,qR]
def t48 : Plan := .split [q6,qR,qE,qS,qR,qQ,qR,qR,e,qE,qE,qR,q1S,qR,e,qR,qR,q15,qR,qR,qR,e,qR,e,qR,q7,qS,qR,qR]
def t49 : Plan := .split [qU,qE,qE,qE,qE,q1B,qU,qE,e,q1B,q2B,q1B,qk,e,qk,qE,qk,qE,qk,e,qi,q1B,qE,e,qk]
def t42 : Plan := .split [qi,q3,qi,q1,qQ,t43,(.split [qQ,qi,qE,q1S,e,e]),t44,e,qK,e,q1,e,qD,e,qQ,e,(.split [qJ,qc,e,e,qz,e,e,e]),(.split [qS,q7,qQ,qE,qR,qR]),qi,(.split [qU,e,qR,q1S,e,e]),(.split [qD,e,e,qc,e]),(.split [q7,q7,q28,qR,qE]),qi,(.split [q2,qE,qQ,e,q1S,e,e,qU,e,e,q4]),(.split [qV,qE,e,e,e,qR,qE,qE,qc,e,e,qR,e,e,q7,qS,qR,q7]),t46,(.split [q7,qE,qi,e,e,qE,qE,qE,e,e,q1S,e,q7,qE,qE,q7]),(.split [q1n,qE,e,qR,qR]),qp,(.split [qc,q7]),q2U,(.split [q1S,q1d,qR,qE]),t47,t48,t49,(layer 17 [(37628,qE),(1,qU)])]
def t50 : Plan := .split [qi,qi,qi,e,(.split [qi,qJ,e,q1S,qi,qE,q1S,e,e,e,e,q2P,q1d]),(.split [q2T,qh,qh,qh,qi,q1d,qE,e,e,e,q1d,e,e,qE,q18]),q2O,q1p,(.split [qi,qS,q1F,q1d,qR,qE,q1d,q1d]),qQ,e,(.split [q7,qi,e,e,e,e,e,qh,e,e,e,q18,qE]),e,q19,(u 4 8 qi),e,(.split [q1d,q1S,e,q1d,qE,qR,qR]),q1d,(.split [q1d,q1d,qR,q1S,q2Q,e]),q2V,q1d,qE,(.split [qE,qE,qR,q1G,qY]),qR,(.split [qE,qR,qE,qR,qR,qE]),qE,(.split [qE,qE,qR]),(u 1 1 q7),(layer 20 [(608191,qR),(64,q1e),(163840,q18),(8192,q2W),(262144,qE)]),qR,q1B,qE]
def t58 : Plan := .split [qh,e,qw,q7,e,qE,e,q7,e,qw,qS,qw,qw,e,e,e,e,qw,e,qS,e,qw]
def t59 : Plan := .split [qV,q7,q9,qE,qE,q7,e,qE,e,qE,qE,qE,e,q9,q9,qE,qE,qE,qE,qS,qE,qE,qE]
def t62 : Plan := .split [q7,q7,q7,qS,q7,q7,q7,q2H,qE,qE,e,q7,e,e,q7,q7,q7,e,q18,q18,e,q7,q7,qS,qS,q7,q7]
def t64 : Plan := .split [qU,qE,qE,qE,qE,qE,qE,qE,qE,qE,qS,e,qE,e,qE,qE,qE,q18]
def t53 : Plan := .split [qh,qI,qh,qV,q7,qW,q1p,qW,q1p,q1,q7,ql,q1p,q1,q7,qj,q7,qh,qh,q7,(.split [e,e,qE,e,q7,e,e,e,q6,q7]),q7,e,q7,t58,qh,(.split [ql,qE,e,q7,e,qE,e,q2Q,e,e,e,e,qE,qE,qE]),(.split [q7,q7,e,qw,e]),q28,t59,(.split [q7,q7,q7,e,qE,e,qS,qY,e,qO]),qF,q1n,q1p,q7,q1F,q1p,q25,t62,q1a,t64,q1U]
def t67 : Plan := .split [qw,qz,qh,q1S,e,e,e,qh,qE,e,qh,qh,q9,qE,q1F,q1S,qh,qE,e,e,qE,q2P,e,e,e]
def t68 : Plan := .split [qw,qw,qJ,qz,q1S,e,qu,e,q1d,q1G,qE,qY,qz,qz,qh,e,qh,q1G,e,qh,q9,q1F,qh,e,q2P,e,e]
def t69 : Plan := .split [qh,e,q1g,e,qh,q1F,e,qE,q2R,q1S,e,e,e,q1g,e,e,qY,e,e,e,q1g,qw]
def t66 : Plan := .split [qh,qh,qh,q1p,t67,q1p,t68,q1p,q1p,q2O,qE,q1p,(.split [q1F,q7,e,q1d,qS,q1E]),e,(.split [q1F,q7,e,e,qE,e,q1d,e,e,qY,e,e,q7]),(.split [q1F,q1d]),(.split [q7,e,e,qw,e,e,qE,e,e,e,q6,e,e,e,q2H,qh]),(.split [q1g,qE,qh]),(.split [q7,qE,qE,e,qS,e,qE]),qE,q1F,q1F,q1p,q1S,qh,q1S,e,qE,(.split [qE,e,q1d]),t69,(.split [qh,qh,q1S,e,e]),qh,(layer 13 [(3232,qE),(1,qT),(512,q1d)]),qE,(layer 6 [(7,q1F),(8,q1g)]),e,qE,(.split [qE,qE,e,q1d,e,qY]),q1p,(layer 22 [(3015245,q18),(53248,q1e),(128,q2X),(1024,qY),(1048576,qE)]),(layer 10 [(19,qE),(256,q18)]),q1B,qE,q1U]
def t75 : Plan := .split [qU,qE,qE,qS,qS,qE,qY,q1F,qE,q1f,qE,qE,qY,qE,qS,qY,qS,qY,qE,qE,qE,qE]
def t74 : Plan := .split [q1F,q1F,(.split [qS,q2O,qY,qi,e,e,qY]),(.split [qS,e,qh,q1F,qh,qY,e,e,qT,qY]),(.split [e,qi,qE,qT]),t75,qY,q2O,(.split [qi,e,q1F,q1S]),qh,qh,qh,qh,(.split [qh,qh,q1d,e]),qY,(.split [q7,qE,qY,q1E,q7,qY,q1E,qT,qY,qR,qY])]
def t78 : Plan := .split [q1F,qu,q1F,e,q1R,qT,q1d,qT,q1f,qT,q1d,e,qu,qT,qT,qu,qu]
def t79 : Plan := .split [q1F,qE,qT,qT,e,e,e,e,q1g,qR,e,e,qT,e,q1S,e,e,qS]
def t76 : Plan := .split [qu,q19,qu,qi,q1f,qu,qu,q2U,qu,q1F,t78,qu,qu,qu,qu,(layer 9 [(384,qu),(1,q1g)]),qu,qP,(.split [q1F,q1R,qu,qY,qT,qT,e]),e,t79,(.split [qu,qY,e]),e,qu,qM,e]
def t82 : Plan := .split [e,e,q1d,qT,qE,e,q7,e,qE,qS,qS,qE,qY,qE,qT,qY,e]
def t80 : Plan := .split [qQ,qQ,(.split [qu,qi,qE,q1S,e,qY,qh,e]),qi,q2O,qY,e,(.split [e,e,qY,q1S,e,e,e,qS,qY]),e,dJ,t82,(u 3 4 qw),(.split [qS,q1g,e,e,e,qu]),e,e,qP,e,qY,(.split [q1d,qi,e,qY,e,e,e]),e,(.split [e,e,qw,q1g,e,qY,e,e]),e,qQ,qY,(.split [e,e,e,qE,qw,e,qE,qS,e,e]),(u 2 2 qw),qS,qS,e,(.split [qE,e,qR,e,e,qw,qS,q1S,qE]),qY,(u 4 8 qw),(.split [q1R,qE,e,q1S,q19,e,e])]
def t83 : Plan := .split [qM,qu,qh,qi,qh,q1f,qh,(.split [q1d,q19,q1d,e,q1d,q1d,e,q1F,e,e,q1G,qY,q1d,qh]),qh,q1F,qh,qh,qh,(.split [q1F,e,q1d,e,qE,qw,q1G,qE,qE,qY,qE,e,q1G]),qh,(.split [e,qR,e,qh,qE,qE,q1d]),qh,qh]
def t84 : Plan := .split [qM,qM,(.split [e,e,e,qJ,q1g,qE]),qi,q2O,(.split [q1d,e,qS,e,e,e]),(.split [q1F,e,qV,qS,qY,e,e,qY]),qh,q2P,qh,d9,qh,qY,qh]
def t87 : Plan := .split [qK,qK,q2O,qi,(.split [q2O,qh,qS,qS,e,q1d]),qi,qi,(layer 15 [(64,q7),(4400,qE),(4,q1d),(1,q2O)]),qi,q2Q,(u 3 1 qU),e,q1d,(.split [e,q2O,q2O,qi,e,e]),q1d,qE,qE,qH,(u 4 4 qE),qE,qi]
def t91 : Plan := .split [q1d,q2T,e,qC,(.split [e,qE,qU,e,e]),e,q2P,e,qY,q1d,qS,qY,(.split [e,e,qE,qE,qE,qS]),q1x]
def t90 : Plan := .split [qN,(.split [q1f,qY,qY,qY,e,q1d,qY,qY,qY]),(.split [qu,e,q0,qJ,e,e,e,e]),t91,e,(.split [q1F,q1F,qR,qT,e,q7,q7,qS,e,qR,qR,e,e,e,e,e,q1S]),qT,qS,qY,(.split [e,qY,qE,qE,qE,qS])]
def t93 : Plan := .split [q1F,q1S,q1S,q1S,qu,e,e,e,q1d,q1d,q1f,qT,e,e]
def t92 : Plan := .split [q3,qi,qi,qu,q1d,(.split [q13,q1g,q1S,e,q1f,qY,e,e,q1G,q1G,qY,e,e]),q19,qi,q1d,q1f,q1d,q1F,q1d,t93,q19,(.split [q1F,q1S,q1d,qE,qT,qT]),(.split [q1d,e,e,e,e,q1d,e,qE,qE,qY,e,e]),(.split [q1d,qE,q1d,q1d,qE,qR,qT,qT,qY]),q2U,q1d,qC,e]
def t94 : Plan := .split [q3,q3,qi,e,(.split [qi,e,qS,q7,qY,e,qY,e]),qi,q2O,qE,q1p,(.split [qi,e,q1d,e,q7,q7,qS,e,e,qE,qY,e,e]),e,q19,(.split [q1d,q1S,qT]),(.split [q1F,qi,e,qY,e,e]),q1d,q3,(u 3 6 qE),qY,e]
def t97 : Plan := .split [qH,qH,(.split [q1F,qE,q1d,q1d]),(.split [e,q2O,qY,qi,e,e,qY]),(.split [e,qh,e,qS,qS,qY,q27,qY]),qi,(.split [q2O,q1S,q2O,qY,q2O,qT,e,qS,e,qk]),(.split [qY,qS,e,q27,e,qY]),q2O,qY,q1p,(.split [q27,e,q13,e,qY]),(.split [q13,q27,e]),q27,e,q27,(u 1 1 q7),(u 5 2 qY),(layer 9 [(162,qY),(1,q1F)]),qY,qH,(u 3 2 qw),qY,(.split [qT,qE,qi,qE,q1p,q1E,e,qY,qY])]
def t98 : Plan := .split [qh,q1F,qh,qu,qh,qh,q1d,q1o,q1d,q1f,q1d,(layer 16 [(27424,q1d),(9,q1F),(2,qT),(32768,qD)]),q1d,qh,q1d]
def t104 : Plan := .split [q1d,qE,qE,qT,qE,qE,qi,q7,qE,qS,qS,qE,qE,e,qT,e,e,q27,qE,qE,qE,qS,qE]
def t102 : Plan := .split [q1C,qh,q1p,(.split [qu,e,e,qV,qJ,qY,e,e,e,qY]),qh,qh,t104,qE,q2O,(.split [q1d,q1p,e,q7,e,e,qE,q1S,q13]),qh]
def t107 : Plan := .split [qJ,qe,qi,qU,qE,q1d,q0,qi,qE,q7,qE,qS,e,q1d,q2G,qi,qE,qE,qE,qE,q0]
def t108 : Plan := .split [e,qE,qw,e,qE,qS,qS,e,e,q1d,q1d,qE,qE,q1d,q1d,qE,e]
def t106 : Plan := .split [q0,qi,t107,qi,(.split [qi,qE,q1d,qE,qE,q2Q,qE,qE]),qi,qi,q2P,qi,(.split [q0,qE,qE]),qi,qi,t108,qi,(.split [q5,qE,e]),(.split [qU,qE,qE,e,e,e,qR]),(u 3 1 q1f),d1,q1d,q1f,(.split [qU,e,qE,e,e]),qi,qE,qE,qS,q1d,(.split [e,e,q1f,qi,e]),q1d,qE,qE,qi]
def t110 : Plan := .split [qS,qE,qh,qY,q1f,qS,qE,q2,qE,q7,qE,qS,qY,q5,qY,qh,qE,qE,qY,e,e,qE,qY,qh,qE,qE,qK,qE,q24,qY,q1f,qE,q1x]
def t111 : Plan := .split [qE,e,q2,qE,qE,qJ,qE,qE,q1d,qE,qE,q2T,qE,qE,qE,e,q1d,qE,qE,qS,e,qE,qE]
def t112 : Plan := .split [qR,e,q7,q7,qE,qS,qS,qR,q1F,q1F,qR,qh,q1S,qE,qE,e,qS,q1F,q1S,e,q1S,q1S]
def t109 : Plan := .split [t110,(layer 19 [(373564,qE),(150721,qY),(2,q1f)]),qP,e,t111,t112,(.split [qi,q1o,e,e,e,e,q1d,qY]),qY,(.split [e,e,e,qS,qY,q1d]),qS,qY,(.split [q1d,e,e,qU,qY,e,qT,qY,e]),qY,(layer 11 [(530,qY),(1024,qS)]),qY,qT,e,(.split [qE,qd,qY,qY,e])]
def t113 : Plan := .split [q1,e,(.split [qJ,e,qS,qU,qS,q7,qS,qY,e,qE,qY,e]),e,e,qu,e,(.split [e,qS,q1d,q1d,q1f,q1F,q1d,q1G,qY,e]),e,e,qi,q2O,qE,q1p,(.split [e,qF,qF,qS,e,e,e,q1d,e,qE,qY,q1d,e]),e,qQ,e,qY,d1,qS,qS,q1d,(.split [q1d,q1d,q1S,e]),q2V,q1d,qE,qY,e]
def t115 : Plan := .split [qJ,q7,q1S,qS,q1F,qV,qU,qY,qS,qQ,qR,e,e,qY,q1F,q6,q1S,qY,q1S,qY,e,qV]
def t114 : Plan := .split [qV,q1p,t115,(.split [qY,qR,qY,e]),(.split [q1S,q1F,qE,qE,e,q27,qY]),q1F,dJ,qh,e,qh,qi,q2O,qY,q1p,e,(.split [e,qS,e,e,e,q1e]),e,(.split [q7,q5,qY,qR,qz,qY]),e,qY,qS,q1F,(.split [e,e,q1F,e,qY,q1S,q1F]),e,q1S,qY,q1S,qS,qP,(.split [q1F,q1F,qY,e,e,e]),qY,(.split [q1F,e,e,e,qY,e]),(.split [qE,e,q2S,qR,qR,e,q2O,e,qR,qY,qE]),(.split [q1S,q6,e,qE,qE,q1S,q1S])]
def t117 : Plan := .split [qS,qE,qh,qw,qh,qw,q7,qE,q3,qw,q1d,q8,qE,qU,qE,qS,qE,qF,qE,e,e,qw,qw,qw,qE,qE,e,qE,qw,q1d,qE,qE,e,qE,qE,q2Q,qE,q1d,qE,qE,qw,qE,e,e,q1g,qE,q1B,qE,e]
def t118 : Plan := .split [qS,qW,e,qW,q7,q3,q1G,q8,e,qS,qF,e,q1d,q1G,qE,qE,e,qE,e,e,e,q1G,e,e,e,q8,e,e,e,e]
def t119 : Plan := .split [qh,qE,qh,qE,qh,q1d,qE,qE,qE,qE,qE,qh,qE,qh,qh,qE,q1g,q1g,qE,qE,q1g,qE,qE,qE,qE,qE,q18,qE,qE]
def t122 : Plan := .split [qE,e,qE,qi,qU,qE,qE,qS,qS,qE,q1d,qE,qE,q2Q,qE,qE,qE,e,e,q2Q,qE,qE,qS,e,qE,qE,qE]
def t123 : Plan := .split [qE,q1p,qE,e,qF,qE,qE,q8,qE,qE,q1d,qE,qE,e,qE,qE,qE,qE,qE,q13,q1S,qE,qE,qE]
def t124 : Plan := .split [qu,qT,qu,q1d,qE,q1G,qu,e,qu,q1G,q7,q1F,e,e,e,q1F]
def t125 : Plan := .split [q1e,q1S,qR,qR,q8,q8,qE,e,e,qR,q1R,q1G,qR,q1g,e,qE,qE,qY,qE,qR,q1e,q5,q10,e,e,qu,qu,e,q1G,q7,e,e,e,e,qG,e,e,e,e,e,e,e,e,e]
def t126 : Plan := .split [q1S,qR,q8,e,q1G,e,e,q8,e,q1G,e,qu]
def t116 : Plan := .split [t117,t118,t119,e,qH,q8,(.split [e,qi,qE,qE,qT]),e,(.split [qu,q1F,q1F,qu,e,e,e,q1d,e,qY,q1d,e,e,e,e,qY,qT,qH]),(.split [qu,e,qu,e,q1F,qu,e,q1G,qP,e,e,e,e,qS,e,e,e,e,q8]),(.split [e,qS,qY,qi,e,qY]),e,qh,(u 6 56 q1G),qh,e,t122,(.split [e,qS,qP,e,e,qS,e,qE,e]),q2O,e,t123,(.split [qF,q8,e,q1G,q8,e,e]),t124,(.split [e,qE,e,q7,qE]),e,t125,t126]
def t129 : Plan := .split [qi,q2T,q1d,qE,q1f,q2T,qU,q1d,qu,q2T,qh,q1F,q2T,q1d,e,e,e,q1o]
def t130 : Plan := .split [qi,e,qE,qh,e,qJ,q4,qR,qP,e,qR,qh,q1G,q1S,e,q1G,qS,e,q1d,e]
def t131 : Plan := .split [qE,q1n,q1n,qS,q1W,qR,e,e,qR,q1d,q1d,qR,e,q1d,q1d,e]
def t127 : Plan := .split [t44,qU,(.split [q2T,qh,qh,qh,qi,e,e,q1d,qE,e,q1d,e,e,qE,q18]),qC,qC,e,qi,q1d,qi,t129,(.split [q1d,q1d,e,q1S,e,e]),(.split [qi,qE,q2O,qU,qR,q1S,e,e]),qi,t130,(.split [qE,qJ,e,e,e,q1d]),q1p,t131,(.split [q2O,qS,e,e]),qK,(.split [q1d,qE,q2T,e]),qi,q1d,qi,qE,qE,(.split [e,qR,qR,q1d]),(.split [q1f,q1d,q1d,q1d,e,qi,e,e,qT,q1d,q1d,e,qY,e,q1d,qc]),(.split [q2O,qU,qY,e,e,qY,qY,qY]),qH,e,(.split [q1d,qh,q1d,qE,q1d,q1S,e,e]),q2V,e,q1d,(layer 8 [(153,qE),(32,qS)]),(.split [qE,q1i,qU,e,q1d,qR,e,e,q1d,qE,e,q1d,e,e,e,e,q18])]
def t136 : Plan := .split [q1d,qE,q1F,q1S,q1d,qE,q7,q1F,qE,qu,q2Q,qh,qE,q1d,qE,qT,qT,e,q1F,qE]
def t137 : Plan := .split [qE,q1S,e,qw,e,qE,qS,qS,qR,qP,e,qR,qh,q1G,qE,qE,q1G,qS,q1F,q1d,q1d,e]
def t138 : Plan := .split [qE,qE,qE,qY,qH,qE,qE,q7,qE,qi,qE,qE,q1F,qE,qR,qE,qE,q1S,qH,qE,q23,e,qE,qE,qE,q18]
def t132 : Plan := .split [q1,q7,q1p,qE,qH,qH,(layer 15 [(31091,qE),(1156,qR),(8,q1F),(512,qS)]),qE,q1F,q1F,qi,qE,t136,(u 8 164 qE),(.split [qE,q1S,qE,q7,q7,qE,qR,qE,qE,qE,e,qS,qE]),qE,qi,qE,t137,(.split [qE,qS,e,e,e]),q1p,qE,e,qH,(.split [q1F,qE]),q1F,q1S,q1d,qE,(.split [qE,qS,e,e,e]),qE,(layer 14 [(11344,qE),(129,q1F),(8,qh)]),qE,q1d,qE,t138,qE]
def t140 : Plan := .split [q7,qE,qS,qY,q1d,qS,qE,qS,qE,qh,qY,q1n,qE,qY,q1d,qE,qY,e,qE,qY,qh,qE,q1d,qE,qE,qK,qE,q1f,qE,q24,qY,q1x]
def t141 : Plan := .split [qE,qY,q1d,qE,qE,qE,qY,qE,qY,qY,qY,qE,qY,qE,qE,qE,qY,qE]
def t142 : Plan := .split [q1F,qR,qi,e,qS,q1f,qR,qu,qR,q19,qR,q1d,qR,qS,qR,e,q1f,qR,qK,qR]
def t143 : Plan := .split [qR,qi,qS,qE,e,qR,qR,qu,qR,qh,qR,qE,qE,e,qR,qR,qR,qS,qR,qT,qR,qR]
def t144 : Plan := .split [qE,(u 5 24 qE),q1n,qE,qE,q13,qE,qE,q1d,qE,qE,q2T,qE,qE,qE,e,qS,q1S,qE,qE,qE]
def t139 : Plan := .split [t140,t141,t142,(.split [qR,qi,qS,e,qR,qR,qR,qE,e,e,qS,qR]),t143,t144,qT,(.split [qi,e,q7])]
def t147 : Plan := .split [q1S,e,qw,qs,q8,q8,qR,e,e,qR,qh,q1G,qE,qY,q1G,q13,q1F,q1d,e,e]
def t145 : Plan := .split [q1,q7,q1p,q3,q3,e,q1F,q1F,q1p,(.split [q1F,e,q1d,q7,q1F,qu,e,qh,q1d,e,q1f,e,e,e,q1F]),q1p,(.split [q1S,q7,qR,qE,q13]),q1p,t147,q1p,q1p,q2O,qE,q3,e,q1F,q1S,q1d,(.split [qE,q8,e,e]),d1,(.split [q1F,qh,q1F,qE]),(.split [q1F,q1d,q1F,e]),q1p]
def t150 : Plan := .split [qS,qu,qP,q24,q2W,q24,qY,q2W,q1e,e,q2W,q1G,e,e,e,qY,e,qu,q1R,q1K]
def t151 : Plan := .split [q1J,qR,qR,q13,q2W,qR,e,qR,q18,qR,q18,qR,qR,q18,q18,qS,qS,qR,q18,qR,q18,qR,qE]
def t152 : Plan := .split [q7,q7,q18,qS,qS,q1e,q1e,e,q1e,q18,q18,qY,q18,q1e,qS,q1e,q1e,qS,qP,e,q1e,q1e,q1S]
def t153 : Plan := .split [e,q2X,qu,q18,q7,q1e,q18,e,q18,q24,q18,e,q18,q2X,q18]
def t154 : Plan := .split [q18,qR,q1O,q18,q18,q2F,q18,qR,qP,q18,qR,(.split [q1e,e,e,q24,e,e,qR,e,e,e,q18,e,e]),q18,q18,q18,(.split [e,e,qR,q18,q18]),qR,q2F,qR,e,q18,qR,q24,(layer 11 [(1,q24),(16,qY)]),qY,q18,qS,q1e,q18,q18]
def t155 : Plan := .split [q18,qR,q7,q7,q18,qS,qS,qR,q1e,q18,qR,e,q18,q18,q18,q1e,qS,q1e,q18,q18,q18,q18]
def t156 : Plan := .split [q18,qR,q7,q7,q18,q13,q18,qR,q1e,q18,qR,e,q18,q18,q18,qY,q13,q1e,q18,q18,q18,q18]
def t157 : Plan := .split [qJ,qh,qY,e,qS,qS,q1d,q1f,qE,q1d,q1F,q1d,qE,qE,qE,qY,qE,q24]
def t148 : Plan := .split [q1J,(.split [qu,qY,qR,q18,e,e,qY,qR,q18,qY,q18,qY,qR]),qM,(.split [q2W,qY,e,qR,q1e,e]),t150,(.split [qS,q24,qY,e,e,qY,e]),qu,(.split [q1J,qY,qR,q1e,q18]),(layer 19 [(181380,qY),(66304,q18),(1,q1O),(8200,qS),(16,qP)]),q24,t151,t152,e,q2F,q24,(layer 13 [(6739,qS),(128,q13),(8,q7)]),(.split [q1e,qY,qR,q2X,q2X]),qP,(.split [qS,e,q24,e]),q24,q24,(.split [q2W,qu,e,q1e,qP,q24,qY,q1e,e,e,qY,q2W,e]),(.split [q7,qY,e,qY,e]),(.cut 4042322160),(.split [qS,q24,qY,e,e,e,qY]),t153,(.split [e,q7,q7,q18,q18,qY,q18,q18]),t154,t155,q24,t156,t157,(.split [q1K,e,qY,e,e])]
def t161 : Plan := .split [qE,qY,qU,qE,qE,qS,q1d,qE,qh,qE,qE,qE,qY,qE,qY,qE,qS,qE,qY,qE,qE,qY]
def t162 : Plan := .split [qE,qR,q6,qE,qE,q13,q1d,qE,qh,qE,qE,qE,qE,qR,qE,qE,qR,qE,qS,qS,qE,qE,qR,qE,qE,qR]
def t163 : Plan := .split [q1S,e,q7,q7,qE,qS,qS,q1F,q1F,qh,q1S,qE,qE,qY,qE,q1S,qS,q1F,q1S,q6,q1G,qS,qP,q2R,q1S,q1S,q1e]
def t165 : Plan := .split [q1S,q1e,e,e,q18,qS,qS,e,e,q2X,q1G,q18,q18,qY,q18,e,e]
def t166 : Plan := .split [e,e,q1G,q1d,qE,qu,e,q2X,q18,q1G,q7,e,e,qY,e,e]
def t158 : Plan := .split [qh,(.split [q1K,qY,qR,q7,qE,qE,q6,qY,e,qY,qR]),qh,qM,(.split [q1R,qE,e,qE,q1S,q19,e,e]),q19,(.split [e,e,e,q1G,qY,q1G]),(.split [qS,q2O,qY,e,q1R,qY,e,e]),qu,(.split [q6,qE,qE,q1S,qE]),t161,qY,q2O,t162,qR,t163,(.split [e,q7,e,q10,q1G]),(.split [qh,e,qE,e,qE,e]),q15,dF,(.split [qu,e,qY,qR,q1e,e,qY,e]),qu,(.split [q1K,qY,e,e,e]),(.split [e,e,qS,qu,e,q24,qY,e,e,q2X,q18,qY,qu]),(.split [q1R,q1G,q1G]),(.split [qS,qY,q18,qY,q18]),e,q24,qY,(.split [e,e,qY,e,q18]),e,t165,(.split [q1S,e,q1G]),qS,qS,qP,e,qY,(.split [q1d,qu,qu,e,qY,e,e]),(.split [q1F,qu,q1e,e,e,qY,e,e]),t166,(.split [e,q18,q7]),(.split [qE,qR,qR,e,q1L,qR,qR,e,qR,qS,qR,qY,qE,q18]),(.split [qE,qR,qR,e,q7,qS,qR,e,qE,q18]),qY,(.split [qE,qR,qR,e,q7,qR,qR,e,qE,q18])]
def t168 : Plan := .split [qK,qk,qU,qY,qk,qS,qY,q2A,qk,q1a,qk,qS,qY,qY,qk,qY,e,qk,qY,e,qY,qY,qk,e,qk,qY,qJ]
def t173 : Plan := .split [q1d,qE,qS,qk,qE,qk,qE,qk,qY,q1d,qE,qk,qE,qY,qk,qE]
def t175 : Plan := .split [q1d,qE,q1d,q1B,qE,qk,qk,q1d,qE,q1d,qE,q1d,qE]
def t177 : Plan := .split [qE,q1B,e,qE,qS,qS,qY,qk,qk,qY,q1d,e,qE,qE,e,e]
def t178 : Plan := .split [qY,qk,qY,qS,qY,qk,qY,qk,qY,qk,qk,qY,q24,qY,q18,qS,qY,qk,qY,qk,qY,e,qk,q18,qk,qY,q24]
def t167 : Plan := .split [q1w,qk,q1o,q1B,(.split [qS,qE,qU,qE,qk,qE,q1d,qE,e,qY,qE,qE,qS,qE,qY,qE,e]),(.split [q1B,e,qE,qS,qE,qk,e,qE,q1d,qE,qY,qE,qE,qE,qE]),t168,qk,qH,qk,(.cut 5787213827046133840),qk,t173,qk,(.split [q1d,e,qU,qk,e,qk,qE,qk,qY,qk,qE,qT,e,qE,qY,qk,qk,qE,qk,e]),qk,(.cut 4042322160),qk,t175,q1B,qk,qk,t177,(layer 21 [(1848141,qE),(144,qk),(2,q1a),(1024,q1B),(65536,q1y)]),(.split [qS,qR,qh,qE,q1d,qE,q1F,qR,q1d,qE,e,qE]),t178,qk]
def t182 : Plan := .split [qE,qh,qE,qE,qS,qE,qi,qE,qE,q1d,qE,qR,qE,qE,qE,qE]
def t183 : Plan := .split [qE,qU,qE,qk,qE,qE,qk,qE,q1B,qE,qE,qE,e,qE,e,q1d,qE,qE,qS,qE,e,qE,qE]
def t184 : Plan := .split [qE,qU,qE,qS,qS,qE,qk,qE,q1B,qE,qE,qE,e,qE,qE,qS,q1y,qE,qE,qE,qE]
def t185 : Plan := .split [qU,qR,qU,qY,qY,qS,qE,e,qS,qY,qE,e,qY,e,qY,e,e,qS]
def t180 : Plan := .split [qe,qi,q1o,(.split [qE,qS,qS,qE,qR,qE,qE,qY,qE,qE,qE,qS,qE]),(.split [e,qS,qE,qU,qE,qi,qE,q1d,qE,e,qY,qE,qE,qS,qE,qY,qE,e]),t182,q1o,qk,qk,t183,t184,t185,qY,qS,qY,(.split [q1d,qk,qY,e,qT,e,e,e,e,e]),qY,(.split [q1d,qE,qk,qE,e,qE,qE,qY,qE,qE,qE]),qE,q1d,qE,(.split [q1d,qY,qk,qY,e,qY,qY,qY,qE,e,e,e,e,qY,qS]),qY,q1d,qE,qE,qY,(.split [qE,qE,qE,qS,qY,qE]),qE,q24,qY]
def t188 : Plan := .split [qy,qy,qe,qy,qU,qy,qy,q7,qy,q8,qy,qR,qy,e,qy,qy,qy,e,q17,qy]
def t189 : Plan := .split [e,e,qE,q8,q8,qR,qy,qy,qR,q1d,q1G,qE,qE,q17,q1U,e]
def t190 : Plan := .split [qy,qR,qy,qR,qy,qR,qy,qR,q18,qR,qy,qR,qy,qR,qy,qR,qy,qR,e,q18,qy,qR,e,q18,q18,q17,qy,qR]
def t192 : Plan := .split [qU,qE,q1d,qE,qE,qE,e,q17,e,q17,e,q17,e,qE,q1y,q1y,q1d,qE,q1y,e,qy,e,q17]
def t187 : Plan := .split [t188,qy,q1x,qy,q3,qy,(.cut 5787213827046133840),qy,(.split [qy,qy,q1d,e,q1x,qy,e,q1d,qy,qR,q17,qy]),qy,qi,qy,q1x,q1x,q1U,qy,(.split [q7,q1S,qy,e,q1d,q1d,e,q1d,q1d]),(.split [q7,qR,qE]),qy,q1x,qy,t189,q1U,q1x,t190,qy,t192,q1x]
def s1 := mv rb 1587
def s2 := mv s1 2080
def s4 := mv s1 3104
def s5 := mv s1 2336
def s17 := mv s1 3360
def s22 := mv s1 2096
def s34 := mv s1 3120
def s41 := mv s1 3376
def s42 := mv s1 2112
def s50 := mv s1 3136
def s53 := mv s1 2128
def s66 := mv s1 3152
def s74 := mv s1 3408
def s76 := mv s1 2081
def s80 := mv s1 3105
def s83 := mv s1 2337
def s84 := mv s1 3361
def s87 := mv s1 3121
def s90 := mv s1 3377
def s92 := mv s1 2113
def s94 := mv s1 3137
def s97 := mv s1 3153
def s98 := mv s1 2385
def s102 := mv s1 3409
def s106 := mv s1 3122
def s109 := mv s1 3378
def s113 := mv s1 3138
def s114 := mv s1 3154
def s116 := mv s1 3410
def s127 := mv s1 3139
def s132 := mv s1 3155
def s139 := mv s1 3411
def s145 := mv s1 3156
def s148 := mv s1 546
def s158 := mv s1 1570
def s167 := mv s1 563
def s180 := mv s1 1587
def s187 := mv s1 580
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h4 : Safe ct 10 s4 := viaPlan t4
set_option maxHeartbeats 1200000 in
theorem h5 : Safe ct 10 s5 := viaPlan t5
set_option maxHeartbeats 1200000 in
theorem h17 : Safe ct 10 s17 := viaPlan t17
set_option maxHeartbeats 1200000 in
theorem h22 : Safe ct 10 s22 := viaPlan t22
set_option maxHeartbeats 1200000 in
theorem h34 : Safe ct 10 s34 := viaPlan t34
set_option maxHeartbeats 1200000 in
theorem h41 : Safe ct 10 s41 := viaPlan t41
set_option maxHeartbeats 1200000 in
theorem h42 : Safe ct 10 s42 := viaPlan t42
set_option maxHeartbeats 1200000 in
theorem h50 : Safe ct 10 s50 := viaPlan t50
set_option maxHeartbeats 1200000 in
theorem h53 : Safe ct 10 s53 := viaPlan t53
set_option maxHeartbeats 1200000 in
theorem h66 : Safe ct 10 s66 := viaPlan t66
set_option maxHeartbeats 1200000 in
theorem h74 : Safe ct 10 s74 := viaPlan t74
set_option maxHeartbeats 1200000 in
theorem h76 : Safe ct 10 s76 := viaPlan t76
set_option maxHeartbeats 1200000 in
theorem h80 : Safe ct 10 s80 := viaPlan t80
set_option maxHeartbeats 1200000 in
theorem h83 : Safe ct 10 s83 := viaPlan t83
set_option maxHeartbeats 1200000 in
theorem h84 : Safe ct 10 s84 := viaPlan t84
set_option maxHeartbeats 1200000 in
theorem h87 : Safe ct 10 s87 := viaPlan t87
set_option maxHeartbeats 1200000 in
theorem h90 : Safe ct 10 s90 := viaPlan t90
set_option maxHeartbeats 1200000 in
theorem h92 : Safe ct 10 s92 := viaPlan t92
set_option maxHeartbeats 1200000 in
theorem h94 : Safe ct 10 s94 := viaPlan t94
set_option maxHeartbeats 1200000 in
theorem h97 : Safe ct 10 s97 := viaPlan t97
set_option maxHeartbeats 1200000 in
theorem h98 : Safe ct 10 s98 := viaPlan t98
set_option maxHeartbeats 1200000 in
theorem h102 : Safe ct 10 s102 := viaPlan t102
set_option maxHeartbeats 1200000 in
theorem h106 : Safe ct 10 s106 := viaPlan t106
set_option maxHeartbeats 1200000 in
theorem h109 : Safe ct 10 s109 := viaPlan t109
set_option maxHeartbeats 1200000 in
theorem h113 : Safe ct 10 s113 := viaPlan t113
set_option maxHeartbeats 1200000 in
theorem h114 : Safe ct 10 s114 := viaPlan t114
set_option maxHeartbeats 1200000 in
theorem h116 : Safe ct 10 s116 := viaPlan t116
set_option maxHeartbeats 1200000 in
theorem h127 : Safe ct 10 s127 := viaPlan t127
set_option maxHeartbeats 1200000 in
theorem h132 : Safe ct 10 s132 := viaPlan t132
set_option maxHeartbeats 1200000 in
theorem h139 : Safe ct 10 s139 := viaPlan t139
set_option maxHeartbeats 1200000 in
theorem h145 : Safe ct 10 s145 := viaPlan t145
set_option maxHeartbeats 1200000 in
theorem h148 : Safe ct 10 s148 := viaPlan t148
set_option maxHeartbeats 1200000 in
theorem h158 : Safe ct 10 s158 := viaPlan t158
set_option maxHeartbeats 1200000 in
theorem h167 : Safe ct 10 s167 := viaPlan t167
set_option maxHeartbeats 1200000 in
theorem h180 : Safe ct 10 s180 := viaPlan t180
set_option maxHeartbeats 1200000 in
theorem h187 : Safe ct 10 s187 := viaPlan t187
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (one h4 (one h5 (one h17 (one h22 (one h34 (group [qK] (one h41 (one h42 (one h50 (one h53 (one h66 (group [qI] (one h74 (one h76 (one h80 (one h83 (one h84 (group [q2Y] (one h87 (group [q1f] (one h90 (one h92 (one h94 (group [q2V] (one h97 (one h98 (one h102 (one h106 (one h109 (one h113 (one h114 (one h116 (one h127 (one h132 (one h139 (one h145 (one h148 (one h158 (one h167 (one h180 (one h187 done))))))))))))))))))))))))))))))))))))))))))
end A.Pivot.R22
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part22 : FrontPlan.Safe ct 11 (rk.getD 22 blank) := R22.h1
end A.Pivot
namespace A.Pivot.R23
open FrontPlan
def t3 : Plan := .split [q1X,qR,q7,q1s,q2Z,q1E,q1E,qR,qU,qR,qH,q1s,qQ,qR,q1s,qR,q1s,q1E,qR,q3,q1Y]
def t4 : Plan := .split [qU,qU,qH,qH,q1X,q1X,e,q1X,q1T,qR,e,e,qH,e,e,e,qU,e,q1s,e,e,q1k,e,e,e,q1U,q1F]
def t8 : Plan := .split [q5,qR,e,qR,qR,q1T,q7,e,qR,qR,q5,qR,qR,q1E,qR,qR,q1F,qu,qR,qR,qR,e,qR,q2c,e,qR,q1S,qR,qR,qR,qR,q16,qR]
def t2 : Plan := .split [q1r,qH,(.split [q1X,e,qR,e,e,e]),q2Z,q2Z,q2Z,qH,t3,(u 6 29 qR),q2Z,q2Z,q2Z,t4,e,q2Z,q2Z,q2Z,(.split [q1X,e,qR,e,e,e]),(.split [q2Z,q7,q1E,e,qR,e,qR,e,qS,q5]),(u 6 29 qR),q2Z,q5,(u 6 5 q5),q2Z,dK,qV,(.split [q1X,e,e,e,q1T,q7]),(.split [e,q2b,e,q2a,q7,e,qR,qR,qS,q7]),q1b,(.split [qU,e,e,e,q16,qU,q1s,e,e]),qv,qu,t8]
def t14 : Plan := .split [qH,q1X,q7,q1H,qU,qU,q1X,q1H,q5,e,q1E,q1H,q1H,q1H,q1r,qU,qU,q1X,e,q1H,ql,e]
def t17 : Plan := .split [qH,q1E,q7,q1s,qU,qU,q5,q1E,q1E,q1s,e,q1s,q1s,q1s,q1E,q1s,ql,q1Y]
def t19 : Plan := .split [qU,qU,e,e,e,qH,q7,qU,qH,e,q1s,qU,e,e,q1s,e,e,q1E,e,e,e,q2d,e,e,e,qx]
def t22 : Plan := .split [qU,q1H,qU,q5,e,e,q7,qU,q1s,e,q1s,e,q1H,e,q7,q1O,e,e,e,e,q7,e,q2e,e,q1L]
def t24 : Plan := .split [qU,q1s,qU,(layer 19 [(24,q7),(2048,qR)]),qR,q1s,q1s,q7,qU,q1s,qU,q1s,e,q1s,q1E,q1s,q1s,q1F,q1s,q2g,q1s,e,q1s,q1s,e,q1S,q1s,q1s,qE,q1s,e,q1s]
def t12 : Plan := .split [q1r,qU,t14,q1r,q1r,qU,qH,qU,t17,q1r,(.split [q2d,e,e,qH,qU]),e,(.split [qU,q1s,q1s,e,qU,q1X,q1s,q1s,qU,e,q7,q1F]),qH,q1r,qU,(layer 13 [(7502,qU),(1,qe),(512,q1s)]),qU,qU,(.split [e,e,qH,qU,qH,qH]),(layer 13 [(1904,q1s),(2,q1X),(2049,qU)]),t19,(layer 14 [(257,qU),(7680,q1s),(8,q1E),(64,q1r)]),(layer 15 [(6560,q1s),(8211,qU),(64,qH)]),q1r,qU,ql,(.split [qH,e,qX,q1s,qU]),(.split [q7,q7,qU,e,e,e,e,e,q1s,qU,e,q1s,qU,qU,qU,qU,q1O,q2e]),q2f,t22,(.cut 3472328296227680304),q1o,t24]
def t25 : Plan := .split [q2Z,(.split [qF,q2h,e,q1U,e]),(.split [q5,q2Z,q2h,q1s]),q2Z,e,(.split [q2Z,e,qF,e,q1S]),ql]
def t28 : Plan := .split [q2k,q7,q7,q7,q1O,q2f,e,e,q7,q7,q2f,q1O,q2f,q7,q7,q7,q7]
def t29 : Plan := .split [q1X,q1H,q7,q7,q7,qU,e,q2H,q1s,q7,q7,q1O,q2k,e,e,q7,q7,e,q7,q7]
def t31 : Plan := .split [q1E,q1s,q1s,q7,qR,q1s,e,q1s,q1s,e,qU,q1s,q1E,q1s,e,q1s,q1s,q1s,q1S,q1s,q1s,q1s,qE,q1e,q1s]
def t26 : Plan := .split [q2Z,q2Z,q2Z,q1r,q2i,qH,qH,q2j,q2Z,q2j,(.split [e,qH,qH,e,e,qU,e,qU,e,q1s,qe,qU,q1s,e,qU,q2i,q1h]),q1h,(layer 8 [(5,q1X),(8,q2i)]),(.split [q5,e,q7,e,e,qU,e,e,e,e,q1E,q2c,e,e,e,e]),(.split [q1X,e,e,q7,e,q1X,qU,q1s,q1s,q1s,e]),qe,(u 7 9 q2i),q1h,qD,t28,t29,(.split [qU,qU,qU,q1y,q1y,e,q1s,q7,q1y,e,q2f,e]),(.split [q7,qU,qU,e,qU,qU,e,q1s,qU,e,q1O]),q2U,t31]
def t34 : Plan := .split [q1X,qR,q7,q1H,q2Z,qR,q1E,qR,qU,qR,qH,qH,q1X,qR,q1H,qR,qH,e,qH,qR,qH,qR,qH,e,qR,qS,qH]
def t38 : Plan := .split [q5,qR,q2Z,qR,qR,qR,q2Z,qR,q7,qR,qH,qR,q2j,qR,qR,qR,qR,e,qR,qR,qQ,qR,qR,q2c,qR,qR,qS]
def t41 : Plan := .split [q1F,q7,qR,q1E,q1E,q7,qR,qR,qR,q1E,qR,qR,e,qR,q2g,q2c,q1S,q1S,qR,q2c,qR,e,qH,qR,q1F,qR,qT,q1S,e,qR,e,q2c,q1U]
def t42 : Plan := .split [q7,qR,q7,qH,qR,qH,q7,qR,qR,q1E,qR,qR,q1E,qR,q1E,qR,qR,qR,q1E,qR,qR,q2c,qR,qR,qR,q2c,qR]
def t43 : Plan := .split [q1K,qR,q5,qR,e,q7,qR,qR,e,qR,qR,q2b,e,q7,q2a,q7,q7,qR,e,qR,e,qH,qR,e,qR,qS,q7]
def t44 : Plan := .split [qH,qR,qR,q5,qR,q1T,q7,qR,qR,e,qR,qR,e,qR,qR,q7,qR,qR,qR,e,qR,q2e,q7,qR,qR,qS]
def t32 : Plan := .split [qH,qH,t34,qH,qH,qH,qH,qH,qH,qH,q2Z,q2Z,q2Z,q2Z,qH,t38,(layer 8 [(117,qR),(8,qH)]),qH,qH,q2j,qH,qH,q2j,qH,qH,qH,qH,qH,t41,t42,t43,t44,qH,qH,q2j]
def t47 : Plan := .split [qU,qU,qU,qU,q1E,qU,qU,qU,q2l,qU,qU,qU,q1E,q1s,qU,qU,qU,qU]
def t46 : Plan := .split [q2Z,q2Z,q2Z,q2Z,q2Z,t47,(u 6 55 q1s),qH,q2Z,q1E,q1E,(.split [qH,q2l,q2l,qH,e,q1s,q1s,q1s,q1s,e,q1F,q1s,q7,q7,q1a,q1s]),q1p]
def t50 : Plan := .split [q5,q1X,q1X,q1X,q1X,q1X,q5,qH,q1E,e,q1X,q1X,q1X,qH,e,q1X,e,e,q1X,qH,qH,qH,qH,q2b,q2e,q1X,q2g,q2g]
def t51 : Plan := .split [q5,q1s,q2l,q1H,q1X,q1s,q7,q1H,q5,q1s,q1E,q1s,q2h,q1s,q1s,e,q1s,qK,qH]
def t52 : Plan := .split [q5,qR,q5,qR,q5,qR,q7,q5,q5,qR,q5,qR,e,qQ,qR,q5,qR,qK,q5]
def t49 : Plan := .split [t50,t51,t52,q2l,e,(.split [q5,e,e,q1H,qH,e,q2c,e]),qK,qH]
def t53 : Plan := .split [q2Z,q2Z,qF,q1h,qH,q2m,qQ,(.split [q1E,e,q1X,qR,e,q1s,qU,qR,qH,q1s,e,q1s,q1E,qR,e,e]),qQ,qF,q2m,qQ,qF,qF,q5,q2m,qQ,q1,qF]
def t55 : Plan := .split [qU,qU,(layer 11 [(129,q7),(32,qU)]),e,e,e,e,e,qR,q1E,e,q2d,e,qR,(u 9 4 qU),q2c,e,q1s,e,qS]
def t54 : Plan := .split [qH,q2Z,dL,qe,qH,e,qQ,q2Z,(.split [e,e,qS,q5]),(.split [e,e,e,qQ,e,qu,qR,qS,e]),(.split [e,e,e,e,q1s,e,q1s,q1E,qR,qM,qQ]),(u 6 29 qR),dL,(.split [qR,e,e,q2c,e,q2c,e]),(.split [q5,e,e,q2d,q1E,q2d,q1s,q1E,q1E,q1E,e]),q5,e,qQ,qQ,(.split [q5,q5,e,qR,q2d,q2d,e,q2c,q2c,qS]),t55,(.split [qQ,qH,qU,qQ,qQ,e,e,qR,q1R,qR,e,qS,e]),qM,(.split [q7,qH,qH,q5,e,e,e,qR,e,q2d,q2c,q2d])]
def t57 : Plan := .split [q5,qR,qH,qR,qH,qR,q1E,qR,qU,qR,qH,e,q1X,qR,q1X,q1X,q1E,q1E,e,e,qR,qR,qR,q2l,qR,qR,q1E,qR,q1X,q1Y,qR,qS,q1Y,q2a,qR,q2P,qR,e,e,q1X]
def t58 : Plan := .split [qU,qU,q5,qU,qU,qU,q1E,qU,qU,qU,q7,qU,qU,qU,q5,q1E,qR,q1s,qU,qU,qU,qU,qU]
def t56 : Plan := .split [t57,q2l,q2Z,q1E,t58,q2l,qH,q1E,qQ,q2l,q1E,q2l,q1E,qh,(.split [q7,e,q1E,q1A,e,e,q1H,qR,q1s,q1s,e,q1s])]
def t63 : Plan := .split [qe,q2l,qU,qU,q1X,e,q7,q1H,q5,e,q1E,q1H,q1H,e,e,q1H,q4,e]
def t64 : Plan := .split [qe,q1E,qU,qU,qH,q1E,q1r,q1E,q7,q1s,q5,q1E,q1E,q1s,q1E,q1s,qC,e]
def t66 : Plan := .split [qU,qH,q2h,qH,q1s,qU,q2h,qH,q1s,q2Z,q1s,e,q2h,q1E,e,q1s,q1s,q1s,q2h,q1s,qc,q1h]
def t67 : Plan := .split [qU,q7,qU,q1r,qU,q7,q5,qU,qU,qe,qU,qU,qU,qU,e,e,q1s,e,q1s,qU,qU,qU,q1O,e]
def t62 : Plan := .split [q1r,qU,(.split [qe,qU,qH,q5,q2Z,e,e]),(.split [qU,qH,q2Z,q2Z,e,e,qU,e]),q1h,qU,t63,(.split [qU,e,q1X,q7,e,q1s,e,e,e,e]),qe,qU,t64,(.split [qU,qU,qH,q1s,e,q7,e,q1s,q1s,e]),qe,qU,t66,q2Z,(.split [qU,e,e,q1E,q1s,q1s,qU,qR,qU,e,q1s,q1X,q7,q1s,q1s,e]),t67,qU,qK,q1h]
def t73 : Plan := .split [qH,qH,q1E,q1E,q5,e,q1X,e,q2i,e,q1E,q1E,e,e,e,q1E,e,q2m,qH,qH,qH,qH,q2g,q1E,q2b,q2e,e]
def t74 : Plan := .split [q2h,q1E,q2i,e,q2m,e,q1E,q1E,e,e,qK,qH]
def t75 : Plan := .split [qe,q1s,q1E,q1s,q2i,q1s,q7,e,q5,q1s,(.split [qH,e,q7,q1H,q7,e,e,q1s,q1X,q7,e,e]),e,q1s,q1s,e,q1s,qK,qH]
def t72 : Plan := .split [t73,(.split [q5,q1E,qR,q5,q7,e,q5,q1E,e,e,q1E,qR,q5,qS,q5]),t74,t75,qK,qH]
def t78 : Plan := .split [qe,qQ,qe,qR,q1E,qR,q1X,qR,q7,q1H,qU,qR,qH,q1H,qR,e,e,e,qR,q1m,qQ]
def t76 : Plan := .split [qH,q2j,q2Z,q2Z,qQ,q2h,t78,qQ,qe,qe,qH,qQ,q2Z,qQ,(.split [q2h,e,qR,e]),qQ,q2h,qC,q1h]
def t85 : Plan := .split [q2Z,q1X,dM,q2d,qH,qH,q1h,q2Z,q1r,q1Y]
def t89 : Plan := .split [q1O,q1H,q2b,e,q2k,q1H,q1K,q1H,q2a,e,q7,q1H,q1H,e,q1H,e,q7,q7,e,q7,e,q5,e,e,e,q1H,q1X,q1V,q7,q1b,e,qv,qu,e]
def t90 : Plan := .split [q2k,q1H,q7,q1O,q1O,q2b,q1K,qR,q2a,qR,e,q7,q7,qR,e,e,qQ,q13,q7]
def t91 : Plan := .split [q1K,qR,q7,q1K,q5,qR,q2b,q1K,q2b,q1K,q1K,qR,q2a,q2a,qR,e,qR,e,e,q1K,qR,qQ,q1K,q1K]
def t92 : Plan := .split [q2a,q7,q2a,q7,q7,q1O,q7,q7,q7,q2a,e,q7,q7]
def t95 : Plan := .split [q1K,qR,q5,qR,q1K,qR,q7,q7,q5,qR,q2b,q1K,e,qR,q7,e,q1K,qR,q1K,q7]
def t88 : Plan := .split [t89,(.split [q1O,q7,e,q7,qR,q7,e]),q2f,q2b,t90,t91,(.split [q2a,q1O,e,qS,q5]),q2b,t92,q2f,q2f,q2b,t95,q2Z,(.split [q7,q2b,q2a,q7,q2e,qR,qR,qS,q7]),q25,(.split [q7,q5,q7,q7,q2b,q7,q7,q7,q2a,q7])]
def t99 : Plan := .split [q7,q7,q1H,q1H,qR,e,q1H,q1H,q1H,q7,q1H,q1H,q5,q5,q1I,q1H,q1H]
def t101 : Plan := .split [q7,q7,q1X,q1s,q7,qU,q1s,qH,q2h,qR,q1E,e,q7,q1H,qR,q7,q7,qR,q1s,qe,e,q13,q7]
def t103 : Plan := .split [q7,e,q7,q1O,q7,q7,q7,e,q7,q7,q7,q5,e,q7,q7,q7]
def t105 : Plan := .split [e,q7,q1H,q7,q5,q7,q7,q7,e,q7,q7,q1s,q2a,q7,q7]
def t106 : Plan := .split [qU,qU,q1H,q5,e,q5,q1O,(layer 11 [(65,q7),(256,q1H)]),e,q1H,e,q7,qR,(.split [e,e,e,qR,e,q1H]),qH,qR,e,q1s,e,e,qS]
def t107 : Plan := .split [q2h,qR,qR,q5,qR,q5,qR,(.split [q7,e,e,e,e,qR,e,e,e,q1H,e,e]),qR,qR,qR,q7,qR,q2e,e,qR,qR,qR,qR]
def t97 : Plan := .split [q1X,t99,q2Z,q2l,(.split [q2b,q1H,q1H,qR,q1s,q1H,q1H,q1H,e]),qH,t101,(.split [q7,q1H,q1H,qR,qR,e,q7,q1H,qR,e]),qQ,(.split [q2a,e,qR,q7,qR,q2e,qR,qR,e,q1H,q1H,qR,e]),(.split [q1r,qU,qQ,qS,q5]),t103,(.split [q1X,e,e,q7,qR,q7,q1H,q1H,q7,e]),q2f,q2b,q2e,(.split [q7,q2b,e,q7,qR,qS,q7]),(.split [q7,q2b,e,e,qR,q1K,qR,e,qS,q5]),q2a,(.split [qQ,qR,qR,q7,qR,qR,qR,e]),q2e,t105,t106,q5,q2e,t107,qM,(layer 13 [(3419,q7),(132,q5),(512,q2e)])]
def t109 : Plan := .split [qU,q1s,e,q2n,q1a,q1s,e,q1s,e,q1s,qk,q2n]
def t110 : Plan := .split [q1O,q1b,q1b,q1b,q1b,q1b,q1O,q1Z,e,qH,q1b,q2f,q2I,q2b]
def t108 : Plan := .split [q1a,(layer 11 [(1430,qU),(96,q1s),(512,qS)]),(.split [qH,e,qU,q1b,e,qU,qU,q1s,qU,qU,qU]),q1a,q1a,q1b,q1b,t109,(.split [qU,e,qH,q1s,q1a,e,q1b,q1s,e,e,e,q1s,e,q2J,q1s,e,e]),q2Z,qK,q1a,t110,q1b]
def t112 : Plan := .split [q2d,q2l,(.split [qU,qH,e,q7,q5,e,qU,qU,q1s,qU,qU,qU]),q1b,(layer 16 [(58010,qU),(6144,q1s),(1,q7),(4,q1a)]),(layer 15 [(31123,qU),(4,q1a),(512,q1s)]),(.split [q7,qU,e,q1s,q2c,q1s,q1H,e,e,e,e,e]),(layer 11 [(976,q1s),(2,qU),(1,q7)]),q2m,(layer 10 [(11,qU),(192,q2c)]),(layer 9 [(5,qU),(232,q1s)]),(layer 11 [(592,q1s),(13,qU)]),qK,qH,q2f,q2e]
def t115 : Plan := .split [qv,q7,q1O,qv,qv,qv,q7,q7,q1O,e,qe,qv,qv,q7]
def t114 : Plan := .split [q2Z,q1U,q2Z,qv,(.split [q1X,e,q1H,e,q4,e]),qv,(.split [q1X,qR,e,e,qU,qR,q2K,e,q1s,q2K,qR,qy,e]),qe,(.split [e,qv,q2L,e]),qp,q1U,t115,qv,(.split [qU,qU,qU,q1y,q1y,e,e,qe,q2L,q1y,e,e]),(.split [q7,qU,qU,qU,qU,e,q1s,e,q1s,qU,qU,q1O,e])]
def t139 : Plan := .split [e,qR,qR,qR,qR,e,qR,q1s,qR,e,qR,qR,qR,qR,q1F,qR,qR,qR,qR,q1E,qR,qR,qR,qR,q2c,qR]
def t140 : Plan := .split [q5,q1E,qR,q5,q7,q5,qU,qH,q5,q5,q5,q5,qR,q5,q5,q1s,qR,q1s,e,qR,e,q1s,q5,q5,q1E,qR,qS,q5,q1b,q1s,qv]
def t143 : Plan := .split [qu,qR,qR,e,qR,e,qR,q1s,qR,qR,qR,q1E,qR,qR,q1E,qR,q1E,qR,qR,qR]
def t146 : Plan := .split [q1E,q7,qR,q1E,q1s,q7,qR,q5,qR,q2l,qR,qU,q1s,qH,qR,q1E,q1s,qQ,qR,qR,qR,q1s,q1S,q1S,qR,e,q1E,qR,q1E,qR,qi,q1S,e,qR,e,q1s]
def t149 : Plan := .split [q2l,qR,qR,qR,q1S,qR,q2c,qR,e,qR,q1E,qR,qR,q1E,qR,q1E,qR,qR,qR,qR,qR]
def t152 : Plan := .split [q7,q1S,qR,q1R,qR,q1F,q1S,qu,qR,e,qR,q1o,qR,q2g,q1s,q2U,qR,qe,qR,q1d,q1S]
def t153 : Plan := .split [q1E,q1S,q1s,q7,qR,e,q1S,qR,q1F,q1s,q1s,q1S,q1s,q1H,q1H,e,e,q2R,q1S,q1S,q1S]
def t154 : Plan := .split [qU,qR,(layer 14 [(34,qU),(128,q7),(1024,qR)]),qR,qR,qu,qR,q1E,qR,qR,qR,q1S,qR,qR,qR,qR,qR,q2g,qR,qR,q1s,qR,qR,qE]
def t155 : Plan := .split [qU,qU,q1s,e,q1s,qR,q1o,q1s,qR,q1E,q1s,q1s,q1s,q1S,qR,e,qH,qR,q1o,q1s,qR,e,q1s,q1s,q1s,q1s,qE]
def t156 : Plan := .split [q7,qE,qS,qR,q1F,qR,q1d,qE,qR,e,qE,qY,qE,q1E,q1S]
def t157 : Plan := .split [q7,q1s,qH,qH,qR,q1F,qR,q1E,q1S,q1s,qR,e,q1s,q2c,q1s]
def t158 : Plan := .split [q2a,qR,q5,qR,e,qR,qu,qR,e,qR,e,qR,qR,q2b,qR,q1e,q1e,e,qR,e,e,e,qR,q1e,e,q1E,qR,q24,q1e]
def t159 : Plan := .split [q1E,qR,qR,q5,qR,q1R,qR,qR,q1E,qR,e,qR,q1s,qR,qR,q1K,qR,qR,qu,qR,e,qR,qR,q1e,qR,e,qR,qR,e,qR,e,qR,qR]
def t160 : Plan := .split [qU,q1s,q1o,q1s,q1s,q1s,q2J,q2c,q1y,q1s,e,q2c,e,q1s,e,q1s,q1y,q1s,q1E,qk,q1y,e,q16]
def t162 : Plan := .split [e,qR,e,qR,q1S,q1s,e,qR,e,qR,e,qR,e,q1s,q1S,q1S,qR,e,qy,q1S,e,qR,e,q1s]
def t135 : Plan := .split [q1r,q1E,q2Z,t139,t140,q1E,qQ,t143,qN,q1E,qH,q2g,t146,q1E,q1F,q1E,qu,t149,q2P,q1E,q1o,(.split [qH,qR,qR,qR,q1S,qR,qR,qR,q1E,qR,q1s,e,qR,qR,e]),q2g,q1E,t152,(layer 14 [(5356,qR),(1,q7),(2816,q1s),(16,q1S)]),t153,q2g,t154,q2g,(.split [q5,qR,e,e,qR,qu,qR,q1E,e,qR,qR,q1S,qR,q1s,qR,e,qR,q1s,qR,q1s,qR,e]),t155,t156,t157,t158,t159,t160,q2g,t162]
def s1 := mv rb 580
def s2 := mv s1 3088
def s12 := mv s1 3104
def s25 := mv s1 3360
def s26 := mv s1 3120
def s32 := mv s1 3136
def s46 := mv s1 3392
def s49 := mv s1 3361
def s53 := mv s1 3121
def s54 := mv s1 3137
def s56 := mv s1 3393
def s62 := mv s1 3122
def s72 := mv s1 3394
def s76 := mv s1 3139
def s85 := mv s1 1536
def s88 := mv s1 529
def s97 := mv s1 1553
def s108 := mv s1 546
def s112 := mv s1 1570
def s114 := mv s1 563
def s135 := mv s1 1604
set_option maxHeartbeats 1200000 in
theorem h2 : Safe ct 10 s2 := viaPlan t2
set_option maxHeartbeats 1200000 in
theorem h12 : Safe ct 10 s12 := viaPlan t12
set_option maxHeartbeats 1200000 in
theorem h25 : Safe ct 10 s25 := viaPlan t25
set_option maxHeartbeats 1200000 in
theorem h26 : Safe ct 10 s26 := viaPlan t26
set_option maxHeartbeats 1200000 in
theorem h32 : Safe ct 10 s32 := viaPlan t32
set_option maxHeartbeats 1200000 in
theorem h46 : Safe ct 10 s46 := viaPlan t46
set_option maxHeartbeats 1200000 in
theorem h49 : Safe ct 10 s49 := viaPlan t49
set_option maxHeartbeats 1200000 in
theorem h53 : Safe ct 10 s53 := viaPlan t53
set_option maxHeartbeats 1200000 in
theorem h54 : Safe ct 10 s54 := viaPlan t54
set_option maxHeartbeats 1200000 in
theorem h56 : Safe ct 10 s56 := viaPlan t56
set_option maxHeartbeats 1200000 in
theorem h62 : Safe ct 10 s62 := viaPlan t62
set_option maxHeartbeats 1200000 in
theorem h72 : Safe ct 10 s72 := viaPlan t72
set_option maxHeartbeats 1200000 in
theorem h76 : Safe ct 10 s76 := viaPlan t76
set_option maxHeartbeats 1200000 in
theorem h85 : Safe ct 10 s85 := viaPlan t85
set_option maxHeartbeats 1200000 in
theorem h88 : Safe ct 10 s88 := viaPlan t88
set_option maxHeartbeats 1200000 in
theorem h97 : Safe ct 10 s97 := viaPlan t97
set_option maxHeartbeats 1200000 in
theorem h108 : Safe ct 10 s108 := viaPlan t108
set_option maxHeartbeats 1200000 in
theorem h112 : Safe ct 10 s112 := viaPlan t112
set_option maxHeartbeats 1200000 in
theorem h114 : Safe ct 10 s114 := viaPlan t114
set_option maxHeartbeats 1200000 in
theorem h135 : Safe ct 10 s135 := viaPlan t135
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (one h2 (group [q1D] (one h12 (one h25 (one h26 (one h32 (one h46 (group [q1h] (one h49 (one h53 (one h54 (one h56 (one h62 (group [qN] (one h72 (one h76 (group [qV] (one h85 (one h88 (one h97 (one h108 (one h112 (one h114 (group [q2o] (one h135 done)))))))))))))))))))))))))
end A.Pivot.R23
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part23 : FrontPlan.Safe ct 11 (rk.getD 23 blank) := R23.h1
end A.Pivot
namespace A.Pivot.R24
open FrontPlan
def t13 : Plan := .split [qS,qS,q1Y,q7,qE,q7,e,q1A,q7,qR,q1E,q1s,q1A,qU,qH,qQ,qE,q1E,q1s,q1Y,q1T,e,e]
def t17 : Plan := .split [q5,e,q12,q7,e,q7,qR,e,q1F,qu,qR,e,e,q1S,q1S,qR]
def t11 : Plan := .split [q1X,q1X,dM,e,q1h,qH,(.split [q1k,q7,qX,e]),qF,q1h,(u 3 1 q1X),qH,t13,(.split [qS,e,q7,e,q1T,q1T]),(.split [qS,q1X,e,e,e,e,q7]),(.split [e,qS,q1X,e,e,e,q6,e]),q1k,(.split [qU,qH,e,e,qH,qX]),qS,(.split [qS,q1k,qS,e,e,e,qE,e,e,q7,e,e,e]),qS,(.split [q5,q1Y,e,q1T,q1Y,q1T]),(.split [qV,e,e,e,q7]),q2Z,q1X,e,(.split [q1k,q7,q1H,e]),(layer 11 [(3,q7),(16,qR)]),(.split [qS,e,q7,e,q1H]),(.split [qX,e,e,e,q1s,q7]),(.split [qU,e,q5,e,qR]),(.split [qU,q1k,q5]),(.split [q1X,e,e,e,e,q1s,q7]),q2Z,(.split [q5,qH,q1E,e,e,qS,qR,q5,q1T,e,e,q1T,e,q1T]),(.split [q5,q1A,qS,q5]),(.split [qU,e,q1k,e,e,q1X]),q5,(.split [q5,e,q5,q7,e,qX]),(.split [q5,e,qS,e,q1X]),dN,(layer 12 [(1961,q7),(2,q2H),(16,q2b)]),q1a,(.split [qU,e,e,q1a,qX,qU,e]),qv,q1F,t17]
def t21 : Plan := .split [q2Z,(.split [qU,qE,qU,e,qH,e,qU,q1A,e,e,q2p,q1s,qU]),(.split [qS,qS,q5,qH,qH,e,e,qH,e,e,e,q1D,q1D,q2c,q1S]),q1X,q1X,e,(.split [qH,e,q1H,q1H]),e,(.split [q2Z,q1T,e,e,q1H,e,q1T,e]),(.split [qU,q5,e,e]),e]
def t43 : Plan := .split [qH,q1k,qH,q7,qf,q7,q7,e,qH,q1H,qH,e,q5,q1A,qf,q1X,q1H,e,e,qU,e,e,q1T,e]
def t45 : Plan := .split [qH,q1Y,qH,q7,qE,q7,q7,q26,qH,q1s,qH,q5,q1A,e,qE,q1E,q1s,q1Y,q1T,e]
def t47 : Plan := .split [q7,(layer 13 [(672,qH),(1024,qX)]),e,q1s,qH,qH,qH,qX,qH]
def t48 : Plan := .split [qU,q5,qU,qH,q1H,qH,q1k,e,qU,q2p,qU,q1s,qH,q1s,e]
def t50 : Plan := .split [qS,qS,qH,qU,q7,q5,qU,qU,qH,qU,q2p,q1s,q7]
def t51 : Plan := .split [q1O,q5,e,q7,q7,e,q2b,q1O,q7,(.split [e,e,q7,e,q2a]),q7,q7,q7,q7,q7,q2b,q7,q7,e,q7,q1O]
def t53 : Plan := .split [qU,e,qE,q7,qU,q7,qH,q2R,qE,q2R,q1F,q1s,q2c,q1S,q1s]
def t40 : Plan := .split [qH,qH,qH,qH,q1h,qU,t43,(.split [qH,e,q7,e,e,q2p,ql,qU]),dO,qU,qH,qU,t45,(.split [qH,q7,qH,q7,q1s,e,q1s]),ql,e,q1t,qH,qH,(.split [qE,qx,qx,qE,e,qE]),q1r,qU,qU,(.split [q7,q7,q7,qU,e,e,qH,e,q2p,q1s,qU,qU]),qU,qU,t47,e,t48,(.split [qU,qH,q1k,qU,qX]),q2d,(.split [e,e,qH,e,qU,q26,qH,e]),q1r,(.split [qU,qH,qH,qU]),qF,(.split [qU,e,qH,q7,qH,q7,qH,q7,e,e,q2c,e,q2d]),(.split [qU,q1A,e,e,q7,q1s,e]),(.split [qU,e,qE,qH,qH,q2c]),t50,qU,(.split [q7,q7,qU,qH,e,qH,e,q2n,e,e,e,qX,qU,qH,q1s,qU,e]),t51,(.split [qU,q5,e,q7,q7,e,e,e,q7,e,q2e,q7,q7]),q1U,q1F,t53]
def t55 : Plan := .split [q2d,(.split [qV,q1X,e,q5,q1A,e,q5,qH,q7]),(.split [qX,qH,e]),(.split [qS,qS,qH,e,q5,qQ,e,qX,q1S]),qX,qH,e]
def t64 : Plan := .split [qe,qF,dO,qH,(layer 14 [(3,qS),(32,qE),(1024,q1S)]),q2d,(.split [qE,e,e,e,qe,qU,q1X,q1s,e]),q1X,(.split [qU,q2i,e,q2j]),(.split [qH,e,e,q2i,e,e,q1s,qU,q1s,q1s]),q1h,e,(.split [q5,e,e,e,qR,q2d]),(.split [qQ,e,q1s,qR]),qe,e,q7,q7,q1a,(.split [qU,e,qU,q1s]),q1F,q1S]
def t87 : Plan := .split [qS,qS,q1Y,q7,q6,q7,q1A,q7,qR,q1E,q1H,q1A,qU,qH,qQ,q6,q1X,q1H,e,q6,qS,qR,qH,qH,qH,e,e]
def t89 : Plan := .split [q5,q5,qR,q1E,q1H,q1E,qS,qR,qH,q1T,qR,q1E,q1r,qH,qF,q1T]
def t91 : Plan := .split [q1F,q7,e,q7,qR,q7,q1E,qR,q1E,q1E,q1S,e,q2R,q1S,qY,qR,e,q1S,q2c,q1S,q7,q1F,q1e,q1y,q1S]
def t92 : Plan := .split [q1K,q5,e,qS,q7,qR,q2a,q2a,q7,q2b,q7,q7,qS,q7,q7,q2a,q7,e,q7,q7,q1e]
def t84 : Plan := .split [q1r,qH,q1Y,qH,qH,qH,t87,qH,qH,qH,qH,qH,qH,qH,(.split [q1E,q1F,q1S]),(.split [qS,qS,e,q1E,e,e,e,e,q1T,q2c,q1S]),e,qS,qH,qH,qH,qH,(.split [q5,q7,qS,q7,q7,qH,q7,e,qR,qQ,e,e]),(.split [qS,e,q7,e,q1s]),qH,qH,(.split [q7,q7,qS,qH,e]),q2Z,t89,(.split [q5,q1A,qS,qH,q1T]),qH,qH,qH,e,qH,qH,qF,qH,qH,qH,t91,(.split [q7,qH,q7,q7,qR,q1S,qR,q1E,q1s]),t92,(.split [qH,q5,e,e,q7,qR,e,e,q7,e,e,e,q7]),qH,qH,q1U]
def t95 : Plan := .split [qU,qE,ql,qE,qS,qU,q0,qE,q9,qU,qU,qE,q2q,qE,qE,qE,e,qU,qE]
def t93 : Plan := .split [q2Z,qI,qV,q1p,qV,q1p,qh,t95,q1p,ql,(.split [qc,qS,qU,qE,qE]),qh,qh,qh,q2q,(.split [q3,q3,e,qE,qE,qO,e,q7]),q2q,q1C]
def t97 : Plan := .split [q2Z,(.split [qV,q5,e,e,q5,e,q1E,q5,e,e,q7,q7]),(.split [qV,q5,q1Y,q1X,e,e,e,e,e,e,e,q1E,e,q7]),(.split [qU,qE,qU,q1Y,qH,e,qU,e,e,q1s,q2p,qU]),q1r,q1E,(.split [q1Y,q1Y,q1s,q1s]),(.split [q1Y,q1Y,e,q1s]),(.split [q2Z,q1T,q1T,e,q1s,q1s,q1T,q7]),e]
def t98 : Plan := .split [qW,qH,(.split [qH,e,q1A,qS,qS,qU,qH,e,e,e,q1S]),(.split [qS,e,e,e,e,q7,q7]),(.split [e,e,qR,e,q7]),e,e,e,e,q5,e]
def t103 : Plan := .split [qU,qU,qX,qU,qU,qU,q7,qU,qU,qU,qU,qU,q1E,qU,qX,qX,q1s,q1s,qU,qU,qU,qU,qU]
def t105 : Plan := .split [q5,qR,q2Z,qR,q5,qR,q7,e,qU,qR,qH,qH,qF,qR,qe,q1X,qQ,qR,e,qH,qH,e,qR,qH,qH]
def t99 : Plan := .split [q3,q2Z,q1X,t103,q1X,qH,q1X,q1X,q1X,t105,q1X,q1X,q1X,q1X,q1X]
def t113 : Plan := .split [q7,qU,qX,qU,q1h,qU,q7,q0,qS,qU,qS,qS,qU,qU,q1A,qX,e,e,e,q1X,qU,e,q1s,qE,qU]
def t114 : Plan := .split [q7,qR,qH,qH,qH,q5,q7,qS,qS,q5,q7,e,qU,qH,qF,q7,e,qH,qH,qH,qQ,e,qH,q1X,qH,e]
def t116 : Plan := .split [q5,q5,q7,q7,q7,qU,qH,q7,qH,q1Y,q7,q7,q1H,q7,e,q7,q7,q1T,q5,q7,q7,e,e,q7,q7,e,q7,q7,q7,e,q7,qu]
def t110 : Plan := .split [qV,q3,(.split [q1X,e,e,e,q5,q1Y,q1k,qS,e,e,e,q5,q7,q7,e,e]),e,t113,(.split [e,qX,qS,qS,e,e]),qH,(u 1 1 q1k),qF,qF,t114,(.split [q7,q1T,e,qS,q7,e,e,q1T]),q1Y,(u 1 1 qS),qX,(.split [q1h,e,q1k]),q1T,(.split [qH,q1A,e,qS]),t116,(.split [q5,q7,q5,q7,q7])]
def t117 : Plan := .split [ql,qH,q2Z,q1D,q2d,q2d,qe,(.split [qU,e,qH,e,q5,q1E,q1E,e,e,e,qH,q1s,e]),q2d,(.split [q7,e,q1E,e,e,qU,q1r,q1s,q1s,q1s,e]),(.split [qH,e,q1s,e,e,q1s]),q2d,ql]
def t118 : Plan := .split [ql,(.split [q1X,e,qU,qV,e,q5,q1A,e,e,q7]),(.split [qH,e,qU,qS,qS,q5,q1A,e,e,e,qH]),e,(.split [e,e,qH,e,q7]),q1r,(.split [q1A,e,qS,e])]
def t121 : Plan := .split [qU,qR,q7,e,q5,qR,qQ,qR,q2j,qR,e,e,qR,q2g,qR,qK,qH]
def t119 : Plan := .split [q1r,(.split [qU,q7,e,q5,q5,q1E,e,e,e,e,e,qR,q5,qS,q5]),(.split [qU,e,q5,q1s,q1X,e,q2j,q1s,q1E,q1s,q1s,e,q1s,e]),t121]
def t124 : Plan := .split [q7,qR,qH,qH,qH,qS,qS,qU,q7,q2q,q5,qQ,qQ,qH,qH,qH,q2q,e,qX,e]
def t122 : Plan := .split [ql,(.split [qH,e,qU,e,qU,q1Y,qH,qX,q1s,qU,q7,e]),(.split [e,qX,q5,e,q0,e,e,e,q5,q5,q1A,qX,e,e,e,e,qR,e,e,q2q,q5]),(.split [e,e,qU,qE,q5,e,qQ,e,qX,q1s,e]),t124,qH,qH]
def t125 : Plan := .split [qD,qe,q2Z,q1X,q2d,q2d,qH,q2d,q2Z,(.split [qH,e,q5,q1E,q1E,e,qU,q1s,qH,q1s,q1E,q1s,e]),q2d,(.split [q7,e,q1E,e,e,e,qU,q1s,q1s,q1s,e]),e,q2Z,qD]
def t127 : Plan := .split [qD,(.split [q1X,e,qV,e,qU,e,qQ,q1A,e,e,e,q7]),qH,(.split [qH,e,qS,e,q5,q1A,qU,qH,e,e,e,q1S]),(.split [e,qU,e,e,e,q7]),e,(.split [e,e,e,qU,q1s,q1s]),(.split [q1A,e,q13]),e]
def t129 : Plan := .split [q1p,(.split [q1X,e,qH,q1A,qV,e,e,qH,e,q26,e,q7]),(.split [qH,ql,qH,qH,qX,qH]),qH,q1h,q26,q26,(.split [qR,e,qS,e,e,q7]),qH,(u 5 2 qS),qH]
def t132 : Plan := .split [qU,qU,qH,qU,qU,qU,q7,qU,qU,qU,q2l,qU,qU,qU,qH,qH,q1s,q1s,qU,qU,qU,qU,qU]
def t133 : Plan := .split [qe,q1s,q1E,q1s,qH,q1s,q5,q1s,q1X,e,qU,q1s,qH,q1s,q1s,q1s,q2j,q1s,qD]
def t130 : Plan := .split [qH,qH,qH,(.split [q5,q1E,qR,q5,e,e,qU,qH,e,q5,q1E,e,e,e,q1E,qR,q1E,qR,e,e,q5,qS,q5]),q1r,q1X,q1E,t132,q1r,qH,qH,t133,q1r,q1r,q1E]
def t139 : Plan := .split [q7,qH,q5,qH,q5,q7,qS,q5,q7,q5,qU,qH,q5,q1T,q5,e,e,q5,qR,q1E,q1r,e,e,qw,qS,q5]
def t140 : Plan := .split [q7,qU,qH,qU,qH,qU,q7,qS,qS,qU,qS,qS,qU,e,qU,qH,qH,qH,qH,qH,q1s,q1T,qU,qE,qU]
def t136 : Plan := .split [qH,qH,qH,qH,t139,q1Y,q1Y,q1Y,t140,q1Y,qH,qH,(.split [qH,e,q7,q7,qS,e,q5,e,qU,qH,e,q1T,e,e]),q1Y,q1Y,q1Y]
def t146 : Plan := .split [qV,q1k,ql,q1k,qH,qS,qH,qD,q1k,qS,qH,qh,q1k,q1k,q1X,q1k,q2m,e,e,e,qH,qH,e,qK,qH,q2b,e,qH,qH,e,e,e]
def t147 : Plan := .split [q7,e,qH,qH,qH,e,q5,q1Y,e,e,qH,e,e,q1X,e,qH,qH,qH,q2b,e,q2R]
def t148 : Plan := .split [q7,e,qD,qE,e,q7,q4,q7,q1s,q1X,q1H,e,q5,(.split [e,e,e,q7,e,q1s]),e,q1H,qE,qH,q1s,e]
def t149 : Plan := .split [q5,q5,qS,qS,q5,q7,q5,q7,q7,qR,q7,qH,q5,qH,q5,q5,q2q,qR,qH,qH,qH,qQ,q5,e,q5]
def t145 : Plan := .split [t146,t147,(layer 13 [(7281,q7),(2,qX),(128,qH)]),q7,t148,t149,qX,(.split [q7,e,qS]),(.split [q5,e,qS,qf,e,q1H]),q2q,e,(.split [q7,e,q1H,e,qU,e,e,e,e]),e,qH,qH,qH,qH,(.split [q5,qS,e,e,qH])]
def t150 : Plan := .split [qD,qF,(.split [qU,qS,q2m,qQ,q5,q2m]),qF,q2Z,q1X,qF,qF,qF,qF,qH,qF,qF,(.split [q1A,qS,qS,qF,q7,e,q7,e,q1E,e,qF,qU,e,e,e,e,e]),qF,qF,q1X,qF,q2m,qQ,qS,qF,qF,q2m,qF,qF,(.split [q5,e,q1E,q1s,e,e,e,qR,qU,q1s,q1s]),qF,q5,q2m,qF]
def t152 : Plan := .split [qV,q7,q7,qS,q7,q7,q7,qV,qU,q7,qS,q7,q6,q7,q7,e,q7,q7,q5,e,q7,e,q7,q7,qV]
def t153 : Plan := .split [q1X,q1T,qH,qH,qH,qH,qS,q5,q5,qU,qH,qH,qH,qF,q1T,qH,qH]
def t154 : Plan := .split [e,q1E,e,qS,q5,q5,e,e,e,e,e]
def t155 : Plan := .split [q2H,qH,qH,q7,q7,qU,qF,qF,e,e,e,e,qR,e,q1R,e,e]
def t151 : Plan := .split [qH,qH,t152,(layer 14 [(8201,qS),(2052,qR)]),q7,e,q2Z,q7,t153,(.split [e,e,qR,q1E,qS,qR,e,e,q5]),(.split [q7,qH,q7,qS,qS,q5,qU,qH,qF,e,qH,qH,qH]),(u 3 2 qS),qe,qH,e,qF,q1h,e,e,(.split [qS,qS,e,e,e,q1E,e,e,q1s,e,e,e]),(.split [qS,e,qR,e,e,q1E,e]),(.split [qS,e,e,qS,e,e,qz,qz,q6,e,e,qz,qS]),(.split [qR,e,q1T]),t154,(.split [qR,e,qS,qR,e,e,q5]),(.split [e,qS,qS,q5,e,e,e]),(u 1 1 qS),e,(.split [qS,e,e,e,qS,e,qS,e,qE,qw,q12,q12,e,e,qw]),(.split [q5,qR,q1E,q1T,e]),(layer 22 [(1256044,qR),(2,qH),(528384,q2c),(16,qQ),(1,q7),(256,q1E)]),(.split [qH,qQ,qw,e,e,e,qH,e]),(.split [q1E,q1s,e,qS,qR,e,q1E,e,q1E]),(u 2 2 qS),q5,e,qQ,qQ,qS,(.split [q5,q5,e,q2d,e,qH,e]),q2d,(.split [qH,e,qS,e,e,e]),(.split [q5,qR,q2d,e]),(.split [q5,qx]),q2d,(u 5 4 qR),e,t155]
def t158 : Plan := .split [q7,qH,q7,q1Y,q1E,q1E,q1A,qU,qH,qQ,e,q1Y,qS,e,qR,q1X,qR,q1E,q1r,e,e,q1Y,e,q2P,q2n,e]
def t160 : Plan := .split [qU,q5,qU,q1A,qS,qS,qU,q7,qU,q7,q7,qU,q7,e,qU,e,qU,q5,q1A,qU,q5,qE,qR,q1s,qU,qU]
def t162 : Plan := .split [q1K,qQ,q1A,q5,q8,qE,q1A,q7,qR,q7,q7,q1s,q7,q1Y,qR,q1Y,qU,qH,q1A,qu,e,q6,qR,q1H,qE,qR,q1s,qY,q1s,e,q1s,q1A,e,qu,q2n,q2K]
def t156 : Plan := .split [q3,(layer 27 [(39741059,qS),(94404608,qR),(8,qE)]),t158,e,qh,q6,q7,q1A,q2Z,(layer 14 [(12302,qR),(2048,q1A)]),q7,e,q1X,q1E,q1Y,q1A,t160,e,qH,q1A,qQ,qQ,(.split [q2Z,q1H,qR,q1E,q1H,e,qQ,q1H,qR,e,e,qR,q1s,q1H,q1s,q1H]),(.split [q7,q1A,qQ,qS,q1H]),q1E,(.split [q7,q1A,e,e,q1s]),q1A,(.split [e,qR,e,e,e,q1s,q1s]),e,t162,q1A]
def t165 : Plan := .split [qU,qU,qU,qU,qU,q5,e,q1X,e,qH,e,q1E,e,q1r,e]
def t166 : Plan := .split [q7,e,q7,q1k,e,e,q7,q4,q7,e,q1X,q1H,e,q5,q1A,q1H,q1n,e,e,e]
def t167 : Plan := .split [q7,e,q7,qH,e,q1Y,e,q1Y,q7,qE,q7,e,q1E,q1s,q1Y,q5,q1A,q1s,e,e,e,e]
def t169 : Plan := .split [qH,e,qH,e,qS,qE,qH,e,q1s,qH,e,qH,e,e,e,qE,q2c,q1s,e,(.split [q2j,e,e,qR]),e,q1X,e]
def t171 : Plan := .split [qU,q7,qU,e,qU,e,q7,q7,qU,qU,qU,q5,qU,qe,qU,e,e,qU,qU,e,e,qE,e,q2p,e,q1s,q7,q1O]
def t163 : Plan := .split [ql,qU,dO,qU,q1l,q1l,q2d,qU,t165,(.split [qH,e,e,e,e,q1X,qH,q1s,qU]),(.split [q7,qU,e,q5,e,qH,q1Y,e,e]),(.split [q7,qE,e]),qF,qU,t166,(layer 8 [(13,q7),(16,q1X)]),qe,qU,t167,(.split [q7,qH,e,q7,q7,q1s,e,e]),qU,(.split [qU,e,q2j]),(.split [qU,e,e,qH]),qe,qU,t169,q1n,q1X,(.split [qU,e,qU,qS,e,qX]),q2Z,(layer 16 [(50354,q1s),(325,qU),(8,q1E),(4096,qH),(2048,qS)]),(.split [qU,q1Y,qU,e,qS]),(.split [qU,q1A,qU,e,qS,q7,q7,q1s,e,e]),t171,qU]
def t179 : Plan := .split [qS,qH,ql,q1Y,qH,qS,qH,qS,e,q6,e,qD,e,qH,qH,qH,e,q1A,e,e,qX,e,e,q2m,qK,qH,q2P,e,qH,qH,q2b,e,e]
def t180 : Plan := .split [q7,q1Y,qH,qH,qH,q5,e,e,q1Y,e,qH,qH,e,qX,e,qH,q2R,q2b,e]
def t181 : Plan := .split [q5,q1A,qS,q5,q7,q5,q7,q7,q7,qX,q5,e,q5,q1A,q5,qX,q5,e,qw,qR,qH,e,q5]
def t182 : Plan := .split [e,e,q1t,e,(.split [q1t,e,e,qE,e,e,qS,e,e,e,e]),e,e,e,e,e,q2m,e,q2q,e,qH,qH,qH,qH,q1A,qX,e,e,e]
def t183 : Plan := .split [q7,(.split [e,e,e,q7,e,q1s]),qD,qE,e,q7,e,q7,q1s,(.split [qH,e,e,q1s,e,e,e,q1H,e]),e,e,q5,(.split [e,e,e,e,q7,e,q1H]),e,e,qE,qH,q1s,qX,e]
def t178 : Plan := .split [t179,t180,(layer 11 [(1841,q7),(64,qX),(2,qH)]),q7,t181,t182,t183,qH,qH,qX,(u 4 8 qS)]
def t186 : Plan := .split [qH,qH,qH,qH,qS,qH,qH,q5,e,q1X,e,qU,qH,qH,qH,qH,qH]
def t187 : Plan := .split [q7,qQ,q7,q1A,qS,qR,e,q7,qz,q7,qR,q1X,q1H,e,qU,qH,q1H,q28,qR,e,e,e]
def t184 : Plan := .split [qD,qc,qH,qQ,(.split [qD,qV,qU,qQ,e,e]),qQ,q2Z,q2Z,t186,qQ,(.split [q7,q7,qS,e,q5,e,qU,qH,qH,qH]),qQ,qF,qQ,t187,qQ,qe,qe,qH,qQ,q28,q2Z,(.split [e,qR,qR,e,qU,q1s,q1s]),e,qQ,(.split [e,e,q7,qH]),q1X,(.split [qF,e,qQ,qR,e]),(.split [q2j,qR,q2h,q2j,qR,qU,qR]),(.split [qQ,e,e,qE,qH]),qQ,qQ]
def t190 : Plan := .split [q5,qS,q5,q1O,q1V,qS,q1V,q1V,q1V,qS,q1V,q1J,q1V,q7,q7,e,q1V,q10,q10,q7,e,q7,q7,e,q1V,q5,e,q1V,q1V,q1V,q8,e,q7,q1Z,e,q1V,qu,e]
def t191 : Plan := .split [q5,q5,q7,q1O,q2b,q7,q1K,(.split [e,e,e,q7,qR,e]),q7,q7,q7,e,e,q7,q7,e,q7,q7,e,q7,q7,e,q7,q7,q1Z,q7,q1e]
def t192 : Plan := .split [q1O,q18,q1O,qS,q7,q7,q1O,q7,e,e,q1O,q5,e,q1H,q1O,q18,q1O,e,e,q1O,qU]
def t193 : Plan := .split [q1V,q18,q7,q7,q7,q7,e,q7,q1O,q2b,q1K,e,q7,e,q7,e,qS,q7,q7,e,q7,e,q7,q7]
def t194 : Plan := .split [qS,qS,q1K,q7,q1K,q7,q7,qR,q7,e,q1K,e,q5,q2b,q1K,q2b,q1K,e,q1H,e,e,e,qR,q2a,qS,e,e,e,q1K,q2H]
def t195 : Plan := .split [q1J,q7,q1J,q7,qS,q7,q7,q1O,q7,qS,q7,q18,q7,q7,q18,q7,q7,q7]
def t197 : Plan := .split [q1O,q5,q1O,q18,q7,q7,q7,q7,q7,e,q1O,q7,q5,(.split [e,q2b,e,q7,e,q2a,e]),q2b,q7,q2b,q7,q1O,e,e,q7,q7,e,q1O]
def t198 : Plan := .split [q5,q5,qS,qS,q5,q7,q5,q7,q7,qR,q7,(u 9 18 qR),q5,e,q5,q2b,q1O,q18,qR,e,qR,q1O,q5]
def t199 : Plan := .split [q1K,q5,qS,qR,q7,q7,q7,q7,q7,e,q1K,q7,q5,q2b,e,q7,q7,e,qR,e,q1e]
def t189 : Plan := .split [t190,t191,qM,q7,(.split [qS,q7,q7,q2b,e,q7,q7,q2a,e,q7,q5,e,q7,q7,q7,e]),q7,e,(.split [q1V,q7,q1O,e,q7,e,e]),t192,q2b,t193,t194,(.split [e,e,q7,q7,q1O,e,q2a]),q2F,q7,t195,q7,q2f,q7,q2b,q2b,q2f,q7,(layer 18 [(198325,q7),(320,q2b),(2,q5),(8192,qR)]),q7,q2a,(.split [e,q5,qS,qS,q7,q1O,q2b,q7,q1e]),t197,t198,q2b,t199,qN,(layer 11 [(971,q7),(16,q2b)])]
def t203 : Plan := .split [q7,q7,qR,qS,q1L,q1,qS,q1W,q7,e,e,e,q1V,e,e,qS,q5,q1I,qv,q1G]
def t204 : Plan := .split [q7,q7,q5,q5,q7,qU,qH,q7,qH,q1Y,q7,q7,e,q7,q7,e,q7,q7,q1H,e,q7,e,q7,q7,q1T,q7,q7,e,q7,qu]
def t206 : Plan := .split [q7,q7,qD,qE,q7,q7,q7,q7,e,q7,qU,qH,q2H,e,qF,q7,e,q7,q1H,qS,q7,q7,q2m,q7,q1s,q7,q7]
def t208 : Plan := .split [q7,q1V,q7,q7,qS,q1O,q7,qS,q7,qS,q7,q7,q7,q7,q7,q7,q5,e,q7,q7]
def t209 : Plan := .split [q7,q7,q7,qS,q5,q5,q1O,e,q2b,q1H,e,q1H,e,e,q2a,q1H,e,q1H]
def t210 : Plan := .split [q7,q7,qS,qS,q7,q1O,q2b,q7,e,e,e,e,q7]
def t211 : Plan := .split [qQ,q1K,qS,qS,e,q7,q18,q7,q7,qR,q7,q2a,q1H,e,q5,q2b,e,q2a,e,e]
def t212 : Plan := .split [e,e,q1H,q5,q1s,q5,e,q2a,q2a,q1H,qS,qR,e,q2e,e,e]
def t201 : Plan := .split [qn,t203,t204,(.split [q7,qR,q7,q7,q1H]),qV,q7,q1D,(layer 12 [(1138,q7),(768,q1H),(2052,qS)]),q7,q7,dK,dN,q1h,(.split [q2b,q1L,q7,q1H,e,q1H]),qH,t206,(.split [q7,q1,q7,e,e,q7,q1H]),qQ,(.split [e,qS,q7,q7,e,e,q1H,q10,q1H]),(.split [q1Y,q1Y,q7,q7,qU,qF,q1s]),t208,dG,q7,q7,(.split [q7,q2b,q2a,q7,qR,q7,e]),q7,t209,(.split [q7,q7,qS,qR,e,q1H,qR,q1H,q5]),t210,(.split [q7,qS]),(.split [q7,q7,e,e,e,q1O,q1O,e,q18,q1O,qR,e]),q2b,(.split [qU,e,q7,q1H]),(layer 9 [(229,q7),(8,q2b)]),(.split [q7,q7,e,e,q2b,q7,e,qR,e,q1K,e,e]),t211,(.split [q2H,qS,q7,q7,q1H,q1H]),qS,q7,(.split [e,q7,e,qV,qS,e,q7,q7,e,qS,q1L,qS,q7,qE,q18,q7,q7,q7,q7]),q7,(layer 17 [(36379,q7),(4,q5),(8192,q1s),(128,q1H)]),q7,q2e,(.split [e,q5,q1L]),(.split [q7,q7,q5,q7,q7,e,e,q1H,e,q7,q7,q2e,q7,e,q1s,e,q7,e]),q7,(layer 22 [(1070683,q7),(393344,qR),(10240,q2e),(4,q5)]),q7,t212,(.split [q2H,q5,q5,e,qS]),(.split [qU,q5,q5,e,q1L,q7,q7,e,qH,q2e,e,e]),q5,e,(.split [q2H,q5,q5,e,qS,q7,q7,e,e,qR,e])]
def t214 : Plan := .split [qU,q1I,qS,q1a,q1a,e,q1I,qH,e,e,q1I,q1b,q1I]
def t215 : Plan := .split [qU,q1s,qS,qH,qH,q1b,e,e,q1s,e,q1s,qH,q1s]
def t216 : Plan := .split [qU,qS,qH,q1a,e,q1a,q1a,q1a,qH,e,qH,q2m,q1y,e,e,q2n,e,e,e,e,q1B,q2c,e,q2J,e,e,e,q5]
def t217 : Plan := .split [qU,qS,qS,q2n,q1a,qE,q1a,q1a,q2n,q1a,e,q1s,q2n,e,q1I,q1s,q1s,q2n]
def t219 : Plan := .split [qU,qG,q1I,e,qS,q1a,q1a,q1I,q1a,q1b,e,e,q2J,q2n,q1O,q1Z,q1I,q1Z,q1b,q1Z,e,q1I,e,e,e,e,e,e,e,q16,e,q7]
def t213 : Plan := .split [q1a,q1a,(.split [qS,qH,e,q1b,e,qU,qU,qH,e,qU,qU]),q1a,(.split [qS,e,qU,qU,q1a,q1a,qU,qU,e,e,qU,e,qE,qU,qH,q1s,e]),(.split [qS,e,qH,qU,qU,qH,e,qH,qU,qU,e,qU,qU,qU,qU,q1s,qX,qU]),q1a,q1a,q1a,q1a,q1a,q1a,t214,q1a,q1a,q1a,q1a,q1a,t215,q1a,(.split [e,qS,q1y,q1a,e,q1a,e,e,q1y,q2m,q2n,e,e,e,qE,q1y,e,q2m,e]),t216,t217,(.split [qU,qS,e,qH,q1a,e,q1a,e,qH,e,qH,q2m,e,e,e,e,qU,e,q1y]),qN,q1Z,t219]
def t221 : Plan := .split [q7,qU,qU,q1a,qU,qU,e,qU,e,qU,e,qU,q2n,e,qU,qU,qE,qX,qH,q1s,qU]
def t222 : Plan := .split [qU,qS,qU,q1a,qU,q1a,qU,qU,qH,qU,qH,qU,e,qU,qU,qE,qH,q1s,qX,qU,qU]
def t220 : Plan := .split [q1,q7,q1r,(.split [qU,qS,qS,qH,q5,qU,qU,qH,qU,q2p,q1s,e]),(.split [e,qS,e,q7,q7,q7,q7,qU,qU,e,qe,qU,e,qE,qU,qH,e,e]),(.split [qU,qS,e,e,q7,q7,q7,e,q7,qU,qU,q5,qU,qU,q1s,qX,qU]),q1a,q1a,(.split [e,qS,qU,q1a,e,q1a,qU,qU,qX,e,e,qU,qU,e,e,e,e,qU,qE,qU,qH,e,qU]),t221,t222,(.split [q7,qU,e,e,qS,qE,qS,qE,qf,e,e,e,e,e,qS]),e,q2q,(.split [qU,qH,e,q1s,q1s]),(.split [qU,qU,e,q1s,e,e,q16,e]),e,qX,(.split [qU,qU,qS]),(layer 12 [(1557,qU),(416,q1s),(64,q2p)]),(u 3 3 qU),qH,qH,qH,qH,q2m,(layer 8 [(19,qU),(8,qH)]),(.split [qU,qU,qS,qE,e,q1s,q1s]),(.split [qU,qU,qS,e,q1s,qH,qU]),q2b,(.split [qU,qU,qG,e,q1O,q1O,e,e,e,e])]
def t226 : Plan := .split [q1V,q7,q7,q7,qv,q7,q1O,qv,qv,qv,q7,q7,q7,e,q7,q7,e,q7,q1O,e,q7,q7]
def t223 : Plan := .split [q1U,q1x,q1U,qv,q1X,q1U,q1U,(.split [qU,qv,q2j]),q1U,q2Z,(.split [qy,q2j,e,qv,e,q1X,q1s,qU,q1s,e,q1s,q2j,q1s]),q1U,qv,e,qv,(.split [qy,e,e,q7,e,q7,e,q1X,e,q2K,qU,q2K,q1H,e,e,q2K]),qe,(.split [e,e,q7,qv,q1s,e]),t226,qv,q2M,(.split [q7,qU,qU,qU,qU,qU,qU,qU,e,qE,e,q2p,e,q1s,q1O])]
def t256 : Plan := .split [qT,qR,qR,qR,qE,qR,qR,qi,qR,qE,qR,q1p,qR,qE,qR,qR,qR,q1E,qR,q1S,qR,qR,qR,qY,qR,qR,qR,qY,qR]
def t257 : Plan := .split [q7,qH,q7,q7,q7,q7,q2l,q7,q2l,q7,q7,qH,q7,q7,q1E,q1s,q1s,q1s,q7,q1s,e,q7,q7,q7,q1F,q1s,q7,q7,q7,q1a,q1s,q7]
def t261 : Plan := .split [q5,q1A,qS,q5,q7,q5,q7,q7,q7,q1Y,q5,q1Y,qU,qH,q5,q5,q5,q5,q5,qE,qR,q1s,e,qS,q1s,e,q1s,q5,q5,qu,q2n,qv]
def t263 : Plan := .split [qu,e,qR,q1S,qR,e,qR,q1R,e,qh,qR,q1E]
def t265 : Plan := .split [q2R,qE,qY,q1s,q2c,e,qY,q1s,q2c,q1o,q2c,qE,q2c,q1s]
def t266 : Plan := .split [q1S,q7,qD,qE,q1S,q7,qR,q7,q1s,q2j,qR,q1S,q5,e,qU,qH,qQ,qE,qR,q1s,qQ,q1S,q1S,qR,e,q1s,e,q7,q1S,q1e,q1y]
def t269 : Plan := .split [q7,q1F,q1s,q1E,e,q1E,qu,q1E,q1E,q1s,q1o,q1s,q1E,q1s,e,q1s,q1F,q1s]
def t270 : Plan := .split [q7,q1F,qT,qT,q1S,qu,q2P,q1o,q2R,q1S,q1F]
def t275 : Plan := .split [q7,q1S,q1d,qE,q1S,q1F,q1S,q1F,qR,e,q1R,q1S,qu,e,q1o,q2R,qR,e,q2c,q1S,q7]
def t276 : Plan := .split [qh,q1S,qE,q7,qR,e,q1S,qR,q1F,qE,qR,qR,qE,qY,qE,q6,q1G,q1S,q1S,e,q1S,e,q2R,q1S,q1S]
def t277 : Plan := .split [q1E,e,q1s,qH,q1H,qR,e,e,qR,q1E,q1H,q1s,qR,qR,q1s,q2c,q1s,e]
def t278 : Plan := .split [qU,e,qu,q2P,qE,q1S,qR,e,e,qR,qE,qR,q1s]
def t279 : Plan := .split [qU,e,q1o,(.split [e,e,e,qE,e,q1s,e]),qE,q1S,q1s,e,qH,q1o,q2g,e,qH,qE,q1S,q1s]
def t280 : Plan := .split [e,q5,e,qu,e,qR,q1e,qR,e,qR,q1e,q2b,q1e,q18,q1e,q1e,qR,q1e,e,e,q1e,e,e,q1e,qY,q1e,e,q1e,q1S]
def t281 : Plan := .split [q1A,q5,q1R,qu,e,qR,q1S,qR,q1K,qu,e,q1e,qR,e,qR,e,qR,e]
def t282 : Plan := .split [qU,q1o,qE,q1s,qH,q2c,qH,q2J,q1B,qE,q1y,q1y,q2c,q1y,e,q1s,q1y,e,q2n,q1y,q1y,q1y,e,q1s,q1S,e]
def t251 : Plan := .split [qh,qh,q1Y,(.split [q1F,qR,q1S,q1s,qH,e,qE,q1F,q1s]),qj,t256,q7,q1S,t257,q1E,q7,q1S,qH,(.split [q1F,qR,qR,qE,q1s,qR,qR,q1s,qR,qR,qR]),qH,(.split [q1F,qE,e]),t261,(.split [q2P,qE,q1S,qR,e,e,qR,q1s,e,qu,qE,qR,q1s]),qQ,t263,qN,t265,qH,(.split [q1o,qE,q1s,qR,qE,qR,q1s]),t266,(.split [q1S,qE,qR,q1s,qR,qR,q1s,e,q1R,qE,qR,q1s]),q1F,q1p,q1F,q1S,q1F,(.split [qH,qR,qR,qE,e,qR,qR,qR,q2g,qR,q2c,qR,e,qR,q1F,qE,qR,q2c,qR,qR]),q1F,q1S,t269,q1E,t270,(.split [q7,qR]),qu,(.split [qQ,qR,q1S,qR,e,q1S,e,q1g,qR,q1E,e,qR]),q2P,(.split [q5,qR,qE,qR,q1s,q1s,qR]),q1o,(.split [qH,qE,q1S,qR,e,e,qE,qR,e,qR]),q2P,(.split [qU,e,q1S,e,q1s,qH]),t275,(.split [q7,qE,q1S,qR,e,qE,qR,e,qR]),t276,q1S,q2O,q1S,(layer 24 [(7131730,qR),(128,q1E),(32,q1F),(1,q7),(2048,q1S),(8192,q2c)]),q1S,t277,(.split [e,qH,e,q2P,qR,e]),(.split [q7,q1s,qH,e,qR,q1F,qR,q1E,e,q1s,e,e,qR,e,q1s,q1s,q1s,q1s,e]),q1S,q2g,(.split [q2S,e,qE,e]),(layer 20 [(508418,q1s),(6224,qR),(4,q2j),(128,q1E),(1,q7),(32,q1F)]),q1S,t278,(.split [e,e,e,q1S,qH,q2R,q2c,e]),(.split [q5,e,qu,e,qE,q1S,qR,e,qR,qE,qR,q1s]),t279,t280,t281,t282,(.split [qU,q1o,qE,q1s,q1o,q1s,qH,qE,q2c,q1s]),q1U]
def s1 := mv rb 1604
def s11 := mv s1 3104
def s21 := mv s1 3360
def s40 := mv s1 3120
def s55 := mv s1 3376
def s64 := mv s1 3136
def s84 := mv s1 3152
def s93 := mv s1 2384
def s97 := mv s1 3408
def s98 := mv s1 3105
def s99 := mv s1 2337
def s110 := mv s1 3361
def s117 := mv s1 2097
def s118 := mv s1 3121
def s119 := mv s1 2353
def s122 := mv s1 3377
def s125 := mv s1 2113
def s127 := mv s1 3137
def s129 := mv s1 3153
def s130 := mv s1 2385
def s136 := mv s1 3409
def s145 := mv s1 3378
def s150 := mv s1 3138
def s151 := mv s1 3154
def s156 := mv s1 3410
def s163 := mv s1 3139
def s178 := mv s1 3411
def s184 := mv s1 3156
def s189 := mv s1 546
def s201 := mv s1 1570
def s213 := mv s1 563
def s220 := mv s1 1587
def s223 := mv s1 580
def s251 := mv s1 1621
set_option maxHeartbeats 1200000 in
theorem h11 : Safe ct 10 s11 := viaPlan t11
set_option maxHeartbeats 1200000 in
theorem h21 : Safe ct 10 s21 := viaPlan t21
set_option maxHeartbeats 1200000 in
theorem h40 : Safe ct 10 s40 := viaPlan t40
set_option maxHeartbeats 1200000 in
theorem h55 : Safe ct 10 s55 := viaPlan t55
set_option maxHeartbeats 1200000 in
theorem h64 : Safe ct 10 s64 := viaPlan t64
set_option maxHeartbeats 1200000 in
theorem h84 : Safe ct 10 s84 := viaPlan t84
set_option maxHeartbeats 1200000 in
theorem h93 : Safe ct 10 s93 := viaPlan t93
set_option maxHeartbeats 1200000 in
theorem h97 : Safe ct 10 s97 := viaPlan t97
set_option maxHeartbeats 1200000 in
theorem h98 : Safe ct 10 s98 := viaPlan t98
set_option maxHeartbeats 1200000 in
theorem h99 : Safe ct 10 s99 := viaPlan t99
set_option maxHeartbeats 1200000 in
theorem h110 : Safe ct 10 s110 := viaPlan t110
set_option maxHeartbeats 1200000 in
theorem h117 : Safe ct 10 s117 := viaPlan t117
set_option maxHeartbeats 1200000 in
theorem h118 : Safe ct 10 s118 := viaPlan t118
set_option maxHeartbeats 1200000 in
theorem h119 : Safe ct 10 s119 := viaPlan t119
set_option maxHeartbeats 1200000 in
theorem h122 : Safe ct 10 s122 := viaPlan t122
set_option maxHeartbeats 1200000 in
theorem h125 : Safe ct 10 s125 := viaPlan t125
set_option maxHeartbeats 1200000 in
theorem h127 : Safe ct 10 s127 := viaPlan t127
set_option maxHeartbeats 1200000 in
theorem h129 : Safe ct 10 s129 := viaPlan t129
set_option maxHeartbeats 1200000 in
theorem h130 : Safe ct 10 s130 := viaPlan t130
set_option maxHeartbeats 1200000 in
theorem h136 : Safe ct 10 s136 := viaPlan t136
set_option maxHeartbeats 1200000 in
theorem h145 : Safe ct 10 s145 := viaPlan t145
set_option maxHeartbeats 1200000 in
theorem h150 : Safe ct 10 s150 := viaPlan t150
set_option maxHeartbeats 1200000 in
theorem h151 : Safe ct 10 s151 := viaPlan t151
set_option maxHeartbeats 1200000 in
theorem h156 : Safe ct 10 s156 := viaPlan t156
set_option maxHeartbeats 1200000 in
theorem h163 : Safe ct 10 s163 := viaPlan t163
set_option maxHeartbeats 1200000 in
theorem h178 : Safe ct 10 s178 := viaPlan t178
set_option maxHeartbeats 1200000 in
theorem h184 : Safe ct 10 s184 := viaPlan t184
set_option maxHeartbeats 1200000 in
theorem h189 : Safe ct 10 s189 := viaPlan t189
set_option maxHeartbeats 1200000 in
theorem h201 : Safe ct 10 s201 := viaPlan t201
set_option maxHeartbeats 1200000 in
theorem h213 : Safe ct 10 s213 := viaPlan t213
set_option maxHeartbeats 1200000 in
theorem h220 : Safe ct 10 s220 := viaPlan t220
set_option maxHeartbeats 1200000 in
theorem h223 : Safe ct 10 s223 := viaPlan t223
set_option maxHeartbeats 1200000 in
theorem h251 : Safe ct 10 s251 := viaPlan t251
set_option maxHeartbeats 1200000 in
theorem h1 : Safe ct 11 s1 := branch (group [qV] (one h11 (group [qW] (one h21 (group [ql] (one h40 (group [ql] (one h55 (group [qD] (one h64 (group [qI] (one h84 (one h93 (one h97 (group [q2Z] (one h98 (one h99 (one h110 (one h117 (one h118 (one h119 (one h122 (one h125 (one h127 (group [q2Z] (one h129 (one h130 (one h136 (group [q1h] (one h145 (one h150 (one h151 (one h156 (one h163 (group [qN] (one h178 (one h184 (one h189 (one h201 (one h213 (one h220 (one h223 (group [q2o] (one h251 done))))))))))))))))))))))))))))))))))))))))))))
end A.Pivot.R24
namespace A.Pivot
set_option maxRecDepth 100000 in
theorem part24 : FrontPlan.Safe ct 11 (rk.getD 24 blank) := R24.h1
end A.Pivot
namespace A.Pivot
open A
open FrontPlan
theorem after24 : SafeList ct 11 (rk.drop 24) := one part24 (done)
theorem after23 : SafeList ct 11 (rk.drop 23) := one part23 (after24)
theorem after22 : SafeList ct 11 (rk.drop 22) := one part22 (after23)
theorem after21 : SafeList ct 11 (rk.drop 21) := one part21 (after22)
theorem after20 : SafeList ct 11 (rk.drop 20) := one part20 (after21)
theorem after19 : SafeList ct 11 (rk.drop 19) := one part19 (after20)
theorem after18 : SafeList ct 11 (rk.drop 18) := one part18 (after19)
theorem after17 : SafeList ct 11 (rk.drop 17) := one part17 (after18)
theorem after16 : SafeList ct 11 (rk.drop 16) := one part16 (after17)
theorem after15 : SafeList ct 11 (rk.drop 15) := one part15 (after16)
theorem after14 : SafeList ct 11 (rk.drop 14) := one part14 (after15)
theorem after13 : SafeList ct 11 (rk.drop 13) := one part13 (after14)
theorem after12 : SafeList ct 11 (rk.drop 12) := one part12 (after13)
theorem after11 : SafeList ct 11 (rk.drop 11) := one part11 (after12)
theorem after10 : SafeList ct 11 (rk.drop 10) := one part10 (after11)
theorem after9 : SafeList ct 11 (rk.drop 9) := one part9 (after10)
theorem after8 : SafeList ct 11 (rk.drop 8) := one part8 (after9)
theorem after7 : SafeList ct 11 (rk.drop 7) := one part7 (after8)
theorem after6 : SafeList ct 11 (rk.drop 6) := one part6 (after7)
theorem after5 : SafeList ct 11 (rk.drop 5) := one part5 (after6)
theorem after4 : SafeList ct 11 (rk.drop 4) := one part4 (after5)
theorem after3 : SafeList ct 11 (rk.drop 3) := one part3 (after4)
theorem after2 : SafeList ct 11 (rk.drop 2) := one part2 (after3)
theorem after1 : SafeList ct 11 (rk.drop 1) := one part1 (after2)
theorem after0 : SafeList ct 11 (rk.drop 0) := one part0 (after1)
set_option maxRecDepth 100000 in
theorem node : Bank.SubRefute INP_ALL 17361641481138401520 12 := by
  apply @rootsBound ct 12 [rb]
  · intro s hs; have eq : s = rb := List.mem_singleton.mp hs; subst s
    exact childSafe after0 (by decide +kernel)
  · exact (ball_cons F930 (ball_cons F931 (ball_cons F932 (ball_cons F933 (ball_cons F934 (ball_cons F935 (ball_cons F936 (ball_cons F937 (ball_cons F938 (ball_cons F939 (ball_cons F940 (ball_cons F941 (ball_cons F942 (ball_cons F943 (ball_cons F944 (ball_cons F945 (ball_cons F946 (ball_cons F947 (ball_cons F948 (ball_cons F949 (ball_cons F950 (ball_cons F951 (ball_cons F952 ball_nil)))))))))))))))))))))))
  all_goals decide +kernel
end A.Pivot
namespace A
def lastCut : List Supports.Claim := [⟨17361641481138401520,INP_ALL,12⟩]
set_option maxRecDepth 100000 in
def lastTree : Tree.Plan := (.branch (.bad 0 1) (.branch (.bad 8 10) (.branch (.bad 23 19) (.branch (.bad 2 10) (.branch (.bad 8 24) (.branch (.bad 0 32) (.cut 0)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem full13 : SubRefute CELL_FULL 13 := Tree.close (p:=lastTree) (cuts:=lastCut) (ball_cons Pivot.node ball_nil) (by decide +kernel) (by decide +kernel)
theorem cost14 {k : ℕ} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12655339255444607317 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) k) : 14 ≤ k := by
  obtain ⟨C,hf,hs,hr⟩ := h
  exact (lower full13 C hf hr).trans hs
end A
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.and, [2, 4]⟩,
  ⟨.not, [6]⟩,
  ⟨.or, [1, 4]⟩,
  ⟨.and, [3, 8]⟩,
  ⟨.or, [5, 9]⟩,
  ⟨.or, [0, 10]⟩,
  ⟨.not, [11]⟩,
  ⟨.or, [0, 7]⟩,
  ⟨.or, [1, 5]⟩,
  ⟨.and, [5, 9]⟩,
  ⟨.or, [6, 15]⟩,
  ⟨.and, [14, 16]⟩,
  ⟨.and, [13, 17]⟩,
  ⟨.or, [12, 18]⟩], 19⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem upper : HasCircuitSize 6
    (fun x : Fin 6 → Bool => (12655339255444607317 : ℕ).testBit (tableIndex x)) 14 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst g <;> simp
  · decide +kernel
end PEqualNP.Outside.V_meta_127874__k14_aux

theorem PEqualNP.Outside.V_meta_127874__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12655339255444607317 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12655339255444607317 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_127874__k14_aux.upper, fun _ h => PEqualNP.Outside.V_meta_127874__k14_aux.A.cost14 h⟩
