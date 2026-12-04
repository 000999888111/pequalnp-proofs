import PEqualNP.Defs
import PEqualNP.Defs.NotBracket
namespace PEqualNP.Outside.V_meta_125147__k14_aux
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
def TARGET_FULL : ℕ := 11496367374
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
lemma hGOAL_eq : enc (allCells.map (fun p => (11496367374 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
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
def cases935:List Nat:=[2011, 2015, 2031, 2039, 2043, 2045, 2046, 2047, 3035, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3547, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3803, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3931, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3995, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4059, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈cases935,root a):SubRefute CELL_FULL 13 :=
 subRefute_of_all (coverTop (masks:=cases935) (by decide +kernel) ha)
theorem refute_core (main_refute:SubRefute CELL_FULL 13) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (11496367374 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
      (11496367374 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125147__k14_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125147__k14_aux
namespace PEqualNP.Outside.V_meta_125147__k14_aux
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
def Y (j:Nat):Nat:=11496367374+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& CELL_FULL=TARGET_FULL) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [hCELL_def,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=11496367374 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=11496367374+68719476736*j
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
end PEqualNP.Outside.V_meta_125147__k14_aux
namespace PEqualNP.Outside.V_meta_125147__k14_aux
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
end PEqualNP.Outside.V_meta_125147__k14_aux
namespace PEqualNP.Outside.V_meta_125147__k14_aux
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
end PEqualNP.Outside.V_meta_125147__k14_aux
namespace PEqualNP.Outside.V_meta_125147__k14_aux
section
variable {Q:Nat}
theorem prove_rootFreeExactVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : checkNodeSV Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFromV Q p.1 A (p.2 - 1))
    (hOne : (!okRoot m60 guard binit K (mkInpwA M target lanes A) ||
      !vetoF f M target ngoal m60 guard K 0 (Nat.sub binit (sumC (mkInpwA M target lanes A))) (mkInpwA M target lanes A)) = true) :
    RootFreeV Q M A K A := by
  apply prove_rootFreeVX safe (checkNodeA_mkV hchk) hL
  rw [List.all_eq_true]
  intro s hs
  obtain ⟨l, hl_filt, rfl⟩ := List.mem_map.mp hs
  obtain ⟨hl_sub, hl_cond⟩ := List.mem_filter.mp hl_filt
  have hl_s : l.Sublist (mkInpwA M target lanes A) := List.mem_sublists.mp hl_sub
  obtain ⟨hreq, hok⟩ := Bool.and_eq_true _ _ |>.mp hl_cond
  have hsub_len : (mkInpwA M target lanes A).length ≤ l.length := by
    have hnd : ((mkInpwA M target lanes A).map W.tt).Nodup := by
      rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
    have hfs : ((mkInpwA M target lanes A).map W.tt).toFinset ⊆ (l.map W.tt).toFinset := by
      intro tt htt
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp htt)
      obtain ⟨x, hx, hxe, _, _⟩ := mem_mkInpwA hw
      have hmem := List.contains_iff_mem.mp (List.all_eq_true.mp hreq x hx)
      subst hxe
      simpa [mkW, land_eq] using List.mem_toFinset.mpr hmem
    have hc := Finset.card_le_card hfs
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at hc
    have h2 : (l.map W.tt).toFinset.card ≤ l.length := by
      simpa [List.length_map] using List.toFinset_card_le (l.map W.tt)
    omega
  have hleq : l = mkInpwA M target lanes A := hl_s.eq_of_length (Nat.le_antisymm hl_s.length_le hsub_len)
  subst hleq
  simpa [hok] using hOne
end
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
end PEqualNP.Outside.V_meta_125147__k14_aux
namespace PEqualNP.Outside.V_meta_125147__k14_aux
lemma u0 : V 4095 805 [15,3840,273,546,1092] 6 := prove_submatASV (Q:=805) (M:=4095) (A:=[15,3840,273,546,1092]) (K:=6) (target:=805) (ngoal:=3290) (m60:=34359738367) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u1 : V 24311 3141 [31,31744,1057,2114,4228,8456] 6 := vtr 0x24824714524638c30b30938a384 (by decide +kernel) u0
lemma u2 : V 32767 11333 [31,31744,1057,2114,4228,8456] 7 := prove_submatASV (Q:=11333) (M:=32767) (A:=[31,31744,1057,2114,4228,8456]) (K:=7) (target:=11333) (ngoal:=21434) (m60:=18014398509481983) (guard:=32) (binit:=32) (lanes:=[(24311,7)]) (by decide +kernel) (bc u1 ball_nil) (by decide +kernel)
lemma u3 : V 257982 90378 [63,258048,4161,8322,16644,33288,66576] 7 := vtr 0x2ca2892c82c62872c52c42c30412c244f40e3cd40b44c (by decide +kernel) u2
lemma u4 : V 4095 1618 [15,3840,273,546,1092] 7 := prove_submatASV (Q:=1618) (M:=4095) (A:=[15,3840,273,546,1092]) (K:=7) (target:=1618) (ngoal:=2477) (m60:=34359738367) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u5 : V 162279 24898 [63,258048,4161,8322,16644,33288,66576] 7 := vtr 0x2c82c61852072c444c34a30938b (by decide +kernel) u4
lemma u6 : V 4095 564 [15,3840,273,546,1092] 6 := prove_submatASV (Q:=564) (M:=4095) (A:=[15,3840,273,546,1092]) (K:=6) (target:=564) (ngoal:=3531) (m60:=4294967295) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u7 : V 24311 2148 [31,31744,1057,2114,4228,8456] 6 := vtr 0x24824714524638c30b30938a384 (by decide +kernel) u6
lemma u8 : V 4095 1042 [15,3840,273,546,1092] 6 := prove_submatASV (Q:=1042) (M:=4095) (A:=[15,3840,273,546,1092]) (K:=6) (target:=1042) (ngoal:=3053) (m60:=134217727) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u9 : V 30653 8228 [31,31744,1057,2114,4228,8456] 6 := vtr 0x24820724624524424324238c34b30a349 (by decide +kernel) u8
lemma u10 : V 511 152 [7,448,73,146] 4 := prove_submatASV (Q:=152) (M:=511) (A:=[7,448,73,146]) (K:=4) (target:=152) (ngoal:=359) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u11 : V 3003 560 [15,3840,273,546,1092] 4 := vtr 0x1c61041c51c32c92c7248 (by decide +kernel) u10
lemma u12 : V 4095 1584 [15,3840,273,546,1092] 6 := prove_submatASV (Q:=1584) (M:=4095) (A:=[15,3840,273,546,1092]) (K:=6) (target:=1584) (ngoal:=2511) (m60:=4294967295) (guard:=32) (binit:=33) (lanes:=[(3003,5)]) (by decide +kernel) (bc u11 ball_nil) (by decide +kernel)
lemma u13 : V 28539 10336 [31,31744,1057,2114,4228,8456] 6 := vtr 0x24820714520620420338c34b34938a (by decide +kernel) u12
lemma u14 : V 32767 10340 [31,31744,1057,2114,4228,8456] 8 := prove_submatASV (Q:=10340) (M:=32767) (A:=[31,31744,1057,2114,4228,8456]) (K:=8) (target:=10340) (ngoal:=22427) (m60:=1125899906842623) (guard:=133152) (binit:=137313) (lanes:=[(24311,7),(30653,7),(28539,7)]) (by decide +kernel) (bc u7 (bc u9 (bc u13 ball_nil))) (by decide +kernel)
lemma u15 : V 253821 82248 [63,258048,4161,8322,16644,33288,66576] 8 := vtr 0x2ca2892c818628728528428328244f40e3cd3cb44c (by decide +kernel) u14
lemma u16 : V 15 6 [3,5,10] 3 := prove_submatASV (Q:=6) (M:=15) (A:=[3,5,10]) (K:=3) (target:=6) (ngoal:=9) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u17 : V 51 18 [15,3840,273,546,1092,2184] 3 := vtr 0x144103 (by decide +kernel) u16
lemma u18 : V 85 20 [15,3840,273,546,1092,2184] 3 := vtr 0x184103102 (by decide +kernel) u16
lemma u19 : V 2448 2064 [15,3840,273,546,1092,2184] 3 := vtr 0x1c41032c2201 (by decide +kernel) u16
lemma u20 : V 27 10 [7,448,73,146,292] 3 := vtr 0x104103 (by decide +kernel) u16
lemma u21 : V 216 136 [7,448,73,146,292] 3 := vtr 0x1041031c2181 (by decide +kernel) u16
lemma u22 : V 45 12 [7,448,73,146,292] 3 := vtr 0x144143142 (by decide +kernel) u16
lemma u23 : V 511 142 [7,448,73,146,292] 6 := prove_submatASV (Q:=142) (M:=511) (A:=[7,448,73,146,292]) (K:=6) (target:=142) (ngoal:=369) (m60:=1048575) (guard:=133152) (binit:=141474) (lanes:=[(27,4),(216,4),(45,4)]) (by decide +kernel) (bc u20 (bc u21 (bc u22 ball_nil))) (by decide +kernel)
lemma u24 : V 1911 534 [15,3840,273,546,1092,2184] 6 := vtr 0x186185184289248287 (by decide +kernel) u23
lemma u25 : V 3003 2578 [15,3840,273,546,1092,2184] 6 := vtr 0x1c61c51c41c90480072c3242241 (by decide +kernel) u23
def trbase26:TreeB:=(.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (816,3,[272,768])) (.leaf (85,3,[5,17]))) (.branch 120 (.leaf (2448,3,[272,2304])) (.leaf (816,3,[544,768])))) (.branch 240 (.branch 200 (.leaf (2448,3,[144,272])) (.leaf (3084,3,[1028,3072]))) (.branch 280 (.leaf (3084,3,[12,2056])) (.branch 320 (.leaf (85,3,[17,80])) (.leaf (3549,6,[13,273,2184,3328])))))) (.branch 520 (.branch 440 (.branch 400 (.leaf (3626,3,[32,546,2058,3584])) (.leaf (819,5,[3,51,273,546]))) (.branch 480 (.leaf (3549,6,[13,273,1092,3328])) (.leaf (2331,4,[11,273,2056,2304])))) (.branch 600 (.branch 560 (.leaf (3630,4,[14,546,1028,2056,3584])) (.leaf (2448,3,[2176,2304]))) (.branch 640 (.leaf (2875,5,[273,546,2059,2816,2827])) (.branch 680 (.leaf (3548,5,[12,272,2184,3328])) (.leaf (3293,5,[13,17,1092,3072])))))))
lemma okbase26:treeOK 4095 2582 trbase26=true:=by decide +kernel
lemma u26 : V 4095 2582 [15,3840,273,546,1092,2184] 8 := prove_submatASVX (Q:=2582) (M:=4095) (A:=[15,3840,273,546,1092,2184]) (K:=8) (target:=2582) (ngoal:=1513) (m60:=34359738367) (guard:=545392672) (binit:=562448676) (lanes:=[(51,4),(85,4),(2448,4),(1911,7),(3003,7)]) (speedPick (marker5 trbase26) okbase26) (by decide +kernel) (bc u17 (bc u18 (bc u19 (bc u24 (bc u25 ball_nil))))) (by decide +kernel)
lemma u27 : V 112347 73802 [63,258048,4161,8322,16644,33288,66576] 8 := vtr 0x28824728624524424340c3cb34a309 (by decide +kernel) u26
def trbase28:TreeB:=(.branch 960 (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (204962,3,[128,8322,65570,204800])) (.branch 80 (.leaf (156066,4,[34,384,8322,16674,155648])) (.leaf (70720,3,[4160,69632])))) (.branch 160 (.leaf (195,3,[3,65])) (.branch 200 (.leaf (156038,4,[6,384,8322,16644,155648])) (.leaf (162279,6,[39,4161,8322,16644,159744]))))) (.branch 360 (.branch 280 (.leaf (157958,4,[6,10498,16644,155648])) (.branch 320 (.leaf (158118,5,[38,2470,8322,16644])) (.leaf (585,3,[9,65])))) (.branch 400 (.leaf (191406,5,[46,8322,16644,188936])) (.branch 440 (.leaf (69697,3,[65537,69632])) (.leaf (12480,3,[4160,12288])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (162279,6,[39,4161,8322,20839,159744])) (.branch 560 (.leaf (188846,6,[46,8322,16644,32776,188416])) (.leaf (157984,3,[10496,16672,155648,155680])))) (.branch 640 (.leaf (178923,6,[43,2275,4161,8322,176128])) (.branch 680 (.leaf (22860,4,[12,2368,4172,16644,20488])) (.leaf (2535,5,[39,130,260,2470]))))) (.branch 840 (.branch 760 (.leaf (147524,3,[4,16388,147456])) (.branch 800 (.leaf (390,3,[6,260])) (.leaf (220480,5,[4160,66560,83200,217088])))) (.branch 880 (.leaf (162240,5,[4160,8320,145600,159744])) (.branch 920 (.leaf (212211,6,[51,8322,66611,70771,208896])) (.leaf (162279,5,[39,2535,8322,16644,159847]))))))) (.branch 1440 (.branch 1200 (.branch 1080 (.branch 1000 (.leaf (212211,6,[8322,66611,208896,208961])) (.branch 1040 (.leaf (212211,6,[51,4211,8322,66611,208896])) (.leaf (162275,7,[35,4161,8322,16675,159744])))) (.branch 1120 (.leaf (215364,4,[2368,16644,65540,212992,213060])) (.branch 1160 (.leaf (4200,3,[40,4096,4104])) (.leaf (221574,5,[384,8322,16644,65542,221184]))))) (.branch 1320 (.branch 1240 (.leaf (224694,6,[54,8322,16644,69046,221184])) (.branch 1280 (.leaf (162279,7,[39,4161,12483,16644,159744])) (.leaf (162279,5,[2496,4199,8322,16644,159744])))) (.branch 1360 (.leaf (212211,6,[51,4161,8322,145600,208896])) (.branch 1400 (.leaf (145635,5,[35,2275,4195,8322])) (.leaf (178923,7,[43,4161,8322,37449,176128])))))) (.branch 1680 (.branch 1560 (.branch 1480 (.leaf (223492,4,[10496,16644,65540,221184,221188])) (.branch 1520 (.leaf (6249,4,[41,2145,4137,4161])) (.leaf (88388,4,[2368,4164,16644,65540,86016])))) (.branch 1600 (.leaf (212211,5,[4147,4211,8322,66576,208947])) (.branch 1640 (.leaf (162279,6,[39,4199,8322,16679,159744])) (.leaf (224694,5,[54,8322,16694,69046,221184]))))) (.branch 1800 (.branch 1720 (.leaf (212163,6,[3267,4161,8322,66563,208896])) (.branch 1760 (.leaf (157958,4,[6,2304,10498,16644,155648])) (.leaf (191406,5,[46,8322,16644,188936,188974])))) (.branch 1840 (.leaf (191406,7,[8322,16644,33288,188416,188462])) (.branch 1880 (.leaf (158182,6,[38,8322,16644,155648,155750])) (.leaf (149856,3,[2368,16672,147456,147552]))))))))
lemma okbase28:treeOK 262143 90442 trbase28=true:=by decide +kernel
lemma u28 : V 262143 90442 [63,258048,4161,8322,16644,33288,66576] 10 := prove_submatASVX (Q:=90442) (M:=262143) (A:=[63,258048,4161,8322,16644,33288,66576]) (K:=10) (target:=90442) (ngoal:=171701) (m60:=151115727451828646838271) (guard:=8521760) (binit:=8788130) (lanes:=[(257982,8),(162279,8),(253821,9),(112347,9)]) (speedPick (marker5 trbase28) okbase28) (by decide +kernel) (bc u3 (bc u5 (bc u15 (bc u27 ball_nil)))) (by decide +kernel)
lemma u29 : V 1512868933504 738239744 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] 10 := vtr 0x98c44b40a3883473c99469854443c2381403a1275171068e64d6cf (by decide +kernel) u28
lemma cut0 : Cut 5 0 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=1512868933504) (k:=10) (by decide +kernel) u29
lemma u30 : V 511 141 [7,448,73,146] 5 := prove_submatASV (Q:=141) (M:=511) (A:=[7,448,73,146]) (K:=5) (target:=141) (ngoal:=370) (m60:=1048575) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u31 : V 3549 1049 [15,3840,273,546,1092] 5 := vtr 0x1c61851842c92882c72c32c2 (by decide +kernel) u30
lemma u32 : V 4095 1563 [15,3840,273,546,1092] 6 := prove_submatASV (Q:=1563) (M:=4095) (A:=[15,3840,273,546,1092]) (K:=6) (target:=1563) (ngoal:=2532) (m60:=68719476735) (guard:=32) (binit:=32) (lanes:=[(3549,6)]) (by decide +kernel) (bc u31 ball_nil) (by decide +kernel)
lemma u33 : V 912411 328723 [31,992,1015808,33825,67650,135300,270600] 6 := vtr 0x3883472c62854cc48b40a3c9484483 (by decide +kernel) u32
lemma u34 : V 777952 201792 [31,992,1015808,33825,67650,135300,270600] 7 := vtr 0x3882c62853072443022c13834cc40a3c944b (by decide +kernel) u4
lemma u35 : V 56589 16649 [15,240,61440,4369,8738,17476] 5 := vtr 0x2c62852043c93883073c33c2 (by decide +kernel) u30
lemma u36 : V 30576 24864 [15,240,61440,4369,8738,17476] 6 := vtr 0x286245204189288247383342301 (by decide +kernel) u23
lemma u37 : V 4095 1549 [7,56,3584,585,1170] 6 := prove_submatASV (Q:=1549) (M:=4095) (A:=[7,56,3584,585,1170]) (K:=6) (target:=1549) (ngoal:=2546) (m60:=34359738367) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u38 : V 61166 24618 [15,240,61440,4369,8738,17476] 6 := vtr 0x2c91c63cc0c328818538b0c224738434a381 (by decide +kernel) u37
lemma u39 : V 65535 24875 [15,240,61440,4369,8738,17476] 8 := prove_submatASV (Q:=24875) (M:=65535) (A:=[15,240,61440,4369,8738,17476]) (K:=8) (target:=24875) (ngoal:=40660) (m60:=9223372036854775807) (guard:=133152) (binit:=137314) (lanes:=[(56589,6),(30576,7),(61166,7)]) (by decide +kernel) (bc u35 (bc u36 (bc u38 ball_nil))) (by decide +kernel)
lemma u40 : V 913275 328787 [31,992,1015808,33825,67650,135300,270600] 8 := vtr 0x38c34b38a3493883473463454d048f40e4cd404403 (by decide +kernel) u39
lemma u41 : V 4039 1093 [7,56,3584,585,1170] 5 := vtr 0x2061c51842c9288247 (by decide +kernel) u30
lemma u42 : V 4095 1093 [7,56,3584,585,1170] 6 := prove_submatASV (Q:=1093) (M:=4095) (A:=[7,56,3584,585,1170]) (K:=6) (target:=1093) (ngoal:=3002) (m60:=4294967295) (guard:=32) (binit:=32) (lanes:=[(4039,6)]) (by decide +kernel) (bc u41 ball_nil) (by decide +kernel)
lemma u43 : V 56797 16649 [15,240,61440,4369,8738,17476] 6 := vtr 0x2c91c63cc0c328818538b0c23c73c430a (by decide +kernel) u42
lemma u44 : V 4095 1595 [15,3840,273,546,1092] 6 := prove_submatASV (Q:=1595) (M:=4095) (A:=[15,3840,273,546,1092]) (K:=6) (target:=1595) (ngoal:=2500) (m60:=34359738367) (guard:=32) (binit:=32) (lanes:=[(3549,6)]) (by decide +kernel) (bc u31 ball_nil) (by decide +kernel)
lemma u45 : V 65295 25355 [15,240,61440,4369,8738,17476] 6 := vtr 0x2c82872052463cc38b30934a (by decide +kernel) u44
def trbase46:TreeB:=(.branch 160 (.branch 80 (.branch 40 (.leaf (15136,4,[4352,8736,12288,12320])) (.leaf (43808,4,[32,8736,40960,41216]))) (.branch 120 (.leaf (65520,6,[4368,8736,17648,61440])) (.leaf (15136,4,[32,4352,8736,12288])))) (.branch 240 (.branch 200 (.leaf (65280,5,[4352,17408,26112,61440])) (.leaf (21760,3,[17408,20480]))) (.branch 280 (.leaf (43808,4,[8736,40992,41216])) (.branch 320 (.leaf (49164,3,[16388,49152])) (.leaf (56589,5,[13,3341,4353,17412]))))))
lemma okbase46:treeOK 65535 25355 trbase46=true:=by decide +kernel
lemma u46 : V 65535 25355 [15,240,61440,4369,8738,17476] 8 := prove_submatASVX (Q:=25355) (M:=65535) (A:=[15,240,61440,4369,8738,17476]) (K:=8) (target:=25355) (ngoal:=40180) (m60:=9223372036854775807) (guard:=2080) (binit:=2145) (lanes:=[(56797,7),(65295,7)]) (speedPick (marker5 trbase46) okbase46) (by decide +kernel) (bc u43 (bc u45 ball_nil)) (by decide +kernel)
lemma u47 : V 980925 398357 [31,992,1015808,33825,67650,135300,270600] 8 := vtr 0x38c34b34930a3083471453064d048f4cd44e4c44c34c2 (by decide +kernel) u46
lemma u48 : V 56797 20505 [15,240,61440,4369,8738,17476] 6 := vtr 0x2c91c63cc0c328818538b0c23c73c430a (by decide +kernel) u37
lemma u49 : V 65520 29200 [15,240,61440,4369,8738,17476] 6 := vtr 0x2c928624318518b1823c738430a341 (by decide +kernel) u37
def trbase50:TreeB:=(.branch 240 (.branch 120 (.branch 40 (.leaf (39321,4,[144,153,4369,36864])) (.branch 80 (.leaf (54544,3,[256,4368,17424,53248])) (.leaf (65280,4,[4352,17408,26112,61440])))) (.branch 160 (.leaf (56797,5,[4369,17620,17629,53248])) (.branch 200 (.leaf (56589,4,[4353,17412,17421,53248])) (.leaf (56797,6,[208,221,4369,17476,53248]))))) (.branch 360 (.branch 280 (.leaf (56797,5,[4369,17485,17620,53248])) (.branch 320 (.leaf (48048,5,[176,2992,4368,8736])) (.leaf (54544,3,[4368,17424,37120,53248])))) (.branch 400 (.leaf (65520,6,[4368,8736,17472,17648,61440])) (.branch 440 (.leaf (4080,5,[240,544,1088,1360])) (.leaf (816,3,[48,544]))))))
lemma okbase50:treeOK 65535 29211 trbase50=true:=by decide +kernel
lemma u50 : V 65535 29211 [15,240,61440,4369,8738,17476] 8 := prove_submatASVX (Q:=29211) (M:=65535) (A:=[15,240,61440,4369,8738,17476]) (K:=8) (target:=29211) (ngoal:=36324) (m60:=18446744073709551615) (guard:=2080) (binit:=2145) (lanes:=[(56797,7),(65520,7)]) (speedPick (marker5 trbase50) okbase50) (by decide +kernel) (bc u48 (bc u49 ball_nil)) (by decide +kernel)
lemma u51 : V 1014750 462934 [31,992,1015808,33825,67650,135300,270600] 8 := vtr 0x38c34b38930a3083873853063843830413824d048f40d44e (by decide +kernel) u50
def trbase52:TreeB:=(.branch 720 (.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (862272,3,[2048,67648,270400,851968])) (.leaf (786456,3,[262152,786432]))) (.branch 120 (.leaf (1014720,4,[960,22528,67648,406464,983040])) (.leaf (868928,3,[576,81984,262720,851968])))) (.branch 240 (.branch 200 (.leaf (295968,3,[262176,294912])) (.leaf (324608,3,[21504,274432,294912,304128]))) (.branch 280 (.leaf (854042,5,[26,2074,67586,262152])) (.branch 320 (.leaf (786456,3,[24,262152])) (.leaf (312344,5,[33792,262152,262168,294912])))))) (.branch 520 (.branch 440 (.branch 400 (.leaf (913248,6,[864,67648,271200,304992,884736])) (.leaf (880507,6,[864,1083,67650,270600,851968]))) (.branch 480 (.leaf (979997,6,[33793,135197,270344,950272])) (.leaf (912480,6,[33824,67648,270432,884736,885792])))) (.branch 600 (.branch 560 (.leaf (6336,3,[192,4224])) (.leaf (980896,4,[21504,34720,135296,271264,950272]))) (.branch 640 (.leaf (959496,5,[33800,164872,270344,950272])) (.branch 680 (.leaf (913248,5,[19456,33824,67648,271200,884736])) (.leaf (880640,3,[86016,274432,851968,860160]))))))) (.branch 1080 (.branch 880 (.branch 800 (.branch 760 (.leaf (913248,6,[864,33824,67648,270592,884736])) (.leaf (980896,4,[21504,33824,136096,271264,950272]))) (.branch 840 (.leaf (913248,6,[34656,67648,271200,884736])) (.leaf (101376,3,[33792,98304])))) (.branch 960 (.branch 920 (.leaf (844825,5,[25,270344,819200,820225])) (.leaf (1014720,4,[88128,135296,271296,983040,992192]))) (.branch 1000 (.leaf (844825,4,[270344,811008,819200])) (.branch 1040 (.leaf (912480,6,[27744,33824,67648,270432,884736])) (.leaf (24288,5,[736,2112,4224,23232])))))) (.branch 1240 (.branch 1160 (.branch 1120 (.leaf (777952,6,[736,33824,67648,135296,753664])) (.leaf (912411,6,[33819,101403,270344,884736]))) (.branch 1200 (.leaf (642067,5,[33793,67586,622592,642048])) (.leaf (979968,5,[33792,270336,405504,950272])))) (.branch 1320 (.branch 1280 (.leaf (304128,3,[33792,294912,303104])) (.leaf (913248,6,[33824,67648,642048,884736]))) (.branch 1360 (.leaf (777824,7,[608,33824,67648,135776,753664])) (.branch 1400 (.leaf (939136,4,[21504,135296,262272,917504,918656])) (.leaf (870744,6,[24,18456,67648,262408,851968]))))))))
lemma okbase52:treeOK 1048575 463959 trbase52=true:=by decide +kernel
lemma u52 : V 1048575 463959 [31,992,1015808,33825,67650,135300,270600] 10 := prove_submatASVX (Q:=463959) (M:=1048575) (A:=[31,992,1015808,33825,67650,135300,270600]) (K:=10) (target:=463959) (ngoal:=584616) (m60:=1267650600228229401496703205375) (guard:=545392672) (binit:=562436259) (lanes:=[(912411,7),(777952,8),(913275,9),(980925,9),(1014750,9)]) (speedPick (marker5 trbase52) okbase52) (by decide +kernel) (bc u33 (bc u34 (bc u40 (bc u47 (bc u51 ball_nil))))) (by decide +kernel)
lemma u53 : V 1581319908270 69457715470 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] 10 := vtr 0x98f44e98c44b3cd94a9899871c6948a147536916506d2905944082081943 (by decide +kernel) u52
lemma cut1 : Cut 5 1 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=1581319908270) (k:=10) (by decide +kernel) u53
lemma u54 : V 15 6 [3,5] 3 := prove_submatASV (Q:=6) (M:=15) (A:=[3,5]) (K:=3) (target:=6) (ngoal:=9) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u55 : V 45 12 [7,448,73,146] 3 := vtr 0x144143142 (by decide +kernel) u54
lemma u56 : V 511 140 [7,448,73,146] 7 := prove_submatASV (Q:=140) (M:=511) (A:=[7,448,73,146]) (K:=7) (target:=140) (ngoal:=371) (m60:=262143) (guard:=32) (binit:=35) (lanes:=[(45,4)]) (by decide +kernel) (bc u55 ball_nil) (by decide +kernel)
lemma u57 : V 1512399054976 137975832576 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] 7 := vtr 0x9864453449432c21c1a09748647 (by decide +kernel) u56
lemma cut2 : Cut 5 2 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=1512399054976) (k:=7) (by decide +kernel) u57
lemma cut3 : Cut 5 3 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=1512399054976) (k:=7) (by decide +kernel) u57
lemma u58 : V 15 6 [12,5] 3 := prove_submatASV (Q:=6) (M:=15) (A:=[12,5]) (K:=3) (target:=6) (ngoal:=9) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u59 : V 45 12 [56,448,73,146] 3 := vtr 0x82144143 (by decide +kernel) u58
lemma u60 : V 325 68 [56,448,73,146] 3 := vtr 0x82204183 (by decide +kernel) u58
lemma u61 : V 390 132 [56,448,73,146] 3 := vtr 0x820812041c3 (by decide +kernel) u58
lemma u62 : V 511 204 [56,448,73,146] 7 := prove_submatASV (Q:=204) (M:=511) (A:=[56,448,73,146]) (K:=7) (target:=204) (ngoal:=307) (m60:=1048575) (guard:=133152) (binit:=145635) (lanes:=[(45,4),(325,4),(390,4)]) (by decide +kernel) (bc u59 (bc u60 (bc u61 ball_nil))) (by decide +kernel)
lemma u63 : V 1924707782656 275431817216 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] 7 := vtr 0x9834423019c65c5484a09748607 (by decide +kernel) u62
lemma cut4 : Cut 5 4 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=1924707782656) (k:=7) (by decide +kernel) u63
lemma u64 : V 1924758913024 275482935296 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] 7 := vtr 0x9834423819c65c5504a09748687 (by decide +kernel) u62
lemma cut5 : Cut 5 5 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=1924758913024) (k:=7) (by decide +kernel) u64
lemma cut6 : Cut 5 6 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=1924758913024) (k:=7) (by decide +kernel) u64
lemma cut7 : Cut 5 7 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=1924758913024) (k:=7) (by decide +kernel) u64
lemma u65 : V 31710 18500 [31,31744,1015808,33825,67650,135300,270600] 6 := vtr 0x2492461cc1831080c518b38734430a341 (by decide +kernel) u42
lemma u66 : V 885627 360513 [31,31744,1015808,33825,67650,135300,270600] 6 := vtr 0x24924624c1831080c500b4c74843ca401 (by decide +kernel) u37
lemma u67 : V 61166 18434 [15,3840,61440,4369,8738,17476] 6 := vtr 0x3c70c62c53432413cc38b34a389 (by decide +kernel) u8
lemma u68 : V 48059 6403 [15,3840,61440,4369,8738,17476] 6 := vtr 0x1c93c60cc0c33c834504b24234730400a3c1 (by decide +kernel) u37
lemma u69 : V 56797 22785 [15,3840,61440,4369,8738,17476] 6 := vtr 0x1c90c63cc3c31883c538b3823c700430a3c1 (by decide +kernel) u37
lemma u70 : V 65535 22787 [15,3840,61440,4369,8738,17476] 8 := prove_submatASV (Q:=22787) (M:=65535) (A:=[15,3840,61440,4369,8738,17476]) (K:=8) (target:=22787) (ngoal:=42748) (m60:=1152921504606846975) (guard:=133152) (binit:=137313) (lanes:=[(61166,7),(48059,7),(56797,7)]) (by decide +kernel) (bc u67 (bc u68 (bc u69 ball_nil))) (by decide +kernel)
lemma u71 : V 980925 312325 [31,31744,1015808,33825,67650,135300,270600] 8 := vtr 0x2484d010438c24644e08230a20748f10344b3054cd449 (by decide +kernel) u70
lemma u72 : V 3822 2596 [15,3840,61440,4369,8738,17476] 5 := vtr 0x1c61851c41c90880472c3282241 (by decide +kernel) u30
lemma u73 : V 61695 12325 [15,3840,61440,4369,8738,17476] 6 := vtr 0x3cc38b30934a (by decide +kernel) u0
lemma u74 : V 56797 6405 [15,3840,61440,4369,8738,17476] 6 := vtr 0x1c93c60cc0c31883850cb0c238730400a381 (by decide +kernel) u37
lemma u75 : V 65535 15141 [15,3840,61440,4369,8738,17476] 8 := prove_submatASV (Q:=15141) (M:=65535) (A:=[15,3840,61440,4369,8738,17476]) (K:=8) (target:=15141) (ngoal:=50394) (m60:=18446744073709551615) (guard:=133152) (binit:=137314) (lanes:=[(3822,6),(61695,7),(56797,7)]) (by decide +kernel) (bc u72 (bc u73 (bc u74 ball_nil))) (by decide +kernel)
lemma u76 : V 777975 117829 [31,31744,1015808,33825,67650,135300,270600] 8 := vtr 0x2482471452464d044f4cd40e24444c4cb4c944a (by decide +kernel) u75
lemma u77 : V 913275 379969 [31,31744,1015808,33825,67650,135300,270600] 8 := vtr 0x24c20b14918a1080c70050463843430413824d048f4cd40e (by decide +kernel) u50
def trbase78:TreeB:=(.branch 720 (.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (20500,3,[20,4100])) (.leaf (99,3,[3,33]))) (.branch 120 (.leaf (811008,3,[24576,270336])) (.leaf (819489,3,[32,32801,262401,819200])))) (.branch 240 (.branch 200 (.leaf (20500,3,[4100,20480])) (.leaf (811008,3,[270336,786432]))) (.branch 280 (.leaf (947072,4,[28672,270592,921728])) (.branch 320 (.leaf (623219,5,[19,627,32801,65602])) (.leaf (23254,5,[22,2134,4228,22528])))))) (.branch 520 (.branch 440 (.branch 400 (.leaf (99,3,[3,66])) (.leaf (845625,5,[25600,33825,270617,819200]))) (.branch 480 (.leaf (947072,4,[25344,28672,270592])) (.leaf (23254,5,[2114,4228,22528,23232])))) (.branch 600 (.branch 560 (.leaf (30653,6,[4228,8477,29696,29729])) (.leaf (23254,5,[22,2114,4228,22528]))) (.branch 640 (.leaf (23254,4,[22,660,4228])) (.branch 680 (.leaf (947100,6,[28,28672,135300,270600,917532])) (.leaf (23254,5,[22,2134,4228,22550]))))))) (.branch 1080 (.branch 880 (.branch 800 (.branch 760 (.leaf (880896,5,[28672,94208,270592,856064])) (.leaf (23254,5,[22,726,2114,4228]))) (.branch 840 (.leaf (1014748,6,[28,96320,135300,270600,983040])) (.leaf (710325,7,[21,21525,33825,135300,688128])))) (.branch 960 (.branch 920 (.leaf (980925,7,[29696,33825,169125,270621,950272])) (.leaf (23254,5,[22,2114,19026,22528]))) (.branch 1000 (.leaf (23254,6,[2114,4228,22528,22550])) (.branch 1040 (.leaf (291392,3,[16960,28672,266240,270400])) (.leaf (980896,6,[26400,29696,33824,270592])))))) (.branch 1240 (.branch 1160 (.branch 1120 (.leaf (29696,3,[5120,9216])) (.leaf (53280,3,[20480,36864]))) (.branch 1200 (.leaf (24311,7,[23,1057,3171,4228,23552])) (.leaf (721622,5,[65602,131204,720896,720918])))) (.branch 1320 (.branch 1280 (.leaf (23254,4,[4228,22594,23232])) (.leaf (819489,3,[32801,262401,557088,819200]))) (.branch 1360 (.leaf (819553,4,[96,32801,262465,819200])) (.branch 1400 (.leaf (30653,6,[1057,4228,22176,29696])) (.leaf (622691,5,[3,65602,589890,622592]))))))))
lemma okbase78:treeOK 1048575 379973 trbase78=true:=by decide +kernel
lemma u78 : V 1048575 379973 [31,31744,1015808,33825,67650,135300,270600] 10 := prove_submatASVX (Q:=379973) (M:=1048575) (A:=[31,31744,1015808,33825,67650,135300,270600]) (K:=10) (target:=379973) (ngoal:=668602) (m60:=633825300114114700748351602687) (guard:=545392672) (binit:=562436323) (lanes:=[(31710,7),(885627,7),(980925,9),(777975,9),(913275,9)]) (speedPick (marker5 trbase78) okbase78) (by decide +kernel) (bc u65 (bc u66 (bc u71 (bc u76 (bc u77 ball_nil))))) (by decide +kernel)
lemma u79 : V 2062606913280 550497191168 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] 10 := vtr 0x98a4494083863c79452c42834419829cf5ce58d50b54ca147537126906d1 (by decide +kernel) u78
lemma cut8 : Cut 5 8 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=2062606913280) (k:=10) (by decide +kernel) u79
lemma u80 : V 45243 4138 [15,3840,61440,4369,8738,17476] 5 := vtr 0x1c61c43c9308347303002 (by decide +kernel) u30
lemma u81 : V 57582 16426 [15,3840,61440,4369,8738,17476] 5 := vtr 0x1c61851c43c9388347383382381 (by decide +kernel) u30
lemma u82 : V 61152 18976 [15,3840,61440,4369,8738,17476] 5 := vtr 0x1c61851c43c93883472c3282241 (by decide +kernel) u30
lemma u83 : V 56797 22792 [15,3840,61440,4369,8738,17476] 7 := vtr 0x3c60c52c72c438208128330a289 (by decide +kernel) u4
def trbase84:TreeB:=(.branch 720 (.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (49164,3,[16388,49152])) (.leaf (24672,3,[16448,24576]))) (.branch 120 (.leaf (52224,3,[17408,49152])) (.leaf (54544,3,[1280,4368,17408,53248])))) (.branch 240 (.branch 200 (.leaf (12336,3,[4112,12288])) (.leaf (45243,5,[4113,4123,8226,45056]))) (.branch 280 (.leaf (3465,4,[9,257,1281,3328])) (.branch 320 (.leaf (52224,3,[3072,17408])) (.leaf (3480,3,[280,1296,2184,3328])))))) (.branch 520 (.branch 440 (.branch 400 (.leaf (36873,3,[4097,36864])) (.leaf (36873,3,[9,4097]))) (.branch 480 (.leaf (45243,5,[11,4113,45056,45090])) (.leaf (45243,5,[11,187,4113,8226])))) (.branch 600 (.branch 560 (.leaf (61152,5,[3584,17472,57344,57888])) (.leaf (48059,6,[11,4369,11042,45056]))) (.branch 640 (.leaf (61152,5,[3584,3808,8736,17472])) (.branch 680 (.leaf (57582,5,[8226,16452,16462,57344])) (.leaf (56797,6,[13,3328,4369,17476,53248]))))))) (.branch 1080 (.branch 880 (.branch 800 (.branch 760 (.leaf (48059,6,[11,2827,4369,8738,45056])) (.leaf (65520,7,[3840,4368,13104,17472,61440]))) (.branch 840 (.leaf (65520,6,[3840,21840,26208,61440])) (.leaf (45243,5,[4113,8226,45056,45232])))) (.branch 960 (.branch 920 (.leaf (48059,5,[11,4369,11051,45056])) (.leaf (61152,5,[8736,17472,20032,57344]))) (.branch 1000 (.leaf (57582,4,[8238,16452,57344])) (.branch 1040 (.leaf (12336,3,[8224,12288])) (.leaf (61152,4,[17472,49344,57344])))))) (.branch 1240 (.branch 1160 (.branch 1120 (.leaf (45243,4,[4113,37008,45056])) (.leaf (3465,4,[9,257,1024,3328]))) (.branch 1200 (.leaf (3549,4,[13,1092,1365,3328])) (.leaf (56797,7,[3328,4369,17476,53248,53261])))) (.branch 1320 (.branch 1280 (.leaf (39321,5,[9,4369,36864,39168])) (.leaf (61152,6,[3584,8736,17472,60928]))) (.branch 1360 (.leaf (45841,5,[4369,8705,8961,45056])) (.branch 1400 (.leaf (56797,7,[13,3328,3549,4369,17476])) (.leaf (48059,6,[2827,4369,8747,45056]))))))))
lemma okbase84:treeOK 65535 23338 trbase84=true:=by decide +kernel
lemma u84 : V 65535 23338 [15,3840,61440,4369,8738,17476] 9 := prove_submatASVX (Q:=23338) (M:=65535) (A:=[15,3840,61440,4369,8738,17476]) (K:=9) (target:=23338) (ngoal:=42197) (m60:=18446744073709551615) (guard:=8521760) (binit:=8796387) (lanes:=[(45243,6),(57582,6),(61152,6),(56797,8)]) (speedPick (marker5 trbase84) okbase84) (by decide +kernel) (bc u80 (bc u81 (bc u82 (bc u83 ball_nil)))) (by decide +kernel)
lemma u85 : V 1993461346339 619029733378 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] 9 := vtr 0x988a109049cc44774f1435cb30560d48934664e4ca (by decide +kernel) u84
lemma cut9 : Cut 5 9 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=1993461346339) (k:=9) (by decide +kernel) u85
lemma cut10 : Cut 5 10 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=1512399054976) (k:=7) (by decide +kernel) u57
lemma cut11 : Cut 5 11 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=1512399054976) (k:=7) (by decide +kernel) u57
lemma u86 : V 1512432617728 275481886976 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] 7 := vtr 0x9834423819462c5204a09748687 (by decide +kernel) u62
lemma cut12 : Cut 5 12 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=1512432617728) (k:=7) (by decide +kernel) u86
lemma cut13 : Cut 5 13 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=1512432617728) (k:=7) (by decide +kernel) u86
lemma u87 : V 1443713138724 275481886724 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] 7 := vtr 0x983442381906905984a09748687 (by decide +kernel) u62
lemma cut14 : Cut 5 14 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=1443713138724) (k:=7) (by decide +kernel) u87
lemma u88 : V 360 96 [7,448,73,146] 3 := vtr 0x1420c1204183 (by decide +kernel) u58
lemma u89 : V 63 30 [3,48,21] 4 := prove_submatASV (Q:=30) (M:=63) (A:=[3,48,21]) (K:=4) (target:=30) (ngoal:=33) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u90 : V 438 180 [7,448,73,146] 4 := vtr 0x1442060821031c51c1 (by decide +kernel) u89
lemma u91 : V 511 245 [7,448,73,146] 7 := prove_submatASV (Q:=245) (M:=511) (A:=[7,448,73,146]) (K:=7) (target:=245) (ngoal:=266) (m60:=262143) (guard:=2080) (binit:=2211) (lanes:=[(360,4),(438,5)]) (by decide +kernel) (bc u88 (bc u90 ball_nil)) (by decide +kernel)
lemma u92 : V 1512029864704 412518220032 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] 7 := vtr 0x9863843c5943201242a096876c8 (by decide +kernel) u91
lemma cut15 : Cut 5 15 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=1512029864704) (k:=7) (by decide +kernel) u92
lemma u93 : V 1512130552960 1099511636992 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] 7 := vtr 0x986405344a03702641949288287 (by decide +kernel) u56
lemma cut16 : Cut 5 16 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=1512130552960) (k:=7) (by decide +kernel) u93
lemma cut17 : Cut 5 17 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=1512130552960) (k:=7) (by decide +kernel) u93
lemma u94 : V 360 264 [7,448,73,146] 3 := vtr 0x144143202181 (by decide +kernel) u54
lemma u95 : V 54 20 [7,448,73,146] 3 := vtr 0x144103102101 (by decide +kernel) u54
lemma u96 : V 511 412 [7,448,73,146] 7 := prove_submatASV (Q:=412) (M:=511) (A:=[7,448,73,146]) (K:=7) (target:=412) (ngoal:=99) (m60:=1048575) (guard:=133152) (binit:=145635) (lanes:=[(45,4),(360,4),(54,4)]) (by decide +kernel) (bc u55 (bc u94 (bc u95 ball_nil))) (by decide +kernel)
lemma u97 : V 1511996301952 1237084839936 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] 7 := vtr 0x9863443c59431c1242a096476c8 (by decide +kernel) u96
lemma cut18 : Cut 5 18 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=1511996301952) (k:=7) (by decide +kernel) u97
lemma cut19 : Cut 5 19 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=1511996301952) (k:=7) (by decide +kernel) u97
lemma u98 : V 962078000384 274878956800 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] 7 := vtr 0x9834023819c6585504949288947 (by decide +kernel) u62
lemma cut20 : Cut 5 20 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=962078000384) (k:=7) (by decide +kernel) u98
lemma cut21 : Cut 5 21 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=962078000384) (k:=7) (by decide +kernel) u98
lemma u99 : V 962075869952 412320039168 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] 7 := vtr 0x9863843c59432012429c9507548 (by decide +kernel) u91
lemma cut22 : Cut 5 22 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=962075869952) (k:=7) (by decide +kernel) u99
lemma cut23 : Cut 5 23 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=962075869952) (k:=7) (by decide +kernel) u99
lemma cut24 : Cut 5 24 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=1512130552960) (k:=7) (by decide +kernel) u93
lemma cut25 : Cut 5 25 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=1512130552960) (k:=7) (by decide +kernel) u93
lemma cut26 : Cut 5 26 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=1511996301952) (k:=7) (by decide +kernel) u97
lemma cut27 : Cut 5 27 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=1511996301952) (k:=7) (by decide +kernel) u97
lemma u100 : V 481036420372 274877908228 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] 7 := vtr 0x983402381906984949288947 (by decide +kernel) u62
lemma cut28 : Cut 5 28 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=481036420372) (k:=7) (by decide +kernel) u100
lemma u101 : V 204 132 [15,3840,273,546,1092] 3 := vtr 0x1c2181 (by decide +kernel) u58
lemma u102 : V 54 34 [7,448,73,146] 3 := vtr 0x142101084143 (by decide +kernel) u58
lemma u103 : V 504 424 [7,448,73,146] 4 := vtr 0x1441061022031c5181 (by decide +kernel) u89
lemma u104 : V 511 426 [7,448,73,146] 6 := prove_submatASV (Q:=426) (M:=511) (A:=[7,448,73,146]) (K:=6) (target:=426) (ngoal:=85) (m60:=1048575) (guard:=2080) (binit:=2146) (lanes:=[(54,4),(504,5)]) (by decide +kernel) (bc u102 (bc u103 ball_nil)) (by decide +kernel)
lemma u105 : V 3822 3236 [15,3840,273,546,1092] 6 := vtr 0x1c61851c41c31c21c12c9288247 (by decide +kernel) u104
lemma u106 : V 2992 2464 [15,3840,273,546,1092] 4 := vtr 0x1c41061022c3205241 (by decide +kernel) u89
lemma u107 : V 4095 3492 [15,3840,273,546,1092] 8 := prove_submatASV (Q:=3492) (M:=4095) (A:=[15,3840,273,546,1092]) (K:=8) (target:=3492) (ngoal:=603) (m60:=68719476735) (guard:=133152) (binit:=145508) (lanes:=[(204,4),(3822,7),(2992,5)]) (by decide +kernel) (bc u101 (bc u105 (bc u106 ball_nil))) (by decide +kernel)
lemma u108 : V 1511945957824 1374473429248 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] 8 := vtr 0x988305387346944381203982a0c60968b64a (by decide +kernel) u107
lemma cut29 : Cut 5 29 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=1511945957824) (k:=8) (by decide +kernel) u108
lemma u109 : V 481036387084 412316893452 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] 7 := vtr 0x9863843c5943201242909947388 (by decide +kernel) u91
lemma cut30 : Cut 5 30 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=481036387084) (k:=7) (by decide +kernel) u109
lemma u110 : V 187 154 [15,3840,273,546,1092] 4 := vtr 0x1c41021c3 (by decide +kernel) u89
lemma u111 : V 3536 3216 [15,3840,273,546,1092] 4 := vtr 0x1c41861022c3285201 (by decide +kernel) u89
lemma u112 : V 4095 3226 [15,3840,273,546,1092] 8 := prove_submatASV (Q:=3226) (M:=4095) (A:=[15,3840,273,546,1092]) (K:=8) (target:=3226) (ngoal:=869) (m60:=68719476735) (guard:=2080) (binit:=2275) (lanes:=[(187,5),(3536,5)]) (by decide +kernel) (bc u110 (bc u111 ball_nil)) (by decide +kernel)
lemma u113 : V 1512667556992 1512365368320 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] 8 := vtr 0x9884474063459442c3282981a0c74b70a649 (by decide +kernel) u112
lemma cut31 : Cut 5 31 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] := vcut (m:=1512667556992) (k:=8) (by decide +kernel) u113
lemma u114 : V 216 80 [7,448,146,292] 3 := vtr 0x1031821c1 (by decide +kernel) u54
lemma u115 : V 511 340 [7,448,146,292] 6 := prove_submatASV (Q:=340) (M:=511) (A:=[7,448,146,292]) (K:=6) (target:=340) (ngoal:=171) (m60:=1048575) (guard:=32) (binit:=34) (lanes:=[(216,4)]) (by decide +kernel) (bc u114 ball_nil) (by decide +kernel)
lemma u116 : V 30576 21056 [15,240,61440,8738,17476,34952] 6 := vtr 0x204286245241183282307389348 (by decide +kernel) u115
lemma u117 : V 48048 4736 [15,240,61440,8738,17476,34952] 7 := vtr 0x2062c52443033c23412c92c7 (by decide +kernel) u56
def trbase118:TreeB:=(.branch 1600 (.branch 800 (.branch 400 (.branch 200 (.branch 80 (.branch 40 (.leaf (13056,3,[8704,12288])) (.leaf (1632,3,[96,544]))) (.branch 120 (.leaf (37008,3,[32896,36864])) (.branch 160 (.leaf (12291,3,[8194,12288])) (.leaf (2720,3,[160,544]))))) (.branch 280 (.branch 240 (.leaf (37008,3,[144,32896])) (.leaf (2720,3,[160,2176]))) (.branch 320 (.leaf (26112,3,[8704,24576])) (.branch 360 (.leaf (13056,3,[768,8704])) (.leaf (13319,5,[1028,8194,8199,12288])))))) (.branch 600 (.branch 480 (.branch 440 (.leaf (50180,3,[32772,49152])) (.leaf (13056,3,[4352,12288]))) (.branch 520 (.leaf (1911,4,[7,112,626,1092])) (.branch 560 (.leaf (12291,3,[3,8194])) (.leaf (26117,5,[5,8704,24576,25604]))))) (.branch 680 (.branch 640 (.leaf (38365,6,[13,208,1092,32904,36864])) (.leaf (170,3,[34,160]))) (.branch 720 (.leaf (48016,6,[144,8704,34944,45056])) (.branch 760 (.leaf (26112,3,[17408,24576])) (.leaf (2039,5,[135,240,546,1092]))))))) (.branch 1200 (.branch 1000 (.branch 880 (.branch 840 (.leaf (13088,5,[32,800,8736])) (.leaf (3824,5,[240,1632,2720]))) (.branch 920 (.leaf (12291,3,[4097,12288])) (.branch 960 (.leaf (2044,6,[12,136,240,544,1092])) (.leaf (37792,5,[160,672,32896,36864]))))) (.branch 1080 (.branch 1040 (.leaf (37008,3,[4112,36864])) (.leaf (45824,5,[32768,37120,45056]))) (.branch 1120 (.leaf (30471,5,[7,771,8706,28672])) (.branch 1160 (.leaf (30583,7,[112,8738,8743,17476,28672])) (.leaf (48048,6,[176,4368,8736,45056])))))) (.branch 1400 (.branch 1280 (.branch 1240 (.leaf (62983,6,[8192,8706,17412,32775,61440])) (.leaf (25604,3,[8196,24576]))) (.branch 1320 (.leaf (4095,6,[240,546,1092,2735])) (.branch 1360 (.leaf (26208,5,[96,1632,8736])) (.leaf (48048,6,[2816,8736,34944,45056]))))) (.branch 1480 (.branch 1440 (.leaf (26486,6,[112,8738,24576,24582,25668])) (.leaf (37792,5,[160,544,32896,36992]))) (.branch 1520 (.leaf (56797,5,[208,17476,32896,34957,53248])) (.branch 1560 (.leaf (54480,5,[17472,32896,53248,54272])) (.leaf (30583,6,[112,8738,8743,26214,28672])))))))) (.branch 2400 (.branch 2000 (.branch 1800 (.branch 1680 (.branch 1640 (.leaf (2044,6,[12,136,240,1092,1500])) (.leaf (45952,5,[8320,8832,32896,45184]))) (.branch 1720 (.leaf (3284,3,[208,1028,1092,2180])) (.branch 1760 (.leaf (30471,5,[7,1799,8706,29700])) (.leaf (45243,6,[176,8226,32904,45056]))))) (.branch 1880 (.branch 1840 (.leaf (41632,3,[160,32896,40960])) (.leaf (30311,7,[7,96,8802,17476,28672]))) (.branch 1920 (.leaf (26224,5,[112,8736,25120,25664])) (.branch 1960 (.leaf (30576,6,[112,17472,21840,28672])) (.leaf (3808,5,[224,2176,2720])))))) (.branch 2200 (.branch 2080 (.branch 2040 (.leaf (45744,5,[176,8736,32896,45056])) (.leaf (46000,6,[944,8736,32896,45056,45232]))) (.branch 2120 (.leaf (30583,6,[7,1799,8818,17476])) (.branch 2160 (.leaf (39858,6,[176,546,34946,36864])) (.leaf (170,3,[136,160]))))) (.branch 2280 (.branch 2240 (.leaf (3824,6,[240,1632,2720])) (.leaf (4095,6,[15,240,546,2730,3276]))) (.branch 2320 (.leaf (13059,5,[3,8706,12291])) (.branch 2360 (.leaf (56784,5,[208,2448,34944,53248])) (.leaf (37008,3,[32896,32912,36864]))))))) (.branch 2800 (.branch 2600 (.branch 2480 (.branch 2440 (.leaf (30471,5,[8706,17412,21760,28672])) (.leaf (1788,6,[240,544,556,680,1092]))) (.branch 2520 (.leaf (4095,6,[15,240,546,2184,3276])) (.branch 2560 (.leaf (30583,7,[112,8738,17476,28672,28679])) (.leaf (37008,3,[144,4112]))))) (.branch 2680 (.branch 2640 (.leaf (30576,6,[8736,17472,28672,30464])) (.leaf (3824,5,[240,544,1632,2720]))) (.branch 2720 (.leaf (37792,4,[160,544,32928,36992])) (.branch 2760 (.leaf (1789,6,[136,240,544,557,1092])) (.leaf (56797,5,[13,208,35032,52428,53248])))))) (.branch 3000 (.branch 2880 (.branch 2840 (.leaf (30583,7,[7,112,8738,26214,28672])) (.leaf (26117,5,[8704,8709,24576,25604]))) (.branch 2920 (.leaf (38045,4,[13,144,5125,33932,36864])) (.branch 2960 (.leaf (30576,6,[112,4368,8736,28672])) (.leaf (65520,7,[240,2992,8736,34944,61440]))))) (.branch 3120 (.branch 3040 (.leaf (48048,6,[176,39312,43680,45056])) (.branch 3080 (.leaf (2720,3,[544,2560])) (.leaf (14192,6,[112,1088,1904,8736,12288])))) (.branch 3160 (.leaf (47776,5,[160,8736,34944,45056])) (.branch 3200 (.leaf (48048,6,[176,8736,43680,45232])) (.leaf (175,5,[34,140,160,170])))))))))
lemma okbase118:treeOK 65535 21190 trbase118=true:=by decide +kernel
lemma u118 : V 65535 21190 [15,240,61440,8738,17476,34952] 10 := prove_submatASVX (Q:=21190) (M:=65535) (A:=[15,240,61440,8738,17476,34952]) (K:=10) (target:=21190) (ngoal:=44345) (m60:=9223372036854775807) (guard:=2080) (binit:=2211) (lanes:=[(30576,7),(48048,8)]) (speedPick (marker5 trbase118) okbase118) (by decide +kernel) (bc u116 (bc u117 ball_nil)) (by decide +kernel)
lemma u119 : V 385971671 83895558 (inpA 3995) 10 := vtr 0x30918560d40c18428871034a28664e38b60768f (by decide +kernel) u118
lemma sol3995 : root 3995 := killP (Ms:=385971671) (Ks:=10) (by decide +kernel) u119
lemma u120 : V 906194358 603989254 (inpA 2011) 10 := vtr 0x4491412c574d40c40428871034a28664e38b44768f (by decide +kernel) u118
lemma sol2011 : root 2011 := killP (Ms:=906194358) (Ks:=10) (by decide +kernel) u120
lemma u121 : V 906194358 603989254 (inpA 3035) 10 := vtr 0x40910170528d44c14474845034a64674e38b68740f (by decide +kernel) u118
lemma sol3035 : root 3035 := killP (Ms:=906194358) (Ks:=10) (by decide +kernel) u121
lemma u122 : V 196611 65538 [15,240,3840,61440,983040,139810,279620,559240] 3 := vtr 0x4403441 (by decide +kernel) u16
lemma u123 : V 37008 4224 [15,240,3840,61440,983040,139810,279620,559240] 3 := vtr 0x1043031c23c1 (by decide +kernel) u16
lemma u124 : V 589968 65664 [15,240,3840,61440,983040,139810,279620,559240] 3 := vtr 0x1044031c24c1 (by decide +kernel) u16
lemma u125 : V 360 96 [7,56,448,146,292] 3 := vtr 0x183142201 (by decide +kernel) u16
lemma u126 : V 511 226 [7,56,448,146,292] 5 := prove_submatASV (Q:=226) (M:=511) (A:=[7,56,448,146,292]) (K:=5) (target:=226) (ngoal:=285) (m60:=1048575) (guard:=32) (binit:=33) (lanes:=[(360,4)]) (by decide +kernel) (bc u125 ball_nil) (by decide +kernel)
lemma u127 : V 45243 12418 [15,240,3840,61440,983040,139810,279620,559240] 5 := vtr 0x1043071031c63c91c5348 (by decide +kernel) u126
lemma u128 : V 48048 12928 [15,240,3840,61440,983040,139810,279620,559240] 5 := vtr 0x2011043072c31c63c92421c5348 (by decide +kernel) u126
lemma u129 : V 51 18 [3,12,48,42] 3 := vtr 0x4103141 (by decide +kernel) u16
lemma u130 : V 63 30 [3,12,48,42] 4 := prove_submatASV (Q:=30) (M:=63) (A:=[3,12,48,42]) (K:=4) (target:=30) (ngoal:=33) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(51,4)]) (by decide +kernel) (bc u129 ball_nil) (by decide +kernel)
lemma u131 : V 208899 77826 [15,240,3840,61440,983040,139810,279620,559240] 4 := vtr 0x405303446344 (by decide +kernel) u130
lemma u132 : V 209664 78336 [15,240,3840,61440,983040,139810,279620,559240] 4 := vtr 0x201405303242446344 (by decide +kernel) u130
lemma u133 : V 12291 4098 [15,240,3840,61440,8738,17476,34952] 3 := vtr 0x4303341 (by decide +kernel) u16
lemma u134 : V 13056 4608 [15,240,3840,61440,8738,17476,34952] 3 := vtr 0x204303242341 (by decide +kernel) u16
lemma u135 : V 30576 21056 [15,240,3840,61440,8738,17476,34952] 5 := vtr 0x101204307143246349302285388 (by decide +kernel) u126
lemma u136 : V 37008 4224 [15,240,3840,61440,8738,17476,34952] 3 := vtr 0x1043031c23c1 (by decide +kernel) u16
lemma u137 : V 511 50 [7,56,448,146,292] 3 := prove_submatASV (Q:=50) (M:=511) (A:=[7,56,448,146,292]) (K:=3) (target:=50) (ngoal:=461) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u138 : V 3549 196 [15,240,3840,546,1092,2184] 3 := vtr 0x2071042c91031c62881022c5 (by decide +kernel) u137
lemma u139 : V 511 166 [7,56,448,146,292] 4 := prove_submatASV (Q:=166) (M:=511) (A:=[7,56,448,146,292]) (K:=4) (target:=166) (ngoal:=345) (m60:=1048575) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u140 : V 1911 582 [15,240,3840,546,1092,2184] 4 := vtr 0x104207145248206289 (by decide +kernel) u139
lemma u141 : V 4095 710 [15,240,3840,546,1092,2184] 6 := prove_submatASV (Q:=710) (M:=4095) (A:=[15,240,3840,546,1092,2184]) (K:=6) (target:=710) (ngoal:=3385) (m60:=34359738367) (guard:=2080) (binit:=2146) (lanes:=[(3549,4),(1911,5)]) (by decide +kernel) (bc u138 (bc u140 ball_nil)) (by decide +kernel)
lemma u142 : V 4095 710 [15,240,3840,61440,8738,17476,34952] 6 := vtr 0x0 (by decide +kernel) u141
lemma u143 : V 65535 21190 [15,240,3840,61440,8738,17476,34952] 8 := prove_submatASV (Q:=21190) (M:=65535) (A:=[15,240,3840,61440,8738,17476,34952]) (K:=8) (target:=21190) (ngoal:=44345) (m60:=9223372036854775807) (guard:=545392672) (binit:=563226916) (lanes:=[(12291,4),(13056,4),(30576,6),(37008,4),(4095,7)]) (by decide +kernel) (bc u133 (bc u134 (bc u135 (bc u136 (bc u142 ball_nil))))) (by decide +kernel)
lemma u144 : V 987135 328390 [15,240,3840,61440,983040,139810,279620,559240] 8 := vtr 0x40d4d044e48f (by decide +kernel) u143
def trbase145:TreeB:=(.branch 1680 (.branch 840 (.branch 400 (.branch 200 (.branch 80 (.branch 40 (.leaf (589968,3,[524416,589824])) (.leaf (196611,3,[131074,196608]))) (.branch 120 (.leaf (170,3,[34,160])) (.branch 160 (.leaf (589968,3,[144,524416])) (.leaf (197376,3,[131584,196608]))))) (.branch 280 (.branch 240 (.leaf (1632,3,[96,544])) (.leaf (37008,3,[144,32896]))) (.branch 320 (.leaf (196611,3,[65537,196608])) (.branch 360 (.leaf (196611,3,[3,131074])) (.leaf (721083,6,[176,131106,524424,720896])))))) (.branch 600 (.branch 480 (.branch 440 (.leaf (41120,3,[160,32896])) (.leaf (589968,3,[65552,589824]))) (.branch 520 (.leaf (41120,3,[32896,40960])) (.branch 560 (.leaf (197376,3,[768,131584])) (.leaf (1638,4,[96,546,1536]))))) (.branch 720 (.branch 640 (.leaf (460656,6,[112,131616,263232,458752])) (.branch 680 (.leaf (196611,3,[3,65537])) (.leaf (721083,7,[176,131106,524424,720896])))) (.branch 760 (.leaf (460549,5,[1792,131584,263172,458752])) (.branch 800 (.leaf (405511,5,[7,139266,393220])) (.leaf (37008,3,[144,4112]))))))) (.branch 1240 (.branch 1040 (.branch 920 (.branch 880 (.leaf (45243,6,[11,8226,32904,45056])) (.leaf (54493,6,[13,208,17476,32904,53248]))) (.branch 960 (.leaf (12545,3,[8193,8448])) (.branch 1000 (.leaf (460544,5,[1792,263168,394752,458752])) (.leaf (37008,3,[32896,32912,36864]))))) (.branch 1120 (.branch 1080 (.leaf (37021,5,[13,144,32904,32908])) (.leaf (394752,3,[1536,131584]))) (.branch 1160 (.leaf (460656,5,[1792,131616,263232,458752])) (.branch 1200 (.leaf (460551,6,[7,1792,131586,263172])) (.leaf (419328,4,[1536,139776,393216])))))) (.branch 1440 (.branch 1320 (.branch 1280 (.leaf (2720,3,[160,544])) (.leaf (460663,6,[7,1799,131698,263236]))) (.branch 1360 (.leaf (460551,5,[7,131586,263940,458752])) (.branch 1400 (.leaf (723888,7,[176,131616,526464,720896])) (.leaf (45219,4,[3,4097,8354,32896,45056]))))) (.branch 1560 (.branch 1480 (.leaf (37107,6,[34,64,240,243,32896])) (.branch 1520 (.leaf (54493,6,[13,208,17476,32904,33928])) (.leaf (66565,3,[1024,1028,1029])))) (.branch 1600 (.leaf (766128,5,[176,176160,557184,720896])) (.branch 1640 (.leaf (5125,3,[5,1024,1028])) (.leaf (208899,4,[3,69633,196608])))))))) (.branch 2520 (.branch 2080 (.branch 1880 (.branch 1760 (.branch 1720 (.leaf (723888,6,[2816,131616,526464,720896])) (.leaf (37792,5,[160,544,928,32896]))) (.branch 1800 (.leaf (460551,6,[1792,1799,131586,263172])) (.branch 1840 (.leaf (54485,6,[208,1024,17476,32896,32901])) (.leaf (765963,4,[11,69633,139266,569352,720896]))))) (.branch 1960 (.branch 1920 (.leaf (1639,4,[7,610,1092,1093,1536])) (.leaf (460615,7,[7,1792,131650,263236]))) (.branch 2000 (.leaf (721083,6,[11,131106,196659,720896])) (.branch 2040 (.leaf (45232,5,[176,8224,41120,45056])) (.leaf (721083,6,[176,131106,131115,524424,720896])))))) (.branch 2280 (.branch 2160 (.branch 2120 (.leaf (721083,6,[11,524424,655530,720896])) (.leaf (626832,5,[557184,589824,589968]))) (.branch 2200 (.leaf (768944,6,[176,139808,560000,720896])) (.branch 2240 (.leaf (460327,6,[7,1536,131618,263172,458752])) (.leaf (855517,6,[13,208,263236,527752]))))) (.branch 2400 (.branch 2320 (.leaf (721083,6,[11,187,131106,524424,720896])) (.branch 2360 (.leaf (54493,7,[13,208,1024,17476,32904])) (.leaf (766139,6,[176,139298,557195,720896])))) (.branch 2440 (.leaf (460656,5,[1792,131696,458752,459840])) (.branch 2480 (.leaf (765963,4,[45056,69633,139266,557067,720896])) (.leaf (197376,3,[131584,131840,196608]))))))) (.branch 2920 (.branch 2720 (.branch 2600 (.branch 2560 (.leaf (208947,5,[3,48,12339,139298])) (.leaf (48048,6,[176,2992,8736,34944]))) (.branch 2640 (.leaf (460551,5,[7,1792,131586,263172,459266])) (.branch 2680 (.leaf (45091,4,[3,8226,40994,45056])) (.leaf (723888,6,[2816,2992,131616,526464,720896]))))) (.branch 2800 (.branch 2760 (.leaf (45217,5,[160,8352,8353,32896])) (.leaf (460551,6,[1792,131586,263172,263175]))) (.branch 2840 (.leaf (721568,3,[65696,131616,524928,720896])) (.branch 2880 (.leaf (1632,3,[544,1536])) (.leaf (589968,3,[144,65552])))))) (.branch 3120 (.branch 3000 (.branch 2960 (.leaf (920272,5,[208,131584,526976,917568])) (.leaf (56797,5,[208,17476,36232,36237]))) (.branch 3040 (.leaf (45243,6,[176,187,8226,32904])) (.branch 3080 (.leaf (1911,4,[7,112,546,1092,1877])) (.leaf (460663,6,[1792,1799,131698,263236,458752]))))) (.branch 3240 (.branch 3160 (.leaf (768944,7,[176,2816,139808,559232,720896])) (.branch 3200 (.leaf (723888,6,[176,131616,133920,526464,720896])) (.leaf (489223,6,[7,1792,139778,291844,458752])))) (.branch 3280 (.leaf (855517,6,[13,208,263236,527757])) (.branch 3320 (.leaf (460663,6,[7,1799,131698,263236,458752])) (.leaf (853204,6,[208,1024,263236,524420])))))))))
lemma okbase145:treeOK 1048575 357062 trbase145=true:=by decide +kernel
lemma u145 : V 1048575 357062 [15,240,3840,61440,983040,139810,279620,559240] 10 := prove_submatASVX (Q:=357062) (M:=1048575) (A:=[15,240,3840,61440,983040,139810,279620,559240]) (K:=10) (target:=357062) (ngoal:=691513) (m60:=1267650600228229401496703205375) (guard:=142971416741920) (binit:=147718497528230) (lanes:=[(196611,4),(37008,4),(589968,4),(45243,6),(48048,6),(208899,5),(209664,5),(987135,9)]) (speedPick (marker5 trbase145) okbase145) (by decide +kernel) (bc u122 (bc u123 (bc u124 (bc u127 (bc u128 (bc u131 (bc u132 (bc u144 ball_nil)))))))) (by decide +kernel)
lemma u146 : V 392000983 85730566 (inpA 4031) 10 := vtr 0x30918561148d60c18428871459034a28665270e38b48769350f (by decide +kernel) u145
lemma sol4031 : root 4031 := killP (Ms:=392000983) (Ks:=10) (by decide +kernel) u146
lemma u147 : V 63 25 [3,12,48,21,42] 3 := prove_submatASV (Q:=25) (M:=63) (A:=[3,12,48,21,42]) (K:=3) (target:=25) (ngoal:=38) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u148 : V 438 162 [7,56,448,73,146,292] 3 := vtr 0x822062040811c51c3 (by decide +kernel) u147
lemma u149 : V 511 163 [7,56,448,73,146,292] 5 := prove_submatASV (Q:=163) (M:=511) (A:=[7,56,448,73,146,292]) (K:=5) (target:=163) (ngoal:=348) (m60:=1048575) (guard:=32) (binit:=33) (lanes:=[(438,4)]) (by decide +kernel) (bc u148 ball_nil) (by decide +kernel)
lemma u150 : V 3549 1157 [15,240,3840,273,546,1092,2184] 5 := vtr 0x2072c92881042862c52c32c2 (by decide +kernel) u149
lemma u151 : V 4095 1703 [15,240,3840,273,546,1092,2184] 6 := prove_submatASV (Q:=1703) (M:=4095) (A:=[15,240,3840,273,546,1092,2184]) (K:=6) (target:=1703) (ngoal:=2392) (m60:=34359738367) (guard:=32) (binit:=32) (lanes:=[(3549,6)]) (by decide +kernel) (bc u150 ball_nil) (by decide +kernel)
lemma u152 : V 31710 12942 [31,992,31744,1057,2114,4228,8456,16912] 6 := vtr 0x2c938c34b30a185308387306041384383382 (by decide +kernel) u151
lemma u153 : V 26425 9736 [31,992,31744,1057,2114,4228,8456,16912] 5 := vtr 0x71090c8144246281383342 (by decide +kernel) u149
lemma u154 : V 32767 13966 [31,992,31744,1057,2114,4228,8456,16912] 7 := prove_submatASV (Q:=13966) (M:=32767) (A:=[31,992,31744,1057,2114,4228,8456,16912]) (K:=7) (target:=13966) (ngoal:=18801) (m60:=72057594037927935) (guard:=2080) (binit:=2144) (lanes:=[(31710,7),(26425,6)]) (by decide +kernel) (bc u152 (bc u153 ball_nil)) (by decide +kernel)
lemma u155 : V 520095711 218105102 (inpA 4095) 7 := vtr 0x1861c724928a28860b64c6ce70f68d (by decide +kernel) u154
lemma u156 : V 219 82 [7,56,448,73,146,292] 3 := vtr 0x20c61841c3 (by decide +kernel) u147
lemma u157 : V 511 374 [7,56,448,73,146,292] 4 := prove_submatASV (Q:=374) (M:=511) (A:=[7,56,448,73,146,292]) (K:=4) (target:=374) (ngoal:=137) (m60:=262143) (guard:=32) (binit:=32) (lanes:=[(219,4)]) (by decide +kernel) (bc u156 ball_nil) (by decide +kernel)
lemma u158 : V 3003 2474 [15,240,3840,273,546,1092,2184] 4 := vtr 0xc31041451c62072482c9 (by decide +kernel) u157
lemma u159 : V 511 342 [7,56,448,73,146,292] 5 := prove_submatASV (Q:=342) (M:=511) (A:=[7,56,448,73,146,292]) (K:=5) (target:=342) (ngoal:=169) (m60:=1048575) (guard:=32) (binit:=33) (lanes:=[(219,4)]) (by decide +kernel) (bc u156 ball_nil) (by decide +kernel)
lemma u160 : V 1911 1318 [15,240,3840,273,546,1092,2184] 5 := vtr 0x104186185207289248 (by decide +kernel) u159
lemma u161 : V 4095 3502 [15,240,3840,273,546,1092,2184] 6 := prove_submatASV (Q:=3502) (M:=4095) (A:=[15,240,3840,273,546,1092,2184]) (K:=6) (target:=3502) (ngoal:=593) (m60:=4294967295) (guard:=2080) (binit:=2081) (lanes:=[(3003,5),(1911,6)]) (by decide +kernel) (bc u158 (bc u160 ball_nil)) (by decide +kernel)
lemma u162 : V 15855 13646 [31,992,31744,1057,2114,4228,8456,16912] 6 := vtr 0x1451c71c620828930b2ca34c (by decide +kernel) u161
lemma u163 : V 511 194 [7,56,448,73,146,292] 3 := prove_submatASV (Q:=194) (M:=511) (A:=[7,56,448,73,146,292]) (K:=3) (target:=194) (ngoal:=317) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u164 : V 3549 1284 [15,240,3840,273,546,1092,2184] 3 := vtr 0x1c61041851831822c92c7288 (by decide +kernel) u163
lemma u165 : V 511 139 [7,56,448,73,146,292] 4 := prove_submatASV (Q:=139) (M:=511) (A:=[7,56,448,73,146,292]) (K:=4) (target:=139) (ngoal:=372) (m60:=1048575) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u166 : V 3822 1062 [15,240,3840,273,546,1092,2184] 4 := vtr 0x1c61851c42c9288247283282281 (by decide +kernel) u165
lemma u167 : V 4095 1318 [15,240,3840,273,546,1092,2184] 6 := prove_submatASV (Q:=1318) (M:=4095) (A:=[15,240,3840,273,546,1092,2184]) (K:=6) (target:=1318) (ngoal:=2777) (m60:=34359738367) (guard:=133152) (binit:=133218) (lanes:=[(3549,4),(3822,5),(1911,6)]) (by decide +kernel) (bc u164 (bc u166 (bc u160 ball_nil))) (by decide +kernel)
lemma u168 : V 24311 5190 [31,992,31744,1057,2114,4228,8456,16912] 6 := vtr 0x24814524724624438c28930b38a (by decide +kernel) u167
lemma u169 : V 32767 13646 [31,992,31744,1057,2114,4228,8456,16912] 7 := prove_submatASV (Q:=13646) (M:=32767) (A:=[31,992,31744,1057,2114,4228,8456,16912]) (K:=7) (target:=13646) (ngoal:=19121) (m60:=72057594037927935) (guard:=2080) (binit:=2080) (lanes:=[(15855,7),(24311,7)]) (by decide +kernel) (bc u162 (bc u168 ball_nil)) (by decide +kernel)
lemma u170 : V 520220703 218144782 (inpA 4095) 7 := vtr 0x40a3063883473c970f60b68d64c6ce (by decide +kernel) u169
lemma u171 : V 221 133 [15,240,3840,273,546,1092,2184] 3 := vtr 0x1021861c40851c3 (by decide +kernel) u147
lemma u172 : V 3536 1408 [15,240,3840,273,546,1092,2184] 3 := vtr 0x1021861c42012852c3 (by decide +kernel) u147
lemma u173 : V 1911 1319 [15,240,3840,273,546,1092,2184] 4 := vtr 0x101202103184285286287248 (by decide +kernel) u157
lemma u174 : V 3003 419 [15,240,3840,273,546,1092,2184] 5 := vtr 0x2c42462052c10432c21c7249248 (by decide +kernel) u159
lemma u175 : V 3822 1190 [15,240,3840,273,546,1092,2184] 5 := vtr 0x2c42462852c10431c7249 (by decide +kernel) u159
lemma u176 : V 4095 1447 [15,240,3840,273,546,1092,2184] 6 := prove_submatASV (Q:=1447) (M:=4095) (A:=[15,240,3840,273,546,1092,2184]) (K:=6) (target:=1447) (ngoal:=2648) (m60:=34359738367) (guard:=545392672) (binit:=545396898) (lanes:=[(221,4),(3536,4),(1911,5),(3003,6),(3822,6)]) (by decide +kernel) (bc u171 (bc u172 (bc u173 (bc u174 (bc u175 ball_nil))))) (by decide +kernel)
lemma u177 : V 31710 10894 [31,992,31744,1057,2114,4228,8456,16912] 6 := vtr 0x38c30a38934b308306185387384082081383 (by decide +kernel) u176
lemma u178 : V 24311 2694 [31,992,31744,1057,2114,4228,8456,16912] 6 := vtr 0x2883853072c600438124930a (by decide +kernel) u167
lemma u179 : V 32767 10894 [31,992,31744,1057,2114,4228,8456,16912] 7 := prove_submatASV (Q:=10894) (M:=32767) (A:=[31,992,31744,1057,2114,4228,8456,16912]) (K:=7) (target:=10894) (ngoal:=21873) (m60:=72057594037927935) (guard:=2080) (binit:=2080) (lanes:=[(31710,7),(24311,7)]) (by decide +kernel) (bc u177 (bc u178 ball_nil)) (by decide +kernel)
lemma u180 : V 33285998559 10737419534 (inpA 4095) 7 := vtr 0x78b88f80d7cc84e18678a208207789 (by decide +kernel) u179
lemma u181 : V 4088 3272 [7,56,448,3584,585,1170,2340] 5 := vtr 0x1441062011c31822c7289248 (by decide +kernel) u159
lemma u182 : V 3647 3082 [7,56,448,3584,585,1170,2340] 5 := vtr 0x870090481442c1243282 (by decide +kernel) u149
lemma u183 : V 4095 3274 [7,56,448,3584,585,1170,2340] 6 := prove_submatASV (Q:=3274) (M:=4095) (A:=[7,56,448,3584,585,1170,2340]) (K:=6) (target:=3274) (ngoal:=821) (m60:=68719476735) (guard:=2080) (binit:=2080) (lanes:=[(4088,6),(3647,6)]) (by decide +kernel) (bc u181 (bc u182 ball_nil)) (by decide +kernel)
lemma u184 : V 647653760 605561088 (inpA 4095) 6 := vtr 0x2c34465c974c1c13444c764a5c238550868b (by decide +kernel) u183
lemma u185 : V 41439725990 2751463686 (inpA 4095) 6 := vtr 0x2c38c68c974c1c17c404764a8c280574868b (by decide +kernel) u183
lemma u186 : V 47883 37634 [15,240,3840,61440,4369,8738,17476,34952] 5 := vtr 0x60452c12032423c7309348 (by decide +kernel) u159
lemma u187 : V 48048 37664 [15,240,3840,61440,4369,8738,17476,34952] 5 := vtr 0x1c41062c12032423c7309348 (by decide +kernel) u159
lemma u188 : V 57582 49190 [15,240,3840,61440,4369,8738,17476,34952] 5 := vtr 0x1c41861851c13c7389348 (by decide +kernel) u159
lemma u189 : V 61152 50720 [15,240,3840,61440,4369,8738,17476,34952] 5 := vtr 0x1c41861852c12832423c7389348 (by decide +kernel) u159
lemma u190 : V 65535 55078 [15,240,3840,61440,4369,8738,17476,34952] 7 := prove_submatASV (Q:=55078) (M:=65535) (A:=[15,240,3840,61440,4369,8738,17476,34952]) (K:=7) (target:=55078) (ngoal:=10457) (m60:=9223372036854775807) (guard:=8521760) (binit:=8788065) (lanes:=[(47883,6),(48048,6),(57582,6),(61152,6)]) (by decide +kernel) (bc u186 (bc u187 (bc u188 (bc u189 ball_nil)))) (by decide +kernel)
lemma u191 : V 664694823 622600198 (inpA 4095) 7 := vtr 0x4483053873463445cc48950b4ca75060d68f64e (by decide +kernel) u190
lemma u192 : V 28791 20486 [15,240,3840,61440,4369,8738,17476,34952] 4 := vtr 0x106005304009048347343342381 (by decide +kernel) u165
lemma u193 : V 61152 50688 [15,240,3840,61440,4369,8738,17476,34952] 4 := vtr 0x3452441c93c82c72c3382281 (by decide +kernel) u165
lemma u194 : V 65295 55046 [15,240,3840,61440,4369,8738,17476,34952] 6 := vtr 0xc50070460882c12032422843c930b34a38c (by decide +kernel) u161
lemma u195 : V 48059 37634 [15,240,3840,61440,4369,8738,17476,34952] 6 := vtr 0xc52c73c62033023cc30924b34a (by decide +kernel) u167
lemma u196 : V 65535 55046 [15,240,3840,61440,4369,8738,17476,34952] 7 := prove_submatASV (Q:=55046) (M:=65535) (A:=[15,240,3840,61440,4369,8738,17476,34952]) (K:=7) (target:=55046) (ngoal:=10489) (m60:=18446744073709551615) (guard:=8521760) (binit:=8521890) (lanes:=[(28791,5),(61152,5),(65295,7),(48059,7)]) (by decide +kernel) (bc u192 (bc u193 (bc u194 (bc u195 ball_nil)))) (by decide +kernel)
lemma u197 : V 913275 830474 [31,992,31744,1015808,33825,67650,135300,270600,541200] 7 := vtr 0x24810438c4d01452894cd18638a40e28728340b48f (by decide +kernel) u196
lemma u198 : V 3003 2352 [15,240,3840,273,546,1092,2184] 4 := vtr 0x462450440492c82c7003241 (by decide +kernel) u165
lemma u199 : V 4095 3444 [15,240,3840,273,546,1092,2184] 5 := prove_submatASV (Q:=3444) (M:=4095) (A:=[15,240,3840,273,546,1092,2184]) (K:=5) (target:=3444) (ngoal:=651) (m60:=34359738367) (guard:=32) (binit:=32) (lanes:=[(3003,5)]) (by decide +kernel) (bc u198 ball_nil) (by decide +kernel)
lemma u200 : V 65520 55104 [15,240,3840,61440,4369,8738,17476,34952] 5 := vtr 0x1c41421011832c82462052873cc34a30938b (by decide +kernel) u199
lemma u201 : V 65535 55110 [15,240,3840,61440,4369,8738,17476,34952] 7 := prove_submatASV (Q:=55110) (M:=65535) (A:=[15,240,3840,61440,4369,8738,17476,34952]) (K:=7) (target:=55110) (ngoal:=10425) (m60:=9223372036854775807) (guard:=133152) (binit:=133153) (lanes:=[(65520,6),(65295,7),(48059,7)]) (by decide +kernel) (bc u200 (bc u194 (bc u195 ball_nil))) (by decide +kernel)
lemma u202 : V 777975 695430 [31,992,31744,1015808,33825,67650,135300,270600,541200] 7 := vtr 0x24814518624724438c28938a30b4d04cd40e44f (by decide +kernel) u201
lemma u203 : V 1048575 965774 [31,992,31744,1015808,33825,67650,135300,270600,541200] 8 := prove_submatASV (Q:=965774) (M:=1048575) (A:=[31,992,31744,1015808,33825,67650,135300,270600,541200]) (K:=8) (target:=965774) (ngoal:=82801) (m60:=79228162514264337593543950335) (guard:=2080) (binit:=2080) (lanes:=[(913275,8),(777975,8)]) (by decide +kernel) (bc u197 (bc u202 ball_nil)) (by decide +kernel)
lemma u204 : V 800852975 758907150 (inpA 4095) 8 := vtr 0x2ca1861c72c92c82c55cf48b4cc54e50d7546106516d3692 (by decide +kernel) u203
lemma u205 : V 1911 1618 [15,240,3840,273,546,1092,2184] 5 := vtr 0x4086045201283242247249288 (by decide +kernel) u159
lemma u206 : V 3822 1610 [15,240,3840,273,546,1092,2184] 5 := vtr 0x1c41852c12432821c7289248 (by decide +kernel) u159
lemma u207 : V 3003 538 [15,240,3840,273,546,1092,2184] 5 := vtr 0x2c7248244106241243 (by decide +kernel) u149
lemma u208 : V 3549 1112 [15,240,3840,273,546,1092,2184] 5 := vtr 0x2072c92880040060850812832c2 (by decide +kernel) u149
lemma u209 : V 4095 1626 [15,240,3840,273,546,1092,2184] 7 := prove_submatASV (Q:=1626) (M:=4095) (A:=[15,240,3840,273,546,1092,2184]) (K:=7) (target:=1626) (ngoal:=2469) (m60:=68719476735) (guard:=8521760) (binit:=8788065) (lanes:=[(1911,6),(3822,6),(3003,6),(3549,6)]) (by decide +kernel) (bc u205 (bc u206 (bc u207 (bc u208 ball_nil)))) (by decide +kernel)
lemma u210 : V 503441280 201368832 (inpA 4095) 7 := vtr 0x64970c6cb68a1c16c46836423454083c7386 (by decide +kernel) u209
lemma u211 : V 219 81 [7,56,448,3584,585,1170,2340] 3 := vtr 0x1c6104185183 (by decide +kernel) u147
lemma u212 : V 4095 2129 [7,56,448,3584,585,1170,2340] 5 := prove_submatASV (Q:=2129) (M:=4095) (A:=[7,56,448,3584,585,1170,2340]) (K:=5) (target:=2129) (ngoal:=1966) (m60:=4294967295) (guard:=32) (binit:=33) (lanes:=[(219,4)]) (by decide +kernel) (bc u211 ball_nil) (by decide +kernel)
lemma u213 : V 61166 33346 [15,240,3840,61440,4369,8738,17476,34952] 5 := vtr 0x8228838b1850c32c93cc3860c124734a384 (by decide +kernel) u212
lemma u214 : V 61695 36930 [15,240,3840,61440,4369,8738,17476,34952] 5 := vtr 0x20c808b0050030c918c3013c738a344 (by decide +kernel) u212
lemma u215 : V 1911 834 [15,240,3840,61440,4369,8738,17476,34952] 5 := vtr 0x7089048104006005081283242 (by decide +kernel) u149
lemma u216 : V 30576 4928 [15,240,3840,61440,4369,8738,17476,34952] 5 := vtr 0x347389308144346241283382 (by decide +kernel) u149
lemma u217 : V 56784 37184 [15,240,3840,61440,4369,8738,17476,34952] 5 := vtr 0x2c72892882842c63c1383302 (by decide +kernel) u149
def trbase218:TreeB:=(.branch 600 (.branch 280 (.branch 120 (.branch 40 (.leaf (40970,3,[10,8194])) (.branch 80 (.leaf (40970,3,[32776,40960])) (.leaf (40970,3,[8194,40960])))) (.branch 200 (.branch 160 (.leaf (102,3,[6,34])) (.leaf (102,3,[34,96]))) (.branch 240 (.leaf (49344,3,[16448,49152])) (.leaf (12291,3,[8194,12288]))))) (.branch 440 (.branch 360 (.branch 320 (.leaf (12291,3,[3,8194])) (.leaf (43520,3,[8704,40960]))) (.branch 400 (.leaf (43520,3,[34816,40960])) (.leaf (49344,3,[192,32896])))) (.branch 520 (.branch 480 (.leaf (57582,6,[224,8226,16452,57344])) (.leaf (102,3,[6,68]))) (.branch 560 (.leaf (1906,4,[274,368,546,1088,1792])) (.leaf (1632,3,[96,544])))))) (.branch 880 (.branch 720 (.branch 640 (.leaf (47873,4,[2816,4353,8704,35585,45056])) (.branch 680 (.leaf (20560,3,[16448,20480])) (.leaf (47883,6,[11,2816,4353,8706,34824])))) (.branch 800 (.branch 760 (.leaf (47883,4,[2816,4353,8706,39179,45056])) (.leaf (56784,6,[3328,4368,34944,53248]))) (.branch 840 (.leaf (61152,6,[224,8736,17472,57344])) (.leaf (12291,3,[4097,12288]))))) (.branch 1040 (.branch 960 (.branch 920 (.leaf (57582,6,[224,8226,32904,57344])) (.leaf (57582,6,[14,8226,16452,57344]))) (.branch 1000 (.leaf (28791,6,[112,8226,16452,28672])) (.leaf (55632,4,[80,4368,18752,35072,53248])))) (.branch 1120 (.branch 1080 (.leaf (47883,6,[2816,4353,34824,45056])) (.leaf (1911,5,[112,273,551,1092,1792]))) (.branch 1160 (.leaf (55553,3,[2304,4353,34816,53248])) (.leaf (47883,6,[11,4353,34824,45056])))))))
lemma okbase218:treeOK 65535 37698 trbase218=true:=by decide +kernel
lemma u218 : V 65535 37698 [15,240,3840,61440,4369,8738,17476,34952] 8 := prove_submatASVX (Q:=37698) (M:=65535) (A:=[15,240,3840,61440,4369,8738,17476,34952]) (K:=8) (target:=37698) (ngoal:=27837) (m60:=1152921504606846975) (guard:=2233928386592) (binit:=2304829434018) (lanes:=[(61166,6),(61695,6),(47883,6),(1911,6),(30576,6),(56784,6),(48059,7)]) (speedPick (marker5 trbase218) okbase218) (by decide +kernel) (bc u213 (bc u214 (bc u186 (bc u215 (bc u216 (bc u217 (bc u195 ball_nil))))))) (by decide +kernel)
lemma u219 : V 869010675 554435586 (inpA 4095) 8 := vtr 0x1441032c81852872c65cc48958b4ca75060d70f64e (by decide +kernel) u218
lemma u220 : V 869219520 554443776 (inpA 4095) 8 := vtr 0x4443014033422c81852872c65cc48958b4ca75060d70f64e (by decide +kernel) u218
lemma u221 : V 30583 9542 [15,240,3840,61440,4369,8738,17476,34952] 6 := vtr 0x10330600900c301344047385388 (by decide +kernel) u183
lemma u222 : V 61166 9414 [15,240,3840,61440,4369,8738,17476,34952] 6 := vtr 0x2c33c60c91cc2413440473ca282385 (by decide +kernel) u183
lemma u223 : V 1911 596 [15,240,3840,273,546,1092,2184] 5 := vtr 0x7049088044246285281243282 (by decide +kernel) u149
lemma u224 : V 3822 588 [15,240,3840,273,546,1092,2184] 5 := vtr 0x1c71492c42462852c1043 (by decide +kernel) u149
lemma u225 : V 4095 604 [15,240,3840,273,546,1092,2184] 6 := prove_submatASV (Q:=604) (M:=4095) (A:=[15,240,3840,273,546,1092,2184]) (K:=6) (target:=604) (ngoal:=3491) (m60:=34359738367) (guard:=2080) (binit:=2080) (lanes:=[(1911,6),(3822,6)]) (by decide +kernel) (bc u223 (bc u224 ball_nil)) (by decide +kernel)
lemma u226 : V 65520 9664 [15,240,3840,61440,4369,8738,17476,34952] 6 := vtr 0x3093cc38b34a1011c41831423053c8387346 (by decide +kernel) u225
lemma u227 : V 48059 8578 [15,240,3840,61440,4369,8738,17476,34952] 5 := vtr 0x230810b2050c33c930c30634730a304 (by decide +kernel) u212
lemma u228 : V 4088 240 [7,56,448,3584,585,1170,2340] 4 := vtr 0x2460c51842c92482c72832c2241 (by decide +kernel) u165
lemma u229 : V 4095 242 [7,56,448,3584,585,1170,2340] 5 := prove_submatASV (Q:=242) (M:=4095) (A:=[7,56,448,3584,585,1170,2340]) (K:=5) (target:=242) (ngoal:=3853) (m60:=34359738367) (guard:=32) (binit:=32) (lanes:=[(4088,5)]) (by decide +kernel) (bc u228 ball_nil) (by decide +kernel)
lemma u230 : V 56797 1476 [15,240,3840,61440,4369,8738,17476,34952] 5 := vtr 0x30a1042073cc1031c63c938b1023c5388 (by decide +kernel) u229
lemma u231 : V 30471 9478 [15,240,3840,61440,4369,8738,17476,34952] 5 := vtr 0x304386345207289248 (by decide +kernel) u159
lemma u232 : V 57582 8390 [15,240,3840,61440,4369,8738,17476,34952] 5 := vtr 0x3c43863453c11c71c9388 (by decide +kernel) u159
def trbase233:TreeB:=(.branch 760 (.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (771,3,[3,514])) (.leaf (170,3,[10,34]))) (.branch 120 (.leaf (771,3,[514,768])) (.leaf (170,3,[34,160])))) (.branch 240 (.branch 200 (.leaf (170,3,[136,160])) (.leaf (2448,3,[2176,2304]))) (.branch 280 (.leaf (2448,3,[144,272])) (.branch 320 (.leaf (771,3,[3,257])) (.leaf (170,3,[10,136])))))) (.branch 560 (.branch 440 (.branch 400 (.leaf (24672,3,[96,8224,24608])) (.leaf (13056,3,[768,8704]))) (.branch 480 (.leaf (18256,3,[272,592,1792,17472])) (.branch 520 (.leaf (19680,3,[224,2176,3104,17472])) (.leaf (2448,3,[144,2176]))))) (.branch 640 (.branch 600 (.leaf (3003,6,[176,546,2184,2816])) (.leaf (3536,4,[208,272,2176]))) (.branch 680 (.leaf (41120,3,[160,8224])) (.branch 720 (.leaf (3536,4,[272,2176,3328])) (.leaf (57582,6,[14,8226,16452,57344]))))))) (.branch 1160 (.branch 960 (.branch 840 (.branch 800 (.leaf (1799,4,[257,514,1792])) (.leaf (3003,6,[176,273,546,2816]))) (.branch 880 (.leaf (60942,4,[14,3584,8706,17412,60428])) (.branch 920 (.leaf (28791,4,[7,112,8226,16452,28757])) (.leaf (30471,6,[7,8706,17412,28672]))))) (.branch 1040 (.branch 1000 (.leaf (13056,3,[768,4352])) (.leaf (30576,5,[112,5904,8736,17472,28672]))) (.branch 1080 (.leaf (48048,6,[176,2816,4368,8736])) (.branch 1120 (.leaf (48048,6,[176,4368,8736,45056])) (.leaf (30471,5,[1792,4359,8706,17412,28672])))))) (.branch 1360 (.branch 1240 (.branch 1200 (.leaf (48048,6,[2816,8736,34944,45056])) (.leaf (30576,5,[1792,4464,8736,17472]))) (.branch 1280 (.leaf (48048,6,[176,2816,8736,34944])) (.branch 1320 (.leaf (30471,6,[1792,4353,17412,28672])) (.leaf (57582,5,[14,8418,16452,32904,57344]))))) (.branch 1440 (.branch 1400 (.leaf (26448,4,[272,8784,9984,17472,24576])) (.leaf (30471,5,[7,4353,9986,17412,28672]))) (.branch 1480 (.leaf (30471,6,[7,4353,8706,17412,28672])) (.branch 1520 (.leaf (57582,6,[14,8226,16452,32904,57344])) (.leaf (4095,7,[240,273,546,2184,3840]))))))))
lemma okbase233:treeOK 65535 9670 trbase233=true:=by decide +kernel
lemma u233 : V 65535 9670 [15,240,3840,61440,4369,8738,17476,34952] 8 := prove_submatASVX (Q:=9670) (M:=65535) (A:=[15,240,3840,61440,4369,8738,17476,34952]) (K:=8) (target:=9670) (ngoal:=55865) (m60:=9223372036854775807) (guard:=2233928386592) (binit:=2373548906593) (lanes:=[(30583,7),(61166,7),(65520,7),(48059,6),(56797,6),(30471,6),(57582,6)]) (speedPick (marker5 trbase233) okbase233) (by decide +kernel) (bc u221 (bc u222 (bc u226 (bc u227 (bc u230 (bc u231 (bc u232 ball_nil))))))) (by decide +kernel)
lemma u234 : V 25081939415 2231371014 (inpA 4095) 8 := vtr 0x78d89080f7ce10418528820728660970c68b64a (by decide +kernel) u233
lemma u235 : V 58888031670 2751464710 (inpA 4095) 8 := vtr 0x8cd89080f7ce1411042c528820728674970c68b64a (by decide +kernel) u233
lemma u236 : V 31458270 23068998 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 6 := vtr 0x1090cc08b04a0450480470466015c4583542 (by decide +kernel) u151
lemma u237 : V 32441280 23265600 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 6 := vtr 0x4c948c44b40a4054c84c74c66015c4583542 (by decide +kernel) u151
lemma u238 : V 426413 164100 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 5 := vtr 0x70c90881440853c1483442 (by decide +kernel) u149
lemma u239 : V 439712 168192 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 5 := vtr 0x2873493081443463053c1483442 (by decide +kernel) u149
lemma u240 : V 13631917 5243140 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 5 := vtr 0x70c90881440855015c3582 (by decide +kernel) u149
lemma u241 : V 30278528 21102848 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 5 := vtr 0x4c74894482444864456015c3582 (by decide +kernel) u149
lemma u242 : V 4095 3862 [7,56,448,3584,28672,4681,9362,18724] 5 := vtr 0x18418224310618528720c28a289 (by decide +kernel) u199
lemma u243 : V 4095 4066 [7,56,448,3584,585,1170,2340] 4 := prove_submatASV (Q:=4066) (M:=4095) (A:=[7,56,448,3584,585,1170,2340]) (K:=4) (target:=4066) (ngoal:=29) (m60:=4294967295) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u244 : V 32760 32528 [7,56,448,3584,28672,4681,9362,18724] 4 := vtr 0x18418124730a1c51c228834b2062032c938c (by decide +kernel) u243
lemma u245 : V 32767 32534 [7,56,448,3584,28672,4681,9362,18724] 6 := prove_submatASV (Q:=32534) (M:=32767) (A:=[7,56,448,3584,28672,4681,9362,18724]) (K:=6) (target:=32534) (ngoal:=233) (m60:=1125899906842623) (guard:=2080) (binit:=2144) (lanes:=[(4095,6),(32760,5)]) (by decide +kernel) (bc u242 (bc u244 ball_nil)) (by decide +kernel)
lemma u246 : V 7576807 7573574 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 6 := vtr 0x2871443ca50d2c828540b54e5092c644c58f (by decide +kernel) u245
lemma u247 : V 3003 770 [15,240,3840,61440,4369,8738,17476,34952] 3 := vtr 0x1c61041c51c32c92c7248 (by decide +kernel) u163
lemma u248 : V 56784 37120 [15,240,3840,61440,4369,8738,17476,34952] 3 := vtr 0x1861c42832c12023893c7308 (by decide +kernel) u163
lemma u249 : V 61166 41478 [15,240,3840,61440,4369,8738,17476,34952] 5 := vtr 0x18a2813840871cc1c33c63893cb1c2345 (by decide +kernel) u229
lemma u250 : V 1911 774 [15,240,3840,61440,4369,8738,17476,34952] 4 := vtr 0x106005204189088287003241 (by decide +kernel) u165
lemma u251 : V 28791 12294 [15,240,3840,61440,4369,8738,17476,34952] 4 := vtr 0x106005304189088387003341 (by decide +kernel) u165
lemma u252 : V 65295 45830 [15,240,3840,61440,4369,8738,17476,34952] 6 := vtr 0x2c928c0c50880070463c1384303342 (by decide +kernel) u151
lemma u253 : V 56589 37124 [15,240,3840,61440,4369,8738,17476,34952] 5 := vtr 0x2c72892880860053c1383302 (by decide +kernel) u149
lemma u254 : V 65535 45830 [15,240,3840,61440,4369,8738,17476,34952] 7 := prove_submatASV (Q:=45830) (M:=65535) (A:=[15,240,3840,61440,4369,8738,17476,34952]) (K:=7) (target:=45830) (ngoal:=19705) (m60:=9223372036854775807) (guard:=2233928386592) (binit:=2302681946339) (lanes:=[(3003,4),(56784,4),(61166,6),(1911,5),(28791,5),(65295,7),(56589,6)]) (by decide +kernel) (bc u247 (bc u248 (bc u249 (bc u250 (bc u251 (bc u252 (bc u253 ball_nil))))))) (by decide +kernel)
lemma u255 : V 29224800 20021568 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 7 := vtr 0x3884cc24461034748b2035cf48560914150d4c640a34254e (by decide +kernel) u254
lemma u256 : V 15855 4422 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 6 := vtr 0x2883452c730600404330c30b30a (by decide +kernel) u167
lemma u257 : V 31710 4422 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 6 := vtr 0x3883452c730634434104324c24b38a (by decide +kernel) u167
lemma u258 : V 766128 209056 [15,240,3840,61440,983040,69905,139810,279620,559240] 4 := vtr 0x3c13023434c44054461c7408449 (by decide +kernel) u157
lemma u259 : V 61695 28838 [15,240,3840,61440,983040,69905,139810,279620,559240] 6 := vtr 0x90cc08b04a3013c4383342 (by decide +kernel) u151
lemma u260 : V 983295 458918 [15,240,3840,61440,983040,69905,139810,279620,559240] 6 := vtr 0x90cc08b04a4014c4483442 (by decide +kernel) u151
lemma u261 : V 61152 25760 [15,240,3840,61440,983040,69905,139810,279620,559240] 5 := vtr 0x2c42462853c13433821c7249 (by decide +kernel) u159
lemma u262 : V 855504 328832 [15,240,3840,61440,983040,69905,139810,279620,559240] 5 := vtr 0x2072c92881042862c54014c3482 (by decide +kernel) u149
lemma u263 : V 489335 488486 [15,240,3840,61440,983040,69905,139810,279620,559240] 6 := vtr 0x20710430a40d40814534b44e44944638c48f (by decide +kernel) u245
lemma u264 : V 1048575 488614 [15,240,3840,61440,983040,69905,139810,279620,559240] 8 := prove_submatASV (Q:=488614) (M:=1048575) (A:=[15,240,3840,61440,983040,69905,139810,279620,559240]) (K:=8) (target:=488614) (ngoal:=559961) (m60:=633825300114114700748351602687) (guard:=34905131040) (binit:=36012955747) (lanes:=[(766128,5),(61695,7),(983295,7),(61152,6),(855504,6),(489335,7)]) (by decide +kernel) (bc u258 (bc u259 (bc u260 (bc u261 (bc u262 (bc u263 ball_nil)))))) (by decide +kernel)
lemma u265 : V 16236015 7573830 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 8 := vtr 0x34c4905d420828948d51114534a50e55218648b54f593587 (by decide +kernel) u264
lemma u266 : V 1014720 201024 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 6 := vtr 0x3883452c73064c448140344224c24b38a (by decide +kernel) u167
lemma u267 : V 1911 595 [15,240,3840,61440,4369,8738,17476,34952] 5 := vtr 0x284206245081249248 (by decide +kernel) u159
lemma u268 : V 30576 12880 [15,240,3840,61440,4369,8738,17476,34952] 5 := vtr 0x284206245381303342249248 (by decide +kernel) u159
lemma u269 : V 57582 41026 [15,240,3840,61440,4369,8738,17476,34952] 5 := vtr 0xc70890480440460453c1383342 (by decide +kernel) u149
lemma u270 : V 61152 41536 [15,240,3840,61440,4369,8738,17476,34952] 5 := vtr 0x2c72892482442c62c53c1383342 (by decide +kernel) u149
lemma u271 : V 65535 45651 [15,240,3840,61440,4369,8738,17476,34952] 7 := prove_submatASV (Q:=45651) (M:=65535) (A:=[15,240,3840,61440,4369,8738,17476,34952]) (K:=7) (target:=45651) (ngoal:=19884) (m60:=18446744073709551615) (guard:=8521760) (binit:=8788065) (lanes:=[(1911,6),(30576,6),(57582,6),(61152,6)]) (by decide +kernel) (bc u267 (bc u268 (bc u269 (bc u270 ball_nil)))) (by decide +kernel)
lemma u272 : V 987135 721491 [15,240,3840,61440,983040,69905,139810,279620,559240] 7 := vtr 0x4d048f40d44e (by decide +kernel) u271
lemma u273 : V 1048560 733776 [15,240,3840,61440,983040,69905,139810,279620,559240] 7 := vtr 0x3c43833013424d048f40d44e (by decide +kernel) u271
lemma u274 : V 3647 1579 [7,56,448,3584,585,1170,2340] 4 := vtr 0x812c42852462472882c9 (by decide +kernel) u157
lemma u275 : V 4095 1707 [7,56,448,3584,585,1170,2340] 5 := prove_submatASV (Q:=1707) (M:=4095) (A:=[7,56,448,3584,585,1170,2340]) (K:=5) (target:=1707) (ngoal:=2388) (m60:=34359738367) (guard:=32) (binit:=32) (lanes:=[(3647,5)]) (by decide +kernel) (bc u274 ball_nil) (by decide +kernel)
lemma u276 : V 30583 12883 [15,240,3840,61440,983040,69905,139810,279620,559240] 5 := vtr 0x28938c18628730a10430834b345 (by decide +kernel) u275
lemma u277 : V 3647 2577 [7,56,448,3584,585,1170,2340] 5 := vtr 0x870490081441062c1283242 (by decide +kernel) u149
lemma u278 : V 4095 2641 [7,56,448,3584,585,1170,2340] 5 := prove_submatASV (Q:=2641) (M:=4095) (A:=[7,56,448,3584,585,1170,2340]) (K:=5) (target:=2641) (ngoal:=1454) (m60:=34359738367) (guard:=32) (binit:=31) (lanes:=[(3647,6)]) (by decide +kernel) (bc u277 ball_nil) (by decide +kernel)
lemma u279 : V 975086 663618 [15,240,3840,61440,983040,69905,139810,279620,559240] 5 := vtr 0xc33c91c64cc0c238818548b0c134738444a (by decide +kernel) u278
lemma u280 : V 4095 595 [15,240,3840,61440,4369,8738,17476,34952] 6 := vtr 0x2c8285207246081 (by decide +kernel) u167
lemma u281 : V 65535 12883 [15,240,3840,61440,4369,8738,17476,34952] 6 := prove_submatASV (Q:=12883) (M:=65535) (A:=[15,240,3840,61440,4369,8738,17476,34952]) (K:=6) (target:=12883) (ngoal:=52652) (m60:=9223372036854775807) (guard:=32) (binit:=31) (lanes:=[(4095,7)]) (by decide +kernel) (bc u280 ball_nil) (by decide +kernel)
lemma u282 : V 65535 12883 [15,240,3840,61440,983040,69905,139810,279620,559240] 6 := vtr 0x0 (by decide +kernel) u281
lemma u283 : V 61695 45139 [15,240,3840,61440,4369,8738,17476,34952] 6 := vtr 0xc908c04b00a1c51881473c1384343302 (by decide +kernel) u151
lemma u284 : V 65535 45907 [15,240,3840,61440,4369,8738,17476,34952] 6 := prove_submatASV (Q:=45907) (M:=65535) (A:=[15,240,3840,61440,4369,8738,17476,34952]) (K:=6) (target:=45907) (ngoal:=19628) (m60:=9223372036854775807) (guard:=32) (binit:=31) (lanes:=[(61695,7)]) (by decide +kernel) (bc u283 ball_nil) (by decide +kernel)
lemma u285 : V 1044735 733267 [15,240,3840,61440,983040,69905,139810,279620,559240] 6 := vtr 0x3cc38b34a3094d048f44e40d (by decide +kernel) u284
lemma u286 : V 4095 1675 [7,56,448,3584,585,1170,2340] 4 := prove_submatASV (Q:=1675) (M:=4095) (A:=[7,56,448,3584,585,1170,2340]) (K:=4) (target:=1675) (ngoal:=2420) (m60:=68719476735) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u287 : V 48059 12819 [15,240,3840,61440,983040,69905,139810,279620,559240] 4 := vtr 0x2c91c60c33cc3c710430a30830534b (by decide +kernel) u286
lemma u288 : V 29183 20505 [7,56,448,3584,28672,4681,9362,18724] 5 := vtr 0x1ca04134410720c38638910b305348 (by decide +kernel) u229
lemma u289 : V 32767 21017 [7,56,448,3584,28672,4681,9362,18724] 5 := prove_submatASV (Q:=21017) (M:=32767) (A:=[7,56,448,3584,28672,4681,9362,18724]) (K:=5) (target:=21017) (ngoal:=11750) (m60:=18014398509481983) (guard:=32) (binit:=31) (lanes:=[(29183,6)]) (by decide +kernel) (bc u288 ball_nil) (by decide +kernel)
lemma u290 : V 908765 594001 [15,240,3840,61440,983040,69905,139810,279620,559240] 5 := vtr 0x28808238b48e1852c90c33cc4cf4c63c730a40d3c4 (by decide +kernel) u289
def trbase291:TreeB:=(.branch 160 (.branch 80 (.branch 40 (.leaf (13104,4,[48,768,8736,8752])) (.leaf (13104,4,[48,768,4368,8752]))) (.branch 120 (.leaf (24672,3,[96,8224])) (.leaf (30583,6,[112,1792,8738,17476])))) (.branch 240 (.branch 200 (.leaf (975086,6,[224,139298,557192,917504])) (.leaf (24672,3,[32,96,16448]))) (.branch 280 (.leaf (975086,5,[224,139490,278596,917504])) (.branch 320 (.leaf (65535,6,[240,4369,8738,17476,20292])) (.leaf (30583,6,[112,1792,4369,17476]))))))
lemma okbase291:treeOK 1048575 733779 trbase291=true:=by decide +kernel
lemma u291 : V 1048575 733779 [15,240,3840,61440,983040,69905,139810,279620,559240] 8 := prove_submatASVX (Q:=733779) (M:=1048575) (A:=[15,240,3840,61440,983040,69905,139810,279620,559240]) (K:=8) (target:=733779) (ngoal:=314796) (m60:=1267650600228229401496703205375) (guard:=142971416741920) (binit:=151974759245856) (lanes:=[(987135,8),(1048560,8),(30583,6),(975086,6),(65535,7),(1044735,7),(48059,5),(908765,6)]) (speedPick (marker5 trbase291) okbase291) (by decide +kernel) (bc u272 (bc u273 (bc u276 (bc u279 (bc u282 (bc u285 (bc u287 (bc u290 ball_nil)))))))) (by decide +kernel)
lemma u292 : V 32472030 23269702 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 8 := vtr 0x38c1044d024861434b10348f2075d35c904140d5c555154a5c244e546592 (by decide +kernel) u291
def trbase293:TreeB:=(.branch 2640 (.branch 1320 (.branch 640 (.branch 320 (.branch 160 (.branch 80 (.branch 40 (.leaf (295200,3,[288,262400])) (.leaf (6342,4,[192,2114,4292,6144]))) (.branch 120 (.leaf (6342,4,[192,4228,6144])) (.leaf (34819,3,[3,2048,2050])))) (.branch 240 (.branch 200 (.leaf (396,3,[264,384])) (.leaf (6336,3,[192,2112]))) (.branch 280 (.leaf (6336,3,[192,4224])) (.leaf (622611,3,[32769,524304,622592]))))) (.branch 480 (.branch 400 (.branch 360 (.leaf (25166592,3,[768,8388864])) (.leaf (624643,4,[3,2048,32769,67586]))) (.branch 440 (.leaf (9437472,3,[288,8388864])) (.leaf (465088,4,[192,6144,67648,135296,458752])))) (.branch 560 (.branch 520 (.leaf (29361052,5,[896,4194436,8388872,29360128])) (.leaf (396,3,[132,384]))) (.branch 600 (.leaf (393600,3,[384,262400])) (.leaf (202944,4,[192,6144,67648,135360])))))) (.branch 960 (.branch 800 (.branch 720 (.branch 680 (.leaf (26772265,6,[800,557056,1081377,17302016,26214400])) (.leaf (295200,3,[288,32800,262432]))) (.branch 760 (.leaf (6358,4,[22,192,2114,4228,6144])) (.leaf (495,5,[132,264,330,480])))) (.branch 880 (.branch 840 (.leaf (360800,4,[352,32800,262400])) (.leaf (27034400,5,[800,8651008,25953024,26214400]))) (.branch 920 (.leaf (18892818,3,[18,18432,2099202])) (.leaf (202944,4,[192,6144,135296]))))) (.branch 1120 (.branch 1040 (.branch 1000 (.leaf (396,3,[12,264])) (.leaf (426413,5,[416,429,131204,262408]))) (.branch 1080 (.leaf (624643,3,[3,32769,67586,622592])) (.leaf (9437472,3,[288,1048608,8388896])))) (.branch 1200 (.branch 1160 (.leaf (6297792,4,[192,6144,2099264,4198592])) (.leaf (14798,6,[448,4228,8456,14336]))) (.branch 1240 (.leaf (26771457,4,[557056,8388608,17301504,26214400])) (.branch 1280 (.leaf (27034425,6,[800,819200,8651016,17302032,26214400])) (.leaf (295200,3,[262400,294912])))))))) (.branch 1960 (.branch 1640 (.branch 1480 (.branch 1400 (.branch 1360 (.leaf (29389696,5,[896,4199296,8397056,29360128])) (.leaf (27033625,4,[8650760,9207816,17301520,26214400]))) (.branch 1440 (.leaf (25166592,3,[8388864,25165824])) (.leaf (23254,4,[22,2114,4804,16912,22528])))) (.branch 1560 (.branch 1520 (.leaf (761056,6,[224,33824,67648,135296,753664])) (.leaf (295211,5,[11,288,262408,262410]))) (.branch 1600 (.leaf (7399,5,[224,2114,4228,7392])) (.leaf (6297792,4,[192,6144,4198528]))))) (.branch 1800 (.branch 1720 (.branch 1680 (.leaf (14798,5,[14,448,2114,4548,8456])) (.leaf (439712,5,[416,135584,270592,425984]))) (.branch 1760 (.leaf (439712,5,[416,13728,135296,270592])) (.leaf (20447235,4,[3,2621442,17301504])))) (.branch 1880 (.branch 1840 (.leaf (12597504,4,[14336,8397056,12587008])) (.leaf (29361052,5,[896,4195204,8388872,29360128]))) (.branch 1920 (.leaf (426413,5,[416,131492,262408,425984])) (.leaf (31710,6,[960,2114,4228,8456,30984])))))) (.branch 2280 (.branch 2120 (.branch 2040 (.branch 2000 (.leaf (462,4,[132,264,448])) (.leaf (11536387,3,[3,1048577,2099202,11534336]))) (.branch 2080 (.leaf (15855,6,[480,2114,4228,8456,15624])) (.leaf (23254,5,[704,2114,4228,23232])))) (.branch 2200 (.branch 2160 (.leaf (12672,3,[384,8448])) (.leaf (688261,3,[5,32769,131204,688128]))) (.branch 2240 (.leaf (7399,4,[7,1249,2114,4228,7168])) (.leaf (6336,3,[2112,6144]))))) (.branch 2440 (.branch 2360 (.branch 2320 (.leaf (29361052,5,[896,924,4194436,8388872])) (.leaf (29389696,5,[896,4198528,8397056,29360128]))) (.branch 2400 (.leaf (31710,6,[960,2114,4228,8456,30852])) (.leaf (744128,5,[704,23232,67648,135296])))) (.branch 2520 (.branch 2480 (.leaf (913248,6,[864,33824,67648,290048])) (.leaf (27060000,6,[800,819200,8659200,17318688,26214400]))) (.branch 2560 (.leaf (426413,6,[416,32801,131204,425984])) (.branch 2600 (.leaf (777952,5,[736,34528,67648,135296,753664])) (.leaf (372075,6,[11,352,67650,273672]))))))))) (.branch 3960 (.branch 3280 (.branch 2960 (.branch 2800 (.branch 2720 (.branch 2680 (.leaf (777952,6,[736,23552,33824,67648,135296])) (.leaf (688276,3,[128,32788,131204,688128]))) (.branch 2760 (.leaf (777975,6,[736,67650,135300,541207,753664])) (.leaf (14798,6,[448,2114,8456,14336])))) (.branch 2880 (.branch 2840 (.leaf (30409661,6,[1049505,4194436,8388872,30408704])) (.leaf (236775,6,[7,224,7168,67650,135300]))) (.branch 2920 (.leaf (11534688,4,[352,1048608,8388864])) (.leaf (473536,6,[448,14336,67648,270592]))))) (.branch 3120 (.branch 3040 (.branch 3000 (.leaf (236768,5,[224,7168,135296,230432])) (.leaf (295200,3,[32800,294912]))) (.branch 3080 (.leaf (459200,4,[131200,262400,458752])) (.leaf (27034425,6,[800,819200,8651016,17302320,26214400])))) (.branch 3200 (.branch 3160 (.leaf (23254,4,[22,2114,4228,17104,22528])) (.leaf (27034400,5,[800,1082144,8651008,26214400]))) (.branch 3240 (.leaf (31389600,6,[950272,4330400,8680704,17318400,30408704])) (.leaf (362499,4,[3,32769,262144,360448])))))) (.branch 3600 (.branch 3440 (.branch 3360 (.branch 3320 (.leaf (27034400,6,[819200,1081376,8651008,26214400])) (.leaf (14694848,6,[448,14336,2099264,8397056]))) (.branch 3400 (.leaf (20565011,6,[19,19456,622592,1082369,2164738])) (.leaf (492015,6,[480,131204,262408,491586])))) (.branch 3520 (.branch 3480 (.leaf (465344,5,[448,67648,135296,268544])) (.leaf (439712,5,[416,135296,270592,434432]))) (.branch 3560 (.leaf (22544389,4,[5,4718596,17301504])) (.leaf (14694848,5,[14336,2099264,4198528,8397248,14680064]))))) (.branch 3760 (.branch 3680 (.branch 3640 (.leaf (426413,5,[416,131204,262408,426248])) (.leaf (14694848,6,[448,14336,4198528,8397056]))) (.branch 3720 (.leaf (473536,5,[448,14336,67648,135296,467200])) (.leaf (362859,6,[11,352,67650,262408,360448])))) (.branch 3840 (.branch 3800 (.leaf (1050627,3,[3,2048,2050])) (.leaf (9437472,3,[8388864,8388896,9437184]))) (.branch 3880 (.leaf (439712,6,[416,13312,33824,135296,425984])) (.branch 3920 (.leaf (6343,4,[7,2114,4292,4293,6144])) (.leaf (28142400,6,[832,851968,2189376,8659200,27262976])))))))) (.branch 4600 (.branch 4280 (.branch 4120 (.branch 4040 (.branch 4000 (.leaf (301,3,[33,264,288])) (.leaf (6336,3,[4224,6144]))) (.branch 4080 (.leaf (990,5,[132,264,330,960])) (.leaf (13631917,5,[416,429,4194436,8388872])))) (.branch 4200 (.branch 4160 (.leaf (11537410,3,[1049602,2099202,8388608,11534336])) (.leaf (473536,6,[448,14336,135296,270592]))) (.branch 4240 (.leaf (727232,4,[192,6144,67648,135296,720896])) (.leaf (11536387,4,[3,1048577,8388608,11534336]))))) (.branch 4440 (.branch 4360 (.branch 4320 (.leaf (31710,5,[960,4228,9160,10570,30720])) (.leaf (30053920,6,[33824,688128,4330016,8393728,29360128]))) (.branch 4400 (.leaf (27034425,6,[800,8651033,17302032,26214400])) (.leaf (20988608,4,[704,16794112,20971648])))) (.branch 4520 (.branch 4480 (.leaf (30307200,6,[896,4329600,9314560,29360128])) (.leaf (473536,5,[448,14336,135296,270592,460864]))) (.branch 4560 (.leaf (13631917,5,[416,4194436,5243045,13631488])) (.leaf (31488990,6,[960,2099266,8397064,31461508,31461534])))))) (.branch 4920 (.branch 4760 (.branch 4680 (.branch 4640 (.leaf (14798,6,[14,448,2114,8456])) (.leaf (14694848,5,[448,14336,2099264,4198528,14688512]))) (.branch 4720 (.leaf (11545963,6,[11,352,2099266,8400136])) (.leaf (11545952,4,[352,1049952,2108480,8397056,11534336])))) (.branch 4840 (.branch 4800 (.leaf (30278528,5,[896,4326272,8651008,29360128])) (.leaf (27060000,6,[800,820000,1082400,8659200,26214400]))) (.branch 4880 (.leaf (426413,6,[13,32801,131204,262408,425984])) (.leaf (13645216,5,[416,13728,4198528,8397056]))))) (.branch 5080 (.branch 5000 (.branch 4960 (.leaf (14542,4,[192,2114,4228,14336])) (.leaf (13631917,4,[297,416,8388872]))) (.branch 5040 (.leaf (29361052,5,[896,4194436,20972180,29360128])) (.leaf (507375,7,[480,15360,67650,270600,495748])))) (.branch 5160 (.branch 5120 (.leaf (507375,7,[15,480,67650,270600,495748])) (.leaf (7347431,6,[7,224,7168,2099266,4198532]))) (.branch 5200 (.leaf (27060000,5,[800,1082400,8676608,9233664,26214400])) (.branch 5240 (.leaf (29223963,6,[27648,1082369,2164738,9281544,28311552])) (.leaf (236775,6,[7,224,7168,67650,135396]))))))))))
lemma okbase293:treeOK 33554431 24351046 trbase293=true:=by decide +kernel
lemma u293 : V 33554431 24351046 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 10 := prove_submatASVX (Q:=24351046) (M:=33554431) (A:=[31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]) (K:=10) (target:=24351046) (ngoal:=9203385) (m60:=91343852333181432387730302044767688728495783935) (guard:=153514389792333863454752) (binit:=158459325022219703306467) (lanes:=[(31458270,7),(32441280,7),(426413,6),(439712,6),(13631917,6),(30278528,6),(7576807,7),(29224800,8),(15855,7),(31710,7),(16236015,9),(1014720,7),(32472030,9)]) (speedPick (marker5 trbase293) okbase293) (by decide +kernel) (bc u236 (bc u237 (bc u238 (bc u239 (bc u240 (bc u241 (bc u246 (bc u255 (bc u256 (bc u257 (bc u265 (bc u266 (bc u292 ball_nil))))))))))))) (by decide +kernel)
lemma u294 : V 1039654781 758416652 (inpA 4095) 10 := vtr 0x44f30b40e44c3cd14514408214344a1863c93c74485d44905935115527597557186966d7 (by decide +kernel) u293
lemma u295 : V 66537656189 9348318476 (inpA 4095) 10 := vtr 0x8cf78b88e80c84d14514408214380a1867897878085d44905935115527597557186966d7 (by decide +kernel) u293
lemma u296 : V 187 146 [15,240,17,34,68,136] 3 := vtr 0x20c60041011c51c3 (by decide +kernel) u147
lemma u297 : V 255 214 [15,240,17,34,68,136] 4 := prove_submatASV (Q:=214) (M:=255) (A:=[15,240,17,34,68,136]) (K:=4) (target:=214) (ngoal:=41) (m60:=32767) (guard:=32) (binit:=32) (lanes:=[(187,4)]) (by decide +kernel) (bc u296 ball_nil) (by decide +kernel)
lemma u298 : V 884763 819210 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 4 := vtr 0x1041033c54c8406487 (by decide +kernel) u297
lemma u299 : V 65520 18208 [15,240,3840,61440,4369,8738,17476,34952] 5 := vtr 0x1ca1011841473cc3033863493cb3423c5 (by decide +kernel) u229
lemma u300 : V 28791 16422 [15,240,3840,61440,4369,8738,17476,34952] 4 := vtr 0x106185184309388347003002 (by decide +kernel) u165
lemma u301 : V 65535 18214 [15,240,3840,61440,4369,8738,17476,34952] 6 := prove_submatASV (Q:=18214) (M:=65535) (A:=[15,240,3840,61440,4369,8738,17476,34952]) (K:=6) (target:=18214) (ngoal:=47321) (m60:=9223372036854775807) (guard:=2080) (binit:=2144) (lanes:=[(65520,6),(28791,5)]) (by decide +kernel) (bc u299 (bc u300 ball_nil)) (by decide +kernel)
lemma u302 : V 30439357 8402060 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 6 := vtr 0x24814520724661050d5cf58e2442432425cc28958b50a (by decide +kernel) u301
lemma u303 : V 487543 290854 [15,240,3840,61440,983040,69905,139810,279620,559240] 5 := vtr 0x40410230344834748c34a30938b (by decide +kernel) u199
lemma u304 : V 975086 319526 [15,240,3840,61440,983040,69905,139810,279620,559240] 5 := vtr 0x4c41c24c13c344844534748c34a3c938b (by decide +kernel) u199
lemma u305 : V 30583 18290 [15,240,3840,61440,4369,8738,17476,34952] 4 := vtr 0x30410720a34514820b38634934c (by decide +kernel) u243
lemma u306 : V 61695 16498 [15,240,3840,61440,4369,8738,17476,34952] 5 := vtr 0xca0840473cc3033863491cb102388 (by decide +kernel) u229
lemma u307 : V 65535 20338 [15,240,3840,61440,4369,8738,17476,34952] 6 := prove_submatASV (Q:=20338) (M:=65535) (A:=[15,240,3840,61440,4369,8738,17476,34952]) (K:=6) (target:=20338) (ngoal:=45197) (m60:=9223372036854775807) (guard:=2080) (binit:=2081) (lanes:=[(30583,5),(61695,6)]) (by decide +kernel) (bc u305 (bc u306 ball_nil)) (by decide +kernel)
lemma u308 : V 1048560 325408 [15,240,3840,61440,983040,69905,139810,279620,559240] 6 := vtr 0x4d01c42c84cc40d10120540944e14224644a48f18328748b (by decide +kernel) u307
lemma u309 : V 1048575 325414 [15,240,3840,61440,983040,69905,139810,279620,559240] 7 := prove_submatASV (Q:=325414) (M:=1048575) (A:=[15,240,3840,61440,983040,69905,139810,279620,559240]) (K:=7) (target:=325414) (ngoal:=723161) (m60:=633825300114114700748351602687) (guard:=133152) (binit:=133217) (lanes:=[(487543,6),(975086,6),(1048560,7)]) (by decide +kernel) (bc u303 (bc u304 (bc u308 ball_nil))) (by decide +kernel)
lemma u310 : V 31389629 9352332 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 7 := vtr 0x61424810438c61051114528960d59224608260a58e5d328760358b5cf (by decide +kernel) u309
lemma u311 : V 61695 57383 [15,240,3840,61440,4369,8738,17476,34952] 5 := vtr 0x1c41021811431861853cc30a38934b (by decide +kernel) u199
lemma u312 : V 47883 41731 [15,240,3840,61440,4369,8738,17476,34952] 4 := vtr 0xc10c20c32c42052463c7308349 (by decide +kernel) u157
lemma u313 : V 56589 50437 [15,240,3840,61440,4369,8738,17476,34952] 4 := vtr 0xc10c22c42052863c7308389 (by decide +kernel) u157
lemma u314 : V 65535 59175 [15,240,3840,61440,4369,8738,17476,34952] 6 := prove_submatASV (Q:=59175) (M:=65535) (A:=[15,240,3840,61440,4369,8738,17476,34952]) (K:=6) (target:=59175) (ngoal:=6360) (m60:=1152921504606846975) (guard:=133152) (binit:=137312) (lanes:=[(61695,6),(47883,5),(56589,5)]) (by decide +kernel) (bc u311 (bc u312 (bc u313 ball_nil))) (by decide +kernel)
lemma u315 : V 1014750 931982 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 6 := vtr 0x24818520724620404120320238c38934b30a4d040d48f44e (by decide +kernel) u314
lemma u316 : V 3003 291 [15,240,3840,273,546,1092,2184] 4 := vtr 0x1c61c42c92c82472c3002 (by decide +kernel) u165
lemma u317 : V 4095 1319 [15,240,3840,273,546,1092,2184] 5 := prove_submatASV (Q:=1319) (M:=4095) (A:=[15,240,3840,273,546,1092,2184]) (K:=5) (target:=1319) (ngoal:=2776) (m60:=68719476735) (guard:=2080) (binit:=2080) (lanes:=[(1911,5),(3003,5)]) (by decide +kernel) (bc u173 (bc u316 ball_nil)) (by decide +kernel)
lemma u318 : V 31458270 10485902 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 5 := vtr 0x24818520724660c5495cb58a544041543542 (by decide +kernel) u317
lemma u319 : V 31488960 10500224 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 5 := vtr 0x24818520724660c5495cb58a384601343302 (by decide +kernel) u317
lemma u320 : V 29224800 11316224 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 7 := vtr 0x24860438c4d01455012894cd18654238a40e2875c340b48f (by decide +kernel) u196
lemma u321 : V 777975 695430 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 7 := vtr 0x24814518624724438c28938a30b4d04cd40e44f (by decide +kernel) u201
lemma u322 : V 7569415 2260998 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 5 := vtr 0x5045865453c7449408 (by decide +kernel) u159
lemma u323 : V 23812096 2758656 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 5 := vtr 0x6045865453813032c24c7449408 (by decide +kernel) u159
lemma u324 : V 7569632 2261120 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 5 := vtr 0x1471495045465853c1403442 (by decide +kernel) u149
lemma u325 : V 23790272 2752640 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 5 := vtr 0x2472496045465854c1403442 (by decide +kernel) u149
lemma u326 : V 7576583 2268166 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 6 := vtr 0x5050073c628858144230454944b40a (by decide +kernel) u161
lemma u327 : V 15139278 10879118 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 6 := vtr 0x1854075460482014835c25c944b58a48c (by decide +kernel) u161
lemma u328 : V 15153600 10893440 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 6 := vtr 0x1854075462c82014835c23442c944b58a30c (by decide +kernel) u161
lemma u329 : V 16220175 10911758 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 6 := vtr 0x5055875465c83c944b40a48c (by decide +kernel) u161
lemma u330 : V 912411 830474 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 6 := vtr 0x70460c83812832c23444c93cb40a48c (by decide +kernel) u161
lemma u331 : V 32440350 11403278 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 6 := vtr 0x6055875465c86014c944b40a48c (by decide +kernel) u161
def trbase332:TreeB:=(.branch 1960 (.branch 960 (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (25625,3,[1025,16400,25600])) (.branch 80 (.leaf (98307,3,[65538,98304])) (.leaf (12595584,4,[384,4198528,12582912])))) (.branch 160 (.leaf (12583308,4,[384,4194436,12582912])) (.branch 200 (.leaf (12583296,3,[384,4194432])) (.leaf (12583296,3,[384,8388864]))))) (.branch 360 (.branch 280 (.leaf (608256,3,[67584,589824,606208])) (.branch 320 (.leaf (6291654,4,[192,2097218,6291456])) (.leaf (12583296,3,[4194432,4194688,12582912])))) (.branch 400 (.leaf (19464192,3,[589824,2162688])) (.branch 440 (.leaf (360715,5,[65538,262408,360448,360704])) (.leaf (6291648,3,[2097216,6291456])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (12595584,4,[384,8397056,12582912])) (.branch 560 (.leaf (360744,3,[32808,65536,262408,360448])) (.leaf (589842,3,[65538,589824,589840])))) (.branch 640 (.leaf (98307,3,[3,65538])) (.branch 680 (.leaf (13631917,4,[416,4194436,8388872,13631488])) (.leaf (642048,4,[67584,540672,622592]))))) (.branch 840 (.branch 760 (.leaf (98307,3,[32769,98304])) (.branch 800 (.leaf (6291648,3,[192,2097216])) (.leaf (492015,6,[480,65602,262408,491652])))) (.branch 880 (.leaf (12583308,4,[384,8388872,12582912])) (.branch 920 (.leaf (360713,3,[9,32769,262408,360448])) (.leaf (608256,3,[540672,589824]))))))) (.branch 1440 (.branch 1200 (.branch 1080 (.branch 1000 (.leaf (13645229,6,[13,416,4198532,8397064,13631488])) (.branch 1040 (.leaf (7569632,6,[224,229376,2162752,4325504])) (.leaf (589842,3,[18,65538])))) (.branch 1120 (.leaf (6914208,4,[32928,622592,2162688,4194432,6815744])) (.branch 1160 (.leaf (4326432,3,[4194304,4325376,4325408])) (.leaf (3244032,3,[98304,2162688]))))) (.branch 1320 (.branch 1240 (.leaf (360459,4,[32769,65538,360448])) (.branch 1280 (.leaf (12583296,3,[8388864,12582912])) (.leaf (98307,3,[3,32769])))) (.branch 1360 (.leaf (3163136,3,[16384,17408,1049600])) (.branch 1400 (.leaf (234501,3,[5,65536,233476])) (.leaf (23790272,6,[704,720896,2162752,4325504])))))) (.branch 1680 (.branch 1560 (.branch 1480 (.leaf (30439328,5,[29696,4198528,8397056,30409760])) (.branch 1520 (.leaf (360715,4,[11,32769,65538,262408,360448])) (.leaf (360811,4,[11,65602,262408,360514])))) (.branch 1600 (.leaf (878592,4,[67584,540672,851968])) (.branch 1640 (.leaf (98307,3,[65538,98304,98305])) (.leaf (12976512,4,[384,4325504,12582912]))))) (.branch 1800 (.branch 1720 (.leaf (29389696,4,[896,4198528,8397056,16806400,29360128])) (.branch 1760 (.leaf (328064,3,[65536,262400,327680])) (.leaf (6488064,3,[196608,4325376])))) (.branch 1880 (.branch 1840 (.leaf (14071200,5,[1082400,4624512,4624800,13631488])) (.leaf (6488064,3,[4325376,6291456]))) (.branch 1920 (.leaf (16220175,6,[491520,2162690,4325380,8880136,15728640])) (.leaf (15139264,5,[2555968,4325504,8651008,14680064])))))))) (.branch 2960 (.branch 2440 (.branch 2200 (.branch 2080 (.branch 2000 (.leaf (29361052,4,[896,4194436,8388872,16777756,29360128])) (.branch 2040 (.leaf (23789590,5,[22,2162690,2818050,4325380,23068672])) (.leaf (25865,4,[9,1025,16384,25600])))) (.branch 2120 (.leaf (30439328,6,[928,1049632,4198528,8397056,30408704])) (.branch 2160 (.leaf (13631917,4,[416,1048621,4194436,8388872,13631488])) (.leaf (852250,5,[65538,262408,851968,852224]))))) (.branch 2320 (.branch 2240 (.leaf (642048,4,[19456,67584,540672,624640])) (.branch 2280 (.leaf (15139264,6,[448,458752,2162752,4325504,8651008])) (.leaf (608256,3,[18432,540672])))) (.branch 2360 (.leaf (20564992,6,[622592,2164736,17317888,19922944])) (.branch 2400 (.leaf (17417,3,[16384,17408,17409])) (.leaf (24871648,6,[753664,2162752,4325504,24642048])))))) (.branch 2680 (.branch 2560 (.branch 2480 (.leaf (609281,5,[1025,67584,84992,589824])) (.branch 2520 (.leaf (29223963,6,[27648,844825,884736,1082369,17317904])) (.leaf (20514816,4,[2164736,17367040,19922944])))) (.branch 2600 (.leaf (7569414,5,[229376,2162690,4325380,7372800])) (.branch 2640 (.leaf (31388701,6,[29696,5148676,6198277,17317904,30408704])) (.leaf (642067,6,[19,19456,33793,540688,622592]))))) (.branch 2800 (.branch 2720 (.leaf (13661600,6,[29696,1049632,4198528,8397056,13631488])) (.branch 2760 (.leaf (13632928,5,[416,1440,1049632,4194432])) (.leaf (6291648,3,[4194432,6291456])))) (.branch 2880 (.branch 2840 (.leaf (11894784,4,[1081344,2162688,11534336])) (.leaf (642067,6,[19,19456,67586,540688]))) (.branch 2920 (.leaf (15013888,5,[2164736,8716288,14680064])) (.leaf (852954,6,[960,65602,262408,851968,852096]))))))) (.branch 3440 (.branch 3200 (.branch 3080 (.branch 3000 (.leaf (12976512,4,[384,8651008,12582912])) (.branch 3040 (.leaf (32441280,6,[983040,2162752,4325504,8651008,31982080])) (.leaf (98307,3,[65538,65539,98304])))) (.branch 3120 (.leaf (23812800,6,[22528,720896,2165440,4329600,23068672])) (.branch 3160 (.leaf (912411,5,[67586,355338,540688,884736])) (.leaf (1047583,6,[31744,33793,67586,1019908,1036308]))))) (.branch 3320 (.branch 3240 (.leaf (30439328,5,[4198528,16794528,17844128,30408704])) (.branch 3280 (.leaf (11895136,4,[360448,1081376,2457952,8651008,11534336])) (.leaf (744128,5,[67648,135872,541184,720896])))) (.branch 3360 (.leaf (15139200,5,[458752,2163072,4325504,14680064])) (.branch 3400 (.leaf (7569632,5,[224,1277984,2162752,4325504,7340032])) (.leaf (98531,5,[224,32801,65602,98304])))))) (.branch 3680 (.branch 3560 (.branch 3480 (.leaf (13645229,6,[13,416,4198532,5248165,13631488])) (.branch 3520 (.leaf (16056736,6,[327680,2162688,4194432,8716544,15728640])) (.leaf (7576583,6,[229376,2169858,4329476,7340032])))) (.branch 3600 (.leaf (15139264,6,[448,458752,2162752,8651008,14680064])) (.branch 3640 (.leaf (23812096,6,[720896,2164736,17317888,23068672])) (.leaf (589842,3,[524304,589824]))))) (.branch 3800 (.branch 3720 (.leaf (642067,5,[19456,33793,67603,540688,622592])) (.branch 3760 (.leaf (7347207,4,[7,1049601,4198404,7342082])) (.leaf (30307200,6,[28672,5116032,17318400,29360128])))) (.branch 3880 (.branch 3840 (.leaf (23789590,6,[720896,2162690,17301520,23068672])) (.leaf (23724048,4,[4849664,17301520,23068672]))) (.branch 3920 (.leaf (16236000,5,[480,1082400,4259840,4690048,15796288])) (.leaf (29361052,4,[28,896,4194436,8388872,29360656])))))))))
lemma okbase332:treeOK 33554431 11451534 trbase332=true:=by decide +kernel
lemma u332 : V 33554431 11451534 [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416] 10 := prove_submatASVX (Q:=11451534) (M:=33554431) (A:=[31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]) (K:=10) (target:=11451534) (ngoal:=22102897) (m60:=22835963083295358096932575511191922182123945983) (guard:=164834820905867543762872899340320) (binit:=180288085365867584179849489426661) (lanes:=[(884763,5),(30439357,7),(31389629,8),(1014750,7),(31458270,6),(31488960,6),(29224800,8),(777975,8),(7569415,6),(23812096,6),(7569632,6),(23790272,6),(7576583,7),(15139278,7),(15153600,7),(16220175,7),(912411,7),(32440350,7)]) (speedPick (marker5 trbase332) okbase332) (by decide +kernel) (bc u298 (bc u302 (bc u310 (bc u315 (bc u318 (bc u319 (bc u320 (bc u321 (bc u322 (bc u323 (bc u324 (bc u325 (bc u326 (bc u327 (bc u328 (bc u329 (bc u330 (bc u331 ball_nil)))))))))))))))))) (by decide +kernel)
lemma u333 : V 51266718703 11496325390 (inpA 4095) 10 := vtr 0x2ca1861c72c92c88d97957d68588172c584f48b4cc7ce78d7548d06516d3692 (by decide +kernel) u332
lemma u334 : V 801045487 758948110 (inpA 4095) 10 := vtr 0x2ca1861c72c92c84593153563d83972c53cf48b4cc7544506516d3692 (by decide +kernel) u332
def trsol4095:TreeB:=(.branch 2560 (.branch 1280 (.branch 640 (.branch 320 (.branch 160 (.branch 80 (.branch 40 (.leaf (6548881408,4,[5767168,100663296,2181562368,4363124736,6442450944])) (.leaf (13119783680,4,[768,234881024,4362076416,8724152832,12884901888]))) (.branch 120 (.leaf (6555225,5,[25,262209,2097672,4195920,6553600])) (.leaf (117469191,4,[7,16781313,67137540,117440512,117448706])))) (.branch 240 (.branch 200 (.leaf (4300472325,3,[5,262145,5505024,4296015876])) (.leaf (20406076608,4,[4980736,1074004032,2148009152,17184064512,20401094656]))) (.branch 280 (.leaf (5059776,5,[1216,266304,602240,4260864,4980736])) (.leaf (12884904236,4,[44,4294967556,8589936904,8589936936,12884901888]))))) (.branch 480 (.branch 400 (.branch 360 (.leaf (7516193216,4,[320,448,1073741888,4294967552])) (.leaf (637689894,5,[38,33562626,67125252,537026592,637534208]))) (.branch 440 (.leaf (6657600,5,[1600,364608,2130432,4260864,6553600])) (.leaf (954207744,5,[148898304,272633344,545261568,939524096])))) (.branch 560 (.branch 520 (.leaf (22554084672,4,[1344,5505024,1074005312,17184064512,22549627136])) (.leaf (30072112896,5,[7340032,4296016128,8592032256,17184065280,30064771072]))) (.branch 600 (.leaf (117469191,5,[7,16781313,33562626,67137540,117440512])) (.leaf (28353603200,5,[1664,436207616,17448371200,27950948480,28085166720])))))) (.branch 960 (.branch 800 (.branch 720 (.branch 680 (.leaf (54093,4,[13,4929,16644,33288,53248])) (.leaf (53687094400,4,[2147483776,34359740416,36507222016,53687091200]))) (.branch 760 (.leaf (6555225,5,[1600,262233,2097672,4195344,6553600])) (.leaf (318768339,5,[1216,33554579,268436496,318767104,318767169])))) (.branch 880 (.branch 840 (.leaf (234939264,4,[57344,67125504,134251392,167814016,234881024])) (.leaf (596520960,4,[9175040,17182720,34086912,545390592,587202560]))) (.branch 920 (.leaf (647651328,5,[9961472,34234368,68173824,545390592,637534208])) (.leaf (637689894,5,[155648,33562626,67125252,537002022,637534208]))))) (.branch 1120 (.branch 1040 (.branch 1000 (.leaf (323825683,5,[17043457,34086914,273481747,273494032,318767104])) (.leaf (290194496,4,[1088,4980736,17039424,285738048,289408000]))) (.branch 1080 (.leaf (37086822400,4,[9175040,579338240,2718433280,34904997888,36507484160])) (.leaf (851971200,5,[3200,46661760,272632960,545261568,838860800])))) (.branch 1200 (.branch 1160 (.leaf (596379840,4,[9175040,17041600,545261568,587202560,587729088])) (.leaf (6657600,5,[1600,266304,2200064,4260864,6553600]))) (.branch 1240 (.leaf (23991420288,5,[1408,369098752,4664066304,17448305664,23655874688])) (.leaf (7633633287,5,[7,117440512,2181038082,4362076164,7532969985]))))))) (.branch 1920 (.branch 1600 (.branch 1440 (.branch 1360 (.branch 1320 (.leaf (234939264,5,[57344,33562752,67125504,134251392,234881024])) (.leaf (596377635,5,[9175040,17039361,34078755,545259552,587202560]))) (.branch 1400 (.leaf (637689894,4,[38,67125252,537026592,637534208,637542402])) (.leaf (117469632,5,[448,33583232,67125504,117444672])))) (.branch 1520 (.branch 1480 (.leaf (369190272,4,[33564032,67125504,268502016,335634432,369098752])) (.leaf (91542,5,[22,1408,8322,16644,91152]))) (.branch 1560 (.leaf (28353496576,5,[2583691264,8724152832,17448306176,27917287424])) (.leaf (41449684992,5,[9961472,637534208,2181562368,4363124736,41347448832]))))) (.branch 1760 (.branch 1680 (.branch 1640 (.leaf (20719862976,5,[1216,318767104,1090519104,17448305856,20434649216])) (.leaf (436315776,5,[106496,33562752,268502656,436240896]))) (.branch 1720 (.leaf (4981971,5,[1216,262209,524435,4195344,4980736])) (.leaf (30072112896,5,[1792,4296016128,8592032256,17187210240,30064771072])))) (.branch 1840 (.branch 1800 (.leaf (6555225,5,[1600,262209,2097689,4195344,6553600])) (.leaf (30064772892,5,[1792,4294967556,8589935112,17179870236,30064771072]))) (.branch 1880 (.leaf (41449684992,5,[9961472,637534208,2181562368,34904997888,40870346752])) (.leaf (91542,4,[22,9602,16644,81940,91152])))))) (.branch 2240 (.branch 2080 (.branch 2000 (.branch 1960 (.leaf (704643626,4,[42,33554434,134218248,536871456,704643072])) (.leaf (117469191,5,[7,28672,33562626,67125252,117444609]))) (.branch 2040 (.leaf (851971200,5,[3200,46661760,272630784,838860800,847251456])) (.leaf (91542,4,[22,9602,66576,81940,90372])))) (.branch 2160 (.branch 2120 (.leaf (61069299200,5,[3584,402654720,939524096,8724185600,17448371200])) (.leaf (6543114262,4,[22,100663296,2181038082,4362076164,6442450960]))) (.branch 2200 (.leaf (30064772892,5,[28,4294967556,8589936392,17179870224,30064771072])) (.leaf (99840,3,[66560,98304,98816]))))) (.branch 2400 (.branch 2320 (.branch 2280 (.leaf (596377635,5,[35,17039361,34078722,546045984,587202560])) (.leaf (30064772892,5,[1792,4294967580,8589935112,17179870224,30064771072]))) (.branch 2360 (.leaf (15267267456,5,[896,4362076416,8724152832,12884902656,15032385536])) (.leaf (15267267456,5,[234881024,2181038976,4362076416,8724152832,15032385536])))) (.branch 2480 (.branch 2440 (.leaf (38177484800,5,[9175040,579338240,587202560,2181570560,34905128960])) (.leaf (7456512,5,[1792,114688,2130432,4260864,7356672]))) (.branch 2520 (.leaf (45801802368,4,[704643072,2852129408,8724155008,34896611328,45097156608])) (.leaf (54525955200,5,[3200,838860800,17448305664,35198601216,53720645760])))))))) (.branch 3840 (.branch 3200 (.branch 2880 (.branch 2720 (.branch 2640 (.branch 2600 (.leaf (37077647360,3,[34896609280,36507222016,36540776448])) (.leaf (385971648,6,[16781376,33648768,67126720,268502016,385875968]))) (.branch 2680 (.leaf (374956032,4,[90112,5767168,34086912,68173824,373358592])) (.leaf (12884902700,4,[44,768,4294967556,8589935112,12884901888])))) (.branch 2800 (.branch 2760 (.leaf (11995709952,4,[184549376,1090519552,2181038080,8724152832,11811160064])) (.leaf (15267267456,4,[234881024,2181038976,4362076416,8724153216,15032385536]))) (.branch 2840 (.leaf (939527736,4,[3584,134218248,268436536,536872992,939524096])) (.leaf (596377635,4,[9175040,17039361,545259555,587202560,587726850]))))) (.branch 3040 (.branch 2960 (.branch 2920 (.leaf (38177341440,5,[587202560,1099694080,2181562368,34904997888,37580963840])) (.leaf (45801802368,4,[704643072,2852129408,8724152832,34896611968,45097156608]))) (.branch 3000 (.leaf (939527736,4,[3584,134218248,268436496,536873016,939524096])) (.leaf (596377635,5,[9175040,17039395,34078722,545259552,587202560])))) (.branch 3120 (.branch 3080 (.leaf (5059776,5,[1216,77824,532608,4260864,4984896])) (.leaf (1560,3,[24,536,1040]))) (.branch 3160 (.leaf (4981971,5,[1216,262209,524435,4195344,4980883])) (.leaf (6559891840,4,[16777600,117440512,2181038464,4362076416,6442450944])))))) (.branch 3520 (.branch 3360 (.branch 3280 (.branch 3240 (.leaf (7079987456,4,[536873216,637534208,2181040384,4362076416,6442450944])) (.leaf (30064772892,5,[28,1792,8589935112,17179870224,30064771332]))) (.branch 3320 (.leaf (234939264,5,[896,57344,67125504,134251392,234889344])) (.leaf (369188886,4,[90112,33562626,67125252,268501014,369098752])))) (.branch 3440 (.branch 3400 (.leaf (117469632,5,[28672,16781760,33562752,67125504,117440512])) (.leaf (721599168,5,[176128,33562752,151034560,671255232,721420288]))) (.branch 3480 (.leaf (5059776,4,[77824,266304,533696,4527104,4980736])) (.leaf (23991420288,5,[1408,2181038208,4664066304,17448306048,23622320128]))))) (.branch 3680 (.branch 3600 (.branch 3560 (.leaf (6292992,3,[4195328,6291456,6291968])) (.leaf (26850100800,5,[1600,6553600,8592032256,17184064512,26843807808]))) (.branch 3640 (.leaf (664535079,6,[10223616,17039361,68157479,545259552,654835714])) (.leaf (973319808,6,[3712,33562752,268502016,537110528,973111808])))) (.branch 3760 (.branch 3720 (.leaf (596520960,5,[9175040,17182720,34086912,545390592,587202560])) (.leaf (306709632,4,[1152,268436480,272630784,301989888]))) (.branch 3800 (.leaf (637692160,5,[33710080,67125504,537004288,637534208])) (.leaf (117469504,5,[16781632,33583104,67125504,117440512]))))))) (.branch 4480 (.branch 4160 (.branch 4000 (.branch 3920 (.branch 3880 (.leaf (6657600,5,[1600,266304,2200064,4261440,6553600])) (.leaf (234939264,5,[57344,33562752,67125504,100687872,234881024]))) (.branch 3960 (.leaf (41449684992,5,[9961472,2181562368,4363124736,35005661184,40802189312])) (.leaf (503441280,6,[1920,33562752,134251008,268559360,503333120])))) (.branch 4080 (.branch 4040 (.leaf (436209306,5,[26,1664,134218248,268436496,436207746])) (.leaf (26850100800,5,[1600,6553600,1074004032,17184064512,26845643264]))) (.branch 4120 (.leaf (6592000,4,[36864,267776,2131456,4195328,6553600])) (.leaf (61069069824,6,[939524096,8724152832,17448308224,34896611328,60129542144]))))) (.branch 4320 (.branch 4240 (.branch 4200 (.leaf (402654720,3,[268436480,402653184,402653696])) (.leaf (117469639,6,[7,28672,33563074,67125508,117444673]))) (.branch 4280 (.leaf (47244643072,4,[8589935104,34359740416,42949672960,47244640256])) (.leaf (30064772892,5,[28,1792,4294967556,8589935112,30064772112])))) (.branch 4400 (.branch 4360 (.leaf (988286592,6,[3712,149422592,272630784,545261568,973602944])) (.leaf (954207744,5,[3584,148898304,272630784,939524096,947914752]))) (.branch 4440 (.leaf (45801802368,4,[704643072,2852126848,8724155008,34896611968,45097156608])) (.leaf (58888031616,6,[2181038208,5200937216,17448305664,34896612736,57982058496])))))) (.branch 4800 (.branch 4640 (.branch 4560 (.branch 4520 (.leaf (301991058,4,[1152,268436480,268436496,301989888])) (.leaf (855641331,5,[16780481,33554562,268436531,536874208,855638016]))) (.branch 4600 (.leaf (41439723558,4,[38,637534208,2785017858,4362076164,41339060256])) (.leaf (4719744,3,[4195328,4718592,4718720])))) (.branch 4720 (.branch 4680 (.leaf (91542,4,[9602,16644,66582,81940,90112])) (.leaf (7633633728,5,[1090519488,2181038208,4362076416,7516192768,7516193216]))) (.branch 4760 (.leaf (436209280,4,[1152,1664,33554560,268436480])) (.leaf (453097152,6,[1728,16887872,33562752,268502016,453018112]))))) (.branch 4960 (.branch 4880 (.branch 4840 (.leaf (7633633728,5,[448,1191182400,2181038208,5486149952,7516192768])) (.leaf (771943296,6,[33562752,67128192,134251008,537061376,771751936]))) (.branch 4920 (.leaf (939527736,5,[3584,134218296,268436496,536872992,939524096])) (.leaf (323749056,5,[1216,38535296,272630784,318767104,319029312])))) (.branch 5040 (.branch 5000 (.leaf (374956032,4,[5767168,34086912,68173824,272719872,369098752])) (.leaf (834931776,5,[3136,12845056,272630784,830474240,830736448]))) (.branch 5080 (.leaf (117469632,6,[448,16781376,33583232,67125504,117440512])) (.branch 5120 (.leaf (91542,5,[1408,8322,16644,24960,90112])) (.leaf (838864050,5,[3200,33554610,268436496,838862880]))))))))))
lemma oksol4095:treeOK 68719476735 11496367374 trsol4095=true:=by decide +kernel
lemma sol4095 : root 4095 := prove_rootFreeExactVX (Q:=TARGET_FULL) (M:=CELL_FULL) (A:=inpA 4095) (K:=13) (target:=11496367374) (ngoal:=57223109361) (m60:=17087896287367280659160173649356416916821636178853222159576332862577757806245124400183696695492607) (guard:=40242876197721568301482641440) (binit:=42758056109995567001055680869) (lanes:=[(520095711,8),(520220703,8),(33285998559,8),(647653760,7),(41439725990,7),(664694823,8),(800852975,9),(503441280,8),(869010675,9),(869219520,9),(25081939415,9),(58888031670,9),(1039654781,11),(66537656189,11),(51266718703,11),(801045487,11)]) (speedPick (marker5 trsol4095) oksol4095) (by decide +kernel) (bc u155 (bc u170 (bc u180 (bc u184 (bc u185 (bc u191 (bc u204 (bc u210 (bc u219 (bc u220 (bc u234 (bc u235 (bc u294 (bc u295 (bc u333 (bc u334 ball_nil)))))))))))))))) (by decide +kernel)
lemma u335 : V 195 129 [7,56,73,292] 3 := vtr 0x1c21811c4183 (by decide +kernel) u58
lemma u336 : V 390 132 [7,56,73,292] 3 := vtr 0x1c22011c4 (by decide +kernel) u58
lemma u337 : V 511 157 [7,56,73,292] 6 := prove_submatASV (Q:=157) (M:=511) (A:=[7,56,73,292]) (K:=6) (target:=157) (ngoal:=354) (m60:=1048575) (guard:=2080) (binit:=2210) (lanes:=[(195,4),(390,4)]) (by decide +kernel) (bc u335 (bc u336 ball_nil)) (by decide +kernel)
lemma u338 : V 14798 4298 [31,992,1057,2114,8456,16912] 6 := vtr 0x3080823053490c33462c70c12c4 (by decide +kernel) u337
lemma u339 : V 63 22 [3,12,42] 3 := prove_submatASV (Q:=22) (M:=63) (A:=[3,12,42]) (K:=3) (target:=22) (ngoal:=41) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u340 : V 438 148 [7,56,73,292] 3 := vtr 0x1c50411c32061c2204 (by decide +kernel) u339
lemma u341 : V 511 212 [7,56,73,292] 5 := prove_submatASV (Q:=212) (M:=511) (A:=[7,56,73,292]) (K:=5) (target:=212) (ngoal:=299) (m60:=1048575) (guard:=32) (binit:=33) (lanes:=[(438,4)]) (by decide +kernel) (bc u340 ball_nil) (by decide +kernel)
lemma u342 : V 1911 804 [15,240,273,1092,2184] 5 := vtr 0x248289287145286284 (by decide +kernel) u341
lemma u343 : V 504 240 [7,56,73,292] 4 := vtr 0x1c42061821032051c1 (by decide +kernel) u89
lemma u344 : V 511 240 [7,56,73,292] 5 := prove_submatASV (Q:=240) (M:=511) (A:=[7,56,73,292]) (K:=5) (target:=240) (ngoal:=271) (m60:=1048575) (guard:=32) (binit:=32) (lanes:=[(504,5)]) (by decide +kernel) (bc u343 ball_nil) (by decide +kernel)
lemma u345 : V 3003 928 [15,240,273,1092,2184] 5 := vtr 0x2482c92c70c3145246244 (by decide +kernel) u344
lemma u346 : V 27 10 [7,18,36] 3 := vtr 0xc2101104103 (by decide +kernel) u58
lemma u347 : V 63 10 [7,18,36] 4 := prove_submatASV (Q:=10) (M:=63) (A:=[7,18,36]) (K:=4) (target:=10) (ngoal:=53) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(27,4)]) (by decide +kernel) (bc u346 ball_nil) (by decide +kernel)
lemma u348 : V 3598 516 [15,240,273,1092,2184] 4 := vtr 0x2442c6285041243242 (by decide +kernel) u347
lemma u349 : V 187 58 [15,17,68,136] 4 := vtr 0x1441c61021031c5 (by decide +kernel) u89
lemma u350 : V 255 58 [15,17,68,136] 5 := prove_submatASV (Q:=58) (M:=255) (A:=[15,17,68,136]) (K:=5) (target:=58) (ngoal:=197) (m60:=65535) (guard:=32) (binit:=32) (lanes:=[(187,5)]) (by decide +kernel) (bc u349 ball_nil) (by decide +kernel)
lemma u351 : V 4080 928 [15,240,273,1092,2184] 5 := vtr 0x2462872c82052422832c4201 (by decide +kernel) u350
lemma u352 : V 4095 932 [15,240,273,1092,2184] 7 := prove_submatASV (Q:=932) (M:=4095) (A:=[15,240,273,1092,2184]) (K:=7) (target:=932) (ngoal:=3163) (m60:=34359738367) (guard:=8521760) (binit:=8792161) (lanes:=[(1911,6),(3003,6),(3598,5),(4080,6)]) (by decide +kernel) (bc u342 (bc u345 (bc u348 (bc u351 ball_nil)))) (by decide +kernel)
lemma u353 : V 30653 5768 [31,992,1057,2114,8456,16912] 7 := vtr 0x30a38c34b3490821041031c6308347305 (by decide +kernel) u352
lemma u354 : V 2827 513 [15,240,273,1092,2184] 4 := vtr 0x2442c6205041243 (by decide +kernel) u347
lemma u355 : V 1542 516 [15,240,273,1092,2184] 3 := vtr 0x242281244 (by decide +kernel) u58
lemma u356 : V 1911 565 [15,240,273,1092,2184] 6 := vtr 0x248145289186287284 (by decide +kernel) u337
lemma u357 : V 4095 693 [15,240,273,1092,2184] 8 := prove_submatASV (Q:=693) (M:=4095) (A:=[15,240,273,1092,2184]) (K:=8) (target:=693) (ngoal:=3402) (m60:=68719476735) (guard:=133152) (binit:=137507) (lanes:=[(2827,5),(1542,4),(1911,7)]) (by decide +kernel) (bc u354 (bc u355 (bc u356 ball_nil))) (by decide +kernel)
lemma u358 : V 31710 4810 [31,992,1057,2114,8456,16912] 8 := vtr 0x30a38c34b3890821041031011c6308387385 (by decide +kernel) u357
lemma u359 : V 24311 5826 [31,992,1057,2114,8456,16912] 8 := vtr 0x3083852c728608438104338230c24930b30a (by decide +kernel) u107
def trbase360:TreeB:=(.branch 960 (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (12300,3,[12,8200])) (.branch 80 (.leaf (3168,3,[96,2112])) (.leaf (22176,4,[672,1056,16896])))) (.branch 160 (.leaf (12300,3,[8200,12288])) (.branch 200 (.leaf (17952,3,[544,16896])) (.leaf (396,3,[12,264]))))) (.branch 360 (.branch 280 (.leaf (7392,4,[224,1056,2112])) (.branch 320 (.leaf (12684,5,[384,396,8456])) (.leaf (3683,5,[515,608,2114])))) (.branch 400 (.leaf (12316,5,[16,28,8216])) (.branch 440 (.leaf (3075,3,[3,2050])) (.leaf (14350,5,[14,8200,12300])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (396,3,[264,384])) (.branch 560 (.leaf (14798,6,[14,448,2114,8456])) (.leaf (17952,3,[544,1056])))) (.branch 640 (.leaf (9225,3,[9,8200])) (.branch 680 (.leaf (22176,4,[1056,16896,21504])) (.leaf (29596,6,[28,924,8456,16912]))))) (.branch 840 (.branch 760 (.leaf (20083,6,[19,608,2114,16912])) (.branch 800 (.leaf (12300,3,[12,4100])) (.leaf (13741,6,[13,1057,8456,13325])))) (.branch 880 (.leaf (29596,5,[28,896,8456,17308])) (.branch 920 (.leaf (30653,7,[29,928,1085,8456,16912])) (.leaf (14734,6,[14,384,398,2434,8456]))))))) (.branch 1440 (.branch 1200 (.branch 1080 (.branch 1000 (.leaf (480,3,[96,320])) (.branch 1040 (.leaf (7398,6,[224,1056,2114,7392])) (.leaf (7399,6,[7,224,1057,2114])))) (.branch 1120 (.leaf (15855,7,[15,480,1071,2114,8456])) (.branch 1160 (.leaf (13325,5,[13,1025,9225])) (.leaf (7334,6,[6,160,1062,2210]))))) (.branch 1320 (.branch 1240 (.leaf (20083,6,[19,608,2114,19026])) (.branch 1280 (.leaf (14798,6,[14,462,2114,8456])) (.leaf (30653,6,[928,957,1057,8456,16925])))) (.branch 1360 (.leaf (3091,5,[16,19,2066])) (.branch 1400 (.leaf (22048,5,[544,1056,17952])) (.leaf (3171,5,[96,2114,3168])))))) (.branch 1680 (.branch 1560 (.branch 1480 (.leaf (29596,5,[28,924,8456,17296])) (.branch 1520 (.leaf (14798,6,[462,2114,8456,14350])) (.leaf (11627,6,[11,352,2114,10570])))) (.branch 1600 (.leaf (29596,6,[28,896,8456,17296])) (.branch 1640 (.leaf (30624,5,[928,8448,16896,29568])) (.leaf (14798,5,[14,448,2126,10570]))))) (.branch 1800 (.branch 1720 (.leaf (6166,5,[16,22,2066])) (.branch 1760 (.leaf (30653,6,[928,1085,8456,17341])) (.leaf (7399,6,[7,1063,2114,7175])))) (.branch 1840 (.leaf (29536,6,[96,864,8512,16896])) (.branch 1880 (.leaf (14798,6,[448,2114,8456,14336])) (.leaf (7398,6,[224,1062,2114,7392]))))))))
lemma okbase360:treeOK 32767 5834 trbase360=true:=by decide +kernel
lemma u360 : V 32767 5834 [31,992,1057,2114,8456,16912] 10 := prove_submatASVX (Q:=5834) (M:=32767) (A:=[31,992,1057,2114,8456,16912]) (K:=10) (target:=5834) (ngoal:=26933) (m60:=72057594037927935) (guard:=8521760) (binit:=8788131) (lanes:=[(14798,7),(30653,8),(31710,9),(24311,9)]) (speedPick (marker5 trbase360) okbase360) (by decide +kernel) (bc u338 (bc u353 (bc u358 (bc u359 ball_nil)))) (by decide +kernel)
lemma u361 : V 67612184448 11475617024 (inpA 3547) 10 := vtr 0x84d8cf88e80c7cb2438057c42021c16c874a709687646 (by decide +kernel) u360
lemma sol3547 : root 3547 := killP (Ms:=67612184448) (Ks:=10) (by decide +kernel) u361
lemma u362 : V 85 65 [240,3840,61440,4369,8738,17476,34952] 3 := vtr 0x84003182101 (by decide +kernel) u16
lemma u363 : V 36873 32769 [240,3840,61440,4369,8738,17476,34952] 3 := vtr 0x33c2301 (by decide +kernel) u16
lemma u364 : V 119 99 [240,3840,61440,4369,8738,17476,34952] 4 := vtr 0x81085043182186184 (by decide +kernel) u130
lemma u365 : V 45067 40963 [240,3840,61440,4369,8738,17476,34952] 4 := vtr 0xc10c50433c2306344 (by decide +kernel) u130
def trbase366:TreeB:=(.branch 1000 (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (85,3,[17,80])) (.branch 80 (.leaf (36873,3,[4097,36864])) (.leaf (85,3,[68,80])))) (.branch 160 (.leaf (36873,3,[32776,36864])) (.branch 200 (.leaf (819,4,[48,273,768])) (.leaf (36873,3,[9,4097]))))) (.branch 360 (.branch 280 (.leaf (13059,4,[768,8706,12288])) (.branch 320 (.leaf (49344,3,[16448,49152])) (.leaf (85,3,[5,17])))) (.branch 400 (.leaf (49344,3,[192,32896])) (.branch 440 (.leaf (1360,3,[80,272])) (.leaf (53469,6,[208,4113,32904,53248])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (13056,3,[8704,12288])) (.branch 560 (.leaf (53469,6,[208,4113,16452,53248])) (.leaf (63243,6,[1792,4353,8706,32776,61440])))) (.branch 640 (.leaf (13059,4,[768,4353,12288,12545])) (.branch 680 (.leaf (1907,5,[112,273,546,1856])) (.leaf (1360,3,[80,1088]))))) (.branch 840 (.branch 760 (.leaf (39168,3,[4352,36864])) (.branch 800 (.leaf (819,4,[48,305,546,768])) (.leaf (47883,6,[2816,4353,34824,45056])))) (.branch 920 (.branch 880 (.leaf (37049,5,[176,4113,32904,36864])) (.leaf (3063,6,[68,240,273,546,2816]))) (.branch 960 (.leaf (53469,6,[208,4113,37017,53248])) (.leaf (87,5,[17,80,85]))))))) (.branch 1520 (.branch 1240 (.branch 1120 (.branch 1040 (.leaf (53469,6,[208,4113,20565,53248])) (.branch 1080 (.leaf (1911,6,[112,546,1092,1792])) (.leaf (47883,5,[6913,8706,34824,45056])))) (.branch 1160 (.leaf (28791,5,[112,4113,16452,28706])) (.branch 1200 (.leaf (854,5,[68,80,272,784])) (.leaf (47883,6,[2816,8706,34824,45056]))))) (.branch 1360 (.branch 1280 (.leaf (53469,6,[208,221,4113,16452])) (.branch 1320 (.leaf (53469,7,[208,4113,32904,53248])) (.leaf (3854,5,[1542,2570,3840])))) (.branch 1440 (.branch 1400 (.leaf (53469,7,[208,4113,16452,53248])) (.leaf (1911,6,[112,273,1092,1792]))) (.branch 1480 (.leaf (1911,5,[112,546,1092,1809])) (.leaf (36875,5,[4097,36864,36873])))))) (.branch 1760 (.branch 1640 (.branch 1560 (.leaf (47883,5,[4353,6913,34824,45056])) (.branch 1600 (.leaf (37049,5,[176,32904,32936,36864])) (.leaf (47875,5,[4353,8706,35584,45056])))) (.branch 1680 (.leaf (947,4,[176,273,546,768])) (.branch 1720 (.leaf (28791,5,[85,112,4113,16452])) (.leaf (1365,5,[273,1092,1280,1360]))))) (.branch 1880 (.branch 1800 (.leaf (4070,6,[546,1092,2272,2786,3840])) (.branch 1840 (.leaf (1911,6,[112,546,819,1792])) (.leaf (45243,5,[4113,32904,41146,45056])))) (.branch 1960 (.branch 1920 (.leaf (85,3,[17,80,84])) (.leaf (30471,3,[1792,8706,30214]))) (.branch 2000 (.leaf (61695,7,[240,4113,16452,32904,61440])) (.leaf (39177,5,[2304,4353,34824,39168]))))))))
lemma okbase366:treeOK 65535 41315 trbase366=true:=by decide +kernel
lemma u366 : V 65535 41315 [240,3840,61440,4369,8738,17476,34952] 9 := prove_submatASVX (Q:=41315) (M:=65535) (A:=[240,3840,61440,4369,8738,17476,34952]) (K:=9) (target:=41315) (ngoal:=24220) (m60:=9223372036854775807) (guard:=8521760) (binit:=9587045) (lanes:=[(85,4),(36873,4),(119,5),(45067,5)]) (speedPick (marker5 trbase366) okbase366) (by decide +kernel) (bc u362 (bc u363 (bc u364 (bc u365 ball_nil)))) (by decide +kernel)
lemma u367 : V 906194358 603989254 (inpA 4094) 9 := vtr 0x14410310210144c40b38a34944840734644575070f68e64d (by decide +kernel) u366
lemma sol4094 : root 4094 := killP (Ms:=906194358) (Ks:=9) (by decide +kernel) u367
lemma u368 : V 920350080 605562112 (inpA 4087) 9 := vtr 0x5c45835024c144c40b38a34944840734644575070f68e64d (by decide +kernel) u366
lemma sol4087 : root 4087 := killP (Ms:=920350080) (Ks:=9) (by decide +kernel) u368
lemma u369 : V 63 10 [7,9,36] 4 := prove_submatASV (Q:=10) (M:=63) (A:=[7,9,36]) (K:=4) (target:=10) (ngoal:=53) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u370 : V 187 18 [15,3840,273,1092,2184] 4 := vtr 0x1451c61c41c3 (by decide +kernel) u369
lemma u371 : V 816 528 [15,3840,273,1092,2184] 3 := vtr 0x144103242201 (by decide +kernel) u54
lemma u372 : V 27 10 [7,448,73,292] 3 := vtr 0x104103 (by decide +kernel) u54
lemma u373 : V 216 136 [7,448,73,292] 3 := vtr 0x1041031c2181 (by decide +kernel) u54
lemma u374 : V 511 142 [7,448,73,292] 6 := prove_submatASV (Q:=142) (M:=511) (A:=[7,448,73,292]) (K:=6) (target:=142) (ngoal:=369) (m60:=1048575) (guard:=2080) (binit:=2210) (lanes:=[(27,4),(216,4)]) (by decide +kernel) (bc u372 (bc u373 ball_nil)) (by decide +kernel)
lemma u375 : V 1911 534 [15,3840,273,1092,2184] 6 := vtr 0x145248144207206289 (by decide +kernel) u374
lemma u376 : V 3003 2578 [15,3840,273,1092,2184] 6 := vtr 0x1450482421440072012462492c3 (by decide +kernel) u374
lemma u377 : V 4095 2582 [15,3840,273,1092,2184] 8 := prove_submatASV (Q:=2582) (M:=4095) (A:=[15,3840,273,1092,2184]) (K:=8) (target:=2582) (ngoal:=1513) (m60:=34359738367) (guard:=8521760) (binit:=8788259) (lanes:=[(187,5),(816,4),(1911,7),(3003,7)]) (by decide +kernel) (bc u370 (bc u371 (bc u375 (bc u376 ball_nil)))) (by decide +kernel)
lemma u378 : V 65520 41312 [15,240,61440,4369,17476,34952] 8 := vtr 0x2462c82872052422c428320134a3cc38b309 (by decide +kernel) u377
lemma u379 : V 60 24 [3,12,21] 3 := vtr 0x144103142101 (by decide +kernel) u54
lemma u380 : V 63 27 [3,12,21] 4 := prove_submatASV (Q:=27) (M:=63) (A:=[3,12,21]) (K:=4) (target:=27) (ngoal:=36) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(60,4)]) (by decide +kernel) (bc u379 ball_nil) (by decide +kernel)
lemma u381 : V 219 83 [7,56,3584,585,2340] 4 := vtr 0x1c6104185183 (by decide +kernel) u380
lemma u382 : V 1731 1091 [7,56,3584,585,2340] 4 := vtr 0x1c6284185243 (by decide +kernel) u380
lemma u383 : V 4088 1136 [7,56,3584,585,2340] 6 := vtr 0x1c52882821842472412062c92c3 (by decide +kernel) u374
lemma u384 : V 4095 1139 [7,56,3584,585,2340] 8 := prove_submatASV (Q:=1139) (M:=4095) (A:=[7,56,3584,585,2340]) (K:=8) (target:=1139) (ngoal:=2956) (m60:=68719476735) (guard:=133152) (binit:=137443) (lanes:=[(219,5),(1731,5),(4088,7)]) (by decide +kernel) (bc u381 (bc u382 (bc u383 ball_nil))) (by decide +kernel)
lemma u385 : V 30583 8547 [15,240,61440,4369,17476,34952] 8 := vtr 0x24834b14534938c18634730a344 (by decide +kernel) u384
lemma u386 : V 48059 41251 [15,240,61440,4369,17476,34952] 8 := vtr 0x24814b3452c924c0c33c624734a304 (by decide +kernel) u384
def trbase387:TreeB:=(.branch 1320 (.branch 640 (.branch 320 (.branch 160 (.branch 80 (.branch 40 (.leaf (816,3,[48,272])) (.leaf (13056,3,[4352,12288]))) (.branch 120 (.leaf (57866,4,[10,16384,32776,57344])) (.leaf (1360,3,[80,272])))) (.branch 240 (.branch 200 (.leaf (39168,3,[4352,36864])) (.leaf (57568,4,[16448,32896,57344]))) (.branch 280 (.leaf (57568,4,[224,16448,32896])) (.leaf (60942,4,[14,17412,57344,59400]))))) (.branch 480 (.branch 400 (.branch 360 (.leaf (29008,4,[80,4368,16464,28672])) (.leaf (45067,4,[4097,32776,45056]))) (.branch 440 (.leaf (61166,6,[14,224,17476,34952,57344])) (.leaf (3822,4,[14,224,1252,2184])))) (.branch 560 (.branch 520 (.leaf (119,4,[17,68,112])) (.leaf (816,3,[48,544]))) (.branch 600 (.leaf (85,3,[17,80])) (.leaf (13056,3,[768,4352])))))) (.branch 960 (.branch 800 (.branch 720 (.branch 680 (.leaf (13056,3,[8704,12288])) (.leaf (36873,3,[4097,36864]))) (.branch 760 (.leaf (37296,4,[176,4368,36864,36992])) (.leaf (65295,5,[1799,4367,17412,61440])))) (.branch 880 (.branch 840 (.leaf (855,6,[7,80,273,341,341])) (.leaf (816,3,[272,768]))) (.branch 920 (.leaf (61439,7,[240,287,17476,34952,57344])) (.leaf (57358,3,[16388,32776,57344]))))) (.branch 1120 (.branch 1040 (.branch 1000 (.leaf (29008,4,[80,4368,16448,28672])) (.leaf (198,3,[128,192,196]))) (.branch 1080 (.leaf (61152,4,[224,17472,57344,59520])) (.leaf (29440,5,[16384,25088,28672])))) (.branch 1200 (.branch 1160 (.leaf (37643,6,[11,4353,36864,37129,37129])) (.leaf (1911,5,[7,112,273,369,1092]))) (.branch 1240 (.leaf (65519,7,[224,4367,17476,34952,61440])) (.branch 1280 (.leaf (87,5,[17,80,85])) (.leaf (47883,5,[11,4353,34824,45056,45313])))))))) (.branch 1960 (.branch 1640 (.branch 1480 (.branch 1400 (.branch 1360 (.leaf (48048,5,[176,816,4368,45328])) (.leaf (47883,6,[4353,34824,45056,45067]))) (.branch 1440 (.leaf (48048,5,[176,816,4368,45232])) (.leaf (30544,6,[4368,4432,17488,28672])))) (.branch 1560 (.branch 1520 (.leaf (28928,3,[16384,24576,28672])) (.leaf (599,5,[17,23,80,85]))) (.branch 1600 (.leaf (30576,5,[1792,4368,17520,28672])) (.leaf (36875,5,[4097,36864,36873]))))) (.branch 1800 (.branch 1720 (.branch 1680 (.leaf (39168,3,[4352,36864,38912])) (.leaf (1911,6,[112,119,273,1092]))) (.branch 1760 (.leaf (944,5,[128,176,672])) (.leaf (51264,3,[16448,49152,51200])))) (.branch 1880 (.branch 1840 (.leaf (37387,5,[4097,4107,36864,36873])) (.leaf (61166,6,[14,224,17636,34952,57344]))) (.branch 1920 (.leaf (26487,5,[112,279,375,17476,24576])) (.leaf (13104,5,[4352,4368,12288,13056])))))) (.branch 2280 (.branch 2120 (.branch 2040 (.branch 2000 (.leaf (827,5,[11,48,273,281])) (.leaf (58016,4,[160,16384,32896,57344]))) (.branch 2080 (.leaf (816,3,[48,272,784])) (.leaf (1360,3,[80,1088])))) (.branch 2200 (.branch 2160 (.leaf (13142,6,[80,84,4368,4438,12288])) (.leaf (3003,5,[283,2184,2827]))) (.branch 2240 (.leaf (48048,6,[176,2720,4368,34944,45056])) (.leaf (48043,5,[160,4363,34952,45056,45323]))))) (.branch 2440 (.branch 2360 (.branch 2320 (.leaf (30567,6,[7,4449,17476,28672])) (.leaf (13104,5,[48,272,816,4368]))) (.branch 2400 (.leaf (39168,3,[34816,36864])) (.leaf (30471,5,[1799,4359,17412])))) (.branch 2520 (.branch 2480 (.leaf (818,5,[48,272,816])) (.leaf (39856,6,[176,4368,37136,39040]))) (.branch 2560 (.leaf (312,3,[8,264,280])) (.branch 2600 (.leaf (854,5,[80,84,86,272])) (.leaf (29520,6,[80,4368,16464,28752])))))))))
lemma okbase387:treeOK 65535 41315 trbase387=true:=by decide +kernel
lemma u387 : V 65535 41315 [15,240,61440,4369,17476,34952] 10 := prove_submatASVX (Q:=41315) (M:=65535) (A:=[15,240,61440,4369,17476,34952]) (K:=10) (target:=41315) (ngoal:=24220) (m60:=9223372036854775807) (guard:=133152) (binit:=137313) (lanes:=[(65520,9),(30583,9),(48059,9)]) (speedPick (marker5 trbase387) okbase387) (by decide +kernel) (bc u378 (bc u385 (bc u386 ball_nil))) (by decide +kernel)
lemma u388 : V 906194358 603989254 (inpA 3803) 10 := vtr 0x38a08268e20640b10370f40744c20475044868910164d445 (by decide +kernel) u387
lemma sol3803 : root 3803 := killP (Ms:=906194358) (Ks:=10) (by decide +kernel) u388
lemma u389 : V 19008 16448 [31,992,31744,1015808,33825,67650,135300,270600] 3 := vtr 0x2443831822c1 (by decide +kernel) u16
lemma u390 : V 608256 81920 [31,992,31744,1015808,33825,67650,135300,270600] 3 := vtr 0x4c43834022c1 (by decide +kernel) u16
lemma u391 : V 24600 16392 [31,992,31744,1015808,33825,67650,135300,270600] 3 := vtr 0x104383102341 (by decide +kernel) u16
lemma u392 : V 26425 17448 [31,992,31744,1015808,33825,67650,135300,270600] 5 := vtr 0x241104387203106349102245288 (by decide +kernel) u126
lemma u393 : V 1014750 86220 [31,992,31744,1015808,33825,67650,135300,270600] 8 := vtr 0x4c924138d48c4c44c835040a18218648e44b4c34c7 (by decide +kernel) u143
lemma u394 : V 984030 65740 [31,992,31744,1015808,33825,67650,135300,270600] 6 := vtr 0x4c948c44b40a4014c41c31824c84c74c6 (by decide +kernel) u141
lemma u395 : V 2720 2080 [15,240,3840,61440,4369,8738,17476] 3 := vtr 0x1c42c3142241 (by decide +kernel) u16
lemma u396 : V 43520 10240 [15,240,3840,61440,4369,8738,17476] 3 := vtr 0x3c42c3342241 (by decide +kernel) u16
lemma u397 : V 3084 2052 [15,240,3840,61440,4369,8738,17476] 3 := vtr 0x2c32c2281 (by decide +kernel) u16
lemma u398 : V 3549 2324 [15,240,3840,61440,4369,8738,17476] 5 := vtr 0x1c12c72c32c62891021c5288 (by decide +kernel) u126
lemma u399 : V 54 34 [7,56,9,18] 3 := vtr 0x84143101 (by decide +kernel) u16
lemma u400 : V 63 34 [7,56,9,18] 4 := prove_submatASV (Q:=34) (M:=63) (A:=[7,56,9,18]) (K:=4) (target:=34) (ngoal:=29) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(54,4)]) (by decide +kernel) (bc u399 ball_nil) (by decide +kernel)
lemma u401 : V 455 258 [7,56,448,73,146] 4 := vtr 0x2061841c5 (by decide +kernel) u400
lemma u402 : V 511 266 [7,56,448,73,146] 5 := prove_submatASV (Q:=266) (M:=511) (A:=[7,56,448,73,146]) (K:=5) (target:=266) (ngoal:=245) (m60:=262143) (guard:=32) (binit:=32) (lanes:=[(455,5)]) (by decide +kernel) (bc u401 ball_nil) (by decide +kernel)
lemma u403 : V 511 266 [7,56,448,3584,585,1170] 5 := vtr 0x0 (by decide +kernel) u402
lemma u404 : V 4032 768 [7,56,448,3584,585,1170] 4 := vtr 0x2061c41852c3281242 (by decide +kernel) u400
lemma u405 : V 63 25 [3,12,48,21] 3 := prove_submatASV (Q:=25) (M:=63) (A:=[3,12,48,21]) (K:=3) (target:=25) (ngoal:=38) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u406 : V 2920 776 [7,56,448,3584,585,1170] 3 := vtr 0x1422c6204201245183 (by decide +kernel) u405
lemma u407 : V 4095 778 [7,56,448,3584,585,1170] 6 := prove_submatASV (Q:=778) (M:=4095) (A:=[7,56,448,3584,585,1170]) (K:=6) (target:=778) (ngoal:=3317) (m60:=4294967295) (guard:=133152) (binit:=141408) (lanes:=[(511,6),(4032,5),(2920,4)]) (by decide +kernel) (bc u403 (bc u404 (bc u406 ball_nil))) (by decide +kernel)
lemma u408 : V 61166 10276 [15,240,3840,61440,4369,8738,17476] 6 := vtr 0x1c63cc0c33c918538b0c238838434a381347 (by decide +kernel) u407
lemma u409 : V 65535 10548 [15,240,3840,61440,4369,8738,17476] 8 := prove_submatASV (Q:=10548) (M:=65535) (A:=[15,240,3840,61440,4369,8738,17476]) (K:=8) (target:=10548) (ngoal:=54987) (m60:=1152921504606846975) (guard:=545392672) (binit:=562710820) (lanes:=[(2720,4),(43520,4),(3084,4),(3549,6),(61166,7)]) (by decide +kernel) (bc u395 (bc u396 (bc u397 (bc u398 (bc u408 ball_nil))))) (by decide +kernel)
lemma u410 : V 913275 83048 [31,992,31744,1015808,33825,67650,135300,270600] 8 := vtr 0x4d024810438c48f20710334b4cd14534940e40648a (by decide +kernel) u409
lemma u411 : V 60942 11268 [15,240,3840,61440,4369,8738,17476] 5 := vtr 0xc13c42c7043346249385288 (by decide +kernel) u126
lemma u412 : V 63 43 [7,56,9,18] 4 := prove_submatASV (Q:=43) (M:=63) (A:=[7,56,9,18]) (K:=4) (target:=43) (ngoal:=20) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(54,4)]) (by decide +kernel) (bc u399 ball_nil) (by decide +kernel)
lemma u413 : V 63 43 [7,56,448,73,146] 4 := vtr 0x0 (by decide +kernel) u412
lemma u414 : V 438 162 [7,56,448,73,146] 3 := vtr 0x822062040811c51c3 (by decide +kernel) u405
lemma u415 : V 511 171 [7,56,448,73,146] 5 := prove_submatASV (Q:=171) (M:=511) (A:=[7,56,448,73,146]) (K:=5) (target:=171) (ngoal:=340) (m60:=1048575) (guard:=2080) (binit:=2144) (lanes:=[(63,5),(438,4)]) (by decide +kernel) (bc u413 (bc u414 ball_nil)) (by decide +kernel)
lemma u416 : V 4088 1368 [7,56,448,3584,585,1170] 5 := vtr 0x2c91432c62470c1244288102285 (by decide +kernel) u415
lemma u417 : V 4095 1368 [7,56,448,3584,585,1170] 6 := prove_submatASV (Q:=1368) (M:=4095) (A:=[7,56,448,3584,585,1170]) (K:=6) (target:=1368) (ngoal:=2727) (m60:=34359738367) (guard:=32) (binit:=32) (lanes:=[(4088,6)]) (by decide +kernel) (bc u416 ball_nil) (by decide +kernel)
lemma u418 : V 48059 10544 [15,240,3840,61440,4369,8738,17476] 6 := vtr 0xc33cc1c63c930a1043c734b1c5308 (by decide +kernel) u417
lemma u419 : V 3003 560 [15,240,3840,273,546,1092] 3 := vtr 0xc72c11c42c92c3106048242 (by decide +kernel) u137
lemma u420 : V 3549 84 [15,240,3840,273,546,1092] 3 := vtr 0x2c70c11c41c31062882822c5 (by decide +kernel) u137
lemma u421 : V 3822 612 [15,240,3840,273,546,1092] 4 := vtr 0x2c71c10452481420862892c3 (by decide +kernel) u139
lemma u422 : V 4095 628 [15,240,3840,273,546,1092] 6 := prove_submatASV (Q:=628) (M:=4095) (A:=[15,240,3840,273,546,1092]) (K:=6) (target:=628) (ngoal:=3467) (m60:=34359738367) (guard:=133152) (binit:=137378) (lanes:=[(3003,4),(3549,4),(3822,5)]) (by decide +kernel) (bc u419 (bc u420 (bc u421 ball_nil))) (by decide +kernel)
lemma u423 : V 61695 8308 [15,240,3840,61440,4369,8738,17476] 6 := vtr 0x3cc30934a38b (by decide +kernel) u422
lemma u424 : V 65535 11636 [15,240,3840,61440,4369,8738,17476] 8 := prove_submatASV (Q:=11636) (M:=65535) (A:=[15,240,3840,61440,4369,8738,17476]) (K:=8) (target:=11636) (ngoal:=53899) (m60:=18446744073709551615) (guard:=8521760) (binit:=8788132) (lanes:=[(2720,4),(60942,6),(48059,7),(61695,7)]) (by decide +kernel) (bc u395 (bc u411 (bc u418 (bc u423 ball_nil)))) (by decide +kernel)
lemma u425 : V 777975 87268 [31,992,31744,1015808,33825,67650,135300,270600] 8 := vtr 0x1044d024838c4cd14528940e18638a44f4474cb (by decide +kernel) u424
def trbase426:TreeB:=(.branch 880 (.branch 440 (.branch 200 (.branch 80 (.branch 40 (.leaf (24600,3,[8200,24576])) (.leaf (24600,3,[24,8200]))) (.branch 120 (.leaf (19008,3,[2112,18432])) (.branch 160 (.leaf (327690,3,[10,65538])) (.leaf (101376,3,[67584,98304]))))) (.branch 320 (.branch 240 (.leaf (202752,3,[6144,67584])) (.branch 280 (.leaf (101376,3,[3072,67584])) (.leaf (19008,3,[576,2112])))) (.branch 360 (.leaf (330,3,[66,320])) (.branch 400 (.leaf (608256,3,[18432,67584])) (.leaf (202752,3,[67584,196608])))))) (.branch 640 (.branch 520 (.branch 480 (.leaf (330,3,[10,66])) (.leaf (26425,6,[800,1057,8456,25600]))) (.branch 560 (.leaf (27482,6,[26,2114,8456,26624,26690])) (.branch 600 (.leaf (19008,3,[16896,18432])) (.leaf (608256,3,[67584,589824]))))) (.branch 760 (.branch 680 (.leaf (608256,3,[18432,540672])) (.branch 720 (.leaf (101472,4,[3072,67648,98304])) (.leaf (26425,5,[800,8456,25600,25633])))) (.branch 800 (.leaf (951229,6,[29,32801,131204,950536])) (.branch 840 (.leaf (878618,6,[26,26624,67586,337930])) (.leaf (878618,6,[26624,26650,67586,270344]))))))) (.branch 1320 (.branch 1080 (.branch 960 (.branch 920 (.leaf (19008,3,[576,16896])) (.leaf (27418,4,[2074,8456,26624]))) (.branch 1000 (.leaf (27482,7,[26,2114,8456,26624])) (.branch 1040 (.leaf (878618,7,[26,26624,67586,270344])) (.leaf (878618,6,[26624,67586,270344,851968,851994]))))) (.branch 1200 (.branch 1120 (.leaf (27482,6,[2114,8456,26624,27456])) (.branch 1160 (.leaf (28536,6,[864,1080,2112,8456,27648])) (.leaf (813082,4,[2074,26624,270344])))) (.branch 1240 (.leaf (642656,6,[608,67648,101472,622592])) (.branch 1280 (.leaf (100960,3,[608,32800,67648,98304])) (.leaf (57897,4,[9,16929,24576,32801,41512])))))) (.branch 1560 (.branch 1440 (.branch 1360 (.leaf (27482,6,[26,2114,2882,8456,26624])) (.branch 1400 (.leaf (608832,5,[67648,589824,608256])) (.leaf (642656,6,[608,33824,67648,622592])))) (.branch 1480 (.leaf (608832,5,[576,19008,67648])) (.branch 1520 (.leaf (20019,3,[544,1057,2067])) (.leaf (743446,5,[22528,67586,135172,720896]))))) (.branch 1680 (.branch 1600 (.leaf (197332,4,[640,704,65620,131204,196608])) (.branch 1640 (.leaf (9225,3,[9,8200])) (.leaf (27482,6,[832,858,2114,8456,26624])))) (.branch 1720 (.leaf (744150,6,[22528,67670,135300,720896,721600])) (.branch 1760 (.leaf (744150,6,[704,67670,135300,721600])) (.leaf (642656,6,[608,33824,575008,622592]))))))))
lemma okbase426:treeOK 1048575 87276 trbase426=true:=by decide +kernel
lemma u426 : V 1048575 87276 [31,992,31744,1015808,33825,67650,135300,270600] 10 := prove_submatASVX (Q:=87276) (M:=1048575) (A:=[31,992,31744,1015808,33825,67650,135300,270600]) (K:=10) (target:=87276) (ngoal:=961299) (m60:=633825300114114700748351602687) (guard:=142971416741920) (binit:=147441421805990) (lanes:=[(19008,4),(608256,4),(24600,4),(26425,6),(1014750,9),(984030,7),(913275,9),(777975,9)]) (speedPick (marker5 trbase426) okbase426) (by decide +kernel) (bc u389 (bc u390 (bc u391 (bc u392 (bc u393 (bc u394 (bc u410 (bc u425 ball_nil)))))))) (by decide +kernel)
lemma u427 : V 59992968640 2770076928 (inpA 2047) 10 := vtr 0x8d47908938127d12c51812842031c274f60b70e68d64c5ca8865895088c7 (by decide +kernel) u426
lemma sol2047 : root 2047 := killP (Ms:=59992968640) (Ks:=10) (by decide +kernel) u427
lemma u428 : V 819 291 [15,240,3840,61440,4369,17476,34952] 4 := vtr 0x241145043202244 (by decide +kernel) u130
lemma u429 : V 13059 8451 [15,240,3840,61440,4369,17476,34952] 4 := vtr 0x241345043202306244 (by decide +kernel) u130
lemma u430 : V 1904 528 [15,240,3840,273,1092,2184] 4 := vtr 0x246284205243181202 (by decide +kernel) u400
lemma u431 : V 504 136 [7,56,448,73,292] 4 := vtr 0x1c62041851831c1202 (by decide +kernel) u400
lemma u432 : V 63 38 [3,12,48,21] 3 := prove_submatASV (Q:=38) (M:=63) (A:=[3,12,48,21]) (K:=3) (target:=38) (ngoal:=25) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u433 : V 219 138 [7,56,448,73,292] 3 := vtr 0x1041c6103185 (by decide +kernel) u432
lemma u434 : V 511 142 [7,56,448,73,292] 5 := prove_submatASV (Q:=142) (M:=511) (A:=[7,56,448,73,292]) (K:=5) (target:=142) (ngoal:=369) (m60:=1048575) (guard:=2080) (binit:=2144) (lanes:=[(504,5),(219,4)]) (by decide +kernel) (bc u431 (bc u433 ball_nil)) (by decide +kernel)
lemma u435 : V 1911 534 [15,240,3840,273,1092,2184] 5 := vtr 0x145248186289184287 (by decide +kernel) u434
lemma u436 : V 187 18 [15,240,3840,273,1092,2184] 4 := vtr 0x460050431c11c2 (by decide +kernel) u400
lemma u437 : V 3003 2578 [15,240,3840,273,1092,2184] 5 := vtr 0x1450482422460c92c3244007241 (by decide +kernel) u434
lemma u438 : V 4095 2582 [15,240,3840,273,1092,2184] 7 := prove_submatASV (Q:=2582) (M:=4095) (A:=[15,240,3840,273,1092,2184]) (K:=7) (target:=2582) (ngoal:=1513) (m60:=34359738367) (guard:=8521760) (binit:=8792162) (lanes:=[(1904,5),(1911,6),(187,5),(3003,6)]) (by decide +kernel) (bc u430 (bc u435 (bc u436 (bc u437 ball_nil)))) (by decide +kernel)
lemma u439 : V 65520 41312 [15,240,3840,61440,4369,17476,34952] 7 := vtr 0x2462c82872052422c428320134a3cc38b309 (by decide +kernel) u438
lemma u440 : V 4095 2659 [15,240,3840,273,1092,2184] 7 := prove_submatASV (Q:=2659) (M:=4095) (A:=[15,240,3840,273,1092,2184]) (K:=7) (target:=2659) (ngoal:=1436) (m60:=68719476735) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u441 : V 61695 41059 [15,240,3840,61440,4369,17476,34952] 7 := vtr 0x34a3cc38b309 (by decide +kernel) u440
def trbase442:TreeB:=(.branch 880 (.branch 440 (.branch 200 (.branch 80 (.branch 40 (.leaf (1360,3,[80,272])) (.leaf (13056,3,[4352,4864,12288]))) (.branch 120 (.leaf (36873,3,[4097,36864])) (.branch 160 (.leaf (85,3,[5,17])) (.leaf (36873,3,[9,4097]))))) (.branch 320 (.branch 240 (.leaf (57568,4,[224,16448,32896])) (.branch 280 (.leaf (57568,4,[16448,32896,57344])) (.leaf (45067,4,[4097,32776,45056,45057])))) (.branch 360 (.leaf (85,3,[17,80])) (.branch 400 (.leaf (13056,3,[8704,12288])) (.leaf (816,3,[48,272,784])))))) (.branch 640 (.branch 520 (.branch 480 (.leaf (85,3,[68,80])) (.leaf (36873,3,[32776,36864]))) (.branch 560 (.leaf (49344,3,[192,16448])) (.branch 600 (.leaf (816,3,[272,768])) (.leaf (47883,6,[11,2816,4353,34824]))))) (.branch 760 (.branch 680 (.leaf (39168,3,[4352,36864])) (.branch 720 (.leaf (49344,3,[32896,49152])) (.leaf (47883,6,[2816,4353,34824,45056])))) (.branch 800 (.leaf (119,4,[17,68,112])) (.branch 840 (.leaf (1399,5,[7,112,273,1348])) (.leaf (87,5,[17,80,85]))))))) (.branch 1320 (.branch 1080 (.branch 960 (.branch 920 (.leaf (1911,6,[7,273,1092,1792])) (.leaf (57582,5,[14,16612,32904,57344]))) (.branch 1000 (.leaf (1911,6,[112,273,1092,1792])) (.branch 1040 (.leaf (30576,6,[112,4368,4464,17472,28672])) (.leaf (36875,5,[4097,36864,36873]))))) (.branch 1200 (.branch 1120 (.leaf (742,4,[6,68,128,224])) (.branch 1160 (.leaf (48048,6,[176,4368,34944,45056])) (.leaf (47883,5,[4353,6913,34824,45056])))) (.branch 1240 (.leaf (816,3,[544,768])) (.branch 1280 (.leaf (48048,5,[176,816,2816,4368])) (.leaf (47371,5,[11,4353,35080,45056])))))) (.branch 1560 (.branch 1440 (.branch 1360 (.leaf (13056,3,[768,4352])) (.branch 1400 (.leaf (37296,4,[176,4368,32896,36864])) (.leaf (13056,3,[768,8704])))) (.branch 1480 (.leaf (119,4,[7,17,68,113])) (.branch 1520 (.leaf (45067,4,[11,4097,32776,45057])) (.leaf (48048,5,[176,2816,4368,47232]))))) (.branch 1680 (.branch 1600 (.leaf (30576,6,[112,4368,5904,17472,28672])) (.branch 1640 (.leaf (30576,5,[1792,4368,17520,28672])) (.leaf (49344,3,[16448,49152])))) (.branch 1720 (.leaf (29440,5,[16384,25088,28672])) (.branch 1760 (.leaf (30544,6,[80,4368,17488,28672])) (.leaf (30576,6,[112,4368,21840,28672]))))))))
lemma okbase442:treeOK 65535 41315 trbase442=true:=by decide +kernel
lemma u442 : V 65535 41315 [15,240,3840,61440,4369,17476,34952] 9 := prove_submatASVX (Q:=41315) (M:=65535) (A:=[15,240,3840,61440,4369,17476,34952]) (K:=9) (target:=41315) (ngoal:=24220) (m60:=9223372036854775807) (guard:=8521760) (binit:=8788260) (lanes:=[(819,5),(13059,5),(65520,8),(61695,8)]) (speedPick (marker5 trbase442) okbase442) (by decide +kernel) (bc u428 (bc u429 (bc u439 (bc u441 ball_nil)))) (by decide +kernel)
lemma u443 : V 906194358 603989254 (inpA 3839) 9 := vtr 0x38a08268e20640b10370f40744c20475044868910164d445 (by decide +kernel) u442
lemma sol3839 : root 3839 := killP (Ms:=906194358) (Ks:=9) (by decide +kernel) u443
lemma u444 : V 13056 8448 [15,240,3840,4369,8738,17476,34952] 3 := vtr 0x304343202241 (by decide +kernel) u16
lemma u445 : V 36873 32769 [15,240,3840,4369,8738,17476,34952] 3 := vtr 0x3043c3002301 (by decide +kernel) u16
lemma u446 : V 39168 33024 [15,240,3840,4369,8738,17476,34952] 3 := vtr 0x3043c32022c1 (by decide +kernel) u16
lemma u447 : V 49344 32832 [15,240,3840,4369,8738,17476,34952] 3 := vtr 0x3843c31821c1 (by decide +kernel) u16
lemma u448 : V 57568 41056 [15,240,3840,4369,8738,17476,34952] 4 := vtr 0x3813c53431821c61c4 (by decide +kernel) u130
lemma u449 : V 216 136 [7,56,73,146,292] 3 := vtr 0x1841c3182101 (by decide +kernel) u16
lemma u450 : V 360 264 [7,56,73,146,292] 3 := vtr 0x184203182141 (by decide +kernel) u16
lemma u451 : V 455 387 [7,56,73,146,292] 4 := vtr 0x1812051c31821c6184 (by decide +kernel) u130
lemma u452 : V 511 395 [7,56,73,146,292] 6 := prove_submatASV (Q:=395) (M:=511) (A:=[7,56,73,146,292]) (K:=6) (target:=395) (ngoal:=116) (m60:=1048575) (guard:=133152) (binit:=137378) (lanes:=[(216,4),(360,4),(455,5)]) (by decide +kernel) (bc u449 (bc u450 (bc u451 ball_nil))) (by decide +kernel)
lemma u453 : V 47883 41219 [15,240,3840,4369,8738,17476,34952] 6 := vtr 0x3073c93483c42c62453c3 (by decide +kernel) u452
lemma u454 : V 3003 2579 [15,240,273,546,1092,2184] 6 := vtr 0x2072c9248104246245243 (by decide +kernel) u452
lemma u455 : V 4095 2579 [15,240,273,546,1092,2184] 7 := prove_submatASV (Q:=2579) (M:=4095) (A:=[15,240,273,546,1092,2184]) (K:=7) (target:=2579) (ngoal:=1516) (m60:=34359738367) (guard:=32) (binit:=32) (lanes:=[(3003,7)]) (by decide +kernel) (bc u454 ball_nil) (by decide +kernel)
lemma u456 : V 65295 41219 [15,240,3840,4369,8738,17476,34952] 7 := vtr 0x38b3093cc34a3873053c8346 (by decide +kernel) u455
def trbase457:TreeB:=(.branch 600 (.branch 280 (.branch 120 (.branch 40 (.leaf (36873,3,[9,32776])) (.branch 80 (.leaf (49344,3,[192,16448])) (.leaf (816,3,[544,768])))) (.branch 200 (.branch 160 (.leaf (49344,3,[192,32896])) (.leaf (13056,3,[768,4352]))) (.branch 240 (.leaf (36873,3,[9,4097])) (.leaf (53469,6,[13,208,4113,32904]))))) (.branch 440 (.branch 360 (.branch 320 (.leaf (47872,5,[2816,8704,13056])) (.leaf (816,3,[272,768]))) (.branch 400 (.leaf (13056,3,[768,8704])) (.leaf (85,3,[5,68])))) (.branch 520 (.branch 480 (.leaf (53469,6,[13,208,16452,32904])) (.leaf (57582,5,[224,8238,16452,32904]))) (.branch 560 (.leaf (56784,6,[208,3328,4368,34944])) (.leaf (48059,6,[11,2827,4529,8738,34952])))))) (.branch 880 (.branch 720 (.branch 640 (.leaf (33290,3,[512,514,522])) (.branch 680 (.leaf (45067,4,[11,4097,32776])) (.leaf (45243,5,[11,4113,8370,32904])))) (.branch 800 (.branch 760 (.leaf (49358,5,[14,192,16452,16454])) (.leaf (85,3,[17,80]))) (.branch 840 (.leaf (47883,6,[2816,2827,4353,8706])) (.leaf (39177,5,[2304,4353,34824,39168]))))) (.branch 1040 (.branch 960 (.branch 920 (.leaf (61695,7,[15,240,4113,16452,32904])) (.leaf (48059,7,[11,2816,4529,8738,34952]))) (.branch 1000 (.leaf (48048,5,[2816,4368,8880,34944])) (.leaf (53469,7,[13,208,4113,32904])))) (.branch 1120 (.branch 1080 (.leaf (30576,6,[112,1792,8736,17472])) (.leaf (47881,6,[2816,4353,8704,8713,34824]))) (.branch 1160 (.leaf (61679,7,[15,4097,4321,16452,32904])) (.leaf (48048,6,[176,2816,4368,13104])))))))
lemma okbase457:treeOK 65535 41315 trbase457=true:=by decide +kernel
lemma u457 : V 65535 41315 [15,240,3840,4369,8738,17476,34952] 9 := prove_submatASVX (Q:=41315) (M:=65535) (A:=[15,240,3840,4369,8738,17476,34952]) (K:=9) (target:=41315) (ngoal:=24220) (m60:=9223372036854775807) (guard:=2233928386592) (binit:=2304863787365) (lanes:=[(13056,4),(36873,4),(39168,4),(49344,4),(57568,5),(47883,7),(65295,8)]) (speedPick (marker5 trbase457) okbase457) (by decide +kernel) (bc u444 (bc u445 (bc u446 (bc u447 (bc u448 (bc u453 (bc u456 ball_nil))))))) (by decide +kernel)
lemma u458 : V 906194358 603989254 (inpA 4079) 9 := vtr 0x70f64d75068e40b68944c70a1030411441024071c5448686 (by decide +kernel) u457
lemma sol4079 : root 4079 := killP (Ms:=906194358) (Ks:=9) (by decide +kernel) u458
lemma u459 : V 6150 4098 [31,992,31744,1057,2114,8456,16912] 3 := vtr 0x843032c1 (by decide +kernel) u16
lemma u460 : V 396 136 [31,992,31744,1057,2114,8456,16912] 3 := vtr 0x841c31c2201 (by decide +kernel) u16
lemma u461 : V 6342 4290 [31,992,31744,1057,2114,8456,16912] 4 := vtr 0x813051c32c6184 (by decide +kernel) u130
lemma u462 : V 14798 4298 [31,992,31744,1057,2114,8456,16912] 6 := vtr 0x873093463050412c32c2 (by decide +kernel) u452
lemma u463 : V 30653 5768 [31,992,31744,1057,2114,8456,16912] 7 := vtr 0x860081070c500208424320130a28c38b349 (by decide +kernel) u438
def trbase464:TreeB:=(.branch 400 (.branch 200 (.branch 80 (.branch 40 (.leaf (12300,3,[12,8200])) (.leaf (7392,4,[224,1056,2112]))) (.branch 120 (.leaf (22176,4,[1056,16896,21504])) (.branch 160 (.leaf (792,3,[24,264])) (.leaf (792,3,[264,768]))))) (.branch 280 (.branch 240 (.leaf (9225,3,[8200,9216])) (.leaf (9225,3,[9,8200]))) (.branch 320 (.leaf (14798,5,[14,8456,10698,14336])) (.branch 360 (.leaf (6150,3,[2050,2054,6144])) (.leaf (396,3,[12,264])))))) (.branch 600 (.branch 480 (.branch 440 (.leaf (12684,5,[384,396,8456])) (.leaf (7398,5,[224,1062,2114,7168]))) (.branch 520 (.leaf (14734,6,[14,2434,8456,14336])) (.branch 560 (.leaf (7399,6,[7,224,1057,2114])) (.leaf (396,3,[264,384]))))) (.branch 720 (.branch 640 (.leaf (7399,6,[7,1057,2114,7168])) (.branch 680 (.leaf (23254,5,[22,2114,17104,22528])) (.leaf (7332,4,[160,1056,2048,7168])))) (.branch 760 (.leaf (14798,6,[14,448,462,2114,8456])) (.branch 800 (.leaf (14798,6,[448,8456,10570,14336])) (.leaf (7399,5,[7,224,2114,7201])))))))
lemma okbase464:treeOK 32767 5834 trbase464=true:=by decide +kernel
lemma u464 : V 32767 5834 [31,992,31744,1057,2114,8456,16912] 9 := prove_submatASVX (Q:=5834) (M:=32767) (A:=[31,992,31744,1057,2114,8456,16912]) (K:=9) (target:=5834) (ngoal:=26933) (m60:=72057594037927935) (guard:=545392672) (binit:=562710885) (lanes:=[(6150,4),(396,4),(6342,5),(14798,7),(30653,8)]) (speedPick (marker5 trbase464) okbase464) (by decide +kernel) (bc u459 (bc u460 (bc u461 (bc u462 (bc u463 ball_nil))))) (by decide +kernel)
lemma u465 : V 67612184448 11475617024 (inpA 3583) 9 := vtr 0x84d8cf88e80c7cb2438057c42021c16c874a709687646 (by decide +kernel) u464
lemma sol3583 : root 3583 := killP (Ms:=67612184448) (Ks:=9) (by decide +kernel) u465
lemma u466 : V 4039 1348 [7,56,448,585,2340] 7 := vtr 0x2832422c12462c52841c9188 (by decide +kernel) u62
lemma u467 : V 4095 1404 [7,56,448,585,2340] 8 := prove_submatASV (Q:=1404) (M:=4095) (A:=[7,56,448,585,2340]) (K:=8) (target:=1404) (ngoal:=2691) (m60:=34359738367) (guard:=32) (binit:=32) (lanes:=[(4039,8)]) (by decide +kernel) (bc u466 ball_nil) (by decide +kernel)
lemma u468 : V 30583 9588 [15,240,3840,4369,17476,34952] 8 := vtr 0x34b24814530a20714438c349346 (by decide +kernel) u467
lemma u469 : V 4039 898 [7,56,448,1170,2340] 7 := vtr 0x2432c22812862452c4189188 (by decide +kernel) u62
lemma u470 : V 4095 922 [7,56,448,1170,2340] 8 := prove_submatASV (Q:=922) (M:=4095) (A:=[7,56,448,1170,2340]) (K:=8) (target:=922) (ngoal:=3173) (m60:=68719476735) (guard:=32) (binit:=32) (lanes:=[(4039,8)]) (by decide +kernel) (bc u469 ball_nil) (by decide +kernel)
lemma u471 : V 61166 11364 [15,240,3840,4369,17476,34952] 8 := vtr 0x34a0413471443cc1433c91c638b1c2388345 (by decide +kernel) u470
lemma u472 : V 1911 596 [15,240,273,1092,2184] 7 := vtr 0x243202281206285244288 (by decide +kernel) u62
lemma u473 : V 4095 724 [15,240,273,1092,2184] 8 := prove_submatASV (Q:=724) (M:=4095) (A:=[15,240,273,1092,2184]) (K:=8) (target:=724) (ngoal:=3371) (m60:=34359738367) (guard:=32) (binit:=32) (lanes:=[(1911,8)]) (by decide +kernel) (bc u472 ball_nil) (by decide +kernel)
lemma u474 : V 65295 11524 [15,240,3840,4369,17476,34952] 8 := vtr 0x34a3093cc38b3463053c8387 (by decide +kernel) u473
lemma u475 : V 48048 10544 [15,240,3840,4369,17476,34952] 6 := vtr 0x3482421453c92c33463073c1344 (by decide +kernel) u337
lemma u476 : V 61152 11360 [15,240,3840,4369,17476,34952] 6 := vtr 0x3482421453c92c3346387281384 (by decide +kernel) u337
lemma u477 : V 63 19 [7,9,36] 3 := prove_submatASV (Q:=19) (M:=63) (A:=[7,9,36]) (K:=3) (target:=19) (ngoal:=44) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma u478 : V 2992 560 [15,240,273,1092,2184] 3 := vtr 0x2452c62042c21c3241 (by decide +kernel) u477
lemma u479 : V 4095 628 [15,240,273,1092,2184] 7 := prove_submatASV (Q:=628) (M:=4095) (A:=[15,240,273,1092,2184]) (K:=7) (target:=628) (ngoal:=3467) (m60:=34359738367) (guard:=2080) (binit:=2275) (lanes:=[(1542,4),(2992,4)]) (by decide +kernel) (bc u355 (bc u478 ball_nil)) (by decide +kernel)
lemma u480 : V 61695 8308 [15,240,3840,4369,17476,34952] 7 := vtr 0x34a3cc30938b (by decide +kernel) u479
def trbase481:TreeB:=(.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (13056,3,[768,4352])) (.leaf (2720,3,[2176,2560]))) (.branch 120 (.leaf (48048,6,[2816,2992,4368,34944])) (.leaf (13056,3,[4352,12288])))) (.branch 240 (.branch 200 (.leaf (13056,3,[768,8704])) (.leaf (43520,3,[2560,34816]))) (.branch 280 (.leaf (47872,5,[2816,4352,13056])) (.branch 320 (.leaf (47872,5,[2816,34816,43520])) (.leaf (24582,3,[6,16388])))))) (.branch 520 (.branch 440 (.branch 400 (.leaf (48048,5,[176,2816,35712,39312])) (.leaf (47920,6,[2816,4368,34816,34864]))) (.branch 480 (.leaf (20692,3,[208,4116,4244,16452])) (.leaf (15248,5,[144,2176,2816,4368,7056])))) (.branch 600 (.branch 560 (.leaf (48048,6,[176,2816,34944,39312])) (.leaf (48048,6,[176,2816,4368,34944,45232]))) (.branch 640 (.leaf (43680,5,[160,2720,34944])) (.branch 680 (.leaf (43520,3,[2560,8704])) (.leaf (28384,6,[2176,3584,3808,3808,17472])))))))
lemma okbase481:treeOK 65535 11636 trbase481=true:=by decide +kernel
lemma u481 : V 65535 11636 [15,240,3840,4369,17476,34952] 10 := prove_submatASVX (Q:=11636) (M:=65535) (A:=[15,240,3840,4369,17476,34952]) (K:=10) (target:=11636) (ngoal:=53899) (m60:=18446744073709551615) (guard:=34905131040) (binit:=37103736929) (lanes:=[(30583,9),(61166,9),(65295,9),(48048,7),(61152,7),(61695,8)]) (speedPick (marker5 trbase481) okbase481) (by decide +kernel) (bc u468 (bc u471 (bc u474 (bc u475 (bc u476 (bc u480 ball_nil)))))) (by decide +kernel)
lemma u482 : V 42540468672 2770075904 (inpA 3931) 10 := vtr 0x7ce1c264a4c68d02c474c5c878d18160948580f60368b507 (by decide +kernel) u481
lemma sol3931 : root 3931 := killP (Ms:=42540468672) (Ks:=10) (by decide +kernel) u482
lemma u483 : V 37008 4224 [15,240,3840,8738,17476,34952] 3 := vtr 0x3023c11041c3 (by decide +kernel) u58
lemma u484 : V 48059 12450 [15,240,3840,8738,17476,34952] 7 := vtr 0x30a20c00910b3c20041c33463083c5347 (by decide +kernel) u479
lemma u485 : V 1731 1538 [7,56,448,1170,2340] 3 := vtr 0x2451860042821c3281 (by decide +kernel) u477
lemma u486 : V 1752 1552 [7,56,448,1170,2340] 3 := vtr 0x2451862821c3241 (by decide +kernel) u477
lemma u487 : V 2605 2564 [7,56,448,1170,2340] 3 := vtr 0x2450c60042c2003 (by decide +kernel) u477
lemma u488 : V 2920 2816 [7,56,448,1170,2340] 3 := vtr 0x2450c61842c2183201 (by decide +kernel) u477
lemma u489 : V 4095 3862 [7,56,448,1170,2340] 7 := prove_submatASV (Q:=3862) (M:=4095) (A:=[7,56,448,1170,2340]) (K:=7) (target:=3862) (ngoal:=233) (m60:=34359738367) (guard:=8521760) (binit:=9320675) (lanes:=[(1731,4),(1752,4),(2605,4),(2920,4)]) (by decide +kernel) (bc u485 (bc u486 (bc u487 (bc u488 ball_nil)))) (by decide +kernel)
lemma u490 : V 30583 29734 [15,240,3840,8738,17476,34952] 7 := vtr 0x30a20710434b30814538c349346 (by decide +kernel) u489
def trbase491:TreeB:=(.branch 520 (.branch 240 (.branch 120 (.branch 40 (.leaf (4165,3,[5,64,68])) (.branch 80 (.leaf (5440,3,[64,1088,1280])) (.leaf (37008,3,[32896,36864])))) (.branch 160 (.leaf (37008,3,[144,4112])) (.branch 200 (.leaf (53469,5,[208,221,16452,32904])) (.leaf (26208,4,[96,1536,8736]))))) (.branch 360 (.branch 280 (.leaf (4611,3,[3,512,514])) (.branch 320 (.leaf (56784,5,[208,3536,17472,34944])) (.leaf (56784,5,[208,3328,17472,34944,35024])))) (.branch 440 (.branch 400 (.leaf (4611,3,[512,514,515])) (.leaf (30583,6,[7,112,1792,8738,17476]))) (.branch 480 (.leaf (48048,5,[176,2816,8880,43680])) (.leaf (53469,6,[208,221,16452,32904])))))) (.branch 800 (.branch 640 (.branch 560 (.leaf (48059,6,[11,176,8738,35723])) (.branch 600 (.leaf (48059,5,[176,8738,12336,34955])) (.leaf (38336,5,[192,1216,1472,32896])))) (.branch 720 (.branch 680 (.leaf (48059,5,[11,176,8738,35720,35771])) (.leaf (53469,5,[13,208,16452,32904,32984]))) (.branch 760 (.leaf (48048,6,[176,2816,8736,43680])) (.leaf (30583,6,[7,119,1792,8738,17524]))))) (.branch 920 (.branch 840 (.leaf (56784,6,[208,3536,17472,34944])) (.branch 880 (.leaf (37563,6,[11,176,546,33416,33464])) (.leaf (13107,5,[48,768,8739,8754])))) (.branch 1000 (.branch 960 (.leaf (48059,6,[176,2816,8738,35723])) (.leaf (48059,6,[176,8738,35720,35723]))) (.branch 1040 (.leaf (48059,4,[8738,34955,35595,47883])) (.leaf (48059,5,[176,2816,8738,34955,35771])))))))
lemma okbase491:treeOK 65535 29862 trbase491=true:=by decide +kernel
lemma u491 : V 65535 29862 [15,240,3840,8738,17476,34952] 9 := prove_submatASVX (Q:=29862) (M:=65535) (A:=[15,240,3840,8738,17476,34952]) (K:=9) (target:=29862) (ngoal:=35673) (m60:=18446744073709551615) (guard:=133152) (binit:=137317) (lanes:=[(37008,4),(48059,8),(30583,8)]) (speedPick (marker5 trbase491) okbase491) (by decide +kernel) (bc u483 (bc u484 (bc u490 ball_nil))) (by decide +kernel)
lemma u492 : V 7722845 3441932 (inpA 4023) 9 := vtr 0x48d59050e54f48940c54a58b104082103185588486547 (by decide +kernel) u491
lemma sol4023 : root 4023 := killP (Ms:=7722845) (Ks:=9) (by decide +kernel) u492
lemma u493 : V 63250108032 11408507904 (inpA 4093) 8 := vtr 0x2c72462856447436c27017cc8cb84a889 (by decide +kernel) u26
lemma sol4093 : root 4093 := killP (Ms:=63250108032) (Ks:=8) (by decide +kernel) u493
lemma u494 : V 25081939392 2231371008 (inpA 4063) 8 := vtr 0x7888878067c588428320278160c70b68a649 (by decide +kernel) u26
lemma sol4063 : root 4063 := killP (Ms:=25081939392) (Ks:=8) (by decide +kernel) u494
lemma u495 : V 385971648 83895552 (inpA 4091) 8 := vtr 0x30840738634540428320230160c70b68a649 (by decide +kernel) u26
lemma sol4091 : root 4091 := killP (Ms:=385971648) (Ks:=8) (by decide +kernel) u495
lemma u496 : V 54525955200 2684355584 (inpA 2015) 7 := vtr 0x8c68857c47437026412c9288287 (by decide +kernel) u56
lemma sol2015 : root 2015 := killP (Ms:=54525955200) (Ks:=7) (by decide +kernel) u496
lemma u497 : V 839068800 536880128 (inpA 2043) 7 := vtr 0x4464053447437026412c9288287 (by decide +kernel) u56
lemma sol2043 : root 2043 := killP (Ms:=839068800) (Ks:=7) (by decide +kernel) u497
lemma u498 : V 41449687424 2753036544 (inpA 2031) 8 := vtr 0x74a8cb5c96421c47c34c16865c8807505 (by decide +kernel) u357
lemma sol2031 : root 2031 := killP (Ms:=41449687424) (Ks:=8) (by decide +kernel) u498
lemma u499 : V 851971200 537396224 (inpA 2039) 7 := vtr 0x5c65854c47437026412c9288287 (by decide +kernel) u56
lemma sol2039 : root 2039 := killP (Ms:=851971200) (Ks:=7) (by decide +kernel) u499
lemma u500 : V 54525955200 2684355584 (inpA 2045) 7 := vtr 0x2c61c52847436427018c97c8887 (by decide +kernel) u56
lemma sol2045 : root 2045 := killP (Ms:=54525955200) (Ks:=7) (by decide +kernel) u500
lemma u501 : V 838864050 536871938 (inpA 2046) 7 := vtr 0x447437026412c9288287 (by decide +kernel) u56
lemma sol2046 : root 2046 := killP (Ms:=838864050) (Ks:=7) (by decide +kernel) u501
lemma u502 : V 54525955200 2684355584 (inpA 3039) 7 := vtr 0x8868c57c42832c21c1709748647 (by decide +kernel) u56
lemma sol3039 : root 3039 := killP (Ms:=54525955200) (Ks:=7) (by decide +kernel) u502
lemma u503 : V 839068800 536880128 (inpA 3067) 7 := vtr 0x4064453442832c21c1709748647 (by decide +kernel) u56
lemma sol3067 : root 3067 := killP (Ms:=839068800) (Ks:=7) (by decide +kernel) u503
lemma u504 : V 54525955200 2684355584 (inpA 3055) 7 := vtr 0x7066457442831c22c18897c88c7 (by decide +kernel) u56
lemma sol3055 : root 3055 := killP (Ms:=54525955200) (Ks:=7) (by decide +kernel) u504
lemma u505 : V 851971200 537396224 (inpA 3063) 7 := vtr 0x5865c54c42832c21c1709748647 (by decide +kernel) u56
lemma sol3063 : root 3063 := killP (Ms:=851971200) (Ks:=7) (by decide +kernel) u505
lemma u506 : V 6555225 2360328 (inpA 3069) 7 := vtr 0x283182241106245589488547 (by decide +kernel) u62
lemma sol3069 : root 3069 := killP (Ms:=6555225) (Ks:=7) (by decide +kernel) u506
lemma u507 : V 838864050 536871938 (inpA 3070) 7 := vtr 0x1060442832c21c1709748647 (by decide +kernel) u56
lemma sol3070 : root 3070 := killP (Ms:=838864050) (Ks:=7) (by decide +kernel) u507
lemma u508 : V 1285 260 [15,240,3840,273,546,2184] 3 := vtr 0x284202 (by decide +kernel) u16
lemma u509 : V 102 36 [15,240,3840,273,546,2184] 3 := vtr 0x184142141 (by decide +kernel) u16
lemma u510 : V 204 132 [15,240,3840,273,546,2184] 3 := vtr 0x1841c2181 (by decide +kernel) u16
lemma u511 : V 1911 804 [15,240,3840,273,546,2184] 6 := vtr 0x186285084289288007003242241 (by decide +kernel) u23
lemma u512 : V 3822 676 [15,240,3840,273,546,2184] 6 := vtr 0x2861850842c9087243282281 (by decide +kernel) u23
lemma u513 : V 4095 932 [15,240,3840,273,546,2184] 8 := prove_submatASV (Q:=932) (M:=4095) (A:=[15,240,3840,273,546,2184]) (K:=8) (target:=932) (ngoal:=3163) (m60:=34359738367) (guard:=545392672) (binit:=562448676) (lanes:=[(1285,4),(102,4),(204,4),(1911,7),(3822,7)]) (by decide +kernel) (bc u508 (bc u509 (bc u510 (bc u511 (bc u512 ball_nil))))) (by decide +kernel)
lemma u514 : V 63250108032 11408507904 (inpA 3071) 8 := vtr 0x2831c12c42427076457486c688b7c98cc84a (by decide +kernel) u513
lemma sol3071 : root 3071 := killP (Ms:=63250108032) (Ks:=8) (by decide +kernel) u514
lemma u515 : V 65431146240 9328133376 (inpA 3551) 8 := vtr 0x84a8cc88b8098428c48838016c6748707685 (by decide +kernel) u357
lemma sol3551 : root 3551 := killP (Ms:=65431146240) (Ks:=8) (by decide +kernel) u515
lemma u516 : V 1006882560 738231552 (inpA 3579) 8 := vtr 0x3ca44c40b3893c24444033816c6748707685 (by decide +kernel) u357
lemma sol3579 : root 3579 := killP (Ms:=1006882560) (Ks:=8) (by decide +kernel) u516
lemma u517 : V 204 72 [15,3840,273,546,2184] 3 := vtr 0x1821c1084 (by decide +kernel) u58
lemma u518 : V 3822 1130 [15,3840,273,546,2184] 6 := vtr 0x1860852841c32822c1189288247 (by decide +kernel) u104
lemma u519 : V 438 306 [7,448,73,146] 4 := vtr 0x1440862021032051c1 (by decide +kernel) u89
lemma u520 : V 504 368 [7,448,73,146] 4 := vtr 0x1441022031851c1 (by decide +kernel) u89
lemma u521 : V 511 370 [7,448,73,146] 6 := prove_submatASV (Q:=370) (M:=511) (A:=[7,448,73,146]) (K:=6) (target:=370) (ngoal:=141) (m60:=1048575) (guard:=2080) (binit:=2145) (lanes:=[(438,5),(504,5)]) (by decide +kernel) (bc u519 (bc u520 ball_nil)) (by decide +kernel)
lemma u522 : V 1911 1378 [15,3840,273,546,2184] 6 := vtr 0x186104185289287248 (by decide +kernel) u521
lemma u523 : V 4095 1386 [15,3840,273,546,2184] 8 := prove_submatASV (Q:=1386) (M:=4095) (A:=[15,3840,273,546,2184]) (K:=8) (target:=1386) (ngoal:=2709) (m60:=68719476735) (guard:=133152) (binit:=137316) (lanes:=[(204,4),(3822,7),(1911,7)]) (by decide +kernel) (bc u517 (bc u518 (bc u522 ball_nil))) (by decide +kernel)
lemma u524 : V 32715573120 10938746112 (inpA 3567) 8 := vtr 0x6c770864568684b88c7c980a8038447017c2 (by decide +kernel) u523
lemma sol3567 : root 3567 := killP (Ms:=32715573120) (Ks:=8) (by decide +kernel) u524
lemma u525 : V 49344 16512 [15,240,3840,4369,8738,34952] 3 := vtr 0x3823c11841c3 (by decide +kernel) u58
lemma u526 : V 61152 25760 [15,240,3840,4369,8738,34952] 6 := vtr 0x3861852843c31c22c1349388247 (by decide +kernel) u104
lemma u527 : V 3504 3344 [7,56,448,585,1170] 4 := vtr 0x2c42022831c1 (by decide +kernel) u89
lemma u528 : V 4095 3862 [7,56,448,585,1170] 7 := prove_submatASV (Q:=3862) (M:=4095) (A:=[7,56,448,585,1170]) (K:=7) (target:=3862) (ngoal:=233) (m60:=34359738367) (guard:=32) (binit:=34) (lanes:=[(3504,5)]) (by decide +kernel) (bc u527 ball_nil) (by decide +kernel)
lemma u529 : V 30583 29734 [15,240,3840,4369,8738,34952] 7 := vtr 0x38c18628930a10428734b345308 (by decide +kernel) u528
lemma u530 : V 65535 29862 [15,240,3840,4369,8738,34952] 9 := prove_submatASV (Q:=29862) (M:=65535) (A:=[15,240,3840,4369,8738,34952]) (K:=9) (target:=29862) (ngoal:=35673) (m60:=18446744073709551615) (guard:=133152) (binit:=137381) (lanes:=[(49344,4),(61152,7),(30583,8)]) (by decide +kernel) (bc u525 (bc u526 (bc u529 ball_nil))) (by decide +kernel)
lemma u531 : V 7722845 3441932 (inpA 3575) 9 := vtr 0x54f2473cb0c348d24548959058840c24450e48654a542 (by decide +kernel) u530
lemma sol3575 : root 3575 := killP (Ms:=7722845) (Ks:=9) (by decide +kernel) u531
lemma u532 : V 116508 34060 (inpA 3581) 7 := vtr 0x2462842053c34013822892873c8 (by decide +kernel) u96
lemma sol3581 : root 3581 := killP (Ms:=116508) (Ks:=7) (by decide +kernel) u532
lemma u533 : V 396 260 [992,31744,1015808,33825,67650,270600,541200] 3 := vtr 0x820c11c4203 (by decide +kernel) u58
lemma u534 : V 229383 163846 [992,31744,1015808,33825,67650,270600,541200] 4 := vtr 0x840064433c5401 (by decide +kernel) u89
lemma u535 : V 492015 164102 [992,31744,1015808,33825,67650,270600,541200] 7 := vtr 0x8a00c0cb0491c21441c31814463c8487405 (by decide +kernel) u352
lemma u536 : V 984030 655622 [992,31744,1015808,33825,67650,270600,541200] 7 := vtr 0x8a10c0cb0491c20841c31814464c8487405 (by decide +kernel) u352
lemma u537 : V 221 84 [240,3840,273,546,2184] 3 := vtr 0x850c60041821c31c1 (by decide +kernel) u477
lemma u538 : V 1799 1286 [240,3840,273,546,2184] 4 := vtr 0x84006283205241 (by decide +kernel) u89
lemma u539 : V 3598 3078 [240,3840,273,546,2184] 4 := vtr 0x840862832c5241 (by decide +kernel) u89
lemma u540 : V 4095 3446 [240,3840,273,546,2184] 7 := prove_submatASV (Q:=3446) (M:=4095) (A:=[240,3840,273,546,2184]) (K:=7) (target:=3446) (ngoal:=649) (m60:=4294967295) (guard:=133152) (binit:=141475) (lanes:=[(221,4),(1799,5),(3598,5)]) (by decide +kernel) (bc u537 (bc u538 (bc u539 ball_nil))) (by decide +kernel)
lemma u541 : V 777239 695302 [992,31744,1015808,33825,67650,270600,541200] 7 := vtr 0x1043073882852c644b4cc3c940a (by decide +kernel) u540
lemma u542 : V 102 66 [240,3840,61440,4369,17476,34952] 3 := vtr 0x81144183 (by decide +kernel) u58
lemma u543 : V 1799 770 [240,3840,273,1092,2184] 3 := vtr 0x45086004242283201 (by decide +kernel) u477
lemma u544 : V 187 50 [240,3840,273,1092,2184] 3 := vtr 0x450c60040021c3 (by decide +kernel) u477
lemma u545 : V 3598 2562 [240,3840,273,1092,2184] 3 := vtr 0x450862422832c1 (by decide +kernel) u477
lemma u546 : V 4095 2866 [240,3840,273,1092,2184] 6 := prove_submatASV (Q:=2866) (M:=4095) (A:=[240,3840,273,1092,2184]) (K:=6) (target:=2866) (ngoal:=1229) (m60:=68719476735) (guard:=133152) (binit:=141474) (lanes:=[(1799,4),(187,4),(3598,4)]) (by decide +kernel) (bc u543 (bc u544 (bc u545 ball_nil))) (by decide +kernel)
lemma u547 : V 65295 45826 [240,3840,61440,4369,17476,34952] 6 := vtr 0x2462872c820534a38b3cc309 (by decide +kernel) u546
lemma u548 : V 1799 770 [240,3840,61440,4369,17476,34952] 3 := vtr 0x45086004242283201 (by decide +kernel) u477
lemma u549 : V 65535 45890 [240,3840,61440,4369,17476,34952] 8 := prove_submatASV (Q:=45890) (M:=65535) (A:=[240,3840,61440,4369,17476,34952]) (K:=8) (target:=45890) (ngoal:=19645) (m60:=9223372036854775807) (guard:=133152) (binit:=149604) (lanes:=[(102,4),(65295,7),(1799,4)]) (by decide +kernel) (bc u542 (bc u547 (bc u548 ball_nil))) (by decide +kernel)
lemma u550 : V 980925 693508 [992,31744,1015808,33825,67650,270600,541200] 8 := vtr 0x821c630a44e10430838c4d010320744b48f3054494cd (by decide +kernel) u549
lemma u551 : V 1048575 695558 [992,31744,1015808,33825,67650,270600,541200] 10 := prove_submatASV (Q:=695558) (M:=1048575) (A:=[992,31744,1015808,33825,67650,270600,541200]) (K:=10) (target:=695558) (ngoal:=353017) (m60:=633825300114114700748351602687) (guard:=34905131040) (binit:=36012960102) (lanes:=[(396,4),(229383,5),(492015,8),(984030,8),(777239,8),(980925,9)]) (by decide +kernel) (bc u533 (bc u534 (bc u535 (bc u536 (bc u541 (bc u550 ball_nil)))))) (by decide +kernel)
lemma u552 : V 1005326075 690750474 (inpA 3582) 10 := vtr 0xc31451442482ca1862892c754d5cf48b58e4cc6d2754610713651 (by decide +kernel) u551
lemma sol3582 : root 3582 := killP (Ms:=1005326075) (Ks:=10) (by decide +kernel) u552
lemma u553 : V 15267267456 10938745088 (inpA 3807) 7 := vtr 0x8067c48452031c12426896476c8 (by decide +kernel) u96
lemma sol3807 : root 3807 := killP (Ms:=15267267456) (Ks:=7) (by decide +kernel) u553
lemma u554 : V 234939264 201367808 (inpA 3835) 7 := vtr 0x3863443c52031c12426896476c8 (by decide +kernel) u96
lemma sol3835 : root 3835 := killP (Ms:=234939264) (Ks:=7) (by decide +kernel) u554
lemma u555 : V 385877463 83887366 (inpA 3823) 8 := vtr 0x68870764660508460320c68a709 (by decide +kernel) u112
lemma sol3823 : root 3823 := killP (Ms:=385877463) (Ks:=8) (by decide +kernel) u555
lemma u556 : V 920128896 605553920 (inpA 3831) 8 := vtr 0x5085c75864c52042c328250168c74b70a649 (by decide +kernel) u112
lemma sol3831 : root 3831 := killP (Ms:=920128896) (Ks:=8) (by decide +kernel) u556
lemma u557 : V 65431146240 9328133376 (inpA 3837) 8 := vtr 0x2082c52472868048c184388268c7496cb70a (by decide +kernel) u107
lemma sol3837 : root 3837 := killP (Ms:=65431146240) (Ks:=8) (by decide +kernel) u557
lemma u558 : V 385877463 83887366 (inpA 3838) 8 := vtr 0x8800710604520400328268c60b70a649 (by decide +kernel) u112
lemma sol3838 : root 3838 := killP (Ms:=385877463) (Ks:=8) (by decide +kernel) u558
lemma u559 : V 23991420288 2214593792 (inpA 3935) 7 := vtr 0x7c38828016467056841c9288287 (by decide +kernel) u62
lemma sol3935 : root 3935 := killP (Ms:=23991420288) (Ks:=7) (by decide +kernel) u559
lemma u560 : V 369190272 67118336 (inpA 3963) 7 := vtr 0x3434023816467056841c9288287 (by decide +kernel) u62
lemma sol3963 : root 3963 := killP (Ms:=369190272) (Ks:=7) (by decide +kernel) u560
lemma u561 : V 54525955200 2684355584 (inpA 3951) 7 := vtr 0x6467057447c38828c11c92882c7 (by decide +kernel) u56
lemma sol3951 : root 3951 := killP (Ms:=54525955200) (Ks:=7) (by decide +kernel) u561
lemma u562 : V 41449687424 2753036544 (inpA 3959) 8 := vtr 0x4c84c56477c65c42c17438c250c68b80a (by decide +kernel) u107
lemma sol3959 : root 3959 := killP (Ms:=41449687424) (Ks:=8) (by decide +kernel) u562
lemma u563 : V 23628088704 2149057792 (inpA 3965) 7 := vtr 0x1c62842057c38818024c9587508 (by decide +kernel) u96
lemma sol3965 : root 3965 := killP (Ms:=23628088704) (Ks:=7) (by decide +kernel) u563
lemma u564 : V 41439725990 2751463686 (inpA 3966) 8 := vtr 0x480456477c67c42c17438c274c68b80a (by decide +kernel) u107
lemma sol3966 : root 3966 := killP (Ms:=41439725990) (Ks:=8) (by decide +kernel) u564
lemma u565 : V 25081939392 2231371008 (inpA 3967) 8 := vtr 0x7c37818848021c71c528820664b60970c68a (by decide +kernel) u513
lemma sol3967 : root 3967 := killP (Ms:=25081939392) (Ks:=8) (by decide +kernel) u565
lemma u566 : V 20719862976 2164261888 (inpA 3999) 7 := vtr 0x7868857c4603702641189288287 (by decide +kernel) u56
lemma sol3999 : root 3999 := killP (Ms:=20719862976) (Ks:=7) (by decide +kernel) u566
lemma u567 : V 318846144 16786432 (inpA 4027) 7 := vtr 0x306405344603702641189288287 (by decide +kernel) u56
lemma sol4027 : root 4027 := killP (Ms:=318846144) (Ks:=7) (by decide +kernel) u567
lemma u568 : V 7633633735 2231369990 (inpA 4015) 8 := vtr 0x60a18c78b0096421c47c36416866488077c5 (by decide +kernel) u357
lemma sol4015 : root 4015 := killP (Ms:=7633633735) (Ks:=8) (by decide +kernel) u568
lemma u569 : V 20719862976 2164261888 (inpA 4029) 7 := vtr 0x1861c52846036427017897c8887 (by decide +kernel) u56
lemma sol4029 : root 4029 := killP (Ms:=20719862976) (Ks:=7) (by decide +kernel) u569
lemma u570 : V 318768339 16778242 (inpA 4030) 7 := vtr 0x6044603702641189288287 (by decide +kernel) u56
lemma sol4030 : root 4030 := killP (Ms:=318768339) (Ks:=7) (by decide +kernel) u570
lemma sol4059:root 4059:= extension 4059 5 [68719476799,137438957504,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040] (fun w:Nat=>if w=63 then 68719476799 else if w=4032 then 137438957504 else if w=16515072 then 549772328960 else if w=1056964608 then 1100568592384 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (bc cut0 (bc cut1 (bc cut2 (bc cut3 (bc cut4 (bc cut5 (bc cut6 (bc cut7 (bc cut8 (bc cut9 (bc cut10 (bc cut11 (bc cut12 (bc cut13 (bc cut14 (bc cut15 (bc cut16 (bc cut17 (bc cut18 (bc cut19 (bc cut20 (bc cut21 (bc cut22 (bc cut23 (bc cut24 (bc cut25 (bc cut26 (bc cut27 (bc cut28 (bc cut29 (bc cut30 (bc cut31 ball_nil))))))))))))))))))))))))))))))))
lemma all13:SubRefute CELL_FULL 13:=finish (bc sol2011 (bc sol2015 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3035 (bc sol3039 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3547 (bc sol3551 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3803 (bc sol3807 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3931 (bc sol3935 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3995 (bc sol3999 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4059 (bc sol4063 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 ball_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end PEqualNP.Outside.V_meta_125147__k14_aux
namespace PEqualNP.Outside.V_meta_125147__k14_aux
namespace Wit
open PEqualNP.CircuitLowerBounds
def wit:Circuit:=⟨[⟨.or,[4,9]⟩,⟨.or,[4,11]⟩,⟨.or,[1,0]⟩,⟨.or,[7,3]⟩,⟨.or,[1,10]⟩,⟨.and,[15,13]⟩,⟨.or,[17,16]⟩,⟨.and,[1,10]⟩,⟨.and,[14,8]⟩,⟨.not,[18]⟩,⟨.or,[19,20]⟩,⟨.or,[15,12]⟩,⟨.and,[21,23]⟩,⟨.or,[24,22]⟩],25⟩
lemma legal:PEqualNP.MetaComplexity.FanInTwo wit:=by
 simp[PEqualNP.MetaComplexity.FanInTwo,wit]
lemma earlier:PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit:=by decide
lemma oneNot:PEqualNP.NotBracket.notCount wit≤1:=by decide
end Wit
section
open Wit in
lemma upper14:(∃ C:PEqualNP.CircuitLowerBounds.Circuit,
 PEqualNP.MetaComplexity.FanInTwo C ∧
 PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
 PEqualNP.NotBracket.notCount C≤1 ∧
 C.size≤14 ∧
 PEqualNP.Represents.Represents (fun (i j:Fin 6) => Nat.testBit 11496367374 (6 * i.val+j.val)) C):=by
 exact ⟨wit,legal,earlier,oneNot,by decide,by decide +kernel⟩
end
end PEqualNP.Outside.V_meta_125147__k14_aux
theorem PEqualNP.Outside.V_meta_125147__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11496367374 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11496367374 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_125147__k14_aux.upper14, ?_⟩
  intro C hf rb _ hr
  exact PEqualNP.Outside.V_meta_125147__k14_aux.lower PEqualNP.Outside.V_meta_125147__k14_aux.all13 C hf rb hr
