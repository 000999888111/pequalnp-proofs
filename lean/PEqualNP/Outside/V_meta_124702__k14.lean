import PEqualNP.Defs
import PEqualNP.Defs.NotBracket
namespace PEqualNP.Outside.V_meta_124702__k14_aux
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
def TARGET_FULL : ℕ := 2422677232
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
lemma hGOAL_eq : enc (allCells.map (fun p => (2422677232 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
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
def cases935:List Nat:=[2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈cases935,root a):SubRefute CELL_FULL 13 :=
 subRefute_of_all (coverTop (masks:=cases935) (by decide +kernel) ha)
theorem refute_core (main_refute:SubRefute CELL_FULL 13) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (2422677232 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
      (2422677232 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_124702__k14_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_124702__k14_aux
namespace PEqualNP.Outside.V_meta_124702__k14_aux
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
def Y (j:Nat):Nat:=2422677232+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& CELL_FULL=TARGET_FULL) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [hCELL_def,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=2422677232 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=2422677232+68719476736*j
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
end PEqualNP.Outside.V_meta_124702__k14_aux
namespace PEqualNP.Outside.V_meta_124702__k14_aux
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
end PEqualNP.Outside.V_meta_124702__k14_aux
namespace PEqualNP.Outside.V_meta_124702__k14_aux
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
end PEqualNP.Outside.V_meta_124702__k14_aux
namespace PEqualNP.Outside.V_meta_124702__k14_aux
abbrev CellC:= Nat × Nat × Nat
def chkC (d:Nat) (U:List Nat) (b:CellC):Bool:=
 (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
 decide (13≤b.2.2+(U.toFinset.filter (fun w=>isFlatOn b.1 w=true)).card)
abbrev qa0:List Nat:=[31,992,31744,32505856,1082401,4329604,8659208,17318416]
abbrev qa1:List Nat:=[15,240,61440,4369,8738,34952]
abbrev qa2:List Nat:=[240,3840,273,546,2184]
abbrev qa3:List Nat:=[15,240,273,546,2184]
abbrev qa4:List Nat:=[63,4032,258048,1056964608,17043521,34087042,136348168,272696336,545392672]
abbrev qa5:List Nat:=[240,3840,61440,4369,8738,34952]
abbrev qa6:List Nat:=[31,31744,1015808,32505856,1082401,2164802,8659208,17318416]
abbrev qa7:List Nat:=[15,240,3840,4369,17476,34952]
abbrev qa8:List Nat:=[7,448,146,292]
abbrev qa9:List Nat:=[31,992,1015808,33825,67650,270600,541200]
abbrev qa10:List Nat:=[992,31744,1015808,33825,67650,135300,541200]
abbrev qa11:List Nat:=[56,448,73,146]
abbrev qa12:List Nat:=[56,448,73,146,292]
abbrev qa13:List Nat:=[15,3840,61440,4369,8738,34952]
abbrev qa14:List Nat:=[56,448,73,292]
abbrev qa15:List Nat:=[63,4032,258048,16515072,17043521,34087042,136348168,272696336,545392672]
abbrev qa16:List Nat:=[15,240,61440,8738,17476,34952]
abbrev qa17:List Nat:=[15,240,3840,61440,69905,139810,559240]
abbrev qa18:List Nat:=[104859008,8590092352,3506438658,4298145832,671420417,6447433728,67175024,35433525504,17717919874,8751416320]
abbrev qa19:List Nat:=[31,992,31744,1015808,1082401,2164802,8659208,17318416]
abbrev qa20:List Nat:=[31,31744,1015808,32505856,1082401,2164802,4329604,17318416]
abbrev qa21:List Nat:=[240,3840,61440,4369,8738,17476]
abbrev qa22:List Nat:=[15,240,3840,61440,4369,17476,34952]
abbrev qa23:List Nat:=[7,448,3584,585,1170]
abbrev qa24:List Nat:=[56,448,3584,585,2340]
abbrev qa25:List Nat:=[15,240,3840,4369,8738,34952]
abbrev qa26:List Nat:=[15,240,61440,4369,17476,34952]
abbrev qa27:List Nat:=[15,240,3840,273,1092,2184]
abbrev qa28:List Nat:=[31,992,31744,33825,67650,270600,541200]
abbrev qa29:List Nat:=[15,240,3840,61440,69905,139810,279620,559240]
abbrev qa30:List Nat:=[31,992,31744,1015808,1040187392,34636833,69273666,138547332,554189328]
abbrev qa31:List Nat:=[31,992,31744,1015808,1040187392,34636833,138547332,277094664,554189328]
abbrev qa32:List Nat:=[7,448,73,146]
abbrev qa33:List Nat:=[15,240,3840,61440,69905,279620,559240]
abbrev qa34:List Nat:=[240,3840,61440,4369,8738,17476,34952]
abbrev qa35:List Nat:=[992,31744,1015808,32505856,1082401,2164802,4329604,8659208]
abbrev qa36:List Nat:=[63,4032,16515072,1056964608,17043521,34087042,136348168,272696336,545392672]
abbrev qa37:List Nat:=[63,4032,16515072,266305,532610,2130440,4260880,8521760]
abbrev qa38:List Nat:=[15,3840,61440,983040,69905,139810,279620]
abbrev qa39:List Nat:=[31,992,31744,33825,67650,135300,541200]
abbrev qa40:List Nat:=[31,992,31744,1015808,33825,67650,270600,541200]
abbrev qa41:List Nat:=[7,56,73,292]
abbrev qa42:List Nat:=[7,56,73,146]
abbrev qa43:List Nat:=[7,448,3584,585,2340]
abbrev qa44:List Nat:=[15,240,3840,983040,69905,139810,279620,559240]
abbrev qa45:List Nat:=[15,240,61440,4369,8738,17476,34952]
abbrev qa46:List Nat:=[15,3840,61440,8738,17476,34952]
abbrev qa47:List Nat:=[31,992,1015808,32505856,1082401,2164802,4329604,8659208]
abbrev qa48:List Nat:=[7,56,448,585,1170,2340]
abbrev qa49:List Nat:=[31,992,31744,67650,135300,270600,541200]
abbrev qa50:List Nat:=[56,448,3584,585,1170]
abbrev qa51:List Nat:=[7,448,3584,1170,2340]
abbrev qa52:List Nat:=[56,448,146,292]
abbrev qa53:List Nat:=[56,448,3584,1170,2340]
abbrev qa54:List Nat:=[15,3840,61440,4369,8738,17476]
abbrev qa55:List Nat:=[56,448,3584,585,1170,2340]
abbrev qa56:List Nat:=[15,240,3840,4369,8738,17476,34952]
abbrev qa57:List Nat:=[15,240,61440,983040,69905,279620,559240]
abbrev qa58:List Nat:=[15,3840,61440,4369,17476,34952]
abbrev qa59:List Nat:=[31,992,2114,4228,8456,16912]
abbrev qa60:List Nat:=[15,240,3840,983040,69905,139810,279620]
abbrev qa61:List Nat:=[992,31744,1015808,33825,67650,270600,541200]
abbrev qa62:List Nat:=[31,992,31744,32505856,1082401,2164802,8659208,17318416]
abbrev qa63:List Nat:=[15,240,3840,983040,69905,279620,559240]
abbrev qa64:List Nat:=[7,56,448,585,1170]
abbrev qa65:List Nat:=[15,240,61440,983040,69905,139810,559240]
abbrev qa66:List Nat:=[31,31744,1057,4228,8456,16912]
abbrev qa67:List Nat:=[7,56,448,585,2340]
abbrev qa68:List Nat:=[15,240,3840,983040,69905,139810,559240]
abbrev qa69:List Nat:=[7,448,73,146,292]
abbrev qa70:List Nat:=[12,48,21,42]
abbrev qa71:List Nat:=[240,3840,273,546,1092]
abbrev qa72:List Nat:=[31,992,1015808,67650,135300,270600,541200]
abbrev qa73:List Nat:=[31,992,1015808,33825,135300,270600,541200]
abbrev qa74:List Nat:=[15,240,273,1092,2184]
abbrev qa75:List Nat:=[7,56,448,1170,2340]
abbrev qa76:List Nat:=[240,3840,273,546,1092,2184]
abbrev qa77:List Nat:=[7,56,3584,585,1170,2340]
abbrev qa78:List Nat:=[15,240,273,546,1092,2184]
abbrev qa79:List Nat:=[15,3840,273,1092,2184]
abbrev qa80:List Nat:=[31,992,1057,2114,4228,16912]
abbrev qn0:Nat:=1048575
abbrev qn1:Nat:=68719476735
abbrev qn2:Nat:=1073741823
abbrev qn3:Nat:=32230321346
abbrev qn4:Nat:=34905131040
abbrev qn5:Nat:=33554431
abbrev qn6:Nat:=34359738367
abbrev qn7:Nat:=2233928386592
abbrev qn8:Nat:=139620524162
abbrev qn9:Nat:=45108338688
abbrev qn10:Nat:=67645734912
abbrev qn11:Nat:=2181570690
abbrev qn12:Nat:=8589951040
abbrev qn13:Nat:=8598324224
abbrev qn14:Nat:=1056964608
abbrev qn15:Nat:=69810262081
abbrev qn16:Nat:=279241048324
abbrev qn17:Nat:=558482096648
abbrev qn18:Nat:=1116964193296
abbrev qn19:Nat:=2817498714153
abbrev qn20:Nat:=1090785345
abbrev qn21:Nat:=4363141380
abbrev qn22:Nat:=8726282760
abbrev qn23:Nat:=17452565520
abbrev qn24:Nat:=9223372036854775807
abbrev qn25:Nat:=79228162514264337593543950335
abbrev qn26:Nat:=2266668990464
abbrev qn27:Nat:=633825300114114700748351602687
abbrev qn28:Nat:=8589953088
abbrev qn29:Nat:=1152921504606846975
abbrev qn30:Nat:=2817509462016
abbrev qn31:Nat:=618475425824
abbrev qn32:Nat:=2652142307712
abbrev qn33:Nat:=142971416741920
abbrev qn34:Nat:=68719476799
abbrev qn35:Nat:=137438957504
abbrev qn36:Nat:=274878164992
abbrev qn37:Nat:=549772328960
abbrev qn38:Nat:=1100568592384
abbrev qn39:Nat:=3849244901376
abbrev qn40:Nat:=2817509462057
abbrev qn41:Nat:=36028797018963967
abbrev qn42:Nat:=2269890478112
abbrev qn43:Nat:=1427247692705959881058285969449495136382746623
abbrev qn44:Nat:=2442771824675
abbrev qn45:Nat:=1606938044258990275541962092341162602522202993782792835301375
abbrev qn46:Nat:=2415919104650
abbrev qn47:Nat:=1030800939105
abbrev qn48:Nat:=66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216767
abbrev qn49:Nat:=19342813113834066795298815
abbrev qn50:Nat:=3369993333393829974333376885877453834204643052817571560137951281151
abbrev qn51:Nat:=22300745198530623141535718272648361505980415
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
abbrev us2047:List Nat:=[63,4032,258048,16515072, qn14, qn10, qn15, qn8, qn16, qn17, qn18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z0 : V 15 9 [12,5] 3 := prove_submatASV (Q:=9) (M:=15) (A:=[12,5]) (K:=3) (target:=9) (ngoal:=6) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z1 : V 45 33 qa11 3 := trC 0x82144143 z0 (by decide +kernel)
lemma z2 : V 325 257 qa11 3 := trC 0x82204183 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z3 : V 511 305 qa11 6 := prove_submatASV (Q:=305) (M:=511) (A:=qa11) (K:=6) (target:=305) (ngoal:=206) (m60:=qn0) (guard:=2080) (binit:=2210) (lanes:=[(45,4),(325,4)]) (by decide +kernel) (bc z1 (bc z2 ball_nil)) (by decide +kernel)
lemma z4 : V 3023657159424 274878040576 us2047 6 := trC 0xa434492c69813874449c23c8245 z3 (by decide +kernel)
lemma z5 : V 3023668690944 824635949056 us2047 6 := trC 0xa439899c64413873c45c2508545 z3 (by decide +kernel)
lemma z6 : V 2931315351552 689342382080 us2047 6 := trC 0xa439c99464413c73448c28487c5 z3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z7 : V 15 6 [12,5] 3 := prove_submatASV (Q:=6) (M:=15) (A:=[12,5]) (K:=3) (target:=6) (ngoal:=9) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z8 : V 325 68 qa11 3 := trC 0x82204183 z7 (by decide +kernel)
lemma z9 : V 390 132 qa11 3 := trC 0x820812041c3 z7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z10 : V 511 244 qa11 6 := prove_submatASV (Q:=244) (M:=511) (A:=qa11) (K:=6) (target:=244) (ngoal:=267) (m60:=qn0) (guard:=2080) (binit:=2210) (lanes:=[(325,4),(390,4)]) (by decide +kernel) (bc z8 (bc z9 ball_nil)) (by decide +kernel)
lemma z11 : V 3848305606656 2199029743616 us2047 6 := trC 0xa435c94469c15473c4a02588405 z10 (by decide +kernel)
lemma z12 : V qn39 2749053796352 us2047 6 := trC 0xa43a099c67417076c45c2588545 z10 (by decide +kernel)
lemma z13 : V qn30 2199025750016 us2047 6 := trC 0xa435c94469c15473c4902488305 z10 (by decide +kernel)
lemma z14 : V 2405181829155 137439088672 us2047 6 := trC 0xa43149446941047344902948305 z3 (by decide +kernel)
lemma z15 : V 2442762649635 208305913888 us2047 6 := trC 0xa439099469419470448c27887c5 z3 (by decide +kernel)
lemma z16 : V qn19 549755949088 us2047 6 := trC 0xa431494469c10c73c49029c8305 z3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z17 : V 63 27 [12,48,21] 4 := prove_submatASV (Q:=27) (M:=63) (A:=[12,48,21]) (K:=4) (target:=27) (ngoal:=36) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z18 : V 438 166 qa11 4 := trC 0x822062040811c51c3 z17 (by decide +kernel)
lemma z19 : V 63 46 qa11 4 := trC 0x82006084085 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z20 : V 511 238 qa11 6 := prove_submatASV (Q:=238) (M:=511) (A:=qa11) (K:=6) (target:=238) (ngoal:=273) (m60:=262143) (guard:=133152) (binit:=137314) (lanes:=[(325,4),(438,5),(63,5)]) (by decide +kernel) (bc z8 (bc z18 (bc z19 ball_nil))) (by decide +kernel)
lemma z21 : V qn30 2748781563904 us2047 6 := trC 0xa439019c24463043c55c9487548 z20 (by decide +kernel)
lemma z22 : V 432 160 qa32 3 := trC 0x1421012041c3 z7 (by decide +kernel)
lemma z23 : V 365 108 qa32 4 := trC 0x142206084081185 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z24 : V 511 236 qa32 6 := prove_submatASV (Q:=236) (M:=511) (A:=qa32) (K:=6) (target:=236) (ngoal:=275) (m60:=qn0) (guard:=2080) (binit:=2146) (lanes:=[(432,4),(365,5)]) (by decide +kernel) (bc z22 (bc z23 ball_nil)) (by decide +kernel)
lemma z25 : V 2817509294121 2267745091616 us2047 6 := trC 0xa465c9a439c55480c2904487 z24 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z26 : V 63 6 [3,48,21] 4 := prove_submatASV (Q:=6) (M:=63) (A:=[3,48,21]) (K:=4) (target:=6) (ngoal:=57) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z27 : V 365 12 qa32 4 := trC 0x144206082203185 z26 (by decide +kernel)
lemma z28 : V 63 12 qa32 4 := trC 0x144106102 z26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z29 : V 511 140 qa32 6 := prove_submatASV (Q:=140) (M:=511) (A:=qa32) (K:=6) (target:=140) (ngoal:=371) (m60:=262143) (guard:=2080) (binit:=2145) (lanes:=[(365,5),(63,5)]) (by decide +kernel) (bc z27 (bc z28 ball_nil)) (by decide +kernel)
lemma z30 : V 2442762649635 70866960416 us2047 6 := trC 0xa46945904a438c97c8787 z29 (by decide +kernel)
lemma z31 : V 2885 2628 qa64 4 := trC 0x2c2206084241185243 z17 (by decide +kernel)
lemma z32 : V 3462 3204 qa64 4 := trC 0x2c22060842811c52c3 z17 (by decide +kernel)
lemma z33 : V 3504 3232 qa64 4 := trC 0x2c22062042811c51c3 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z34 : V 4095 3820 qa64 7 := prove_submatASV (Q:=3820) (M:=4095) (A:=qa64) (K:=7) (target:=3820) (ngoal:=275) (m60:=4294967295) (guard:=133152) (binit:=141474) (lanes:=[(2885,5),(3462,5),(3504,5)]) (by decide +kernel) (bc z31 (bc z32 (bc z33 ball_nil))) (by decide +kernel)
lemma z35 : V qn40 2817501040672 us2047 7 := trC 0xa4c5c91434469cb5480c23c590a487304 z34 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z36 : V 4095 1860 qa23 7 := prove_submatASV (Q:=1860) (M:=4095) (A:=qa23) (K:=7) (target:=1860) (ngoal:=2235) (m60:=qn6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z37 : V qn40 2494496 us2047 7 := trC 0xa465cca434499c554b0c23c890448a307 z36 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2047 : root 2047 := extension 2047 6 us2047 (fun w:Nat=>if w=qn20 then qn15 else if w=qn11 then qn8 else if w=qn21 then qn16 else if w=qn22 then qn17 else if w=qn23 then qn18 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(3023657159424,274878040576,6),(3023668690944,824635949056,6),(2931315351552,689342382080,6),(3848305606656,2199029743616,6),(qn39,2749053796352,6),(qn30,2199025750016,6),(2405181829155,137439088672,6),(2442762649635,208305913888,6),(qn19,549755949088,6),(qn30,2748781563904,6),(2817509294121,2267745091616,6),(2442762649635,70866960416,6),(qn40,2817501040672,7),(qn40,2494496,7)]) (by decide +kernel) (bc z4 (bc z5 (bc z6 (bc z11 (bc z12 (bc z13 (bc z14 (bc z15 (bc z16 (bc z21 (bc z25 (bc z30 (bc z35 (bc z37 ball_nil)))))))))))))))
abbrev us3071:List Nat:=[63,4032,258048,16515072, qn14, qn10, qn15, qn8, qn16, qn17, qn7]
lemma z38 : V 1326389919744 71135395840 us3071 6 := trC 0xa069459047036426018897c8787 z29 (by decide +kernel)
lemma z39 : V 3436812902400 137707585536 us3071 6 := trC 0xa03709406941647344a42748445 z3 (by decide +kernel)
lemma z40 : V 1535450809728 1376537019520 us3071 6 := trC 0xa069499838857c88022847c7941 z24 (by decide +kernel)
lemma z41 : V 3368089288704 2199296147456 us3071 6 := trC 0xa03709586a417475c4902608485 z3 (by decide +kernel)
lemma z42 : V 3489674035200 2338613886976 us3071 6 := trC 0xa03a499465815c74c48828c87c5 z3 (by decide +kernel)
lemma z43 : V 219 83 qa14 4 := trC 0x1c6104185183 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z44 : V 511 115 qa14 6 := prove_submatASV (Q:=115) (M:=511) (A:=qa14) (K:=6) (target:=115) (ngoal:=396) (m60:=qn0) (guard:=32) (binit:=33) (lanes:=[(219,5)]) (by decide +kernel) (bc z43 ball_nil) (by decide +kernel)
lemma z45 : V 3489661132800 1239098261504 us3071 6 := trC 0xa02a439418888c97c7405446344 z44 (by decide +kernel)
lemma z46 : V 1814630498304 1239104356352 us3071 6 := trC 0xa029c39418888497c75855464c4 z44 (by decide +kernel)
lemma z47 : V 1815059890176 552171732992 us3071 6 := trC 0xa069459c47036426c18897c8847 z29 (by decide +kernel)
lemma z48 : V 1326076133376 1239102521344 us3071 6 := trC 0xa029039418887897c75854864c4 z44 (by decide +kernel)
lemma z49 : V 1285 260 qa2 3 := trC 0x82284203 z7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z50 : V 63 50 [56,9,36] 3 := prove_submatASV (Q:=50) (M:=63) (A:=[56,9,36]) (K:=3) (target:=50) (ngoal:=13) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z51 : V 238 196 qa2 3 := trC 0x820810c31851441c6 z50 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z52 : V 4095 468 qa2 7 := prove_submatASV (Q:=468) (M:=4095) (A:=qa2) (K:=7) (target:=468) (ngoal:=3627) (m60:=qn6) (guard:=2080) (binit:=2275) (lanes:=[(1285,4),(238,4)]) (by decide +kernel) (bc z49 (bc z51 ball_nil)) (by decide +kernel)
lemma z53 : V 3768833805696 1101659114624 us3071 7 := trC 0xa03982a4494188b80a8cc7c98877c68c88c5 z52 (by decide +kernel)
lemma z54 : V 2093796558720 1101659113088 us3071 7 := trC 0xa039829c494188b80a84c7c98877c6808805 z52 (by decide +kernel)
lemma z55 : V 1924622450688 275152633856 us3071 6 := trC 0xa037095869816875049c26c8545 z3 (by decide +kernel)
lemma z56 : V 1563 531 qa24 4 := trC 0x286104245243 z17 (by decide +kernel)
lemma z57 : V 1731 643 qa24 4 := trC 0x2861c4245183 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z58 : V 4095 695 qa24 7 := prove_submatASV (Q:=695) (M:=4095) (A:=qa24) (K:=7) (target:=695) (ngoal:=3400) (m60:=qn6) (guard:=2080) (binit:=2210) (lanes:=[(1563,5),(1731,5)]) (by decide +kernel) (bc z56 (bc z57 ball_nil)) (by decide +kernel)
lemma z59 : V 3489674240000 3438125711360 us3071 7 := trC 0xa0288b588405a438cc5c94469417ca4c7344 z58 (by decide +kernel)
lemma z60 : V 20485 4100 qa5 3 := trC 0x82384303 z7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z61 : V 511 159 qa14 4 := prove_submatASV (Q:=159) (M:=511) (A:=qa14) (K:=4) (target:=159) (ngoal:=352) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z62 : V 3822 1134 qa5 4 := trC 0x820c30c12882c9247245286284 z61 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z63 : V 65535 5230 qa5 8 := prove_submatASV (Q:=5230) (M:=65535) (A:=qa5) (K:=8) (target:=5230) (ngoal:=60305) (m60:=qn24) (guard:=2080) (binit:=2276) (lanes:=[(20485,4),(3822,5)]) (by decide +kernel) (bc z60 (bc z62 ball_nil)) (by decide +kernel)
lemma z64 : V 4048994959360 3850712907776 us3071 8 := trC 0xa03941a449c270b64974c6ca88f7cd8d084e5874c55c8546 z63 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z65 : V 511 30 qa41 4 := prove_submatASV (Q:=30) (M:=511) (A:=qa41) (K:=4) (target:=30) (ngoal:=481) (m60:=qn0) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z66 : V 3822 108 qa1 4 := trC 0x2880821852470811442c9143286 z65 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z67 : V 4095 564 [7,56,3584,585,1170] 6 := prove_submatASV (Q:=564) (M:=4095) (A:=[7,56,3584,585,1170]) (K:=6) (target:=564) (ngoal:=3531) (m60:=4294967295) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z68 : V 30583 4196 qa1 6 := trC 0x28938c18624834b18534730a344 z67 (by decide +kernel)
lemma z69 : V 56797 4172 qa1 6 := trC 0x28938c1831863883cb3820c53c730a0c1 z67 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z70 : V 511 52 qa42 4 := prove_submatASV (Q:=52) (M:=511) (A:=qa42) (K:=4) (target:=52) (ngoal:=459) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z71 : V 1911 100 qa3 4 := trC 0x289186287104248285 z70 (by decide +kernel)
lemma z72 : V 3549 76 qa3 4 := trC 0x2891831862871011042c82c2 z70 (by decide +kernel)
lemma z73 : V 3822 108 qa3 4 := trC 0x2880821852470811442c9143286 z65 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z74 : V 4095 108 qa3 6 := prove_submatASV (Q:=108) (M:=4095) (A:=qa3) (K:=6) (target:=108) (ngoal:=3987) (m60:=4294967295) (guard:=133152) (binit:=137313) (lanes:=[(1911,5),(3549,5),(3822,5)]) (by decide +kernel) (bc z71 (bc z72 (bc z73 ball_nil))) (by decide +kernel)
lemma z75 : V 4095 108 qa1 6 := trC 0x0 z74 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z76 : V 65535 4204 qa1 8 := prove_submatASV (Q:=4204) (M:=65535) (A:=qa1) (K:=8) (target:=4204) (ngoal:=61331) (m60:=qn41) (guard:=8521760) (binit:=8788067) (lanes:=[(3822,5),(30583,7),(56797,7),(4095,7)]) (by decide +kernel) (bc z66 (bc z68 (bc z69 (bc z75 ball_nil)))) (by decide +kernel)
lemma z77 : V 4048022118400 2153971712 us3071 8 := trC 0xa0b88f4035879ca84e3c2546a4c8d04445c89497cd8414c5 z76 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3071 : root 3071 := extension 3071 6 us3071 (fun w:Nat=>if w=qn20 then qn15 else if w=qn11 then qn8 else if w=qn21 then qn16 else if w=qn22 then qn17 else if w=qn4 then qn7 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(1326389919744,71135395840,6),(3436812902400,137707585536,6),(1535450809728,1376537019520,6),(3368089288704,2199296147456,6),(3489674035200,2338613886976,6),(3489661132800,1239098261504,6),(1814630498304,1239104356352,6),(1815059890176,552171732992,6),(1326076133376,1239102521344,6),(3768833805696,1101659114624,7),(2093796558720,1101659113088,7),(1924622450688,275152633856,6),(3489674240000,3438125711360,7),(4048994959360,3850712907776,8),(4048022118400,2153971712,8)]) (by decide +kernel) (bc z38 (bc z39 (bc z40 (bc z41 (bc z42 (bc z45 (bc z46 (bc z47 (bc z48 (bc z53 (bc z54 (bc z55 (bc z59 (bc z64 (bc z77 ball_nil))))))))))))))))
abbrev us3583:List Nat:=[63,4032,258048,16515072, qn14, qn10, qn15, qn8, qn16, qn18, qn7]
lemma z78 : V 2886229204992 137441181696 us3583 6 := trC 0x9c6a459445435c24c13c9448347 z29 (by decide +kernel)
lemma z79 : V qn30 549758308352 us3583 6 := trC 0x9c33c9546a414475c4902308485 z10 (by decide +kernel)
lemma z80 : V 2931326189568 2201172836352 us3583 6 := trC 0x9c6945a445434c25c18497c88c7 z29 (by decide +kernel)
lemma z81 : V 2931326189568 2338611789824 us3583 6 := trC 0x9c3a499465415c74c48428c87c5 z3 (by decide +kernel)
lemma z82 : V qn30 2748781563904 us3583 6 := trC 0x9c3901a425464845c53c9307448 z20 (by decide +kernel)
lemma z83 : V qn19 qn31 us3583 6 := trC 0x9c3a499060c19073c2448305 z10 (by decide +kernel)
lemma z84 : V 3848305606656 2748785557504 us3583 6 := trC 0x9c3a01a425465845c53c9407448 z20 (by decide +kernel)
lemma z85 : V 977108729856 277027487744 us3583 6 := trC 0x9c69459845434c25018497c8807 z29 (by decide +kernel)
lemma z86 : V 219 88 qa43 3 := trC 0x1021011c30c5186 z50 (by decide +kernel)
lemma z87 : V 3126 1076 qa43 4 := trC 0x1021062841010852c3 z17 (by decide +kernel)
lemma z88 : V 3504 1328 qa43 4 := trC 0x1021c62841c12052c3 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z89 : V 4095 1916 qa43 7 := prove_submatASV (Q:=1916) (M:=4095) (A:=qa43) (K:=7) (target:=1916) (ngoal:=2179) (m60:=4294967295) (guard:=133152) (binit:=141475) (lanes:=[(219,4),(3126,5),(3504,5)]) (by decide +kernel) (bc z86 (bc z87 (bc z88 ball_nil))) (by decide +kernel)
lemma z90 : V qn40 2817501040672 us3583 7 := trC 0x9c50c23c854b90430748aa46a434495cc z89 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z91 : V 4095 644 qa43 6 := prove_submatASV (Q:=644) (M:=4095) (A:=qa43) (K:=6) (target:=644) (ngoal:=3451) (m60:=134217727) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z92 : V 908557 81928 qa65 6 := trC 0x28508248b38820440a3072c62034cc3c9 z91 (by decide +kernel)
lemma z93 : V 511 261 qa23 4 := trC 0x1491431071c1044048102 z70 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z94 : V 4095 773 qa23 6 := prove_submatASV (Q:=773) (M:=4095) (A:=qa23) (K:=6) (target:=773) (ngoal:=3322) (m60:=4294967295) (guard:=32) (binit:=33) (lanes:=[(511,5)]) (by decide +kernel) (bc z93 ball_nil) (by decide +kernel)
lemma z95 : V 489328 82000 qa65 6 := trC 0x28648c38918324544b34844238440a307401 z94 (by decide +kernel)
lemma z96 : V 61166 16584 qa65 6 := trC 0x28608c38918324504b34818418a3c7341 z94 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z97 : V qn0 82136 qa65 9 := prove_submatASV (Q:=82136) (M:=qn0) (A:=qa65) (K:=9) (target:=82136) (ngoal:=966439) (m60:=qn49) (guard:=133152) (binit:=141474) (lanes:=[(908557,7),(489328,7),(61166,7)]) (by decide +kernel) (bc z92 (bc z95 (bc z96 ball_nil))) (by decide +kernel)
lemma z98 : V 3210500115374 2149583520 us3583 9 := trC 0x9cb0c385354f24798a0c281250e2069490c17d14cd1c5a4c9448d45d0a48 z97 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3583 : root 3583 := extension 3583 6 us3583 (fun w:Nat=>if w=qn20 then qn15 else if w=qn11 then qn8 else if w=qn21 then qn16 else if w=qn23 then qn18 else if w=qn4 then qn7 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2886229204992,137441181696,6),(qn30,549758308352,6),(2931326189568,2201172836352,6),(2931326189568,2338611789824,6),(qn30,2748781563904,6),(qn19, qn31,6),(3848305606656,2748785557504,6),(977108729856,277027487744,6),(qn40,2817501040672,7),(3210500115374,2149583520,9)]) (by decide +kernel) (bc z78 (bc z79 (bc z80 (bc z81 (bc z82 (bc z83 (bc z84 (bc z85 (bc z90 (bc z98 ball_nil)))))))))))
abbrev us3839:List Nat:=[63,4032,258048,16515072, qn14, qn10, qn15, qn8, qn17, qn18, qn7]
lemma z99 : V 1924622450688 824908447744 us3839 6 := trC 0x983a099c66817076c4502588545 z10 (by decide +kernel)
lemma z100 : V 3023668513536 2473903262208 us3839 6 := trC 0x9839c9a465015475c49c22482c5 z10 (by decide +kernel)
lemma z101 : V 2542620790821 343597518880 us3839 6 := trC 0x983a49906981907984382448305 z10 (by decide +kernel)
lemma z102 : V 1580939870208 206431322112 us3839 7 := trC 0x986a0c94390968570b64260850458a4c1487 z36 (by decide +kernel)
lemma z103 : V 1030796144640 687197130752 us3839 7 := trC 0x98690c9439c938530b3423c850448a4c1547 z36 (by decide +kernel)
lemma z104 : V 3210500300800 2750928781312 us3839 8 := trC 0x98b94f9c3a4794a3c244650c4d05445c88097cd8418c5 z76 (by decide +kernel)
lemma z105 : V 481038172608 412317122752 us3839 6 := trC 0x9839099465014874c4902488485 z10 (by decide +kernel)
lemma z106 : V 3092376637485 qn31 us3839 7 := trC 0x986a4c9c39099c598b0c200838444a3c1307 z36 (by decide +kernel)
lemma z107 : V qn32 2476048648320 us3839 6 := trC 0x983949a468017c78c49422c5 z10 (by decide +kernel)
lemma z108 : V 2680069976064 2336462606336 us3839 7 := trC 0x98690c943a4950548b4c25c838430a341447 z36 (by decide +kernel)
lemma z109 : V 2721945747495 qn42 us3839 8 := trC 0x98b94f903a4790a04e00250c4d04845c88097cd7818c5 z76 (by decide +kernel)
lemma z110 : V 15 6 [12,48,21] 3 := trC 0x0 z7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z111 : V 63 22 [12,48,21] 4 := prove_submatASV (Q:=22) (M:=63) (A:=[12,48,21]) (K:=4) (target:=22) (ngoal:=41) (m60:=511) (guard:=32) (binit:=32) (lanes:=[(15,4)]) (by decide +kernel) (bc z110 ball_nil) (by decide +kernel)
lemma z112 : V 219 74 qa14 4 := trC 0x1041c6103185 z111 (by decide +kernel)
lemma z113 : V 15 9 [12,48,42] 3 := trC 0x2084 z7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z114 : V 63 9 [12,48,42] 4 := prove_submatASV (Q:=9) (M:=63) (A:=[12,48,42]) (K:=4) (target:=9) (ngoal:=54) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(15,4)]) (by decide +kernel) (bc z113 ball_nil) (by decide +kernel)
lemma z115 : V 438 34 qa14 4 := trC 0x411c51c31c2206204 z114 (by decide +kernel)
lemma z116 : V 63 42 qa14 4 := trC 0x4086101103 z111 (by decide +kernel)
lemma z117 : V 455 66 qa14 4 := trC 0x410850431c2206184 z114 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z118 : V 511 106 qa14 6 := prove_submatASV (Q:=106) (M:=511) (A:=qa14) (K:=6) (target:=106) (ngoal:=405) (m60:=qn0) (guard:=8521760) (binit:=8788065) (lanes:=[(219,5),(438,5),(63,5),(455,5)]) (by decide +kernel) (bc z112 (bc z115 (bc z116 (bc z117 ball_nil)))) (by decide +kernel)
lemma z119 : V qn32 277025392768 us3839 6 := trC 0x982a439418088c97c78c52c6804 z118 (by decide +kernel)
lemma z120 : V 2680059752487 206158565408 us3839 7 := trC 0x986a4c94390994598b00838444a341307 z36 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z121 : V 15 6 [12,5,10] 3 := prove_submatASV (Q:=6) (M:=15) (A:=[12,5,10]) (K:=3) (target:=6) (ngoal:=9) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z122 : V 27 10 qa12 3 := trC 0xc3104 z121 (by decide +kernel)
lemma z123 : V 195 66 qa12 3 := trC 0x1831c4 z121 (by decide +kernel)
lemma z124 : V 54 34 qa12 3 := trC 0x81143104 z121 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z125 : V 511 106 qa12 6 := prove_submatASV (Q:=106) (M:=511) (A:=qa12) (K:=6) (target:=106) (ngoal:=405) (m60:=qn0) (guard:=133152) (binit:=141474) (lanes:=[(27,4),(195,4),(54,4)]) (by decide +kernel) (bc z122 (bc z123 (bc z124 ball_nil))) (by decide +kernel)
lemma z126 : V 47883 6402 qa5 6 := trC 0xc33c93073482c63c4245 z125 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z127 : V 4095 434 qa2 6 := prove_submatASV (Q:=434) (M:=4095) (A:=qa2) (K:=6) (target:=434) (ngoal:=3661) (m60:=qn6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z128 : V 61695 4274 qa5 6 := trC 0x38b3cc30934a z127 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z129 : V 65535 6578 qa5 8 := prove_submatASV (Q:=6578) (M:=65535) (A:=qa5) (K:=8) (target:=6578) (ngoal:=58957) (m60:=qn24) (guard:=2080) (binit:=2145) (lanes:=[(47883,7),(61695,7)]) (by decide +kernel) (bc z126 (bc z128 ball_nil)) (by decide +kernel)
lemma z130 : V 2680069978560 137439353024 us3839 8 := trC 0x983a4490194250f5d048d4ce50b44c4894ca487448485446 z129 (by decide +kernel)
lemma z131 : V 3092376640365 549755951712 us3839 8 := trC 0x983904a419c298fa5014d90e98b14c449a4a447448145a46 z129 (by decide +kernel)
lemma z132 : V 3643035570176 2199296348160 us3839 8 := trC 0x983904a01a4268f61070d74e50b48c5895ca687708405446 z129 (by decide +kernel)
lemma z133 : V 3643021676597 68988112944 us3839 8 := trC 0x983a44a0190268f75070d60e98b14c109a0a687448405706 z129 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z134 : V 4095 2203 qa2 5 := prove_submatASV (Q:=2203) (M:=4095) (A:=qa2) (K:=5) (target:=2203) (ngoal:=1892) (m60:=qn1) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z135 : V 4095 2203 qa5 5 := trC 0x0 z134 (by decide +kernel)
lemma z136 : V 56589 2057 qa5 4 := trC 0x890030c63873013c42883022c5 z70 (by decide +kernel)
lemma z137 : V 57582 8330 qa5 4 := trC 0x880c51410843893433c6 z65 (by decide +kernel)
lemma z138 : V 30583 8211 qa5 6 := trC 0x8b08938a18c003302104307385346348 z74 (by decide +kernel)
lemma z139 : V 1911 515 qa2 4 := trC 0x89003046101044288102245 z70 (by decide +kernel)
lemma z140 : V 3549 137 qa2 4 := trC 0x890030c62872c4288102285 z70 (by decide +kernel)
lemma z141 : V 3822 650 qa2 4 := trC 0x880c51410842892432c6 z65 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z142 : V 4095 651 qa2 6 := prove_submatASV (Q:=651) (M:=4095) (A:=qa2) (K:=6) (target:=651) (ngoal:=3444) (m60:=qn6) (guard:=133152) (binit:=137313) (lanes:=[(1911,5),(3549,5),(3822,5)]) (by decide +kernel) (bc z139 (bc z140 (bc z141 ball_nil))) (by decide +kernel)
lemma z143 : V 65295 10251 qa5 6 := trC 0x2872052462c838b30934a3cc z142 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z144 : V 65535 10395 qa5 8 := prove_submatASV (Q:=10395) (M:=65535) (A:=qa5) (K:=8) (target:=10395) (ngoal:=55140) (m60:=qn24) (guard:=545392672) (binit:=562444514) (lanes:=[(4095,6),(56589,5),(57582,5),(30583,7),(65295,7)]) (by decide +kernel) (bc z135 (bc z136 (bc z137 (bc z138 (bc z143 ball_nil))))) (by decide +kernel)
lemma z145 : V 1605629997056 1308086046720 us3839 8 := trC 0x983901942a0468b60964a70c80f78d7ce8908077857c6408 z144 (by decide +kernel)
lemma z146 : V 65295 8456 qa1 6 := trC 0x2852422cb20808424108a0873863433cc309 z91 (by decide +kernel)
lemma z147 : V 65520 8624 qa1 6 := trC 0x2832c424120238b3cc34930a145 z127 (by decide +kernel)
lemma z148 : V 4095 440 qa1 6 := trC 0x2832442c120220c249148145 z127 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z149 : V 65535 8632 qa1 8 := prove_submatASV (Q:=8632) (M:=65535) (A:=qa1) (K:=8) (target:=8632) (ngoal:=56903) (m60:=qn29) (guard:=133152) (binit:=137313) (lanes:=[(65295,7),(65520,7),(4095,7)]) (by decide +kernel) (bc z146 (bc z147 (bc z148 ball_nil))) (by decide +kernel)
lemma z150 : V 2721935526375 70866962656 us3839 8 := trC 0x98b94aa4c90914480f7ce8d078d9071c6a48905 z149 (by decide +kernel)
lemma z151 : V 2605 13 qa50 3 := trC 0x822c11432c5244246 z50 (by decide +kernel)
lemma z152 : V 2885 69 qa50 3 := trC 0x822c12032c5244186 z50 (by decide +kernel)
lemma z153 : V 438 22 qa50 3 := trC 0x822011431451c4 z50 (by decide +kernel)
lemma z154 : V 3462 1030 qa50 3 := trC 0x822012c32c51c4286 z50 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z155 : V 4095 1119 qa50 7 := prove_submatASV (Q:=1119) (M:=4095) (A:=qa50) (K:=7) (target:=1119) (ngoal:=2976) (m60:=qn6) (guard:=8521760) (binit:=9320675) (lanes:=[(2605,4),(2885,4),(438,4),(3462,4)]) (by decide +kernel) (bc z151 (bc z152 (bc z153 (bc z154 ball_nil)))) (by decide +kernel)
lemma z156 : V 488552559040 483183825088 us3839 7 := trC 0x98380c38938690178a3073049427cb348345 z155 (by decide +kernel)
lemma z157 : V 24311 1540 qa66 6 := trC 0x1851421cb24814408a2c630c389 z91 (by decide +kernel)
lemma z158 : V 28539 1800 qa66 6 := trC 0x18914c24318604800b1020c500a381344 z67 (by decide +kernel)
lemma z159 : V 31710 780 qa66 6 := trC 0x1861cc2492431c530b388342344387341 z94 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z160 : V 32767 1804 qa66 8 := prove_submatASV (Q:=1804) (M:=32767) (A:=qa66) (K:=8) (target:=1804) (ngoal:=30963) (m60:=1125899906842623) (guard:=133152) (binit:=137313) (lanes:=[(24311,7),(28539,7),(31710,7)]) (by decide +kernel) (bc z157 (bc z158 (bc z159 ball_nil))) (by decide +kernel)
lemma z161 : V 4327195803648 3300688658432 us3839 8 := trC 0x9879c8946a4aa0980c84d7cb8cf88e5025434c15c5584 z160 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z162 : V 511 11 qa42 3 := prove_submatASV (Q:=11) (M:=511) (A:=qa42) (K:=3) (target:=11) (ngoal:=500) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z163 : V 30471 259 qa25 3 := trC 0x389348307286245384 z162 (by decide +kernel)
lemma z164 : V 53469 25 qa25 3 := trC 0x3893c83073063c53c43c2 z162 (by decide +kernel)
lemma z165 : V 56784 2320 qa25 3 := trC 0x3893c83073063c53c42832c2381 z162 (by decide +kernel)
lemma z166 : V 60942 2058 qa25 3 := trC 0x3893483c72862452c42c1 z162 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z167 : V 65535 2331 qa25 6 := prove_submatASV (Q:=2331) (M:=65535) (A:=qa25) (K:=6) (target:=2331) (ngoal:=63204) (m60:=qn29) (guard:=8521760) (binit:=9054370) (lanes:=[(30471,4),(53469,4),(56784,4),(60942,4)]) (by decide +kernel) (bc z163 (bc z164 (bc z165 (bc z166 ball_nil)))) (by decide +kernel)
lemma z168 : V 3994575 36939 qa4 6 := trC 0x50f4ce55048d2071c624820550b4ca54c489 z167 (by decide +kernel)
lemma z169 : V 10385895 6243 qa4 6 := trC 0x50f4ce5d048d5074c644848520b44a5094c4 z167 (by decide +kernel)
lemma z170 : V 1911 21 qa74 3 := trC 0x249288247245244043 z162 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z171 : V 4095 2205 qa74 4 := prove_submatASV (Q:=2205) (M:=4095) (A:=qa74) (K:=4) (target:=2205) (ngoal:=1890) (m60:=qn1) (guard:=32) (binit:=32) (lanes:=[(1911,4)]) (by decide +kernel) (bc z170 ball_nil) (by decide +kernel)
lemma z172 : V 4095 2205 qa26 4 := trC 0x0 z171 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z173 : V 65535 2205 qa26 6 := prove_submatASV (Q:=2205) (M:=65535) (A:=qa26) (K:=6) (target:=2205) (ngoal:=63330) (m60:=qn29) (guard:=32) (binit:=33) (lanes:=[(4095,5)]) (by decide +kernel) (bc z172 ball_nil) (by decide +kernel)
lemma z174 : V 16220655 262445 qa0 6 := trC 0x40a44b3c948c54e58f50d5d01861c71c55c8 z173 (by decide +kernel)
lemma z175 : V 16236000 275744 qa0 6 := trC 0x40a44b3c948c54e58f50d5d01861c71c55c8482503441544 z173 (by decide +kernel)
lemma z176 : V 29223963 271385 qa0 6 := trC 0x40a4cb3c948c54e60f50d5d04866074c55484c3 z173 (by decide +kernel)
lemma z177 : V 32441310 262940 qa0 6 := trC 0x40a44b4c948c54e58f60d5d01861c74054c8401 z173 (by decide +kernel)
lemma z178 : V 229607 37 qa0 3 := trC 0x4094483c73c64453c4043 z162 (by decide +kernel)
lemma z179 : V 642067 1041 qa0 3 := trC 0x4094c83c72c6385284043382 z162 (by decide +kernel)
lemma z180 : V 3647 13 qa67 3 := trC 0x2892c8247106043 z162 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z181 : V 4095 333 qa67 4 := prove_submatASV (Q:=333) (M:=4095) (A:=qa67) (K:=4) (target:=333) (ngoal:=3762) (m60:=qn6) (guard:=32) (binit:=32) (lanes:=[(3647,4)]) (by decide +kernel) (bc z180 ball_nil) (by decide +kernel)
lemma z182 : V 30583 1301 qa7 4 := trC 0x34b14524838c18634930a184347 z181 (by decide +kernel)
lemma z183 : V 48059 409 qa7 4 := trC 0x34b2451483cc3c60c33c930a3c4307 z181 (by decide +kernel)
lemma z184 : V 3647 38 qa75 3 := trC 0x2492882c70c6003 z162 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z185 : V 4095 166 qa75 4 := prove_submatASV (Q:=166) (M:=4095) (A:=qa75) (K:=4) (target:=166) (ngoal:=3929) (m60:=4294967295) (guard:=32) (binit:=32) (lanes:=[(3647,4)]) (by decide +kernel) (bc z184 ball_nil) (by decide +kernel)
lemma z186 : V 61166 1164 qa7 4 := trC 0x34a14434704138b3453880823cc3863c9383 z185 (by decide +kernel)
lemma z187 : V 61695 157 qa7 4 := trC 0x34b3853023c814c1863833c930a384387 z181 (by decide +kernel)
lemma z188 : V 65295 1293 qa7 4 := trC 0x34b3c530238824c24620334930a347 z181 (by decide +kernel)
lemma z189 : V 65520 1424 qa7 4 := trC 0x34a3843c730114b3c53c234c349343 z185 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z190 : V 65535 1437 qa7 6 := prove_submatASV (Q:=1437) (M:=65535) (A:=qa7) (K:=6) (target:=1437) (ngoal:=64098) (m60:=qn24) (guard:=qn4) (binit:=35995916385) (lanes:=[(30583,5),(48059,5),(61166,5),(61695,5),(65295,5),(65520,5)]) (by decide +kernel) (bc z182 (bc z183 (bc z186 (bc z187 (bc z188 (bc z189 ball_nil)))))) (by decide +kernel)
lemma z191 : V 777975 5685 qa0 6 := trC 0x40e44f4d04cd1861c72482452ca4cb44c4c9444 z190 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z192 : V qn5 276285 qa0 9 := prove_submatASV (Q:=276285) (M:=qn5) (A:=qa0) (K:=9) (target:=276285) (ngoal:=33278146) (m60:=22835963083295358096932575511191922182123945983) (guard:=qn7) (binit:=2376820467874) (lanes:=[(16220655,7),(16236000,7),(29223963,7),(32441310,7),(229607,4),(642067,4),(777975,7)]) (by decide +kernel) (bc z174 (bc z175 (bc z176 (bc z177 (bc z178 (bc z179 (bc z191 ball_nil))))))) (by decide +kernel)
lemma z193 : V 1039654781 4299897 qa4 9 := trC 0x5115525d44905936966d77597557182072482ca20628938c6cd68f6cb74e0820c36c56c4 z192 (by decide +kernel)
lemma z194 : V 511180830 37748762 qa4 6 := trC 0x5035444c158268b6cc64970a507548585586 z127 (by decide +kernel)
lemma z195 : V 30653 8505 qa9 4 := trC 0x30a38b38934c1c63071c5388082383 z171 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z196 : V qn0 74041 qa9 8 := prove_submatASV (Q:=74041) (M:=qn0) (A:=qa9) (K:=8) (target:=74041) (ngoal:=974534) (m60:=2475880078570760549798248447) (guard:=32) (binit:=35) (lanes:=[(30653,5)]) (by decide +kernel) (bc z195 ball_nil) (by decide +kernel)
lemma z197 : V 937393600 37821504 qa4 8 := trC 0x50d5cf48b4cc58e6927546106517135c868a5065876496437455815c2704 z196 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z198 : V 511 261 [7,56,448,73,292] 3 := prove_submatASV (Q:=261) (M:=511) (A:=[7,56,448,73,292]) (K:=3) (target:=261) (ngoal:=250) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z199 : V 1911 1029 qa27 3 := trC 0x145248144207206289 z198 (by decide +kernel)
lemma z200 : V 3003 137 qa27 3 := trC 0x2451482042472c62c92c3 z198 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z201 : V 511 166 [7,56,448,146,292] 4 := prove_submatASV (Q:=166) (M:=511) (A:=[7,56,448,146,292]) (K:=4) (target:=166) (ngoal:=345) (m60:=qn0) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z202 : V 3822 1164 qa27 4 := trC 0x1442470412452880822862c9283 z201 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z203 : V 4095 1165 qa27 6 := prove_submatASV (Q:=1165) (M:=4095) (A:=qa27) (K:=6) (target:=1165) (ngoal:=2930) (m60:=qn6) (guard:=133152) (binit:=137378) (lanes:=[(1911,4),(3003,4),(3822,5)]) (by decide +kernel) (bc z199 (bc z200 (bc z202 ball_nil))) (by decide +kernel)
lemma z204 : V 191406 34858 qa4 6 := trC 0x2061c52472c838a3493cb44c0820810c3344 z203 (by decide +kernel)
lemma z205 : V 4095 1165 qa7 6 := trC 0x0 z203 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z206 : V 65535 1165 qa7 6 := prove_submatASV (Q:=1165) (M:=65535) (A:=qa7) (K:=6) (target:=1165) (ngoal:=64370) (m60:=qn41) (guard:=32) (binit:=31) (lanes:=[(4095,7)]) (by decide +kernel) (bc z205 ball_nil) (by decide +kernel)
lemma z207 : V 1014750 8730 qa28 6 := trC 0x44e1c630a08240d1852c908148f2c744b0c34d040848c484 z206 (by decide +kernel)
lemma z208 : V 709653 1041 qa28 3 := trC 0x4494c83c7306385284382 z162 (by decide +kernel)
lemma z209 : V 710304 1568 qa28 3 := trC 0x4494c83c73063852844c3242301 z162 (by decide +kernel)
lemma z210 : V 918428 536 qa28 3 := trC 0x4494884c7486445244242441 z162 (by decide +kernel)
lemma z211 : V 507375 9259 qa28 6 := trC 0x44f40e49048d1c71c620820548b2ca40c489 z167 (by decide +kernel)
lemma z212 : V 777975 1587 qa28 6 := trC 0x44f40e4d04cd4c72c644828544b4ca4cc4c9444 z167 (by decide +kernel)
lemma z213 : V 980925 9785 qa28 6 := trC 0x44e48f4d04cd1c62072482454ca44b48c4490820c34c4 z190 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z214 : V qn0 9787 qa28 8 := prove_submatASV (Q:=9787) (M:=qn0) (A:=qa28) (K:=8) (target:=9787) (ngoal:=1038788) (m60:=qn25) (guard:=qn7) (binit:=2303739447585) (lanes:=[(1014750,7),(709653,4),(710304,4),(918428,4),(507375,7),(777975,7),(980925,7)]) (by decide +kernel) (bc z207 (bc z208 (bc z209 (bc z210 (bc z211 (bc z212 (bc z213 ball_nil))))))) (by decide +kernel)
lemma z215 : V 12516335 39019 qa4 8 := trC 0x5124d15535d45502082072492ca2c638d34c54e50f50b545 z214 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z216 : V qn2 37854331 qa4 11 := prove_submatASV (Q:=37854331) (M:=qn2) (A:=qa4) (K:=11) (target:=37854331) (ngoal:=1035887492) (m60:=qn50) (guard:=qn7) (binit:=2375696914724) (lanes:=[(3994575,7),(10385895,7),(1039654781,10),(511180830,7),(937393600,9),(191406,7),(12516335,9)]) (by decide +kernel) (bc z168 (bc z169 (bc z193 (bc z194 (bc z197 (bc z204 (bc z215 ball_nil))))))) (by decide +kernel)
lemma z217 : V 4396989546432 1101665869504 us3839 11 := trC 0x9959d6a58913954a1781b85c8de7997da89d3893ca44c30734840b98f9d0a5290d94ea119839c4a46901942a05 z216 (by decide +kernel)
lemma z218 : V 486659933 71248 qa15 6 := trC 0x68f6ce61070d0870c600868b60a70c409403602404681 z167 (by decide +kernel)
lemma z219 : V 920350080 4394112 qa15 6 := trC 0x68f64e75070d5074c65c858568b64a44c4094035c2444681 z167 (by decide +kernel)
lemma z220 : V 1022365500 6295088 qa15 6 := trC 0x68e6cf75070d0860c708850a54b5cc5895825035c4541 z190 (by decide +kernel)
lemma z221 : V 1022611200 6491648 qa15 6 := trC 0x68e6cf75070d6c674744840550a54b5cc5895825035c4541 z190 (by decide +kernel)
lemma z222 : V 23790272 524864 qa19 3 := trC 0x5895486074464054c4543602241 z162 (by decide +kernel)
lemma z223 : V 29361052 784 qa19 3 := trC 0x5895c86070860c55c3582241 z162 (by decide +kernel)
lemma z224 : V 30306304 802816 qa19 3 := trC 0x5895c86073063453844434824c1 z162 (by decide +kernel)
lemma z225 : V 16236000 296288 qa19 6 := trC 0x58f54e5d050d5072c654828544b40a48c5c95435025c4481 z167 (by decide +kernel)
lemma z226 : V 24871671 557680 qa19 6 := trC 0x58f54e51060d08704600844b40a50c4c9003002004401 z167 (by decide +kernel)
lemma z227 : V 30439357 18224 qa19 6 := trC 0x58f5ce51060d0870c600860b5ca60c5890035825c1 z167 (by decide +kernel)
lemma z228 : V 31388701 836624 qa19 6 := trC 0x58f5ce51060d0870c600860b5ca60c5894434825044c1 z167 (by decide +kernel)
lemma z229 : V 32472000 803648 qa19 6 := trC 0x58f54e5d060d6072c654858544b40a48c4c95436024c4401 z167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z230 : V qn5 837488 qa19 9 := prove_submatASV (Q:=837488) (M:=qn5) (A:=qa19) (K:=9) (target:=837488) (ngoal:=32716943) (m60:=qn43) (guard:=qn33) (binit:=151907130300773) (lanes:=[(23790272,4),(29361052,4),(30306304,4),(16236000,7),(24871671,7),(30439357,7),(31388701,7),(32472000,7)]) (by decide +kernel) (bc z222 (bc z223 (bc z224 (bc z225 (bc z226 (bc z227 (bc z228 (bc z229 ball_nil)))))))) (by decide +kernel)
lemma z231 : V 528349151 6624976 qa15 9 := trC 0x6976566d861571938d34c3ce38b40f7124d165365069420820724924668a z230 (by decide +kernel)
lemma z232 : V 937168375 4459760 qa15 8 := trC 0x69265161375471008804700914a10650d74c60e5cf58b003002004745581 z214 (by decide +kernel)
lemma z233 : V 1056698240 6491776 qa15 8 := trC 0x6926516d375471038834770968a64650d74c54e5cf58b7035c2684745581 z214 (by decide +kernel)
lemma z234 : V 1911 1296 qa27 3 := trC 0x45148242084281286249243 z198 (by decide +kernel)
lemma z235 : V 3003 408 qa27 4 := trC 0x442471411452081422c92c3 z201 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z236 : V 4095 1432 qa27 6 := prove_submatASV (Q:=1432) (M:=4095) (A:=qa27) (K:=6) (target:=1432) (ngoal:=2663) (m60:=qn6) (guard:=2080) (binit:=2146) (lanes:=[(1911,4),(3003,5)]) (by decide +kernel) (bc z234 (bc z235 ball_nil)) (by decide +kernel)
lemma z237 : V 4095 1432 qa7 6 := trC 0x0 z236 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z238 : V 65535 1432 qa7 6 := prove_submatASV (Q:=1432) (M:=65535) (A:=qa7) (K:=6) (target:=1432) (ngoal:=64103) (m60:=qn41) (guard:=32) (binit:=31) (lanes:=[(4095,7)]) (by decide +kernel) (bc z237 ball_nil) (by decide +kernel)
lemma z239 : V 1048335 22792 qa33 6 := trC 0x44e48f40d4d02462872052c844a48b4094cc z238 (by decide +kernel)
lemma z240 : V 489328 20816 qa33 4 := trC 0x44b24514234848c44618338940a384401307 z181 (by decide +kernel)
lemma z241 : V 766128 4240 qa33 3 := trC 0x4494c84073463c53043434c23c1 z162 (by decide +kernel)
lemma z242 : V 975072 16576 qa33 3 := trC 0x4494c84873463c53843434c2481 z162 (by decide +kernel)
lemma z243 : V 987135 2520 qa33 6 := trC 0x44f48e4104cd0470860080c524b20c z167 (by decide +kernel)
lemma z244 : V 1048560 22992 qa33 6 := trC 0x44e48f4d040d2462872c820544a48b4cc4094424834c4401 z190 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z245 : V qn0 23000 qa33 8 := prove_submatASV (Q:=23000) (M:=qn0) (A:=qa33) (K:=8) (target:=23000) (ngoal:=1025575) (m60:=qn25) (guard:=qn4) (binit:=35996715233) (lanes:=[(1048335,7),(489328,5),(766128,4),(975072,4),(987135,7),(1048560,7)]) (by decide +kernel) (bc z239 (bc z240 (bc z241 (bc z242 (bc z243 (bc z244 ball_nil)))))) (by decide +kernel)
lemma z246 : V 766958445 2497120 qa15 8 := trC 0x69208238a50e2066d30c33cb54f5476113096cd5457546c468c5d0688 z245 (by decide +kernel)
lemma z247 : V 1039650877 6754352 qa15 8 := trC 0x6926c260a74e7060930c300b70f1077113c130968d70551454454c5d0588 z245 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z248 : V qn2 6758128 qa15 11 := prove_submatASV (Q:=6758128) (M:=qn2) (A:=qa15) (K:=11) (target:=6758128) (ngoal:=1066983695) (m60:=qn50) (guard:=9150170671482912) (binit:=9722056322205988) (lanes:=[(486659933,7),(920350080,7),(1022365500,7),(1022611200,7),(528349151,10),(937168375,9),(1056698240,9),(766958445,9),(1039650877,9)]) (by decide +kernel) (bc z218 (bc z219 (bc z220 (bc z221 (bc z231 (bc z232 (bc z233 (bc z246 (bc z247 ball_nil))))))))) (by decide +kernel)
lemma z249 : V 4329343811583 6758128 us3839 11 := trC 0x99b95a9dc919a5ea1d z248 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3839 : root 3839 := extension 3839 6 us3839 (fun w:Nat=>if w=qn20 then qn15 else if w=qn11 then qn8 else if w=qn22 then qn17 else if w=qn23 then qn18 else if w=qn4 then qn7 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(1924622450688,824908447744,6),(3023668513536,2473903262208,6),(2542620790821,343597518880,6),(1580939870208,206431322112,7),(1030796144640,687197130752,7),(3210500300800,2750928781312,8),(481038172608,412317122752,6),(3092376637485, qn31,7),(qn32,2476048648320,6),(2680069976064,2336462606336,7),(2721945747495, qn42,8),(qn32,277025392768,6),(2680059752487,206158565408,7),(2680069978560,137439353024,8),(3092376640365,549755951712,8),(3643035570176,2199296348160,8),(3643021676597,68988112944,8),(1605629997056,1308086046720,8),(2721935526375,70866962656,8),(488552559040,483183825088,7),(4327195803648,3300688658432,8),(4396989546432,1101665869504,11),(4329343811583,6758128,11)]) (by decide +kernel) (bc z99 (bc z100 (bc z101 (bc z102 (bc z103 (bc z104 (bc z105 (bc z106 (bc z107 (bc z108 (bc z109 (bc z119 (bc z120 (bc z130 (bc z131 (bc z132 (bc z133 (bc z145 (bc z150 (bc z156 (bc z161 (bc z217 (bc z249 ball_nil))))))))))))))))))))))))
abbrev us4031:List Nat:=[63,4032,258048,16515072, qn14, qn10, qn8, qn16, qn17, qn18, qn7]
lemma z250 : V 755917172736 137441316864 us4031 6 := trC 0x9033094869413474c49c23c8545 z3 (by decide +kernel)
lemma z251 : V 2442762792960 208306049024 us4031 6 := trC 0x902a439417888c97c7305446344 z44 (by decide +kernel)
lemma z252 : V 488552530368 345744867520 us4031 6 := trC 0x9069499837857c88021847c7941 z24 (by decide +kernel)
lemma z253 : V 767725449216 551903301632 us4031 6 := trC 0x9069459c43033423c17897c8847 z29 (by decide +kernel)
lemma z254 : V 767725449216 689342255104 us4031 6 := trC 0x9039c99463013c73447828487c5 z3 (by decide +kernel)
lemma z255 : V 3368089288704 2268015624192 us4031 6 := trC 0x906a09a436057087424845875c1 z24 (by decide +kernel)
lemma z256 : V 3001119846400 2149978112 us4031 8 := trC 0x90b78f3034879ca84e3c2546a4c8d04445c89497cd8414c5 z76 (by decide +kernel)
lemma z257 : V 2442771824640 2201171001344 us4031 6 := trC 0x906945a444834c25c17897c88c7 z29 (by decide +kernel)
lemma z258 : V 1046898279360 70866961088 us4031 7 := trC 0x9039829c494178b80a84c7c97c6808805 z52 (by decide +kernel)
lemma z259 : V 767728287744 208308273152 us4031 6 := trC 0x9029c39417888497c74855464c4 z44 (by decide +kernel)
lemma z260 : V 767728332800 758064091136 us4031 7 := trC 0x90278b3084859c384c3c95469417ca3474c4 z58 (by decide +kernel)
lemma z261 : V qn19 qn31 us4031 6 := trC 0x906a499c30059080c23044473c1 z24 (by decide +kernel)
lemma z262 : V 1563 1032 qa51 4 := trC 0xc10c52430c20c6284 z114 (by decide +kernel)
lemma z263 : V 63 30 [3,48,192,170] 4 := trC 0x82006104101085 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z264 : V 255 30 [3,48,192,170] 5 := prove_submatASV (Q:=30) (M:=255) (A:=[3,48,192,170]) (K:=5) (target:=30) (ngoal:=225) (m60:=65535) (guard:=32) (binit:=32) (lanes:=[(63,5)]) (by decide +kernel) (bc z263 ball_nil) (by decide +kernel)
lemma z265 : V 2925 108 qa51 5 := trC 0xc32472451442c8142206 z264 (by decide +kernel)
lemma z266 : V 365 108 qa8 4 := trC 0xc2006184085203 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z267 : V 511 108 qa8 5 := prove_submatASV (Q:=108) (M:=511) (A:=qa8) (K:=5) (target:=108) (ngoal:=403) (m60:=qn0) (guard:=32) (binit:=32) (lanes:=[(365,5)]) (by decide +kernel) (bc z266 ball_nil) (by decide +kernel)
lemma z268 : V 511 108 qa51 5 := trC 0x0 z267 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z269 : V 63 37 [12,48,42] 3 := prove_submatASV (Q:=37) (M:=63) (A:=[12,48,42]) (K:=3) (target:=37) (ngoal:=26) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z270 : V 219 137 qa52 3 := trC 0x1850c31c6184 z269 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z271 : V 511 141 qa52 5 := prove_submatASV (Q:=141) (M:=511) (A:=qa52) (K:=5) (target:=141) (ngoal:=370) (m60:=qn0) (guard:=32) (binit:=33) (lanes:=[(219,4)]) (by decide +kernel) (bc z270 ball_nil) (by decide +kernel)
lemma z272 : V 4088 1128 qa51 5 := trC 0xc11021431841c52062472882c9 z271 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z273 : V 4095 1132 qa51 7 := prove_submatASV (Q:=1132) (M:=4095) (A:=qa51) (K:=7) (target:=1132) (ngoal:=2963) (m60:=qn6) (guard:=8521760) (binit:=8788066) (lanes:=[(1563,5),(2925,6),(511,6),(4088,6)]) (by decide +kernel) (bc z262 (bc z265 (bc z268 (bc z272 ball_nil)))) (by decide +kernel)
lemma z274 : V qn44 qn42 us4031 7 := trC 0x90478a4879457cb4c8a46a438cc5c9 z273 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4031 : root 4031 := extension 4031 6 us4031 (fun w:Nat=>if w=qn11 then qn8 else if w=qn21 then qn16 else if w=qn22 then qn17 else if w=qn23 then qn18 else if w=qn4 then qn7 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(755917172736,137441316864,6),(2442762792960,208306049024,6),(488552530368,345744867520,6),(767725449216,551903301632,6),(767725449216,689342255104,6),(3368089288704,2268015624192,6),(3001119846400,2149978112,8),(2442771824640,2201171001344,6),(1046898279360,70866961088,7),(767728287744,208308273152,6),(767728332800,758064091136,7),(qn19, qn31,6),(qn44, qn42,7)]) (by decide +kernel) (bc z250 (bc z251 (bc z252 (bc z253 (bc z254 (bc z255 (bc z256 (bc z257 (bc z258 (bc z259 (bc z260 (bc z261 (bc z274 ball_nil))))))))))))))
abbrev us4079:List Nat:=[qn34, qn35, qn36, qn37, qn26, qn20, qn11, qn21, qn22, qn23, qn4]
lemma z275 : V 1512399054976 1099511761024 us4079 6 := trC 0xa026437419883494479459862c4 z118 (by decide +kernel)
lemma z276 : V 1786944947072 1236952679040 us4079 7 := trC 0xa036826446c19cb50a4cc549947546505 z52 (by decide +kernel)
lemma z277 : V 1512499743232 1374389668352 us4079 6 := trC 0xa039499866c12473c47422c8445 z10 (by decide +kernel)
lemma z278 : V 3962822983722 620624871456 us4079 8 := trC 0xa0ba4f9039c76ca84e0c254674c8d05445c86497cd5414c5 z76 (by decide +kernel)
lemma z279 : V 1306408258348 1236950583840 us4079 7 := trC 0xa036826c474190ba0a6cc149947a086c5 z52 (by decide +kernel)
lemma z280 : V 1993018216457 343599747072 us4079 7 := trC 0xa069cc9039896c554b0c23c860448a307 z36 (by decide +kernel)
lemma z281 : V 3678119530529 2267742867488 us4079 7 := trC 0xa0698ca4390960530b78200874444a8c1a07 z36 (by decide +kernel)
lemma z282 : V 216 80 qa8 3 := trC 0xc21011841c3 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z283 : V 511 86 qa8 6 := prove_submatASV (Q:=86) (M:=511) (A:=qa8) (K:=6) (target:=86) (ngoal:=425) (m60:=qn0) (guard:=32) (binit:=34) (lanes:=[(216,4)]) (by decide +kernel) (bc z282 ball_nil) (by decide +kernel)
lemma z284 : V 3419599274032 2199291691056 us4079 6 := trC 0xa04901a477467438c9705702888 z283 (by decide +kernel)
lemma z285 : V 1512566868736 1236950714880 us4079 7 := trC 0xa036826c474198b38a3cc4499474463883c5 z52 (by decide +kernel)
lemma z286 : V 1924844130304 1924147843072 us4079 7 := trC 0xa036cc7496069813ca4473049c254b5c8485 z155 (by decide +kernel)
lemma z287 : V 4324963892928 2422677184 us4079 11 := trC 0xa156d6758613654717a5b85c8de7997da89d9893ca44c30734840b9cf8508d278d7ce8919438448c67817c2885 z216 (by decide +kernel)
lemma z288 : V 2062163781760 824633854080 us4079 7 := trC 0xa0694c9c39896451cb4c234874494a5c1447 z36 (by decide +kernel)
lemma z289 : V 3787204882887 208305918144 us4079 9 := trC 0xa0ba4399390f94768a802912a4e20660978131178d94564c7c4a54810 z97 (by decide +kernel)
lemma z290 : V 2061771780800 274880271040 us4079 8 := trC 0xa039c494198264f4d01cd6cb54c2494ca607488605486 z129 (by decide +kernel)
lemma z291 : V 4275878552448 414466441856 us4079 9 := trC 0xa0b9c3a5398f94768a50281298e2066494c17d198d1c56cc544854688 z97 (by decide +kernel)
lemma z292 : V 4168981585920 826783432704 us4079 8 := trC 0xa0ba4f9839c76ca84e3c254674c8d04445c86497cd8414c5 z76 (by decide +kernel)
lemma z293 : V 978446 132104 qa68 6 := trC 0x38508248b48834408144a4473c63434cc4c9 z91 (by decide +kernel)
lemma z294 : V 978656 132224 qa68 6 := trC 0x38518248b48834414144a4473c64834cc4c9 z91 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z295 : V 4095 236 qa67 6 := prove_submatASV (Q:=236) (M:=4095) (A:=qa67) (K:=6) (target:=236) (ngoal:=3859) (m60:=qn6) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z296 : V 56797 1432 qa68 6 := trC 0x38b08218538830a1842073cc2033863c9 z295 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z297 : V qn0 132504 qa68 9 := prove_submatASV (Q:=132504) (M:=qn0) (A:=qa68) (K:=9) (target:=132504) (ngoal:=916071) (m60:=qn49) (guard:=133152) (binit:=141474) (lanes:=[(978446,7),(978656,7),(56797,7)]) (by decide +kernel) (bc z293 (bc z294 (bc z296 ball_nil))) (by decide +kernel)
lemma z298 : V 4230065565731 551903694880 us4079 9 := trC 0xa0f903987a539cb64e6467d24ca60d605791a497506447c88d45cc z297 (by decide +kernel)
lemma z299 : V 60 24 [3,48,42] 3 := trC 0x820c1104143 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z300 : V 63 27 [3,48,42] 4 := prove_submatASV (Q:=27) (M:=63) (A:=[3,48,42]) (K:=4) (target:=27) (ngoal:=36) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(60,4)]) (by decide +kernel) (bc z299 ball_nil) (by decide +kernel)
lemma z301 : V 21765 5125 qa16 4 := trC 0x203305284386202 z300 (by decide +kernel)
lemma z302 : V 21840 5200 qa16 4 := trC 0x203305301284386182 z300 (by decide +kernel)
lemma z303 : V 48048 4144 qa16 4 := trC 0x3031062c73c11c4248342 z70 (by decide +kernel)
lemma z304 : V 48059 4153 qa16 6 := trC 0x2033013021042473453063082cb3c934a30c z142 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z305 : V 65535 5245 qa16 8 := prove_submatASV (Q:=5245) (M:=65535) (A:=qa16) (K:=8) (target:=5245) (ngoal:=60290) (m60:=18446744073709551615) (guard:=8521760) (binit:=8796387) (lanes:=[(21765,5),(21840,5),(48048,5),(48059,7)]) (by decide +kernel) (bc z301 (bc z302 (bc z303 (bc z304 ball_nil)))) (by decide +kernel)
lemma z306 : V 3978093920312 2817773273136 us4079 8 := trC 0xa09a4d9019c56ca84e0c254674c8d05445c870b88f9c3587 z305 (by decide +kernel)
lemma z307 : V 528349120 37852224 qa4 8 := trC 0x50d54f48b4cc58e6926d4610651713208186207709543605501582644 z196 (by decide +kernel)
lemma z308 : V 937168375 37751920 qa4 8 := trC 0x50d48f5cb4cc58e69261475065171308800a0471091030456015c4 z196 (by decide +kernel)
lemma z309 : V 187245 39008 qa4 6 := trC 0x820c31442062472452c838a3cb30944c z236 (by decide +kernel)
lemma z310 : V 29197179 262968 qa0 6 := trC 0x40a3cb4c948c54e50f60d5d00460070c80020034014c4 z173 (by decide +kernel)
lemma z311 : V 29224800 272160 qa0 6 := trC 0x40a4cb3c948c54e60f50d5d04866074c55486024034815c4 z173 (by decide +kernel)
lemma z312 : V 236768 5152 qa0 3 := trC 0x4094483c73c64453c42c3302281 z162 (by decide +kernel)
lemma z313 : V 24311 5680 qa0 6 := trC 0x1041861c71c52482ca30b30938c z236 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z314 : V qn5 276280 qa0 9 := prove_submatASV (Q:=276280) (M:=qn5) (A:=qa0) (K:=9) (target:=276280) (ngoal:=33278151) (m60:=qn51) (guard:=545392672) (binit:=580266146) (lanes:=[(16236000,7),(29197179,7),(29224800,7),(236768,4),(24311,7)]) (by decide +kernel) (bc z175 (bc z310 (bc z311 (bc z312 (bc z313 ball_nil))))) (by decide +kernel)
lemma z315 : V 1039654781 4299888 qa4 9 := trC 0x5115524905d45936966d76157597180820c31451442072482062ca28938c6cd6cb68f74e z314 (by decide +kernel)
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
namespace Layer316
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
lemma joinTree {t u:TreeB} {a:Nat} (x:treeOK qn2 37854320 t=true) (y:treeOK qn2 37854320 u=true):
 treeOK qn2 37854320 (.branch a t u)=true:=by rw [treeOK,x,y];rfl
def stg0:TreeB:=(.branch 155 (.branch 62 (.branch 31 (.leaf (399680,3,[2368,133120,135168,266304])) (.leaf (315968,3,[576,33280,53248,266304]))) (.branch 93 (.leaf (6606848,3,[53248,2129920,4460544,6340608])) (.branch 124 (.leaf (10528800,3,[10240,40960,2129952,8390688])) (.leaf (315968,3,[576,33344,53248,266304]))))) (.branch 217 (.branch 186 (.leaf (8653152,3,[2368,262208,262240,8390688])) (.leaf (169922560,3,[53248,35700736,136347648,167776256]))) (.branch 248 (.leaf (306708480,3,[272629760,301989888])) (.branch 279 (.leaf (7720960,4,[118784,266240,2129920,4526080])) (.leaf (664537575,4,[2496,17039463,43518374,545261600,654573633]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg0:treeOK qn2 37854320 stg0=true:=by decide +kernel
def stg10:TreeB:=(.branch 465 (.branch 372 (.branch 341 (.leaf (8657216,3,[2368,266304,8390912,8394752])) (.leaf (12585317,4,[37,2368,4194369,8390753,12585252]))) (.branch 403 (.leaf (8657216,3,[2368,266304,8394752,8654848])) (.branch 434 (.leaf (29362528,4,[2368,8390688,12585248,16777312,20971584])) (.leaf (8391009,3,[33,65,2368,8390688]))))) (.branch 527 (.branch 496 (.leaf (391906752,6,[1472,17039424,51118272,272630784,385875968])) (.leaf (8391009,4,[33,2368,8390688,8390944]))) (.branch 558 (.leaf (8653152,3,[2368,262240,8390688,8390944])) (.branch 589 (.leaf (903306560,6,[3392,217088,272696320,818088960,889458752])) (.leaf (314576128,4,[8390656,12582912,33557760,272630784,301989888]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg10:treeOK qn2 37854320 stg10=true:=by decide +kernel
def stg20:TreeB:=(.branch 775 (.branch 682 (.branch 651 (.leaf (41945445,4,[37,2368,8390753,33554497,41945380])) (.leaf (374867328,5,[1408,34078848,272630784,369100160]))) (.branch 713 (.leaf (937168320,4,[3520,47713664,289670208,545261568,923009088])) (.branch 744 (.leaf (494262080,6,[1856,118784,136349504,272696320,486805568])) (.leaf (8391521,5,[33,512,577,2880,8390688]))))) (.branch 837 (.branch 806 (.leaf (8657216,3,[2368,262464,266304,8394752])) (.leaf (494262080,6,[1856,118784,272696320,409044480,486805568]))) (.branch 868 (.leaf (920128950,6,[34082178,272630800,545261600,905969664,905969718])) (.branch 899 (.leaf (664697280,4,[2496,17043520,43673984,545421312,654577728])) (.leaf (1039404925,6,[3904,153354877,272630800,545261600,1023672385]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg20:treeOK qn2 37854320 stg20=true:=by decide +kernel
def stg30:TreeB:=(.branch 1085 (.branch 992 (.branch 961 (.leaf (16244544,6,[3904,249856,2396736,4527168,8521728])) (.leaf (12585317,5,[37,65,2368,4194369,8390753]))) (.branch 1023 (.leaf (2412608,3,[53248,266304,2129984,2146304])) (.branch 1054 (.leaf (399680,4,[133120,135168,266304,397312])) (.leaf (391999488,6,[94208,34086912,272695296,374956032,385875968]))))) (.branch 1147 (.branch 1116 (.leaf (13897024,4,[3392,262208,8390656,12585984])) (.leaf (12847424,3,[2368,4456512,8390656,12585216]))) (.branch 1178 (.leaf (399680,4,[2368,135168,266304,266560])) (.branch 1209 (.leaf (391906752,4,[1472,17039424,39583872,272630784,385875968])) (.leaf (7720960,4,[118784,266240,2129920,6389760]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg30:treeOK qn2 37854320 stg30=true:=by decide +kernel
def stg40:TreeB:=(.branch 1395 (.branch 1302 (.branch 1271 (.leaf (903089525,6,[53,3392,13634868,272630800,545261600])) (.leaf (306708480,3,[524288,34078720,301989888]))) (.branch 1333 (.leaf (272895296,4,[3392,262208,4456448,268437504,272630784])) (.branch 1364 (.leaf (1056444350,6,[34082690,136315454,272630800,545261600,1040187392])) (.leaf (545261600,3,[536870944,536872960]))))) (.branch 1457 (.branch 1426 (.leaf (1056694272,5,[34086912,272695296,545513472,1040187392,1042317312])) (.leaf (13897024,4,[3392,262208,4457536,8390656]))) (.branch 1488 (.leaf (428640,5,[2624,133152,163840,262240,295488])) (.branch 1519 (.leaf (903089525,6,[3392,272630800,545261600,889192501,889454657])) (.leaf (536873313,3,[65,289,2368,536872992]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg40:treeOK qn2 37854320 stg40=true:=by decide +kernel
def stg50:TreeB:=(.branch 1705 (.branch 1612 (.branch 1581 (.leaf (357827904,4,[1344,17039424,352322880,356516864])) (.leaf (392000960,6,[17043520,34087040,272696768,272724992,385875968]))) (.branch 1643 (.leaf (134388320,4,[2624,166432,167936,134255200,134355040])) (.branch 1674 (.leaf (903306560,6,[3392,217088,5592384,17043520,272696320])) (.leaf (903306560,4,[3392,13847808,289739840,545478656,889458752]))))) (.branch 1767 (.branch 1736 (.leaf (545528128,5,[2368,536870912,537137216,545265664])) (.leaf (2412608,3,[53248,266304,2129984,2412544]))) (.branch 1798 (.leaf (766774125,4,[11537196,17039469,136317768,545261600,755236929])) (.branch 1829 (.leaf (391906775,6,[17039425,34078871,34080215,272630800,385875968])) (.leaf (903303221,6,[53,217088,17043457,272695312,897978401]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg50:treeOK qn2 37854320 stg50=true:=by decide +kernel
def stg60:TreeB:=(.branch 2015 (.branch 1922 (.branch 1891 (.leaf (1056440382,5,[34078722,136314942,272629776,1040187392,1048576032])) (.leaf (8421989,4,[37,576,33345,8388705,8421412]))) (.branch 1953 (.leaf (8653152,3,[2368,262240,8390688,8650784])) (.branch 1984 (.leaf (511305600,6,[124800,34088832,136348160,272696320,503316480])) (.leaf (281021760,4,[3392,8390656,12582912,268435520,272630784]))))) (.branch 2077 (.branch 2046 (.leaf (766958445,6,[2880,184320,545392672,755241025,757371501])) (.leaf (272650240,3,[268439552,272629760]))) (.branch 2108 (.leaf (308838400,3,[2129920,6848512,34111488,306184192])) (.branch 2139 (.leaf (281282880,5,[2368,268435456,272891968,281020416])) (.leaf (494262080,6,[1856,118784,272696320,486805568,488669696]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg60:treeOK qn2 37854320 stg60=true:=by decide +kernel
def stg70:TreeB:=(.branch 2325 (.branch 2232 (.branch 2201 (.leaf (920128950,6,[34078850,272630838,272633232,545261600,905969664])) (.leaf (903306560,4,[3392,13847808,17043520,545478656,893719616]))) (.branch 2263 (.leaf (494262080,6,[1856,118784,5592384,17043520,272696320])) (.branch 2294 (.leaf (920125494,4,[34078774,545259552,905969664,910163984])) (.leaf (903089525,6,[3392,17039477,272630800,545261600,889454657]))))) (.branch 2418 (.branch 2356 (.leaf (1039650877,6,[249856,136347709,272695312,545390624,1023676417])) (.branch 2387 (.leaf (511305600,6,[1920,34203520,136348160,272696320,503316480])) (.leaf (583534592,3,[13109248,34080768,545261568,574619648])))) (.branch 2449 (.leaf (903306560,6,[3392,217088,17043520,272696320,897714176])) (.branch 2480 (.leaf (255652800,6,[17043520,34087872,136348160,251658240,251719680])) (.leaf (274780160,3,[53248,6340608,272633856,274759680]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg70:treeOK qn2 37854320 stg70=true:=by decide +kernel
def tc316:TreeB:=(.branch 1240 (.branch 620 (.branch 310 stg0 stg10) (.branch 930 stg20 stg30)) (.branch 1860 (.branch 1550 stg40 stg50) (.branch 2170 stg60 stg70)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc316:treeOK qn2 37854320 tc316=true:=(joinTree (a:=1240) (joinTree (a:=620) (joinTree (a:=310) ostg0 ostg10) (joinTree (a:=930) ostg20 ostg30)) (joinTree (a:=1860) (joinTree (a:=1550) ostg40 ostg50) (joinTree (a:=2170) ostg60 ostg70)))
abbrev coreR : List St := (((mkInpwA qn2 37854320 [(528349120,9),(937168375,9),(187245,7),(1039654781,10)] qa4).sublists.filter (okRoot qn45 8521760 8800418 11)).map (fun l=>⟨0,Nat.sub 8800418 (sumC l),l⟩))
abbrev kidsR := coreR.flatMap (kidsL qn2 qn45 8521760 10)
abbrev funR (i:Nat) (z:St):Bool:= !vetoF (speedB tc316 (marker5 tc316)) qn2 37854320 1035887503 qn45 8521760 i z.ls z.pz z.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece0:((kidsR.drop 0).take 11).all (funR 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece11:((kidsR.drop 11).take 6).all (funR 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece17:((kidsR.drop 17).take 6).all (funR 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece23:(kidsR.drop 23).all (funR 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wholer:coreR.all (funR 11)=true:=expandV (speedB tc316 (marker5 tc316)) qn2 37854320 1035887503 qn45 8521760 8 coreR (by decide +kernel) (glueSlice (xs:=kidsR) (p:=funR 10) (d:=0) piece0 (glueSlice (xs:=kidsR) (p:=funR 10) (d:=11) piece11 (glueSlice (xs:=kidsR) (p:=funR 10) (d:=17) piece17 piece23)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z316 : V qn2 37854320 qa4 11 := prove_submatASVX (Q:=37854320) (M:=qn2) (A:=qa4) (K:=11) (target:=37854320) (ngoal:=1035887503) (m60:=qn45) (guard:=8521760) (binit:=8800418) (lanes:=[(528349120,9),(937168375,9),(187245,7),(1039654781,10)]) (speedPick (marker5 tc316) oc316) (by decide +kernel) (bc z307 (bc z308 (bc z309 (bc z315 ball_nil)))) wholer
end Layer316
open Layer316 (z316)
lemma z317 : V 4256244412475 2422673456 us4079 11 := trC 0xa156d6613758654717a5b85c7998de7da89d9039893ca30744c34840b9cf85078d8d27ce891 z316 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4079 : root 4079 := extension 4079 6 us4079 (fun w:Nat=>if w=63 then qn34 else if w=4032 then qn35 else if w=258048 then qn36 else if w=16515072 then qn37 else if w=qn10 then qn26 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(1512399054976,1099511761024,6),(1786944947072,1236952679040,7),(1512499743232,1374389668352,6),(3962822983722,620624871456,8),(1306408258348,1236950583840,7),(1993018216457,343599747072,7),(3678119530529,2267742867488,7),(3419599274032,2199291691056,6),(1512566868736,1236950714880,7),(1924844130304,1924147843072,7),(4324963892928,2422677184,11),(2062163781760,824633854080,7),(3787204882887,208305918144,9),(2061771780800,274880271040,8),(4275878552448,414466441856,9),(4168981585920,826783432704,8),(4230065565731,551903694880,9),(3978093920312,2817773273136,8),(4256244412475,2422673456,11)]) (by decide +kernel) (bc z275 (bc z276 (bc z277 (bc z278 (bc z279 (bc z280 (bc z281 (bc z284 (bc z285 (bc z286 (bc z287 (bc z288 (bc z289 (bc z290 (bc z291 (bc z292 (bc z298 (bc z306 (bc z317 ball_nil))))))))))))))))))))
abbrev us4087:List Nat:=[qn34, qn35, qn36, qn38, qn26, qn20, qn11, qn21, qn22, qn23, qn4]
lemma z318 : V 2879790776378 2153775152 us4087 8 := trC 0x9c75c84c654a589a4c8cd7cb84f88e9024c39010c5 z160 (by decide +kernel)
lemma z319 : V 755916866186 68721574528 us4087 6 := trC 0x9c49419074c61c30495452429c8 z283 (by decide +kernel)
lemma z320 : V 2896958063232 551905395328 us4087 6 := trC 0x9c34c9546a417c7844942245 z10 (by decide +kernel)
lemma z321 : V 962082793856 687194900608 us4087 7 := trC 0x9c35024c45c198b38a34c449947446345 z52 (by decide +kernel)
lemma z322 : V 2869050736688 2199027449904 us4087 6 := trC 0x9c4901a475c65c38c9585582888 z283 (by decide +kernel)
lemma z323 : V 2922734160000 2750926555264 us4087 6 := trC 0x9c3949a465c12c78c44c27c5 z10 (by decide +kernel)
lemma z324 : V 893363847208 68721704992 us4087 6 := trC 0x9c45c15479864433c99059829c8 z283 (by decide +kernel)
lemma z325 : V 893363847208 824635949088 us4087 6 := trC 0x9c65c95439059c80c29844473c1 z24 (by decide +kernel)
lemma z326 : V 893364113449 893355692064 us4087 7 := trC 0x9cc5c954348690b4880c200598a4473c1304 z34 (by decide +kernel)
lemma z327 : V 3034397057024 277027487744 us4087 6 := trC 0x9c64c55449833423c1a497c8847 z29 (by decide +kernel)
lemma z328 : V 3066617298944 2473903390720 us4087 6 := trC 0x9c3a499865418473c45c28c8445 z3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4087 : root 4087 := extension 4087 6 us4087 (fun w:Nat=>if w=63 then qn34 else if w=4032 then qn35 else if w=258048 then qn36 else if w=qn14 then qn38 else if w=qn10 then qn26 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2879790776378,2153775152,8),(755916866186,68721574528,6),(2896958063232,551905395328,6),(962082793856,687194900608,7),(2869050736688,2199027449904,6),(2922734160000,2750926555264,6),(893363847208,68721704992,6),(893363847208,824635949088,6),(893364113449,893355692064,7),(3034397057024,277027487744,6),(3066617298944,2473903390720,6)]) (by decide +kernel) (bc z318 (bc z319 (bc z320 (bc z321 (bc z322 (bc z323 (bc z324 (bc z325 (bc z326 (bc z327 (bc z328 ball_nil))))))))))))
abbrev us4091:List Nat:=[qn34, qn35, qn37, qn38, qn26, qn20, qn11, qn21, qn22, qn23, qn4]
lemma z329 : V 3085949444096 2153971712 us4091 8 := trC 0x9873c834644a409a4c84d7cb8cf88e9c25434c15c5584 z160 (by decide +kernel)
lemma z330 : V 962075337344 274880004736 us4091 6 := trC 0x9823433c19c84c95479459c6244 z118 (by decide +kernel)
lemma z331 : V 2626372559744 414464344704 us4091 7 := trC 0x9833823c4341a4b80a84c7c99477c6808805 z52 (by decide +kernel)
lemma z332 : V 962081728640 549755947136 us4091 6 := trC 0x9849419c73461c34c94452c25c8 z283 (by decide +kernel)
lemma z333 : V 3066617298944 2199025483776 us4091 6 := trC 0x9863c5444a438428c19c95485c7 z29 (by decide +kernel)
lemma z334 : V 962083326464 824635951616 us4091 6 := trC 0x9833c14429c65445c59492472c8 z20 (by decide +kernel)
lemma z335 : V 3060173250560 551903428608 us4091 6 := trC 0x9863454449c34c25c1a497c88c7 z29 (by decide +kernel)
lemma z336 : V 962076402560 412318958208 us4091 7 := trC 0x9833823443c19cb50a4cc549947546505 z52 (by decide +kernel)
lemma z337 : V 3060173250560 2750926684160 us4091 6 := trC 0x9839c9a464415c78c43424c87c5 z3 (by decide +kernel)
lemma z338 : V 893363847208 824635949088 us4091 6 := trC 0x9823c34419080c91479c55465c4 z44 (by decide +kernel)
lemma z339 : V 2580201746467 2544768258080 us4091 7 := trC 0x98234b30844590398c009a417ca7878c4 z58 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4091 : root 4091 := extension 4091 6 us4091 (fun w:Nat=>if w=63 then qn34 else if w=4032 then qn35 else if w=16515072 then qn37 else if w=qn14 then qn38 else if w=qn10 then qn26 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(3085949444096,2153971712,8),(962075337344,274880004736,6),(2626372559744,414464344704,7),(962081728640,549755947136,6),(3066617298944,2199025483776,6),(962083326464,824635951616,6),(3060173250560,551903428608,6),(962076402560,412318958208,7),(3060173250560,2750926684160,6),(893363847208,824635949088,6),(2580201746467,2544768258080,7)]) (by decide +kernel) (bc z329 (bc z330 (bc z331 (bc z332 (bc z333 (bc z334 (bc z335 (bc z336 (bc z337 (bc z338 (bc z339 ball_nil))))))))))))
abbrev us4093:List Nat:=[qn34, qn36, qn37, qn38, qn26, qn20, qn11, qn21, qn22, qn23, qn4]
lemma z340 : V qn46 70866961024 us4093 6 := trC 0x9432491c69010c7044a428487c5 z3 (by decide +kernel)
lemma z341 : V 755923159202 549755816096 us4093 6 := trC 0x9431c92c69c14c75c49029082c5 z3 (by decide +kernel)
lemma z342 : V 2929178184192 2199025355264 us4093 6 := trC 0x9432c9246a418c78449c25c8545 z3 (by decide +kernel)
lemma z343 : V 2965677539978 758063825536 us4093 7 := trC 0x942a4b9089c524384c0c95469017ca9474c4 z58 (by decide +kernel)
lemma z344 : V 3204056254976 2611342346752 us4093 7 := trC 0x9429cba489852c35cc8c944624154a8473c4 z58 (by decide +kernel)
lemma z345 : V 2997897660968 2886220122656 us4093 7 := trC 0x94290ba489c52430cc8495460c154a8c75c4 z58 (by decide +kernel)
lemma z346 : V qn47 137439352928 us4093 7 := trC 0x94390c9c998618118a48730490298b5c8445 z155 (by decide +kernel)
lemma z347 : V qn47 206158829664 us4093 7 := trC 0x9459c298890b2c45c144714a4464833095cc z89 (by decide +kernel)
lemma z348 : V 3747929532544 1513976105088 us4093 7 := trC 0x942a4ba089852c38cc749446a017ca647344 z58 (by decide +kernel)
lemma z349 : V 962075337344 274880004736 us4093 6 := trC 0x9431c92469813473c49c24c8545 z3 (by decide +kernel)
lemma z350 : V 962081728640 549755947136 us4093 6 := trC 0x9431c92c69c14c75c4982348445 z3 (by decide +kernel)
lemma z351 : V 3212648320000 2886222416896 us4093 7 := trC 0x94c989a439c694b4488c25c594a407881584 z34 (by decide +kernel)
lemma z352 : V qn47 687195166816 us4093 7 := trC 0x9459029889cb18430748a2c62c34495cc z89 (by decide +kernel)
lemma z353 : V 3171836011136 964222255744 us4093 7 := trC 0x942a4b9889c524384c3c95469817ca3474c4 z58 (by decide +kernel)
lemma z354 : V 1512399054976 1099511761024 us4093 6 := trC 0x9431c92c6a01647744982348445 z3 (by decide +kernel)
lemma z355 : V 1030794547785 481038701120 us4093 7 := trC 0x94c9c990398624b5480c23c518a487304 z34 (by decide +kernel)
lemma z356 : V 3488318753792 2199291694080 us4093 6 := trC 0x9432c9286a418c7884a02748705 z3 (by decide +kernel)
lemma z357 : V 3765377903744 2416118912 us4093 8 := trC 0x9432c11c2284a0b74964a70ca4f8cd7ce8909874457c6408 z144 (by decide +kernel)
lemma z358 : V 15 9 [3,48,42] 3 := trC 0x820c1 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z359 : V 63 25 [3,48,42] 4 := prove_submatASV (Q:=25) (M:=63) (A:=[3,48,42]) (K:=4) (target:=25) (ngoal:=38) (m60:=511) (guard:=32) (binit:=32) (lanes:=[(15,4)]) (by decide +kernel) (bc z358 ball_nil) (by decide +kernel)
lemma z360 : V 219 81 qa8 4 := trC 0xc31851841c6 z359 (by decide +kernel)
lemma z361 : V 365 101 qa8 4 := trC 0xc3185144206202 z300 (by decide +kernel)
lemma z362 : V 63 53 qa8 4 := trC 0xc3141144046 z300 (by decide +kernel)
lemma z363 : V 504 112 qa8 4 := trC 0xc31011451841c2206 z359 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z364 : V 511 117 qa8 6 := prove_submatASV (Q:=117) (M:=511) (A:=qa8) (K:=6) (target:=117) (ngoal:=394) (m60:=qn0) (guard:=8521760) (binit:=8788065) (lanes:=[(219,5),(365,5),(63,5),(504,5)]) (by decide +kernel) (bc z360 (bc z361 (bc z362 (bc z363 ball_nil)))) (by decide +kernel)
lemma z365 : V 755923159202 618475292832 us4093 6 := trC 0x9441c52c69c74c85c99012c3 z364 (by decide +kernel)
lemma z366 : V 1755 1035 qa53 5 := trC 0x32410c5044282286 z264 (by decide +kernel)
lemma z367 : V 2925 269 qa53 5 := trC 0x32472410c52442c8202 z264 (by decide +kernel)
lemma z368 : V 365 269 qa52 4 := trC 0x2186081205183 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z369 : V 511 271 qa52 5 := prove_submatASV (Q:=271) (M:=511) (A:=qa52) (K:=5) (target:=271) (ngoal:=240) (m60:=qn0) (guard:=32) (binit:=32) (lanes:=[(365,5)]) (by decide +kernel) (bc z368 ball_nil) (by decide +kernel)
lemma z370 : V 511 271 qa53 5 := trC 0x0 z369 (by decide +kernel)
lemma z371 : V 3647 1039 qa53 5 := trC 0x821452472c8289 z369 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z372 : V 4095 1295 qa53 7 := prove_submatASV (Q:=1295) (M:=4095) (A:=qa53) (K:=7) (target:=1295) (ngoal:=2800) (m60:=qn1) (guard:=8521760) (binit:=8788065) (lanes:=[(1755,6),(2925,6),(511,6),(3647,6)]) (by decide +kernel) (bc z366 (bc z367 (bc z370 (bc z371 ball_nil)))) (by decide +kernel)
lemma z373 : V 3171836011136 414466441856 us4093 7 := trC 0x9419c7a4a9841c24c87cb345a4354984c3c6 z372 (by decide +kernel)
lemma z374 : V 11534699 10486120 qa20 4 := trC 0x2021431810c81895c5506544 z61 (by decide +kernel)
lemma z375 : V 13741 9640 qa20 4 := trC 0x2021c31410c80c9147345306284 z61 (by decide +kernel)
lemma z376 : V 29361052 8389528 qa20 4 := trC 0x2021c32415c85896070c55c6 z61 (by decide +kernel)
lemma z377 : V 3003 2488 qa54 4 := trC 0x1c21431010c80c91072c5246 z61 (by decide +kernel)
lemma z378 : V 3549 2520 qa54 4 := trC 0x1c21831010c81891072c52862c4 z61 (by decide +kernel)
lemma z379 : V 57582 49384 qa54 4 := trC 0x1c21431810c80c91473c5346384 z61 (by decide +kernel)
lemma z380 : V 61152 51424 qa54 4 := trC 0x1c21431812c82492873c5346384 z61 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z381 : V 65535 55800 qa54 7 := prove_submatASV (Q:=55800) (M:=65535) (A:=qa54) (K:=7) (target:=55800) (ngoal:=9735) (m60:=qn29) (guard:=8521760) (binit:=9054370) (lanes:=[(3003,5),(3549,5),(57582,5),(61152,5)]) (by decide +kernel) (bc z377 (bc z378 (bc z379 (bc z380 ball_nil)))) (by decide +kernel)
lemma z382 : V 507375 435688 qa20 7 := trC 0x20818620720534c34a30b30949040e44f48d z381 (by decide +kernel)
lemma z383 : V 30439357 8415160 qa20 7 := trC 0x2082062072455c45825036015cc50a60b50935030e60f60d z381 (by decide +kernel)
lemma z384 : V 53469 32925 qa21 4 := trC 0xc23c83893073c53063c4 z61 (by decide +kernel)
lemma z385 : V 3822 3214 qa21 4 := trC 0xc20c30c11492c5246284 z61 (by decide +kernel)
lemma z386 : V 57582 41102 qa21 4 := trC 0xc20c11891473c5386344 z61 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z387 : V 65535 44447 qa21 7 := prove_submatASV (Q:=44447) (M:=65535) (A:=qa21) (K:=7) (target:=44447) (ngoal:=21088) (m60:=qn41) (guard:=133152) (binit:=141474) (lanes:=[(53469,5),(3822,5),(57582,5)]) (by decide +kernel) (bc z384 (bc z385 (bc z386 ball_nil))) (by decide +kernel)
lemma z388 : V 16236000 10921440 qa20 7 := trC 0x2041c31821413483072c62855d058f54e50d48c44b40a5c9 z387 (by decide +kernel)
lemma z389 : V 28340091 10512248 qa20 7 := trC 0x2041431822412082472465d050f54e60d54c54a509 z387 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z390 : V 4095 700 [7,448,3584,585,1170,2340] 7 := prove_submatASV (Q:=700) (M:=4095) (A:=[7,448,3584,585,1170,2340]) (K:=7) (target:=700) (ngoal:=3395) (m60:=qn1) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z391 : V 23790294 2228944 qa20 7 := trC 0x18404140754a1c508244858b5464434c960c z390 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z392 : V qn5 10938360 qa20 10 := prove_submatASV (Q:=10938360) (M:=qn5) (A:=qa20) (K:=10) (target:=10938360) (ngoal:=22616071) (m60:=qn43) (guard:=qn33) (binit:=151907130300773) (lanes:=[(11534699,5),(13741,5),(29361052,5),(507375,8),(30439357,8),(16236000,8),(28340091,8),(23790294,8)]) (by decide +kernel) (bc z374 (bc z375 (bc z376 (bc z382 (bc z383 (bc z388 (bc z389 (bc z391 ball_nil)))))))) (by decide +kernel)
lemma z393 : V 3275997756139 3231965387488 us4093 10 := trC 0x9492481862472ca9049032c5a588577957d68d998e3cd3cb98c44f9d37d29d04d1a54 z392 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4093 : root 4093 := extension 4093 6 us4093 (fun w:Nat=>if w=63 then qn34 else if w=258048 then qn36 else if w=16515072 then qn37 else if w=qn14 then qn38 else if w=qn10 then qn26 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(qn46,70866961024,6),(755923159202,549755816096,6),(2929178184192,2199025355264,6),(2965677539978,758063825536,7),(3204056254976,2611342346752,7),(2997897660968,2886220122656,7),(qn47,137439352928,7),(qn47,206158829664,7),(3747929532544,1513976105088,7),(962075337344,274880004736,6),(962081728640,549755947136,6),(3212648320000,2886222416896,7),(qn47,687195166816,7),(3171836011136,964222255744,7),(1512399054976,1099511761024,6),(1030794547785,481038701120,7),(3488318753792,2199291694080,6),(3765377903744,2416118912,8),(755923159202,618475292832,6),(3171836011136,414466441856,7),(3275997756139,3231965387488,10)]) (by decide +kernel) (bc z340 (bc z341 (bc z342 (bc z343 (bc z344 (bc z345 (bc z346 (bc z347 (bc z348 (bc z349 (bc z350 (bc z351 (bc z352 (bc z353 (bc z354 (bc z355 (bc z356 (bc z357 (bc z365 (bc z373 (bc z393 ball_nil))))))))))))))))))))))
abbrev us4094:List Nat:=[qn35, qn36, qn37, qn38, qn26, qn20, qn11, qn21, qn22, qn23, qn4]
lemma z394 : V 2879790776378 2153775152 us4094 8 := trC 0x9070c804604a109a4c84d7cb8cf88e9c25434c15c5584 z160 (by decide +kernel)
lemma z395 : V qn46 70866961024 us4094 6 := trC 0x9020c3901a488497c7945246a44 z118 (by decide +kernel)
lemma z396 : V 2420214072206 208305914496 us4094 7 := trC 0x903902901a4b80a84c7c99477c6808805 z52 (by decide +kernel)
lemma z397 : V 2854014681122 551903297568 us4094 6 := trC 0x9060459049c34c25c1a497c88c7 z29 (by decide +kernel)
lemma z398 : V 2860458704936 2199025352736 us4094 6 := trC 0x9060c5904a438428c19c95485c7 z29 (by decide +kernel)
lemma z399 : V qn46 2269890216576 us4094 6 := trC 0x903949a460c12478447c5 z10 (by decide +kernel)
lemma z400 : V 2854014681122 2750926553120 us4094 6 := trC 0x9039c9a46a415c78c44c87c5 z3 (by decide +kernel)
lemma z401 : V 755917915022 206160528000 us4094 7 := trC 0x9039029049019cb50a4cc549947546505 z52 (by decide +kernel)
lemma z402 : V 2862606712874 2819648127008 us4094 7 := trC 0x9010470ca1449c24c854b5c5a437c984c8c6 z372 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4094 : root 4094 := extension 4094 6 us4094 (fun w:Nat=>if w=4032 then qn35 else if w=258048 then qn36 else if w=16515072 then qn37 else if w=qn14 then qn38 else if w=qn10 then qn26 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2879790776378,2153775152,8),(qn46,70866961024,6),(2420214072206,208305914496,7),(2854014681122,551903297568,6),(2860458704936,2199025352736,6),(qn46,2269890216576,6),(2854014681122,2750926553120,6),(755917915022,206160528000,7),(2862606712874,2819648127008,7)]) (by decide +kernel) (bc z394 (bc z395 (bc z396 (bc z397 (bc z398 (bc z399 (bc z400 (bc z401 (bc z402 ball_nil))))))))))
abbrev us4095:List Nat:=[63,4032,258048,16515072, qn14, qn10, qn15, qn8, qn16, qn17, qn18, qn7]
lemma z403 : V 3436812902400 137707585536 us4095 6 := trC 0xa43a01942749707648446404345 z125 (by decide +kernel)
lemma z404 : V qn32 277025392768 us4095 6 := trC 0xa439419828c97c78082c68048c5 z125 (by decide +kernel)
lemma z405 : V qn39 2199297982464 us4095 6 := trC 0x9c3a01a426c97077485465845c5 z125 (by decide +kernel)
lemma z406 : V 2931326361600 2888367734784 us4095 7 := trC 0x9443414c77ca9c53c254884ba464435c98cc z390 (by decide +kernel)
lemma z407 : V 755917172736 137441316864 us4095 6 := trC 0x9c39019423c93073485464844c5 z125 (by decide +kernel)
lemma z408 : V qn19 549755949088 us4095 6 := trC 0x903a419c2a491470c83064443c5 z125 (by decide +kernel)
lemma z409 : V 488552530368 277025390784 us4095 6 := trC 0x9039419827897c78087c6804785 z125 (by decide +kernel)
lemma z410 : V 3368076443697 68987912240 us4095 6 := trC 0xa43a01902749707608104a05 z125 (by decide +kernel)
lemma z411 : V qn44 2407329431584 us4095 7 := trC 0x90478748a9457c84cba46a438c95cc z390 (by decide +kernel)
lemma z412 : V 45 12 qa69 3 := trC 0x1410c2144 z121 (by decide +kernel)
lemma z413 : V 54 20 qa69 3 := trC 0x141102104 z121 (by decide +kernel)
lemma z414 : V 54 34 [56,9,18,36] 3 := trC 0x81143104 z121 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z415 : V 63 43 [56,9,18,36] 4 := prove_submatASV (Q:=43) (M:=63) (A:=[56,9,18,36]) (K:=4) (target:=43) (ngoal:=20) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(54,4)]) (by decide +kernel) (bc z414 ball_nil) (by decide +kernel)
lemma z416 : V 504 344 qa69 4 := trC 0x1431020c12061c5184 z415 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z417 : V 511 348 qa69 6 := prove_submatASV (Q:=348) (M:=511) (A:=qa69) (K:=6) (target:=348) (ngoal:=163) (m60:=qn0) (guard:=133152) (binit:=137378) (lanes:=[(45,4),(54,4),(504,5)]) (by decide +kernel) (bc z412 (bc z413 (bc z416 ball_nil))) (by decide +kernel)
lemma z418 : V 2405181829155 206158565408 us4095 6 := trC 0xa46945904a43449348307 z417 (by decide +kernel)
lemma z419 : V qn39 2749053796352 us4095 6 := trC 0xa06a459c47037426c15895c8547 z417 (by decide +kernel)
lemma z420 : V qn32 2476048648320 us4095 6 := trC 0x946985a447c38028c11c92c7 z417 (by decide +kernel)
lemma z421 : V qn19 qn31 us4095 6 := trC 0xa469c5904a439024493c8307 z417 (by decide +kernel)
lemma z422 : V 51 18 qa70 3 := trC 0x103144 z121 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z423 : V 63 18 qa70 4 := prove_submatASV (Q:=18) (M:=63) (A:=qa70) (K:=4) (target:=18) (ngoal:=45) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(51,4)]) (by decide +kernel) (bc z422 ball_nil) (by decide +kernel)
lemma z424 : V 1563 514 qa55 4 := trC 0x104286103245 z423 (by decide +kernel)
lemma z425 : V 2885 516 qa55 4 := trC 0x822042c6183245 z423 (by decide +kernel)
lemma z426 : V 219 66 qa12 4 := trC 0x1041c6103185 z423 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z427 : V 63 26 qa70 3 := prove_submatASV (Q:=26) (M:=63) (A:=qa70) (K:=3) (target:=26) (ngoal:=37) (m60:=511) (guard:=32) (binit:=31) (lanes:=[(51,4)]) (by decide +kernel) (bc z422 ball_nil) (by decide +kernel)
lemma z428 : V 365 100 qa12 3 := trC 0xc31850c2144206 z427 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z429 : V 511 102 qa12 5 := prove_submatASV (Q:=102) (M:=511) (A:=qa12) (K:=5) (target:=102) (ngoal:=409) (m60:=qn0) (guard:=2080) (binit:=2144) (lanes:=[(219,5),(365,4)]) (by decide +kernel) (bc z426 (bc z428 ball_nil)) (by decide +kernel)
lemma z430 : V 3647 550 qa55 5 := trC 0x2472882c9 z429 (by decide +kernel)
lemma z431 : V 4039 646 qa55 5 := trC 0x821842051c62472c8289 z429 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z432 : V 4095 678 qa55 7 := prove_submatASV (Q:=678) (M:=4095) (A:=qa55) (K:=7) (target:=678) (ngoal:=3417) (m60:=qn6) (guard:=8521760) (binit:=8788130) (lanes:=[(1563,5),(2885,5),(3647,6),(4039,6)]) (by decide +kernel) (bc z424 (bc z425 (bc z430 (bc z431 ball_nil)))) (by decide +kernel)
lemma z433 : V 2931326361600 2750928781312 us4095 7 := trC 0x9413444c77ca9c23c554884ba434465c98cc z432 (by decide +kernel)
lemma z434 : V qn44 qn42 us4095 7 := trC 0x9410444c77ca90294548878ba435c98cc z432 (by decide +kernel)
lemma z435 : V 20485 4100 qa34 3 := trC 0x82303384 z121 (by decide +kernel)
lemma z436 : V 325 68 qa12 3 := trC 0x82183204 z121 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z437 : V 511 116 qa12 5 := prove_submatASV (Q:=116) (M:=511) (A:=qa12) (K:=5) (target:=116) (ngoal:=395) (m60:=qn0) (guard:=32) (binit:=33) (lanes:=[(325,4)]) (by decide +kernel) (bc z436 ball_nil) (by decide +kernel)
lemma z438 : V 28791 4196 qa34 5 := trC 0x348307389145144306 z437 (by decide +kernel)
lemma z439 : V 36873 4104 qa34 3 := trC 0xc23033c4 z121 (by decide +kernel)
lemma z440 : V 170 40 qa34 3 := trC 0x410c21431c4 z121 (by decide +kernel)
lemma z441 : V 238 108 qa34 4 := trC 0x430c20c11c5184 z415 (by decide +kernel)
lemma z442 : V 3549 332 qa76 5 := trC 0xc21041c51862072c8289 z429 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z443 : V 4095 332 qa76 6 := prove_submatASV (Q:=332) (M:=4095) (A:=qa76) (K:=6) (target:=332) (ngoal:=3763) (m60:=4294967295) (guard:=32) (binit:=32) (lanes:=[(3549,6)]) (by decide +kernel) (bc z442 ball_nil) (by decide +kernel)
lemma z444 : V 65295 5132 qa34 6 := trC 0x2462052c828734a3093cc38b z443 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z445 : V 65535 5228 qa34 8 := prove_submatASV (Q:=5228) (M:=65535) (A:=qa34) (K:=8) (target:=5228) (ngoal:=60307) (m60:=qn29) (guard:=qn4) (binit:=36030269604) (lanes:=[(20485,4),(28791,6),(36873,4),(170,4),(238,5),(65295,7)]) (by decide +kernel) (bc z435 (bc z438 (bc z439 (bc z440 (bc z441 (bc z444 ball_nil)))))) (by decide +kernel)
lemma z446 : V 4048994959360 3300957093888 us4095 8 := trC 0x9c2941a44a036ca64974c70b84e7cd8d088f5464c55c8587 z445 (by decide +kernel)
lemma z447 : V 3560309784627 1170647023664 us4095 8 := trC 0xa42941904a0374a64960c70b8ce7cd79088fa45948a47 z445 (by decide +kernel)
lemma z448 : V 4039 1285 qa77 5 := trC 0x1821c12032482872c92452842c6 z437 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z449 : V 4095 1325 qa77 6 := prove_submatASV (Q:=1325) (M:=4095) (A:=qa77) (K:=6) (target:=1325) (ngoal:=2770) (m60:=qn1) (guard:=32) (binit:=32) (lanes:=[(4039,6)]) (by decide +kernel) (bc z448 ball_nil) (by decide +kernel)
lemma z450 : V 489328 148816 qa44 6 := trC 0x34814224544b30724120440a38930344648c z449 (by decide +kernel)
lemma z451 : V 975086 147660 qa44 6 := trC 0x34814544b3c70c13444ca3893c648c z449 (by decide +kernel)
lemma z452 : V 61166 9420 qa45 6 := trC 0x24814534b2c70c12443ca3492c638c z449 (by decide +kernel)
lemma z453 : V 30576 9296 qa45 5 := trC 0x202241283308347389144346 z437 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z454 : V 65535 9436 qa45 7 := prove_submatASV (Q:=9436) (M:=65535) (A:=qa45) (K:=7) (target:=9436) (ngoal:=56099) (m60:=qn24) (guard:=2080) (binit:=2144) (lanes:=[(61166,7),(30576,6)]) (by decide +kernel) (bc z452 (bc z453 ball_nil)) (by decide +kernel)
lemma z455 : V 1044735 147676 qa44 7 := trC 0x3093cc34a38b40d4d044e48f z454 (by decide +kernel)
lemma z456 : V 60942 9228 qa45 5 := trC 0x2c22412833c83473890c52c4286 z437 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z457 : V 65535 9308 qa45 7 := prove_submatASV (Q:=9308) (M:=65535) (A:=qa45) (K:=7) (target:=9308) (ngoal:=56227) (m60:=qn29) (guard:=2080) (binit:=2145) (lanes:=[(30576,6),(60942,6)]) (by decide +kernel) (bc z453 (bc z456 ball_nil)) (by decide +kernel)
lemma z458 : V 1048335 148748 qa44 7 := trC 0x3093cc34a38b40d4d044e48f4054c8446487 z457 (by decide +kernel)
lemma z459 : V 1048560 148944 qa44 7 := trC 0x3c930c34a38b4cd41044e48f4c14044424831c5 z454 (by decide +kernel)
def tc460:TreeB:=(.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (768944,6,[176,2816,69904,559232,720896])) (.leaf (6576,3,[176,2176,2304,4368]))) (.branch 120 (.leaf (39353,6,[9,32,176,2304,4369])) (.leaf (39353,6,[9,32,176,2304,34952])))) (.branch 240 (.branch 200 (.leaf (417792,3,[139264,393216])) (.leaf (766139,6,[11,176,139298,725009]))) (.branch 280 (.leaf (768944,6,[176,2816,139808,755840])) (.branch 320 (.leaf (33035,4,[11,257,258])) (.leaf (6920,4,[520,2056,2816])))))) (.branch 560 (.branch 440 (.branch 400 (.leaf (53261,3,[13,4097,32776])) (.leaf (489216,6,[1792,69888,279552,458752]))) (.branch 480 (.leaf (37048,3,[32,176,4120,32904])) (.branch 520 (.leaf (688304,3,[176,164000,557184,655376])) (.leaf (659632,3,[176,4112,135216,655488]))))) (.branch 640 (.branch 600 (.leaf (974862,5,[139266,139278,278532,917504])) (.leaf (39865,6,[176,544,553,2816,34952]))) (.branch 680 (.leaf (6576,3,[176,2176,2336,4368])) (.branch 720 (.leaf (32953,3,[17,41,176,32904])) (.leaf (487536,5,[112,139296,208944,458752])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc460:treeOK qn0 148956 tc460=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z460 : V qn0 148956 qa44 9 := prove_submatASVX (Q:=148956) (M:=qn0) (A:=qa44) (K:=9) (target:=148956) (ngoal:=899619) (m60:=qn27) (guard:=545392672) (binit:=562436258) (lanes:=[(489328,7),(975086,7),(1044735,8),(1048335,8),(1048560,8)]) (speedPick (marker5 tc460) oc460) (by decide +kernel) (bc z450 (bc z451 (bc z455 (bc z458 (bc z459 ball_nil))))) (by decide +kernel)
lemma z461 : V 3559467724851 1101663768624 us4095 9 := trC 0x94e4ca9467d290d489905791a509445cc7c88d4a0f90358b787893 z460 (by decide +kernel)
lemma z462 : V 855309 1292 qa29 4 := trC 0x4044c74814854080822062c9283 z201 (by decide +kernel)
lemma z463 : V 921102 1548 qa29 4 := trC 0x4444c74810454480822462c9283 z201 (by decide +kernel)
lemma z464 : V 1911 84 qa78 3 := trC 0x245208282284007081249 z198 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z465 : V 4095 220 qa78 4 := prove_submatASV (Q:=220) (M:=4095) (A:=qa78) (K:=4) (target:=220) (ngoal:=3875) (m60:=qn6) (guard:=32) (binit:=32) (lanes:=[(1911,4)]) (by decide +kernel) (bc z464 ball_nil) (by decide +kernel)
lemma z466 : V 61695 220 qa56 4 := trC 0x34a30938b3cc z465 (by decide +kernel)
lemma z467 : V 56589 1292 qa56 4 := trC 0x3043c73813853080822062c9283 z201 (by decide +kernel)
lemma z468 : V 61152 1728 qa56 4 := trC 0x3443c73811453c22462c9283 z201 (by decide +kernel)
lemma z469 : V 48059 920 qa56 6 := trC 0x3423431412443063072083ca3cb z236 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z470 : V 65535 2012 qa56 7 := prove_submatASV (Q:=2012) (M:=65535) (A:=qa56) (K:=7) (target:=2012) (ngoal:=63523) (m60:=18446744073709551615) (guard:=8521760) (binit:=8530082) (lanes:=[(61695,5),(56589,5),(61152,5),(48059,7)]) (by decide +kernel) (bc z466 (bc z467 (bc z468 (bc z469 ball_nil)))) (by decide +kernel)
lemma z471 : V 987135 2012 qa29 7 := trC 0x44e40d4d048f z470 (by decide +kernel)
lemma z472 : V 723899 920 qa29 6 := trC 0x4424431412444064072084ca4cb z236 (by decide +kernel)
lemma z473 : V 908557 17676 qa29 6 := trC 0x4063050072084ca3c90cb482381 z203 (by decide +kernel)
lemma z474 : V 978446 17932 qa29 6 := trC 0x4463450472484ca3c90cb482381 z203 (by decide +kernel)
lemma z475 : V 978656 18112 qa29 6 := trC 0x4463454472484ca3c94cb4823814434c4 z203 (by decide +kernel)
def tc476:TreeB:=(.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (262261,3,[5,17,112,262212])) (.leaf (327796,3,[32,112,65556,262212]))) (.branch 120 (.leaf (262261,3,[17,37,112,262212])) (.leaf (344176,3,[32,112,81936,278592])))) (.branch 240 (.branch 200 (.leaf (262261,4,[5,17,32,112])) (.leaf (2570,3,[2056,2560]))) (.branch 280 (.leaf (592281,5,[9,153,2304,526472])) (.branch 320 (.leaf (2720,3,[2176,2560])) (.leaf (2313,3,[2056,2304])))))) (.branch 560 (.branch 440 (.branch 400 (.leaf (592569,6,[9,176,2560,68113,526472])) (.leaf (282736,3,[112,4112,20512,278592]))) (.branch 480 (.leaf (974862,4,[14,57344,139266,557064])) (.branch 520 (.leaf (723888,5,[176,2816,526464,658080])) (.leaf (1044720,5,[240,61440,139296,557184,835776]))))) (.branch 640 (.branch 600 (.leaf (2992,4,[544,2176,2816])) (.leaf (723899,6,[11,176,2816,133922,526472]))) (.branch 680 (.leaf (2313,3,[257,2304])) (.branch 720 (.leaf (592698,6,[10,48,554,2816,526344])) (.leaf (311528,4,[40,224,32904,49192,278592])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc476:treeOK qn0 18396 tc476=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z476 : V qn0 18396 qa29 9 := prove_submatASVX (Q:=18396) (M:=qn0) (A:=qa29) (K:=9) (target:=18396) (ngoal:=1030179) (m60:=qn27) (guard:=qn7) (binit:=2373548906788) (lanes:=[(855309,5),(921102,5),(987135,8),(723899,7),(908557,7),(978446,7),(978656,7)]) (speedPick (marker5 tc476) oc476) (by decide +kernel) (bc z462 (bc z463 (bc z471 (bc z472 (bc z473 (bc z474 (bc z475 ball_nil))))))) (by decide +kernel)
lemma z477 : V 3917981651001 275189808 us4095 9 := trC 0x9d26ce0c23c654a91160d605489a547507449c85cca1370f60390758b z476 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4095 : root 4095 := extension 4095 6 us4095 (fun w:Nat=>if w=qn20 then qn15 else if w=qn11 then qn8 else if w=qn21 then qn16 else if w=qn22 then qn17 else if w=qn23 then qn18 else if w=qn4 then qn7 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(3436812902400,137707585536,6),(qn32,277025392768,6),(qn39,2199297982464,6),(2931326361600,2888367734784,7),(755917172736,137441316864,6),(qn19,549755949088,6),(488552530368,277025390784,6),(3368076443697,68987912240,6),(qn44,2407329431584,7),(2405181829155,206158565408,6),(qn39,2749053796352,6),(qn32,2476048648320,6),(qn19, qn31,6),(2931326361600,2750928781312,7),(qn44, qn42,7),(4048994959360,3300957093888,8),(3560309784627,1170647023664,8),(3559467724851,1101663768624,9),(3917981651001,275189808,9)]) (by decide +kernel) (bc z403 (bc z404 (bc z405 (bc z406 (bc z407 (bc z408 (bc z409 (bc z410 (bc z411 (bc z418 (bc z419 (bc z420 (bc z421 (bc z433 (bc z434 (bc z446 (bc z447 (bc z461 (bc z477 ball_nil))))))))))))))))))))
lemma z478 : V 195 129 qa41 3 := trC 0x1c21811c4183 z7 (by decide +kernel)
lemma z479 : V 390 132 qa41 3 := trC 0x1c22011c4 z7 (by decide +kernel)
lemma z480 : V 432 160 qa41 3 := trC 0x1c2201104143 z7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z481 : V 511 165 qa41 7 := prove_submatASV (Q:=165) (M:=511) (A:=qa41) (K:=7) (target:=165) (ngoal:=346) (m60:=qn0) (guard:=133152) (binit:=145635) (lanes:=[(195,4),(390,4),(432,4)]) (by decide +kernel) (bc z478 (bc z479 (bc z480 ball_nil))) (by decide +kernel)
lemma z482 : V 20724842496 2420375552 (inpA 3935) 7 := trC 0x7c87878896456047064c2481583 z481 (by decide +kernel)
lemma sol3935 : root 3935 := killP (Ms:=20724842496) (Ks:=7) (by decide +kernel) z482
lemma z483 : V 2827 2312 qa71 3 := trC 0xc20c10c32c5244206 z50 (by decide +kernel)
lemma z484 : V 3341 2312 qa71 3 := trC 0xc20812c5284206 z50 (by decide +kernel)
lemma z485 : V 238 200 qa71 3 := trC 0xc20c11c5144186 z50 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z486 : V 4095 2520 qa71 6 := prove_submatASV (Q:=2520) (M:=4095) (A:=qa71) (K:=6) (target:=2520) (ngoal:=1575) (m60:=qn1) (guard:=133152) (binit:=141474) (lanes:=[(2827,4),(3341,4),(238,4)]) (by decide +kernel) (bc z483 (bc z484 (bc z485 ball_nil))) (by decide +kernel)
lemma z487 : V 30653 18224 qa35 6 := trC 0x10408210338c30a34b349308306347305 z486 (by decide +kernel)
lemma z488 : V 18874386 2097168 qa35 3 := trC 0x102101604543 z7 (by decide +kernel)
lemma z489 : V 844825 312336 qa35 6 := trC 0x1034c93860c14873443423c8285 z10 (by decide +kernel)
lemma z490 : V 31458270 2098000 qa35 7 := trC 0x10310210160b58a5cc5495871c6548585 z52 (by decide +kernel)
lemma z491 : V 984030 262992 qa35 7 := trC 0x1031021041014cb44a40c4894471c6448485 z52 (by decide +kernel)
lemma z492 : V 754423 33392 qa35 7 := trC 0x1031021044cb44a40c3c94471c6448445 z52 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z493 : V qn5 2410352 qa35 11 := prove_submatASV (Q:=2410352) (M:=qn5) (A:=qa35) (K:=11) (target:=2410352) (ngoal:=31144079) (m60:=qn43) (guard:=qn4) (binit:=38177491428) (lanes:=[(30653,7),(18874386,4),(844825,7),(31458270,8),(984030,8),(754423,8)]) (by decide +kernel) (bc z487 (bc z488 (bc z489 (bc z490 (bc z491 (bc z492 ball_nil)))))) (by decide +kernel)
lemma z494 : V 50478382063 2149980896 (inpA 2046) 11 := trC 0x1458d95d444f2ca81751250d2088585533ce2c97d68513cc3c77957d078b7c6 z493 (by decide +kernel)
lemma sol2046 : root 2046 := killP (Ms:=50478382063) (Ks:=11) (by decide +kernel) z494
lemma z495 : V 325 68 qa42 3 := trC 0x202181084183 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z496 : V 511 84 qa42 7 := prove_submatASV (Q:=84) (M:=511) (A:=qa42) (K:=7) (target:=84) (ngoal:=427) (m60:=262143) (guard:=32) (binit:=35) (lanes:=[(325,4)]) (by decide +kernel) (bc z495 ball_nil) (by decide +kernel)
lemma z497 : V qn9 2149711872 (inpA 2015) 7 := trC 0x8c98487c74433c23415c65454c4 z496 (by decide +kernel)
lemma sol2015 : root 2015 := killP (Ms:=qn9) (Ks:=7) (by decide +kernel) z497
lemma z498 : V qn9 2149711872 (inpA 2039) 7 := trC 0x5c94c85474433423c18c67c5844 z496 (by decide +kernel)
lemma sol2039 : root 2039 := killP (Ms:=qn9) (Ks:=7) (by decide +kernel) z498
lemma z499 : V qn9 2149711872 (inpA 3579) 7 := trC 0x3c93484475434c25c18467c58c4 z496 (by decide +kernel)
lemma sol3579 : root 3579 := killP (Ms:=qn9) (Ks:=7) (by decide +kernel) z499
lemma z500 : V 45108166698 2149580832 (inpA 3582) 7 := trC 0xc90481475434c25c18467c58c4 z496 (by decide +kernel)
lemma sol3582 : root 3582 := killP (Ms:=45108166698) (Ks:=7) (by decide +kernel) z500
lemma z501 : V 37590138915 2147745824 (inpA 3999) 7 := trC 0x7898c87c74835c24c14c64c55c4 z496 (by decide +kernel)
lemma sol3999 : root 3999 := killP (Ms:=37590138915) (Ks:=7) (by decide +kernel) z501
lemma z502 : V qn9 2149711872 (inpA 3959) 7 := trC 0x4c95c85477c38c28413464453c4 z496 (by decide +kernel)
lemma sol3959 : root 3959 := killP (Ms:=qn9) (Ks:=7) (by decide +kernel) z502
lemma z503 : V qn9 2149711872 (inpA 3551) 7 := trC 0x8498c87c75435c24c13c6445344 z496 (by decide +kernel)
lemma sol3551 : root 3551 := killP (Ms:=qn9) (Ks:=7) (by decide +kernel) z503
lemma z504 : V 61152 9408 qa22 6 := trC 0x2431413422c91c73c82863c4385 z125 (by decide +kernel)
lemma z505 : V 60942 9228 qa22 6 := trC 0x2430413422c90c73c8286244385 z125 (by decide +kernel)
lemma z506 : V 48048 8592 qa22 6 := trC 0x2431413422c91c73c82c6104305 z125 (by decide +kernel)
lemma z507 : V 45243 8344 qa22 6 := trC 0x431413421491073080c63043c5 z125 (by decide +kernel)
lemma z508 : V 30471 9476 qa22 6 := trC 0x43241342249247308346284385 z125 (by decide +kernel)
lemma z509 : V 28791 8276 qa22 6 := trC 0x43141342149107308346104385 z125 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z510 : V 65535 9692 qa22 9 := prove_submatASV (Q:=9692) (M:=65535) (A:=qa22) (K:=9) (target:=9692) (ngoal:=55843) (m60:=18446744073709551615) (guard:=qn4) (binit:=37086701730) (lanes:=[(61152,7),(60942,7),(48048,7),(45243,7),(30471,7),(28791,7)]) (by decide +kernel) (bc z504 (bc z505 (bc z506 (bc z507 (bc z508 (bc z509 ball_nil)))))) (by decide +kernel)
lemma z511 : V 54774411315 2152140848 (inpA 3967) 9 := trC 0x4ca3467ce48930578d7c45cc4488d078358b40788f z510 (by decide +kernel)
lemma sol3967 : root 3967 := killP (Ms:=54774411315) (Ks:=9) (by decide +kernel) z511
lemma z512 : V 37590138915 2147745824 (inpA 4030) 7 := trC 0x90481474834c25c17867c58c4 z496 (by decide +kernel)
lemma sol4030 : root 4030 := killP (Ms:=37590138915) (Ks:=7) (by decide +kernel) z512
lemma z513 : V qn9 2149711872 (inpA 3963) 7 := trC 0x3493c84477c38428c14c65455c4 z496 (by decide +kernel)
lemma sol3963 : root 3963 := killP (Ms:=qn9) (Ks:=7) (by decide +kernel) z513
lemma z514 : V 45108166698 2149580832 (inpA 3966) 7 := trC 0x490c81477c38428c14c65455c4 z496 (by decide +kernel)
lemma sol3966 : root 3966 := killP (Ms:=45108166698) (Ks:=7) (by decide +kernel) z514
lemma z515 : V 460663 1876 qa57 6 := trC 0x24444244314120c40a14b109148486447445 z486 (by decide +kernel)
lemma z516 : V 3003 920 qa57 6 := trC 0x2432c92c60410c70442c2 z10 (by decide +kernel)
lemma z517 : V 978446 17932 qa57 7 := trC 0x2434423444412cb4ca3cc3493c74863884c5 z52 (by decide +kernel)
lemma z518 : V 978656 18112 qa57 7 := trC 0x2434423441412cb4ca3cc1c93c74863883c5 z52 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z519 : V qn0 18396 qa57 10 := prove_submatASV (Q:=18396) (M:=qn0) (A:=qa57) (K:=10) (target:=18396) (ngoal:=1030179) (m60:=qn27) (guard:=8521760) (binit:=9054435) (lanes:=[(460663,7),(3003,7),(978446,8),(978656,8)]) (by decide +kernel) (bc z515 (bc z516 (bc z517 (bc z518 ball_nil)))) (by decide +kernel)
lemma z520 : V 62174761017 275189808 (inpA 3575) 10 := trC 0x54a8526ce0c23c648979160d6055cc8d475074484858b89370f603787 z519 (by decide +kernel)
lemma sol3575 : root 3575 := killP (Ms:=62174761017) (Ks:=10) (by decide +kernel) z520
lemma z521 : V 1799 260 qa3 4 := trC 0x284246202205 z26 (by decide +kernel)
lemma z522 : V 1360 320 qa3 3 := trC 0x282201184103 z0 (by decide +kernel)
lemma z523 : V 1911 356 qa3 6 := trC 0x283289186281287104242248285 z3 (by decide +kernel)
lemma z524 : V 3549 332 qa3 6 := trC 0x2831892861811071042c2 z3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z525 : V 4095 364 qa3 8 := prove_submatASV (Q:=364) (M:=4095) (A:=qa3) (K:=8) (target:=364) (ngoal:=3731) (m60:=qn6) (guard:=8521760) (binit:=8788259) (lanes:=[(1799,5),(1360,4),(1911,7),(3549,7)]) (by decide +kernel) (bc z521 (bc z522 (bc z523 (bc z524 ball_nil)))) (by decide +kernel)
lemma z526 : V 62292467712 2153971712 (inpA 3039) 8 := trC 0x88b84a8cc7c94033c24443415875465c84c5 z525 (by decide +kernel)
lemma sol3039 : root 3039 := killP (Ms:=62292467712) (Ks:=8) (by decide +kernel) z526
lemma z527 : V 12336 8208 qa46 3 := trC 0x102141304343 z7 (by decide +kernel)
lemma z528 : V 2457 408 qa46 4 := trC 0x1020062041c12052c3 z17 (by decide +kernel)
lemma z529 : V 48059 8600 qa46 7 := trC 0x10430a20714534b3083063033cc3c9 z273 (by decide +kernel)
lemma z530 : V 65520 9616 qa46 7 := trC 0x10418114a1c730538234b3c820634320c z273 (by decide +kernel)
lemma z531 : V 3549 1432 qa46 6 := trC 0x1021831c11890c70c52862c4 z44 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z532 : V 65535 9624 qa46 9 := prove_submatASV (Q:=9624) (M:=65535) (A:=qa46) (K:=9) (target:=9624) (ngoal:=55911) (m60:=qn29) (guard:=545392672) (binit:=579213605) (lanes:=[(12336,4),(2457,5),(48059,8),(65520,8),(3549,7)]) (by decide +kernel) (bc z527 (bc z528 (bc z529 (bc z530 (bc z531 ball_nil))))) (by decide +kernel)
lemma z533 : V 46182346795 2149978144 (inpA 4027) 9 := trC 0x3053c73464480c334478d84f7ce8d048954b4ca5cc z532 (by decide +kernel)
lemma sol4027 : root 4027 := killP (Ms:=46182346795) (Ks:=9) (by decide +kernel) z533
lemma z534 : V 327690 65544 qa10 3 := trC 0xc20c1484403 z7 (by decide +kernel)
lemma z535 : V 984030 65944 qa10 7 := trC 0x8104a10748544240b4c82064c348c449 z273 (by decide +kernel)
lemma z536 : V 913275 74041 qa10 8 := trC 0xc304110434b2c938c34a48f40d4d04ce4874854c8 z63 (by decide +kernel)
lemma z537 : V 238 108 qa2 4 := trC 0x820861810851c3 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z538 : V 4095 1149 qa2 7 := prove_submatASV (Q:=1149) (M:=4095) (A:=qa2) (K:=7) (target:=1149) (ngoal:=2946) (m60:=qn6) (guard:=32) (binit:=34) (lanes:=[(238,5)]) (by decide +kernel) (bc z537 ball_nil) (by decide +kernel)
lemma z539 : V 30653 8633 qa10 7 := trC 0xc30c210434b30a38c3493471c6308305 z538 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z540 : V qn0 74169 qa10 10 := prove_submatASV (Q:=74169) (M:=qn0) (A:=qa10) (K:=10) (target:=74169) (ngoal:=974406) (m60:=qn25) (guard:=8521760) (binit:=9050278) (lanes:=[(327690,4),(984030,8),(913275,9),(30653,8)]) (by decide +kernel) (bc z534 (bc z535 (bc z536 (bc z539 ball_nil)))) (by decide +kernel)
lemma z541 : V 64356331520 2422673408 (inpA 3067) 10 := trC 0x4043c334244530170e6cd64c74f60b8938527d18d47905895488c75ca886 z540 (by decide +kernel)
lemma sol3067 : root 3067 := killP (Ms:=64356331520) (Ks:=10) (by decide +kernel) z541
lemma z542 : V 30576 9296 qa26 6 := trC 0x244141347206103309285342388 z283 (by decide +kernel)
lemma z543 : V 60942 9228 qa26 6 := trC 0x2440413472c62433c9285242388 z283 (by decide +kernel)
lemma z544 : V 61152 9408 qa26 6 := trC 0x2441413472c61c33c9285342388 z283 (by decide +kernel)
lemma z545 : V 45243 8344 qa26 6 := trC 0x431413421491073080c63043c5 z125 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z546 : V 65535 9436 qa26 9 := prove_submatASV (Q:=9436) (M:=65535) (A:=qa26) (K:=9) (target:=9436) (ngoal:=56099) (m60:=qn24) (guard:=8521760) (binit:=9054370) (lanes:=[(30576,7),(60942,7),(61152,7),(45243,7)]) (by decide +kernel) (bc z542 (bc z543 (bc z544 (bc z545 ball_nil)))) (by decide +kernel)
lemma z547 : V 55616679987 2416119856 (inpA 3951) 9 := trC 0x64a3467ce60930578d74c7c44488d070b78340788f z546 (by decide +kernel)
lemma sol3951 : root 3951 := killP (Ms:=55616679987) (Ks:=9) (by decide +kernel) z547
lemma z548 : V 28791 4144 qa13 4 := trC 0x189143106107041044388342305 z70 (by decide +kernel)
lemma z549 : V 3549 400 qa13 4 := trC 0x1891c31061c70c12882c2285 z70 (by decide +kernel)
lemma z550 : V 61152 32928 qa13 4 := trC 0x1891431c62872412c43883423c5 z70 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z551 : V 65535 37296 qa13 7 := prove_submatASV (Q:=37296) (M:=65535) (A:=qa13) (K:=7) (target:=37296) (ngoal:=28239) (m60:=qn29) (guard:=133152) (binit:=141474) (lanes:=[(28791,5),(3549,5),(61152,5)]) (by decide +kernel) (bc z548 (bc z549 (bc z550 ball_nil))) (by decide +kernel)
lemma z552 : V 507375 296288 qa6 7 := trC 0x1c71c620820530b2ca34c30944f40e49048d z551 (by decide +kernel)
lemma z553 : V 30278556 262928 qa6 6 := trC 0x1cb58908a44c5835c10c24845876056064c8 z74 (by decide +kernel)
lemma z554 : V 23812800 2114112 qa6 6 := trC 0x1cb44930a58c1834015825443074c5386608 z74 (by decide +kernel)
lemma z555 : V 22708917 33328 qa6 6 := trC 0x1cb58908a44c1435015023c41476056064c8 z74 (by decide +kernel)
lemma z556 : V 15153600 2359616 qa6 6 := trC 0x1cb30944a58c1835814025443073454865c8 z74 (by decide +kernel)
lemma z557 : V 31488960 2114368 qa6 6 := trC 0x1c32011822443073452c638858b5c954a60c z142 (by decide +kernel)
lemma z558 : V 1014720 279360 qa6 6 := trC 0x1c31812022443072c534638844b40948a4cc z142 (by decide +kernel)
lemma z559 : V 24871648 2130528 qa6 6 := trC 0x1c32411821444474c54063c858b60954a50c z142 (by decide +kernel)
lemma z560 : V 24118007 2097776 qa6 6 := trC 0x1c31411822441c71451c658b50954a60c z142 (by decide +kernel)
lemma z561 : V 754423 33392 qa6 6 := trC 0x1c31811422441c71451c644b4093ca4cc z142 (by decide +kernel)
lemma z562 : V 979997 312336 qa6 6 := trC 0x820c310430634728538844a48b3c94cc z236 (by decide +kernel)
lemma z563 : V 16236000 2393440 qa6 8 := trC 0x1c320118214430b3492ca30c58f5cd54e510447485406508 z144 (by decide +kernel)
lemma z564 : V 1911 304 qa13 4 := trC 0x189143106107041044288242 z70 (by decide +kernel)
lemma z565 : V 28791 8240 qa13 4 := trC 0x189103107044388302345 z70 (by decide +kernel)
lemma z566 : V 61152 8352 qa13 4 := trC 0x1891c32872c12443883c2345 z70 (by decide +kernel)
lemma z567 : V 30583 8496 qa13 6 := trC 0x18b08938a18c103302104147305346388 z74 (by decide +kernel)
lemma z568 : V 65520 8624 qa13 6 := trC 0x1831c11421042872c524620838b3c934a30c z142 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z569 : V 65535 8624 qa13 8 := prove_submatASV (Q:=8624) (M:=65535) (A:=qa13) (K:=8) (target:=8624) (ngoal:=56911) (m60:=qn41) (guard:=qn4) (binit:=35996448995) (lanes:=[(1911,5),(28791,5),(3549,5),(61152,5),(30583,7),(65520,7)]) (by decide +kernel) (bc z564 (bc z565 (bc z549 (bc z566 (bc z567 (bc z568 ball_nil)))))) (by decide +kernel)
lemma z570 : V 15744495 2098528 qa6 8 := trC 0x1c720820620530b34c34a30958f5d054e50d z569 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z571 : V qn5 2410352 qa6 11 := prove_submatASV (Q:=2410352) (M:=qn5) (A:=qa6) (K:=11) (target:=2410352) (ngoal:=31144079) (m60:=qn43) (guard:=153514389792333863454752) (binit:=163111381598046629546275) (lanes:=[(507375,8),(30278556,7),(23812800,7),(22708917,7),(15153600,7),(31488960,7),(1014720,7),(24871648,7),(24118007,7),(754423,7),(979997,7),(16236000,9),(15744495,9)]) (by decide +kernel) (bc z552 (bc z553 (bc z554 (bc z555 (bc z556 (bc z557 (bc z558 (bc z559 (bc z560 (bc z561 (bc z562 (bc z563 (bc z570 ball_nil))))))))))))) (by decide +kernel)
lemma z572 : V 50478382063 2149980896 (inpA 3837) 11 := trC 0x2082491862472ca2c58178587957d68d938d3ce38b3cc44f7927d37d04d1854 z571 (by decide +kernel)
lemma sol3837 : root 3837 := killP (Ms:=50478382063) (Ks:=11) (by decide +kernel) z572
lemma z573 : V 25625 9240 qa10 4 := trC 0xc2006104341285383 z17 (by decide +kernel)
lemma z574 : V 912411 74776 qa10 7 := trC 0x4a1074853c240b4c8346403389 z273 (by decide +kernel)
lemma z575 : V 1013790 77848 qa10 7 := trC 0x8104a10748544240b4c8346303389 z273 (by decide +kernel)
lemma z576 : V 30653 14136 qa10 7 := trC 0xc50820080cb20414734630338c z89 (by decide +kernel)
lemma z577 : V 40970 8200 qa21 3 := trC 0xc20c13c4343 z7 (by decide +kernel)
lemma z578 : V 4095 3480 qa21 6 := trC 0x1cc14a18b109 z486 (by decide +kernel)
lemma z579 : V 187 152 qa21 3 := trC 0xc20c10c31c51441c6 z50 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z580 : V 65535 11672 qa21 8 := prove_submatASV (Q:=11672) (M:=65535) (A:=qa21) (K:=8) (target:=11672) (ngoal:=53863) (m60:=qn24) (guard:=133152) (binit:=149604) (lanes:=[(40970,4),(4095,7),(187,4)]) (by decide +kernel) (bc z577 (bc z578 (bc z579 ball_nil))) (by decide +kernel)
lemma z581 : V 507375 79144 qa10 8 := trC 0x49020834c44f20730b40e20640a48d205489 z580 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z582 : V qn0 79672 qa10 10 := prove_submatASV (Q:=79672) (M:=qn0) (A:=qa10) (K:=10) (target:=79672) (ngoal:=968903) (m60:=qn27) (guard:=qn4) (binit:=36012960102) (lanes:=[(327690,4),(25625,5),(912411,8),(1013790,8),(30653,8),(507375,9)]) (by decide +kernel) (bc z534 (bc z573 (bc z574 (bc z575 (bc z576 (bc z581 ball_nil)))))) (by decide +kernel)
lemma z583 : V 63366475835 2154238000 (inpA 3070) 10 := trC 0x1041031458938527907d18d47c978830634784a58e54d88b8cc5cf z582 (by decide +kernel)
lemma sol3070 : root 3070 := killP (Ms:=63366475835) (Ks:=10) (by decide +kernel) z583
lemma z584 : V 18892800 2113536 qa47 3 := trC 0x3822c1604543 z7 (by decide +kernel)
lemma z585 : V 844825 312336 qa47 6 := trC 0x3864c91033454880c22843c7 z24 (by decide +kernel)
lemma z586 : V 574481 50192 qa47 4 := trC 0x3824c61042813c5283 z17 (by decide +kernel)
lemma z587 : V 20565011 2147344 qa47 7 := trC 0x3844c160a1072c540254b4085463c350c4c9 z273 (by decide +kernel)
lemma z588 : V 31488960 2114368 qa47 7 := trC 0x3833023442c160b58a5cc5495871c6548585 z52 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z589 : V qn5 2410352 qa47 11 := prove_submatASV (Q:=2410352) (M:=qn5) (A:=qa47) (K:=11) (target:=2410352) (ngoal:=31144079) (m60:=qn43) (guard:=545392672) (binit:=596535591) (lanes:=[(18892800,4),(844825,7),(574481,5),(20565011,8),(31488960,8)]) (by decide +kernel) (bc z584 (bc z585 (bc z586 (bc z587 (bc z588 ball_nil))))) (by decide +kernel)
lemma z590 : V 50478382063 2149980896 (inpA 2043) 11 := trC 0x44f8d95d41452ca44d8175122083ce8585532c93cc7d68513c750b7957d07c6 z589 (by decide +kernel)
lemma sol2043 : root 2043 := killP (Ms:=50478382063) (Ks:=11) (by decide +kernel) z590
lemma z591 : V 1728 1088 qa48 3 := trC 0x2412821831c4 z121 (by decide +kernel)
lemma z592 : V 3078 1028 qa48 3 := trC 0x2c1282284 z121 (by decide +kernel)
lemma z593 : V 3120 1056 qa48 3 := trC 0x2c1282143104 z121 (by decide +kernel)
lemma z594 : V 3647 1068 qa48 6 := trC 0x2432c12822c92472880c6 z125 (by decide +kernel)
lemma z595 : V 4088 1128 qa48 6 := trC 0x2c3241282 z125 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z596 : V 4095 1132 qa48 8 := prove_submatASV (Q:=1132) (M:=4095) (A:=qa48) (K:=8) (target:=1132) (ngoal:=2963) (m60:=qn6) (guard:=545392672) (binit:=562448676) (lanes:=[(1728,4),(3078,4),(3120,4),(3647,7),(4088,7)]) (by decide +kernel) (bc z591 (bc z592 (bc z593 (bc z594 (bc z595 ball_nil))))) (by decide +kernel)
lemma z597 : V 37590282275 2147880992 (inpA 4063) 8 := trC 0x7cb4c834578a4873048cc1435c9446 z596 (by decide +kernel)
lemma sol4063 : root 4063 := killP (Ms:=37590282275) (Ks:=8) (by decide +kernel) z597
lemma z598 : V 3341 1292 qa1 4 := trC 0x2822c6204081205 z17 (by decide +kernel)
lemma z599 : V 3598 1548 qa1 4 := trC 0x2822c6244081245283 z17 (by decide +kernel)
lemma z600 : V 4095 2012 qa1 7 := trC 0x28c28924328624b0c800518a0c70c1 z34 (by decide +kernel)
lemma z601 : V 65520 18384 qa1 7 := trC 0x2832c224420138b3ca34c3091c6 z538 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z602 : V 65535 18396 qa1 9 := prove_submatASV (Q:=18396) (M:=65535) (A:=qa1) (K:=9) (target:=18396) (ngoal:=47139) (m60:=qn24) (guard:=8521760) (binit:=8788260) (lanes:=[(3341,5),(3598,5),(4095,8),(65520,8)]) (by decide +kernel) (bc z598 (bc z599 (bc z600 (bc z601 ball_nil)))) (by decide +kernel)
lemma z603 : V 971477049 275189808 (inpA 3063) 9 := trC 0x58b70f10340754a6ce0c23c648960d6055cc750744448 z602 (by decide +kernel)
lemma sol3063 : root 3063 := killP (Ms:=971477049) (Ks:=9) (by decide +kernel) z603
lemma z604 : V 365 108 qa23 4 := trC 0x142206084081185 z17 (by decide +kernel)
lemma z605 : V 3126 1076 qa23 4 := trC 0x1422c60841012852c3 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z606 : V 4095 1148 qa23 8 := prove_submatASV (Q:=1148) (M:=4095) (A:=qa23) (K:=8) (target:=1148) (ngoal:=2947) (m60:=qn1) (guard:=2080) (binit:=2275) (lanes:=[(365,5),(3126,5)]) (by decide +kernel) (bc z604 (bc z605 ball_nil)) (by decide +kernel)
lemma z607 : V 37590141155 2147748064 (inpA 2045) 8 := trC 0x2c68cc5c98c318478a4871c57cb4c8 z606 (by decide +kernel)
lemma sol2045 : root 2045 := killP (Ms:=37590141155) (Ks:=8) (by decide +kernel) z607
lemma z608 : V 37590141155 2147748064 (inpA 4029) 8 := trC 0x18600c7894831c404a7c74c14c57cb8c85c2 z606 (by decide +kernel)
lemma sol4029 : root 4029 := killP (Ms:=37590141155) (Ks:=8) (by decide +kernel) z608
lemma z609 : V 45108169386 2149583520 (inpA 3581) 8 := trC 0x2460cc8495431c404a7c74c11c504b8c85c2 z606 (by decide +kernel)
lemma sol3581 : root 3581 := killP (Ms:=45108169386) (Ks:=8) (by decide +kernel) z609
lemma z610 : V 664694784 33951744 qa36 6 := trC 0x38934c4433065084cb5c248568764a741604 z67 (by decide +kernel)
lemma z611 : V 664694823 33951776 qa36 8 := trC 0x38b34f30344730a04e00250c4d04845c868964d601745 z76 (by decide +kernel)
lemma z612 : V 1056694272 40042496 qa36 8 := trC 0x3873c834644a40968c6cd64b74f70e5025434c15c5584 z160 (by decide +kernel)
lemma z613 : V 45243 152 qa58 4 := trC 0x1491031c63473013c40483023c5 z70 (by decide +kernel)
lemma z614 : V 3003 408 qa79 4 := trC 0x1481021451472492432c6 z65 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z615 : V 4095 1432 qa79 6 := prove_submatASV (Q:=1432) (M:=4095) (A:=qa79) (K:=6) (target:=1432) (ngoal:=2663) (m60:=qn6) (guard:=32) (binit:=33) (lanes:=[(3003,5)]) (by decide +kernel) (bc z614 ball_nil) (by decide +kernel)
lemma z616 : V 4095 1432 qa58 6 := trC 0x0 z615 (by decide +kernel)
lemma z617 : V 48059 408 qa58 6 := trC 0x14b34904a04c1033013023441c73c5346308 z74 (by decide +kernel)
lemma z618 : V 65520 1424 qa58 6 := trC 0x18c1c910334538b3c830224438a3c1 z94 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z619 : V 65535 1432 qa58 8 := prove_submatASV (Q:=1432) (M:=65535) (A:=qa58) (K:=8) (target:=1432) (ngoal:=64103) (m60:=qn41) (guard:=8521760) (binit:=8788067) (lanes:=[(45243,5),(4095,7),(48059,7),(65520,7)]) (by decide +kernel) (bc z613 (bc z616 (bc z617 (bc z618 ball_nil)))) (by decide +kernel)
lemma z620 : V 766955565 2494496 qa36 8 := trC 0x3863c730544868e6cf60d7500820c36c450a54b4895cc z619 (by decide +kernel)
lemma z621 : V 777239 82960 qa9 6 := trC 0x30928338628804b00244740a3c14c4 z67 (by decide +kernel)
lemma z622 : V 507360 66912 qa9 6 := trC 0x3033442c128244b48c4093ca1c7408405 z127 (by decide +kernel)
lemma z623 : V 1014720 82752 qa9 6 := trC 0x3033442c138244b48c4094ca1c74084054c6 z127 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z624 : V qn0 83824 qa9 9 := prove_submatASV (Q:=83824) (M:=qn0) (A:=qa9) (K:=9) (target:=83824) (ngoal:=964751) (m60:=qn25) (guard:=133152) (binit:=141474) (lanes:=[(777239,7),(507360,7),(1014720,7)]) (by decide +kernel) (bc z621 (bc z622 (bc z623 ball_nil))) (by decide +kernel)
lemma z625 : V 520222687 33625808 qa36 9 := trC 0x38d3ce3cc38b40f6926d365161071420824924724664a z624 (by decide +kernel)
lemma z626 : V 507375 296288 qa9 6 := trC 0x30a2cb34908e04f0cd010446407485008002403401444 z173 (by decide +kernel)
lemma z627 : V 979997 312336 qa9 6 := trC 0x3063472853880820c328444a48b3c94cc z615 (by decide +kernel)
lemma z628 : V 1014720 279360 qa9 6 := trC 0x3032c434138244b40c4894ca1c74854c6 z127 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z629 : V qn0 313200 qa9 9 := prove_submatASV (Q:=313200) (M:=qn0) (A:=qa9) (K:=9) (target:=313200) (ngoal:=735375) (m60:=qn27) (guard:=133152) (binit:=141474) (lanes:=[(507375,7),(979997,7),(1014720,7)]) (by decide +kernel) (bc z626 (bc z627 (bc z628 ball_nil))) (by decide +kernel)
lemma z630 : V 12516335 2497248 qa36 9 := trC 0x38d34c3ce38b44f1455124d15535505d420820724924654a z629 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z631 : V qn2 40312560 qa36 12 := prove_submatASV (Q:=40312560) (M:=qn2) (A:=qa36) (K:=12) (target:=40312560) (ngoal:=1033429263) (m60:=26959946667150639794667015087019630673637144422540572481103610249215) (guard:=qn4) (binit:=37086968037) (lanes:=[(664694784,7),(664694823,9),(1056694272,9),(766955565,9),(520222687,10),(12516335,10)]) (by decide +kernel) (bc z610 (bc z611 (bc z612 (bc z620 (bc z625 (bc z630 ball_nil)))))) (by decide +kernel)
lemma z632 : V 67662512127 2154241776 (inpA 3835) 12 := trC 0x81b85c7da7998de89d z631 (by decide +kernel)
lemma sol3835 : root 3835 := killP (Ms:=67662512127) (Ks:=12) (by decide +kernel) z632
lemma z633 : V 987135 133560 qa17 8 := trC 0x4834044c144248f4d040d44e20c108 z129 (by decide +kernel)
lemma z634 : V 1048560 137648 qa17 8 := trC 0x4834c4401442 z129 (by decide +kernel)
lemma z635 : V 1044735 135352 qa17 8 := trC 0x48b40a4cc44900230e106 z149 (by decide +kernel)
lemma z636 : V 768779 137480 qa17 8 := trC 0x44b34824540a3072044cc2033c94c6 z596 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z637 : V qn0 137656 qa17 10 := prove_submatASV (Q:=137656) (M:=qn0) (A:=qa17) (K:=10) (target:=137656) (ngoal:=910919) (m60:=qn25) (guard:=8521760) (binit:=8788065) (lanes:=[(987135,9),(1048560,9),(1044735,9),(768779,9)]) (by decide +kernel) (bc z633 (bc z634 (bc z635 (bc z636 ball_nil)))) (by decide +kernel)
lemma z638 : V 41886317031 2147883232 (inpA 3807) 10 := trC 0x81350f50b2077d24ce4ca1c679180d8098058d41c45d07cc7c8 z637 (by decide +kernel)
lemma sol3807 : root 3807 := killP (Ms:=41886317031) (Ks:=10) (by decide +kernel) z638
lemma z639 : V 557073 32784 qa49 3 := trC 0x3c24c14c4103 z7 (by decide +kernel)
lemma z640 : V 844825 312336 qa49 6 := trC 0x3c64c94830050080c2284387341 z24 (by decide +kernel)
lemma z641 : V 844800 312320 qa49 4 := trC 0x3c24c6484281385343 z17 (by decide +kernel)
lemma z642 : V 754423 33392 qa49 7 := trC 0x3c34424044c14cb3ca44c1091471c63c5 z52 (by decide +kernel)
lemma z643 : V 504 232 [7,56,146,292] 4 := trC 0x1822061c41c1205203 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z644 : V 511 239 [7,56,146,292] 5 := prove_submatASV (Q:=239) (M:=511) (A:=[7,56,146,292]) (K:=5) (target:=239) (ngoal:=272) (m60:=16383) (guard:=32) (binit:=32) (lanes:=[(504,5)]) (by decide +kernel) (bc z643 ball_nil) (by decide +kernel)
lemma z645 : V 26425 9785 qa59 5 := trC 0x287144348205142389246383 z644 (by decide +kernel)
lemma z646 : V 28512 9760 qa59 5 := trC 0x2832c73813451442c8242206 z264 (by decide +kernel)
lemma z647 : V 24311 1587 qa59 6 := trC 0x2843022c338114c1ca18b1c9388307 z486 (by decide +kernel)
lemma z648 : V 7175 1027 qa59 3 := trC 0x2823012c33052c4286 z50 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z649 : V 32767 9787 qa59 8 := prove_submatASV (Q:=9787) (M:=32767) (A:=qa59) (K:=8) (target:=9787) (ngoal:=22980) (m60:=72057594037927935) (guard:=8521760) (binit:=9574562) (lanes:=[(26425,6),(28512,6),(24311,7),(7175,4)]) (by decide +kernel) (bc z645 (bc z646 (bc z647 (bc z648 ball_nil)))) (by decide +kernel)
lemma z650 : V 1048544 313184 qa49 8 := trC 0x3cb44d40c4cf48e3c64484074ca4893c14434024c5484 z649 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z651 : V qn0 313200 qa49 10 := prove_submatASV (Q:=313200) (M:=qn0) (A:=qa49) (K:=10) (target:=313200) (ngoal:=735375) (m60:=qn27) (guard:=545392672) (binit:=562714854) (lanes:=[(557073,4),(844825,7),(844800,5),(754423,8),(1048544,9)]) (by decide +kernel) (bc z639 (bc z640 (bc z641 (bc z642 (bc z650 ball_nil))))) (by decide +kernel)
lemma z652 : V 12516335 2497248 (inpA 4023) 10 := trC 0x4905124d15d455314530b38d34c50f54e18620820754a549 z651 (by decide +kernel)
lemma sol4023 : root 4023 := killP (Ms:=12516335) (Ks:=10) (by decide +kernel) z652
lemma z653 : V 1563 1035 qa24 4 := trC 0x106284285243 z17 (by decide +kernel)
lemma z654 : V 1731 1091 qa24 4 := trC 0x1c6284185243 z17 (by decide +kernel)
lemma z655 : V 3126 1062 qa24 4 := trC 0x1062840812c3 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z656 : V 4095 1135 qa24 8 := prove_submatASV (Q:=1135) (M:=4095) (A:=qa24) (K:=8) (target:=1135) (ngoal:=2960) (m60:=qn6) (guard:=133152) (binit:=145635) (lanes:=[(1563,5),(1731,5),(3126,5)]) (by decide +kernel) (bc z653 (bc z654 (bc z655 ball_nil))) (by decide +kernel)
lemma z657 : V 37590284480 2147883200 (inpA 3965) 8 := trC 0x1c24c83457cb2c35c94468cc18148730478a z656 (by decide +kernel)
lemma sol3965 : root 3965 := killP (Ms:=37590284480) (Ks:=8) (by decide +kernel) z657
lemma z658 : V 3994560 561216 qa37 6 := trC 0x38934c3c330638838b2421855074ca541484 z67 (by decide +kernel)
lemma z659 : V 15978240 101376 qa37 6 := trC 0x38644c3c94035055cb5485823c444a4475c1 z94 (by decide +kernel)
lemma z660 : V 15974460 98352 qa37 6 := trC 0x38644c3c94035055cb54858240438a407501 z94 (by decide +kernel)
lemma z661 : V 187245 39008 qa37 7 := trC 0x38644c3c33093c538b0c200830444a441 z36 (by decide +kernel)
lemma z662 : V 16510848 625664 qa37 8 := trC 0x3874483463ca40950c5cd4cb54f58e4025034413c54c4 z160 (by decide +kernel)
lemma z663 : V 14643255 593968 qa37 8 := trC 0x38744834630a40950c5cd4cb48f58e082583581585584 z160 (by decide +kernel)
def tc664:TreeB:=(.branch 240 (.branch 120 (.branch 40 (.leaf (163880,3,[40,131104])) (.branch 80 (.leaf (135201,3,[33,131104])) (.leaf (2662400,3,[532480,2621440])))) (.branch 160 (.leaf (7987230,6,[532510,2129928,4259856,7864320])) (.branch 200 (.leaf (7989120,6,[534400,2130432,4260864,7864320])) (.leaf (8423936,3,[2560,33280]))))) (.branch 360 (.branch 280 (.leaf (8392737,3,[33,4097])) (.branch 320 (.leaf (11983680,6,[2880,266304,2130432,11929600])) (.leaf (15974460,6,[60,114716,2129928,4259856])))) (.branch 440 (.branch 400 (.leaf (14110773,6,[53,266241,4259856,14024736])) (.leaf (187245,7,[45,2880,33288,133152,137313]))) (.branch 480 (.leaf (6123543,6,[23,94231,266241,532482,4259856])) (.leaf (15974460,5,[60,49164,2129928,15859744]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc664:treeOK 16777215 629872 tc664=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z664 : V 16777215 629872 qa37 11 := prove_submatASVX (Q:=629872) (M:=16777215) (A:=qa37) (K:=11) (target:=629872) (ngoal:=16147343) (m60:=43556142965880123323311949751266331066367) (guard:=qn4) (binit:=37086972196) (lanes:=[(3994560,7),(15978240,7),(15974460,7),(187245,8),(16510848,9),(14643255,9)]) (speedPick (marker5 tc664) oc664) (by decide +kernel) (bc z658 (bc z659 (bc z660 (bc z661 (bc z662 (bc z663 ball_nil)))))) (by decide +kernel)
lemma z665 : V 67662508095 2154238000 (inpA 3831) 11 := trC 0x50f5d24ce55048d5918158d87d48567938978098cc7c884a78788b z664 (by decide +kernel)
lemma sol3831 : root 3831 := killP (Ms:=67662508095) (Ks:=11) (by decide +kernel) z665
lemma z666 : V 3549 2520 qa38 4 := trC 0x1c21831010c81891072c52862c4 z61 (by decide +kernel)
lemma z667 : V 658080 133280 qa38 4 := trC 0x1c24c62c44c1445243 z17 (by decide +kernel)
lemma z668 : V 65535 55800 qa38 7 := trC 0x0 z381 (by decide +kernel)
lemma z669 : V 978656 182496 qa38 7 := trC 0x1c24cb2c83c518348c4c938638144a447344 z58 (by decide +kernel)
lemma z670 : V 975086 180456 qa38 7 := trC 0x1c24cb0c83c518348c18938638144a0c7344 z58 (by decide +kernel)
lemma z671 : V 723899 133560 qa38 7 := trC 0x1c24cb0c82c52c340c00900644a0c7444 z58 (by decide +kernel)
def tc672:TreeB:=(.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (655370,3,[131074,655360])) (.leaf (657920,3,[131584,655360]))) (.branch 120 (.leaf (696320,3,[139264,655360])) (.leaf (1357,4,[13,257,1092,1281])))) (.branch 240 (.branch 200 (.leaf (29,3,[4,12,13])) (.leaf (77,3,[1,9,13]))) (.branch 280 (.leaf (1365,3,[5,273,1280])) (.branch 320 (.leaf (655370,3,[524296,655360])) (.leaf (417792,3,[139264,393216])))))) (.branch 560 (.branch 440 (.branch 400 (.leaf (917742,5,[14,170,131106,917504])) (.leaf (417888,4,[24576,139296,155680,393216]))) (.branch 480 (.leaf (696362,5,[139298,655360,655370,696320])) (.branch 520 (.leaf (208944,4,[12288,139296,196608])) (.leaf (657962,5,[131618,655370,657920]))))) (.branch 640 (.branch 600 (.leaf (41006,4,[12,14,8226,40964])) (.leaf (657920,3,[526336,655360]))) (.branch 680 (.leaf (698912,5,[139808,655360,657920,696320])) (.branch 720 (.leaf (56797,5,[13,17476,53521,56593])) (.leaf (12331,4,[11,8226,12289])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc672:treeOK qn0 186872 tc672=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z672 : V qn0 186872 qa38 10 := prove_submatASVX (Q:=186872) (M:=qn0) (A:=qa38) (K:=10) (target:=186872) (ngoal:=861703) (m60:=qn27) (guard:=qn4) (binit:=37086701925) (lanes:=[(3549,5),(658080,5),(65535,8),(978656,8),(975086,8),(723899,8)]) (speedPick (marker5 tc672) oc672) (by decide +kernel) (bc z666 (bc z667 (bc z668 (bc z669 (bc z670 (bc z671 ball_nil)))))) (by decide +kernel)
lemma z673 : V 28998219483 2154108624 (inpA 3069) 10 := trC 0x28889410440c59024785310358b54f5867d234a88e88579130984d z672 (by decide +kernel)
lemma sol3069 : root 3069 := killP (Ms:=28998219483) (Ks:=10) (by decide +kernel) z673
lemma z674 : V 978446 132104 qa60 6 := trC 0x3c52c24cb0c834424144a2c73864c348c4c9 z91 (by decide +kernel)
lemma z675 : V 978656 132224 qa60 6 := trC 0x3c52c24cb34424144a1473864c348c389 z91 (by decide +kernel)
lemma z676 : V 56797 1432 qa60 7 := trC 0x3c60c31c93850c218830418a387 z36 (by decide +kernel)
lemma z677 : V 768955 131480 qa60 8 := trC 0x3c72c84c60ca2c934c0cd44b04f4ce0c24c3401405404 z160 (by decide +kernel)
def tc678:TreeB:=(.branch 600 (.branch 280 (.branch 120 (.branch 40 (.leaf (3084,3,[1028,3072])) (.branch 80 (.leaf (3264,3,[1088,3072])) (.leaf (655370,3,[131074,655360])))) (.branch 200 (.branch 160 (.leaf (2313,3,[9,257])) (.leaf (655520,3,[160,131104]))) (.branch 240 (.leaf (34016,4,[224,1056,1088])) (.leaf (974862,4,[14,40970,139266]))))) (.branch 440 (.branch 360 (.branch 320 (.leaf (974862,4,[14,139266,933892])) (.leaf (655370,3,[10,131074]))) (.branch 400 (.leaf (3264,3,[192,1088])) (.leaf (655520,3,[131104,655360])))) (.branch 520 (.branch 480 (.leaf (60942,4,[14,17412,49164])) (.leaf (37080,4,[208,4120,4176]))) (.branch 560 (.leaf (48059,6,[11,176,4369,11042])) (.leaf (35209,5,[257,2304,2313,2432])))))) (.branch 920 (.branch 760 (.branch 680 (.branch 640 (.leaf (766128,5,[176,69648,208944,720896])) (.leaf (696507,6,[11,176,139298,655377,655537]))) (.branch 720 (.leaf (32985,4,[9,17,81,208])) (.leaf (978446,6,[14,3584,139778,279556,921088])))) (.branch 840 (.branch 800 (.leaf (975072,5,[224,278592,835776,917504])) (.leaf (978656,6,[224,3584,61152,139808,279616]))) (.branch 880 (.leaf (56797,7,[13,3328,3536,4369,17476])) (.leaf (65535,7,[15,240,4369,12066,21845]))))) (.branch 1080 (.branch 1000 (.branch 960 (.leaf (56797,7,[208,3328,3341,4369,17476])) (.leaf (56797,6,[221,3328,3536,4369,17476]))) (.branch 1040 (.leaf (768944,7,[176,2816,69904,209712,720896])) (.leaf (48059,6,[176,4369,4379,11042])))) (.branch 1160 (.branch 1120 (.leaf (48059,6,[11,176,4369,37017])) (.leaf (60942,4,[14,11778,17412]))) (.branch 1200 (.leaf (978446,6,[14,139778,279556,917504,974862])) (.leaf (65535,7,[15,255,4369,12066,17476])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc678:treeOK qn0 132504 tc678=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z678 : V qn0 132504 qa60 10 := prove_submatASVX (Q:=132504) (M:=qn0) (A:=qa60) (K:=10) (target:=132504) (ngoal:=916071) (m60:=qn49) (guard:=8521760) (binit:=8792291) (lanes:=[(978446,7),(978656,7),(56797,8),(768955,9)]) (speedPick (marker5 tc678) oc678) (by decide +kernel) (bc z674 (bc z675 (bc z676 (bc z677 ball_nil)))) (by decide +kernel)
lemma z679 : V 46903767083 2149978144 (inpA 2031) 10 := trC 0x7508d45cc1444486cf85354b14374764e7d28ca64660d791849605 z678 (by decide +kernel)
lemma sol2031 : root 2031 := killP (Ms:=46903767083) (Ks:=10) (by decide +kernel) z679
lemma z680 : V 65520 18384 qa25 7 := trC 0x38334c3c930618130a1c710428230b3483c5 z155 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z681 : V 65535 18396 qa25 8 := prove_submatASV (Q:=18396) (M:=65535) (A:=qa25) (K:=8) (target:=18396) (ngoal:=47139) (m60:=qn24) (guard:=32) (binit:=32) (lanes:=[(65520,8)]) (by decide +kernel) (bc z680 ball_nil) (by decide +kernel)
lemma z682 : V 980925 276280 qa39 8 := trC 0x48f0c320734b44e0c21c630a3cd1c54494d01c44c848c z681 (by decide +kernel)
lemma z683 : V 30653 8633 qa80 7 := trC 0x34330c3892860c134a1073821cb348345 z155 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z684 : V 32767 8633 qa80 8 := prove_submatASV (Q:=8633) (M:=32767) (A:=qa80) (K:=8) (target:=8633) (ngoal:=24134) (m60:=72057594037927935) (guard:=32) (binit:=32) (lanes:=[(30653,8)]) (by decide +kernel) (bc z683 ball_nil) (by decide +kernel)
lemma z685 : V 1048544 276256 qa39 8 := trC 0x48e40c44d4cf3cb2041821c32451414894074484ca3c6 z684 (by decide +kernel)
lemma z686 : V 507360 275744 qa39 6 := trC 0x4844024433c120c18a1cb149348307345 z486 (by decide +kernel)
lemma z687 : V 885627 262968 qa39 6 := trC 0x4844023c34c148c40a4cb109108186405 z486 (by decide +kernel)
lemma z688 : V 1904 1104 qa3 3 := trC 0x282241203185144186 z50 (by decide +kernel)
lemma z689 : V 3341 1036 qa3 3 := trC 0x2822012c32c5204206 z50 (by decide +kernel)
lemma z690 : V 3598 1036 qa3 3 := trC 0x2822412c32c5284286 z50 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z691 : V 4095 1116 qa3 6 := prove_submatASV (Q:=1116) (M:=4095) (A:=qa3) (K:=6) (target:=1116) (ngoal:=2979) (m60:=qn6) (guard:=133152) (binit:=141474) (lanes:=[(1904,4),(3341,4),(3598,4)]) (by decide +kernel) (bc z688 (bc z689 (bc z690 ball_nil))) (by decide +kernel)
lemma z692 : V 912411 271384 qa39 6 := trC 0x48b40a3c94cc0c31043474c6485388 z691 (by decide +kernel)
lemma z693 : V 1013790 274456 qa39 6 := trC 0x48b40a4494cc0c30c11043474c6305388 z691 (by decide +kernel)
def tc694:TreeB:=(.branch 800 (.branch 400 (.branch 200 (.branch 80 (.branch 40 (.leaf (852800,3,[832,65600,524800])) (.leaf (169,3,[33,128,160]))) (.branch 120 (.leaf (399360,3,[2048,6144,137216])) (.branch 160 (.leaf (558688,3,[608,33824,525824])) (.leaf (360800,3,[352,32800,65600]))))) (.branch 280 (.branch 240 (.leaf (297984,3,[2048,3072,35840])) (.leaf (913248,5,[864,27648,33824,541184,642656]))) (.branch 320 (.leaf (786452,3,[4,20,524304])) (.branch 360 (.leaf (399360,3,[2048,6144,135168])) (.leaf (885627,6,[27,864,32801,524816,590418])))))) (.branch 600 (.branch 480 (.branch 440 (.leaf (913248,6,[864,27648,33824,101472,541184])) (.leaf (885627,6,[864,32801,32827,65602,524816]))) (.branch 520 (.leaf (844825,5,[25,25600,540688,574481])) (.branch 560 (.leaf (312320,3,[16384,17408,33792])) (.leaf (507360,6,[480,15360,33824,101472,135296]))))) (.branch 680 (.branch 640 (.leaf (27,3,[1,17,18])) (.leaf (426400,3,[416,32800,131200]))) (.branch 720 (.leaf (28700,4,[4100,16400,28672])) (.branch 760 (.leaf (819872,4,[672,32800,32928,295072])) (.leaf (50784,4,[608,17408,33824,33888]))))))) (.branch 1200 (.branch 1000 (.branch 880 (.branch 840 (.leaf (524913,4,[17,608,524816,524880])) (.leaf (946204,5,[28,28672,540688,675860]))) (.branch 920 (.leaf (946204,4,[28,135172,393228,540688])) (.branch 960 (.leaf (434176,3,[40960,139264])) (.leaf (951229,6,[29,928,32801,164005,524816]))))) (.branch 1080 (.branch 1040 (.leaf (913248,6,[864,33824,67648,541184,552448])) (.leaf (947072,5,[896,28672,135296,676480]))) (.branch 1120 (.leaf (980896,6,[928,33824,169120,541184,554496])) (.branch 1160 (.leaf (29568,4,[896,4224,16896,29184])) (.leaf (29568,4,[4224,16896,28672])))))) (.branch 1400 (.branch 1280 (.branch 1240 (.leaf (295072,3,[128,160,32928])) (.leaf (40096,4,[160,7168,33824,35872]))) (.branch 1320 (.leaf (844825,5,[25,25600,33793,574481])) (.branch 1360 (.leaf (950968,6,[672,32800,164000,164024,524816])) (.leaf (506880,4,[15360,33792,135168,304128]))))) (.branch 1520 (.branch 1440 (.leaf (507360,6,[480,15360,48160,67648,135296])) (.branch 1480 (.leaf (912411,6,[27,27648,60417,67586,540688])) (.leaf (912411,6,[27648,33793,67586,67611,540688])))) (.branch 1560 (.leaf (885627,6,[864,32801,32827,524816,590418])) (.branch 1600 (.leaf (1013790,6,[30,30720,67586,161796,540688])) (.leaf (171040,4,[7168,135200,137216]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc694:treeOK qn0 276280 tc694=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z694 : V qn0 276280 qa39 10 := prove_submatASVX (Q:=276280) (M:=qn0) (A:=qa39) (K:=10) (target:=276280) (ngoal:=772295) (m60:=qn27) (guard:=qn4) (binit:=38177486945) (lanes:=[(980925,9),(1048544,9),(507360,7),(885627,7),(912411,7),(1013790,7)]) (speedPick (marker5 tc694) oc694) (by decide +kernel) (bc z682 (bc z685 (bc z686 (bc z687 (bc z692 (bc z693 ball_nil)))))) (by decide +kernel)
lemma z695 : V 1005563963 275189808 (inpA 3055) 10 := trC 0x7136516d26107541041031456493476083066ca58e74c54d70b5cf z694 (by decide +kernel)
lemma sol3055 : root 3055 := killP (Ms:=1005563963) (Ks:=10) (by decide +kernel) z695
lemma z696 : V 492015 65896 qa61 6 := trC 0x404144b3cc40948a1c7148145406 z127 (by decide +kernel)
lemma z697 : V 24311 1648 qa61 6 := trC 0x4410230b30938a1c7145386 z127 (by decide +kernel)
lemma z698 : V 777975 67184 qa61 8 := trC 0x8b04a00c10930300230438144f40e4cd1c71c6445 z149 (by decide +kernel)
lemma z699 : V 1047583 74776 qa61 8 := trC 0x8700804610a0c944c3cd40b4cf48e3c24034414c5484 z160 (by decide +kernel)
def tc700:TreeB:=(.branch 1000 (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (548892,3,[28,24576,532488,540688])) (.branch 80 (.leaf (17425,3,[1025,17408])) (.leaf (495,4,[33,66,297,480])))) (.branch 160 (.leaf (352284,4,[28,16400,90112,270344,327680])) (.branch 200 (.leaf (17425,3,[16400,17408])) (.leaf (327690,3,[65538,327680]))))) (.branch 360 (.branch 280 (.leaf (473550,4,[462,14784,67650,270600,458752])) (.branch 320 (.leaf (328138,5,[448,262408,262536,327680])) (.leaf (589842,3,[65538,589824])))) (.branch 400 (.leaf (196834,3,[128,224,65602,196640])) (.branch 440 (.leaf (29725,5,[1025,9225,16400,29696])) (.leaf (473550,6,[14336,14784,67650,270600,458752])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (18097,5,[672,16912,17040,17408])) (.branch 560 (.leaf (286748,3,[28,24592,262144,270344])) (.leaf (287772,4,[28,16400,25600,263168,270344])))) (.branch 640 (.leaf (1013790,6,[30720,96258,270344,540688,983040])) (.branch 680 (.leaf (589842,3,[524304,589824])) (.leaf (439725,5,[13312,33825,270600,426400,439296]))))) (.branch 840 (.branch 760 (.leaf (17088,3,[16448,16896])) (.branch 800 (.leaf (492015,5,[480,65602,491553,491817])) (.leaf (286748,3,[28,24576,270344,278544])))) (.branch 920 (.branch 880 (.leaf (492015,5,[462,480,65602,262408,491553])) (.leaf (947072,4,[28672,270592,541184,917504]))) (.branch 960 (.leaf (24311,6,[736,1057,2114,16912,23618])) (.leaf (1013790,6,[30720,67586,270344,555024,983040]))))))) (.branch 1520 (.branch 1240 (.branch 1120 (.branch 1040 (.leaf (979997,6,[29696,270344,540688,950272,951297])) (.branch 1080 (.leaf (22197,4,[672,1057,21504,22032])) (.leaf (721622,4,[704,65602,720896,721424])))) (.branch 1160 (.leaf (459214,5,[65602,262408,458752,458766])) (.branch 1200 (.leaf (492015,6,[480,65602,262408,491520,491553])) (.leaf (262172,3,[12,262144,262152]))))) (.branch 1360 (.branch 1280 (.leaf (946204,4,[28672,540688,925704,946176])) (.branch 1320 (.leaf (548892,3,[28,24576,532488,548880])) (.leaf (327690,3,[262152,327680])))) (.branch 1440 (.branch 1400 (.leaf (328171,6,[33,480,65602,262441,327680])) (.leaf (777239,7,[23552,67586,101379,540688,753664]))) (.branch 1480 (.leaf (777239,7,[23552,33793,101379,540688,753664])) (.leaf (439725,4,[429,13312,33825,270600,426400])))))) (.branch 1760 (.branch 1640 (.branch 1560 (.leaf (22197,5,[1057,16912,21504,21525])) (.branch 1600 (.leaf (24311,5,[736,1057,23618,24080])) (.leaf (744150,6,[88130,541200,541392,720896])))) (.branch 1680 (.leaf (710325,6,[21504,33825,541200,688128,688800])) (.branch 1720 (.leaf (30653,5,[1057,17328,25368,29696])) (.leaf (17437,5,[1025,1033,17408,17425]))))) (.branch 1880 (.branch 1800 (.leaf (29725,5,[1025,16400,20500,29696])) (.branch 1840 (.leaf (473550,5,[462,14784,67650,270600,458752])) (.leaf (1013790,6,[96258,270344,620562,983040])))) (.branch 1960 (.branch 1920 (.leaf (979997,6,[29696,33793,270344,950272,966672])) (.leaf (360939,6,[480,491,32801,65602,262408]))) (.branch 2000 (.leaf (979997,6,[28700,29696,270344,540688])) (.leaf (5345,3,[224,225,1057,5184]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc700:treeOK qn0 75640 tc700=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z700 : V qn0 75640 qa61 10 := prove_submatASVX (Q:=75640) (M:=qn0) (A:=qa61) (K:=10) (target:=75640) (ngoal:=972935) (m60:=qn27) (guard:=8521760) (binit:=8788195) (lanes:=[(492015,7),(24311,7),(777975,9),(1047583,9)]) (speedPick (marker5 tc700) oc700) (by decide +kernel) (bc z696 (bc z697 (bc z698 (bc z699 ball_nil)))) (by decide +kernel)
lemma z701 : V 59070221815 2151943408 (inpA 3838) 10 := trC 0x1451448127907d18d489350d88b8cc5cf58e2081862078ca889 z700 (by decide +kernel)
lemma sol3838 : root 3838 := killP (Ms:=59070221815) (Ks:=10) (by decide +kernel) z701
lemma z702 : V 777975 65713 qa72 8 := trC 0x3cf00314730a44e0021c63cc4d01043084c940d405 z76 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z703 : V 511 165 qa8 5 := prove_submatASV (Q:=165) (M:=511) (A:=qa8) (K:=5) (target:=165) (ngoal:=346) (m60:=qn0) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z704 : V 47883 10249 qa16 5 := trC 0x2042452c63073483c93c3 z703 (by decide +kernel)
lemma z705 : V 48048 10384 qa16 5 := trC 0x2042452c63073483c92412c2343 z703 (by decide +kernel)
lemma z706 : V 30583 8273 qa16 6 := trC 0x30c00310628838b00218524734a344 z67 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z707 : V 65535 10457 qa16 8 := prove_submatASV (Q:=10457) (M:=65535) (A:=qa16) (K:=8) (target:=10457) (ngoal:=55078) (m60:=qn24) (guard:=133152) (binit:=137378) (lanes:=[(47883,6),(48048,6),(30583,7)]) (by decide +kernel) (bc z704 (bc z705 (bc z706 ball_nil))) (by decide +kernel)
lemma z708 : V 507375 74153 qa72 8 := trC 0x2893cd1453cb44f1c72ca40e1c640c490488 z707 (by decide +kernel)
lemma z709 : V 913275 74041 qa72 8 := trC 0x2893cd14114538b4cf2431472ca40e14240c4904c44c8 z707 (by decide +kernel)
def tc710:TreeB:=(.branch 1200 (.branch 600 (.branch 280 (.branch 120 (.branch 40 (.leaf (1589,4,[4,21,528,544])) (.branch 80 (.leaf (337920,3,[67584,327680])) (.leaf (693,4,[21,132,528])))) (.branch 200 (.branch 160 (.leaf (693,4,[132,528,672])) (.leaf (98400,3,[65600,98304]))) (.branch 240 (.leaf (98307,3,[65538,98304])) (.leaf (98400,3,[96,65600,98368]))))) (.branch 440 (.branch 360 (.branch 320 (.leaf (98307,3,[3,65538,98306])) (.leaf (336992,5,[96,65600,65632,270336,327680]))) (.branch 400 (.leaf (7399,4,[224,2114,2119,4228])) (.leaf (22197,4,[21,672,4772,16912])))) (.branch 520 (.branch 480 (.leaf (1253,4,[5,64,132,224])) (.leaf (20083,4,[19,2114,2658,16912]))) (.branch 560 (.leaf (22197,4,[21,672,4228,16917])) (.leaf (336899,5,[3,65538,65539,270336,327680])))))) (.branch 880 (.branch 720 (.branch 640 (.leaf (337920,3,[10240,67584])) (.branch 680 (.leaf (22197,5,[21,672,16912,21140])) (.leaf (22197,5,[21,672,4228,21140])))) (.branch 800 (.branch 760 (.leaf (196800,3,[65600,196608])) (.leaf (336899,5,[3,65538,327680,335872]))) (.branch 840 (.leaf (589842,3,[65538,589824])) (.leaf (20083,4,[19,608,2114,16912]))))) (.branch 1040 (.branch 960 (.branch 920 (.leaf (371723,5,[67586,67595,337930,360448])) (.leaf (371723,5,[11,11275,67586,270344]))) (.branch 1000 (.leaf (372064,5,[352,67648,360448,368896])) (.leaf (331968,4,[65600,262336,327680])))) (.branch 1120 (.branch 1080 (.leaf (372064,5,[67648,67936,338240,360448])) (.leaf (24311,6,[736,2114,2135,4228,16912]))) (.branch 1160 (.leaf (372064,5,[67648,270592,304128,360448])) (.leaf (371723,5,[67586,270344,304128,360448]))))))) (.branch 1800 (.branch 1480 (.branch 1320 (.branch 1240 (.leaf (371715,6,[3,67586,101379,360448])) (.branch 1280 (.leaf (371808,6,[96,67648,101472,360448])) (.leaf (337714,7,[528,800,65538,327680,336146])))) (.branch 1400 (.branch 1360 (.leaf (24311,6,[23,2114,2786,4228,16912])) (.leaf (24311,6,[23,736,2114,4228,16912]))) (.branch 1440 (.leaf (236551,5,[7,135172,168965,229376])) (.leaf (642656,5,[608,541184,575008,622592]))))) (.branch 1640 (.branch 1560 (.branch 1520 (.leaf (372064,5,[352,11616,67648,270592])) (.leaf (344082,4,[65538,262162,327680]))) (.branch 1600 (.leaf (337101,7,[13,132,65600,327680,336072])) (.leaf (912411,6,[27,67586,270344,901136])))) (.branch 1720 (.branch 1680 (.leaf (507360,6,[480,67648,270592,495744])) (.leaf (372064,6,[352,67648,270592,360800]))) (.branch 1760 (.leaf (371723,6,[11,67586,270344,360459])) (.leaf (1648,4,[64,80,528,608])))))) (.branch 2120 (.branch 1960 (.branch 1880 (.branch 1840 (.leaf (98400,3,[32800,98304])) (.leaf (25621,4,[4,21,16400,24592]))) (.branch 1920 (.leaf (371808,6,[67648,270336,360448,371712])) (.leaf (98307,3,[32769,98304])))) (.branch 2040 (.branch 2000 (.leaf (236775,6,[7,224,67650,135300,229376])) (.leaf (642675,6,[19,608,67650,541200,622592]))) (.branch 2080 (.leaf (13984,4,[512,672,4224,12416])) (.leaf (371715,6,[67586,270336,360448,371712]))))) (.branch 2280 (.branch 2200 (.branch 2160 (.leaf (777975,7,[23,736,20083,67650,541200])) (.leaf (777975,7,[23,736,7399,67650,135300]))) (.branch 2240 (.leaf (236775,6,[7,224,169125,229376,233604])) (.leaf (337920,3,[270336,327680,329728])))) (.branch 2360 (.branch 2320 (.leaf (642675,7,[608,67650,541200,622592,622611])) (.leaf (21237,5,[64,85,736,4292,16912]))) (.branch 2400 (.leaf (24311,5,[23,2786,4228,19026])) (.leaf (642675,6,[19,608,575025,622592,639504]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc710:treeOK qn0 74169 tc710=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z710 : V qn0 74169 qa72 10 := prove_submatASVX (Q:=74169) (M:=qn0) (A:=qa72) (K:=10) (target:=74169) (ngoal:=974406) (m60:=qn25) (guard:=133152) (binit:=137313) (lanes:=[(777975,9),(507375,9),(913275,9)]) (speedPick (marker5 tc710) oc710) (by decide +kernel) (bc z702 (bc z708 (bc z709 ball_nil))) (by decide +kernel)
lemma z711 : V 64356331520 2422673408 (inpA 4015) 10 := trC 0x60b6cd74f64c70e7908528d47d18936c17838457027c48865485ca8c7589 z710 (by decide +kernel)
lemma sol4015 : root 4015 := killP (Ms:=64356331520) (Ks:=10) (by decide +kernel) z711
lemma z712 : V 30278556 262928 qa30 6 := trC 0x5c60cc48948358548b44844260458a4c7581 z94 (by decide +kernel)
lemma z713 : V 30307200 279296 qa30 6 := trC 0x5c634c48948358530b44844260438a4c7381 z94 (by decide +kernel)
lemma z714 : V 27059225 312336 qa30 6 := trC 0x5cb0c234548850a5c43c760c3433864c9 z295 (by decide +kernel)
lemma z715 : V 1039074270 67371856 qa30 9 := trC 0x5cb0c371370f20758a0c26d26ce1c65490c169168d54560c544754750588 z97 (by decide +kernel)
lemma z716 : V 1039104960 67388224 qa30 9 := trC 0x5cb34371370f20758a3026d26ce1c65492c169168d54560c704754750588 z97 (by decide +kernel)
lemma z717 : V 935193627 67421200 qa30 9 := trC 0x5cf0c334771370b54e2c669240a50d7056513c96107045c875474c z297 (by decide +kernel)
lemma z718 : V 975086 16584 qa17 6 := trC 0x48608c38918344504b3484824c44ca3c7341 z94 (by decide +kernel)
lemma z719 : V 978656 18624 qa17 6 := trC 0x48628c38918344524b3484824c43c7341 z94 (by decide +kernel)
lemma z720 : V 908557 22792 qa17 6 := trC 0x48b08248538840a2043074cc2034c63c9 z295 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z721 : V qn0 23000 qa17 9 := prove_submatASV (Q:=23000) (M:=qn0) (A:=qa17) (K:=9) (target:=23000) (ngoal:=1025575) (m60:=qn25) (guard:=133152) (binit:=141474) (lanes:=[(975086,7),(978656,7),(908557,7)]) (by decide +kernel) (bc z718 (bc z719 (bc z720 ball_nil))) (by decide +kernel)
lemma z722 : V 31389629 313136 qa30 9 := trC 0x5d30c334b5cf2075920c230a58e1c65115893cd1c56141c45cc610608 z721 (by decide +kernel)
def tc723:TreeB:=(.branch 1800 (.branch 880 (.branch 440 (.branch 200 (.branch 80 (.branch 40 (.leaf (18891456,3,[704,2113600,16794112])) (.leaf (335872000,3,[327680,67174400]))) (.branch 120 (.leaf (811008,3,[540672,786432])) (.branch 160 (.leaf (786456,3,[524304,786432])) (.leaf (786456,3,[24,524304]))))) (.branch 320 (.branch 240 (.leaf (18875088,3,[704,2097232,16777744,16777872])) (.branch 280 (.leaf (8716736,4,[448,65600,65728,327680])) (.leaf (868352,3,[81920,540672])))) (.branch 360 (.leaf (335872000,3,[67174400,335544320])) (.branch 400 (.leaf (30278556,6,[896,917504,4325532,17302032])) (.leaf (10748352,4,[448,2097216,2097344,2359360])))))) (.branch 640 (.branch 520 (.branch 480 (.leaf (346358208,6,[128,448,327680,69271616,335544320])) (.leaf (1377280,3,[66560,327680]))) (.branch 560 (.leaf (484900864,5,[458752,138543104,207814656,469762048])) (.branch 600 (.leaf (484901312,6,[448,458752,69271616,474087552])) (.leaf (346358208,6,[128,448,327680,10813888,69271616]))))) (.branch 760 (.branch 680 (.leaf (17588248,5,[786432,786456,811008,17317904])) (.branch 720 (.leaf (811008,3,[24576,540672])) (.leaf (17302032,3,[524304,524800])))) (.branch 800 (.leaf (484901312,6,[448,69271616,138543232,469762048,484442560])) (.branch 840 (.leaf (29223936,6,[884736,1934336,2190336,17317888])) (.leaf (18891456,3,[704,2113600,16794112,16794240]))))))) (.branch 1320 (.branch 1080 (.branch 960 (.branch 920 (.leaf (10487232,3,[448,2098240,2098368,8389888])) (.leaf (17318400,3,[524800,540672]))) (.branch 1000 (.leaf (19743232,5,[851968,852480,2179072,17318400])) (.branch 1040 (.leaf (1671184,4,[65552,524304,622592])) (.leaf (484900864,5,[458752,138543104,415629312,469762048]))))) (.branch 1200 (.branch 1120 (.leaf (484901312,6,[448,69271616,138543232,138870912,469762048])) (.branch 1160 (.leaf (9306752,4,[640,131200,524800,917504])) (.leaf (1442816,3,[132096,393216])))) (.branch 1240 (.leaf (1736720,4,[131088,524304,688128])) (.branch 1280 (.leaf (30306304,5,[28672,917504,4329472,12988416])) (.leaf (15744495,5,[480,1049633,2099279,2112591,4198532])))))) (.branch 1560 (.branch 1440 (.branch 1360 (.leaf (900556800,7,[851968,878592,69273600,554188800,872415232])) (.branch 1400 (.leaf (1893376,5,[540672,819200,1082368,1867776])) (.leaf (900530202,7,[851968,851994,69271554,554172432,872415232])))) (.branch 1480 (.leaf (9256960,4,[81920,540672,851968])) (.branch 1520 (.leaf (16802833,3,[17,1025,25600,16793616])) (.leaf (18891712,5,[960,2113600,16794112,18891456]))))) (.branch 1680 (.branch 1600 (.leaf (16236000,6,[480,491520,1082400,2178112,4329600])) (.branch 1640 (.leaf (25428864,3,[896,8651008,16777728,17039872])) (.leaf (27060000,5,[25600,820000,1868832,17318400])))) (.branch 1720 (.leaf (18875088,3,[704,2097232,2097360,16777744])) (.branch 1760 (.leaf (15744495,5,[480,1049633,2099279,2112591,6307023])) (.leaf (557073,3,[17,524304])))))))) (.branch 2720 (.branch 2240 (.branch 2000 (.branch 1880 (.branch 1840 (.leaf (18891456,3,[704,2113600,2113728,16794112])) (.leaf (31388672,6,[950272,1999872,4355072,17317888]))) (.branch 1920 (.leaf (484900878,5,[458752,69271554,138543118,474087438])) (.branch 1960 (.leaf (898433050,7,[851968,67174402,554172432,872415232,872415258])) (.leaf (26108929,6,[1025,156673,917504,917505,17317888]))))) (.branch 2120 (.branch 2040 (.leaf (8716736,3,[448,65600,327680,8651008])) (.branch 2080 (.leaf (30307200,6,[896,28672,4329600,17318400,29389696])) (.leaf (338100288,5,[458752,458816,69271616,335675392])))) (.branch 2160 (.leaf (25977728,6,[128,896,24704,786432,17318400])) (.branch 2200 (.leaf (18400273,5,[17,17425,557056,17317904])) (.leaf (30277660,5,[28,917504,4325380,12976140])))))) (.branch 2480 (.branch 2360 (.branch 2280 (.leaf (519552000,6,[491520,34636800,69273600,138558464,507657216])) (.branch 2320 (.leaf (32472000,7,[960,983040,2193472,4329600,17318400])) (.leaf (25953048,5,[24,786432,787200,8651016])))) (.branch 2400 (.leaf (623706130,5,[18,554172432,603979776,623443986])) (.branch 2440 (.leaf (1039073310,7,[983040,69271554,138543134,554172432,1010958366])) (.leaf (10748352,4,[448,2097216,2097344,2359488]))))) (.branch 2600 (.branch 2520 (.leaf (900531008,6,[852800,69271616,554172928,873267200])) (.branch 2560 (.leaf (25428864,4,[896,16777856,17039872])) (.leaf (13369616,5,[524304,786432,4194576,4980752])))) (.branch 2640 (.leaf (30278556,6,[896,4325532,17302032,17695248])) (.branch 2680 (.leaf (1039073310,7,[983040,138543134,207814686,554172432,1006632960])) (.leaf (29223963,7,[27648,884736,1934337,2164763,17317904]))))))) (.branch 3160 (.branch 2920 (.branch 2800 (.branch 2760 (.leaf (892142080,6,[851968,852480,554172928,623444480,872415232])) (.leaf (21889552,5,[917504,918016,4325392,17302032]))) (.branch 2840 (.leaf (25166736,3,[896,8388880,16777744])) (.branch 2880 (.leaf (546046865,6,[17,128,896,786432,537395728])) (.leaf (30278556,6,[896,917504,17302032,25953024]))))) (.branch 3040 (.branch 2960 (.leaf (30307200,6,[896,4354176,5140608,17318400])) (.branch 3000 (.leaf (19726864,5,[851968,852480,2162704,17302032])) (.leaf (983744,5,[65600,524800,656000,983040])))) (.branch 3080 (.leaf (484900864,4,[458752,10813440,69271552])) (.branch 3120 (.leaf (337641920,4,[448,69206080,69206208,335544320])) (.leaf (1039104000,6,[983040,28114944,69273600,138573824,554188800])))))) (.branch 3400 (.branch 3280 (.branch 3200 (.leaf (32472000,7,[960,2193472,3110976,4329600,17318400])) (.branch 3240 (.leaf (29223963,7,[27648,884736,2164763,3247131,17317904])) (.leaf (16235520,5,[491520,2178048,4329472,5411840])))) (.branch 3320 (.leaf (31388701,7,[29696,950272,1999873,4329501,17317904])) (.branch 3360 (.leaf (519552000,6,[491520,34636800,69273600,380993536,503316480])) (.leaf (32472000,7,[960,983040,2193472,6518976,17318400]))))) (.branch 3520 (.branch 3440 (.leaf (1039074240,6,[960,983040,10813760,69271616,1023934976])) (.branch 3480 (.leaf (27059217,7,[17,25600,819217,1082369,17317904])) (.leaf (13385984,5,[540672,786432,4210944,4997120])))) (.branch 3560 (.leaf (32472030,7,[983040,984000,2193474,4329630,17318416])) (.branch 3600 (.leaf (17121280,3,[81920,327680,16859136])) (.leaf (18891713,4,[257,960,2113601,16794113,18891328])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc723:treeOK qn2 67422064 tc723=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z723 : V qn2 67422064 qa30 12 := prove_submatASVX (Q:=67422064) (M:=qn2) (A:=qa30) (K:=12) (target:=67422064) (ngoal:=1006319759) (m60:=qn45) (guard:=qn7) (binit:=2373548923237) (lanes:=[(30278556,7),(30307200,7),(27059225,7),(1039074270,10),(1039104960,10),(935193627,10),(31389629,10)]) (speedPick (marker5 tc723) oc723) (by decide +kernel) (bc z712 (bc z713 (bc z714 (bc z715 (bc z716 (bc z717 (bc z722 ball_nil))))))) (by decide +kernel)
lemma z724 : V 51266911215 2149980896 (inpA 3567) 12 := trC 0x6d83ce85d55324969738d81c5122486563cc7db4d124761538b79a79024675924574f8de81478a z723 (by decide +kernel)
lemma sol3567 : root 3567 := killP (Ms:=51266911215) (Ks:=12) (by decide +kernel) z724
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z725 : V 511 172 [7,56,448,73,146,292] 5 := prove_submatASV (Q:=172) (M:=511) (A:=[7,56,448,73,146,292]) (K:=5) (target:=172) (ngoal:=339) (m60:=qn0) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z726 : V 642067 82960 qa40 5 := trC 0x1033c74084c92842c5386 z725 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z727 : V 65535 2520 qa22 6 := prove_submatASV (Q:=2520) (M:=65535) (A:=qa22) (K:=6) (target:=2520) (ngoal:=63015) (m60:=qn29) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z728 : V 980925 18224 qa40 6 := trC 0x44e08230a1c648f0c344b2073cd4491c54d01c448c4c8 z727 (by decide +kernel)
lemma z729 : V 754423 66160 qa40 6 := trC 0x8600504700844a3c940b4cc002081444 z203 (by decide +kernel)
lemma z730 : V 507360 66912 qa40 6 := trC 0x3063452c728844a48940b3cc4024813c3304 z203 (by decide +kernel)
lemma z731 : V 984030 66384 qa40 6 := trC 0x860c50470c844a48940b4cc0c24810c3444 z203 (by decide +kernel)
lemma z732 : V 1014720 82752 qa40 6 := trC 0x3063452c738844a48940b4cc3824814c3444 z203 (by decide +kernel)
def tc733:TreeB:=(.branch 1120 (.branch 560 (.branch 280 (.branch 120 (.branch 40 (.leaf (9633,3,[416,1057,8448,9216])) (.branch 80 (.leaf (524977,3,[17,33,672,524816])) (.leaf (5345,3,[1,224,1057,5184])))) (.branch 200 (.branch 160 (.leaf (9633,3,[416,417,1057,9472])) (.leaf (525012,3,[84,704,524288,524816]))) (.branch 240 (.leaf (3297,3,[224,1057,2112,3072])) (.leaf (545472,3,[704,20544,524288,541184]))))) (.branch 400 (.branch 320 (.leaf (545809,3,[17,21504,525313,540688])) (.branch 360 (.leaf (196834,3,[224,65602,65730,196640])) (.leaf (9633,4,[1,1057,8448,9216])))) (.branch 480 (.branch 440 (.leaf (5345,3,[224,1057,5184,5185])) (.leaf (590546,4,[18,704,65602,524816,589824]))) (.branch 520 (.leaf (3297,3,[224,1057,2113,3072])) (.leaf (777239,4,[33793,67607,89090,540688,753664])))))) (.branch 840 (.branch 680 (.branch 600 (.leaf (200928,3,[224,4288,69696,196640])) (.branch 640 (.leaf (754423,5,[726,736,65602,524816,753697])) (.leaf (777239,6,[23,33793,67586,540688,753664])))) (.branch 760 (.branch 720 (.leaf (589842,3,[524304,589824])) (.leaf (787344,3,[896,262416,524816,787328]))) (.branch 800 (.leaf (42400,3,[416,9216,33824,41216])) (.leaf (9633,3,[416,1057,8449,9216]))))) (.branch 960 (.branch 880 (.leaf (709653,3,[21,21504,33793,704528])) (.branch 920 (.leaf (545812,3,[1044,21504,524288,540688])) (.leaf (721622,5,[65602,524816,720896,720918])))) (.branch 1040 (.branch 1000 (.leaf (590546,5,[704,524816,524944,589824])) (.leaf (754355,6,[672,32801,65538,524816,754336]))) (.branch 1080 (.leaf (608960,4,[704,84032,541184,589824,591936])) (.leaf (101376,3,[67584,98304]))))))) (.branch 1680 (.branch 1400 (.branch 1240 (.branch 1160 (.leaf (5345,3,[224,225,1057,5184])) (.branch 1200 (.leaf (296352,3,[416,33824,263424,295328])) (.leaf (271777,5,[1057,9216,262144,262560,270592])))) (.branch 1320 (.branch 1280 (.leaf (58784,4,[416,25600,33824,49152,57600])) (.leaf (754423,6,[736,65602,524816,753664,753697]))) (.branch 1360 (.leaf (787376,4,[928,262416,524816,786464,787360])) (.leaf (777239,6,[33793,67586,67607,540688,753664]))))) (.branch 1520 (.branch 1440 (.leaf (688821,4,[21,32801,524816,688128])) (.branch 1480 (.leaf (199904,4,[224,2240,3072,67648,197664])) (.leaf (101376,3,[3072,67584])))) (.branch 1600 (.branch 1560 (.leaf (744150,5,[726,23232,67650,541200,720896])) (.leaf (590546,4,[704,65618,66242,524816,589824]))) (.branch 1640 (.leaf (984030,6,[960,65602,524816,983304])) (.leaf (525208,3,[24,896,524552,524816])))))) (.branch 1960 (.branch 1800 (.branch 1720 (.leaf (710325,4,[693,21504,33825,541200,688800])) (.branch 1760 (.leaf (589842,3,[2,65538,589824])) (.leaf (9633,3,[1,416,1057,9472])))) (.branch 1880 (.branch 1840 (.leaf (608960,5,[704,541184,541312,589824])) (.leaf (984030,5,[960,65602,328030,524816,983040]))) (.branch 1920 (.leaf (15840,4,[480,2112,8448,9504])) (.leaf (550784,4,[896,25600,525312,533760,541184]))))) (.branch 2080 (.branch 2000 (.leaf (589842,3,[18,65538])) (.branch 2040 (.leaf (198880,3,[224,67648,196640,198720])) (.leaf (777239,5,[23552,33815,67586,540688,753664])))) (.branch 2160 (.branch 2120 (.leaf (524977,3,[17,672,524321,524816])) (.leaf (328130,4,[448,450,65602,262400]))) (.branch 2200 (.leaf (37905,4,[17,32768,32784,33793])) (.leaf (777239,6,[23,23552,33793,67586,540688]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc733:treeOK qn0 83824 tc733=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z733 : V qn0 83824 qa40 9 := prove_submatASVX (Q:=83824) (M:=qn0) (A:=qa40) (K:=9) (target:=83824) (ngoal:=964751) (m60:=qn25) (guard:=qn4) (binit:=37086701731) (lanes:=[(642067,6),(980925,7),(754423,7),(507360,7),(984030,7),(1014720,7)]) (speedPick (marker5 tc733) oc733) (by decide +kernel) (bc z726 (bc z728 (bc z729 (bc z730 (bc z731 (bc z732 ball_nil)))))) (by decide +kernel)
lemma z734 : V 32538623 2115440 qa62 9 := trC 0x5925d3510551614 z733 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z735 : V qn5 2115440 qa62 9 := prove_submatASV (Q:=2115440) (M:=qn5) (A:=qa62) (K:=9) (target:=2115440) (ngoal:=31438991) (m60:=87112285931760246646623899502532662132735) (guard:=32) (binit:=31) (lanes:=[(32538623,10)]) (by decide +kernel) (bc z734 ball_nil) (by decide +kernel)
lemma z736 : V 46704459605 10754272320 qa18 9 := trC 0x9264301770d3888d320471878e7894d08d57cb2c611168211624c7147c56d96cf84a z735 (by decide +kernel)
lemma z737 : V qn0 9787 qa62 8 := trC 0x0 z214 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z738 : V qn5 2106939 qa62 9 := prove_submatASV (Q:=2106939) (M:=qn5) (A:=qa62) (K:=9) (target:=2106939) (ngoal:=31447492) (m60:=qn51) (guard:=32) (binit:=32) (lanes:=[(qn0,9)]) (by decide +kernel) (bc z737 ball_nil) (by decide +kernel)
lemma z739 : V 50896697981 15049271360 qa18 9 := trC 0x920177080cd3838d30d87893ce3c43d46d96ca54f8458518566c714c6c28d57c680b7c1 z738 (by decide +kernel)
lemma z740 : V 16498356072 15049206848 qa18 9 := trC 0x65268e20258628a71128d7817c56090d459058480854c39318f68354784b z476 (by decide +kernel)
lemma z741 : V 506895 40973 qa73 6 := trC 0x2c330428134240b44c3c948a347448405306 z127 (by decide +kernel)
lemma z742 : V 912411 40985 qa73 6 := trC 0x2c338428134240b4cc3c948a347108405386 z127 (by decide +kernel)
def tc743:TreeB:=(.branch 320 (.branch 160 (.branch 80 (.branch 40 (.leaf (4758,3,[22,528,640,4228])) (.leaf (4263,3,[7,33,160,4228]))) (.branch 120 (.leaf (20630,3,[22,4228,16528])) (.leaf (5255,3,[7,1027,1153,4228])))) (.branch 240 (.branch 200 (.leaf (164871,3,[7,33793,33795,163844])) (.leaf (304139,4,[11,9216,33793,270344,294912]))) (.branch 280 (.leaf (304128,3,[270336,294912])) (.leaf (506895,6,[15,33793,270344,495620]))))) (.branch 480 (.branch 400 (.branch 360 (.leaf (910362,6,[26,33792,270344,540688,884762])) (.leaf (304139,5,[11,270344,270346,294912]))) (.branch 440 (.leaf (744150,5,[704,135300,541200,720896,720918])) (.leaf (912411,6,[27,33793,270344,901136])))) (.branch 560 (.branch 520 (.leaf (304128,3,[1024,33792,294912])) (.leaf (236775,6,[7,33825,135300,229376,229600]))) (.branch 600 (.leaf (20630,3,[22,4228,16400,16530])) (.leaf (912411,6,[27,33793,540688,642067,884736]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc743:treeOK qn0 41373 tc743=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z743 : V qn0 41373 qa73 9 := prove_submatASVX (Q:=41373) (M:=qn0) (A:=qa73) (K:=9) (target:=41373) (ngoal:=1007202) (m60:=qn25) (guard:=2080) (binit:=2210) (lanes:=[(506895,7),(912411,7)]) (speedPick (marker5 tc743) oc743) (by decide +kernel) (bc z741 (bc z742 ball_nil)) (by decide +kernel)
lemma z744 : V 60812423293 25771089984 qa18 9 := trC 0x8c5cf8cd10b88e0116d48d20107530c754a0085095c28458830c18c4 z743 (by decide +kernel)
lemma z745 : V 55567153751 19327559746 qa18 9 := trC 0x8c8cf4cd10b88e01149201075370778a7c87860498c2885701744 z743 (by decide +kernel)
lemma z746 : V 30748395645 30066018368 qa18 9 := trC 0x8c5cf4cd10b88e0116d44920107530c754a8085095c28450c1744 z743 (by decide +kernel)
lemma z747 : V 60129384383 23640245378 qa18 11 := trC 0x958d64d311489701b31c11931e41a31d4032048812868821c530978a7c71cc78888b30f80d8d288e z316 (by decide +kernel)
lemma z748 : V 1044735 32925 qa63 6 := trC 0x34a38b3093cc44e48f40d4d0 z173 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z749 : V qn0 36253 qa63 7 := prove_submatASV (Q:=36253) (M:=qn0) (A:=qa63) (K:=7) (target:=36253) (ngoal:=1012322) (m60:=qn27) (guard:=32) (binit:=32) (lanes:=[(1044735,7)]) (by decide +kernel) (bc z748 ball_nil) (by decide +kernel)
lemma z750 : V 519552480 8824224 qa31 7 := trC 0x54e6922c618240a58f6d33071c368b50d6516852c13c95d07145485c46cc z749 (by decide +kernel)
lemma z751 : V 1044735 16604 qa63 6 := trC 0x34a30b3c938c44e40f4cd4900460070c50880c30c1 z173 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z752 : V qn0 17884 qa63 7 := prove_submatASV (Q:=17884) (M:=qn0) (A:=qa63) (K:=7) (target:=17884) (ngoal:=1030691) (m60:=qn25) (guard:=32) (binit:=32) (lanes:=[(1044735,7)]) (by decide +kernel) (bc z751 ball_nil) (by decide +kernel)
lemma z753 : V 935166843 8684344 qa31 7 := trC 0x54e69240a18650d6513c918561075418474c6485cf71318370b607 z752 (by decide +kernel)
lemma z754 : V 1039074240 8782720 qa31 6 := trC 0x54a60b5895cc68e74f6cd7104064c74454884c2543481584 z173 (by decide +kernel)
lemma z755 : V 1073741792 8841120 qa31 9 := trC 0x5515926145105d36966d77596557182c730838a28634968c6cd74f64b70e6826c3745641704 z192 (by decide +kernel)
lemma z756 : V 16236000 271776 qa0 6 := trC 0x40a44b3c948c54e58f50d5d04865074455485025434815c4 z173 (by decide +kernel)
lemma z757 : V 29223963 287768 qa0 6 := trC 0x40a3cb4c948c54e50f60d5d00460070c84825c3501544 z173 (by decide +kernel)
lemma z758 : V 32441310 263064 qa0 6 := trC 0x40a44b4c948c54e58f60d5d00460870c80820c34014c4 z173 (by decide +kernel)
lemma z759 : V 236768 1184 qa0 3 := trC 0x4094483c72c63052843c34422c1 z162 (by decide +kernel)
lemma z760 : V 623219 560 qa0 3 := trC 0x4093c84c70460050044c3241 z162 (by decide +kernel)
lemma z761 : V 744128 17024 qa0 3 := trC 0x4094484c72c63053844c3442241 z162 (by decide +kernel)
lemma z762 : V 777975 18096 qa0 6 := trC 0x40f44e4cd0470860082cb4ca4090430020044c1 z167 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z763 : V qn5 288696 qa0 9 := prove_submatASV (Q:=288696) (M:=qn5) (A:=qa0) (K:=9) (target:=288696) (ngoal:=33265735) (m60:=qn43) (guard:=qn33) (binit:=152116560275618) (lanes:=[(16236000,7),(29197179,7),(29223963,7),(32441310,7),(236768,4),(623219,4),(744128,4),(777975,7)]) (by decide +kernel) (bc z756 (bc z310 (bc z757 (bc z758 (bc z759 (bc z760 (bc z761 (bc z762 ball_nil)))))))) (by decide +kernel)
lemma z764 : V 1072726015 8415160 qa31 9 := trC 0x5515925106145d36966d7655759718 z763 (by decide +kernel)
lemma z765 : V 1073740831 8840216 qa31 9 := trC 0x5515925106145d36966d76557597182c730828638a34968c6cd64b74f70e z314 (by decide +kernel)
lemma z766 : V 24895223 181936 qa31 8 := trC 0x5522ca40e18659330b54f1c75113093cd1c56141c454c610548 z245 (by decide +kernel)
def tc767:TreeB:=(.branch 1280 (.branch 640 (.branch 320 (.branch 160 (.branch 80 (.branch 40 (.leaf (1606240,3,[608,524800,557056,1081376])) (.leaf (17859168,3,[608,1081376,16810496]))) (.branch 120 (.leaf (1283072,3,[5120,135168,229376,1082368])) (.leaf (16798400,3,[704,4224,20480,16794112])))) (.branch 240 (.branch 200 (.leaf (17826416,3,[608,1048624,1048672,16777744])) (.leaf (20972240,3,[704,4194448,4194496,16777744]))) (.branch 280 (.leaf (1053920,3,[224,5120,5248,1049632])) (.leaf (28312416,4,[864,1048608,16777728,25166592]))))) (.branch 480 (.branch 400 (.branch 360 (.leaf (20988608,3,[704,4194432,4210816,16794112])) (.leaf (813957696,4,[576,277086208,537133568,805569024]))) (.branch 440 (.leaf (28312416,4,[864,1048608,9437472,16777728])) (.leaf (277883904,4,[11264,1049600,268446720,276832256])))) (.branch 560 (.branch 520 (.leaf (1039074240,6,[960,983040,277086464,554172928,1010958464])) (.leaf (31458240,4,[960,4194432,16777728,25166592]))) (.branch 600 (.leaf (671220416,3,[576,704,134348928,537002496])) (.leaf (935166816,5,[864,34635808,277086464,554533376,923271680])))))) (.branch 960 (.branch 800 (.branch 720 (.branch 680 (.leaf (15729120,4,[480,1048608,4194432,9437472])) (.leaf (31458240,4,[960,4194432,12583296,16777728]))) (.branch 760 (.leaf (411041992,4,[192,134217864,276824072,402653320])) (.leaf (541196992,3,[704,4325504,4325568,537002496])))) (.branch 880 (.branch 840 (.leaf (380633440,4,[352,276824320,346030400,369098752])) (.leaf (21103296,3,[704,4325504,16777728,16908800]))) (.branch 920 (.leaf (935166816,6,[864,884736,277086464,554172928,907051040])) (.leaf (899679040,4,[832,276824320,346030400,872415232]))))) (.branch 1120 (.branch 1040 (.branch 1000 (.leaf (29360832,3,[704,4194432,12583104,25166336])) (.leaf (24141536,5,[736,23552,5248160,16794112,20992640]))) (.branch 1080 (.leaf (17826416,3,[608,1048608,1048624,16777744])) (.leaf (537920112,3,[608,1048608,1048688,536871440])))) (.branch 1200 (.branch 1160 (.leaf (15729120,4,[480,1048608,4194432,12583296])) (.leaf (1038091230,6,[30,960,138412164,276824328,1023410704]))) (.branch 1240 (.leaf (310476808,4,[98304,33587208,276824072,302022664])) (.leaf (135496704,3,[229376,1082368,1147904,134349824]))))))) (.branch 1920 (.branch 1600 (.branch 1440 (.branch 1360 (.branch 1320 (.leaf (484900864,4,[458752,277086208,346357760,469762048])) (.leaf (20972240,3,[704,4194448,16777744,16777808]))) (.branch 1400 (.leaf (519552000,6,[15360,491520,34636800,277094400,507645952])) (.leaf (5244128,3,[224,1049632,4194432,4195456])))) (.branch 1520 (.branch 1480 (.leaf (935166816,6,[864,34635808,277086464,554533376,905969664])) (.leaf (29360832,3,[704,12583040,16777728,25166400]))) (.branch 1560 (.leaf (38454272,4,[540672,688128,4325376,4342784,33588224])) (.leaf (17859168,3,[608,1081376,16777728,16810496]))))) (.branch 1760 (.branch 1680 (.branch 1640 (.leaf (519060960,6,[480,15360,138416256,276832512,504366112])) (.leaf (671089360,3,[64,704,134217872,536871440]))) (.branch 1720 (.leaf (1038091230,6,[960,138412190,276824328,553648656,1006632960])) (.leaf (934308891,6,[27,27648,34604033,276832264,922763280])))) (.branch 1840 (.branch 1800 (.leaf (1053920,3,[224,4224,5120,1049632])) (.leaf (934282107,6,[864,34603067,276824328,553648656,905969664]))) (.branch 1880 (.leaf (21103296,3,[704,4325504,16777728,16908864])) (.leaf (26215008,3,[608,9437216,16777728,25166400])))))) (.branch 2240 (.branch 2080 (.branch 2000 (.branch 1960 (.leaf (24894464,6,[23552,753664,1082368,17317888,21647360])) (.leaf (1039074240,5,[960,138543232,277086464,554631680,1023934976]))) (.branch 2040 (.leaf (27263002,3,[26,2097154,16777232])) (.leaf (24894464,6,[23552,753664,1082368,4329472,21647360])))) (.branch 2160 (.branch 2120 (.leaf (934308891,5,[27648,34604059,276832264,553664528,907019265])) (.leaf (537971712,3,[19456,1082368,1084416,536920064]))) (.branch 2200 (.leaf (815057920,5,[19456,1082368,9440256,277086208,537182208])) (.leaf (1038091230,5,[960,138412190,276824328,553648656,1010827396]))))) (.branch 2400 (.branch 2320 (.branch 2280 (.leaf (31458270,5,[960,4194462,16777744,25166616])) (.leaf (427843584,4,[16793600,134242304,276832256,402677760]))) (.branch 2360 (.leaf (570425968,3,[64,608,33554480,536871440])) (.leaf (484456896,5,[14336,14784,138416256,276832512,469762048])))) (.branch 2480 (.branch 2440 (.leaf (541065936,3,[704,4194432,4194512,536871440])) (.leaf (26233856,3,[19456,1049600,9440256,25182208]))) (.branch 2520 (.leaf (17878016,4,[19456,1051648,1082368])) (.branch 2560 (.leaf (32538592,6,[992,31744,5248160,9446688,16794112])) (.leaf (28339227,5,[27648,1049627,16793616,25190424])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc767:treeOK qn2 8841144 tc767=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z767 : V qn2 8841144 qa31 11 := prove_submatASVX (Q:=8841144) (M:=qn2) (A:=qa31) (K:=11) (target:=8841144) (ngoal:=1064900679) (m60:=qn50) (guard:=qn7) (binit:=2372458137827) (lanes:=[(519552480,8),(935166843,8),(1039074240,7),(1073741792,10),(1072726015,10),(1073740831,10),(24895223,9)]) (speedPick (marker5 tc767) oc767) (by decide +kernel) (bc z750 (bc z753 (bc z754 (bc z755 (bc z764 (bc z765 (bc z766 ball_nil))))))) (by decide +kernel)
lemma z768 : V 68652301711 32230255746 qa18 11 := trC 0x9601b64270c0d13878d731c20378d3d23484d549a8c17cb8107065d979e7c55cf21484a89879d34448e213809 z767 (by decide +kernel)
namespace Layer769
def packC (f: Entry → Nat) (l:List Entry):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 37)) l
def gword (rep mask p q r s t hi w:Nat):Nat:=
 stT (Nat.land mask (Nat.mul w rep)) fun v=>
 stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
 stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun a=>
 Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 36))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat a)))) 31)
def sumgrade (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def packed5 (rep mask p q r s t lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (sumgrade (gword rep mask p q r s t (Nat.shiftLeft rep 36)) ws))
def marker5 (t:TreeB):Nat → List W → Nat:=
 let a:=listB t
 let col:=fun (i:Nat)=>packC (fun b=>b.2.2.getD i 0) a
 stT (packC (fun _=>1) a) fun rep=>
 stT (packC Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (packC (fun b=>b.2.1) a) fun k=>packed5 rep m p q r s t k
lemma joinTree {t u:TreeB} {a:Nat} (x:treeOK qn1 qn3 t=true) (y:treeOK qn1 qn3 u=true):
 treeOK qn1 qn3 (.branch a t u)=true:=by rw [treeOK,x,y];rfl
def stg0:TreeB:=(.branch 111 (.branch 37 (.leaf (8665449536,3,[67108928,67109888, qn12, qn13])) (.branch 74 (.leaf (34359795808,3,[96,24640,32800,34359779328])) (.leaf (8883552320,3,[285212736, qn12,8615100416])))) (.branch 185 (.branch 148 (.leaf (4295510112,3,[18496,4294967392,4295493632])) (.leaf (42958087168,3,[8589959168, qn13,34359747584]))) (.branch 222 (.leaf (8631897088,3,[33557504,8589953024, qn13])) (.leaf (2416461888,3,[18496,2148009984,2415919168])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg0:treeOK qn1 qn3 stg0=true:=by decide +kernel
def stg7:TreeB:=(.branch 407 (.branch 333 (.branch 296 (.leaf (604045440,3,[536871040,536936448])) (.leaf (8665449536,3,[67109952, qn12, qn13]))) (.branch 370 (.leaf (34359795808,3,[24640,32864,34359779328])) (.leaf (44319170572,6,[1358954496,1361084424,8589959168,8617197568,35433521152])))) (.branch 481 (.branch 444 (.leaf (8799732800,6,[67174464,134283264,201393152, qn12,8732541952])) (.leaf (52077629488,5,[1081376,536940544,17717788672,52077563904]))) (.branch 518 (.leaf (34359828560,3,[24640,65616,34359812096])) (.leaf (3221776384,3,[26624,1073750016,2148009984,3221225472])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg7:treeOK qn1 qn3 stg7=true:=by decide +kernel
def stg15:TreeB:=(.branch 703 (.branch 629 (.branch 592 (.leaf (19865076242,5,[537198592,2147484162,17716740098,19865010178])) (.leaf (40802746376,3,[4295000072,6442975232,36507254784]))) (.branch 666 (.leaf (17716758528,3,[536872960,17716740096])) (.leaf (17876189714,5,[16777730,671154176,17716740098,17876123650])))) (.branch 777 (.branch 740 (.leaf (608336,3,[18496,65616,591872])) (.leaf (43094503549,6,[65648,8589959232,8734707713,8734740521,34359783424]))) (.branch 814 (.leaf (8883552320,4,[0, qn12,8598339584,8615100416])) (.leaf (8602536960,3,[4195328,4196352,8589953024, qn13])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg15:treeOK qn1 qn3 stg15=true:=by decide +kernel
def stg23:TreeB:=(.branch 999 (.branch 925 (.branch 888 (.leaf (44319171196,6,[2130552,1361085048,8589959232,8617197568,35433521152])) (.leaf (26306691072,3,[9126805504,17716740096]))) (.branch 962 (.leaf (2148026944,4,[576,16960,18496,2147484160])) (.leaf (52077629488,4,[536940544,17717821472,52077563904])))) (.branch 1073 (.branch 1036 (.leaf (25778866180,4,[526336,8590084096,8598323200,25778323456])) (.leaf (8724234320,3,[65616, qn12,8724217856]))) (.branch 1110 (.leaf (52076703825,7,[155712,536940545,17716871168,17716936784,34359750656])) (.leaf (42958087168,4,[8589959168, qn13,8598339584])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg23:treeOK qn1 qn3 stg23=true:=by decide +kernel
def stg31:TreeB:=(.branch 1295 (.branch 1221 (.branch 1184 (.leaf (43060880764,6,[100664688,102794616,8589959232,8600421376,34359779584])) (.leaf (44451328597,6,[66128,8589959232,8749318144,35567775745,35852988929]))) (.branch 1258 (.leaf (7804059648,6,[1073774592,1092648960,3506438144,4297097216,6442975232])) (.leaf (25778866180,4,[526336,8590084096,8598323200,17180526592])))) (.branch 1369 (.branch 1332 (.leaf (7518846984,5,[2097152,1075871744,3221225472,4297097224,6445072384])) (.leaf (34359828560,4,[16464,24640,65616]))) (.branch 1406 (.leaf (12933680140,6,[4297064456,4299687936,4334814216,8589953024,8600421376])) (.leaf (30748329997,6,[4298113032,4966844417,8590084096,8734638080,17717919744])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg31:treeOK qn1 qn3 stg31=true:=by decide +kernel
def stg39:TreeB:=(.branch 1591 (.branch 1517 (.branch 1480 (.leaf (7535624200,6,[18874368,1092648960,3238002688,4297097224,6442975232])) (.leaf (8724234320,4,[16464,65616, qn12]))) (.branch 1554 (.leaf (46502800644,6,[37750016,3506438144,8589961216,10767305728,37585692928])) (.leaf (17717741653,6,[65616,537724929,17716871168,17716889664])))) (.branch 1665 (.branch 1628 (.leaf (8598349056,3,[1280,8448,8589959168, qn13])) (.leaf (60669616136,6,[3178504,8589959168,9128902656,17717788672,34359779328]))) (.branch 1702 (.leaf (6736576512,3,[2432696320,4320133120,6442975232])) (.leaf (52076703829,6,[65616,17716871168,17716895808,34896687105])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg39:treeOK qn1 qn3 stg39=true:=by decide +kernel
def stg47:TreeB:=(.branch 1887 (.branch 1813 (.branch 1776 (.leaf (36507772928,4,[26624,542720,2148009984])) (.leaf (11136421460,6,[104859216,2152204288,2537555536, qn28,8615101440]))) (.branch 1850 (.leaf (2416461888,3,[18496,542720,2148009984,2415919168])) (.leaf (8665449536,4,[67108928,67109888,67125312, qn12])))) (.branch 1961 (.branch 1924 (.leaf (44319171196,6,[2129960,1358955120,8589959232,8617197568,35718734448])) (.leaf (608336,4,[16464,18496,65616]))) (.branch 1998 (.leaf (13000789116,6,[104858736,4297064488, qn28,8600421376,12900109312])) (.leaf (60674826240,5,[536870912,8589959168,26315063296,52076486656])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg47:treeOK qn1 qn3 stg47=true:=by decide +kernel
def stg55:TreeB:=(.branch 2183 (.branch 2109 (.branch 2072 (.leaf (18001952768,3,[553648128,17716740096])) (.leaf (20132659200,3,[2684354560,17716740096]))) (.branch 2146 (.leaf (9009447489,5,[66112,134283265,419496449,8740929536])) (.leaf (6843532860,6,[27264000,104859184,2432696832,4297064488,6547834416])))) (.branch 2257 (.branch 2220 (.leaf (37850282581,6,[26688,66128,3489661440,35433820161,37581830145])) (.leaf (8631897088,4,[8589953024, qn13,8598339584]))) (.branch 2294 (.leaf (44319171196,6,[2129960,1358955120,8589959232,8617197568,35433521152])) (.leaf (2148026944,3,[576,18496,2147484160,2148009984])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg55:treeOK qn1 qn3 stg55=true:=by decide +kernel
def stg63:TreeB:=(.branch 2479 (.branch 2405 (.branch 2368 (.leaf (30076979212,5,[4298113032,8590084096,8600420352,12895913984,25781469184])) (.leaf (42958087168,4,[8589959168,34359747584,34359762944]))) (.branch 2442 (.leaf (13000789116,6,[104858624,4299687936,4364173432, qn28,8600421376])) (.leaf (2445280256,4,[4195328,12583936,25166848,2151677952])))) (.branch 2553 (.branch 2516 (.leaf (13000789116,6,[104858624,4299687936,4364173432, qn28,12900109312])) (.leaf (26449494101,6,[65616,9269477377,17716871168,26306822208]))) (.branch 2590 (.leaf (17717741653,5,[65616,149568,537724929,17717725185])) (.leaf (6843532860,6,[104858624,2432696832,4364173880,4389340728,6447169536])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg63:treeOK qn1 qn3 stg63=true:=by decide +kernel
def stg71:TreeB:=(.branch 2775 (.branch 2701 (.branch 2664 (.leaf (2152220736,4,[18496,4194368,2151678016,2152204288])) (.leaf (34359795808,4,[96,16480,24640,32800]))) (.branch 2738 (.leaf (8665449536,4,[67108928, qn12, qn13,8598339648])) (.leaf (37850216453,6,[292865,2148272128,3489927169,35433492480])))) (.branch 2849 (.branch 2812 (.leaf (43094437901,6,[136351753,8724180993,8734638080,34359783424])) (.leaf (3548382208,5,[25166848,1073741824,3254780928,3506438144]))) (.branch 2886 (.leaf (8631897088,4,[33557504,33572864,8589953024])) (.leaf (25879004372,5,[100664528,8590082112, qn13,25778324608])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg71:treeOK qn1 qn3 stg71=true:=by decide +kernel
def stg79:TreeB:=(.branch 3071 (.branch 2997 (.branch 2960 (.leaf (528549397,6,[67174928,159384576,234947585,419496449])) (.leaf (22162441344,6,[4195456,671350784,4298113024,17717788800,17862493312]))) (.branch 3034 (.leaf (25816616068,5,[4720640,37749888,8590084096,8603044864,17184721024])) (.leaf (6711738941,6,[66096,2416247297,4295295017,6443237376])))) (.branch 3145 (.branch 3108 (.leaf (8838270037,6,[67174480,139266049,239930369, qn28,8737590273])) (.leaf (13030410253,5,[134479873,4295755776,4297064456,8724432897,8734638080]))) (.branch 3182 (.leaf (47390193677,6,[4429977601,8589961216,13029638152,34494263297])) (.leaf (26449494101,5,[16468,65616,8590082112,9269477377,26449477633])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg79:treeOK qn1 qn3 stg79=true:=by decide +kernel
def stg87:TreeB:=(.branch 3367 (.branch 3293 (.branch 3256 (.leaf (60812357645,6,[8590090240,9271513089,9272594441,17717919744,34359783424])) (.leaf (25816616068,5,[4720640,38276224,8590084096, qn13,17184721024]))) (.branch 3330 (.leaf (8667587904,6,[41216,67110144,69238848,8589959232,8600421376])) (.leaf (2479358980,4,[25166848,46662660,2185757696])))) (.branch 3441 (.branch 3404 (.leaf (8833287253,4,[67174480,100680788, qn12,8732607489])) (.leaf (12887541760,3,[4295493632,4297064448,8589953024,8592031744]))) (.branch 3478 (.leaf (3490203712,5,[18496,1073741824,3221751808,3489660992])) (.leaf (22162441344,6,[4195456,671350784,4298113024,17717788800,22017736832])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg87:treeOK qn1 qn3 stg87=true:=by decide +kernel
def stg95:TreeB:=(.branch 3663 (.branch 3589 (.branch 3552 (.leaf (1495372329,6,[66080,134287361,136417321,153092096,1073778688])) (.leaf (8838270037,6,[67174480,104858624,139266049, qn28,8737590273]))) (.branch 3626 (.leaf (51540289540,4,[157696,526336,17180526592,34359746560])) (.leaf (8883552320,4,[268451904,285212736, qn12])))) (.branch 3737 (.branch 3700 (.leaf (42958118912,3,[8589959168,8598355968,34359779328])) (.leaf (52076703829,5,[16468,65616,155712,34896687105]))) (.branch 3774 (.leaf (22013757565,7,[65648,149568,4832692225,17717919744,22012887080])) (.leaf (13030475901,6,[65648,4297064488, qn28,8734965761,13030459393])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg95:treeOK qn1 qn3 stg95=true:=by decide +kernel
def stg103:TreeB:=(.branch 3959 (.branch 3885 (.branch 3848 (.leaf (25778735104,3,[8589953024,17180395520,25778192384])) (.leaf (60809179141,5,[8590090240,8732557317,9269415937,17716871168]))) (.branch 3922 (.leaf (20133661271,6,[149568,2148272128,2415985234,2953118291,17717198851])) (.leaf (60669616136,6,[3178504,8589959168,17717788672,34359779328,51540713480])))) (.branch 4033 (.branch 3996 (.leaf (52076703829,5,[65616,155712,17180016724,17716940801])) (.leaf (13030475901,6,[65648, qn28,8734965761,13029933097,13030459393]))) (.branch 4070 (.leaf (43125863685,6,[167777537,8724180993,8732541952,34359750912])) (.leaf (55835131912,3,[4295000072,21475360768,51539640320])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg103:treeOK qn1 qn3 stg103=true:=by decide +kernel
def stg111:TreeB:=(.branch 4255 (.branch 4181 (.branch 4144 (.leaf (13030475901,6,[65648,134545409,4295755776, qn28,13029605416])) (.leaf (26063553110,5,[285213266,8590082112,8615100416,25795100674]))) (.branch 4218 (.leaf (17507025920,3,[25166848,17213424640,17465081856])) (.leaf (60668698624,6,[2129920,8590090240,8592031744,17716871168,34896650240])))) (.branch 4329 (.branch 4292 (.leaf (17717741653,6,[65616,149568,537198593,17180016724,17716871168])) (.leaf (26487966853,6,[676071425,709627009,8590084096,8732541952,17716871296]))) (.branch 4366 (.leaf (60812357645,6,[3178504,8590090240,9271513089,17717919744,35030872065])) (.leaf (43193038165,7,[67174480,8589959232,8732541952,34494034177,34594698497])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg111:treeOK qn1 qn3 stg111=true:=by decide +kernel
def stg119:TreeB:=(.branch 4551 (.branch 4477 (.branch 4440 (.leaf (17717741653,5,[16468,65616,149568,537724929])) (.leaf (7525138440,5,[8388608,1073774592,3221225472,4303388680,6451363840]))) (.branch 4514 (.leaf (38837982477,6,[37750016,4297097224,4444656641,34504742145])) (.leaf (34359795808,4,[24640,32800,34359779328,34359795712])))) (.branch 4625 (.branch 4588 (.leaf (9017836117,5,[285278800,419496529,8724234305,8749318144])) (.leaf (12885444704,5,[4294967392,4295493632,4295510112, qn28]))) (.branch 4662 (.leaf (8883560512,5,[285212736,8589959232,8615100416,8883552320])) (.leaf (20133661271,7,[66128,149568,2685208577,17716871170,20132790786])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg119:treeOK qn1 qn3 stg119=true:=by decide +kernel
def tc769:TreeB:=(.branch 2331 (.branch 1147 (.branch 555 (.branch 259 stg0 stg7) (.branch 851 stg15 stg23)) (.branch 1739 (.branch 1443 stg31 stg39) (.branch 2035 stg47 stg55))) (.branch 3515 (.branch 2923 (.branch 2627 stg63 stg71) (.branch 3219 stg79 stg87)) (.branch 4107 (.branch 3811 stg95 stg103) (.branch 4403 stg111 stg119))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc769:treeOK qn1 qn3 tc769=true:=(joinTree (a:=2331) (joinTree (a:=1147) (joinTree (a:=555) (joinTree (a:=259) ostg0 ostg7) (joinTree (a:=851) ostg15 ostg23)) (joinTree (a:=1739) (joinTree (a:=1443) ostg31 ostg39) (joinTree (a:=2035) ostg47 ostg55))) (joinTree (a:=3515) (joinTree (a:=2923) (joinTree (a:=2627) ostg63 ostg71) (joinTree (a:=3219) ostg79 ostg87)) (joinTree (a:=4107) (joinTree (a:=3811) ostg95 ostg103) (joinTree (a:=4403) ostg111 ostg119))))
abbrev coreR : List St := (((mkInpwA qn1 qn3 [(46704459605,10),(50896697981,10),(16498356072,10),(60812423293,10),(55567153751,10),(30748395645,10),(60129384383,12),(68652301711,12)] qa18).sublists.filter (okRoot qn48 qn33 147441455085795 13)).map (fun l=>⟨0,Nat.sub 147441455085795 (sumC l),l⟩))
abbrev kidsR := coreR.flatMap (kidsL qn1 qn48 qn33 12)
abbrev funR (i:Nat) (z:St):Bool:= !vetoF (speedB tc769 (marker5 tc769)) qn1 qn3 36489155389 qn48 qn33 i z.ls z.pz z.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece0:((kidsR.drop 0).take 2).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece2:((kidsR.drop 2).take 1).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece3:((kidsR.drop 3).take 5).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece8:((kidsR.drop 8).take 1).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece9:((kidsR.drop 9).take 4).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece13:((kidsR.drop 13).take 3).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece16:((kidsR.drop 16).take 5).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece21:(kidsR.drop 21).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wholer:coreR.all (funR 13)=true:=expandV (speedB tc769 (marker5 tc769)) qn1 qn3 36489155389 qn48 qn33 10 coreR (by decide +kernel) (glueSlice (xs:=kidsR) (p:=funR 12) (d:=0) piece0 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=2) piece2 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=3) piece3 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=8) piece8 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=9) piece9 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=13) piece13 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=16) piece16 piece21)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z769 : V qn1 qn3 qa18 13 := prove_submatASVX (Q:=qn3) (M:=qn1) (A:=qa18) (K:=13) (target:=qn3) (ngoal:=36489155389) (m60:=qn48) (guard:=qn33) (binit:=147441455085795) (lanes:=[(46704459605,10),(50896697981,10),(16498356072,10),(60812423293,10),(55567153751,10),(30748395645,10),(60129384383,12),(68652301711,12)]) (speedPick (marker5 tc769) oc769) (by decide +kernel) (bc z736 (bc z739 (bc z740 (bc z744 (bc z745 (bc z746 (bc z747 (bc z768 ball_nil)))))))) wholer
end Layer769
open Layer769 (z769)
lemma z770 : V qn1 2422677232 (inpA 3823) 13 := trC 0x6836e461475864572380184d7937d171e69a0c981714b05b04839d3df86045934a84250455056139644639518c1a2 z769 (by decide +kernel)
lemma sol3823 : root 3823 := killP (Ms:=qn1) (Ks:=13) (by decide +kernel) z770
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma all13 : SubRefute CELL_FULL 13 := finish (bc sol2015 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3039 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3551 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3807 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3935 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3999 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4063 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))
end PEqualNP.Outside.V_meta_124702__k14_aux
namespace PEqualNP.Outside.V_meta_124702__k14_aux
namespace Wit
open PEqualNP.CircuitLowerBounds
def wit:Circuit:=⟨[⟨.or,[5,8]⟩,⟨.and,[6,2]⟩,⟨.or,[1,13]⟩,⟨.and,[7,5]⟩,⟨.or,[0,2]⟩,⟨.or,[6,9]⟩,⟨.or,[10,14]⟩,⟨.and,[17,3]⟩,⟨.and,[16,11]⟩,⟨.or,[18,20]⟩,⟨.or,[19,21]⟩,⟨.not,[12]⟩,⟨.and,[23,22]⟩,⟨.or,[24,15]⟩],25⟩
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
 PEqualNP.Represents.Represents (fun (i j:Fin 6) => Nat.testBit 2422677232 (6 * i.val+j.val)) C):=by
 exact ⟨wit,legal,earlier,oneNot,by decide,by decide +kernel⟩
end
end PEqualNP.Outside.V_meta_124702__k14_aux
theorem PEqualNP.Outside.V_meta_124702__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2422677232 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2422677232 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_124702__k14_aux.upper14, ?_⟩
  intro C hf rb _ hr
  exact PEqualNP.Outside.V_meta_124702__k14_aux.lower PEqualNP.Outside.V_meta_124702__k14_aux.all13 C hf rb hr
