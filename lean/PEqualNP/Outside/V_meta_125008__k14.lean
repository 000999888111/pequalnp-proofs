import PEqualNP.Defs
import PEqualNP.Defs.NotBracket
namespace PEqualNP.Outside.V_meta_125008__k14_aux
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
def TARGET_FULL : ℕ := 5151988981
lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]
def allCells : List (Fin 6 × Fin 6) := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (0, 4), (1, 4), (2, 4), (3, 4), (4, 4), (5, 4), (0, 3), (1, 3), (2, 3), (3, 3), (4, 3), (5, 3), (0, 5), (1, 5), (2, 5), (3, 5), (4, 5), (5, 5)]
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
lemma hGOAL_eq : enc (allCells.map (fun p => (14210503455 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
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
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (14210503455 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
      (14210503455 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125008__k14_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125008__k14_aux
namespace PEqualNP.Outside.V_meta_125008__k14_aux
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
end PEqualNP.Outside.V_meta_125008__k14_aux
namespace PEqualNP.Outside.V_meta_125008__k14_aux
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
def Y (j:Nat):Nat:=5151988981+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& CELL_FULL=TARGET_FULL) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [hCELL_def,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=5151988981 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=5151988981+68719476736*j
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
end PEqualNP.Outside.V_meta_125008__k14_aux
namespace PEqualNP.Outside.V_meta_125008__k14_aux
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
end PEqualNP.Outside.V_meta_125008__k14_aux
namespace PEqualNP.Outside.V_meta_125008__k14_aux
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
end PEqualNP.Outside.V_meta_125008__k14_aux
namespace PEqualNP.Outside.V_meta_125008__k14_aux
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
abbrev qa1:List Nat:=[31,992,31744,33825,67650,270600,541200]
abbrev qa2:List Nat:=[15,240,3840,4369,8738,34952]
abbrev qa3:List Nat:=[7,56,448,73,146]
abbrev qa4:List Nat:=[15,240,61440,4369,17476,34952]
abbrev qa5:List Nat:=[15,240,3840,61440,4369,8738,17476]
abbrev qa6:List Nat:=[7,448,73,146]
abbrev qa7:List Nat:=[7,56,448,3584,585,1170]
abbrev qa8:List Nat:=[15,3840,273,546,1092]
abbrev qa9:List Nat:=[31,992,31744,1015808,1082401,2164802,8659208,17318416]
abbrev qa10:List Nat:=[240,3840,61440,4369,8738,17476]
abbrev qa11:List Nat:=[15,240,3840,4369,8738,17476]
abbrev qa12:List Nat:=[31,992,1015808,33825,67650,270600,541200]
abbrev qa13:List Nat:=[7,448,3584,585,1170]
abbrev qa14:List Nat:=[7,56,448,3584,585,1170,2340]
abbrev qa15:List Nat:=[56,448,73,146]
abbrev qa16:List Nat:=[15,240,3840,273,546,1092]
abbrev qa17:List Nat:=[15,3840,61440,4369,8738,34952]
abbrev qa18:List Nat:=[7,56,448,73,146,292]
abbrev qa19:List Nat:=[15,240,3840,983040,69905,279620,559240]
abbrev qa20:List Nat:=[3,48,21]
abbrev qa21:List Nat:=[63,4032,258048,16515072,17043521,34087042,68174084,272696336,545392672]
abbrev qa22:List Nat:=[7,56,146,292]
abbrev qa23:List Nat:=[15,240,3840,61440,4369,8738,17476,34952]
abbrev qa24:List Nat:=[15,240,61440,4369,8738,17476]
abbrev qa25:List Nat:=[7,56,73,292]
abbrev qa26:List Nat:=[15,240,61440,4369,8738,34952]
abbrev qa27:List Nat:=[15,240,3840,61440,4369,8738,34952]
abbrev qa28:List Nat:=[15,3840,61440,8738,17476,34952]
abbrev qa29:List Nat:=[31,992,31744,1015808,33825,67650,135300,270600]
abbrev qa30:List Nat:=[7,56,448,585,2340]
abbrev qa31:List Nat:=[31,31744,1015808,33825,67650,135300,541200]
abbrev qa32:List Nat:=[992,31744,1015808,32505856,1082401,2164802,4329604,17318416]
abbrev qa33:List Nat:=[240,3840,273,546,1092]
abbrev qa34:List Nat:=[31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208]
abbrev qa35:List Nat:=[15,240,3840,273,546,1092,2184]
abbrev qa36:List Nat:=[7,56,3584,585,1170]
abbrev qa37:List Nat:=[7,56,448,585,1170]
abbrev qa38:List Nat:=[31,992,31744,33825,67650,135300,541200]
abbrev qa39:List Nat:=[7,56,448,3584,585,2340]
abbrev qa40:List Nat:=[63,258048,16515072,1056964608,17043521,34087042,68174084,272696336,545392672]
abbrev qa41:List Nat:=[31,31744,1015808,33825,67650,135300,270600]
abbrev qa42:List Nat:=[15,240,273,1092,2184]
abbrev qa43:List Nat:=[7,56,3584,585,1170,2340]
abbrev qa44:List Nat:=[15,240,273,546,1092,2184]
abbrev qa45:List Nat:=[15,240,3840,61440,69905,139810,279620,559240]
abbrev qa46:List Nat:=[31,31744,1015808,32505856,1082401,2164802,8659208,17318416]
abbrev qa47:List Nat:=[992,31744,1015808,33825,67650,270600,541200]
abbrev qa48:List Nat:=[31,992,1015808,32505856,1082401,2164802,8659208,17318416]
abbrev qa49:List Nat:=[31,992,31744,1057,2114,4228,8456]
abbrev qa50:List Nat:=[15,240,273,546,2184]
abbrev qa51:List Nat:=[31,992,31744,1015808,33825,67650,270600,541200]
abbrev qa52:List Nat:=[240,3840,61440,4369,8738,34952]
abbrev qa53:List Nat:=[31,31744,1057,2114,4228,16912]
abbrev qa54:List Nat:=[15,3840,61440,983040,139810,279620,559240]
abbrev qa55:List Nat:=[31,31744,1015808,33825,67650,270600,541200]
abbrev qa56:List Nat:=[31,992,31744,32505856,1082401,2164802,4329604,8659208]
abbrev qa57:List Nat:=[15,3840,61440,983040,69905,139810,279620]
abbrev qa58:List Nat:=[56,448,3584,585,1170]
abbrev qa59:List Nat:=[15,240,273,546,1092]
abbrev qa60:List Nat:=[15,3840,273,1092,2184]
abbrev qa61:List Nat:=[7,56,448,585,1170,2340]
abbrev qa62:List Nat:=[15,240,61440,8738,17476,34952]
abbrev qa63:List Nat:=[7,56,3584,585,2340]
abbrev qa64:List Nat:=[15,240,546,1092,2184]
abbrev qa65:List Nat:=[15,240,3840,8738,17476,34952]
abbrev qa66:List Nat:=[56,448,3584,28672,4681,9362]
abbrev qa67:List Nat:=[31,31744,1015808,32505856,1082401,2164802,4329604,17318416]
abbrev qa68:List Nat:=[15,240,3840,61440,983040,69905,139810,279620]
abbrev qa69:List Nat:=[15,240,3840,4369,17476,34952]
abbrev qa70:List Nat:=[15,3840,546,1092,2184]
abbrev qa71:List Nat:=[240,3840,61440,8738,17476,34952]
abbrev qa72:List Nat:=[15,240,3840,273,546,2184]
abbrev qa73:List Nat:=[992,31744,1057,2114,4228,16912]
abbrev qa74:List Nat:=[56,448,3584,1170,2340]
abbrev qn0:Nat:=1048575
abbrev qn1:Nat:=34359738367
abbrev qn2:Nat:=33554431
abbrev qn3:Nat:=18446744073709551615
abbrev qn4:Nat:=545392672
abbrev qn5:Nat:=9223372036854775807
abbrev qn6:Nat:=34905131040
abbrev qn7:Nat:=68719476735
abbrev qn8:Nat:=633825300114114700748351602687
abbrev qn9:Nat:=4363141380
abbrev qn10:Nat:=2233928386592
abbrev qn11:Nat:=68719476799
abbrev qn12:Nat:=274878164992
abbrev qn13:Nat:=549772328960
abbrev qn14:Nat:=1167157362688
abbrev qn15:Nat:=1090785345
abbrev qn16:Nat:=2181570690
abbrev qn17:Nat:=8726282760
abbrev qn18:Nat:=17452565520
abbrev qn19:Nat:=755923159202
abbrev qn20:Nat:=67645734912
abbrev qn21:Nat:=137438957504
abbrev qn22:Nat:=1056964608
abbrev qn23:Nat:=893362782244
abbrev qn24:Nat:=279241048324
abbrev qn25:Nat:=1172527382528
abbrev qn26:Nat:=618475292832
abbrev qn27:Nat:=1862943900103
abbrev qn28:Nat:=274878955556
abbrev qn29:Nat:=69810262081
abbrev qn30:Nat:=139620524162
abbrev qn31:Nat:=558482096648
abbrev qn32:Nat:=1116964193296
abbrev qn33:Nat:=2272039010304
abbrev qn34:Nat:=3367267405824
abbrev qn35:Nat:=3298535215104
abbrev qn36:Nat:=79228162514264337593543950335
abbrev qn37:Nat:=1342177282210
abbrev qn38:Nat:=1168231106720
abbrev qn39:Nat:=1636382756148
abbrev qn40:Nat:=1152921504606846975
abbrev qn41:Nat:=1942403485696
abbrev qn42:Nat:=2405190860835
abbrev qn43:Nat:=2886218025642
abbrev qn44:Nat:=3573413006592
abbrev qn45:Nat:=1465663094784
abbrev qn46:Nat:=1945625509888
abbrev qn47:Nat:=91343852333181432387730302044767688728495783935
abbrev qn48:Nat:=1427247692705959881058285969449495136382746623
abbrev us4077:List Nat:=[qn11, qn12, qn13, qn14, qn15, qn16, qn9, qn17, qn18, qn6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z0 : V 15 6 [3,5] 3 := prove_submatASV (Q:=6) (M:=15) (A:=[3,5]) (K:=3) (target:=6) (ngoal:=9) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z1 : V 45 12 qa6 3 := trC 0x144143142 z0 (by decide +kernel)
lemma z2 : V 360 264 qa6 3 := trC 0x144143202181 z0 (by decide +kernel)
lemma z3 : V 432 272 qa6 3 := trC 0x1441032021c1 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z4 : V 511 286 qa6 7 := prove_submatASV (Q:=286) (M:=511) (A:=qa6) (K:=7) (target:=286) (ngoal:=225) (m60:=qn0) (guard:=133152) (binit:=145635) (lanes:=[(45,4),(360,4),(432,4)]) (by decide +kernel) (bc z1 (bc z2 (bc z3 ball_nil))) (by decide +kernel)
lemma z5 : V qn19 qn26 us4077 7 := trC 0x9461c42c59c94c75c8903041942 z4 (by decide +kernel)
lemma z6 : V qn37 qn38 us4077 7 := trC 0x9461c42c5a097c78c8903041942 z4 (by decide +kernel)
lemma z7 : V 1789928407232 1649267704000 us4077 7 := trC 0x9461c4185a097c77889c34c1482 z4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z8 : V 15 9 [3,5] 3 := prove_submatASV (Q:=9) (M:=15) (A:=[3,5]) (K:=3) (target:=9) (ngoal:=6) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z9 : V 45 33 qa6 3 := trC 0x144143142 z8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z10 : V 63 45 qa20 4 := prove_submatASV (Q:=45) (M:=63) (A:=qa20) (K:=4) (target:=45) (ngoal:=18) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z11 : V 438 306 qa6 4 := trC 0x1440822061031011c5 z10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z12 : V 511 371 qa6 7 := prove_submatASV (Q:=371) (M:=511) (A:=qa6) (K:=7) (target:=371) (ngoal:=140) (m60:=262143) (guard:=2080) (binit:=2211) (lanes:=[(45,4),(438,5)]) (by decide +kernel) (bc z9 (bc z11 ball_nil)) (by decide +kernel)
lemma z13 : V 755919488276 687195816980 us4077 7 := trC 0x9462042859c9507588903901282 z12 (by decide +kernel)
lemma z14 : V 1792076415296 1241246859328 us4077 7 := trC 0x946204185a098077889c3501482 z12 (by decide +kernel)
lemma z15 : V 54 34 qa15 3 := trC 0x84043142101 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z16 : V 511 98 qa15 7 := prove_submatASV (Q:=98) (M:=511) (A:=qa15) (K:=7) (target:=98) (ngoal:=413) (m60:=262143) (guard:=32) (binit:=35) (lanes:=[(54,4)]) (by decide +kernel) (bc z15 ball_nil) (by decide +kernel)
lemma z17 : V 962082261248 274878957568 us4077 7 := trC 0x9432012c29863844459c95075c8 z16 (by decide +kernel)
lemma z18 : V 1550483343616 279172876288 us4077 7 := trC 0x9432012c2986384445a098078c8 z16 (by decide +kernel)
lemma z19 : V 3264 1152 qa0 3 := trC 0x1c41832c2281 z8 (by decide +kernel)
lemma z20 : V 54 20 qa15 3 := trC 0x84043142101 z8 (by decide +kernel)
lemma z21 : V 390 132 qa15 3 := trC 0x840432021c1 z8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z22 : V 511 157 qa15 6 := prove_submatASV (Q:=157) (M:=511) (A:=qa15) (K:=6) (target:=157) (ngoal:=354) (m60:=qn0) (guard:=2080) (binit:=2210) (lanes:=[(54,4),(390,4)]) (by decide +kernel) (bc z20 (bc z21 ball_nil)) (by decide +kernel)
lemma z23 : V 56784 17808 qa0 6 := trC 0x1c31821013c93883072c62853c4 z22 (by decide +kernel)
lemma z24 : V 432 160 qa6 3 := trC 0x1441032021c1 z8 (by decide +kernel)
lemma z25 : V 63 46 qa6 4 := trC 0x144102101 z10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z26 : V 511 174 qa6 6 := prove_submatASV (Q:=174) (M:=511) (A:=qa6) (K:=6) (target:=174) (ngoal:=337) (m60:=qn0) (guard:=2080) (binit:=2146) (lanes:=[(432,4),(63,5)]) (by decide +kernel) (bc z24 (bc z25 ball_nil)) (by decide +kernel)
lemma z27 : V 3822 1196 qa0 6 := trC 0x1c61851c42c9288247283282281 z26 (by decide +kernel)
lemma z28 : V 57582 16556 qa0 6 := trC 0x1c61851c43c9388347383382381 z26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z29 : V 65535 17853 qa0 9 := prove_submatASV (Q:=17853) (M:=65535) (A:=qa0) (K:=9) (target:=17853) (ngoal:=47682) (m60:=qn5) (guard:=8521760) (binit:=9054373) (lanes:=[(3264,4),(56784,7),(3822,7),(57582,7)]) (by decide +kernel) (bc z19 (bc z23 (bc z27 (bc z28 ball_nil)))) (by decide +kernel)
lemma z30 : V qn27 210454708421 us4077 9 := trC 0x948207946205a1080f7ce78d9cc50b4ca489904 z29 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z31 : V 511 282 qa6 6 := prove_submatASV (Q:=282) (M:=511) (A:=qa6) (K:=6) (target:=282) (ngoal:=229) (m60:=qn0) (guard:=2080) (binit:=2210) (lanes:=[(360,4),(432,4)]) (by decide +kernel) (bc z2 (bc z3 ball_nil)) (by decide +kernel)
lemma z32 : V 45243 32818 qa0 6 := trC 0x1c61041c53c9307348343 z31 (by decide +kernel)
lemma z33 : V 53469 32852 qa0 6 := trC 0x1c61041853c9307388303302 z31 (by decide +kernel)
lemma z34 : V 61152 33376 qa0 6 := trC 0x1c61841c53c93873482c3281242 z31 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z35 : V 65535 33398 qa0 9 := prove_submatASV (Q:=33398) (M:=65535) (A:=qa0) (K:=9) (target:=33398) (ngoal:=32137) (m60:=qn5) (guard:=133152) (binit:=141474) (lanes:=[(45243,7),(53469,7),(61152,7)]) (by decide +kernel) (bc z32 (bc z33 (bc z34 ball_nil))) (by decide +kernel)
lemma z36 : V 1030805466290 549755882672 us4077 9 := trC 0x9489452c72869d04cd5cf58e98c58944b40a904041443942 z35 (by decide +kernel)
lemma z37 : V 2114210700352 1099511962688 us4077 9 := trC 0x9482c5287286a108cd88f78e9cc5c958b48a9844414038c2 z35 (by decide +kernel)
lemma z38 : V 2565 516 qa58 3 := trC 0x840032c2241 z8 (by decide +kernel)
lemma z39 : V 4039 838 qa58 6 := trC 0x860050442c92482872c3282241 z26 (by decide +kernel)
lemma z40 : V 438 278 qa15 4 := trC 0x841422062031011c5 z10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z41 : V 511 342 qa15 6 := prove_submatASV (Q:=342) (M:=511) (A:=qa15) (K:=6) (target:=342) (ngoal:=169) (m60:=qn0) (guard:=32) (binit:=33) (lanes:=[(438,5)]) (by decide +kernel) (bc z40 ball_nil) (by decide +kernel)
lemma z42 : V 511 342 qa58 6 := trC 0x0 z41 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z43 : V 4095 854 qa58 8 := prove_submatASV (Q:=854) (M:=4095) (A:=qa58) (K:=8) (target:=854) (ngoal:=3241) (m60:=qn7) (guard:=133152) (binit:=137316) (lanes:=[(2565,4),(4039,7),(511,7)]) (by decide +kernel) (bc z38 (bc z39 (bc z42 ball_nil))) (by decide +kernel)
lemma z44 : V 2083064464640 691490849792 us4077 8 := trC 0x943a0c9869c928288b4055889c180a384507 z43 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z45 : V 511 142 qa6 6 := prove_submatASV (Q:=142) (M:=511) (A:=qa6) (K:=6) (target:=142) (ngoal:=369) (m60:=qn0) (guard:=32) (binit:=34) (lanes:=[(45,4)]) (by decide +kernel) (bc z1 ball_nil) (by decide +kernel)
lemma z46 : V 511 142 qa13 6 := trC 0x0 z45 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z47 : V 4095 1166 qa13 7 := prove_submatASV (Q:=1166) (M:=4095) (A:=qa13) (K:=7) (target:=1166) (ngoal:=2929) (m60:=qn1) (guard:=32) (binit:=32) (lanes:=[(511,7)]) (by decide +kernel) (bc z46 ball_nil) (by decide +kernel)
lemma z48 : V 61166 17452 qa0 7 := trC 0x1c62c93cc0c31c424734a04134528838b382 z47 (by decide +kernel)
lemma z49 : V 3822 1068 qa8 6 := trC 0x1c61851c42c9288247283282281 z45 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z50 : V 4095 1341 qa8 7 := prove_submatASV (Q:=1341) (M:=4095) (A:=qa8) (K:=7) (target:=1341) (ngoal:=2754) (m60:=qn1) (guard:=32) (binit:=32) (lanes:=[(3822,7)]) (by decide +kernel) (bc z49 ball_nil) (by decide +kernel)
lemma z51 : V 4095 1341 qa0 7 := trC 0x0 z50 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z52 : V 4095 1085 qa8 7 := prove_submatASV (Q:=1085) (M:=4095) (A:=qa8) (K:=7) (target:=1085) (ngoal:=3010) (m60:=qn7) (guard:=32) (binit:=32) (lanes:=[(3822,7)]) (by decide +kernel) (bc z49 ball_nil) (by decide +kernel)
lemma z53 : V 61695 16445 qa0 7 := trC 0x3cc38b34a309 z52 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z54 : V 63 6 qa20 4 := prove_submatASV (Q:=6) (M:=63) (A:=qa20) (K:=4) (target:=6) (ngoal:=57) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z55 : V 2730 40 qa0 4 := trC 0x1c42c61c22c32451c1 z54 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z56 : V 4095 1107 qa33 7 := prove_submatASV (Q:=1107) (M:=4095) (A:=qa33) (K:=7) (target:=1107) (ngoal:=2988) (m60:=qn1) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z57 : V 65520 17712 qa0 7 := trC 0x1c41831421013cc38b34a3093c8387346305 z56 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z58 : V 65535 17725 qa0 9 := prove_submatASV (Q:=17725) (M:=65535) (A:=qa0) (K:=9) (target:=17725) (ngoal:=47810) (m60:=qn3) (guard:=qn4) (binit:=563222625) (lanes:=[(61166,8),(4095,8),(61695,8),(2730,5),(65520,8)]) (by decide +kernel) (bc z48 (bc z51 (bc z53 (bc z55 (bc z57 ball_nil))))) (by decide +kernel)
lemma z59 : V qn27 73015754949 us4077 9 := trC 0x948207946205a1080f7ce78d9cc50b4ca489904 z58 (by decide +kernel)
lemma z60 : V 15 9 qa20 3 := trC 0x0 z8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z61 : V 63 25 qa20 4 := prove_submatASV (Q:=25) (M:=63) (A:=qa20) (K:=4) (target:=25) (ngoal:=38) (m60:=511) (guard:=32) (binit:=32) (lanes:=[(15,4)]) (by decide +kernel) (bc z60 ball_nil) (by decide +kernel)
lemma z62 : V 2605 545 qa13 4 := trC 0x1440822c62c3245 z61 (by decide +kernel)
lemma z63 : V 63 45 [3,48,192,85] 4 := trC 0x0 z10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z64 : V 255 45 [3,48,192,85] 5 := prove_submatASV (Q:=45) (M:=255) (A:=[3,48,192,85]) (K:=5) (target:=45) (ngoal:=210) (m60:=65535) (guard:=32) (binit:=32) (lanes:=[(63,5)]) (by decide +kernel) (bc z63 ball_nil) (by decide +kernel)
lemma z65 : V 3510 306 qa13 5 := trC 0x1442c80822061032871012c5 z64 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z66 : V 63 51 [7,9,18] 4 := prove_submatASV (Q:=51) (M:=63) (A:=[7,9,18]) (K:=4) (target:=51) (ngoal:=12) (m60:=255) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z67 : V 63 51 qa13 4 := trC 0x0 z66 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z68 : V 63 26 [12,48,21] 3 := prove_submatASV (Q:=26) (M:=63) (A:=[12,48,21]) (K:=3) (target:=26) (ngoal:=37) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z69 : V 365 100 qa15 3 := trC 0x82206204185203 z68 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z70 : V 511 102 qa15 5 := prove_submatASV (Q:=102) (M:=511) (A:=qa15) (K:=5) (target:=102) (ngoal:=409) (m60:=qn0) (guard:=32) (binit:=33) (lanes:=[(365,4)]) (by decide +kernel) (bc z69 ball_nil) (by decide +kernel)
lemma z71 : V 4088 816 qa13 5 := trC 0x1430c11022061841c52c9247288 z70 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z72 : V 4095 819 qa13 7 := prove_submatASV (Q:=819) (M:=4095) (A:=qa13) (K:=7) (target:=819) (ngoal:=3276) (m60:=qn7) (guard:=8521760) (binit:=8792162) (lanes:=[(2605,5),(3510,6),(63,5),(4088,6)]) (by decide +kernel) (bc z62 (bc z65 (bc z67 (bc z71 ball_nil)))) (by decide +kernel)
lemma z73 : V 56797 6341 qa0 7 := trC 0x1c63cc0c33c918538b0c238818430a3c7 z72 (by decide +kernel)
lemma z74 : V 3549 2245 qa8 6 := trC 0x1c60c52c42c90082c72c32c2281 z26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z75 : V 4095 2791 qa8 7 := prove_submatASV (Q:=2791) (M:=4095) (A:=qa8) (K:=7) (target:=2791) (ngoal:=1304) (m60:=4294967295) (guard:=32) (binit:=32) (lanes:=[(3549,7)]) (by decide +kernel) (bc z74 ball_nil) (by decide +kernel)
lemma z76 : V 4095 2791 qa0 7 := trC 0x0 z75 (by decide +kernel)
lemma z77 : V 52428 2244 qa0 5 := trC 0x1c43c83c22c6183387381285 z64 (by decide +kernel)
lemma z78 : V 37008 4224 qa0 3 := trC 0x1c41033c2301 z8 (by decide +kernel)
lemma z79 : V 45243 4259 qa0 6 := trC 0x1c31021413c93083470c60c5 z22 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z80 : V 65535 6887 qa0 9 := prove_submatASV (Q:=6887) (M:=65535) (A:=qa0) (K:=9) (target:=6887) (ngoal:=58648) (m60:=qn5) (guard:=qn4) (binit:=580270177) (lanes:=[(56797,8),(4095,8),(52428,6),(37008,4),(45243,7)]) (by decide +kernel) (bc z73 (bc z76 (bc z77 (bc z78 (bc z79 ball_nil))))) (by decide +kernel)
lemma z81 : V qn39 416611896372 us4077 9 := trC 0x9482052c7286a1080d8cf88e98c8c944b40a9040814438c2 z80 (by decide +kernel)
lemma z82 : V 53469 4236 qa10 5 := trC 0xc30c21c61041853c9307388 z70 (by decide +kernel)
lemma z83 : V 47883 6410 qa10 6 := trC 0xc60050443c93083472c33c2241 z26 (by decide +kernel)
lemma z84 : V 56589 6412 qa10 6 := trC 0xc60050843c93083872c33c2281 z26 (by decide +kernel)
lemma z85 : V 2827 2314 qa33 4 := trC 0x20062c3201245 z10 (by decide +kernel)
lemma z86 : V 3341 2316 qa33 4 := trC 0x20862c3201285 z10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z87 : V 4095 2478 qa33 7 := prove_submatASV (Q:=2478) (M:=4095) (A:=qa33) (K:=7) (target:=2478) (ngoal:=1617) (m60:=qn1) (guard:=2080) (binit:=2210) (lanes:=[(2827,5),(3341,5)]) (by decide +kernel) (bc z85 (bc z86 ball_nil)) (by decide +kernel)
lemma z88 : V 4095 2478 qa10 7 := trC 0x0 z87 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z89 : V 65535 6574 qa10 9 := prove_submatASV (Q:=6574) (M:=65535) (A:=qa10) (K:=9) (target:=6574) (ngoal:=58961) (m60:=qn3) (guard:=8521760) (binit:=8792227) (lanes:=[(53469,6),(47883,7),(56589,7),(4095,8)]) (by decide +kernel) (bc z82 (bc z83 (bc z84 (bc z88 ball_nil)))) (by decide +kernel)
lemma z90 : V 2117432724736 966368758784 us4077 9 := trC 0x9442012c3282a1080d8cf88e9888c54474069cc5095cb58a z89 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z91 : V 63 9 qa20 4 := prove_submatASV (Q:=9) (M:=63) (A:=qa20) (K:=4) (target:=9) (ngoal:=54) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(15,4)]) (by decide +kernel) (bc z60 ball_nil) (by decide +kernel)
lemma z92 : V 365 33 qa13 4 := trC 0x144206082203185 z91 (by decide +kernel)
lemma z93 : V 2600 544 qa13 3 := trC 0x1441432c2241 z8 (by decide +kernel)
lemma z94 : V 3647 563 qa13 6 := trC 0x1430c21012c9248287 z22 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z95 : V 4095 691 qa13 8 := prove_submatASV (Q:=691) (M:=4095) (A:=qa13) (K:=8) (target:=691) (ngoal:=3404) (m60:=qn7) (guard:=133152) (binit:=137507) (lanes:=[(365,5),(2600,4),(3647,7)]) (by decide +kernel) (bc z92 (bc z93 (bc z94 ball_nil))) (by decide +kernel)
lemma z96 : V 1030797477140 137440068628 us4077 8 := trC 0x9469899cc90398438750a90128540858b582 z95 (by decide +kernel)
lemma z97 : V 45232 41104 qa0 4 := trC 0x1c41421063c3341305 z10 (by decide +kernel)
lemma z98 : V 57568 41152 qa0 4 := trC 0x1c41421863c3341385 z10 (by decide +kernel)
lemma z99 : V 187 154 qa8 4 := trC 0x1c41421061c3101 z10 (by decide +kernel)
lemma z100 : V 2992 2704 qa8 4 := trC 0x1c41421062c3241205 z10 (by decide +kernel)
lemma z101 : V 3808 2752 qa8 4 := trC 0x1c41421862c3241285 z10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z102 : V 4095 2782 qa8 7 := prove_submatASV (Q:=2782) (M:=4095) (A:=qa8) (K:=7) (target:=2782) (ngoal:=1313) (m60:=4294967295) (guard:=133152) (binit:=141474) (lanes:=[(187,5),(2992,5),(3808,5)]) (by decide +kernel) (bc z99 (bc z100 (bc z101 ball_nil))) (by decide +kernel)
lemma z103 : V 61695 41182 qa0 7 := trC 0x3cc34a30938b z102 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z104 : V 4095 2270 qa8 7 := prove_submatASV (Q:=2270) (M:=4095) (A:=qa8) (K:=7) (target:=2270) (ngoal:=1825) (m60:=qn1) (guard:=32) (binit:=34) (lanes:=[(187,5)]) (by decide +kernel) (bc z99 ball_nil) (by decide +kernel)
lemma z105 : V 4095 2270 qa0 7 := trC 0x0 z104 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z106 : V 65535 43230 qa0 9 := prove_submatASV (Q:=43230) (M:=65535) (A:=qa0) (K:=9) (target:=43230) (ngoal:=22305) (m60:=qn5) (guard:=8521760) (binit:=8788260) (lanes:=[(45232,5),(57568,5),(61695,8),(4095,8)]) (by decide +kernel) (bc z97 (bc z98 (bc z103 (bc z105 ball_nil)))) (by decide +kernel)
lemma z107 : V 1621350312358 1584842934436 us4077 9 := trC 0x94898ca109049453497cd04198744b8cf1433468ca80e802 z106 (by decide +kernel)
lemma z108 : V 2114210700352 1786706730048 us4077 9 := trC 0x948290184a058c988d7819c75cb58f48398644a40e882 z106 (by decide +kernel)
lemma z109 : V 61695 8278 qa0 7 := trC 0x1c41431021813cc34b30a389107106 z56 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z110 : V 65535 8278 qa0 8 := prove_submatASV (Q:=8278) (M:=65535) (A:=qa0) (K:=8) (target:=8278) (ngoal:=57257) (m60:=36028797018963967) (guard:=32) (binit:=32) (lanes:=[(61695,8)]) (by decide +kernel) (bc z109 ball_nil) (by decide +kernel)
lemma z111 : V 1014750 131404 qa41 8 := trC 0x24824618520738c30a38934b4d044e40d48f484082081483 z110 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z112 : V 511 25 qa6 4 := prove_submatASV (Q:=25) (M:=511) (A:=qa6) (K:=4) (target:=25) (ngoal:=486) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z113 : V 45243 49 qa0 4 := trC 0x1c61c51c43c9348307343 z112 (by decide +kernel)
lemma z114 : V 56784 336 qa0 4 := trC 0x1c61851843c93883072c32823c1 z112 (by decide +kernel)
lemma z115 : V 3822 100 qa0 4 := trC 0x1c61c51842c9248287283281 z112 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z116 : V 65535 373 qa0 7 := prove_submatASV (Q:=373) (M:=65535) (A:=qa0) (K:=7) (target:=373) (ngoal:=65162) (m60:=qn40) (guard:=133152) (binit:=141474) (lanes:=[(45243,5),(56784,5),(3822,5)]) (by decide +kernel) (bc z113 (bc z114 (bc z115 ball_nil))) (by decide +kernel)
lemma z117 : V 913275 1385 qa41 7 := trC 0x2481862072054d040e48f4cd48c48a40b409404403 z116 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z118 : V 4095 533 qa33 6 := prove_submatASV (Q:=533) (M:=4095) (A:=qa33) (K:=6) (target:=533) (ngoal:=3562) (m60:=4294967295) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z119 : V 980896 132384 qa41 6 := trC 0x2441c22031413883063472854cc44a48b3c9 z118 (by decide +kernel)
lemma z120 : V 3549 84 qa8 4 := trC 0x1c61842c92c8287283002281 z112 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z121 : V 4095 86 qa8 6 := prove_submatASV (Q:=86) (M:=4095) (A:=qa8) (K:=6) (target:=86) (ngoal:=4009) (m60:=4294967295) (guard:=32) (binit:=33) (lanes:=[(3549,5)]) (by decide +kernel) (bc z120 ball_nil) (by decide +kernel)
lemma z122 : V 31710 332 qa41 6 := trC 0x24824618520738c30a38934b384082081383 z121 (by decide +kernel)
lemma z123 : V 754423 131173 qa41 7 := trC 0x2441c31821414cc44b40a3c9108107106 z56 (by decide +kernel)
def tc124:TreeB:=(.branch 600 (.branch 280 (.branch 120 (.branch 40 (.leaf (198,3,[6,132])) (.branch 80 (.leaf (393600,3,[131200,393216])) (.leaf (11080,4,[2120,8456,10248])))) (.branch 200 (.branch 160 (.leaf (164000,3,[131200,163840])) (.leaf (980896,6,[33824,135296,160896,270592,950272]))) (.branch 240 (.leaf (9048,4,[24,88,8192,8456])) (.leaf (31710,6,[30,2114,8456,30852]))))) (.branch 440 (.branch 360 (.branch 320 (.leaf (198,3,[6,66])) (.leaf (270600,3,[262144,262152,270344]))) (.branch 400 (.leaf (980896,6,[29696,33824,270592,845600,950272])) (.leaf (9024,3,[8192,8448,8960])))) (.branch 520 (.branch 480 (.leaf (439320,4,[13336,33792,135168,270344,426008])) (.leaf (36416,4,[3072,32768,33792,34880]))) (.branch 560 (.leaf (990,5,[30,66,132,726])) (.leaf (990,5,[30,66,132,396])))))) (.branch 920 (.branch 760 (.branch 680 (.branch 640 (.leaf (980896,6,[29696,30624,33824,135296,270592])) (.leaf (27482,4,[26,8456,26650,26714]))) (.branch 720 (.leaf (36448,4,[2112,3072,32768,33824])) (.leaf (27,3,[3,10])))) (.branch 840 (.branch 800 (.leaf (23254,5,[2114,4228,22528,23232])) (.leaf (31710,6,[30,4228,8456,29596,30720]))) (.branch 880 (.leaf (12572,3,[28,4356,8456,12316])) (.leaf (28512,4,[2112,8448,9504,27648]))))) (.branch 1080 (.branch 1000 (.branch 960 (.leaf (963609,6,[25,33793,135168,270344,950297])) (.leaf (28539,6,[27,2114,3171,8456,27648]))) (.branch 1040 (.leaf (984030,7,[30,131204,196806,262408,983040])) (.leaf (984030,6,[65602,131204,983040,983304,983326])))) (.branch 1160 (.branch 1120 (.leaf (42752,4,[9216,32768,33792,41216])) (.leaf (11080,3,[832,2120,8456,10248]))) (.branch 1200 (.leaf (759,5,[23,66,132,165])) (.leaf (9182,6,[30,66,8192,8456,9050])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc124:treeOK qn0 132461 tc124=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z124 : V qn0 132461 qa41 10 := prove_submatASVX (Q:=132461) (M:=qn0) (A:=qa41) (K:=10) (target:=132461) (ngoal:=916114) (m60:=qn36) (guard:=qn4) (binit:=579745953) (lanes:=[(1014750,9),(913275,8),(980896,7),(31710,7),(754423,8)]) (speedPick (marker5 tc124) oc124) (by decide +kernel) (bc z111 (bc z117 (bc z119 (bc z122 (bc z123 ball_nil))))) (by decide +kernel)
lemma z125 : V 1622424058343 4294973669 us4077 10 := trC 0x94a2082072c92c698f98d34c44e98ba148127d18d3790905804 z124 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4077 : root 4077 := extension 4077 5 us4077 (fun w:Nat=>if w=63 then qn11 else if w=258048 then qn12 else if w=16515072 then qn13 else if w=qn20 then qn14 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(qn19, qn26,7),(qn37, qn38,7),(1789928407232,1649267704000,7),(755919488276,687195816980,7),(1792076415296,1241246859328,7),(962082261248,274878957568,7),(1550483343616,279172876288,7),(qn27,210454708421,9),(1030805466290,549755882672,9),(2114210700352,1099511962688,9),(2083064464640,691490849792,8),(qn27,73015754949,9),(qn39,416611896372,9),(2117432724736,966368758784,9),(1030797477140,137440068628,8),(1621350312358,1584842934436,9),(2114210700352,1786706730048,9),(1622424058343,4294973669,10)]) (by decide +kernel) (bc z5 (bc z6 (bc z7 (bc z13 (bc z14 (bc z17 (bc z18 (bc z30 (bc z36 (bc z37 (bc z44 (bc z59 (bc z81 (bc z90 (bc z96 (bc z107 (bc z108 (bc z125 ball_nil)))))))))))))))))))
abbrev us4095:List Nat:=[qn11, qn21, qn12, qn13, qn22, qn14, qn15, qn16, qn9, qn17, qn18, qn6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z126 : V 15 6 [3,12,5] 3 := prove_submatASV (Q:=6) (M:=15) (A:=[3,12,5]) (K:=3) (target:=6) (ngoal:=9) (m60:=15) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z127 : V 45 12 qa3 3 := trC 0x144082143 z126 (by decide +kernel)
lemma z128 : V 360 264 qa3 3 := trC 0x144202143181 z126 (by decide +kernel)
lemma z129 : V 60 36 [3,12,48,21] 3 := trC 0x142101 z126 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z130 : V 63 39 [3,12,48,21] 4 := prove_submatASV (Q:=39) (M:=63) (A:=[3,12,48,21]) (K:=4) (target:=39) (ngoal:=24) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(60,4)]) (by decide +kernel) (bc z129 ball_nil) (by decide +kernel)
lemma z131 : V 438 278 qa3 4 := trC 0x1442060821031c51c1 z130 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z132 : V 511 286 qa3 6 := prove_submatASV (Q:=286) (M:=511) (A:=qa3) (K:=6) (target:=286) (ngoal:=225) (m60:=qn0) (guard:=133152) (binit:=137378) (lanes:=[(45,4),(360,4),(438,5)]) (by decide +kernel) (bc z127 (bc z128 (bc z131 ball_nil))) (by decide +kernel)
lemma z133 : V 481036478626 343597385888 us4095 6 := trC 0x9469899031c43470412c5448942 z132 (by decide +kernel)
lemma z134 : V qn23 824634769444 us4095 6 := trC 0x9069899c39044475c19c5388502 z132 (by decide +kernel)
lemma z135 : V qn41 1649267773440 us4095 6 := trC 0x986a099c3404887581305788482 z132 (by decide +kernel)
lemma z136 : V 481036486948 412316862500 us4095 6 := trC 0x9069899439443879819054482c2 z132 (by decide +kernel)
lemma z137 : V 325 257 qa3 3 := trC 0x84202003181 z126 (by decide +kernel)
lemma z138 : V 390 258 qa3 3 := trC 0x842022031c1 z126 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z139 : V 511 267 qa3 6 := prove_submatASV (Q:=267) (M:=511) (A:=qa3) (K:=6) (target:=267) (ngoal:=244) (m60:=qn0) (guard:=133152) (binit:=141474) (lanes:=[(325,4),(360,4),(390,4)]) (by decide +kernel) (bc z137 (bc z128 (bc z138 ball_nil))) (by decide +kernel)
lemma z140 : V qn41 1099511959552 us4095 6 := trC 0x9c6983a09585402888484301787 z139 (by decide +kernel)
lemma z141 : V qn23 qn28 us4095 6 := trC 0x9c69039895c59c2448504901387 z139 (by decide +kernel)
lemma z142 : V 893365977136 549755879472 us4095 6 := trC 0x9869039c94459825c8404441587 z139 (by decide +kernel)
lemma z143 : V qn19 qn26 us4095 6 := trC 0x9469c99031c44c70412c55c8942 z132 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z144 : V 511 300 qa3 3 := prove_submatASV (Q:=300) (M:=511) (A:=qa3) (K:=3) (target:=300) (ngoal:=211) (m60:=qn0) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z145 : V 3003 2200 qa16 3 := trC 0xc32c91c62482452c7244 z144 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z146 : V 4095 2268 qa16 5 := prove_submatASV (Q:=2268) (M:=4095) (A:=qa16) (K:=5) (target:=2268) (ngoal:=1827) (m60:=qn7) (guard:=32) (binit:=33) (lanes:=[(3003,4)]) (by decide +kernel) (bc z145 ball_nil) (by decide +kernel)
lemma z147 : V 30653 17208 qa49 5 := trC 0x38c30a28934b104082103308306305347 z146 (by decide +kernel)
lemma z148 : V 31710 17178 qa49 5 := trC 0x38c30a38934b3041c2181383108386307 z146 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z149 : V 511 302 qa3 4 := prove_submatASV (Q:=302) (M:=511) (A:=qa3) (K:=4) (target:=302) (ngoal:=209) (m60:=qn0) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z150 : V 3003 2202 qa16 4 := trC 0x2c90c31c62c7104248245 z149 (by decide +kernel)
lemma z151 : V 3549 2200 qa16 3 := trC 0xc32c91c60c22881852c72c4 z144 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z152 : V 4095 2202 qa16 6 := prove_submatASV (Q:=2202) (M:=4095) (A:=qa16) (K:=6) (target:=2202) (ngoal:=1893) (m60:=qn1) (guard:=2080) (binit:=2209) (lanes:=[(3003,5),(3549,4)]) (by decide +kernel) (bc z150 (bc z151 ball_nil)) (by decide +kernel)
lemma z153 : V 24311 16946 qa49 6 := trC 0x38c30b30938a104388387145386 z152 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z154 : V 4095 2270 qa16 6 := prove_submatASV (Q:=2270) (M:=4095) (A:=qa16) (K:=6) (target:=2270) (ngoal:=1825) (m60:=qn1) (guard:=32) (binit:=33) (lanes:=[(3003,5)]) (by decide +kernel) (bc z150 ball_nil) (by decide +kernel)
lemma z155 : V 28539 17210 qa49 6 := trC 0x38c28938a34b104103388145186347 z154 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z156 : V 32767 17210 qa49 8 := prove_submatASV (Q:=17210) (M:=32767) (A:=qa49) (K:=8) (target:=17210) (ngoal:=15557) (m60:=72057594037927935) (guard:=8521760) (binit:=8788130) (lanes:=[(30653,6),(31710,6),(24311,7),(28539,7)]) (by decide +kernel) (bc z147 (bc z148 (bc z153 (bc z155 ball_nil)))) (by decide +kernel)
lemma z157 : V 481036528558 481036339364 us4095 8 := trC 0x98f3cd34b98c44e9050c30410c214494a948946207989 z156 (by decide +kernel)
lemma z158 : V 54 20 [7,56,9,18] 3 := trC 0x144082103101 z126 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z159 : V 63 29 [7,56,9,18] 4 := prove_submatASV (Q:=29) (M:=63) (A:=[7,56,9,18]) (K:=4) (target:=29) (ngoal:=34) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(54,4)]) (by decide +kernel) (bc z158 ball_nil) (by decide +kernel)
lemma z160 : V 2827 777 qa5 4 := trC 0xc32c6245204 z159 (by decide +kernel)
lemma z161 : V 455 197 qa7 4 := trC 0x2061c5184 z159 (by decide +kernel)
lemma z162 : V 390 132 qa3 3 := trC 0x2040821c31c1 z126 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z163 : V 511 141 qa3 5 := prove_submatASV (Q:=141) (M:=511) (A:=qa3) (K:=5) (target:=141) (ngoal:=370) (m60:=qn0) (guard:=32) (binit:=33) (lanes:=[(390,4)]) (by decide +kernel) (bc z162 ball_nil) (by decide +kernel)
lemma z164 : V 3647 1037 qa7 5 := trC 0x2c9288247 z163 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z165 : V 4095 1229 qa7 6 := prove_submatASV (Q:=1229) (M:=4095) (A:=qa7) (K:=6) (target:=1229) (ngoal:=2866) (m60:=qn7) (guard:=2080) (binit:=2081) (lanes:=[(455,5),(3647,6)]) (by decide +kernel) (bc z161 (bc z164 ball_nil)) (by decide +kernel)
lemma z166 : V 48059 8985 qa5 6 := trC 0x1c63cc3c90c31c534b24824430a3c7 z165 (by decide +kernel)
lemma z167 : V 3822 588 qa5 5 := trC 0x1c62c90c31c5248184287281 z163 (by decide +kernel)
lemma z168 : V 57582 8268 qa5 5 := trC 0x1c63c90c31c5348184387381 z163 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z169 : V 511 11 qa3 3 := prove_submatASV (Q:=11) (M:=511) (A:=qa3) (K:=3) (target:=11) (ngoal:=500) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z170 : V 3549 21 qa16 3 := trC 0x2c91c60c32881850c22c72c4 z169 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z171 : V 511 153 qa3 4 := prove_submatASV (Q:=153) (M:=511) (A:=qa3) (K:=4) (target:=153) (ngoal:=358) (m60:=qn0) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z172 : V 3003 561 qa16 4 := trC 0x2c90c31c62c7104248245 z171 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z173 : V 4095 565 qa16 6 := prove_submatASV (Q:=565) (M:=4095) (A:=qa16) (K:=6) (target:=565) (ngoal:=3530) (m60:=qn1) (guard:=2080) (binit:=2146) (lanes:=[(3549,4),(3003,5)]) (by decide +kernel) (bc z170 (bc z172 ball_nil)) (by decide +kernel)
lemma z174 : V 65520 9040 qa5 6 := trC 0x3cc38b30934a3c83873053463c4383301342 z173 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z175 : V 65535 9053 qa5 8 := prove_submatASV (Q:=9053) (M:=65535) (A:=qa5) (K:=8) (target:=9053) (ngoal:=56482) (m60:=qn3) (guard:=qn4) (binit:=562702435) (lanes:=[(2827,5),(48059,7),(3822,6),(57582,6),(65520,7)]) (by decide +kernel) (bc z160 (bc z166 (bc z167 (bc z168 (bc z174 ball_nil))))) (by decide +kernel)
lemma z176 : V 2084138472768 141735302208 us4095 8 := trC 0xa109cc98894488f58b40758380e50a88620278d489785401 z175 (by decide +kernel)
lemma z177 : V 3647 534 qa7 5 := trC 0x2c90c5248002287 z163 (by decide +kernel)
lemma z178 : V 4088 848 qa7 5 := trC 0x2c62c92c3285288282244247241 z163 (by decide +kernel)
lemma z179 : V 2885 836 qa7 4 := trC 0x2c4086202243005181 z130 (by decide +kernel)
lemma z180 : V 438 278 qa7 4 := trC 0x1442060821031c51c1 z130 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z181 : V 4095 854 qa7 7 := prove_submatASV (Q:=854) (M:=4095) (A:=qa7) (K:=7) (target:=854) (ngoal:=3241) (m60:=qn7) (guard:=8521760) (binit:=9054305) (lanes:=[(3647,6),(4088,6),(2885,5),(438,5)]) (by decide +kernel) (bc z177 (bc z178 (bc z179 (bc z180 ball_nil)))) (by decide +kernel)
lemma z182 : V 2083064464640 691490849792 us4095 7 := trC 0x986a0c9439c938480a9c150740588b882588 z181 (by decide +kernel)
lemma z183 : V 4039 67 qa7 3 := trC 0x2c92c6288285247244 z169 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z184 : V 4095 91 qa7 4 := prove_submatASV (Q:=91) (M:=4095) (A:=qa7) (K:=4) (target:=91) (ngoal:=4004) (m60:=qn1) (guard:=32) (binit:=32) (lanes:=[(4039,4)]) (by decide +kernel) (bc z183 ball_nil) (by decide +kernel)
lemma z185 : V 56797 341 qa5 4 := trC 0x3cc3c90c31c638b3880c218530a3c73c4 z184 (by decide +kernel)
lemma z186 : V 45243 8211 qa5 4 := trC 0x3c91c30c6307101104348102 z171 (by decide +kernel)
lemma z187 : V 3822 582 qa5 4 := trC 0x1c92c30c60c72410440482822c5 z171 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z188 : V 65535 9047 qa5 7 := prove_submatASV (Q:=9047) (M:=65535) (A:=qa5) (K:=7) (target:=9047) (ngoal:=56488) (m60:=qn3) (guard:=8521760) (binit:=8530082) (lanes:=[(56797,5),(45243,5),(3822,5),(65520,7)]) (by decide +kernel) (bc z185 (bc z186 (bc z187 (bc z174 ball_nil)))) (by decide +kernel)
lemma z189 : V 980925 136493 qa29 7 := trC 0x4d038c24810448f34b2071034cd34914544e4ca4c64c2 z188 (by decide +kernel)
lemma z190 : V 48048 304 qa5 3 := trC 0x3c92c61c33482452c23073c4241 z169 (by decide +kernel)
lemma z191 : V 56589 261 qa5 3 := trC 0x3c92c60c33882850c23073c4 z169 (by decide +kernel)
lemma z192 : V 3822 100 qa5 3 := trC 0x2c90c61c32480450c2287244281 z169 (by decide +kernel)
lemma z193 : V 57582 100 qa5 3 := trC 0x3c90c61c33480450c2387344381 z169 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z194 : V 65535 373 qa5 6 := prove_submatASV (Q:=373) (M:=65535) (A:=qa5) (K:=6) (target:=373) (ngoal:=65162) (m60:=qn40) (guard:=qn4) (binit:=579479713) (lanes:=[(56797,5),(48048,4),(56589,4),(3822,4),(57582,4)]) (by decide +kernel) (bc z185 (bc z190 (bc z191 (bc z192 (bc z193 ball_nil))))) (by decide +kernel)
lemma z195 : V 913275 1385 qa29 6 := trC 0x4d038c10424840e38a18648f40b1032074cd409405 z194 (by decide +kernel)
lemma z196 : V 754423 131173 qa29 6 := trC 0x4cc40b3c944a108047005086444043041 z173 (by decide +kernel)
lemma z197 : V 777952 136288 qa29 6 := trC 0x4cc40b3c944a3884c74053064444c3301382 z173 (by decide +kernel)
lemma z198 : V 31710 4428 qa29 6 := trC 0x38c38b34930a1080470c5086304043341302 z173 (by decide +kernel)
lemma z199 : V 984030 131404 qa29 6 := trC 0x4cc40b48944a1080470c5086444043481442 z173 (by decide +kernel)
lemma z200 : V 980896 136480 qa29 6 := trC 0x4cc48b3c944a3883474853064443c3301382 z173 (by decide +kernel)
def tc201:TreeB:=(.branch 320 (.branch 160 (.branch 80 (.branch 40 (.leaf (42009,3,[25,8200,9216,33793])) (.leaf (54816,3,[4640,21504,32768,33824]))) (.branch 120 (.leaf (50201,3,[25,17416,32768,33793])) (.leaf (42009,3,[25,9216,33793,40968])))) (.branch 240 (.branch 200 (.leaf (198,3,[132,192])) (.leaf (185504,4,[160,21504,33824,135296,163840]))) (.branch 280 (.leaf (164000,3,[160,131200])) (.leaf (844825,4,[25600,33793,270344,819200]))))) (.branch 480 (.branch 400 (.branch 360 (.leaf (655900,3,[28,532,131588,655368])) (.leaf (12672,3,[384,4224]))) (.branch 440 (.leaf (394012,4,[28,131844,262168,262408,393216])) (.leaf (6336,3,[192,4224])))) (.branch 560 (.branch 520 (.leaf (13084,4,[28,768,4868,8456,12288])) (.leaf (655772,4,[28,148,384,131204,655624]))) (.branch 600 (.leaf (164005,4,[160,131204,163840])) (.branch 640 (.leaf (169120,4,[160,135296,163840])) (.leaf (394012,4,[28,768,131844,262408,393216])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc201:treeOK qn0 136557 tc201=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z201 : V qn0 136557 qa29 9 := prove_submatASVX (Q:=136557) (M:=qn0) (A:=qa29) (K:=9) (target:=136557) (ngoal:=912018) (m60:=qn8) (guard:=qn10) (binit:=2373548910753) (lanes:=[(980925,8),(913275,7),(754423,7),(777952,7),(31710,7),(984030,7),(980896,7)]) (speedPick (marker5 tc201) oc201) (by decide +kernel) (bc z189 (bc z195 (bc z196 (bc z197 (bc z198 (bc z199 (bc z200 ball_nil))))))) (by decide +kernel)
lemma z202 : V 1897312029159 4296280293 us4095 9 := trC 0xa147d18d37908129cfa0c5ce8cb50d90514494a1c7a091c6a08 z201 (by decide +kernel)
lemma z203 : V 721622 131156 qa34 5 := trC 0x4c6249103405188444401 z163 (by decide +kernel)
lemma z204 : V 23069398 4194388 qa34 5 := trC 0x606249103545188584541 z163 (by decide +kernel)
lemma z205 : V 4088 1224 qa7 4 := trC 0x2c91432c62470c1244288102285 z171 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z206 : V 4095 1231 qa7 5 := prove_submatASV (Q:=1231) (M:=4095) (A:=qa7) (K:=5) (target:=1231) (ngoal:=2864) (m60:=qn1) (guard:=32) (binit:=32) (lanes:=[(4088,5)]) (by decide +kernel) (bc z205 ball_nil) (by decide +kernel)
lemma z207 : V 48059 8987 qa5 5 := trC 0x3cc1c63c90c330a1043c734b1c5308 z206 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z208 : V 65535 9055 qa5 7 := prove_submatASV (Q:=9055) (M:=65535) (A:=qa5) (K:=7) (target:=9055) (ngoal:=56480) (m60:=qn5) (guard:=2080) (binit:=2081) (lanes:=[(48059,6),(65520,7)]) (by decide +kernel) (bc z207 (bc z174 ball_nil)) (by decide +kernel)
lemma z209 : V 31359933 4358461 qa34 7 := trC 0x6104cc2481045cf48b20710350d60914558e44a446442 z208 (by decide +kernel)
lemma z210 : V 31388701 4367389 qa34 7 := trC 0x6104cc3881045cf48b34710350d60948558e44a506482 z208 (by decide +kernel)
lemma z211 : V 187 57 qa68 4 := trC 0xc31c61c51c4 z159 (by decide +kernel)
lemma z212 : V 4088 88 qa7 3 := trC 0x2c92c62c3288285282247244241 z169 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z213 : V 4095 95 qa7 4 := prove_submatASV (Q:=95) (M:=4095) (A:=qa7) (K:=4) (target:=95) (ngoal:=4000) (m60:=qn7) (guard:=32) (binit:=32) (lanes:=[(4088,4)]) (by decide +kernel) (bc z212 ball_nil) (by decide +kernel)
lemma z214 : V 905437 4189 qa68 4 := trC 0x4cc3c91c60c348b3881850c240a307304 z213 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z215 : V qn0 5501 qa68 8 := prove_submatASV (Q:=5501) (M:=qn0) (A:=qa68) (K:=8) (target:=5501) (ngoal:=1043074) (m60:=qn8) (guard:=2080) (binit:=2275) (lanes:=[(187,5),(905437,5)]) (by decide +kernel) (bc z211 (bc z214 ball_nil)) (by decide +kernel)
lemma z216 : V 29224827 42361 qa34 8 := trC 0x61461038c24810455240e38a1865d35cf40b20710351160d509505 z215 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z217 : V 63 37 [3,12,48,21,42] 3 := prove_submatASV (Q:=37) (M:=63) (A:=[3,12,48,21,42]) (K:=3) (target:=37) (ngoal:=26) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z218 : V 1563 1033 qa14 3 := trC 0x104286103245 z217 (by decide +kernel)
lemma z219 : V 3126 1060 qa14 3 := trC 0x1042860812832c5 z217 (by decide +kernel)
lemma z220 : V 438 164 qa18 3 := trC 0x1041c60811c3205 z217 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z221 : V 511 237 qa18 4 := prove_submatASV (Q:=237) (M:=511) (A:=qa18) (K:=4) (target:=237) (ngoal:=274) (m60:=262143) (guard:=32) (binit:=32) (lanes:=[(438,4)]) (by decide +kernel) (bc z220 ball_nil) (by decide +kernel)
lemma z222 : V 511 237 qa14 4 := trC 0x0 z221 (by decide +kernel)
lemma z223 : V 438 148 qa18 3 := trC 0x1422040861011c31c5 z217 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z224 : V 511 157 qa18 5 := prove_submatASV (Q:=157) (M:=511) (A:=qa18) (K:=5) (target:=157) (ngoal:=354) (m60:=qn0) (guard:=32) (binit:=33) (lanes:=[(438,4)]) (by decide +kernel) (bc z223 ball_nil) (by decide +kernel)
lemma z225 : V 4039 1221 qa14 5 := trC 0x2c92472882c6244285 z224 (by decide +kernel)
lemma z226 : V 4088 1256 qa14 5 := trC 0x2c92472882c62442852c3241282 z224 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z227 : V 4095 1261 qa14 6 := prove_submatASV (Q:=1261) (M:=4095) (A:=qa14) (K:=6) (target:=1261) (ngoal:=2834) (m60:=qn1) (guard:=qn4) (binit:=545396898) (lanes:=[(1563,4),(3126,4),(511,5),(4039,6),(4088,6)]) (by decide +kernel) (bc z218 (bc z219 (bc z222 (bc z225 (bc z226 ball_nil))))) (by decide +kernel)
lemma z228 : V 56797 17817 qa23 6 := trC 0x3cc3c90c31c638b3880c218530a3c73c4 z227 (by decide +kernel)
lemma z229 : V 1731 1153 qa14 3 := trC 0x1822440061c1283185 z217 (by decide +kernel)
lemma z230 : V 3462 1156 qa14 3 := trC 0x2022c40861c1283205 z217 (by decide +kernel)
lemma z231 : V 3504 1184 qa14 3 := trC 0x2022c41c1283 z217 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z232 : V 511 165 qa18 5 := prove_submatASV (Q:=165) (M:=511) (A:=qa18) (K:=5) (target:=165) (ngoal:=346) (m60:=qn0) (guard:=32) (binit:=33) (lanes:=[(438,4)]) (by decide +kernel) (bc z220 ball_nil) (by decide +kernel)
lemma z233 : V 511 165 qa14 5 := trC 0x0 z232 (by decide +kernel)
lemma z234 : V 3647 1061 qa14 5 := trC 0x2472882c9 z232 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z235 : V 4095 1189 qa14 6 := prove_submatASV (Q:=1189) (M:=4095) (A:=qa14) (K:=6) (target:=1189) (ngoal:=2906) (m60:=qn1) (guard:=qn4) (binit:=545400994) (lanes:=[(1731,4),(3462,4),(3504,4),(511,6),(3647,6)]) (by decide +kernel) (bc z229 (bc z230 (bc z231 (bc z233 (bc z234 ball_nil))))) (by decide +kernel)
lemma z236 : V 61166 17546 qa23 6 := trC 0x24734a1440412c93cc1c61c328838b345382 z235 (by decide +kernel)
lemma z237 : V 3822 1162 qa35 5 := trC 0x1441851c62472882c9041082283 z232 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z238 : V 4095 1435 qa35 6 := prove_submatASV (Q:=1435) (M:=4095) (A:=qa35) (K:=6) (target:=1435) (ngoal:=2660) (m60:=qn1) (guard:=32) (binit:=32) (lanes:=[(3822,6)]) (by decide +kernel) (bc z237 ball_nil) (by decide +kernel)
lemma z239 : V 4095 1435 qa23 6 := trC 0x0 z238 (by decide +kernel)
lemma z240 : V 30471 17667 qa23 5 := trC 0x349307388246344285043 z224 (by decide +kernel)
lemma z241 : V 56589 17673 qa23 5 := trC 0x3c93073882c63c42853c33c2 z224 (by decide +kernel)
lemma z242 : V 28791 16403 qa23 5 := trC 0x144185186347388309041082 z232 (by decide +kernel)
lemma z243 : V 57582 16522 qa23 5 := trC 0x1441851c63473883c9041082383 z232 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z244 : V 511 13 qa18 3 := prove_submatASV (Q:=13) (M:=511) (A:=qa18) (K:=3) (target:=13) (ngoal:=498) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z245 : V 3003 25 qa35 3 := trC 0x2482c92c7145246244243 z244 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z246 : V 511 297 qa18 4 := prove_submatASV (Q:=297) (M:=511) (A:=qa18) (K:=4) (target:=297) (ngoal:=214) (m60:=qn0) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z247 : V 1911 1105 qa35 4 := trC 0x248289287145286284 z246 (by decide +kernel)
lemma z248 : V 3549 1113 qa35 5 := trC 0x2c92c72882861042c52c32c2 z224 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z249 : V 4095 1113 qa35 6 := prove_submatASV (Q:=1113) (M:=4095) (A:=qa35) (K:=6) (target:=1113) (ngoal:=2982) (m60:=qn1) (guard:=133152) (binit:=133218) (lanes:=[(3003,4),(1911,5),(3549,6)]) (by decide +kernel) (bc z245 (bc z247 (bc z248 ball_nil))) (by decide +kernel)
lemma z250 : V 65520 17808 qa23 6 := trC 0x34a3cc30938b3463c83053873423c4301383 z249 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z251 : V 65535 17819 qa23 8 := prove_submatASV (Q:=17819) (M:=65535) (A:=qa23) (K:=8) (target:=17819) (ngoal:=47716) (m60:=qn3) (guard:=142971416741920) (binit:=147509083773025) (lanes:=[(56797,7),(61166,7),(4095,7),(30471,6),(56589,6),(28791,6),(57582,6),(65520,7)]) (by decide +kernel) (bc z228 (bc z236 (bc z239 (bc z240 (bc z241 (bc z242 (bc z243 (bc z250 ball_nil)))))))) (by decide +kernel)
lemma z252 : V 16236000 4367712 qa34 8 := trC 0x54e5d050d58f40a48c5c944b4865484455075025c4481543 z251 (by decide +kernel)
def tc253:TreeB:=(.branch 200 (.branch 80 (.branch 40 (.leaf (31388672,6,[950272,1082368,4329472,8658944,31358976])) (.leaf (5936128,4,[5120,688128,1082368,4329472,5242880]))) (.branch 120 (.leaf (9495552,4,[1082368,8429568,9469952])) (.branch 160 (.leaf (31388672,7,[950272,1082368,4329472,8658944,30408704])) (.leaf (879450,6,[26,832,26624,67650,860424]))))) (.branch 320 (.branch 240 (.leaf (8399680,3,[832,10240,8390720,8397056])) (.branch 280 (.leaf (1014720,6,[960,30720,67648,135296,270592])) (.leaf (4732946,4,[18,14336,536592,4198400,4728834])))) (.branch 360 (.leaf (21627408,3,[655360,655888,4325888,20971536])) (.branch 400 (.leaf (721622,6,[22,65602,131204,720896])) (.leaf (12595200,3,[12288,4198400]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc253:treeOK qn2 4367741 tc253=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z253 : V qn2 4367741 qa34 10 := prove_submatASVX (Q:=4367741) (M:=qn2) (A:=qa34) (K:=10) (target:=4367741) (ngoal:=29186690) (m60:=qn47) (guard:=qn6) (binit:=35996182820) (lanes:=[(721622,6),(23069398,6),(31359933,8),(31388701,8),(29224827,9),(16236000,9)]) (speedPick (marker5 tc253) oc253) (by decide +kernel) (bc z203 (bc z204 (bc z209 (bc z210 (bc z216 (bc z252 ball_nil)))))) (by decide +kernel)
lemma z254 : V 2155005965783 73015825621 us4095 10 := trC 0xa199d498f94a9057d69d134c1c78985939ce28990481751298d28879581098b986 z253 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4095 : root 4095 := extension 4095 5 us4095 (fun w:Nat=>if w=63 then qn11 else if w=4032 then qn21 else if w=258048 then qn12 else if w=16515072 then qn13 else if w=qn20 then qn14 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(481036478626,343597385888,6),(qn23,824634769444,6),(qn41,1649267773440,6),(481036486948,412316862500,6),(qn41,1099511959552,6),(qn23, qn28,6),(893365977136,549755879472,6),(qn19, qn26,6),(481036528558,481036339364,8),(2084138472768,141735302208,8),(2083064464640,691490849792,7),(1897312029159,4296280293,9),(2155005965783,73015825621,10)]) (by decide +kernel) (bc z133 (bc z134 (bc z135 (bc z136 (bc z140 (bc z141 (bc z142 (bc z143 (bc z157 (bc z176 (bc z182 (bc z202 (bc z254 ball_nil))))))))))))))
abbrev us2047:List Nat:=[63,4032,258048,16515072, qn22, qn20, qn29, qn30, qn24, qn31, qn32]
lemma z255 : V qn42 137439215649 us2047 6 := trC 0xa469059445c94884c7a43002 z45 (by decide +kernel)
lemma z256 : V qn43 549755816096 us2047 6 := trC 0xa46a442c59c9a47248943041242 z31 (by decide +kernel)
lemma z257 : V 2542630340928 2199024568384 us2047 6 := trC 0xa435c22c1989508987906485984 z22 (by decide +kernel)
lemma z258 : V 2582358786048 qn33 us2047 6 := trC 0xa439829018c98087875c6505484 z22 (by decide +kernel)
lemma z259 : V qn44 2473901231104 us2047 6 := trC 0xa46a059844494083872c3282441 z26 (by decide +kernel)
lemma z260 : V 2611350077478 137440002084 us2047 6 := trC 0xa469859445c95084c7a43a42a41 z45 (by decide +kernel)
lemma z261 : V qn44 274877975552 us2047 6 := trC 0xa46a059844494083872c3282441 z45 (by decide +kernel)
lemma z262 : V qn34 qn35 us2047 6 := trC 0xa43902a015c9488587446305404 z22 (by decide +kernel)
lemma z263 : V 2611350079872 2473902213248 us2047 6 := trC 0xa439419825c64c45052c91c72c8 z41 (by decide +kernel)
lemma z264 : V 3699054477312 qn25 us2047 7 := trC 0xa44983a029018cc80b88a7895c8507586485 z56 (by decide +kernel)
lemma z265 : V 2542620793152 274877913152 us2047 6 := trC 0xa469059844493083872c3382441 z45 (by decide +kernel)
lemma z266 : V 3023668513536 824634771456 us2047 6 := trC 0xa469c49852c92472c85c3541502 z31 (by decide +kernel)
lemma z267 : V 3023668513580 3023658027044 us2047 7 := trC 0xa485c62c55c79cc54a5490cb984502541 z104 (by decide +kernel)
lemma z268 : V 3549 152 qa24 4 := trC 0x2c60c51c4289088283002281 z112 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z269 : V 511 46 [7,56,73,146] 4 := prove_submatASV (Q:=46) (M:=511) (A:=[7,56,73,146]) (K:=4) (target:=46) (ngoal:=465) (m60:=qn0) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z270 : V 511 46 qa36 4 := trC 0x0 z269 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z271 : V 4095 1070 qa36 6 := prove_submatASV (Q:=1070) (M:=4095) (A:=qa36) (K:=6) (target:=1070) (ngoal:=3025) (m60:=qn1) (guard:=32) (binit:=33) (lanes:=[(511,5)]) (by decide +kernel) (bc z270 ball_nil) (by decide +kernel)
lemma z272 : V 48059 8346 qa24 6 := trC 0x2c93cc0c31c63c730a10430834b305 z271 (by decide +kernel)
lemma z273 : V 3003 154 qa59 4 := trC 0x2c90c31c62c7104248245 z269 (by decide +kernel)
lemma z274 : V 3549 152 qa59 4 := trC 0x2c60c51c4289088283002281 z112 (by decide +kernel)
lemma z275 : V 3822 138 qa59 4 := trC 0x2c61c52891880872432c22c1 z112 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z276 : V 4095 154 qa59 6 := prove_submatASV (Q:=154) (M:=4095) (A:=qa59) (K:=6) (target:=154) (ngoal:=3941) (m60:=4294967295) (guard:=133152) (binit:=137313) (lanes:=[(3003,5),(3549,5),(3822,5)]) (by decide +kernel) (bc z273 (bc z274 (bc z275 ball_nil))) (by decide +kernel)
lemma z277 : V 4095 154 qa24 6 := trC 0x0 z276 (by decide +kernel)
lemma z278 : V 61166 8330 qa24 6 := trC 0x2c83c62c50c728c38a0c908b3843423c1343 z121 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z279 : V 65535 8346 qa24 8 := prove_submatASV (Q:=8346) (M:=65535) (A:=qa24) (K:=8) (target:=8346) (ngoal:=57189) (m60:=36028797018963967) (guard:=8521760) (binit:=8788067) (lanes:=[(3549,5),(48059,7),(4095,7),(61166,7)]) (by decide +kernel) (bc z268 (bc z272 (bc z277 (bc z278 ball_nil)))) (by decide +kernel)
lemma z280 : V 3210488056750 4294969508 us2047 8 := trC 0xa4c8d0144a489cb84f1432479497cd041a4598a80e142946 z279 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z281 : V 63 13 qa20 3 := prove_submatASV (Q:=13) (M:=63) (A:=qa20) (K:=3) (target:=13) (ngoal:=50) (m60:=511) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z282 : V 2920 328 qa36 3 := trC 0x2042c62c2183245201 z281 (by decide +kernel)
lemma z283 : V 438 404 qa36 4 := trC 0x2041420861c31011c5 z10 (by decide +kernel)
lemma z284 : V 3462 1412 qa36 4 := trC 0x2042c20861c32812c5 z10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z285 : V 4095 1501 qa36 7 := prove_submatASV (Q:=1501) (M:=4095) (A:=qa36) (K:=7) (target:=1501) (ngoal:=2594) (m60:=4294967295) (guard:=133152) (binit:=141475) (lanes:=[(2920,4),(438,5),(3462,5)]) (by decide +kernel) (bc z282 (bc z283 (bc z284 ball_nil))) (by decide +kernel)
lemma z286 : V 2582358788416 2546916919360 us2047 7 := trC 0xa498cc5c68c390778a48490198880b505a42 z285 (by decide +kernel)
lemma z287 : V 51 18 [3,12,21] 3 := trC 0x144103 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z288 : V 63 30 [3,12,21] 4 := prove_submatASV (Q:=30) (M:=63) (A:=[3,12,21]) (K:=4) (target:=30) (ngoal:=33) (m60:=255) (guard:=32) (binit:=32) (lanes:=[(51,4)]) (by decide +kernel) (bc z287 ball_nil) (by decide +kernel)
lemma z289 : V 207 78 [3,12,48,85] 4 := trC 0x1c6185 z288 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z290 : V 255 78 [3,12,48,85] 5 := prove_submatASV (Q:=78) (M:=255) (A:=[3,12,48,85]) (K:=5) (target:=78) (ngoal:=177) (m60:=65535) (guard:=32) (binit:=32) (lanes:=[(207,5)]) (by decide +kernel) (bc z289 ball_nil) (by decide +kernel)
lemma z291 : V 39321 4248 qa11 5 := trC 0x3c82c60c23c4307205203 z290 (by decide +kernel)
lemma z292 : V 41130 8330 qa11 4 := trC 0x3c61c23453c11c3 z288 (by decide +kernel)
lemma z293 : V 45067 12298 qa11 4 := trC 0x3c6302344345303 z288 (by decide +kernel)
lemma z294 : V 45232 12432 qa11 4 := trC 0x3c63423041c53c11c3 z288 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z295 : V 65535 29406 qa11 8 := prove_submatASV (Q:=29406) (M:=65535) (A:=qa11) (K:=8) (target:=29406) (ngoal:=36129) (m60:=qn40) (guard:=8521760) (binit:=9320674) (lanes:=[(39321,6),(41130,5),(45067,5),(45232,5)]) (by decide +kernel) (bc z291 (bc z292 (bc z293 (bc z294 ball_nil)))) (by decide +kernel)
lemma z296 : V 3710865903030 1511829540020 us2047 8 := trC 0xa5094da0f98e5cc4c958b50a1440411031025c85c55874c6 z295 (by decide +kernel)
lemma z297 : V 57568 24768 qa11 4 := trC 0x3c63423841c53c1183 z288 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z298 : V 65535 25310 qa11 8 := prove_submatASV (Q:=25310) (M:=65535) (A:=qa11) (K:=8) (target:=25310) (ngoal:=40225) (m60:=qn5) (guard:=2080) (binit:=2275) (lanes:=[(41130,5),(57568,5)]) (by decide +kernel) (bc z292 (bc z297 ball_nil)) (by decide +kernel)
lemma z299 : V 3710865903030 1374390586548 us2047 8 := trC 0xa5094da0f98e5cc4c958b50a1440411031025c85c55874c6 z298 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2047 : root 2047 := extension 2047 6 us2047 (fun w:Nat=>if w=qn15 then qn29 else if w=qn16 then qn30 else if w=qn9 then qn24 else if w=qn17 then qn31 else if w=qn18 then qn32 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(qn42,137439215649,6),(qn43,549755816096,6),(2542630340928,2199024568384,6),(2582358786048, qn33,6),(qn44,2473901231104,6),(2611350077478,137440002084,6),(qn44,274877975552,6),(qn34, qn35,6),(2611350079872,2473902213248,6),(3699054477312, qn25,7),(2542620793152,274877913152,6),(3023668513536,824634771456,6),(3023668513580,3023658027044,7),(3210488056750,4294969508,8),(2582358788416,2546916919360,7),(3710865903030,1511829540020,8),(3710865903030,1374390586548,8)]) (by decide +kernel) (bc z255 (bc z256 (bc z257 (bc z258 (bc z259 (bc z260 (bc z261 (bc z262 (bc z263 (bc z264 (bc z265 (bc z266 (bc z267 (bc z280 (bc z286 (bc z296 (bc z299 ball_nil))))))))))))))))))
abbrev us3583:List Nat:=[63,4032,258048,16515072, qn22, qn20, qn29, qn30, qn24, qn32, qn10]
lemma z300 : V qn43 687194769568 us3583 6 := trC 0x9c3a429410c9148a472462c5244 z22 (by decide +kernel)
lemma z301 : V 3848290926648 2748779135024 us3583 6 := trC 0x9c3a02a413c94084470c6 z22 (by decide +kernel)
lemma z302 : V 1924152688668 1649268490260 us3583 6 := trC 0x9c3982a015495085870c69c59c4 z22 (by decide +kernel)
lemma z303 : V 1046902210560 210454708224 us3583 7 := trC 0x9c498394290184c80b7ca7895485074c6485 z56 (by decide +kernel)
lemma z304 : V 3023656979244 824633722916 us3583 6 := trC 0x9c3a429812492c82470c60c59c4 z22 (by decide +kernel)
lemma z305 : V 2954948771883 2336462471201 us3583 7 := trC 0x9c4903942a4154c48b4ca5c99c8a47946945 z56 (by decide +kernel)
lemma z306 : V 4123168853760 2473901231104 us3583 7 := trC 0x9c4a03982a413cc40b38a4493884074463c5 z56 (by decide +kernel)
lemma z307 : V 2024010940416 qn25 us3583 7 := trC 0x9c4983a0290184c80b88a789548507586485 z56 (by decide +kernel)
lemma z308 : V 1030792212495 412316864517 us3583 7 := trC 0x9c49039429813cc30b34a3899c8987946905 z56 (by decide +kernel)
lemma z309 : V 2817509294121 2748779331617 us3583 6 := trC 0x9c3902a415494885c70c6a45 z22 (by decide +kernel)
lemma z310 : V 3917025349632 qn35 us3583 7 := trC 0x9c4903a42a0154c48b5ca5893c8307446405 z56 (by decide +kernel)
lemma z311 : V 2061592166430 1236951629844 us3583 7 := trC 0x9c4983942a0154c50b4ca5899c8987946 z56 (by decide +kernel)
lemma z312 : V 3140706631680 qn33 us3583 7 := trC 0x9c4983a4290184c80b8ca7895485075c6485 z56 (by decide +kernel)
lemma z313 : V 219 136 qa25 4 := trC 0x1c40461021830051c1 z91 (by decide +kernel)
lemma z314 : V 438 164 qa25 4 := trC 0x1c4106203201 z61 (by decide +kernel)
lemma z315 : V 455 132 qa25 4 := trC 0x1c4186202203005201 z91 (by decide +kernel)
lemma z316 : V 504 168 qa25 4 := trC 0x1c41822061031c1205 z61 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z317 : V 511 172 qa25 6 := prove_submatASV (Q:=172) (M:=511) (A:=qa25) (K:=6) (target:=172) (ngoal:=339) (m60:=qn0) (guard:=8521760) (binit:=8788065) (lanes:=[(219,5),(438,5),(455,5),(504,5)]) (by decide +kernel) (bc z313 (bc z314 (bc z315 (bc z316 ball_nil)))) (by decide +kernel)
lemma z318 : V qn43 549755816096 us3583 6 := trC 0x9c8947a490c20c11432459c42c6 z317 (by decide +kernel)
lemma z319 : V 56784 5312 qa69 6 := trC 0x3c63833092c52823083041812c7 z139 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z320 : V 4095 333 qa42 6 := prove_submatASV (Q:=333) (M:=4095) (A:=qa42) (K:=6) (target:=333) (ngoal:=3762) (m60:=qn1) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z321 : V 65295 5133 qa69 6 := trC 0x34a3cc38b3093463c8387305 z320 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z322 : V 65535 5325 qa69 8 := prove_submatASV (Q:=5325) (M:=65535) (A:=qa69) (K:=8) (target:=5325) (ngoal:=60210) (m60:=qn5) (guard:=2080) (binit:=2145) (lanes:=[(56784,7),(65295,7)]) (by decide +kernel) (bc z319 (bc z321 ball_nil)) (by decide +kernel)
lemma z323 : V 4123168853820 274877975604 us3583 8 := trC 0x9cea50a0f98da4a44c40ba09a46448407a050c2a44a03a01 z322 (by decide +kernel)
lemma z324 : V 2024010940445 1103807905813 us3583 8 := trC 0x9ce91098fa0d84a78c80b8895464885075850c2004581 z322 (by decide +kernel)
lemma z325 : V 1563 1537 qa30 3 := trC 0x284106243285 z281 (by decide +kernel)
lemma z326 : V 1752 1600 qa30 3 := trC 0x2841061c2243285181 z281 (by decide +kernel)
lemma z327 : V 3462 3076 qa30 3 := trC 0x2841c62c32052c1 z281 (by decide +kernel)
lemma z328 : V 3504 3104 qa30 3 := trC 0x2841c61022c32051c1 z281 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z329 : V 4095 3685 qa30 7 := prove_submatASV (Q:=3685) (M:=4095) (A:=qa30) (K:=7) (target:=3685) (ngoal:=410) (m60:=qn1) (guard:=8521760) (binit:=9320675) (lanes:=[(1563,4),(1752,4),(3462,4),(3504,4)]) (by decide +kernel) (bc z325 (bc z326 (bc z327 (bc z328 ball_nil)))) (by decide +kernel)
lemma z330 : V 3023668513580 3023658027044 us3583 7 := trC 0x9cb2455480c298a204507081a4ca465c9a43 z329 (by decide +kernel)
lemma z331 : V 30471 8961 qa26 4 := trC 0x289243286247041044388342305 z269 (by decide +kernel)
lemma z332 : V 56784 2320 qa26 4 := trC 0x2862c52043893c83073033c22c1 z112 (by decide +kernel)
lemma z333 : V 3822 2600 qa26 4 := trC 0x2892432c62470412482c2245 z269 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z334 : V 65535 11065 qa26 7 := prove_submatASV (Q:=11065) (M:=65535) (A:=qa26) (K:=7) (target:=11065) (ngoal:=54470) (m60:=qn3) (guard:=133152) (binit:=141474) (lanes:=[(30471,5),(56784,5),(3822,5)]) (by decide +kernel) (bc z331 (bc z332 (bc z333 ball_nil))) (by decide +kernel)
lemma z335 : V 507375 76905 qa12 7 := trC 0x30b34c30934a44f49048d40e1c7488145486 z334 (by decide +kernel)
lemma z336 : V 439712 9248 qa12 4 := trC 0x3063452844494883c7483442301 z112 (by decide +kernel)
lemma z337 : V 777239 68625 qa12 6 := trC 0x30938c2833864474ca3c140428810b3c23c5 z271 (by decide +kernel)
lemma z338 : V 31710 10328 qa12 6 := trC 0x30938c3433861c73011c434810b342345 z271 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z339 : V qn0 76921 qa12 9 := prove_submatASV (Q:=76921) (M:=qn0) (A:=qa12) (K:=9) (target:=76921) (ngoal:=971654) (m60:=qn8) (guard:=8521760) (binit:=9054497) (lanes:=[(507375,8),(439712,5),(777239,7),(31710,7)]) (by decide +kernel) (bc z335 (bc z336 (bc z337 (bc z338 ball_nil)))) (by decide +kernel)
lemma z340 : V 4257402326848 1447405292608 us3583 9 := trC 0x9cda4fa0e90b98c8528d48937908115485ca5898865075c3985904501582 z339 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z341 : V 4095 3404 qa42 5 := prove_submatASV (Q:=3404) (M:=4095) (A:=qa42) (K:=5) (target:=3404) (ngoal:=691) (m60:=qn7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z342 : V 4095 3404 qa4 5 := trC 0x0 z341 (by decide +kernel)
lemma z343 : V 30471 5380 qa4 4 := trC 0x249243286047244348302385 z269 (by decide +kernel)
lemma z344 : V 61152 3136 qa4 4 := trC 0x2462c52843493c83872433c2381 z112 (by decide +kernel)
lemma z345 : V 48059 6408 qa4 6 := trC 0x24c14b04934a0441033023483473053c6 z276 (by decide +kernel)
lemma z346 : V 1911 340 qa60 4 := trC 0x149103186047104248285 z269 (by decide +kernel)
lemma z347 : V 3003 400 qa60 4 := trC 0x1c51c40490072432c22c1 z112 (by decide +kernel)
lemma z348 : V 3822 196 qa60 4 := trC 0x1c51842492c8287043282281 z112 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z349 : V 4095 468 qa60 6 := prove_submatASV (Q:=468) (M:=4095) (A:=qa60) (K:=6) (target:=468) (ngoal:=3627) (m60:=qn1) (guard:=133152) (binit:=137313) (lanes:=[(1911,5),(3003,5),(3822,5)]) (by decide +kernel) (bc z346 (bc z347 (bc z348 ball_nil))) (by decide +kernel)
lemma z350 : V 65520 7488 qa4 6 := trC 0x2462c82052872422c420128334a3cc30938b z349 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z351 : V 65535 7500 qa4 8 := prove_submatASV (Q:=7500) (M:=65535) (A:=qa4) (K:=8) (target:=7500) (ngoal:=58035) (m60:=qn5) (guard:=qn4) (binit:=562444514) (lanes:=[(4095,6),(30471,5),(61152,5),(48059,7),(65520,7)]) (by decide +kernel) (bc z342 (bc z343 (bc z344 (bc z345 (bc z350 ball_nil))))) (by decide +kernel)
lemma z352 : V 4187593363200 3577707826176 us3583 8 := trC 0x9caa4c989a0b3c644838540784e8d080d88f9c2a44981a03 z351 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z353 : V 4095 2617 qa50 7 := prove_submatASV (Q:=2617) (M:=4095) (A:=qa50) (K:=7) (target:=2617) (ngoal:=1478) (m60:=qn7) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z354 : V 1992872546304 1374390915072 us3583 7 := trC 0x9cb90998aa0c3c3301382404547485506588 z353 (by decide +kernel)
lemma z355 : V 216 136 qa43 3 := trC 0x1841c2183101 z126 (by decide +kernel)
lemma z356 : V 390 132 qa43 3 := trC 0x2041c21c1 z126 (by decide +kernel)
lemma z357 : V 3456 2176 qa43 3 := trC 0x2041c22c3281 z126 (by decide +kernel)
lemma z358 : V 511 141 qa43 6 := trC 0x2061831c91c50c2184 z139 (by decide +kernel)
lemma z359 : V 4039 2181 qa43 6 := trC 0x1862031c92452c22880042812c7 z139 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z360 : V 4095 2189 qa43 8 := prove_submatASV (Q:=2189) (M:=4095) (A:=qa43) (K:=8) (target:=2189) (ngoal:=1906) (m60:=qn1) (guard:=qn4) (binit:=562448676) (lanes:=[(216,4),(390,4),(3456,4),(511,7),(4039,7)]) (by decide +kernel) (bc z355 (bc z356 (bc z357 (bc z358 (bc z359 ball_nil))))) (by decide +kernel)
lemma z361 : V 488552558599 141733924869 us3583 8 := trC 0x9487cb34590778a30498980c386 z360 (by decide +kernel)
lemma z362 : V 2313 2049 qa44 3 := trC 0x2042c2003201 z126 (by decide +kernel)
lemma z363 : V 2720 2080 qa44 3 := trC 0x2442c21431c1 z126 (by decide +kernel)
lemma z364 : V 3084 2052 qa44 3 := trC 0x2842c2281 z126 (by decide +kernel)
lemma z365 : V 3003 2097 qa44 6 := trC 0x2462032c90450020c8244247 z139 (by decide +kernel)
lemma z366 : V 3549 2069 qa44 6 := trC 0x2862032c91851822c42c7 z139 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z367 : V 4095 2101 qa44 8 := prove_submatASV (Q:=2101) (M:=4095) (A:=qa44) (K:=8) (target:=2101) (ngoal:=1994) (m60:=qn1) (guard:=qn4) (binit:=562448676) (lanes:=[(2313,4),(2720,4),(3084,4),(3003,7),(3549,7)]) (by decide +kernel) (bc z362 (bc z363 (bc z364 (bc z365 (bc z366 ball_nil))))) (by decide +kernel)
lemma z368 : V 3642146377728 2199024635904 us3583 8 := trC 0x98aa0b909a4c3824033014445065874855c8 z367 (by decide +kernel)
lemma z369 : V 506895 66571 qa12 6 := trC 0x30a34c34b3494464884073c5082 z320 (by decide +kernel)
lemma z370 : V 777239 66579 qa12 6 := trC 0x30a38c38b3894464c84073c50823c4 z320 (by decide +kernel)
def tc371:TreeB:=(.branch 320 (.branch 160 (.branch 80 (.branch 40 (.leaf (8988,3,[28,528,768,8456])) (.leaf (8526,3,[14,66,320,8456]))) (.branch 120 (.leaf (24860,3,[28,8456,16656])) (.leaf (10510,3,[14,2054,2306,8456])))) (.branch 240 (.branch 200 (.leaf (329742,3,[14,67586,67590,327688])) (.leaf (101383,4,[7,3072,33793,67586,98304]))) (.branch 280 (.leaf (101376,3,[33792,98304])) (.leaf (506895,6,[15,33793,67586,499720]))))) (.branch 480 (.branch 400 (.branch 360 (.leaf (773141,6,[21,33793,67584,540688,753685])) (.leaf (101383,5,[7,33793,33797,98304]))) (.branch 440 (.leaf (947100,5,[896,270600,541200,917504,917532])) (.leaf (777239,6,[23,33793,67586,770064])))) (.branch 560 (.branch 520 (.leaf (101376,3,[67584,98304])) (.leaf (24860,3,[28,8456,16400,16660]))) (.branch 600 (.leaf (473550,6,[14,67650,270600,458752,459200])) (.leaf (506895,5,[15,67586,491520,492545,499720]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc371:treeOK qn0 66875 tc371=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z371 : V qn0 66875 qa12 9 := prove_submatASVX (Q:=66875) (M:=qn0) (A:=qa12) (K:=9) (target:=66875) (ngoal:=981700) (m60:=qn36) (guard:=2080) (binit:=2210) (lanes:=[(506895,7),(777239,7)]) (speedPick (marker5 tc371) oc371) (by decide +kernel) (bc z369 (bc z370 ball_nil)) (by decide +kernel)
lemma z372 : V 4257386582077 73014513717 us3583 9 := trC 0x9cda4fa0e98c90b8528d489381179078884a809a479c60c39c59c49c2 z371 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z373 : V 511 11 [7,56,73,146] 3 := prove_submatASV (Q:=11) (M:=511) (A:=[7,56,73,146]) (K:=3) (target:=11) (ngoal:=500) (m60:=262143) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z374 : V 30471 259 qa2 3 := trC 0x389348307286245384 z373 (by decide +kernel)
lemma z375 : V 56589 265 qa2 3 := trC 0x3893c83072862c5384382 z373 (by decide +kernel)
lemma z376 : V 56784 400 qa2 3 := trC 0x3893c83072862c53843033c22c1 z373 (by decide +kernel)
lemma z377 : V 57582 138 qa2 3 := trC 0x3893483c73c63c5344341 z373 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z378 : V 65535 411 qa2 6 := prove_submatASV (Q:=411) (M:=65535) (A:=qa2) (K:=6) (target:=411) (ngoal:=65124) (m60:=qn40) (guard:=8521760) (binit:=9054370) (lanes:=[(30471,4),(56589,4),(56784,4),(57582,4)]) (by decide +kernel) (bc z374 (bc z375 (bc z376 (bc z377 ball_nil)))) (by decide +kernel)
lemma z379 : V 777975 1587 qa1 6 := trC 0x44f40e4d04cd4cb2ca44c4c91c71c6448445444 z378 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z380 : V qn0 10043 qa1 7 := prove_submatASV (Q:=10043) (M:=qn0) (A:=qa1) (K:=7) (target:=10043) (ngoal:=1038532) (m60:=qn8) (guard:=32) (binit:=32) (lanes:=[(777975,7)]) (by decide +kernel) (bc z379 ball_nil) (by decide +kernel)
lemma z381 : V 1023663997 72821 qa21 7 := trC 0x6d269175461071360d38c6cf60b68e2482076ca2066090c30c2605604 z380 (by decide +kernel)
lemma z382 : V 3647 11 qa37 3 := trC 0x2c9288247 z373 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z383 : V 4095 203 qa37 4 := prove_submatASV (Q:=203) (M:=4095) (A:=qa37) (K:=4) (target:=203) (ngoal:=3892) (m60:=qn1) (guard:=32) (binit:=32) (lanes:=[(3647,4)]) (by decide +kernel) (bc z382 ball_nil) (by decide +kernel)
lemma z384 : V 30583 787 qa2 4 := trC 0x38c18628934b18524830a184347 z383 (by decide +kernel)
lemma z385 : V 56797 409 qa2 4 := trC 0x38c2861893cb3850c230a184387 z383 (by decide +kernel)
lemma z386 : V 3647 37 qa30 3 := trC 0x2892482c71060c5043002 z373 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z387 : V 4095 101 qa30 4 := prove_submatASV (Q:=101) (M:=4095) (A:=qa30) (K:=4) (target:=101) (ngoal:=3994) (m60:=4294967295) (guard:=32) (binit:=32) (lanes:=[(3647,4)]) (by decide +kernel) (bc z386 ball_nil) (by decide +kernel)
lemma z388 : V 61166 650 qa2 4 := trC 0x38b18538808234a1443470813cc3863c9383 z387 (by decide +kernel)
lemma z389 : V 61695 155 qa2 4 := trC 0x38c3463033c918b34534230a344347 z383 (by decide +kernel)
lemma z390 : V 65295 779 qa2 4 := trC 0x38c3c630334938534224830a347 z383 (by decide +kernel)
lemma z391 : V 65520 912 qa2 4 := trC 0x38b3453c830218a1443c734138c3c6389383 z387 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z392 : V 65535 923 qa2 6 := prove_submatASV (Q:=923) (M:=65535) (A:=qa2) (K:=6) (target:=923) (ngoal:=64612) (m60:=qn5) (guard:=qn6) (binit:=35995916385) (lanes:=[(30583,5),(56797,5),(61166,5),(61695,5),(65295,5),(65520,5)]) (by decide +kernel) (bc z384 (bc z385 (bc z388 (bc z389 (bc z390 (bc z391 ball_nil)))))) (by decide +kernel)
lemma z393 : V 507375 3371 qa1 6 := trC 0x44f40e49048d1c71c620820548b2ca40c489 z392 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z394 : V qn0 3899 qa1 7 := prove_submatASV (Q:=3899) (M:=qn0) (A:=qa1) (K:=7) (target:=3899) (ngoal:=1044676) (m60:=qn8) (guard:=32) (binit:=32) (lanes:=[(507375,7)]) (by decide +kernel) (bc z393 ball_nil) (by decide +kernel)
lemma z395 : V 1039404925 1313909 qa21 7 := trC 0x6d271375469161054d58e5cf50c70b24870950a7077060c3104705702 z394 (by decide +kernel)
lemma z396 : V 3647 13 qa61 3 := trC 0x2892c62431082c50c20c7244 z169 (by decide +kernel)
lemma z397 : V 4088 200 qa61 3 := trC 0x2c92862432880c22c72842c1 z169 (by decide +kernel)
lemma z398 : V 4039 197 qa61 4 := trC 0x2892c32460472c12c4282285 z171 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z399 : V 4095 205 qa61 6 := prove_submatASV (Q:=205) (M:=4095) (A:=qa61) (K:=6) (target:=205) (ngoal:=3890) (m60:=qn1) (guard:=133152) (binit:=137378) (lanes:=[(3647,4),(4088,4),(4039,5)]) (by decide +kernel) (bc z396 (bc z397 (bc z398 ball_nil))) (by decide +kernel)
lemma z400 : V 48059 793 qa2 6 := trC 0x34b1452483cc2460c33c930a3043c7 z399 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z401 : V 65535 793 qa2 6 := prove_submatASV (Q:=793) (M:=65535) (A:=qa2) (K:=6) (target:=793) (ngoal:=64742) (m60:=36028797018963967) (guard:=32) (binit:=31) (lanes:=[(48059,7)]) (by decide +kernel) (bc z400 ball_nil) (by decide +kernel)
lemma z402 : V 777975 3121 qa1 6 := trC 0x44f40e4d04cd1c71c62482452444cb2ca44c4c9 z401 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z403 : V qn0 3385 qa1 7 := prove_submatASV (Q:=3385) (M:=qn0) (A:=qa1) (K:=7) (target:=3385) (ngoal:=1045190) (m60:=2475880078570760549798248447) (guard:=32) (binit:=32) (lanes:=[(777975,7)]) (by decide +kernel) (bc z402 ball_nil) (by decide +kernel)
lemma z404 : V 1039654720 1383488 qa21 7 := trC 0x6d27546917136106086ca38768930654d5cf50c58e70b6c35056827045c1 z403 (by decide +kernel)
lemma z405 : V 14057888 33056 qa9 3 := trC 0x5895c85074464853c45c3582441 z373 (by decide +kernel)
lemma z406 : V 14680526 328 qa9 3 := trC 0x5895485c70860455435c2581 z373 (by decide +kernel)
lemma z407 : V 29389696 8960 qa9 3 := trC 0x5896085c7306385344603242581 z373 (by decide +kernel)
lemma z408 : V 16220655 33129 qa9 6 := trC 0x58f54e5d050d44b40a48c5c90870460c80050c30c25c45c1 z378 (by decide +kernel)
lemma z409 : V 24141559 1649 qa9 6 := trC 0x58f54e61050d50b2ca58c509087046108005003002584 z378 (by decide +kernel)
lemma z410 : V 31388701 42009 qa9 6 := trC 0x58f60e5d050d44b4ca48c5c9507586608445442 z378 (by decide +kernel)
lemma z411 : V 31389600 42784 qa9 6 := trC 0x58f60e5d050d44b4ca48c5c95075866084456034c25c4581 z378 (by decide +kernel)
lemma z412 : V 31488990 9048 qa9 6 := trC 0x58f54e6105cd5cb2ca58c5490870461080c50c30c2584541 z378 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z413 : V qn2 42873 qa9 9 := prove_submatASV (Q:=42873) (M:=qn2) (A:=qa9) (K:=9) (target:=42873) (ngoal:=33511558) (m60:=qn48) (guard:=142971416741920) (binit:=151907130300773) (lanes:=[(14057888,4),(14680526,4),(29389696,4),(16220655,7),(24141559,7),(31388701,7),(31389600,7),(31488990,7)]) (by decide +kernel) (bc z405 (bc z406 (bc z407 (bc z408 (bc z409 (bc z410 (bc z411 (bc z412 ball_nil)))))))) (by decide +kernel)
lemma z414 : V 1005567739 335089 qa21 9 := trC 0x6d76567597187556524d17146d36d06cd34c64f70e6cb0c314514424824770a6c9706 z413 (by decide +kernel)
lemma z415 : V 117469639 4293 qa21 6 := trC 0x64b34568c38660a304 z399 (by decide +kernel)
lemma z416 : V 1014750 2330 qa1 6 := trC 0x44f1ce31008d4c72464484034c22c44c148b20a44c449 z401 (by decide +kernel)
lemma z417 : V 492015 299 qa1 4 := trC 0x44c4063c34891cb1854024883ca404407 z383 (by decide +kernel)
lemma z418 : V 506895 3083 qa1 4 := trC 0x44c4863c340930b3453024483ca307 z383 (by decide +kernel)
lemma z419 : V 507360 3360 qa1 4 := trC 0x44b4054883c248a18420714130c306349443 z387 (by decide +kernel)
lemma z420 : V 1911 19 qa50 3 := trC 0x289248287286285284 z373 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z421 : V 4095 27 qa50 4 := prove_submatASV (Q:=27) (M:=4095) (A:=qa50) (K:=4) (target:=27) (ngoal:=4068) (m60:=4294967295) (guard:=32) (binit:=32) (lanes:=[(1911,4)]) (by decide +kernel) (bc z420 ball_nil) (by decide +kernel)
lemma z422 : V 754423 51 qa1 4 := trC 0x44b40a4cc3c91c71c6408405404 z421 (by decide +kernel)
lemma z423 : V 979997 1049 qa1 4 := trC 0x44b48a4cc3c93073463884450c2444 z421 (by decide +kernel)
lemma z424 : V 777975 3123 qa1 6 := trC 0x44f4ce41040d1cb18c149407446408405402404 z378 (by decide +kernel)
lemma z425 : V 980925 1337 qa1 6 := trC 0x44f4ce49048d48b44a4cc4891c7446488445442 z378 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z426 : V qn0 3387 qa1 8 := prove_submatASV (Q:=3387) (M:=qn0) (A:=qa1) (K:=8) (target:=3387) (ngoal:=1045188) (m60:=qn36) (guard:=9150170671482912) (binit:=9436115686537441) (lanes:=[(1014750,7),(492015,5),(506895,5),(507360,5),(754423,5),(979997,5),(507375,7),(777975,7),(980925,7)]) (by decide +kernel) (bc z416 (bc z417 (bc z418 (bc z419 (bc z422 (bc z423 (bc z393 (bc z424 (bc z425 ball_nil))))))))) (by decide +kernel)
lemma z427 : V 1039650877 1380405 qa21 8 := trC 0x6d27546917136106086ca38768930654d5cf50c58e70b0c35450c2544 z426 (by decide +kernel)
lemma z428 : V 4095 666 qa2 6 := trC 0x28c20b0880070c5046004003 z173 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z429 : V 65535 666 qa2 6 := prove_submatASV (Q:=666) (M:=65535) (A:=qa2) (K:=6) (target:=666) (ngoal:=64869) (m60:=36028797018963967) (guard:=32) (binit:=31) (lanes:=[(4095,7)]) (by decide +kernel) (bc z428 ball_nil) (by decide +kernel)
lemma z430 : V 1014750 4692 qa38 6 := trC 0x48f40d4d044e44b2c948c40a0c3041104102487485408406 z429 (by decide +kernel)
lemma z431 : V 426413 37 qa38 3 := trC 0x4894483c7486445484483482 z373 (by decide +kernel)
lemma z432 : V 439712 5152 qa38 3 := trC 0x4894483c7486445484343302281 z373 (by decide +kernel)
lemma z433 : V 946204 4116 qa38 3 := trC 0x4894c8447346385304303382301 z373 (by decide +kernel)
lemma z434 : V 913275 1649 qa38 6 := trC 0x48f40e4d04cd40b2ca48c4090c70461080054030c2484481 z378 (by decide +kernel)
lemma z435 : V 980925 5685 qa38 6 := trC 0x48f44e4d04cd2071c624824544b4ca48c4490c30c24c4 z392 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z436 : V qn0 5749 qa38 8 := prove_submatASV (Q:=5749) (M:=qn0) (A:=qa38) (K:=8) (target:=5749) (ngoal:=1042826) (m60:=qn36) (guard:=qn6) (binit:=35996715297) (lanes:=[(1014750,7),(426413,4),(439712,4),(946204,4),(913275,7),(980925,7)]) (by decide +kernel) (bc z430 (bc z431 (bc z432 (bc z433 (bc z434 (bc z435 ball_nil)))))) (by decide +kernel)
lemma z437 : V 528222175 1311957 qa21 8 := trC 0x6d365171469261054e70c58f50d6cb2491c76ca6c86c6 z436 (by decide +kernel)
lemma z438 : V 1044735 20669 qa45 7 := trC 0x4504cc48840434f44b34730304d40904514e48a z188 (by decide +kernel)
lemma z439 : V 975086 16556 qa45 6 := trC 0x44c34b04914a4c83c70c54c64843833813c2 z173 (by decide +kernel)
lemma z440 : V 460663 309 qa45 6 := trC 0x44b24514848c44618940a184407 z399 (by decide +kernel)
lemma z441 : V 489328 20784 qa45 6 := trC 0x44b24534214848c44638318940a184301407 z399 (by decide +kernel)
lemma z442 : V 908752 20880 qa45 6 := trC 0x48b4851823884cc4c63833c940a3c4481307 z399 (by decide +kernel)
def tc443:TreeB:=(.branch 440 (.branch 200 (.branch 80 (.branch 40 (.leaf (102411,3,[11,32776,36864,69633])) (.leaf (593931,3,[2,11,69633,528392]))) (.branch 120 (.leaf (102411,3,[11,32776,36866,69633])) (.branch 160 (.leaf (590091,3,[2,11,65793,524552])) (.leaf (765963,4,[11,45056,139266,557064]))))) (.branch 320 (.branch 240 (.leaf (835788,5,[192,49152,49164,278596])) (.branch 280 (.leaf (102,3,[68,96])) (.leaf (49344,3,[192,16448])))) (.branch 360 (.leaf (67851,3,[11,2056,2306,65793])) (.branch 400 (.leaf (986895,5,[15,3840,263172,328965,526344])) (.leaf (95488,4,[1280,8192,17408,28672])))))) (.branch 640 (.branch 520 (.branch 480 (.leaf (986895,5,[15,3840,131586,263172,328965])) (.leaf (238,4,[34,68,224]))) (.branch 560 (.leaf (917742,5,[14,224,262212,393318])) (.branch 600 (.leaf (24672,3,[96,16448])) (.leaf (975086,6,[14,224,57344,188450,278596]))))) (.branch 760 (.branch 680 (.leaf (102,3,[34,96])) (.branch 720 (.leaf (975086,6,[14,224,57344,139490,278596])) (.leaf (327943,3,[2,7,65793,262404])))) (.branch 800 (.leaf (83207,4,[7,16386,17412,17666,65793])) (.branch 840 (.leaf (68048,3,[208,2176,2304,65808])) (.leaf (975086,6,[14,224,57344,557192,696490])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc443:treeOK qn0 20925 tc443=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z443 : V qn0 20925 qa45 9 := prove_submatASVX (Q:=20925) (M:=qn0) (A:=qa45) (K:=9) (target:=20925) (ngoal:=1027650) (m60:=qn8) (guard:=qn4) (binit:=579479713) (lanes:=[(1044735,8),(975086,7),(460663,7),(489328,7),(908752,7)]) (speedPick (marker5 tc443) oc443) (by decide +kernel) (bc z438 (bc z439 (bc z440 (bc z441 (bc z442 ball_nil))))) (by decide +kernel)
lemma z444 : V 664697319 1317093 qa21 9 := trC 0x65234a4ce1c675464c5d01c464869338b50f20761130968d685 z443 (by decide +kernel)
lemma z445 : V 372064 74016 qa51 5 := trC 0x2842c53463c74084893413c2483 z232 (by decide +kernel)
lemma z446 : V 492015 65834 qa51 6 := trC 0x44c3cb48940a0880070c5046084043481482 z173 (by decide +kernel)
lemma z447 : V 754423 66098 qa51 6 := trC 0x44c3cb4c940a088007046084043401402 z173 (by decide +kernel)
lemma z448 : V 1013790 73754 qa51 6 := trC 0x30b3852c234844c4c640348940a384441387 z399 (by decide +kernel)
def tc449:TreeB:=(.branch 960 (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (17046,3,[22,642,16384,16912])) (.branch 80 (.leaf (16982,3,[22,66,576,16912])) (.leaf (17076,3,[52,672,16384,16912])))) (.branch 160 (.leaf (287616,3,[896,16896,24576,270592])) (.branch 200 (.leaf (271776,3,[416,9216,263200,270592])) (.leaf (18966,3,[22,2054,2562,16912]))))) (.branch 360 (.branch 280 (.leaf (524950,3,[22,642,524310,524816])) (.branch 320 (.leaf (17073,3,[17,33,672,16912])) (.leaf (337920,3,[270336,327680])))) (.branch 400 (.leaf (16982,3,[22,576,16450,16912])) (.branch 440 (.leaf (30750,4,[30,2050,16400,24600])) (.leaf (18096,3,[672,1072,16912,17424])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (337934,4,[14,10240,67586,270344,327680])) (.branch 560 (.leaf (1009692,6,[28,67584,270344,540688,983068])) (.leaf (1013790,6,[30,67586,270344,540688,999440])))) (.branch 640 (.leaf (18966,3,[22,2562,16912,18454])) (.branch 680 (.leaf (1013790,5,[30,67586,811032,999440])) (.leaf (337934,5,[14,270344,270348,327680]))))) (.branch 840 (.branch 760 (.leaf (1014720,6,[30720,67648,270592,541184,983040])) (.branch 800 (.leaf (17076,3,[20,52,672,16912])) (.leaf (286748,3,[28,24576,270344,278544])))) (.branch 880 (.leaf (18966,3,[22,2562,16912,18946])) (.branch 920 (.leaf (473102,5,[67586,270344,458752,473088])) (.leaf (507360,5,[480,48160,67648,270592,491520]))))))) (.branch 1440 (.branch 1200 (.branch 1080 (.branch 1000 (.leaf (541270,5,[66,576,524288,524310,541200])) (.branch 1040 (.leaf (98400,3,[96,65600])) (.leaf (980925,6,[29,928,270600,541200,951329])))) (.branch 1120 (.leaf (473102,4,[14,67586,458752,466952])) (.branch 1160 (.leaf (287616,3,[896,24576,270592,279040])) (.leaf (947100,4,[896,28700,270600,541200,917532]))))) (.branch 1320 (.branch 1240 (.leaf (274446,3,[14,12290,262158,270344])) (.branch 1280 (.leaf (524988,4,[28,672,524296,524348,524816])) (.leaf (1013790,6,[30,67586,270344,473102,983040])))) (.branch 1360 (.leaf (590422,4,[22,70,576,65602,590352])) (.branch 1400 (.leaf (524985,4,[25,672,524296,524329,524816])) (.leaf (882710,6,[22,30742,67586,270336,540688])))))) (.branch 1680 (.branch 1560 (.branch 1480 (.leaf (17143,6,[23,33,66,16384,16912])) (.branch 1520 (.leaf (1014720,5,[960,67648,270592,555520,983040])) (.leaf (337920,3,[2048,67584,327680])))) (.branch 1600 (.leaf (328000,3,[320,65600])) (.branch 1640 (.leaf (337312,4,[416,74752,270592,327680,328736])) (.leaf (1013790,6,[30,67586,540688,811032,983040]))))) (.branch 1800 (.branch 1720 (.leaf (24311,5,[23,1057,16912,23618,24290])) (.branch 1760 (.leaf (1013790,5,[67586,270344,540688,983070,985090])) (.leaf (17073,3,[17,672,16417,16912])))) (.branch 1880 (.branch 1840 (.leaf (590486,4,[22,66178,524308,524816,589824])) (.leaf (1013790,6,[30,67586,540688,743446,983040]))) (.branch 1920 (.leaf (18096,3,[672,1072,1184,16912])) (.leaf (295336,3,[416,32808,262408,294952]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc449:treeOK qn0 74554 tc449=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z449 : V qn0 74554 qa51 9 := prove_submatASVX (Q:=74554) (M:=qn0) (A:=qa51) (K:=9) (target:=74554) (ngoal:=974021) (m60:=qn36) (guard:=8521760) (binit:=9054371) (lanes:=[(372064,6),(492015,7),(754423,7),(1013790,7)]) (speedPick (marker5 tc449) oc449) (by decide +kernel) (bc z445 (bc z446 (bc z447 (bc z448 ball_nil)))) (by decide +kernel)
lemma z450 : V 16510910 1117364 qa21 9 := trC 0x3cd34b44f44c40e5524d05d45115930c30411450c214424824654a207509 z449 (by decide +kernel)
def tc451:TreeB:=(.branch 640 (.branch 320 (.branch 160 (.branch 80 (.branch 40 (.leaf (16915008,3,[2624,133120,135168,16781376])) (.leaf (67242028,3,[44,133152,67110916]))) (.branch 120 (.leaf (21336064,3,[102400,4456448,4521984,17043456])) (.leaf (16814784,3,[704,36864,36992,16781376])))) (.branch 240 (.branch 200 (.leaf (87294016,3,[3407872,16777216,17039424,68157504])) (.leaf (21235264,3,[1600,4195328,4456448,17039424]))) (.branch 280 (.leaf (25430592,4,[2624,8390656,16779840,17039424])) (.leaf (553654848,3,[2624,16781376,536877056]))))) (.branch 480 (.branch 400 (.branch 360 (.leaf (21235264,3,[1600,4456448,4457472,17039424])) (.leaf (72351772,3,[28,4194320,5242880,68157444]))) (.branch 440 (.leaf (16912425,4,[131104,135168,16781313,16912384])) (.leaf (16915008,4,[2624,133120,16779840,16781376])))) (.branch 560 (.branch 520 (.leaf (83886157,4,[13,16777225,16777281])) (.leaf (19137216,3,[704,2359296,2359424,17039424]))) (.branch 600 (.leaf (335545372,3,[28,67109892,268435456,268436496])) (.leaf (755161965,5,[45,184365,16781377,67128132,537004064])))))) (.branch 960 (.branch 800 (.branch 720 (.branch 680 (.leaf (477216796,6,[28,7340032,7454720,68173828,272695312])) (.leaf (553912896,3,[2624,16777792,17039424,537135104]))) (.branch 760 (.leaf (84023341,5,[45,133152,16781313,67110916,67246084])) (.leaf (335609884,3,[28,67108892,67174404,268501008])))) (.branch 880 (.branch 840 (.leaf (268436764,3,[28,260,1280,268436496])) (.leaf (537004076,4,[44,131076,133124,537004064]))) (.branch 920 (.leaf (76548136,3,[40,8390688,9437224,68159488])) (.leaf (732695232,4,[2752,17039424,44826752,548145152]))))) (.branch 1120 (.branch 1040 (.branch 1000 (.leaf (67242028,3,[44,133152,67110916,67241988])) (.leaf (21336064,3,[102400,4259840,4456448,17043456]))) (.branch 1080 (.leaf (272695312,3,[4194320,4259840])) (.leaf (17272832,4,[233472,393216,458752,17043456])))) (.branch 1200 (.branch 1160 (.leaf (187478720,5,[45056,45760,2883584,17043520,34087040])) (.leaf (16923360,5,[2752,8352,133152,143392,16781376]))) (.branch 1240 (.leaf (13844520,4,[213032,1064960,4259840,8519712,13631528])) (.branch 1280 (.leaf (755161965,6,[45,184320,16781377,67128132,537004064])) (.leaf (25428009,3,[41,8388640,8650752,17039361]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc451:treeOK 1073741823 1383669 tc451=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z451 : V 1073741823 1383669 qa21 11 := prove_submatASVX (Q:=1383669) (M:=1073741823) (A:=qa21) (K:=11) (target:=1383669) (ngoal:=1072358154) (m60:=105312291668557186697918027683670432318895095400549111254310977535) (guard:=9150170671482912) (binit:=9436183348525283) (lanes:=[(1023663997,8),(1039404925,8),(1039654720,8),(1005567739,10),(117469639,7),(1039650877,9),(528222175,9),(664697319,10),(16510910,10)]) (speedPick (marker5 tc451) oc451) (by decide +kernel) (bc z381 (bc z395 (bc z404 (bc z414 (bc z415 (bc z427 (bc z437 (bc z444 (bc z450 ball_nil))))))))) (by decide +kernel)
lemma z452 : V 4329343811583 1383669 us3583 11 := trC 0x9dc95aa5e99ba1d919 z451 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3583 : root 3583 := extension 3583 6 us3583 (fun w:Nat=>if w=qn15 then qn29 else if w=qn16 then qn30 else if w=qn9 then qn24 else if w=qn18 then qn32 else if w=qn6 then qn10 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(qn43,687194769568,6),(3848290926648,2748779135024,6),(1924152688668,1649268490260,6),(1046902210560,210454708224,7),(3023656979244,824633722916,6),(2954948771883,2336462471201,7),(4123168853760,2473901231104,7),(2024010940416, qn25,7),(1030792212495,412316864517,7),(2817509294121,2748779331617,6),(3917025349632, qn35,7),(2061592166430,1236951629844,7),(3140706631680, qn33,7),(qn43,549755816096,6),(4123168853820,274877975604,8),(2024010940445,1103807905813,8),(3023668513580,3023658027044,7),(4257402326848,1447405292608,9),(4187593363200,3577707826176,8),(1992872546304,1374390915072,7),(488552558599,141733924869,8),(3642146377728,2199024635904,8),(4257386582077,73014513717,9),(4329343811583,1383669,11)]) (by decide +kernel) (bc z300 (bc z301 (bc z302 (bc z303 (bc z304 (bc z305 (bc z306 (bc z307 (bc z308 (bc z309 (bc z310 (bc z311 (bc z312 (bc z318 (bc z323 (bc z324 (bc z330 (bc z340 (bc z352 (bc z354 (bc z361 (bc z368 (bc z372 (bc z452 ball_nil)))))))))))))))))))))))))
abbrev us3071:List Nat:=[63,4032,258048,16515072, qn22, qn20, qn29, qn30, qn24, qn31, qn10]
lemma z453 : V 3435974041650 137439019056 us3071 6 := trC 0xa06404949347048a43441a02 z31 (by decide +kernel)
lemma z454 : V 1443114602496 1099513008128 us3071 6 := trC 0xa03582401989508387906485304 z22 (by decide +kernel)
lemma z455 : V qn45 qn25 us3071 6 := trC 0xa03982901889808787586505484 z22 (by decide +kernel)
lemma z456 : V 3629247368448 1378684505088 us3071 6 := trC 0xa03a419828868c48052892c7288 z41 (by decide +kernel)
lemma z457 : V qn34 2199023587328 us3071 6 := trC 0xa06905a445894885c7403302441 z45 (by decide +kernel)
lemma z458 : V 3629247581440 3577707826176 us3071 7 := trC 0xa04881403282a488c54472c698c80938b80a z87 (by decide +kernel)
lemma z459 : V qn44 274877975552 us3071 6 := trC 0xa06404285989387988a434412c2 z31 (by decide +kernel)
lemma z460 : V 3629247578112 2478196195328 us3071 6 := trC 0xa06a449854094473888838c1802 z31 (by decide +kernel)
lemma z461 : V 3848290930176 549755882496 us3071 6 := trC 0xa064042859c93c7248a434412c2 z31 (by decide +kernel)
lemma z462 : V 438 258 qa25 4 := trC 0x1c4106203201 z54 (by decide +kernel)
lemma z463 : V 455 258 qa25 4 := trC 0x1c4186202203005201 z54 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z464 : V 511 266 qa25 6 := prove_submatASV (Q:=266) (M:=511) (A:=qa25) (K:=6) (target:=266) (ngoal:=245) (m60:=262143) (guard:=2080) (binit:=2145) (lanes:=[(438,5),(455,5)]) (by decide +kernel) (bc z462 (bc z463 ball_nil)) (by decide +kernel)
lemma z465 : V 3573426634752 2199024369664 us3071 6 := trC 0xa08987a494023814435855045c6 z464 (by decide +kernel)
lemma z466 : V 28791 86 qa2 4 := trC 0x389186307104348305 z269 (by decide +kernel)
lemma z467 : V 56589 1036 qa2 4 := trC 0x3862850843093080073c32c23c1 z112 (by decide +kernel)
lemma z468 : V 61152 1216 qa2 4 := trC 0x3862851843492483873c32c2241 z112 (by decide +kernel)
lemma z469 : V 30583 1110 qa2 6 := trC 0x38628808530220434a34c30938b z349 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z470 : V 65535 1246 qa2 8 := prove_submatASV (Q:=1246) (M:=65535) (A:=qa2) (K:=8) (target:=1246) (ngoal:=64289) (m60:=qn5) (guard:=8521760) (binit:=8796387) (lanes:=[(28791,5),(56589,5),(61152,5),(30583,7)]) (by decide +kernel) (bc z466 (bc z467 (bc z468 (bc z469 ball_nil)))) (by decide +kernel)
lemma z471 : V 3710851968438 68788 us3071 8 := trC 0xa0f40b10340794d3490411c598ea0a1c2986a5044c984448 z470 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3071 : root 3071 := extension 3071 6 us3071 (fun w:Nat=>if w=qn15 then qn29 else if w=qn16 then qn30 else if w=qn9 then qn24 else if w=qn17 then qn31 else if w=qn6 then qn10 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(3435974041650,137439019056,6),(1443114602496,1099513008128,6),(qn45, qn25,6),(3629247368448,1378684505088,6),(qn34,2199023587328,6),(3629247581440,3577707826176,7),(qn44,274877975552,6),(3629247578112,2478196195328,6),(3848290930176,549755882496,6),(3573426634752,2199024369664,6),(3710851968438,68788,8)]) (by decide +kernel) (bc z453 (bc z454 (bc z455 (bc z456 (bc z457 (bc z458 (bc z459 (bc z460 (bc z461 (bc z465 (bc z471 ball_nil))))))))))))
abbrev us3967:List Nat:=[63,4032,258048,16515072, qn22, qn20, qn29, qn24, qn31, qn32, qn10]
lemma z472 : V qn42 137439215649 us3967 6 := trC 0x948a479094c25c14834c51445c6 z317 (by decide +kernel)
lemma z473 : V 1511828579712 274877973632 us3967 6 := trC 0x946a05984349408387403282341 z45 (by decide +kernel)
lemma z474 : V 3435974041650 2336462274608 us3967 6 := trC 0x943a02a41349408447a06a04 z22 (by decide +kernel)
lemma z475 : V 962072675214 549755814020 us3967 6 := trC 0x9489879c99429c1243945244246 z464 (by decide +kernel)
lemma z476 : V 1535450898454 1516123521044 us3967 7 := trC 0x94b3457c898a384807081a0c406889343 z329 (by decide +kernel)
lemma z477 : V 2611350077478 137440002084 us3967 6 := trC 0x948a479894c25c15034c5144506 z317 (by decide +kernel)
lemma z478 : V 481036366272 274877911232 us3967 6 := trC 0x946905984349308387303382341 z45 (by decide +kernel)
lemma z479 : V 2652142305318 2340757176356 us3967 6 := trC 0x943982a417c98088c7986945984 z22 (by decide +kernel)
lemma z480 : V 2652142307712 416611829888 us3967 6 := trC 0x943a419827c68c48051c92c7 z41 (by decide +kernel)
lemma z481 : V 1605250056192 qn25 us3967 7 := trC 0x944983a029017cc80b88a7894c8507586485 z56 (by decide +kernel)
lemma z482 : V 977105060736 828928688256 us3967 6 := trC 0x9469c49851c92477c3841802 z31 (by decide +kernel)
lemma z483 : V 3642146377728 2199024635904 us3967 8 := trC 0x98aa0b909a4c3824033014445065874855c8 z367 (by decide +kernel)
lemma z484 : V 2721945747456 qn33 us3967 7 := trC 0x944983a429017cc80b8ca7894c85075c6485 z56 (by decide +kernel)
lemma z485 : V 3504706891776 qn35 us3967 7 := trC 0x944903a42a014cc48b5ca589348307446405 z56 (by decide +kernel)
lemma z486 : V 1542 1026 qa4 3 := trC 0x244283281 z0 (by decide +kernel)
lemma z487 : V 48048 2320 qa4 4 := trC 0x2462c52043493c83072433c22c1 z112 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z488 : V 65535 19803 qa4 8 := prove_submatASV (Q:=19803) (M:=65535) (A:=qa4) (K:=8) (target:=19803) (ngoal:=45732) (m60:=qn5) (guard:=2080) (binit:=2276) (lanes:=[(1542,4),(48048,5)]) (by decide +kernel) (bc z486 (bc z487 ball_nil)) (by decide +kernel)
lemma z489 : V 1605250057664 1447405290688 us3967 8 := trC 0x94aa0c90998b7ce89078d80f4c6588485507582984501903 z488 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z490 : V 511 165 [7,448,146,292] 5 := prove_submatASV (Q:=165) (M:=511) (A:=[7,448,146,292]) (K:=5) (target:=165) (ngoal:=346) (m60:=qn0) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z491 : V 30576 9296 qa62 5 := trC 0x204245286307348389241282303 z490 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z492 : V 4095 1070 [7,56,3584,1170,2340] 6 := prove_submatASV (Q:=1070) (M:=4095) (A:=[7,56,3584,1170,2340]) (K:=6) (target:=1070) (ngoal:=3025) (m60:=qn1) (guard:=0) (binit:=0) (lanes:=[]) (by decide +kernel) ball_nil (by decide +kernel)
lemma z493 : V 48059 8346 qa62 6 := trC 0x20730a1042c93cc1031c630834b305 z492 (by decide +kernel)
lemma z494 : V 65295 9230 qa62 6 := trC 0x20a20b3063c8347385002003 z320 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z495 : V 65535 9438 qa62 8 := prove_submatASV (Q:=9438) (M:=65535) (A:=qa62) (K:=8) (target:=9438) (ngoal:=56097) (m60:=qn3) (guard:=133152) (binit:=137314) (lanes:=[(30576,6),(48059,7),(65295,7)]) (by decide +kernel) (bc z491 (bc z493 (bc z494 ball_nil))) (by decide +kernel)
lemma z496 : V 3768833805750 1103806598324 us3967 8 := trC 0x9497cd0411c5a4c8d0144a4898a80e082946a0b88fa43a07 z495 (by decide +kernel)
lemma z497 : V 1605244028375 73014445269 us3967 8 := trC 0x9497cd0411c5a0c8901c428898a80e08294690b78f z495 (by decide +kernel)
lemma z498 : V 1048335 263437 qa19 6 := trC 0x34f3ce31044b4ca40c4894c74064884450430c2004 z378 (by decide +kernel)
lemma z499 : V 487543 262197 qa19 6 := trC 0x34744a04114430940c04310638848b345 z492 (by decide +kernel)
lemma z500 : V 489328 263472 qa19 6 := trC 0x34744a44114430940c30310638848b482345 z492 (by decide +kernel)
lemma z501 : V 61166 1196 qa19 6 := trC 0x3470411443c91431c6388382345 z492 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z502 : V qn0 263613 qa19 9 := prove_submatASV (Q:=263613) (M:=qn0) (A:=qa19) (K:=9) (target:=263613) (ngoal:=784962) (m60:=qn8) (guard:=8521760) (binit:=9054370) (lanes:=[(1048335,7),(487543,7),(489328,7),(61166,7)]) (by decide +kernel) (bc z498 (bc z499 (bc z500 (bc z501 ball_nil)))) (by decide +kernel)
lemma z503 : V 1605250057687 4296279253 us3967 9 := trC 0x94e7d24ca1c6a1089458c10428890d79148918598f81350b807 z502 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3967 : root 3967 := extension 3967 6 us3967 (fun w:Nat=>if w=qn15 then qn29 else if w=qn9 then qn24 else if w=qn17 then qn31 else if w=qn18 then qn32 else if w=qn6 then qn10 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(qn42,137439215649,6),(1511828579712,274877973632,6),(3435974041650,2336462274608,6),(962072675214,549755814020,6),(1535450898454,1516123521044,7),(2611350077478,137440002084,6),(481036366272,274877911232,6),(2652142305318,2340757176356,6),(2652142307712,416611829888,6),(1605250056192, qn25,7),(977105060736,828928688256,6),(3642146377728,2199024635904,8),(2721945747456, qn33,7),(3504706891776, qn35,7),(1605250057664,1447405290688,8),(3768833805750,1103806598324,8),(1605244028375,73014445269,8),(1605250057687,4296279253,9)]) (by decide +kernel) (bc z472 (bc z473 (bc z474 (bc z475 (bc z476 (bc z477 (bc z478 (bc z479 (bc z480 (bc z481 (bc z482 (bc z483 (bc z484 (bc z485 (bc z489 (bc z496 (bc z497 (bc z503 ball_nil)))))))))))))))))))
abbrev us4031:List Nat:=[63,4032,258048,16515072, qn22, qn20, qn30, qn24, qn31, qn32, qn10]
lemma z504 : V qn42 137439215649 us4031 6 := trC 0x9064840059494c7048a435c1902 z31 (by decide +kernel)
lemma z505 : V 488552529927 210453397509 us4031 6 := trC 0x9069859447898087c7003002 z26 (by decide +kernel)
lemma z506 : V 2582349089088 347892353088 us4031 6 := trC 0x903a419827868c48051892c72c8 z41 (by decide +kernel)
lemma z507 : V 2542630490112 2199024570368 us4031 6 := trC 0x906304485a494475c8983381502 z31 (by decide +kernel)
lemma z508 : V 2542620793152 274877913152 us4031 6 := trC 0x906304185989387988a434412c2 z31 (by decide +kernel)
lemma z509 : V 907315249152 622771568640 us4031 6 := trC 0x9069859c4789808847483502541 z26 (by decide +kernel)
lemma z510 : V 488552558592 416611831808 us4031 6 := trC 0x9069449853093473887837c1802 z31 (by decide +kernel)
lemma z511 : V 1465657675776 347892420608 us4031 6 := trC 0x903a01982786884805309407388 z41 (by decide +kernel)
lemma z512 : V 3642146381120 1383488 us4031 8 := trC 0x90a30c48918ba464485c530798e39050d48fa02404581503 z351 (by decide +kernel)
lemma z513 : V qn45 1103807905792 us4031 6 := trC 0x906985a04789808887483502581 z45 (by decide +kernel)
lemma z514 : V qn45 qn25 us4031 6 := trC 0x906985a04789808887483502581 z26 (by decide +kernel)
lemma z515 : V qn34 2199023587328 us4031 6 := trC 0x906484305a495c7448a03581402 z31 (by decide +kernel)
lemma z516 : V 488552530368 347892351168 us4031 6 := trC 0x9039419827867c48051891c7 z41 (by decide +kernel)
lemma z517 : V 488554393600 485332619264 us4031 7 := trC 0x90878630548794c7ca3494cb984802381503 z104 (by decide +kernel)
lemma z518 : V 2582358786048 qn33 us4031 6 := trC 0x906985a447898088c74835025c1 z26 (by decide +kernel)
lemma z519 : V 219 139 qa22 4 := trC 0x1860c20041c51c11c3 z288 (by decide +kernel)
lemma z520 : V 51 33 [3,12,42] 3 := trC 0x104143002 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z521 : V 63 37 [3,12,42] 4 := prove_submatASV (Q:=37) (M:=63) (A:=[3,12,42]) (K:=4) (target:=37) (ngoal:=26) (m60:=511) (guard:=32) (binit:=32) (lanes:=[(51,4)]) (by decide +kernel) (bc z520 ball_nil) (by decide +kernel)
lemma z522 : V 365 265 qa22 4 := trC 0x1850c32060c2204 z521 (by decide +kernel)
lemma z523 : V 455 387 qa22 4 := trC 0x1862021c4005081203 z288 (by decide +kernel)
lemma z524 : V 504 392 qa22 4 := trC 0x1851c12030c6182 z521 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z525 : V 511 395 qa22 6 := prove_submatASV (Q:=395) (M:=511) (A:=qa22) (K:=6) (target:=395) (ngoal:=116) (m60:=qn0) (guard:=8521760) (binit:=8788065) (lanes:=[(219,5),(365,5),(455,5),(504,5)]) (by decide +kernel) (bc z519 (bc z522 (bc z523 (bc z524 ball_nil)))) (by decide +kernel)
lemma z526 : V qn34 qn35 us4031 6 := trC 0x907a49a084845c6585301443402 z525 (by decide +kernel)
lemma z527 : V 816 528 qa70 3 := trC 0x104143202241 z8 (by decide +kernel)
lemma z528 : V 221 25 qa70 3 := trC 0x1041861c2003005 z281 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z529 : V 4095 539 qa70 7 := prove_submatASV (Q:=539) (M:=4095) (A:=qa70) (K:=7) (target:=539) (ngoal:=3556) (m60:=qn1) (guard:=2080) (binit:=2275) (lanes:=[(816,4),(221,4)]) (by decide +kernel) (bc z527 (bc z528 ball_nil)) (by decide +kernel)
lemma z530 : V 3140694835245 73014444069 us4031 7 := trC 0x9059c7a4898678984b8cc80a0c3984982 z529 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4031 : root 4031 := extension 4031 6 us4031 (fun w:Nat=>if w=qn16 then qn30 else if w=qn9 then qn24 else if w=qn17 then qn31 else if w=qn18 then qn32 else if w=qn6 then qn10 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(qn42,137439215649,6),(488552529927,210453397509,6),(2582349089088,347892353088,6),(2542630490112,2199024570368,6),(2542620793152,274877913152,6),(907315249152,622771568640,6),(488552558592,416611831808,6),(1465657675776,347892420608,6),(3642146381120,1383488,8),(qn45,1103807905792,6),(qn45, qn25,6),(qn34,2199023587328,6),(488552530368,347892351168,6),(488554393600,485332619264,7),(2582358786048, qn33,6),(qn34, qn35,6),(3140694835245,73014444069,7)]) (by decide +kernel) (bc z504 (bc z505 (bc z506 (bc z507 (bc z508 (bc z509 (bc z510 (bc z511 (bc z512 (bc z513 (bc z514 (bc z515 (bc z516 (bc z517 (bc z518 (bc z526 (bc z530 ball_nil))))))))))))))))))
abbrev us4091:List Nat:=[qn11, qn21, qn13, qn22, qn14, qn15, qn16, qn9, qn17, qn18, qn6]
lemma z531 : V 1946699517952 4296347648 us4091 7 := trC 0x984383402301a0c80b88a7899c8507586485 z56 (by decide +kernel)
lemma z532 : V qn23 qn28 us4091 6 := trC 0x9884473899c25c1503905144506 z317 (by decide +kernel)
lemma z533 : V 962085456896 549755882496 us4091 6 := trC 0x9869459c44492c85c7403282581 z45 (by decide +kernel)
lemma z534 : V qn46 828929802240 us4091 6 := trC 0x986385404a098088879c3502581 z26 (by decide +kernel)
lemma z535 : V qn46 1103807709184 us4091 6 := trC 0x9863854049c9508587a03802881 z45 (by decide +kernel)
lemma z536 : V 1517197218112 1378684506176 us4091 6 := trC 0x983381302946204185a09807788 z41 (by decide +kernel)
lemma z537 : V 481036495270 481036339364 us4091 7 := trC 0x98b34538844290a44408714194c386943 z329 (by decide +kernel)
lemma z538 : V qn46 554051895296 us4091 6 := trC 0x986385404a098088879c3502581 z45 (by decide +kernel)
lemma z539 : V qn41 1649267773440 us4091 6 := trC 0x987409308a048867859c1583482 z525 (by decide +kernel)
lemma z540 : V 1929515388928 279174189056 us4091 6 := trC 0x983382301a098087879c6505484 z22 (by decide +kernel)
lemma z541 : V 481036486948 412316862500 us4091 6 := trC 0x9839029413899883874464452c4 z22 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4091 : root 4091 := extension 4091 5 us4091 (fun w:Nat=>if w=63 then qn11 else if w=4032 then qn21 else if w=16515072 then qn13 else if w=qn20 then qn14 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(1946699517952,4296347648,7),(qn23, qn28,6),(962085456896,549755882496,6),(qn46,828929802240,6),(qn46,1103807709184,6),(1517197218112,1378684506176,6),(481036495270,481036339364,7),(qn46,554051895296,6),(qn41,1649267773440,6),(1929515388928,279174189056,6),(481036486948,412316862500,6)]) (by decide +kernel) (bc z531 (bc z532 (bc z533 (bc z534 (bc z535 (bc z536 (bc z537 (bc z538 (bc z539 (bc z540 (bc z541 ball_nil))))))))))))
abbrev us4087:List Nat:=[qn11, qn21, qn12, qn22, qn14, qn15, qn16, qn9, qn17, qn18, qn6]
lemma z542 : V 962078000384 137440068608 us4087 6 := trC 0x9c6585504989408387943282981 z45 (by decide +kernel)
lemma z543 : V qn23 qn28 us4087 6 := trC 0x9c69059845c99c8447503502381 z45 (by decide +kernel)
lemma z544 : V 755923683620 549756864548 us4087 6 := trC 0x9c35c25019492c89479069059c4 z22 (by decide +kernel)
lemma z545 : V qn19 qn26 us4087 6 := trC 0x9c39429014c99475c62c55c4 z22 (by decide +kernel)
lemma z546 : V 1825370540288 691490785280 us4087 6 := trC 0x9c35c1502a068c48059492c7948 z41 (by decide +kernel)
lemma z547 : V 1789928407232 1099511890112 us4087 6 := trC 0x9c6945a044c97c74837c2781 z45 (by decide +kernel)
lemma z548 : V 962074272128 412317909120 us4087 6 := trC 0x9c69849455093875084c3341502 z31 (by decide +kernel)
lemma z549 : V 755915817350 687195816068 us4087 6 := trC 0x9c34c15029065049c59491c7948 z41 (by decide +kernel)
lemma z550 : V 755924208038 755915294884 us4087 7 := trC 0x9c94cc5c650390704a5c450194894b4c59c2 z285 (by decide +kernel)
lemma z551 : V 1030805998900 1117236 us4087 8 := trC 0x9ce5d058f50d98a44c40b589946448407585902944583581 z322 (by decide +kernel)
lemma z552 : V 962074272128 274878955648 us4087 6 := trC 0x9c84c75099823413839459c4506 z464 (by decide +kernel)
lemma z553 : V 56784 17680 qa24 4 := trC 0x2c92832c61c71c11043c8382305 z269 (by decide +kernel)
lemma z554 : V 3822 1068 qa24 5 := trC 0x2c42452861c72882892c1 z490 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z555 : V 65535 17725 qa24 8 := prove_submatASV (Q:=17725) (M:=65535) (A:=qa24) (K:=8) (target:=17725) (ngoal:=47810) (m60:=qn3) (guard:=2080) (binit:=2211) (lanes:=[(56784,5),(3822,6)]) (by decide +kernel) (bc z553 (bc z554 ball_nil)) (by decide +kernel)
lemma z556 : V qn27 73015754949 us4087 8 := trC 0x9cc4ca48950ba107ce78d80f948946185487904 z555 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4087 : root 4087 := extension 4087 5 us4087 (fun w:Nat=>if w=63 then qn11 else if w=4032 then qn21 else if w=258048 then qn12 else if w=qn20 then qn14 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(962078000384,137440068608,6),(qn23, qn28,6),(755923683620,549756864548,6),(qn19, qn26,6),(1825370540288,691490785280,6),(1789928407232,1099511890112,6),(962074272128,412317909120,6),(755915817350,687195816068,6),(755924208038,755915294884,7),(1030805998900,1117236,8),(962074272128,274878955648,6),(qn27,73015754949,8)]) (by decide +kernel) (bc z542 (bc z543 (bc z544 (bc z545 (bc z546 (bc z547 (bc z548 (bc z549 (bc z550 (bc z551 (bc z552 (bc z556 ball_nil)))))))))))))
abbrev us4063:List Nat:=[qn11, qn21, qn12, qn13, qn22, qn15, qn16, qn9, qn17, qn18, qn6]
lemma z557 : V 1517197218112 141733924928 us4063 6 := trC 0xa06785804989308387943382981 z45 (by decide +kernel)
lemma z558 : V 1481763864612 279172874276 us4063 6 := trC 0xa069059848c9a08447803802381 z45 (by decide +kernel)
lemma z559 : V 1448477741061 1103806599173 us4063 6 := trC 0xa03782801989308387906805a04 z22 (by decide +kernel)
lemma z560 : V qn37 qn38 us4063 6 := trC 0xa039429017c99478c62c58c4 z22 (by decide +kernel)
lemma z561 : V 1825370540288 1241246599168 us4063 6 := trC 0xa038c18029c65c45059492c7948 z41 (by decide +kernel)
lemma z562 : V 1826444544320 1791002675264 us4063 7 := trC 0xa098cc7868039c75ca4845019488cb9c5a02 z285 (by decide +kernel)
lemma z563 : V qn39 4295035956 us4063 8 := trC 0xa0e8d088f80d98a44c40b889946448407885902944883881 z322 (by decide +kernel)
lemma z564 : V qn27 73015754949 us4063 8 := trC 0xa097cd7818059cc4d048450894a50e182a0690b18f783787 z495 (by decide +kernel)
lemma z565 : V 1518270964096 416611827840 us4063 6 := trC 0xa069849458093878087c3341802 z31 (by decide +kernel)
lemma z566 : V 1874757944466 618475291792 us4063 7 := trC 0xa049439c29017cc1cb4ca9c9888887586 z56 (by decide +kernel)
lemma z567 : V 1311038767429 1103806595141 us4063 6 := trC 0xa03782801949188947906805a04 z22 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4063 : root 4063 := extension 4063 5 us4063 (fun w:Nat=>if w=63 then qn11 else if w=4032 then qn21 else if w=258048 then qn12 else if w=16515072 then qn13 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(1517197218112,141733924928,6),(1481763864612,279172874276,6),(1448477741061,1103806599173,6),(qn37, qn38,6),(1825370540288,1241246599168,6),(1826444544320,1791002675264,7),(qn39,4295035956,8),(qn27,73015754949,8),(1518270964096,416611827840,6),(1874757944466,618475291792,7),(1311038767429,1103806595141,6)]) (by decide +kernel) (bc z557 (bc z558 (bc z559 (bc z560 (bc z561 (bc z562 (bc z563 (bc z564 (bc z565 (bc z566 (bc z567 ball_nil))))))))))))
abbrev us4094:List Nat:=[qn21, qn12, qn13, qn22, qn14, qn15, qn16, qn9, qn17, qn18, qn6]
lemma z568 : V 1312112509318 210453397636 us4094 6 := trC 0x903041902a067c48059491c7948 z41 (by decide +kernel)
lemma z569 : V qn23 qn28 us4094 6 := trC 0x9069040859894473889c35c1502 z31 (by decide +kernel)
lemma z570 : V 481036478626 343597385888 us4094 6 := trC 0x9069459840493479032c2441 z26 (by decide +kernel)
lemma z571 : V qn19 549755816096 us4094 6 := trC 0x9069459c40494c79032c25c1 z45 (by decide +kernel)
lemma z572 : V 1030805998900 1117236 us4094 8 := trC 0x90a14c08910b9864483854079ce5d050d58f942984081583 z351 (by decide +kernel)
lemma z573 : V 481036362118 412316860548 us4094 6 := trC 0x906984945089387088043341 z31 (by decide +kernel)
lemma z574 : V 755915817350 206159478916 us4094 6 := trC 0x9030419029c64c45059491c7948 z41 (by decide +kernel)
lemma z575 : V qn19 qn26 us4094 6 := trC 0x9069459c40494c79032c25c1 z26 (by decide +kernel)
lemma z576 : V 893365977136 549755879472 us4094 6 := trC 0x9069049c95c7588983441402 z31 (by decide +kernel)
lemma z577 : V 1998234865669 73015758853 us4094 7 := trC 0x90ba059889c200a78430748108c806389503 z329 (by decide +kernel)
lemma z578 : V qn37 qn38 us4094 6 := trC 0x906945a040497c79032c28c1 z26 (by decide +kernel)
lemma z579 : V 1753429049377 1099511889953 us4094 6 := trC 0x906904005a098c77889c35c1482 z31 (by decide +kernel)
lemma z580 : V 2028307091489 1717987184673 us4094 7 := trC 0x908986a059c798c44a8c95cb004302781483 z104 (by decide +kernel)
lemma z581 : V 481036495270 481036339364 us4094 7 := trC 0x90804608504798c34a38944b944902381983 z104 (by decide +kernel)
lemma z582 : V 2457 129 qa10 4 := trC 0x2c61c2003205201 z54 (by decide +kernel)
lemma z583 : V 187 163 qa10 4 := trC 0xc60020041c51c11c3 z288 (by decide +kernel)
lemma z584 : V 65295 4615 qa10 6 := trC 0xc60880050472c22842012433ca38c30934b z349 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z585 : V 65535 4839 qa10 8 := prove_submatASV (Q:=4839) (M:=65535) (A:=qa10) (K:=8) (target:=4839) (ngoal:=60696) (m60:=qn3) (guard:=133152) (binit:=137443) (lanes:=[(2457,5),(187,5),(65295,7)]) (by decide +kernel) (bc z582 (bc z583 (bc z584 ball_nil))) (by decide +kernel)
lemma z586 : V qn39 141733989428 us4094 8 := trC 0x90414314110298c44b38940aa108cf80d88e9489878c5446 z585 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4094 : root 4094 := extension 4094 5 us4094 (fun w:Nat=>if w=4032 then qn21 else if w=258048 then qn12 else if w=16515072 then qn13 else if w=qn20 then qn14 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(1312112509318,210453397636,6),(qn23, qn28,6),(481036478626,343597385888,6),(qn19,549755816096,6),(1030805998900,1117236,8),(481036362118,412316860548,6),(755915817350,206159478916,6),(qn19, qn26,6),(893365977136,549755879472,6),(1998234865669,73015758853,7),(qn37, qn38,6),(1753429049377,1099511889953,6),(2028307091489,1717987184673,7),(481036495270,481036339364,7),(qn39,141733989428,8)]) (by decide +kernel) (bc z568 (bc z569 (bc z570 (bc z571 (bc z572 (bc z573 (bc z574 (bc z575 (bc z576 (bc z577 (bc z578 (bc z579 (bc z580 (bc z581 (bc z586 ball_nil))))))))))))))))
lemma z587 : V 22554169344 4296347648 (inpA 3835) 7 := trC 0x386404305809887788503581482 z4 (by decide +kernel)
lemma sol3835 : root 3835 := killP (Ms:=22554169344) (Ks:=7) (by decide +kernel) z587
lemma z588 : V 195 66 qa22 3 := trC 0x1841c3002 z8 (by decide +kernel)
lemma z589 : V 216 80 qa22 3 := trC 0x1841c3182101 z8 (by decide +kernel)
lemma z590 : V 325 68 qa22 3 := trC 0x184203002201 z8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z591 : V 511 86 qa22 7 := prove_submatASV (Q:=86) (M:=511) (A:=qa22) (K:=7) (target:=86) (ngoal:=425) (m60:=qn0) (guard:=133152) (binit:=145635) (lanes:=[(195,4),(216,4),(325,4)]) (by decide +kernel) (bc z588 (bc z589 (bc z590 ball_nil))) (by decide +kernel)
lemma z592 : V 55834791168 4295035904 (inpA 3807) 7 := trC 0x8078c98883844464058c12c3282 z591 (by decide +kernel)
lemma sol3807 : root 3807 := killP (Ms:=55834791168) (Ks:=7) (by decide +kernel) z592
lemma z593 : V 886259712 806420480 (inpA 3831) 7 := trC 0x5075c9588384446405681743702 z591 (by decide +kernel)
lemma sol3831 : root 3831 := killP (Ms:=886259712) (Ks:=7) (by decide +kernel) z593
lemma z594 : V 30583 17233 qa4 8 := trC 0x24604934c24328424738a38104538830b z95 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z595 : V 65535 19289 qa4 9 := prove_submatASV (Q:=19289) (M:=65535) (A:=qa4) (K:=9) (target:=19289) (ngoal:=46246) (m60:=qn3) (guard:=32) (binit:=32) (lanes:=[(30583,9)]) (by decide +kernel) (bc z594 ball_nil) (by decide +kernel)
lemma z596 : V 1048560 308624 qa19 9 := trC 0x34a38b3cc30944e48f4d040d1421831c41014464874c8405 z595 (by decide +kernel)
lemma z597 : V 1731 193 qa63 3 := trC 0x1c4286183245 z281 (by decide +kernel)
lemma z598 : V 1752 200 qa63 3 := trC 0x1c42861021832451c1 z281 (by decide +kernel)
lemma z599 : V 438 388 qa63 3 := trC 0x1c4106203201 z281 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z600 : V 4095 461 qa63 6 := prove_submatASV (Q:=461) (M:=4095) (A:=qa63) (K:=6) (target:=461) (ngoal:=3634) (m60:=qn7) (guard:=133152) (binit:=141474) (lanes:=[(1731,4),(1752,4),(438,4)]) (by decide +kernel) (bc z597 (bc z598 (bc z599 ball_nil))) (by decide +kernel)
lemma z601 : V 48059 2841 qa4 6 := trC 0x24834b1452c93cc2460c33c730a304 z600 (by decide +kernel)
lemma z602 : V 30471 17157 qa4 6 := trC 0x243282201349388307286245344 z22 (by decide +kernel)
lemma z603 : V 30576 17232 qa4 6 := trC 0x243282201349388307305304 z22 (by decide +kernel)
lemma z604 : V 3822 2636 qa4 6 := trC 0x2432822c1149188286245 z22 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z605 : V 65535 19293 qa4 9 := prove_submatASV (Q:=19293) (M:=65535) (A:=qa4) (K:=9) (target:=19293) (ngoal:=46242) (m60:=qn5) (guard:=8521760) (binit:=9054370) (lanes:=[(48059,7),(30471,7),(30576,7),(3822,7)]) (by decide +kernel) (bc z601 (bc z602 (bc z603 (bc z604 ball_nil)))) (by decide +kernel)
lemma z606 : V 1048335 308493 qa19 9 := trC 0x34a38b3cc30944e48f4d040d4464874c8405 z605 (by decide +kernel)
lemma z607 : V 61166 42124 qa19 8 := trC 0x34634924c04338428a0413c5382 z95 (by decide +kernel)
lemma z608 : V 487543 274453 qa19 8 := trC 0x34634944c04338448a04130530840b z95 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z609 : V qn0 308637 qa19 11 := prove_submatASV (Q:=308637) (M:=qn0) (A:=qa19) (K:=11) (target:=308637) (ngoal:=739938) (m60:=qn8) (guard:=8521760) (binit:=9054305) (lanes:=[(1048560,10),(1048335,10),(61166,9),(487543,9)]) (by decide +kernel) (bc z596 (bc z606 (bc z607 (bc z608 ball_nil)))) (by decide +kernel)
lemma z610 : V 25088061463 4615114773 (inpA 3949) 11 := trC 0x64e7d24ca64671089458c40810468f81350b68760d791809605 z609 (by decide +kernel)
lemma sol3949 : root 3949 := killP (Ms:=25088061463) (Ks:=11) (by decide +kernel) z610
lemma z611 : V 3126 1062 qa37 4 := trC 0x2c62c20842852812c3 z288 (by decide +kernel)
lemma z612 : V 3462 1286 qa37 4 := trC 0x2c62020842851c1203 z288 (by decide +kernel)
lemma z613 : V 4088 1376 qa37 6 := trC 0x2c62c42052892872432c1282 z31 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z614 : V 4095 1382 qa37 8 := prove_submatASV (Q:=1382) (M:=4095) (A:=qa37) (K:=8) (target:=1382) (ngoal:=2713) (m60:=qn7) (guard:=133152) (binit:=137443) (lanes:=[(3126,5),(3462,5),(4088,7)]) (by decide +kernel) (bc z611 (bc z612 (bc z613 ball_nil))) (by decide +kernel)
lemma z615 : V 23991509014 4597022740 (inpA 3039) 8 := trC 0x88c4061037097ca34404164780b385382688 z614 (by decide +kernel)
lemma sol3039 : root 3039 := killP (Ms:=23991509014) (Ks:=8) (by decide +kernel) z615
lemma z616 : V 7635496960 4346613760 (inpA 3999) 8 := trC 0x78c3064836097ca3444c164780b385502688 z614 (by decide +kernel)
lemma sol3999 : root 3999 := killP (Ms:=7635496960) (Ks:=8) (by decide +kernel) z616
lemma z617 : V 374956054 303104020 (inpA 3063) 8 := trC 0x58c4061037094ca34404164750b385382688 z614 (by decide +kernel)
lemma sol3063 : root 3063 := killP (Ms:=374956054) (Ks:=8) (by decide +kernel) z617
lemma z618 : V 365 269 qa3 4 := trC 0x144206082203185 z130 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z619 : V 511 269 qa3 5 := prove_submatASV (Q:=269) (M:=511) (A:=qa3) (K:=5) (target:=269) (ngoal:=242) (m60:=qn0) (guard:=32) (binit:=32) (lanes:=[(365,5)]) (by decide +kernel) (bc z618 ball_nil) (by decide +kernel)
lemma z620 : V 1911 1045 qa72 5 := trC 0x186289185248184287 z619 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z621 : V 4095 1053 qa72 6 := prove_submatASV (Q:=1053) (M:=4095) (A:=qa72) (K:=6) (target:=1053) (ngoal:=3042) (m60:=qn1) (guard:=32) (binit:=32) (lanes:=[(1911,6)]) (by decide +kernel) (bc z620 ball_nil) (by decide +kernel)
lemma z622 : V 65295 16653 qa27 6 := trC 0x38b34a3cc3093873463c8305 z621 (by decide +kernel)
lemma z623 : V 20560 16400 qa27 3 := trC 0x184382103301 z126 (by decide +kernel)
lemma z624 : V 21760 16640 qa27 3 := trC 0x284382203301 z126 (by decide +kernel)
lemma z625 : V 102 36 qa27 3 := trC 0x184082143141 z126 (by decide +kernel)
lemma z626 : V 1731 1091 qa39 4 := trC 0x1c4286183245 z130 (by decide +kernel)
lemma z627 : V 3126 1062 qa39 4 := trC 0x1042862832c5281 z130 (by decide +kernel)
lemma z628 : V 4088 1128 qa39 6 := trC 0x1c61032892851c22c8184181247 z139 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z629 : V 4095 1135 qa39 7 := prove_submatASV (Q:=1135) (M:=4095) (A:=qa39) (K:=7) (target:=1135) (ngoal:=2960) (m60:=qn1) (guard:=133152) (binit:=133282) (lanes:=[(1731,5),(3126,5),(4088,7)]) (by decide +kernel) (bc z626 (bc z627 (bc z628 ball_nil))) (by decide +kernel)
lemma z630 : V 56797 16797 qa27 7 := trC 0x28818538b0822c93863cc0c33c73c430a z629 (by decide +kernel)
lemma z631 : V 28791 16437 qa27 6 := trC 0x186389184347041308 z132 (by decide +kernel)
lemma z632 : V 30576 16688 qa27 6 := trC 0x286183389245282348384241307 z139 (by decide +kernel)
lemma z633 : V 3647 1070 qa39 6 := trC 0x1062890432472c8 z132 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z634 : V 4095 1070 qa39 7 := prove_submatASV (Q:=1070) (M:=4095) (A:=qa39) (K:=7) (target:=1070) (ngoal:=3025) (m60:=qn1) (guard:=32) (binit:=32) (lanes:=[(3647,7)]) (by decide +kernel) (bc z633 ball_nil) (by decide +kernel)
lemma z635 : V 61166 16556 qa27 7 := trC 0x28818538b08224714434a0812c93863cc383 z634 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z636 : V 65535 16829 qa27 9 := prove_submatASV (Q:=16829) (M:=65535) (A:=qa27) (K:=9) (target:=16829) (ngoal:=48706) (m60:=qn3) (guard:=142971416741920) (binit:=147509067798882) (lanes:=[(65295,7),(20560,4),(21760,4),(102,4),(56797,8),(28791,7),(30576,7),(61166,8)]) (by decide +kernel) (bc z622 (bc z623 (bc z624 (bc z625 (bc z630 (bc z631 (bc z632 (bc z635 ball_nil)))))))) (by decide +kernel)
lemma z637 : V 41876093415 4294973669 (inpA 3839) 9 := trC 0x38b20780f34a1c67ce44c4488d044430930578d z636 (by decide +kernel)
lemma sol3839 : root 3839 := killP (Ms:=41876093415) (Ks:=9) (by decide +kernel) z637
lemma z638 : V 1799 773 qa64 4 := trC 0x204282246003285 z10 (by decide +kernel)
lemma z639 : V 1904 848 qa64 4 := trC 0x204282246103181245 z10 (by decide +kernel)
lemma z640 : V 2827 777 qa64 4 := trC 0x2042c22460032012c5 z10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z641 : V 4095 861 qa64 8 := prove_submatASV (Q:=861) (M:=4095) (A:=qa64) (K:=8) (target:=861) (ngoal:=3234) (m60:=qn1) (guard:=133152) (binit:=145635) (lanes:=[(1799,5),(1904,5),(2827,5)]) (by decide +kernel) (bc z638 (bc z639 (bc z640 ball_nil))) (by decide +kernel)
lemma z642 : V 14114112 1383488 (inpA 4023) 8 := trC 0x4895cc58b50a3054484073864015c4583482 z641 (by decide +kernel)
lemma sol4023 : root 4023 := killP (Ms:=14114112) (Ks:=8) (by decide +kernel) z642
lemma z643 : V 56707203124 5100339252 (inpA 3838) 8 := trC 0x8938c68b80a1454487478c68c1404703882 z641 (by decide +kernel)
lemma sol3838 : root 3838 := killP (Ms:=56707203124) (Ks:=8) (by decide +kernel) z643
lemma z644 : V 43520 10240 qa11 3 := trC 0x3c43432c2241 z0 (by decide +kernel)
lemma z645 : V 47883 10497 qa11 6 := trC 0x3c63053443490080472c3342241 z45 (by decide +kernel)
lemma z646 : V 60942 11268 qa11 6 := trC 0x3c63853443490880472c3282241 z45 (by decide +kernel)
lemma z647 : V 61695 8245 qa11 6 := trC 0x3c738a3013441c93cc10334810b302305 z492 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z648 : V 65535 11573 qa11 9 := prove_submatASV (Q:=11573) (M:=65535) (A:=qa11) (K:=9) (target:=11573) (ngoal:=53962) (m60:=qn3) (guard:=8521760) (binit:=9054373) (lanes:=[(43520,4),(47883,7),(60942,7),(61695,7)]) (by decide +kernel) (bc z644 (bc z645 (bc z646 (bc z647 ball_nil)))) (by decide +kernel)
lemma z649 : V 57811619840 5118431232 (inpA 2015) 9 := trC 0x8d088f78d80e5c858748550644440378188274c70b60968a z648 (by decide +kernel)
lemma sol2015 : root 2015 := killP (Ms:=57811619840) (Ks:=9) (by decide +kernel) z649
lemma z650 : V 26118 9222 qa52 4 := trC 0x84382286383341245 z10 (by decide +kernel)
lemma z651 : V 28791 8278 qa52 6 := trC 0x386304345189347388 z41 (by decide +kernel)
lemma z652 : V 61166 9422 qa52 7 := trC 0x843812831822883c52c728634924b z87 (by decide +kernel)
lemma z653 : V 4095 1246 qa52 7 := trC 0x880060450c728c20a z104 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z654 : V 65535 9438 qa52 9 := prove_submatASV (Q:=9438) (M:=65535) (A:=qa52) (K:=9) (target:=9438) (ngoal:=56097) (m60:=qn3) (guard:=8521760) (binit:=8788132) (lanes:=[(26118,5),(28791,7),(61166,8),(4095,8)]) (by decide +kernel) (bc z650 (bc z651 (bc z652 (bc z653 ball_nil)))) (by decide +kernel)
lemma z655 : V 14380470 1117364 (inpA 3070) 9 := trC 0x10358f40b4070414cd3491c51445d044c44844250e58a506 z654 (by decide +kernel)
lemma sol3070 : root 3070 := killP (Ms:=14380470) (Ks:=9) (by decide +kernel) z655
lemma z656 : V 41876093415 4294973669 (inpA 4030) 9 := trC 0x378f30b0417cd3491c51448d044c44880e78a806 z654 (by decide +kernel)
lemma sol4030 : root 4030 := killP (Ms:=41876093415) (Ks:=9) (by decide +kernel) z656
lemma z657 : V 24702186944 4296348864 (inpA 3935) 9 := trC 0x7d088f78d80e4c85874855068044037818824cc58958a z648 (by decide +kernel)
lemma sol3935 : root 3935 := killP (Ms:=24702186944) (Ks:=9) (by decide +kernel) z657
lemma z658 : V 12336 8208 qa65 3 := trC 0x304343102141 z0 (by decide +kernel)
lemma z659 : V 30576 9296 qa65 6 := trC 0x306385344288247383242301 z45 (by decide +kernel)
lemma z660 : V 65295 9230 qa65 6 := trC 0x30a3cc38b3493463c8387305002 z320 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z661 : V 65535 9438 qa65 9 := prove_submatASV (Q:=9438) (M:=65535) (A:=qa65) (K:=9) (target:=9438) (ngoal:=56097) (m60:=qn3) (guard:=133152) (binit:=141477) (lanes:=[(12336,4),(30576,7),(65295,7)]) (by decide +kernel) (bc z658 (bc z659 (bc z660 ball_nil))) (by decide +kernel)
lemma z662 : V 14380470 1117364 (inpA 3959) 9 := trC 0x4cd5d058f50e50944c40b58a1c5448407506041504443442 z661 (by decide +kernel)
lemma sol3959 : root 3959 := killP (Ms:=14380470) (Ks:=9) (by decide +kernel) z662
lemma z663 : V 26112 9216 qa26 3 := trC 0x284243382341 z8 (by decide +kernel)
lemma z664 : V 65295 9230 qa26 7 := trC 0x2852072c824638930b3cc34a081 z529 (by decide +kernel)
lemma z665 : V 4095 1246 qa26 7 := trC 0x2052482c208a0042c7206 z329 (by decide +kernel)
def tc666:TreeB:=(.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (26112,3,[17408,24576])) (.leaf (3232,3,[32,160,2176]))) (.branch 120 (.leaf (26112,3,[1536,8704])) (.leaf (1328,3,[32,48,272])))) (.branch 240 (.branch 200 (.leaf (61152,5,[224,8736,43680,57344])) (.leaf (119,4,[7,17,34]))) (.branch 280 (.leaf (30576,5,[112,8736,13104,28672])) (.branch 320 (.leaf (30576,5,[112,4368,8736,28672,29216])) (.leaf (35848,3,[32768,32776,34824])))))) (.branch 560 (.branch 440 (.branch 400 (.leaf (65295,5,[15,1542,8706,63496])) (.leaf (65295,6,[15,8706,34824,63753]))) (.branch 480 (.leaf (3081,3,[1,9,2057])) (.branch 520 (.leaf (65295,5,[15,8706,34824,61697,64267])) (.leaf (30471,5,[4353,8706,8711,28679]))))) (.branch 640 (.branch 600 (.leaf (61088,6,[160,8736,43680,57344])) (.leaf (26384,5,[8704,8720,8976,24576]))) (.branch 680 (.leaf (11787,4,[11,3080,8193,8706,9731])) (.branch 720 (.leaf (65295,5,[15,8706,56589,63496,63753])) (.leaf (4095,6,qa50)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc666:treeOK 65535 9438 tc666=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z666 : V 65535 9438 qa26 9 := prove_submatASVX (Q:=9438) (M:=65535) (A:=qa26) (K:=9) (target:=9438) (ngoal:=56097) (m60:=qn3) (guard:=133152) (binit:=137317) (lanes:=[(26112,4),(65295,8),(4095,8)]) (speedPick (marker5 tc666) oc666) (by decide +kernel) (bc z663 (bc z664 (bc z665 ball_nil))) (by decide +kernel)
lemma z667 : V 14380470 1117364 (inpA 3067) 9 := trC 0x40b58f1034073494cd0411c544c5d014444858a50e442506 z666 (by decide +kernel)
lemma sol3067 : root 3067 := killP (Ms:=14380470) (Ks:=9) (by decide +kernel) z667
lemma z668 : V 41876093415 4294973669 (inpA 4027) 9 := trC 0x30b78f0033497cd0411c544c8d014444878a80e806 z666 (by decide +kernel)
lemma sol4027 : root 4027 := killP (Ms:=41876093415) (Ks:=9) (by decide +kernel) z668
lemma z669 : V 16220655 33129 qa46 7 := trC 0x18620720559054e5cf50d44c40a48b589084 z116 (by decide +kernel)
lemma z670 : V 24871671 33393 qa46 7 := trC 0x18624724559054e60f50d44c40a4cb589084403 z116 (by decide +kernel)
lemma z671 : V 31389600 42784 qa46 7 := trC 0x24620724559060e5cf50d44c4ca48b5895045c2603481 z116 (by decide +kernel)
lemma z672 : V 1014750 9048 qa46 7 := trC 0x18624720545040e4cf48d48c48a4cb409084403401 z116 (by decide +kernel)
lemma z673 : V 31488990 9048 qa46 7 := trC 0x18624720559054e60f5cd5cc5ca60b549084543541 z116 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z674 : V qn2 42873 qa46 10 := prove_submatASV (Q:=42873) (M:=qn2) (A:=qa46) (K:=10) (target:=42873) (ngoal:=33511558) (m60:=qn48) (guard:=qn4) (binit:=579479714) (lanes:=[(16220655,8),(24871671,8),(31389600,8),(1014750,8),(31488990,8)]) (by decide +kernel) (bc z669 (bc z670 (bc z671 (bc z672 (bc z673 ball_nil))))) (by decide +kernel)
lemma z675 : V 1005567739 335089 qa40 10 := trC 0x2482472ca2892c66d76567597187556524d17146d36d06cd34c64f70e6cb0c3705704 z674 (by decide +kernel)
lemma z676 : V 61695 16437 qa0 7 := trC 0x1c41831421013cc38b34a309 z56 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z677 : V 65535 17717 qa0 8 := prove_submatASV (Q:=17717) (M:=65535) (A:=qa0) (K:=8) (target:=17717) (ngoal:=47818) (m60:=qn5) (guard:=32) (binit:=32) (lanes:=[(61695,8)]) (by decide +kernel) (bc z676 ball_nil) (by decide +kernel)
lemma z678 : V 507375 136293 qa31 8 := trC 0x20820720620549044f40e48d40c48b40a489 z677 (by decide +kernel)
lemma z679 : V 65520 9104 qa17 7 := trC 0x1841431c210138c34b3ca3093483c7386305 z56 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z680 : V 65535 9115 qa17 8 := prove_submatASV (Q:=9115) (M:=65535) (A:=qa17) (K:=8) (target:=9115) (ngoal:=56420) (m60:=qn3) (guard:=32) (binit:=32) (lanes:=[(65520,8)]) (by decide +kernel) (bc z679 ball_nil) (by decide +kernel)
lemma z681 : V 980925 136757 qa31 8 := trC 0x2071c624824548f44e4d04cd44b4ca48c4490c30c24c4 z680 (by decide +kernel)
lemma z682 : V 4095 666 qa17 7 := trC 0x1841431021c128c24b20a148107 z56 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z683 : V 65535 8858 qa17 8 := prove_submatASV (Q:=8858) (M:=65535) (A:=qa17) (K:=8) (target:=8858) (ngoal:=56677) (m60:=qn40) (guard:=32) (binit:=32) (lanes:=[(4095,8)]) (by decide +kernel) (bc z682 ball_nil) (by decide +kernel)
lemma z684 : V 1014750 135764 qa31 8 := trC 0x2071c620524834b30a2c938c48f44e40d4d00c30c20c1484 z683 (by decide +kernel)
lemma z685 : V 31710 4692 qa53 7 := trC 0x2041c318224134c30b34a389388387386 z56 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z686 : V 32767 5749 qa53 8 := prove_submatASV (Q:=5749) (M:=32767) (A:=qa53) (K:=8) (target:=5749) (ngoal:=27018) (m60:=72057594037927935) (guard:=32) (binit:=32) (lanes:=[(31710,8)]) (by decide +kernel) (bc z685 ball_nil) (by decide +kernel)
lemma z687 : V 32767 5749 qa31 8 := trC 0x0 z686 (by decide +kernel)
lemma z688 : V 15855 4197 qa53 7 := trC 0x2041c318214134c30b34a309308307306305 z56 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z689 : V 32767 4725 qa53 8 := prove_submatASV (Q:=4725) (M:=32767) (A:=qa53) (K:=8) (target:=4725) (ngoal:=28042) (m60:=72057594037927935) (guard:=32) (binit:=32) (lanes:=[(15855,8)]) (by decide +kernel) (bc z688 ball_nil) (by decide +kernel)
lemma z690 : V 1016831 131701 qa31 8 := trC 0x48e44d40c3cb4cf z689 (by decide +kernel)
lemma z691 : V 15855 4259 qa73 7 := trC 0x34c30b34a309308307306305 z56 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z692 : V 32767 4275 qa73 8 := prove_submatASV (Q:=4275) (M:=32767) (A:=qa73) (K:=8) (target:=4275) (ngoal:=28492) (m60:=18014398509481983) (guard:=32) (binit:=32) (lanes:=[(15855,8)]) (by decide +kernel) (bc z691 ball_nil) (by decide +kernel)
lemma z693 : V 1048544 136800 qa31 8 := trC 0x2041c318224514148e44d40c4cf3cb4894484074ca3c6 z692 (by decide +kernel)
lemma z694 : V 913275 1649 qa31 7 := trC 0x20818624724549040e4cf48d40c40a4cb4c9403 z116 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z695 : V qn0 136821 qa31 10 := prove_submatASV (Q:=136821) (M:=qn0) (A:=qa31) (K:=10) (target:=136821) (ngoal:=911754) (m60:=qn8) (guard:=qn10) (binit:=2372458125409) (lanes:=[(507375,9),(980925,9),(1014750,9),(32767,9),(1016831,9),(1048544,9),(913275,8)]) (by decide +kernel) (bc z678 (bc z681 (bc z684 (bc z687 (bc z690 (bc z693 (bc z694 ball_nil))))))) (by decide +kernel)
lemma z696 : V 528222175 68420821 qa40 10 := trC 0x24924824728a2866d369265171461054e50d70c58f6cb z695 (by decide +kernel)
lemma z697 : V 800852975 68421861 qa40 10 := trC 0x2492482472ca2c66d369265175461054e50d74c5cf6cb745 z695 (by decide +kernel)
lemma z698 : V 16510910 1117364 qa40 10 := trC 0x2082072c92863cf3cd34c44e40b5545125515d35900c5544541 z124 (by decide +kernel)
lemma z699 : V 1040445374 67177652 qa40 10 := trC 0x2082072c92863cf3cd34c44e40b6d46926517537100c5644641 z124 (by decide +kernel)
lemma z700 : V 980925 1337 qa47 7 := trC 0x881060c70054504ce48f44d44c48a4cb4c90844824c3 z116 (by decide +kernel)
lemma z701 : V 31710 2328 qa47 6 := trC 0x8410310118624720530c30a38b349 z118 (by decide +kernel)
lemma z702 : V 984030 65816 qa47 6 := trC 0x8410310118624720544c40a4cb489 z118 (by decide +kernel)
lemma z703 : V 506895 68617 qa47 7 := trC 0x8404344c40b48a3c9308447346405 z56 (by decide +kernel)
lemma z704 : V 777239 68625 qa47 7 := trC 0x8404310244c40b4ca3c9308447386405 z56 (by decide +kernel)
def tc705:TreeB:=(.branch 680 (.branch 320 (.branch 160 (.branch 80 (.branch 40 (.leaf (18450,3,[2050,18432])) (.leaf (327690,3,[65538,327680]))) (.branch 120 (.leaf (984030,6,[65602,66498,262408,524816,983040])) (.leaf (17172,4,[768,16384,16640,16912])))) (.branch 240 (.branch 200 (.leaf (29596,4,[896,8456,28672,29200])) (.leaf (98307,3,[65538,98304]))) (.branch 280 (.leaf (31710,6,[2114,3010,8456,16912,30720])) (.leaf (50192,3,[17408,32768,33792]))))) (.branch 480 (.branch 400 (.branch 360 (.leaf (31710,6,[960,8456,16912,29596,30720])) (.leaf (50197,4,[17424,32768,33793,50176]))) (.branch 440 (.leaf (30750,5,[2050,8200,14350,30720])) (.leaf (262932,4,[528,262144,262400,262912])))) (.branch 560 (.branch 520 (.leaf (10250,3,[2,2050,10240])) (.leaf (263092,5,[32,928,262144,262400,262672]))) (.branch 600 (.leaf (589842,3,[2,65538,589824])) (.branch 640 (.leaf (31710,6,[960,990,2114,8456,16912])) (.leaf (983070,5,[65538,262152,458766,983040]))))))) (.branch 1000 (.branch 840 (.branch 760 (.branch 720 (.leaf (984030,6,[960,990,65602,262408,524816])) (.leaf (918428,4,[896,524816,917504,917768]))) (.branch 800 (.leaf (30750,5,[2050,16400,22550,30720])) (.leaf (50192,3,[32768,33792,50176])))) (.branch 920 (.branch 880 (.leaf (710325,5,[21504,33825,710160,710304])) (.leaf (646352,6,[23552,33792,67648,622592,638992]))) (.branch 960 (.leaf (710325,4,[693,21525,33825,541200,709632])) (.leaf (754423,6,[736,32801,524816,688821,753664]))))) (.branch 1160 (.branch 1080 (.branch 1040 (.leaf (31710,6,[2114,8456,9160,16912,30720])) (.leaf (105477,4,[7168,33793,67589,98304]))) (.branch 1120 (.leaf (23254,4,[16912,20500,22528])) (.leaf (525072,3,[768,524288,524544])))) (.branch 1240 (.branch 1200 (.leaf (10250,3,[8200,10240])) (.leaf (19190,6,[736,2114,2146,16912,18432]))) (.branch 1280 (.leaf (41992,3,[32768,33792,41984])) (.branch 1320 (.leaf (371727,6,[11264,33793,67586,360448,371720])) (.leaf (525236,5,[256,928,524288,524320,524816]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc705:treeOK qn0 68921 tc705=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z705 : V qn0 68921 qa47 10 := prove_submatASVX (Q:=68921) (M:=qn0) (A:=qa47) (K:=10) (target:=68921) (ngoal:=979654) (m60:=qn36) (guard:=qn4) (binit:=579483874) (lanes:=[(980925,8),(31710,7),(984030,7),(506895,8),(777239,8)]) (speedPick (marker5 tc705) oc705) (by decide +kernel) (bc z700 (bc z701 (bc z702 (bc z703 (bc z704 ball_nil))))) (by decide +kernel)
lemma z706 : V 1039654720 68492352 qa40 10 := trC 0x2432022c52841816d26917547136106083876ca68930654d50c5cf58e70b z705 (by decide +kernel)
def tc707:TreeB:=(.branch 320 (.branch 160 (.branch 80 (.branch 40 (.leaf (100663680,3,[67109120,100663296])) (.leaf (603982080,3,[67109120,603979776]))) (.branch 120 (.leaf (335545600,3,[67109120,335544320])) (.leaf (83886400,3,[67109120,83886080])))) (.branch 240 (.branch 200 (.leaf (390,3,[6,130])) (.leaf (603982080,3,[536872960,603979776]))) (.branch 280 (.leaf (83886400,3,[16777280,83886080])) (.leaf (335545600,3,[268436480,335544320]))))) (.branch 480 (.branch 400 (.branch 360 (.leaf (251659200,6,[83886400,100663680,251658240])) (.leaf (503318400,6,[100663680,335545600,503316480]))) (.branch 440 (.leaf (486541120,6,[83886400,335545600,486539264])) (.leaf (771754880,6,[100663680,603982080,771751936])))) (.branch 560 (.branch 520 (.leaf (1006636800,6,[335545600,603982080,1006632960])) (.leaf (754977600,6,[83886400,603982080,754974720]))) (.branch 600 (.leaf (494159680,6,[7602176,17039424,68174080,272630784,486539264])) (.leaf (7882654,6,[30,524418,4195344,6817434,7864320]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc707:treeOK 1073741823 68492533 tc707=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z707 : V 1073741823 68492533 qa40 13 := prove_submatASVX (Q:=68492533) (M:=1073741823) (A:=qa40) (K:=13) (target:=68492533) (ngoal:=1005249290) (m60:=3369993333393829974333376885877453834204643052817571560137951281151) (guard:=qn6) (binit:=37086701730) (lanes:=[(1005567739,11),(528222175,11),(800852975,11),(16510910,11),(1040445374,11),(1039654720,11)]) (speedPick (marker5 tc707) oc707) (by decide +kernel) (bc z675 (bc z696 (bc z697 (bc z698 (bc z699 (bc z706 ball_nil)))))) (by decide +kernel)
lemma z708 : V 67662512127 4296350965 (inpA 3565) 13 := trC 0x85c81b7da8de89d799 z707 (by decide +kernel)
lemma sol3565 : root 3565 := killP (Ms:=67662512127) (Ks:=13) (by decide +kernel) z708
lemma z709 : V 3510 1062 qa66 5 := trC 0x842082c22c3207281 z64 (by decide +kernel)
lemma z710 : V 32319 9775 qa66 7 := trC 0x8938c38638300730a30430104834b345342 z285 (by decide +kernel)
lemma z711 : V 32711 9799 qa66 7 := trC 0x8b3852082c200a304346 z329 (by decide +kernel)
def tc712:TreeB:=(.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (4420,3,[320,4096,4160])) (.leaf (6660,3,[4096,4608,6656]))) (.branch 120 (.leaf (24624,3,[8208,24576])) (.leaf (4420,3,[4096,4160,4416])))) (.branch 240 (.branch 200 (.leaf (3638,5,[560,1042,3584])) (.leaf (3604,5,[528,1040,3600]))) (.branch 280 (.leaf (24708,3,[128,8320,24704])) (.branch 320 (.leaf (25014,4,[48,292,384,8338])) (.leaf (3120,3,[1040,3072])))))) (.branch 560 (.branch 440 (.branch 400 (.leaf (12483,4,[192,8322,12288])) (.leaf (3126,4,[48,1074,2084,3072]))) (.branch 480 (.leaf (24630,4,[48,8210,8242,24576])) (.branch 520 (.leaf (24630,4,[48,16420,24576])) (.leaf (32711,6,[448,3584,4673,9346,28672]))))) (.branch 640 (.branch 600 (.leaf (3524,5,[448,1152,1216,3072])) (.leaf (25014,5,[48,432,8338,24576]))) (.branch 680 (.leaf (29150,6,[448,4184,8338,12506,28672])) (.branch 720 (.leaf (3510,4,[48,292,384,1170])) (.leaf (28038,5,[384,11394,24576,25730])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc712:treeOK 32767 9839 tc712=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z712 : V 32767 9839 qa66 9 := prove_submatASVX (Q:=9839) (M:=32767) (A:=qa66) (K:=9) (target:=9839) (ngoal:=22928) (m60:=18014398509481983) (guard:=133152) (binit:=137315) (lanes:=[(3510,6),(32319,8),(32711,8)]) (speedPick (marker5 tc712) oc712) (by decide +kernel) (bc z709 (bc z710 (bc z711 ball_nil))) (by decide +kernel)
lemma z713 : V 39738300773 4296284261 (inpA 2046) 9 := trC 0x1434498cf5cc5c65c28c880e50b44530778d48a784 z712 (by decide +kernel)
lemma sol2046 : root 2046 := killP (Ms:=39738300773) (Ks:=9) (by decide +kernel) z713
lemma z714 : V 31359933 4358709 qa32 7 := trC 0xcb10c00908a5cf61050d58e4874c86054460030044414c2 z334 (by decide +kernel)
lemma z715 : V 15729135 4194405 qa32 6 := trC 0xc904c0030065c754a5015845885cb502585 z271 (by decide +kernel)
lemma z716 : V 947100 131604 qa32 6 := trC 0xcc34b48a0843031c14421083874854c6 z276 (by decide +kernel)
lemma z717 : V 33522687 4358773 qa32 9 := trC 0xcd04f10e00b08c5d255461351059160858a5495065c75435c5584501602 z339 (by decide +kernel)
lemma z718 : V 30439357 4195893 qa32 8 := trC 0xca10c08900b3463883050075ce61058d50f0825015c3 z351 (by decide +kernel)
lemma z719 : V 1014750 131668 qa32 8 := trC 0xcc05010408834b10f10330748940d4c144548a40e482446 z279 (by decide +kernel)
lemma z720 : V 31388701 4359189 qa32 8 := trC 0xcf10b00734d0c93415ce60a5825064904cc444488 z470 (by decide +kernel)
def tc721:TreeB:=(.branch 440 (.branch 200 (.branch 80 (.branch 40 (.leaf (198,3,[132,192])) (.leaf (5243045,4,[160,4194436,5242880]))) (.branch 120 (.leaf (13644813,4,[13312,1049601,4198404,13631488])) (.branch 160 (.leaf (656020,4,[640,131204,655360])) (.leaf (656020,4,[640,524816,655360]))))) (.branch 320 (.branch 240 (.leaf (5248005,4,[5120,1049601,5242880])) (.branch 280 (.leaf (198,3,[66,192])) (.leaf (15744495,7,[480,1049633,2112578,4198532,15728640])))) (.branch 360 (.leaf (28340091,6,[864,27648,1049633,16794128,28313666])) (.branch 400 (.leaf (984030,6,[960,131204,524816,983238])) (.leaf (495,5,[66,132,462,480])))))) (.branch 640 (.branch 520 (.branch 480 (.leaf (15729135,6,[480,1048609,4194436,15728706])) (.leaf (15729135,6,[480,1048609,2097218,4194436,15728772]))) (.branch 560 (.leaf (20972498,6,[66,960,4194432,20971648,20972176])) (.branch 600 (.leaf (15729135,7,[480,2097218,4194436,5243045,15728640])) (.leaf (473286,4,[192,79938,135300]))))) (.branch 760 (.branch 680 (.leaf (14798,5,[2114,4228,14336,14350])) (.branch 720 (.leaf (15729135,6,[480,1048609,2097218,11534699,15728640])) (.leaf (15729135,6,[480,1048609,4194436,13631917,15728640])))) (.branch 800 (.leaf (1014750,7,[960,96322,135300,541200,987268])) (.branch 840 (.leaf (13631974,6,[66,1048608,1049056,4194436,13631488])) (.leaf (15744495,7,[480,1049633,2112578,4198532,15744066])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc721:treeOK qn2 4359797 tc721=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z721 : V qn2 4359797 qa32 11 := prove_submatASVX (Q:=4359797) (M:=qn2) (A:=qa32) (K:=11) (target:=4359797) (ngoal:=29194634) (m60:=qn48) (guard:=qn10) (binit:=2373548656931) (lanes:=[(31359933,8),(15729135,7),(947100,7),(33522687,10),(30439357,9),(1014750,9),(31388701,9)]) (speedPick (marker5 tc721) oc721) (by decide +kernel) (bc z714 (bc z715 (bc z716 (bc z717 (bc z718 (bc z719 (bc z720 ball_nil))))))) (by decide +kernel)
lemma z722 : V 50478382063 4296284389 (inpA 3582) 11 := trC 0x1453ce3cc44f44d44b8587d68d98177957d34d18547927d02491c77ca7c87c6 z721 (by decide +kernel)
lemma sol3582 : root 3582 := killP (Ms:=50478382063) (Ks:=11) (by decide +kernel) z722
lemma z723 : V 47883 10497 qa10 5 := trC 0x450063c73483092c1242303 z490 (by decide +kernel)
lemma z724 : V 3822 3108 qa10 5 := trC 0x450861c70880892c1242283 z490 (by decide +kernel)
lemma z725 : V 61695 8245 qa10 7 := trC 0x433cc34b38a309147 z56 (by decide +kernel)
def tc726:TreeB:=(.branch 600 (.branch 280 (.branch 120 (.branch 40 (.leaf (24582,3,[8194,24576])) (.branch 80 (.leaf (43520,3,[8704,40960])) (.leaf (12291,3,[8194,12288])))) (.branch 200 (.branch 160 (.leaf (12466,3,[176,4112,8226,12288])) (.leaf (4189,4,[68,80,4113,4176]))) (.branch 240 (.leaf (60942,5,[8706,11778,17412,57344])) (.leaf (20509,3,[13,4113,16404,20496]))))) (.branch 440 (.branch 360 (.branch 320 (.leaf (2720,3,[160,544])) (.leaf (102,3,[68,96]))) (.branch 400 (.leaf (102,3,[34,96])) (.leaf (4095,6,[240,546,1092,3857])))) (.branch 520 (.branch 480 (.leaf (47883,5,[2816,2827,4353,8706])) (.leaf (3822,5,[224,1092,3276,3584]))) (.branch 560 (.leaf (3822,5,[224,546,1092,3618])) (.leaf (3822,5,[224,546,1252,3584])))))) (.branch 920 (.branch 760 (.branch 680 (.branch 640 (.leaf (61695,7,[240,8226,12339,16452,61440])) (.leaf (3822,5,[224,546,2730,3584]))) (.branch 720 (.leaf (53469,4,[208,4113,16452,53248])) (.leaf (47883,5,[2816,4353,39177,45056])))) (.branch 840 (.branch 800 (.leaf (47883,6,[2816,4353,13059,45056])) (.leaf (61695,6,[240,4113,8226,16452,61440]))) (.branch 880 (.leaf (47883,5,[2816,8706,45056,45313])) (.leaf (48059,7,[176,2992,4369,8738,45056]))))) (.branch 1080 (.branch 1000 (.branch 960 (.leaf (53469,4,[4113,16452,53248,53456])) (.leaf (3822,5,[546,1092,3584,3598]))) (.branch 1040 (.leaf (61695,7,[240,4113,8226,24678,61440])) (.leaf (4095,5,[240,546,1092,3925])))) (.branch 1160 (.branch 1120 (.leaf (47883,4,[8706,40970,45056])) (.leaf (61695,7,[4113,4337,8226,16452,61440]))) (.branch 1200 (.leaf (60942,4,[8706,19972,57344])) (.leaf (4189,3,[13,68,80,4113])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc726:treeOK 65535 11573 tc726=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z726 : V 65535 11573 qa10 9 := prove_submatASVX (Q:=11573) (M:=65535) (A:=qa10) (K:=9) (target:=11573) (ngoal:=53962) (m60:=qn3) (guard:=133152) (binit:=137443) (lanes:=[(47883,6),(3822,6),(61695,8)]) (speedPick (marker5 tc726) oc726) (by decide +kernel) (bc z723 (bc z724 (bc z725 ball_nil))) (by decide +kernel)
lemma z727 : V 57811619840 5118431232 (inpA 2043) 9 := trC 0x4443824033018d080e88f78d5c850658748574c68a70b609 z726 (by decide +kernel)
lemma sol2043 : root 2043 := killP (Ms:=57811619840) (Ks:=9) (by decide +kernel) z727
lemma z728 : V 16235520 2395136 qa9 6 := trC 0x5875ca50154430934c28334644848b3c2405 z492 (by decide +kernel)
lemma z729 : V 24871671 2654259 qa9 8 := trC 0x58e61050f54d1ca1cc14b1894464c8607405082404003 z322 (by decide +kernel)
lemma z730 : V 32441310 2883866 qa9 8 := trC 0x58e6105cf54d1ca1cc20b1894464c8487405082404403401 z322 (by decide +kernel)
lemma z731 : V 492015 65641 qa1 6 := trC 0x44748a3c14041c91cc14344644840b3c23c5 z492 (by decide +kernel)
lemma z732 : V 507360 74848 qa1 6 := trC 0x44748a3c14041c91cc14344630834b342305 z492 (by decide +kernel)
lemma z733 : V 777952 83040 qa1 6 := trC 0x4474ca3c14041c94cc14344630838b3824c5 z492 (by decide +kernel)
lemma z734 : V 878618 90120 qa1 6 := trC 0x4c64834090c20c83843412c7 z139 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z735 : V qn0 91241 qa1 9 := prove_submatASV (Q:=91241) (M:=qn0) (A:=qa1) (K:=9) (target:=91241) (ngoal:=957334) (m60:=qn36) (guard:=8521760) (binit:=9054370) (lanes:=[(492015,7),(507360,7),(777952,7),(878618,7)]) (by decide +kernel) (bc z731 (bc z732 (bc z733 (bc z734 ball_nil)))) (by decide +kernel)
lemma z736 : V 33554400 2919712 qa9 9 := trC 0x5926145d351055130838a3492862c73033853442812c258d60f5ce50b54c z735 (by decide +kernel)
lemma z737 : V 507360 68896 qa1 6 := trC 0x44748a3c140430934c28334630b342445 z492 (by decide +kernel)
lemma z738 : V 754423 65587 qa1 6 := trC 0x44a4cc3cb4091c6448447445082444003 z320 (by decide +kernel)
lemma z739 : V 984030 65818 qa1 6 := trC 0x44a4cc48b4091c6448407405082404403401 z320 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z740 : V qn0 68923 qa1 9 := prove_submatASV (Q:=68923) (M:=qn0) (A:=qa1) (K:=9) (target:=68923) (ngoal:=979652) (m60:=qn8) (guard:=8521760) (binit:=9054370) (lanes:=[(980925,7),(507360,7),(754423,7),(984030,7)]) (by decide +kernel) (bc z425 (bc z737 (bc z738 (bc z739 ball_nil)))) (by decide +kernel)
lemma z741 : V 32538623 2100539 qa9 9 := trC 0x5926145d3510551 z740 (by decide +kernel)
def tc742:TreeB:=(.branch 360 (.branch 160 (.branch 80 (.branch 40 (.leaf (10813440,3,[327680,2162688])) (.leaf (3244032,3,[98304,2162688]))) (.branch 120 (.leaf (19464192,3,[589824,2162688])) (.leaf (17826837,3,[21,1049601,16778256])))) (.branch 240 (.branch 200 (.leaf (3650560,6,[270336,491520,1082368,2162688,2176000])) (.leaf (9438221,3,[13,1049601,8389640]))) (.branch 280 (.leaf (11534816,5,[480,2097216,3145824,10486080])) (.branch 320 (.leaf (7840768,6,[9216,270336,491520,1082368,5678080])) (.leaf (32441280,6,[984000,2162752,2163648,8651008,17302016])))))) (.branch 560 (.branch 440 (.branch 400 (.leaf (7576576,5,[229376,1082368,2164736,7569408])) (.leaf (32441280,7,[960,983040,2162752,8651008,19464768]))) (.branch 480 (.leaf (32441280,7,[960,983040,2162752,10813760,17302016])) (.branch 520 (.leaf (3145824,3,[96,1048608])) (.leaf (32441280,6,[960,983040,2162752,8651008,17302016]))))) (.branch 640 (.branch 600 (.leaf (16235520,5,[491520,1082368,8666112,14070784])) (.leaf (24871648,7,[736,753664,2162752,3244128,17302016]))) (.branch 680 (.leaf (16235520,6,[491520,1082368,2164736,8666112])) (.branch 720 (.leaf (22730400,5,[672,21504,688800,1082400,17318400])) (.leaf (983558,5,[512,65538,262144,524800,983552])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc742:treeOK qn2 2919739 tc742=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z742 : V qn2 2919739 qa9 11 := prove_submatASVX (Q:=2919739) (M:=qn2) (A:=qa9) (K:=11) (target:=2919739) (ngoal:=30634692) (m60:=qn47) (guard:=qn4) (binit:=562440356) (lanes:=[(16235520,7),(24871671,9),(32441310,9),(33554400,10),(32538623,10)]) (speedPick (marker5 tc742) oc742) (by decide +kernel) (bc z728 (bc z729 (bc z730 (bc z736 (bc z741 ball_nil))))) (by decide +kernel)
lemma z743 : V 66537902141 5118431285 (inpA 3551) 11 := trC 0x8578d989879581680d88f84e48b78c3c844a4098068876d27547138d06910c3805804802 z742 (by decide +kernel)
lemma sol3551 : root 3551 := killP (Ms:=66537902141) (Ks:=11) (by decide +kernel) z743
lemma z744 : V 24702186944 4296348864 (inpA 3963) 9 := trC 0x3443824033017d080e88f78d4c85065874854cc20a589 z726 (by decide +kernel)
lemma sol3963 : root 3963 := killP (Ms:=24702186944) (Ks:=9) (by decide +kernel) z744
lemma z745 : V 24672 16416 qa17 3 := trC 0x184143382341 z0 (by decide +kernel)
lemma z746 : V 57582 16556 qa17 7 := trC 0x1861841c53893473c8041342 z4 (by decide +kernel)
lemma z747 : V 3822 1196 qa17 7 := trC 0x1861841c52892472c8041242 z4 (by decide +kernel)
lemma z748 : V 56784 17808 qa17 7 := trC 0x1861c43893c73082832c1382 z4 (by decide +kernel)
lemma z749 : V 30576 17712 qa17 7 := trC 0x186184389347308283241382 z4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z750 : V 65535 17853 qa17 10 := prove_submatASV (Q:=17853) (M:=65535) (A:=qa17) (K:=10) (target:=17853) (ngoal:=47682) (m60:=qn5) (guard:=qn4) (binit:=579479718) (lanes:=[(24672,4),(57582,8),(3822,8),(56784,8),(30576,8)]) (by decide +kernel) (bc z745 (bc z746 (bc z747 (bc z748 (bc z749 ball_nil))))) (by decide +kernel)
lemma z751 : V 24702092759 4296279253 (inpA 3821) 10 := trC 0x2071c628820580f7ce89078d50b4ca58c489484 z750 (by decide +kernel)
lemma sol3821 : root 3821 := killP (Ms:=24702092759) (Ks:=10) (by decide +kernel) z751
lemma z752 : V 4039 134 qa74 4 := trC 0x60850442492c82872832422c1 z112 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z753 : V 4095 190 qa74 5 := prove_submatASV (Q:=190) (M:=4095) (A:=qa74) (K:=5) (target:=190) (ngoal:=3905) (m60:=qn7) (guard:=32) (binit:=32) (lanes:=[(4039,5)]) (by decide +kernel) (bc z752 ball_nil) (by decide +kernel)
lemma z754 : V 56797 1244 qa71 5 := trC 0x30a2071041033cc3c91c610238b3883c5 z753 (by decide +kernel)
lemma z755 : V 51 18 qa71 3 := trC 0x4043102141 z0 (by decide +kernel)
def tc756:TreeB:=(.branch 560 (.branch 280 (.branch 120 (.branch 40 (.leaf (2235,5,[34,176,2184,2224])) (.branch 80 (.leaf (28791,5,[112,8226,8306,16452,28672])) (.leaf (51,3,[3,34])))) (.branch 200 (.branch 160 (.leaf (51,3,[17,48])) (.leaf (12336,3,[48,8224,12320]))) (.branch 240 (.leaf (33291,4,[512,514,32776,33282])) (.leaf (45243,4,[32,8226,32952,45056]))))) (.branch 400 (.branch 320 (.leaf (41130,4,[160,8226,40960])) (.branch 360 (.leaf (26118,4,[1536,8706,24576])) (.leaf (45243,5,[176,8226,8370,32904,45056])))) (.branch 480 (.branch 440 (.leaf (12339,5,[8226,12288,12336])) (.leaf (30471,4,[1792,8706,17412,29186]))) (.branch 520 (.leaf (65295,6,[3840,8706,17412,34824,61440])) (.leaf (2715,5,[514,658,2184,2704])))))) (.branch 840 (.branch 680 (.branch 600 (.leaf (52236,3,[3072,17412,49152])) (.branch 640 (.leaf (65295,5,[3341,3840,8706,17412,34824])) (.leaf (28791,6,[112,8226,24678,28672])))) (.branch 760 (.branch 720 (.leaf (4095,5,[546,2296,3324,3549,3840])) (.leaf (56589,4,[17412,19716,34824,53248]))) (.branch 800 (.leaf (4027,6,[176,546,1200,2184,3840])) (.leaf (30471,5,[1792,8706,17412,30466]))))) (.branch 960 (.branch 880 (.leaf (28791,5,[32,112,8226,16452,28672])) (.branch 920 (.leaf (563,5,[512,515,546])) (.leaf (65295,6,[8706,12034,17412,36616,61440])))) (.branch 1040 (.branch 1000 (.leaf (4095,6,[546,2184,3324,3840])) (.leaf (45243,6,[176,8226,41130,45056]))) (.branch 1080 (.leaf (48059,7,[176,2992,8738,34952,45056])) (.leaf (3115,5,[34,1056,3072,3112])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc756:treeOK 65535 9438 tc756=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z756 : V 65535 9438 qa71 9 := prove_submatASVX (Q:=9438) (M:=65535) (A:=qa71) (K:=9) (target:=9438) (ngoal:=56097) (m60:=qn3) (guard:=2080) (binit:=2403) (lanes:=[(56797,6),(51,4)]) (speedPick (marker5 tc756) oc756) (by decide +kernel) (bc z754 (bc z755 ball_nil)) (by decide +kernel)
lemma z757 : V 14380470 1117364 (inpA 3966) 9 := trC 0x4114408210334944c38a40b4cd5d050e58f1c5448506407 z756 (by decide +kernel)
lemma sol3966 : root 3966 := killP (Ms:=14380470) (Ks:=9) (by decide +kernel) z757
lemma z758 : V 15744480 2100512 qa48 6 := trC 0x30934c2833465875ca50154430b342585 z271 (by decide +kernel)
lemma z759 : V 16235520 2395136 qa48 6 := trC 0x30934c2833465875ca50154444848b3c2405 z271 (by decide +kernel)
lemma z760 : V 24894464 2657280 qa48 6 := trC 0x30938c28338658760a5015444484cb3c2405 z271 (by decide +kernel)
lemma z761 : V 1014750 788762 qa48 8 := trC 0x30e39030f2cd1ca1cc20b1894464c8487405082404403401 z322 (by decide +kernel)
lemma z762 : V 3822 76 qa42 3 := trC 0x2492c82872c5284043282281 z373 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z763 : V 4095 349 qa42 4 := prove_submatASV (Q:=349) (M:=4095) (A:=qa42) (K:=4) (target:=349) (ngoal:=3746) (m60:=qn7) (guard:=32) (binit:=32) (lanes:=[(3822,4)]) (by decide +kernel) (bc z762 ball_nil) (by decide +kernel)
lemma z764 : V 4095 349 qa4 4 := trC 0x0 z763 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z765 : V 65535 349 qa4 6 := prove_submatASV (Q:=349) (M:=65535) (A:=qa4) (K:=6) (target:=349) (ngoal:=65186) (m60:=qn40) (guard:=32) (binit:=33) (lanes:=[(4095,5)]) (by decide +kernel) (bc z764 ball_nil) (by decide +kernel)
lemma z766 : V 980925 1337 qa12 6 := trC 0x30a38c34b34944e4d048f4cd1c64c84474c50824c44c3 z765 (by decide +kernel)
lemma z767 : V 507360 68896 qa12 6 := trC 0x30934c28334644748a3c140430b342445 z271 (by decide +kernel)
lemma z768 : V 31710 2330 qa12 6 := trC 0x30a38c34b3891c6308387385082384383381 z320 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z769 : V qn0 68923 qa12 9 := prove_submatASV (Q:=68923) (M:=qn0) (A:=qa12) (K:=9) (target:=68923) (ngoal:=979652) (m60:=qn8) (guard:=133152) (binit:=141474) (lanes:=[(980925,7),(507360,7),(31710,7)]) (by decide +kernel) (bc z766 (bc z767 (bc z768 ball_nil))) (by decide +kernel)
lemma z770 : V 32538623 2100539 qa48 9 := trC 0x5926145d3510551 z769 (by decide +kernel)
def tc771:TreeB:=(.branch 640 (.branch 320 (.branch 160 (.branch 80 (.branch 40 (.leaf (337920,3,[67584,327680])) (.leaf (608256,3,[67584,589824]))) (.branch 120 (.leaf (3247104,4,[98304,2164736,3145728])) (.leaf (608256,3,[540672,589824])))) (.branch 240 (.branch 200 (.leaf (337920,3,[270336,327680])) (.leaf (24894464,6,[753664,1082368,2164736,17317888,24184832]))) (.branch 280 (.leaf (506880,5,[67584,270336,304128,491520])) (.leaf (337934,5,[14,67586,67590,327680]))))) (.branch 480 (.branch 400 (.branch 360 (.leaf (24894464,6,[753664,1082368,2164736,24657920])) (.leaf (16235520,6,[491520,1082368,8658944,14070784,15728640]))) (.branch 440 (.leaf (16235520,6,[491520,1082368,2164736,8658944,15998976])) (.leaf (16235520,6,[491520,1082368,2164736,8658944,15796224])))) (.branch 560 (.branch 520 (.leaf (3247104,4,[98304,1082368,3145728])) (.leaf (1014720,7,[960,67648,270592,608832,983040]))) (.branch 600 (.leaf (1014720,7,[960,67648,338240,541184,983040])) (.leaf (2132,3,[80,2112])))))) (.branch 960 (.branch 800 (.branch 720 (.branch 680 (.leaf (1014720,6,[960,67648,270592,541184,983040])) (.leaf (1014720,6,[67648,68544,270592,541184,984000]))) (.branch 760 (.leaf (608278,5,[22,67586,67590,589824])) (.leaf (657920,3,[512,524800,655872])))) (.branch 880 (.branch 840 (.leaf (744448,5,[67584,540672,720896,743424])) (.leaf (15680,5,[320,2112,9472,10560]))) (.branch 920 (.leaf (24894464,6,[753664,1082368,17317888,22729728,24117248])) (.leaf (928,3,[544,768]))))) (.branch 1120 (.branch 1040 (.branch 1000 (.leaf (22730400,5,[672,688800,1082400,17318400,22020096])) (.leaf (744150,6,[67650,67670,541392,720896]))) (.branch 1080 (.leaf (506880,5,[67584,270336,473088,491520])) (.leaf (721622,4,[704,65602,524816,721600])))) (.branch 1200 (.branch 1160 (.leaf (24894464,6,[753664,2164736,3247104,24657920])) (.leaf (613376,5,[67584,541696,589824,608256]))) (.branch 1240 (.leaf (777216,5,[67584,540672,574464,753664])) (.branch 1280 (.leaf (24894464,6,[1082368,2164736,17317888,24117248,24140800])) (.leaf (15744480,6,[480,2099264,3148896,15737088]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc771:treeOK qn2 2919739 tc771=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z771 : V qn2 2919739 qa48 11 := prove_submatASVX (Q:=2919739) (M:=qn2) (A:=qa48) (K:=11) (target:=2919739) (ngoal:=30634692) (m60:=qn47) (guard:=qn4) (binit:=562710820) (lanes:=[(15744480,7),(16235520,7),(24894464,7),(1014750,9),(32538623,10)]) (speedPick (marker5 tc771) oc771) (by decide +kernel) (bc z758 (bc z759 (bc z760 (bc z761 (bc z770 ball_nil))))) (by decide +kernel)
lemma z772 : V 66537902141 5118431285 (inpA 3575) 11 := trC 0x54d5cf58e48b50c8578d98987958163c844a4098068876d27547138d06910c3805804802 z771 (by decide +kernel)
lemma sol3575 : root 3575 := killP (Ms:=66537902141) (Ks:=11) (by decide +kernel) z772
lemma z773 : V 28784 20528 qa54 4 := trC 0x104182303381345 z10 (by decide +kernel)
lemma z774 : V 28791 16437 qa28 6 := trC 0x106185184309388347003002 z26 (by decide +kernel)
lemma z775 : V 30576 17712 qa28 6 := trC 0x106185184309388347303282241 z26 (by decide +kernel)
lemma z776 : V 56784 17808 qa28 6 := trC 0x1061851c43093883c73032822c1 z26 (by decide +kernel)
lemma z777 : V 4095 1469 qa28 7 := trC 0x10818618520c28a289004082081 z102 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z778 : V 65535 17853 qa28 9 := prove_submatASV (Q:=17853) (M:=65535) (A:=qa28) (K:=9) (target:=17853) (ngoal:=47682) (m60:=qn5) (guard:=8521760) (binit:=8792226) (lanes:=[(28791,7),(30576,7),(56784,7),(4095,8)]) (by decide +kernel) (bc z774 (bc z775 (bc z776 (bc z777 ball_nil)))) (by decide +kernel)
lemma z779 : V 1044735 282813 qa54 9 := trC 0x40d48f44e4d040948b44a4cc z778 (by decide +kernel)
lemma z780 : V 20560 16400 qa28 3 := trC 0x104183302381 z8 (by decide +kernel)
lemma z781 : V 4095 445 qa28 7 := trC 0x10818618520c28a289004082081 z104 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z782 : V 65535 16829 qa28 9 := prove_submatASV (Q:=16829) (M:=65535) (A:=qa28) (K:=9) (target:=16829) (ngoal:=48706) (m60:=qn3) (guard:=133152) (binit:=137381) (lanes:=[(20560,4),(28791,7),(4095,8)]) (by decide +kernel) (bc z780 (bc z774 (bc z781 ball_nil))) (by decide +kernel)
lemma z783 : V 987135 262589 qa54 9 := trC 0x40d48f44e4d0 z782 (by decide +kernel)
lemma z784 : V 65535 20925 qa54 9 := trC 0x10820c31000414524934d04114724b34f043 z106 (by decide +kernel)
def tc785:TreeB:=(.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (49344,3,[16448,49152])) (.branch 80 (.leaf (24672,3,[16448,24576])) (.leaf (49344,3,[32896,49152])))) (.branch 160 (.leaf (24672,3,[8224,24576])) (.branch 200 (.leaf (908752,7,[53248,279616,281920,559232,851968])) (.leaf (327760,3,[262208,327680]))))) (.branch 360 (.branch 280 (.leaf (69635,3,[2,3,65539])) (.branch 320 (.leaf (327760,3,[65552,327680])) (.leaf (487536,6,[28672,139296,208944,278592,458752])))) (.branch 400 (.leaf (328960,3,[263168,327680])) (.branch 440 (.leaf (61664,5,[16448,24672,49344,61440])) (.leaf (45067,3,[11,8194,32776])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (487536,6,[28672,28784,139296,278592])) (.branch 560 (.leaf (786624,3,[262208,786432])) (.leaf (489328,7,[1792,28672,279616,419424,458752])))) (.branch 640 (.leaf (56784,5,[3328,3536,17472,34944])) (.branch 680 (.leaf (327760,3,[80,262208])) (.leaf (458864,5,[131104,393312,458752]))))) (.branch 840 (.branch 760 (.leaf (789888,5,[263168,265472,526464,786432])) (.branch 800 (.leaf (908752,7,[3328,53248,279616,838848,851968])) (.leaf (905424,6,[53248,69648,278592,851968])))) (.branch 920 (.branch 880 (.leaf (489328,7,[28672,139808,279616,280384,458752])) (.leaf (905424,6,[53248,278592,557184,626832,851968]))) (.branch 960 (.leaf (487543,6,[139298,278599,458759,487431])) (.leaf (458871,6,[7,65553,262212,458752])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc785:treeOK qn0 283069 tc785=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z785 : V qn0 283069 qa54 11 := prove_submatASVX (Q:=283069) (M:=qn0) (A:=qa54) (K:=11) (target:=283069) (ngoal:=765506) (m60:=1267650600228229401496703205375) (guard:=8521760) (binit:=8788070) (lanes:=[(28784,5),(1044735,10),(987135,10),(65535,10)]) (speedPick (marker5 tc785) oc785) (by decide +kernel) (bc z773 (bc z779 (bc z783 (bc z784 ball_nil)))) (by decide +kernel)
lemma z786 : V 41886317031 4296284389 (inpA 4013) 11 := trC 0x18579130948d1c67d234a4ce2c88d47cc5d07c448781338b50f z785 (by decide +kernel)
lemma sol4013 : root 4013 := killP (Ms:=41886317031) (Ks:=11) (by decide +kernel) z786
lemma z787 : V 754423 65587 qa55 6 := trC 0x1ca1cc18b1494464c84073c50823c4 z320 (by decide +kernel)
lemma z788 : V 31710 2330 qa55 6 := trC 0x1ca1cc18b306388387345082344341 z320 (by decide +kernel)
lemma z789 : V 984030 65818 qa55 6 := trC 0x1ca1cc18b4464c8407485082484481 z320 (by decide +kernel)
lemma z790 : V 507360 68896 qa55 7 := trC 0x1c418320214144c40b48a3c9308447346405 z56 (by decide +kernel)
def tc791:TreeB:=(.branch 1120 (.branch 560 (.branch 280 (.branch 120 (.branch 40 (.leaf (10560,3,[2112,10240])) (.branch 80 (.leaf (42400,3,[416,8448,9216,33824])) (.leaf (10560,3,[8448,10240])))) (.branch 200 (.branch 160 (.leaf (98400,3,[65600,98304])) (.leaf (105536,3,[7168,33792,67648,98304]))) (.branch 240 (.leaf (296352,3,[416,33824,263424,295936])) (.leaf (18518,3,[22,70,2114,18448]))))) (.branch 400 (.branch 320 (.leaf (98400,3,[32800,98304])) (.branch 360 (.leaf (42400,4,[8448,9216,33824,41984])) (.leaf (42400,3,[416,9216,33824,42240])))) (.branch 480 (.branch 440 (.leaf (328014,5,[14,262408,262412,327680])) (.leaf (990,4,[30,66,528,792]))) (.branch 520 (.leaf (328000,3,[64,65600,327680])) (.leaf (41997,3,[13,8200,9216,33793])))))) (.branch 840 (.branch 680 (.branch 600 (.leaf (754423,6,[23,32801,65602,753664,754192])) (.branch 640 (.leaf (31710,6,[30,2114,8456,31248])) (.leaf (10574,5,[14,8456,8460,10240])))) (.branch 760 (.branch 720 (.leaf (105568,4,[7168,33824,67648,67680,98304])) (.leaf (31710,6,[30,2114,8456,14798,30720]))) (.branch 800 (.leaf (8468,3,[8208,8448])) (.leaf (459214,4,[14,65602,458752,459016]))))) (.branch 960 (.branch 880 (.leaf (42240,3,[9216,32768,33792])) (.branch 920 (.leaf (507360,5,[480,15360,33824,67648,499968])) (.leaf (439712,4,[13312,33824,270592,425984])))) (.branch 1040 (.branch 1000 (.leaf (103584,3,[33824,65696,70656,103424])) (.leaf (41996,4,[8200,32768,33792,41984]))) (.branch 1080 (.leaf (623350,6,[22,758,32800,65602,524816])) (.leaf (42400,4,[9472,32768,33824,41984]))))))) (.branch 1680 (.branch 1400 (.branch 1240 (.branch 1160 (.leaf (459214,5,[65602,262408,458752,459200])) (.branch 1200 (.leaf (754423,5,[23,65602,753697,754192])) (.leaf (42240,3,[32768,33792,41984])))) (.branch 1320 (.branch 1280 (.leaf (754423,6,[23,32801,65602,229607,753664])) (.leaf (50740,4,[564,16912,17428,33824,50176]))) (.branch 1360 (.leaf (459214,4,[448,65602,262408,458752])) (.leaf (31710,6,[30,2114,16912,23254,30720]))))) (.branch 1520 (.branch 1440 (.leaf (439712,4,[33824,270592,425984,439296])) (.branch 1480 (.leaf (328006,4,[6,65602,327746,327936])) (.leaf (507360,6,[33824,67648,80960,270592,506880])))) (.branch 1600 (.branch 1560 (.leaf (505280,6,[13312,33792,65600,270592,491520])) (.leaf (507360,7,[15360,67648,101472,270592,491520]))) (.branch 1640 (.leaf (15855,5,[2114,8463,9513,15360])) (.leaf (984030,5,[65602,262408,524816,983070,983106])))))) (.branch 1960 (.branch 1800 (.branch 1720 (.leaf (18518,3,[22,2114,16400,18432])) (.branch 1760 (.leaf (31710,6,[30,2114,16912,25368,30720])) (.leaf (31710,5,[30,2114,30984,31248])))) (.branch 1880 (.branch 1840 (.leaf (31710,5,[30,2114,31248,31512])) (.leaf (590678,4,[854,65602,524816,589846,590080]))) (.branch 1920 (.leaf (507360,7,[15360,15840,33824,67648,270592])) (.leaf (42400,3,[416,9472,32768,33824]))))) (.branch 2080 (.branch 2000 (.leaf (507360,7,[33824,48160,67648,270592,491520])) (.branch 2040 (.leaf (105568,5,[7168,33824,37920,98304])) (.leaf (709653,4,[21504,33793,540688,688128])))) (.branch 2160 (.branch 2120 (.leaf (98934,4,[630,32800,65602,98326,98832])) (.leaf (558101,3,[21,33793,525328,558080]))) (.branch 2200 (.leaf (507360,6,[15360,67648,101472,304416,491520])) (.leaf (31710,6,[30,2114,8456,30720,31248]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc791:treeOK qn0 68923 tc791=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z791 : V qn0 68923 qa55 10 := prove_submatASVX (Q:=68923) (M:=qn0) (A:=qa55) (K:=10) (target:=68923) (ngoal:=979652) (m60:=qn8) (guard:=8521760) (binit:=9058531) (lanes:=[(754423,7),(31710,7),(984030,7),(507360,8)]) (speedPick (marker5 tc791) oc791) (by decide +kernel) (bc z787 (bc z788 (bc z789 (bc z790 ball_nil)))) (by decide +kernel)
lemma z792 : V 65514491965 4296347701 (inpA 3579) 10 := trC 0x3c844a3874093068528d481189379054d5cf50c58e88b0c35450c2544 z791 (by decide +kernel)
lemma sol3579 : root 3579 := killP (Ms:=65514491965) (Ks:=10) (by decide +kernel) z792
lemma z793 : V 656000 131584 qa56 3 := trC 0x4c44432421c1 z0 (by decide +kernel)
lemma z794 : V 31388672 4367360 qa56 6 := trC 0x4c948c3c34466075ca50158438834b342305 z271 (by decide +kernel)
lemma z795 : V 947072 140032 qa56 6 := trC 0x4c6485444389348307243382341 z45 (by decide +kernel)
lemma z796 : V 24871671 4358773 qa56 8 := trC 0x4d040d4cf44e60c54950b58a104041043588185147586 z298 (by decide +kernel)
def tc797:TreeB:=(.branch 960 (.branch 480 (.branch 240 (.branch 120 (.branch 40 (.leaf (405504,3,[12288,135168])) (.branch 80 (.leaf (5411840,4,[5120,4329472,5242880])) (.leaf (196800,3,[192,65728,131200])))) (.branch 160 (.leaf (656086,6,[66,704,726,131204,131204])) (.branch 200 (.leaf (20972160,3,[640,4194432])) (.leaf (5931680,6,[672,4325504,5242880,5242880,5406880]))))) (.branch 360 (.branch 280 (.leaf (152192,3,[640,21120,135296])) (.branch 320 (.leaf (1942546,6,[18,74754,270336,1048576,1082368])) (.leaf (31389600,6,[9120,30624,1082400,4329600,30408704])))) (.branch 400 (.leaf (31388672,6,[29696,1082368,4329472,8658944,30543872])) (.branch 440 (.leaf (22708896,6,[672,1081376,4325504,22020768])) (.leaf (31388672,6,[29696,1082368,8658944,27059200,30408704])))))) (.branch 720 (.branch 600 (.branch 520 (.leaf (979968,5,[29696,135168,270336,304128])) (.branch 560 (.leaf (947072,6,[896,28672,135296,270592,811776])) (.leaf (726,4,[66,132,704])))) (.branch 640 (.leaf (721622,6,[22,704,131204,196806])) (.branch 680 (.leaf (656018,5,[640,642,658,131200])) (.leaf (688275,5,[19,32897,32899,131200]))))) (.branch 840 (.branch 760 (.leaf (979968,5,[29696,135168,270336,946176])) (.branch 800 (.leaf (31388672,6,[29696,1082368,4329472,30679040])) (.leaf (5799954,4,[2,1081344,4194322,5242880])))) (.branch 880 (.leaf (721600,5,[704,65600,196800])) (.branch 920 (.leaf (29223963,6,[27,1082369,3271683,8658952,28311552])) (.leaf (262536,3,[136,384]))))))) (.branch 1440 (.branch 1200 (.branch 1080 (.branch 1000 (.leaf (721622,5,[704,131204,131222,196806])) (.branch 1040 (.leaf (405504,3,[12288,270336])) (.leaf (660096,5,[4096,135296,659456])))) (.branch 1120 (.leaf (947072,5,[896,135296,270592,917504])) (.branch 1160 (.leaf (22082560,6,[8192,29696,1082368,4198400,22049792])) (.leaf (980896,6,[29696,34720,135296,271264]))))) (.branch 1320 (.branch 1240 (.leaf (31388672,6,[29696,1082368,4329472,30814208])) (.branch 1280 (.leaf (744150,6,[704,88130,88150,135300])) (.leaf (1014750,5,[30,4224,9152,67650,135300])))) (.branch 1360 (.leaf (31389600,7,[30624,1083296,4329600,8659200,30408704])) (.branch 1400 (.leaf (270354,3,[18,8194])) (.leaf (31389600,7,[30624,1082400,4329600,8659872,30408704])))))) (.branch 1680 (.branch 1560 (.branch 1480 (.leaf (22474752,6,[270336,1081344,1110016,4329472,22020096])) (.branch 1520 (.leaf (21529216,5,[640,4194432,20971648,21004416])) (.leaf (30307200,6,[896,28672,676480,4329600])))) (.branch 1600 (.leaf (1016831,6,[31,99299,131204,295913])) (.branch 1640 (.leaf (31389472,6,[29696,1083168,4329472,8659200,30408704])) (.leaf (22708917,6,[672,1081377,4325525,22020096]))))) (.branch 1800 (.branch 1720 (.leaf (947072,5,[896,28672,135296,675840])) (.branch 1760 (.leaf (422528,5,[28672,135296,135808,270976])) (.leaf (708736,4,[53376,135296,675840])))) (.branch 1880 (.branch 1840 (.leaf (879450,4,[858,27456,67650,270600])) (.leaf (29223963,6,[27,1082369,8658952,27033625,28311552]))) (.branch 1920 (.leaf (1359954,5,[18,66,1048576,1097792,1343552])) (.leaf (658,3,[128,640,642]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc797:treeOK qn2 4368253 tc797=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z797 : V qn2 4368253 qa56 11 := prove_submatASVX (Q:=4368253) (M:=qn2) (A:=qa56) (K:=11) (target:=4368253) (ngoal:=29186178) (m60:=qn47) (guard:=8521760) (binit:=9062695) (lanes:=[(656000,4),(31388672,7),(947072,7),(24871671,9)]) (speedPick (marker5 tc797) oc797) (by decide +kernel) (bc z793 (bc z794 (bc z795 (bc z796 ball_nil)))) (by decide +kernel)
lemma z798 : V 59070447095 4296350965 (inpA 2039) 11 := trC 0x5d45d15935905128d97d689879581778f34c88e30b78d14514488a1c77891c6788 z797 (by decide +kernel)
lemma sol2039 : root 2039 := killP (Ms:=59070447095) (Ks:=11) (by decide +kernel) z798
lemma z799 : V 16220655 4358509 qa67 9 := trC 0x2082072062055d058f54e50d48c44b40a5c9 z29 (by decide +kernel)
lemma z800 : V 1014750 140124 qa67 9 := trC 0x2051c71c624834930b2ca38c48d44f40e4d00c1404 z782 (by decide +kernel)
lemma z801 : V 31488990 4203356 qa67 9 := trC 0x2051c71c624834930b2ca38c5cd58f54e6100c1544 z782 (by decide +kernel)
def tc802:TreeB:=(.branch 1200 (.branch 600 (.branch 280 (.branch 120 (.branch 40 (.leaf (656000,3,[131200,655360])) (.branch 80 (.leaf (12583296,3,[4194432,12582912])) (.leaf (5243040,3,[4194432,5242880])))) (.branch 200 (.branch 160 (.leaf (196800,3,[131200,196608])) (.leaf (844288,4,[57344,541184,819200]))) (.branch 240 (.leaf (14057888,6,[425984,4325504,5406880,13631488])) (.leaf (393600,3,[131200,393216]))))) (.branch 440 (.branch 360 (.branch 320 (.leaf (12583296,3,[8388864,12582912])) (.leaf (29389696,5,[4198528,4223104,16794112,29360128]))) (.branch 400 (.leaf (14057888,6,[425984,1081376,4325504,9732384,13631488])) (.leaf (6291648,3,[4194432,6291456])))) (.branch 520 (.branch 480 (.leaf (407616,5,[2112,135168,145408,393216])) (.leaf (12583296,3,[384,4194432]))) (.branch 560 (.leaf (879450,6,[26650,67650,541200,851994])) (.leaf (14057888,6,[1081376,1474592,4325504,13631488])))))) (.branch 880 (.branch 720 (.branch 640 (.leaf (5243040,3,[1048608,5242880])) (.branch 680 (.leaf (393600,3,[384,131200])) (.leaf (1343744,3,[1048576,1081344,1343488])))) (.branch 800 (.branch 760 (.leaf (12976512,5,[393216,393600,4325504])) (.leaf (13631904,5,[1048608,5243040,13631488]))) (.branch 840 (.leaf (196800,3,[65600,196608])) (.leaf (1014720,6,[30720,135296,202944,676480,983040]))))) (.branch 1040 (.branch 960 (.branch 920 (.leaf (20972160,3,[4194432,20971520])) (.leaf (360546,4,[32802,65602,360448]))) (.branch 1000 (.leaf (656000,3,[524800,655360])) (.leaf (12976520,6,[393224,4325504,12582920])))) (.branch 1120 (.branch 1080 (.leaf (14057888,6,[425984,4325504,8651008,13631488])) (.leaf (721622,6,[22,65602,131204,720896]))) (.branch 1160 (.leaf (14057892,7,[425984,1081380,4325508,13631488])) (.leaf (541202,5,[2,16402,524306]))))))) (.branch 1800 (.branch 1480 (.branch 1320 (.branch 1240 (.leaf (473102,6,[14,67586,135172,458766])) (.branch 1280 (.leaf (337994,5,[10,10240,67650,327690])) (.leaf (14057888,6,[425984,5406880,9732384,13631488])))) (.branch 1400 (.branch 1360 (.leaf (980896,6,[135296,541184,918400,950272])) (.leaf (12976512,5,[4325504,12582912,12583296]))) (.branch 1440 (.leaf (980896,6,[62496,135296,541184,950272])) (.leaf (1014720,5,[161920,202944,676480,983040]))))) (.branch 1640 (.branch 1560 (.branch 1520 (.leaf (16236000,7,[491520,1096736,4329600,6494400,15728640])) (.leaf (14057888,6,[425984,1081376,4325504,5406880,13631488]))) (.branch 1600 (.leaf (492000,6,[131200,196800,229600,491520])) (.leaf (721622,6,[22,131204,656020,720896])))) (.branch 1720 (.branch 1680 (.leaf (27290458,6,[26650,2099266,16794128,27263002])) (.leaf (459214,6,[14,131204,262408,458752]))) (.branch 1760 (.leaf (14057888,6,[1081376,4325504,13631488,14057472])) (.leaf (28676,3,[4100,16388])))))) (.branch 2120 (.branch 1960 (.branch 1880 (.branch 1840 (.leaf (459214,6,[14,131204,196806,458766])) (.leaf (14057856,6,[1474560,4325504,5406848,13631488]))) (.branch 1920 (.leaf (31389600,7,[950272,1111072,4329600,21648000,30408704])) (.leaf (439725,6,[46113,46125,135300,425984])))) (.branch 2040 (.branch 2000 (.leaf (22708925,6,[688128,1081405,4325508,22020096])) (.leaf (16236000,7,[491520,1082400,4340864,6494400,15728640]))) (.branch 2080 (.leaf (27202,4,[2114,16898,26624])) (.leaf (13009312,6,[425984,4325504,12582912,12615712]))))) (.branch 2280 (.branch 2200 (.branch 2160 (.leaf (23069376,5,[2097216,6291648,23068672])) (.leaf (1014750,7,[30,161924,202950,676500,983040]))) (.branch 2240 (.leaf (7569632,6,[229376,4325504,5406880,7340032])) (.leaf (14057888,6,[425984,1081376,4325504,4620416,13631488])))) (.branch 2360 (.branch 2320 (.leaf (439725,6,[46125,135300,439329])) (.leaf (951200,6,[131200,656000,688800,950272]))) (.branch 2400 (.leaf (459214,6,[14,65602,131204,458766])) (.leaf (360546,4,[65602,327744,360448]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc802:treeOK qn2 4368253 tc802=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z802 : V qn2 4368253 qa67 12 := prove_submatASVX (Q:=4368253) (M:=qn2) (A:=qa67) (K:=12) (target:=4368253) (ngoal:=29186178) (m60:=qn47) (guard:=133152) (binit:=141474) (lanes:=[(16220655,10),(1014750,10),(31488990,10)]) (speedPick (marker5 tc802) oc802) (by decide +kernel) (bc z799 (bc z800 (bc z801 ball_nil))) (by decide +kernel)
lemma z803 : V 59070447095 4296350965 (inpA 3053) 12 := trC 0x2892882872ca2868988177d68d979540e38d40c44f44b8137924d1894810104785 z802 (by decide +kernel)
lemma sol3053 : root 3053 := killP (Ms:=59070447095) (Ks:=12) (by decide +kernel) z803
lemma z804 : V 786624 262272 qa57 3 := trC 0x1c41834c2481 z8 (by decide +kernel)
lemma z805 : V 49344 16512 qa57 3 := trC 0x1c41833c2381 z8 (by decide +kernel)
lemma z806 : V 238 172 qa57 4 := trC 0x1c41821c31c1185 z10 (by decide +kernel)
lemma z807 : V 908752 283024 qa57 8 := trC 0x1c62c94cc3c318428748a3814c840b302 z95 (by decide +kernel)
def tc808:TreeB:=(.branch 1760 (.branch 880 (.branch 440 (.branch 200 (.branch 80 (.branch 40 (.leaf (102,3,[6,68])) (.leaf (2858,4,[266,546,2816]))) (.branch 120 (.leaf (626697,3,[36864,69633,589824])) (.branch 160 (.leaf (49344,3,[32896,49152])) (.leaf (49344,3,[192,16448]))))) (.branch 320 (.branch 240 (.leaf (24672,3,[16448,24576])) (.branch 280 (.leaf (327760,3,[262208,327680])) (.leaf (238,4,[34,68,224])))) (.branch 360 (.leaf (917742,5,[14,204,262212,917504])) (.branch 400 (.leaf (331136,5,[65792,263168,327680,331008])) (.leaf (102528,3,[65536,69632,102400])))))) (.branch 640 (.branch 520 (.branch 480 (.leaf (327760,3,[65552,327680])) (.leaf (102,3,[6,34]))) (.branch 560 (.leaf (917742,6,[14,238,131106,262212])) (.branch 600 (.leaf (57582,6,[14,8226,16452,41130,57344])) (.leaf (2186,3,[2,10,2058]))))) (.branch 760 (.branch 680 (.leaf (57582,6,[14,238,8226,16452])) (.branch 720 (.leaf (917742,6,[14,131106,655530,917504])) (.leaf (102408,3,[65536,69632,102400])))) (.branch 800 (.leaf (67968,3,[2304,65536,65792])) (.branch 840 (.leaf (331200,6,[3328,263232,327680,329024])) (.leaf (57582,6,[14,8226,16452,57358]))))))) (.branch 1320 (.branch 1080 (.branch 960 (.branch 920 (.leaf (57582,6,[8226,16452,57344,57568])) (.leaf (36898,3,[4098,36864]))) (.branch 1000 (.leaf (61695,6,[4127,16452,24678,61440])) (.branch 1040 (.leaf (855488,6,[65792,263232,851968,855296])) (.leaf (786976,3,[262656,786432]))))) (.branch 1200 (.branch 1120 (.leaf (49262,5,[14,16452,49186,49220])) (.branch 1160 (.leaf (57582,6,[14,16452,49356,57344])) (.leaf (905424,6,[53248,69648,278592,851968])))) (.branch 1240 (.leaf (381140,6,[53248,278596,327680,331796,348244])) (.branch 1280 (.leaf (52608,5,[17408,17664,19712,49152])) (.leaf (723899,5,[2816,65809,131618,720896,720907])))))) (.branch 1520 (.branch 1400 (.branch 1360 (.leaf (61695,6,[4127,16452,61440,61474])) (.leaf (393312,3,[262208,393216]))) (.branch 1440 (.leaf (53350,5,[4102,16452,53248])) (.branch 1480 (.leaf (905408,6,[118784,278592,348224,851968])) (.leaf (49696,3,[16896,49152]))))) (.branch 1640 (.branch 1560 (.leaf (855504,5,[263232,265536,329040,851968])) (.branch 1600 (.leaf (852189,5,[65565,327773,851968,852036])) (.leaf (2858,4,[10,266,546,2816])))) (.branch 1680 (.leaf (788928,5,[262208,786432,786688,788736])) (.branch 1720 (.leaf (786624,3,[192,262208])) (.leaf (1044735,6,[24582,69649,278596,323652,983040])))))))) (.branch 2640 (.branch 2200 (.branch 1960 (.branch 1840 (.branch 1800 (.leaf (57582,5,[14,204,16452,57344])) (.leaf (57582,6,[14,8226,16452,16462,57344]))) (.branch 1880 (.leaf (917742,6,[14,131106,262212,655530,917504])) (.branch 1920 (.leaf (835776,5,[49152,311360,786432,802880])) (.leaf (61678,7,[4110,8226,16452,61440]))))) (.branch 2080 (.branch 2000 (.leaf (917742,6,[131106,262212,917504,917728])) (.branch 2040 (.leaf (889036,6,[36864,69632,262212,851968,888844])) (.leaf (2338,3,[258,2304])))) (.branch 2120 (.leaf (51400,5,[16448,49152,49160,51208])) (.branch 2160 (.leaf (786542,5,[14,262212,786466,786500])) (.leaf (458864,5,[65552,327760,458752])))))) (.branch 2400 (.branch 2280 (.branch 2240 (.leaf (331136,6,[263168,327680,328960,331008])) (.leaf (855504,5,[3328,65808,263232,851968,853056]))) (.branch 2320 (.leaf (855517,6,[65821,68893,263236,851968])) (.branch 2360 (.leaf (527152,4,[2816,524560,524832])) (.leaf (766139,4,[45056,69649,720907,729122]))))) (.branch 2520 (.branch 2440 (.leaf (61166,6,[14,17476,57890,60928])) (.branch 2480 (.leaf (917742,6,[14,262212,524424,917504])) (.leaf (966766,7,[14,180258,278596,311364,917504])))) (.branch 2560 (.leaf (839872,5,[53248,278592,786432,790528,839744])) (.branch 2600 (.leaf (1044735,6,[69649,278596,323652,991266,1044495])) (.leaf (917742,6,[14,131106,262212,262222,917504]))))))) (.branch 3080 (.branch 2840 (.branch 2720 (.branch 2680 (.leaf (45098,4,[8226,40992,45056])) (.leaf (626697,3,[69633,589833,626688]))) (.branch 2760 (.leaf (61680,6,[8224,12336,16448,61440])) (.branch 2800 (.leaf (417888,5,[24576,24672,278592])) (.leaf (839888,6,[53248,278592,790544,802880]))))) (.branch 2960 (.branch 2880 (.leaf (917742,6,[14,262212,786636,917504])) (.branch 2920 (.leaf (786624,3,[524416,786432])) (.leaf (3950,6,[14,1092,1348,1638,3840])))) (.branch 3000 (.leaf (908752,7,[53248,279616,281920,349520,851968])) (.branch 3040 (.leaf (905437,6,[53248,69661,557184,851968])) (.leaf (53442,5,[2,4098,16448,53250,53314])))))) (.branch 3320 (.branch 3200 (.branch 3120 (.leaf (104832,5,[67840,69888,102400])) (.branch 3160 (.leaf (889024,6,[69632,262208,851968,888832])) (.leaf (655353,6,[17472,20288,61440,69905,589824])))) (.branch 3240 (.leaf (61166,6,[14,8738,20036,57344,58436])) (.branch 3280 (.leaf (57582,6,[14,16452,24678,57358])) (.leaf (24678,5,[16452,24576,24672]))))) (.branch 3440 (.branch 3360 (.leaf (835660,4,[49152,278596,786432,786444])) (.branch 3400 (.leaf (1044735,6,[69649,192546,278596,999492,1044495])) (.leaf (24678,5,[6,102,16452])))) (.branch 3480 (.leaf (1044735,6,[61440,69649,278596,1007622])) (.branch 3520 (.leaf (487536,6,[28672,69648,278592,458752])) (.leaf (61166,5,[8738,20036,57358,58436])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc808:treeOK qn0 283069 tc808=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z808 : V qn0 283069 qa57 11 := prove_submatASVX (Q:=283069) (M:=qn0) (A:=qa57) (K:=11) (target:=283069) (ngoal:=765506) (m60:=1267650600228229401496703205375) (guard:=8521760) (binit:=9071079) (lanes:=[(786624,4),(49344,4),(238,5),(908752,9)]) (speedPick (marker5 tc808) oc808) (by decide +kernel) (bc z804 (bc z805 (bc z806 (bc z807 ball_nil)))) (by decide +kernel)
lemma z809 : V 41886317031 4296284389 (inpA 2029) 11 := trC 0x2c844c8d45d014444634a7d28ce20738b81350f20530979180d z808 (by decide +kernel)
lemma sol2029 : root 2029 := killP (Ms:=41886317031) (Ks:=11) (by decide +kernel) z809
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
end PEqualNP.Outside.V_meta_125008__k14_aux
namespace PEqualNP.Outside.V_meta_125008__k14_aux
namespace Wit
open PEqualNP.CircuitLowerBounds
def wit:Circuit:=⟨[⟨.or,[0,6]⟩,⟨.or,[12,4]⟩,⟨.and,[0,10]⟩,⟨.and,[1,12]⟩,⟨.or,[11,10]⟩,⟨.or,[14,7]⟩,⟨.or,[17,2]⟩,⟨.or,[3,18]⟩,⟨.or,[15,16]⟩,⟨.or,[13,16]⟩,⟨.or,[20,19]⟩,⟨.and,[21,18]⟩,⟨.not,[22]⟩,⟨.or,[23,24]⟩],25⟩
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
 PEqualNP.Represents.Represents (fun (i j:Fin 6) => Nat.testBit 14210503455 (6 * i.val+j.val)) C):=by
 exact ⟨wit,legal,earlier,oneNot,by decide,by decide +kernel⟩
end
end PEqualNP.Outside.V_meta_125008__k14_aux
theorem PEqualNP.Outside.V_meta_125008__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14210503455 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14210503455 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_125008__k14_aux.upper14, ?_⟩
  intro C hf rb _ hr
  exact PEqualNP.Outside.V_meta_125008__k14_aux.lower PEqualNP.Outside.V_meta_125008__k14_aux.all13 C hf rb hr
