import PEqualNP.Defs.Represents
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.V_meta_125430__k14_aux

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

abbrev W := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev W.tt (w : W) : ℕ := w.1
abbrev W.lo (w : W) : ℕ := w.2.1
abbrev W.hi (w : W) : ℕ := w.2.2.1
abbrev W.s0 (w : W) : ℕ := w.2.2.2.1
abbrev W.s1 (w : W) : ℕ := w.2.2.2.2.1
abbrev W.a (w : W) : ℕ := w.2.2.2.2.2.1
abbrev W.b (w : W) : ℕ := w.2.2.2.2.2.2.1
abbrev W.c (w : W) : ℕ := w.2.2.2.2.2.2.2

abbrev St := ℕ × ℕ × List W
abbrev St.ls (w : St) : ℕ := w.1
abbrev St.pz (w : St) : ℕ := w.2.1
abbrev St.ws (w : St) : List W := w.2.2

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
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (revK mid post fun m => revK pre m fun r =>
              callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (revK mid post fun m => revK pre m fun r =>
                  callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (revK mid post fun m => revK pre m fun r =>
                  callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (revK mid post fun m => revK pre m fun r =>
                callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))

def bOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
     st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
     st (Nat.lor x y) fun zc =>
     st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
       Bool.rec (motive := fun _ => Bool) false
         (bOneG m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
         (Nat.beq (Nat.land pz0 guard) guard))
    (isFreshW cell tt ws)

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
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (revK pre post fun r =>
              callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (revK pre post fun r =>
                callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))

def uOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (st (Nat.sub pz a.c) fun pz0 =>
      Bool.rec (motive := fun _ => Bool) false
        (uOneG m60 guard d maxNext sz next a preCut pre post tt pz0)
        (Nat.beq (Nat.land pz0 guard) guard))
    (isFreshW cell tt ws)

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
  (w.tt &&& M = w.tt) ∧
  (w.lo = loOf pairs w.tt) ∧
  (w.hi = hiOf pairs w.tt) ∧
  (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  (bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)) ∧
  (bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)) ∧
  (w.c = w.a ||| w.b)
lemma WWF.sub {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.tt &&& M = w.tt := h.1
lemma WWF.hlo {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.lo = loOf pairs w.tt := h.2.1
lemma WWF.hhi {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.hi = hiOf pairs w.tt := h.2.2.1
lemma WWF.hs1 {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.s1 = w.lo ^^^ w.hi := h.2.2.2.1
lemma WWF.hs0 {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.s0 = w.lo &&& w.s1 := h.2.2.2.2.1
lemma WWF.ha {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) := h.2.2.2.2.2.1
lemma WWF.hb {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := h.2.2.2.2.2.2.1
lemma WWF.hc {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.c = w.a ||| w.b := h.2.2.2.2.2.2.2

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
  · change (M ^^^ a.tt) &&& M = M ^^^ a.tt
    apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · change a.s1 = ((2 ^ pairs.length - 1) ^^^ a.lo) ^^^ ((2 ^ pairs.length - 1) ^^^ a.hi)
    rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · change a.hi &&& a.s1 = ((2 ^ pairs.length - 1) ^^^ a.lo) &&& a.s1
    rw [ha.hs1, ha.hlo, ha.hhi]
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
    exact ⟨Nat.pow_pos (by decide : 0 < 64), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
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
def TARGET_FULL : ℕ := 14160148201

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
lemma hGOAL_eq : enc (allCells.map (fun p => (14160148201 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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
  Nat.ble K 13 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (18 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)

theorem prove_rootFree {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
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
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 18 + K := by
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

theorem filter_reqIn_nil (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => reqIn M [] l && p l) = L.filter p := by
  have h : (fun l => reqIn M [] l && p l) = p := by
    funext l; simp [reqIn]
  rw [h]

theorem prove_submatA {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K := by
  refine subRefuteFrom_of_rootFree (prove_rootFree (req := []) hchk hL ?_)
  rw [filter_reqIn_nil]; exact hRoots

theorem transportA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : permGateWord xs M = M')
    (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMA M A).image (permGateWord xs) = avMA M' A')
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  intro hb
  have hb' := permGateWord_build xs M (TARGET_FULL &&& M) k (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'

theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) hchk hL hRoots

def checkNodeS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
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
    Nat.ble 1 p.2 && Nat.ble p.2 (18 + K))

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

theorem prove_submatS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes INP_ALL).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) (checkNodeA_mk hchk) hL hRoots

theorem prove_submatAS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  prove_submatA (checkNodeA_mk hchk) hL hRoots

theorem prove_rootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFree (checkNodeA_mk hchk) hL hRoots

theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl

theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)


end CircP

abbrev L0 : List (ℕ × ℕ) := []
abbrev I0 : List W := mkInpwA 637536678 67109024 L0 (inpA 3966)
abbrev f0 (k : ℕ) (s : St) : Bool := !noptF 637536678 67109024 570427654 262143 0 k s.ls s.pz s.ws
abbrev r0 : List St := (I0.sublists.filter (okRoot 262143 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c0 : checkNodeS 637536678 67109024 570427654 262143 0 0 7 L0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o0 : r0.all (f0 7) = true := by decide +kernel
lemma s0 : SubRefuteFrom 637536678 (inpA 3966) 7 := prove_submatAS c0 ball_nil o0
lemma s1 : SubRefuteFrom 40802191782 (inpA 2015) 7 := transportA (M' := 637536678) (A' := inpA 3966) [(29,35), (26,32), (25,31), (11,31), (8,35), (7,32), (5,32), (2,31), (1,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s2 : SubRefuteFrom 872418612 (inpA 2031) 7 := transportA (M' := 637536678) (A' := inpA 3966) [(25,28), (11,28), (10,26), (8,29), (7,26), (5,26), (4,29), (2,28), (1,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
abbrev L3 : List (ℕ × ℕ) := []
abbrev I3 : List W := mkInpwA 238551950 201327240 L3 (inpA 3959)
abbrev f3 (k : ℕ) (s : St) : Bool := !noptF 238551950 201327240 37224710 34359738367 0 k s.ls s.pz s.ws
abbrev r3 : List St := (I3.sublists.filter (okRoot 34359738367 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c3 : checkNodeS 238551950 201327240 37224710 34359738367 0 0 6 L3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o3 : r3.all (f3 6) = true := by decide +kernel
lemma s3 : SubRefuteFrom 238551950 (inpA 3959) 6 := prove_submatAS c3 ball_nil o3
lemma s4 : SubRefuteFrom 715655850 (inpA 3959) 6 := transportA (M' := 238551950) (A' := inpA 3959) [(26,29), (20,23), (8,11), (5,29), (3,27), (2,29), (1,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s3
abbrev L5 : List (ℕ × ℕ) := [(238551950,7),(715655850,7)]
abbrev I5 : List W := mkInpwA 783813550 201327272 L5 (inpA 3959)
abbrev f5 (k : ℕ) (s : St) : Bool := !noptF 783813550 201327272 582486278 1152921504606846975 2080 k s.ls s.pz s.ws
abbrev r5 : List St := (I5.sublists.filter (okRoot 1152921504606846975 2080 2145 8)).map (fun l => ⟨0, Nat.sub 2145 (sumC l), l⟩)
lemma c5 : checkNodeS 783813550 201327272 582486278 1152921504606846975 2080 2145 8 L5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o5 : r5.all (f5 8) = true := by decide +kernel
lemma s5 : SubRefuteFrom 783813550 (inpA 3959) 8 := prove_submatAS c5 (bc s3 (bc s4 ball_nil)) o5
lemma s6 : SubRefuteFrom 1022365500 (inpA 2039) 8 := transportA (M' := 783813550) (A' := inpA 3959) [(28,29), (25,29), (22,23), (19,23), (7,10), (5,10), (4,11), (3,9), (2,8), (1,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
lemma s7 : SubRefuteFrom 41886157287 (inpA 2039) 8 := transportA (M' := 783813550) (A' := inpA 3959) [(32,35), (31,32), (30,35), (29,31), (27,30), (26,32), (25,35), (19,23), (18,21), (6,9), (5,7), (3,6), (2,8), (1,11), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
lemma s8 : SubRefuteFrom 56922430784 (inpA 2039) 8 := transportA (M' := 783813550) (A' := inpA 3959) [(34,35), (30,35), (29,34), (27,30), (26,32), (25,35), (22,23), (21,23), (19,23), (18,19), (16,17), (12,16), (11,16), (10,14), (9,12), (8,14), (7,17), (6,11), (5,10), (3,6), (2,8), (1,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
abbrev L9 : List (ℕ × ℕ) := []
abbrev I9 : List W := mkInpwA 40358903845 5435818017 L9 (inpA 3831)
abbrev f9 (k : ℕ) (s : St) : Bool := !noptF 40358903845 5435818017 34923085828 34359738367 0 k s.ls s.pz s.ws
abbrev r9 : List St := (I9.sublists.filter (okRoot 34359738367 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c9 : checkNodeS 40358903845 5435818017 34923085828 34359738367 0 0 7 L9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o9 : r9.all (f9 7) = true := by decide +kernel
lemma s9 : SubRefuteFrom 40358903845 (inpA 3831) 7 := prove_submatAS c9 ball_nil o9
lemma s10 : SubRefuteFrom 13315250 (inpA 2039) 7 := transportA (M' := 40358903845) (A' := inpA 3831) [(32,35), (30,35), (29,32), (26,35), (24,32), (23,35), (22,35), (20,23), (19,32), (18,19), (17,30), (16,29), (13,26), (11,24), (10,20), (7,18), (5,10), (4,11), (2,11), (1,7), (0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s9
abbrev L11 : List (ℕ × ℕ) := []
abbrev I11 : List W := mkInpwA 2210 160 L11 (inpA 4094)
abbrev f11 (k : ℕ) (s : St) : Bool := !noptF 2210 160 2050 15 0 k s.ls s.pz s.ws
abbrev r11 : List St := (I11.sublists.filter (okRoot 15 0 0 3)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c11 : checkNodeS 2210 160 2050 15 0 0 3 L11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o11 : r11.all (f11 3) = true := by decide +kernel
lemma s11 : SubRefuteFrom 2210 (inpA 4094) 3 := prove_submatAS c11 ball_nil o11
abbrev L12 : List (ℕ × ℕ) := [(2210,4)]
abbrev I12 : List W := mkInpwA 8915106 160 L12 (inpA 4094)
abbrev f12 (k : ℕ) (s : St) : Bool := !noptF 8915106 160 8914946 255 32 k s.ls s.pz s.ws
abbrev r12 : List St := (I12.sublists.filter (okRoot 255 32 32 4)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c12 : checkNodeS 8915106 160 8914946 255 32 32 4 L12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o12 : r12.all (f12 4) = true := by decide +kernel
lemma s12 : SubRefuteFrom 8915106 (inpA 4094) 4 := prove_submatAS c12 (bc s11 ball_nil) o12
lemma s13 : SubRefuteFrom 603982116 (inpA 4094) 4 := transportA (M' := 8915106) (A' := inpA 4094) [(23,29), (19,26), (11,29), (8,26), (7,26), (1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12
abbrev L14 : List (ℕ × ℕ) := [(603982116,5)]
abbrev I14 : List W := mkInpwA 620759397 67108961 L14 (inpA 4094)
abbrev f14 (k : ℕ) (s : St) : Bool := !noptF 620759397 67108961 553650436 1048575 32 k s.ls s.pz s.ws
abbrev r14 : List St := (I14.sublists.filter (okRoot 1048575 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c14 : checkNodeS 620759397 67108961 553650436 1048575 32 32 5 L14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o14 : r14.all (f14 5) = true := by decide +kernel
lemma s14 : SubRefuteFrom 620759397 (inpA 4094) 5 := prove_submatAS c14 (bc s13 ball_nil) o14
lemma s15 : SubRefuteFrom 117440967 (inpA 4023) 5 := transportA (M' := 620759397) (A' := inpA 4094) [(25,29), (24,25), (8,25), (7,11), (6,7), (5,6), (2,24), (1,5), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s14
abbrev L16 : List (ℕ × ℕ) := [(117440967,6)]
abbrev I16 : List W := mkInpwA 119275975 67109057 L16 (inpA 4023)
abbrev f16 (k : ℕ) (s : St) : Bool := !noptF 119275975 67109057 52166918 4294967295 32 k s.ls s.pz s.ws
abbrev r16 : List St := (I16.sublists.filter (okRoot 4294967295 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c16 : checkNodeS 119275975 67109057 52166918 4294967295 32 32 6 L16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o16 : r16.all (f16 6) = true := by decide +kernel
lemma s16 : SubRefuteFrom 119275975 (inpA 4023) 6 := prove_submatAS c16 (bc s15 ball_nil) o16
lemma s17 : SubRefuteFrom 374957440 (inpA 3959) 6 := transportA (M' := 119275975) (A' := inpA 4023) [(25,28), (24,25), (19,22), (18,19), (13,16), (10,13), (7,10), (6,7), (2,14), (1,16), (0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s16
abbrev L18 : List (ℕ × ℕ) := [(2210,4)]
abbrev I18 : List W := mkInpwA 141474 139424 L18 (inpA 4094)
abbrev f18 (k : ℕ) (s : St) : Bool := !noptF 141474 139424 2050 255 32 k s.ls s.pz s.ws
abbrev r18 : List St := (I18.sublists.filter (okRoot 255 32 32 4)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c18 : checkNodeS 141474 139424 2050 255 32 32 4 L18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o18 : r18.all (f18 4) = true := by decide +kernel
lemma s18 : SubRefuteFrom 141474 (inpA 4094) 4 := prove_submatAS c18 (bc s11 ball_nil) o18
abbrev L19 : List (ℕ × ℕ) := [(141474,5)]
abbrev I19 : List W := mkInpwA 208050 140448 L19 (inpA 4094)
abbrev f19 (k : ℕ) (s : St) : Bool := !noptF 208050 140448 67602 1048575 32 k s.ls s.pz s.ws
abbrev r19 : List St := (I19.sublists.filter (okRoot 1048575 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c19 : checkNodeS 208050 140448 67602 1048575 32 32 5 L19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o19 : r19.all (f19 5) = true := by decide +kernel
lemma s19 : SubRefuteFrom 208050 (inpA 4094) 5 := prove_submatAS c19 (bc s18 ball_nil) o19
lemma s20 : SubRefuteFrom 7633633728 (inpA 3959) 5 := transportA (M' := 208050) (A' := inpA 4094) [(31,32), (25,26), (24,32), (17,31), (16,24), (13,30), (11,25), (10,26), (8,25), (7,32), (6,31), (5,7), (4,25), (1,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s19
abbrev L21 : List (ℕ × ℕ) := [(7633633728,6)]
abbrev I21 : List W := mkInpwA 7635468736 5435818176 L21 (inpA 3959)
abbrev f21 (k : ℕ) (s : St) : Bool := !noptF 7635468736 5435818176 2199650560 34359738367 32 k s.ls s.pz s.ws
abbrev r21 : List St := (I21.sublists.filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c21 : checkNodeS 7635468736 5435818176 2199650560 34359738367 32 32 6 L21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o21 : r21.all (f21 6) = true := by decide +kernel
lemma s21 : SubRefuteFrom 7635468736 (inpA 3959) 6 := prove_submatAS c21 (bc s20 ball_nil) o21
lemma s22 : SubRefuteFrom 7635496960 (inpA 3959) 6 := transportA (M' := 7635468736) (A' := inpA 3959) [(8,14), (7,13), (6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s21
lemma s23 : SubRefuteFrom 23628178816 (inpA 3959) 6 := transportA (M' := 119275975) (A' := inpA 4023) [(32,34), (26,32), (25,34), (24,31), (19,22), (18,19), (13,16), (10,13), (7,10), (6,7), (2,14), (1,16), (0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s16
abbrev L24 : List (ℕ × ℕ) := [(374957440,7),(7635468736,7),(7635496960,7),(23628178816,7)]
abbrev I24 : List W := mkInpwA 25088062912 5435831488 L24 (inpA 3959)
abbrev f24 (k : ℕ) (s : St) : Bool := !noptF 25088062912 5435831488 19652231424 0xffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev r24 : List St := (I24.sublists.filter (okRoot 0xffffffffffffffffffffffff 8521760 9054370 9)).map (fun l => ⟨0, Nat.sub 9054370 (sumC l), l⟩)
lemma c24 : checkNodeS 25088062912 5435831488 19652231424 0xffffffffffffffffffffffff 8521760 9054370 9 L24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o24 : r24.all (f24 9) = true := by decide +kernel
lemma s24 : SubRefuteFrom 25088062912 (inpA 3959) 9 := prove_submatAS c24 (bc s17 (bc s21 (bc s22 (bc s23 ball_nil)))) o24
lemma s25 : SubRefuteFrom 42540625959 (inpA 2039) 9 := transportA (M' := 25088062912) (A' := inpA 3959) [(34,35), (31,35), (28,29), (25,29), (22,23), (19,23), (16,17), (10,13), (8,14), (7,17), (6,12), (5,10), (2,8), (1,7), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s24
lemma s26 : SubRefuteFrom 749734700 (inpA 2039) 6 := transportA (M' := 238551950) (A' := inpA 3959) [(25,29), (19,23), (7,11), (5,11), (3,9), (2,8), (1,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s3
lemma s27 : SubRefuteFrom 749914880 (inpA 2039) 6 := transportA (M' := 238551950) (A' := inpA 3959) [(25,29), (19,23), (9,15), (8,14), (7,17), (3,9), (2,8), (1,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s3
abbrev L28 : List (ℕ × ℕ) := []
abbrev I28 : List W := mkInpwA 7633633728 5435818176 L28 (inpA 3965)
abbrev f28 (k : ℕ) (s : St) : Bool := !noptF 7633633728 5435818176 2197815552 1048575 0 k s.ls s.pz s.ws
abbrev r28 : List St := (I28.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c28 : checkNodeS 7633633728 5435818176 2197815552 1048575 0 0 6 L28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o28 : r28.all (f28 6) = true := by decide +kernel
lemma s28 : SubRefuteFrom 7633633728 (inpA 3965) 6 := prove_submatAS c28 ball_nil o28
abbrev L29 : List (ℕ × ℕ) := []
abbrev I29 : List W := mkInpwA 83886085 67108865 L29 (inpA 4030)
abbrev f29 (k : ℕ) (s : St) : Bool := !noptF 83886085 67108865 16777220 15 0 k s.ls s.pz s.ws
abbrev r29 : List St := (I29.sublists.filter (okRoot 15 0 0 3)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c29 : checkNodeS 83886085 67108865 16777220 15 0 0 3 L29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o29 : r29.all (f29 3) = true := by decide +kernel
lemma s29 : SubRefuteFrom 83886085 (inpA 4030) 3 := prove_submatAS c29 ball_nil o29
abbrev L30 : List (ℕ × ℕ) := [(83886085,4)]
abbrev I30 : List W := mkInpwA 117440519 67108865 L30 (inpA 4030)
abbrev f30 (k : ℕ) (s : St) : Bool := !noptF 117440519 67108865 50331654 255 32 k s.ls s.pz s.ws
abbrev r30 : List St := (I30.sublists.filter (okRoot 255 32 32 4)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c30 : checkNodeS 117440519 67108865 50331654 255 32 32 4 L30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o30 : r30.all (f30 4) = true := by decide +kernel
lemma s30 : SubRefuteFrom 117440519 (inpA 4030) 4 := prove_submatAS c30 (bc s29 ball_nil) o30
lemma s31 : SubRefuteFrom 100663686 (inpA 3965) 4 := transportA (M' := 117440519) (A' := inpA 4030) [(8,24), (2,25), (0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s30
lemma s32 : SubRefuteFrom 6442451334 (inpA 3965) 4 := transportA (M' := 117440519) (A' := inpA 4030) [(26,32), (25,31), (8,24), (2,31), (0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s30
abbrev L33 : List (ℕ × ℕ) := [(7633633728,7),(100663686,5),(6442451334,5)]
abbrev I33 : List W := mkInpwA 7633633735 5435818177 L33 (inpA 3965)
abbrev f33 (k : ℕ) (s : St) : Bool := !noptF 7633633735 5435818177 2197815558 68719476735 133152 k s.ls s.pz s.ws
abbrev r33 : List St := (I33.sublists.filter (okRoot 68719476735 133152 145633 8)).map (fun l => ⟨0, Nat.sub 145633 (sumC l), l⟩)
lemma c33 : checkNodeS 7633633735 5435818177 2197815558 68719476735 133152 145633 8 L33 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o33 : r33.all (f33 8) = true := by decide +kernel
lemma s33 : SubRefuteFrom 7633633735 (inpA 3965) 8 := prove_submatAS c33 (bc s28 (bc s31 (bc s32 ball_nil))) o33
lemma s34 : SubRefuteFrom 40349358400 (inpA 2043) 8 := transportA (M' := 7633633735) (A' := inpA 3965) [(31,35), (25,29), (11,12), (8,14), (7,17), (6,12), (2,8), (1,11), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s33
lemma s35 : SubRefuteFrom 872418612 (inpA 2045) 7 := transportA (M' := 637536678) (A' := inpA 3966) [(28,29), (25,29), (7,10), (5,10), (4,11), (2,8), (1,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s36 : SubRefuteFrom 40349206885 (inpA 2046) 8 := transportA (M' := 7633633735) (A' := inpA 3965) [(31,35), (25,29), (7,11), (5,11), (2,8), (1,11), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s33
abbrev L37 : List (ℕ × ℕ) := []
abbrev I37 : List W := mkInpwA 40349204517 5435818017 L37 (inpA 4094)
abbrev f37 (k : ℕ) (s : St) : Bool := !noptF 40349204517 5435818017 34913386500 1048575 0 k s.ls s.pz s.ws
abbrev r37 : List St := (I37.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c37 : checkNodeS 40349204517 5435818017 34913386500 1048575 0 0 6 L37 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o37 : r37.all (f37 6) = true := by decide +kernel
lemma s37 : SubRefuteFrom 40349204517 (inpA 4094) 6 := prove_submatAS c37 ball_nil o37
lemma s38 : SubRefuteFrom 208050 (inpA 2047) 6 := transportA (M' := 40349204517) (A' := inpA 4094) [(24,32), (17,35), (16,32), (13,30), (11,29), (10,26), (7,24), (4,11), (2,11), (1,17), (0,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s37
abbrev L39 : List (ℕ × ℕ) := []
abbrev I39 : List W := mkInpwA 647498150 67109024 L39 (inpA 3967)
abbrev f39 (k : ℕ) (s : St) : Bool := !noptF 647498150 67109024 580389126 134217727 0 k s.ls s.pz s.ws
abbrev r39 : List St := (I39.sublists.filter (okRoot 134217727 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c39 : checkNodeS 647498150 67109024 580389126 134217727 0 0 6 L39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o39 : r39.all (f39 6) = true := by decide +kernel
lemma s39 : SubRefuteFrom 647498150 (inpA 3967) 6 := prove_submatAS c39 ball_nil o39
lemma s40 : SubRefuteFrom 2730 (inpA 3967) 4 := transportA (M' := 141474) (A' := inpA 4094) [(9,17), (5,7), (3,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s18
lemma s41 : SubRefuteFrom 234881920 (inpA 3967) 4 := transportA (M' := 141474) (A' := inpA 4094) [(26,27), (17,26), (13,27), (11,25), (9,26), (8,25), (7,26), (5,7), (1,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s18
abbrev L42 : List (ℕ × ℕ) := [(647498150,7),(2730,5),(234881920,5)]
abbrev I42 : List W := mkInpwA 783813550 201327272 L42 (inpA 3967)
abbrev f42 (k : ℕ) (s : St) : Bool := !noptF 783813550 201327272 582486278 1152921504606846975 133152 k s.ls s.pz s.ws
abbrev r42 : List St := (I42.sublists.filter (okRoot 1152921504606846975 133152 145633 8)).map (fun l => ⟨0, Nat.sub 145633 (sumC l), l⟩)
lemma c42 : checkNodeS 783813550 201327272 582486278 1152921504606846975 133152 145633 8 L42 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o42 : r42.all (f42 8) = true := by decide +kernel
lemma s42 : SubRefuteFrom 783813550 (inpA 3967) 8 := prove_submatAS c42 (bc s39 (bc s40 (bc s41 ball_nil))) o42
lemma s43 : SubRefuteFrom 1022611200 (inpA 2047) 8 := transportA (M' := 783813550) (A' := inpA 3967) [(28,29), (25,29), (22,23), (19,23), (11,16), (10,11), (9,15), (8,14), (7,17), (5,10), (3,9), (2,8), (1,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s42
lemma s44 : SubRefuteFrom 49404185518 (inpA 2047) 8 := transportA (M' := 783813550) (A' := inpA 3967) [(29,35), (27,33), (26,32), (25,31), (20,23), (19,23), (11,31), (9,33), (8,35), (7,32), (5,32), (3,33), (2,31), (1,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s42
lemma s45 : SubRefuteFrom 56922430784 (inpA 2047) 8 := transportA (M' := 783813550) (A' := inpA 3967) [(34,35), (30,35), (29,34), (27,30), (26,32), (25,35), (22,23), (21,23), (19,23), (18,19), (16,17), (12,16), (11,16), (10,14), (9,12), (8,14), (7,17), (6,11), (5,10), (3,6), (2,8), (1,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s42
lemma s46 : SubRefuteFrom 7633633728 (inpA 3967) 5 := transportA (M' := 208050) (A' := inpA 4094) [(31,32), (25,26), (24,32), (17,31), (16,24), (13,30), (11,25), (10,26), (8,25), (7,32), (6,31), (5,7), (4,25), (1,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s19
abbrev L47 : List (ℕ × ℕ) := [(7633633728,6)]
abbrev I47 : List W := mkInpwA 7633662400 5435830464 L47 (inpA 3967)
abbrev f47 (k : ℕ) (s : St) : Bool := !noptF 7633662400 5435830464 2197831936 34359738367 32 k s.ls s.pz s.ws
abbrev r47 : List St := (I47.sublists.filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c47 : checkNodeS 7633662400 5435830464 2197831936 34359738367 32 32 6 L47 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o47 : r47.all (f47 6) = true := by decide +kernel
lemma s47 : SubRefuteFrom 7633662400 (inpA 3967) 6 := prove_submatAS c47 (bc s46 ball_nil) o47
lemma s48 : SubRefuteFrom 369190272 (inpA 3967) 5 := transportA (M' := 620759397) (A' := inpA 4094) [(28,29), (25,28), (24,28), (14,25), (11,16), (10,25), (8,28), (6,10), (5,13), (2,25), (0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s14
abbrev L49 : List (ℕ × ℕ) := [(369190272,6)]
abbrev I49 : List W := mkInpwA 23991510400 4362085504 L49 (inpA 3967)
abbrev f49 (k : ℕ) (s : St) : Bool := !noptF 23991510400 4362085504 19629424896 34359738367 32 k s.ls s.pz s.ws
abbrev r49 : List St := (I49.sublists.filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c49 : checkNodeS 23991510400 4362085504 19629424896 34359738367 32 32 6 L49 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o49 : r49.all (f49 6) = true := by decide +kernel
lemma s49 : SubRefuteFrom 23991510400 (inpA 3967) 6 := prove_submatAS c49 (bc s48 ball_nil) o49
abbrev L50 : List (ℕ × ℕ) := [(208050,6)]
abbrev I50 : List W := mkInpwA 13315250 140448 L50 (inpA 4094)
abbrev f50 (k : ℕ) (s : St) : Bool := !noptF 13315250 140448 13174802 34359738367 32 k s.ls s.pz s.ws
abbrev r50 : List St := (I50.sublists.filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c50 : checkNodeS 13315250 140448 13174802 34359738367 32 32 6 L50 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o50 : r50.all (f50 6) = true := by decide +kernel
lemma s50 : SubRefuteFrom 13315250 (inpA 4094) 6 := prove_submatAS c50 (bc s19 ball_nil) o50
lemma s51 : SubRefuteFrom 25082032128 (inpA 3967) 6 := transportA (M' := 13315250) (A' := inpA 4094) [(31,34), (30,31), (28,32), (25,32), (24,30), (23,24), (22,28), (19,34), (17,31), (16,24), (14,25), (13,30), (12,31), (11,14), (10,26), (7,32), (5,13), (4,25), (1,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s50
lemma s52 : SubRefuteFrom 7516193216 (inpA 3967) 4 := transportA (M' := 141474) (A' := inpA 4094) [(31,32), (30,32), (17,31), (13,30), (11,32), (8,32), (7,32), (6,31), (5,7), (1,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s18
lemma s53 : SubRefuteFrom 23622410240 (inpA 3967) 4 := transportA (M' := 8915106) (A' := inpA 4094) [(32,34), (23,32), (19,34), (16,32), (14,31), (13,31), (11,14), (7,32), (5,13), (1,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12
abbrev L54 : List (ℕ × ℕ) := [(7633662400,7),(23991510400,7),(25082032128,7),(369190272,6),(7633633728,6),(7516193216,5),(23622410240,5)]
abbrev I54 : List W := mkInpwA 25082033600 5435831488 L54 (inpA 3967)
abbrev f54 (k : ℕ) (s : St) : Bool := !noptF 25082033600 5435831488 19646202112 18446744073709551615 2233928386592 k s.ls s.pz s.ws
abbrev r54 : List St := (I54.sublists.filter (okRoot 18446744073709551615 2233928386592 2443342125153 8)).map (fun l => ⟨0, Nat.sub 2443342125153 (sumC l), l⟩)
lemma c54 : checkNodeS 25082033600 5435831488 19646202112 18446744073709551615 2233928386592 2443342125153 8 L54 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o54 : r54.all (f54 8) = true := by decide +kernel
lemma s54 : SubRefuteFrom 25082033600 (inpA 3967) 8 := prove_submatAS c54 (bc s47 (bc s49 (bc s51 (bc s48 (bc s46 (bc s52 (bc s53 ball_nil))))))) o54
lemma s55 : SubRefuteFrom 42530402343 (inpA 2047) 8 := transportA (M' := 25082033600) (A' := inpA 3967) [(34,35), (31,35), (28,29), (25,29), (16,17), (10,13), (8,14), (7,17), (6,12), (5,10), (2,8), (1,7), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s54
lemma s56 : SubRefuteFrom 570427554 (inpA 4094) 4 := transportA (M' := 8915106) (A' := inpA 4094) [(23,29), (19,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12
abbrev L57 : List (ℕ × ℕ) := [(570427554,5)]
abbrev I57 : List W := mkInpwA 637536678 67109024 L57 (inpA 4094)
abbrev f57 (k : ℕ) (s : St) : Bool := !noptF 637536678 67109024 570427654 262143 32 k s.ls s.pz s.ws
abbrev r57 : List St := (I57.sublists.filter (okRoot 262143 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c57 : checkNodeS 637536678 67109024 570427654 262143 32 32 5 L57 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o57 : r57.all (f57 5) = true := by decide +kernel
lemma s57 : SubRefuteFrom 637536678 (inpA 4094) 5 := prove_submatAS c57 (bc s56 ball_nil) o57
abbrev L58 : List (ℕ × ℕ) := [(637536678,6)]
abbrev I58 : List W := mkInpwA 637692326 67248288 L58 (inpA 4094)
abbrev f58 (k : ℕ) (s : St) : Bool := !noptF 637692326 67248288 570444038 34359738367 32 k s.ls s.pz s.ws
abbrev r58 : List St := (I58.sublists.filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c58 : checkNodeS 637692326 67248288 570444038 34359738367 32 32 6 L58 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o58 : r58.all (f58 6) = true := by decide +kernel
lemma s58 : SubRefuteFrom 637692326 (inpA 4094) 6 := prove_submatAS c58 (bc s57 ball_nil) o58
lemma s59 : SubRefuteFrom 654313959 (inpA 3967) 6 := transportA (M' := 637692326) (A' := inpA 4094) [(17,24), (14,24), (8,29), (6,14), (5,7), (2,25), (0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s58
abbrev L60 : List (ℕ × ℕ) := [(7633633728,6)]
abbrev I60 : List W := mkInpwA 7633633735 5435818177 L60 (inpA 3967)
abbrev f60 (k : ℕ) (s : St) : Bool := !noptF 7633633735 5435818177 2197815558 68719476735 32 k s.ls s.pz s.ws
abbrev r60 : List St := (I60.sublists.filter (okRoot 68719476735 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c60 : checkNodeS 7633633735 5435818177 2197815558 68719476735 32 32 6 L60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o60 : r60.all (f60 6) = true := by decide +kernel
lemma s60 : SubRefuteFrom 7633633735 (inpA 3967) 6 := prove_submatAS c60 (bc s46 ball_nil) o60
abbrev L61 : List (ℕ × ℕ) := [(637536678,6)]
abbrev I61 : List W := mkInpwA 905973174 67110048 L61 (inpA 4094)
abbrev f61 (k : ℕ) (s : St) : Bool := !noptF 905973174 67110048 838863126 4294967295 32 k s.ls s.pz s.ws
abbrev r61 : List St := (I61.sublists.filter (okRoot 4294967295 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c61 : checkNodeS 905973174 67110048 838863126 4294967295 32 32 6 L61 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o61 : r61.all (f61 6) = true := by decide +kernel
lemma s61 : SubRefuteFrom 905973174 (inpA 4094) 6 := prove_submatAS c61 (bc s57 ball_nil) o61
lemma s62 : SubRefuteFrom 41439725990 (inpA 3967) 6 := transportA (M' := 905973174) (A' := inpA 4094) [(28,35), (25,29), (11,25), (10,32), (8,25), (7,26), (5,7), (4,31), (2,25), (1,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s61
abbrev L63 : List (ℕ × ℕ) := [(141474,5)]
abbrev I63 : List W := mkInpwA 9054370 139424 L63 (inpA 4094)
abbrev f63 (k : ℕ) (s : St) : Bool := !noptF 9054370 139424 8914946 65535 32 k s.ls s.pz s.ws
abbrev r63 : List St := (I63.sublists.filter (okRoot 65535 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c63 : checkNodeS 9054370 139424 8914946 65535 32 32 5 L63 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o63 : r63.all (f63 5) = true := by decide +kernel
lemma s63 : SubRefuteFrom 9054370 (inpA 4094) 5 := prove_submatAS c63 (bc s18 ball_nil) o63
lemma s64 : SubRefuteFrom 2990 (inpA 3967) 5 := transportA (M' := 9054370) (A' := inpA 4094) [(19,23), (17,23), (13,17), (9,23), (8,19), (5,7), (3,17), (2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s63
abbrev L65 : List (ℕ × ℕ) := [(2990,6)]
abbrev I65 : List W := mkInpwA 771754926 201327272 L65 (inpA 3967)
abbrev f65 (k : ℕ) (s : St) : Bool := !noptF 771754926 201327272 570427654 68719476735 32 k s.ls s.pz s.ws
abbrev r65 : List St := (I65.sublists.filter (okRoot 68719476735 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c65 : checkNodeS 771754926 201327272 570427654 68719476735 32 32 6 L65 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o65 : r65.all (f65 6) = true := by decide +kernel
lemma s65 : SubRefuteFrom 771754926 (inpA 3967) 6 := prove_submatAS c65 (bc s64 ball_nil) o65
lemma s66 : SubRefuteFrom 41875933671 (inpA 3967) 6 := transportA (M' := 771754926) (A' := inpA 3967) [(31,32), (30,31), (29,35), (27,30), (26,32), (25,31), (6,9), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s65
abbrev L67 : List (ℕ × ℕ) := []
abbrev I67 : List W := mkInpwA 9177315 225 L67 (inpA 4087)
abbrev f67 (k : ℕ) (s : St) : Bool := !noptF 9177315 225 9177090 1048575 0 k s.ls s.pz s.ws
abbrev r67 : List St := (I67.sublists.filter (okRoot 1048575 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c67 : checkNodeS 9177315 225 9177090 1048575 0 0 4 L67 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o67 : r67.all (f67 4) = true := by decide +kernel
lemma s67 : SubRefuteFrom 9177315 (inpA 4087) 4 := prove_submatAS c67 ball_nil o67
lemma s68 : SubRefuteFrom 13315200 (inpA 4087) 4 := transportA (M' := 9177315) (A' := inpA 4087) [(22,23), (19,23), (18,19), (16,17), (13,16), (11,16), (10,17), (7,17), (6,13), (5,10), (1,11), (0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s67
abbrev L69 : List (ℕ × ℕ) := [(13315200,5)]
abbrev I69 : List W := mkInpwA 13315250 140448 L69 (inpA 4087)
abbrev f69 (k : ℕ) (s : St) : Bool := !noptF 13315250 140448 13174802 34359738367 32 k s.ls s.pz s.ws
abbrev r69 : List St := (I69.sublists.filter (okRoot 34359738367 32 33 6)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
lemma c69 : checkNodeS 13315250 140448 13174802 34359738367 32 33 6 L69 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o69 : r69.all (f69 6) = true := by decide +kernel
lemma s69 : SubRefuteFrom 13315250 (inpA 4087) 6 := prove_submatAS c69 (bc s68 ball_nil) o69
lemma s70 : SubRefuteFrom 42530242599 (inpA 3967) 6 := transportA (M' := 13315250) (A' := inpA 4087) [(29,30), (26,30), (25,32), (24,26), (23,35), (22,25), (19,31), (17,29), (16,24), (13,30), (11,32), (10,26), (7,32), (4,29), (2,7), (1,35), (0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s69
lemma s71 : SubRefuteFrom 42530245056 (inpA 3967) 6 := transportA (M' := 13315250) (A' := inpA 4094) [(31,35), (30,31), (29,32), (26,30), (25,26), (24,32), (23,25), (22,29), (19,35), (17,31), (16,24), (13,30), (11,25), (10,26), (8,25), (7,32), (6,31), (5,7), (4,25), (1,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s50
lemma s72 : SubRefuteFrom 2275 (inpA 3967) 4 := transportA (M' := 141474) (A' := inpA 4094) [(6,17), (5,7), (0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s18
abbrev L73 : List (ℕ × ℕ) := [(654313959,7),(7633633735,7),(41439725990,7),(41875933671,7),(42530242599,7),(42530245056,7),(2275,5)]
abbrev I73 : List W := mkInpwA 42530245095 5435818209 L73 (inpA 3967)
abbrev f73 (k : ℕ) (s : St) : Bool := !noptF 42530245095 5435818209 37094426886 9223372036854775807 2233928386592 k s.ls s.pz s.ws
abbrev r73 : List St := (I73.sublists.filter (okRoot 9223372036854775807 2233928386592 2441177602145 8)).map (fun l => ⟨0, Nat.sub 2441177602145 (sumC l), l⟩)
lemma c73 : checkNodeS 42530245095 5435818209 37094426886 9223372036854775807 2233928386592 2441177602145 8 L73 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o73 : r73.all (f73 8) = true := by decide +kernel
lemma s73 : SubRefuteFrom 42530245095 (inpA 3967) 8 := prove_submatAS c73 (bc s59 (bc s60 (bc s62 (bc s66 (bc s70 (bc s71 (bc s72 ball_nil))))))) o73
lemma s74 : SubRefuteFrom 57797512565 (inpA 2047) 8 := transportA (M' := 42530245095) (A' := inpA 3967) [(34,35), (31,35), (28,29), (25,29), (7,10), (5,10), (4,11), (2,8), (1,11), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s73
lemma s75 : SubRefuteFrom 55834578228 (inpA 3039) 7 := transportA (M' := 637536678) (A' := inpA 3966) [(32,34), (29,35), (26,32), (25,34), (8,11), (7,10), (5,32), (4,34), (2,35), (1,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s76 : SubRefuteFrom 872418612 (inpA 3055) 7 := transportA (M' := 637536678) (A' := inpA 3966) [(25,28), (8,11), (7,10), (5,26), (4,28), (2,29), (1,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s77 : SubRefuteFrom 1022365500 (inpA 3063) 8 := transportA (M' := 783813550) (A' := inpA 3959) [(25,28), (19,22), (7,10), (1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
lemma s78 : SubRefuteFrom 1022611200 (inpA 3063) 8 := transportA (M' := 783813550) (A' := inpA 3959) [(25,28), (19,22), (16,17), (10,16), (7,10), (5,17), (3,15), (2,14), (1,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
lemma s79 : SubRefuteFrom 477103900 (inpA 3063) 6 := transportA (M' := 238551950) (A' := inpA 3959) [(25,28), (19,22), (7,10), (1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s3
lemma s80 : SubRefuteFrom 477218560 (inpA 3063) 6 := transportA (M' := 238551950) (A' := inpA 3959) [(25,28), (19,22), (10,16), (7,10), (3,15), (2,14), (1,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s3
abbrev L81 : List (ℕ × ℕ) := []
abbrev I81 : List W := mkInpwA 460173339 134262793 L81 (inpA 3959)
abbrev f81 (k : ℕ) (s : St) : Bool := !noptF 460173339 134262793 325910546 1152921504606846975 0 k s.ls s.pz s.ws
abbrev r81 : List St := (I81.sublists.filter (okRoot 1152921504606846975 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c81 : checkNodeS 460173339 134262793 325910546 1152921504606846975 0 0 6 L81 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o81 : r81.all (f81 6) = true := by decide +kernel
lemma s81 : SubRefuteFrom 460173339 (inpA 3959) 6 := prove_submatAS c81 ball_nil o81
lemma s82 : SubRefuteFrom 7989150 (inpA 3063) 6 := transportA (M' := 460173339) (A' := inpA 3959) [(27,28), (25,27), (24,28), (22,28), (20,28), (19,22), (18,19), (16,18), (15,24), (14,27), (13,25), (10,25), (9,24), (8,18), (7,12), (4,14), (3,15), (2,13), (1,16), (0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s81
lemma s83 : SubRefuteFrom 238551936 (inpA 4087) 4 := transportA (M' := 9177315) (A' := inpA 4087) [(26,27), (23,26), (21,27), (20,26), (19,20), (18,21), (11,25), (8,9), (7,26), (6,27), (5,7), (1,8), (0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s67
abbrev L84 : List (ℕ × ℕ) := [(238551936,5)]
abbrev I84 : List W := mkInpwA 238551950 201327240 L84 (inpA 4087)
abbrev f84 (k : ℕ) (s : St) : Bool := !noptF 238551950 201327240 37224710 34359738367 32 k s.ls s.pz s.ws
abbrev r84 : List St := (I84.sublists.filter (okRoot 34359738367 32 33 6)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
lemma c84 : checkNodeS 238551950 201327240 37224710 34359738367 32 33 6 L84 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o84 : r84.all (f84 6) = true := by decide +kernel
lemma s84 : SubRefuteFrom 238551950 (inpA 4087) 6 := prove_submatAS c84 (bc s83 ball_nil) o84
lemma s85 : SubRefuteFrom 238608398 (inpA 3063) 6 := transportA (M' := 238551950) (A' := inpA 4087) [(9,15), (8,14), (7,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
abbrev L86 : List (ℕ × ℕ) := [(477103900,7),(477218560,7),(7989150,7),(238608398,7)]
abbrev I86 : List W := mkInpwA 511305630 201369224 L86 (inpA 3063)
abbrev f86 (k : ℕ) (s : St) : Bool := !noptF 511305630 201369224 309936406 0xffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev r86 : List St := (I86.sublists.filter (okRoot 0xffffffffffffffffffffffff 8521760 9054370 9)).map (fun l => ⟨0, Nat.sub 9054370 (sumC l), l⟩)
lemma c86 : checkNodeS 511305630 201369224 309936406 0xffffffffffffffffffffffff 8521760 9054370 9 L86 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o86 : r86.all (f86 9) = true := by decide +kernel
lemma s86 : SubRefuteFrom 511305630 (inpA 3063) 9 := prove_submatAS c86 (bc s79 (bc s80 (bc s82 (bc s85 ball_nil)))) o86
abbrev L87 : List (ℕ × ℕ) := []
abbrev I87 : List W := mkInpwA 647498150 67109024 L87 (inpA 3959)
abbrev f87 (k : ℕ) (s : St) : Bool := !noptF 647498150 67109024 580389126 134217727 0 k s.ls s.pz s.ws
abbrev r87 : List St := (I87.sublists.filter (okRoot 134217727 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c87 : checkNodeS 647498150 67109024 580389126 134217727 0 0 6 L87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o87 : r87.all (f87 6) = true := by decide +kernel
lemma s87 : SubRefuteFrom 647498150 (inpA 3959) 6 := prove_submatAS c87 ball_nil o87
abbrev L88 : List (ℕ × ℕ) := [(647498150,7)]
abbrev I88 : List W := mkInpwA 664537575 67109089 L88 (inpA 3959)
abbrev f88 (k : ℕ) (s : St) : Bool := !noptF 664537575 67109089 597428486 36028797018963967 32 k s.ls s.pz s.ws
abbrev r88 : List St := (I88.sublists.filter (okRoot 36028797018963967 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c88 : checkNodeS 664537575 67109089 597428486 36028797018963967 32 32 7 L88 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o88 : r88.all (f88 7) = true := by decide +kernel
lemma s88 : SubRefuteFrom 664537575 (inpA 3959) 7 := prove_submatAS c88 (bc s87 ball_nil) o88
lemma s89 : SubRefuteFrom 920350080 (inpA 3063) 7 := transportA (M' := 664537575) (A' := inpA 3959) [(25,28), (24,25), (19,22), (18,19), (16,17), (13,16), (10,13), (7,10), (6,7), (5,17), (2,14), (1,16), (0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s88
lemma s90 : SubRefuteFrom 13315250 (inpA 3063) 6 := transportA (M' := 7635468736) (A' := inpA 3959) [(30,32), (26,31), (25,32), (24,32), (23,32), (22,31), (20,23), (19,22), (18,19), (17,30), (16,26), (13,25), (11,24), (10,20), (8,11), (7,10), (6,7), (5,18), (4,8), (1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s21
lemma s91 : SubRefuteFrom 886050100 (inpA 3063) 6 := transportA (M' := 647498150) (A' := inpA 3959) [(25,28), (19,22), (7,10), (1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s87
abbrev L92 : List (ℕ × ℕ) := [(920350080,8),(13315250,7),(886050100,7)]
abbrev I92 : List W := mkInpwA 920350134 67249312 L92 (inpA 3063)
abbrev f92 (k : ℕ) (s : St) : Bool := !noptF 920350134 67249312 853100822 0xfffffffffffffffffffff 133152 k s.ls s.pz s.ws
abbrev r92 : List St := (I92.sublists.filter (okRoot 0xfffffffffffffffffffff 133152 141473 9)).map (fun l => ⟨0, Nat.sub 141473 (sumC l), l⟩)
lemma c92 : checkNodeS 920350134 67249312 853100822 0xfffffffffffffffffffff 133152 141473 9 L92 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o92 : r92.all (f92 9) = true := by decide +kernel
lemma s92 : SubRefuteFrom 920350134 (inpA 3063) 9 := prove_submatAS c92 (bc s89 (bc s90 (bc s91 ball_nil))) o92
lemma s93 : SubRefuteFrom 954207800 (inpA 3063) 6 := transportA (M' := 238551950) (A' := inpA 3959) [(26,29), (25,28), (20,23), (19,22), (8,11), (7,10), (5,29), (4,28), (3,27), (2,29), (1,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s3
lemma s94 : SubRefuteFrom 954437120 (inpA 3063) 6 := transportA (M' := 238551950) (A' := inpA 3959) [(26,29), (25,28), (20,23), (19,22), (17,29), (16,28), (15,27), (11,29), (10,28), (8,11), (7,10), (3,27), (2,29), (1,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s3
abbrev L95 : List (ℕ × ℕ) := []
abbrev I95 : List W := mkInpwA 46903590955 9797894185 L95 (inpA 3959)
abbrev f95 (k : ℕ) (s : St) : Bool := !noptF 46903590955 9797894185 37105696770 1152921504606846975 0 k s.ls s.pz s.ws
abbrev r95 : List St := (I95.sublists.filter (okRoot 1152921504606846975 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c95 : checkNodeS 46903590955 9797894185 37105696770 1152921504606846975 0 0 6 L95 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o95 : r95.all (f95 6) = true := by decide +kernel
lemma s95 : SubRefuteFrom 46903590955 (inpA 3959) 6 := prove_submatAS c95 ball_nil o95
lemma s96 : SubRefuteFrom 988520506 (inpA 3063) 6 := transportA (M' := 46903590955) (A' := inpA 3959) [(33,35), (30,33), (29,35), (28,35), (25,28), (24,29), (23,33), (22,33), (19,22), (18,23), (17,31), (16,30), (15,24), (13,18), (5,13), (4,17), (3,15), (1,16), (0,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s95
abbrev L97 : List (ℕ × ℕ) := [(13315250,7),(954207800,7),(954437120,7),(988520506,7)]
abbrev I97 : List W := mkInpwA 988524218 134391464 L97 (inpA 3063)
abbrev f97 (k : ℕ) (s : St) : Bool := !noptF 988524218 134391464 854132754 0x7ffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev r97 : List St := (I97.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 8521760 9054370 9)).map (fun l => ⟨0, Nat.sub 9054370 (sumC l), l⟩)
lemma c97 : checkNodeS 988524218 134391464 854132754 0x7ffffffffffffffffffffffff 8521760 9054370 9 L97 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o97 : r97.all (f97 9) = true := by decide +kernel
lemma s97 : SubRefuteFrom 988524218 (inpA 3063) 9 := prove_submatAS c97 (bc s90 (bc s93 (bc s94 (bc s96 ball_nil)))) o97
abbrev L98 : List (ℕ × ℕ) := [(7635468736,7)]
abbrev I98 : List W := mkInpwA 42540468672 5435818176 L98 (inpA 3959)
abbrev f98 (k : ℕ) (s : St) : Bool := !noptF 42540468672 5435818176 37104650496 36028797018963967 32 k s.ls s.pz s.ws
abbrev r98 : List St := (I98.sublists.filter (okRoot 36028797018963967 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c98 : checkNodeS 42540468672 5435818176 37104650496 36028797018963967 32 32 7 L98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o98 : r98.all (f98 7) = true := by decide +kernel
lemma s98 : SubRefuteFrom 42540468672 (inpA 3959) 7 := prove_submatAS c98 (bc s21 ball_nil) o98
lemma s99 : SubRefuteFrom 14380470 (inpA 3063) 7 := transportA (M' := 42540468672) (A' := inpA 3959) [(30,35), (29,35), (25,26), (24,26), (22,35), (20,23), (19,22), (18,19), (17,32), (16,31), (14,30), (13,29), (10,26), (8,11), (7,10), (6,7), (5,25), (4,24), (2,18), (1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s98
abbrev L100 : List (ℕ × ℕ) := [(715655850,7)]
abbrev I100 : List W := mkInpwA 732695275 134218473 L100 (inpA 3959)
abbrev f100 (k : ℕ) (s : St) : Bool := !noptF 732695275 134218473 598476802 9223372036854775807 32 k s.ls s.pz s.ws
abbrev r100 : List St := (I100.sublists.filter (okRoot 9223372036854775807 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c100 : checkNodeS 732695275 134218473 598476802 9223372036854775807 32 32 7 L100 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o100 : r100.all (f100 7) = true := by decide +kernel
lemma s100 : SubRefuteFrom 732695275 (inpA 3959) 7 := prove_submatAS c100 (bc s4 ball_nil) o100
lemma s101 : SubRefuteFrom 988524160 (inpA 3063) 7 := transportA (M' := 732695275) (A' := inpA 3959) [(25,28), (24,25), (19,22), (18,19), (16,17), (13,16), (10,13), (7,10), (6,7), (5,17), (3,15), (1,16), (0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s100
abbrev L102 : List (ℕ × ℕ) := [(238551950,7)]
abbrev I102 : List W := mkInpwA 255591375 201327305 L102 (inpA 4087)
abbrev f102 (k : ℕ) (s : St) : Bool := !noptF 255591375 201327305 54264070 9223372036854775807 32 k s.ls s.pz s.ws
abbrev r102 : List St := (I102.sublists.filter (okRoot 9223372036854775807 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c102 : checkNodeS 255591375 201327305 54264070 9223372036854775807 32 32 7 L102 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o102 : r102.all (f102 7) = true := by decide +kernel
lemma s102 : SubRefuteFrom 255591375 (inpA 4087) 7 := prove_submatAS c102 (bc s84 ball_nil) o102
lemma s103 : SubRefuteFrom 783999022 (inpA 3063) 7 := transportA (M' := 255591375) (A' := inpA 4087) [(24,29), (18,23), (15,17), (14,17), (13,17), (9,15), (8,14), (7,13), (6,17), (0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s102
abbrev L104 : List (ℕ × ℕ) := [(1022365500,9),(1022611200,9),(511305630,10),(920350134,10),(988524218,10),(14380470,8),(988524160,8),(783999022,8)]
abbrev I104 : List W := mkInpwA 1056698302 201500328 L104 (inpA 3063)
abbrev f104 (k : ℕ) (s : St) : Bool := !noptF 1056698302 201500328 855197974 0x3fffffffffffffffffffffffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev r104 : List St := (I104.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 142971416741920 156374952974498 11)).map (fun l => ⟨0, Nat.sub 156374952974498 (sumC l), l⟩)
lemma c104 : checkNodeS 1056698302 201500328 855197974 0x3fffffffffffffffffffffffffffffffffffff 142971416741920 156374952974498 11 L104 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o104 : r104.all (f104 11) = true := by decide +kernel
lemma s104 : SubRefuteFrom 1056698302 (inpA 3063) 11 := prove_submatAS c104 (bc s77 (bc s78 (bc s86 (bc s92 (bc s97 (bc s99 (bc s101 (bc s103 ball_nil)))))))) o104
lemma s105 : SubRefuteFrom 59070447095 (inpA 3063) 11 := transportA (M' := 1056698302) (A' := inpA 3063) [(31,32), (30,31), (29,35), (28,34), (27,30), (26,32), (25,31), (18,21), (12,15), (6,9), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s104
lemma s106 : SubRefuteFrom 872631552 (inpA 3067) 7 := transportA (M' := 637536678) (A' := inpA 3966) [(25,28), (16,17), (10,16), (7,10), (5,17), (2,14), (1,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s107 : SubRefuteFrom 22900901205 (inpA 3069) 8 := transportA (M' := 7633633735) (A' := inpA 3965) [(31,34), (25,28), (7,10), (1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s33
lemma s108 : SubRefuteFrom 872418612 (inpA 3070) 7 := transportA (M' := 637536678) (A' := inpA 3966) [(25,28), (7,10), (1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s109 : SubRefuteFrom 1022611200 (inpA 3071) 8 := transportA (M' := 783813550) (A' := inpA 3967) [(25,28), (19,22), (16,17), (10,16), (7,10), (5,17), (3,15), (2,14), (1,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s42
lemma s110 : SubRefuteFrom 56922213749 (inpA 3071) 8 := transportA (M' := 783813550) (A' := inpA 3967) [(30,34), (29,35), (27,30), (26,32), (25,34), (21,22), (19,22), (18,19), (9,10), (7,10), (6,7), (3,4), (1,4), (0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s42
abbrev L111 : List (ℕ × ℕ) := []
abbrev I111 : List W := mkInpwA 117440967 67109057 L111 (inpA 4094)
abbrev f111 (k : ℕ) (s : St) : Bool := !noptF 117440967 67109057 50331910 1048575 0 k s.ls s.pz s.ws
abbrev r111 : List St := (I111.sublists.filter (okRoot 1048575 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c111 : checkNodeS 117440967 67109057 50331910 1048575 0 0 5 L111 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o111 : r111.all (f111 5) = true := by decide +kernel
lemma s111 : SubRefuteFrom 117440967 (inpA 4094) 5 := prove_submatAS c111 ball_nil o111
abbrev L112 : List (ℕ × ℕ) := [(117440967,6)]
abbrev I112 : List W := mkInpwA 117469639 67121345 L112 (inpA 4094)
abbrev f112 (k : ℕ) (s : St) : Bool := !noptF 117469639 67121345 50348294 68719476735 32 k s.ls s.pz s.ws
abbrev r112 : List St := (I112.sublists.filter (okRoot 68719476735 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c112 : checkNodeS 117469639 67121345 50348294 68719476735 32 32 6 L112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o112 : r112.all (f112 6) = true := by decide +kernel
lemma s112 : SubRefuteFrom 117469639 (inpA 4094) 6 := prove_submatAS c112 (bc s111 ball_nil) o112
lemma s113 : SubRefuteFrom 654471207 (inpA 3967) 6 := transportA (M' := 117469639) (A' := inpA 4094) [(24,29), (14,29), (13,17), (12,17), (8,24), (7,13), (6,12), (5,6), (2,25), (0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s112
lemma s114 : SubRefuteFrom 7633661959 (inpA 3967) 6 := transportA (M' := 7633633735) (A' := inpA 3967) [(8,14), (7,13), (6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s60
lemma s115 : SubRefuteFrom 637689894 (inpA 3967) 5 := transportA (M' := 117440967) (A' := inpA 4094) [(24,29), (17,29), (14,17), (13,17), (8,29), (7,13), (6,17), (5,13), (2,25), (0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s111
abbrev L116 : List (ℕ × ℕ) := [(637689894,6)]
abbrev I116 : List W := mkInpwA 41439879206 4362215456 L116 (inpA 3967)
abbrev f116 (k : ℕ) (s : St) : Bool := !noptF 41439879206 4362215456 37077663750 34359738367 32 k s.ls s.pz s.ws
abbrev r116 : List St := (I116.sublists.filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c116 : checkNodeS 41439879206 4362215456 37077663750 34359738367 32 32 6 L116 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o116 : r116.all (f116 6) = true := by decide +kernel
lemma s116 : SubRefuteFrom 41439879206 (inpA 3967) 6 := prove_submatAS c116 (bc s115 ball_nil) o116
abbrev L117 : List (ℕ × ℕ) := []
abbrev I117 : List W := mkInpwA 251659215 201327305 L117 (inpA 3967)
abbrev f117 (k : ℕ) (s : St) : Bool := !noptF 251659215 201327305 50331910 34359738367 0 k s.ls s.pz s.ws
abbrev r117 : List St := (I117.sublists.filter (okRoot 34359738367 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c117 : checkNodeS 251659215 201327305 50331910 34359738367 0 0 6 L117 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o117 : r117.all (f117 6) = true := by decide +kernel
lemma s117 : SubRefuteFrom 251659215 (inpA 3967) 6 := prove_submatAS c117 ball_nil o117
lemma s118 : SubRefuteFrom 41876090919 (inpA 3967) 6 := transportA (M' := 251659215) (A' := inpA 3967) [(30,35), (27,30), (26,32), (25,31), (24,35), (12,17), (9,12), (8,14), (7,13), (6,17), (3,5), (0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s117
lemma s119 : SubRefuteFrom 7633661952 (inpA 3967) 5 := transportA (M' := 208050) (A' := inpA 4094) [(31,32), (30,32), (25,32), (24,30), (17,31), (16,24), (14,25), (13,30), (12,31), (11,14), (10,26), (7,32), (5,13), (4,25), (1,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s19
abbrev L120 : List (ℕ × ℕ) := [(654471207,7),(7633661959,7),(41439879206,7),(41876090919,7),(42530242599,7),(7633661952,6)]
abbrev I120 : List W := mkInpwA 42530402343 5435961377 L120 (inpA 3967)
abbrev f120 (k : ℕ) (s : St) : Bool := !noptF 42530402343 5435961377 37094440966 18446744073709551615 34905131040 k s.ls s.pz s.ws
abbrev r120 : List St := (I120.sublists.filter (okRoot 18446744073709551615 34905131040 37069658209 8)).map (fun l => ⟨0, Nat.sub 37069658209 (sumC l), l⟩)
lemma c120 : checkNodeS 42530402343 5435961377 37094440966 18446744073709551615 34905131040 37069658209 8 L120 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o120 : r120.all (f120 8) = true := by decide +kernel
lemma s120 : SubRefuteFrom 42530402343 (inpA 3967) 8 := prove_submatAS c120 (bc s113 (bc s114 (bc s116 (bc s118 (bc s70 (bc s119 ball_nil)))))) o120
lemma s121 : SubRefuteFrom 25082033600 (inpA 3071) 8 := transportA (M' := 42530402343) (A' := inpA 3967) [(34,35), (31,34), (28,29), (25,28), (16,17), (10,13), (8,14), (7,16), (6,12), (5,13), (2,14), (1,16), (0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s120
lemma s122 : SubRefuteFrom 57797512565 (inpA 3071) 8 := transportA (M' := 42530245095) (A' := inpA 3967) [(31,34), (25,28), (7,10), (1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s73
abbrev L123 : List (ℕ × ℕ) := [(208050,6)]
abbrev I123 : List W := mkInpwA 224694 140448 L123 (inpA 4094)
abbrev f123 (k : ℕ) (s : St) : Bool := !noptF 224694 140448 84246 34359738367 32 k s.ls s.pz s.ws
abbrev r123 : List St := (I123.sublists.filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c123 : checkNodeS 224694 140448 84246 34359738367 32 32 6 L123 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o123 : r123.all (f123 6) = true := by decide +kernel
lemma s123 : SubRefuteFrom 224694 (inpA 4094) 6 := prove_submatAS c123 (bc s19 ball_nil) o123
lemma s124 : SubRefuteFrom 839068850 (inpA 4094) 6 := transportA (M' := 13315250) (A' := inpA 4094) [(23,29), (22,28), (19,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s50
lemma s125 : SubRefuteFrom 637689894 (inpA 4094) 5 := transportA (M' := 117440967) (A' := inpA 4094) [(24,29), (14,17), (13,17), (8,14), (7,13), (6,17), (0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s111
lemma s126 : SubRefuteFrom 872418612 (inpA 4094) 5 := transportA (M' := 637536678) (A' := inpA 4094) [(25,28), (7,10), (1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s57
abbrev L127 : List (ℕ × ℕ) := [(224694,7),(839068850,7),(905973174,7),(637689894,6),(872418612,6)]
abbrev I127 : List W := mkInpwA 906194358 67249312 L127 (inpA 4094)
abbrev f127 (k : ℕ) (s : St) : Bool := !noptF 906194358 67249312 838945046 1152921504606846975 545392672 k s.ls s.pz s.ws
abbrev r127 : List St := (I127.sublists.filter (okRoot 1152921504606846975 545392672 579475553 8)).map (fun l => ⟨0, Nat.sub 579475553 (sumC l), l⟩)
lemma c127 : checkNodeS 906194358 67249312 838945046 1152921504606846975 545392672 579475553 8 L127 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o127 : r127.all (f127 8) = true := by decide +kernel
lemma s127 : SubRefuteFrom 906194358 (inpA 4094) 8 := prove_submatAS c127 (bc s123 (bc s124 (bc s61 (bc s125 (bc s126 ball_nil))))) o127
lemma s128 : SubRefuteFrom 57982283190 (inpA 3071) 8 := transportA (M' := 906194358) (A' := inpA 4094) [(29,35), (28,34), (26,32), (25,31), (14,31), (8,35), (7,17), (5,10), (2,34), (1,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s127
lemma s129 : SubRefuteFrom 13315250 (inpA 3071) 6 := transportA (M' := 224694) (A' := inpA 4094) [(22,23), (19,22), (14,19), (8,23), (7,17), (5,10), (2,22), (1,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s123
lemma s130 : SubRefuteFrom 57797509173 (inpA 3071) 6 := transportA (M' := 13315250) (A' := inpA 4087) [(34,35), (32,34), (30,35), (29,32), (28,30), (26,32), (24,26), (23,29), (22,28), (19,34), (17,35), (16,24), (13,30), (11,32), (10,26), (7,32), (4,29), (2,7), (1,35), (0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s69
lemma s131 : SubRefuteFrom 503441280 (inpA 3071) 6 := transportA (M' := 251659215) (A' := inpA 3967) [(25,28), (24,25), (13,16), (10,13), (7,10), (6,7), (3,15), (2,14), (1,16), (0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s117
lemma s132 : SubRefuteFrom 23622411648 (inpA 3071) 5 := transportA (M' := 117440967) (A' := inpA 4094) [(32,34), (26,32), (25,34), (24,31), (14,34), (13,16), (8,31), (7,13), (6,7), (2,34), (1,16), (0,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s111
lemma s133 : SubRefuteFrom 839068850 (inpA 3071) 6 := transportA (M' := 224694) (A' := inpA 4094) [(28,29), (25,28), (14,25), (8,29), (7,17), (5,10), (2,28), (1,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s123
lemma s134 : SubRefuteFrom 2210 (inpA 4030) 3 := transportA (M' := 2210) (A' := inpA 4094) [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s11
abbrev L135 : List (ℕ × ℕ) := [(2210,4)]
abbrev I135 : List W := mkInpwA 2275 225 L135 (inpA 4030)
abbrev f135 (k : ℕ) (s : St) : Bool := !noptF 2275 225 2050 255 32 k s.ls s.pz s.ws
abbrev r135 : List St := (I135.sublists.filter (okRoot 255 32 32 4)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c135 : checkNodeS 2275 225 2050 255 32 32 4 L135 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o135 : r135.all (f135 4) = true := by decide +kernel
lemma s135 : SubRefuteFrom 2275 (inpA 4030) 4 := prove_submatAS c135 (bc s134 ball_nil) o135
lemma s136 : SubRefuteFrom 39728447525 (inpA 4030) 4 := transportA (M' := 2275) (A' := inpA 4030) [(11,35), (7,32), (6,30), (1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s135
abbrev L137 : List (ℕ × ℕ) := [(2275,5),(39728447525,5)]
abbrev I137 : List W := mkInpwA 41875933671 5368709345 L137 (inpA 4030)
abbrev f137 (k : ℕ) (s : St) : Bool := !noptF 41875933671 5368709345 36507224326 68719476735 2080 k s.ls s.pz s.ws
abbrev r137 : List St := (I137.sublists.filter (okRoot 68719476735 2080 2275 8)).map (fun l => ⟨0, Nat.sub 2275 (sumC l), l⟩)
lemma c137 : checkNodeS 41875933671 5368709345 36507224326 68719476735 2080 2275 8 L137 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o137 : r137.all (f137 8) = true := by decide +kernel
lemma s137 : SubRefuteFrom 41875933671 (inpA 4030) 8 := prove_submatAS c137 (bc s135 (bc s136 ball_nil)) o137
lemma s138 : SubRefuteFrom 49392126894 (inpA 3551) 8 := transportA (M' := 41875933671) (A' := inpA 4030) [(30,33), (11,31), (9,33), (8,35), (7,32), (6,33), (5,32), (3,33), (2,31), (1,35), (0,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s137
lemma s139 : SubRefuteFrom 771754926 (inpA 3567) 8 := transportA (M' := 41875933671) (A' := inpA 4030) [(31,32), (30,32), (29,35), (27,32), (26,31), (25,30), (11,25), (9,27), (8,29), (7,26), (6,27), (5,26), (3,27), (2,25), (1,29), (0,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s137
abbrev L140 : List (ℕ × ℕ) := []
abbrev I140 : List W := mkInpwA 7518028231 5368709313 L140 (inpA 4023)
abbrev f140 (k : ℕ) (s : St) : Bool := !noptF 7518028231 5368709313 2149318918 34359738367 0 k s.ls s.pz s.ws
abbrev r140 : List St := (I140.sublists.filter (okRoot 34359738367 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c140 : checkNodeS 7518028231 5368709313 2149318918 34359738367 0 0 6 L140 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o140 : r140.all (f140 6) = true := by decide +kernel
lemma s140 : SubRefuteFrom 7518028231 (inpA 4023) 6 := prove_submatAS c140 ball_nil o140
lemma s141 : SubRefuteFrom 39738149221 (inpA 4023) 6 := transportA (M' := 7518028231) (A' := inpA 4023) [(32,35), (31,32), (20,23), (19,20), (11,32), (8,35), (7,32), (6,30), (5,8), (2,11), (1,8), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s140
lemma s142 : SubRefuteFrom 37590141155 (inpA 4023) 6 := transportA (M' := 7518028231) (A' := inpA 4023) [(32,35), (20,23), (8,11), (5,35), (2,35), (1,31), (0,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s140
abbrev L143 : List (ℕ × ℕ) := []
abbrev I143 : List W := mkInpwA 10226151 225 L143 (inpA 4023)
abbrev f143 (k : ℕ) (s : St) : Bool := !noptF 10226151 225 10225926 4294967295 0 k s.ls s.pz s.ws
abbrev r143 : List St := (I143.sublists.filter (okRoot 4294967295 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c143 : checkNodeS 10226151 225 10225926 4294967295 0 0 6 L143 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o143 : r143.all (f143 6) = true := by decide +kernel
lemma s143 : SubRefuteFrom 10226151 (inpA 4023) 6 := prove_submatAS c143 ball_nil o143
lemma s144 : SubRefuteFrom 41886154791 (inpA 4023) 6 := transportA (M' := 10226151) (A' := inpA 4023) [(31,32), (19,20), (11,35), (8,31), (7,32), (6,30), (1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s143
abbrev L145 : List (ℕ × ℕ) := [(39738149221,7),(37590141155,7),(7518028231,7),(10226151,7),(41886154791,7)]
abbrev I145 : List W := mkInpwA 41886157287 5368709345 L145 (inpA 4023)
abbrev f145 (k : ℕ) (s : St) : Bool := !noptF 41886157287 5368709345 36517447942 1152921504606846975 545392672 k s.ls s.pz s.ws
abbrev r145 : List St := (I145.sublists.filter (okRoot 1152921504606846975 545392672 562436193 8)).map (fun l => ⟨0, Nat.sub 562436193 (sumC l), l⟩)
lemma c145 : checkNodeS 41886157287 5368709345 36517447942 1152921504606846975 545392672 562436193 8 L145 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o145 : r145.all (f145 8) = true := by decide +kernel
lemma s145 : SubRefuteFrom 41886157287 (inpA 4023) 8 := prove_submatAS c145 (bc s141 (bc s142 (bc s140 (bc s143 (bc s144 ball_nil))))) o145
lemma s146 : SubRefuteFrom 1022611200 (inpA 3575) 8 := transportA (M' := 41886157287) (A' := inpA 4023) [(32,35), (31,35), (30,31), (29,35), (28,32), (27,31), (26,30), (22,23), (19,23), (18,21), (15,16), (11,16), (10,11), (8,14), (7,17), (6,15), (5,10), (2,8), (1,11), (0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s145
lemma s147 : SubRefuteFrom 49404185518 (inpA 3575) 8 := transportA (M' := 41886157287) (A' := inpA 4023) [(30,33), (18,21), (6,9), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s145
lemma s148 : SubRefuteFrom 52626398272 (inpA 4023) 6 := transportA (M' := 7518028231) (A' := inpA 4023) [(34,35), (32,34), (31,35), (30,35), (20,23), (19,22), (17,34), (16,30), (12,35), (11,34), (10,30), (8,11), (7,10), (2,35), (1,34), (0,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s140
abbrev L149 : List (ℕ × ℕ) := []
abbrev I149 : List W := mkInpwA 9177315 225 L149 (inpA 4023)
abbrev f149 (k : ℕ) (s : St) : Bool := !noptF 9177315 225 9177090 1048575 0 k s.ls s.pz s.ws
abbrev r149 : List St := (I149.sublists.filter (okRoot 1048575 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c149 : checkNodeS 9177315 225 9177090 1048575 0 0 4 L149 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o149 : r149.all (f149 4) = true := by decide +kernel
lemma s149 : SubRefuteFrom 9177315 (inpA 4023) 4 := prove_submatAS c149 ball_nil o149
lemma s150 : SubRefuteFrom 13048896 (inpA 4023) 4 := transportA (M' := 9177315) (A' := inpA 4023) [(22,23), (19,23), (12,16), (11,16), (10,12), (7,17), (6,12), (5,10), (1,11), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s149
abbrev L151 : List (ℕ × ℕ) := []
abbrev I151 : List W := mkInpwA 1835463 193 L151 (inpA 4023)
abbrev f151 (k : ℕ) (s : St) : Bool := !noptF 1835463 193 1835270 262143 0 k s.ls s.pz s.ws
abbrev r151 : List St := (I151.sublists.filter (okRoot 262143 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c151 : checkNodeS 1835463 193 1835270 262143 0 0 4 L151 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o151 : r151.all (f151 4) = true := by decide +kernel
lemma s151 : SubRefuteFrom 1835463 (inpA 4023) 4 := prove_submatAS c151 ball_nil o151
lemma s152 : SubRefuteFrom 20406153216 (inpA 4023) 4 := transportA (M' := 1835463) (A' := inpA 4023) [(31,34), (30,31), (22,30), (20,22), (16,34), (13,31), (12,30), (8,16), (7,13), (6,12), (2,34), (1,31), (0,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s151
lemma s153 : SubRefuteFrom 37590141120 (inpA 4023) 4 := transportA (M' := 1835463) (A' := inpA 4023) [(31,35), (30,35), (23,31), (20,23), (11,30), (8,11), (2,35), (1,31), (0,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s151
abbrev L154 : List (ℕ × ℕ) := [(52626398272,7),(13048896,5),(20406153216,5),(37590141120,5)]
abbrev I154 : List W := mkInpwA 54774414528 1073886400 L154 (inpA 4023)
abbrev f154 (k : ℕ) (s : St) : Bool := !noptF 54774414528 1073886400 53700528128 9223372036854775807 8521760 k s.ls s.pz s.ws
abbrev r154 : List St := (I154.sublists.filter (okRoot 9223372036854775807 8521760 9320673 8)).map (fun l => ⟨0, Nat.sub 9320673 (sumC l), l⟩)
lemma c154 : checkNodeS 54774414528 1073886400 53700528128 9223372036854775807 8521760 9320673 8 L154 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o154 : r154.all (f154 8) = true := by decide +kernel
lemma s154 : SubRefuteFrom 54774414528 (inpA 4023) 8 := prove_submatAS c154 (bc s148 (bc s150 (bc s152 (bc s153 ball_nil)))) o154
lemma s155 : SubRefuteFrom 732695275 (inpA 3575) 8 := transportA (M' := 54774414528) (A' := inpA 4023) [(34,35), (31,34), (30,34), (29,35), (27,34), (25,31), (24,30), (22,23), (21,22), (19,21), (18,21), (16,17), (12,17), (11,12), (10,16), (9,17), (7,10), (6,13), (5,16), (3,13), (1,12), (0,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s154
lemma s156 : SubRefuteFrom 7518056455 (inpA 4023) 6 := transportA (M' := 7518028231) (A' := inpA 4023) [(8,14), (7,13), (6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s140
lemma s157 : SubRefuteFrom 5058579 (inpA 4023) 4 := transportA (M' := 1835463) (A' := inpA 4023) [(20,22), (8,16), (7,13), (6,12), (2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s151
abbrev L158 : List (ℕ × ℕ) := [(5058579,5)]
abbrev I158 : List W := mkInpwA 5059795 13505 L158 (inpA 4023)
abbrev f158 (k : ℕ) (s : St) : Bool := !noptF 5059795 13505 5046290 68719476735 32 k s.ls s.pz s.ws
abbrev r158 : List St := (I158.sublists.filter (okRoot 68719476735 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c158 : checkNodeS 5059795 13505 5046290 68719476735 32 32 5 L158 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o158 : r158.all (f158 5) = true := by decide +kernel
lemma s158 : SubRefuteFrom 5059795 (inpA 4023) 5 := prove_submatAS c158 (bc s157 ball_nil) o158
lemma s159 : SubRefuteFrom 37590282275 (inpA 4023) 5 := transportA (M' := 5059795) (A' := inpA 4023) [(31,35), (30,31), (23,30), (22,23), (19,23), (17,30), (16,35), (13,31), (12,30), (10,13), (7,17), (6,12), (5,31), (4,31), (1,35), (0,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s158
lemma s160 : SubRefuteFrom 1863687 (inpA 4023) 4 := transportA (M' := 1835463) (A' := inpA 4023) [(8,14), (7,13), (6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s151
lemma s161 : SubRefuteFrom 39738298368 (inpA 4023) 4 := transportA (M' := 9177315) (A' := inpA 4023) [(32,35), (30,32), (20,30), (19,20), (11,35), (7,32), (6,30), (5,17), (1,14), (0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s149
abbrev L162 : List (ℕ × ℕ) := [(7518056455,7),(41886154791,7),(37590282275,6),(1863687,5),(39738298368,5)]
abbrev I162 : List W := mkInpwA 41886314535 5368852513 L162 (inpA 4023)
abbrev f162 (k : ℕ) (s : St) : Bool := !noptF 41886314535 5368852513 36517462022 9223372036854775807 545392672 k s.ls s.pz s.ws
abbrev r162 : List St := (I162.sublists.filter (okRoot 9223372036854775807 545392672 596519009 8)).map (fun l => ⟨0, Nat.sub 596519009 (sumC l), l⟩)
lemma c162 : checkNodeS 41886314535 5368852513 36517462022 9223372036854775807 545392672 596519009 8 L162 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o162 : r162.all (f162 8) = true := by decide +kernel
lemma s162 : SubRefuteFrom 41886314535 (inpA 4023) 8 := prove_submatAS c162 (bc s156 (bc s144 (bc s159 (bc s160 (bc s161 ball_nil))))) o162
lemma s163 : SubRefuteFrom 255651855 (inpA 3575) 8 := transportA (M' := 41886314535) (A' := inpA 4023) [(30,35), (27,35), (26,32), (25,31), (24,30), (21,23), (18,21), (15,17), (12,15), (3,5), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s162
lemma s164 : SubRefuteFrom 1006882560 (inpA 3579) 8 := transportA (M' := 41875933671) (A' := inpA 4030) [(31,32), (30,31), (29,35), (28,32), (27,31), (26,30), (16,17), (15,17), (10,16), (9,15), (7,10), (6,9), (5,17), (2,14), (1,16), (0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s137
lemma s165 : SubRefuteFrom 771754926 (inpA 3581) 8 := transportA (M' := 41875933671) (A' := inpA 4030) [(32,35), (31,35), (30,32), (29,35), (27,32), (26,31), (25,30), (6,9), (5,7), (3,9), (2,8), (1,11), (0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s137
lemma s166 : SubRefuteFrom 771754926 (inpA 3582) 8 := transportA (M' := 41875933671) (A' := inpA 4030) [(31,32), (30,32), (29,35), (27,32), (26,31), (25,30), (6,9), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s137
abbrev L167 : List (ℕ × ℕ) := []
abbrev I167 : List W := mkInpwA 41875933671 5368709345 L167 (inpA 4031)
abbrev f167 (k : ℕ) (s : St) : Bool := !noptF 41875933671 5368709345 36507224326 68719476735 0 k s.ls s.pz s.ws
abbrev r167 : List St := (I167.sublists.filter (okRoot 68719476735 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c167 : checkNodeS 41875933671 5368709345 36507224326 68719476735 0 0 7 L167 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o167 : r167.all (f167 7) = true := by decide +kernel
lemma s167 : SubRefuteFrom 41875933671 (inpA 4031) 7 := prove_submatAS c167 ball_nil o167
lemma s168 : SubRefuteFrom 1006636860 (inpA 3583) 7 := transportA (M' := 41875933671) (A' := inpA 4031) [(31,32), (30,31), (29,35), (28,32), (27,31), (26,30), (7,10), (6,9), (1,4), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167
lemma s169 : SubRefuteFrom 1006882560 (inpA 3583) 7 := transportA (M' := 41875933671) (A' := inpA 4031) [(32,35), (31,35), (30,31), (29,35), (28,32), (27,31), (26,30), (15,16), (11,16), (10,11), (8,14), (7,17), (6,15), (5,10), (2,8), (1,11), (0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167
abbrev L170 : List (ℕ × ℕ) := []
abbrev I170 : List W := mkInpwA 208050 140448 L170 (inpA 4095)
abbrev f170 (k : ℕ) (s : St) : Bool := !noptF 208050 140448 67602 1048575 0 k s.ls s.pz s.ws
abbrev r170 : List St := (I170.sublists.filter (okRoot 1048575 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c170 : checkNodeS 208050 140448 67602 1048575 0 0 5 L170 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o170 : r170.all (f170 5) = true := by decide +kernel
lemma s170 : SubRefuteFrom 208050 (inpA 4095) 5 := prove_submatAS c170 ball_nil o170
lemma s171 : SubRefuteFrom 208050 (inpA 4031) 5 := transportA (M' := 208050) (A' := inpA 4095) [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s170
abbrev L172 : List (ℕ × ℕ) := [(208050,6)]
abbrev I172 : List W := mkInpwA 212211 144609 L172 (inpA 4031)
abbrev f172 (k : ℕ) (s : St) : Bool := !noptF 212211 144609 67602 4294967295 32 k s.ls s.pz s.ws
abbrev r172 : List St := (I172.sublists.filter (okRoot 4294967295 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c172 : checkNodeS 212211 144609 67602 4294967295 32 32 6 L172 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o172 : r172.all (f172 6) = true := by decide +kernel
lemma s172 : SubRefuteFrom 212211 (inpA 4031) 6 := prove_submatAS c172 (bc s171 ball_nil) o172
abbrev L173 : List (ℕ × ℕ) := []
abbrev I173 : List W := mkInpwA 54761045184 1073886400 L173 (inpA 4031)
abbrev f173 (k : ℕ) (s : St) : Bool := !noptF 54761045184 1073886400 53687158784 34359738367 0 k s.ls s.pz s.ws
abbrev r173 : List St := (I173.sublists.filter (okRoot 34359738367 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c173 : checkNodeS 54761045184 1073886400 53687158784 34359738367 0 0 6 L173 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o173 : r173.all (f173 6) = true := by decide +kernel
lemma s173 : SubRefuteFrom 54761045184 (inpA 4031) 6 := prove_submatAS c173 ball_nil o173
abbrev L174 : List (ℕ × ℕ) := []
abbrev I174 : List W := mkInpwA 7516193223 5368709313 L174 (inpA 4031)
abbrev f174 (k : ℕ) (s : St) : Bool := !noptF 7516193223 5368709313 2147483910 1048575 0 k s.ls s.pz s.ws
abbrev r174 : List St := (I174.sublists.filter (okRoot 1048575 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c174 : checkNodeS 7516193223 5368709313 2147483910 1048575 0 0 4 L174 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o174 : r174.all (f174 4) = true := by decide +kernel
lemma s174 : SubRefuteFrom 7516193223 (inpA 4031) 4 := prove_submatAS c174 ball_nil o174
lemma s175 : SubRefuteFrom 37580966115 (inpA 4031) 4 := transportA (M' := 7516193223) (A' := inpA 4031) [(32,35), (8,11), (5,35), (2,35), (1,31), (0,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s174
abbrev L176 : List (ℕ × ℕ) := [(37580966115,5)]
abbrev I176 : List W := mkInpwA 37581109475 1073885409 L176 (inpA 4031)
abbrev f176 (k : ℕ) (s : St) : Bool := !noptF 37581109475 1073885409 36507224066 4294967295 32 k s.ls s.pz s.ws
abbrev r176 : List St := (I176.sublists.filter (okRoot 4294967295 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c176 : checkNodeS 37581109475 1073885409 36507224066 4294967295 32 32 5 L176 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o176 : r176.all (f176 5) = true := by decide +kernel
lemma s176 : SubRefuteFrom 37581109475 (inpA 4031) 5 := prove_submatAS c176 (bc s175 ball_nil) o176
abbrev L177 : List (ℕ × ℕ) := [(7516193223,5)]
abbrev I177 : List W := mkInpwA 7516221895 5368721601 L177 (inpA 4031)
abbrev f177 (k : ℕ) (s : St) : Bool := !noptF 7516221895 5368721601 2147500294 34359738367 32 k s.ls s.pz s.ws
abbrev r177 : List St := (I177.sublists.filter (okRoot 34359738367 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c177 : checkNodeS 7516221895 5368721601 2147500294 34359738367 32 32 5 L177 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o177 : r177.all (f177 5) = true := by decide +kernel
lemma s177 : SubRefuteFrom 7516221895 (inpA 4031) 5 := prove_submatAS c177 (bc s174 ball_nil) o177
lemma s178 : SubRefuteFrom 52613553265 (inpA 4031) 5 := transportA (M' := 7516221895) (A' := inpA 4031) [(34,35), (32,34), (31,35), (16,17), (14,16), (13,17), (11,35), (10,34), (8,35), (7,34), (6,30), (5,34), (4,35), (2,34), (1,35), (0,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s177
abbrev L179 : List (ℕ × ℕ) := []
abbrev I179 : List W := mkInpwA 698616425 134218345 L179 (inpA 4094)
abbrev f179 (k : ℕ) (s : St) : Bool := !noptF 698616425 134218345 564398080 68719476735 0 k s.ls s.pz s.ws
abbrev r179 : List St := (I179.sublists.filter (okRoot 68719476735 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c179 : checkNodeS 698616425 134218345 564398080 68719476735 0 0 5 L179 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o179 : r179.all (f179 5) = true := by decide +kernel
lemma s179 : SubRefuteFrom 698616425 (inpA 4094) 5 := prove_submatAS c179 ball_nil o179
lemma s180 : SubRefuteFrom 54761041971 (inpA 4031) 5 := transportA (M' := 698616425) (A' := inpA 4094) [(34,35), (31,34), (30,34), (29,31), (27,35), (24,30), (23,34), (21,30), (18,30), (17,21), (16,18), (13,35), (12,17), (11,35), (9,17), (6,30), (5,30), (4,6), (3,12), (1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s179
lemma s181 : SubRefuteFrom 52613352561 (inpA 4031) 4 := transportA (M' := 7516193223) (A' := inpA 4031) [(32,35), (31,34), (8,11), (7,10), (5,35), (4,34), (2,35), (1,34), (0,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s174
abbrev L182 : List (ℕ × ℕ) := [(212211,7),(54761045184,7),(37581109475,6),(52613553265,6),(54761041971,6),(37580966115,5),(52613352561,5)]
abbrev I182 : List W := mkInpwA 54761045235 1073886433 L182 (inpA 4031)
abbrev f182 (k : ℕ) (s : St) : Bool := !noptF 54761045235 1073886433 53687158802 9223372036854775807 2233928386592 k s.ls s.pz s.ws
abbrev r182 : List St := (I182.sublists.filter (okRoot 9223372036854775807 2233928386592 2443342129249 8)).map (fun l => ⟨0, Nat.sub 2443342129249 (sumC l), l⟩)
lemma c182 : checkNodeS 54761045235 1073886433 53687158802 9223372036854775807 2233928386592 2443342129249 8 L182 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o182 : r182.all (f182 8) = true := by decide +kernel
lemma s182 : SubRefuteFrom 54761045235 (inpA 4031) 8 := prove_submatAS c182 (bc s172 (bc s173 (bc s176 (bc s178 (bc s180 (bc s175 (bc s181 ball_nil))))))) o182
lemma s183 : SubRefuteFrom 973319866 (inpA 3583) 8 := transportA (M' := 54761045235) (A' := inpA 4031) [(30,31), (29,35), (28,34), (27,31), (25,30), (12,15), (6,9), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s182
lemma s184 : SubRefuteFrom 62277267130 (inpA 3583) 8 := transportA (M' := 54761045235) (A' := inpA 4031) [(30,33), (12,15), (6,9), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s182
abbrev L185 : List (ℕ × ℕ) := []
abbrev I185 : List W := mkInpwA 117440967 67109057 L185 (inpA 4095)
abbrev f185 (k : ℕ) (s : St) : Bool := !noptF 117440967 67109057 50331910 1048575 0 k s.ls s.pz s.ws
abbrev r185 : List St := (I185.sublists.filter (okRoot 1048575 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c185 : checkNodeS 117440967 67109057 50331910 1048575 0 0 5 L185 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o185 : r185.all (f185 5) = true := by decide +kernel
lemma s185 : SubRefuteFrom 117440967 (inpA 4095) 5 := prove_submatAS c185 ball_nil o185
lemma s186 : SubRefuteFrom 40802344998 (inpA 4031) 5 := transportA (M' := 117440967) (A' := inpA 4095) [(32,35), (31,35), (26,32), (25,31), (24,35), (14,17), (13,17), (8,14), (7,13), (6,17), (0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s185
abbrev L187 : List (ℕ × ℕ) := [(40802344998,6)]
abbrev I187 : List W := mkInpwA 41876090919 5368852513 L187 (inpA 4031)
abbrev f187 (k : ℕ) (s : St) : Bool := !noptF 41876090919 5368852513 36507238406 34359738367 32 k s.ls s.pz s.ws
abbrev r187 : List St := (I187.sublists.filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c187 : checkNodeS 41876090919 5368852513 36507238406 34359738367 32 32 6 L187 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o187 : r187.all (f187 6) = true := by decide +kernel
lemma s187 : SubRefuteFrom 41876090919 (inpA 4031) 6 := prove_submatAS c187 (bc s186 ball_nil) o187
lemma s188 : SubRefuteFrom 251719695 (inpA 3583) 6 := transportA (M' := 41876090919) (A' := inpA 4031) [(30,35), (27,35), (26,32), (25,31), (24,30), (15,17), (12,15), (3,5), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s187
lemma s189 : SubRefuteFrom 49073356845 (inpA 3583) 6 := transportA (M' := 212211) (A' := inpA 4031) [(33,35), (32,33), (30,33), (26,27), (24,29), (17,32), (16,35), (13,30), (12,33), (11,24), (10,26), (7,27), (6,29), (5,26), (4,29), (3,4), (2,24), (1,24), (0,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s172
lemma s190 : SubRefuteFrom 49392312366 (inpA 3583) 6 := transportA (M' := 41876090919) (A' := inpA 4031) [(30,33), (12,15), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s187
lemma s191 : SubRefuteFrom 16357847040 (inpA 3583) 6 := transportA (M' := 212211) (A' := inpA 4031) [(32,33), (31,33), (27,33), (25,26), (24,25), (17,32), (16,31), (15,24), (14,27), (13,30), (12,33), (11,14), (10,13), (7,12), (6,15), (5,26), (4,25), (1,24), (0,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s172
lemma s192 : SubRefuteFrom 49073541120 (inpA 3583) 6 := transportA (M' := 212211) (A' := inpA 4031) [(32,33), (30,32), (29,33), (27,29), (24,29), (17,32), (16,35), (15,24), (14,27), (13,30), (12,33), (11,14), (10,17), (7,12), (6,15), (5,26), (4,29), (1,24), (0,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s172
lemma s193 : SubRefuteFrom 771940398 (inpA 3583) 6 := transportA (M' := 41876090919) (A' := inpA 4031) [(31,32), (30,32), (29,35), (27,32), (26,31), (25,30), (12,15), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s187
abbrev L194 : List (ℕ × ℕ) := [(771940398,7)]
abbrev I194 : List W := mkInpwA 50164064302 13086400552 L194 (inpA 3583)
abbrev f194 (k : ℕ) (s : St) : Bool := !noptF 50164064302 13086400552 37077663750 9223372036854775807 32 k s.ls s.pz s.ws
abbrev r194 : List St := (I194.sublists.filter (okRoot 9223372036854775807 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c194 : checkNodeS 50164064302 13086400552 37077663750 9223372036854775807 32 32 7 L194 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o194 : r194.all (f194 7) = true := by decide +kernel
lemma s194 : SubRefuteFrom 50164064302 (inpA 3583) 7 := prove_submatAS c194 (bc s193 ball_nil) o194
abbrev L195 : List (ℕ × ℕ) := [(251719695,7),(49073356845,7),(49392312366,7),(16357847040,7),(49073541120,7),(50164064302,8)]
abbrev I195 : List W := mkInpwA 51254587439 14160146473 L195 (inpA 3583)
abbrev f195 (k : ℕ) (s : St) : Bool := !noptF 51254587439 14160146473 37094440966 0xffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev r195 : List St := (I195.sublists.filter (okRoot 0xffffffffffffffffffffffff 34905131040 36012959906 9)).map (fun l => ⟨0, Nat.sub 36012959906 (sumC l), l⟩)
lemma c195 : checkNodeS 51254587439 14160146473 37094440966 0xffffffffffffffffffffffff 34905131040 36012959906 9 L195 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o195 : r195.all (f195 9) = true := by decide +kernel
lemma s195 : SubRefuteFrom 51254587439 (inpA 3583) 9 := prove_submatAS c195 (bc s188 (bc s189 (bc s190 (bc s191 (bc s192 (bc s194 ball_nil)))))) o195
lemma s196 : SubRefuteFrom 33806219200 (inpA 3583) 9 := transportA (M' := 51254587439) (A' := inpA 3583) [(34,35), (31,34), (28,29), (25,28), (16,17), (10,13), (9,15), (8,14), (7,16), (6,12), (5,13), (3,15), (2,14), (1,16), (0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s195
abbrev L197 : List (ℕ × ℕ) := []
abbrev I197 : List W := mkInpwA 24696156183 5368721409 L197 (inpA 4031)
abbrev f197 (k : ℕ) (s : St) : Bool := !noptF 24696156183 5368721409 19327434774 34359738367 0 k s.ls s.pz s.ws
abbrev r197 : List St := (I197.sublists.filter (okRoot 34359738367 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c197 : checkNodeS 24696156183 5368721409 19327434774 34359738367 0 0 6 L197 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o197 : r197.all (f197 6) = true := by decide +kernel
lemma s197 : SubRefuteFrom 24696156183 (inpA 4031) 6 := prove_submatAS c197 ball_nil o197
abbrev L198 : List (ℕ × ℕ) := []
abbrev I198 : List W := mkInpwA 203889 136289 L198 (inpA 4031)
abbrev f198 (k : ℕ) (s : St) : Bool := !noptF 203889 136289 67600 262143 0 k s.ls s.pz s.ws
abbrev r198 : List St := (I198.sublists.filter (okRoot 262143 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c198 : checkNodeS 203889 136289 67600 262143 0 0 4 L198 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o198 : r198.all (f198 4) = true := by decide +kernel
lemma s198 : SubRefuteFrom 203889 (inpA 4031) 4 := prove_submatAS c198 ball_nil o198
abbrev L199 : List (ℕ × ℕ) := [(203889,5)]
abbrev I199 : List W := mkInpwA 220533 136289 L199 (inpA 4031)
abbrev f199 (k : ℕ) (s : St) : Bool := !noptF 220533 136289 84244 68719476735 32 k s.ls s.pz s.ws
abbrev r199 : List St := (I199.sublists.filter (okRoot 68719476735 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c199 : checkNodeS 220533 136289 84244 68719476735 32 32 5 L199 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o199 : r199.all (f199 5) = true := by decide +kernel
lemma s199 : SubRefuteFrom 220533 (inpA 4031) 5 := prove_submatAS c199 (bc s198 ball_nil) o199
lemma s200 : SubRefuteFrom 56908533813 (inpA 4031) 5 := transportA (M' := 220533) (A' := inpA 4031) [(32,34), (14,16), (11,35), (10,32), (8,34), (6,30), (2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s199
abbrev L201 : List (ℕ × ℕ) := [(24696156183,7),(41876090919,7),(54761041971,6),(56908533813,6)]
abbrev I201 : List W := mkInpwA 59056025655 5368852513 L201 (inpA 4031)
abbrev f201 (k : ℕ) (s : St) : Bool := !noptF 59056025655 5368852513 53687173142 72057594037927935 8521760 k s.ls s.pz s.ws
abbrev r201 : List St := (I201.sublists.filter (okRoot 72057594037927935 8521760 9054305 8)).map (fun l => ⟨0, Nat.sub 9054305 (sumC l), l⟩)
lemma c201 : checkNodeS 59056025655 5368852513 53687173142 72057594037927935 8521760 9054305 8 L201 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o201 : r201.all (f201 8) = true := by decide +kernel
lemma s201 : SubRefuteFrom 59056025655 (inpA 4031) 8 := prove_submatAS c201 (bc s197 (bc s187 (bc s180 (bc s200 ball_nil)))) o201
lemma s202 : SubRefuteFrom 1040441406 (inpA 3583) 8 := transportA (M' := 59056025655) (A' := inpA 4031) [(31,32), (30,32), (29,35), (28,34), (27,32), (26,31), (25,30), (12,15), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s201
lemma s203 : SubRefuteFrom 16357786560 (inpA 3583) 6 := transportA (M' := 212211) (A' := inpA 4031) [(32,33), (31,33), (30,33), (25,26), (24,25), (17,32), (16,31), (13,30), (12,33), (11,27), (10,24), (9,24), (8,27), (7,9), (6,9), (5,26), (4,25), (1,24), (0,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s172
lemma s204 : SubRefuteFrom 100663680 (inpA 3965) 3 := transportA (M' := 83886085) (A' := inpA 4030) [(24,25), (2,8), (0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s29
abbrev L205 : List (ℕ × ℕ) := [(100663680,4)]
abbrev I205 : List W := mkInpwA 6543114624 4362076288 L205 (inpA 3965)
abbrev f205 (k : ℕ) (s : St) : Bool := !noptF 6543114624 4362076288 2181038336 511 32 k s.ls s.pz s.ws
abbrev r205 : List St := (I205.sublists.filter (okRoot 511 32 32 4)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c205 : checkNodeS 6543114624 4362076288 2181038336 511 32 32 4 L205 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o205 : r205.all (f205 4) = true := by decide +kernel
lemma s205 : SubRefuteFrom 6543114624 (inpA 3965) 4 := prove_submatAS c205 (bc s204 ball_nil) o205
lemma s206 : SubRefuteFrom 83886405 (inpA 3823) 4 := transportA (M' := 6543114624) (A' := inpA 3965) [(31,32), (24,32), (8,24), (7,26), (6,31), (2,25), (0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s205
lemma s207 : SubRefuteFrom 100663686 (inpA 3823) 4 := transportA (M' := 117440519) (A' := inpA 4030) [(24,25), (8,24), (7,26), (2,8), (1,2), (0,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s30
abbrev L208 : List (ℕ × ℕ) := [(83886405,5),(100663686,5)]
abbrev I208 : List W := mkInpwA 117440967 67109057 L208 (inpA 3823)
abbrev f208 (k : ℕ) (s : St) : Bool := !noptF 117440967 67109057 50331910 1048575 2080 k s.ls s.pz s.ws
abbrev r208 : List St := (I208.sublists.filter (okRoot 1048575 2080 2210 7)).map (fun l => ⟨0, Nat.sub 2210 (sumC l), l⟩)
lemma c208 : checkNodeS 117440967 67109057 50331910 1048575 2080 2210 7 L208 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o208 : r208.all (f208 7) = true := by decide +kernel
lemma s208 : SubRefuteFrom 117440967 (inpA 3823) 7 := prove_submatAS c208 (bc s206 (bc s207 ball_nil)) o208
lemma s209 : SubRefuteFrom 40802344998 (inpA 3807) 7 := transportA (M' := 117440967) (A' := inpA 3823) [(32,35), (31,35), (26,32), (25,31), (24,35), (14,17), (13,17), (8,14), (7,13), (6,17), (0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s208
lemma s210 : SubRefuteFrom 1022611200 (inpA 3831) 8 := transportA (M' := 783813550) (A' := inpA 3959) [(25,28), (22,23), (20,23), (19,20), (17,26), (16,29), (15,27), (14,28), (11,28), (10,29), (9,27), (8,29), (7,26), (5,10), (3,9), (2,11), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
lemma s211 : SubRefuteFrom 41886157287 (inpA 3831) 8 := transportA (M' := 783813550) (A' := inpA 3959) [(31,32), (30,31), (29,35), (27,30), (26,32), (25,31), (19,20), (18,21), (11,35), (9,30), (8,31), (7,32), (6,9), (1,2), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
lemma s212 : SubRefuteFrom 7635496960 (inpA 3831) 7 := transportA (M' := 40358903845) (A' := inpA 3831) [(31,35), (25,29), (19,23), (13,14), (5,13), (2,14), (0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s9
lemma s213 : SubRefuteFrom 872631552 (inpA 3835) 7 := transportA (M' := 637536678) (A' := inpA 3966) [(25,28), (17,26), (16,17), (14,16), (11,29), (10,14), (8,28), (7,26), (5,17), (2,16), (1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s214 : SubRefuteFrom 872418612 (inpA 3837) 7 := transportA (M' := 637536678) (A' := inpA 3966) [(25,28), (11,28), (10,26), (8,29), (7,26), (5,10), (4,8), (2,11), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s215 : SubRefuteFrom 872418612 (inpA 3838) 7 := transportA (M' := 637536678) (A' := inpA 3966) [(25,28), (11,29), (10,26), (8,28), (7,26), (2,4), (1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
abbrev L216 : List (ℕ × ℕ) := []
abbrev I216 : List W := mkInpwA 117440967 67109057 L216 (inpA 4079)
abbrev f216 (k : ℕ) (s : St) : Bool := !noptF 117440967 67109057 50331910 1048575 0 k s.ls s.pz s.ws
abbrev r216 : List St := (I216.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c216 : checkNodeS 117440967 67109057 50331910 1048575 0 0 6 L216 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o216 : r216.all (f216 6) = true := by decide +kernel
lemma s216 : SubRefuteFrom 117440967 (inpA 4079) 6 := prove_submatAS c216 ball_nil o216
lemma s217 : SubRefuteFrom 620759397 (inpA 4079) 6 := transportA (M' := 117440967) (A' := inpA 4079) [(25,29), (7,11), (5,11), (2,8), (1,11), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s216
abbrev L218 : List (ℕ × ℕ) := []
abbrev I218 : List W := mkInpwA 3510 1184 L218 (inpA 4094)
abbrev f218 (k : ℕ) (s : St) : Bool := !noptF 3510 1184 2326 32767 0 k s.ls s.pz s.ws
abbrev r218 : List St := (I218.sublists.filter (okRoot 32767 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c218 : checkNodeS 3510 1184 2326 32767 0 0 4 L218 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o218 : r218.all (f218 4) = true := by decide +kernel
lemma s218 : SubRefuteFrom 3510 (inpA 4094) 4 := prove_submatAS c218 ball_nil o218
lemma s219 : SubRefuteFrom 654311463 (inpA 4079) 4 := transportA (M' := 3510) (A' := inpA 4094) [(25,29), (24,29), (11,25), (10,26), (8,24), (7,29), (5,26), (4,29), (2,25), (1,24), (0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s218
lemma s220 : SubRefuteFrom 654313920 (inpA 4079) 4 := transportA (M' := 3510) (A' := inpA 4094) [(24,29), (10,24), (8,11), (7,24), (6,24), (5,26), (4,25), (2,29), (1,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s218
lemma s221 : SubRefuteFrom 100663686 (inpA 4079) 4 := transportA (M' := 8915106) (A' := inpA 4094) [(23,26), (19,25), (8,11), (5,26), (2,5), (1,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12
lemma s222 : SubRefuteFrom 603982116 (inpA 4079) 4 := transportA (M' := 8915106) (A' := inpA 4094) [(26,29), (23,26), (19,29), (11,29), (8,26), (7,26), (5,26), (2,29), (1,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12
abbrev L223 : List (ℕ × ℕ) := [(117440967,7),(620759397,7),(654311463,5),(654313920,5),(100663686,5),(603982116,5)]
abbrev I223 : List W := mkInpwA 654313959 67109089 L223 (inpA 4079)
abbrev f223 (k : ℕ) (s : St) : Bool := !noptF 654313959 67109089 587204870 34359738367 34905131040 k s.ls s.pz s.ws
abbrev r223 : List St := (I223.sublists.filter (okRoot 34359738367 34905131040 38177486945 8)).map (fun l => ⟨0, Nat.sub 38177486945 (sumC l), l⟩)
lemma c223 : checkNodeS 654313959 67109089 587204870 34359738367 34905131040 38177486945 8 L223 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o223 : r223.all (f223 8) = true := by decide +kernel
lemma s223 : SubRefuteFrom 654313959 (inpA 4079) 8 := prove_submatAS c223 (bc s216 (bc s217 (bc s219 (bc s220 (bc s221 (bc s222 ball_nil)))))) o223
lemma s224 : SubRefuteFrom 637692326 (inpA 3839) 8 := transportA (M' := 654313959) (A' := inpA 4079) [(17,24), (14,17), (8,29), (6,17), (5,7), (2,25), (0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s223
lemma s225 : SubRefuteFrom 40802191782 (inpA 3935) 7 := transportA (M' := 637536678) (A' := inpA 3966) [(29,35), (26,32), (25,31), (8,11), (5,32), (2,35), (1,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
abbrev L226 : List (ℕ × ℕ) := []
abbrev I226 : List W := mkInpwA 117440967 67109057 L226 (inpA 4015)
abbrev f226 (k : ℕ) (s : St) : Bool := !noptF 117440967 67109057 50331910 1048575 0 k s.ls s.pz s.ws
abbrev r226 : List St := (I226.sublists.filter (okRoot 1048575 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c226 : checkNodeS 117440967 67109057 50331910 1048575 0 0 6 L226 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o226 : r226.all (f226 6) = true := by decide +kernel
lemma s226 : SubRefuteFrom 117440967 (inpA 4015) 6 := prove_submatAS c226 ball_nil o226
lemma s227 : SubRefuteFrom 620759397 (inpA 4015) 6 := transportA (M' := 117440967) (A' := inpA 4015) [(25,29), (7,11), (5,11), (2,8), (1,11), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s226
abbrev L228 : List (ℕ × ℕ) := [(117440967,7),(620759397,7)]
abbrev I228 : List W := mkInpwA 654313959 67109089 L228 (inpA 4015)
abbrev f228 (k : ℕ) (s : St) : Bool := !noptF 654313959 67109089 587204870 34359738367 2080 k s.ls s.pz s.ws
abbrev r228 : List St := (I228.sublists.filter (okRoot 34359738367 2080 2145 8)).map (fun l => ⟨0, Nat.sub 2145 (sumC l), l⟩)
lemma c228 : checkNodeS 654313959 67109089 587204870 34359738367 2080 2145 8 L228 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o228 : r228.all (f228 8) = true := by decide +kernel
lemma s228 : SubRefuteFrom 654313959 (inpA 4015) 8 := prove_submatAS c228 (bc s226 (bc s227 ball_nil)) o228
lemma s229 : SubRefuteFrom 906194304 (inpA 3951) 8 := transportA (M' := 654313959) (A' := inpA 4015) [(28,29), (25,29), (24,25), (16,17), (13,16), (11,16), (10,17), (8,14), (7,17), (6,13), (5,10), (2,8), (1,11), (0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s228
lemma s230 : SubRefuteFrom 49404185518 (inpA 3959) 8 := transportA (M' := 783813550) (A' := inpA 3959) [(29,35), (27,33), (26,32), (25,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
abbrev L231 : List (ℕ × ℕ) := [(2210,4)]
abbrev I231 : List W := mkInpwA 2275 225 L231 (inpA 4094)
abbrev f231 (k : ℕ) (s : St) : Bool := !noptF 2275 225 2050 255 32 k s.ls s.pz s.ws
abbrev r231 : List St := (I231.sublists.filter (okRoot 255 32 32 4)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c231 : checkNodeS 2275 225 2050 255 32 32 4 L231 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o231 : r231.all (f231 4) = true := by decide +kernel
lemma s231 : SubRefuteFrom 2275 (inpA 4094) 4 := prove_submatAS c231 (bc s11 ball_nil) o231
lemma s232 : SubRefuteFrom 5452595205 (inpA 4031) 4 := transportA (M' := 2275) (A' := inpA 4094) [(30,32), (26,32), (24,30), (11,24), (7,26), (6,32), (5,30), (2,24), (1,24), (0,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s231
abbrev L233 : List (ℕ × ℕ) := [(5452595205,5)]
abbrev I233 : List W := mkInpwA 40349204517 5435818017 L233 (inpA 4031)
abbrev f233 (k : ℕ) (s : St) : Bool := !noptF 40349204517 5435818017 34913386500 1048575 32 k s.ls s.pz s.ws
abbrev r233 : List St := (I233.sublists.filter (okRoot 1048575 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c233 : checkNodeS 40349204517 5435818017 34913386500 1048575 32 32 5 L233 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o233 : r233.all (f233 5) = true := by decide +kernel
lemma s233 : SubRefuteFrom 40349204517 (inpA 4031) 5 := prove_submatAS c233 (bc s232 ball_nil) o233
lemma s234 : SubRefuteFrom 40349204517 (inpA 4023) 5 := transportA (M' := 40349204517) (A' := inpA 4031) [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s233
abbrev L235 : List (ℕ × ℕ) := [(40349204517,6)]
abbrev I235 : List W := mkInpwA 40358903845 5435818017 L235 (inpA 4023)
abbrev f235 (k : ℕ) (s : St) : Bool := !noptF 40358903845 5435818017 34923085828 34359738367 32 k s.ls s.pz s.ws
abbrev r235 : List St := (I235.sublists.filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c235 : checkNodeS 40358903845 5435818017 34923085828 34359738367 32 32 6 L235 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o235 : r235.all (f235 6) = true := by decide +kernel
lemma s235 : SubRefuteFrom 40358903845 (inpA 4023) 6 := prove_submatAS c235 (bc s234 ball_nil) o235
lemma s236 : SubRefuteFrom 13315250 (inpA 3959) 6 := transportA (M' := 40358903845) (A' := inpA 4023) [(32,35), (30,35), (29,32), (26,35), (24,32), (23,35), (22,35), (20,23), (19,32), (18,19), (17,30), (16,29), (13,26), (11,24), (10,20), (7,18), (5,10), (4,11), (2,11), (1,7), (0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s235
abbrev L237 : List (ℕ × ℕ) := [(13315250,7),(715655850,7)]
abbrev I237 : List W := mkInpwA 988524218 134391464 L237 (inpA 3959)
abbrev f237 (k : ℕ) (s : St) : Bool := !noptF 988524218 134391464 854132754 0x7ffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev r237 : List St := (I237.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 2080 2210 9)).map (fun l => ⟨0, Nat.sub 2210 (sumC l), l⟩)
lemma c237 : checkNodeS 988524218 134391464 854132754 0x7ffffffffffffffffffffffff 2080 2210 9 L237 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o237 : r237.all (f237 9) = true := by decide +kernel
lemma s237 : SubRefuteFrom 988524218 (inpA 3959) 9 := prove_submatAS c237 (bc s236 (bc s4 ball_nil)) o237
lemma s238 : SubRefuteFrom 238608398 (inpA 3959) 6 := transportA (M' := 238551950) (A' := inpA 3959) [(9,15), (8,14), (7,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s3
abbrev L239 : List (ℕ × ℕ) := [(238608398,7)]
abbrev I239 : List W := mkInpwA 511303710 201367560 L239 (inpA 3959)
abbrev f239 (k : ℕ) (s : St) : Bool := !noptF 511303710 201367560 309936150 36028797018963967 32 k s.ls s.pz s.ws
abbrev r239 : List St := (I239.sublists.filter (okRoot 36028797018963967 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c239 : checkNodeS 511303710 201367560 309936150 36028797018963967 32 32 7 L239 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o239 : r239.all (f239 7) = true := by decide +kernel
lemma s239 : SubRefuteFrom 511303710 (inpA 3959) 7 := prove_submatAS c239 (bc s238 ball_nil) o239
abbrev L240 : List (ℕ × ℕ) := [(511303710,8),(238551950,7),(374957440,7)]
abbrev I240 : List W := mkInpwA 511305630 201369224 L240 (inpA 3959)
abbrev f240 (k : ℕ) (s : St) : Bool := !noptF 511305630 201369224 309936406 0xffffffffffffffffffffffff 133152 k s.ls s.pz s.ws
abbrev r240 : List St := (I240.sublists.filter (okRoot 0xffffffffffffffffffffffff 133152 141473 9)).map (fun l => ⟨0, Nat.sub 141473 (sumC l), l⟩)
lemma c240 : checkNodeS 511305630 201369224 309936406 0xffffffffffffffffffffffff 133152 141473 9 L240 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o240 : r240.all (f240 9) = true := by decide +kernel
lemma s240 : SubRefuteFrom 511305630 (inpA 3959) 9 := prove_submatAS c240 (bc s239 (bc s3 (bc s17 ball_nil))) o240
lemma s241 : SubRefuteFrom 24702186967 (inpA 3959) 9 := transportA (M' := 511305630) (A' := inpA 3959) [(31,32), (30,31), (28,34), (27,30), (26,32), (25,31), (18,21), (12,15), (6,9), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s240
lemma s242 : SubRefuteFrom 42540628416 (inpA 3959) 9 := transportA (M' := 25088062912) (A' := inpA 3959) [(34,35), (28,29), (22,23), (16,17), (11,17), (10,17), (8,14), (7,13), (6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s24
abbrev L243 : List (ℕ × ℕ) := [(238551950,7)]
abbrev I243 : List W := mkInpwA 255591375 201327305 L243 (inpA 3959)
abbrev f243 (k : ℕ) (s : St) : Bool := !noptF 255591375 201327305 54264070 9223372036854775807 32 k s.ls s.pz s.ws
abbrev r243 : List St := (I243.sublists.filter (okRoot 9223372036854775807 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c243 : checkNodeS 255591375 201327305 54264070 9223372036854775807 32 32 7 L243 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o243 : r243.all (f243 7) = true := by decide +kernel
lemma s243 : SubRefuteFrom 255591375 (inpA 3959) 7 := prove_submatAS c243 (bc s3 ball_nil) o243
abbrev L244 : List (ℕ × ℕ) := [(7635468736,7)]
abbrev I244 : List W := mkInpwA 16361718720 14159971008 L244 (inpA 3959)
abbrev f244 (k : ℕ) (s : St) : Bool := !noptF 16361718720 14159971008 2201747712 18446744073709551615 32 k s.ls s.pz s.ws
abbrev r244 : List St := (I244.sublists.filter (okRoot 18446744073709551615 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c244 : checkNodeS 16361718720 14159971008 2201747712 18446744073709551615 32 32 7 L244 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o244 : r244.all (f244 7) = true := by decide +kernel
lemma s244 : SubRefuteFrom 16361718720 (inpA 3959) 7 := prove_submatAS c244 (bc s21 ball_nil) o244
lemma s245 : SubRefuteFrom 7518028231 (inpA 3959) 6 := transportA (M' := 238551950) (A' := inpA 3959) [(31,32), (30,31), (27,30), (26,32), (25,31), (18,21), (6,9), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s3
abbrev L246 : List (ℕ × ℕ) := [(7518028231,7)]
abbrev I246 : List W := mkInpwA 7635468743 5435818177 L246 (inpA 3959)
abbrev f246 (k : ℕ) (s : St) : Bool := !noptF 7635468743 5435818177 2199650566 18014398509481983 32 k s.ls s.pz s.ws
abbrev r246 : List St := (I246.sublists.filter (okRoot 18014398509481983 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c246 : checkNodeS 7635468743 5435818177 2199650566 18014398509481983 32 32 7 L246 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o246 : r246.all (f246 7) = true := by decide +kernel
lemma s246 : SubRefuteFrom 7635468743 (inpA 3959) 7 := prove_submatAS c246 (bc s245 ball_nil) o246
lemma s247 : SubRefuteFrom 15036056462 (inpA 3959) 6 := transportA (M' := 238551950) (A' := inpA 3959) [(27,33), (26,32), (25,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s3
abbrev L248 : List (ℕ × ℕ) := [(9177315,5)]
abbrev I248 : List W := mkInpwA 9320675 143585 L248 (inpA 4087)
abbrev f248 (k : ℕ) (s : St) : Bool := !noptF 9320675 143585 9177090 34359738367 32 k s.ls s.pz s.ws
abbrev r248 : List St := (I248.sublists.filter (okRoot 34359738367 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c248 : checkNodeS 9320675 143585 9177090 34359738367 32 32 5 L248 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o248 : r248.all (f248 5) = true := by decide +kernel
lemma s248 : SubRefuteFrom 9320675 (inpA 4087) 5 := prove_submatAS c248 (bc s67 ball_nil) o248
lemma s249 : SubRefuteFrom 14180155405 (inpA 3959) 5 := transportA (M' := 9320675) (A' := inpA 4087) [(30,32), (27,30), (26,33), (23,26), (21,27), (20,26), (19,21), (18,21), (17,32), (13,30), (12,33), (11,24), (7,27), (6,26), (5,26), (3,5), (2,24), (1,24), (0,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s248
abbrev L250 : List (ℕ × ℕ) := [(14180155405,6)]
abbrev I250 : List W := mkInpwA 16361717775 14159970313 L250 (inpA 3959)
abbrev f250 (k : ℕ) (s : St) : Bool := !noptF 16361717775 14159970313 2201747462 9223372036854775807 32 k s.ls s.pz s.ws
abbrev r250 : List St := (I250.sublists.filter (okRoot 9223372036854775807 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c250 : checkNodeS 16361717775 14159970313 2201747462 9223372036854775807 32 32 6 L250 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o250 : r250.all (f250 6) = true := by decide +kernel
lemma s250 : SubRefuteFrom 16361717775 (inpA 3959) 6 := prove_submatAS c250 (bc s249 ball_nil) o250
abbrev L251 : List (ℕ × ℕ) := [(255591375,8),(16361718720,8),(7635468743,8),(15036056462,7),(16361717775,7)]
abbrev I251 : List W := mkInpwA 16361718735 14159971017 L251 (inpA 3959)
abbrev f251 (k : ℕ) (s : St) : Bool := !noptF 16361718735 14159971017 2201747718 0xfffffffffffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev r251 : List St := (I251.sublists.filter (okRoot 0xfffffffffffffffffffffffff 545392672 579475553 9)).map (fun l => ⟨0, Nat.sub 579475553 (sumC l), l⟩)
lemma c251 : checkNodeS 16361718735 14159971017 2201747718 0xfffffffffffffffffffffffff 545392672 579475553 9 L251 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o251 : r251.all (f251 9) = true := by decide +kernel
lemma s251 : SubRefuteFrom 16361718735 (inpA 3959) 9 := prove_submatAS c251 (bc s243 (bc s244 (bc s246 (bc s247 (bc s250 ball_nil))))) o251
lemma s252 : SubRefuteFrom 16361779215 (inpA 3959) 9 := transportA (M' := 16361718735) (A' := inpA 3959) [(9,15), (8,14), (7,13), (6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s251
lemma s253 : SubRefuteFrom 7633661959 (inpA 3963) 8 := transportA (M' := 7633633735) (A' := inpA 3965) [(8,14), (7,13), (6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s33
lemma s254 : SubRefuteFrom 117440967 (inpA 4031) 5 := transportA (M' := 620759397) (A' := inpA 4094) [(25,29), (24,25), (8,25), (7,11), (6,7), (5,6), (2,24), (1,5), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s14
lemma s255 : SubRefuteFrom 620759360 (inpA 4031) 4 := transportA (M' := 8915106) (A' := inpA 4094) [(26,29), (24,26), (23,24), (19,29), (11,24), (8,24), (7,26), (6,24), (5,6), (1,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12
lemma s256 : SubRefuteFrom 117440519 (inpA 4031) 4 := transportA (M' := 8915106) (A' := inpA 4094) [(24,26), (23,24), (19,25), (11,26), (7,26), (2,7), (1,24), (0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s12
abbrev L257 : List (ℕ × ℕ) := [(117440967,6),(620759360,5),(117440519,5)]
abbrev I257 : List W := mkInpwA 654313959 67109089 L257 (inpA 4031)
abbrev f257 (k : ℕ) (s : St) : Bool := !noptF 654313959 67109089 587204870 34359738367 133152 k s.ls s.pz s.ws
abbrev r257 : List St := (I257.sublists.filter (okRoot 34359738367 133152 141473 7)).map (fun l => ⟨0, Nat.sub 141473 (sumC l), l⟩)
lemma c257 : checkNodeS 654313959 67109089 587204870 34359738367 133152 141473 7 L257 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o257 : r257.all (f257 7) = true := by decide +kernel
lemma s257 : SubRefuteFrom 654313959 (inpA 4031) 7 := prove_submatAS c257 (bc s254 (bc s255 (bc s256 ball_nil))) o257
lemma s258 : SubRefuteFrom 57982283136 (inpA 3967) 7 := transportA (M' := 654313959) (A' := inpA 4031) [(34,35), (32,35), (29,34), (26,32), (25,35), (24,31), (16,17), (13,16), (11,16), (10,17), (8,14), (7,17), (6,13), (5,10), (2,8), (1,11), (0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s257
lemma s259 : SubRefuteFrom 41886157287 (inpA 3967) 8 := transportA (M' := 783813550) (A' := inpA 3967) [(31,32), (30,31), (29,35), (27,30), (26,32), (25,31), (18,21), (6,9), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s42
lemma s260 : SubRefuteFrom 42530404800 (inpA 3967) 8 := transportA (M' := 25082033600) (A' := inpA 3967) [(34,35), (28,29), (16,17), (11,17), (10,17), (8,14), (7,13), (6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s54
lemma s261 : SubRefuteFrom 208050 (inpA 3967) 5 := transportA (M' := 40349204517) (A' := inpA 4031) [(32,35), (17,35), (16,32), (13,30), (11,29), (10,26), (7,24), (5,10), (4,11), (2,11), (1,7), (0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s233
lemma s262 : SubRefuteFrom 251719695 (inpA 3967) 6 := transportA (M' := 251659215) (A' := inpA 3967) [(9,15), (8,14), (7,13), (6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s117
lemma s263 : SubRefuteFrom 23622411648 (inpA 3967) 5 := transportA (M' := 620759397) (A' := inpA 4094) [(31,34), (29,31), (26,32), (24,34), (14,31), (11,16), (10,31), (8,34), (6,10), (5,13), (2,31), (0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s14
lemma s264 : SubRefuteFrom 56908320117 (inpA 3999) 8 := transportA (M' := 41875933671) (A' := inpA 4030) [(31,34), (11,34), (10,32), (8,35), (7,32), (6,30), (5,32), (4,35), (2,34), (1,35), (0,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s137
lemma s265 : SubRefuteFrom 56922430784 (inpA 4023) 8 := transportA (M' := 41886157287) (A' := inpA 4023) [(34,35), (31,35), (22,23), (19,23), (12,16), (11,16), (10,12), (8,14), (7,17), (6,12), (5,10), (2,8), (1,11), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s145
lemma s266 : SubRefuteFrom 24702186944 (inpA 4023) 8 := transportA (M' := 41886314535) (A' := inpA 4023) [(34,35), (31,34), (22,23), (19,22), (16,17), (10,13), (8,14), (7,16), (6,12), (5,13), (2,14), (1,16), (0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s162
lemma s267 : SubRefuteFrom 630458725 (inpA 4023) 6 := transportA (M' := 119275975) (A' := inpA 4023) [(25,29), (19,23), (7,11), (5,11), (2,8), (1,11), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s16
abbrev L268 : List (ℕ × ℕ) := [(10226151,7),(119275975,7),(630458725,7),(9177315,5)]
abbrev I268 : List W := mkInpwA 664537575 67109089 L268 (inpA 4023)
abbrev f268 (k : ℕ) (s : St) : Bool := !noptF 664537575 67109089 597428486 36028797018963967 8521760 k s.ls s.pz s.ws
abbrev r268 : List St := (I268.sublists.filter (okRoot 36028797018963967 8521760 9312353 8)).map (fun l => ⟨0, Nat.sub 9312353 (sumC l), l⟩)
lemma c268 : checkNodeS 664537575 67109089 597428486 36028797018963967 8521760 9312353 8 L268 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o268 : r268.all (f268 8) = true := by decide +kernel
lemma s268 : SubRefuteFrom 664537575 (inpA 4023) 8 := prove_submatAS c268 (bc s143 (bc s16 (bc s267 (bc s149 ball_nil)))) o268
lemma s269 : SubRefuteFrom 56908537152 (inpA 4027) 8 := transportA (M' := 41875933671) (A' := inpA 4030) [(31,34), (16,17), (12,16), (10,12), (7,10), (5,17), (2,14), (1,16), (0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s137
lemma s270 : SubRefuteFrom 56908320117 (inpA 4029) 8 := transportA (M' := 41875933671) (A' := inpA 4030) [(34,35), (31,35), (7,10), (5,10), (4,11), (2,8), (1,11), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s137
lemma s271 : SubRefuteFrom 56908320117 (inpA 4031) 7 := transportA (M' := 41875933671) (A' := inpA 4031) [(31,34), (7,10), (1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167
abbrev L272 : List (ℕ × ℕ) := [(117440967,6)]
abbrev I272 : List W := mkInpwA 7633633735 5435818177 L272 (inpA 4031)
abbrev f272 (k : ℕ) (s : St) : Bool := !noptF 7633633735 5435818177 2197815558 68719476735 32 k s.ls s.pz s.ws
abbrev r272 : List St := (I272.sublists.filter (okRoot 68719476735 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c272 : checkNodeS 7633633735 5435818177 2197815558 68719476735 32 32 6 L272 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o272 : r272.all (f272 6) = true := by decide +kernel
lemma s272 : SubRefuteFrom 7633633735 (inpA 4031) 6 := prove_submatAS c272 (bc s254 ball_nil) o272
lemma s273 : SubRefuteFrom 7633661959 (inpA 4031) 6 := transportA (M' := 7633633735) (A' := inpA 4031) [(8,14), (7,13), (6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s272
abbrev L274 : List (ℕ × ℕ) := [(40349204517,6)]
abbrev I274 : List W := mkInpwA 40349356069 5435953185 L274 (inpA 4031)
abbrev f274 (k : ℕ) (s : St) : Bool := !noptF 40349356069 5435953185 34913402884 34359738367 32 k s.ls s.pz s.ws
abbrev r274 : List St := (I274.sublists.filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c274 : checkNodeS 40349356069 5435953185 34913402884 34359738367 32 32 6 L274 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o274 : r274.all (f274 6) = true := by decide +kernel
lemma s274 : SubRefuteFrom 40349356069 (inpA 4031) 6 := prove_submatAS c274 (bc s233 ball_nil) o274
abbrev L275 : List (ℕ × ℕ) := [(2275,5)]
abbrev I275 : List W := mkInpwA 9177315 225 L275 (inpA 4094)
abbrev f275 (k : ℕ) (s : St) : Bool := !noptF 9177315 225 9177090 1048575 32 k s.ls s.pz s.ws
abbrev r275 : List St := (I275.sublists.filter (okRoot 1048575 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c275 : checkNodeS 9177315 225 9177090 1048575 32 32 5 L275 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o275 : r275.all (f275 5) = true := by decide +kernel
lemma s275 : SubRefuteFrom 9177315 (inpA 4094) 5 := prove_submatAS c275 (bc s231 ball_nil) o275
lemma s276 : SubRefuteFrom 7633633287 (inpA 4031) 5 := transportA (M' := 9177315) (A' := inpA 4094) [(30,31), (26,30), (25,26), (24,32), (23,24), (19,25), (18,31), (11,30), (7,26), (6,32), (5,30), (2,5), (1,24), (0,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s275
abbrev L277 : List (ℕ × ℕ) := [(7633633287,6)]
abbrev I277 : List W := mkInpwA 42530242599 5435818017 L277 (inpA 4031)
abbrev f277 (k : ℕ) (s : St) : Bool := !noptF 42530242599 5435818017 37094424582 34359738367 32 k s.ls s.pz s.ws
abbrev r277 : List St := (I277.sublists.filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c277 : checkNodeS 42530242599 5435818017 37094424582 34359738367 32 32 6 L277 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o277 : r277.all (f277 6) = true := by decide +kernel
lemma s277 : SubRefuteFrom 42530242599 (inpA 4031) 6 := prove_submatAS c277 (bc s276 ball_nil) o277
lemma s278 : SubRefuteFrom 7633633728 (inpA 4031) 5 := transportA (M' := 40349204517) (A' := inpA 4031) [(31,35), (25,29), (7,8), (5,7), (2,8), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s233
abbrev L279 : List (ℕ × ℕ) := [(7633633728,6)]
abbrev I279 : List W := mkInpwA 25081939392 5435819200 L279 (inpA 4031)
abbrev f279 (k : ℕ) (s : St) : Bool := !noptF 25081939392 5435819200 19646120192 68719476735 32 k s.ls s.pz s.ws
abbrev r279 : List St := (I279.sublists.filter (okRoot 68719476735 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c279 : checkNodeS 25081939392 5435819200 19646120192 68719476735 32 32 6 L279 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o279 : r279.all (f279 6) = true := by decide +kernel
lemma s279 : SubRefuteFrom 25081939392 (inpA 4031) 6 := prove_submatAS c279 (bc s278 ball_nil) o279
lemma s280 : SubRefuteFrom 42530402304 (inpA 4031) 6 := transportA (M' := 25081939392) (A' := inpA 4031) [(34,35), (28,29), (10,17), (8,14), (7,13), (6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s279
lemma s281 : SubRefuteFrom 117469191 (inpA 4031) 5 := transportA (M' := 620759397) (A' := inpA 4094) [(25,29), (24,25), (14,25), (13,25), (12,13), (11,12), (8,25), (6,13), (5,12), (2,24), (1,5), (0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s14
abbrev L282 : List (ℕ × ℕ) := [(7633661959,7),(40349356069,7),(41876090919,7),(42530242599,7),(42530402304,7),(117469191,6)]
abbrev I282 : List W := mkInpwA 42530402343 5435961377 L282 (inpA 4031)
abbrev f282 (k : ℕ) (s : St) : Bool := !noptF 42530402343 5435961377 37094440966 18446744073709551615 34905131040 k s.ls s.pz s.ws
abbrev r282 : List St := (I282.sublists.filter (okRoot 18446744073709551615 34905131040 37069658209 8)).map (fun l => ⟨0, Nat.sub 37069658209 (sumC l), l⟩)
lemma c282 : checkNodeS 42530402343 5435961377 37094440966 18446744073709551615 34905131040 37069658209 8 L282 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o282 : r282.all (f282 8) = true := by decide +kernel
lemma s282 : SubRefuteFrom 42530402343 (inpA 4031) 8 := prove_submatAS c282 (bc s273 (bc s274 (bc s187 (bc s277 (bc s280 (bc s281 ball_nil)))))) o282
lemma s283 : SubRefuteFrom 25082033600 (inpA 4031) 8 := transportA (M' := 42530402343) (A' := inpA 4031) [(34,35), (31,34), (28,29), (25,28), (16,17), (10,13), (8,14), (7,16), (6,12), (5,13), (2,14), (1,16), (0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s282
lemma s284 : SubRefuteFrom 22900899861 (inpA 4031) 5 := transportA (M' := 9177315) (A' := inpA 4094) [(30,34), (28,32), (24,32), (23,30), (19,28), (18,34), (11,24), (7,26), (6,32), (5,30), (4,5), (2,24), (1,24), (0,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s275
lemma s285 : SubRefuteFrom 57982283136 (inpA 4063) 8 := transportA (M' := 654313959) (A' := inpA 4079) [(34,35), (32,35), (29,34), (26,32), (25,35), (24,31), (16,17), (13,16), (11,16), (10,17), (8,14), (7,17), (6,13), (5,10), (2,8), (1,11), (0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s223
abbrev L286 : List (ℕ × ℕ) := [(238551950,7)]
abbrev I286 : List W := mkInpwA 783813550 201327272 L286 (inpA 4087)
abbrev f286 (k : ℕ) (s : St) : Bool := !noptF 783813550 201327272 582486278 1152921504606846975 32 k s.ls s.pz s.ws
abbrev r286 : List St := (I286.sublists.filter (okRoot 1152921504606846975 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c286 : checkNodeS 783813550 201327272 582486278 1152921504606846975 32 32 7 L286 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o286 : r286.all (f286 7) = true := by decide +kernel
lemma s286 : SubRefuteFrom 783813550 (inpA 4087) 7 := prove_submatAS c286 (bc s84 ball_nil) o286
lemma s287 : SubRefuteFrom 783999022 (inpA 4087) 7 := transportA (M' := 255591375) (A' := inpA 4087) [(24,29), (18,23), (15,17), (14,17), (13,17), (9,15), (8,14), (7,13), (6,17), (0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s102
lemma s288 : SubRefuteFrom 784001920 (inpA 4087) 7 := transportA (M' := 255591375) (A' := inpA 4087) [(25,29), (24,25), (19,23), (18,19), (13,17), (11,17), (9,15), (8,14), (7,17), (6,13), (3,9), (2,8), (1,11), (0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s102
lemma s289 : SubRefuteFrom 238608398 (inpA 4087) 6 := transportA (M' := 238551950) (A' := inpA 4087) [(9,15), (8,14), (7,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma s290 : SubRefuteFrom 715655850 (inpA 4087) 6 := transportA (M' := 238551950) (A' := inpA 4087) [(26,29), (20,23), (8,11), (5,29), (3,27), (2,29), (1,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma s291 : SubRefuteFrom 749914880 (inpA 4087) 6 := transportA (M' := 238551950) (A' := inpA 4087) [(25,29), (20,23), (19,20), (17,26), (15,27), (14,29), (11,29), (9,27), (8,29), (7,26), (3,9), (2,11), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
abbrev L292 : List (ℕ × ℕ) := [(9320675,6)]
abbrev I292 : List W := mkInpwA 10385895 143585 L292 (inpA 4087)
abbrev f292 (k : ℕ) (s : St) : Bool := !noptF 10385895 143585 10242310 9223372036854775807 32 k s.ls s.pz s.ws
abbrev r292 : List St := (I292.sublists.filter (okRoot 9223372036854775807 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c292 : checkNodeS 10385895 143585 10242310 9223372036854775807 32 32 6 L292 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o292 : r292.all (f292 6) = true := by decide +kernel
lemma s292 : SubRefuteFrom 10385895 (inpA 4087) 6 := prove_submatAS c292 (bc s248 ball_nil) o292
lemma s293 : SubRefuteFrom 12250030 (inpA 4087) 6 := transportA (M' := 10385895) (A' := inpA 4087) [(18,21), (12,15), (6,9), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s292
abbrev L294 : List (ℕ × ℕ) := [(117440967,6)]
abbrev I294 : List W := mkInpwA 654313959 67109089 L294 (inpA 4095)
abbrev f294 (k : ℕ) (s : St) : Bool := !noptF 654313959 67109089 587204870 34359738367 32 k s.ls s.pz s.ws
abbrev r294 : List St := (I294.sublists.filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c294 : checkNodeS 654313959 67109089 587204870 34359738367 32 32 6 L294 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o294 : r294.all (f294 6) = true := by decide +kernel
lemma s294 : SubRefuteFrom 654313959 (inpA 4095) 6 := prove_submatAS c294 (bc s185 ball_nil) o294
lemma s295 : SubRefuteFrom 637692326 (inpA 4087) 6 := transportA (M' := 654313959) (A' := inpA 4095) [(17,24), (14,17), (8,29), (6,17), (5,7), (2,25), (0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s294
abbrev L296 : List (ℕ × ℕ) := [(783813550,8),(783999022,8),(784001920,8),(238608398,7),(715655850,7),(749914880,7),(12250030,7),(637692326,7)]
abbrev I296 : List W := mkInpwA 784001966 201499304 L296 (inpA 4087)
abbrev f296 (k : ℕ) (s : St) : Bool := !noptF 784001966 201499304 582502662 0x7ffffffffffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev r296 : List St := (I296.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 142971416741920 151907130284129 9)).map (fun l => ⟨0, Nat.sub 151907130284129 (sumC l), l⟩)
lemma c296 : checkNodeS 784001966 201499304 582502662 0x7ffffffffffffffffffffffff 142971416741920 151907130284129 9 L296 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o296 : r296.all (f296 9) = true := by decide +kernel
lemma s296 : SubRefuteFrom 784001966 (inpA 4087) 9 := prove_submatAS c296 (bc s286 (bc s287 (bc s288 (bc s289 (bc s290 (bc s291 (bc s293 (bc s295 ball_nil)))))))) o296
lemma s297 : SubRefuteFrom 49404373934 (inpA 4087) 9 := transportA (M' := 784001966) (A' := inpA 4087) [(29,35), (27,33), (26,32), (25,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s296
abbrev L298 : List (ℕ × ℕ) := [(13315250,7)]
abbrev I298 : List W := mkInpwA 13581555 144609 L298 (inpA 4087)
abbrev f298 (k : ℕ) (s : St) : Bool := !noptF 13581555 144609 13436946 18446744073709551615 32 k s.ls s.pz s.ws
abbrev r298 : List St := (I298.sublists.filter (okRoot 18446744073709551615 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c298 : checkNodeS 13581555 144609 13436946 18446744073709551615 32 32 7 L298 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o298 : r298.all (f298 7) = true := by decide +kernel
lemma s298 : SubRefuteFrom 13581555 (inpA 4087) 7 := prove_submatAS c298 (bc s69 ball_nil) o298
lemma s299 : SubRefuteFrom 16361718720 (inpA 4087) 7 := transportA (M' := 13581555) (A' := inpA 4087) [(32,33), (31,32), (30,31), (27,30), (26,33), (25,27), (23,25), (22,26), (21,26), (20,25), (19,21), (18,21), (17,32), (16,31), (13,30), (12,33), (11,27), (10,24), (9,24), (8,27), (7,9), (6,9), (5,26), (4,25), (1,24), (0,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s298
lemma s300 : SubRefuteFrom 7518028231 (inpA 4087) 6 := transportA (M' := 238551950) (A' := inpA 4087) [(31,32), (30,31), (27,30), (26,32), (25,31), (18,21), (6,9), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma s301 : SubRefuteFrom 15036056462 (inpA 4087) 6 := transportA (M' := 238551950) (A' := inpA 4087) [(27,33), (26,32), (25,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma s302 : SubRefuteFrom 16361717775 (inpA 4087) 6 := transportA (M' := 10385895) (A' := inpA 4087) [(30,32), (27,33), (24,26), (23,27), (21,27), (19,20), (18,21), (17,30), (14,31), (13,32), (12,33), (11,24), (8,25), (7,26), (6,27), (3,5), (1,2), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s292
lemma s303 : SubRefuteFrom 14180155405 (inpA 4087) 5 := transportA (M' := 9320675) (A' := inpA 4087) [(30,32), (27,30), (26,33), (23,26), (21,27), (20,26), (19,21), (18,21), (17,32), (13,30), (12,33), (11,24), (7,27), (6,26), (5,26), (3,5), (2,24), (1,24), (0,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s248
lemma s304 : SubRefuteFrom 12848241 (inpA 4087) 4 := transportA (M' := 9177315) (A' := inpA 4087) [(19,22), (7,10), (1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s67
abbrev L305 : List (ℕ × ℕ) := [(12848241,5)]
abbrev I305 : List W := mkInpwA 13048945 136289 L305 (inpA 4087)
abbrev f305 (k : ℕ) (s : St) : Bool := !noptF 13048945 136289 12912656 68719476735 32 k s.ls s.pz s.ws
abbrev r305 : List St := (I305.sublists.filter (okRoot 68719476735 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c305 : checkNodeS 13048945 136289 12912656 68719476735 32 32 5 L305 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o305 : r305.all (f305 5) = true := by decide +kernel
lemma s305 : SubRefuteFrom 13048945 (inpA 4087) 5 := prove_submatAS c305 (bc s304 ball_nil) o305
lemma s306 : SubRefuteFrom 221512525 (inpA 4087) 5 := transportA (M' := 13048945) (A' := inpA 4087) [(26,27), (24,27), (23,26), (22,24), (21,26), (20,24), (18,21), (17,27), (16,26), (12,24), (11,24), (10,26), (9,11), (8,10), (6,27), (3,5), (2,4), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s305
abbrev L307 : List (ℕ × ℕ) := [(255591375,8),(16361718720,8),(7518028231,7),(15036056462,7),(16361717775,7),(14180155405,6),(221512525,6)]
abbrev I307 : List W := mkInpwA 16361718735 14159971017 L307 (inpA 4087)
abbrev f307 (k : ℕ) (s : St) : Bool := !noptF 16361718735 14159971017 2201747718 0xfffffffffffffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev r307 : List St := (I307.sublists.filter (okRoot 0xfffffffffffffffffffffffff 2233928386592 2443342129249 9)).map (fun l => ⟨0, Nat.sub 2443342129249 (sumC l), l⟩)
lemma c307 : checkNodeS 16361718735 14159971017 2201747718 0xfffffffffffffffffffffffff 2233928386592 2443342129249 9 L307 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o307 : r307.all (f307 9) = true := by decide +kernel
lemma s307 : SubRefuteFrom 16361718735 (inpA 4087) 9 := prove_submatAS c307 (bc s102 (bc s299 (bc s300 (bc s301 (bc s302 (bc s303 (bc s306 ball_nil))))))) o307
lemma s308 : SubRefuteFrom 49085156205 (inpA 4087) 9 := transportA (M' := 16361718735) (A' := inpA 4087) [(31,35), (25,29), (19,23), (7,11), (5,11), (3,9), (2,8), (1,11), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s307
abbrev L309 : List (ℕ × ℕ) := [(16361718735,10),(49085156205,10)]
abbrev I309 : List W := mkInpwA 51266718703 14159971049 L309 (inpA 4087)
abbrev f309 (k : ℕ) (s : St) : Bool := !noptF 51266718703 14159971049 37106747654 0x3ffffffffffffffffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev r309 : List St := (I309.sublists.filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 2080 2080 10)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
lemma c309 : checkNodeS 51266718703 14159971049 37106747654 0x3ffffffffffffffffffffffffffffffffffffff 2080 2080 10 L309 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o309 : r309.all (f309 10) = true := by decide +kernel
lemma s309 : SubRefuteFrom 51266718703 (inpA 4087) 10 := prove_submatAS c309 (bc s307 (bc s308 ball_nil)) o309
lemma s310 : SubRefuteFrom 66537905984 (inpA 4087) 10 := transportA (M' := 51266718703) (A' := inpA 4087) [(34,35), (31,35), (28,29), (25,29), (22,23), (19,23), (12,16), (11,16), (10,12), (9,15), (8,14), (7,17), (6,12), (5,10), (3,9), (2,8), (1,11), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s309
lemma s311 : SubRefuteFrom 766958400 (inpA 4087) 7 := transportA (M' := 255591375) (A' := inpA 4087) [(25,29), (19,23), (11,12), (9,15), (8,14), (7,17), (6,12), (3,9), (2,8), (1,11), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s102
lemma s312 : SubRefuteFrom 255651855 (inpA 4087) 7 := transportA (M' := 255591375) (A' := inpA 4087) [(9,15), (8,14), (7,13), (6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s102
abbrev L313 : List (ℕ × ℕ) := [(715655850,7)]
abbrev I313 : List W := mkInpwA 715827882 134390440 L313 (inpA 4087)
abbrev f313 (k : ℕ) (s : St) : Bool := !noptF 715827882 134390440 581437442 72057594037927935 32 k s.ls s.pz s.ws
abbrev r313 : List St := (I313.sublists.filter (okRoot 72057594037927935 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c313 : checkNodeS 715827882 134390440 581437442 72057594037927935 32 32 7 L313 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o313 : r313.all (f313 7) = true := by decide +kernel
lemma s313 : SubRefuteFrom 715827882 (inpA 4087) 7 := prove_submatAS c313 (bc s290 ball_nil) o313
lemma s314 : SubRefuteFrom 117469191 (inpA 4087) 5 := transportA (M' := 117440967) (A' := inpA 4095) [(8,14), (7,13), (6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s185
lemma s315 : SubRefuteFrom 620910912 (inpA 4087) 5 := transportA (M' := 117440967) (A' := inpA 4095) [(25,29), (11,12), (8,14), (7,17), (6,12), (2,8), (1,11), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s185
abbrev L316 : List (ℕ × ℕ) := [(9177315,5),(637692326,7),(117469191,6),(620910912,6)]
abbrev I316 : List W := mkInpwA 664697319 67252449 L316 (inpA 4087)
abbrev f316 (k : ℕ) (s : St) : Bool := !noptF 664697319 67252449 597444870 0xffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev r316 : List St := (I316.sublists.filter (okRoot 0xffffffffffffffffffffffff 8521760 9054307 8)).map (fun l => ⟨0, Nat.sub 9054307 (sumC l), l⟩)
lemma c316 : checkNodeS 664697319 67252449 597444870 0xffffffffffffffffffffffff 8521760 9054307 8 L316 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o316 : r316.all (f316 8) = true := by decide +kernel
lemma s316 : SubRefuteFrom 664697319 (inpA 4087) 8 := prove_submatAS c316 (bc s67 (bc s295 (bc s314 (bc s315 ball_nil)))) o316
abbrev L317 : List (ℕ × ℕ) := [(10385895,7)]
abbrev I317 : List W := mkInpwA 12516335 176873 L317 (inpA 4087)
abbrev f317 (k : ℕ) (s : St) : Bool := !noptF 12516335 176873 12339462 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev r317 : List St := (I317.sublists.filter (okRoot 0xfffffffffffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c317 : checkNodeS 12516335 176873 12339462 0xfffffffffffffffffffffffff 32 32 7 L317 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o317 : r317.all (f317 7) = true := by decide +kernel
lemma s317 : SubRefuteFrom 12516335 (inpA 4087) 7 := prove_submatAS c317 (bc s292 ball_nil) o317
abbrev L318 : List (ℕ × ℕ) := [(784001966,10),(255591375,8),(766958400,8),(255651855,8),(715827882,8),(664697319,9),(12516335,8)]
abbrev I318 : List W := mkInpwA 801045487 201503465 L318 (inpA 4087)
abbrev f318 (k : ℕ) (s : St) : Bool := !noptF 801045487 201503465 599542022 0xfffffffffffffffffffffffffffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev r318 : List St := (I318.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 2233928386592 2372475168928 10)).map (fun l => ⟨0, Nat.sub 2372475168928 (sumC l), l⟩)
lemma c318 : checkNodeS 801045487 201503465 599542022 0xfffffffffffffffffffffffffffffffffffffff 2233928386592 2372475168928 10 L318 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o318 : r318.all (f318 10) = true := by decide +kernel
lemma s318 : SubRefuteFrom 801045487 (inpA 4087) 10 := prove_submatAS c318 (bc s296 (bc s102 (bc s311 (bc s312 (bc s313 (bc s316 (bc s317 ball_nil))))))) o318
lemma s319 : SubRefuteFrom 40358903845 (inpA 4087) 6 := transportA (M' := 13315250) (A' := inpA 4087) [(32,35), (30,32), (29,35), (26,30), (24,29), (23,26), (22,23), (20,26), (19,24), (18,24), (17,32), (16,35), (13,30), (11,29), (10,26), (7,24), (5,26), (4,29), (2,4), (1,24), (0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s69
abbrev L320 : List (ℕ × ℕ) := [(40358903845,7)]
abbrev I320 : List W := mkInpwA 40359055397 5435953185 L320 (inpA 4087)
abbrev f320 (k : ℕ) (s : St) : Bool := !noptF 40359055397 5435953185 34923102212 72057594037927935 32 k s.ls s.pz s.ws
abbrev r320 : List St := (I320.sublists.filter (okRoot 72057594037927935 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c320 : checkNodeS 40359055397 5435953185 34923102212 72057594037927935 32 32 7 L320 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o320 : r320.all (f320 7) = true := by decide +kernel
lemma s320 : SubRefuteFrom 40359055397 (inpA 4087) 7 := prove_submatAS c320 (bc s319 ball_nil) o320
lemma s321 : SubRefuteFrom 7635497408 (inpA 4087) 7 := transportA (M' := 40359055397) (A' := inpA 4087) [(31,35), (25,29), (19,23), (13,17), (7,8), (5,7), (2,8), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s320
lemma s322 : SubRefuteFrom 32220243840 (inpA 4087) 7 := transportA (M' := 255591375) (A' := inpA 4087) [(33,34), (32,34), (27,33), (26,32), (25,34), (24,31), (19,22), (18,19), (13,16), (10,13), (7,10), (6,7), (3,15), (2,14), (1,16), (0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s102
lemma s323 : SubRefuteFrom 16361779200 (inpA 4087) 7 := transportA (M' := 13581555) (A' := inpA 4087) [(31,32), (30,31), (26,30), (25,33), (23,25), (22,26), (21,26), (20,25), (19,21), (18,21), (17,32), (16,31), (15,24), (14,27), (13,30), (12,33), (11,14), (10,13), (7,12), (6,15), (5,26), (4,25), (1,24), (0,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s298
lemma s324 : SubRefuteFrom 511305600 (inpA 4087) 7 := transportA (M' := 255591375) (A' := inpA 4087) [(25,28), (24,25), (19,22), (18,19), (13,16), (10,13), (7,10), (6,7), (3,15), (2,14), (1,16), (0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s102
abbrev L325 : List (ℕ × ℕ) := []
abbrev I325 : List W := mkInpwA 6125015 13505 L325 (inpA 4087)
abbrev f325 (k : ℕ) (s : St) : Bool := !noptF 6125015 13505 6111510 1152921504606846975 0 k s.ls s.pz s.ws
abbrev r325 : List St := (I325.sublists.filter (okRoot 1152921504606846975 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c325 : checkNodeS 6125015 13505 6111510 1152921504606846975 0 0 6 L325 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o325 : r325.all (f325 6) = true := by decide +kernel
lemma s325 : SubRefuteFrom 6125015 (inpA 4087) 6 := prove_submatAS c325 ball_nil o325
lemma s326 : SubRefuteFrom 460173339 (inpA 4087) 6 := transportA (M' := 6125015) (A' := inpA 4087) [(25,27), (22,28), (21,28), (20,22), (19,21), (18,21), (16,24), (14,25), (13,27), (12,28), (10,13), (8,16), (7,12), (6,15), (4,25), (3,28), (2,28), (1,24), (0,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s325
abbrev L327 : List (ℕ × ℕ) := [(460173339,7)]
abbrev I327 : List W := mkInpwA 460175067 134264521 L327 (inpA 4087)
abbrev f327 (k : ℕ) (s : St) : Bool := !noptF 460175067 134264521 325910546 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev r327 : List St := (I327.sublists.filter (okRoot 0xfffffffffffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c327 : checkNodeS 460175067 134264521 325910546 0xfffffffffffffffffffffffff 32 32 7 L327 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o327 : r327.all (f327 7) = true := by decide +kernel
lemma s327 : SubRefuteFrom 460175067 (inpA 4087) 7 := prove_submatAS c327 (bc s326 ball_nil) o327
lemma s328 : SubRefuteFrom 29451204288 (inpA 4087) 7 := transportA (M' := 460175067) (A' := inpA 4087) [(4,34), (3,33), (1,31), (0,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s327
lemma s329 : SubRefuteFrom 31632774976 (inpA 4087) 9 := transportA (M' := 16361718735) (A' := inpA 4087) [(31,34), (25,28), (19,22), (12,16), (10,12), (7,10), (3,15), (2,14), (1,16), (0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s307
abbrev L330 : List (ℕ × ℕ) := [(7635497408,8),(32220243840,8),(16361718720,8),(16361779200,8),(511305600,8),(29451204288,8),(31632774976,10)]
abbrev I330 : List W := mkInpwA 33814345664 14160017088 L330 (inpA 4087)
abbrev f330 (k : ℕ) (s : St) : Bool := !noptF 33814345664 14160017088 19654328576 0xfffffffffffffffffffffffffffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev r330 : List St := (I330.sublists.filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 2233928386592 2236109957282 10)).map (fun l => ⟨0, Nat.sub 2236109957282 (sumC l), l⟩)
lemma c330 : checkNodeS 33814345664 14160017088 19654328576 0xfffffffffffffffffffffffffffffffffffffff 2233928386592 2236109957282 10 L330 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o330 : r330.all (f330 10) = true := by decide +kernel
lemma s330 : SubRefuteFrom 33814345664 (inpA 4087) 10 := prove_submatAS c330 (bc s321 (bc s322 (bc s299 (bc s323 (bc s324 (bc s328 (bc s329 ball_nil))))))) o330
lemma s331 : SubRefuteFrom 51266911168 (inpA 4087) 10 := transportA (M' := 33814345664) (A' := inpA 4087) [(34,35), (28,29), (22,23), (16,17), (11,17), (10,17), (9,15), (8,14), (7,13), (6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s330
lemma s332 : SubRefuteFrom 954437120 (inpA 4087) 6 := transportA (M' := 238551950) (A' := inpA 4087) [(26,29), (25,28), (20,23), (19,22), (17,29), (16,28), (15,27), (11,29), (10,28), (8,11), (7,10), (3,27), (2,29), (1,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma s333 : SubRefuteFrom 52626197617 (inpA 4087) 6 := transportA (M' := 238551950) (A' := inpA 4087) [(34,35), (30,35), (27,34), (26,30), (25,35), (22,23), (21,22), (20,23), (19,22), (18,19), (10,11), (9,10), (8,11), (7,10), (6,7), (5,30), (4,35), (3,30), (2,35), (1,34), (0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma s334 : SubRefuteFrom 15036112910 (inpA 4087) 6 := transportA (M' := 238551950) (A' := inpA 4087) [(27,33), (26,32), (25,31), (9,15), (8,14), (7,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma s335 : SubRefuteFrom 749734700 (inpA 4087) 6 := transportA (M' := 238551950) (A' := inpA 4087) [(26,29), (25,26), (20,23), (19,20), (11,26), (9,27), (8,29), (7,26), (5,8), (3,9), (2,11), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma s336 : SubRefuteFrom 47256177452 (inpA 4087) 6 := transportA (M' := 238551950) (A' := inpA 4087) [(33,35), (27,33), (26,35), (25,32), (20,23), (19,20), (11,32), (9,33), (8,35), (7,32), (5,8), (3,9), (2,11), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma s337 : SubRefuteFrom 954207800 (inpA 4087) 6 := transportA (M' := 238551950) (A' := inpA 4087) [(26,29), (25,28), (20,23), (19,22), (8,11), (7,10), (5,29), (4,28), (3,27), (2,29), (1,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma s338 : SubRefuteFrom 16361779215 (inpA 4087) 9 := transportA (M' := 16361718735) (A' := inpA 4087) [(9,15), (8,14), (7,13), (6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s307
lemma s339 : SubRefuteFrom 15445690 (inpA 4087) 7 := transportA (M' := 13581555) (A' := inpA 4087) [(18,21), (12,15), (6,9), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s298
lemma s340 : SubRefuteFrom 988520506 (inpA 4087) 6 := transportA (M' := 6125015) (A' := inpA 4087) [(28,29), (25,27), (23,28), (22,23), (21,29), (20,22), (19,23), (18,21), (16,29), (14,25), (13,28), (12,27), (10,13), (8,16), (7,17), (6,15), (5,28), (4,25), (3,27), (2,28), (1,29), (0,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s325
lemma s341 : SubRefuteFrom 11184810 (inpA 4087) 5 := transportA (M' := 9320675) (A' := inpA 4087) [(18,21), (12,15), (6,9), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s248
lemma s342 : SubRefuteFrom 14913080 (inpA 4087) 5 := transportA (M' := 13048945) (A' := inpA 4087) [(18,21), (12,15), (6,9), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s305
abbrev L343 : List (ℕ × ℕ) := [(15445690,8),(13315250,7),(715655850,7),(954207800,7),(954437120,7),(988520506,7),(11184810,6),(14913080,6)]
abbrev I343 : List W := mkInpwA 988524218 134391464 L343 (inpA 4087)
abbrev f343 (k : ℕ) (s : St) : Bool := !noptF 988524218 134391464 854132754 0x7ffffffffffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev r343 : List St := (I343.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 142971416741920 156373896276129 9)).map (fun l => ⟨0, Nat.sub 156373896276129 (sumC l), l⟩)
lemma c343 : checkNodeS 988524218 134391464 854132754 0x7ffffffffffffffffffffffff 142971416741920 156373896276129 9 L343 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o343 : r343.all (f343 9) = true := by decide +kernel
lemma s343 : SubRefuteFrom 988524218 (inpA 4087) 9 := prove_submatAS c343 (bc s339 (bc s69 (bc s290 (bc s337 (bc s332 (bc s340 (bc s341 (bc s342 ball_nil)))))))) o343
lemma s344 : SubRefuteFrom 54774414579 (inpA 4087) 9 := transportA (M' := 988524218) (A' := inpA 4087) [(30,31), (29,35), (28,34), (27,30), (25,31), (18,21), (12,15), (6,9), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s343
lemma s345 : SubRefuteFrom 477218560 (inpA 4087) 6 := transportA (M' := 238551950) (A' := inpA 4087) [(25,28), (20,22), (19,20), (16,26), (14,16), (10,14), (9,27), (8,28), (7,26), (3,15), (2,16), (1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
abbrev L346 : List (ℕ × ℕ) := [(40349204517,7)]
abbrev I346 : List W := mkInpwA 42530242599 5435818017 L346 (inpA 4094)
abbrev f346 (k : ℕ) (s : St) : Bool := !noptF 42530242599 5435818017 37094424582 34359738367 32 k s.ls s.pz s.ws
abbrev r346 : List St := (I346.sublists.filter (okRoot 34359738367 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c346 : checkNodeS 42530242599 5435818017 37094424582 34359738367 32 32 7 L346 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o346 : r346.all (f346 7) = true := by decide +kernel
lemma s346 : SubRefuteFrom 42530242599 (inpA 4094) 7 := prove_submatAS c346 (bc s37 ball_nil) o346
lemma s347 : SubRefuteFrom 2730 (inpA 4094) 4 := transportA (M' := 2275) (A' := inpA 4094) [(6,9), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s231
abbrev L348 : List (ℕ × ℕ) := [(2730,5)]
abbrev I348 : List W := mkInpwA 704645802 134218408 L348 (inpA 4094)
abbrev f348 (k : ℕ) (s : St) : Bool := !noptF 704645802 134218408 570427394 1048575 32 k s.ls s.pz s.ws
abbrev r348 : List St := (I348.sublists.filter (okRoot 1048575 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c348 : checkNodeS 704645802 134218408 570427394 1048575 32 32 5 L348 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o348 : r348.all (f348 5) = true := by decide +kernel
lemma s348 : SubRefuteFrom 704645802 (inpA 4094) 5 := prove_submatAS c348 (bc s347 ball_nil) o348
lemma s349 : SubRefuteFrom 37580966115 (inpA 4094) 5 := transportA (M' := 704645802) (A' := inpA 4094) [(30,31), (29,35), (27,30), (25,31), (6,9), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s348
lemma s350 : SubRefuteFrom 40802191782 (inpA 4094) 5 := transportA (M' := 637536678) (A' := inpA 4094) [(29,35), (26,32), (25,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s57
lemma s351 : SubRefuteFrom 587204835 (inpA 4094) 5 := transportA (M' := 9177315) (A' := inpA 4094) [(23,29), (19,25), (18,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s275
lemma s352 : SubRefuteFrom 39728449893 (inpA 4094) 5 := transportA (M' := 704645802) (A' := inpA 4094) [(29,35), (27,32), (25,30), (11,35), (9,30), (8,9), (7,32), (6,7), (2,3), (1,2), (0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s348
abbrev L353 : List (ℕ × ℕ) := [(40349204517,7),(42530242599,8),(117440967,6),(37580966115,6),(637536678,6),(40802191782,6),(587204835,6),(39728449893,6),(620759397,6)]
abbrev I353 : List W := mkInpwA 42530245095 5435818209 L353 (inpA 4094)
abbrev f353 (k : ℕ) (s : St) : Bool := !noptF 42530245095 5435818209 37094426886 9223372036854775807 9150170671482912 k s.ls s.pz s.ws
abbrev r353 : List St := (I353.sublists.filter (okRoot 9223372036854775807 9150170671482912 10007999171934306 9)).map (fun l => ⟨0, Nat.sub 10007999171934306 (sumC l), l⟩)
lemma c353 : checkNodeS 42530245095 5435818209 37094426886 9223372036854775807 9150170671482912 10007999171934306 9 L353 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o353 : r353.all (f353 9) = true := by decide +kernel
lemma s353 : SubRefuteFrom 42530245095 (inpA 4094) 9 := prove_submatAS c353 (bc s37 (bc s346 (bc s111 (bc s349 (bc s57 (bc s350 (bc s351 (bc s352 (bc s14 ball_nil))))))))) o353
lemma s354 : SubRefuteFrom 57797729600 (inpA 4091) 9 := transportA (M' := 42530245095) (A' := inpA 4094) [(31,34), (25,28), (16,17), (12,16), (10,12), (7,10), (5,17), (2,14), (1,16), (0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s353
lemma s355 : SubRefuteFrom 57797512565 (inpA 4093) 9 := transportA (M' := 42530245095) (A' := inpA 4094) [(34,35), (31,35), (28,29), (25,29), (7,10), (5,10), (4,11), (2,8), (1,11), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s353
abbrev L356 : List (ℕ × ℕ) := [(117440967,6)]
abbrev I356 : List W := mkInpwA 7633633735 5435818177 L356 (inpA 4095)
abbrev f356 (k : ℕ) (s : St) : Bool := !noptF 7633633735 5435818177 2197815558 68719476735 32 k s.ls s.pz s.ws
abbrev r356 : List St := (I356.sublists.filter (okRoot 68719476735 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c356 : checkNodeS 7633633735 5435818177 2197815558 68719476735 32 32 6 L356 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o356 : r356.all (f356 6) = true := by decide +kernel
lemma s356 : SubRefuteFrom 7633633735 (inpA 4095) 6 := prove_submatAS c356 (bc s185 ball_nil) o356
lemma s357 : SubRefuteFrom 40349206885 (inpA 4095) 6 := transportA (M' := 7633633735) (A' := inpA 4095) [(31,35), (25,29), (7,11), (5,11), (2,8), (1,11), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s356
abbrev L358 : List (ℕ × ℕ) := []
abbrev I358 : List W := mkInpwA 158118 139424 L358 (inpA 4095)
abbrev f358 (k : ℕ) (s : St) : Bool := !noptF 158118 139424 18694 1048575 0 k s.ls s.pz s.ws
abbrev r358 : List St := (I358.sublists.filter (okRoot 1048575 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c358 : checkNodeS 158118 139424 18694 1048575 0 0 4 L358 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o358 : r358.all (f358 4) = true := by decide +kernel
lemma s358 : SubRefuteFrom 158118 (inpA 4095) 4 := prove_submatAS c358 ball_nil o358
abbrev L359 : List (ℕ × ℕ) := [(208050,6),(158118,5)]
abbrev I359 : List W := mkInpwA 224694 140448 L359 (inpA 4095)
abbrev f359 (k : ℕ) (s : St) : Bool := !noptF 224694 140448 84246 34359738367 2080 k s.ls s.pz s.ws
abbrev r359 : List St := (I359.sublists.filter (okRoot 34359738367 2080 2144 6)).map (fun l => ⟨0, Nat.sub 2144 (sumC l), l⟩)
lemma c359 : checkNodeS 224694 140448 84246 34359738367 2080 2144 6 L359 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o359 : r359.all (f359 6) = true := by decide +kernel
lemma s359 : SubRefuteFrom 224694 (inpA 4095) 6 := prove_submatAS c359 (bc s170 (bc s358 ball_nil)) o359
lemma s360 : SubRefuteFrom 42530242599 (inpA 4095) 6 := transportA (M' := 224694) (A' := inpA 4095) [(32,35), (25,29), (24,29), (17,32), (16,35), (14,31), (13,30), (11,25), (10,26), (8,24), (7,29), (5,26), (4,29), (2,25), (1,24), (0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s359
lemma s361 : SubRefuteFrom 42530245056 (inpA 4095) 6 := transportA (M' := 224694) (A' := inpA 4095) [(32,35), (31,35), (24,29), (17,32), (16,31), (14,35), (13,30), (10,24), (8,11), (7,24), (6,24), (5,26), (4,25), (2,29), (1,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s359
lemma s362 : SubRefuteFrom 238551936 (inpA 4095) 4 := transportA (M' := 158118) (A' := inpA 4095) [(25,26), (21,25), (20,26), (19,20), (17,27), (14,21), (13,19), (11,25), (9,19), (8,19), (5,26), (2,20), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s358
abbrev L363 : List (ℕ × ℕ) := [(238551936,5)]
abbrev I363 : List W := mkInpwA 238551950 201327240 L363 (inpA 4095)
abbrev f363 (k : ℕ) (s : St) : Bool := !noptF 238551950 201327240 37224710 34359738367 32 k s.ls s.pz s.ws
abbrev r363 : List St := (I363.sublists.filter (okRoot 34359738367 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c363 : checkNodeS 238551950 201327240 37224710 34359738367 32 32 5 L363 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o363 : r363.all (f363 5) = true := by decide +kernel
lemma s363 : SubRefuteFrom 238551950 (inpA 4095) 5 := prove_submatAS c363 (bc s362 ball_nil) o363
lemma s364 : SubRefuteFrom 38168168675 (inpA 4095) 5 := transportA (M' := 238551950) (A' := inpA 4095) [(30,31), (27,35), (26,30), (25,31), (24,25), (21,24), (20,29), (19,25), (9,11), (8,11), (6,8), (5,30), (3,30), (2,35), (1,31), (0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s363
abbrev L365 : List (ℕ × ℕ) := []
abbrev I365 : List W := mkInpwA 637536678 67109024 L365 (inpA 4095)
abbrev f365 (k : ℕ) (s : St) : Bool := !noptF 637536678 67109024 570427654 262143 0 k s.ls s.pz s.ws
abbrev r365 : List St := (I365.sublists.filter (okRoot 262143 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
lemma c365 : checkNodeS 637536678 67109024 570427654 262143 0 0 4 L365 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o365 : r365.all (f365 4) = true := by decide +kernel
lemma s365 : SubRefuteFrom 637536678 (inpA 4095) 4 := prove_submatAS c365 ball_nil o365
abbrev L366 : List (ℕ × ℕ) := [(637536678,5)]
abbrev I366 : List W := mkInpwA 905973174 67110048 L366 (inpA 4095)
abbrev f366 (k : ℕ) (s : St) : Bool := !noptF 905973174 67110048 838863126 4294967295 32 k s.ls s.pz s.ws
abbrev r366 : List St := (I366.sublists.filter (okRoot 4294967295 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c366 : checkNodeS 905973174 67110048 838863126 4294967295 32 32 5 L366 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o366 : r366.all (f366 5) = true := by decide +kernel
lemma s366 : SubRefuteFrom 905973174 (inpA 4095) 5 := prove_submatAS c366 (bc s365 ball_nil) o366
lemma s367 : SubRefuteFrom 41439725990 (inpA 4095) 5 := transportA (M' := 905973174) (A' := inpA 4095) [(28,35), (25,29), (11,25), (10,32), (8,25), (7,26), (5,7), (4,31), (2,25), (1,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s366
abbrev L368 : List (ℕ × ℕ) := [(654313959,7),(7633633735,7),(40349206885,7),(42530242599,7),(42530245056,7),(38168168675,6),(41439725990,6)]
abbrev I368 : List W := mkInpwA 42530245095 5435818209 L368 (inpA 4095)
abbrev f368 (k : ℕ) (s : St) : Bool := !noptF 42530245095 5435818209 37094426886 9223372036854775807 2233928386592 k s.ls s.pz s.ws
abbrev r368 : List St := (I368.sublists.filter (okRoot 9223372036854775807 2233928386592 2373531867233 8)).map (fun l => ⟨0, Nat.sub 2373531867233 (sumC l), l⟩)
lemma c368 : checkNodeS 42530245095 5435818209 37094426886 9223372036854775807 2233928386592 2373531867233 8 L368 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o368 : r368.all (f368 8) = true := by decide +kernel
lemma s368 : SubRefuteFrom 42530245095 (inpA 4095) 8 := prove_submatAS c368 (bc s294 (bc s356 (bc s357 (bc s360 (bc s361 (bc s364 (bc s367 ball_nil))))))) o368
lemma s369 : SubRefuteFrom 57797729600 (inpA 4095) 8 := transportA (M' := 42530245095) (A' := inpA 4095) [(31,34), (25,28), (16,17), (12,16), (10,12), (7,10), (5,17), (2,14), (1,16), (0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s368
lemma s370 : SubRefuteFrom 40349204517 (inpA 4095) 5 := transportA (M' := 208050) (A' := inpA 4095) [(32,35), (17,32), (16,35), (13,30), (11,29), (10,26), (7,24), (5,26), (4,29), (2,4), (1,24), (0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s170
abbrev L371 : List (ℕ × ℕ) := [(40349204517,6)]
abbrev I371 : List W := mkInpwA 40349356069 5435953185 L371 (inpA 4095)
abbrev f371 (k : ℕ) (s : St) : Bool := !noptF 40349356069 5435953185 34913402884 34359738367 32 k s.ls s.pz s.ws
abbrev r371 : List St := (I371.sublists.filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c371 : checkNodeS 40349356069 5435953185 34913402884 34359738367 32 32 6 L371 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o371 : r371.all (f371 6) = true := by decide +kernel
lemma s371 : SubRefuteFrom 40349356069 (inpA 4095) 6 := prove_submatAS c371 (bc s370 ball_nil) o371
lemma s372 : SubRefuteFrom 637689894 (inpA 4095) 5 := transportA (M' := 117440967) (A' := inpA 4095) [(24,29), (14,17), (13,17), (8,14), (7,13), (6,17), (0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s185
abbrev L373 : List (ℕ × ℕ) := [(637689894,6)]
abbrev I373 : List W := mkInpwA 41439879206 4362215456 L373 (inpA 4095)
abbrev f373 (k : ℕ) (s : St) : Bool := !noptF 41439879206 4362215456 37077663750 34359738367 32 k s.ls s.pz s.ws
abbrev r373 : List St := (I373.sublists.filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c373 : checkNodeS 41439879206 4362215456 37077663750 34359738367 32 32 6 L373 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o373 : r373.all (f373 6) = true := by decide +kernel
lemma s373 : SubRefuteFrom 41439879206 (inpA 4095) 6 := prove_submatAS c373 (bc s372 ball_nil) o373
abbrev L374 : List (ℕ × ℕ) := [(117440967,6)]
abbrev I374 : List W := mkInpwA 251659215 201327305 L374 (inpA 4095)
abbrev f374 (k : ℕ) (s : St) : Bool := !noptF 251659215 201327305 50331910 34359738367 32 k s.ls s.pz s.ws
abbrev r374 : List St := (I374.sublists.filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c374 : checkNodeS 251659215 201327305 50331910 34359738367 32 32 6 L374 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o374 : r374.all (f374 6) = true := by decide +kernel
lemma s374 : SubRefuteFrom 251659215 (inpA 4095) 6 := prove_submatAS c374 (bc s185 ball_nil) o374
lemma s375 : SubRefuteFrom 41876090919 (inpA 4095) 6 := transportA (M' := 251659215) (A' := inpA 4095) [(30,35), (27,30), (26,32), (25,31), (24,35), (12,17), (9,12), (8,14), (7,13), (6,17), (3,5), (0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s374
lemma s376 : SubRefuteFrom 117469191 (inpA 4095) 5 := transportA (M' := 117440967) (A' := inpA 4095) [(8,14), (7,13), (6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s185
lemma s377 : SubRefuteFrom 7633661952 (inpA 4095) 5 := transportA (M' := 208050) (A' := inpA 4095) [(26,30), (25,26), (24,26), (17,32), (16,31), (14,25), (13,30), (12,24), (11,14), (10,13), (7,12), (5,26), (4,25), (1,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s170
lemma s378 : SubRefuteFrom 40349356032 (inpA 4095) 5 := transportA (M' := 208050) (A' := inpA 4095) [(30,32), (29,32), (24,26), (17,32), (16,35), (14,29), (13,30), (12,24), (11,14), (10,17), (7,12), (5,26), (4,29), (1,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s170
abbrev L379 : List (ℕ × ℕ) := [(40349356069,7),(41439879206,7),(41876090919,7),(42530242599,7),(117469191,6),(637689894,6),(7633661952,6),(40349356032,6)]
abbrev I379 : List W := mkInpwA 42530402343 5435961377 L379 (inpA 4095)
abbrev f379 (k : ℕ) (s : St) : Bool := !noptF 42530402343 5435961377 37094440966 18446744073709551615 142971416741920 k s.ls s.pz s.ws
abbrev r379 : List St := (I379.sublists.filter (okRoot 18446744073709551615 142971416741920 151907130021985 8)).map (fun l => ⟨0, Nat.sub 151907130021985 (sumC l), l⟩)
lemma c379 : checkNodeS 42530402343 5435961377 37094440966 18446744073709551615 142971416741920 151907130021985 8 L379 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o379 : r379.all (f379 8) = true := by decide +kernel
lemma s379 : SubRefuteFrom 42530402343 (inpA 4095) 8 := prove_submatAS c379 (bc s371 (bc s373 (bc s375 (bc s360 (bc s376 (bc s372 (bc s377 (bc s378 ball_nil)))))))) o379
abbrev L380 : List (ℕ × ℕ) := [(208050,6)]
abbrev I380 : List W := mkInpwA 212211 144609 L380 (inpA 4095)
abbrev f380 (k : ℕ) (s : St) : Bool := !noptF 212211 144609 67602 4294967295 32 k s.ls s.pz s.ws
abbrev r380 : List St := (I380.sublists.filter (okRoot 4294967295 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c380 : checkNodeS 212211 144609 67602 4294967295 32 32 6 L380 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o380 : r380.all (f380 6) = true := by decide +kernel
lemma s380 : SubRefuteFrom 212211 (inpA 4095) 6 := prove_submatAS c380 (bc s170 ball_nil) o380
lemma s381 : SubRefuteFrom 49073356845 (inpA 4095) 6 := transportA (M' := 212211) (A' := inpA 4095) [(33,35), (32,33), (30,33), (26,27), (24,29), (17,32), (16,35), (13,30), (12,33), (11,24), (10,26), (7,27), (6,29), (5,26), (4,29), (3,4), (2,24), (1,24), (0,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s380
abbrev L382 : List (ℕ × ℕ) := [(40349356069,7),(49073356845,7)]
abbrev I382 : List W := mkInpwA 49073541165 14160138281 L382 (inpA 4095)
abbrev f382 (k : ℕ) (s : St) : Bool := !noptF 49073541165 14160138281 34913402884 36028797018963967 2080 k s.ls s.pz s.ws
abbrev r382 : List St := (I382.sublists.filter (okRoot 36028797018963967 2080 2080 7)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
lemma c382 : checkNodeS 49073541165 14160138281 34913402884 36028797018963967 2080 2080 7 L382 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o382 : r382.all (f382 7) = true := by decide +kernel
lemma s382 : SubRefuteFrom 49073541165 (inpA 4095) 7 := prove_submatAS c382 (bc s371 (bc s381 ball_nil)) o382
lemma s383 : SubRefuteFrom 771940398 (inpA 4095) 6 := transportA (M' := 251659215) (A' := inpA 4095) [(24,29), (15,17), (14,17), (13,17), (9,15), (8,14), (7,13), (6,17), (0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s374
abbrev L384 : List (ℕ × ℕ) := [(771940398,7),(41439879206,7)]
abbrev I384 : List W := mkInpwA 50164064302 13086400552 L384 (inpA 4095)
abbrev f384 (k : ℕ) (s : St) : Bool := !noptF 50164064302 13086400552 37077663750 9223372036854775807 2080 k s.ls s.pz s.ws
abbrev r384 : List St := (I384.sublists.filter (okRoot 9223372036854775807 2080 2080 7)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
lemma c384 : checkNodeS 50164064302 13086400552 37077663750 9223372036854775807 2080 2080 7 L384 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o384 : r384.all (f384 7) = true := by decide +kernel
lemma s384 : SubRefuteFrom 50164064302 (inpA 4095) 7 := prove_submatAS c384 (bc s383 (bc s373 ball_nil)) o384
abbrev L385 : List (ℕ × ℕ) := [(212211,7),(224694,7)]
abbrev I385 : List W := mkInpwA 228855 144609 L385 (inpA 4095)
abbrev f385 (k : ℕ) (s : St) : Bool := !noptF 228855 144609 84246 72057594037927935 2080 k s.ls s.pz s.ws
abbrev r385 : List St := (I385.sublists.filter (okRoot 72057594037927935 2080 2080 7)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
lemma c385 : checkNodeS 228855 144609 84246 72057594037927935 2080 2080 7 L385 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o385 : r385.all (f385 7) = true := by decide +kernel
lemma s385 : SubRefuteFrom 228855 (inpA 4095) 7 := prove_submatAS c385 (bc s380 (bc s359 ball_nil)) o385
lemma s386 : SubRefuteFrom 51254394927 (inpA 4095) 7 := transportA (M' := 228855) (A' := inpA 4095) [(33,35), (32,33), (31,33), (30,33), (27,29), (26,29), (25,27), (24,29), (17,32), (16,35), (14,31), (13,30), (12,33), (11,25), (10,26), (8,24), (7,27), (6,29), (5,26), (4,29), (3,4), (2,25), (1,24), (0,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s385
lemma s387 : SubRefuteFrom 251719695 (inpA 4095) 6 := transportA (M' := 251659215) (A' := inpA 4095) [(9,15), (8,14), (7,13), (6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s374
lemma s388 : SubRefuteFrom 16357847040 (inpA 4095) 6 := transportA (M' := 212211) (A' := inpA 4095) [(32,33), (31,33), (27,33), (25,26), (24,25), (17,32), (16,31), (15,24), (14,27), (13,30), (12,33), (11,14), (10,13), (7,12), (6,15), (5,26), (4,25), (1,24), (0,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s380
lemma s389 : SubRefuteFrom 49392312366 (inpA 4095) 6 := transportA (M' := 251659215) (A' := inpA 4095) [(33,35), (32,35), (31,35), (27,33), (26,32), (25,31), (24,35), (15,17), (14,17), (13,17), (9,15), (8,14), (7,13), (6,17), (0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s374
abbrev L390 : List (ℕ × ℕ) := [(42530402343,9),(49073541165,8),(50164064302,8),(51254394927,8),(251719695,7),(16357847040,7),(49392312366,7)]
abbrev I390 : List W := mkInpwA 51254587439 14160146473 L390 (inpA 4095)
abbrev f390 (k : ℕ) (s : St) : Bool := !noptF 51254587439 14160146473 37094440966 0xffffffffffffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev r390 : List St := (I390.sublists.filter (okRoot 0xffffffffffffffffffffffff 2233928386592 2373548644448 9)).map (fun l => ⟨0, Nat.sub 2373548644448 (sumC l), l⟩)
lemma c390 : checkNodeS 51254587439 14160146473 37094440966 0xffffffffffffffffffffffff 2233928386592 2373548644448 9 L390 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o390 : r390.all (f390 9) = true := by decide +kernel
lemma s390 : SubRefuteFrom 51254587439 (inpA 4095) 9 := prove_submatAS c390 (bc s379 (bc s382 (bc s384 (bc s386 (bc s387 (bc s388 (bc s389 ball_nil))))))) o390
lemma s391 : SubRefuteFrom 33806219200 (inpA 4095) 9 := transportA (M' := 51254587439) (A' := inpA 4095) [(34,35), (31,34), (28,29), (25,28), (16,17), (10,13), (9,15), (8,14), (7,16), (6,12), (5,13), (3,15), (2,14), (1,16), (0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s390
lemma s392 : SubRefuteFrom 839068850 (inpA 4095) 6 := transportA (M' := 224694) (A' := inpA 4095) [(28,29), (25,28), (14,25), (8,29), (7,17), (5,10), (2,28), (1,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s359
lemma s393 : SubRefuteFrom 369190272 (inpA 4095) 5 := transportA (M' := 117440967) (A' := inpA 4095) [(25,28), (24,25), (13,16), (10,13), (7,10), (6,7), (2,14), (1,16), (0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s185
lemma s394 : SubRefuteFrom 637692288 (inpA 4095) 5 := transportA (M' := 117440967) (A' := inpA 4095) [(25,29), (24,25), (13,17), (11,17), (8,14), (7,17), (6,13), (2,8), (1,11), (0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s185
lemma s395 : SubRefuteFrom 872631604 (inpA 4095) 5 := transportA (M' := 905973174) (A' := inpA 4095) [(28,29), (26,29), (25,29), (17,25), (16,26), (14,29), (11,29), (10,17), (8,11), (7,26), (5,26), (4,14), (2,8), (1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s366
abbrev L396 : List (ℕ × ℕ) := [(224694,7),(839068850,7),(369190272,6),(637689894,6),(637692288,6),(872631604,6),(905973174,6)]
abbrev I396 : List W := mkInpwA 906194358 67249312 L396 (inpA 4095)
abbrev f396 (k : ℕ) (s : St) : Bool := !noptF 906194358 67249312 838945046 1152921504606846975 2233928386592 k s.ls s.pz s.ws
abbrev r396 : List St := (I396.sublists.filter (okRoot 1152921504606846975 2233928386592 2373548910689 8)).map (fun l => ⟨0, Nat.sub 2373548910689 (sumC l), l⟩)
lemma c396 : checkNodeS 906194358 67249312 838945046 1152921504606846975 2233928386592 2373548910689 8 L396 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o396 : r396.all (f396 8) = true := by decide +kernel
lemma s396 : SubRefuteFrom 906194358 (inpA 4095) 8 := prove_submatAS c396 (bc s359 (bc s392 (bc s393 (bc s372 (bc s394 (bc s395 (bc s366 ball_nil))))))) o396
abbrev L397 : List (ℕ × ℕ) := [(117469191,6)]
abbrev I397 : List W := mkInpwA 385971671 67122369 L397 (inpA 4095)
abbrev f397 (k : ℕ) (s : St) : Bool := !noptF 385971671 67122369 318849302 9223372036854775807 32 k s.ls s.pz s.ws
abbrev r397 : List St := (I397.sublists.filter (okRoot 9223372036854775807 32 33 7)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
lemma c397 : checkNodeS 385971671 67122369 318849302 9223372036854775807 32 33 7 L397 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o397 : r397.all (f397 7) = true := by decide +kernel
lemma s397 : SubRefuteFrom 385971671 (inpA 4095) 7 := prove_submatAS c397 (bc s376 ball_nil) o397
lemma s398 : SubRefuteFrom 637692326 (inpA 4095) 6 := transportA (M' := 654313959) (A' := inpA 4095) [(17,24), (14,17), (8,29), (6,17), (5,7), (2,25), (0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s294
abbrev L399 : List (ℕ × ℕ) := [(637692326,7)]
abbrev I399 : List W := mkInpwA 654473703 67252449 L399 (inpA 4095)
abbrev f399 (k : ℕ) (s : St) : Bool := !noptF 654473703 67252449 587221254 18446744073709551615 32 k s.ls s.pz s.ws
abbrev r399 : List St := (I399.sublists.filter (okRoot 18446744073709551615 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c399 : checkNodeS 654473703 67252449 587221254 18446744073709551615 32 32 7 L399 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o399 : r399.all (f399 7) = true := by decide +kernel
lemma s399 : SubRefuteFrom 654473703 (inpA 4095) 7 := prove_submatAS c399 (bc s398 ball_nil) o399
lemma s400 : SubRefuteFrom 13315250 (inpA 4095) 6 := transportA (M' := 224694) (A' := inpA 4095) [(22,23), (19,22), (14,19), (8,23), (7,17), (5,10), (2,22), (1,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s359
abbrev L401 : List (ℕ × ℕ) := [(212211,7),(13315250,7)]
abbrev I401 : List W := mkInpwA 13581555 144609 L401 (inpA 4095)
abbrev f401 (k : ℕ) (s : St) : Bool := !noptF 13581555 144609 13436946 18446744073709551615 2080 k s.ls s.pz s.ws
abbrev r401 : List St := (I401.sublists.filter (okRoot 18446744073709551615 2080 2080 7)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
lemma c401 : checkNodeS 13581555 144609 13436946 18446744073709551615 2080 2080 7 L401 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o401 : r401.all (f401 7) = true := by decide +kernel
lemma s401 : SubRefuteFrom 13581555 (inpA 4095) 7 := prove_submatAS c401 (bc s380 (bc s400 ball_nil)) o401
lemma s402 : SubRefuteFrom 855850227 (inpA 4095) 7 := transportA (M' := 13581555) (A' := inpA 4095) [(23,29), (22,28), (19,25), (18,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s401
lemma s403 : SubRefuteFrom 352408896 (inpA 4095) 5 := transportA (M' := 117440967) (A' := inpA 4095) [(25,28), (12,16), (10,12), (7,10), (2,14), (1,16), (0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s185
lemma s404 : SubRefuteFrom 620910912 (inpA 4095) 5 := transportA (M' := 117440967) (A' := inpA 4095) [(25,29), (11,12), (8,14), (7,17), (6,12), (2,8), (1,11), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s185
abbrev L405 : List (ℕ × ℕ) := [(352408896,6),(620910912,6)]
abbrev I405 : List W := mkInpwA 922975680 67253440 L405 (inpA 4095)
abbrev f405 (k : ℕ) (s : St) : Bool := !noptF 922975680 67253440 855722240 72057594037927935 2080 k s.ls s.pz s.ws
abbrev r405 : List St := (I405.sublists.filter (okRoot 72057594037927935 2080 2145 7)).map (fun l => ⟨0, Nat.sub 2145 (sumC l), l⟩)
lemma c405 : checkNodeS 922975680 67253440 855722240 72057594037927935 2080 2145 7 L405 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o405 : r405.all (f405 7) = true := by decide +kernel
lemma s405 : SubRefuteFrom 922975680 (inpA 4095) 7 := prove_submatAS c405 (bc s403 (bc s404 ball_nil)) o405
lemma s406 : SubRefuteFrom 889195893 (inpA 4095) 6 := transportA (M' := 654313959) (A' := inpA 4095) [(25,28), (7,10), (1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s294
lemma s407 : SubRefuteFrom 889412928 (inpA 4095) 6 := transportA (M' := 654313959) (A' := inpA 4095) [(28,29), (25,29), (12,16), (11,16), (10,12), (8,14), (7,17), (6,12), (5,10), (2,8), (1,11), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s294
abbrev L408 : List (ℕ × ℕ) := [(906194358,9),(385971671,8),(654473703,8),(855850227,8),(228855,8),(922975680,8),(889195893,7),(889412928,7),(117469191,6)]
abbrev I408 : List W := mkInpwA 922975735 67253473 L408 (inpA 4095)
abbrev f408 (k : ℕ) (s : St) : Bool := !noptF 922975735 67253473 855722262 0x7ffffffffffffffffffffffff 9150170671482912 k s.ls s.pz s.ws
abbrev r408 : List St := (I408.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 9150170671482912 10003530224375904 9)).map (fun l => ⟨0, Nat.sub 10003530224375904 (sumC l), l⟩)
lemma c408 : checkNodeS 922975735 67253473 855722262 0x7ffffffffffffffffffffffff 9150170671482912 10003530224375904 9 L408 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o408 : r408.all (f408 9) = true := by decide +kernel
lemma s408 : SubRefuteFrom 922975735 (inpA 4095) 9 := prove_submatAS c408 (bc s396 (bc s397 (bc s399 (bc s402 (bc s385 (bc s405 (bc s406 (bc s407 (bc s376 ball_nil))))))))) o408
lemma s409 : SubRefuteFrom 57982283190 (inpA 4095) 8 := transportA (M' := 906194358) (A' := inpA 4095) [(29,35), (28,34), (26,32), (25,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s396
lemma s410 : SubRefuteFrom 57797512565 (inpA 4095) 8 := transportA (M' := 42530245095) (A' := inpA 4095) [(31,34), (25,28), (7,10), (1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s368
lemma s411 : SubRefuteFrom 16357786560 (inpA 4095) 6 := transportA (M' := 212211) (A' := inpA 4095) [(32,33), (31,33), (30,33), (25,26), (24,25), (17,32), (16,31), (13,30), (12,33), (11,27), (10,24), (9,24), (8,27), (7,9), (6,9), (5,26), (4,25), (1,24), (0,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s380
abbrev L412 : List (ℕ × ℕ) := [(637536678,5)]
abbrev I412 : List W := mkInpwA 771754926 201327272 L412 (inpA 4095)
abbrev f412 (k : ℕ) (s : St) : Bool := !noptF 771754926 201327272 570427654 68719476735 32 k s.ls s.pz s.ws
abbrev r412 : List St := (I412.sublists.filter (okRoot 68719476735 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c412 : checkNodeS 771754926 201327272 570427654 68719476735 32 32 5 L412 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o412 : r412.all (f412 5) = true := by decide +kernel
lemma s412 : SubRefuteFrom 771754926 (inpA 4095) 5 := prove_submatAS c412 (bc s365 ball_nil) o412
lemma s413 : SubRefuteFrom 41875933671 (inpA 4095) 5 := transportA (M' := 771754926) (A' := inpA 4095) [(31,32), (30,31), (29,35), (27,30), (26,32), (25,31), (6,9), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s412
abbrev L414 : List (ℕ × ℕ) := [(41875933671,6)]
abbrev I414 : List W := mkInpwA 50465868783 13958644457 L414 (inpA 4095)
abbrev f414 (k : ℕ) (s : St) : Bool := !noptF 50465868783 13958644457 36507224326 18014398509481983 32 k s.ls s.pz s.ws
abbrev r414 : List St := (I414.sublists.filter (okRoot 18014398509481983 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
lemma c414 : checkNodeS 50465868783 13958644457 36507224326 18014398509481983 32 32 6 L414 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o414 : r414.all (f414 6) = true := by decide +kernel
lemma s414 : SubRefuteFrom 50465868783 (inpA 4095) 6 := prove_submatAS c414 (bc s413 ball_nil) o414
abbrev L415 : List (ℕ × ℕ) := [(42530245095,9),(251659215,7),(49073356845,7),(16357786560,7),(50465868783,7)]
abbrev I415 : List W := mkInpwA 51254397935 14159971049 L415 (inpA 4095)
abbrev f415 (k : ℕ) (s : St) : Bool := !noptF 51254397935 14159971049 37094426886 0x7ffffffffffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev r415 : List St := (I415.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 545392672 579479712 9)).map (fun l => ⟨0, Nat.sub 579479712 (sumC l), l⟩)
lemma c415 : checkNodeS 51254397935 14159971049 37094426886 0x7ffffffffffffffffffffffff 545392672 579479712 9 L415 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o415 : r415.all (f415 9) = true := by decide +kernel
lemma s415 : SubRefuteFrom 51254397935 (inpA 4095) 9 := prove_submatAS c415 (bc s368 (bc s374 (bc s381 (bc s411 (bc s414 ball_nil))))) o415
lemma s416 : SubRefuteFrom 42530404800 (inpA 4095) 8 := transportA (M' := 42530402343) (A' := inpA 4095) [(31,35), (25,29), (13,17), (7,11), (5,7), (2,8), (1,11), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s379
lemma s417 : SubRefuteFrom 241338 (inpA 4095) 6 := transportA (M' := 212211) (A' := inpA 4095) [(12,15), (6,9), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s380
lemma s418 : SubRefuteFrom 503441280 (inpA 4095) 6 := transportA (M' := 251659215) (A' := inpA 4095) [(25,28), (24,25), (13,16), (10,13), (7,10), (6,7), (3,15), (2,14), (1,16), (0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s374
abbrev L419 : List (ℕ × ℕ) := [(906194358,9),(241338,7),(503441280,7),(771940398,7)]
abbrev I419 : List W := mkInpwA 1040445374 201500328 L419 (inpA 4095)
abbrev f419 (k : ℕ) (s : St) : Bool := !noptF 1040445374 201500328 838945046 0xfffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev r419 : List St := (I419.sublists.filter (okRoot 0xfffffffffffffffffffffffff 8521760 9054368 9)).map (fun l => ⟨0, Nat.sub 9054368 (sumC l), l⟩)
lemma c419 : checkNodeS 1040445374 201500328 838945046 0xfffffffffffffffffffffffff 8521760 9054368 9 L419 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o419 : r419.all (f419 9) = true := by decide +kernel
lemma s419 : SubRefuteFrom 1040445374 (inpA 4095) 9 := prove_submatAS c419 (bc s396 (bc s417 (bc s418 (bc s383 ball_nil)))) o419
lemma s420 : SubRefuteFrom 15445690 (inpA 4095) 7 := transportA (M' := 13581555) (A' := inpA 4095) [(18,21), (12,15), (6,9), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s401
lemma s421 : SubRefuteFrom 221511693 (inpA 4095) 4 := transportA (M' := 158118) (A' := inpA 4095) [(24,26), (21,24), (18,20), (17,27), (14,21), (13,26), (11,24), (8,18), (7,20), (5,26), (3,5), (2,20), (1,2), (0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s358
abbrev L422 : List (ℕ × ℕ) := [(251659215,7),(221511693,5),(117440967,6),(238551950,6)]
abbrev I422 : List W := mkInpwA 255591375 201327305 L422 (inpA 4095)
abbrev f422 (k : ℕ) (s : St) : Bool := !noptF 255591375 201327305 54264070 9223372036854775807 8521760 k s.ls s.pz s.ws
abbrev r422 : List St := (I422.sublists.filter (okRoot 9223372036854775807 8521760 8788128 7)).map (fun l => ⟨0, Nat.sub 8788128 (sumC l), l⟩)
lemma c422 : checkNodeS 255591375 201327305 54264070 9223372036854775807 8521760 8788128 7 L422 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o422 : r422.all (f422 7) = true := by decide +kernel
lemma s422 : SubRefuteFrom 255591375 (inpA 4095) 7 := prove_submatAS c422 (bc s374 (bc s421 (bc s185 (bc s363 ball_nil)))) o422
lemma s423 : SubRefuteFrom 511305600 (inpA 4095) 7 := transportA (M' := 255591375) (A' := inpA 4095) [(25,28), (24,25), (19,22), (18,19), (13,16), (10,13), (7,10), (6,7), (3,15), (2,14), (1,16), (0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s422
lemma s424 : SubRefuteFrom 715655850 (inpA 4095) 5 := transportA (M' := 238551950) (A' := inpA 4095) [(26,29), (20,23), (8,11), (5,29), (3,27), (2,29), (1,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s363
lemma s425 : SubRefuteFrom 749731884 (inpA 4095) 4 := transportA (M' := 158118) (A' := inpA 4095) [(27,29), (23,29), (21,23), (20,26), (17,27), (14,21), (13,20), (11,29), (8,23), (7,26), (5,26), (3,20), (2,20), (1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s358
abbrev L426 : List (ℕ × ℕ) := [(715655850,6),(238551936,5),(749731884,5)]
abbrev I426 : List W := mkInpwA 783813550 201327272 L426 (inpA 4095)
abbrev f426 (k : ℕ) (s : St) : Bool := !noptF 783813550 201327272 582486278 1152921504606846975 133152 k s.ls s.pz s.ws
abbrev r426 : List St := (I426.sublists.filter (okRoot 1152921504606846975 133152 141473 7)).map (fun l => ⟨0, Nat.sub 141473 (sumC l), l⟩)
lemma c426 : checkNodeS 783813550 201327272 582486278 1152921504606846975 133152 141473 7 L426 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o426 : r426.all (f426 7) = true := by decide +kernel
lemma s426 : SubRefuteFrom 783813550 (inpA 4095) 7 := prove_submatAS c426 (bc s424 (bc s362 (bc s425 ball_nil))) o426
lemma s427 : SubRefuteFrom 783999022 (inpA 4095) 7 := transportA (M' := 255591375) (A' := inpA 4095) [(24,29), (18,23), (15,17), (14,17), (13,17), (9,15), (8,14), (7,13), (6,17), (0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s422
lemma s428 : SubRefuteFrom 1022365500 (inpA 4095) 7 := transportA (M' := 783813550) (A' := inpA 4095) [(25,28), (19,22), (7,10), (1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s426
lemma s429 : SubRefuteFrom 1022611200 (inpA 4095) 7 := transportA (M' := 783813550) (A' := inpA 4095) [(28,29), (25,29), (22,23), (19,23), (11,16), (10,11), (9,15), (8,14), (7,17), (5,10), (3,9), (2,8), (1,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s426
lemma s430 : SubRefuteFrom 784001920 (inpA 4095) 7 := transportA (M' := 255591375) (A' := inpA 4095) [(25,29), (24,25), (19,23), (18,19), (13,17), (11,17), (9,15), (8,14), (7,17), (6,13), (3,9), (2,8), (1,11), (0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s422
abbrev L431 : List (ℕ × ℕ) := [(1040445374,10),(906194358,9),(15445690,8),(511305600,8),(783813550,8),(783999022,8),(1022365500,8),(1022611200,8),(784001920,8)]
abbrev I431 : List W := mkInpwA 1056698302 201500328 L431 (inpA 4095)
abbrev f431 (k : ℕ) (s : St) : Bool := !noptF 1056698302 201500328 855197974 0x3fffffffffffffffffffffffffffffffffffff 9150170671482912 k s.ls s.pz s.ws
abbrev r431 : List St := (I431.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 9150170671482912 9722056338450528 10)).map (fun l => ⟨0, Nat.sub 9722056338450528 (sumC l), l⟩)
lemma c431 : checkNodeS 1056698302 201500328 855197974 0x3fffffffffffffffffffffffffffffffffffff 9150170671482912 9722056338450528 10 L431 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o431 : r431.all (f431 10) = true := by decide +kernel
lemma s431 : SubRefuteFrom 1056698302 (inpA 4095) 10 := prove_submatAS c431 (bc s419 (bc s396 (bc s420 (bc s423 (bc s426 (bc s427 (bc s428 (bc s429 (bc s430 ball_nil))))))))) o431
lemma s432 : SubRefuteFrom 59070447095 (inpA 4095) 10 := transportA (M' := 1056698302) (A' := inpA 4095) [(31,32), (30,31), (29,35), (28,34), (27,30), (26,32), (25,31), (18,21), (12,15), (6,9), (0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s431
lemma s433 : SubRefuteFrom 954437120 (inpA 4095) 5 := transportA (M' := 238551950) (A' := inpA 4095) [(26,29), (25,28), (20,23), (19,22), (17,29), (16,28), (15,27), (11,29), (10,28), (8,11), (7,10), (3,27), (2,29), (1,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s363
abbrev L434 : List (ℕ × ℕ) := [(15445690,8),(839068850,7),(954437120,6),(715655850,6)]
abbrev I434 : List W := mkInpwA 988524218 134391464 L434 (inpA 4095)
abbrev f434 (k : ℕ) (s : St) : Bool := !noptF 988524218 134391464 854132754 0x7ffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev r434 : List St := (I434.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 8521760 9054304 8)).map (fun l => ⟨0, Nat.sub 9054304 (sumC l), l⟩)
lemma c434 : checkNodeS 988524218 134391464 854132754 0x7ffffffffffffffffffffffff 8521760 9054304 8 L434 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o434 : r434.all (f434 8) = true := by decide +kernel
lemma s434 : SubRefuteFrom 988524218 (inpA 4095) 8 := prove_submatAS c434 (bc s420 (bc s392 (bc s433 (bc s424 ball_nil)))) o434
lemma s435 : SubRefuteFrom 62292471482 (inpA 4095) 8 := transportA (M' := 988524218) (A' := inpA 4095) [(29,35), (28,34), (27,33), (25,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s434
lemma s436 : SubRefuteFrom 486541149 (inpA 4095) 6 := transportA (M' := 251659215) (A' := inpA 4095) [(25,28), (7,10), (1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s374
lemma s437 : SubRefuteFrom 23622411648 (inpA 4095) 5 := transportA (M' := 117440967) (A' := inpA 4095) [(32,34), (26,32), (25,34), (24,31), (13,16), (10,13), (7,10), (6,7), (2,14), (1,16), (0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s185
lemma s438 : SubRefuteFrom 766774125 (inpA 4095) 7 := transportA (M' := 255591375) (A' := inpA 4095) [(25,29), (19,23), (7,11), (5,11), (3,9), (2,8), (1,11), (0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s422
lemma s439 : SubRefuteFrom 255651855 (inpA 4095) 7 := transportA (M' := 255591375) (A' := inpA 4095) [(9,15), (8,14), (7,13), (6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s422
lemma s440 : SubRefuteFrom 64440241980 (inpA 4095) 7 := transportA (M' := 783813550) (A' := inpA 4095) [(33,34), (32,34), (29,35), (27,33), (26,32), (25,34), (19,22), (7,10), (1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s426

theorem coverByRoots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ∀ l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K → ¬ livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset) :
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
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 18 + K := by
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
  exact hRoots l hl_root zs hzs_le hpor'

theorem prove_rootFreeExact {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hOne : (!okRoot m60 guard binit K (mkInpwA M target lanes A) ||
      !noptF M target ngoal m60 guard K 0 (Nat.sub binit (sumC (mkInpwA M target lanes A))) (mkInpwA M target lanes A)) = true) :
    RootFree M A K A := by
  apply prove_rootFree (checkNodeA_mk hchk) hL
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

abbrev MF : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev allMasks : List ℕ := [2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
abbrev allRootW := mkInpwA 68719476735 14160148201 [] INP_ALL
abbrev validRoots := allRootW.sublists.filter (fun l => reqIn 68719476735 [] l && okRoot MF 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootsCovered : validRoots.all (fun l => allMasks.any (fun m => l.map W.tt == inpA m)) = true := by decide +kernel
lemma fullInputProper : INP_ALL.all (fun x => (Nat.land x 68719476735 == x) && (x != 0) && (x != 68719476735)) = true := by decide +kernel

theorem fullRootImpossible {m : ℕ} (h : RootFree 68719476735 (inpA m) 13 (inpA m)) (zs : List ℕ)
    (hk : zs.length ≤ 13) :
    ¬livePor (bopM 68719476735) (uopM 68719476735) 14160148201 0 zs (inpA m).toFinset := by
  have valid {x : ℕ} (hx : x ∈ inpA m) : x &&& 68719476735 = x ∧ x ≠ 0 ∧ x ≠ 68719476735 := by
    have hp := List.all_eq_true.mp fullInputProper x (maskList_sub INP_ALL m x hx)
    simpa [Bool.and_eq_true,land_eq,and_assoc] using hp
  apply h zs (inpA m).toFinset hk
  · intro x hx
    have hm := List.mem_toFinset.mp hx
    have hp := valid hm
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hm, hp.1⟩), hp.2⟩
  · intro x hx
    rw [(valid hx).1]
    exact List.mem_toFinset.mpr hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fullRefute
    (every : ∀ m ∈ allMasks, RootFree 68719476735 (inpA m) 13 (inpA m)) : SubRefute 68719476735 13 := by
  apply subRefute_of_all
  apply subRefuteFrom_of_rootFree
  have chk : checkNodeS 68719476735 14160148201 54559328534 MF 0 0 13 [] = true := by decide +kernel
  apply coverByRoots (checkNodeA_mk (A := INP_ALL) chk) ball_nil
  intro l hl zs hz hp
  have h := List.all_eq_true.mp rootsCovered l hl
  obtain ⟨m,hm,he⟩ := List.any_eq_true.mp h
  have e := beq_iff_eq.mp he
  rw [e] at hp
  exact fullRootImpossible (every m hm) zs hz hp

abbrev LR2015 : List (ℕ × ℕ) := [(40802191782,8)]
abbrev IR2015 : List W := mkInpwA 68719476735 14160148201 LR2015 (inpA 2015)
lemma cR2015 : checkNodeS 68719476735 14160148201 54559328534 MF 32 37 13 LR2015 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR2015 : (!okRoot MF 32 37 13 IR2015 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 37 (sumC IR2015)) IR2015) = true := by decide +kernel
lemma tR2015 : RootFree 68719476735 (inpA 2015) 13 (inpA 2015) := prove_rootFreeExact cR2015 (bc s1 ball_nil) oR2015
abbrev LR2031 : List (ℕ × ℕ) := [(872418612,8)]
abbrev IR2031 : List W := mkInpwA 68719476735 14160148201 LR2031 (inpA 2031)
lemma cR2031 : checkNodeS 68719476735 14160148201 54559328534 MF 32 37 13 LR2031 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR2031 : (!okRoot MF 32 37 13 IR2031 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 37 (sumC IR2031)) IR2031) = true := by decide +kernel
lemma tR2031 : RootFree 68719476735 (inpA 2031) 13 (inpA 2031) := prove_rootFreeExact cR2031 (bc s2 ball_nil) oR2031
abbrev LR2039 : List (ℕ × ℕ) := [(1022365500,9),(41886157287,9),(56922430784,9),(13315250,8),(42540625959,10),(749734700,7),(749914880,7)]
abbrev IR2039 : List W := mkInpwA 68719476735 14160148201 LR2039 (inpA 2039)
lemma cR2039 : checkNodeS 68719476735 14160148201 54559328534 MF 2233928386592 2652739356964 13 LR2039 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR2039 : (!okRoot MF 2233928386592 2652739356964 13 IR2039 || !noptF 68719476735 14160148201 54559328534 MF 2233928386592 13 0 (Nat.sub 2652739356964 (sumC IR2039)) IR2039) = true := by decide +kernel
lemma tR2039 : RootFree 68719476735 (inpA 2039) 13 (inpA 2039) := prove_rootFreeExact cR2039 (bc s6 (bc s7 (bc s8 (bc s10 (bc s25 (bc s26 (bc s27 ball_nil))))))) oR2039
abbrev LR2043 : List (ℕ × ℕ) := [(40349358400,9)]
abbrev IR2043 : List W := mkInpwA 68719476735 14160148201 LR2043 (inpA 2043)
lemma cR2043 : checkNodeS 68719476735 14160148201 54559328534 MF 32 36 13 LR2043 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR2043 : (!okRoot MF 32 36 13 IR2043 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 36 (sumC IR2043)) IR2043) = true := by decide +kernel
lemma tR2043 : RootFree 68719476735 (inpA 2043) 13 (inpA 2043) := prove_rootFreeExact cR2043 (bc s34 ball_nil) oR2043
abbrev LR2045 : List (ℕ × ℕ) := [(872418612,8)]
abbrev IR2045 : List W := mkInpwA 68719476735 14160148201 LR2045 (inpA 2045)
lemma cR2045 : checkNodeS 68719476735 14160148201 54559328534 MF 32 37 13 LR2045 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR2045 : (!okRoot MF 32 37 13 IR2045 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 37 (sumC IR2045)) IR2045) = true := by decide +kernel
lemma tR2045 : RootFree 68719476735 (inpA 2045) 13 (inpA 2045) := prove_rootFreeExact cR2045 (bc s35 ball_nil) oR2045
abbrev LR2046 : List (ℕ × ℕ) := [(40349206885,9)]
abbrev IR2046 : List W := mkInpwA 68719476735 14160148201 LR2046 (inpA 2046)
lemma cR2046 : checkNodeS 68719476735 14160148201 54559328534 MF 32 36 13 LR2046 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR2046 : (!okRoot MF 32 36 13 IR2046 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 36 (sumC IR2046)) IR2046) = true := by decide +kernel
lemma tR2046 : RootFree 68719476735 (inpA 2046) 13 (inpA 2046) := prove_rootFreeExact cR2046 (bc s36 ball_nil) oR2046
abbrev LR2047 : List (ℕ × ℕ) := [(208050,7),(1022611200,9),(49404185518,9),(56922430784,9),(42530402343,9),(57797512565,9)]
abbrev IR2047 : List W := mkInpwA 68719476735 14160148201 LR2047 (inpA 2047)
lemma cR2047 : checkNodeS 68719476735 14160148201 54559328534 MF 34905131040 39268272422 13 LR2047 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR2047 : (!okRoot MF 34905131040 39268272422 13 IR2047 || !noptF 68719476735 14160148201 54559328534 MF 34905131040 13 0 (Nat.sub 39268272422 (sumC IR2047)) IR2047) = true := by decide +kernel
lemma tR2047 : RootFree 68719476735 (inpA 2047) 13 (inpA 2047) := prove_rootFreeExact cR2047 (bc s38 (bc s43 (bc s44 (bc s45 (bc s55 (bc s74 ball_nil)))))) oR2047
abbrev LR3039 : List (ℕ × ℕ) := [(55834578228,8)]
abbrev IR3039 : List W := mkInpwA 68719476735 14160148201 LR3039 (inpA 3039)
lemma cR3039 : checkNodeS 68719476735 14160148201 54559328534 MF 32 37 13 LR3039 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3039 : (!okRoot MF 32 37 13 IR3039 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 37 (sumC IR3039)) IR3039) = true := by decide +kernel
lemma tR3039 : RootFree 68719476735 (inpA 3039) 13 (inpA 3039) := prove_rootFreeExact cR3039 (bc s75 ball_nil) oR3039
abbrev LR3055 : List (ℕ × ℕ) := [(872418612,8)]
abbrev IR3055 : List W := mkInpwA 68719476735 14160148201 LR3055 (inpA 3055)
lemma cR3055 : checkNodeS 68719476735 14160148201 54559328534 MF 32 37 13 LR3055 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3055 : (!okRoot MF 32 37 13 IR3055 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 37 (sumC IR3055)) IR3055) = true := by decide +kernel
lemma tR3055 : RootFree 68719476735 (inpA 3055) 13 (inpA 3055) := prove_rootFreeExact cR3055 (bc s76 ball_nil) oR3055
abbrev LR3063 : List (ℕ × ℕ) := [(59070447095,12)]
abbrev IR3063 : List W := mkInpwA 68719476735 14160148201 LR3063 (inpA 3063)
lemma cR3063 : checkNodeS 68719476735 14160148201 54559328534 MF 32 33 13 LR3063 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3063 : (!okRoot MF 32 33 13 IR3063 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 33 (sumC IR3063)) IR3063) = true := by decide +kernel
lemma tR3063 : RootFree 68719476735 (inpA 3063) 13 (inpA 3063) := prove_rootFreeExact cR3063 (bc s105 ball_nil) oR3063
abbrev LR3067 : List (ℕ × ℕ) := [(872631552,8)]
abbrev IR3067 : List W := mkInpwA 68719476735 14160148201 LR3067 (inpA 3067)
lemma cR3067 : checkNodeS 68719476735 14160148201 54559328534 MF 32 37 13 LR3067 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3067 : (!okRoot MF 32 37 13 IR3067 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 37 (sumC IR3067)) IR3067) = true := by decide +kernel
lemma tR3067 : RootFree 68719476735 (inpA 3067) 13 (inpA 3067) := prove_rootFreeExact cR3067 (bc s106 ball_nil) oR3067
abbrev LR3069 : List (ℕ × ℕ) := [(22900901205,9)]
abbrev IR3069 : List W := mkInpwA 68719476735 14160148201 LR3069 (inpA 3069)
lemma cR3069 : checkNodeS 68719476735 14160148201 54559328534 MF 32 36 13 LR3069 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3069 : (!okRoot MF 32 36 13 IR3069 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 36 (sumC IR3069)) IR3069) = true := by decide +kernel
lemma tR3069 : RootFree 68719476735 (inpA 3069) 13 (inpA 3069) := prove_rootFreeExact cR3069 (bc s107 ball_nil) oR3069
abbrev LR3070 : List (ℕ × ℕ) := [(872418612,8)]
abbrev IR3070 : List W := mkInpwA 68719476735 14160148201 LR3070 (inpA 3070)
lemma cR3070 : checkNodeS 68719476735 14160148201 54559328534 MF 32 37 13 LR3070 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3070 : (!okRoot MF 32 37 13 IR3070 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 37 (sumC IR3070)) IR3070) = true := by decide +kernel
lemma tR3070 : RootFree 68719476735 (inpA 3070) 13 (inpA 3070) := prove_rootFreeExact cR3070 (bc s108 ball_nil) oR3070
abbrev LR3071 : List (ℕ × ℕ) := [(1022611200,9),(56922213749,9),(25082033600,9),(57797512565,9),(57982283190,9),(13315250,7),(57797509173,7),(503441280,7),(23622411648,6),(839068850,7)]
abbrev IR3071 : List W := mkInpwA 68719476735 14160148201 LR3071 (inpA 3071)
lemma cR3071 : checkNodeS 68719476735 14160148201 54559328534 MF 585610922974906400 695694445975324964 13 LR3071 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3071 : (!okRoot MF 585610922974906400 695694445975324964 13 IR3071 || !noptF 68719476735 14160148201 54559328534 MF 585610922974906400 13 0 (Nat.sub 695694445975324964 (sumC IR3071)) IR3071) = true := by decide +kernel
lemma tR3071 : RootFree 68719476735 (inpA 3071) 13 (inpA 3071) := prove_rootFreeExact cR3071 (bc s109 (bc s110 (bc s121 (bc s122 (bc s128 (bc s129 (bc s130 (bc s131 (bc s132 (bc s133 ball_nil)))))))))) oR3071
abbrev LR3551 : List (ℕ × ℕ) := [(49392126894,9)]
abbrev IR3551 : List W := mkInpwA 68719476735 14160148201 LR3551 (inpA 3551)
lemma cR3551 : checkNodeS 68719476735 14160148201 54559328534 MF 32 36 13 LR3551 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3551 : (!okRoot MF 32 36 13 IR3551 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 36 (sumC IR3551)) IR3551) = true := by decide +kernel
lemma tR3551 : RootFree 68719476735 (inpA 3551) 13 (inpA 3551) := prove_rootFreeExact cR3551 (bc s138 ball_nil) oR3551
abbrev LR3567 : List (ℕ × ℕ) := [(771754926,9)]
abbrev IR3567 : List W := mkInpwA 68719476735 14160148201 LR3567 (inpA 3567)
lemma cR3567 : checkNodeS 68719476735 14160148201 54559328534 MF 32 36 13 LR3567 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3567 : (!okRoot MF 32 36 13 IR3567 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 36 (sumC IR3567)) IR3567) = true := by decide +kernel
lemma tR3567 : RootFree 68719476735 (inpA 3567) 13 (inpA 3567) := prove_rootFreeExact cR3567 (bc s139 ball_nil) oR3567
abbrev LR3575 : List (ℕ × ℕ) := [(1022611200,9),(49404185518,9),(732695275,9),(255651855,9)]
abbrev IR3575 : List W := mkInpwA 68719476735 14160148201 LR3575 (inpA 3575)
lemma cR3575 : checkNodeS 68719476735 14160148201 54559328534 MF 8521760 9586980 13 LR3575 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3575 : (!okRoot MF 8521760 9586980 13 IR3575 || !noptF 68719476735 14160148201 54559328534 MF 8521760 13 0 (Nat.sub 9586980 (sumC IR3575)) IR3575) = true := by decide +kernel
lemma tR3575 : RootFree 68719476735 (inpA 3575) 13 (inpA 3575) := prove_rootFreeExact cR3575 (bc s146 (bc s147 (bc s155 (bc s163 ball_nil)))) oR3575
abbrev LR3579 : List (ℕ × ℕ) := [(1006882560,9)]
abbrev IR3579 : List W := mkInpwA 68719476735 14160148201 LR3579 (inpA 3579)
lemma cR3579 : checkNodeS 68719476735 14160148201 54559328534 MF 32 36 13 LR3579 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3579 : (!okRoot MF 32 36 13 IR3579 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 36 (sumC IR3579)) IR3579) = true := by decide +kernel
lemma tR3579 : RootFree 68719476735 (inpA 3579) 13 (inpA 3579) := prove_rootFreeExact cR3579 (bc s164 ball_nil) oR3579
abbrev LR3581 : List (ℕ × ℕ) := [(771754926,9)]
abbrev IR3581 : List W := mkInpwA 68719476735 14160148201 LR3581 (inpA 3581)
lemma cR3581 : checkNodeS 68719476735 14160148201 54559328534 MF 32 36 13 LR3581 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3581 : (!okRoot MF 32 36 13 IR3581 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 36 (sumC IR3581)) IR3581) = true := by decide +kernel
lemma tR3581 : RootFree 68719476735 (inpA 3581) 13 (inpA 3581) := prove_rootFreeExact cR3581 (bc s165 ball_nil) oR3581
abbrev LR3582 : List (ℕ × ℕ) := [(771754926,9)]
abbrev IR3582 : List W := mkInpwA 68719476735 14160148201 LR3582 (inpA 3582)
lemma cR3582 : checkNodeS 68719476735 14160148201 54559328534 MF 32 36 13 LR3582 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3582 : (!okRoot MF 32 36 13 IR3582 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 36 (sumC IR3582)) IR3582) = true := by decide +kernel
lemma tR3582 : RootFree 68719476735 (inpA 3582) 13 (inpA 3582) := prove_rootFreeExact cR3582 (bc s166 ball_nil) oR3582
abbrev LR3583 : List (ℕ × ℕ) := [(1006636860,8),(1006882560,8),(973319866,9),(62277267130,9),(51254587439,10),(33806219200,10),(1040441406,9),(49073356845,7),(16357786560,7)]
abbrev IR3583 : List W := mkInpwA 68719476735 14160148201 LR3583 (inpA 3583)
lemma cR3583 : checkNodeS 68719476735 14160148201 54559328534 MF 9150170671482912 10865686961342821 13 LR3583 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3583 : (!okRoot MF 9150170671482912 10865686961342821 13 IR3583 || !noptF 68719476735 14160148201 54559328534 MF 9150170671482912 13 0 (Nat.sub 10865686961342821 (sumC IR3583)) IR3583) = true := by decide +kernel
lemma tR3583 : RootFree 68719476735 (inpA 3583) 13 (inpA 3583) := prove_rootFreeExact cR3583 (bc s168 (bc s169 (bc s183 (bc s184 (bc s195 (bc s196 (bc s202 (bc s189 (bc s203 ball_nil))))))))) oR3583
abbrev LR3807 : List (ℕ × ℕ) := [(40802344998,8)]
abbrev IR3807 : List W := mkInpwA 68719476735 14160148201 LR3807 (inpA 3807)
lemma cR3807 : checkNodeS 68719476735 14160148201 54559328534 MF 32 37 13 LR3807 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3807 : (!okRoot MF 32 37 13 IR3807 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 37 (sumC IR3807)) IR3807) = true := by decide +kernel
lemma tR3807 : RootFree 68719476735 (inpA 3807) 13 (inpA 3807) := prove_rootFreeExact cR3807 (bc s209 ball_nil) oR3807
abbrev LR3823 : List (ℕ × ℕ) := [(117440967,8)]
abbrev IR3823 : List W := mkInpwA 68719476735 14160148201 LR3823 (inpA 3823)
lemma cR3823 : checkNodeS 68719476735 14160148201 54559328534 MF 32 37 13 LR3823 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3823 : (!okRoot MF 32 37 13 IR3823 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 37 (sumC IR3823)) IR3823) = true := by decide +kernel
lemma tR3823 : RootFree 68719476735 (inpA 3823) 13 (inpA 3823) := prove_rootFreeExact cR3823 (bc s208 ball_nil) oR3823
abbrev LR3831 : List (ℕ × ℕ) := [(1022611200,9),(41886157287,9),(7635496960,8)]
abbrev IR3831 : List W := mkInpwA 68719476735 14160148201 LR3831 (inpA 3831)
lemma cR3831 : checkNodeS 68719476735 14160148201 54559328534 MF 133152 153892 13 LR3831 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3831 : (!okRoot MF 133152 153892 13 IR3831 || !noptF 68719476735 14160148201 54559328534 MF 133152 13 0 (Nat.sub 153892 (sumC IR3831)) IR3831) = true := by decide +kernel
lemma tR3831 : RootFree 68719476735 (inpA 3831) 13 (inpA 3831) := prove_rootFreeExact cR3831 (bc s210 (bc s211 (bc s212 ball_nil))) oR3831
abbrev LR3835 : List (ℕ × ℕ) := [(872631552,8)]
abbrev IR3835 : List W := mkInpwA 68719476735 14160148201 LR3835 (inpA 3835)
lemma cR3835 : checkNodeS 68719476735 14160148201 54559328534 MF 32 37 13 LR3835 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3835 : (!okRoot MF 32 37 13 IR3835 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 37 (sumC IR3835)) IR3835) = true := by decide +kernel
lemma tR3835 : RootFree 68719476735 (inpA 3835) 13 (inpA 3835) := prove_rootFreeExact cR3835 (bc s213 ball_nil) oR3835
abbrev LR3837 : List (ℕ × ℕ) := [(872418612,8)]
abbrev IR3837 : List W := mkInpwA 68719476735 14160148201 LR3837 (inpA 3837)
lemma cR3837 : checkNodeS 68719476735 14160148201 54559328534 MF 32 37 13 LR3837 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3837 : (!okRoot MF 32 37 13 IR3837 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 37 (sumC IR3837)) IR3837) = true := by decide +kernel
lemma tR3837 : RootFree 68719476735 (inpA 3837) 13 (inpA 3837) := prove_rootFreeExact cR3837 (bc s214 ball_nil) oR3837
abbrev LR3838 : List (ℕ × ℕ) := [(872418612,8)]
abbrev IR3838 : List W := mkInpwA 68719476735 14160148201 LR3838 (inpA 3838)
lemma cR3838 : checkNodeS 68719476735 14160148201 54559328534 MF 32 37 13 LR3838 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3838 : (!okRoot MF 32 37 13 IR3838 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 37 (sumC IR3838)) IR3838) = true := by decide +kernel
lemma tR3838 : RootFree 68719476735 (inpA 3838) 13 (inpA 3838) := prove_rootFreeExact cR3838 (bc s215 ball_nil) oR3838
abbrev LR3839 : List (ℕ × ℕ) := [(637692326,9)]
abbrev IR3839 : List W := mkInpwA 68719476735 14160148201 LR3839 (inpA 3839)
lemma cR3839 : checkNodeS 68719476735 14160148201 54559328534 MF 32 36 13 LR3839 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3839 : (!okRoot MF 32 36 13 IR3839 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 36 (sumC IR3839)) IR3839) = true := by decide +kernel
lemma tR3839 : RootFree 68719476735 (inpA 3839) 13 (inpA 3839) := prove_rootFreeExact cR3839 (bc s224 ball_nil) oR3839
abbrev LR3935 : List (ℕ × ℕ) := [(40802191782,8)]
abbrev IR3935 : List W := mkInpwA 68719476735 14160148201 LR3935 (inpA 3935)
lemma cR3935 : checkNodeS 68719476735 14160148201 54559328534 MF 32 37 13 LR3935 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3935 : (!okRoot MF 32 37 13 IR3935 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 37 (sumC IR3935)) IR3935) = true := by decide +kernel
lemma tR3935 : RootFree 68719476735 (inpA 3935) 13 (inpA 3935) := prove_rootFreeExact cR3935 (bc s225 ball_nil) oR3935
abbrev LR3951 : List (ℕ × ℕ) := [(906194304,9)]
abbrev IR3951 : List W := mkInpwA 68719476735 14160148201 LR3951 (inpA 3951)
lemma cR3951 : checkNodeS 68719476735 14160148201 54559328534 MF 32 36 13 LR3951 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3951 : (!okRoot MF 32 36 13 IR3951 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 36 (sumC IR3951)) IR3951) = true := by decide +kernel
lemma tR3951 : RootFree 68719476735 (inpA 3951) 13 (inpA 3951) := prove_rootFreeExact cR3951 (bc s229 ball_nil) oR3951
abbrev LR3959 : List (ℕ × ℕ) := [(783813550,9),(49404185518,9),(988524218,10),(511305630,10),(24702186967,10),(42540628416,10),(16361779215,10)]
abbrev IR3959 : List W := mkInpwA 68719476735 14160148201 LR3959 (inpA 3959)
lemma cR3959 : checkNodeS 68719476735 14160148201 54559328534 MF 2233928386592 2443359172900 13 LR3959 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3959 : (!okRoot MF 2233928386592 2443359172900 13 IR3959 || !noptF 68719476735 14160148201 54559328534 MF 2233928386592 13 0 (Nat.sub 2443359172900 (sumC IR3959)) IR3959) = true := by decide +kernel
lemma tR3959 : RootFree 68719476735 (inpA 3959) 13 (inpA 3959) := prove_rootFreeExact cR3959 (bc s5 (bc s230 (bc s237 (bc s240 (bc s241 (bc s242 (bc s252 ball_nil))))))) oR3959
abbrev LR3963 : List (ℕ × ℕ) := [(7633661959,9)]
abbrev IR3963 : List W := mkInpwA 68719476735 14160148201 LR3963 (inpA 3963)
lemma cR3963 : checkNodeS 68719476735 14160148201 54559328534 MF 32 36 13 LR3963 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3963 : (!okRoot MF 32 36 13 IR3963 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 36 (sumC IR3963)) IR3963) = true := by decide +kernel
lemma tR3963 : RootFree 68719476735 (inpA 3963) 13 (inpA 3963) := prove_rootFreeExact cR3963 (bc s253 ball_nil) oR3963
abbrev LR3965 : List (ℕ × ℕ) := [(7633633735,9)]
abbrev IR3965 : List W := mkInpwA 68719476735 14160148201 LR3965 (inpA 3965)
lemma cR3965 : checkNodeS 68719476735 14160148201 54559328534 MF 32 36 13 LR3965 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3965 : (!okRoot MF 32 36 13 IR3965 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 36 (sumC IR3965)) IR3965) = true := by decide +kernel
lemma tR3965 : RootFree 68719476735 (inpA 3965) 13 (inpA 3965) := prove_rootFreeExact cR3965 (bc s33 ball_nil) oR3965
abbrev LR3966 : List (ℕ × ℕ) := [(637536678,8)]
abbrev IR3966 : List W := mkInpwA 68719476735 14160148201 LR3966 (inpA 3966)
lemma cR3966 : checkNodeS 68719476735 14160148201 54559328534 MF 32 37 13 LR3966 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3966 : (!okRoot MF 32 37 13 IR3966 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 37 (sumC IR3966)) IR3966) = true := by decide +kernel
lemma tR3966 : RootFree 68719476735 (inpA 3966) 13 (inpA 3966) := prove_rootFreeExact cR3966 (bc s0 ball_nil) oR3966
abbrev LR3967 : List (ℕ × ℕ) := [(57982283136,8),(783813550,9),(41886157287,9),(25082033600,9),(42530404800,9),(42530402343,9),(208050,6),(251719695,7),(7633633728,6),(637689894,6),(23622411648,6)]
abbrev IR3967 : List W := mkInpwA 68719476735 14160148201 LR3967 (inpA 3967)
lemma cR3967 : checkNodeS 68719476735 14160148201 54559328534 MF 0x20820820820820820 0x279e79a7924924925 13 LR3967 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3967 : (!okRoot MF 0x20820820820820820 0x279e79a7924924925 13 IR3967 || !noptF 68719476735 14160148201 54559328534 MF 0x20820820820820820 13 0 (Nat.sub 0x279e79a7924924925 (sumC IR3967)) IR3967) = true := by decide +kernel
lemma tR3967 : RootFree 68719476735 (inpA 3967) 13 (inpA 3967) := prove_rootFreeExact cR3967 (bc s258 (bc s42 (bc s259 (bc s54 (bc s260 (bc s120 (bc s261 (bc s262 (bc s46 (bc s115 (bc s263 ball_nil))))))))))) oR3967
abbrev LR3999 : List (ℕ × ℕ) := [(56908320117,9)]
abbrev IR3999 : List W := mkInpwA 68719476735 14160148201 LR3999 (inpA 3999)
lemma cR3999 : checkNodeS 68719476735 14160148201 54559328534 MF 32 36 13 LR3999 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR3999 : (!okRoot MF 32 36 13 IR3999 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 36 (sumC IR3999)) IR3999) = true := by decide +kernel
lemma tR3999 : RootFree 68719476735 (inpA 3999) 13 (inpA 3999) := prove_rootFreeExact cR3999 (bc s264 ball_nil) oR3999
abbrev LR4015 : List (ℕ × ℕ) := [(654313959,9)]
abbrev IR4015 : List W := mkInpwA 68719476735 14160148201 LR4015 (inpA 4015)
lemma cR4015 : checkNodeS 68719476735 14160148201 54559328534 MF 32 36 13 LR4015 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR4015 : (!okRoot MF 32 36 13 IR4015 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 36 (sumC IR4015)) IR4015) = true := by decide +kernel
lemma tR4015 : RootFree 68719476735 (inpA 4015) 13 (inpA 4015) := prove_rootFreeExact cR4015 (bc s228 ball_nil) oR4015
abbrev LR4023 : List (ℕ × ℕ) := [(56922430784,9),(54774414528,9),(41886314535,9),(24702186944,9),(664537575,9)]
abbrev IR4023 : List W := mkInpwA 68719476735 14160148201 LR4023 (inpA 4023)
lemma cR4023 : checkNodeS 68719476735 14160148201 54559328534 MF 545392672 613566756 13 LR4023 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR4023 : (!okRoot MF 545392672 613566756 13 IR4023 || !noptF 68719476735 14160148201 54559328534 MF 545392672 13 0 (Nat.sub 613566756 (sumC IR4023)) IR4023) = true := by decide +kernel
lemma tR4023 : RootFree 68719476735 (inpA 4023) 13 (inpA 4023) := prove_rootFreeExact cR4023 (bc s265 (bc s154 (bc s162 (bc s266 (bc s268 ball_nil))))) oR4023
abbrev LR4027 : List (ℕ × ℕ) := [(56908537152,9)]
abbrev IR4027 : List W := mkInpwA 68719476735 14160148201 LR4027 (inpA 4027)
lemma cR4027 : checkNodeS 68719476735 14160148201 54559328534 MF 32 36 13 LR4027 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR4027 : (!okRoot MF 32 36 13 IR4027 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 36 (sumC IR4027)) IR4027) = true := by decide +kernel
lemma tR4027 : RootFree 68719476735 (inpA 4027) 13 (inpA 4027) := prove_rootFreeExact cR4027 (bc s269 ball_nil) oR4027
abbrev LR4029 : List (ℕ × ℕ) := [(56908320117,9)]
abbrev IR4029 : List W := mkInpwA 68719476735 14160148201 LR4029 (inpA 4029)
lemma cR4029 : checkNodeS 68719476735 14160148201 54559328534 MF 32 36 13 LR4029 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR4029 : (!okRoot MF 32 36 13 IR4029 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 36 (sumC IR4029)) IR4029) = true := by decide +kernel
lemma tR4029 : RootFree 68719476735 (inpA 4029) 13 (inpA 4029) := prove_rootFreeExact cR4029 (bc s270 ball_nil) oR4029
abbrev LR4030 : List (ℕ × ℕ) := [(41875933671,9)]
abbrev IR4030 : List W := mkInpwA 68719476735 14160148201 LR4030 (inpA 4030)
lemma cR4030 : checkNodeS 68719476735 14160148201 54559328534 MF 32 36 13 LR4030 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR4030 : (!okRoot MF 32 36 13 IR4030 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 36 (sumC IR4030)) IR4030) = true := by decide +kernel
lemma tR4030 : RootFree 68719476735 (inpA 4030) 13 (inpA 4030) := prove_rootFreeExact cR4030 (bc s137 ball_nil) oR4030
abbrev LR4031 : List (ℕ × ℕ) := [(41875933671,8),(56908320117,8),(654313959,8),(54761045235,9),(42530402343,9),(25082033600,9),(212211,7),(24696156183,7),(22900899861,6)]
abbrev IR4031 : List W := mkInpwA 68719476735 14160148201 LR4031 (inpA 4031)
lemma cR4031 : checkNodeS 68719476735 14160148201 54559328534 MF 9150170671482912 11147300467530085 13 LR4031 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR4031 : (!okRoot MF 9150170671482912 11147300467530085 13 IR4031 || !noptF 68719476735 14160148201 54559328534 MF 9150170671482912 13 0 (Nat.sub 11147300467530085 (sumC IR4031)) IR4031) = true := by decide +kernel
lemma tR4031 : RootFree 68719476735 (inpA 4031) 13 (inpA 4031) := prove_rootFreeExact cR4031 (bc s167 (bc s271 (bc s257 (bc s182 (bc s282 (bc s283 (bc s172 (bc s197 (bc s284 ball_nil))))))))) oR4031
abbrev LR4063 : List (ℕ × ℕ) := [(57982283136,9)]
abbrev IR4063 : List W := mkInpwA 68719476735 14160148201 LR4063 (inpA 4063)
lemma cR4063 : checkNodeS 68719476735 14160148201 54559328534 MF 32 36 13 LR4063 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR4063 : (!okRoot MF 32 36 13 IR4063 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 36 (sumC IR4063)) IR4063) = true := by decide +kernel
lemma tR4063 : RootFree 68719476735 (inpA 4063) 13 (inpA 4063) := prove_rootFreeExact cR4063 (bc s285 ball_nil) oR4063
abbrev LR4079 : List (ℕ × ℕ) := [(654313959,9)]
abbrev IR4079 : List W := mkInpwA 68719476735 14160148201 LR4079 (inpA 4079)
lemma cR4079 : checkNodeS 68719476735 14160148201 54559328534 MF 32 36 13 LR4079 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR4079 : (!okRoot MF 32 36 13 IR4079 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 36 (sumC IR4079)) IR4079) = true := by decide +kernel
lemma tR4079 : RootFree 68719476735 (inpA 4079) 13 (inpA 4079) := prove_rootFreeExact cR4079 (bc s223 ball_nil) oR4079
abbrev LR4087 : List (ℕ × ℕ) := [(49404373934,10),(66537905984,11),(801045487,11),(51266718703,11),(51266911168,11),(954437120,7),(52626197617,7),(238608398,7),(15036112910,7),(749734700,7),(47256177452,7),(954207800,7),(16361779215,10),(54774414579,10),(477218560,7)]
abbrev IR4087 : List W := mkInpwA 68719476735 14160148201 LR4087 (inpA 4087)
lemma cR4087 : checkNodeS 68719476735 14160148201 54559328534 MF 0x20820820820820820820820 0x268e39a69a69a69a28a28a3 13 LR4087 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR4087 : (!okRoot MF 0x20820820820820820820820 0x268e39a69a69a69a28a28a3 13 IR4087 || !noptF 68719476735 14160148201 54559328534 MF 0x20820820820820820820820 13 0 (Nat.sub 0x268e39a69a69a69a28a28a3 (sumC IR4087)) IR4087) = true := by decide +kernel
lemma tR4087 : RootFree 68719476735 (inpA 4087) 13 (inpA 4087) := prove_rootFreeExact cR4087 (bc s297 (bc s310 (bc s318 (bc s309 (bc s331 (bc s332 (bc s333 (bc s289 (bc s334 (bc s335 (bc s336 (bc s337 (bc s338 (bc s344 (bc s345 ball_nil))))))))))))))) oR4087
abbrev LR4091 : List (ℕ × ℕ) := [(57797729600,10)]
abbrev IR4091 : List W := mkInpwA 68719476735 14160148201 LR4091 (inpA 4091)
lemma cR4091 : checkNodeS 68719476735 14160148201 54559328534 MF 32 35 13 LR4091 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR4091 : (!okRoot MF 32 35 13 IR4091 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 35 (sumC IR4091)) IR4091) = true := by decide +kernel
lemma tR4091 : RootFree 68719476735 (inpA 4091) 13 (inpA 4091) := prove_rootFreeExact cR4091 (bc s354 ball_nil) oR4091
abbrev LR4093 : List (ℕ × ℕ) := [(57797512565,10)]
abbrev IR4093 : List W := mkInpwA 68719476735 14160148201 LR4093 (inpA 4093)
lemma cR4093 : checkNodeS 68719476735 14160148201 54559328534 MF 32 35 13 LR4093 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR4093 : (!okRoot MF 32 35 13 IR4093 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 35 (sumC IR4093)) IR4093) = true := by decide +kernel
lemma tR4093 : RootFree 68719476735 (inpA 4093) 13 (inpA 4093) := prove_rootFreeExact cR4093 (bc s355 ball_nil) oR4093
abbrev LR4094 : List (ℕ × ℕ) := [(42530245095,10)]
abbrev IR4094 : List W := mkInpwA 68719476735 14160148201 LR4094 (inpA 4094)
lemma cR4094 : checkNodeS 68719476735 14160148201 54559328534 MF 32 35 13 LR4094 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR4094 : (!okRoot MF 32 35 13 IR4094 || !noptF 68719476735 14160148201 54559328534 MF 32 13 0 (Nat.sub 35 (sumC IR4094)) IR4094) = true := by decide +kernel
lemma tR4094 : RootFree 68719476735 (inpA 4094) 13 (inpA 4094) := prove_rootFreeExact cR4094 (bc s353 ball_nil) oR4094
abbrev LR4095 : List (ℕ × ℕ) := [(57797729600,9),(33806219200,10),(922975735,10),(57982283190,9),(57797512565,9),(51254397935,10),(42530404800,9),(59070447095,11),(62292471482,9),(486541149,7),(241338,7),(251719695,7),(23622411648,6),(49392312366,7),(766774125,8),(839068850,7),(255651855,8),(64440241980,8),(42530402343,9)]
abbrev IR4095 : List W := mkInpwA 68719476735 14160148201 LR4095 (inpA 4095)
lemma cR4095 : checkNodeS 68719476735 14160148201 54559328534 MF 0x20820820820820820820820820820 0x249659a59a79a69a48a48e49238e4 13 LR4095 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oR4095 : (!okRoot MF 0x20820820820820820820820820820 0x249659a59a79a69a48a48e49238e4 13 IR4095 || !noptF 68719476735 14160148201 54559328534 MF 0x20820820820820820820820820820 13 0 (Nat.sub 0x249659a59a79a69a48a48e49238e4 (sumC IR4095)) IR4095) = true := by decide +kernel
lemma tR4095 : RootFree 68719476735 (inpA 4095) 13 (inpA 4095) := prove_rootFreeExact cR4095 (bc s369 (bc s391 (bc s408 (bc s409 (bc s410 (bc s415 (bc s416 (bc s432 (bc s435 (bc s436 (bc s417 (bc s387 (bc s437 (bc s389 (bc s438 (bc s392 (bc s439 (bc s440 (bc s379 ball_nil))))))))))))))))))) oR4095
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 100000 in
lemma main_refute : SubRefute 68719476735 13 := by
  apply fullRefute
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR2015
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR2031
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR2039
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR2043
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR2045
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR2046
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR2047
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3039
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3055
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3063
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3067
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3069
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3070
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3071
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3551
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3567
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3575
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3579
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3581
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3582
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3583
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3807
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3823
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3831
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3835
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3837
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3838
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3839
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3935
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3951
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3959
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3963
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3965
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3966
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3967
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR3999
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR4015
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR4023
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR4027
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR4029
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR4030
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR4031
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR4063
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR4079
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR4087
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR4091
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR4093
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR4094
  apply bc (P := fun m : ℕ => RootFree 68719476735 (inpA m) 13 (inpA m)) tR4095
  exact ball_nil

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (14160148201 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (14160148201 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125430__k14_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 10]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [8, 16]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [3, 18]⟩, ⟨.or, [9, 18]⟩, ⟨.or, [19, 20]⟩, ⟨.not, [22]⟩, ⟨.and, [17, 21]⟩, ⟨.or, [23, 24]⟩], 25⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125430__k14_aux

open PEqualNP.Outside.V_meta_125430__k14_aux in
theorem PEqualNP.Outside.V_meta_125430__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14160148201 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14160148201 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_⟩, fun C hb hrb hr => lower C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
