import PEqualNP.Defs.Represents
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.V_meta_125299__k14_aux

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
            (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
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
def TARGET_FULL : ℕ := 4433861375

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
lemma hGOAL_eq : enc (allCells.map (fun p => (4433861375 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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

def countedFlat (M D : Nat) (req : List Nat) : Finset Nat :=
  (req.map (· &&& M)).toFinset.filter (fun w => isFlatOn D w = true)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem restrictRoot {M D k q : Nat} {A req : List Nat}
    (hdom : D &&& M = D) (h0 : TARGET_FULL &&& D ≠ 0) (h1 : TARGET_FULL &&& D ≠ D)
    (hn : k ≤ q + (countedFlat M D req).card)
    (hd : SubRefuteFrom D A q) : RootFree M A k req := by
  intro zs S hlen hS hreq hp
  have ht : (TARGET_FULL &&& M) &&& D = TARGET_FULL &&& D := by
    rw [Nat.and_assoc, Nat.and_comm M D, hdom]
  have ht0 : (TARGET_FULL &&& M) &&& D ≠ 0 := by simpa only [ht] using h0
  have ht1 : (TARGET_FULL &&& M) &&& D ≠ D := by simpa only [ht] using h1
  have hav : ∀ w ∈ S, inAvailM D (avMA D A) (w &&& D) := by
    intro w hw
    obtain ⟨hm, _, _⟩ := Finset.mem_filter.mp (hS hw)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    rw [Nat.and_assoc, Nat.and_comm M D, hdom]
    by_cases hzero : a &&& D = 0
    · exact Or.inl hzero
    by_cases hone : a &&& D = D
    · exact Or.inr (Or.inl hone)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩), hzero, hone⟩))
  obtain ⟨m, hm, hb⟩ := liveTrace_proj_submat hdom ht0 ht1 zs S (avMA D A) (livePor_to_trace hp) hav
  have hs : countedFlat M D req ⊆ S.filter (fun w => isFlatOn D w = true) := by
    intro w hw
    obtain ⟨hm, hf⟩ := Finset.mem_filter.mp hw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    exact Finset.mem_filter.mpr ⟨hreq a ha, hf⟩
  have hcard := Finset.card_le_card hs
  rw [ht] at hb
  exact hd (build_mono hb (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem restrictSub {M D k : Nat} {A : List Nat}
    (hdom : D &&& M = D) (h0 : TARGET_FULL &&& D ≠ 0) (h1 : TARGET_FULL &&& D ≠ D)
    (hd : SubRefuteFrom D A k) : SubRefuteFrom M A k :=
  subRefuteFrom_of_rootFree (restrictRoot hdom h0 h1 (by simp [countedFlat]) hd)

structure SearchData where
  dom : ℕ
  target : ℕ
  other : ℕ
  pairs : ℕ
  guard : ℕ
  start : ℕ
  budget : ℕ
  lanes : List (ℕ × ℕ)
  inputs : List ℕ

def searchDataSound (d : SearchData) : Bool :=
  checkNodeS d.dom d.target d.other d.pairs d.guard d.start d.budget d.lanes

def checkSearch (d : SearchData) (root : Bool) : Bool :=
  let input := mkInpwA d.dom d.target d.lanes d.inputs
  let good := okRoot d.pairs d.guard d.start d.budget
  let roots := if root then input.sublists.filter (fun l => reqIn d.dom d.inputs l && good l)
    else input.sublists.filter good
  let starts := roots.map (fun l => (⟨0, d.start - sumC l, l⟩ : St))
  starts.all (fun (s : St) => !noptF d.dom d.target d.other d.pairs d.guard d.budget s.ls s.pz s.ws)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem compactSub {d : SearchData}
    (hs : ∀ l ∈ d.lanes, SubRefuteFrom l.1 d.inputs (l.2 - 1))
    (ok : (searchDataSound d && checkSearch d false) = true) :
    SubRefuteFrom d.dom d.inputs d.budget := by
  have h := Bool.and_eq_true_iff.mp ok
  exact prove_submatAS h.1 hs h.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem compactRoot {d : SearchData}
    (hs : ∀ l ∈ d.lanes, SubRefuteFrom l.1 d.inputs (l.2 - 1))
    (ok : (searchDataSound d && checkSearch d true) = true) :
    RootFree d.dom d.inputs d.budget d.inputs := by
  have h := Bool.and_eq_true_iff.mp ok
  exact prove_rootFreeS h.1 hs h.2

def searchStarts (d : SearchData) : List St :=
  let input := mkInpwA d.dom d.target d.lanes d.inputs
  let good := okRoot d.pairs d.guard d.start d.budget
  (input.sublists.filter (fun l => reqIn d.dom d.inputs l && good l)).map
    (fun l => (⟨0, d.start - sumC l, l⟩ : St))

def searchKids (d : SearchData) : List St :=
  (searchStarts d).flatMap (kidsL d.dom d.pairs d.guard 12)

def searchLeaf (d : SearchData) (s : St) : Bool :=
  !noptF d.dom d.target d.other d.pairs d.guard 12 s.ls s.pz s.ws

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stagedRoot {d : SearchData} (hd : d.budget = 13)
    (hs : ∀ l ∈ d.lanes, SubRefuteFrom l.1 d.inputs (l.2 - 1))
    (hc : searchDataSound d = true)
    (ng : (searchStarts d).all (fun (s : St) => !isGoalW d.target s.ws) = true)
    (children : (searchKids d).all (searchLeaf d) = true) :
    RootFree d.dom d.inputs d.budget d.inputs := by
  apply prove_rootFreeS hc hs
  change (searchStarts d).all (fun (s : St) =>
    !noptF d.dom d.target d.other d.pairs d.guard d.budget s.ls s.pz s.ws) = true
  rw [hd]
  exact expand_refute d.dom d.target d.other d.pairs d.guard 10 (searchStarts d) ng children

def singleStarts (d : SearchData) : List St :=
  let input := mkInpwA d.dom d.target d.lanes d.inputs
  if okRoot d.pairs d.guard d.start d.budget input then
    [⟨0, d.start - sumC input, input⟩]
  else []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem starts_single_subset (d : SearchData) : searchStarts d ⊆ singleStarts d := by
  let input := mkInpwA d.dom d.target d.lanes d.inputs
  intro s hs
  change s ∈ ((input.sublists.filter (fun l => reqIn d.dom d.inputs l &&
    okRoot d.pairs d.guard d.start d.budget l)).map
    (fun l => (⟨0, d.start - sumC l, l⟩ : St))) at hs
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
  obtain ⟨hl, hgood⟩ := List.mem_filter.mp hl
  obtain ⟨hreq, hok⟩ := Bool.and_eq_true_iff.mp hgood
  have sub : l.Sublist input := List.mem_sublists.mp hl
  have hn : (input.map W.tt).Nodup := by
    dsimp only [input]
    rw [mkInpwA_tt]
    exact dedupNat_nodup _ _ List.nodup_nil
  have covered : input.map W.tt ⊆ l.map W.tt := by
    intro t ht
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
    obtain ⟨x, hx, rfl, _, _⟩ := mem_mkInpwA hw
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hreq x hx)
  have same : l = input := sub.eq_of_length_le (by
    simpa only [List.length_map] using hn.length_le_of_subset covered)
  subst l
  change _ ∈ (if okRoot d.pairs d.guard d.start d.budget input then [_] else [])
  simp [hok] <;> exact ⟨rfl, rfl⟩

def singleCheck (d : SearchData) : Bool :=
  (singleStarts d).all (fun (s : St) =>
    !noptF d.dom d.target d.other d.pairs d.guard d.budget s.ls s.pz s.ws)

def singleKids (d : SearchData) : List St :=
  (singleStarts d).flatMap (kidsL d.dom d.pairs d.guard 12)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem singleRoot {d : SearchData}
    (hs : ∀ l ∈ d.lanes, SubRefuteFrom l.1 d.inputs (l.2 - 1))
    (hc : searchDataSound d = true) (h : singleCheck d = true) :
    RootFree d.dom d.inputs d.budget d.inputs := by
  apply prove_rootFreeS hc hs
  change (searchStarts d).all _ = true
  exact List.all_eq_true.mpr (fun s hs => List.all_eq_true.mp h s (starts_single_subset d hs))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem singleCompact {d : SearchData}
    (hs : ∀ l ∈ d.lanes, SubRefuteFrom l.1 d.inputs (l.2 - 1))
    (ok : (searchDataSound d && singleCheck d) = true) :
    RootFree d.dom d.inputs d.budget d.inputs :=
  singleRoot hs (Bool.and_eq_true_iff.mp ok).1 (Bool.and_eq_true_iff.mp ok).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem singleStaged {d : SearchData} (hd : d.budget = 13)
    (hs : ∀ l ∈ d.lanes, SubRefuteFrom l.1 d.inputs (l.2 - 1))
    (hc : searchDataSound d = true)
    (ng : (singleStarts d).all (fun (s : St) => !isGoalW d.target s.ws) = true)
    (children : (singleKids d).all (searchLeaf d) = true) :
    RootFree d.dom d.inputs d.budget d.inputs := by
  apply singleRoot hs hc
  unfold singleCheck
  rw [hd]
  exact expand_refute d.dom d.target d.other d.pairs d.guard 10 (singleStarts d) ng children

def plainStarts (d : SearchData) : List St :=
  let input := mkInpwA d.dom d.target d.lanes d.inputs
  (input.sublists.filter (okRoot d.pairs d.guard d.start d.budget)).map
    (fun l => (⟨0, d.start - sumC l, l⟩ : St))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem plainSub {d : SearchData}
    (hs : ∀ p ∈ d.lanes, SubRefuteFrom p.1 d.inputs (p.2 - 1))
    (hc : searchDataSound d = true)
    (check : (plainStarts d).all (fun s => !noptF d.dom d.target d.other d.pairs d.guard d.budget s.ls s.pz s.ws) = true) :
    SubRefuteFrom d.dom d.inputs d.budget := prove_submatAS hc hs check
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

theorem stockTransfer {M k : Nat} {A B : List Nat}
    (h : (A.map (fun x => x &&& M)).all (fun x => (B.map (fun y => y &&& M)).contains x) = true)
    (hb : SubRefuteFrom M B k) : SubRefuteFrom M A k := by
  intro h0
  apply hb
  apply build_subset h0
  intro x hx
  simp only [avMA, Finset.mem_filter, List.mem_toFinset] at hx ⊢
  exact ⟨List.contains_iff_mem.mp (List.all_eq_true.mp h x hx.1), hx.2⟩

def goodStock (M : Nat) (A : List Nat) : Bool :=
  A.all (fun x => (x &&& M == x) && (x != 0) && (x != M))

def stockCover (d : SearchData) (R : List (List Nat)) : Bool :=
  let input := mkInpwA d.dom d.target d.lanes d.inputs
  let ok := input.sublists.filter (fun s => reqIn d.dom [] s && okRoot d.pairs d.guard d.start d.budget s)
  ok.all (fun s => R.contains (s.map W.tt)) && R.all (goodStock d.dom)

theorem closeStocks {d : SearchData} {R : List (List Nat)}
    (ht : d.target = TARGET_FULL &&& d.dom)
    (hs : searchDataSound d = true)
    (hc : stockCover d R = true)
    (hL : ∀ x ∈ d.lanes, SubRefuteFrom x.1 d.inputs (x.2-1))
    (ha : ∀ a ∈ R, RootFree d.dom a d.budget a) : SubRefuteFrom d.dom d.inputs d.budget := by
  apply subRefuteFrom_of_rootFree
  apply coverByRoots (checkNodeA_mk hs) hL
  intro l hl zs hk hp
  have checks := Bool.and_eq_true_iff.mp hc
  let a := l.map W.tt
  have hmem : a ∈ R := List.contains_iff_mem.mp (List.all_eq_true.mp checks.1 l hl)
  have proper {x : Nat} (hx : x ∈ a) : x &&& d.dom = x ∧ x ≠ 0 ∧ x ≠ d.dom := by
    have g := List.all_eq_true.mp (List.all_eq_true.mp checks.2 a hmem) x hx
    simpa [Bool.and_eq_true, and_assoc] using g
  apply ha a hmem zs a.toFinset hk
  · intro x hx
    have hm := List.mem_toFinset.mp hx
    have hh := proper hm
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hm, hh.1⟩),hh.2⟩
  · intro x hx
    rw [(proper hx).1]
    exact List.mem_toFinset.mpr hx
  · rw [← ht]
    exact hp

abbrev shardEval (d : SearchData) (k : Nat) (s : St) : Bool :=
  !noptF d.dom d.target d.other d.pairs d.guard k s.ls s.pz s.ws
abbrev shardKids (d : SearchData) (k : Nat) := kidsL d.dom d.pairs d.guard k
abbrev shardGoal (d : SearchData) (s : St) := !isGoalW d.target s.ws
theorem shardStep (d : SearchData) (k : Nat) (s : St) (a : shardGoal d s = true)
    (h : (shardKids d (k+2) s).all (shardEval d (k+2)) = true) :
    [s].all (shardEval d (k+3)) = true := by
  exact expand_refute d.dom d.target d.other d.pairs d.guard k [s]
    (by simpa only [List.all_cons,List.all_nil,Bool.and_true] using a)
    (by simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using h)
theorem shardAll {L R : List St} {f : St → Bool}
    (hc : L.all R.contains = true) (ok : R.all f = true) : L.all f = true :=
  List.all_eq_true.mpr fun s hs => List.all_eq_true.mp ok s (List.contains_iff_mem.mp (List.all_eq_true.mp hc s hs))
theorem shardPlain {d : SearchData} {R : List St}
    (hs : ∀ p ∈ d.lanes, SubRefuteFrom p.1 d.inputs (p.2-1))
    (hc : searchDataSound d = true) (hm : (plainStarts d).all R.contains = true)
    (ok : R.all (shardEval d d.budget) = true) : SubRefuteFrom d.dom d.inputs d.budget :=
  plainSub hs hc (shardAll hm ok)
theorem shardSingle {d : SearchData} {R : List St}
    (hs : ∀ p ∈ d.lanes, SubRefuteFrom p.1 d.inputs (p.2-1))
    (hc : searchDataSound d = true) (hm : (singleStarts d).all R.contains = true)
    (ok : R.all (shardEval d d.budget) = true) : RootFree d.dom d.inputs d.budget d.inputs :=
  singleRoot hs hc (shardAll hm ok)

abbrev dt0 : SearchData := ⟨24966,16518,8448,255,0,0,3,[],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t0 : SubRefuteFrom 24966 INP_ALL 3 := compactSub (d := dt0) (ball_nil) (by decide +kernel)
abbrev dt1 : SearchData := ⟨58240,17024,41216,511,0,0,3,[],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t1 : SubRefuteFrom 58240 INP_ALL 3 := compactSub (d := dt1) (ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t2 : SubRefuteFrom 54080 INP_ALL 3 := transportA (M' := 24966) (A' := INP_ALL) [(29,34),(17,33),(17,23),(17,31),(16,27),(16,22),(16,25),(13,15),(13,21),(13,19),(11,32),(10,26),(7,14),(7,9),(7,20),(5,30),(4,24),(2,6),(1,12),(1,3),(1,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t3 : SubRefuteFrom 91520 INP_ALL 3 := transportA (M' := 58240) (A' := INP_ALL) [(1,2),(3,4),(6,12),(7,14),(8,13),(9,16),(10,15),(11,17),(19,20),(21,22),(25,26),(27,28),(31,32),(33,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t4 : SubRefuteFrom 116480 INP_ALL 3 := transportA (M' := 58240) (A' := INP_ALL) [(31,32),(31,33),(31,34),(25,26),(25,27),(25,28),(19,20),(19,21),(19,22),(11,17),(8,15),(8,10),(8,13),(7,14),(7,9),(7,16),(6,12),(1,2),(1,3),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t5 : SubRefuteFrom 232960 INP_ALL 3 := transportA (M' := 24966) (A' := INP_ALL) [(2,11),(2,34),(2,26),(2,7),(2,16),(2,27),(2,19),(2,12),(2,3),(2,23),(2,30),(1,17),(1,33),(1,20),(1,6),(1,4),(1,29),(1,31),(1,14),(1,9),(1,22),(1,24),(0,5),(0,35),(0,32),(0,8),(0,10),(0,28),(0,25),(0,13),(0,15),(0,21),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t6 : SubRefuteFrom 4793472 INP_ALL 3 := transportA (M' := 58240) (A' := INP_ALL) [(17,31),(11,34),(11,29),(11,33),(11,23),(11,32),(9,22),(9,26),(8,10),(8,28),(8,27),(8,21),(8,20),(7,16),(7,25),(7,15),(7,19),(7,14),(5,30),(2,6),(2,4),(2,24),(2,3),(2,18),(1,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t7 : SubRefuteFrom 6391296 INP_ALL 3 := transportA (M' := 58240) (A' := INP_ALL) [(17,33),(17,23),(17,31),(13,15),(13,21),(13,19),(11,34),(11,29),(11,32),(9,22),(9,25),(9,14),(8,10),(8,28),(8,26),(7,16),(7,27),(7,20),(5,30),(2,6),(2,4),(2,24),(1,12),(1,3),(1,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t8 : SubRefuteFrom 14683648 INP_ALL 3 := transportA (M' := 58240) (A' := INP_ALL) [(31,33),(31,35),(31,32),(31,34),(25,27),(25,29),(25,26),(25,28),(13,21),(13,17),(13,20),(13,16),(13,19),(13,15),(13,23),(13,14),(13,22),(12,18),(7,9),(7,11),(7,8),(7,10),(1,3),(1,5),(1,2),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t9 : SubRefuteFrom 408946176 INP_ALL 3 := transportA (M' := 58240) (A' := INP_ALL) [(17,34),(11,33),(11,29),(11,32),(11,23),(11,31),(10,15),(10,28),(10,14),(10,22),(10,13),(8,21),(8,25),(7,9),(7,27),(7,26),(7,20),(7,19),(5,30),(4,12),(1,6),(1,3),(1,24),(1,2),(1,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t10 : SubRefuteFrom 409042944 INP_ALL 3 := transportA (M' := 58240) (A' := INP_ALL) [(29,32),(17,33),(17,23),(17,31),(14,27),(14,20),(14,25),(13,15),(13,21),(13,19),(11,34),(8,28),(7,16),(7,9),(7,22),(5,30),(4,6),(2,24),(1,12),(1,3),(1,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t11 : SubRefuteFrom 425984000 INP_ALL 3 := transportA (M' := 58240) (A' := INP_ALL) [(32,33),(32,34),(30,31),(17,29),(14,27),(14,16),(14,26),(14,15),(14,28),(13,24),(12,25),(11,23),(8,21),(8,10),(8,20),(8,9),(8,22),(7,18),(6,19),(2,3),(2,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t12 : SubRefuteFrom 671255040 INP_ALL 3 := transportA (M' := 24966) (A' := INP_ALL) [(31,35),(31,34),(31,32),(31,33),(5,10),(5,14),(5,27),(5,19),(4,8),(4,15),(4,25),(4,23),(3,7),(3,17),(3,28),(3,20),(2,9),(2,13),(2,29),(2,22),(1,11),(1,16),(1,26),(1,21),(0,6),(0,12),(0,24),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t13 : SubRefuteFrom 939753472 INP_ALL 3 := transportA (M' := 58240) (A' := INP_ALL) [(32,33),(32,35),(31,34),(10,13),(10,28),(10,19),(8,15),(8,29),(8,20),(8,9),(8,17),(8,26),(8,21),(8,11),(8,14),(8,27),(8,23),(7,16),(7,25),(7,22),(6,12),(6,24),(6,18),(2,3),(2,5),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t14 : SubRefuteFrom 6442475904 INP_ALL 3 := transportA (M' := 58240) (A' := INP_ALL) [(23,27),(23,34),(21,33),(21,35),(21,29),(21,28),(21,22),(15,31),(15,17),(15,25),(15,16),(15,19),(9,32),(9,11),(9,26),(9,10),(9,20),(7,14),(3,30),(3,5),(3,24),(3,4),(3,18),(2,6),(1,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t15 : SubRefuteFrom 13086229248 INP_ALL 3 := transportA (M' := 58240) (A' := INP_ALL) [(10,15),(10,26),(10,34),(10,17),(10,20),(10,31),(10,11),(10,21),(10,25),(8,33),(8,29),(8,22),(8,13),(7,9),(7,27),(7,28),(7,16),(7,14),(7,32),(7,35),(7,23),(7,19),(1,6),(1,3),(1,24),(1,4),(1,12),(1,2),(1,30),(1,5),(1,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t16 : SubRefuteFrom 21480161280 INP_ALL 3 := transportA (M' := 24966) (A' := INP_ALL) [(5,17),(5,35),(5,29),(5,11),(5,23),(4,15),(4,31),(4,28),(4,9),(4,19),(3,13),(3,34),(3,27),(3,7),(3,22),(2,14),(2,32),(2,26),(2,8),(2,20),(1,16),(1,33),(1,25),(1,10),(1,21),(0,12),(0,30),(0,24),(0,6),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t17 : SubRefuteFrom 22554083328 INP_ALL 3 := transportA (M' := 58240) (A' := INP_ALL) [(17,35),(17,29),(15,34),(15,27),(15,16),(15,33),(15,28),(14,32),(14,26),(12,31),(12,24),(12,13),(12,30),(12,25),(11,23),(10,21),(9,22),(8,20),(7,18),(6,19),(3,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t18 : SubRefuteFrom 47244643072 INP_ALL 3 := transportA (M' := 58240) (A' := INP_ALL) [(17,34),(17,25),(17,21),(16,31),(16,27),(16,23),(15,35),(15,28),(15,19),(14,32),(14,26),(14,20),(13,33),(13,29),(13,22),(12,30),(12,24),(12,18),(7,9),(7,11),(7,10),(1,3),(1,5),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t1
abbrev dt19 : SearchData := ⟨124800,82560,42240,65535,0,0,4,[],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t19 : SubRefuteFrom 124800 INP_ALL 4 := compactSub (d := dt19) (ball_nil) (by decide +kernel)
abbrev dt20 : SearchData := ⟨1597830,16518,1581312,65535,0,0,3,[],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t20 : SubRefuteFrom 1597830 INP_ALL 3 := compactSub (d := dt20) (ball_nil) (by decide +kernel)
abbrev dt21 : SearchData := ⟨7866240,4194944,3671296,32767,0,0,3,[],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t21 : SubRefuteFrom 7866240 INP_ALL 3 := compactSub (d := dt21) (ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t22 : SubRefuteFrom 409044480 INP_ALL 4 := transportA (M' := 124800) (A' := INP_ALL) [(17,33),(17,23),(17,31),(13,15),(13,21),(13,19),(11,34),(11,29),(11,32),(9,22),(9,25),(9,14),(8,10),(8,28),(8,26),(7,16),(7,27),(7,20),(5,30),(2,6),(2,4),(2,24),(1,12),(1,3),(1,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t23 : SubRefuteFrom 6444048768 INP_ALL 3 := transportA (M' := 7866240) (A' := INP_ALL) [(9,32),(9,23),(9,25),(9,16),(8,20),(8,19),(8,13),(8,15),(8,33),(8,35),(8,29),(8,28),(8,10),(7,14),(7,21),(7,31),(7,17),(7,27),(7,34),(7,11),(7,26),(7,22),(1,12),(1,3),(1,30),(1,5),(1,24),(1,4),(1,6),(1,2),(1,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t24 : SubRefuteFrom 13086278400 INP_ALL 4 := transportA (M' := 124800) (A' := INP_ALL) [(17,21),(17,31),(16,27),(16,34),(16,29),(16,22),(16,25),(13,15),(13,33),(13,35),(13,23),(13,19),(10,26),(7,14),(7,9),(7,32),(7,11),(7,20),(4,24),(2,6),(1,12),(1,3),(1,30),(1,5),(1,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t25 : SubRefuteFrom 19332146304 INP_ALL 3 := transportA (M' := 7866240) (A' := INP_ALL) [(15,20),(15,31),(15,17),(15,26),(15,33),(15,23),(15,25),(13,14),(13,32),(13,35),(13,29),(13,27),(13,21),(13,19),(7,16),(7,8),(7,34),(7,11),(7,28),(7,9),(7,22),(4,6),(1,12),(1,2),(1,30),(1,5),(1,24),(1,3),(1,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t26 : SubRefuteFrom 21480162560 INP_ALL 3 := transportA (M' := 1597830) (A' := INP_ALL) [(5,17),(5,23),(5,11),(5,35),(5,29),(2,16),(2,21),(2,7),(2,32),(2,28),(2,3),(2,13),(2,20),(2,10),(2,33),(2,25),(1,14),(1,22),(1,9),(1,31),(1,26),(1,4),(1,15),(1,19),(1,8),(1,34),(1,27),(0,12),(0,18),(0,6),(0,30),(0,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t20
abbrev dt27 : SearchData := ⟨58254,17038,41216,262143,0,0,4,[],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t27 : SubRefuteFrom 58254 INP_ALL 4 := compactSub (d := dt27) (ball_nil) (by decide +kernel)
abbrev dt28 : SearchData := ⟨5858688,4276352,1582336,1048575,0,0,5,[],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t28 : SubRefuteFrom 5858688 INP_ALL 5 := compactSub (d := dt28) (ball_nil) (by decide +kernel)
abbrev dt29 : SearchData := ⟨10119552,149632,9969920,1048575,0,0,4,[],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t29 : SubRefuteFrom 10119552 INP_ALL 4 := compactSub (d := dt29) (ball_nil) (by decide +kernel)
abbrev dt30 : SearchData := ⟨13315200,4393088,8922112,1048575,0,0,5,[],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t30 : SubRefuteFrom 13315200 INP_ALL 5 := compactSub (d := dt30) (ball_nil) (by decide +kernel)
abbrev dt31 : SearchData := ⟨14180155392,4429447168,9750708224,262143,0,0,4,[],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t31 : SubRefuteFrom 14180155392 INP_ALL 4 := compactSub (d := dt31) (ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t32 : SubRefuteFrom 7456512 INP_ALL 5 := transportA (M' := 5858688) (A' := INP_ALL) [(1,3),(7,9),(13,15),(19,21),(25,27),(31,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t33 : SubRefuteFrom 13110450 INP_ALL 4 := transportA (M' := 58254) (A' := INP_ALL) [(2,4),(3,5),(8,10),(9,11),(12,18),(13,19),(14,22),(15,23),(16,20),(17,21),(26,28),(27,29),(32,34),(33,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t34 : SubRefuteFrom 14913024 INP_ALL 5 := transportA (M' := 13315200) (A' := INP_ALL) [(31,33),(31,32),(25,27),(25,26),(19,21),(19,20),(13,15),(13,14),(7,9),(7,8),(1,3),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t35 : SubRefuteFrom 218157888 INP_ALL 5 := transportA (M' := 13315200) (A' := INP_ALL) [(30,31),(30,32),(30,34),(30,33),(30,35),(19,26),(19,22),(19,27),(19,23),(19,24),(18,25),(18,20),(18,28),(18,21),(18,29),(7,14),(7,10),(7,15),(7,11),(7,12),(6,13),(6,8),(6,16),(6,9),(6,17),(0,1),(0,2),(0,4),(0,3),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t36 : SubRefuteFrom 221564928 INP_ALL 5 := transportA (M' := 5858688) (A' := INP_ALL) [(23,32),(11,33),(8,21),(5,31),(5,29),(5,34),(5,17),(5,30),(4,13),(4,24),(3,7),(3,27),(3,10),(3,15),(3,6),(2,19),(2,26),(2,22),(2,14),(2,18),(0,1),(0,25),(0,28),(0,16),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t37 : SubRefuteFrom 234939264 INP_ALL 5 := transportA (M' := 5858688) (A' := INP_ALL) [(1,2),(3,4),(6,12),(7,14),(8,13),(9,16),(10,15),(11,17),(18,24),(19,26),(20,25),(21,28),(22,27),(23,29),(31,32),(33,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t38 : SubRefuteFrom 419534400 INP_ALL 5 := transportA (M' := 13315200) (A' := INP_ALL) [(30,31),(30,34),(30,33),(30,35),(20,26),(18,25),(18,22),(18,27),(18,23),(18,24),(18,19),(18,28),(18,21),(18,29),(8,14),(6,13),(6,10),(6,15),(6,11),(6,12),(6,7),(6,16),(6,9),(6,17),(0,1),(0,4),(0,3),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t39 : SubRefuteFrom 425984025 INP_ALL 4 := transportA (M' := 58254) (A' := INP_ALL) [(32,33),(32,34),(30,31),(17,29),(14,27),(14,16),(14,26),(14,15),(14,28),(13,24),(12,25),(11,23),(8,21),(8,10),(8,20),(8,9),(8,22),(7,18),(6,19),(2,3),(2,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t40 : SubRefuteFrom 425985600 INP_ALL 5 := transportA (M' := 13315200) (A' := INP_ALL) [(30,31),(30,34),(30,33),(30,35),(8,20),(8,26),(8,14),(6,19),(6,28),(6,15),(6,11),(6,18),(6,25),(6,16),(6,9),(6,23),(6,24),(6,13),(6,10),(6,21),(6,29),(6,12),(6,7),(6,22),(6,27),(6,17),(0,1),(0,4),(0,3),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t41 : SubRefuteFrom 436315776 INP_ALL 5 := transportA (M' := 5858688) (A' := INP_ALL) [(31,34),(31,33),(31,32),(23,29),(20,25),(20,22),(20,27),(19,28),(19,21),(19,26),(18,24),(11,17),(8,13),(8,10),(8,15),(7,16),(7,9),(7,14),(6,12),(1,4),(1,3),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t42 : SubRefuteFrom 443025024 INP_ALL 5 := transportA (M' := 5858688) (A' := INP_ALL) [(31,34),(31,33),(31,32),(11,23),(11,29),(11,17),(10,21),(10,26),(10,13),(9,20),(9,25),(9,16),(8,19),(8,28),(8,15),(7,22),(7,27),(7,14),(6,18),(6,24),(6,12),(1,4),(1,3),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t43 : SubRefuteFrom 477216768 INP_ALL 5 := transportA (M' := 5858688) (A' := INP_ALL) [(1,24),(2,18),(3,6),(4,12),(5,30),(7,27),(8,21),(10,15),(11,33),(13,28),(14,22),(17,34),(19,26),(23,32),(29,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t44 : SubRefuteFrom 698781696 INP_ALL 5 := transportA (M' := 5858688) (A' := INP_ALL) [(5,31),(5,28),(5,14),(5,18),(3,7),(3,27),(3,8),(3,21),(3,11),(3,33),(3,10),(3,15),(3,6),(2,19),(2,29),(2,32),(2,22),(2,17),(2,30),(2,4),(2,13),(2,24),(0,1),(0,25),(0,26),(0,20),(0,23),(0,35),(0,34),(0,16),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t45 : SubRefuteFrom 738380544 INP_ALL 5 := transportA (M' := 13315200) (A' := INP_ALL) [(1,2),(3,4),(6,12),(7,14),(8,13),(9,16),(10,15),(11,17),(18,24),(19,26),(20,25),(21,28),(22,27),(23,29),(31,32),(33,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t46 : SubRefuteFrom 939757056 INP_ALL 5 := transportA (M' := 13315200) (A' := INP_ALL) [(31,34),(31,33),(31,32),(23,29),(20,25),(20,22),(20,27),(19,28),(19,21),(19,26),(18,24),(11,17),(8,13),(8,10),(8,15),(7,16),(7,9),(7,14),(6,12),(1,4),(1,3),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t47 : SubRefuteFrom 954207744 INP_ALL 5 := transportA (M' := 5858688) (A' := INP_ALL) [(32,35),(31,34),(31,33),(11,20),(11,29),(11,14),(8,23),(8,26),(8,17),(7,22),(7,27),(7,13),(7,10),(7,21),(7,25),(7,16),(7,9),(7,19),(7,28),(7,15),(6,18),(6,24),(6,12),(2,5),(1,4),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t48 : SubRefuteFrom 954433536 INP_ALL 5 := transportA (M' := 5858688) (A' := INP_ALL) [(20,23),(20,35),(20,32),(19,29),(19,31),(19,26),(14,22),(14,17),(14,34),(13,28),(10,15),(8,21),(8,11),(8,33),(7,27),(4,12),(3,6),(2,18),(2,5),(2,30),(1,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t49 : SubRefuteFrom 7516221888 INP_ALL 5 := transportA (M' := 13315200) (A' := INP_ALL) [(23,30),(23,27),(21,35),(21,24),(20,34),(20,26),(20,22),(20,32),(20,28),(19,31),(19,25),(18,33),(18,29),(14,16),(12,15),(12,17),(8,10),(6,9),(6,11),(2,4),(0,3),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t50 : SubRefuteFrom 7518028224 INP_ALL 5 := transportA (M' := 5858688) (A' := INP_ALL) [(8,20),(8,19),(8,31),(8,35),(8,29),(8,28),(8,10),(7,32),(7,23),(7,25),(7,34),(7,11),(7,26),(7,22),(2,21),(2,13),(2,30),(2,5),(2,27),(2,16),(2,6),(1,33),(1,17),(1,24),(1,4),(1,9),(1,14),(1,18),(0,3),(0,15),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t51 : SubRefuteFrom 7518056448 INP_ALL 4 := transportA (M' := 10119552) (A' := INP_ALL) [(22,25),(16,26),(16,34),(16,29),(14,32),(14,35),(14,17),(13,20),(13,31),(13,23),(5,15),(5,8),(5,30),(4,27),(4,10),(4,24),(2,33),(2,11),(2,12),(1,21),(1,7),(1,18),(0,3),(0,9),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t52 : SubRefuteFrom 13958697792 INP_ALL 5 := transportA (M' := 13315200) (A' := INP_ALL) [(20,34),(20,26),(20,22),(20,32),(20,28),(18,31),(18,27),(18,23),(18,30),(18,25),(18,21),(18,35),(18,24),(18,19),(18,33),(18,29),(14,16),(12,13),(12,15),(12,17),(8,10),(6,7),(6,9),(6,11),(2,4),(0,1),(0,3),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t53 : SubRefuteFrom 13962052416 INP_ALL 5 := transportA (M' := 5858688) (A' := INP_ALL) [(3,13),(3,30),(3,5),(3,25),(3,34),(3,11),(3,26),(3,22),(3,9),(3,14),(3,18),(2,19),(2,33),(2,17),(2,24),(2,4),(2,7),(2,32),(2,23),(2,27),(2,16),(2,6),(0,1),(0,31),(0,35),(0,29),(0,28),(0,10),(0,8),(0,20),(0,21),(0,15),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t54 : SubRefuteFrom 14176748352 INP_ALL 5 := transportA (M' := 5858688) (A' := INP_ALL) [(9,14),(9,27),(9,16),(8,26),(8,28),(8,10),(5,19),(5,30),(3,13),(3,33),(3,17),(3,21),(3,12),(2,25),(2,34),(2,11),(2,20),(2,24),(2,4),(2,7),(2,32),(2,29),(2,22),(2,6),(0,1),(0,31),(0,35),(0,23),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t55 : SubRefuteFrom 14176800768 INP_ALL 5 := transportA (M' := 5858688) (A' := INP_ALL) [(23,35),(18,31),(18,21),(18,34),(18,20),(18,30),(18,19),(18,33),(18,22),(18,32),(12,13),(12,15),(12,16),(12,14),(11,29),(6,25),(6,9),(6,28),(6,8),(6,24),(6,7),(6,27),(6,10),(6,26),(0,1),(0,3),(0,4),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t56 : SubRefuteFrom 15267267456 INP_ALL 5 := transportA (M' := 5858688) (A' := INP_ALL) [(19,31),(19,35),(19,23),(13,33),(13,17),(13,21),(11,20),(11,25),(11,34),(9,14),(9,27),(9,16),(8,26),(8,28),(8,10),(7,32),(7,29),(7,22),(3,12),(2,24),(2,4),(2,6),(1,30),(1,5),(1,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t57 : SubRefuteFrom 22554084672 INP_ALL 5 := transportA (M' := 5858688) (A' := INP_ALL) [(10,20),(4,19),(4,34),(4,23),(4,28),(4,21),(4,16),(4,18),(3,13),(3,30),(3,5),(3,25),(3,33),(3,17),(3,24),(2,7),(2,32),(2,11),(2,26),(2,9),(2,14),(2,6),(0,1),(0,31),(0,35),(0,29),(0,27),(0,15),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t58 : SubRefuteFrom 23622411648 INP_ALL 5 := transportA (M' := 5858688) (A' := INP_ALL) [(23,35),(23,29),(21,33),(21,27),(20,34),(20,26),(20,22),(20,32),(20,28),(19,31),(19,25),(18,30),(18,24),(14,16),(8,10),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t59 : SubRefuteFrom 23628088704 INP_ALL 4 := transportA (M' := 14180155392) (A' := INP_ALL) [(33,34),(30,31),(11,17),(11,29),(11,23),(10,15),(10,28),(10,21),(9,16),(9,27),(9,22),(8,14),(8,26),(8,20),(7,12),(7,25),(7,18),(6,13),(6,24),(6,19),(3,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t60 : SubRefuteFrom 23628177408 INP_ALL 4 := transportA (M' := 10119552) (A' := INP_ALL) [(14,32),(14,35),(14,17),(13,20),(13,31),(13,23),(11,16),(11,26),(11,33),(9,10),(9,28),(9,27),(8,34),(8,29),(8,15),(7,22),(7,25),(7,21),(3,6),(3,4),(3,24),(2,30),(2,5),(2,12),(1,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t61 : SubRefuteFrom 30064887552 INP_ALL 5 := transportA (M' := 5858688) (A' := INP_ALL) [(23,35),(23,29),(20,34),(20,26),(20,22),(20,32),(20,28),(19,33),(19,25),(19,21),(19,31),(19,27),(18,30),(18,24),(14,16),(13,15),(8,10),(7,9),(2,4),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t62 : SubRefuteFrom 30072225792 INP_ALL 4 := transportA (M' := 10119552) (A' := INP_ALL) [(14,32),(14,35),(14,17),(9,10),(9,28),(9,25),(9,19),(9,21),(8,34),(8,29),(8,13),(8,20),(8,33),(8,11),(8,16),(8,26),(8,31),(8,23),(8,15),(7,22),(7,27),(2,30),(2,5),(2,12),(1,18),(1,3),(1,6),(1,4),(1,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t63 : SubRefuteFrom 30534647808 INP_ALL 5 := transportA (M' := 5858688) (A' := INP_ALL) [(1,3),(2,4),(6,24),(7,27),(8,28),(9,25),(10,26),(11,29),(13,15),(14,16),(18,30),(19,33),(20,34),(21,31),(22,32),(23,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t64 : SubRefuteFrom 40802347392 INP_ALL 5 := transportA (M' := 13315200) (A' := INP_ALL) [(23,35),(23,29),(22,32),(22,27),(21,34),(21,26),(20,33),(20,28),(19,31),(19,25),(18,30),(18,24),(14,15),(14,16),(8,9),(8,10),(2,3),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t65 : SubRefuteFrom 47244823296 INP_ALL 5 := transportA (M' := 13315200) (A' := INP_ALL) [(23,35),(23,29),(19,33),(19,28),(19,20),(19,31),(19,27),(19,22),(19,32),(19,25),(19,21),(19,34),(19,26),(18,30),(18,24),(13,15),(13,16),(13,14),(7,9),(7,10),(7,8),(1,3),(1,4),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t66 : SubRefuteFrom 47982840576 INP_ALL 5 := transportA (M' := 5858688) (A' := INP_ALL) [(17,21),(11,20),(11,29),(11,19),(11,35),(11,22),(9,14),(9,27),(9,13),(9,33),(9,16),(8,26),(8,25),(8,31),(8,34),(8,10),(7,32),(7,28),(5,18),(3,12),(1,30),(1,4),(1,6),(1,2),(1,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t67 : SubRefuteFrom 47983017984 INP_ALL 5 := transportA (M' := 5858688) (A' := INP_ALL) [(21,31),(20,35),(20,22),(20,32),(20,23),(20,34),(19,33),(18,30),(14,17),(14,16),(13,15),(9,25),(8,29),(8,10),(8,26),(8,11),(8,28),(7,27),(6,24),(2,5),(2,4),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t28
abbrev dt68 : SearchData := ⟨5858710,4276374,1582336,34359738367,0,0,6,[],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t68 : SubRefuteFrom 5858710 INP_ALL 6 := compactSub (d := dt68) (ball_nil) (by decide +kernel)
abbrev dt69 : SearchData := ⟨7989120,4276864,3712256,34359738367,32,32,6,[(5858688,6)],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t69 : SubRefuteFrom 7989120 INP_ALL 6 := compactSub (d := dt69) (bc t28 (ball_nil)) (by decide +kernel)
abbrev dt70 : SearchData := ⟨10385856,415936,9969920,34359738367,0,0,5,[],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t70 : SubRefuteFrom 10385856 INP_ALL 5 := compactSub (d := dt70) (ball_nil) (by decide +kernel)
abbrev dt71 : SearchData := ⟨13315250,4393138,8922112,4294967295,0,0,6,[],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t71 : SubRefuteFrom 13315250 INP_ALL 6 := compactSub (d := dt71) (ball_nil) (by decide +kernel)
abbrev dt72 : SearchData := ⟨13847860,4409396,9438464,4294967295,0,0,4,[],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t72 : SubRefuteFrom 13847860 INP_ALL 4 := compactSub (d := dt72) (ball_nil) (by decide +kernel)
abbrev dt73 : SearchData := ⟨14380416,4409472,9970944,68719476735,0,0,6,[],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t73 : SubRefuteFrom 14380416 INP_ALL 6 := compactSub (d := dt73) (ball_nil) (by decide +kernel)
abbrev dt74 : SearchData := ⟨749914880,134367744,615547136,34359738367,0,0,6,[],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t74 : SubRefuteFrom 749914880 INP_ALL 6 := compactSub (d := dt74) (ball_nil) (by decide +kernel)
abbrev dt75 : SearchData := ⟨14176801600,4429206080,9747595520,68719476735,8521760,8788065,7,[(218157888,6),(13958697792,6),(14176748352,6),(14176800768,6)],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t75 : SubRefuteFrom 14176801600 INP_ALL 7 := compactSub (d := dt75) (bc t35 (bc t52 (bc t54 (bc t55 (ball_nil))))) (by decide +kernel)
abbrev dt76 : SearchData := ⟨14180156224,4429447744,9750708480,34359738367,0,0,6,[],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t76 : SubRefuteFrom 14180156224 INP_ALL 6 := compactSub (d := dt76) (ball_nil) (by decide +kernel)
abbrev dt77 : SearchData := ⟨30541874944,4433379840,26108495104,4294967295,0,0,5,[],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t77 : SubRefuteFrom 30541874944 INP_ALL 5 := compactSub (d := dt77) (ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t78 : SubRefuteFrom 6124992 INP_ALL 6 := transportA (M' := 5858710) (A' := INP_ALL) [(1,6),(2,18),(3,24),(4,12),(5,30),(8,19),(9,25),(10,13),(11,31),(14,22),(15,28),(17,34),(21,26),(23,32),(29,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t79 : SubRefuteFrom 7722816 INP_ALL 6 := transportA (M' := 5858710) (A' := INP_ALL) [(23,32),(17,34),(14,22),(11,33),(11,29),(11,31),(10,15),(10,28),(10,13),(8,21),(8,26),(8,19),(7,9),(7,27),(7,25),(5,30),(4,12),(2,18),(1,6),(1,3),(1,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t80 : SubRefuteFrom 13581504 INP_ALL 6 := transportA (M' := 13315250) (A' := INP_ALL) [(1,18),(2,24),(3,30),(4,6),(5,12),(7,22),(8,28),(9,34),(11,16),(13,23),(14,29),(15,35),(20,25),(21,31),(27,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t81 : SubRefuteFrom 218157901 INP_ALL 6 := transportA (M' := 13315250) (A' := INP_ALL) [(30,31),(30,32),(30,34),(30,33),(30,35),(19,26),(19,22),(19,27),(19,23),(19,24),(18,25),(18,20),(18,28),(18,21),(18,29),(7,14),(7,10),(7,15),(7,11),(7,12),(6,13),(6,8),(6,16),(6,9),(6,17),(0,1),(0,2),(0,4),(0,3),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t82 : SubRefuteFrom 221564941 INP_ALL 6 := transportA (M' := 5858710) (A' := INP_ALL) [(30,31),(30,33),(30,34),(18,19),(18,21),(18,22),(12,13),(12,15),(12,16),(11,29),(8,26),(7,27),(7,10),(7,24),(6,25),(6,9),(6,28),(0,1),(0,3),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t83 : SubRefuteFrom 221565760 INP_ALL 6 := transportA (M' := 14380416) (A' := INP_ALL) [(9,33),(9,35),(9,11),(8,21),(8,32),(8,23),(4,13),(4,24),(3,31),(3,29),(3,10),(3,15),(3,30),(3,5),(3,7),(3,27),(3,34),(3,17),(3,6),(2,19),(2,26),(2,22),(2,14),(2,18),(0,1),(0,25),(0,28),(0,16),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t84 : SubRefuteFrom 419534425 INP_ALL 6 := transportA (M' := 13315250) (A' := INP_ALL) [(30,31),(30,34),(30,33),(30,35),(20,26),(18,25),(18,22),(18,27),(18,23),(18,24),(18,19),(18,28),(18,21),(18,29),(8,14),(6,13),(6,10),(6,15),(6,11),(6,12),(6,7),(6,16),(6,9),(6,17),(0,1),(0,4),(0,3),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t85 : SubRefuteFrom 425985625 INP_ALL 6 := transportA (M' := 13315250) (A' := INP_ALL) [(30,31),(30,34),(30,33),(30,35),(8,20),(8,26),(8,14),(6,19),(6,28),(6,15),(6,11),(6,18),(6,25),(6,16),(6,9),(6,23),(6,24),(6,13),(6,10),(6,21),(6,29),(6,12),(6,7),(6,22),(6,27),(6,17),(0,1),(0,4),(0,3),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t86 : SubRefuteFrom 436315802 INP_ALL 6 := transportA (M' := 5858710) (A' := INP_ALL) [(31,34),(31,33),(31,32),(23,29),(20,25),(20,22),(20,27),(19,28),(19,21),(19,26),(18,24),(11,17),(8,13),(8,10),(8,15),(7,16),(7,9),(7,14),(6,12),(1,4),(1,3),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t87 : SubRefuteFrom 443025050 INP_ALL 6 := transportA (M' := 5858710) (A' := INP_ALL) [(31,34),(31,33),(31,32),(11,23),(11,29),(11,17),(10,21),(10,26),(10,13),(9,20),(9,25),(9,16),(8,19),(8,28),(8,15),(7,22),(7,27),(7,14),(6,18),(6,24),(6,12),(1,4),(1,3),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t88 : SubRefuteFrom 477216796 INP_ALL 6 := transportA (M' := 5858710) (A' := INP_ALL) [(1,3),(6,24),(7,27),(8,26),(9,25),(10,28),(11,29),(13,15),(19,21),(31,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t89 : SubRefuteFrom 477218560 INP_ALL 6 := transportA (M' := 7989120) (A' := INP_ALL) [(23,32),(17,34),(14,22),(11,33),(11,29),(11,31),(10,15),(10,28),(10,13),(8,21),(8,26),(8,19),(7,9),(7,27),(7,25),(5,30),(4,12),(2,18),(1,6),(1,3),(1,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t90 : SubRefuteFrom 494143296 INP_ALL 6 := transportA (M' := 749914880) (A' := INP_ALL) [(3,19),(3,14),(3,27),(3,22),(3,32),(3,29),(3,10),(3,30),(3,5),(3,7),(3,12),(2,25),(2,16),(2,33),(2,23),(2,8),(2,24),(2,4),(2,31),(2,17),(2,9),(2,18),(0,1),(0,13),(0,15),(0,21),(0,20),(0,26),(0,28),(0,34),(0,35),(0,11),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t91 : SubRefuteFrom 698781737 INP_ALL 6 := transportA (M' := 5858710) (A' := INP_ALL) [(30,31),(30,33),(30,32),(30,35),(30,34),(18,19),(18,21),(18,20),(18,23),(18,22),(12,13),(12,15),(12,14),(12,17),(12,16),(7,27),(7,8),(7,29),(7,10),(7,24),(6,25),(6,9),(6,26),(6,11),(6,28),(0,1),(0,3),(0,2),(0,5),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t92 : SubRefuteFrom 704817834 INP_ALL 4 := transportA (M' := 13847860) (A' := INP_ALL) [(1,2),(3,4),(6,12),(7,14),(8,13),(9,16),(10,15),(11,17),(18,24),(19,26),(20,25),(21,28),(22,27),(23,29),(31,32),(33,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t93 : SubRefuteFrom 954207800 INP_ALL 6 := transportA (M' := 5858710) (A' := INP_ALL) [(32,35),(31,34),(31,33),(11,20),(11,29),(11,14),(8,23),(8,26),(8,17),(7,22),(7,27),(7,13),(7,10),(7,21),(7,25),(7,16),(7,9),(7,19),(7,28),(7,15),(6,18),(6,24),(6,12),(2,5),(1,4),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t94 : SubRefuteFrom 954433592 INP_ALL 6 := transportA (M' := 5858710) (A' := INP_ALL) [(1,3),(2,5),(6,24),(7,27),(8,29),(9,25),(10,28),(11,26),(13,15),(14,17),(19,21),(20,23),(31,33),(32,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t95 : SubRefuteFrom 954437120 INP_ALL 7 := transportA (M' := 14176801600) (A' := INP_ALL) [(22,31),(22,24),(22,23),(22,32),(22,27),(19,30),(19,29),(19,20),(19,33),(19,28),(18,35),(18,26),(18,21),(18,34),(18,25),(7,12),(7,11),(7,14),(7,9),(7,16),(6,17),(6,8),(6,15),(6,10),(6,13),(0,5),(0,2),(0,3),(0,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t96 : SubRefuteFrom 7516221895 INP_ALL 6 := transportA (M' := 13315250) (A' := INP_ALL) [(23,30),(23,27),(21,35),(21,24),(20,34),(20,26),(20,22),(20,32),(20,28),(19,31),(19,25),(18,33),(18,29),(14,16),(12,15),(12,17),(8,10),(6,9),(6,11),(2,4),(0,3),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t97 : SubRefuteFrom 7518028231 INP_ALL 6 := transportA (M' := 5858710) (A' := INP_ALL) [(19,20),(18,21),(18,22),(11,35),(11,29),(11,17),(8,31),(8,26),(8,13),(7,32),(7,25),(7,14),(6,33),(6,28),(6,12),(6,9),(6,34),(6,24),(6,15),(6,10),(6,30),(6,27),(6,16),(1,2),(0,3),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t98 : SubRefuteFrom 13958697805 INP_ALL 6 := transportA (M' := 13315250) (A' := INP_ALL) [(20,34),(20,26),(20,22),(20,32),(20,28),(18,31),(18,27),(18,23),(18,30),(18,25),(18,21),(18,35),(18,24),(18,19),(18,33),(18,29),(14,16),(12,13),(12,15),(12,17),(8,10),(6,7),(6,9),(6,11),(2,4),(0,1),(0,3),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t99 : SubRefuteFrom 13962052429 INP_ALL 6 := transportA (M' := 5858710) (A' := INP_ALL) [(18,19),(18,20),(18,21),(18,22),(11,35),(11,29),(11,17),(6,31),(6,26),(6,15),(6,10),(6,30),(6,25),(6,14),(6,9),(6,34),(6,24),(6,13),(6,8),(6,33),(6,28),(6,12),(6,7),(6,32),(6,27),(6,16),(0,1),(0,2),(0,3),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t100 : SubRefuteFrom 13962105664 INP_ALL 6 := transportA (M' := 14380416) (A' := INP_ALL) [(9,26),(9,22),(8,20),(8,21),(8,27),(8,28),(8,10),(5,13),(5,30),(4,7),(4,32),(4,23),(4,15),(4,24),(3,25),(3,34),(3,11),(3,14),(3,18),(2,19),(2,33),(2,29),(2,16),(2,6),(0,1),(0,31),(0,35),(0,17),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t101 : SubRefuteFrom 14176748365 INP_ALL 6 := transportA (M' := 5858710) (A' := INP_ALL) [(11,35),(11,23),(11,29),(11,17),(9,34),(9,21),(9,28),(9,15),(9,10),(9,33),(9,22),(9,27),(9,16),(6,31),(6,20),(6,24),(6,13),(6,8),(6,30),(6,19),(6,26),(6,12),(6,7),(6,32),(6,18),(6,25),(6,14),(3,4),(0,1),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t102 : SubRefuteFrom 14176800781 INP_ALL 6 := transportA (M' := 5858710) (A' := INP_ALL) [(23,35),(18,31),(18,21),(18,34),(18,20),(18,30),(18,19),(18,33),(18,22),(18,32),(12,13),(12,15),(12,16),(12,14),(11,29),(6,25),(6,9),(6,28),(6,8),(6,24),(6,7),(6,27),(6,10),(6,26),(0,1),(0,3),(0,4),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t103 : SubRefuteFrom 14180208640 INP_ALL 6 := transportA (M' := 14180156224) (A' := INP_ALL) [(2,3),(6,12),(7,13),(8,15),(9,14),(10,16),(11,17),(20,21),(24,30),(25,31),(26,33),(27,32),(28,34),(29,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t104 : SubRefuteFrom 15267267470 INP_ALL 6 := transportA (M' := 5858710) (A' := INP_ALL) [(11,35),(11,23),(11,29),(11,17),(9,34),(9,21),(9,28),(9,15),(9,10),(9,33),(9,22),(9,27),(9,16),(7,32),(7,19),(7,26),(7,13),(7,8),(7,31),(7,20),(7,25),(7,14),(6,30),(6,18),(6,24),(6,12),(3,4),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t105 : SubRefuteFrom 22554084693 INP_ALL 6 := transportA (M' := 5858710) (A' := INP_ALL) [(11,35),(11,29),(11,17),(11,23),(9,33),(9,27),(9,15),(9,21),(6,31),(6,26),(6,16),(6,18),(6,7),(6,32),(6,28),(6,12),(6,19),(6,8),(6,34),(6,24),(6,13),(6,20),(6,10),(6,30),(6,25),(6,14),(6,22),(0,1),(0,2),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t106 : SubRefuteFrom 22554170688 INP_ALL 6 := transportA (M' := 5858710) (A' := INP_ALL) [(5,17),(5,23),(5,11),(5,35),(5,29),(3,15),(3,21),(3,9),(3,33),(3,27),(1,14),(1,22),(1,6),(1,31),(1,26),(1,4),(1,12),(1,19),(1,8),(1,34),(1,24),(0,13),(0,20),(0,10),(0,30),(0,25),(0,2),(0,16),(0,18),(0,7),(0,32),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t107 : SubRefuteFrom 30072225820 INP_ALL 5 := transportA (M' := 10385856) (A' := INP_ALL) [(14,32),(14,35),(14,17),(9,10),(9,28),(9,25),(9,19),(9,21),(8,34),(8,29),(8,13),(8,20),(8,33),(8,11),(8,16),(8,26),(8,31),(8,23),(8,15),(7,22),(7,27),(2,30),(2,5),(2,12),(1,18),(1,3),(1,6),(1,4),(1,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t108 : SubRefuteFrom 30072227584 INP_ALL 6 := transportA (M' := 14180156224) (A' := INP_ALL) [(20,21),(18,22),(18,19),(11,17),(11,29),(11,35),(9,14),(9,27),(9,32),(8,15),(8,26),(8,33),(6,16),(6,25),(6,30),(6,10),(6,13),(6,24),(6,34),(6,7),(6,12),(6,28),(6,31),(2,3),(0,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t109 : SubRefuteFrom 30534647836 INP_ALL 6 := transportA (M' := 5858710) (A' := INP_ALL) [(1,3),(2,4),(6,24),(7,27),(8,28),(9,25),(10,26),(11,29),(13,15),(14,16),(18,30),(19,33),(20,34),(21,31),(22,32),(23,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t110 : SubRefuteFrom 30534649600 INP_ALL 6 := transportA (M' := 7989120) (A' := INP_ALL) [(17,20),(17,34),(14,32),(14,35),(14,23),(14,22),(14,16),(8,33),(8,29),(8,19),(8,10),(8,15),(8,26),(8,31),(8,11),(8,21),(8,28),(8,13),(7,9),(7,27),(7,25),(2,30),(2,5),(2,18),(2,4),(2,12),(1,6),(1,3),(1,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t111 : SubRefuteFrom 31632654336 INP_ALL 5 := transportA (M' := 30541874944) (A' := INP_ALL) [(22,32),(22,27),(20,26),(20,28),(20,34),(20,33),(20,21),(14,29),(14,16),(14,35),(14,15),(14,23),(5,13),(5,11),(5,12),(2,25),(2,10),(2,30),(2,3),(2,19),(2,8),(2,24),(2,4),(2,31),(2,9),(2,18),(0,1),(0,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t112 : SubRefuteFrom 32220120960 INP_ALL 5 := transportA (M' := 30541874944) (A' := INP_ALL) [(22,32),(11,25),(11,15),(10,31),(10,16),(10,35),(10,28),(10,33),(8,19),(8,14),(8,23),(8,26),(8,21),(7,13),(7,17),(7,29),(7,27),(7,9),(4,30),(2,18),(1,12),(1,5),(1,24),(1,3),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t113 : SubRefuteFrom 40802347430 INP_ALL 6 := transportA (M' := 13315250) (A' := INP_ALL) [(23,35),(23,29),(22,32),(22,27),(21,34),(21,26),(20,33),(20,28),(19,31),(19,25),(18,30),(18,24),(14,15),(14,16),(8,9),(8,10),(2,3),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t114 : SubRefuteFrom 47982840620 INP_ALL 6 := transportA (M' := 5858710) (A' := INP_ALL) [(11,34),(11,21),(11,25),(11,14),(10,33),(10,19),(10,26),(10,17),(9,31),(9,20),(9,29),(9,16),(8,35),(8,22),(8,27),(8,13),(7,32),(7,23),(7,28),(7,15),(6,30),(6,18),(6,24),(6,12),(1,2),(1,5),(1,4),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t115 : SubRefuteFrom 47983018028 INP_ALL 6 := transportA (M' := 5858710) (A' := INP_ALL) [(21,31),(20,35),(20,22),(20,32),(20,23),(20,34),(19,33),(18,30),(14,17),(14,16),(13,15),(9,25),(8,29),(8,10),(8,26),(8,11),(8,28),(7,27),(6,24),(2,5),(2,4),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t116 : SubRefuteFrom 47983020800 INP_ALL 7 := transportA (M' := 14176801600) (A' := INP_ALL) [(30,35),(30,34),(30,31),(24,29),(24,28),(24,25),(18,23),(18,22),(18,19),(12,17),(12,16),(12,13),(6,11),(6,10),(6,7),(0,5),(0,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t117 : SubRefuteFrom 57996217728 INP_ALL 5 := transportA (M' := 30541874944) (A' := INP_ALL) [(28,35),(23,26),(22,32),(11,25),(11,17),(11,27),(10,31),(10,16),(10,33),(8,19),(8,14),(8,21),(7,13),(7,15),(7,9),(5,24),(4,30),(2,18),(1,12),(1,3),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t118 : SubRefuteFrom 64440241920 INP_ALL 5 := transportA (M' := 30541874944) (A' := INP_ALL) [(1,12),(2,18),(3,6),(4,30),(5,24),(7,15),(8,21),(10,33),(11,27),(14,19),(16,31),(17,25),(22,32),(23,26),(28,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t77
abbrev dt119 : SearchData := ⟨14176801613,4429206093,9747595520,18014398509481983,545392672,562436192,8,[(14176801600,8),(14176800781,7),(13958697805,7),(14176748365,7),(218157901,7)],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t119 : SubRefuteFrom 14176801613 INP_ALL 8 := compactSub (d := dt119) (bc t75 (bc t102 (bc t98 (bc t101 (bc t81 (ball_nil)))))) (by decide +kernel)
abbrev dt120 : SearchData := ⟨30541989632,4433461760,26108527872,18014398509481983,32,32,7,[(477218560,7)],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t120 : SubRefuteFrom 30541989632 INP_ALL 7 := compactSub (d := dt120) (bc t89 (ball_nil)) (by decide +kernel)
abbrev dt121 : SearchData := ⟨55848422708,4299376692,51549046016,18014398509481983,0,0,6,[],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t121 : SubRefuteFrom 55848422708 INP_ALL 6 := compactSub (d := dt121) (ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t122 : SubRefuteFrom 954437176 INP_ALL 8 := transportA (M' := 14176801613) (A' := INP_ALL) [(22,31),(22,24),(22,23),(22,32),(22,27),(19,30),(19,29),(19,20),(19,33),(19,28),(18,35),(18,26),(18,21),(18,34),(18,25),(7,12),(7,11),(7,14),(7,9),(7,16),(6,17),(6,8),(6,15),(6,10),(6,13),(0,5),(0,2),(0,3),(0,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t123 : SubRefuteFrom 47983020844 INP_ALL 8 := transportA (M' := 14176801613) (A' := INP_ALL) [(30,35),(30,34),(30,31),(24,29),(24,28),(24,25),(18,23),(18,22),(18,19),(12,17),(12,16),(12,13),(6,11),(6,10),(6,7),(0,5),(0,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t119
abbrev dt124 : SearchData := ⟨6125015,4542679,1582336,36028797018963967,2080,2080,7,[(5858710,7),(6124992,7)],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t124 : SubRefuteFrom 6125015 INP_ALL 7 := compactSub (d := dt124) (bc t68 (bc t78 (ball_nil))) (by decide +kernel)
abbrev dt125 : SearchData := ⟨13581555,4659443,8922112,281474976710655,0,0,6,[],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t125 : SubRefuteFrom 13581555 INP_ALL 6 := compactSub (d := dt125) (ball_nil) (by decide +kernel)
abbrev dt126 : SearchData := ⟨255591375,134480591,121110784,9223372036854775807,0,0,6,[],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t126 : SubRefuteFrom 255591375 INP_ALL 6 := compactSub (d := dt126) (ball_nil) (by decide +kernel)
abbrev dt127 : SearchData := ⟨494262080,138760768,355501312,(Nat.lor (Nat.shiftLeft 0xf 60) 0xfffffffffffffff),142971416741920,147508010035362,8,[(425985600,6),(477216768,6),(218157888,6),(7456512,6),(221564928,6),(494143296,7),(419534400,6),(7722816,7)],INP_ALL⟩
abbrev hW0 : W := ⟨1856,65535,0x303030303030303,64764,0x30303030303fcfc,16777280,0,16777280⟩
abbrev hW1 : W := ⟨118784,1099511562240,0x404040404040404,1082264322048,0x40404fbfbfb0404,1073741825,0,1073741825⟩
abbrev hW2 : W := ⟨7602176,0xffff0000000000,0x1818181818181818,0xe7e70000000000,0x18e7e71818181818,68719480832,0,68719480832⟩
abbrev hW3 : W := ⟨17043520,280375481794815,0x2020202020202020,245191107608799,0x2020df2020df20df,262208,0,262208⟩
abbrev hW4 : W := ⟨68174080,4278190080,0x4949494949494949,3053453312,0x49494949b6494949,68719476737,0,68719476737⟩
abbrev hW5 : W := ⟨136348160,0xff0000000000ff00,0x1414141414141414,0xeb0000000000eb00,0xeb1414141414eb14,0,0,0⟩
abbrev hS0 : St := ⟨0,147369480296480,[hW0,hW1,hW2,hW3,hW4,hW5]⟩
abbrev hW6 : W := ⟨486539264,0xff00000000000000,0xe0e0e0e0e0e0e0e0,0x1f00000000000000,0x1fe0e0e0e0e0e0e0,4398046773248,0,4398046773248⟩
abbrev hS1 : St := ⟨0,143040153004064,[hW0,hW1,hW6,hW3,hW4,hW5]⟩
abbrev hS2 : St := ⟨0,142972507265057,[hW0,hW2,hW6,hW3,hW4,hW5]⟩
abbrev hS3 : St := ⟨0,142971450300512,[hW1,hW2,hW6,hW3,hW4,hW5]⟩
abbrev hS4 : St := ⟨0,142971433523232,[hW0,hW1,hW2,hW6,hW3,hW4,hW5]⟩
abbrev hW7 : W := ⟨272696320,0xff00ff00000000,0x8282828282828282,0x7d007d00000000,0x827d827d82828282,16781312,0,16781312⟩
abbrev hS5 : St := ⟨0,147369463515168,[hW0,hW1,hW2,hW3,hW4,hW7]⟩
abbrev hS6 : St := ⟨0,143040136222752,[hW0,hW1,hW6,hW3,hW4,hW7]⟩
abbrev hS7 : St := ⟨0,142972490483745,[hW0,hW2,hW6,hW3,hW4,hW7]⟩
abbrev hS8 : St := ⟨0,142971433519200,[hW1,hW2,hW6,hW3,hW4,hW7]⟩
abbrev hS9 : St := ⟨0,142971416741920,[hW0,hW1,hW2,hW6,hW3,hW4,hW7]⟩
abbrev hS10 : St := ⟨0,147438182991905,[hW0,hW1,hW2,hW3,hW5,hW7]⟩
abbrev hS11 : St := ⟨0,143108855699489,[hW0,hW1,hW6,hW3,hW5,hW7]⟩
abbrev hS12 : St := ⟨0,143041209960482,[hW0,hW2,hW6,hW3,hW5,hW7]⟩
abbrev hS13 : St := ⟨0,143040152995937,[hW1,hW2,hW6,hW3,hW5,hW7]⟩
abbrev hS14 : St := ⟨0,143040136218657,[hW0,hW1,hW2,hW6,hW3,hW5,hW7]⟩
abbrev hS15 : St := ⟨0,147369463777376,[hW0,hW1,hW2,hW4,hW5,hW7]⟩
abbrev hS16 : St := ⟨0,143040136484960,[hW0,hW1,hW6,hW4,hW5,hW7]⟩
abbrev hS17 : St := ⟨0,142972490745953,[hW0,hW2,hW6,hW4,hW5,hW7]⟩
abbrev hS18 : St := ⟨0,142971433781408,[hW1,hW2,hW6,hW4,hW5,hW7]⟩
abbrev hS19 : St := ⟨0,142971417004128,[hW0,hW1,hW2,hW6,hW4,hW5,hW7]⟩
abbrev hS20 : St := ⟨0,147369463515168,[hW0,hW1,hW2,hW3,hW4,hW5,hW7]⟩
abbrev hS21 : St := ⟨0,143040136222752,[hW0,hW1,hW6,hW3,hW4,hW5,hW7]⟩
abbrev hS22 : St := ⟨0,142972490483745,[hW0,hW2,hW6,hW3,hW4,hW5,hW7]⟩
abbrev hS23 : St := ⟨0,142971433519200,[hW1,hW2,hW6,hW3,hW4,hW5,hW7]⟩
abbrev hS24 : St := ⟨0,142971416741920,[hW0,hW1,hW2,hW6,hW3,hW4,hW5,hW7]⟩
abbrev hR26 : List St := [hS0,hS1,hS2,hS3,hS4,hS5,hS6,hS7,hS8,hS9,hS10,hS11,hS12,hS13,hS14,hS15,hS16,hS17,hS18,hS19,hS20,hS21,hS22,hS23,hS24]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC26 : (plainStarts dt127).all hR26.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL0 : (hR26.take 15).all (shardEval dt127 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL1 : (hR26.drop 15).all (shardEval dt127 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t127 : SubRefuteFrom 494262080 INP_ALL 8 := shardPlain (d := dt127) (R := hR26) (bc t40 (bc t43 (bc t35 (bc t32 (bc t36 (bc t90 (bc t38 (bc t79 (ball_nil))))))))) (by decide +kernel) hC26 (all_first hR26 (shardEval dt127 8) 15 hL0 hL1)
abbrev dt128 : SearchData := ⟨971480640,138877504,832603136,9223372036854775807,133152,141472,8,[(954437120,8),(425985600,6),(698781696,6)],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t128 : SubRefuteFrom 971480640 INP_ALL 8 := compactSub (d := dt128) (bc t95 (bc t40 (bc t44 (ball_nil)))) (by decide +kernel)
abbrev dt129 : SearchData := ⟨988524160,138611328,849912832,9223372036854775807,133152,141472,8,[(954437120,8),(436315776,6),(13315200,6)],INP_ALL⟩
abbrev hW8 : W := ⟨3712,134217727,0x40201008040201,133955070,0x4020100ffbfdfe,0,0,0⟩
abbrev hW9 : W := ⟨237568,35184237871104,0x180c06030180c06,34771115704320,0x180df9fc8180c06,0,0,0⟩
abbrev hW10 : W := ⟨15204352,0x3fe00000000000,0xe070381c0e07038,0x38e00000000000,0xe38e381c0e07038,64,0,64⟩
abbrev hW11 : W := ⟨136348160,0x7fc000000003fe00,0x5028140a0502814,0x7ac000000003d600,0x7ac28140a053d614,4096,0,4096⟩
abbrev hW12 : W := ⟨272696320,0x3fe00ff8000000,0x205028140a050281,0x2fc00bf0000000,0x206fc81bf2050281,0,0,0⟩
abbrev hW13 : W := ⟨545392640,35115786567680,0x4824120904824120,15324501770240,0x48240df9037e4120,64,0,64⟩
abbrev hS25 : St := ⟨0,137248,[hW8,hW9,hW10,hW11,hW12,hW13]⟩
abbrev hW14 : W := ⟨973078528,0x7fc0000000000000,0x70381c0e070381c0,0xfc0000000000000,0xff81c0e070381c0,4096,0,4096⟩
abbrev hS26 : St := ⟨0,133216,[hW8,hW9,hW14,hW11,hW12,hW13]⟩
abbrev hS27 : St := ⟨0,133152,[hW8,hW10,hW14,hW11,hW12,hW13]⟩
abbrev hS28 : St := ⟨0,133152,[hW9,hW10,hW14,hW11,hW12,hW13]⟩
abbrev hS29 : St := ⟨0,133152,[hW8,hW9,hW10,hW14,hW11,hW12,hW13]⟩
abbrev hR28 : List St := [hS25,hS26,hS27,hS28,hS29]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC28 : (plainStarts dt129).all hR28.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL2 : (hR28.take 4).all (shardEval dt129 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL3 : (hR28.drop 4).all (shardEval dt129 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t129 : SubRefuteFrom 988524160 INP_ALL 8 := shardPlain (d := dt129) (R := hR28) (bc t95 (bc t41 (bc t30 (ball_nil)))) (by decide +kernel) hC28 (all_first hR28 (shardEval dt129 8) 4 hL2 hL3)
abbrev dt130 : SearchData := ⟨16361718720,4429447872,11932270848,1152921504606846975,0,0,7,[],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t130 : SubRefuteFrom 16361718720 INP_ALL 7 := compactSub (d := dt130) (ball_nil) (by decide +kernel)
abbrev dt131 : SearchData := ⟨31632654365,4433641501,27199012864,(Nat.lor (Nat.shiftLeft 0xf 60) 0xfffffffffffffff),0,0,6,[],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t131 : SubRefuteFrom 31632654365 INP_ALL 6 := compactSub (d := dt131) (ball_nil) (by decide +kernel)
abbrev dt132 : SearchData := ⟨31632656192,4433642048,27199014144,1152921504606846975,142971416741920,160840662788258,8,[(425985600,6),(22554084672,6),(14176748352,6),(425984000,4),(30541874944,6),(13962052416,6),(22554083328,4),(408946176,4)],INP_ALL⟩
abbrev hW15 : W := ⟨1856,1048575,0xc0300c0300c03,1045500,0xc0300c03ff3fc,68719738880,0,68719738880⟩
abbrev hW16 : W := ⟨7602176,1099510579200,0x300c0300c0300c,1086613094400,0x300cfcff30300c,4096,0,4096⟩
abbrev hW17 : W := ⟨486539264,0x3ff0000000000,0x1c0701c0701c070,0x38f0000000000,0x1c38f1c0701c070,69793218624,0,69793218624⟩
abbrev hW18 : W := ⟨1090781248,1072694271,0x240902409024090,921699183,0x240902436f2436f,4398063288320,0,4398063288320⟩
abbrev hW19 : W := ⟨4363124992,0xffc000000000000,0x94250942509425,0xf68000000000000,0xf68250942509425,4398046773249,0,4398046773249⟩
abbrev hW20 : W := ⟨8726249984,0x3ff00000ffc00,0x421084210842108,834529326259200,0x422f742108bdd08,68719476800,0,68719476800⟩
abbrev hS30 : St := ⟨0,151837320288289,[hW15,hW16,hW17,hW18,hW19,hW20]⟩
abbrev hW21 : W := ⟨31138512896,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,4398046773249,0,4398046773249⟩
abbrev hS31 : St := ⟨0,147509066733664,[hW15,hW16,hW21,hW18,hW19,hW20]⟩
abbrev hS32 : St := ⟨0,147439273519136,[hW15,hW17,hW21,hW18,hW19,hW20]⟩
abbrev hS33 : St := ⟨0,147507993253920,[hW16,hW17,hW21,hW18,hW19,hW20]⟩
abbrev hS34 : St := ⟨0,147439273515040,[hW15,hW16,hW17,hW21,hW18,hW19,hW20]⟩
abbrev hW22 : W := ⟨17452499968,1098437885952,0x90a4290a4290a42,477815111680,0x90a426f64290a42,1073745920,0,1073745920⟩
abbrev hS35 : St := ⟨0,151904966019169,[hW15,hW16,hW17,hW18,hW19,hW22]⟩
abbrev hS36 : St := ⟨0,147576712464544,[hW15,hW16,hW21,hW18,hW19,hW22]⟩
abbrev hS37 : St := ⟨0,147506919250016,[hW15,hW17,hW21,hW18,hW19,hW22]⟩
abbrev hS38 : St := ⟨0,147575638984800,[hW16,hW17,hW21,hW18,hW19,hW22]⟩
abbrev hS39 : St := ⟨0,147506919245920,[hW15,hW16,hW17,hW21,hW18,hW19,hW22]⟩
abbrev hS40 : St := ⟨0,156234293315618,[hW15,hW16,hW17,hW18,hW20,hW22]⟩
abbrev hS41 : St := ⟨0,151906039760993,[hW15,hW16,hW21,hW18,hW20,hW22]⟩
abbrev hS42 : St := ⟨0,151836246546465,[hW15,hW17,hW21,hW18,hW20,hW22]⟩
abbrev hS43 : St := ⟨0,151904966281249,[hW16,hW17,hW21,hW18,hW20,hW22]⟩
abbrev hS44 : St := ⟨0,151836246542369,[hW15,hW16,hW17,hW21,hW18,hW20,hW22]⟩
abbrev hS45 : St := ⟨0,156234309830689,[hW15,hW16,hW17,hW19,hW20,hW22]⟩
abbrev hS46 : St := ⟨0,151906056276064,[hW15,hW16,hW21,hW19,hW20,hW22]⟩
abbrev hS47 : St := ⟨0,151836263061536,[hW15,hW17,hW21,hW19,hW20,hW22]⟩
abbrev hS48 : St := ⟨0,151904982796320,[hW16,hW17,hW21,hW19,hW20,hW22]⟩
abbrev hS49 : St := ⟨0,151836263057440,[hW15,hW16,hW17,hW21,hW19,hW20,hW22]⟩
abbrev hS50 : St := ⟨0,151836246542369,[hW15,hW16,hW17,hW18,hW19,hW20,hW22]⟩
abbrev hS51 : St := ⟨0,147507992987744,[hW15,hW16,hW21,hW18,hW19,hW20,hW22]⟩
abbrev hS52 : St := ⟨0,147438199773216,[hW15,hW17,hW21,hW18,hW19,hW20,hW22]⟩
abbrev hS53 : St := ⟨0,147506919508000,[hW16,hW17,hW21,hW18,hW19,hW20,hW22]⟩
abbrev hS54 : St := ⟨0,147438199769120,[hW15,hW16,hW17,hW21,hW18,hW19,hW20,hW22]⟩
abbrev hR31 : List St := [hS30,hS31,hS32,hS33,hS34,hS35,hS36,hS37,hS38,hS39,hS40,hS41,hS42,hS43,hS44,hS45,hS46,hS47,hS48,hS49,hS50,hS51,hS52,hS53,hS54]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC31 : (plainStarts dt132).all hR31.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL4 : (hR31.take 6).all (shardEval dt132 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL5 : ((hR31.drop 6).take 10).all (shardEval dt132 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL6 : ((hR31.drop 16).take 8).all (shardEval dt132 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL7 : (hR31.drop 24).all (shardEval dt132 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t132 : SubRefuteFrom 31632656192 INP_ALL 8 := shardPlain (d := dt132) (R := hR31) (bc t40 (bc t57 (bc t54 (bc t11 (bc t77 (bc t53 (bc t17 (bc t9 (ball_nil))))))))) (by decide +kernel) hC31 (all_first hR31 (shardEval dt132 8) 6 hL4 (all_next hR31 (shardEval dt132 8) 6 10 hL5 (all_next hR31 (shardEval dt132 8) 16 8 hL6 hL7)))
abbrev dt133 : SearchData := ⟨57996438912,4299376768,53697062144,9223372036854775807,133152,141474,8,[(5858688,6),(40802347392,6),(13315200,6)],INP_ALL⟩
abbrev hW23 : W := ⟨3456,262143,0xc06030180c0603,260604,0xc06030180ff9fc,0,0,0⟩
abbrev hW24 : W := ⟨221184,35184371826688,0x100804020100804,34908956000256,0x1009fbfdfec0804,0,0,0⟩
abbrev hW25 : W := ⟨14155776,0x3fe00000000000,0xe070381c0e07038,0x38e00000000000,0xe38e381c0e07038,64,0,64⟩
abbrev hW26 : W := ⟨2148016256,511,0x130984c26130984c,435,0x130984c2613099b3,0,0,0⟩
abbrev hW27 : W := ⟨4296032512,0x7fc0000007fc0000,0x442211088442211,0x7b80000007b80000,0x7b8221108fb82211,4096,0,4096⟩
abbrev hW28 : W := ⟨17184130048,0x3fe00ff8000000,0x2090482412090482,0x2fa00be8000000,0x20afa82bea090482,64,0,64⟩
abbrev hS55 : St := ⟨0,137250,[hW23,hW24,hW25,hW26,hW27,hW28]⟩
abbrev hW29 : W := ⟨57982058496,0x7fc0000000000000,0x70381c0e070381c0,0xfc0000000000000,0xff81c0e070381c0,4097,0,4097⟩
abbrev hS56 : St := ⟨0,133217,[hW23,hW24,hW29,hW26,hW27,hW28]⟩
abbrev hS57 : St := ⟨0,133153,[hW23,hW25,hW29,hW26,hW27,hW28]⟩
abbrev hS58 : St := ⟨0,133153,[hW24,hW25,hW29,hW26,hW27,hW28]⟩
abbrev hS59 : St := ⟨0,133153,[hW23,hW24,hW25,hW29,hW26,hW27,hW28]⟩
abbrev hW30 : W := ⟨34368260096,35115652873728,0x4824120904824120,15324443426304,0x48240df90481bf20,1,0,1⟩
abbrev hS60 : St := ⟨0,137313,[hW23,hW24,hW25,hW26,hW27,hW30]⟩
abbrev hS61 : St := ⟨0,133280,[hW23,hW24,hW29,hW26,hW27,hW30]⟩
abbrev hS62 : St := ⟨0,133216,[hW23,hW25,hW29,hW26,hW27,hW30]⟩
abbrev hS63 : St := ⟨0,133216,[hW24,hW25,hW29,hW26,hW27,hW30]⟩
abbrev hS64 : St := ⟨0,133216,[hW23,hW24,hW25,hW29,hW26,hW27,hW30]⟩
abbrev hS65 : St := ⟨0,141345,[hW23,hW24,hW25,hW26,hW28,hW30]⟩
abbrev hS66 : St := ⟨0,137312,[hW23,hW24,hW29,hW26,hW28,hW30]⟩
abbrev hS67 : St := ⟨0,137248,[hW23,hW25,hW29,hW26,hW28,hW30]⟩
abbrev hS68 : St := ⟨0,137248,[hW24,hW25,hW29,hW26,hW28,hW30]⟩
abbrev hS69 : St := ⟨0,137248,[hW23,hW24,hW25,hW29,hW26,hW28,hW30]⟩
abbrev hS70 : St := ⟨0,137249,[hW23,hW24,hW25,hW27,hW28,hW30]⟩
abbrev hS71 : St := ⟨0,133216,[hW23,hW24,hW29,hW27,hW28,hW30]⟩
abbrev hS72 : St := ⟨0,133152,[hW23,hW25,hW29,hW27,hW28,hW30]⟩
abbrev hS73 : St := ⟨0,133152,[hW24,hW25,hW29,hW27,hW28,hW30]⟩
abbrev hS74 : St := ⟨0,133152,[hW23,hW24,hW25,hW29,hW27,hW28,hW30]⟩
abbrev hS75 : St := ⟨0,137249,[hW23,hW24,hW25,hW26,hW27,hW28,hW30]⟩
abbrev hS76 : St := ⟨0,133216,[hW23,hW24,hW29,hW26,hW27,hW28,hW30]⟩
abbrev hS77 : St := ⟨0,133152,[hW23,hW25,hW29,hW26,hW27,hW28,hW30]⟩
abbrev hS78 : St := ⟨0,133152,[hW24,hW25,hW29,hW26,hW27,hW28,hW30]⟩
abbrev hS79 : St := ⟨0,133152,[hW23,hW24,hW25,hW29,hW26,hW27,hW28,hW30]⟩
abbrev hR32 : List St := [hS55,hS56,hS57,hS58,hS59,hS60,hS61,hS62,hS63,hS64,hS65,hS66,hS67,hS68,hS69,hS70,hS71,hS72,hS73,hS74,hS75,hS76,hS77,hS78,hS79]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC32 : (plainStarts dt133).all hR32.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL8 : (hR32.take 5).all (shardEval dt133 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL9 : ((hR32.drop 5).take 5).all (shardEval dt133 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL10 : ((hR32.drop 10).take 8).all (shardEval dt133 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL11 : (hR32.drop 18).all (shardEval dt133 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t133 : SubRefuteFrom 57996438912 INP_ALL 8 := shardPlain (d := dt133) (R := hR32) (bc t28 (bc t64 (bc t30 (ball_nil)))) (by decide +kernel) hC32 (all_first hR32 (shardEval dt133 8) 5 hL8 (all_next hR32 (shardEval dt133 8) 5 5 hL9 (all_next hR32 (shardEval dt133 8) 10 8 hL10 hL11)))
abbrev dt134 : SearchData := ⟨65446874880,4433381888,61013492992,36028797018963967,8521760,8788065,7,[(954207744,6),(47982840576,6),(30541874944,6),(64440241920,6)],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t134 : SubRefuteFrom 65446874880 INP_ALL 7 := compactSub (d := dt134) (bc t47 (bc t66 (bc t77 (bc t118 (ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t135 : SubRefuteFrom 15179385 INP_ALL 6 := transportA (M' := 13581555) (A' := INP_ALL) [(31,33),(31,32),(25,27),(25,26),(19,21),(19,20),(13,15),(13,14),(7,9),(7,8),(1,3),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t136 : SubRefuteFrom 1022611200 INP_ALL 8 := transportA (M' := 988524160) (A' := INP_ALL) [(1,2),(3,4),(6,12),(7,14),(8,13),(9,16),(10,15),(11,17),(18,24),(19,26),(20,25),(21,28),(22,27),(23,29),(31,32),(33,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t137 : SubRefuteFrom 31625172800 INP_ALL 8 := transportA (M' := 988524160) (A' := INP_ALL) [(22,27),(22,32),(22,23),(22,24),(22,31),(19,28),(19,33),(19,20),(19,29),(19,30),(18,25),(18,34),(18,21),(18,26),(18,35),(7,16),(7,9),(7,14),(7,11),(7,12),(6,13),(6,10),(6,15),(6,8),(6,17),(0,1),(0,4),(0,3),(0,2),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t138 : SubRefuteFrom 32723437440 INP_ALL 7 := transportA (M' := 65446874880) (A' := INP_ALL) [(1,5),(7,11),(13,17),(19,23),(25,29),(31,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t139 : SubRefuteFrom 41886314535 INP_ALL 6 := transportA (M' := 255591375) (A' := INP_ALL) [(25,35),(25,28),(25,33),(25,26),(25,31),(25,29),(25,34),(25,27),(25,32),(24,30),(19,23),(19,22),(19,21),(19,20),(7,17),(7,10),(7,15),(7,8),(7,13),(7,11),(7,16),(7,9),(7,14),(6,12),(1,5),(1,4),(1,3),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t140 : SubRefuteFrom 50164067200 INP_ALL 8 := transportA (M' := 988524160) (A' := INP_ALL) [(2,4),(8,10),(14,16),(18,30),(19,31),(20,34),(21,33),(22,32),(23,35),(26,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t141 : SubRefuteFrom 64440241980 INP_ALL 6 := transportA (M' := 31632654365) (A' := INP_ALL) [(30,33),(30,34),(30,35),(30,31),(8,14),(8,26),(8,20),(6,15),(6,28),(6,23),(6,7),(6,12),(6,27),(6,22),(6,11),(6,13),(6,24),(6,21),(6,10),(6,17),(6,25),(6,18),(6,9),(6,16),(6,29),(6,19),(0,3),(0,4),(0,5),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t142 : SubRefuteFrom 64440487680 INP_ALL 8 := transportA (M' := 57996438912) (A' := INP_ALL) [(1,3),(7,9),(13,15),(19,21),(25,27),(31,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t143 : SubRefuteFrom 65431392000 INP_ALL 8 := transportA (M' := 988524160) (A' := INP_ALL) [(23,29),(23,35),(19,28),(19,33),(19,20),(19,25),(19,34),(19,21),(19,26),(19,31),(19,22),(19,27),(19,32),(18,24),(18,30),(11,17),(8,13),(8,10),(8,15),(7,16),(7,9),(7,14),(6,12),(1,4),(1,3),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t144 : SubRefuteFrom 65447116800 INP_ALL 7 := transportA (M' := 16361718720) (A' := INP_ALL) [(0,4),(1,5),(2,3),(6,16),(7,17),(8,15),(9,14),(10,12),(11,13),(18,22),(19,23),(20,21),(24,34),(25,35),(26,33),(27,32),(28,30),(29,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t130
abbrev dt145 : SearchData := ⟨971480697,138877561,832603136,(Nat.lor (Nat.shiftLeft 0x7fffffff 60) 0xfffffffffffffff),34905131040,37086701600,9,[(971480640,9),(954437176,9),(425985625,7),(698781737,7),(419534425,7),(15179385,7)],INP_ALL⟩
abbrev hW31 : W := ⟨3648,562949684985856,0x1020408102040810204081,558517010300928,0x1020408103fbf7e0204081,262144,0,262144⟩
abbrev hW32 : W := ⟨233472,0x3ffffe000000000000,0x2040810204081020408102,0x3efdfa000000000000,0x2040befdfa081020408102,4096,0,4096⟩
abbrev hW33 : W := ⟨14942208,0xfffc00000000000000000,0xc183060c183060c183060c,0xe7cc00000000000000000,0xce7cc60c183060c183060c,16777216,0,16777216⟩
abbrev hW34 : W := ⟨956301312,0x7f000000000000000000000,0x70e1c3870e1c3870e1c3870,0xf000000000000000000000,0xfe1c3870e1c3870e1c3870,1073741824,0,1073741824⟩
abbrev hW35 : W := ⟨136348168,0x7f00000000003f800003f80,0x60c183060c183060c18306,0x7900000000003c800003c80,0x790c183060c1bc860c1bc86,0,0,0⟩
abbrev hW36 : W := ⟨272696336,0xfe0007f000000001fc000,0x2142850a142850a142850a1,0xbc0005e00000000178000,0x21bc850de42850a143790a1,262144,0,262144⟩
abbrev hW37 : W := ⟨545392672,0x3f8001fc000fe00000,0x48912244891224489122448,0x1b8000dc0006e00000,0x489121bc890de4486f22448,16781312,0,16781312⟩
abbrev hS80 : St := ⟨0,35978872864,[hW31,hW32,hW33,hW34,hW35,hW36,hW37]⟩
abbrev hR34 : List St := [hS80]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC34 : (plainStarts dt145).all hR34.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE13 : hR34 = [hS80] := by decide +kernel
abbrev hK14 := shardKids dt145 8 hS80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL15 : (hK14.take 3).all (shardEval dt145 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL16 : ((hK14.drop 3).take 6).all (shardEval dt145 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL17 : (hK14.drop 9).all (shardEval dt145 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN18 : shardGoal dt145 hS80 = true := by decide +kernel
lemma hL12 : hR34.all (shardEval dt145 9) = true := by rw [hE13]; exact shardStep dt145 6 hS80 hN18 (all_first hK14 (shardEval dt145 8) 3 hL15 (all_next hK14 (shardEval dt145 8) 3 6 hL16 hL17))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t145 : SubRefuteFrom 971480697 INP_ALL 9 := shardPlain (d := dt145) (R := hR34) (bc t128 (bc t122 (bc t85 (bc t91 (bc t84 (bc t135 (ball_nil))))))) (by decide +kernel) hC34 hL12
abbrev dt146 : SearchData := ⟨988524218,138611386,849912832,(Nat.lor (Nat.shiftLeft 0x7fffffffff 60) 0xfffffffffffffff),34905131040,37120256032,9,[(988524160,9),(954437176,9),(436315802,7),(13315250,7),(704817834,5),(443025050,7)],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t146 : SubRefuteFrom 988524218 INP_ALL 9 := compactSub (d := dt146) (bc t129 (bc t122 (bc t86 (bc t71 (bc t92 (bc t87 (ball_nil))))))) (by decide +kernel)
abbrev dt147 : SearchData := ⟨31632656221,4433642077,27199014144,(Nat.lor (Nat.shiftLeft 0xffffffffff 60) 0xfffffffffffffff),34905131040,37120256160,9,[(31632656192,9),(22554084693,7),(425985625,7),(14176748365,7),(425984025,5),(13962052429,7)],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t147 : SubRefuteFrom 31632656221 INP_ALL 9 := compactSub (d := dt147) (bc t132 (bc t105 (bc t85 (bc t101 (bc t39 (bc t99 (ball_nil))))))) (by decide +kernel)
abbrev dt148 : SearchData := ⟨51266908160,4429598720,46837309440,(Nat.lor (Nat.shiftLeft 0xffffff 60) 0xfffffffffffffff),8521760,9058465,8,[(14180208640,7),(47983017984,6),(7518056448,5),(698781696,6)],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t148 : SubRefuteFrom 51266908160 INP_ALL 8 := compactSub (d := dt148) (bc t103 (bc t67 (bc t51 (bc t44 (ball_nil))))) (by decide +kernel)
abbrev dt149 : SearchData := ⟨57996438966,4299376822,53697062144,(Nat.lor (Nat.shiftLeft 0x7fffffffff 60) 0xfffffffffffffff),34905131040,39234185376,9,[(57996438912,9),(40802347430,7),(13315250,7),(55848422708,7),(5858710,7),(13110450,5)],INP_ALL⟩
abbrev hW38 : W := ⟨3456,0x3ffff000000000,0xc06030180c06030180c0603,0x3f9fc000000000,0xc06030180ff9fc0180c0603,0,0,0⟩
abbrev hW39 : W := ⟨221184,0x1ffffffc0000000000000,0x100804020100804020100804,0x1fbfdfec0000000000000,0x1009fbfdfec0804020100804,1073741824,0,1073741824⟩
abbrev hW40 : W := ⟨14155776,0x3fe00000000000000000000,0xe070381c0e070381c0e07038,0x38e00000000000000000000,0xe38e381c0e070381c0e07038,64,0,64⟩
abbrev hW41 : W := ⟨57982058496,0x7fc0000000000000000000000,0x70381c0e070381c0e070381c0,0xfc0000000000000000000000,0xff81c0e070381c0e070381c0,1090523136,0,1090523136⟩
abbrev hW42 : W := ⟨2148016258,35115652612607,0x130984c26130984c26130984c,29892972380595,0x130984c2613099b32613099b3,262144,0,262144⟩
abbrev hW43 : W := ⟨4296032516,0x7fc0000007fc000000003fe00,0x442211088442211088442211,0x7b80000007b8000000003dc00,0x7b8221108fb8221108847dc11,1073745920,0,1073745920⟩
abbrev hW44 : W := ⟨17184130064,0x3fe00ff8000000007fc0000,0x2090482412090482412090482,0x2fa00be8000000005f40000,0x20afa82bea090482415f50482,64,0,64⟩
abbrev hS81 : St := ⟨0,35995912224,[hW38,hW39,hW40,hW41,hW42,hW43,hW44]⟩
abbrev hW45 : W := ⟨34368260128,0x1ff00003fe00ff8000000,0x4824120904824120904824120,0xdf00001be006f8000000,0x48240df90481bf206fc824120,16777216,0,16777216⟩
abbrev hS82 : St := ⟨0,35979135072,[hW38,hW39,hW40,hW41,hW42,hW43,hW45]⟩
abbrev hS83 : St := ⟨0,37052880928,[hW38,hW39,hW40,hW41,hW42,hW44,hW45]⟩
abbrev hS84 : St := ⟨0,35979397152,[hW38,hW39,hW40,hW41,hW43,hW44,hW45]⟩
abbrev hS85 : St := ⟨0,35979135008,[hW38,hW39,hW40,hW41,hW42,hW43,hW44,hW45]⟩
abbrev hR38 : List St := [hS81,hS82,hS83,hS84,hS85]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC38 : (plainStarts dt149).all hR38.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL19 : (hR38.take 4).all (shardEval dt149 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL20 : (hR38.drop 4).all (shardEval dt149 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t149 : SubRefuteFrom 57996438966 INP_ALL 9 := shardPlain (d := dt149) (R := hR38) (bc t133 (bc t113 (bc t71 (bc t121 (bc t68 (bc t33 (ball_nil))))))) (by decide +kernel) hC38 (all_first hR38 (shardEval dt149 9) 4 hL19 hL20)
abbrev dt150 : SearchData := ⟨59070447040,4299643072,54770803968,(Nat.lor (Nat.shiftLeft 0xffffffffff 60) 0xfffffffffffffff),34905131040,40324704480,9,[(57996438912,9),(7518028224,6),(13581504,7),(22554170688,7),(7516221888,6),(22554083328,4)],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t150 : SubRefuteFrom 59070447040 INP_ALL 9 := compactSub (d := dt150) (bc t133 (bc t50 (bc t80 (bc t106 (bc t49 (bc t17 (ball_nil))))))) (by decide +kernel)
abbrev dt151 : SearchData := ⟨65447120640,4433594880,61013525760,(Nat.lor (Nat.shiftLeft 0xfffffffff 60) 0xfffffffffffffff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820820820820 60) 0x820820820820820) 60) 0x820820820820820),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9249658e3924 60) 0x8e4924925924924) 60) 0x9248a28a28a1861),10,[(1022611200,9),(64440487680,9),(65431392000,9),(954437120,8),(47983020800,8),(30541989632,8),(65446874880,8),(65447116800,8),(477216768,6),(30534647808,6),(954207744,6),(47982840576,6),(954433536,6),(738380544,6),(30072225792,5),(47983017984,6),(939757056,6),(47244823296,6),(64440241920,6),(30072227584,7),(14913024,6),(30541874944,6),(477218560,7),(30534649600,7),(13086278400,5),(409044480,5),(7456512,6),(30064887552,6)],INP_ALL⟩
abbrev st151x0 : List Nat := [3840,245760,15728640,1006632960,4363141376,8726282752,17452565504]
abbrev drt151x0 : SearchData := ⟨55848209664,4299163648,51549046016,262143,0,0,7,[],st151x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yrt151x0 : SubRefuteFrom 55848209664 st151x0 7 := compactSub (d := drt151x0) (ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x0 : RootFree 65447120640 st151x0 10 st151x0 := restrictRoot (D := 55848209664) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) yrt151x0
abbrev st151x1 : List Nat := [3840,245760,15728640,64424509440,4363141376,8726282752,17452565504]
abbrev drt151x1 : SearchData := ⟨954437120,138611200,815825920,68719476735,8521760,9578658,8,[(939757056,6),(954207744,6),(954433536,6),(671255040,4)],st151x1⟩
abbrev hW46 : W := ⟨3584,4095,1090785345,4030,1090789310,4096,0,4096⟩
abbrev hW47 : W := ⟨229376,16773120,2181570690,16240640,2197278850,64,0,64⟩
abbrev hW48 : W := ⟨14680064,1056964608,13089424140,855638016,13743735564,262145,0,262145⟩
abbrev hW49 : W := ⟨136348160,67645734975,6544712070,61203284025,61305545145,0,0,0⟩
abbrev hW50 : W := ⟨272696320,1057222656,18543350865,771940352,19030008913,262144,0,262144⟩
abbrev hS86 : St := ⟨0,9050209,[hW46,hW47,hW48,hW49,hW50]⟩
abbrev hR41 : List St := [hS86]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC41 : (plainStarts drt151x1).all hR41.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE22 : hR41 = [hS86] := by decide +kernel
abbrev hK23 := shardKids drt151x1 7 hS86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL24 : (hK23.take 13).all (shardEval drt151x1 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL25 : (hK23.drop 13).all (shardEval drt151x1 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN26 : shardGoal drt151x1 hS86 = true := by decide +kernel
lemma hL21 : hR41.all (shardEval drt151x1 8) = true := by rw [hE22]; exact shardStep drt151x1 5 hS86 hN26 (all_first hK23 (shardEval drt151x1 7) 13 hL24 hL25)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yrt151x1 : SubRefuteFrom 954437120 st151x1 8 := shardPlain (d := drt151x1) (R := hR41) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t46) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t47) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t48) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t12) (ball_nil))))) (by decide +kernel) hC41 hL21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x1 : RootFree 65447120640 st151x1 10 st151x1 := restrictRoot (D := 954437120) (q := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) yrt151x1
abbrev st151x2 : List Nat := [3840,245760,1006632960,64424509440,4363141376,8726282752,17452565504]
abbrev drt151x2 : SearchData := ⟨55848209664,4299163648,51549046016,262143,0,0,7,[],st151x2⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yrt151x2 : SubRefuteFrom 55848209664 st151x2 7 := compactSub (d := drt151x2) (ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x2 : RootFree 65447120640 st151x2 10 st151x2 := restrictRoot (D := 55848209664) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) yrt151x2
abbrev st151x3 : List Nat := [3840,15728640,1006632960,64424509440,4363141376,8726282752,17452565504]
abbrev drt151x3 : SearchData := ⟨65447120640,4433594880,61013525760,(Nat.lor (Nat.shiftLeft 0xfffffffff 60) 0xfffffffffffffff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820820820820 60) 0x820820820820820) 60) 0x820820820820820),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9249658e3924 60) 0x8e4924925924924) 60) 0x9248a28a28a1861),10,[(1022611200,9),(64440487680,9),(65431392000,9),(954437120,8),(47983020800,8),(30541989632,8),(65446874880,8),(65447116800,8),(477216768,6),(30534647808,6),(954207744,6),(47982840576,6),(954433536,6),(738380544,6),(30072225792,5),(47983017984,6),(939757056,6),(47244823296,6),(64440241920,6),(30072227584,7),(14913024,6),(30541874944,6),(477218560,7),(30534649600,7),(13086278400,5),(409044480,5),(7456512,6),(30064887552,6)],st151x3⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x3 : RootFree 65447120640 st151x3 10 st151x3 := singleCompact (d := drt151x3) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t136) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t142) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t143) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t95) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t116) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t120) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t134) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t144) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t43) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t63) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t47) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t66) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t48) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t45) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t62) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t67) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t46) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t65) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t118) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t108) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t34) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t77) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t89) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t110) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t24) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t22) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t32) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t61) (ball_nil))))))))))))))))))))))))))))) (by decide +kernel)
abbrev st151x4 : List Nat := [245760,15728640,1006632960,64424509440,4363141376,8726282752,17452565504]
abbrev drt151x4 : SearchData := ⟨954437120,138611200,815825920,68719476735,8521760,9578658,8,[(14913024,6),(939757056,6),(954207744,6),(232960,4)],st151x4⟩
abbrev hW51 : W := ⟨229376,16773120,2181570690,16240640,2197278850,4096,0,4096⟩
abbrev hW52 : W := ⟨14680064,1056964608,13089424140,855638016,13743735564,262208,0,262208⟩
abbrev hW53 : W := ⟨939524096,67645734912,52357696560,16106127360,16924216368,262145,0,262145⟩
abbrev hW54 : W := ⟨272696320,1057222656,18543350865,771940352,19030008913,0,0,0⟩
abbrev hS87 : St := ⟨0,9050209,[hW51,hW52,hW53,hW49,hW54]⟩
abbrev hR44 : List St := [hS87]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC44 : (plainStarts drt151x4).all hR44.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE28 : hR44 = [hS87] := by decide +kernel
abbrev hK29 := shardKids drt151x4 7 hS87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL30 : (hK29.take 17).all (shardEval drt151x4 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL31 : (hK29.drop 17).all (shardEval drt151x4 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN32 : shardGoal drt151x4 hS87 = true := by decide +kernel
lemma hL27 : hR44.all (shardEval drt151x4 8) = true := by rw [hE28]; exact shardStep drt151x4 5 hS87 hN32 (all_first hK29 (shardEval drt151x4 7) 17 hL30 hL31)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yrt151x4 : SubRefuteFrom 954437120 st151x4 8 := shardPlain (d := drt151x4) (R := hR44) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t34) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t46) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t47) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t5) (ball_nil))))) (by decide +kernel) hC44 hL27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x4 : RootFree 65447120640 st151x4 10 st151x4 := restrictRoot (D := 954437120) (q := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) yrt151x4
abbrev st151x5 : List Nat := [3840,245760,15728640,1006632960,64424509440,4363141376,8726282752,17452565504]
abbrev drt151x5 : SearchData := ⟨65447120640,4433594880,61013525760,(Nat.lor (Nat.shiftLeft 0xfffffffff 60) 0xfffffffffffffff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820820820820 60) 0x820820820820820) 60) 0x820820820820820),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9249658e3924 60) 0x8e4924925924924) 60) 0x9248a28a28a1861),10,[(1022611200,9),(64440487680,9),(65431392000,9),(954437120,8),(47983020800,8),(30541989632,8),(65446874880,8),(65447116800,8),(477216768,6),(30534647808,6),(954207744,6),(47982840576,6),(954433536,6),(738380544,6),(30072225792,5),(47983017984,6),(939757056,6),(47244823296,6),(64440241920,6),(30072227584,7),(14913024,6),(30541874944,6),(477218560,7),(30534649600,7),(13086278400,5),(409044480,5),(7456512,6),(30064887552,6)],st151x5⟩
abbrev hW55 : W := ⟨3840,16777215,0x3003003003003003003003,16764924,0x3003003003003003ffcffc,0x41001000041040000000000,0,0x41001000041040000000000⟩
abbrev hW56 : W := ⟨245760,0xfffffffff000000,0x4004004004004004004004,0xffbffbffb000000,0x4004004ffbffbffb004004,0x40001000000000041000001000000000,0,0x40001000000000041000001000000000⟩
abbrev hW57 : W := ⟨15728640,0xfff000000000000000,0x38038038038038038038038,0xfc7000000000000000,0x38038fc7038038038038038,0x40001040000000041040040040040000001001000,0,0x40001040000000041040040040040000001001000⟩
abbrev hW58 : W := ⟨1006632960,0xfff000000000000000000,0x1c01c01c01c01c01c01c01c0,0xe3f000000000000000000,0x1c0e3f1c01c01c01c01c01c0,0x41000000001041040001000000000000000000040,0,0x41000000001041040001000000000000000000040⟩
abbrev hW59 : W := ⟨64424509440,0xfff000000000000000000000,0xe00e00e00e00e00e00e00e00,0x1ff000000000000000000000,0x1ffe00e00e00e00e00e00e00,0x1040001001000001000041001001000000040001,0,0x1040001001000001000041001001000000040001⟩
abbrev hW60 : W := ⟨4363141376,0xfff000000000000fff000000,0x49049049049049049049049,0xfb6000000000000fb6000000,0xfb6049049049049fb6049049,0x40000001000001000001001000000000040000,0,0x40000001000001000001001000000000040000⟩
abbrev hW61 : W := ⟨8726282752,0xfff000000000000000fff,0x214214214214214214214214,0xdeb000000000000000deb,0x214deb214214214214214deb,0,0,0⟩
abbrev hW62 : W := ⟨17452565504,0xfff000fff000000000,0x482482482482482482482482,0xb7d000b7d000000000,0x482482b7d482b7d482482482,0x1000000000040040040040000000001000000,0,0x1000000000040040040040000000001000000⟩
abbrev hS88 : St := ⟨0,0x8a28e38a28e18a28618638618618a28618a0820820,[hW55,hW56,hW57,hW58,hW59,hW60,hW61,hW62]⟩
abbrev hR45 : List St := [hS88]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC45 : (singleStarts drt151x5).all hR45.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE34 : hR45 = [hS88] := by decide +kernel
abbrev hK35 := shardKids drt151x5 9 hS88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL36 : (hK35.take 12).all (shardEval drt151x5 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL37 : ((hK35.drop 12).take 7).all (shardEval drt151x5 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL38 : (hK35.drop 19).all (shardEval drt151x5 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN39 : shardGoal drt151x5 hS88 = true := by decide +kernel
lemma hL33 : hR45.all (shardEval drt151x5 10) = true := by rw [hE34]; exact shardStep drt151x5 7 hS88 hN39 (all_first hK35 (shardEval drt151x5 9) 12 hL36 (all_next hK35 (shardEval drt151x5 9) 12 7 hL37 hL38))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x5 : RootFree 65447120640 st151x5 10 st151x5 := shardSingle (d := drt151x5) (R := hR45) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t136) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t142) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t143) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t95) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t116) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t120) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t134) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t144) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t43) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t63) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t47) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t66) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t48) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t45) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t62) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t67) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t46) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t65) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t118) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t108) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t34) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t77) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t89) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t110) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t24) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t22) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t32) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t61) (ball_nil))))))))))))))))))))))))))))) (by decide +kernel) hC45 hL33
abbrev st151x6 : List Nat := [3840,245760,15728640,1006632960,4363141376,8726282752,34905131008]
abbrev drt151x6 : SearchData := ⟨30072112896,4299162112,25772950784,262143,0,0,7,[],st151x6⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yrt151x6 : SubRefuteFrom 30072112896 st151x6 7 := compactSub (d := drt151x6) (ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x6 : RootFree 65447120640 st151x6 10 st151x6 := restrictRoot (D := 30072112896) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) yrt151x6
abbrev st151x7 : List Nat := [3840,245760,15728640,64424509440,4363141376,8726282752,34905131008]
abbrev drt151x7 : SearchData := ⟨30541873152,4433379328,26108493824,262143,0,0,7,[],st151x7⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yrt151x7 : SubRefuteFrom 30541873152 st151x7 7 := compactSub (d := drt151x7) (ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x7 : RootFree 65447120640 st151x7 10 st151x7 := restrictRoot (D := 30541873152) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) yrt151x7
abbrev st151x8 : List Nat := [3840,245760,1006632960,64424509440,4363141376,8726282752,34905131008]
abbrev drt151x8 : SearchData := ⟨954207744,138414592,815793152,1048575,2080,2275,7,[(14683648,4),(408946176,4)],st151x8⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yrt151x8 : SubRefuteFrom 954207744 st151x8 7 := compactSub (d := drt151x8) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t8) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t9) (ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x8 : RootFree 65447120640 st151x8 10 st151x8 := restrictRoot (D := 954207744) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) yrt151x8
abbrev st151x9 : List Nat := [3840,15728640,1006632960,64424509440,4363141376,8726282752,34905131008]
abbrev drt151x9 : SearchData := ⟨65447120640,4433594880,61013525760,(Nat.lor (Nat.shiftLeft 0xfffffffff 60) 0xfffffffffffffff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820820820820 60) 0x820820820820820) 60) 0x820820820820820),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9249658e3924 60) 0x8e4924925924924) 60) 0x9248a28a28a1861),10,[(1022611200,9),(64440487680,9),(65431392000,9),(954437120,8),(47983020800,8),(30541989632,8),(65446874880,8),(65447116800,8),(477216768,6),(30534647808,6),(954207744,6),(47982840576,6),(954433536,6),(738380544,6),(30072225792,5),(47983017984,6),(939757056,6),(47244823296,6),(64440241920,6),(30072227584,7),(14913024,6),(30541874944,6),(477218560,7),(30534649600,7),(13086278400,5),(409044480,5),(7456512,6),(30064887552,6)],st151x9⟩
abbrev hW63 : W := ⟨34905131008,0xfff000000fff000,0x920920920920920920920920,0x6df0000006df000,0x9209209206df9209206df920,0x41041041040040000001000000041000040000000,0,0x41041041040040000001000000041000040000000⟩
abbrev hS89 : St := ⟨0,0x8618a38618e18638a18a28a18e2861862861820820,[hW55,hW57,hW58,hW59,hW60,hW61,hW63]⟩
abbrev hR49 : List St := [hS89]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC49 : (singleStarts drt151x9).all hR49.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE41 : hR49 = [hS89] := by decide +kernel
abbrev hK42 := shardKids drt151x9 9 hS89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL43 : (hK42.take 11).all (shardEval drt151x9 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL44 : (hK42.drop 11).all (shardEval drt151x9 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN45 : shardGoal drt151x9 hS89 = true := by decide +kernel
lemma hL40 : hR49.all (shardEval drt151x9 10) = true := by rw [hE41]; exact shardStep drt151x9 7 hS89 hN45 (all_first hK42 (shardEval drt151x9 9) 11 hL43 hL44)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x9 : RootFree 65447120640 st151x9 10 st151x9 := shardSingle (d := drt151x9) (R := hR49) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t136) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t142) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t143) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t95) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t116) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t120) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t134) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t144) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t43) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t63) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t47) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t66) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t48) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t45) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t62) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t67) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t46) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t65) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t118) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t108) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t34) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t77) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t89) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t110) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t24) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t22) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t32) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t61) (ball_nil))))))))))))))))))))))))))))) (by decide +kernel) hC49 hL40
abbrev st151x10 : List Nat := [245760,15728640,1006632960,64424509440,4363141376,8726282752,34905131008]
abbrev drt151x10 : SearchData := ⟨30072112896,4299162112,25772950784,262143,0,0,7,[],st151x10⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yrt151x10 : SubRefuteFrom 30072112896 st151x10 7 := compactSub (d := drt151x10) (ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x10 : RootFree 65447120640 st151x10 10 st151x10 := restrictRoot (D := 30072112896) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) yrt151x10
abbrev st151x11 : List Nat := [3840,245760,15728640,1006632960,64424509440,4363141376,8726282752,34905131008]
abbrev drt151x11 : SearchData := ⟨65447120640,4433594880,61013525760,(Nat.lor (Nat.shiftLeft 0xfffffffff 60) 0xfffffffffffffff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820820820820 60) 0x820820820820820) 60) 0x820820820820820),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9249658e3924 60) 0x8e4924925924924) 60) 0x9248a28a28a1861),10,[(1022611200,9),(64440487680,9),(65431392000,9),(954437120,8),(47983020800,8),(30541989632,8),(65446874880,8),(65447116800,8),(477216768,6),(30534647808,6),(954207744,6),(47982840576,6),(954433536,6),(738380544,6),(30072225792,5),(47983017984,6),(939757056,6),(47244823296,6),(64440241920,6),(30072227584,7),(14913024,6),(30541874944,6),(477218560,7),(30534649600,7),(13086278400,5),(409044480,5),(7456512,6),(30064887552,6)],st151x11⟩
abbrev hS90 : St := ⟨0,0x8618a38618a18628a18a28a18a1861861861820820,[hW55,hW56,hW57,hW58,hW59,hW60,hW61,hW63]⟩
abbrev hR51 : List St := [hS90]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC51 : (singleStarts drt151x11).all hR51.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE47 : hR51 = [hS90] := by decide +kernel
abbrev hK48 := shardKids drt151x11 9 hS90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL49 : (hK48.take 9).all (shardEval drt151x11 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL50 : ((hK48.drop 9).take 17).all (shardEval drt151x11 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL51 : (hK48.drop 26).all (shardEval drt151x11 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN52 : shardGoal drt151x11 hS90 = true := by decide +kernel
lemma hL46 : hR51.all (shardEval drt151x11 10) = true := by rw [hE47]; exact shardStep drt151x11 7 hS90 hN52 (all_first hK48 (shardEval drt151x11 9) 9 hL49 (all_next hK48 (shardEval drt151x11 9) 9 17 hL50 hL51))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x11 : RootFree 65447120640 st151x11 10 st151x11 := shardSingle (d := drt151x11) (R := hR51) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t136) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t142) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t143) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t95) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t116) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t120) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t134) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t144) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t43) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t63) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t47) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t66) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t48) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t45) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t62) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t67) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t46) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t65) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t118) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t108) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t34) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t77) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t89) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t110) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t24) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t22) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t32) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t61) (ball_nil))))))))))))))))))))))))))))) (by decide +kernel) hC51 hL46
abbrev st151x12 : List Nat := [3840,245760,15728640,1006632960,4363141376,17452565504,34905131008]
abbrev drt151x12 : SearchData := ⟨30072112896,4299162112,25772950784,262143,0,0,7,[],st151x12⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yrt151x12 : SubRefuteFrom 30072112896 st151x12 7 := compactSub (d := drt151x12) (ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x12 : RootFree 65447120640 st151x12 10 st151x12 := restrictRoot (D := 30072112896) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) yrt151x12
abbrev st151x13 : List Nat := [3840,245760,15728640,64424509440,4363141376,17452565504,34905131008]
abbrev drt151x13 : SearchData := ⟨954433536,138608640,815824896,1048575,2080,2275,7,[(409042944,4),(939753472,4)],st151x13⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yrt151x13 : SubRefuteFrom 954433536 st151x13 7 := compactSub (d := drt151x13) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t10) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t13) (ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x13 : RootFree 65447120640 st151x13 10 st151x13 := restrictRoot (D := 954433536) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) yrt151x13
abbrev st151x14 : List Nat := [3840,245760,1006632960,64424509440,4363141376,17452565504,34905131008]
abbrev drt151x14 : SearchData := ⟨30072112896,4299162112,25772950784,262143,0,0,7,[],st151x14⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yrt151x14 : SubRefuteFrom 30072112896 st151x14 7 := compactSub (d := drt151x14) (ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x14 : RootFree 65447120640 st151x14 10 st151x14 := restrictRoot (D := 30072112896) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) yrt151x14
abbrev st151x15 : List Nat := [3840,15728640,1006632960,64424509440,4363141376,17452565504,34905131008]
abbrev drt151x15 : SearchData := ⟨65447120640,4433594880,61013525760,(Nat.lor (Nat.shiftLeft 0xfffffffff 60) 0xfffffffffffffff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820820820820 60) 0x820820820820820) 60) 0x820820820820820),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9249658e3924 60) 0x8e4924925924924) 60) 0x9248a28a28a1861),10,[(1022611200,9),(64440487680,9),(65431392000,9),(954437120,8),(47983020800,8),(30541989632,8),(65446874880,8),(65447116800,8),(477216768,6),(30534647808,6),(954207744,6),(47982840576,6),(954433536,6),(738380544,6),(30072225792,5),(47983017984,6),(939757056,6),(47244823296,6),(64440241920,6),(30072227584,7),(14913024,6),(30541874944,6),(477218560,7),(30534649600,7),(13086278400,5),(409044480,5),(7456512,6),(30064887552,6)],st151x15⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x15 : RootFree 65447120640 st151x15 10 st151x15 := singleCompact (d := drt151x15) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t136) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t142) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t143) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t95) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t116) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t120) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t134) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t144) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t43) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t63) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t47) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t66) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t48) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t45) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t62) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t67) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t46) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t65) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t118) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t108) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t34) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t77) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t89) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t110) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t24) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t22) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t32) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t61) (ball_nil))))))))))))))))))))))))))))) (by decide +kernel)
abbrev st151x16 : List Nat := [245760,15728640,1006632960,64424509440,4363141376,17452565504,34905131008]
abbrev drt151x16 : SearchData := ⟨7456512,4276736,3179776,1048575,2080,2275,7,[(116480,4),(6391296,4)],st151x16⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yrt151x16 : SubRefuteFrom 7456512 st151x16 7 := compactSub (d := drt151x16) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t4) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t7) (ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x16 : RootFree 65447120640 st151x16 10 st151x16 := restrictRoot (D := 7456512) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) yrt151x16
abbrev st151x17 : List Nat := [3840,245760,15728640,1006632960,64424509440,4363141376,17452565504,34905131008]
abbrev drt151x17 : SearchData := ⟨65447120640,4433594880,61013525760,(Nat.lor (Nat.shiftLeft 0xfffffffff 60) 0xfffffffffffffff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820820820820 60) 0x820820820820820) 60) 0x820820820820820),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9249658e3924 60) 0x8e4924925924924) 60) 0x9248a28a28a1861),10,[(1022611200,9),(64440487680,9),(65431392000,9),(954437120,8),(47983020800,8),(30541989632,8),(65446874880,8),(65447116800,8),(477216768,6),(30534647808,6),(954207744,6),(47982840576,6),(954433536,6),(738380544,6),(30072225792,5),(47983017984,6),(939757056,6),(47244823296,6),(64440241920,6),(30072227584,7),(14913024,6),(30541874944,6),(477218560,7),(30534649600,7),(13086278400,5),(409044480,5),(7456512,6),(30064887552,6)],st151x17⟩
abbrev hS91 : St := ⟨0,0x8618a28618a1862861862861861861861860820820,[hW55,hW56,hW57,hW58,hW59,hW60,hW62,hW63]⟩
abbrev hR57 : List St := [hS91]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC57 : (singleStarts drt151x17).all hR57.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE54 : hR57 = [hS91] := by decide +kernel
abbrev hK55 := shardKids drt151x17 9 hS91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL56 : hK55.all (shardEval drt151x17 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN57 : shardGoal drt151x17 hS91 = true := by decide +kernel
lemma hL53 : hR57.all (shardEval drt151x17 10) = true := by rw [hE54]; exact shardStep drt151x17 7 hS91 hN57 hL56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x17 : RootFree 65447120640 st151x17 10 st151x17 := shardSingle (d := drt151x17) (R := hR57) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t136) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t142) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t143) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t95) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t116) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t120) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t134) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t144) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t43) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t63) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t47) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t66) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t48) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t45) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t62) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t67) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t46) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t65) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t118) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t108) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t34) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t77) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t89) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t110) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t24) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t22) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t32) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t61) (ball_nil))))))))))))))))))))))))))))) (by decide +kernel) hC57 hL53
abbrev st151x18 : List Nat := [3840,245760,15728640,1006632960,8726282752,17452565504,34905131008]
abbrev drt151x18 : SearchData := ⟨47982840576,4429187584,43553652992,1048575,2080,2275,7,[(13086229248,4),(47244643072,4)],st151x18⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yrt151x18 : SubRefuteFrom 47982840576 st151x18 7 := compactSub (d := drt151x18) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t15) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t18) (ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x18 : RootFree 65447120640 st151x18 10 st151x18 := restrictRoot (D := 47982840576) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) yrt151x18
abbrev st151x19 : List Nat := [3840,245760,15728640,64424509440,8726282752,17452565504,34905131008]
abbrev drt151x19 : SearchData := ⟨30541873152,4433379328,26108493824,262143,0,0,7,[],st151x19⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yrt151x19 : SubRefuteFrom 30541873152 st151x19 7 := compactSub (d := drt151x19) (ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x19 : RootFree 65447120640 st151x19 10 st151x19 := restrictRoot (D := 30541873152) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) yrt151x19
abbrev st151x20 : List Nat := [3840,245760,1006632960,64424509440,8726282752,17452565504,34905131008]
abbrev drt151x20 : SearchData := ⟨55848209664,4299163648,51549046016,262143,0,0,7,[],st151x20⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yrt151x20 : SubRefuteFrom 55848209664 st151x20 7 := compactSub (d := drt151x20) (ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x20 : RootFree 65447120640 st151x20 10 st151x20 := restrictRoot (D := 55848209664) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) yrt151x20
abbrev st151x21 : List Nat := [3840,15728640,1006632960,64424509440,8726282752,17452565504,34905131008]
abbrev drt151x21 : SearchData := ⟨65447120640,4433594880,61013525760,(Nat.lor (Nat.shiftLeft 0xfffffffff 60) 0xfffffffffffffff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820820820820 60) 0x820820820820820) 60) 0x820820820820820),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9249658e3924 60) 0x8e4924925924924) 60) 0x9248a28a28a1861),10,[(1022611200,9),(64440487680,9),(65431392000,9),(954437120,8),(47983020800,8),(30541989632,8),(65446874880,8),(65447116800,8),(477216768,6),(30534647808,6),(954207744,6),(47982840576,6),(954433536,6),(738380544,6),(30072225792,5),(47983017984,6),(939757056,6),(47244823296,6),(64440241920,6),(30072227584,7),(14913024,6),(30541874944,6),(477218560,7),(30534649600,7),(13086278400,5),(409044480,5),(7456512,6),(30064887552,6)],st151x21⟩
abbrev hS92 : St := ⟨0,0x8618e28618e28638628628628a3861862860860820,[hW55,hW57,hW58,hW59,hW61,hW62,hW63]⟩
abbrev hR61 : List St := [hS92]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC61 : (singleStarts drt151x21).all hR61.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE59 : hR61 = [hS92] := by decide +kernel
abbrev hK60 := shardKids drt151x21 9 hS92
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL61 : (hK60.take 11).all (shardEval drt151x21 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL62 : (hK60.drop 11).all (shardEval drt151x21 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN63 : shardGoal drt151x21 hS92 = true := by decide +kernel
lemma hL58 : hR61.all (shardEval drt151x21 10) = true := by rw [hE59]; exact shardStep drt151x21 7 hS92 hN63 (all_first hK60 (shardEval drt151x21 9) 11 hL61 hL62)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x21 : RootFree 65447120640 st151x21 10 st151x21 := shardSingle (d := drt151x21) (R := hR61) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t136) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t142) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t143) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t95) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t116) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t120) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t134) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t144) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t43) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t63) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t47) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t66) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t48) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t45) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t62) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t67) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t46) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t65) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t118) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t108) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t34) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t77) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t89) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t110) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t24) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t22) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t32) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t61) (ball_nil))))))))))))))))))))))))))))) (by decide +kernel) hC61 hL58
abbrev st151x22 : List Nat := [245760,15728640,1006632960,64424509440,8726282752,17452565504,34905131008]
abbrev drt151x22 : SearchData := ⟨30072112896,4299162112,25772950784,262143,0,0,7,[],st151x22⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yrt151x22 : SubRefuteFrom 30072112896 st151x22 7 := compactSub (d := drt151x22) (ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x22 : RootFree 65447120640 st151x22 10 st151x22 := restrictRoot (D := 30072112896) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) yrt151x22
abbrev st151x23 : List Nat := [3840,245760,15728640,1006632960,64424509440,8726282752,17452565504,34905131008]
abbrev drt151x23 : SearchData := ⟨65447120640,4433594880,61013525760,(Nat.lor (Nat.shiftLeft 0xfffffffff 60) 0xfffffffffffffff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820820820820 60) 0x820820820820820) 60) 0x820820820820820),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9249658e3924 60) 0x8e4924925924924) 60) 0x9248a28a28a1861),10,[(1022611200,9),(64440487680,9),(65431392000,9),(954437120,8),(47983020800,8),(30541989632,8),(65446874880,8),(65447116800,8),(477216768,6),(30534647808,6),(954207744,6),(47982840576,6),(954433536,6),(738380544,6),(30072225792,5),(47983017984,6),(939757056,6),(47244823296,6),(64440241920,6),(30072227584,7),(14913024,6),(30541874944,6),(477218560,7),(30534649600,7),(13086278400,5),(409044480,5),(7456512,6),(30064887552,6)],st151x23⟩
abbrev hS93 : St := ⟨0,0x8618e28618a2862862862862862861861860860820,[hW55,hW56,hW57,hW58,hW59,hW61,hW62,hW63]⟩
abbrev hR63 : List St := [hS93]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC63 : (singleStarts drt151x23).all hR63.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE65 : hR63 = [hS93] := by decide +kernel
abbrev hK66 := shardKids drt151x23 9 hS93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL67 : (hK66.take 15).all (shardEval drt151x23 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL68 : ((hK66.drop 15).take 11).all (shardEval drt151x23 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL69 : (hK66.drop 26).all (shardEval drt151x23 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN70 : shardGoal drt151x23 hS93 = true := by decide +kernel
lemma hL64 : hR63.all (shardEval drt151x23 10) = true := by rw [hE65]; exact shardStep drt151x23 7 hS93 hN70 (all_first hK66 (shardEval drt151x23 9) 15 hL67 (all_next hK66 (shardEval drt151x23 9) 15 11 hL68 hL69))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x23 : RootFree 65447120640 st151x23 10 st151x23 := shardSingle (d := drt151x23) (R := hR63) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t136) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t142) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t143) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t95) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t116) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t120) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t134) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t144) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t43) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t63) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t47) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t66) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t48) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t45) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t62) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t67) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t46) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t65) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t118) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t108) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t34) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t77) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t89) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t110) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t24) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t22) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t32) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t61) (ball_nil))))))))))))))))))))))))))))) (by decide +kernel) hC63 hL64
abbrev st151x24 : List Nat := [3840,245760,15728640,1006632960,4363141376,8726282752,17452565504,34905131008]
abbrev drt151x24 : SearchData := ⟨65447120640,4433594880,61013525760,(Nat.lor (Nat.shiftLeft 0xfffffffff 60) 0xfffffffffffffff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820820820820 60) 0x820820820820820) 60) 0x820820820820820),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9249658e3924 60) 0x8e4924925924924) 60) 0x9248a28a28a1861),10,[(1022611200,9),(64440487680,9),(65431392000,9),(954437120,8),(47983020800,8),(30541989632,8),(65446874880,8),(65447116800,8),(477216768,6),(30534647808,6),(954207744,6),(47982840576,6),(954433536,6),(738380544,6),(30072225792,5),(47983017984,6),(939757056,6),(47244823296,6),(64440241920,6),(30072227584,7),(14913024,6),(30541874944,6),(477218560,7),(30534649600,7),(13086278400,5),(409044480,5),(7456512,6),(30064887552,6)],st151x24⟩
abbrev hS94 : St := ⟨0,0x8628e28628a28628628628a2862862861860860821,[hW55,hW56,hW57,hW58,hW60,hW61,hW62,hW63]⟩
abbrev hR64 : List St := [hS94]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC64 : (singleStarts drt151x24).all hR64.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE72 : hR64 = [hS94] := by decide +kernel
abbrev hK73 := shardKids drt151x24 9 hS94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL74 : (hK73.take 13).all (shardEval drt151x24 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL75 : ((hK73.drop 13).take 8).all (shardEval drt151x24 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL76 : (hK73.drop 21).all (shardEval drt151x24 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN77 : shardGoal drt151x24 hS94 = true := by decide +kernel
lemma hL71 : hR64.all (shardEval drt151x24 10) = true := by rw [hE72]; exact shardStep drt151x24 7 hS94 hN77 (all_first hK73 (shardEval drt151x24 9) 13 hL74 (all_next hK73 (shardEval drt151x24 9) 13 8 hL75 hL76))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x24 : RootFree 65447120640 st151x24 10 st151x24 := shardSingle (d := drt151x24) (R := hR64) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t136) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t142) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t143) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t95) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t116) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t120) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t134) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t144) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t43) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t63) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t47) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t66) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t48) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t45) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t62) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t67) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t46) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t65) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t118) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t108) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t34) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t77) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t89) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t110) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t24) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t22) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t32) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t61) (ball_nil))))))))))))))))))))))))))))) (by decide +kernel) hC64 hL71
abbrev st151x25 : List Nat := [3840,245760,15728640,64424509440,4363141376,8726282752,17452565504,34905131008]
abbrev drt151x25 : SearchData := ⟨65447120640,4433594880,61013525760,(Nat.lor (Nat.shiftLeft 0xfffffffff 60) 0xfffffffffffffff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820820820820 60) 0x820820820820820) 60) 0x820820820820820),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9249658e3924 60) 0x8e4924925924924) 60) 0x9248a28a28a1861),10,[(1022611200,9),(64440487680,9),(65431392000,9),(954437120,8),(47983020800,8),(30541989632,8),(65446874880,8),(65447116800,8),(477216768,6),(30534647808,6),(954207744,6),(47982840576,6),(954433536,6),(738380544,6),(30072225792,5),(47983017984,6),(939757056,6),(47244823296,6),(64440241920,6),(30072227584,7),(14913024,6),(30541874944,6),(477218560,7),(30534649600,7),(13086278400,5),(409044480,5),(7456512,6),(30064887552,6)],st151x25⟩
abbrev hS95 : St := ⟨0,0x8a28a28618a28a38a1863861861861861860820860,[hW55,hW56,hW57,hW59,hW60,hW61,hW62,hW63]⟩
abbrev hR65 : List St := [hS95]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC65 : (singleStarts drt151x25).all hR65.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE79 : hR65 = [hS95] := by decide +kernel
abbrev hK80 := shardKids drt151x25 9 hS95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL81 : (hK80.take 11).all (shardEval drt151x25 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL82 : ((hK80.drop 11).take 4).all (shardEval drt151x25 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL83 : ((hK80.drop 15).take 10).all (shardEval drt151x25 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL84 : (hK80.drop 25).all (shardEval drt151x25 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN85 : shardGoal drt151x25 hS95 = true := by decide +kernel
lemma hL78 : hR65.all (shardEval drt151x25 10) = true := by rw [hE79]; exact shardStep drt151x25 7 hS95 hN85 (all_first hK80 (shardEval drt151x25 9) 11 hL81 (all_next hK80 (shardEval drt151x25 9) 11 4 hL82 (all_next hK80 (shardEval drt151x25 9) 15 10 hL83 hL84)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x25 : RootFree 65447120640 st151x25 10 st151x25 := shardSingle (d := drt151x25) (R := hR65) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t136) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t142) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t143) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t95) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t116) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t120) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t134) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t144) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t43) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t63) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t47) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t66) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t48) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t45) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t62) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t67) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t46) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t65) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t118) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t108) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t34) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t77) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t89) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t110) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t24) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t22) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t32) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t61) (ball_nil))))))))))))))))))))))))))))) (by decide +kernel) hC65 hL78
abbrev st151x26 : List Nat := [3840,245760,1006632960,64424509440,4363141376,8726282752,17452565504,34905131008]
abbrev drt151x26 : SearchData := ⟨65447120640,4433594880,61013525760,(Nat.lor (Nat.shiftLeft 0xfffffffff 60) 0xfffffffffffffff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820820820820 60) 0x820820820820820) 60) 0x820820820820820),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9249658e3924 60) 0x8e4924925924924) 60) 0x9248a28a28a1861),10,[(1022611200,9),(64440487680,9),(65431392000,9),(954437120,8),(47983020800,8),(30541989632,8),(65446874880,8),(65447116800,8),(477216768,6),(30534647808,6),(954207744,6),(47982840576,6),(954433536,6),(738380544,6),(30072225792,5),(47983017984,6),(939757056,6),(47244823296,6),(64440241920,6),(30072227584,7),(14913024,6),(30541874944,6),(477218560,7),(30534649600,7),(13086278400,5),(409044480,5),(7456512,6),(30064887552,6)],st151x26⟩
abbrev hS96 : St := ⟨0,0x8a18a38a18a18628a28a28a18a18a1861861821820,[hW55,hW56,hW58,hW59,hW60,hW61,hW62,hW63]⟩
abbrev hR66 : List St := [hS96]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC66 : (singleStarts drt151x26).all hR66.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE87 : hR66 = [hS96] := by decide +kernel
abbrev hK88 := shardKids drt151x26 9 hS96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL89 : (hK88.take 12).all (shardEval drt151x26 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL90 : ((hK88.drop 12).take 8).all (shardEval drt151x26 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL91 : (hK88.drop 20).all (shardEval drt151x26 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN92 : shardGoal drt151x26 hS96 = true := by decide +kernel
lemma hL86 : hR66.all (shardEval drt151x26 10) = true := by rw [hE87]; exact shardStep drt151x26 7 hS96 hN92 (all_first hK88 (shardEval drt151x26 9) 12 hL89 (all_next hK88 (shardEval drt151x26 9) 12 8 hL90 hL91))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x26 : RootFree 65447120640 st151x26 10 st151x26 := shardSingle (d := drt151x26) (R := hR66) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t136) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t142) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t143) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t95) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t116) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t120) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t134) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t144) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t43) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t63) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t47) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t66) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t48) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t45) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t62) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t67) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t46) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t65) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t118) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t108) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t34) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t77) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t89) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t110) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t24) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t22) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t32) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t61) (ball_nil))))))))))))))))))))))))))))) (by decide +kernel) hC66 hL86
abbrev st151x27 : List Nat := [3840,15728640,1006632960,64424509440,4363141376,8726282752,17452565504,34905131008]
abbrev drt151x27 : SearchData := ⟨65447120640,4433594880,61013525760,(Nat.lor (Nat.shiftLeft 0xfffffffff 60) 0xfffffffffffffff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820820820820 60) 0x820820820820820) 60) 0x820820820820820),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9249658e3924 60) 0x8e4924925924924) 60) 0x9248a28a28a1861),10,[(1022611200,9),(64440487680,9),(65431392000,9),(954437120,8),(47983020800,8),(30541989632,8),(65446874880,8),(65447116800,8),(477216768,6),(30534647808,6),(954207744,6),(47982840576,6),(954433536,6),(738380544,6),(30072225792,5),(47983017984,6),(939757056,6),(47244823296,6),(64440241920,6),(30072227584,7),(14913024,6),(30541874944,6),(477218560,7),(30534649600,7),(13086278400,5),(409044480,5),(7456512,6),(30064887552,6)],st151x27⟩
abbrev hS97 : St := ⟨0,0x8618a28618e18638618628618a2861862860820820,[hW55,hW57,hW58,hW59,hW60,hW61,hW62,hW63]⟩
abbrev hR67 : List St := [hS97]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC67 : (singleStarts drt151x27).all hR67.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE94 : hR67 = [hS97] := by decide +kernel
abbrev hK95 := shardKids drt151x27 9 hS97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL96 : (hK95.take 17).all (shardEval drt151x27 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL97 : (hK95.drop 17).all (shardEval drt151x27 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN98 : shardGoal drt151x27 hS97 = true := by decide +kernel
lemma hL93 : hR67.all (shardEval drt151x27 10) = true := by rw [hE94]; exact shardStep drt151x27 7 hS97 hN98 (all_first hK95 (shardEval drt151x27 9) 17 hL96 hL97)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x27 : RootFree 65447120640 st151x27 10 st151x27 := shardSingle (d := drt151x27) (R := hR67) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t136) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t142) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t143) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t95) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t116) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t120) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t134) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t144) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t43) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t63) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t47) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t66) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t48) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t45) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t62) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t67) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t46) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t65) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t118) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t108) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t34) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t77) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t89) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t110) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t24) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t22) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t32) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t61) (ball_nil))))))))))))))))))))))))))))) (by decide +kernel) hC67 hL93
abbrev st151x28 : List Nat := [245760,15728640,1006632960,64424509440,4363141376,8726282752,17452565504,34905131008]
abbrev drt151x28 : SearchData := ⟨65447120640,4433594880,61013525760,(Nat.lor (Nat.shiftLeft 0xfffffffff 60) 0xfffffffffffffff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820820820820 60) 0x820820820820820) 60) 0x820820820820820),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9249658e3924 60) 0x8e4924925924924) 60) 0x9248a28a28a1861),10,[(1022611200,9),(64440487680,9),(65431392000,9),(954437120,8),(47983020800,8),(30541989632,8),(65446874880,8),(65447116800,8),(477216768,6),(30534647808,6),(954207744,6),(47982840576,6),(954433536,6),(738380544,6),(30072225792,5),(47983017984,6),(939757056,6),(47244823296,6),(64440241920,6),(30072227584,7),(14913024,6),(30541874944,6),(477218560,7),(30534649600,7),(13086278400,5),(409044480,5),(7456512,6),(30064887552,6)],st151x28⟩
abbrev hS98 : St := ⟨0,0x8618a28618a18628618a38628618a28a1860820820,[hW56,hW57,hW58,hW59,hW60,hW61,hW62,hW63]⟩
abbrev hR68 : List St := [hS98]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC68 : (singleStarts drt151x28).all hR68.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE100 : hR68 = [hS98] := by decide +kernel
abbrev hK101 := shardKids drt151x28 9 hS98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL102 : (hK101.take 9).all (shardEval drt151x28 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL103 : ((hK101.drop 9).take 4).all (shardEval drt151x28 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL104 : (hK101.drop 13).all (shardEval drt151x28 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN105 : shardGoal drt151x28 hS98 = true := by decide +kernel
lemma hL99 : hR68.all (shardEval drt151x28 10) = true := by rw [hE100]; exact shardStep drt151x28 7 hS98 hN105 (all_first hK101 (shardEval drt151x28 9) 9 hL102 (all_next hK101 (shardEval drt151x28 9) 9 4 hL103 hL104))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x28 : RootFree 65447120640 st151x28 10 st151x28 := shardSingle (d := drt151x28) (R := hR68) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t136) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t142) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t143) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t95) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t116) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t120) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t134) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t144) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t43) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t63) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t47) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t66) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t48) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t45) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t62) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t67) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t46) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t65) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t118) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t108) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t34) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t77) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t89) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t110) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t24) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t22) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t32) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t61) (ball_nil))))))))))))))))))))))))))))) (by decide +kernel) hC68 hL99
abbrev st151x29 : List Nat := [3840,245760,15728640,1006632960,64424509440,4363141376,8726282752,17452565504,34905131008]
abbrev drt151x29 : SearchData := ⟨65447120640,4433594880,61013525760,(Nat.lor (Nat.shiftLeft 0xfffffffff 60) 0xfffffffffffffff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820820820820 60) 0x820820820820820) 60) 0x820820820820820),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9249658e3924 60) 0x8e4924925924924) 60) 0x9248a28a28a1861),10,[(1022611200,9),(64440487680,9),(65431392000,9),(954437120,8),(47983020800,8),(30541989632,8),(65446874880,8),(65447116800,8),(477216768,6),(30534647808,6),(954207744,6),(47982840576,6),(954433536,6),(738380544,6),(30072225792,5),(47983017984,6),(939757056,6),(47244823296,6),(64440241920,6),(30072227584,7),(14913024,6),(30541874944,6),(477218560,7),(30534649600,7),(13086278400,5),(409044480,5),(7456512,6),(30064887552,6)],st151x29⟩
abbrev hS99 : St := ⟨0,0x8618a28618a1862861862861861861861860820820,[hW55,hW56,hW57,hW58,hW59,hW60,hW61,hW62,hW63]⟩
abbrev hR69 : List St := [hS99]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC69 : (singleStarts drt151x29).all hR69.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE107 : hR69 = [hS99] := by decide +kernel
abbrev hK108 := shardKids drt151x29 9 hS99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL109 : (hK108.take 1).all (shardEval drt151x29 9) = true := by decide +kernel
abbrev hW64 : W := ⟨1006636800,0xfff000000000000ffffff,0x1c31c31c31c31c31c31c31c3,0xe3c000000000000e3ce3c,0x1c3e3c1c31c31c31c3e3ce3c,0x1000000000000000000000,0,0x1000000000000000000000⟩
abbrev hS100 : St := ⟨1006636800,0x8618a28618a1862861821860861820821860820820,[hW64,hW55,hW56,hW57,hW59,hW60,hW61,hW62,hW63]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE111 : ((hK108.drop 1).take 1) = [hS100] := by decide +kernel
abbrev hK112 := shardKids drt151x29 8 hS100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL113 : (hK112.take 7).all (shardEval drt151x29 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL114 : ((hK112.drop 7).take 16).all (shardEval drt151x29 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL115 : (hK112.drop 23).all (shardEval drt151x29 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN116 : shardGoal drt151x29 hS100 = true := by decide +kernel
lemma hL110 : ((hK108.drop 1).take 1).all (shardEval drt151x29 9) = true := by rw [hE111]; exact shardStep drt151x29 6 hS100 hN116 (all_first hK112 (shardEval drt151x29 8) 7 hL113 (all_next hK112 (shardEval drt151x29 8) 7 16 hL114 hL115))
abbrev hW65 : W := ⟨4363144960,0xfff000000000000fffffffff,0x4b04b04b04b04b04b04b04b,0xfb4000000000000fb4fb4fb4,0xfb404b04b04b04bfb4fb4fb4,0x1000000000000000000,0,0x1000000000000000000⟩
abbrev hS101 : St := ⟨4363144960,0x8618a28618a1862861862861861861861860820820,[hW65,hW56,hW57,hW58,hW59,hW61,hW62,hW63]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE118 : ((hK108.drop 2).take 1) = [hS101] := by decide +kernel
abbrev hK119 := shardKids drt151x29 8 hS101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL120 : (hK119.take 6).all (shardEval drt151x29 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL121 : ((hK119.drop 6).take 9).all (shardEval drt151x29 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL122 : (hK119.drop 15).all (shardEval drt151x29 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN123 : shardGoal drt151x29 hS101 = true := by decide +kernel
lemma hL117 : ((hK108.drop 2).take 1).all (shardEval drt151x29 9) = true := by rw [hE118]; exact shardStep drt151x29 6 hS101 hN123 (all_first hK119 (shardEval drt151x29 8) 6 hL120 (all_next hK119 (shardEval drt151x29 8) 6 9 hL121 hL122))
abbrev hS102 : St := ⟨4363144960,0x8618a28618a1862861821860861820821860820820,[hW65,hW55,hW56,hW57,hW58,hW59,hW61,hW62,hW63]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE125 : ((hK108.drop 3).take 1) = [hS102] := by decide +kernel
abbrev hK126 := shardKids drt151x29 8 hS102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL127 : (hK126.take 9).all (shardEval drt151x29 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL128 : (hK126.drop 9).all (shardEval drt151x29 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN129 : shardGoal drt151x29 hS102 = true := by decide +kernel
lemma hL124 : ((hK108.drop 3).take 1).all (shardEval drt151x29 9) = true := by rw [hE125]; exact shardStep drt151x29 6 hS102 hN129 (all_first hK126 (shardEval drt151x29 8) 9 hL127 hL128)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL130 : ((hK108.drop 4).take 5).all (shardEval drt151x29 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL131 : ((hK108.drop 9).take 6).all (shardEval drt151x29 9) = true := by decide +kernel
abbrev hW66 : W := ⟨15974400,0xffffffffffff000000,0x3c03c03c03c03c03c03c03c,0xfc3fc3fc3fc3000000,0x3c03cfc3fc3fc3fc303c03c,0x40000000000000000,0,0x40000000000000000⟩
abbrev hS103 : St := ⟨15974400,0x8618a2861861861861862861820861860860820820,[hW66,hW56,hW55,hW58,hW59,hW60,hW61,hW62,hW63]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE133 : ((hK108.drop 15).take 1) = [hS103] := by decide +kernel
abbrev hK134 := shardKids drt151x29 8 hS103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL135 : (hK134.take 9).all (shardEval drt151x29 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL136 : (hK134.drop 9).all (shardEval drt151x29 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN137 : shardGoal drt151x29 hS103 = true := by decide +kernel
lemma hL132 : ((hK108.drop 15).take 1).all (shardEval drt151x29 9) = true := by rw [hE133]; exact shardStep drt151x29 6 hS103 hN137 (all_first hK134 (shardEval drt151x29 8) 9 hL135 hL136)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL138 : ((hK108.drop 16).take 5).all (shardEval drt151x29 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL139 : ((hK108.drop 21).take 1).all (shardEval drt151x29 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL140 : ((hK108.drop 22).take 1).all (shardEval drt151x29 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL141 : ((hK108.drop 23).take 9).all (shardEval drt151x29 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL142 : ((hK108.drop 32).take 1).all (shardEval drt151x29 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL143 : ((hK108.drop 33).take 1).all (shardEval drt151x29 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL144 : ((hK108.drop 34).take 4).all (shardEval drt151x29 9) = true := by decide +kernel
abbrev hW67 : W := ⟨5302665472,0xffffff000000000fff000000,0x1c91c91c91c91c91c91c91c9,0xe36e36000000000e36000000,0xe36e361c91c91c9e361c91c9,0x1000000000000000000000000000000,0,0x1000000000000000000000000000000⟩
abbrev hS104 : St := ⟨5302665472,0x8618a28618a1862861862861861861861860820820,[hW67,hW55,hW56,hW57,hW59,hW61,hW62,hW63]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE146 : ((hK108.drop 38).take 1) = [hS104] := by decide +kernel
abbrev hK147 := shardKids drt151x29 8 hS104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL148 : (hK147.take 11).all (shardEval drt151x29 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL149 : ((hK147.drop 11).take 7).all (shardEval drt151x29 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL150 : (hK147.drop 18).all (shardEval drt151x29 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN151 : shardGoal drt151x29 hS104 = true := by decide +kernel
lemma hL145 : ((hK108.drop 38).take 1).all (shardEval drt151x29 9) = true := by rw [hE146]; exact shardStep drt151x29 6 hS104 hN151 (all_first hK147 (shardEval drt151x29 8) 11 hL148 (all_next hK147 (shardEval drt151x29 8) 11 7 hL149 hL150))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL152 : ((hK108.drop 39).take 7).all (shardEval drt151x29 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL153 : (hK108.drop 46).all (shardEval drt151x29 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN154 : shardGoal drt151x29 hS99 = true := by decide +kernel
lemma hL106 : hR69.all (shardEval drt151x29 10) = true := by rw [hE107]; exact shardStep drt151x29 7 hS99 hN154 (all_first hK108 (shardEval drt151x29 9) 1 hL109 (all_next hK108 (shardEval drt151x29 9) 1 1 hL110 (all_next hK108 (shardEval drt151x29 9) 2 1 hL117 (all_next hK108 (shardEval drt151x29 9) 3 1 hL124 (all_next hK108 (shardEval drt151x29 9) 4 5 hL130 (all_next hK108 (shardEval drt151x29 9) 9 6 hL131 (all_next hK108 (shardEval drt151x29 9) 15 1 hL132 (all_next hK108 (shardEval drt151x29 9) 16 5 hL138 (all_next hK108 (shardEval drt151x29 9) 21 1 hL139 (all_next hK108 (shardEval drt151x29 9) 22 1 hL140 (all_next hK108 (shardEval drt151x29 9) 23 9 hL141 (all_next hK108 (shardEval drt151x29 9) 32 1 hL142 (all_next hK108 (shardEval drt151x29 9) 33 1 hL143 (all_next hK108 (shardEval drt151x29 9) 34 4 hL144 (all_next hK108 (shardEval drt151x29 9) 38 1 hL145 (all_next hK108 (shardEval drt151x29 9) 39 7 hL152 hL153))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt151x29 : RootFree 65447120640 st151x29 10 st151x29 := shardSingle (d := drt151x29) (R := hR69) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t136) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t142) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t143) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t95) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t116) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t120) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t134) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t144) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t43) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t63) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t47) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t66) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t48) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t45) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t62) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t67) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t46) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t65) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t118) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t108) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t34) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t77) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t89) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t110) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t24) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t22) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t32) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t61) (ball_nil))))))))))))))))))))))))))))) (by decide +kernel) hC69 hL106
abbrev Rt151 : List (List Nat) := [st151x0,st151x1,st151x2,st151x3,st151x4,st151x5,st151x6,st151x7,st151x8,st151x9,st151x10,st151x11,st151x12,st151x13,st151x14,st151x15,st151x16,st151x17,st151x18,st151x19,st151x20,st151x21,st151x22,st151x23,st151x24,st151x25,st151x26,st151x27,st151x28,st151x29]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t151 : SubRefuteFrom 65447120640 INP_ALL 10 := closeStocks (d := dt151) (R := Rt151) rfl (by decide +kernel) (by decide +kernel) (bc t136 (bc t142 (bc t143 (bc t95 (bc t116 (bc t120 (bc t134 (bc t144 (bc t43 (bc t63 (bc t47 (bc t66 (bc t48 (bc t45 (bc t62 (bc t67 (bc t46 (bc t65 (bc t118 (bc t108 (bc t34 (bc t77 (bc t89 (bc t110 (bc t24 (bc t22 (bc t32 (bc t61 (ball_nil))))))))))))))))))))))))))))) (bc rt151x0 (bc rt151x1 (bc rt151x2 (bc rt151x3 (bc rt151x4 (bc rt151x5 (bc rt151x6 (bc rt151x7 (bc rt151x8 (bc rt151x9 (bc rt151x10 (bc rt151x11 (bc rt151x12 (bc rt151x13 (bc rt151x14 (bc rt151x15 (bc rt151x16 (bc rt151x17 (bc rt151x18 (bc rt151x19 (bc rt151x20 (bc rt151x21 (bc rt151x22 (bc rt151x23 (bc rt151x24 (bc rt151x25 (bc rt151x26 (bc rt151x27 (bc rt151x28 (bc rt151x29 (ball_nil)))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t152 : SubRefuteFrom 1022611260 INP_ALL 9 := transportA (M' := 988524218) (A' := INP_ALL) [(1,2),(3,4),(6,12),(7,14),(8,13),(9,16),(10,15),(11,17),(18,24),(19,26),(20,25),(21,28),(22,27),(23,29),(31,32),(33,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t153 : SubRefuteFrom 16357848015 INP_ALL 9 := transportA (M' := 988524218) (A' := INP_ALL) [(24,28),(24,26),(24,29),(22,32),(22,23),(22,30),(21,33),(19,31),(18,34),(18,20),(18,35),(12,16),(12,14),(12,17),(6,10),(6,8),(6,11),(0,4),(0,2),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t154 : SubRefuteFrom 64440487740 INP_ALL 9 := transportA (M' := 57996438966) (A' := INP_ALL) [(1,3),(7,9),(13,15),(19,21),(25,27),(31,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t155 : SubRefuteFrom 65431392060 INP_ALL 9 := transportA (M' := 988524218) (A' := INP_ALL) [(23,29),(23,35),(19,28),(19,33),(19,20),(19,25),(19,34),(19,21),(19,26),(19,31),(19,22),(19,27),(19,32),(18,24),(18,30),(11,17),(8,13),(8,10),(8,15),(7,16),(7,9),(7,14),(6,12),(1,4),(1,3),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t156 : SubRefuteFrom 65514495808 INP_ALL 9 := transportA (M' := 59070447040) (A' := INP_ALL) [(1,3),(7,9),(13,15),(19,21),(25,27),(31,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t150
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t157 : SubRefuteFrom 67628687360 INP_ALL 8 := transportA (M' := 51266908160) (A' := INP_ALL) [(0,4),(6,10),(12,16),(18,22),(24,28),(30,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t148
abbrev dt158 : SearchData := ⟨65447120700,4433594940,61013525760,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffff 60) 0xfffffffffffffff) 60) 0xfffffffffffffff),(Nat.lor (Nat.shiftLeft 0x20820820820 60) 0x820820820820820),(Nat.lor (Nat.shiftLeft 0x25924924924 60) 0x9248a28a2861860),11,[(65447120640,11),(1022611260,10),(64440487740,10),(65431392060,10),(954437176,9),(47983020844,9),(1022611200,9),(64440487680,9),(477216796,7),(47982840620,7),(954207800,7),(47983018028,7),(55848422708,7),(954433592,7),(30534647836,7),(64440241980,7),(30072225820,6)],INP_ALL⟩
abbrev hW68 : W := ⟨3840,0xffffff000000000000,0x3003003003003003003003003003003003,0xffcffc000000000000,0x3003003003003003ffcffc003003003003,0x1001040040001000000000000,0,0x1001040040001000000000000⟩
abbrev hW69 : W := ⟨245760,0xfffffffff000000000000000000,0x4004004004004004004004004004004004,0xffbffbffb000000000000000000,0x4004004ffbffbffb004004004004004004,0x40000001040000000000000,0,0x40000001040000000000000⟩
abbrev hW70 : W := ⟨15728640,0xfff000000000000000000000000000,0x38038038038038038038038038038038038,0xfc7000000000000000000000000000,0x38038fc7038038038038038038038038038,0x1000040040000040040000,0,0x1000040040000040040000⟩
abbrev hW71 : W := ⟨1006632960,0xfff000000000000000000000000000000,0x1c01c01c01c01c01c01c01c01c01c01c01c0,0xe3f000000000000000000000000000000,0x1c0e3f1c01c01c01c01c01c01c01c01c01c0,0x1040001000000040000001000,0,0x1040001000000040000001000⟩
abbrev hW72 : W := ⟨64424509440,0xfff000000000000000000000000000000000,0xe00e00e00e00e00e00e00e00e00e00e00e00,0x1ff000000000000000000000000000000000,0x1ffe00e00e00e00e00e00e00e00e00e00e00,0x40001001001001000040,0,0x40001001001001000040⟩
abbrev hW73 : W := ⟨4363141380,0xfff000000000000fff000000000000000fff,0x49049049049049049049049049049049049,0xfb6000000000000fb6000000000000000fb6,0xfb6049049049049fb6049049049049049fb6,0x40001000000001000000,0,0x40001000000001000000⟩
abbrev hW74 : W := ⟨8726282760,0xfff000000000000000fff000000fff000,0x214214214214214214214214214214214214,0xdeb000000000000000deb000000deb000,0x214deb214214214214214deb214214deb214,0x1000000000000000000,0,0x1000000000000000000⟩
abbrev hW75 : W := ⟨17452565520,0xfff000fff000000000000fff000000,0x482482482482482482482482482482482482,0xb7d000b7d000000000000b7d000000,0x482482b7d482b7d482482482482b7d482482,0x40040000040000000,0,0x40040000040000000⟩
abbrev hS105 : St := ⟨0,0x238a2862861862861820820820,[hW68,hW69,hW70,hW71,hW72,hW73,hW74,hW75]⟩
abbrev hW76 : W := ⟨34905131040,0xfff000000fff000fff000000000,0x920920920920920920920920920920920920,0x6df0000006df0006df000000000,0x9209209206df9209206df9206df920920920,0x1001000000001000000000000,0,0x1001000000001000000000000⟩
abbrev hS106 : St := ⟨0,0x228a18628a18a1861860820820,[hW68,hW69,hW70,hW71,hW72,hW73,hW74,hW76]⟩
abbrev hS107 : St := ⟨0,0x228a1863861861861820820820,[hW68,hW69,hW70,hW71,hW72,hW73,hW75,hW76]⟩
abbrev hS108 : St := ⟨0,0x228a18a2862861861821820820,[hW68,hW69,hW70,hW71,hW72,hW74,hW75,hW76]⟩
abbrev hS109 : St := ⟨0,0x228a1862861861861820820820,[hW68,hW69,hW70,hW71,hW72,hW73,hW74,hW75,hW76]⟩
abbrev hR70 : List St := [hS105,hS106,hS107,hS108,hS109]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC70 : (plainStarts dt158).all hR70.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE156 : (hR70.take 1) = [hS105] := by decide +kernel
abbrev hK157 := shardKids dt158 10 hS105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL158 : (hK157.take 4).all (shardEval dt158 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL159 : ((hK157.drop 4).take 6).all (shardEval dt158 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL160 : ((hK157.drop 10).take 4).all (shardEval dt158 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL161 : (hK157.drop 14).all (shardEval dt158 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN162 : shardGoal dt158 hS105 = true := by decide +kernel
lemma hL155 : (hR70.take 1).all (shardEval dt158 11) = true := by rw [hE156]; exact shardStep dt158 8 hS105 hN162 (all_first hK157 (shardEval dt158 10) 4 hL158 (all_next hK157 (shardEval dt158 10) 4 6 hL159 (all_next hK157 (shardEval dt158 10) 10 4 hL160 hL161)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE164 : ((hR70.drop 1).take 1) = [hS106] := by decide +kernel
abbrev hK165 := shardKids dt158 10 hS106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL166 : (hK165.take 3).all (shardEval dt158 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL167 : ((hK165.drop 3).take 4).all (shardEval dt158 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL168 : ((hK165.drop 7).take 6).all (shardEval dt158 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL169 : ((hK165.drop 13).take 3).all (shardEval dt158 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL170 : (hK165.drop 16).all (shardEval dt158 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN171 : shardGoal dt158 hS106 = true := by decide +kernel
lemma hL163 : ((hR70.drop 1).take 1).all (shardEval dt158 11) = true := by rw [hE164]; exact shardStep dt158 8 hS106 hN171 (all_first hK165 (shardEval dt158 10) 3 hL166 (all_next hK165 (shardEval dt158 10) 3 4 hL167 (all_next hK165 (shardEval dt158 10) 7 6 hL168 (all_next hK165 (shardEval dt158 10) 13 3 hL169 hL170))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL172 : ((hR70.drop 2).take 1).all (shardEval dt158 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE174 : ((hR70.drop 3).take 1) = [hS108] := by decide +kernel
abbrev hK175 := shardKids dt158 10 hS108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL176 : (hK175.take 3).all (shardEval dt158 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL177 : ((hK175.drop 3).take 3).all (shardEval dt158 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL178 : ((hK175.drop 6).take 4).all (shardEval dt158 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL179 : ((hK175.drop 10).take 4).all (shardEval dt158 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL180 : ((hK175.drop 14).take 8).all (shardEval dt158 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL181 : (hK175.drop 22).all (shardEval dt158 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN182 : shardGoal dt158 hS108 = true := by decide +kernel
lemma hL173 : ((hR70.drop 3).take 1).all (shardEval dt158 11) = true := by rw [hE174]; exact shardStep dt158 8 hS108 hN182 (all_first hK175 (shardEval dt158 10) 3 hL176 (all_next hK175 (shardEval dt158 10) 3 3 hL177 (all_next hK175 (shardEval dt158 10) 6 4 hL178 (all_next hK175 (shardEval dt158 10) 10 4 hL179 (all_next hK175 (shardEval dt158 10) 14 8 hL180 hL181)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE184 : (hR70.drop 4) = [hS109] := by decide +kernel
abbrev hK185 := shardKids dt158 10 hS109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL186 : (hK185.take 3).all (shardEval dt158 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL187 : ((hK185.drop 3).take 4).all (shardEval dt158 10) = true := by decide +kernel
abbrev hW77 : W := ⟨8726286088,0xfff000000000000ffffff000000fff000,0x217217217217217217217217217217217217,0xde8000000000000de8de8000000de8000,0x217de8217217217217de8de8217217de8217,0,0,0⟩
abbrev hS110 : St := ⟨8726286088,0x228a1862861861861820820820,[hW77,hW69,hW70,hW71,hW72,hW73,hW75,hW76]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE189 : ((hK185.drop 7).take 1) = [hS110] := by decide +kernel
abbrev hK190 := shardKids dt158 9 hS110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL191 : (hK190.take 10).all (shardEval dt158 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL192 : (hK190.drop 10).all (shardEval dt158 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN193 : shardGoal dt158 hS110 = true := by decide +kernel
lemma hL188 : ((hK185.drop 7).take 1).all (shardEval dt158 10) = true := by rw [hE189]; exact shardStep dt158 7 hS110 hN193 (all_first hK190 (shardEval dt158 9) 10 hL191 hL192)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL194 : ((hK185.drop 8).take 1).all (shardEval dt158 10) = true := by decide +kernel
abbrev hS111 : St := ⟨8726286088,0x228a1861861861861820820820,[hW77,hW74,hW69,hW70,hW71,hW72,hW73,hW75,hW76]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE196 : ((hK185.drop 9).take 1) = [hS111] := by decide +kernel
abbrev hK197 := shardKids dt158 9 hS111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL198 : (hK197.take 22).all (shardEval dt158 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL199 : (hK197.drop 22).all (shardEval dt158 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN200 : shardGoal dt158 hS111 = true := by decide +kernel
lemma hL195 : ((hK185.drop 9).take 1).all (shardEval dt158 10) = true := by rw [hE196]; exact shardStep dt158 7 hS111 hN200 (all_first hK197 (shardEval dt158 9) 22 hL198 hL199)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL201 : ((hK185.drop 10).take 5).all (shardEval dt158 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL202 : ((hK185.drop 15).take 3).all (shardEval dt158 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL203 : ((hK185.drop 18).take 1).all (shardEval dt158 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL204 : ((hK185.drop 19).take 2).all (shardEval dt158 10) = true := by decide +kernel
abbrev hW78 : W := ⟨32768,0,0x4004004004004004004004004004004004,0,0x4004004004004004004004004004004004,0x40001001040000000000000,0,0x40001001040000000000000⟩
abbrev hS112 : St := ⟨32768,0x22861860860821861820820820,[hW78,hW74,hW68,hW70,hW71,hW72,hW73,hW75,hW76]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE206 : ((hK185.drop 21).take 1) = [hS112] := by decide +kernel
abbrev hK207 := shardKids dt158 9 hS112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL208 : (hK207.take 7).all (shardEval dt158 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL209 : ((hK207.drop 7).take 5).all (shardEval dt158 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL210 : (hK207.drop 12).all (shardEval dt158 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN211 : shardGoal dt158 hS112 = true := by decide +kernel
lemma hL205 : ((hK185.drop 21).take 1).all (shardEval dt158 10) = true := by rw [hE206]; exact shardStep dt158 7 hS112 hN211 (all_first hK207 (shardEval dt158 9) 7 hL208 (all_next hK207 (shardEval dt158 9) 7 5 hL209 hL210))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL212 : ((hK185.drop 22).take 6).all (shardEval dt158 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL213 : ((hK185.drop 28).take 2).all (shardEval dt158 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL214 : ((hK185.drop 30).take 1).all (shardEval dt158 10) = true := by decide +kernel
abbrev hW79 : W := ⟨9598697992,0xfff000000000000000fff000000fff000,0x3d43d43d43d43d43d43d43d43d43d43d43d4,0xc2b000000000000000c2b000000c2b000,0x3d4c2b3d43d43d43d43d4c2b3d43d4c2b3d4,0x1000000000000000000,0,0x1000000000000000000⟩
abbrev hS113 : St := ⟨9598697992,0x228a1862861861861820820820,[hW79,hW68,hW69,hW70,hW72,hW73,hW75,hW76]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE216 : ((hK185.drop 31).take 1) = [hS113] := by decide +kernel
abbrev hK217 := shardKids dt158 9 hS113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL218 : (hK217.take 3).all (shardEval dt158 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL219 : ((hK217.drop 3).take 8).all (shardEval dt158 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL220 : ((hK217.drop 11).take 6).all (shardEval dt158 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL221 : ((hK217.drop 17).take 2).all (shardEval dt158 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL222 : (hK217.drop 19).all (shardEval dt158 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN223 : shardGoal dt158 hS113 = true := by decide +kernel
lemma hL215 : ((hK185.drop 31).take 1).all (shardEval dt158 10) = true := by rw [hE216]; exact shardStep dt158 7 hS113 hN223 (all_first hK217 (shardEval dt158 9) 3 hL218 (all_next hK217 (shardEval dt158 9) 3 8 hL219 (all_next hK217 (shardEval dt158 9) 11 6 hL220 (all_next hK217 (shardEval dt158 9) 17 2 hL221 hL222))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL224 : ((hK185.drop 32).take 1).all (shardEval dt158 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL225 : (hK185.drop 33).all (shardEval dt158 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN226 : shardGoal dt158 hS109 = true := by decide +kernel
lemma hL183 : (hR70.drop 4).all (shardEval dt158 11) = true := by rw [hE184]; exact shardStep dt158 8 hS109 hN226 (all_first hK185 (shardEval dt158 10) 3 hL186 (all_next hK185 (shardEval dt158 10) 3 4 hL187 (all_next hK185 (shardEval dt158 10) 7 1 hL188 (all_next hK185 (shardEval dt158 10) 8 1 hL194 (all_next hK185 (shardEval dt158 10) 9 1 hL195 (all_next hK185 (shardEval dt158 10) 10 5 hL201 (all_next hK185 (shardEval dt158 10) 15 3 hL202 (all_next hK185 (shardEval dt158 10) 18 1 hL203 (all_next hK185 (shardEval dt158 10) 19 2 hL204 (all_next hK185 (shardEval dt158 10) 21 1 hL205 (all_next hK185 (shardEval dt158 10) 22 6 hL212 (all_next hK185 (shardEval dt158 10) 28 2 hL213 (all_next hK185 (shardEval dt158 10) 30 1 hL214 (all_next hK185 (shardEval dt158 10) 31 1 hL215 (all_next hK185 (shardEval dt158 10) 32 1 hL224 hL225)))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t158 : SubRefuteFrom 65447120700 INP_ALL 11 := shardPlain (d := dt158) (R := hR70) (bc t151 (bc t152 (bc t154 (bc t155 (bc t122 (bc t123 (bc t136 (bc t142 (bc t88 (bc t114 (bc t93 (bc t115 (bc t121 (bc t94 (bc t109 (bc t141 (bc t107 (ball_nil)))))))))))))))))) (by decide +kernel) hC70 (all_first hR70 (shardEval dt158 11) 1 hL155 (all_next hR70 (shardEval dt158 11) 1 1 hL163 (all_next hR70 (shardEval dt158 11) 2 1 hL172 (all_next hR70 (shardEval dt158 11) 3 1 hL173 hL183))))
abbrev dt159 : SearchData := ⟨51266908207,4429598767,46837309440,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffffffff 60) 0xfffffffffffffff) 60) 0xfffffffffffffff),133152,141472,9,[(51266908160,9),(221564941,7),(41886314535,7)],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t159 : SubRefuteFrom 51266908207 INP_ALL 9 := compactSub (d := dt159) (bc t148 (bc t82 (bc t139 (ball_nil)))) (by decide +kernel)
abbrev dt160 : SearchData := ⟨59070447095,4299643127,54770803968,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffffff 60) 0xfffffffffffffff) 60) 0xfffffffffffffff),34905131040,38177224736,10,[(57996438966,10),(59070447040,10),(7518028231,7),(6125015,8),(7516221895,7),(13581555,7)],INP_ALL⟩
abbrev hW80 : W := ⟨3520,0xfffffffc000000000000,0x300c0300c0300c0300c0300c0300c0300c03,0xff3fcff0000000000000,0x300c0300c0300c03ff3fcff00300c0300c03,0,0,0⟩
abbrev hW81 : W := ⟨225280,0xffffffffff00000000000000000000,0x401004010040100401004010040100401004,0xfeffbfeffb00000000000000000000,0x401004feffbfeffb01004010040100401004,4096,0,4096⟩
abbrev hW82 : W := ⟨14417920,0xfffff000000000000000000000000000000,0x380e0380e0380e0380e0380e0380e0380e038,0xf1fc7000000000000000000000000000000,0x38f1fc70e0380e0380e0380e0380e0380e038,16777216,0,16777216⟩
abbrev hW83 : W := ⟨59055800320,0x3ff00000000000000000000000000000000000,0x3c0f03c0f03c0f03c0f03c0f03c0f03c0f03c0,0x3f00000000000000000000000000000000000,0x3ff03c0f03c0f03c0f03c0f03c0f03c0f03c0,1074003968,0,1074003968⟩
abbrev hW84 : W := ⟨2148016258,0x3ff0000000000ffc00,0x8c2308c2308c2308c2308c2308c2308c2308c,0x3730000000000dcc00,0x8c2308c2308c2308c233732308c2308cdcc8c,0,0,0⟩
abbrev hW85 : W := ⟨4296032516,0x3ff0000000000ffc000000000000003ff00000,0x1104411044110441104411044110441104411,0x3ee0000000000fb8000000000000003ee00000,0x3ee0441104411fb8110441104411047ee04411,1073741824,0,1073741824⟩
abbrev hW86 : W := ⟨17184130064,0xffc00003ff000000000000000ffc0000000,0x10240902409024090240902409024090240902,0xbf400002fd000000000000000bf40000000,0x102bf50240afd409024090240902bf50240902,16781312,0,16781312⟩
abbrev hW87 : W := ⟨34368260128,0xffc0000000ffc00003ff0000000000,0x22088220882208822088220882208822088220,0x77c000000077c00001df0000000000,0x2208822077e208822077e20881df8822088220,17043456,0,17043456⟩
abbrev hS114 : St := ⟨0,35978872864,[hW80,hW81,hW82,hW83,hW84,hW85,hW86,hW87]⟩
abbrev hR72 : List St := [hS114]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC72 : (plainStarts dt160).all hR72.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE228 : hR72 = [hS114] := by decide +kernel
abbrev hK229 := shardKids dt160 9 hS114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL230 : (hK229.take 16).all (shardEval dt160 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL231 : (hK229.drop 16).all (shardEval dt160 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN232 : shardGoal dt160 hS114 = true := by decide +kernel
lemma hL227 : hR72.all (shardEval dt160 10) = true := by rw [hE228]; exact shardStep dt160 7 hS114 hN232 (all_first hK229 (shardEval dt160 9) 16 hL230 hL231)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t160 : SubRefuteFrom 59070447095 INP_ALL 10 := shardPlain (d := dt160) (R := hR72) (bc t149 (bc t150 (bc t97 (bc t124 (bc t96 (bc t125 (ball_nil))))))) (by decide +kernel) hC72 hL227
abbrev dt161 : SearchData := ⟨66537905984,4433861184,62104044800,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffffffff 60) 0xfffffffffffffff) 60) 0xfffffffffffffff),142971416741920,165310632712416,11,[(65447120640,11),(14176801600,8),(221564928,6),(31632656192,9),(65514495808,10),(698781696,6),(14176800768,6),(31632654336,6)],INP_ALL⟩
abbrev st161x0 : List Nat := [3904,249856,15990784,1023410176,4363141376,8726282752,17452565504,34905131008]
abbrev drt161x0 : SearchData := ⟨14180155392,4429447168,9750708224,262143,0,0,7,[],st161x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yrt161x0 : SubRefuteFrom 14180155392 st161x0 7 := compactSub (d := drt161x0) (ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt161x0 : RootFree 66537905984 st161x0 11 st161x0 := restrictRoot (D := 14180155392) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) yrt161x0
abbrev st161x1 : List Nat := [3904,249856,15990784,65498251264,4363141376,8726282752,17452565504,34905131008]
abbrev drt161x1 : SearchData := ⟨14180155392,4429447168,9750708224,262143,0,0,7,[],st161x1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yrt161x1 : SubRefuteFrom 14180155392 st161x1 7 := compactSub (d := drt161x1) (ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt161x1 : RootFree 66537905984 st161x1 11 st161x1 := restrictRoot (D := 14180155392) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) yrt161x1
abbrev st161x2 : List Nat := [3904,249856,1023410176,65498251264,4363141376,8726282752,17452565504,34905131008]
abbrev drt161x2 : SearchData := ⟨66537905984,4433861184,62104044800,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffffffff 60) 0xfffffffffffffff) 60) 0xfffffffffffffff),142971416741920,165310632712416,11,[(65447120640,11),(14176801600,8),(221564928,6),(31632656192,9),(65514495808,10),(698781696,6),(14176800768,6),(31632654336,6)],st161x2⟩
abbrev hW88 : W := ⟨3904,4398046511103,0x3000c003000c003000c003000c003000c003,4397241155580,0x3000c003000c003000c003000fffcfff3ffc,4467839733760,0,4467839733760⟩
abbrev hW89 : W := ⟨249856,0x3fffffffffffffc0000000000,0x400100040010004001000400100040010004,0x3ffbffefffbffec0000000000,0x400100040013ffbffefffbffec0040010004,4398046773248,0,4398046773248⟩
abbrev hW90 : W := ⟨1023410176,0xfffc0000000000000000000000000000000,0x3c00f003c00f003c00f003c00f003c00f003c0,0xf0fc0000000000000000000000000000000,0x3c0f0fc3c00f003c00f003c00f003c00f003c0,16777216,0,16777216⟩
abbrev hW91 : W := ⟨65498251264,0x3fff00000000000000000000000000000000000,0x3c00f003c00f003c00f003c00f003c00f003c00,0x3ff00000000000000000000000000000000000,0x3fff003c00f003c00f003c00f003c00f003c00,1073745920,0,1073745920⟩
abbrev hW92 : W := ⟨4363141376,0x3fff000000000000000003fff00000000000000,0x8902240890224089022408902240890224089,0x3f76000000000000000003f7600000000000000,0x3f76022408902240890227f7602240890224089,1073741824,0,1073741824⟩
abbrev hW93 : W := ⟨8726282752,0xfffc000000000000000000000000fffc000,0x81420508142050814205081420508142050814,0xdfac000000000000000000000000dfac000,0x814dfac814205081420508142050814dfac814,0,0,0⟩
abbrev hW94 : W := ⟨17452565504,0x3fff0000000fffc00000000000000000,0x110244091024409102440910244091024409102,0x2efd0000000bbf400000000000000000,0x1102440aefd4409102bbf510244091024409102,69793222720,0,69793222720⟩
abbrev hW95 : W := ⟨34905131008,0x3fff00000000003fff0000000,0x222088822208882220888222088822208882220,0x1ddf00000000001ddf0000000,0x222088822208881ddf88822208881ddf8882220,4466766254144,0,4466766254144⟩
abbrev hS115 : St := ⟨0,151906022463584,[hW88,hW89,hW90,hW91,hW92,hW93,hW94,hW95]⟩
abbrev hR75 : List St := [hS115]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC75 : (singleStarts drt161x2).all hR75.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE234 : hR75 = [hS115] := by decide +kernel
abbrev hK235 := shardKids drt161x2 10 hS115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL236 : (hK235.take 1).all (shardEval drt161x2 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL237 : ((hK235.drop 1).take 3).all (shardEval drt161x2 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL238 : ((hK235.drop 4).take 2).all (shardEval drt161x2 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL239 : ((hK235.drop 6).take 1).all (shardEval drt161x2 10) = true := by decide +kernel
abbrev hW96 : W := ⟨1024,0,0x200080020008002000800200080020008002,0,0x200080020008002000800200080020008002,4467839733824,0,4467839733824⟩
abbrev hS116 : St := ⟨1024,143040136218656,[hW96,hW88,hW89,hW90,hW91,hW92,hW93,hW95]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE241 : ((hK235.drop 7).take 1) = [hS116] := by decide +kernel
abbrev hK242 := shardKids drt161x2 9 hS116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL243 : (hK242.take 8).all (shardEval drt161x2 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL244 : (hK242.drop 8).all (shardEval drt161x2 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN245 : shardGoal drt161x2 hS116 = true := by decide +kernel
lemma hL240 : ((hK235.drop 7).take 1).all (shardEval drt161x2 10) = true := by rw [hE241]; exact shardStep drt161x2 7 hS116 hN245 (all_first hK242 (shardEval drt161x2 9) 8 hL243 hL244)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL246 : ((hK235.drop 8).take 2).all (shardEval drt161x2 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL247 : ((hK235.drop 10).take 1).all (shardEval drt161x2 10) = true := by decide +kernel
abbrev hW97 : W := ⟨17452749824,0x3fff0003fffffffffffffc0000000000,0x110644191064419106441910644191064419106,0x2ef90002ef9bbe6ef9bbe40000000000,0x1106441aef9441aef9bbe6ef9bbe51064419106,0,0,0⟩
abbrev hS117 : St := ⟨17452749824,151906022463584,[hW97,hW88,hW90,hW91,hW92,hW93,hW95]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE249 : ((hK235.drop 11).take 1) = [hS117] := by decide +kernel
abbrev hK250 := shardKids drt161x2 9 hS117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL251 : (hK250.take 19).all (shardEval drt161x2 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL252 : (hK250.drop 19).all (shardEval drt161x2 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN253 : shardGoal drt161x2 hS117 = true := by decide +kernel
lemma hL248 : ((hK235.drop 11).take 1).all (shardEval drt161x2 10) = true := by rw [hE249]; exact shardStep drt161x2 7 hS117 hN253 (all_first hK250 (shardEval drt161x2 9) 19 hL251 hL252)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL254 : ((hK235.drop 12).take 2).all (shardEval drt161x2 10) = true := by decide +kernel
abbrev hW98 : W := ⟨5319442688,0x3ffffffc00000000000003fff00000000000000,0x3c90f243c90f243c90f243c90f243c90f243c9,0x3c36f0d800000000000003c3600000000000000,0x3c36f0d83c90f243c90f27c360f243c90f243c9,0,0,0⟩
abbrev hS118 : St := ⟨5319442688,151906022463584,[hW98,hW88,hW89,hW91,hW93,hW94,hW95]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE256 : ((hK235.drop 14).take 1) = [hS118] := by decide +kernel
abbrev hK257 := shardKids drt161x2 9 hS118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL258 : (hK257.take 11).all (shardEval drt161x2 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL259 : ((hK257.drop 11).take 11).all (shardEval drt161x2 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL260 : (hK257.drop 22).all (shardEval drt161x2 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN261 : shardGoal drt161x2 hS118 = true := by decide +kernel
lemma hL255 : ((hK235.drop 14).take 1).all (shardEval drt161x2 10) = true := by rw [hE256]; exact shardStep drt161x2 7 hS118 hN261 (all_first hK257 (shardEval drt161x2 9) 11 hL258 (all_next hK257 (shardEval drt161x2 9) 11 11 hL259 hL260))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL262 : ((hK235.drop 15).take 1).all (shardEval drt161x2 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL263 : ((hK235.drop 16).take 1).all (shardEval drt161x2 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL264 : ((hK235.drop 17).take 6).all (shardEval drt161x2 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL265 : ((hK235.drop 23).take 3).all (shardEval drt161x2 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL266 : ((hK235.drop 26).take 4).all (shardEval drt161x2 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL267 : ((hK235.drop 30).take 3).all (shardEval drt161x2 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL268 : (hK235.drop 33).all (shardEval drt161x2 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN269 : shardGoal drt161x2 hS115 = true := by decide +kernel
lemma hL233 : hR75.all (shardEval drt161x2 11) = true := by rw [hE234]; exact shardStep drt161x2 8 hS115 hN269 (all_first hK235 (shardEval drt161x2 10) 1 hL236 (all_next hK235 (shardEval drt161x2 10) 1 3 hL237 (all_next hK235 (shardEval drt161x2 10) 4 2 hL238 (all_next hK235 (shardEval drt161x2 10) 6 1 hL239 (all_next hK235 (shardEval drt161x2 10) 7 1 hL240 (all_next hK235 (shardEval drt161x2 10) 8 2 hL246 (all_next hK235 (shardEval drt161x2 10) 10 1 hL247 (all_next hK235 (shardEval drt161x2 10) 11 1 hL248 (all_next hK235 (shardEval drt161x2 10) 12 2 hL254 (all_next hK235 (shardEval drt161x2 10) 14 1 hL255 (all_next hK235 (shardEval drt161x2 10) 15 1 hL262 (all_next hK235 (shardEval drt161x2 10) 16 1 hL263 (all_next hK235 (shardEval drt161x2 10) 17 6 hL264 (all_next hK235 (shardEval drt161x2 10) 23 3 hL265 (all_next hK235 (shardEval drt161x2 10) 26 4 hL266 (all_next hK235 (shardEval drt161x2 10) 30 3 hL267 hL268))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt161x2 : RootFree 66537905984 st161x2 11 st161x2 := shardSingle (d := drt161x2) (R := hR75) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t151) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t75) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t36) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t132) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t156) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t44) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t55) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t111) (ball_nil))))))))) (by decide +kernel) hC75 hL233
abbrev st161x3 : List Nat := [3904,15990784,1023410176,65498251264,4363141376,8726282752,17452565504,34905131008]
abbrev drt161x3 : SearchData := ⟨14176801600,4429206080,9747595520,68719476735,8521760,9578658,8,[(218157888,6),(13958697792,6),(14176800768,6),(54080,4)],st161x3⟩
abbrev hW99 : W := ⟨832,4095,1090785345,4030,1090789310,4096,0,4096⟩
abbrev hW100 : W := ⟨218103808,1056964608,13089424140,855638016,13743735564,262208,0,262208⟩
abbrev hW101 : W := ⟨13958643712,67645734912,52357696560,16106127360,16924216368,262145,0,262145⟩
abbrev hW102 : W := ⟨4362092800,67662249984,9817068105,57996214272,58147246665,0,0,0⟩
abbrev hW103 : W := ⟨8724185600,1056968640,37086701730,486541120,37002815330,0,0,0⟩
abbrev hS119 : St := ⟨0,9050209,[hW99,hW100,hW101,hW102,hW103]⟩
abbrev hR76 : List St := [hS119]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC76 : (plainStarts drt161x3).all hR76.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE271 : hR76 = [hS119] := by decide +kernel
abbrev hK272 := shardKids drt161x3 7 hS119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL273 : (hK272.take 17).all (shardEval drt161x3 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL274 : (hK272.drop 17).all (shardEval drt161x3 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN275 : shardGoal drt161x3 hS119 = true := by decide +kernel
lemma hL270 : hR76.all (shardEval drt161x3 8) = true := by rw [hE271]; exact shardStep drt161x3 5 hS119 hN275 (all_first hK272 (shardEval drt161x3 7) 17 hL273 hL274)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yrt161x3 : SubRefuteFrom 14176801600 st161x3 8 := shardPlain (d := drt161x3) (R := hR76) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t35) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t52) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t55) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t2) (ball_nil))))) (by decide +kernel) hC76 hL270
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt161x3 : RootFree 66537905984 st161x3 11 st161x3 := restrictRoot (D := 14176801600) (q := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) yrt161x3
abbrev st161x4 : List Nat := [249856,15990784,1023410176,65498251264,4363141376,8726282752,17452565504,34905131008]
abbrev drt161x4 : SearchData := ⟨31632774976,4433728064,27199046912,(Nat.lor (Nat.shiftLeft 0x7fffffffff 60) 0xfffffffffffffff),(Nat.lor (Nat.shiftLeft 0x20820 60) 0x820820820820820),(Nat.lor (Nat.shiftLeft 0x238e4 60) 0x924924924861862),10,[(14176801600,8),(31625172800,9),(494262080,9),(31632656192,9),(218157888,6),(419534400,6),(425985600,6),(13958697792,6),(13962052416,6),(14176748352,6),(22554084672,6),(221565760,7),(13962105664,7)],st161x4⟩
abbrev hW104 : W := ⟨118784,0x7fffffffc00000,0x40080100200400801002004,0x7fbff7fec00000,0x4008010027fbff7fec02004,0x1041001000040000,0,0x1041001000040000⟩
abbrev hW105 : W := ⟨7602176,0x1fffff80000000000000,0x180300600c0180300600c018,0x1f9ff380000000000000,0x18031f9ff38180300600c018,0x40040041000041,0,0x40040041000041⟩
abbrev hW106 : W := ⟨486539264,0xffe0000000000000000000,0xe01c0380700e01c0380700e0,0xe3e0000000000000000000,0xe0e3e380700e01c0380700e0,0x1001001040000000000,0,0x1001001040000000000⟩
abbrev hW107 : W := ⟨31138512896,0x7ff0000000000000000000000,0x700e01c0380700e01c0380700,0xff0000000000000000000000,0xffe01c0380700e01c0380700,0x40000001041001000,0,0x40000001041001000⟩
abbrev hW108 : W := ⟨4363141376,0x7ff00000000000ffe00000000,0x490921242484909212424849,0x7b600000000000f6c00000000,0x7b609212424849f6c12424849,69793218560,0,69793218560⟩
abbrev hW109 : W := ⟨8726282752,0xffe00000000000003ff800,0x2144288510a2144288510a214,0xbd600000000000002f5800,0x214bd68510a214428852f5a14,0x1000000000000000,0,0x1000000000000000⟩
abbrev hW110 : W := ⟨17452565504,0x1ffc007ff00000000000,0x48290520a4148290520a41482,0xdf40037d00000000000,0x482904df64137d90520a41482,0x1040041040001000001,0,0x1040041040001000001⟩
abbrev hS120 : St := ⟨0,0x21861861861861820820,[hW104,hW105,hW106,hW107,hW108,hW109,hW110]⟩
abbrev hR77 : List St := [hS120]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC77 : (plainStarts drt161x4).all hR77.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE277 : hR77 = [hS120] := by decide +kernel
abbrev hK278 := shardKids drt161x4 9 hS120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL279 : (hK278.take 11).all (shardEval drt161x4 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL280 : (hK278.drop 11).all (shardEval drt161x4 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN281 : shardGoal drt161x4 hS120 = true := by decide +kernel
lemma hL276 : hR77.all (shardEval drt161x4 10) = true := by rw [hE277]; exact shardStep drt161x4 7 hS120 hN281 (all_first hK278 (shardEval drt161x4 9) 11 hL279 hL280)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yrt161x4 : SubRefuteFrom 31632774976 st161x4 10 := shardPlain (d := drt161x4) (R := hR77) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t75) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t137) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t127) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t132) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t35) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t38) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t40) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t52) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t53) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t54) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t57) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t83) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t100) (ball_nil)))))))))))))) (by decide +kernel) hC77 hL276
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt161x4 : RootFree 66537905984 st161x4 11 st161x4 := restrictRoot (D := 31632774976) (q := 10) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) yrt161x4
abbrev st161x5 : List Nat := [3904,249856,15990784,1023410176,65498251264,4363141376,8726282752,17452565504,34905131008]
abbrev drt161x5 : SearchData := ⟨66537905984,4433861184,62104044800,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffffffff 60) 0xfffffffffffffff) 60) 0xfffffffffffffff),142971416741920,165310632712416,11,[(65447120640,11),(14176801600,8),(221564928,6),(31632656192,9),(65514495808,10),(698781696,6),(14176800768,6),(31632654336,6)],st161x5⟩
abbrev hW111 : W := ⟨15990784,0x3ffffffc000000000000000000000000,0x3800e003800e003800e003800e003800e0038,0x3fc7ff1c000000000000000000000000,0x3800e3fc7ff1c03800e003800e003800e0038,68719476800,0,68719476800⟩
abbrev hS121 : St := ⟨0,151837302986784,[hW88,hW89,hW111,hW90,hW91,hW92,hW93,hW94,hW95]⟩
abbrev hR78 : List St := [hS121]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC78 : (singleStarts drt161x5).all hR78.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE283 : hR78 = [hS121] := by decide +kernel
abbrev hK284 := shardKids drt161x5 10 hS121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL285 : (hK284.take 7).all (shardEval drt161x5 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL286 : ((hK284.drop 7).take 3).all (shardEval drt161x5 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL287 : ((hK284.drop 10).take 5).all (shardEval drt161x5 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL288 : ((hK284.drop 15).take 5).all (shardEval drt161x5 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL289 : ((hK284.drop 20).take 2).all (shardEval drt161x5 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL290 : ((hK284.drop 22).take 2).all (shardEval drt161x5 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL291 : ((hK284.drop 24).take 1).all (shardEval drt161x5 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL292 : ((hK284.drop 25).take 3).all (shardEval drt161x5 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL293 : ((hK284.drop 28).take 10).all (shardEval drt161x5 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL294 : (hK284.drop 38).all (shardEval drt161x5 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN295 : shardGoal drt161x5 hS121 = true := by decide +kernel
lemma hL282 : hR78.all (shardEval drt161x5 11) = true := by rw [hE283]; exact shardStep drt161x5 8 hS121 hN295 (all_first hK284 (shardEval drt161x5 10) 7 hL285 (all_next hK284 (shardEval drt161x5 10) 7 3 hL286 (all_next hK284 (shardEval drt161x5 10) 10 5 hL287 (all_next hK284 (shardEval drt161x5 10) 15 5 hL288 (all_next hK284 (shardEval drt161x5 10) 20 2 hL289 (all_next hK284 (shardEval drt161x5 10) 22 2 hL290 (all_next hK284 (shardEval drt161x5 10) 24 1 hL291 (all_next hK284 (shardEval drt161x5 10) 25 3 hL292 (all_next hK284 (shardEval drt161x5 10) 28 10 hL293 hL294)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt161x5 : RootFree 66537905984 st161x5 11 st161x5 := shardSingle (d := drt161x5) (R := hR78) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t151) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t75) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t36) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t132) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t156) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t44) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t55) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t111) (ball_nil))))))))) (by decide +kernel) hC78 hL282
abbrev Rt161 : List (List Nat) := [st161x0,st161x1,st161x2,st161x3,st161x4,st161x5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t161 : SubRefuteFrom 66537905984 INP_ALL 11 := closeStocks (d := dt161) (R := Rt161) rfl (by decide +kernel) (by decide +kernel) (bc t151 (bc t75 (bc t36 (bc t132 (bc t156 (bc t44 (bc t55 (bc t111 (ball_nil))))))))) (bc rt161x0 (bc rt161x1 (bc rt161x2 (bc rt161x3 (bc rt161x4 (bc rt161x5 (ball_nil)))))))
abbrev dt162 : SearchData := ⟨67628691328,4433595008,63195096320,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffff 60) 0xfffffffffffffff) 60) 0xfffffffffffffff),(Nat.lor (Nat.shiftLeft 0x820 60) 0x820820820820820),(Nat.lor (Nat.shiftLeft 0x965 60) 0x9659658a38a28a0),11,[(65447120640,11),(50164067200,9),(988524160,9),(57996438912,9),(32723437440,8),(67628687360,9),(15267267456,6),(443025024,6),(5858688,6),(32220120960,6),(234939264,6),(57996217728,6)],INP_ALL⟩
abbrev st162x0 : List Nat := [3968,253952,16252928,1040187392,4363141376,8726282752,17452565504,34905131008]
abbrev drt162x0 : SearchData := ⟨23628088704,4299161728,19328926976,262143,0,0,7,[],st162x0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yrt162x0 : SubRefuteFrom 23628088704 st162x0 7 := compactSub (d := drt162x0) (ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt162x0 : RootFree 67628691328 st162x0 11 st162x0 := restrictRoot (D := 23628088704) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) yrt162x0
abbrev st162x1 : List Nat := [3968,253952,16252928,66571993088,4363141376,8726282752,17452565504,34905131008]
abbrev drt162x1 : SearchData := ⟨67628691328,4433595008,63195096320,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffff 60) 0xfffffffffffffff) 60) 0xfffffffffffffff),(Nat.lor (Nat.shiftLeft 0x820 60) 0x820820820820820),(Nat.lor (Nat.shiftLeft 0x965 60) 0x9659658a38a28a0),11,[(65447120640,11),(50164067200,9),(988524160,9),(57996438912,9),(32723437440,8),(67628687360,9),(15267267456,6),(443025024,6),(5858688,6),(32220120960,6),(234939264,6),(57996217728,6)],st162x1⟩
abbrev hW112 : W := ⟨3968,281474976710655,0x300030003000300030003000300030003,281462091612156,0x300030003000300030003fffcfffcfffc,1073741824,0,1073741824⟩
abbrev hW113 : W := ⟨253952,0xffffffffffff000000000000,0xc000c000c000c000c000c000c000c000c,0xfff3fff3fff3000000000000,0xc000c000cfff3fff3fff3000c000c000c,0x40040041001000000,0,0x40040041001000000⟩
abbrev hW114 : W := ⟨16252928,0xffff000000000000000000000000,0xf000f000f000f000f000f000f000f000f0,0xff0f000000000000000000000000,0xf000f0ff0f00f000f000f000f000f000f0,0x1000001000000040,0,0x1000001000000040⟩
abbrev hW115 : W := ⟨66571993088,0xffff00000000000000000000000000000000,0xf000f000f000f000f000f000f000f000f000,0xfff00000000000000000000000000000000,0xffff000f000f000f000f000f000f000f000,0x1001040000001000,0,0x1001040000001000⟩
abbrev hW116 : W := ⟨4363141376,0xffff0000000000000000ffff000000000000,0x22102210221022102210221022102210221,0xfdde0000000000000000fdde000000000000,0xfdde0221022102210221fdde022102210221,4398046515200,0,4398046515200⟩
abbrev hW117 : W := ⟨8726282752,0xffff00000000000000000000ffff0000,0x204820482048204820482048204820482048,0xdfb700000000000000000000dfb70000,0x2048dfb720482048204820482048dfb72048,0x40001000000040000,0,0x40001000000040000⟩
abbrev hW118 : W := ⟨17452565504,0xffff0000ffff0000000000000000,0x440244024402440244024402440244024402,0xbbfd0000bbfd0000000000000000,0x44024402bbfd4402bbfd4402440244024402,0x1000001000000040,0,0x1000001000000040⟩
abbrev hW119 : W := ⟨34905131008,0xffff00000000ffff00000000,0x888088808880888088808880888088808880,0x777f00000000777f00000000,0x888088808880777f88808880777f88808880,0x1041041001000000,0,0x1041041001000000⟩
abbrev hS122 : St := ⟨0,0x8e18e2861861860820,[hW112,hW113,hW114,hW115,hW116,hW117,hW118,hW119]⟩
abbrev hR80 : List St := [hS122]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC80 : (singleStarts drt162x1).all hR80.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE297 : hR80 = [hS122] := by decide +kernel
abbrev hK298 := shardKids drt162x1 10 hS122
abbrev hW120 : W := ⟨257920,0xffffffffffffffffffffffff,0xf000f000f000f000f000f000f000f000f,0xfff0fff0fff0fff0fff0fff0,0xf000f000ffff0fff0fff0fff0fff0fff0,0,0,0⟩
abbrev hS123 : St := ⟨257920,0x8e18e2861821860820,[hW120,hW112,hW114,hW115,hW116,hW117,hW118,hW119]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE300 : (hK298.take 1) = [hS123] := by decide +kernel
abbrev hK301 := shardKids drt162x1 9 hS123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL302 : (hK301.take 9).all (shardEval drt162x1 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL303 : (hK301.drop 9).all (shardEval drt162x1 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN304 : shardGoal drt162x1 hS123 = true := by decide +kernel
lemma hL299 : (hK298.take 1).all (shardEval drt162x1 10) = true := by rw [hE300]; exact shardStep drt162x1 7 hS123 hN304 (all_first hK301 (shardEval drt162x1 9) 9 hL302 hL303)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL305 : ((hK298.drop 1).take 2).all (shardEval drt162x1 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL306 : ((hK298.drop 3).take 3).all (shardEval drt162x1 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL307 : ((hK298.drop 6).take 5).all (shardEval drt162x1 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL308 : ((hK298.drop 11).take 4).all (shardEval drt162x1 10) = true := by decide +kernel
abbrev hW121 : W := ⟨131072,0xffff00000000000000000000,0,0xffff00000000000000000000,0xffff00000000000000000000,0x41041041001000000,0,0x41041041001000000⟩
abbrev hS124 : St := ⟨131072,0x8608a1820860860820,[hW121,hW113,hW112,hW114,hW115,hW116,hW117,hW118]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE310 : ((hK298.drop 15).take 1) = [hS124] := by decide +kernel
abbrev hK311 := shardKids drt162x1 9 hS124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL312 : (hK311.take 13).all (shardEval drt162x1 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL313 : (hK311.drop 13).all (shardEval drt162x1 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN314 : shardGoal drt162x1 hS124 = true := by decide +kernel
lemma hL309 : ((hK298.drop 15).take 1).all (shardEval drt162x1 10) = true := by rw [hE310]; exact shardStep drt162x1 7 hS124 hN314 (all_first hK311 (shardEval drt162x1 9) 13 hL312 hL313)
abbrev hW122 : W := ⟨4378345728,0xffff0000ffff00000000ffff000000000000,0x2f102f102f102f102f102f102f102f102f1,0xfd0e0000fd0e00000000fd0e000000000000,0xfd0e02f1fd0e02f102f1fd0e02f102f102f1,0,0,0⟩
abbrev hS125 : St := ⟨4378345728,0x8e18e2861861860820,[hW122,hW112,hW113,hW115,hW117,hW118,hW119]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE316 : ((hK298.drop 16).take 1) = [hS125] := by decide +kernel
abbrev hK317 := shardKids drt162x1 9 hS125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL318 : (hK317.take 9).all (shardEval drt162x1 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL319 : ((hK317.drop 9).take 2).all (shardEval drt162x1 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL320 : ((hK317.drop 11).take 10).all (shardEval drt162x1 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL321 : (hK317.drop 21).all (shardEval drt162x1 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN322 : shardGoal drt162x1 hS125 = true := by decide +kernel
lemma hL315 : ((hK298.drop 16).take 1).all (shardEval drt162x1 10) = true := by rw [hE316]; exact shardStep drt162x1 7 hS125 hN322 (all_first hK317 (shardEval drt162x1 9) 9 hL318 (all_next hK317 (shardEval drt162x1 9) 9 2 hL319 (all_next hK317 (shardEval drt162x1 9) 11 10 hL320 hL321)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL323 : ((hK298.drop 17).take 5).all (shardEval drt162x1 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL324 : ((hK298.drop 22).take 5).all (shardEval drt162x1 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL325 : (hK298.drop 27).all (shardEval drt162x1 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN326 : shardGoal drt162x1 hS122 = true := by decide +kernel
lemma hL296 : hR80.all (shardEval drt162x1 11) = true := by rw [hE297]; exact shardStep drt162x1 8 hS122 hN326 (all_first hK298 (shardEval drt162x1 10) 1 hL299 (all_next hK298 (shardEval drt162x1 10) 1 2 hL305 (all_next hK298 (shardEval drt162x1 10) 3 3 hL306 (all_next hK298 (shardEval drt162x1 10) 6 5 hL307 (all_next hK298 (shardEval drt162x1 10) 11 4 hL308 (all_next hK298 (shardEval drt162x1 10) 15 1 hL309 (all_next hK298 (shardEval drt162x1 10) 16 1 hL315 (all_next hK298 (shardEval drt162x1 10) 17 5 hL323 (all_next hK298 (shardEval drt162x1 10) 22 5 hL324 hL325)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt162x1 : RootFree 67628691328 st162x1 11 st162x1 := shardSingle (d := drt162x1) (R := hR80) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t151) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t140) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t129) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t133) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t138) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t157) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t56) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t42) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t28) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t112) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t37) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t117) (ball_nil))))))))))))) (by decide +kernel) hC80 hL296
abbrev st162x2 : List Nat := [3968,253952,1040187392,66571993088,4363141376,8726282752,17452565504,34905131008]
abbrev drt162x2 : SearchData := ⟨23628088704,4299161728,19328926976,262143,0,0,7,[],st162x2⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yrt162x2 : SubRefuteFrom 23628088704 st162x2 7 := compactSub (d := drt162x2) (ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt162x2 : RootFree 67628691328 st162x2 11 st162x2 := restrictRoot (D := 23628088704) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) yrt162x2
abbrev st162x3 : List Nat := [3968,16252928,1040187392,66571993088,4363141376,8726282752,17452565504,34905131008]
abbrev drt162x3 : SearchData := ⟨23628178816,4299243648,19328935168,34359738367,(Nat.lor (Nat.shiftLeft 0x20 60) 0x820820820820820),(Nat.lor (Nat.shiftLeft 0x24 60) 0x9249238e49248a2),8,[(5858688,6),(23622411648,6),(91520,4),(4793472,4),(6442475904,4),(23628177408,5),(23628088704,5),(6444048768,4),(19332146304,4),(21480161280,4),(21480162560,4)],st162x3⟩
abbrev hW123 : W := ⟨1408,127,811647363,124,811647484,0x40000040000000,0,0x40000040000000⟩
abbrev hW124 : W := ⟨5767168,266338304,6493178904,216006656,6658853912,16781376,0,16781376⟩
abbrev hW125 : W := ⟨23622320128,34091302912,25972715616,8321499136,8524410976,266241,0,266241⟩
abbrev hW126 : W := ⟨4296032512,34091319168,4599335057,29527914240,29563844369,281474976972800,0,281474976972800⟩
abbrev hW127 : W := ⟨17184130048,268419072,17856241986,128925696,17845674306,4398063288320,0,4398063288320⟩
abbrev hS126 : St := ⟨0,0x248e38e38a28a2861,[hW123,hW124,hW125,hW126,hW127]⟩
abbrev hR82 : List St := [hS126]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC82 : (plainStarts drt162x3).all hR82.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE328 : hR82 = [hS126] := by decide +kernel
abbrev hK329 := shardKids drt162x3 7 hS126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL330 : (hK329.take 28).all (shardEval drt162x3 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL331 : (hK329.drop 28).all (shardEval drt162x3 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN332 : shardGoal drt162x3 hS126 = true := by decide +kernel
lemma hL327 : hR82.all (shardEval drt162x3 8) = true := by rw [hE328]; exact shardStep drt162x3 5 hS126 hN332 (all_first hK329 (shardEval drt162x3 7) 28 hL330 hL331)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yrt162x3 : SubRefuteFrom 23628178816 st162x3 8 := shardPlain (d := drt162x3) (R := hR82) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t28) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t58) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t3) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t6) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t14) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t60) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t59) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t23) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t25) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t16) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t26) (ball_nil)))))))))))) (by decide +kernel) hC82 hL327
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt162x3 : RootFree 67628691328 st162x3 11 st162x3 := restrictRoot (D := 23628178816) (q := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) yrt162x3
abbrev st162x4 : List Nat := [253952,16252928,1040187392,66571993088,4363141376,8726282752,17452565504,34905131008]
abbrev drt162x4 : SearchData := ⟨5858688,4276352,1582336,1048575,2080,2275,7,[(91520,4),(4793472,4)],st162x4⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yrt162x4 : SubRefuteFrom 5858688 st162x4 7 := compactSub (d := drt162x4) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t3) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t6) (ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt162x4 : RootFree 67628691328 st162x4 11 st162x4 := restrictRoot (D := 5858688) (q := 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) yrt162x4
abbrev st162x5 : List Nat := [3968,253952,16252928,1040187392,66571993088,4363141376,8726282752,17452565504,34905131008]
abbrev drt162x5 : SearchData := ⟨23628178816,4299243648,19328935168,34359738367,(Nat.lor (Nat.shiftLeft 0x20 60) 0x820820820820820),(Nat.lor (Nat.shiftLeft 0x24 60) 0x9249239249238a2),8,[(5858688,6),(23622411648,6),(23628088704,5),(91520,4),(4793472,4),(6442475904,4),(23628177408,5),(6444048768,4),(19332146304,4),(21480161280,4),(21480162560,4)],st162x5⟩
abbrev hW128 : W := ⟨1408,127,811647363,124,811647484,0x40001000000000,0,0x40001000000000⟩
abbrev hW129 : W := ⟨90112,2097024,1082196484,2030976,1084161412,4096,0,4096⟩
abbrev hW130 : W := ⟨5767168,266338304,6493178904,216006656,6658853912,1074004032,0,1074004032⟩
abbrev hW131 : W := ⟨4296032512,34091319168,4599335057,29527914240,29563844369,281474993487872,0,281474993487872⟩
abbrev hW132 : W := ⟨17184130048,268419072,17856241986,128925696,17845674306,4399120252928,0,4399120252928⟩
abbrev hS127 : St := ⟨0,0x248e38e28a38e2862,[hW128,hW129,hW130,hW131,hW132]⟩
abbrev hW133 : W := ⟨23622320128,34091302912,25972715616,8321499136,8524410976,17039361,0,17039361⟩
abbrev hS128 : St := ⟨0,0x248e38e28e28e28a1,[hW128,hW129,hW133,hW131,hW132]⟩
abbrev hS129 : St := ⟨0,0x248e38e28a28a3861,[hW128,hW130,hW133,hW131,hW132]⟩
abbrev hS130 : St := ⟨0,0x249238e38a28a2861,[hW129,hW130,hW133,hW131,hW132]⟩
abbrev hS131 : St := ⟨0,0x248e38e28a28a2861,[hW128,hW129,hW130,hW133,hW131,hW132]⟩
abbrev hR84 : List St := [hS127,hS128,hS129,hS130,hS131]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC84 : (plainStarts drt162x5).all hR84.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE334 : (hR84.take 1) = [hS127] := by decide +kernel
abbrev hK335 := shardKids drt162x5 7 hS127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL336 : (hK335.take 31).all (shardEval drt162x5 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL337 : (hK335.drop 31).all (shardEval drt162x5 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN338 : shardGoal drt162x5 hS127 = true := by decide +kernel
lemma hL333 : (hR84.take 1).all (shardEval drt162x5 8) = true := by rw [hE334]; exact shardStep drt162x5 5 hS127 hN338 (all_first hK335 (shardEval drt162x5 7) 31 hL336 hL337)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE340 : ((hR84.drop 1).take 1) = [hS128] := by decide +kernel
abbrev hK341 := shardKids drt162x5 7 hS128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL342 : (hK341.take 31).all (shardEval drt162x5 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL343 : (hK341.drop 31).all (shardEval drt162x5 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN344 : shardGoal drt162x5 hS128 = true := by decide +kernel
lemma hL339 : ((hR84.drop 1).take 1).all (shardEval drt162x5 8) = true := by rw [hE340]; exact shardStep drt162x5 5 hS128 hN344 (all_first hK341 (shardEval drt162x5 7) 31 hL342 hL343)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE346 : ((hR84.drop 2).take 1) = [hS129] := by decide +kernel
abbrev hK347 := shardKids drt162x5 7 hS129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL348 : (hK347.take 28).all (shardEval drt162x5 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL349 : (hK347.drop 28).all (shardEval drt162x5 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN350 : shardGoal drt162x5 hS129 = true := by decide +kernel
lemma hL345 : ((hR84.drop 2).take 1).all (shardEval drt162x5 8) = true := by rw [hE346]; exact shardStep drt162x5 5 hS129 hN350 (all_first hK347 (shardEval drt162x5 7) 28 hL348 hL349)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE352 : ((hR84.drop 3).take 1) = [hS130] := by decide +kernel
abbrev hK353 := shardKids drt162x5 7 hS130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL354 : (hK353.take 14).all (shardEval drt162x5 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL355 : (hK353.drop 14).all (shardEval drt162x5 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN356 : shardGoal drt162x5 hS130 = true := by decide +kernel
lemma hL351 : ((hR84.drop 3).take 1).all (shardEval drt162x5 8) = true := by rw [hE352]; exact shardStep drt162x5 5 hS130 hN356 (all_first hK353 (shardEval drt162x5 7) 14 hL354 hL355)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL357 : (hR84.drop 4).all (shardEval drt162x5 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yrt162x5 : SubRefuteFrom 23628178816 st162x5 8 := shardPlain (d := drt162x5) (R := hR84) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t28) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t58) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t59) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t3) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t6) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t14) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t60) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t23) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t25) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t16) (bc (stockTransfer (B := INP_ALL) (by decide +kernel) t26) (ball_nil)))))))))))) (by decide +kernel) hC84 (all_first hR84 (shardEval drt162x5 8) 1 hL333 (all_next hR84 (shardEval drt162x5 8) 1 1 hL339 (all_next hR84 (shardEval drt162x5 8) 2 1 hL345 (all_next hR84 (shardEval drt162x5 8) 3 1 hL351 hL357))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rt162x5 : RootFree 67628691328 st162x5 11 st162x5 := restrictRoot (D := 23628178816) (q := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) yrt162x5
abbrev Rt162 : List (List Nat) := [st162x0,st162x1,st162x2,st162x3,st162x4,st162x5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t162 : SubRefuteFrom 67628691328 INP_ALL 11 := closeStocks (d := dt162) (R := Rt162) rfl (by decide +kernel) (by decide +kernel) (bc t151 (bc t140 (bc t129 (bc t133 (bc t138 (bc t157 (bc t56 (bc t42 (bc t28 (bc t112 (bc t37 (bc t117 (ball_nil))))))))))))) (bc rt162x0 (bc rt162x1 (bc rt162x2 (bc rt162x3 (bc rt162x4 (bc rt162x5 (ball_nil)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t163 : SubRefuteFrom 67628687422 INP_ALL 9 := transportA (M' := 51266908207) (A' := INP_ALL) [(0,4),(6,10),(12,16),(18,22),(24,28),(30,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) t159
abbrev dt164 : SearchData := ⟨68719476672,4433861312,64285615360,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffff 60) 0xfffffffffffffff) 60) 0xfffffffffffffff) 60) 0xfffffffffffffff),2080,2080,12,[(66537905984,12),(67628691328,12)],INP_ALL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t164 : SubRefuteFrom 68719476672 INP_ALL 12 := compactSub (d := dt164) (bc t161 (bc t162 (ball_nil))) (by decide +kernel)
abbrev dt165 : SearchData := ⟨68719476735,4433861375,64285615360,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffff 60) 0xfffffffffffffff) 60) 0xfffffffffffffff) 60) 0xfffffffffffffff) 60) 0xfffffffffffffff) 60) 0xfffffffffffffff),(Nat.lor (Nat.shiftLeft 0x20820820 60) 0x820820820820820),(Nat.lor (Nat.shiftLeft 0x269a68e2 60) 0x8e69a68e38e3860),13,[(68719476672,13),(65447120700,12),(988524218,10),(57996438966,10),(67628687422,10),(16357848015,10),(15267267470,7),(443025050,7),(7518028231,7),(971480697,10),(59070447095,11),(31632656221,10),(221564941,7),(14176800781,7),(31632654365,7)],INP_ALL⟩
abbrev hW134 : W := ⟨4032,0xffffffffffffffffff000000000000000000000000000,0xc00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c0003,0xffff3fffcffff3fffc000000000000000000000000000,0xc00030000c00030000c00030000c0003ffff3fffcffff3fffc0000c00030000c00030000c0003,0x1041000000000001000000,0,0x1041000000000001000000⟩
abbrev hW135 : W := ⟨258048,0xffffffffffffffffff000000000000000000000000000000000000000000000,0x30000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c00030000c,0xfffcffff3fffcffff3000000000000000000000000000000000000000000000,0x30000c00030000cfffcffff3fffcffff300030000c00030000c00030000c00030000c00030000c,0x1000040001041000000000,0,0x1000040001041000000000⟩
abbrev hW136 : W := ⟨16515072,0xfffffffff000000000000000000000000000000000000000000000000000000000000000,0x3c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c000f0,0xffc3fff0f000000000000000000000000000000000000000000000000000000000000000,0x3c000f0ffc3fff0f003c000f0003c000f0003c000f0003c000f0003c000f0003c000f0003c000f0,0x40000000001040000000,0,0x40000000001040000000⟩
abbrev hW137 : W := ⟨1056964608,0x3ffff000000000000000000000000000000000000000000000000000000000000000000000000,0x7c001f0007c001f0007c001f0007c001f0007c001f0007c001f0007c001f0007c001f0007c001f00,0x3e0ff000000000000000000000000000000000000000000000000000000000000000000000000,0x7c03e0ff07c001f0007c001f0007c001f0007c001f0007c001f0007c001f0007c001f0007c001f00,0x1001000000040000,0,0x1001000000040000⟩
abbrev hW138 : W := ⟨67645734912,0xffffc0000000000000000000000000000000000000000000000000000000000000000000000000000,0xf8003e000f8003e000f8003e000f8003e000f8003e000f8003e000f8003e000f8003e000f8003e000,0x7ffc0000000000000000000000000000000000000000000000000000000000000000000000000000,0x7fffe000f8003e000f8003e000f8003e000f8003e000f8003e000f8003e000f8003e000f8003e000,0x1000040040000001000,0,0x1000040040000001000⟩
abbrev hW139 : W := ⟨1090785345,0x3ffff00000000000003ffff00000000000003ffff00000000000000000000003ffff,0x84002100084002100084002100084002100084002100084002100084002100084002100084002100,0x3deff00000000000003deff00000000000003deff00000000000000000000003deff,0x8400210008403deff08400210008403deff08400210008403deff08400210008400210008403deff,4466783031360,0,4466783031360⟩
abbrev hW140 : W := ⟨4363141380,0xffffc0000000000000000000000ffffc000000000000000000000000000000000003ffff000000000,0x10840421010840421010840421010840421010840421010840421010840421010840421010840421,0xfef780000000000000000000000fef78000000000000000000000000000000000003fbde000000000,0xfef780421010840421010840421fef78042101084042101084042101084042101087fbde010840421,0x40040000001000,0,0x40040000001000⟩
abbrev hW141 : W := ⟨8726282760,0x3ffff00000000000000000000000000000003ffff000000000000000000ffffc0000000000000,0x201208048201208048201208048201208048201208048201208048201208048201208048201208048,0x37fb7000000000000000000000000000000037fb7000000000000000000dfedc0000000000000,0x201237fb7201208048201208048201208048201237fb7201208048201208048dfedc8048201208048,0x1001000000040000,0,0x1001000000040000⟩
abbrev hW142 : W := ⟨17452565520,0xffffc000000003ffff00000000000000000000000000000003ffff000000000000000000,0x420090802420090802420090802420090802420090802420090802420090802420090802420090802,0xbdff4000000002f7fd00000000000000000000000000000002f7fd000000000000000000,0x420090802bdff508024200af7fd4200908024200908024200908024200af7fd420090802420090802,0x41000001001040000000,0,0x41000001001040000000⟩
abbrev hW143 : W := ⟨34905131040,0xffffc0000000000000ffffc0000000000000ffffc0000000000000000000000,0x842021080842021080842021080842021080842021080842021080842021080842021080842021080,0x7bdfc00000000000007bdfc00000000000007bdfc0000000000000000000000,0x8420210808420210807bdfe10808420210807bdfe10808420210807bdfe1080842021080842021080,0x1041040001041040000000,0,0x1041040001041040000000⟩
abbrev hS132 : St := ⟨0,0x238a2860861861821820820,[hW134,hW135,hW136,hW137,hW138,hW139,hW140,hW141,hW142,hW143]⟩
abbrev hW144 : W := ⟨2181570690,0xffffc0000000000000000000000ffffc0000,0x108504214108504214108504214108504214108504214108504214108504214108504214108504214,0xef7ac0000000000000000000000ef7ac0000,0x108504214108504214108504214108504214108504214ef7ac4214108504214108504214ef7ac4214,0x1041040040000000000040,0,0x1041040040000000000040⟩
abbrev hS133 : St := ⟨0,0x228618208218a2822861820,[hW134,hW135,hW136,hW137,hW138,hW144,hW140,hW141,hW142,hW143]⟩
abbrev hR86 : List St := [hS132,hS133]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hC86 : (plainStarts dt165).all hR86.contains = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE359 : (hR86.take 1) = [hS132] := by decide +kernel
abbrev hK360 := shardKids dt165 12 hS132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL361 : (hK360.take 4).all (shardEval dt165 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL362 : ((hK360.drop 4).take 6).all (shardEval dt165 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL363 : (hK360.drop 10).all (shardEval dt165 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN364 : shardGoal dt165 hS132 = true := by decide +kernel
lemma hL358 : (hR86.take 1).all (shardEval dt165 13) = true := by rw [hE359]; exact shardStep dt165 10 hS132 hN364 (all_first hK360 (shardEval dt165 12) 4 hL361 (all_next hK360 (shardEval dt165 12) 4 6 hL362 hL363))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE366 : (hR86.drop 1) = [hS133] := by decide +kernel
abbrev hK367 := shardKids dt165 12 hS133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL368 : (hK367.take 2).all (shardEval dt165 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL369 : ((hK367.drop 2).take 2).all (shardEval dt165 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL370 : ((hK367.drop 4).take 2).all (shardEval dt165 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL371 : ((hK367.drop 6).take 4).all (shardEval dt165 12) = true := by decide +kernel
abbrev hW145 : W := ⟨4363383044,0xffffc0000000000000ffffffffffffffffff00000000000000000000000000000003ffff000000000,0x10b4042d010b4042d010b4042d010b4042d010b4042d010b4042d010b4042d010b4042d010b4042d,0xfef480000000000000fef4bfbd2fef4bfbd200000000000000000000000000000003fbd2000000000,0xfef48042d010b4042dfef4bfbd2fef4bfbd2010b4042d010b4042d010b4042d010b7fbd2010b4042d,4398046511104,0,4398046511104⟩
abbrev hS134 : St := ⟨4363383044,0x228618208218a2822861820,[hW145,hW134,hW136,hW137,hW138,hW144,hW141,hW142,hW143]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 5000 in
lemma hE373 : ((hK367.drop 10).take 1) = [hS134] := by decide +kernel
abbrev hK374 := shardKids dt165 11 hS134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL375 : (hK374.take 6).all (shardEval dt165 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL376 : (hK374.drop 6).all (shardEval dt165 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN377 : shardGoal dt165 hS134 = true := by decide +kernel
lemma hL372 : ((hK367.drop 10).take 1).all (shardEval dt165 12) = true := by rw [hE373]; exact shardStep dt165 9 hS134 hN377 (all_first hK374 (shardEval dt165 11) 6 hL375 hL376)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hL378 : (hK367.drop 11).all (shardEval dt165 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hN379 : shardGoal dt165 hS133 = true := by decide +kernel
lemma hL365 : (hR86.drop 1).all (shardEval dt165 13) = true := by rw [hE366]; exact shardStep dt165 10 hS133 hN379 (all_first hK367 (shardEval dt165 12) 2 hL368 (all_next hK367 (shardEval dt165 12) 2 2 hL369 (all_next hK367 (shardEval dt165 12) 4 2 hL370 (all_next hK367 (shardEval dt165 12) 6 4 hL371 (all_next hK367 (shardEval dt165 12) 10 1 hL372 hL378)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t165 : SubRefuteFrom 68719476735 INP_ALL 13 := shardPlain (d := dt165) (R := hR86) (bc t164 (bc t158 (bc t146 (bc t149 (bc t163 (bc t153 (bc t104 (bc t87 (bc t97 (bc t145 (bc t160 (bc t147 (bc t82 (bc t102 (bc t131 (ball_nil)))))))))))))))) (by decide +kernel) hC86 (all_first hR86 (shardEval dt165 13) 1 hL358 hL365)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma main_refute : SubRefute 68719476735 13 := subRefute_of_all t165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (4433861375 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (4433861375 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125299__k14_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr

end PEqualNP.Outside.V_meta_125299__k14_aux
namespace PEqualNP.Outside.V_meta_125299__k14_aux.Witness

open PEqualNP.CircuitLowerBounds

private def matrixCircuit : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
      ⟨.or, [2, 3]⟩,
      ⟨.or, [13, 8]⟩,
      ⟨.or, [1, 9]⟩,
      ⟨.or, [15, 12]⟩,
      ⟨.or, [15, 7]⟩,
      ⟨.or, [5, 10]⟩,
      ⟨.or, [18, 14]⟩,
      ⟨.and, [19, 17]⟩,
      ⟨.or, [18, 6]⟩,
      ⟨.and, [21, 14]⟩,
      ⟨.or, [22, 16]⟩,
      ⟨.not, [20]⟩,
      ⟨.and, [23, 24]⟩], 25⟩

theorem upper : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4433861375 (6 * i.val + j.val)) C) := by
  refine ⟨matrixCircuit, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp [matrixCircuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel

end PEqualNP.Outside.V_meta_125299__k14_aux.Witness

theorem PEqualNP.Outside.V_meta_125299__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4433861375 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4433861375 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  exact ⟨PEqualNP.Outside.V_meta_125299__k14_aux.Witness.upper, PEqualNP.Outside.V_meta_125299__k14_aux.lower⟩
