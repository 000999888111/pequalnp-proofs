import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125176__k13.Search

def packedWord (words : List Nat) : Nat := words.foldl (fun a b => a <<< 64 ||| b) 0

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
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 20 + K) :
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
def TARGET_FULL : ℕ := 5057401621

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]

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
  Nat.ble K 12 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (min 31 (20 + K))) &&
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
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK12⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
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
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 20 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2.trans (min_le_right _ _)⟩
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
    have hLane := hL_bnd _ hmem
    have h31 : (lanes.getD idx (0, 0)).2 ≤ 31 := (hL_chk _ hmem).2.trans (min_le_left _ _)
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv avM lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    have h31 : (lanes.getD idx (0, 0)).2 ≤ 31 := (hL_chk _ hmem).2.trans (min_le_left _ _)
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
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (5057401621 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

def swapIndex (a b i : Nat) : Nat := if i = a then b else if i = b then a else i

def swapWord (a b x : Nat) : Nat :=
  if x.testBit a = x.testBit b then x else x ^^^ (2^a ||| 2^b)

theorem swapIndex_involutive (a b : Nat) : Function.Involutive (swapIndex a b) := by
  intro i
  by_cases h : a = b
  · subst b; by_cases hi : i = a <;> simp [swapIndex, hi]
  · by_cases hi : i = a
    · subst i; simp [swapIndex, Ne.symm h]
    · by_cases hj : i = b
      · subst i; simp [swapIndex, Ne.symm h]
      · simp [swapIndex, hi, hj]

theorem testBit_swapWord (a b x i : Nat) :
    (swapWord a b x).testBit i = x.testBit (swapIndex a b i) := by
  by_cases h : a = b
  · subst b; by_cases hi : i = a <;> simp [swapIndex, swapWord, hi]
  by_cases hi : i = a
  · subst i
    simp only [swapWord, swapIndex, if_pos rfl]
    split_ifs with he
    · exact he
    · rw [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow, Nat.testBit_two_pow]
      cases h₁ : x.testBit a <;> cases h₂ : x.testBit b <;> simp_all
  · by_cases hj : i = b
    · subst i
      simp only [swapWord, swapIndex, hi, if_false, if_pos rfl]
      split_ifs with he
      · exact he.symm
      · rw [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow, Nat.testBit_two_pow]
        cases h₁ : x.testBit a <;> cases h₂ : x.testBit b <;> simp_all
    · simp only [swapWord, swapIndex, hi, hj, if_false]
      split_ifs
      · rfl
      · rw [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow, Nat.testBit_two_pow]
        simp [Ne.symm hi, Ne.symm hj]

theorem swapWord_involutive (a b : Nat) : Function.Involutive (swapWord a b) := by
  intro x
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_swapWord, testBit_swapWord, swapIndex_involutive a b i]

theorem swapWord_and (a b x y : Nat) :
    swapWord a b (x &&& y) = swapWord a b x &&& swapWord a b y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_swapWord, Nat.testBit_land]

theorem swapWord_or (a b x y : Nat) :
    swapWord a b (x ||| y) = swapWord a b x ||| swapWord a b y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_swapWord, Nat.testBit_lor]

theorem swapWord_xor (a b x y : Nat) :
    swapWord a b (x ^^^ y) = swapWord a b x ^^^ swapWord a b y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_swapWord, Nat.testBit_xor]

def rearrange (ss : List (Nat × Nat)) (x : Nat) : Nat :=
  ss.foldl (fun w ab => swapWord ab.1 ab.2 w) x

theorem rearrange_injective (ss : List (Nat × Nat)) : Function.Injective (rearrange ss) := by
  induction ss with
  | nil => exact fun _ _ h => h
  | cons ab ss ih =>
    intro x y he
    change rearrange ss (swapWord ab.1 ab.2 x) = rearrange ss (swapWord ab.1 ab.2 y) at he
    exact (swapWord_involutive ab.1 ab.2).injective (ih he)

theorem rearrange_zero (ss : List (Nat × Nat)) : rearrange ss 0 = 0 := by
  induction ss with
  | nil => rfl
  | cons ab ss ih =>
    change rearrange ss (swapWord ab.1 ab.2 0) = 0
    simpa [swapWord] using ih

theorem rearrange_and (ss : List (Nat × Nat)) (x y : Nat) :
    rearrange ss (x &&& y) = rearrange ss x &&& rearrange ss y := by
  induction ss generalizing x y with
  | nil => rfl
  | cons ab ss ih =>
    change rearrange ss (swapWord ab.1 ab.2 (x &&& y)) = _
    rw [swapWord_and, ih]
    rfl

theorem rearrange_or (ss : List (Nat × Nat)) (x y : Nat) :
    rearrange ss (x ||| y) = rearrange ss x ||| rearrange ss y := by
  induction ss generalizing x y with
  | nil => rfl
  | cons ab ss ih =>
    change rearrange ss (swapWord ab.1 ab.2 (x ||| y)) = _
    rw [swapWord_or, ih]
    rfl

theorem rearrange_xor (ss : List (Nat × Nat)) (x y : Nat) :
    rearrange ss (x ^^^ y) = rearrange ss x ^^^ rearrange ss y := by
  induction ss generalizing x y with
  | nil => rfl
  | cons ab ss ih =>
    change rearrange ss (swapWord ab.1 ab.2 (x ^^^ y)) = _
    rw [swapWord_xor, ih]
    rfl

theorem rearrange_bopM (ss : List (Nat × Nat)) {M N x y z : Nat}
    (hm : rearrange ss M = N) (h : z ∈ bopM M x y) :
    rearrange ss z ∈ bopM N (rearrange ss x) (rearrange ss y) := by
  have hinj := rearrange_injective ss
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  refine ⟨?_, ?_, ?_⟩
  · rcases h.1 with h' | h'
    · left; rw [h', rearrange_and]
    · right; rw [h', rearrange_or]
  · intro hn
    exact h.2.1 (hinj (hn.trans (rearrange_zero ss).symm))
  · intro hn
    exact h.2.2 (hinj (hn.trans hm.symm))

theorem rearrange_uopM (ss : List (Nat × Nat)) {M N x z : Nat}
    (hm : rearrange ss M = N) (h : z ∈ uopM M x) :
    rearrange ss z ∈ uopM N (rearrange ss x) := by
  have hinj := rearrange_injective ss
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at h ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [h.1, rearrange_xor, hm]
  · intro hn
    exact h.2.1 (hinj (hn.trans (rearrange_zero ss).symm))
  · intro hn
    exact h.2.2 (hinj (hn.trans hm.symm))

theorem rearrange_build (ss : List (Nat × Nat)) {M N t k : Nat} {av : Finset Nat}
    (hm : rearrange ss M = N) (h : build (bopM M) (uopM M) t k av) :
    build (bopM N) (uopM N) (rearrange ss t) k (av.image (rearrange ss)) := by
  have hinj := rearrange_injective ss
  induction k generalizing av with
  | zero =>
    exact Finset.mem_image_of_mem (rearrange ss) h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · refine Or.inr (Or.inl ⟨rearrange ss a, Finset.mem_image_of_mem _ ha,
        rearrange ss b, Finset.mem_image_of_mem _ hb, hinj.ne hab,
        rearrange ss z, rearrange_bopM ss hm hz, ?_⟩)
      simpa only [Finset.image_insert] using ih tail
    · refine Or.inr (Or.inr ⟨rearrange ss a, Finset.mem_image_of_mem _ ha,
        rearrange ss z, rearrange_uopM ss hm hz, ?_⟩)
      simpa only [Finset.image_insert] using ih tail

theorem transferSubRefute (ss : List (Nat × Nat)) {M N k r : Nat}
    (hm : rearrange ss M = N)
    (ht : rearrange ss (TARGET_FULL &&& M) = TARGET_FULL &&& N)
    (ha : (avM M).image (rearrange ss) = avM N)
    (hk : k ≤ r) (h : SubRefute N r) : SubRefute M k := by
  intro b
  have b' := rearrange_build ss hm b
  rw [ht, ha] at b'
  exact h (build_mono b' hk)

def inpw_0 : List W := [⟨11,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨45056,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨2883584,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨266241,0x3ff,0x42108,0x2f7,0x422f7,0,0,0⟩,⟨532482,0x0,0xad6b5,0x0,0xad6b5,0,0,0⟩,⟨2129928,0xffc00,0x10842,0xef400,0xef442,0,0,0⟩]

abbrev fn_0 (k : ℕ) (s : St) : Bool := !noptF 2928651 2134017 794634 0xfffff 0 k s.ls s.pz s.ws

abbrev rs_0 : List St := (inpw_0.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

def inpw_1 : List W := [⟨25,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨1600,0xf00,0x66666,0x900,0x66966,0,0,0⟩,⟨6553600,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨262209,0xf,0xaaaaa,0x5,0xaaaa5,0,0,0⟩,⟨2097672,0xff00,0x11111,0xee00,0x1ee11,0,0,0⟩,⟨4195344,0xf00f0,0x44444,0xb00b0,0xb44b4,0,0,0⟩]

abbrev fn_1 (k : ℕ) (s : St) : Bool := !noptF 6555225 6291985 263240 0xfffff 0 k s.ls s.pz s.ws

abbrev rs_1 : List St := (inpw_1.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

def inpw_4 : List W := [⟨25,0x3f,0x9249,0x36,0x9276,0,0,0⟩,⟨6553600,0xfc0,0x12492,0xb40,0x12b52,0,0,0⟩,⟨419430400,0x3f000,0x24924,0x1b000,0x1b924,0,0,0⟩,⟨17039361,0x7007,0x12492,0x5005,0x15495,0,0,0⟩,⟨136314888,0x381c0,0x9249,0x30180,0x31389,0,0,0⟩,⟨272629776,0xe38,0x24924,0x618,0x2471c,0,0,0⟩]

abbrev fn_4 (k : ℕ) (s : St) : Bool := !noptF 425984025 157286417 268697608 0x3ffff 0 k s.ls s.pz s.ws

abbrev rs_4 : List St := (inpw_4.sublists.filter (okRoot 0x3ffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)

def inpw_9 : List W := [⟨25,0xff,0x11111111,0xee,0x111111ee,0,0,0⟩,⟨1600,0xf00,0x66666666,0x900,0x66666966,0,0,0⟩,⟨102400,0xfff000,0x0,0xfff000,0xfff000,1,0,1⟩,⟨6553600,0xff000000,0x88888888,0x77000000,0x77888888,0,0,0⟩,⟨266305,0xf00f,0xaaaaaaaa,0x5005,0xaaaa5aa5,0,0,0⟩,⟨2130440,0xf0f0f00,0x11111111,0xe0e0e00,0x1e1e1e11,0,0,0⟩,⟨4260880,0xf0f000f0,0x44444444,0xb0b000b0,0xb4b444b4,0,0,0⟩]

abbrev fn_9 (k : ℕ) (s : St) : Bool := !noptF 6657625 6394385 263240 0xffffffff 32 k s.ls s.pz s.ws

abbrev rs_9 : List St := (inpw_9.sublists.filter (okRoot 0xffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

def inpw_11 : List W := [⟨27,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,⟨7077888,0xfff000,0x30c30c30c,0xcf3000,0x30ccf330c,0,0,0⟩,⟨452984832,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨17039361,0x3f00003f,0x104104104,0x3b00003b,0x13b10413b,0,0,0⟩,⟨34078722,0x0,0x659659659,0x0,0x659659659,1,0,1⟩,⟨136314888,0xfc003f000,0x82082082,0xf4003d000,0xf420bd082,0,0,0⟩,⟨272629776,0xfc0fc0,0x820820820,0x7c07c0,0x8207e07e0,0,0,0⟩]

abbrev fn_11 (k : ℕ) (s : St) : Bool := !noptF 460062747 157286417 302776330 0xfffffffff 32 k s.ls s.pz s.ws

abbrev rs_11 : List St := (inpw_11.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

def inpw_13 : List W := [⟨41,0x1f,0xc6318c63,0x1c,0xc6318c7c,0,0,0⟩,⟨167936,0x7fe0,0x108421084,0x6f60,0x108426f64,0,0,0⟩,⟨10747904,0xf8000,0x6318c6318,0x38000,0x63183e318,0,0,0⟩,⟨687865856,0x7fff00000,0x0,0x7fff00000,0x7fff00000,1,0,1⟩,⟨17043457,0x1f003ff,0x210842108,0x17002f7,0x2117422f7,0,0,0⟩,⟨136347656,0x3e0ffc00,0x42108421,0x3c0f7800,0x7c1f7821,0,0,0⟩,⟨545390624,0x7c0000000,0x5ad6b5ad6,0x240000000,0x26d6b5ad6,0,0,0⟩]

abbrev fn_13 (k : ℕ) (s : St) : Bool := !noptF 698781737 689999873 8781864 0x7ffffffff 32 k s.ls s.pz s.ws

abbrev rs_13 : List St := (inpw_13.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

def inpw_14 : List W := [⟨51,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0,0,0⟩,⟨13369344,0x1fc000,0x1c3870e1c,0x18c000,0x1c398ce1c,0,0,0⟩,⟨855638016,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨17039361,0xfe0007f,0x40810204,0xf60007b,0x4f61027b,0,0,0⟩,⟨34078722,0x0,0x2952a54a9,0x0,0x2952a54a9,1,0,1⟩,⟨272629776,0x1fff80,0x408102040,0xfdf80,0x4080fdfc0,0,0,0⟩,⟨545259552,0x7f0000000,0x122448912,0x6d0000000,0x6d2448912,0,0,0⟩]

abbrev fn_14 (k : ℕ) (s : St) : Bool := !noptF 869007411 557842449 311164962 0x7ffffffff 32 k s.ls s.pz s.ws

abbrev rs_14 : List St := (inpw_14.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

def inpw_18 : List W := [⟨57,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0,0,0⟩,⟨14942208,0xffc00,0x318c6318c,0x9cc00,0x318c9cd8c,0,0,0⟩,⟨956301312,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0,0,0⟩,⟨17039361,0x1f0001f,0x108421084,0x1b0001b,0x109b2109b,0,0,0⟩,⟨136314888,0x3e007c00,0x42108421,0x3c007800,0x7c10f821,0,0,0⟩,⟨272629776,0xf83e0,0x421084210,0x781e0,0x42107c1f0,0,0,0⟩,⟨545259552,0x7c0000000,0x294a5294a,0x540000000,0x554a5294a,1,0,1⟩]

abbrev fn_18 (k : ℕ) (s : St) : Bool := !noptF 971243577 694157329 277086248 0x7ffffffff 32 k s.ls s.pz s.ws

abbrev rs_18 : List St := (inpw_18.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

def inpw_27 : List W := [⟨59,0xffff,0x7070707070707,0xf8f8,0x707070707f8f8,0,0,0⟩,⟨241664,0xffffff0000,0x18181818181818,0xe7e7e70000,0x1818e7e7e71818,0,0,0⟩,⟨15466496,0xffff0000000000,0xe0e0e0e0e0e0e0,0x1f1f0000000000,0x1f1fe0e0e0e0e0,0,0,0⟩,⟨266241,0xff00ff,0x20202020202020,0xdf00df,0x20202020df20df,0,0,0⟩,⟨532482,0x0,0x49494949494949,0x0,0x49494949494949,0,0,0⟩,⟨2129928,0xff00ff000000,0x2020202020202,0xfd00fd000000,0x2fd02fd020202,0,0,0⟩,⟨4259856,0xff00ff0000ff00,0x0,0xff00ff0000ff00,0xff00ff0000ff00,1,0,1⟩,⟨8519712,0x0,0x94949494949494,0x0,0x94949494949494,1,0,1⟩]

abbrev fn_27 (k : ℕ) (s : St) : Bool := !noptF 15708219 6393873 9314346 0xffffffffffffff 32 k s.ls s.pz s.ws

abbrev rs_27 : List St := (inpw_27.sublists.filter (okRoot 0xffffffffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

def inpw_28 : List W := [⟨61,0x1fffff,0x60c183060c183,0x1f3e7c,0x60c18307f3e7c,0,0,0⟩,⟨3904,0x7ffe00000,0x3870e1c3870e1c,0x63c600000,0x3870e63c670e1c,0,0,0⟩,⟨15990784,0xfffff800000000,0xc183060c183060,0x3e7cf800000000,0x3e7cfe0c183060,0,0,0⟩,⟨262209,0x7f,0x48912244891224,0x5b,0x4891224489125b,0,0,0⟩,⟨1048836,0x3f80fe03f80,0x0,0x3f80fe03f80,0x3f80fe03f80,0,0,0⟩,⟨2097672,0x1fc07f0000000,0x2040810204081,0x1f807e0000000,0x3f80fe0204081,0,0,0⟩,⟨4195344,0xfe0000001fc000,0x10204081020408,0xee0000001dc000,0xee2040811dc408,0,0,0⟩,⟨8390688,0x0,0xa54a952a54a952,0x0,0xa54a952a54a952,1,0,1⟩]

abbrev fn_28 (k : ℕ) (s : St) : Bool := !noptF 15994749 7340821 8653928 0xffffffffffffff 32 k s.ls s.pz s.ws

abbrev rs_28 : List St := (inpw_28.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

def inpw_29 : List W := [⟨25,0x3ff,0x210842108421,0x3de,0x2108421087de,0,0,0⟩,⟨1600,0x7c00,0xc6318c6318c6,0x6400,0xc6318c6364c6,0,0,0⟩,⟨102400,0x3fff8000,0x0,0x3fff8000,0x3fff8000,0,0,0⟩,⟨6553600,0xffc0000000,0x1084210842108,0xbdc0000000,0x108bdd0842108,0,0,0⟩,⟨419430400,0x3ff0000000000,0x2108421084210,0x1ef0000000000,0x1ef8421084210,1,0,1⟩,⟨17043521,0x1f00000f801f,0x14a5294a5294a,0x1500000a8015,0x1555294aaa955,0,0,0⟩,⟨136348168,0x3e007c1f07c00,0x210842108421,0x3c00781e07800,0x3c10f83e0f821,0,0,0⟩,⟨272696336,0xf83e0003e0,0x294a5294a5294,0x5816000160,0x2945d174a5174,0,0,0⟩]

abbrev fn_29 (k : ℕ) (s : St) : Bool := !noptF 426088025 157389329 268698696 0x3ffffffffffff 32 k s.ls s.pz s.ws

abbrev rs_29 : List St := (inpw_29.sublists.filter (okRoot 0x3ffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

def inpw_31 : List W := [⟨59,0xffff,0x7070707070707,0xf8f8,0x707070707f8f8,0,0,0⟩,⟨15466496,0xffff0000,0x38383838383838,0xc7c70000,0x383838c7c73838,0,0,0⟩,⟨989855744,0xffffff00000000,0xc0c0c0c0c0c0c0,0x3f3f3f00000000,0x3f3f3fc0c0c0c0,0,0,0⟩,⟨17039361,0xff000000ff,0x8080808080808,0xf7000000f7,0x808f7080808f7,0,0,0⟩,⟨34078722,0x0,0x51515151515151,0x0,0x51515151515151,0,0,0⟩,⟨136314888,0xff0000ff0000,0x2020202020202,0xfd0000fd0000,0x2fd0202fd0202,0,0,0⟩,⟨272629776,0xff00ff00,0x80808080808080,0x7f007f00,0x8080807f807f80,0,0,0⟩,⟨545259552,0xff000000000000,0x24242424242424,0xdb000000000000,0xdb242424242424,1,0,1⟩]

abbrev fn_31 (k : ℕ) (s : St) : Bool := !noptF 1005322299 694157329 311164970 0xffffffffffffff 32 k s.ls s.pz s.ws

abbrev rs_31 : List St := (inpw_31.sublists.filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

def inpw_33 : List W := [⟨61,0x3ffff,0x30c30c30c30c3,0x3cf3c,0x30c30c30fcf3c,0,0,0⟩,⟨3904,0x3ffc0000,0x1c71c71c71c71c,0x238c0000,0x1c71c7238dc71c,0,0,0⟩,⟨1023410176,0x3fffffc0000000,0x20820820820820,0x1f7df7c0000000,0x1f7df7e0820820,0,0,0⟩,⟨16777281,0xfc000003f,0x4104104104104,0xec000003b,0x4104ec410413b,0,0,0⟩,⟨67109124,0x3f000fc0fc0,0x0,0x3f000fc0fc0,0x3f000fc0fc0,0,0,0⟩,⟨134218248,0xfc003f000000,0x1041041041041,0xf8003e000000,0x1f8107e041041,0,0,0⟩,⟨268436496,0x3f000,0x28a28a28a28a28,0x17000,0x28a28a28a17a28,0,0,0⟩,⟨536872992,0x3f000000000000,0x12492492492492,0x2d000000000000,0x2d492492492492,1,0,1⟩]

abbrev fn_33 (k : ℕ) (s : St) : Bool := !noptF 1023414141 754975509 268438632 0x3fffffffffffff 32 k s.ls s.pz s.ws

abbrev rs_33 : List St := (inpw_33.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

def inpw_35 : List W := [⟨43,0x1ff,0x1c0e070381c0e07,0x1f8,0x1c0e070381c0ff8,0,0,0⟩,⟨176128,0x7fffe00,0x6030180c0603018,0x79fce00,0x6030180c79fce18,0,0,0⟩,⟨11272192,0xff8000000,0x381c0e070381c0e0,0x8f8000000,0x381c0e08fb81c0e0,0,0,0⟩,⟨721420288,0x7ffffff000000000,0x4020100804020100,0x3fdfeff000000000,0x3fdfeff804020100,0,0,0⟩,⟨17043457,0x1ff00003ffff,0x804020100804020,0x1df00003bfdf,0x8041df10083bfdf,0,0,0⟩,⟨34086914,0x0,0x5269349a4d269349,0x0,0x5269349a4d269349,1,0,1⟩,⟨136347656,0x3fe00ffffc0000,0x80402010080402,0x3fa00feff40000,0xbfa02feff40402,0,0,0⟩,⟨545390624,0x7fc0000000000000,0x25128944a2512894,0x5ac0000000000000,0x5ad28944a2512894,0,0,0⟩]

abbrev fn_35 (k : ℕ) (s : St) : Bool := !noptF 732868651 689999873 42868778 0x7fffffffffffffff 32 k s.ls s.pz s.ws

abbrev rs_35 : List St := (inpw_35.sublists.filter (okRoot 0x7fffffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

def inpw_36 : List W := [⟨57,0xfff,0xc30c30c30c30c3,0xf3c,0xc30c30c30c3f3c,4096,0,4096⟩,⟨233472,0x3ffff000,0x104104104104104,0x3befb000,0x10410413befb104,262208,0,262208⟩,⟨14942208,0x3ffc0000000,0x618618618618618,0x279c0000000,0x6186279d8618618,1,0,1⟩,⟨956301312,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,0,0,0⟩,⟨17043457,0xfc000003f03f,0x208208208208208,0xdc0000037037,0x208dc8208237237,0,0,0⟩,⟨136347656,0x3f000fc0fc0000,0x41041041041041,0x3e000f80f80000,0x7e041f81f81041,0,0,0⟩,⟨272695312,0x3f03f000fc0,0x820820820820820,0x1f01f0007c0,0x82081f81f8207e0,0,0,0⟩,⟨545390624,0xfc0000000000000,0x596596596596596,0xa40000000000000,0xa56596596596596,262144,0,262144⟩]

abbrev fn_36 (k : ℕ) (s : St) : Bool := !noptF 971477049 694259729 277217320 0xfffffffffffffff 8521760 k s.ls s.pz s.ws

abbrev rs_36 : List St := (inpw_36.sublists.filter (okRoot 0xfffffffffffffff 8521760 9050209 8)).map (fun l => ⟨0, Nat.sub 9050209 (sumC l), l⟩)

def inpw_37 : List W := [⟨57,0xffff,0x303030303030303,0xfcfc,0x30303030303fcfc,0,0,0⟩,⟨233472,0xffffff0000,0x404040404040404,0xfbfbfb0000,0x40404fbfbfb0404,0,0,0⟩,⟨956301312,0xffffff0000000000,0x808080808080808,0xf7f7f70000000000,0xf7f7f70808080808,0,0,0⟩,⟨61203283968,0x0,0xf0f0f0f0f0f0f0f0,0x0,0xf0f0f0f0f0f0f0f0,1,0,1⟩,⟨1090523137,0xff0000ff00ff,0x1010101010101010,0xef0000ef00ef,0x1010ef1010ef10ef,0,0,0⟩,⟨8724185096,0xff0000ff000000,0x2121212121212121,0xde0000de000000,0x21de2121de212121,0,0,0⟩,⟨17448370192,0xff0000ff00,0x4848484848484848,0xb70000b700,0x484848b74848b748,0,0,0⟩,⟨34896740384,0xff00000000000000,0x8686868686868686,0x7900000000000000,0x7986868686868686,0,0,0⟩]

abbrev fn_37 (k : ℕ) (s : St) : Bool := !noptF 62159818809 687968273 61471850536 0xffffffffffffffff 32 k s.ls s.pz s.ws

abbrev rs_37 : List St := (inpw_37.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

def inpw_38 : List W := [⟨57,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0,0,0⟩,⟨14942208,0xffffc0000,0x30180c06030180c,0xf9fcc0000,0x30180cf9fcc180c,0,0,0⟩,⟨956301312,0x7ffffff000000000,0x402010080402010,0x7bfdfef000000000,0x7bfdfef080402010,0,0,0⟩,⟨61203283968,0x0,0x783c1e0f0783c1e0,0x0,0x783c1e0f0783c1e0,1,0,1⟩,⟨1090781185,0x1ff0000001ff,0x904824120904824,0x1db0000001db,0x9049db1209049db,0,0,0⟩,⟨8726249480,0x3fe00007fc0000,0x1048241209048241,0x37c00006f80000,0x1077c4120ef88241,0,0,0⟩,⟨17452498960,0xff803fe00,0x2412090482412090,0xb7802de00,0x2412090b7a42de90,0,0,0⟩,⟨34904997920,0x7fc0000000000000,0x42a150a8542a150a,0x3d40000000000000,0x3d6150a8542a150a,0,0,0⟩]

abbrev fn_38 (k : ℕ) (s : St) : Bool := !noptF 62174527545 694157329 61480370216 0x7fffffffffffffff 32 k s.ls s.pz s.ws

abbrev rs_38 : List St := (inpw_38.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

def inpw_40 : List W := [⟨25,0xffff,0x1010101010101010101,0xfefe,0x101010101010101fefe,0,0,0⟩,⟨1600,0xff0000,0x6060606060606060606,0xf90000,0x6060606060606f90606,0,0,0⟩,⟨102400,0xffffff000000,0x0,0xffffff000000,0xffffff000000,0,0,0⟩,⟨6553600,0xffff000000000000,0x8080808080808080808,0xf7f7000000000000,0x808f7f7080808080808,0,0,0⟩,⟨419430400,0xffff0000000000000000,0x10101010101010101010,0xefef0000000000000000,0xefef1010101010101010,0,0,0⟩,⟨26843545600,0x0,0xe0e0e0e0e0e0e0e0e0e0,0x0,0xe0e0e0e0e0e0e0e0e0e0,1,0,1⟩,⟨1090785345,0xff00000000ff0000ff,0x2a2a2a2a2a2a2a2a2a2a,0xd500000000d50000d5,0x2ad52a2a2a2ad52a2ad5,0,0,0⟩,⟨8726282760,0xff0000ff00ff00ff0000,0x41414141414141414141,0xbe0000be00be00be0000,0xbe4141be41be41be4141,0,0,0⟩,⟨17452565520,0xff00ff000000ff00,0x94949494949494949494,0x6b006b0000006b00,0x94946b946b9494946b94,0,0,0⟩]

abbrev fn_40 (k : ℕ) (s : St) : Bool := !noptF 27269633625 157389329 27112244296 0xffffffffffffffffffff 32 k s.ls s.pz s.ws

abbrev rs_40 : List St := (inpw_40.sublists.filter (okRoot 0xffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

def inpw_41 : List W := [⟨27,0xfffff,(packedWord [0xc0300c0, 0x300c0300c0300c03]),0xff3fc,(packedWord [0xc0300c0, 0x300c0300c03ff3fc]),0,0,0⟩,⟨1728,0x3ff00000,(packedWord [0x701c0701, 0xc0701c0701c0701c]),0x3e300000,(packedWord [0x701c0701, 0xc0701c073e30701c]),0,0,0⟩,⟨110592,0xfffffffc0000000,(packedWord [0x80200802, 0x80200802008020]),0xf7fdff7c0000000,(packedWord [0x80200802, 0xf7fdff7c2008020]),0,0,0⟩,⟨7077888,0xfffff000000000000000,(packedWord [0x300c0300c, 0x300c0300c0300c0]),0xcff3f000000000000000,(packedWord [0x300c0cff3, 0xf300c0300c0300c0]),0,0,0⟩,⟨452984832,(packedWord [0xfffff0000, 0x0]),(packedWord [0xc0300c030, 0xc0300c0300c0300]),(packedWord [0x3fcff0000, 0x0]),(packedWord [0x3fcffc030, 0xc0300c0300c0300]),0,0,0⟩,⟨17043521,(packedWord [0x3ff0000, 0xffc00003ff]),(packedWord [0x110441104, 0x4110441104411044]),(packedWord [0x3bb0000, 0xeec00003bb]),(packedWord [0x113bb1104, 0x411044eec44113bb]),0,0,0⟩,⟨34087042,0x0,(packedWord [0x6a5a96a5a, 0x96a5a96a5a96a5a9]),0x0,(packedWord [0x6a5a96a5a, 0x96a5a96a5a96a5a9]),1,0,1⟩,⟨136348168,(packedWord [0xffc00003f, 0xf003ff003ff00000]),(packedWord [0x8020080, 0x2008020080200802]),(packedWord [0xff400003f, 0xd003fd003fd00000]),(packedWord [0xff40200bf, 0xd00bfd00bfd00802]),0,0,0⟩,⟨272696336,0xffc00ffc0000000ffc00,(packedWord [0x842108421, 0x842108421084210]),0x7bc007bc00000007bc00,(packedWord [0x842107be1, 0x7be10842107be10]),0,0,0⟩]

abbrev fn_41 (k : ℕ) (s : St) : Bool := !noptF 460175067 157389329 302785738 (packedWord [0xfffffffff, 0xffffffffffffffff]) 32 k s.ls s.pz s.ws

abbrev rs_41 : List St := (inpw_41.sublists.filter (okRoot (packedWord [0xfffffffff, 0xffffffffffffffff]) 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

def inpw_42 : List W := [⟨57,0x3ffff,(packedWord [0xc060301, 0x80c06030180c0603]),0x3f9fc,(packedWord [0xc060301, 0x80c06030180ff9fc]),0,0,0⟩,⟨3648,0x7fc0000,(packedWord [0x70381c0e, 0x70381c0e070381c]),0x78c0000,(packedWord [0x70381c0e, 0x70381c0e78c381c]),1,0,1⟩,⟨233472,0x3ffffff8000000,(packedWord [0x80402010, 0x804020100804020]),0x3bfdfef8000000,(packedWord [0x80402010, 0x83bfdfef8804020]),0,0,0⟩,⟨14942208,0xffffc0000000000000,(packedWord [0x30180c060, 0x30180c06030180c0]),0x9fcfc0000000000000,(packedWord [0x30180c09f, 0xcfd80c06030180c0]),0,0,0⟩,⟨956301312,(packedWord [0x7ffffff00, 0x0]),(packedWord [0x402010080, 0x4020100804020100]),(packedWord [0x3fdfeff00, 0x0]),(packedWord [0x3fdfeff80, 0x4020100804020100]),0,0,0⟩,⟨17043521,(packedWord [0x1ff00, 0xff80001ff]),(packedWord [0x110884422, 0x1108844221108844]),(packedWord [0x1bb00, 0xdd80001bb]),(packedWord [0x11089bb22, 0x1108844dd91089bb]),0,0,0⟩,⟨136348168,(packedWord [0x3fe0000, 0x7fc01ff007fc0000]),(packedWord [0x4020100, 0x8040201008040201]),(packedWord [0x3fc0000, 0x7f801fe007f80000]),(packedWord [0x7fc0100, 0xff803fe00ff80201]),0,0,0⟩,⟨272696336,0xff803fe0000003fe00,(packedWord [0x422110884, 0x4221108844221108]),0x7b801ee0000001ee00,(packedWord [0x42211087b, 0xc21ef0884421ef08]),0,0,0⟩,⟨545392672,(packedWord [0x7fc000000, 0x0]),(packedWord [0x2c964b259, 0x2c964b2592c964b2]),(packedWord [0x534000000, 0x0]),(packedWord [0x53564b259, 0x2c964b2592c964b2]),0,0,0⟩]

abbrev fn_42 (k : ℕ) (s : St) : Bool := !noptF 971480697 694260241 277220456 (packedWord [0x7ffffffff, 0xffffffffffffffff]) 32 k s.ls s.pz s.ws

abbrev rs_42 : List St := (inpw_42.sublists.filter (okRoot (packedWord [0x7ffffffff, 0xffffffffffffffff]) 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

def inpw_43 : List W := [⟨59,0xfffff,(packedWord [0x1c0701c0, 0x701c0701c0701c07]),0xfe3f8,(packedWord [0x1c0701c0, 0x701c0701c07fe3f8]),262144,0,262144⟩,⟨241664,0x3fffffff00000,(packedWord [0x60180601, 0x8060180601806018]),0x3e7f9fe700000,(packedWord [0x60180601, 0x8063e7f9fe706018]),4096,0,4096⟩,⟨15466496,0x3ffffc000000000000,(packedWord [0x380e0380e, 0x380e0380e0380e0]),0x31fc7c000000000000,(packedWord [0x380e03831, 0xfc7ce0380e0380e0]),64,0,64⟩,⟨989855744,(packedWord [0xfffffffc0, 0x0]),(packedWord [0xc0300c030, 0xc0300c0300c0300]),(packedWord [0x3fcff3fc0, 0x0]),(packedWord [0x3fcff3ff0, 0xc0300c0300c0300]),0,0,0⟩,⟨17043457,0xffc0000000003ff003ff,(packedWord [0x80200802, 0x80200802008020]),0xf7c0000000003df003df,(packedWord [0x8020f7c2, 0x8020083df083df]),0,0,0⟩,⟨34086914,0x0,(packedWord [0x525495254, 0x9525495254952549]),0x0,(packedWord [0x525495254, 0x9525495254952549]),1,0,1⟩,⟨136347656,(packedWord [0x3ff0000, 0xffc00ffc0000000]),(packedWord [0x8020080, 0x2008020080200802]),(packedWord [0x3fd0000, 0xff400ff40000000]),(packedWord [0xbfd0080, 0x2ff402ff40200802]),0,0,0⟩,⟨272695312,0x3ff003ff00000ffc00,(packedWord [0x802008020, 0x802008020080200]),0x1ff001ff000007fc00,(packedWord [0x80200801f, 0xf801ff802007fe00]),0,0,0⟩,⟨545390624,(packedWord [0xffc000000, 0x0]),(packedWord [0x250942509, 0x4250942509425094]),(packedWord [0xdac000000, 0x0]),(packedWord [0xdac942509, 0x4250942509425094]),0,0,0⟩]

abbrev fn_43 (k : ℕ) (s : St) : Bool := !noptF 1005563963 694259729 311304234 (packedWord [0xfffffffff, 0xffffffffffffffff]) 8521760 k s.ls s.pz s.ws

abbrev rs_43 : List St := (inpw_43.sublists.filter (okRoot (packedWord [0xfffffffff, 0xffffffffffffffff]) 8521760 8788064 9)).map (fun l => ⟨0, Nat.sub 8788064 (sumC l), l⟩)

def inpw_44 : List W := [⟨61,0x1fffff,(packedWord [0x3060c1, 0x83060c183060c183]),0x1f3e7c,(packedWord [0x3060c1, 0x83060c18307f3e7c]),0,0,0⟩,⟨3904,0x7ffe00000,(packedWord [0x1c3870e, 0x1c3870e1c3870e1c]),0x63c600000,(packedWord [0x1c3870e, 0x1c3870e63c670e1c]),0,0,0⟩,⟨249856,0x7ffffff800000000,(packedWord [0x2040810, 0x2040810204081020]),0x5fbf7ef800000000,(packedWord [0x2040810, 0x5fbf7efa04081020]),1,0,1⟩,⟨1023410176,(packedWord [0x7ffffff, 0x8000000000000000]),(packedWord [0x4081020, 0x4081020408102040]),(packedWord [0x3f7efdf, 0x8000000000000000]),(packedWord [0x3f7efdf, 0xc081020408102040]),0,0,0⟩,⟨16781377,0x3f800003f80000007f,(packedWord [0x408102, 0x408102040810204]),0x3d800003d80000007b,(packedWord [0x40813d, 0x840813d84081027b]),0,0,0⟩,⟨67125508,0x1fc00001fc000fe03f80,0x0,0x1fc00001fc000fe03f80,0x1fc00001fc000fe03f80,0,0,0⟩,⟨134251016,(packedWord [0xfe000, 0xfe0007f0000000]),(packedWord [0x102040, 0x8102040810204081]),(packedWord [0xfc000, 0xfc0007e0000000]),(packedWord [0x1fc040, 0x81fc040fe0204081]),0,0,0⟩,⟨268502032,0x7f000000001fc000,(packedWord [0x4891224, 0x4891224489122448]),0x37000000000dc000,(packedWord [0x4891224, 0x37912244890de448]),0,0,0⟩,⟨537004064,(packedWord [0x7f00000, 0x0]),(packedWord [0x3264c99, 0x3264c993264c9932]),(packedWord [0x4d00000, 0x0]),(packedWord [0x4d64c99, 0x3264c993264c9932]),0,0,0⟩]

abbrev fn_44 (k : ℕ) (s : St) : Bool := !noptF 1023663997 755094293 268569704 (packedWord [0x7ffffff, 0xffffffffffffffff]) 32 k s.ls s.pz s.ws

abbrev rs_44 : List St := (inpw_44.sublists.filter (okRoot (packedWord [0x7ffffff, 0xffffffffffffffff]) 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

def inpw_45 : List W := [⟨61,0xffffff,(packedWord [0x3030303, 0x303030303030303]),0xfcfcfc,(packedWord [0x3030303, 0x303030303fcfcfc]),0,0,0⟩,⟨3904,0xffff000000,(packedWord [0x1c1c1c1c, 0x1c1c1c1c1c1c1c1c]),0xe3e3000000,(packedWord [0x1c1c1c1c, 0x1c1c1ce3e31c1c1c]),0,0,0⟩,⟨15990784,0xffffff0000000000,(packedWord [0x60606060, 0x6060606060606060]),0x9f9f9f0000000000,(packedWord [0x60606060, 0x9f9f9f6060606060]),0,0,0⟩,⟨1023410176,(packedWord [0xffffffff, 0x0]),(packedWord [0x80808080, 0x8080808080808080]),(packedWord [0x7f7f7f7f, 0x0]),(packedWord [0x7f7f7f7f, 0x8080808080808080]),1,0,1⟩,⟨17039425,0xff00000000000000ff,(packedWord [0x24242424, 0x2424242424242424]),0xdb00000000000000db,(packedWord [0x242424db, 0x24242424242424db]),0,0,0⟩,⟨68157700,0xff000000ff00ff00ff00,0x0,0xff000000ff00ff00ff00,0xff000000ff00ff00ff00,0,0,0⟩,⟨136315400,(packedWord [0xff0000, 0xff00ff00000000]),(packedWord [0x1010101, 0x101010101010101]),(packedWord [0xfe0000, 0xfe00fe00000000]),(packedWord [0x1fe0101, 0x1fe01fe01010101]),0,0,0⟩,⟨272630800,0xff00000000ff0000,(packedWord [0x88888888, 0x8888888888888888]),0x7700000000770000,(packedWord [0x88888888, 0x7788888888778888]),0,0,0⟩,⟨545261600,(packedWord [0xff000000, 0x0]),(packedWord [0x52525252, 0x5252525252525252]),(packedWord [0xad000000, 0x0]),(packedWord [0xad525252, 0x5252525252525252]),0,0,0⟩]

abbrev fn_45 (k : ℕ) (s : St) : Bool := !noptF 1039404925 762315541 277089384 (packedWord [0xffffffff, 0xffffffffffffffff]) 32 k s.ls s.pz s.ws

abbrev rs_45 : List St := (inpw_45.sublists.filter (okRoot (packedWord [0xffffffff, 0xffffffffffffffff]) 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

def inpw_46 : List W := [⟨27,0x3fffff,(packedWord [0x300600c, 0x180300600c01803]),0x3fe7fc,(packedWord [0x300600c, 0x180300600ffe7fc]),0,0,0⟩,⟨110592,0x7fffffffc00000,(packedWord [0x4008010, 0x200400801002004]),0x7fbff7fec00000,(packedWord [0x4008010, 0x27fbff7fec02004]),1,0,1⟩,⟨7077888,0x1fffff80000000000000,(packedWord [0x18030060, 0xc0180300600c018]),0x1f9ff380000000000000,(packedWord [0x18031f9f, 0xf38180300600c018]),0,0,0⟩,⟨452984832,(packedWord [0x7ffffe000, 0x0]),(packedWord [0x600c0180, 0x300600c018030060]),(packedWord [0x79ff3e000, 0x0]),(packedWord [0x79ff3e180, 0x300600c018030060]),0,0,0⟩,⟨28991029248,0x0,(packedWord [0x780f01e03, 0xc0780f01e03c0780]),0x0,(packedWord [0x780f01e03, 0xc0780f01e03c0780]),1,0,1⟩,⟨1090785281,(packedWord [0xffe000, 0x1ffc007ff]),(packedWord [0x88110220, 0x4408811022044088]),(packedWord [0xeee000, 0x1ddc00777]),(packedWord [0x88eee220, 0x44088111ddc44777]),0,0,0⟩,⟨2181570562,0x0,(packedWord [0x13526a4d4, 0x9a93526a4d49a935]),0x0,(packedWord [0x13526a4d4, 0x9a93526a4d49a935]),0,0,0⟩,⟨8726282248,(packedWord [0x7ff000003, 0xff800ffe00000000]),(packedWord [0x202404809, 0x120240480901202]),(packedWord [0x5fd000002, 0xfe800bfa00000000]),(packedWord [0x5fd40480a, 0xfea02bfa80901202]),0,0,0⟩,⟨17452564496,0x1ffc007ff000003ff800,(packedWord [0x440881102, 0x2044088110220440]),0xefc003bf000001df800,(packedWord [0x440880efe, 0x203bf881101dfc40]),0,0,0⟩]

abbrev fn_46 (k : ℕ) (s : St) : Bool := !noptF 29451202587 157388817 29293813770 (packedWord [0x7ffffffff, 0xffffffffffffffff]) 32 k s.ls s.pz s.ws

abbrev rs_46 : List St := (inpw_46.sublists.filter (okRoot (packedWord [0x7ffffffff, 0xffffffffffffffff]) 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

def inpw_47 : List W := [⟨43,0x1fff,(packedWord [0x1c00e, 0x7003801c00e007]),0x1ff8,(packedWord [0x1c00e, 0x7003801c00fff8]),0,0,0⟩,⟨176128,0x7fffffe000,(packedWord [0x60030, 0x1800c0060030018]),0x7f9ffce000,(packedWord [0x60030, 0x1800c7f9ffce018]),0,0,0⟩,⟨11272192,0xfff8000000000,(packedWord [0x3801c0, 0xe007003801c00e0]),0xf8f8000000000,(packedWord [0x3801c0, 0xe0f8f83801c00e0]),0,0,0⟩,⟨721420288,(packedWord [0x7ffffff, 0xfff0000000000000]),(packedWord [0x400200, 0x1000800400200100]),(packedWord [0x7bffdff, 0xeff0000000000000]),(packedWord [0x7bffdff, 0xeff0800400200100]),0,0,0⟩,⟨46170898432,0x0,(packedWord [0x7803c01, 0xe00f007803c01e00]),0x0,(packedWord [0x7803c01, 0xe00f007803c01e00]),1,0,1⟩,⟨1090785281,0x1fff0000003ffffff,(packedWord [0x880440, 0x2201100880440220]),0x1ddf0000003bbfddf,(packedWord [0x880441, 0xddf1100883bbfddf]),0,0,0⟩,⟨2181570562,0x0,(packedWord [0x1524a92, 0x5492a49524a92549]),0x0,(packedWord [0x1524a92, 0x5492a49524a92549]),0,0,0⟩,⟨8726282248,0x3ffe000ffffffc000000,(packedWord [0x2009004, 0x8024012009004802]),0x2ffa000bfedff4000000,(packedWord [0x200affa, 0x802bfedff5004802]),0,0,0⟩,⟨34905128992,(packedWord [0x7ffc000, 0x0]),(packedWord [0x4252129, 0x9484a4252129094]),(packedWord [0x3dac000, 0x0]),(packedWord [0x3dae129, 0x9484a4252129094]),0,0,0⟩]

abbrev fn_47 (k : ℕ) (s : St) : Bool := !noptF 46903767083 689999873 46213767210 (packedWord [0x7ffffff, 0xffffffffffffffff]) 32 k s.ls s.pz s.ws

abbrev rs_47 : List St := (inpw_47.sublists.filter (okRoot (packedWord [0x7ffffff, 0xffffffffffffffff]) 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

def inpw_48 : List W := [⟨51,0x3ffffff,0xc006003001800c006003,0x3ff9ffc,0xc006003001800fff9ffc,0,0,0⟩,⟨208896,0xffffffc000000,(packedWord [0x30018, 0xc006003001800c]),0xff9ffcc000000,(packedWord [0x30018, 0xcff9ffcc01800c]),1,0,1⟩,⟨13369344,0x1fff0000000000000,(packedWord [0x1c00e0, 0x7003801c00e0070]),0x1f8f0000000000000,(packedWord [0x1c00e1, 0xf8f03801c00e0070]),0,0,0⟩,⟨855638016,(packedWord [0x7fffffe, 0x0]),(packedWord [0x600300, 0x1800c00600300180]),(packedWord [0x79ffcfe, 0x0]),(packedWord [0x79ffcfe, 0x1800c00600300180]),0,0,0⟩,⟨54760833024,0x0,(packedWord [0x7803c01, 0xe00f007803c01e00]),0x0,(packedWord [0x7803c01, 0xe00f007803c01e00]),1,0,1⟩,⟨1090785281,0x3ffe0000007ffc001fff,(packedWord [0x840420, 0x2101080840420210]),0x3bde00000077bc001def,(packedWord [0x843bde, 0x21010877bc421def]),0,0,0⟩,⟨2181570562,0x0,(packedWord [0x129494a, 0x4a5252929494a4a5]),0x0,(packedWord [0x129494a, 0x4a5252929494a4a5]),0,0,0⟩,⟨17452564496,0x1ffffff8003ffe000,(packedWord [0x2401200, 0x9004802401200900]),0x16ffb7f8002dfe000,(packedWord [0x2401201, 0x6ffb7fa402dfe900]),0,0,0⟩,⟨34905128992,(packedWord [0x7ffc000, 0x0]),(packedWord [0x412a095, 0x4a825412a09504a]),(packedWord [0x3ed4000, 0x0]),(packedWord [0x3ed6095, 0x4a825412a09504a]),0,0,0⟩]

abbrev fn_48 (k : ℕ) (s : St) : Bool := !noptF 55630049331 557912081 55072137250 (packedWord [0x7ffffff, 0xffffffffffffffff]) 32 k s.ls s.pz s.ws

abbrev rs_48 : List St := (inpw_48.sublists.filter (okRoot (packedWord [0x7ffffff, 0xffffffffffffffff]) 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

def inpw_49 : List W := [⟨57,0xfffff,(packedWord [0xc0300c0, 0x300c0300c0300c03]),0xff3fc,(packedWord [0xc0300c0, 0x300c0300c03ff3fc]),262144,0,262144⟩,⟨233472,0x3fffffff00000,(packedWord [0x10040100, 0x4010040100401004]),0x3fbfeffb00000,(packedWord [0x10040100, 0x4013fbfeffb01004]),4096,0,4096⟩,⟨14942208,0x3ffffc000000000000,(packedWord [0x60180601, 0x8060180601806018]),0x3e7f9c000000000000,(packedWord [0x6018063e, 0x7f9c180601806018]),64,0,64⟩,⟨956301312,(packedWord [0xfffffffc0, 0x0]),(packedWord [0x80200802, 0x80200802008020]),(packedWord [0xf7fdff7c0, 0x0]),(packedWord [0xf7fdff7c2, 0x80200802008020]),0,0,0⟩,⟨61203283968,0x0,(packedWord [0xf03c0f03c, 0xf03c0f03c0f03c0]),0x0,(packedWord [0xf03c0f03c, 0xf03c0f03c0f03c0]),1,0,1⟩,⟨1090785281,0xffc0000000003ff003ff,(packedWord [0x120481204, 0x8120481204812048]),0xedc0000000003b7003b7,(packedWord [0x12048edc4, 0x812048123b7123b7]),0,0,0⟩,⟨8726282248,(packedWord [0x3ff0000, 0xffc00ffc0000000]),(packedWord [0x204812048, 0x1204812048120481]),(packedWord [0x37e0000, 0xdf800df80000000]),(packedWord [0x2077e2048, 0x1df881df88120481]),0,0,0⟩,⟨17452564496,0x3ff003ff00000ffc00,(packedWord [0x481204812, 0x481204812048120]),0x2df002df00000b7c00,(packedWord [0x48120482d, 0xf482df48120b7d20]),0,0,0⟩,⟨34905128992,(packedWord [0xffc000000, 0x0]),(packedWord [0x85a1685a1, 0x685a1685a1685a16]),(packedWord [0x7a4000000, 0x0]),(packedWord [0x7a61685a1, 0x685a1685a1685a16]),0,0,0⟩]

abbrev fn_49 (k : ℕ) (s : St) : Bool := !noptF 62174761017 694259729 61480501288 (packedWord [0xfffffffff, 0xffffffffffffffff]) 8521760 k s.ls s.pz s.ws

abbrev rs_49 : List St := (inpw_49.sublists.filter (okRoot (packedWord [0xfffffffff, 0xffffffffffffffff]) 8521760 8788064 9)).map (fun l => ⟨0, Nat.sub 8788064 (sumC l), l⟩)

def inpw_51 : List W := [⟨59,0x3ffffff,(packedWord [0x1c00e, 0x7003801c00e007]),0x3ff1ff8,(packedWord [0x1c00e, 0x7003801fff1ff8]),0,0,0⟩,⟨241664,0x1fffffffffc000000,(packedWord [0x60030, 0x1800c0060030018]),0x1fe7ff3ff9c000000,(packedWord [0x60031, 0xfe7ff3ff9c030018]),0,0,0⟩,⟨15466496,(packedWord [0x7fffffe, 0x0]),(packedWord [0x3801c0, 0xe007003801c00e0]),(packedWord [0x7c7fe3e, 0x0]),(packedWord [0x7c7fe3e, 0xe007003801c00e0]),0,0,0⟩,⟨63350767616,0x0,(packedWord [0x7c03e01, 0xf00f807c03e01f00]),0x0,(packedWord [0x7c03e01, 0xf00f807c03e01f00]),1,0,1⟩,⟨1074008065,0x7ffc001fff,(packedWord [0x480240, 0x1200900480240120]),0x7b7c001edf,(packedWord [0x480240, 0x1200907b7c241edf]),0,0,0⟩,⟨2148016130,0x0,(packedWord [0x924492, 0x2491248924492249]),0x0,(packedWord [0x924492, 0x2491248924492249]),0,0,0⟩,⟨8592064520,0x3ffe000fff8000000000,(packedWord [0x1008804, 0x4022011008804402]),0x37fa000dfe8000000000,(packedWord [0x100b7fa, 0x402dfe9008804402]),0,0,0⟩,⟨17184129040,(packedWord [0x7ffc001, 0xfff0000003ffe000]),(packedWord [0x2001000, 0x8004002001000800]),(packedWord [0x5ffc001, 0x7ff0000002ffe000]),(packedWord [0x5ffd001, 0x7ff4002002ffe800]),0,0,0⟩,⟨34368258080,0x0,(packedWord [0x4252129, 0x9484a4252129094]),0x0,(packedWord [0x4252129, 0x9484a4252129094]),0,0,0⟩]

abbrev fn_51 (k : ℕ) (s : St) : Bool := !noptF 63366475835 6393873 63360081962 (packedWord [0x7ffffff, 0xffffffffffffffff]) 32 k s.ls s.pz s.ws

abbrev rs_51 : List St := (inpw_51.sublists.filter (okRoot (packedWord [0x7ffffff, 0xffffffffffffffff]) 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

def inpw_52 : List W := [⟨59,0xffffff,(packedWord [0x700700, 0x7007007007007007]),0xff8ff8,(packedWord [0x700700, 0x7007007007ff8ff8]),0,0,0⟩,⟨241664,0xfffffffff000000,(packedWord [0x1801801, 0x8018018018018018]),0xfe7fe7fe7000000,(packedWord [0x1801801, 0x8fe7fe7fe7018018]),0,0,0⟩,⟨989855744,(packedWord [0xffffffff, 0xf000000000000000]),(packedWord [0x6006006, 0x60060060060060]),(packedWord [0xf9ff9ff9, 0xf000000000000000]),(packedWord [0xf9ff9ff9, 0xf060060060060060]),0,0,0⟩,⟨63350767616,0x0,(packedWord [0xf80f80f8, 0xf80f80f80f80f80]),0x0,(packedWord [0xf80f80f8, 0xf80f80f80f80f80]),266241,0,266241⟩,⟨1090523137,0xfff000000fff000fff,(packedWord [0x8008008, 0x80080080080080]),0xf7f000000f7f000f7f,(packedWord [0x80080f7, 0xf080080f7f080f7f]),262144,0,262144⟩,⟨2181046274,0x0,(packedWord [0x12912912, 0x9129129129129129]),0x0,(packedWord [0x12912912, 0x9129129129129129]),4160,0,4160⟩,⟨8724185096,(packedWord [0xfff00, 0xfff000000000]),(packedWord [0x20220220, 0x2202202202202202]),(packedWord [0xdfd00, 0xdfd000000000]),(packedWord [0x202dfd20, 0x2202dfd202202202]),0,0,0⟩,⟨17448370192,0xfff000000fff000,(packedWord [0x44044044, 0x440440440440440]),0xbbf000000bbf000,(packedWord [0x44044044, 0xbbf440440bbf440]),0,0,0⟩,⟨34896740384,(packedWord [0xfff00000, 0x0]),(packedWord [0x81481481, 0x4814814814814814]),(packedWord [0x7eb00000, 0x0]),(packedWord [0x7eb81481, 0x4814814814814814]),0,0,0⟩]

abbrev fn_52 (k : ℕ) (s : St) : Bool := !noptF 64340865083 687968273 63652896810 (packedWord [0xffffffff, 0xffffffffffffffff]) 8521760 k s.ls s.pz s.ws

abbrev rs_52 : List St := (inpw_52.sublists.filter (okRoot (packedWord [0xffffffff, 0xffffffffffffffff]) 8521760 8788000 8)).map (fun l => ⟨0, Nat.sub 8788000 (sumC l), l⟩)

def inpw_54 : List W := [⟨61,0xffffff,(packedWord [0x3030303, 0x303030303030303]),0xfcfcfc,(packedWord [0x3030303, 0x303030303fcfcfc]),0,0,0⟩,⟨249856,0xffffffff000000,(packedWord [0x4040404, 0x404040404040404]),0xfbfbfbfb000000,(packedWord [0x4040404, 0x4fbfbfbfb040404]),0,0,0⟩,⟨1023410176,(packedWord [0xffffff, 0xff00000000000000]),(packedWord [0x8080808, 0x808080808080808]),(packedWord [0xf7f7f7, 0xf700000000000000]),(packedWord [0x8f7f7f7, 0xf708080808080808]),0,0,0⟩,⟨65498251264,(packedWord [0xff000000, 0x0]),(packedWord [0xf0f0f0f0, 0xf0f0f0f0f0f0f0f0]),(packedWord [0xf000000, 0x0]),(packedWord [0xff0f0f0, 0xf0f0f0f0f0f0f0f0]),0,0,0⟩,⟨1090523137,0xff000000ff0000ff,(packedWord [0x10101010, 0x1010101010101010]),0xef000000ef0000ef,(packedWord [0x10101010, 0xef101010ef1010ef]),0,0,0⟩,⟨4362092548,(packedWord [0xff0000ff, 0xff0000ff00]),0x0,(packedWord [0xff0000ff, 0xff0000ff00]),(packedWord [0xff0000ff, 0xff0000ff00]),1,0,1⟩,⟨8724185096,0xff000000ff0000000000,(packedWord [0x21212121, 0x2121212121212121]),0xde000000de0000000000,(packedWord [0x2121de21, 0x2121de2121212121]),0,0,0⟩,⟨17448370192,0xff000000ff0000,(packedWord [0x48484848, 0x4848484848484848]),0xb7000000b70000,(packedWord [0x48484848, 0x48b7484848b74848]),0,0,0⟩,⟨34896740384,(packedWord [0xff0000, 0x0]),(packedWord [0x86868686, 0x8686868686868686]),(packedWord [0x790000, 0x0]),(packedWord [0x86798686, 0x8686868686868686]),0,0,0⟩]

abbrev fn_54 (k : ℕ) (s : St) : Bool := !noptF 66521911357 5050060821 61471850536 (packedWord [0xffffffff, 0xffffffffffffffff]) 32 k s.ls s.pz s.ws

abbrev rs_54 : List St := (inpw_54.sublists.filter (okRoot (packedWord [0xffffffff, 0xffffffffffffffff]) 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

def inpw_55 : List W := [⟨61,0x7ffffff,(packedWord [0xc060301, 0x80c06030180c0603]),0x7f3f9fc,(packedWord [0xc060301, 0x80c060301ff3f9fc]),0,0,0⟩,⟨15990784,0x3ffffff8000000,(packedWord [0x30180c06, 0x30180c06030180c]),0x3e7f3f98000000,(packedWord [0x30180c06, 0x33e7f3f9830180c]),0,0,0⟩,⟨1023410176,(packedWord [0x3ffffff, 0xffc0000000000000]),(packedWord [0x40201008, 0x402010080402010]),(packedWord [0x3dfeff7, 0xfbc0000000000000]),(packedWord [0x43dfeff7, 0xfbc2010080402010]),0,0,0⟩,⟨65498251264,(packedWord [0x7fc000000, 0x0]),(packedWord [0x783c1e0f0, 0x783c1e0f0783c1e0]),(packedWord [0x7c000000, 0x0]),(packedWord [0x7fc1e0f0, 0x783c1e0f0783c1e0]),1,0,1⟩,⟨1090781185,0x7fc00000000001ff,(packedWord [0x90482412, 0x904824120904824]),0x76c00000000001db,(packedWord [0x90482412, 0x76c48241209049db]),0,0,0⟩,⟨4363124740,(packedWord [0x7fc0000ff, 0x8000000ff803fe00]),0x0,(packedWord [0x7fc0000ff, 0x8000000ff803fe00]),(packedWord [0x7fc0000ff, 0x8000000ff803fe00]),0,0,0⟩,⟨8726249480,(packedWord [0x1ff00, 0x1ff000000000]),(packedWord [0x104824120, 0x9048241209048241]),(packedWord [0x1be00, 0x1be000000000]),(packedWord [0x10483be20, 0x90483be209048241]),0,0,0⟩,⟨17452498960,0x3fe00007fc0000,(packedWord [0x241209048, 0x2412090482412090]),0x2de00005bc0000,(packedWord [0x241209048, 0x242de90485bd2090]),0,0,0⟩,⟨34904997920,(packedWord [0x3fe0000, 0x0]),(packedWord [0x42a150a85, 0x42a150a8542a150a]),(packedWord [0x1ea0000, 0x0]),(packedWord [0x429eb0a85, 0x42a150a8542a150a]),0,0,0⟩]

abbrev fn_55 (k : ℕ) (s : St) : Bool := !noptF 66537652285 5057282069 61480370216 (packedWord [0x7ffffffff, 0xffffffffffffffff]) 32 k s.ls s.pz s.ws

abbrev rs_55 : List St := (inpw_55.sublists.filter (okRoot (packedWord [0x7ffffffff, 0xffffffffffffffff]) 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)

def inpw_56 : List W := [⟨57,0x3ffffff,(packedWord [0xc, 0x6003001800c006, 0x3001800c006003]),0x3ff9ffc,(packedWord [0xc, 0x6003001800c006, 0x3001800fff9ffc]),0,0,0⟩,⟨3648,0x7ffc000000,(packedWord [0x70, 0x3801c00e0070038, 0x1c00e007003801c]),0x7f8c000000,(packedWord [0x70, 0x3801c00e0070038, 0x1c00e7f8c03801c]),4160,0,4160⟩,⟨233472,0x3fffffffff8000000000,(packedWord [0x80, 0x400200100080040, 0x200100080040020]),0x3fbffdffef8000000000,(packedWord [0x80, 0x400200100083fbf, 0xfdffef8080040020]),0,0,0⟩,⟨14942208,(packedWord [0xffffffc000, 0x0]),(packedWord [0x300, 0x1800c00600300180, 0xc006003001800c0]),(packedWord [0xf9ffcfc000, 0x0]),(packedWord [0x300, 0x1800c0f9ffcfc180, 0xc006003001800c0]),0,0,0⟩,⟨956301312,(packedWord [0x7fff, 0xffffff0000000000, 0x0]),(packedWord [0x400, 0x2001000800400200, 0x1000800400200100]),(packedWord [0x7bff, 0xdffeff0000000000, 0x0]),(packedWord [0x7bff, 0xdffeff0800400200, 0x1000800400200100]),0,0,0⟩,⟨61203283968,0x0,(packedWord [0x7803, 0xc01e00f007803c01, 0xe00f007803c01e00]),0x0,(packedWord [0x7803, 0xc01e00f007803c01, 0xe00f007803c01e00]),4097,0,4097⟩,⟨1090785345,(packedWord [0x1fff0000000000, 0xfff8000001fff]),(packedWord [0x910, 0x4882441220910488, 0x2441220910488244]),(packedWord [0x1dbb0000000000, 0xedd8000001dbb]),(packedWord [0x910, 0x489dbb1220910488, 0x244edd8910489dbb]),0,0,0⟩,⟨8726282760,(packedWord [0x3, 0xffe0000007ffc001, 0xfff0007ffc000000]),(packedWord [0x1004, 0x8024012009004802, 0x4012009004802401]),(packedWord [0x3, 0x7fc0000006ff8001, 0xbfe0006ff8000000]),(packedWord [0x1007, 0x7fc401200eff8803, 0xbfe200eff8802401]),0,0,0⟩,⟨17452565520,(packedWord [0xfff8003ffe, 0x3ffe000]),(packedWord [0x2421, 0x2109084842421210, 0x9084842421210908]),(packedWord [0xb7b8002dee, 0x2dee000]),(packedWord [0x2421, 0x210908b7ba422dee, 0x9084842422dee908]),0,0,0⟩,⟨34905131040,(packedWord [0x7ffc, 0x0, 0x0]),(packedWord [0x42ca, 0x1650b285942ca165, 0xb285942ca1650b2]),(packedWord [0x3d34, 0x0, 0x0]),(packedWord [0x3d36, 0x1650b285942ca165, 0xb285942ca1650b2]),262144,0,262144⟩]

abbrev fn_56 (k : ℕ) (s : St) : Bool := !noptF 62174764665 694260241 61480504424 (packedWord [0x7fff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 k s.ls s.pz s.ws

abbrev rs_56 : List St := (inpw_56.sublists.filter (okRoot (packedWord [0x7fff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8788000 10)).map (fun l => ⟨0, Nat.sub 8788000 (sumC l), l⟩)

def inpw_57 : List W := [⟨59,0xfffffff,(packedWord [0x7001, 0xc007001c007001c0, 0x7001c007001c007]),0xffe3ff8,(packedWord [0x7001, 0xc007001c007001c0, 0x7001c007ffe3ff8]),0,0,0⟩,⟨3776,0x3fff0000000,(packedWord [0x7801e, 0x7801e007801e00, 0x7801e007801e0078]),0x3f870000000,(packedWord [0x7801e, 0x7801e007801e00, 0x7801e3f8701e0078]),4160,0,4160⟩,⟨241664,(packedWord [0xfffff, 0xfffffc0000000000]),(packedWord [0x180060, 0x180060018006001, 0x8006001800600180]),(packedWord [0xf9ffe, 0x7ff9fc0000000000]),(packedWord [0x180060, 0x1800600180f9ffe, 0x7ff9fc1800600180]),0,0,0⟩,⟨15466496,(packedWord [0xfffffff00000, 0x0]),(packedWord [0xe00380, 0xe003800e003800e, 0x3800e003800e00]),(packedWord [0xc7ff1ff00000, 0x0]),(packedWord [0xe00380, 0xe00c7ff1ff3800e, 0x3800e003800e00]),0,0,0⟩,⟨989855744,(packedWord [0x3ffffff, 0xffff000000000000, 0x0]),(packedWord [0x3000c00, 0x3000c003000c0030, 0xc003000c003000]),(packedWord [0xfff3ff, 0xcfff000000000000, 0x0]),(packedWord [0xfff3ff, 0xcfffc003000c0030, 0xc003000c003000]),0,0,0⟩,⟨17043521,(packedWord [0x3fff000000000000, 0xfffc0000003fff]),(packedWord [0x208082, 0x208082020808202, 0x808202080820208]),(packedWord [0x3df7000000000000, 0xf7dc0000003df7]),(packedWord [0x208082, 0x3df7082020808202, 0x8f7dc2080823df7]),0,0,0⟩,⟨34087042,0x0,(packedWord [0x1491524, 0x5491524549152454, 0x9152454915245491]),0x0,(packedWord [0x1491524, 0x5491524549152454, 0x9152454915245491]),4097,0,4097⟩,⟨136348168,(packedWord [0xfff, 0xc0000003fff0003f, 0xff0003fff0000000]),(packedWord [0x2000, 0x8002000800200080, 0x200080020008002]),(packedWord [0xfff, 0x40000003ffd0003f, 0xfd0003ffd0000000]),(packedWord [0x2fff, 0x4002000bffd000bf, 0xfd000bffd0008002]),0,0,0⟩,⟨272696336,(packedWord [0xfffc000fffc0, 0xfffc000]),(packedWord [0x2020808, 0x2020808202080820, 0x2080820208082020]),(packedWord [0x7f7c0007f7c0, 0x7f7c000]),(packedWord [0x2020808, 0x20207f7e0207f7e0, 0x2080820207f7e020]),0,0,0⟩,⟨545392672,(packedWord [0x3fff000, 0x0, 0x0]),(packedWord [0x944251, 0x944251094425109, 0x4425109442510944]),(packedWord [0x36bb000, 0x0, 0x0]),(packedWord [0x36bb251, 0x944251094425109, 0x4425109442510944]),262144,0,262144⟩]

abbrev fn_57 (k : ℕ) (s : St) : Bool := !noptF 1005567739 694260241 311307498 (packedWord [0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 k s.ls s.pz s.ws

abbrev rs_57 : List St := (inpw_57.sublists.filter (okRoot (packedWord [0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8788000 10)).map (fun l => ⟨0, Nat.sub 8788000 (sumC l), l⟩)

def inpw_58 : List W := [⟨61,0x7ffffff,(packedWord [0x180, 0xc06030180c060301, 0x80c06030180c0603]),0x7f3f9fc,(packedWord [0x180, 0xc06030180c060301, 0x80c060301ff3f9fc]),0,0,0⟩,⟨3904,0x1ffff8000000,(packedWord [0xe07, 0x381c0e070381c0e, 0x70381c0e070381c]),0x1e3f18000000,(packedWord [0xe07, 0x381c0e070381c0e, 0x7039e3f1870381c]),64,0,64⟩,⟨249856,(packedWord [0x1ffff, 0xffffe00000000000]),(packedWord [0x1008, 0x402010080402010, 0x804020100804020]),(packedWord [0x1dfef, 0xf7fbe00000000000]),(packedWord [0x1008, 0x40201008041dfef, 0xf7fbe20100804020]),262144,0,262144⟩,⟨15990784,(packedWord [0xffffffe0000, 0x0]),(packedWord [0x6030, 0x180c06030180c060, 0x30180c06030180c0]),(packedWord [0x9fcfe7e0000, 0x0]),(packedWord [0x6030, 0x180c09fcfe7ec060, 0x30180c06030180c0]),4096,0,4096⟩,⟨1023410176,(packedWord [0xffff, 0xfffff00000000000, 0x0]),(packedWord [0x8040, 0x2010080402010080, 0x4020100804020100]),(packedWord [0x7fbf, 0xdfeff00000000000, 0x0]),(packedWord [0x7fbf, 0xdfeff80402010080, 0x4020100804020100]),0,0,0⟩,⟨17043521,(packedWord [0x1ff00000000000, 0x3fe000000001ff]),(packedWord [0x2211, 0x884422110884422, 0x1108844221108844]),(packedWord [0x1bb00000000000, 0x376000000001bb]),(packedWord [0x2211, 0x89bb22110884422, 0x11376442211089bb]),0,0,0⟩,⟨68174084,(packedWord [0x3fe0000003fe0000, 0x7fc0000ff803fe00]),0x0,(packedWord [0x3fe0000003fe0000, 0x7fc0000ff803fe00]),(packedWord [0x3fe0000003fe0000, 0x7fc0000ff803fe00]),65,0,65⟩,⟨136348168,(packedWord [0x7f, 0xc0000007fc0000ff, 0x80001ff000000000]),(packedWord [0x80, 0x4020100804020100, 0x8040201008040201]),(packedWord [0x7f, 0x80000007f80000ff, 0x1fe000000000]),(packedWord [0xff, 0x8020100ff80201ff, 0x403fe008040201]),0,0,0⟩,⟨272696336,(packedWord [0xff80001ff00, 0x7fc0000]),(packedWord [0x8442, 0x2110884422110884, 0x4221108844221108]),(packedWord [0x7b80000f700, 0x3dc0000]),(packedWord [0x8442, 0x211087bc2210f784, 0x4221108843de1108]),0,0,0⟩,⟨545392672,(packedWord [0xff80, 0x0, 0x0]),(packedWord [0x592c, 0x964b2592c964b259, 0x2c964b2592c964b2]),(packedWord [0xa680, 0x0, 0x0]),(packedWord [0xa6ac, 0x964b2592c964b259, 0x2c964b2592c964b2]),0,0,0⟩]

abbrev fn_58 (k : ℕ) (s : St) : Bool := !noptF 1039654781 762434325 277220456 (packedWord [0xffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 k s.ls s.pz s.ws

abbrev rs_58 : List St := (inpw_58.sublists.filter (okRoot (packedWord [0xffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8788064 10)).map (fun l => ⟨0, Nat.sub 8788064 (sumC l), l⟩)

def inpw_59 : List W := [⟨59,0x3fffffff,(packedWord [0x380, 0x7000e001c003800, 0x7000e001c0038007]),0x3ffc7ff8,(packedWord [0x380, 0x7000e001c003800, 0x7000e001fffc7ff8]),((1427247694 * 1000000000000000000 + 35192947445602756) * 1000000000000000000 + 423834086146048000),0,((1427247694 * 1000000000000000000 + 35192947445602756) * 1000000000000000000 + 423834086146048000)⟩,⟨241664,0x7ffffffffffc0000000,(packedWord [0xc00, 0x180030006000c001, 0x80030006000c0018]),0x7fe7ffcfff9c0000000,(packedWord [0xc00, 0x180030006000c7fe, 0x7ffcfff9c00c0018]),(((99 * 1000000000000000000 + 612216002311979755) * 1000000000000000000 + 785127246553207292) * 1000000000000000000 + 296353287099121664),0,(((99 * 1000000000000000000 + 612216002311979755) * 1000000000000000000 + 785127246553207292) * 1000000000000000000 + 296353287099121664)⟩,⟨15466496,(packedWord [0x1fffffff800, 0x0]),(packedWord [0x7000, 0xe001c0038007000e, 0x1c0038007000e0]),(packedWord [0x1fc7ff8f800, 0x0]),(packedWord [0x7000, 0xe001c1fc7ff8f80e, 0x1c0038007000e0]),((91343852418 * 1000000000000000000 + 252348636518576337) * 1000000000000000000 + 338405218509127680),0,((91343852418 * 1000000000000000000 + 252348636518576337) * 1000000000000000000 + 338405218509127680)⟩,⟨989855744,(packedWord [0x3fffff, 0xfffffe0000000000, 0x0]),(packedWord [0x18003, 0x6000c00180030, 0x6000c001800300]),(packedWord [0x3e7ffc, 0xfff9fe0000000000, 0x0]),(packedWord [0x3e7ffc, 0xfff9fe0c00180030, 0x6000c001800300]),((23945242826029513 * 1000000000000000000 + 411849172299223580) * 1000000000000000000 + 994042798784118784),0,((23945242826029513 * 1000000000000000000 + 411849172299223580) * 1000000000000000000 + 994042798784118784)⟩,⟨63350767616,0x0,(packedWord [0x3e007c, 0xf801f003e007c0, 0xf801f003e007c00]),0x0,(packedWord [0x3e007c, 0xf801f003e007c0, 0xf801f003e007c00]),(((99 * 1000000000000000000 + 612584300701938035) * 1000000000000000000 + 378406226178520660) * 1000000000000000000 + 120486151612010497),0,(((99 * 1000000000000000000 + 612584300701938035) * 1000000000000000000 + 378406226178520660) * 1000000000000000000 + 120486151612010497)⟩,⟨1090785281,(packedWord [0xfffe0000000000, 0x1fffc0007fff]),(packedWord [0x21004, 0x2008401080210042, 0x84010802100420]),(packedWord [0xf7be0000000000, 0x1ef7c0007bdf]),(packedWord [0x21004, 0x20f7be1080210042, 0x841ef7c2107bdf]),((5937350407186 * 1000000000000000000 + 381567667739007002) * 1000000000000000000 + 850972185254690816),0,((5937350407186 * 1000000000000000000 + 381567667739007002) * 1000000000000000000 + 850972185254690816)⟩,⟨2181570562,0x0,(packedWord [0x4a489, 0x49129225244a4894, 0x9129225244a48949]),0x0,(packedWord [0x4a489, 0x49129225244a4894, 0x9129225244a48949]),(((99 * 1000000000000000000 + 612216095083074338) * 1000000000000000000 + 484201214198851639) * 1000000000000000000 + 753893502408200256),0,(((99 * 1000000000000000000 + 612216095083074338) * 1000000000000000000 + 484201214198851639) * 1000000000000000000 + 753893502408200256)⟩,⟨8726282248,(packedWord [0x7f, 0xff00000003fff800, 0xfffe00000000000]),(packedWord [0x80110, 0x220044008801100, 0x2200440088011002]),(packedWord [0x6f, 0xfd000000037fe800, 0xdffa00000000000]),(packedWord [0x8016f, 0xfd2004400b7fe900, 0x2dffa40088011002]),(((98 * 1000000000000000000 + 79714616866435372) * 1000000000000000000 + 838705391650475097) * 1000000000000000000 + 958294555289714688),0,(((98 * 1000000000000000000 + 79714616866435372) * 1000000000000000000 + 838705391650475097) * 1000000000000000000 + 958294555289714688)⟩,⟨17452564496,(packedWord [0x1fffc0007ff, 0xf00000003fff8000]),(packedWord [0x110022, 0x44008801100220, 0x440088011002200]),(packedWord [0x177fc0005df, 0xf00000002eff8000]),(packedWord [0x110022, 0x440177fd1005df, 0xf44008802effa200]),((374144419156711 * 1000000000000000000 + 147060143317180090) * 1000000000000000000 + 819514788376215552),0,((374144419156711 * 1000000000000000000 + 147060143317180090) * 1000000000000000000 + 819514788376215552)⟩,⟨34905128992,(packedWord [0x3fff80, 0x0, 0x0]),(packedWord [0x204a40, 0x948129025204a409, 0x48129025204a4094]),(packedWord [0x1fb580, 0x0, 0x0]),(packedWord [0x1fb5c0, 0x948129025204a409, 0x48129025204a4094]),(((1 * 1000000000000000000 + 532495540866237307) * 1000000000000000000 + 502074069374835792) * 1000000000000000000 + 289105822569463808),0,(((1 * 1000000000000000000 + 532495540866237307) * 1000000000000000000 + 502074069374835792) * 1000000000000000000 + 289105822569463808)⟩]

abbrev fn_59 (k : ℕ) (s : St) : Bool := !noptF 64356331579 694259729 63662071850 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (((3188 * 1000000000000000000 + 369135434504514964) * 1000000000000000000 + 210500676909925639) * 1000000000000000000 + 291654330938165280) k s.ls s.pz s.ws

abbrev rs_59 : List St := (inpw_59.sublists.filter (okRoot (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (((3188 * 1000000000000000000 + 369135434504514964) * 1000000000000000000 + 210500676909925639) * 1000000000000000000 + 291654330938165280) (((3586 * 1000000000000000000 + 890952037772089035) * 1000000000000000000 + 397791880120678261) * 1000000000000000000 + 299871131858507808) 10)).map (fun l => ⟨0, Nat.sub (((3586 * 1000000000000000000 + 890952037772089035) * 1000000000000000000 + 397791880120678261) * 1000000000000000000 + 299871131858507808) (sumC l), l⟩)

def inpw_60 : List W := [⟨61,0x3fffffff,(packedWord [0x300c, 0x300c0300c0300c0, 0x300c0300c0300c03]),0x3fcff3fc,(packedWord [0x300c, 0x300c0300c0300c0, 0x300c0300ffcff3fc]),0,0,0⟩,⟨249856,0x3fffffffffc0000000,(packedWord [0x4010, 0x401004010040100, 0x4010040100401004]),0x3fbfeffbfec0000000,(packedWord [0x4010, 0x40100401004013f, 0xbfeffbfec0401004]),262144,0,262144⟩,⟨15990784,(packedWord [0xfffffffc0, 0x0]),(packedWord [0x18060, 0x1806018060180601, 0x8060180601806018]),(packedWord [0xf9fe7f9c0, 0x0]),(packedWord [0x18060, 0x1806018f9fe7f9c1, 0x8060180601806018]),4096,0,4096⟩,⟨1023410176,(packedWord [0xfff, 0xfffffff000000000, 0x0]),(packedWord [0x20080, 0x2008020080200802, 0x80200802008020]),(packedWord [0xf7f, 0xdff7fdf000000000, 0x0]),(packedWord [0x20f7f, 0xdff7fdf080200802, 0x80200802008020]),0,0,0⟩,⟨65498251264,(packedWord [0x3ff000, 0x0, 0x0]),(packedWord [0x3c0f03, 0xc0f03c0f03c0f03c, 0xf03c0f03c0f03c0]),(packedWord [0x3f000, 0x0, 0x0]),(packedWord [0x3ff03, 0xc0f03c0f03c0f03c, 0xf03c0f03c0f03c0]),64,0,64⟩,⟨1090785281,(packedWord [0x3ff000000000, 0xffc00003ff]),(packedWord [0x48120, 0x4812048120481204, 0x8120481204812048]),(packedWord [0x3b7000000000, 0xedc00003b7]),(packedWord [0x48120, 0x48123b7120481204, 0x812048edc48123b7]),0,0,0⟩,⟨4363141124,(packedWord [0x3ff000, 0xffc0000000ffc0, 0x3ff00000ffc00]),0x0,(packedWord [0x3ff000, 0xffc0000000ffc0, 0x3ff00000ffc00]),(packedWord [0x3ff000, 0xffc0000000ffc0, 0x3ff00000ffc00]),65,0,65⟩,⟨8726282248,(packedWord [0x3, 0xff00000003ff0000, 0xffc000000000000]),(packedWord [0x81204, 0x8120481204812048, 0x1204812048120481]),(packedWord [0x3, 0x7e000000037e0000, 0xdf8000000000000]),(packedWord [0x81207, 0x7e204812077e2048, 0x1df8812048120481]),0,0,0⟩,⟨17452564496,(packedWord [0xffc00003f, 0xf00000003ff00000]),(packedWord [0x120481, 0x2048120481204812, 0x481204812048120]),(packedWord [0xb7c00002d, 0xf00000002df00000]),(packedWord [0x120481, 0x2048120b7d20482d, 0xf48120482df48120]),0,0,0⟩,⟨34905128992,(packedWord [0xffc, 0x0, 0x0]),(packedWord [0x21685a, 0x1685a1685a1685a1, 0x685a1685a1685a16]),(packedWord [0x7a4, 0x0, 0x0]),(packedWord [0x2167a6, 0x1685a1685a1685a1, 0x685a1685a1685a16]),0,0,0⟩]

abbrev fn_60 (k : ℕ) (s : St) : Bool := !noptF 66537902141 5057400853 61480501288 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 k s.ls s.pz s.ws

abbrev rs_60 : List St := (inpw_60.sublists.filter (okRoot (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8788064 10)).map (fun l => ⟨0, Nat.sub 8788064 (sumC l), l⟩)

def inpw_61 : List W := [⟨63,0x3ffffffffff,(packedWord [0x1c0070, 0x1c007001c007001, 0xc007001c007001c0, 0x7001c007001c007]),0x3ff8ffe3ff8,(packedWord [0x1c0070, 0x1c007001c007001, 0xc007001c007001c0, 0x7001fff8ffe3ff8]),0,0,0⟩,⟨4032,0x3ffffffc0000000000,(packedWord [0x1e00780, 0x1e007801e007801e, 0x7801e007801e00, 0x7801e007801e0078]),0x3f87fe1c0000000000,(packedWord [0x1e00780, 0x1e007801e007801e, 0x7801e007801e3f, 0x87fe1c07801e0078]),262144,0,262144⟩,⟨258048,(packedWord [0x3fffffffffffffc0, 0x0]),(packedWord [0x6001800, 0x6001800600180060, 0x180060018006001, 0x8006001800600180]),(packedWord [0x3e7ff9ffe7ff9fc0, 0x0]),(packedWord [0x6001800, 0x6001800600180060, 0x3e7ff9ffe7ff9fc1, 0x8006001800600180]),0,0,0⟩,⟨16515072,(packedWord [0xffffffffff, 0xc000000000000000, 0x0]),(packedWord [0x3800e003, 0x800e003800e00380, 0xe003800e003800e, 0x3800e003800e00]),(packedWord [0xc7ff1ffc7f, 0xc000000000000000, 0x0]),(packedWord [0x3800e003, 0x800e00c7ff1ffc7f, 0xce003800e003800e, 0x3800e003800e00]),0,0,0⟩,⟨1056964608,(packedWord [0xffffffff, 0xffffff0000000000, 0x0, 0x0]),(packedWord [0xc003000c, 0x3000c003000c00, 0x3000c003000c0030, 0xc003000c003000]),(packedWord [0x3ffcfff3, 0xffcfff0000000000, 0x0, 0x0]),(packedWord [0x3ffcfff3, 0xffcfffc003000c00, 0x3000c003000c0030, 0xc003000c003000]),0,0,0⟩,⟨17043521,(packedWord [0x3fff0000000000, 0xfffc0, 0x3fff]),(packedWord [0x8202080, 0x8202080820208082, 0x208082020808202, 0x808202080820208]),(packedWord [0x3df70000000000, 0xf7dc0, 0x3df7]),(packedWord [0x8202080, 0x823df70820208082, 0x2080820208f7dc2, 0x808202080823df7]),0,0,0⟩,⟨34087042,0x0,(packedWord [0x52454915, 0x2454915245491524, 0x5491524549152454, 0x9152454915245491]),0x0,(packedWord [0x52454915, 0x2454915245491524, 0x5491524549152454, 0x9152454915245491]),4160,0,4160⟩,⟨68174084,(packedWord [0xf, 0xffc0000000000fff, 0xc0000003fff00000, 0xfffc000fffc000]),0x0,(packedWord [0xf, 0xffc0000000000fff, 0xc0000003fff00000, 0xfffc000fffc000]),(packedWord [0xf, 0xffc0000000000fff, 0xc0000003fff00000, 0xfffc000fffc000]),266241,0,266241⟩,⟨136348168,(packedWord [0x3fff0, 0x3fff000, 0xfffc0000003f, 0xff00000000000000]),(packedWord [0x80020, 0x80020008002000, 0x8002000800200080, 0x200080020008002]),(packedWord [0x3ffd0, 0x3ffd000, 0xfff40000003f, 0xfd00000000000000]),(packedWord [0xbffd0, 0x8002000bffd000, 0x8002fff4002000bf, 0xfd00080020008002]),0,0,0⟩,⟨272696336,(packedWord [0xfffc000000, 0x3fff000000000000, 0x3fff0000000]),(packedWord [0x80820208, 0x820208082020808, 0x2020808202080820, 0x2080820208082020]),(packedWord [0x7f7c000000, 0x1fdf000000000000, 0x1fdf0000000]),(packedWord [0x80820208, 0x820207f7e020808, 0x1fdf808202080820, 0x208081fdf8082020]),0,0,0⟩,⟨545392672,(packedWord [0xfffc0000, 0x0, 0x0, 0x0]),(packedWord [0x25109442, 0x5109442510944251, 0x944251094425109, 0x4425109442510944]),(packedWord [0xdaec0000, 0x0, 0x0, 0x0]),(packedWord [0xdaec9442, 0x5109442510944251, 0x944251094425109, 0x4425109442510944]),0,0,0⟩]

abbrev fn_61 (k : ℕ) (s : St) : Bool := !noptF 1073741823 762434325 311307498 (packedWord [0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 k s.ls s.pz s.ws

abbrev rs_61 : List St := (inpw_61.sublists.filter (okRoot (packedWord [0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8788000 11)).map (fun l => ⟨0, Nat.sub 8788000 (sumC l), l⟩)

def inpw_62 : List W := [⟨59,0x3fffffffff,(packedWord [0x1, 0xc0003800070000e0, 0x1c000380007000, 0xe0001c000380007]),0x3fffc7fff8,(packedWord [0x1, 0xc0003800070000e0, 0x1c000380007000, 0xe0001ffffc7fff8]),0,0,0⟩,⟨3776,0x1ffffc000000000,(packedWord [0x1e, 0x3c00078000f00, 0x1e0003c00078000, 0xf0001e0003c00078]),0x1ffe1c000000000,(packedWord [0x1e, 0x3c00078000f00, 0x1e0003c00078000, 0xf1ffe1c003c00078]),4096,0,4096⟩,⟨241664,(packedWord [0x3ffffffffffff, 0xfe00000000000000]),(packedWord [0x60, 0xc000180003000, 0x60000c000180003, 0x60000c000180]),(packedWord [0x3ff3fffe7fffc, 0xfe00000000000000]),(packedWord [0x60, 0xc000180003000, 0x603ff3fffe7fffc, 0xfe0060000c000180]),0,0,0⟩,⟨15466496,(packedWord [0xffffff, 0xfffc000000000000, 0x0]),(packedWord [0x380, 0x70000e0001c000, 0x3800070000e0001c, 0x3800070000e00]),(packedWord [0xfe3fff, 0xc7fc000000000000, 0x0]),(packedWord [0x380, 0x70000e00fe3fff, 0xc7fc070000e0001c, 0x3800070000e00]),0,0,0⟩,⟨989855744,(packedWord [0x1ffff, 0xffffffffff000000, 0x0, 0x0]),(packedWord [0xc00, 0x180003000060000, 0xc000180003000060, 0xc000180003000]),(packedWord [0x1f3ff, 0xfe7fffcfff000000, 0x0, 0x0]),(packedWord [0x1f3ff, 0xfe7fffcfff060000, 0xc000180003000060, 0xc000180003000]),0,0,0⟩,⟨63350767616,0x0,(packedWord [0x1f000, 0x3e0007c000f8001f, 0x3e0007c000f80, 0x1f0003e0007c000]),0x0,(packedWord [0x1f000, 0x3e0007c000f8001f, 0x3e0007c000f80, 0x1f0003e0007c000]),262208,0,262208⟩,⟨1090785345,(packedWord [0x7ffff000000, 0xfff, 0xfe0000000007ffff]),(packedWord [0x1082, 0x210404208084101, 0x820210404208084, 0x1010820210404208]),(packedWord [0x7bdf7000000, 0xf7b, 0xee0000000007bdf7]),(packedWord [0x1082, 0x21047bdf7084101, 0x820210404208f7b, 0xee1082021047bdf7]),0,0,0⟩,⟨2181570690,0x0,(packedWord [0x2524, 0x44a4889491129222, 0x52444a4889491129, 0x22252444a4889491]),0x0,(packedWord [0x2524, 0x44a4889491129222, 0x52444a4889491129, 0x22252444a4889491]),262145,0,262145⟩,⟨8726282760,(packedWord [0x3ffff8000000001f, 0xfffc00007ffff000, 0x1ffffc000000000]),(packedWord [0x4000, 0x8800110002200044, 0x8800110002200, 0x440008800110002]),(packedWord [0x37ffe8000000001b, 0xfff400006fffd000, 0x1bfff4000000000]),(packedWord [0x4000, 0xb7ffe9000220005b, 0xfff480016fffd200, 0x5bfff4800110002]),0,0,0⟩,⟨17452565520,(packedWord [0xffffe0, 0x3ffff80000000, 0x3ffff80000]),(packedWord [0x8808, 0x1101022020440408, 0x8081101022020440, 0x4088081101022020]),(packedWord [0xbbfbe0, 0x2efef80000000, 0x2efef80000]),(packedWord [0x8808, 0x1101022020bbfbe8, 0x8082efefa2020440, 0x4088082efefa2020]),0,0,0⟩,⟨34905131040,(packedWord [0x1ffff, 0xc000000000000000, 0x0, 0x0]),(packedWord [0x10251, 0x204a240944812890, 0x251204a240944812, 0x890251204a240944]),(packedWord [0xfdae, 0xc000000000000000, 0x0, 0x0]),(packedWord [0xfdae, 0xe04a240944812890, 0x251204a240944812, 0x890251204a240944]),0,0,0⟩]

abbrev fn_62 (k : ℕ) (s : St) : Bool := !noptF 64356335355 694260241 63662075114 (packedWord [0x1ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 k s.ls s.pz s.ws

abbrev rs_62 : List St := (inpw_62.sublists.filter (okRoot (packedWord [0x1ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8783904 11)).map (fun l => ⟨0, Nat.sub 8783904 (sumC l), l⟩)

def inpw_63 : List W := [⟨61,0x7fffffffff,(packedWord [0x30018, 0xc006003001800c, 0x6003001800c006, 0x3001800c006003]),0x7ff3ff9ffc,(packedWord [0x30018, 0xc006003001800c, 0x6003001800c006, 0x3001fff3ff9ffc]),0,0,0⟩,⟨3904,0x1ffffff8000000000,(packedWord [0x1c00e0, 0x7003801c00e0070, 0x3801c00e0070038, 0x1c00e007003801c]),0x1fe3ff18000000000,(packedWord [0x1c00e0, 0x7003801c00e0070, 0x3801c00e0070039, 0xfe3ff1807003801c]),4096,0,4096⟩,⟨249856,(packedWord [0x1ffffffffffffe, 0x0]),(packedWord [0x200100, 0x800400200100080, 0x400200100080040, 0x200100080040020]),(packedWord [0x1fdffefff7ffbe, 0x0]),(packedWord [0x200100, 0x800400200100080, 0x41fdffefff7ffbe, 0x200100080040020]),0,0,0⟩,⟨15990784,(packedWord [0xfffffff, 0xffe0000000000000, 0x0]),(packedWord [0xc00600, 0x3001800c00600300, 0x1800c00600300180, 0xc006003001800c0]),(packedWord [0xf9ffcff, 0xe7e0000000000000, 0x0]),(packedWord [0xc00600, 0x3001800c0f9ffcff, 0xe7e0c00600300180, 0xc006003001800c0]),0,0,0⟩,⟨1023410176,(packedWord [0xffff, 0xfffffffff0000000, 0x0, 0x0]),(packedWord [0x1000800, 0x4002001000800400, 0x2001000800400200, 0x1000800400200100]),(packedWord [0xf7ff, 0xbffdffeff0000000, 0x0, 0x0]),(packedWord [0x100f7ff, 0xbffdffeff0800400, 0x2001000800400200, 0x1000800400200100]),0,0,0⟩,⟨65498251264,(packedWord [0x1fff0000, 0x0, 0x0, 0x0]),(packedWord [0x1e00f007, 0x803c01e00f007803, 0xc01e00f007803c01, 0xe00f007803c01e00]),(packedWord [0x1ff0000, 0x0, 0x0, 0x0]),(packedWord [0x1fff007, 0x803c01e00f007803, 0xc01e00f007803c01, 0xe00f007803c01e00]),262208,0,262208⟩,⟨1090785345,(packedWord [0x1fff0000000, 0x3ffe, 0x1fff]),(packedWord [0x2441220, 0x9104882441220910, 0x4882441220910488, 0x2441220910488244]),(packedWord [0x1dbb0000000, 0x3b76, 0x1dbb]),(packedWord [0x2441220, 0x910489dbb1220910, 0x4882441220913b76, 0x2441220910489dbb]),0,0,0⟩,⟨4363141380,(packedWord [0x1fff0000, 0x3ffe0000000003, 0xffe0000007ffc000, 0xfff8003ffe000]),0x0,(packedWord [0x1fff0000, 0x3ffe0000000003, 0xffe0000007ffc000, 0xfff8003ffe000]),(packedWord [0x1fff0000, 0x3ffe0000000003, 0xffe0000007ffc000, 0xfff8003ffe000]),262145,0,262145⟩,⟨8726282760,(packedWord [0x7, 0xffc0000000007ffc, 0xfff8000001, 0xfff0000000000000]),(packedWord [0x4012009, 0x48024012009004, 0x8024012009004802, 0x4012009004802401]),(packedWord [0x6, 0xff80000000006ff8, 0xdff0000001, 0xbfe0000000000000]),(packedWord [0x401200e, 0xff8802401200eff8, 0x802401dff1004803, 0xbfe2009004802401]),0,0,0⟩,⟨17452565520,(packedWord [0xfff8000, 0x1fff0000000000, 0x7ffc000000]),(packedWord [0x9084842, 0x4212109084842421, 0x2109084842421210, 0x9084842421210908]),(packedWord [0xb7b8000, 0x16f70000000000, 0x5bdc000000]),(packedWord [0x9084842, 0x421210908b7ba421, 0x2116f74842421210, 0x9084845bdd210908]),0,0,0⟩,⟨34905131040,(packedWord [0xfff8, 0x0, 0x0, 0x0]),(packedWord [0x10b28594, 0x2ca1650b285942ca, 0x1650b285942ca165, 0xb285942ca1650b2]),(packedWord [0x7a68, 0x0, 0x0, 0x0]),(packedWord [0x10b27a6c, 0x2ca1650b285942ca, 0x1650b285942ca165, 0xb285942ca1650b2]),0,0,0⟩]

abbrev fn_63 (k : ℕ) (s : St) : Bool := !noptF 66537906045 5057401621 61480504424 (packedWord [0x1fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 k s.ls s.pz s.ws

abbrev rs_63 : List St := (inpw_63.sublists.filter (okRoot (packedWord [0x1fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8783904 11)).map (fun l => ⟨0, Nat.sub 8783904 (sumC l), l⟩)

def inpw_64 : List W := [⟨63,0x1fffffffffff,(packedWord [0x1c0038, 0x7000e001c00380, 0x7000e001c003800, 0x7000e001c0038007]),0x1ffe3ffc7ff8,(packedWord [0x1c0038, 0x7000e001c00380, 0x7000e001c003800, 0x7000fffe3ffc7ff8]),0,0,0⟩,⟨258048,(packedWord [0x1ffffffffff, 0xffffe00000000000]),(packedWord [0x6000c0, 0x180030006000c00, 0x180030006000c001, 0x80030006000c0018]),(packedWord [0x1ff9fff3ffe, 0x7ffce00000000000]),(packedWord [0x6000c0, 0x180030006000c00, 0x180031ff9fff3ffe, 0x7ffce006000c0018]),0,0,0⟩,⟨16515072,(packedWord [0x3fffff, 0xfffffe0000000000, 0x0]),(packedWord [0x3800700, 0xe001c0038007000, 0xe001c0038007000e, 0x1c0038007000e0]),(packedWord [0x3f8fff, 0x1ffe3e0000000000, 0x0]),(packedWord [0x3800700, 0xe001c00383f8fff, 0x1ffe3e038007000e, 0x1c0038007000e0]),0,0,0⟩,⟨1056964608,(packedWord [0x3ffff, 0xffffffffffc00000, 0x0, 0x0]),(packedWord [0xc001800, 0x30006000c0018003, 0x6000c00180030, 0x6000c001800300]),(packedWord [0x3e7ff, 0xcfff9fff3fc00000, 0x0, 0x0]),(packedWord [0xc03e7ff, 0xcfff9fff3fc18003, 0x6000c00180030, 0x6000c001800300]),0,0,0⟩,⟨67645734912,(packedWord [0x1fffc0000, 0x0, 0x0, 0x0]),(packedWord [0x1f003e007, 0xc00f801f003e007c, 0xf801f003e007c0, 0xf801f003e007c00]),(packedWord [0xffc0000, 0x0, 0x0, 0x0]),(packedWord [0xfffe007, 0xc00f801f003e007c, 0xf801f003e007c0, 0xf801f003e007c00]),4096,0,4096⟩,⟨1090785281,(packedWord [0x1fffc00000, 0x0, 0xfffe00000007fff]),(packedWord [0x10802100, 0x4200840108021004, 0x2008401080210042, 0x84010802100420]),(packedWord [0x1ef7c00000, 0x0, 0xf7be00000007bdf]),(packedWord [0x10802100, 0x4200841ef7c21004, 0x2008401080210042, 0xf7be10802107bdf]),0,0,0⟩,⟨2181570562,0x0,(packedWord [0x25244a48, 0x949129225244a489, 0x49129225244a4894, 0x9129225244a48949]),0x0,(packedWord [0x25244a48, 0x949129225244a489, 0x49129225244a4894, 0x9129225244a48949]),262208,0,262208⟩,⟨4363141124,(packedWord [0x1fffc0000, 0xfffe000000000, 0xfffe00000007ff, 0xf00000003fff8000]),0x0,(packedWord [0x1fffc0000, 0xfffe000000000, 0xfffe00000007ff, 0xf00000003fff8000]),(packedWord [0x1fffc0000, 0xfffe000000000, 0xfffe00000007ff, 0xf00000003fff8000]),266241,0,266241⟩,⟨8726282248,(packedWord [0x7, 0xfff000000000007f, 0xff00000003fff800, 0x0]),(packedWord [0x40088011, 0x22004400880110, 0x220044008801100, 0x2200440088011002]),(packedWord [0x6, 0xffd000000000006f, 0xfd000000037fe800, 0x0]),(packedWord [0x40088016, 0xffd200440088016f, 0xfd2004400b7fe900, 0x2200440088011002]),0,0,0⟩,⟨17452564496,(packedWord [0x3fff80, 0x1fffc000000, 0x1fffc0000000]),(packedWord [0x88011002, 0x2004400880110022, 0x44008801100220, 0x440088011002200]),(packedWord [0x2eff80, 0x177fc000000, 0x177fc0000000]),(packedWord [0x88011002, 0x20044008802effa2, 0x440177fd100220, 0x440177fd1002200]),0,0,0⟩,⟨34905128992,(packedWord [0x3fff8, 0x0, 0x0, 0x0]),(packedWord [0x1025204a4, 0x948129025204a40, 0x948129025204a409, 0x48129025204a4094]),(packedWord [0x1fb58, 0x0, 0x0, 0x0]),(packedWord [0x10251fb5c, 0x948129025204a40, 0x948129025204a409, 0x48129025204a4094]),0,0,0⟩]

abbrev fn_64 (k : ℕ) (s : St) : Bool := !noptF 68719472703 5057400853 63662071850 (packedWord [0x1ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 k s.ls s.pz s.ws

abbrev rs_64 : List St := (inpw_64.sublists.filter (okRoot (packedWord [0x1ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8788000 11)).map (fun l => ⟨0, Nat.sub 8788000 (sumC l), l⟩)

def inpw_65 : List W := [⟨63,0x1ffffffffffffff,(packedWord [0x70000e0001c00, 0x3800070000e0001, 0xc0003800070000e0, 0x1c000380007000, 0xe0001c000380007]),0x1fffe3fffc7fff8,(packedWord [0x70000e0001c00, 0x3800070000e0001, 0xc0003800070000e0, 0x1c000380007000, 0xffffe3fffc7fff8]),0,0,0⟩,⟨4032,(packedWord [0x7fffffff, 0xfe00000000000000]),(packedWord [0x78000f0001e000, 0x3c00078000f0001e, 0x3c00078000f00, 0x1e0003c00078000, 0xf0001e0003c00078]),(packedWord [0x7ff87fff, 0xe00000000000000]),(packedWord [0x78000f0001e000, 0x3c00078000f0001e, 0x3c00078000f00, 0x1e0003c7ff87fff, 0xe001e0003c00078]),262144,0,262144⟩,⟨258048,(packedWord [0x7ffffffffff, 0xffffffff80000000, 0x0]),(packedWord [0x180003000060000, 0xc000180003000060, 0xc000180003000, 0x60000c000180003, 0x60000c000180]),(packedWord [0x7fe7fffcfff, 0xf9ffff3f80000000, 0x0]),(packedWord [0x180003000060000, 0xc000180003000060, 0xc07fe7fffcfff, 0xf9ffff3f80180003, 0x60000c000180]),0,0,0⟩,⟨16515072,(packedWord [0xfffffffff, 0xfffff80000000000, 0x0, 0x0]),(packedWord [0xe0001c000380007, 0xe0001c000380, 0x70000e0001c000, 0x3800070000e0001c, 0x3800070000e00]),(packedWord [0xfe3fffc7f, 0xff8ff80000000000, 0x0, 0x0]),(packedWord [0xe0001c000380007, 0xe00fe3fffc7f, 0xff8ff80e0001c000, 0x3800070000e0001c, 0x3800070000e00]),0,0,0⟩,⟨1056964608,(packedWord [0xffffffffffff, 0xfffffff000000000, 0x0, 0x0, 0x0]),(packedWord [0x3000060000c00018, 0x3000060000c00, 0x180003000060000, 0xc000180003000060, 0xc000180003000]),(packedWord [0xf9ffff3fffe7, 0xfffcfff000000000, 0x0, 0x0, 0x0]),(packedWord [0x3000f9ffff3fffe7, 0xfffcfff060000c00, 0x180003000060000, 0xc000180003000060, 0xc000180003000]),0,0,0⟩,⟨67645734912,(packedWord [0x7, 0xffff000000000000, 0x0, 0x0, 0x0, 0x0]),(packedWord [0x7, 0xc000f8001f0003e0, 0x7c000f8001f000, 0x3e0007c000f8001f, 0x3e0007c000f80, 0x1f0003e0007c000]),(packedWord [0x3fff000000000000, 0x0, 0x0, 0x0, 0x0]),(packedWord [0x3ffff8001f0003e0, 0x7c000f8001f000, 0x3e0007c000f8001f, 0x3e0007c000f80, 0x1f0003e0007c000]),1,0,1⟩,⟨1090785345,(packedWord [0x7ffff000000000, 0x0, 0x3ffff80000000, 0x7ffff]),(packedWord [0x4208084101082021, 0x404208084101082, 0x210404208084101, 0x820210404208084, 0x1010820210404208]),(packedWord [0x7bdf7000000000, 0x0, 0x3defb80000000, 0x7bdf7]),(packedWord [0x4208084101082021, 0x47bdf7084101082, 0x210404208084101, 0x823defb84208084, 0x101082021047bdf7]),0,0,0⟩,⟨2181570690,0x0,(packedWord [0x949112922252444a, 0x4889491129222524, 0x44a4889491129222, 0x52444a4889491129, 0x22252444a4889491]),0x0,(packedWord [0x949112922252444a, 0x4889491129222524, 0x44a4889491129222, 0x52444a4889491129, 0x22252444a4889491]),4096,0,4096⟩,⟨4363141380,(packedWord [0x7, 0xffff0000000003ff, 0xff80000000000000, 0x3ffff8000000001f, 0xfffc000000000fff, 0xfe00003ffff80000]),0x0,(packedWord [0x7, 0xffff0000000003ff, 0xff80000000000000, 0x3ffff8000000001f, 0xfffc000000000fff, 0xfe00003ffff80000]),(packedWord [0x7, 0xffff0000000003ff, 0xff80000000000000, 0x3ffff8000000001f, 0xfffc000000000fff, 0xfe00003ffff80000]),64,0,64⟩,⟨8726282760,(packedWord [0x1ffffc00, 0x1ffff, 0xc000000000ffffe0, 0x7ffff000, 0x0]),(packedWord [0x1, 0x2200044000880, 0x110002200044000, 0x8800110002200044, 0x8800110002200, 0x440008800110002]),(packedWord [0x1bfff400, 0x1bfff, 0x4000000000dfffa0, 0x6fffd000, 0x0]),(packedWord [0x1, 0x220005bfff480, 0x11000220005bfff, 0x4800110002dfffa4, 0x880016fffd200, 0x440008800110002]),0,0,0⟩,⟨17452565520,(packedWord [0xffffe0000, 0x7ffff000000, 0x0, 0x1ffffc000000000]),(packedWord [0x2, 0x2020440408808110, 0x1022020440408808, 0x1101022020440408, 0x8081101022020440, 0x4088081101022020]),(packedWord [0xbbfbe0000, 0x5dfdf000000, 0x0, 0x177f7c000000000]),(packedWord [0x2, 0x2020440408808110, 0x1022020bbfbe8808, 0x110105dfdf440408, 0x8081101022020440, 0x4177f7d101022020]),0,0,0⟩,⟨34905131040,(packedWord [0xffffe0000000, 0x0, 0x0, 0x0, 0x0]),(packedWord [0x4, 0x944812890251204, 0xa240944812890251, 0x204a240944812890, 0x251204a240944812, 0x890251204a240944]),(packedWord [0x7ed760000000, 0x0, 0x0, 0x0, 0x0]),(packedWord [0x4, 0x9447ed770251204, 0xa240944812890251, 0x204a240944812890, 0x251204a240944812, 0x890251204a240944]),0,0,0⟩]

abbrev fn_65 (k : ℕ) (s : St) : Bool := !noptF 68719476735 5057401621 63662075114 (packedWord [0x7, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 k s.ls s.pz s.ws

abbrev rs_65 : List St := (inpw_65.sublists.filter (okRoot (packedWord [0x7, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8521760 12)).map (fun l => ⟨0, Nat.sub 8521760 (sumC l), l⟩)

def nd43Kids : List St := rs_43.flatMap (kidsL 1005563963 (packedWord [0xfffffffff, 0xffffffffffffffff]) 8521760 8)

def nd49Kids : List St := rs_49.flatMap (kidsL 62174761017 (packedWord [0xfffffffff, 0xffffffffffffffff]) 8521760 8)

def nd52Kids : List St := rs_52.flatMap (kidsL 64340865083 (packedWord [0xffffffff, 0xffffffffffffffff]) 8521760 7)

def nd57Kids : List St := rs_57.flatMap (kidsL 1005567739 (packedWord [0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 9)

def nd57At0List : List St := ((nd57Kids.drop 0).take 1)

def nd57At0Kids : List St := nd57At0List.flatMap (kidsL 1005567739 (packedWord [0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8)

def nd58Kids : List St := rs_58.flatMap (kidsL 1039654781 (packedWord [0xffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 9)

def nd58At87List : List St := ((nd58Kids.drop 87).take 1)

def nd58At87Kids : List St := nd58At87List.flatMap (kidsL 1039654781 (packedWord [0xffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8)

def nd59Kids : List St := rs_59.flatMap (kidsL 64356331579 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (packedWord [0x8208208208208208, 0x2082082082082082, 0x820820820820820]) 9)

def nd59At0List : List St := ((nd59Kids.drop 0).take 1)

def nd59At0Kids : List St := nd59At0List.flatMap (kidsL 64356331579 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (packedWord [0x8208208208208208, 0x2082082082082082, 0x820820820820820]) 8)

def nd59At2List : List St := ((nd59Kids.drop 2).take 1)

def nd59At2Kids : List St := nd59At2List.flatMap (kidsL 64356331579 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (packedWord [0x8208208208208208, 0x2082082082082082, 0x820820820820820]) 8)

def nd59At3List : List St := ((nd59Kids.drop 3).take 1)

def nd59At3Kids : List St := nd59At3List.flatMap (kidsL 64356331579 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (packedWord [0x8208208208208208, 0x2082082082082082, 0x820820820820820]) 8)

def nd59At15List : List St := ((nd59Kids.drop 15).take 1)

def nd59At15Kids : List St := nd59At15List.flatMap (kidsL 64356331579 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (packedWord [0x8208208208208208, 0x2082082082082082, 0x820820820820820]) 8)

def nd59At15At7List : List St := ((nd59At15Kids.drop 7).take 1)

def nd59At15At7Kids : List St := nd59At15At7List.flatMap (kidsL 64356331579 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (packedWord [0x8208208208208208, 0x2082082082082082, 0x820820820820820]) 7)

def nd59At16List : List St := ((nd59Kids.drop 16).take 1)

def nd59At16Kids : List St := nd59At16List.flatMap (kidsL 64356331579 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (packedWord [0x8208208208208208, 0x2082082082082082, 0x820820820820820]) 8)

def nd59At19List : List St := ((nd59Kids.drop 19).take 1)

def nd59At19Kids : List St := nd59At19List.flatMap (kidsL 64356331579 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (packedWord [0x8208208208208208, 0x2082082082082082, 0x820820820820820]) 8)

def nd59At21List : List St := ((nd59Kids.drop 21).take 1)

def nd59At21Kids : List St := nd59At21List.flatMap (kidsL 64356331579 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (packedWord [0x8208208208208208, 0x2082082082082082, 0x820820820820820]) 8)

def nd59At22List : List St := ((nd59Kids.drop 22).take 1)

def nd59At22Kids : List St := nd59At22List.flatMap (kidsL 64356331579 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (packedWord [0x8208208208208208, 0x2082082082082082, 0x820820820820820]) 8)

def nd59At25List : List St := ((nd59Kids.drop 25).take 1)

def nd59At25Kids : List St := nd59At25List.flatMap (kidsL 64356331579 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (packedWord [0x8208208208208208, 0x2082082082082082, 0x820820820820820]) 8)

def nd60Kids : List St := rs_60.flatMap (kidsL 66537902141 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sequentialKernelReplay :
    (checkNode 2928651 2134017 794634 0xfffff 0 0 4 [] inpw_0 = true) ∧
    ((rs_0).all (fn_0 4) = true) ∧
    (checkNode 6555225 6291985 263240 0xfffff 0 0 5 [] inpw_1 = true) ∧
    ((rs_1).all (fn_1 5) = true) ∧
    (checkNode 425984025 157286417 268697608 0x3ffff 0 0 5 [] inpw_4 = true) ∧
    ((rs_4).all (fn_4 5) = true) ∧
    (checkNode 6657625 6394385 263240 0xffffffff 32 32 6 [(6555225,6)] inpw_9 = true) ∧
    ((rs_9).all (fn_9 6) = true) ∧
    (checkNode 460062747 157286417 302776330 0xfffffffff 32 32 6 [(425984025,6)] inpw_11 = true) ∧
    ((rs_11).all (fn_11 6) = true) ∧
    (checkNode 698781737 689999873 8781864 0x7ffffffff 32 32 5 [(10915881,5)] inpw_13 = true) ∧
    ((rs_13).all (fn_13 5) = true) ∧
    (checkNode 869007411 557842449 311164962 0x7ffffffff 32 32 6 [(834928689,6)] inpw_14 = true) ∧
    ((rs_14).all (fn_14 6) = true) ∧
    (checkNode 971243577 694157329 277086248 0x7ffffffff 32 32 6 [(425984025,6)] inpw_18 = true) ∧
    ((rs_18).all (fn_18 6) = true) ∧
    (checkNode 15708219 6393873 9314346 0xffffffffffffff 32 32 5 [(2928651,5)] inpw_27 = true) ∧
    ((rs_27).all (fn_27 5) = true) ∧
    (checkNode 15994749 7340821 8653928 0xffffffffffffff 32 32 7 [(7604061,7)] inpw_28 = true) ∧
    ((rs_28).all (fn_28 7) = true) ∧
    (checkNode 426088025 157389329 268698696 0x3ffffffffffff 32 32 7 [(6657625,7)] inpw_29 = true) ∧
    ((rs_29).all (fn_29 7) = true) ∧
    (checkNode 1005322299 694157329 311164970 0xffffffffffffff 32 32 7 [(460062747,7)] inpw_31 = true) ∧
    ((rs_31).all (fn_31 7) = true) ∧
    (checkNode 1023414141 754975509 268438632 0x3fffffffffffff 32 32 7 [(486541149,7)] inpw_33 = true) ∧
    ((rs_33).all (fn_33 7) = true) ∧
    (checkNode 732868651 689999873 42868778 0x7fffffffffffffff 32 32 6 [(698781737,6)] inpw_35 = true) ∧
    ((rs_35).all (fn_35 6) = true) ∧
    (checkNode 971477049 694259729 277217320 0xfffffffffffffff 8521760 9050209 8 [(956534841,7),(971243577,7),(971476992,7),(425984025,6)] inpw_36 = true) ∧
    ((rs_36).all (fn_36 8) = true) ∧
    (checkNode 62159818809 687968273 61471850536 0xffffffffffffffff 32 32 7 [(956534841,7)] inpw_37 = true) ∧
    ((rs_37).all (fn_37 7) = true) ∧
    (checkNode 62174527545 694157329 61480370216 0x7fffffffffffffff 32 32 7 [(971243577,7)] inpw_38 = true) ∧
    ((rs_38).all (fn_38 7) = true) ∧
    (checkNode 27269633625 157389329 27112244296 0xffffffffffffffffffff 32 32 8 [(426088025,8)] inpw_40 = true) ∧
    ((rs_40).all (fn_40 8) = true) ∧
    (checkNode 460175067 157389329 302785738 (packedWord [0xfffffffff, 0xffffffffffffffff]) 32 32 8 [(426088025,8)] inpw_41 = true) ∧
    ((rs_41).all (fn_41 8) = true) ∧
    (checkNode 971480697 694260241 277220456 (packedWord [0x7ffffffff, 0xffffffffffffffff]) 32 32 9 [(971477049,9)] inpw_42 = true) ∧
    ((rs_42).all (fn_42 9) = true) ∧
    (checkNode 1005563963 694259729 311304234 (packedWord [0xfffffffff, 0xffffffffffffffff]) 8521760 8788064 9 [(971477049,9),(990097467,8),(1005322299,8),(1005563904,8)] inpw_43 = true) ∧
    (rs_43.all (fun s => !isGoalW 694259729 s.ws) = true) ∧
    (((nd43Kids.drop 0).take 118).all (fn_43 8) = true) ∧
    (((nd43Kids.drop 118).take 9).all (fn_43 8) = true) ∧
    (((nd43Kids.drop 127).take 4).all (fn_43 8) = true) ∧
    (((nd43Kids.drop 131).take 37).all (fn_43 8) = true) ∧
    (((nd43Kids.drop 168).take 2).all (fn_43 8) = true) ∧
    ((nd43Kids.drop 170).all (fn_43 8) = true) ∧
    (checkNode 1023663997 755094293 268569704 (packedWord [0x7ffffff, 0xffffffffffffffff]) 32 32 8 [(1023414141,8)] inpw_44 = true) ∧
    ((rs_44).all (fn_44 8) = true) ∧
    (checkNode 1039404925 762315541 277089384 (packedWord [0xffffffff, 0xffffffffffffffff]) 32 32 8 [(15994749,8)] inpw_45 = true) ∧
    ((rs_45).all (fn_45 8) = true) ∧
    (checkNode 29451202587 157388817 29293813770 (packedWord [0x7ffffffff, 0xffffffffffffffff]) 32 32 7 [(460062747,7)] inpw_46 = true) ∧
    ((rs_46).all (fn_46 7) = true) ∧
    (checkNode 46903767083 689999873 46213767210 (packedWord [0x7ffffff, 0xffffffffffffffff]) 32 32 7 [(732868651,7)] inpw_47 = true) ∧
    ((rs_47).all (fn_47 7) = true) ∧
    (checkNode 55630049331 557912081 55072137250 (packedWord [0x7ffffff, 0xffffffffffffffff]) 32 32 7 [(869007411,7)] inpw_48 = true) ∧
    ((rs_48).all (fn_48 7) = true) ∧
    (checkNode 62174761017 694259729 61480501288 (packedWord [0xfffffffff, 0xffffffffffffffff]) 8521760 8788064 9 [(971477049,9),(62159818809,8),(62174527545,8),(62174760960,8)] inpw_49 = true) ∧
    (rs_49.all (fun s => !isGoalW 694259729 s.ws) = true) ∧
    (((nd49Kids.drop 0).take 87).all (fn_49 8) = true) ∧
    (((nd49Kids.drop 87).take 6).all (fn_49 8) = true) ∧
    (((nd49Kids.drop 93).take 2).all (fn_49 8) = true) ∧
    (((nd49Kids.drop 95).take 10).all (fn_49 8) = true) ∧
    (((nd49Kids.drop 105).take 4).all (fn_49 8) = true) ∧
    (((nd49Kids.drop 109).take 24).all (fn_49 8) = true) ∧
    ((nd49Kids.drop 133).all (fn_49 8) = true) ∧
    (checkNode 63366475835 6393873 63360081962 (packedWord [0x7ffffff, 0xffffffffffffffff]) 32 32 6 [(15708219,6)] inpw_51 = true) ∧
    ((rs_51).all (fn_51 6) = true) ∧
    (checkNode 64340865083 687968273 63652896810 (packedWord [0xffffffff, 0xffffffffffffffff]) 8521760 8788000 8 [(990097467,8),(62159818809,8),(956534841,7),(973316154,7)] inpw_52 = true) ∧
    (rs_52.all (fun s => !isGoalW 687968273 s.ws) = true) ∧
    (((nd52Kids.drop 0).take 17).all (fn_52 7) = true) ∧
    (((nd52Kids.drop 17).take 12).all (fn_52 7) = true) ∧
    (((nd52Kids.drop 29).take 27).all (fn_52 7) = true) ∧
    ((nd52Kids.drop 56).all (fn_52 7) = true) ∧
    (checkNode 66521911357 5050060821 61471850536 (packedWord [0xffffffff, 0xffffffffffffffff]) 32 32 8 [(62159818809,8)] inpw_54 = true) ∧
    ((rs_54).all (fn_54 8) = true) ∧
    (checkNode 66537652285 5057282069 61480370216 (packedWord [0x7ffffffff, 0xffffffffffffffff]) 32 32 8 [(1039401021,8)] inpw_55 = true) ∧
    ((rs_55).all (fn_55 8) = true) ∧
    (checkNode 62174764665 694260241 61480504424 (packedWord [0x7fff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8788000 10 [(971480697,10),(62174761017,10),(971477049,9),(27269633625,9)] inpw_56 = true) ∧
    ((rs_56).all (fn_56 10) = true) ∧
    (checkNode 1005567739 694260241 311307498 (packedWord [0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8788000 10 [(971480697,10),(1005563963,10),(971477049,9),(460175067,9)] inpw_57 = true) ∧
    (rs_57.all (fun s => !isGoalW 694260241 s.ws) = true) ∧
    (nd57At0List.all (fun s => !isGoalW 694260241 s.ws) = true) ∧
    (((nd57At0Kids.drop 0).take 21).all (fn_57 8) = true) ∧
    (((nd57At0Kids.drop 21).take 16).all (fn_57 8) = true) ∧
    ((nd57At0Kids.drop 37).all (fn_57 8) = true) ∧
    (((nd57Kids.drop 1).take 10).all (fn_57 9) = true) ∧
    (((nd57Kids.drop 11).take 2).all (fn_57 9) = true) ∧
    (((nd57Kids.drop 13).take 2).all (fn_57 9) = true) ∧
    (((nd57Kids.drop 15).take 5).all (fn_57 9) = true) ∧
    (((nd57Kids.drop 20).take 1).all (fn_57 9) = true) ∧
    (((nd57Kids.drop 21).take 4).all (fn_57 9) = true) ∧
    (((nd57Kids.drop 25).take 4).all (fn_57 9) = true) ∧
    (((nd57Kids.drop 29).take 4).all (fn_57 9) = true) ∧
    (((nd57Kids.drop 33).take 13).all (fn_57 9) = true) ∧
    (((nd57Kids.drop 46).take 7).all (fn_57 9) = true) ∧
    ((nd57Kids.drop 53).all (fn_57 9) = true) ∧
    (checkNode 1039654781 762434325 277220456 (packedWord [0xffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8788064 10 [(971480697,10),(971477049,9),(1023663997,9),(1039404925,9)] inpw_58 = true) ∧
    (rs_58.all (fun s => !isGoalW 762434325 s.ws) = true) ∧
    (((nd58Kids.drop 0).take 84).all (fn_58 9) = true) ∧
    (((nd58Kids.drop 84).take 3).all (fn_58 9) = true) ∧
    (nd58At87List.all (fun s => !isGoalW 762434325 s.ws) = true) ∧
    (((nd58At87Kids.drop 0).take 18).all (fn_58 8) = true) ∧
    (((nd58At87Kids.drop 18).take 21).all (fn_58 8) = true) ∧
    ((nd58At87Kids.drop 39).all (fn_58 8) = true) ∧
    (((nd58Kids.drop 88).take 7).all (fn_58 9) = true) ∧
    (((nd58Kids.drop 95).take 11).all (fn_58 9) = true) ∧
    (((nd58Kids.drop 106).take 50).all (fn_58 9) = true) ∧
    (((nd58Kids.drop 156).take 83).all (fn_58 9) = true) ∧
    (((nd58Kids.drop 239).take 30).all (fn_58 9) = true) ∧
    ((nd58Kids.drop 269).all (fn_58 9) = true) ∧
    (checkNode 64356331579 694259729 63662071850 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (((3188 * 1000000000000000000 + 369135434504514964) * 1000000000000000000 + 210500676909925639) * 1000000000000000000 + 291654330938165280) (((3586 * 1000000000000000000 + 890952037772089035) * 1000000000000000000 + 397791880120678261) * 1000000000000000000 + 299871131858507808) 10 [(1005563963,10),(62174761017,10),(971477049,9),(64340865083,9),(64356331520,9),(990097467,8),(1005322299,8),(1005563904,8),(62159818809,8),(62174527545,8),(62174760960,8),(29451202587,8),(46903767083,8),(55630049331,8),(63265546298,8),(460062747,7),(869007411,7),(869216256,7),(956534841,7),(971243577,7),(971476992,7),(973316154,7),(988282938,7),(27269529625,7),(53448278065,7),(53448478720,7),(61069295672,7),(61083746360,7),(732868651,7),(63366475835,7),(425984025,6),(834928689,6)] inpw_59 = true) ∧
    (rs_59.all (fun s => !isGoalW 694259729 s.ws) = true) ∧
    (nd59At0List.all (fun s => !isGoalW 694259729 s.ws) = true) ∧
    (((nd59At0Kids.drop 0).take 11).all (fn_59 8) = true) ∧
    (((nd59At0Kids.drop 11).take 9).all (fn_59 8) = true) ∧
    ((nd59At0Kids.drop 20).all (fn_59 8) = true) ∧
    (((nd59Kids.drop 1).take 1).all (fn_59 9) = true) ∧
    (nd59At2List.all (fun s => !isGoalW 694259729 s.ws) = true) ∧
    (((nd59At2Kids.drop 0).take 11).all (fn_59 8) = true) ∧
    (((nd59At2Kids.drop 11).take 1).all (fn_59 8) = true) ∧
    (((nd59At2Kids.drop 12).take 7).all (fn_59 8) = true) ∧
    (((nd59At2Kids.drop 19).take 13).all (fn_59 8) = true) ∧
    ((nd59At2Kids.drop 32).all (fn_59 8) = true) ∧
    (nd59At3List.all (fun s => !isGoalW 694259729 s.ws) = true) ∧
    (((nd59At3Kids.drop 0).take 11).all (fn_59 8) = true) ∧
    (((nd59At3Kids.drop 11).take 10).all (fn_59 8) = true) ∧
    (((nd59At3Kids.drop 21).take 5).all (fn_59 8) = true) ∧
    ((nd59At3Kids.drop 26).all (fn_59 8) = true) ∧
    (((nd59Kids.drop 4).take 2).all (fn_59 9) = true) ∧
    (((nd59Kids.drop 6).take 2).all (fn_59 9) = true) ∧
    (((nd59Kids.drop 8).take 7).all (fn_59 9) = true) ∧
    (nd59At15List.all (fun s => !isGoalW 694259729 s.ws) = true) ∧
    (((nd59At15Kids.drop 0).take 4).all (fn_59 8) = true) ∧
    (((nd59At15Kids.drop 4).take 3).all (fn_59 8) = true) ∧
    (nd59At15At7List.all (fun s => !isGoalW 694259729 s.ws) = true) ∧
    (((nd59At15At7Kids.drop 0).take 14).all (fn_59 7) = true) ∧
    (((nd59At15At7Kids.drop 14).take 15).all (fn_59 7) = true) ∧
    ((nd59At15At7Kids.drop 29).all (fn_59 7) = true) ∧
    (((nd59At15Kids.drop 8).take 6).all (fn_59 8) = true) ∧
    (((nd59At15Kids.drop 14).take 1).all (fn_59 8) = true) ∧
    (((nd59At15Kids.drop 15).take 7).all (fn_59 8) = true) ∧
    (((nd59At15Kids.drop 22).take 13).all (fn_59 8) = true) ∧
    ((nd59At15Kids.drop 35).all (fn_59 8) = true) ∧
    (nd59At16List.all (fun s => !isGoalW 694259729 s.ws) = true) ∧
    (((nd59At16Kids.drop 0).take 6).all (fn_59 8) = true) ∧
    (((nd59At16Kids.drop 6).take 2).all (fn_59 8) = true) ∧
    (((nd59At16Kids.drop 8).take 6).all (fn_59 8) = true) ∧
    (((nd59At16Kids.drop 14).take 15).all (fn_59 8) = true) ∧
    ((nd59At16Kids.drop 29).all (fn_59 8) = true) ∧
    (((nd59Kids.drop 17).take 2).all (fn_59 9) = true) ∧
    (nd59At19List.all (fun s => !isGoalW 694259729 s.ws) = true) ∧
    (((nd59At19Kids.drop 0).take 13).all (fn_59 8) = true) ∧
    (((nd59At19Kids.drop 13).take 10).all (fn_59 8) = true) ∧
    ((nd59At19Kids.drop 23).all (fn_59 8) = true) ∧
    (((nd59Kids.drop 20).take 1).all (fn_59 9) = true) ∧
    (nd59At21List.all (fun s => !isGoalW 694259729 s.ws) = true) ∧
    (((nd59At21Kids.drop 0).take 3).all (fn_59 8) = true) ∧
    (((nd59At21Kids.drop 3).take 2).all (fn_59 8) = true) ∧
    (((nd59At21Kids.drop 5).take 7).all (fn_59 8) = true) ∧
    (((nd59At21Kids.drop 12).take 12).all (fn_59 8) = true) ∧
    ((nd59At21Kids.drop 24).all (fn_59 8) = true) ∧
    (nd59At22List.all (fun s => !isGoalW 694259729 s.ws) = true) ∧
    (((nd59At22Kids.drop 0).take 14).all (fn_59 8) = true) ∧
    (((nd59At22Kids.drop 14).take 13).all (fn_59 8) = true) ∧
    ((nd59At22Kids.drop 27).all (fn_59 8) = true) ∧
    (((nd59Kids.drop 23).take 1).all (fn_59 9) = true) ∧
    (((nd59Kids.drop 24).take 1).all (fn_59 9) = true) ∧
    (nd59At25List.all (fun s => !isGoalW 694259729 s.ws) = true) ∧
    (((nd59At25Kids.drop 0).take 10).all (fn_59 8) = true) ∧
    (((nd59At25Kids.drop 10).take 10).all (fn_59 8) = true) ∧
    ((nd59At25Kids.drop 20).all (fn_59 8) = true) ∧
    (((nd59Kids.drop 26).take 3).all (fn_59 9) = true) ∧
    (((nd59Kids.drop 29).take 3).all (fn_59 9) = true) ∧
    (((nd59Kids.drop 32).take 3).all (fn_59 9) = true) ∧
    (((nd59Kids.drop 35).take 5).all (fn_59 9) = true) ∧
    (((nd59Kids.drop 40).take 12).all (fn_59 9) = true) ∧
    ((nd59Kids.drop 52).all (fn_59 9) = true) ∧
    (checkNode 66537902141 5057400853 61480501288 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8788064 10 [(62174761017,10),(971477049,9),(66521911357,9),(66537652285,9)] inpw_60 = true) ∧
    (rs_60.all (fun s => !isGoalW 5057400853 s.ws) = true) ∧
    (((nd60Kids.drop 0).take 113).all (fn_60 9) = true) ∧
    (((nd60Kids.drop 113).take 44).all (fn_60 9) = true) ∧
    (((nd60Kids.drop 157).take 73).all (fn_60 9) = true) ∧
    (((nd60Kids.drop 230).take 44).all (fn_60 9) = true) ∧
    ((nd60Kids.drop 274).all (fn_60 9) = true) ∧
    (checkNode 1073741823 762434325 311307498 (packedWord [0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8788000 11 [(1005567739,11),(1039654781,11),(971480697,10),(1005563963,10)] inpw_61 = true) ∧
    ((rs_61).all (fn_61 11) = true) ∧
    (checkNode 64356335355 694260241 63662075114 (packedWord [0x1ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8783904 11 [(62174764665,11),(1005567739,11),(64356331579,11),(971480697,10)] inpw_62 = true) ∧
    ((rs_62).all (fn_62 11) = true) ∧
    (checkNode 66537906045 5057401621 61480504424 (packedWord [0x1fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8783904 11 [(62174764665,11),(1039654781,11),(66537902141,11),(971480697,10)] inpw_63 = true) ∧
    ((rs_63).all (fn_63 11) = true) ∧
    (checkNode 68719472703 5057400853 63662071850 (packedWord [0x1ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8788000 11 [(64356331579,11),(66537902141,11),(1005563963,10),(62174761017,10)] inpw_64 = true) ∧
    ((rs_64).all (fn_64 11) = true) ∧
    (checkNode 68719476735 5057401621 63662075114 (packedWord [0x7, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8521760 12 [(1073741823,12),(64356335355,12),(66537906045,12),(68719472703,12)] inpw_65 = true) ∧
    ((rs_65).all (fn_65 12) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

lemma chk_0 : checkNode 2928651 2134017 794634 0xfffff 0 0 4 [] inpw_0 = true := sequentialKernelReplay.1

lemma ok_0 : (rs_0).all (fn_0 4) = true := sequentialKernelReplay.2.1

lemma sub_0 : SubRefute 2928651 4 :=
  prove_submat chk_0 (ball_nil) ok_0
lemma chk_1 : checkNode 6555225 6291985 263240 0xfffff 0 0 5 [] inpw_1 = true := sequentialKernelReplay.2.2.1

lemma ok_1 : (rs_1).all (fn_1 5) = true := sequentialKernelReplay.2.2.2.1

lemma sub_1 : SubRefute 6555225 5 :=
  prove_submat chk_1 (ball_nil) ok_1
def perm_2 : List (Nat × Nat) := [(1, 5), (2, 5), (4, 5), (7, 11), (8, 11), (10, 11), (13, 17), (14, 17), (16, 17), (19, 23), (20, 23), (22, 23), (25, 29), (26, 29), (28, 29), (31, 35), (32, 35), (34, 35)]

theorem mapCells_2 : rearrange perm_2 10915881 = 2928651 := by decide +kernel

theorem mapTarget_2 : rearrange perm_2 (TARGET_FULL &&& 10915881) = TARGET_FULL &&& 2928651 := by decide +kernel

theorem mapInputs_2 : (avM 10915881).image (rearrange perm_2) = avM 2928651 := by decide +kernel

lemma sub_2 : SubRefute 10915881 4 :=
  transferSubRefute perm_2 mapCells_2 mapTarget_2 mapInputs_2 (by decide) sub_0

lemma chk_4 : checkNode 425984025 157286417 268697608 0x3ffff 0 0 5 [] inpw_4 = true := sequentialKernelReplay.2.2.2.2.1

lemma ok_4 : (rs_4).all (fn_4 5) = true := sequentialKernelReplay.2.2.2.2.2.1

lemma sub_4 : SubRefute 425984025 5 :=
  prove_submat chk_4 (ball_nil) ok_4
def perm_5 : List (Nat × Nat) := [(0, 29), (1, 25), (2, 26), (3, 28), (4, 24), (5, 27), (6, 23), (7, 19), (8, 20), (9, 22), (10, 18), (11, 21), (12, 21), (13, 19), (14, 20), (15, 18), (16, 23), (17, 22), (18, 27), (19, 25), (20, 26), (21, 24), (22, 29), (23, 28), (24, 29), (27, 28), (28, 29), (30, 35), (33, 34), (34, 35)]

theorem mapCells_5 : rearrange perm_5 834928689 = 6555225 := by decide +kernel

theorem mapTarget_5 : rearrange perm_5 (TARGET_FULL &&& 834928689) = TARGET_FULL &&& 6555225 := by decide +kernel

theorem mapInputs_5 : (avM 834928689).image (rearrange perm_5) = avM 6555225 := by decide +kernel

lemma sub_5 : SubRefute 834928689 5 :=
  transferSubRefute perm_5 mapCells_5 mapTarget_5 mapInputs_5 (by decide) sub_1

lemma chk_9 : checkNode 6657625 6394385 263240 0xffffffff 32 32 6 [(6555225,6)] inpw_9 = true := sequentialKernelReplay.2.2.2.2.2.2.1

lemma ok_9 : (rs_9).all (fn_9 6) = true := sequentialKernelReplay.2.2.2.2.2.2.2.1

lemma sub_9 : SubRefute 6657625 6 :=
  prove_submat chk_9 (ball_cons sub_1 (ball_nil)) ok_9
def perm_10 : List (Nat × Nat) := [(0, 9), (1, 15), (2, 27), (4, 21), (5, 33), (7, 12), (8, 24), (10, 18), (11, 30), (12, 24), (13, 14), (14, 26), (15, 27), (16, 20), (17, 32), (19, 20), (20, 28), (23, 34), (25, 26), (29, 31), (31, 32)]

theorem mapCells_10 : rearrange perm_10 7604061 = 6657625 := by decide +kernel

theorem mapTarget_10 : rearrange perm_10 (TARGET_FULL &&& 7604061) = TARGET_FULL &&& 6657625 := by decide +kernel

theorem mapInputs_10 : (avM 7604061).image (rearrange perm_10) = avM 6657625 := by decide +kernel

lemma sub_10 : SubRefute 7604061 6 :=
  transferSubRefute perm_10 mapCells_10 mapTarget_10 mapInputs_10 (by decide) sub_9

lemma chk_11 : checkNode 460062747 157286417 302776330 0xfffffffff 32 32 6 [(425984025,6)] inpw_11 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.1

lemma ok_11 : (rs_11).all (fn_11 6) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.1

lemma sub_11 : SubRefute 460062747 6 :=
  prove_submat chk_11 (ball_cons sub_4 (ball_nil)) ok_11
def perm_12 : List (Nat × Nat) := [(0, 9), (1, 15), (2, 21), (4, 27), (5, 33), (6, 10), (7, 16), (8, 22), (9, 27), (10, 28), (11, 34), (12, 22), (13, 14), (14, 20), (15, 21), (16, 26), (17, 32), (18, 28), (19, 22), (20, 28), (21, 27), (22, 24), (23, 30), (24, 26), (25, 28), (29, 31), (30, 34), (31, 32), (32, 34)]

theorem mapCells_12 : rearrange perm_12 486541149 = 6657625 := by decide +kernel

theorem mapTarget_12 : rearrange perm_12 (TARGET_FULL &&& 486541149) = TARGET_FULL &&& 6657625 := by decide +kernel

theorem mapInputs_12 : (avM 486541149).image (rearrange perm_12) = avM 6657625 := by decide +kernel

lemma sub_12 : SubRefute 486541149 6 :=
  transferSubRefute perm_12 mapCells_12 mapTarget_12 mapInputs_12 (by decide) sub_9

lemma chk_13 : checkNode 698781737 689999873 8781864 0x7ffffffff 32 32 5 [(10915881,5)] inpw_13 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.1

lemma ok_13 : (rs_13).all (fn_13 5) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_13 : SubRefute 698781737 5 :=
  prove_submat chk_13 (ball_cons sub_2 (ball_nil)) ok_13
lemma chk_14 : checkNode 869007411 557842449 311164962 0x7ffffffff 32 32 6 [(834928689,6)] inpw_14 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_14 : (rs_14).all (fn_14 6) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_14 : SubRefute 869007411 6 :=
  prove_submat chk_14 (ball_cons sub_5 (ball_nil)) ok_14
def perm_15 : List (Nat × Nat) := [(0, 12), (1, 13), (2, 14), (3, 15), (4, 16), (5, 17), (6, 12), (7, 13), (8, 14), (9, 15), (10, 16), (11, 17)]

theorem mapCells_15 : rearrange perm_15 869216256 = 869007411 := by decide +kernel

theorem mapTarget_15 : rearrange perm_15 (TARGET_FULL &&& 869216256) = TARGET_FULL &&& 869007411 := by decide +kernel

theorem mapInputs_15 : (avM 869216256).image (rearrange perm_15) = avM 869007411 := by decide +kernel

lemma sub_15 : SubRefute 869216256 6 :=
  transferSubRefute perm_15 mapCells_15 mapTarget_15 mapInputs_15 (by decide) sub_14

def perm_17 : List (Nat × Nat) := [(0, 4), (1, 10), (2, 22), (3, 28), (4, 16), (5, 34), (6, 34), (7, 11), (8, 23), (9, 29), (10, 17), (11, 35), (12, 16), (13, 34), (14, 18), (15, 24), (17, 30), (18, 28), (19, 29), (20, 21), (21, 27), (22, 24), (23, 33), (24, 30), (25, 35), (26, 29), (27, 35), (28, 34), (29, 31), (31, 33), (32, 35)]

theorem mapCells_17 : rearrange perm_17 956534841 = 6657625 := by decide +kernel

theorem mapTarget_17 : rearrange perm_17 (TARGET_FULL &&& 956534841) = TARGET_FULL &&& 6657625 := by decide +kernel

theorem mapInputs_17 : (avM 956534841).image (rearrange perm_17) = avM 6657625 := by decide +kernel

lemma sub_17 : SubRefute 956534841 6 :=
  transferSubRefute perm_17 mapCells_17 mapTarget_17 mapInputs_17 (by decide) sub_9

lemma chk_18 : checkNode 971243577 694157329 277086248 0x7ffffffff 32 32 6 [(425984025,6)] inpw_18 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_18 : (rs_18).all (fn_18 6) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_18 : SubRefute 971243577 6 :=
  prove_submat chk_18 (ball_cons sub_4 (ball_nil)) ok_18
def perm_19 : List (Nat × Nat) := [(0, 22), (1, 4), (2, 10), (3, 28), (4, 16), (5, 34), (6, 23), (7, 34), (8, 11), (9, 29), (10, 17), (11, 35), (12, 21), (13, 28), (14, 29), (15, 27), (16, 27), (17, 33), (19, 22), (20, 23), (21, 24), (22, 24), (23, 30), (25, 27), (26, 34), (29, 31), (31, 33), (32, 35), (33, 34)]

theorem mapCells_19 : rearrange perm_19 971476992 = 6657625 := by decide +kernel

theorem mapTarget_19 : rearrange perm_19 (TARGET_FULL &&& 971476992) = TARGET_FULL &&& 6657625 := by decide +kernel

theorem mapInputs_19 : (avM 971476992).image (rearrange perm_19) = avM 6657625 := by decide +kernel

lemma sub_19 : SubRefute 971476992 6 :=
  transferSubRefute perm_19 mapCells_19 mapTarget_19 mapInputs_19 (by decide) sub_9

def perm_20 : List (Nat × Nat) := [(0, 15), (1, 13), (2, 12), (3, 14), (4, 16), (5, 17), (6, 9), (8, 9), (12, 21), (13, 19), (14, 18), (15, 20), (16, 22), (17, 23), (24, 27), (26, 27), (30, 33), (32, 33)]

theorem mapCells_20 : rearrange perm_20 973316154 = 869007411 := by decide +kernel

theorem mapTarget_20 : rearrange perm_20 (TARGET_FULL &&& 973316154) = TARGET_FULL &&& 869007411 := by decide +kernel

theorem mapInputs_20 : (avM 973316154).image (rearrange perm_20) = avM 869007411 := by decide +kernel

lemma sub_20 : SubRefute 973316154 6 :=
  transferSubRefute perm_20 mapCells_20 mapTarget_20 mapInputs_20 (by decide) sub_14

def perm_21 : List (Nat × Nat) := [(0, 21), (1, 19), (2, 18), (3, 20), (4, 22), (5, 23), (6, 9), (8, 9), (12, 15), (14, 15), (18, 20), (20, 21), (24, 27), (26, 27), (30, 33), (32, 33)]

theorem mapCells_21 : rearrange perm_21 988282938 = 869007411 := by decide +kernel

theorem mapTarget_21 : rearrange perm_21 (TARGET_FULL &&& 988282938) = TARGET_FULL &&& 869007411 := by decide +kernel

theorem mapInputs_21 : (avM 988282938).image (rearrange perm_21) = avM 869007411 := by decide +kernel

lemma sub_21 : SubRefute 988282938 6 :=
  transferSubRefute perm_21 mapCells_21 mapTarget_21 mapInputs_21 (by decide) sub_14

def perm_22 : List (Nat × Nat) := [(1, 30), (2, 6), (3, 18), (4, 24), (5, 12), (6, 30), (7, 31), (8, 31), (9, 19), (10, 25), (11, 13), (12, 30), (13, 32), (14, 31), (15, 20), (16, 26), (17, 31), (19, 33), (20, 33), (22, 27), (23, 33), (25, 34), (26, 34), (29, 34), (31, 35)]

theorem mapCells_22 : rearrange perm_22 27269529625 = 460062747 := by decide +kernel

theorem mapTarget_22 : rearrange perm_22 (TARGET_FULL &&& 27269529625) = TARGET_FULL &&& 460062747 := by decide +kernel

theorem mapInputs_22 : (avM 27269529625).image (rearrange perm_22) = avM 460062747 := by decide +kernel

lemma sub_22 : SubRefute 27269529625 6 :=
  transferSubRefute perm_22 mapCells_22 mapTarget_22 mapInputs_22 (by decide) sub_11

def perm_23 : List (Nat × Nat) := [(1, 30), (2, 6), (3, 12), (4, 24), (5, 18), (6, 30), (7, 31), (8, 31), (9, 13), (10, 25), (11, 19), (12, 30), (13, 32), (14, 31), (15, 31), (16, 26), (17, 20), (19, 35), (20, 35), (21, 35), (22, 29), (25, 34), (26, 34), (27, 34), (31, 33)]

theorem mapCells_23 : rearrange perm_23 53448278065 = 869007411 := by decide +kernel

theorem mapTarget_23 : rearrange perm_23 (TARGET_FULL &&& 53448278065) = TARGET_FULL &&& 869007411 := by decide +kernel

theorem mapInputs_23 : (avM 53448278065).image (rearrange perm_23) = avM 869007411 := by decide +kernel

lemma sub_23 : SubRefute 53448278065 6 :=
  transferSubRefute perm_23 mapCells_23 mapTarget_23 mapInputs_23 (by decide) sub_14

def perm_24 : List (Nat × Nat) := [(0, 12), (1, 30), (2, 12), (3, 6), (4, 24), (5, 18), (6, 13), (7, 31), (8, 30), (9, 31), (10, 25), (11, 19), (12, 14), (13, 32), (15, 30), (16, 26), (17, 20), (18, 20), (19, 35), (21, 35), (22, 29), (24, 26), (25, 34), (27, 34), (31, 33)]

theorem mapCells_24 : rearrange perm_24 53448478720 = 869007411 := by decide +kernel

theorem mapTarget_24 : rearrange perm_24 (TARGET_FULL &&& 53448478720) = TARGET_FULL &&& 869007411 := by decide +kernel

theorem mapInputs_24 : (avM 53448478720).image (rearrange perm_24) = avM 869007411 := by decide +kernel

lemma sub_24 : SubRefute 53448478720 6 :=
  transferSubRefute perm_24 mapCells_24 mapTarget_24 mapInputs_24 (by decide) sub_14

def perm_25 : List (Nat × Nat) := [(0, 15), (1, 33), (2, 9), (3, 21), (4, 27), (5, 21), (6, 12), (7, 30), (8, 12), (9, 18), (10, 24), (11, 15), (12, 13), (13, 31), (14, 30), (15, 19), (16, 25), (17, 33), (18, 33), (19, 35), (20, 35), (21, 23), (22, 29), (24, 25), (25, 34), (26, 34), (27, 29), (31, 32), (33, 35)]

theorem mapCells_25 : rearrange perm_25 61069295672 = 869007411 := by decide +kernel

theorem mapTarget_25 : rearrange perm_25 (TARGET_FULL &&& 61069295672) = TARGET_FULL &&& 869007411 := by decide +kernel

theorem mapInputs_25 : (avM 61069295672).image (rearrange perm_25) = avM 869007411 := by decide +kernel

lemma sub_25 : SubRefute 61069295672 6 :=
  transferSubRefute perm_25 mapCells_25 mapTarget_25 mapInputs_25 (by decide) sub_14

def perm_26 : List (Nat × Nat) := [(0, 21), (1, 33), (2, 9), (3, 15), (4, 27), (5, 15), (6, 18), (7, 30), (8, 18), (9, 12), (10, 24), (11, 21), (12, 19), (13, 31), (14, 30), (15, 31), (16, 25), (17, 33), (18, 23), (19, 35), (20, 21), (21, 33), (22, 29), (23, 31), (24, 29), (25, 34), (26, 29), (27, 34), (29, 34), (30, 33), (31, 32)]

theorem mapCells_26 : rearrange perm_26 61083746360 = 869007411 := by decide +kernel

theorem mapTarget_26 : rearrange perm_26 (TARGET_FULL &&& 61083746360) = TARGET_FULL &&& 869007411 := by decide +kernel

theorem mapInputs_26 : (avM 61083746360).image (rearrange perm_26) = avM 869007411 := by decide +kernel

lemma sub_26 : SubRefute 61083746360 6 :=
  transferSubRefute perm_26 mapCells_26 mapTarget_26 mapInputs_26 (by decide) sub_14

lemma chk_27 : checkNode 15708219 6393873 9314346 0xffffffffffffff 32 32 5 [(2928651,5)] inpw_27 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_27 : (rs_27).all (fn_27 5) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_27 : SubRefute 15708219 5 :=
  prove_submat chk_27 (ball_cons sub_0 (ball_nil)) ok_27
lemma chk_28 : checkNode 15994749 7340821 8653928 0xffffffffffffff 32 32 7 [(7604061,7)] inpw_28 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_28 : (rs_28).all (fn_28 7) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_28 : SubRefute 15994749 7 :=
  prove_submat chk_28 (ball_cons sub_10 (ball_nil)) ok_28
lemma chk_29 : checkNode 426088025 157389329 268698696 0x3ffffffffffff 32 32 7 [(6657625,7)] inpw_29 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_29 : (rs_29).all (fn_29 7) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_29 : SubRefute 426088025 7 :=
  prove_submat chk_29 (ball_cons sub_9 (ball_nil)) ok_29
def perm_30 : List (Nat × Nat) := [(0, 29), (1, 26), (2, 24), (3, 28), (4, 27), (5, 25), (6, 25), (7, 24), (8, 29), (9, 27), (10, 28), (11, 26), (12, 26), (13, 29), (14, 25), (15, 28), (16, 27), (17, 24), (18, 24), (19, 25), (20, 26), (21, 27), (22, 28), (23, 29), (24, 29), (25, 26), (26, 29), (27, 28), (30, 35), (31, 32), (32, 35), (33, 34)]

theorem mapCells_30 : rearrange perm_30 990097467 = 15994749 := by decide +kernel

theorem mapTarget_30 : rearrange perm_30 (TARGET_FULL &&& 990097467) = TARGET_FULL &&& 15994749 := by decide +kernel

theorem mapInputs_30 : (avM 990097467).image (rearrange perm_30) = avM 15994749 := by decide +kernel

lemma sub_30 : SubRefute 990097467 7 :=
  transferSubRefute perm_30 mapCells_30 mapTarget_30 mapInputs_30 (by decide) sub_28

lemma chk_31 : checkNode 1005322299 694157329 311164970 0xffffffffffffff 32 32 7 [(460062747,7)] inpw_31 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_31 : (rs_31).all (fn_31 7) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_31 : SubRefute 1005322299 7 :=
  prove_submat chk_31 (ball_cons sub_11 (ball_nil)) ok_31
def perm_32 : List (Nat × Nat) := [(0, 29), (1, 26), (2, 27), (3, 28), (4, 24), (5, 25), (6, 23), (7, 20), (8, 21), (9, 22), (10, 18), (11, 19), (12, 25), (13, 27), (14, 28), (15, 24), (16, 29), (17, 26), (18, 26), (19, 28), (20, 24), (21, 29), (22, 25), (23, 27), (24, 28), (25, 29), (26, 29), (27, 29), (28, 29), (30, 35), (31, 32), (32, 33), (33, 34), (34, 35)]

theorem mapCells_32 : rearrange perm_32 1005563904 = 15994749 := by decide +kernel

theorem mapTarget_32 : rearrange perm_32 (TARGET_FULL &&& 1005563904) = TARGET_FULL &&& 15994749 := by decide +kernel

theorem mapInputs_32 : (avM 1005563904).image (rearrange perm_32) = avM 15994749 := by decide +kernel

lemma sub_32 : SubRefute 1005563904 7 :=
  transferSubRefute perm_32 mapCells_32 mapTarget_32 mapInputs_32 (by decide) sub_28

lemma chk_33 : checkNode 1023414141 754975509 268438632 0x3fffffffffffff 32 32 7 [(486541149,7)] inpw_33 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_33 : (rs_33).all (fn_33 7) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_33 : SubRefute 1023414141 7 :=
  prove_submat chk_33 (ball_cons sub_12 (ball_nil)) ok_33
def perm_34 : List (Nat × Nat) := [(0, 22), (1, 10), (2, 16), (3, 28), (5, 34), (6, 23), (7, 11), (8, 17), (9, 29), (10, 34), (11, 35), (12, 20), (13, 17), (15, 26), (17, 32), (19, 23), (21, 24), (23, 30), (25, 29), (29, 33), (31, 35)]

theorem mapCells_34 : rearrange perm_34 1039401021 = 426088025 := by decide +kernel

theorem mapTarget_34 : rearrange perm_34 (TARGET_FULL &&& 1039401021) = TARGET_FULL &&& 426088025 := by decide +kernel

theorem mapInputs_34 : (avM 1039401021).image (rearrange perm_34) = avM 426088025 := by decide +kernel

lemma sub_34 : SubRefute 1039401021 7 :=
  transferSubRefute perm_34 mapCells_34 mapTarget_34 mapInputs_34 (by decide) sub_29

lemma chk_35 : checkNode 732868651 689999873 42868778 0x7fffffffffffffff 32 32 6 [(698781737,6)] inpw_35 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_35 : (rs_35).all (fn_35 6) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_35 : SubRefute 732868651 6 :=
  prove_submat chk_35 (ball_cons sub_13 (ball_nil)) ok_35
lemma chk_36 : checkNode 971477049 694259729 277217320 0xfffffffffffffff 8521760 9050209 8 [(956534841,7),(971243577,7),(971476992,7),(425984025,6)] inpw_36 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_36 : (rs_36).all (fn_36 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_36 : SubRefute 971477049 8 :=
  prove_submat chk_36 (ball_cons sub_17 (ball_cons sub_18 (ball_cons sub_19 (ball_cons sub_4 (ball_nil))))) ok_36
lemma chk_37 : checkNode 62159818809 687968273 61471850536 0xffffffffffffffff 32 32 7 [(956534841,7)] inpw_37 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_37 : (rs_37).all (fn_37 7) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_37 : SubRefute 62159818809 7 :=
  prove_submat chk_37 (ball_cons sub_17 (ball_nil)) ok_37
lemma chk_38 : checkNode 62174527545 694157329 61480370216 0x7fffffffffffffff 32 32 7 [(971243577,7)] inpw_38 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_38 : (rs_38).all (fn_38 7) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_38 : SubRefute 62174527545 7 :=
  prove_submat chk_38 (ball_cons sub_18 (ball_nil)) ok_38
def perm_39 : List (Nat × Nat) := [(0, 21), (1, 19), (2, 20), (3, 18), (4, 22), (5, 23), (6, 18), (7, 19), (8, 20), (9, 21), (10, 22), (11, 23), (12, 15), (18, 21), (24, 27), (30, 33)]

theorem mapCells_39 : rearrange perm_39 62174760960 = 62159818809 := by decide +kernel

theorem mapTarget_39 : rearrange perm_39 (TARGET_FULL &&& 62174760960) = TARGET_FULL &&& 62159818809 := by decide +kernel

theorem mapInputs_39 : (avM 62174760960).image (rearrange perm_39) = avM 62159818809 := by decide +kernel

lemma sub_39 : SubRefute 62174760960 7 :=
  transferSubRefute perm_39 mapCells_39 mapTarget_39 mapInputs_39 (by decide) sub_37

lemma chk_40 : checkNode 27269633625 157389329 27112244296 0xffffffffffffffffffff 32 32 8 [(426088025,8)] inpw_40 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_40 : (rs_40).all (fn_40 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_40 : SubRefute 27269633625 8 :=
  prove_submat chk_40 (ball_cons sub_29 (ball_nil)) ok_40
lemma chk_41 : checkNode 460175067 157389329 302785738 (packedWord [0xfffffffff, 0xffffffffffffffff]) 32 32 8 [(426088025,8)] inpw_41 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_41 : (rs_41).all (fn_41 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_41 : SubRefute 460175067 8 :=
  prove_submat chk_41 (ball_cons sub_29 (ball_nil)) ok_41
lemma chk_42 : checkNode 971480697 694260241 277220456 (packedWord [0x7ffffffff, 0xffffffffffffffff]) 32 32 9 [(971477049,9)] inpw_42 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_42 : (rs_42).all (fn_42 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_42 : SubRefute 971480697 9 :=
  prove_submat chk_42 (ball_cons sub_36 (ball_nil)) ok_42
lemma chk_43 : checkNode 1005563963 694259729 311304234 (packedWord [0xfffffffff, 0xffffffffffffffff]) 8521760 8788064 9 [(971477049,9),(990097467,8),(1005322299,8),(1005563904,8)] inpw_43 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd43GoalFree : rs_43.all (fun s => !isGoalW 694259729 s.ws) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd43At0 : ((nd43Kids.drop 0).take 118).all (fn_43 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd43At118 : ((nd43Kids.drop 118).take 9).all (fn_43 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd43At127 : ((nd43Kids.drop 127).take 4).all (fn_43 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd43At131 : ((nd43Kids.drop 131).take 37).all (fn_43 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd43At168 : ((nd43Kids.drop 168).take 2).all (fn_43 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd43Tail : (nd43Kids.drop 170).all (fn_43 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd43All : nd43Kids.all (fn_43 8) = true := by
  have from168 := all_next nd43Kids (fn_43 8) 168 2 nd43At168 nd43Tail
  have from131 := all_next nd43Kids (fn_43 8) 131 37 nd43At131 from168
  have from127 := all_next nd43Kids (fn_43 8) 127 4 nd43At127 from131
  have from118 := all_next nd43Kids (fn_43 8) 118 9 nd43At118 from127
  have from0 := all_next nd43Kids (fn_43 8) 0 118 nd43At0 from118
  exact from0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_43 : rs_43.all (fn_43 9) = true :=
  expand_refute 1005563963 694259729 311304234 (packedWord [0xfffffffff, 0xffffffffffffffff]) 8521760 6 rs_43 nd43GoalFree nd43All

lemma sub_43 : SubRefute 1005563963 9 :=
  prove_submat chk_43 (ball_cons sub_36 (ball_cons sub_30 (ball_cons sub_31 (ball_cons sub_32 (ball_nil))))) ok_43
lemma chk_44 : checkNode 1023663997 755094293 268569704 (packedWord [0x7ffffff, 0xffffffffffffffff]) 32 32 8 [(1023414141,8)] inpw_44 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_44 : (rs_44).all (fn_44 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_44 : SubRefute 1023663997 8 :=
  prove_submat chk_44 (ball_cons sub_33 (ball_nil)) ok_44
lemma chk_45 : checkNode 1039404925 762315541 277089384 (packedWord [0xffffffff, 0xffffffffffffffff]) 32 32 8 [(15994749,8)] inpw_45 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_45 : (rs_45).all (fn_45 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_45 : SubRefute 1039404925 8 :=
  prove_submat chk_45 (ball_cons sub_28 (ball_nil)) ok_45
lemma chk_46 : checkNode 29451202587 157388817 29293813770 (packedWord [0x7ffffffff, 0xffffffffffffffff]) 32 32 7 [(460062747,7)] inpw_46 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_46 : (rs_46).all (fn_46 7) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_46 : SubRefute 29451202587 7 :=
  prove_submat chk_46 (ball_cons sub_11 (ball_nil)) ok_46
lemma chk_47 : checkNode 46903767083 689999873 46213767210 (packedWord [0x7ffffff, 0xffffffffffffffff]) 32 32 7 [(732868651,7)] inpw_47 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_47 : (rs_47).all (fn_47 7) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_47 : SubRefute 46903767083 7 :=
  prove_submat chk_47 (ball_cons sub_35 (ball_nil)) ok_47
lemma chk_48 : checkNode 55630049331 557912081 55072137250 (packedWord [0x7ffffff, 0xffffffffffffffff]) 32 32 7 [(869007411,7)] inpw_48 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_48 : (rs_48).all (fn_48 7) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_48 : SubRefute 55630049331 7 :=
  prove_submat chk_48 (ball_cons sub_14 (ball_nil)) ok_48
lemma chk_49 : checkNode 62174761017 694259729 61480501288 (packedWord [0xfffffffff, 0xffffffffffffffff]) 8521760 8788064 9 [(971477049,9),(62159818809,8),(62174527545,8),(62174760960,8)] inpw_49 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd49GoalFree : rs_49.all (fun s => !isGoalW 694259729 s.ws) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd49At0 : ((nd49Kids.drop 0).take 87).all (fn_49 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd49At87 : ((nd49Kids.drop 87).take 6).all (fn_49 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd49At93 : ((nd49Kids.drop 93).take 2).all (fn_49 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd49At95 : ((nd49Kids.drop 95).take 10).all (fn_49 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd49At105 : ((nd49Kids.drop 105).take 4).all (fn_49 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd49At109 : ((nd49Kids.drop 109).take 24).all (fn_49 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd49Tail : (nd49Kids.drop 133).all (fn_49 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd49All : nd49Kids.all (fn_49 8) = true := by
  have from109 := all_next nd49Kids (fn_49 8) 109 24 nd49At109 nd49Tail
  have from105 := all_next nd49Kids (fn_49 8) 105 4 nd49At105 from109
  have from95 := all_next nd49Kids (fn_49 8) 95 10 nd49At95 from105
  have from93 := all_next nd49Kids (fn_49 8) 93 2 nd49At93 from95
  have from87 := all_next nd49Kids (fn_49 8) 87 6 nd49At87 from93
  have from0 := all_next nd49Kids (fn_49 8) 0 87 nd49At0 from87
  exact from0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_49 : rs_49.all (fn_49 9) = true :=
  expand_refute 62174761017 694259729 61480501288 (packedWord [0xfffffffff, 0xffffffffffffffff]) 8521760 6 rs_49 nd49GoalFree nd49All

lemma sub_49 : SubRefute 62174761017 9 :=
  prove_submat chk_49 (ball_cons sub_36 (ball_cons sub_37 (ball_cons sub_38 (ball_cons sub_39 (ball_nil))))) ok_49
def perm_50 : List (Nat × Nat) := [(0, 15), (1, 13), (2, 12), (3, 14), (4, 16), (5, 17), (6, 9), (8, 9), (12, 21), (13, 19), (14, 18), (15, 20), (16, 22), (17, 23), (24, 27), (26, 27), (30, 33), (32, 33)]

theorem mapCells_50 : rearrange perm_50 63265546298 = 55630049331 := by decide +kernel

theorem mapTarget_50 : rearrange perm_50 (TARGET_FULL &&& 63265546298) = TARGET_FULL &&& 55630049331 := by decide +kernel

theorem mapInputs_50 : (avM 63265546298).image (rearrange perm_50) = avM 55630049331 := by decide +kernel

lemma sub_50 : SubRefute 63265546298 7 :=
  transferSubRefute perm_50 mapCells_50 mapTarget_50 mapInputs_50 (by decide) sub_48

lemma chk_51 : checkNode 63366475835 6393873 63360081962 (packedWord [0x7ffffff, 0xffffffffffffffff]) 32 32 6 [(15708219,6)] inpw_51 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_51 : (rs_51).all (fn_51 6) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_51 : SubRefute 63366475835 6 :=
  prove_submat chk_51 (ball_cons sub_27 (ball_nil)) ok_51
lemma chk_52 : checkNode 64340865083 687968273 63652896810 (packedWord [0xffffffff, 0xffffffffffffffff]) 8521760 8788000 8 [(990097467,8),(62159818809,8),(956534841,7),(973316154,7)] inpw_52 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd52GoalFree : rs_52.all (fun s => !isGoalW 687968273 s.ws) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd52At0 : ((nd52Kids.drop 0).take 17).all (fn_52 7) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd52At17 : ((nd52Kids.drop 17).take 12).all (fn_52 7) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd52At29 : ((nd52Kids.drop 29).take 27).all (fn_52 7) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd52Tail : (nd52Kids.drop 56).all (fn_52 7) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd52All : nd52Kids.all (fn_52 7) = true := by
  have from29 := all_next nd52Kids (fn_52 7) 29 27 nd52At29 nd52Tail
  have from17 := all_next nd52Kids (fn_52 7) 17 12 nd52At17 from29
  have from0 := all_next nd52Kids (fn_52 7) 0 17 nd52At0 from17
  exact from0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_52 : rs_52.all (fn_52 8) = true :=
  expand_refute 64340865083 687968273 63652896810 (packedWord [0xffffffff, 0xffffffffffffffff]) 8521760 5 rs_52 nd52GoalFree nd52All

lemma sub_52 : SubRefute 64340865083 8 :=
  prove_submat chk_52 (ball_cons sub_30 (ball_cons sub_37 (ball_cons sub_17 (ball_cons sub_20 (ball_nil))))) ok_52
def perm_53 : List (Nat × Nat) := [(0, 21), (1, 19), (2, 20), (3, 18), (4, 22), (5, 23), (6, 18), (7, 19), (8, 20), (9, 21), (10, 22), (11, 23), (12, 15), (18, 21), (24, 27), (30, 33)]

theorem mapCells_53 : rearrange perm_53 64356331520 = 64340865083 := by decide +kernel

theorem mapTarget_53 : rearrange perm_53 (TARGET_FULL &&& 64356331520) = TARGET_FULL &&& 64340865083 := by decide +kernel

theorem mapInputs_53 : (avM 64356331520).image (rearrange perm_53) = avM 64340865083 := by decide +kernel

lemma sub_53 : SubRefute 64356331520 8 :=
  transferSubRefute perm_53 mapCells_53 mapTarget_53 mapInputs_53 (by decide) sub_52

lemma chk_54 : checkNode 66521911357 5050060821 61471850536 (packedWord [0xffffffff, 0xffffffffffffffff]) 32 32 8 [(62159818809,8)] inpw_54 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_54 : (rs_54).all (fn_54 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_54 : SubRefute 66521911357 8 :=
  prove_submat chk_54 (ball_cons sub_37 (ball_nil)) ok_54
lemma chk_55 : checkNode 66537652285 5057282069 61480370216 (packedWord [0x7ffffffff, 0xffffffffffffffff]) 32 32 8 [(1039401021,8)] inpw_55 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_55 : (rs_55).all (fn_55 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_55 : SubRefute 66537652285 8 :=
  prove_submat chk_55 (ball_cons sub_34 (ball_nil)) ok_55
lemma chk_56 : checkNode 62174764665 694260241 61480504424 (packedWord [0x7fff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8788000 10 [(971480697,10),(62174761017,10),(971477049,9),(27269633625,9)] inpw_56 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_56 : (rs_56).all (fn_56 10) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_56 : SubRefute 62174764665 10 :=
  prove_submat chk_56 (ball_cons sub_42 (ball_cons sub_49 (ball_cons sub_36 (ball_cons sub_40 (ball_nil))))) ok_56
lemma chk_57 : checkNode 1005567739 694260241 311307498 (packedWord [0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8788000 10 [(971480697,10),(1005563963,10),(971477049,9),(460175067,9)] inpw_57 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd57GoalFree : rs_57.all (fun s => !isGoalW 694260241 s.ws) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd57At0GoalFree : nd57At0List.all (fun s => !isGoalW 694260241 s.ws) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd57At0At0 : ((nd57At0Kids.drop 0).take 21).all (fn_57 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd57At0At21 : ((nd57At0Kids.drop 21).take 16).all (fn_57 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd57At0Tail : (nd57At0Kids.drop 37).all (fn_57 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd57At1 : ((nd57Kids.drop 1).take 10).all (fn_57 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd57At11 : ((nd57Kids.drop 11).take 2).all (fn_57 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd57At13 : ((nd57Kids.drop 13).take 2).all (fn_57 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd57At15 : ((nd57Kids.drop 15).take 5).all (fn_57 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd57At20 : ((nd57Kids.drop 20).take 1).all (fn_57 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd57At21 : ((nd57Kids.drop 21).take 4).all (fn_57 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd57At25 : ((nd57Kids.drop 25).take 4).all (fn_57 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd57At29 : ((nd57Kids.drop 29).take 4).all (fn_57 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd57At33 : ((nd57Kids.drop 33).take 13).all (fn_57 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd57At46 : ((nd57Kids.drop 46).take 7).all (fn_57 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd57Tail : (nd57Kids.drop 53).all (fn_57 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd57At0All : nd57At0Kids.all (fn_57 8) = true := by
  have from21 := all_next nd57At0Kids (fn_57 8) 21 16 nd57At0At21 nd57At0Tail
  have from0 := all_next nd57At0Kids (fn_57 8) 0 21 nd57At0At0 from21
  exact from0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd57At0 : nd57At0List.all (fn_57 9) = true :=
  expand_refute 1005567739 694260241 311307498 (packedWord [0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 6 nd57At0List nd57At0GoalFree nd57At0All

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd57All : nd57Kids.all (fn_57 9) = true := by
  have from46 := all_next nd57Kids (fn_57 9) 46 7 nd57At46 nd57Tail
  have from33 := all_next nd57Kids (fn_57 9) 33 13 nd57At33 from46
  have from29 := all_next nd57Kids (fn_57 9) 29 4 nd57At29 from33
  have from25 := all_next nd57Kids (fn_57 9) 25 4 nd57At25 from29
  have from21 := all_next nd57Kids (fn_57 9) 21 4 nd57At21 from25
  have from20 := all_next nd57Kids (fn_57 9) 20 1 nd57At20 from21
  have from15 := all_next nd57Kids (fn_57 9) 15 5 nd57At15 from20
  have from13 := all_next nd57Kids (fn_57 9) 13 2 nd57At13 from15
  have from11 := all_next nd57Kids (fn_57 9) 11 2 nd57At11 from13
  have from1 := all_next nd57Kids (fn_57 9) 1 10 nd57At1 from11
  have from0 := all_next nd57Kids (fn_57 9) 0 1 nd57At0 from1
  exact from0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_57 : rs_57.all (fn_57 10) = true :=
  expand_refute 1005567739 694260241 311307498 (packedWord [0x3ffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 7 rs_57 nd57GoalFree nd57All

lemma sub_57 : SubRefute 1005567739 10 :=
  prove_submat chk_57 (ball_cons sub_42 (ball_cons sub_43 (ball_cons sub_36 (ball_cons sub_41 (ball_nil))))) ok_57
lemma chk_58 : checkNode 1039654781 762434325 277220456 (packedWord [0xffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8788064 10 [(971480697,10),(971477049,9),(1023663997,9),(1039404925,9)] inpw_58 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd58GoalFree : rs_58.all (fun s => !isGoalW 762434325 s.ws) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd58At0 : ((nd58Kids.drop 0).take 84).all (fn_58 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd58At84 : ((nd58Kids.drop 84).take 3).all (fn_58 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd58At87GoalFree : nd58At87List.all (fun s => !isGoalW 762434325 s.ws) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd58At87At0 : ((nd58At87Kids.drop 0).take 18).all (fn_58 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd58At87At18 : ((nd58At87Kids.drop 18).take 21).all (fn_58 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd58At87Tail : (nd58At87Kids.drop 39).all (fn_58 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd58At88 : ((nd58Kids.drop 88).take 7).all (fn_58 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd58At95 : ((nd58Kids.drop 95).take 11).all (fn_58 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd58At106 : ((nd58Kids.drop 106).take 50).all (fn_58 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd58At156 : ((nd58Kids.drop 156).take 83).all (fn_58 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd58At239 : ((nd58Kids.drop 239).take 30).all (fn_58 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd58Tail : (nd58Kids.drop 269).all (fn_58 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd58At87All : nd58At87Kids.all (fn_58 8) = true := by
  have from18 := all_next nd58At87Kids (fn_58 8) 18 21 nd58At87At18 nd58At87Tail
  have from0 := all_next nd58At87Kids (fn_58 8) 0 18 nd58At87At0 from18
  exact from0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd58At87 : nd58At87List.all (fn_58 9) = true :=
  expand_refute 1039654781 762434325 277220456 (packedWord [0xffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 6 nd58At87List nd58At87GoalFree nd58At87All

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd58All : nd58Kids.all (fn_58 9) = true := by
  have from239 := all_next nd58Kids (fn_58 9) 239 30 nd58At239 nd58Tail
  have from156 := all_next nd58Kids (fn_58 9) 156 83 nd58At156 from239
  have from106 := all_next nd58Kids (fn_58 9) 106 50 nd58At106 from156
  have from95 := all_next nd58Kids (fn_58 9) 95 11 nd58At95 from106
  have from88 := all_next nd58Kids (fn_58 9) 88 7 nd58At88 from95
  have from87 := all_next nd58Kids (fn_58 9) 87 1 nd58At87 from88
  have from84 := all_next nd58Kids (fn_58 9) 84 3 nd58At84 from87
  have from0 := all_next nd58Kids (fn_58 9) 0 84 nd58At0 from84
  exact from0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_58 : rs_58.all (fn_58 10) = true :=
  expand_refute 1039654781 762434325 277220456 (packedWord [0xffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 7 rs_58 nd58GoalFree nd58All

lemma sub_58 : SubRefute 1039654781 10 :=
  prove_submat chk_58 (ball_cons sub_42 (ball_cons sub_36 (ball_cons sub_44 (ball_cons sub_45 (ball_nil))))) ok_58
lemma chk_59 : checkNode 64356331579 694259729 63662071850 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (((3188 * 1000000000000000000 + 369135434504514964) * 1000000000000000000 + 210500676909925639) * 1000000000000000000 + 291654330938165280) (((3586 * 1000000000000000000 + 890952037772089035) * 1000000000000000000 + 397791880120678261) * 1000000000000000000 + 299871131858507808) 10 [(1005563963,10),(62174761017,10),(971477049,9),(64340865083,9),(64356331520,9),(990097467,8),(1005322299,8),(1005563904,8),(62159818809,8),(62174527545,8),(62174760960,8),(29451202587,8),(46903767083,8),(55630049331,8),(63265546298,8),(460062747,7),(869007411,7),(869216256,7),(956534841,7),(971243577,7),(971476992,7),(973316154,7),(988282938,7),(27269529625,7),(53448278065,7),(53448478720,7),(61069295672,7),(61083746360,7),(732868651,7),(63366475835,7),(425984025,6),(834928689,6)] inpw_59 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59GoalFree : rs_59.all (fun s => !isGoalW 694259729 s.ws) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At0GoalFree : nd59At0List.all (fun s => !isGoalW 694259729 s.ws) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At0At0 : ((nd59At0Kids.drop 0).take 11).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At0At11 : ((nd59At0Kids.drop 11).take 9).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At0Tail : (nd59At0Kids.drop 20).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At1 : ((nd59Kids.drop 1).take 1).all (fn_59 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At2GoalFree : nd59At2List.all (fun s => !isGoalW 694259729 s.ws) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At2At0 : ((nd59At2Kids.drop 0).take 11).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At2At11 : ((nd59At2Kids.drop 11).take 1).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At2At12 : ((nd59At2Kids.drop 12).take 7).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At2At19 : ((nd59At2Kids.drop 19).take 13).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At2Tail : (nd59At2Kids.drop 32).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At3GoalFree : nd59At3List.all (fun s => !isGoalW 694259729 s.ws) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At3At0 : ((nd59At3Kids.drop 0).take 11).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At3At11 : ((nd59At3Kids.drop 11).take 10).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At3At21 : ((nd59At3Kids.drop 21).take 5).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At3Tail : (nd59At3Kids.drop 26).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At4 : ((nd59Kids.drop 4).take 2).all (fn_59 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At6 : ((nd59Kids.drop 6).take 2).all (fn_59 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At8 : ((nd59Kids.drop 8).take 7).all (fn_59 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At15GoalFree : nd59At15List.all (fun s => !isGoalW 694259729 s.ws) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At15At0 : ((nd59At15Kids.drop 0).take 4).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At15At4 : ((nd59At15Kids.drop 4).take 3).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At15At7GoalFree : nd59At15At7List.all (fun s => !isGoalW 694259729 s.ws) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At15At7At0 : ((nd59At15At7Kids.drop 0).take 14).all (fn_59 7) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At15At7At14 : ((nd59At15At7Kids.drop 14).take 15).all (fn_59 7) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At15At7Tail : (nd59At15At7Kids.drop 29).all (fn_59 7) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At15At8 : ((nd59At15Kids.drop 8).take 6).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At15At14 : ((nd59At15Kids.drop 14).take 1).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At15At15 : ((nd59At15Kids.drop 15).take 7).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At15At22 : ((nd59At15Kids.drop 22).take 13).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At15Tail : (nd59At15Kids.drop 35).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At16GoalFree : nd59At16List.all (fun s => !isGoalW 694259729 s.ws) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At16At0 : ((nd59At16Kids.drop 0).take 6).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At16At6 : ((nd59At16Kids.drop 6).take 2).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At16At8 : ((nd59At16Kids.drop 8).take 6).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At16At14 : ((nd59At16Kids.drop 14).take 15).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At16Tail : (nd59At16Kids.drop 29).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At17 : ((nd59Kids.drop 17).take 2).all (fn_59 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At19GoalFree : nd59At19List.all (fun s => !isGoalW 694259729 s.ws) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At19At0 : ((nd59At19Kids.drop 0).take 13).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At19At13 : ((nd59At19Kids.drop 13).take 10).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At19Tail : (nd59At19Kids.drop 23).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At20 : ((nd59Kids.drop 20).take 1).all (fn_59 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At21GoalFree : nd59At21List.all (fun s => !isGoalW 694259729 s.ws) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At21At0 : ((nd59At21Kids.drop 0).take 3).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At21At3 : ((nd59At21Kids.drop 3).take 2).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At21At5 : ((nd59At21Kids.drop 5).take 7).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At21At12 : ((nd59At21Kids.drop 12).take 12).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At21Tail : (nd59At21Kids.drop 24).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At22GoalFree : nd59At22List.all (fun s => !isGoalW 694259729 s.ws) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At22At0 : ((nd59At22Kids.drop 0).take 14).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At22At14 : ((nd59At22Kids.drop 14).take 13).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At22Tail : (nd59At22Kids.drop 27).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At23 : ((nd59Kids.drop 23).take 1).all (fn_59 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At24 : ((nd59Kids.drop 24).take 1).all (fn_59 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At25GoalFree : nd59At25List.all (fun s => !isGoalW 694259729 s.ws) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At25At0 : ((nd59At25Kids.drop 0).take 10).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At25At10 : ((nd59At25Kids.drop 10).take 10).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At25Tail : (nd59At25Kids.drop 20).all (fn_59 8) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At26 : ((nd59Kids.drop 26).take 3).all (fn_59 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At29 : ((nd59Kids.drop 29).take 3).all (fn_59 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At32 : ((nd59Kids.drop 32).take 3).all (fn_59 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At35 : ((nd59Kids.drop 35).take 5).all (fn_59 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59At40 : ((nd59Kids.drop 40).take 12).all (fn_59 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd59Tail : (nd59Kids.drop 52).all (fn_59 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd59At0All : nd59At0Kids.all (fn_59 8) = true := by
  have from11 := all_next nd59At0Kids (fn_59 8) 11 9 nd59At0At11 nd59At0Tail
  have from0 := all_next nd59At0Kids (fn_59 8) 0 11 nd59At0At0 from11
  exact from0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd59At0 : nd59At0List.all (fn_59 9) = true :=
  expand_refute 64356331579 694259729 63662071850 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (packedWord [0x8208208208208208, 0x2082082082082082, 0x820820820820820]) 6 nd59At0List nd59At0GoalFree nd59At0All

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd59At2All : nd59At2Kids.all (fn_59 8) = true := by
  have from19 := all_next nd59At2Kids (fn_59 8) 19 13 nd59At2At19 nd59At2Tail
  have from12 := all_next nd59At2Kids (fn_59 8) 12 7 nd59At2At12 from19
  have from11 := all_next nd59At2Kids (fn_59 8) 11 1 nd59At2At11 from12
  have from0 := all_next nd59At2Kids (fn_59 8) 0 11 nd59At2At0 from11
  exact from0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd59At2 : nd59At2List.all (fn_59 9) = true :=
  expand_refute 64356331579 694259729 63662071850 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (packedWord [0x8208208208208208, 0x2082082082082082, 0x820820820820820]) 6 nd59At2List nd59At2GoalFree nd59At2All

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd59At3All : nd59At3Kids.all (fn_59 8) = true := by
  have from21 := all_next nd59At3Kids (fn_59 8) 21 5 nd59At3At21 nd59At3Tail
  have from11 := all_next nd59At3Kids (fn_59 8) 11 10 nd59At3At11 from21
  have from0 := all_next nd59At3Kids (fn_59 8) 0 11 nd59At3At0 from11
  exact from0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd59At3 : nd59At3List.all (fn_59 9) = true :=
  expand_refute 64356331579 694259729 63662071850 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (packedWord [0x8208208208208208, 0x2082082082082082, 0x820820820820820]) 6 nd59At3List nd59At3GoalFree nd59At3All

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd59At15At7All : nd59At15At7Kids.all (fn_59 7) = true := by
  have from14 := all_next nd59At15At7Kids (fn_59 7) 14 15 nd59At15At7At14 nd59At15At7Tail
  have from0 := all_next nd59At15At7Kids (fn_59 7) 0 14 nd59At15At7At0 from14
  exact from0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd59At15At7 : nd59At15At7List.all (fn_59 8) = true :=
  expand_refute 64356331579 694259729 63662071850 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (packedWord [0x8208208208208208, 0x2082082082082082, 0x820820820820820]) 5 nd59At15At7List nd59At15At7GoalFree nd59At15At7All

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd59At15All : nd59At15Kids.all (fn_59 8) = true := by
  have from22 := all_next nd59At15Kids (fn_59 8) 22 13 nd59At15At22 nd59At15Tail
  have from15 := all_next nd59At15Kids (fn_59 8) 15 7 nd59At15At15 from22
  have from14 := all_next nd59At15Kids (fn_59 8) 14 1 nd59At15At14 from15
  have from8 := all_next nd59At15Kids (fn_59 8) 8 6 nd59At15At8 from14
  have from7 := all_next nd59At15Kids (fn_59 8) 7 1 nd59At15At7 from8
  have from4 := all_next nd59At15Kids (fn_59 8) 4 3 nd59At15At4 from7
  have from0 := all_next nd59At15Kids (fn_59 8) 0 4 nd59At15At0 from4
  exact from0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd59At15 : nd59At15List.all (fn_59 9) = true :=
  expand_refute 64356331579 694259729 63662071850 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (packedWord [0x8208208208208208, 0x2082082082082082, 0x820820820820820]) 6 nd59At15List nd59At15GoalFree nd59At15All

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd59At16All : nd59At16Kids.all (fn_59 8) = true := by
  have from14 := all_next nd59At16Kids (fn_59 8) 14 15 nd59At16At14 nd59At16Tail
  have from8 := all_next nd59At16Kids (fn_59 8) 8 6 nd59At16At8 from14
  have from6 := all_next nd59At16Kids (fn_59 8) 6 2 nd59At16At6 from8
  have from0 := all_next nd59At16Kids (fn_59 8) 0 6 nd59At16At0 from6
  exact from0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd59At16 : nd59At16List.all (fn_59 9) = true :=
  expand_refute 64356331579 694259729 63662071850 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (packedWord [0x8208208208208208, 0x2082082082082082, 0x820820820820820]) 6 nd59At16List nd59At16GoalFree nd59At16All

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd59At19All : nd59At19Kids.all (fn_59 8) = true := by
  have from13 := all_next nd59At19Kids (fn_59 8) 13 10 nd59At19At13 nd59At19Tail
  have from0 := all_next nd59At19Kids (fn_59 8) 0 13 nd59At19At0 from13
  exact from0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd59At19 : nd59At19List.all (fn_59 9) = true :=
  expand_refute 64356331579 694259729 63662071850 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (packedWord [0x8208208208208208, 0x2082082082082082, 0x820820820820820]) 6 nd59At19List nd59At19GoalFree nd59At19All

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd59At21All : nd59At21Kids.all (fn_59 8) = true := by
  have from12 := all_next nd59At21Kids (fn_59 8) 12 12 nd59At21At12 nd59At21Tail
  have from5 := all_next nd59At21Kids (fn_59 8) 5 7 nd59At21At5 from12
  have from3 := all_next nd59At21Kids (fn_59 8) 3 2 nd59At21At3 from5
  have from0 := all_next nd59At21Kids (fn_59 8) 0 3 nd59At21At0 from3
  exact from0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd59At21 : nd59At21List.all (fn_59 9) = true :=
  expand_refute 64356331579 694259729 63662071850 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (packedWord [0x8208208208208208, 0x2082082082082082, 0x820820820820820]) 6 nd59At21List nd59At21GoalFree nd59At21All

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd59At22All : nd59At22Kids.all (fn_59 8) = true := by
  have from14 := all_next nd59At22Kids (fn_59 8) 14 13 nd59At22At14 nd59At22Tail
  have from0 := all_next nd59At22Kids (fn_59 8) 0 14 nd59At22At0 from14
  exact from0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd59At22 : nd59At22List.all (fn_59 9) = true :=
  expand_refute 64356331579 694259729 63662071850 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (packedWord [0x8208208208208208, 0x2082082082082082, 0x820820820820820]) 6 nd59At22List nd59At22GoalFree nd59At22All

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd59At25All : nd59At25Kids.all (fn_59 8) = true := by
  have from10 := all_next nd59At25Kids (fn_59 8) 10 10 nd59At25At10 nd59At25Tail
  have from0 := all_next nd59At25Kids (fn_59 8) 0 10 nd59At25At0 from10
  exact from0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd59At25 : nd59At25List.all (fn_59 9) = true :=
  expand_refute 64356331579 694259729 63662071850 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (packedWord [0x8208208208208208, 0x2082082082082082, 0x820820820820820]) 6 nd59At25List nd59At25GoalFree nd59At25All

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd59All : nd59Kids.all (fn_59 9) = true := by
  have from40 := all_next nd59Kids (fn_59 9) 40 12 nd59At40 nd59Tail
  have from35 := all_next nd59Kids (fn_59 9) 35 5 nd59At35 from40
  have from32 := all_next nd59Kids (fn_59 9) 32 3 nd59At32 from35
  have from29 := all_next nd59Kids (fn_59 9) 29 3 nd59At29 from32
  have from26 := all_next nd59Kids (fn_59 9) 26 3 nd59At26 from29
  have from25 := all_next nd59Kids (fn_59 9) 25 1 nd59At25 from26
  have from24 := all_next nd59Kids (fn_59 9) 24 1 nd59At24 from25
  have from23 := all_next nd59Kids (fn_59 9) 23 1 nd59At23 from24
  have from22 := all_next nd59Kids (fn_59 9) 22 1 nd59At22 from23
  have from21 := all_next nd59Kids (fn_59 9) 21 1 nd59At21 from22
  have from20 := all_next nd59Kids (fn_59 9) 20 1 nd59At20 from21
  have from19 := all_next nd59Kids (fn_59 9) 19 1 nd59At19 from20
  have from17 := all_next nd59Kids (fn_59 9) 17 2 nd59At17 from19
  have from16 := all_next nd59Kids (fn_59 9) 16 1 nd59At16 from17
  have from15 := all_next nd59Kids (fn_59 9) 15 1 nd59At15 from16
  have from8 := all_next nd59Kids (fn_59 9) 8 7 nd59At8 from15
  have from6 := all_next nd59Kids (fn_59 9) 6 2 nd59At6 from8
  have from4 := all_next nd59Kids (fn_59 9) 4 2 nd59At4 from6
  have from3 := all_next nd59Kids (fn_59 9) 3 1 nd59At3 from4
  have from2 := all_next nd59Kids (fn_59 9) 2 1 nd59At2 from3
  have from1 := all_next nd59Kids (fn_59 9) 1 1 nd59At1 from2
  have from0 := all_next nd59Kids (fn_59 9) 0 1 nd59At0 from1
  exact from0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_59 : rs_59.all (fn_59 10) = true :=
  expand_refute 64356331579 694259729 63662071850 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) (packedWord [0x8208208208208208, 0x2082082082082082, 0x820820820820820]) 7 rs_59 nd59GoalFree nd59All

lemma sub_59 : SubRefute 64356331579 10 :=
  prove_submat chk_59 (ball_cons sub_43 (ball_cons sub_49 (ball_cons sub_36 (ball_cons sub_52 (ball_cons sub_53 (ball_cons sub_30 (ball_cons sub_31 (ball_cons sub_32 (ball_cons sub_37 (ball_cons sub_38 (ball_cons sub_39 (ball_cons sub_46 (ball_cons sub_47 (ball_cons sub_48 (ball_cons sub_50 (ball_cons sub_11 (ball_cons sub_14 (ball_cons sub_15 (ball_cons sub_17 (ball_cons sub_18 (ball_cons sub_19 (ball_cons sub_20 (ball_cons sub_21 (ball_cons sub_22 (ball_cons sub_23 (ball_cons sub_24 (ball_cons sub_25 (ball_cons sub_26 (ball_cons sub_35 (ball_cons sub_51 (ball_cons sub_4 (ball_cons sub_5 (ball_nil))))))))))))))))))))))))))))))))) ok_59
lemma chk_60 : checkNode 66537902141 5057400853 61480501288 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8788064 10 [(62174761017,10),(971477049,9),(66521911357,9),(66537652285,9)] inpw_60 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd60GoalFree : rs_60.all (fun s => !isGoalW 5057400853 s.ws) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd60At0 : ((nd60Kids.drop 0).take 113).all (fn_60 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd60At113 : ((nd60Kids.drop 113).take 44).all (fn_60 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd60At157 : ((nd60Kids.drop 157).take 73).all (fn_60 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd60At230 : ((nd60Kids.drop 230).take 44).all (fn_60 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma nd60Tail : (nd60Kids.drop 274).all (fn_60 9) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd60All : nd60Kids.all (fn_60 9) = true := by
  have from230 := all_next nd60Kids (fn_60 9) 230 44 nd60At230 nd60Tail
  have from157 := all_next nd60Kids (fn_60 9) 157 73 nd60At157 from230
  have from113 := all_next nd60Kids (fn_60 9) 113 44 nd60At113 from157
  have from0 := all_next nd60Kids (fn_60 9) 0 113 nd60At0 from113
  exact from0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_60 : rs_60.all (fn_60 10) = true :=
  expand_refute 66537902141 5057400853 61480501288 (packedWord [0x3fffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 7 rs_60 nd60GoalFree nd60All

lemma sub_60 : SubRefute 66537902141 10 :=
  prove_submat chk_60 (ball_cons sub_49 (ball_cons sub_36 (ball_cons sub_54 (ball_cons sub_55 (ball_nil))))) ok_60
lemma chk_61 : checkNode 1073741823 762434325 311307498 (packedWord [0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8788000 11 [(1005567739,11),(1039654781,11),(971480697,10),(1005563963,10)] inpw_61 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_61 : (rs_61).all (fn_61 11) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_61 : SubRefute 1073741823 11 :=
  prove_submat chk_61 (ball_cons sub_57 (ball_cons sub_58 (ball_cons sub_42 (ball_cons sub_43 (ball_nil))))) ok_61
lemma chk_62 : checkNode 64356335355 694260241 63662075114 (packedWord [0x1ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8783904 11 [(62174764665,11),(1005567739,11),(64356331579,11),(971480697,10)] inpw_62 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_62 : (rs_62).all (fn_62 11) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_62 : SubRefute 64356335355 11 :=
  prove_submat chk_62 (ball_cons sub_56 (ball_cons sub_57 (ball_cons sub_59 (ball_cons sub_42 (ball_nil))))) ok_62
lemma chk_63 : checkNode 66537906045 5057401621 61480504424 (packedWord [0x1fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8783904 11 [(62174764665,11),(1039654781,11),(66537902141,11),(971480697,10)] inpw_63 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_63 : (rs_63).all (fn_63 11) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_63 : SubRefute 66537906045 11 :=
  prove_submat chk_63 (ball_cons sub_56 (ball_cons sub_58 (ball_cons sub_60 (ball_cons sub_42 (ball_nil))))) ok_63
lemma chk_64 : checkNode 68719472703 5057400853 63662071850 (packedWord [0x1ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8788000 11 [(64356331579,11),(66537902141,11),(1005563963,10),(62174761017,10)] inpw_64 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_64 : (rs_64).all (fn_64 11) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma sub_64 : SubRefute 68719472703 11 :=
  prove_submat chk_64 (ball_cons sub_59 (ball_cons sub_60 (ball_cons sub_43 (ball_cons sub_49 (ball_nil))))) ok_64
lemma chk_65 : checkNode 68719476735 5057401621 63662075114 (packedWord [0x7, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff]) 8521760 8521760 12 [(1073741823,12),(64356335355,12),(66537906045,12),(68719472703,12)] inpw_65 = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma ok_65 : (rs_65).all (fn_65 12) = true := sequentialKernelReplay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

lemma main_refute : SubRefute CELL_FULL 12 :=
  prove_submat chk_65 (ball_cons sub_61 (ball_cons sub_62 (ball_cons sub_63 (ball_cons sub_64 (ball_nil))))) ok_65

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 12)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (5057401621 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
end PEqualNP.Outside.V_meta_125176__k13.Search

namespace PEqualNP.Outside.V_meta_125176__k13.Wit
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.or, [4, 10]⟩,
      ⟨GateOp.or, [3, 6]⟩,
      ⟨GateOp.or, [0, 2]⟩,
      ⟨GateOp.or, [14, 9]⟩,
      ⟨GateOp.or, [1, 12]⟩,
      ⟨GateOp.or, [16, 13]⟩,
      ⟨GateOp.or, [2, 11]⟩,
      ⟨GateOp.or, [18, 13]⟩,
      ⟨GateOp.or, [9, 12]⟩,
      ⟨GateOp.and, [15, 17]⟩,
      ⟨GateOp.and, [19, 20]⟩,
      ⟨GateOp.or, [21, 22]⟩,
      ⟨GateOp.or, [23, 8]⟩], 24⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide

end PEqualNP.Outside.V_meta_125176__k13.Wit

open PEqualNP.Outside.V_meta_125176__k13.Wit in
theorem PEqualNP.Outside.V_meta_125176__k13 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5057401621 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5057401621 (6 * i.val + j.val)) C →
  13 ≤ C.size)) := by
  refine ⟨⟨wit, legal, earlier, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_125176__k13.Search.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    (by omega) hr
