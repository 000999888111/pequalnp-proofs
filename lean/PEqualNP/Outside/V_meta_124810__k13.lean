import PEqualNP.Defs
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124810__k13_aux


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
def TARGET_FULL : ℕ := 6645170748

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
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (6645170748 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel


def inpw_0 : List W := [⟨896,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨57344,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨15032385536,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨2147491968,0x7c00,0x294a5,0x6800,0x2e8a5,0,0,0⟩,⟨4294983936,0xf83e0,0x10842,0xe83a0,0xe8ba2,0,0,0⟩,⟨8589967872,0x1f,0xc6318,0x7,0xc6307,0,0,0⟩]
abbrev fn_0 (k : ℕ) (s : St) : Bool := !noptF 15032443776 6442467840 8589975936 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_0 : List St := (inpw_0.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_0 : checkNode 15032443776 6442467840 8589975936 0xfffff 0 0 5 [] inpw_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_0 : (rs_0).all (fn_0 5) = true := by decide +kernel
lemma sub_0 : SubRefute 15032443776 5 :=
  prove_submat chk_0 (ball_nil) ok_0
def inpw_1 : List W := [⟨1920,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨122880,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨32212254720,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨2147491968,0xfe00000,0x91224489,0xec00000,0x9ec24489,0,0,0⟩,⟨4294983936,0x7f0003f80,0x20408102,0x7d0003e80,0x7d040be82,0,0,0⟩,⟨8589967872,0x7f,0x3060c1830,0x4f,0x3060c184f,0,0,0⟩,⟨17179935744,0x1fc000,0x448912244,0xec000,0x4488ee244,1,0,1⟩]
abbrev fn_1 (k : ℕ) (s : St) : Bool := !noptF 32212379520 6442533376 25769846144 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_1 : List St := (inpw_1.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_1 : checkNode 32212379520 6442533376 25769846144 0x7ffffffff 32 32 6 [(15032443776,6)] inpw_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_1 : (rs_1).all (fn_1 6) = true := by decide +kernel
lemma sub_1 : SubRefute 32212379520 6 :=
  prove_submat chk_1 (ball_cons sub_0 (ball_nil)) ok_1
def inpw_2 : List W := [⟨1920,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,0,0,0⟩,⟨122880,0x3ffffc00,0x60180601806018,0x3e7f9c00,0x6018063e7f9c18,0,0,0⟩,⟨7864320,0xffc0000000,0x380e0380e0380e0,0xc7c0000000,0x380e0c7ce0380e0,1,0,1⟩,⟨32212254720,0xfffff0000000000,0xc0300c0300c0300,0x3fcff0000000000,0x3fcffc0300c0300,0,0,0⟩,⟨2148016256,0x3ff0000000000,0xa4290a4290a429,0x3d60000000000,0xa7d60a4290a429,0,0,0⟩,⟨4296032512,0xffc00ffc00ffc00,0x8020080200802,0xff400ff400ff400,0xff402ff402ff402,0,0,0⟩,⟨8592065024,0x3ff,0x541505415054150,0x2af,0x5415054150542af,0,0,0⟩,⟨17184130048,0x3ff00000,0xa1284a1284a1284,0x17b00000,0xa1284a117ba1284,0,0,0⟩]
abbrev fn_2 (k : ℕ) (s : St) : Bool := !noptF 32220243840 6443581952 25776661888 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_2 : List St := (inpw_2.sublists.filter (okRoot 0xfffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_2 : checkNode 32220243840 6443581952 25776661888 0xfffffffffffffff 32 32 7 [(32212379520,7)] inpw_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_2 : (rs_2).all (fn_2 7) = true := by decide +kernel
lemma sub_2 : SubRefute 32220243840 7 :=
  prove_submat chk_2 (ball_cons sub_1 (ball_nil)) ok_2
def inpw_3 : List W := [⟨832,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨53248,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨3407872,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨266304,0x7c00,0x294a5,0x6800,0x2e8a5,0,0,0⟩,⟨1065216,0xf83e0,0x10842,0xe83a0,0xe8ba2,0,0,0⟩,⟨2130432,0x1f,0xc6318,0x7,0xc6307,0,0,0⟩]
abbrev fn_3 (k : ℕ) (s : St) : Bool := !noptF 3461952 1327616 2134336 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_3 : List St := (inpw_3.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_3 : checkNode 3461952 1327616 2134336 0xfffff 0 0 5 [] inpw_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_3 : (rs_3).all (fn_3 5) = true := by decide +kernel
lemma sub_3 : SubRefute 3461952 5 :=
  prove_submat chk_3 (ball_nil) ok_3
def inpw_4 : List W := [⟨1856,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨118784,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨7602176,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨266304,0xfe00000,0x91224489,0xec00000,0x9ec24489,0,0,0⟩,⟨1065216,0x7f0003f80,0x20408102,0x7d0003e80,0x7d040be82,0,0,0⟩,⟨2130432,0x7f,0x3060c1830,0x4f,0x3060c184f,0,0,0⟩,⟨4260864,0x1fc000,0x448912244,0xec000,0x4488ee244,1,0,1⟩]
abbrev fn_4 (k : ℕ) (s : St) : Bool := !noptF 7722816 1393152 6329664 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_4 : List St := (inpw_4.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_4 : checkNode 7722816 1393152 6329664 0x7ffffffff 32 32 6 [(3461952,6)] inpw_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_4 : (rs_4).all (fn_4 6) = true := by decide +kernel
lemma sub_4 : SubRefute 7722816 6 :=
  prove_submat chk_4 (ball_cons sub_3 (ball_nil)) ok_4
def inpw_5 : List W := [⟨1856,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,0,0,0⟩,⟨118784,0x3ffffc00,0x60180601806018,0x3e7f9c00,0x6018063e7f9c18,0,0,0⟩,⟨7602176,0x3ffffc0000000,0x180601806018060,0x39fe7c0000000,0x1839fe7c6018060,0,0,0⟩,⟨31138512896,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,1,0,1⟩,⟨1074008128,0xffc0000000,0x224892248922489,0xdd80000000,0x22489dd88922489,0,0,0⟩,⟨4296032512,0xfffff00000ffc00,0x8020080200802,0xff7fd00000ff400,0xff7fd00802ff402,0,0,0⟩,⟨8592065024,0x3ff,0x4c1304c1304c130,0x2cf,0x4c1304c1304c2cf,0,0,0⟩,⟨17184130048,0x3ff00000,0x912449124491244,0x1bb00000,0x91244911bb91244,0,0,0⟩]
abbrev fn_5 (k : ℕ) (s : St) : Bool := !noptF 31146235712 4296360448 26849875264 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_5 : List St := (inpw_5.sublists.filter (okRoot 0xfffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_5 : checkNode 31146235712 4296360448 26849875264 0xfffffffffffffff 32 32 7 [(7722816,7)] inpw_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_5 : (rs_5).all (fn_5 7) = true := by decide +kernel
lemma sub_5 : SubRefute 31146235712 7 :=
  prove_submat chk_5 (ball_cons sub_4 (ball_nil)) ok_5
def inpw_6 : List W := [⟨832,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨3407872,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨13958643712,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨1074004032,0x3e0,0x4a529,0x2c0,0x4a6c9,0,0,0⟩,⟨4296016128,0xffc00,0x10842,0xef400,0xef442,0,0,0⟩,⟨8592032256,0x1f,0xa5294,0xb,0xa528b,0,0,0⟩]
abbrev fn_6 (k : ℕ) (s : St) : Bool := !noptF 13962052416 4296278528 9665773888 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_6 : List St := (inpw_6.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_6 : checkNode 13962052416 4296278528 9665773888 0xfffff 0 0 5 [] inpw_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_6 : (rs_6).all (fn_6 5) = true := by decide +kernel
lemma sub_6 : SubRefute 13962052416 5 :=
  prove_submat chk_6 (ball_nil) ok_6
def inpw_7 : List W := [⟨960,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨3932160,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨16106127360,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨1074004032,0x3f80,0x2142850a1,0x2f00,0x214286f21,0,0,0⟩,⟨2148008064,0xfe00000,0xa142850a,0xea00000,0xaea2850a,1,0,1⟩,⟨4296016128,0x7f01fc000,0x40810204,0x7b01ec000,0x7b09ec204,0,0,0⟩,⟨8592032256,0x7f,0x50a142850,0x2f,0x50a14282f,0,0,0⟩]
abbrev fn_7 (k : ℕ) (s : St) : Bool := !noptF 16110060480 6443762176 9666298304 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_7 : List St := (inpw_7.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_7 : checkNode 16110060480 6443762176 9666298304 0x7ffffffff 32 32 6 [(13962052416,6)] inpw_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_7 : (rs_7).all (fn_7 6) = true := by decide +kernel
lemma sub_7 : SubRefute 16110060480 6 :=
  prove_submat chk_7 (ball_cons sub_6 (ball_nil)) ok_7
def inpw_8 : List W := [⟨960,0x3ff,0x1c0701c0701c07,0x3f8,0x1c0701c0701ff8,0,0,0⟩,⟨61440,0xffc00,0xe0380e0380e038,0xf1c00,0xe0380e038f1c38,1,0,1⟩,⟨3932160,0xfffff00000,0x300c0300c0300c0,0xcff3f00000,0x300c0cff3f300c0,0,0,0⟩,⟨16106127360,0xfffff0000000000,0xc0300c0300c0300,0x3fcff0000000000,0x3fcffc0300c0300,0,0,0⟩,⟨1074008128,0x3ff00000,0x425094250942509,0x2f600000,0x42509426f642509,0,0,0⟩,⟨2148016256,0x3ff0000000000,0x148521485214852,0x3ad0000000000,0x14bad1485214852,0,0,0⟩,⟨4296032512,0xffc00ffc00ffc00,0x10040100401004,0xfec00fec00fec00,0xfec04fec04fec04,0,0,0⟩,⟨8592065024,0x3ff,0xa82a0a82a0a82a0,0x15f,0xa82a0a82a0a815f,0,0,0⟩]
abbrev fn_8 (k : ℕ) (s : St) : Bool := !noptF 16110121920 6443778560 9666343360 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_8 : List St := (inpw_8.sublists.filter (okRoot 0xfffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_8 : checkNode 16110121920 6443778560 9666343360 0xfffffffffffffff 32 32 7 [(16110060480,7)] inpw_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_8 : (rs_8).all (fn_8 7) = true := by decide +kernel
lemma sub_8 : SubRefute 16110121920 7 :=
  prove_submat chk_8 (ball_cons sub_7 (ball_nil)) ok_8
def inpw_9 : List W := [⟨77824,0x3f,0x30c3,0x3c,0x30fc,0,0,0⟩,⟨4980736,0xfc0,0xc30c,0xcc0,0xcccc,0,0,0⟩,⟨20401094656,0x3f000,0x30c30,0xf000,0xfc30,0,0,0⟩,⟨1074008064,0xfc0,0x11451,0xb80,0x11b91,0,0,0⟩,⟨2148016128,0x3f000,0x6186,0x39000,0x39186,0,0,0⟩,⟨17184129024,0x3f,0x28a28,0x17,0x28a17,0,0,0⟩]
abbrev fn_9 (k : ℕ) (s : St) : Bool := !noptF 20406153216 2147811328 18258341888 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_9 : List St := (inpw_9.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_9 : checkNode 20406153216 2147811328 18258341888 0x3ffff 0 0 4 [] inpw_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_9 : (rs_9).all (fn_9 4) = true := by decide +kernel
lemma sub_9 : SubRefute 20406153216 4 :=
  prove_submat chk_9 (ball_nil) ok_9
def inpw_10 : List W := [⟨94208,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,⟨6029312,0xfff000,0x30c30c30c,0xcf3000,0x30ccf330c,0,0,0⟩,⟨24696061952,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨1074008064,0x3f000,0x451451451,0x2e000,0x45146e451,0,0,0⟩,⟨2148016128,0x3f000000,0x186186186,0x39000000,0x1b9186186,0,0,0⟩,⟨4296032256,0xfc0fc003f,0x0,0xfc0fc003f,0xfc0fc003f,1,0,1⟩,⟨17184129024,0xfc0,0xa28a28a28,0x5c0,0xa28a285e8,0,0,0⟩]
abbrev fn_10 (k : ℕ) (s : St) : Bool := !noptF 24702185472 6443843584 18258341888 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_10 : List St := (inpw_10.sublists.filter (okRoot 0xfffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_10 : checkNode 24702185472 6443843584 18258341888 0xfffffffff 32 32 5 [(20406153216,5)] inpw_10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_10 : (rs_10).all (fn_10 5) = true := by decide +kernel
lemma sub_10 : SubRefute 24702185472 5 :=
  prove_submat chk_10 (ball_cons sub_9 (ball_nil)) ok_10
def inpw_11 : List W := [⟨1472,0x0,0x3c0f03c0f03c0f,0x0,0x3c0f03c0f03c0f,1,0,1⟩,⟨94208,0xfffff,0xc0300c0300c030,0xf3fcf,0xc0300c030f3fcf,0,0,0⟩,⟨6029312,0xfffff00000,0x300c0300c0300c0,0xcff3f00000,0x300c0cff3f300c0,0,0,0⟩,⟨24696061952,0xfffff0000000000,0xc0300c0300c0300,0x3fcff0000000000,0x3fcffc0300c0300,0,0,0⟩,⟨1074008128,0x3ff00000,0x445114451144511,0x2ee00000,0x44511446ee44511,0,0,0⟩,⟨2148016256,0x3ff0000000000,0x188621886218862,0x39d0000000000,0x18b9d1886218862,0,0,0⟩,⟨4296032512,0xffc00ffc00003ff,0x10040100401004,0xfec00fec00003fb,0xfec04fec04013fb,0,0,0⟩,⟨17184130048,0xffc00,0xa2288a2288a2288,0x5dc00,0xa2288a22885de88,0,0,0⟩]
abbrev fn_11 (k : ℕ) (s : St) : Bool := !noptF 24702186944 6443843584 18258343360 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_11 : List St := (inpw_11.sublists.filter (okRoot 0xfffffffffffffff 32 33 7)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_11 : checkNode 24702186944 6443843584 18258343360 0xfffffffffffffff 32 33 7 [(24702185472,6)] inpw_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_11 : (rs_11).all (fn_11 7) = true := by decide +kernel
lemma sub_11 : SubRefute 24702186944 7 :=
  prove_submat chk_11 (ball_cons sub_10 (ball_nil)) ok_11
def inpw_12 : List W := [⟨1600,0x3f,0x30c3,0x3c,0x30fc,0,0,0⟩,⟨102400,0xfc0,0xc30c,0xcc0,0xcccc,0,0,0⟩,⟨6553600,0x3f000,0x30c30,0xf000,0xfc30,0,0,0⟩,⟨266304,0x3f000,0x5145,0x3a000,0x3a145,0,0,0⟩,⟨2130432,0x3f,0x18618,0x27,0x18627,0,0,0⟩,⟨4260864,0xfc0,0x228a2,0x740,0x22762,0,0,0⟩]
abbrev fn_12 (k : ℕ) (s : St) : Bool := !noptF 6657600 328192 6329408 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_12 : List St := (inpw_12.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_12 : checkNode 6657600 328192 6329408 0x3ffff 0 0 4 [] inpw_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_12 : (rs_12).all (fn_12 4) = true := by decide +kernel
lemma sub_12 : SubRefute 6657600 4 :=
  prove_submat chk_12 (ball_nil) ok_12
def inpw_13 : List W := [⟨1728,0xfff,0x7007007007,0xff8,0x7007007ff8,0,0,0⟩,⟨110592,0xfff000,0x38038038038,0xfc7000,0x38038fc7038,0,0,0⟩,⟨7077888,0xfff000000,0x1c01c01c01c0,0xe3f000000,0x1c0e3f1c01c0,0,0,0⟩,⟨28991029248,0xfff000000000,0xe00e00e00e00,0x1ff000000000,0x1ffe00e00e00,1,0,1⟩,⟨1074008128,0xfff000000,0x209209209209,0xdf6000000,0x209df6209209,0,0,0⟩,⟨2148016256,0xfff000000000,0x52052052052,0xfad000000000,0xfad052052052,1,0,1⟩,⟨8592065024,0xfff,0x4a04a04a04a0,0xb5f,0x4a04a04a0b5f,0,0,0⟩,⟨17184130048,0xfff000,0x904904904904,0x6fb000,0x9049046fb904,0,0,0⟩]
abbrev fn_13 (k : ℕ) (s : St) : Bool := !noptF 28998219456 2147811840 26850407616 0xffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_13 : List St := (inpw_13.sublists.filter (okRoot 0xffffffffffff 32 33 6)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_13 : checkNode 28998219456 2147811840 26850407616 0xffffffffffff 32 33 6 [(6657600,5)] inpw_13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_13 : (rs_13).all (fn_13 6) = true := by decide +kernel
lemma sub_13 : SubRefute 28998219456 6 :=
  prove_submat chk_13 (ball_cons sub_12 (ball_nil)) ok_13
def inpw_14 : List W := [⟨1344,0x0,0x39ce7,0x0,0x39ce7,0,0,0⟩,⟨86016,0x3ff,0x42108,0x2f7,0x422f7,0,0,0⟩,⟨5505024,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨266304,0x7c00,0x4a529,0x5800,0x4d929,0,0,0⟩,⟨1065216,0xf801f,0x10842,0xe801d,0xe885d,0,0,0⟩,⟨4260864,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_14 (k : ℕ) (s : St) : Bool := !noptF 5592384 1392640 4199744 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_14 : List St := (inpw_14.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_14 : checkNode 5592384 1392640 4199744 0xfffff 0 0 4 [] inpw_14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_14 : (rs_14).all (fn_14 4) = true := by decide +kernel
lemma sub_14 : SubRefute 5592384 4 :=
  prove_submat chk_14 (ball_nil) ok_14
def inpw_15 : List W := [⟨1344,0x0,0x70e1c387,0x0,0x70e1c387,0,0,0⟩,⟨86016,0x3fff,0x81020408,0x3bf7,0x81023bf7,0,0,0⟩,⟨5505024,0xfffc000,0x102040810,0xdfbc000,0x10dfbc810,0,0,0⟩,⟨22548578304,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,1,0,1⟩,⟨1074008128,0x1fc000,0x2952a54a9,0x158000,0x2953594a9,0,0,0⟩,⟨4296032512,0x7ffe0007f,0x20408102,0x7dfa0007d,0x7dfa0817d,0,0,0⟩,⟨17184130048,0x3f80,0x54a952a54,0x1580,0x54a9515d4,0,0,0⟩]
abbrev fn_15 (k : ℕ) (s : St) : Bool := !noptF 22554170688 4296359936 18257810752 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_15 : List St := (inpw_15.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_15 : checkNode 22554170688 4296359936 18257810752 0x7ffffffff 32 32 5 [(5592384,5)] inpw_15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_15 : (rs_15).all (fn_15 5) = true := by decide +kernel
lemma sub_15 : SubRefute 22554170688 5 :=
  prove_submat chk_15 (ball_cons sub_14 (ball_nil)) ok_15
def inpw_16 : List W := [⟨448,0x0,0x39ce7,0x0,0x39ce7,0,0,0⟩,⟨1835008,0x3ff,0x42108,0x2f7,0x422f7,0,0,0⟩,⟨7516192768,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨1074004032,0x1f,0x8c631,0xe,0x8c62e,0,0,0⟩,⟨2148008064,0x7c00,0x5294a,0x5400,0x5554a,0,0,0⟩,⟨4296016128,0xf83e0,0x21084,0xd8360,0xd9364,0,0,0⟩]
abbrev fn_16 (k : ℕ) (s : St) : Bool := !noptF 7518028224 6443761664 1074266560 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_16 : List St := (inpw_16.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_16 : checkNode 7518028224 6443761664 1074266560 0xfffff 0 0 4 [] inpw_16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_16 : (rs_16).all (fn_16 4) = true := by decide +kernel
lemma sub_16 : SubRefute 7518028224 4 :=
  prove_submat chk_16 (ball_nil) ok_16
def inpw_17 : List W := [⟨448,0x0,0x70e1c387,0x0,0x70e1c387,0,0,0⟩,⟨28672,0x7f,0x183060c18,0x67,0x183060c67,1,0,1⟩,⟨1835008,0x1fff80,0x204081020,0x17ef80,0x20417efa0,0,0,0⟩,⟨7516192768,0x7ffe00000,0x408102040,0x3f7e00000,0x3f7f02040,0,0,0⟩,⟨1074008128,0x3f80,0x4993264c9,0x1b00,0x499325b49,0,0,0⟩,⟨2148016256,0xfe00000,0x3264c9932,0x9a00000,0x329ac9932,0,0,0⟩,⟨4296032512,0x7f01fc07f,0x40810204,0x7b01ec07b,0x7b09ec27b,0,0,0⟩]
abbrev fn_17 (k : ℕ) (s : St) : Bool := !noptF 7518056896 6443778048 1074278848 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_17 : List St := (inpw_17.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_17 : checkNode 7518056896 6443778048 1074278848 0x7ffffffff 32 32 5 [(7518028224,5)] inpw_17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_17 : (rs_17).all (fn_17 5) = true := by decide +kernel
lemma sub_17 : SubRefute 7518056896 5 :=
  prove_submat chk_17 (ball_cons sub_16 (ball_nil)) ok_17
def inpw_18 : List W := [⟨1408,0x0,0x39ce7,0x0,0x39ce7,0,0,0⟩,⟨90112,0x3ff,0x42108,0x2f7,0x422f7,0,0,0⟩,⟨23622320128,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨2147491968,0x7c00,0x4a529,0x5800,0x4d929,0,0,0⟩,⟨4294983936,0xf801f,0x10842,0xe801d,0xe885d,0,0,0⟩,⟨17179935744,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_18 (k : ℕ) (s : St) : Bool := !noptF 23622411648 6442532864 17179878784 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_18 : List St := (inpw_18.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_18 : checkNode 23622411648 6442532864 17179878784 0xfffff 0 0 4 [] inpw_18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_18 : (rs_18).all (fn_18 4) = true := by decide +kernel
lemma sub_18 : SubRefute 23622411648 4 :=
  prove_submat chk_18 (ball_nil) ok_18
def inpw_19 : List W := [⟨1408,0x0,0x70e1c387,0x0,0x70e1c387,0,0,0⟩,⟨90112,0x3fff,0x81020408,0x3bf7,0x81023bf7,0,0,0⟩,⟨5767168,0x1fc000,0x3060c1830,0x13c000,0x30613d830,1,0,1⟩,⟨23622320128,0x7ffe00000,0x408102040,0x3f7e00000,0x3f7f02040,0,0,0⟩,⟨2148016256,0xfe00000,0x193264c99,0xcc00000,0x19cc64c99,0,0,0⟩,⟨4296032512,0x7f01fc07f,0x20408102,0x7d01f407d,0x7d05f417d,0,0,0⟩,⟨17184130048,0x3f80,0x64c993264,0xd80,0x64c990de4,0,0,0⟩]
abbrev fn_19 (k : ℕ) (s : St) : Bool := !noptF 23628178816 6443581440 17184597376 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_19 : List St := (inpw_19.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_19 : checkNode 23628178816 6443581440 17184597376 0x7ffffffff 32 32 5 [(23622411648,5)] inpw_19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_19 : (rs_19).all (fn_19 5) = true := by decide +kernel
lemma sub_19 : SubRefute 23628178816 5 :=
  prove_submat chk_19 (ball_cons sub_18 (ball_nil)) ok_19
def inpw_20 : List W := [⟨896,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨3670016,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨15032385536,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨2148008064,0x7c00,0x294a5,0x6800,0x2e8a5,0,0,0⟩,⟨4296016128,0xf83e0,0x10842,0xe83a0,0xe8ba2,0,0,0⟩,⟨8592032256,0x1f,0xc6318,0x7,0xc6307,0,0,0⟩]
abbrev fn_20 (k : ℕ) (s : St) : Bool := !noptF 15036056448 6443500032 8592556416 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_20 : List St := (inpw_20.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_20 : checkNode 15036056448 6443500032 8592556416 0xfffff 0 0 5 [] inpw_20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_20 : (rs_20).all (fn_20 5) = true := by decide +kernel
lemma sub_20 : SubRefute 15036056448 5 :=
  prove_submat chk_20 (ball_nil) ok_20
def inpw_21 : List W := [⟨1792,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨114688,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨30064771072,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨4294983936,0xf83e0,0x8421,0xf03c0,0xf07c1,0,0,0⟩,⟨8589967872,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨17179935744,0x7c00,0x94a52,0x3400,0x93652,0,0,0⟩]
abbrev fn_21 (k : ℕ) (s : St) : Bool := !noptF 30064887552 4295049728 25769837824 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_21 : List St := (inpw_21.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_21 : checkNode 30064887552 4295049728 25769837824 0xfffff 0 0 5 [] inpw_21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_21 : (rs_21).all (fn_21 5) = true := by decide +kernel
lemma sub_21 : SubRefute 30064887552 5 :=
  prove_submat chk_21 (ball_nil) ok_21
def inpw_22 : List W := [⟨1792,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨114688,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨7340032,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨1065216,0xf83e0,0x8421,0xf03c0,0xf07c1,0,0,0⟩,⟨2130432,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨4260864,0x7c00,0x94a52,0x3400,0x93652,0,0,0⟩]
abbrev fn_22 (k : ℕ) (s : St) : Bool := !noptF 7456512 1131008 6325504 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_22 : List St := (inpw_22.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_22 : checkNode 7456512 1131008 6325504 0xfffff 0 0 5 [] inpw_22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_22 : (rs_22).all (fn_22 5) = true := by decide +kernel
lemma sub_22 : SubRefute 7456512 5 :=
  prove_submat chk_22 (ball_nil) ok_22
def inpw_23 : List W := [⟨704,0x3f,0x30c3,0x3c,0x30fc,0,0,0⟩,⟨2883584,0xfc0,0xc30c,0xcc0,0xcccc,0,0,0⟩,⟨11811160064,0x3f000,0x30c30,0xf000,0xfc30,0,0,0⟩,⟨1074004032,0xfc0,0x11451,0xb80,0x11b91,0,0,0⟩,⟨2148008064,0x3f000,0x6186,0x39000,0x39186,0,0,0⟩,⟨8592032256,0x3f,0x28a28,0x17,0x28a17,0,0,0⟩]
abbrev fn_23 (k : ℕ) (s : St) : Bool := !noptF 11814044352 2147746304 9666298048 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_23 : List St := (inpw_23.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_23 : checkNode 11814044352 2147746304 9666298048 0x3ffff 0 0 4 [] inpw_23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_23 : (rs_23).all (fn_23 4) = true := by decide +kernel
lemma sub_23 : SubRefute 11814044352 4 :=
  prove_submat chk_23 (ball_nil) ok_23
def inpw_24 : List W := [⟨1664,0x3f,0x30c3,0x3c,0x30fc,0,0,0⟩,⟨106496,0xfc0,0xc30c,0xcc0,0xcccc,0,0,0⟩,⟨27917287424,0x3f000,0x30c30,0xf000,0xfc30,0,0,0⟩,⟨2147491968,0x3f000,0x5145,0x3a000,0x3a145,0,0,0⟩,⟨8589967872,0x3f,0x18618,0x27,0x18627,0,0,0⟩,⟨17179935744,0xfc0,0x228a2,0x740,0x22762,0,0,0⟩]
abbrev fn_24 (k : ℕ) (s : St) : Bool := !noptF 27917395584 2147549696 25769845888 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_24 : List St := (inpw_24.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_24 : checkNode 27917395584 2147549696 25769845888 0x3ffff 0 0 4 [] inpw_24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_24 : (rs_24).all (fn_24 4) = true := by decide +kernel
lemma sub_24 : SubRefute 27917395584 4 :=
  prove_submat chk_24 (ball_nil) ok_24
def inpw_25 : List W := [⟨1984,0x1fff,0x3c01e00f007803c01e00f,0x1ff0,0x3c01e00f007803c01fff0,324518553658426727064630997286912,0,324518553658426727064630997286912⟩,⟨126976,0x7fffffe000,0x1c00e007003801c00e0070,0x7e3ff1e000,0x1c00e00700387e3ff1e070,5444538639922468902259988157831122518016,0,5444538639922468902259988157831122518016⟩,⟨8126464,0x1ffffff8000000000,0xe007003801c00e00700380,0x1c7fe3f8000000000,0xe00701c7fe3f8e00700380,348450472955117237604922051535128091426816,0,348450472955117237604922051535128091426816⟩,⟨33285996544,0x7fffffe0000000000000000,0x7003801c00e007003801c00,0xffc7fe0000000000000000,0xffc7ffc00e007003801c00,22300830269127423978854728488814261601042432,0,22300830269127423978854728488814261601042432⟩,⟨1074008128,0xfff8000000000,0x10448224112089044822411,0xdf70000000000,0x1044822411df71044822411,348450472960187840010631122600279387668481,0,348450472960187840010631122600279387668481⟩,⟨2148016256,0x3ffe0000000000000000,0x2881440a205102881440a2,0x3eba0000000000000000,0x28beba0a205102881440a2,22300830269127425236137580906043001804947520,0,22300830269127425236137580906043001804947520⟩,⟨4296032512,0x7ffc001fff0000003ffe000,0x100080040020010008004,0x7fec001ffb0000003ff6000,0x7fec009ffb0020013ff6004,86420913432007329475988364059576631296,0,86420913432007329475988364059576631296⟩,⟨8592065024,0x1fff,0x25012809404a02501280940,0x16bf,0x25012809404a025012816bf,22654638860452917697196129549354229397979136,0,22654638860452917697196129549354229397979136⟩,⟨17184130048,0x7ffc000000,0x48224112089044822411208,0x37dc000000,0x482241120890437de411208,5444538640001697367006860320586566995968,0,5444538640001697367006860320586566995968⟩]
abbrev fn_25 (k : ℕ) (s : St) : Bool := !noptF 33294251968 6443844096 26850407872 0x7ffffffffffffffffffffff 724951208993503431648653190831489593083299872 k s.ls s.pz s.ws
abbrev rs_25 : List St := (inpw_25.sublists.filter (okRoot 0x7ffffffffffffffffffffff 724951208993503431648653190831489593083299872 815570110117686209516581531324678734583568481 9)).map (fun l => ⟨0, Nat.sub 815570110117686209516581531324678734583568481 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_25 : checkNode 33294251968 6443844096 26850407872 0x7ffffffffffffffffffffff 724951208993503431648653190831489593083299872 815570110117686209516581531324678734583568481 9 [(32220243840,8),(31146235712,8),(16110121920,8),(24702186944,8),(28998219456,7),(16110060480,7),(32212379520,7),(7722816,7),(24702185472,6),(22554170688,6),(7518056896,6),(23628178816,6),(15036056448,6),(3461952,6),(13962052416,6),(30064887552,6),(15032443776,6),(7456512,6),(20406153216,5),(11814044352,5),(27917395584,5),(6657600,5),(7518028224,5),(23622411648,5),(5592384,5)] inpw_25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_25 : (rs_25).all (fn_25 9) = true := by decide +kernel
lemma sub_25 : SubRefute 33294251968 9 :=
  prove_submat chk_25 (ball_cons sub_2 (ball_cons sub_5 (ball_cons sub_8 (ball_cons sub_11 (ball_cons sub_13 (ball_cons sub_7 (ball_cons sub_1 (ball_cons sub_4 (ball_cons sub_10 (ball_cons sub_15 (ball_cons sub_17 (ball_cons sub_19 (ball_cons sub_20 (ball_cons sub_3 (ball_cons sub_6 (ball_cons sub_21 (ball_cons sub_0 (ball_cons sub_22 (ball_cons sub_9 (ball_cons sub_23 (ball_cons sub_24 (ball_cons sub_12 (ball_cons sub_16 (ball_cons sub_18 (ball_cons sub_14 (ball_nil)))))))))))))))))))))))))) ok_25
def inpw_26 : List W := [⟨1792,0xf,0x33333,0xc,0x3333c,0,0,0⟩,⟨114688,0xff0,0x44444,0xbb0,0x44bb4,0,0,0⟩,⟨469762048,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨67125504,0xf0f0,0x11111,0xe0e0,0x1e1e1,0,0,0⟩,⟨134251008,0xf000f,0x44444,0xb000b,0xb444b,0,0,0⟩,⟨268502016,0xf00,0xaaaaa,0x500,0xaa5aa,0,0,0⟩]
abbrev fn_26 (k : ℕ) (s : St) : Bool := !noptF 469878528 201409024 268469504 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_26 : List St := (inpw_26.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_26 : checkNode 469878528 201409024 268469504 0xfffff 0 0 5 [] inpw_26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_26 : (rs_26).all (fn_26 5) = true := by decide +kernel
lemma sub_26 : SubRefute 469878528 5 :=
  prove_submat chk_26 (ball_nil) ok_26
def inpw_27 : List W := [⟨1792,0x3f,0xc30c30c3,0x3c,0xc30c30fc,0,0,0⟩,⟨114688,0x3ffc0,0x104104104,0x3bec0,0x10413bec4,0,0,0⟩,⟨469762048,0x3ffc0000,0x208208208,0x37dc0000,0x237dc8208,0,0,0⟩,⟨30064771072,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,1,0,1⟩,⟨4362092800,0xfc0fc0fc0,0x41041041,0xf80f80f80,0xf81f81f81,0,0,0⟩,⟨8724185600,0x3f00003f,0x514514514,0x2b00002b,0x52b51452b,0,0,0⟩,⟨17448371200,0x3f000,0xaaaaaaaaa,0x15000,0xaaaa95aaa,0,0,0⟩]
abbrev fn_27 (k : ℕ) (s : St) : Bool := !noptF 30534649600 4496376320 26038273280 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_27 : List St := (inpw_27.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_27 : checkNode 30534649600 4496376320 26038273280 0xfffffffff 32 32 6 [(469878528,6)] inpw_27 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_27 : (rs_27).all (fn_27 6) = true := by decide +kernel
lemma sub_27 : SubRefute 30534649600 6 :=
  prove_submat chk_27 (ball_cons sub_26 (ball_nil)) ok_27
def inpw_28 : List W := [⟨1920,0x1ff,0x1c0e070381c0e07,0x1f8,0x1c0e070381c0ff8,0,0,0⟩,⟨122880,0x7fffe00,0x6030180c0603018,0x79fce00,0x6030180c79fce18,0,0,0⟩,⟨503316480,0x1ffff8000000,0x180c06030180c060,0x19fcf8000000,0x180c19fcf980c060,0,0,0⟩,⟨32212254720,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0,0,0⟩,⟨2181046400,0x3fe00000000000,0xa45229148a45229,0x3ac00000000000,0xa7ac29148a45229,1,0,1⟩,⟨4362092800,0x7fc0000ff803fe00,0x80402010080402,0x7f40000fe803fa00,0x7f40402fe80bfa02,0,0,0⟩,⟨8724185600,0x1ff0000001ff,0x2412090482412090,0x16f00000016f,0x241216f48241216f,0,0,0⟩,⟨17448371200,0x7fc0000,0x5128944a25128944,0x2ec0000,0x5128944a22ee8944,0,0,0⟩]
abbrev fn_28 (k : ℕ) (s : St) : Bool := !noptF 32715696000 6643859968 26071836032 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_28 : List St := (inpw_28.sublists.filter (okRoot 0x7fffffffffffffff 32 33 8)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_28 : checkNode 32715696000 6643859968 26071836032 0x7fffffffffffffff 32 33 8 [(30534649600,7)] inpw_28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_28 : (rs_28).all (fn_28 8) = true := by decide +kernel
lemma sub_28 : SubRefute 32715696000 8 :=
  prove_submat chk_28 (ball_cons sub_27 (ball_nil)) ok_28
def inpw_29 : List W := [⟨1792,0x3f,0xc30c30c3,0x3c,0xc30c30fc,0,0,0⟩,⟨114688,0x3ffc0,0x104104104,0x3bec0,0x10413bec4,0,0,0⟩,⟨7340032,0xfc0000,0x618618618,0x9c0000,0x6189d8618,1,0,1⟩,⟨469762048,0xfff000000,0x820820820,0x7df000000,0x7df820820,0,0,0⟩,⟨68174080,0x3ffc0fc0,0x41041041,0x3ef80f80,0x7ef81f81,0,0,0⟩,⟨136348160,0xfc000003f,0x30c30c30c,0xcc0000033,0xccc30c333,0,0,0⟩,⟨272696320,0x3f000,0xcb2cb2cb2,0xd000,0xcb2c8dcb2,0,0,0⟩]
abbrev fn_29 (k : ℕ) (s : St) : Bool := !noptF 477218560 202457600 274760960 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_29 : List St := (inpw_29.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_29 : checkNode 477218560 202457600 274760960 0xfffffffff 32 32 6 [(469878528,6)] inpw_29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_29 : (rs_29).all (fn_29 6) = true := by decide +kernel
lemma sub_29 : SubRefute 477218560 6 :=
  prove_submat chk_29 (ball_cons sub_26 (ball_nil)) ok_29
def inpw_30 : List W := [⟨1856,0x1ff,0x1c0e070381c0e07,0x1f8,0x1c0e070381c0ff8,0,0,0⟩,⟨118784,0x7fffe00,0x6030180c0603018,0x79fce00,0x6030180c79fce18,0,0,0⟩,⟨7602176,0x1ffff8000000,0x180c06030180c060,0x19fcf8000000,0x180c19fcf980c060,0,0,0⟩,⟨486539264,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0,0,0⟩,⟨17043520,0xff8000000,0x225128944a251289,0xbb0000000,0x2251289bb2251289,1,0,1⟩,⟨68174080,0x3ffff00003fe00,0x80402010080402,0x3fbfd00003fa00,0xbfbfd0100bfa02,0,0,0⟩,⟨136348160,0x7fc00000000001ff,0xc06030180c06030,0x73c00000000001cf,0x73c6030180c061cf,0,0,0⟩,⟨272696320,0x7fc0000,0x5128944a25128944,0x2ec0000,0x5128944a22ee8944,0,0,0⟩]
abbrev fn_30 (k : ℕ) (s : St) : Bool := !noptF 494262080 202719744 291542336 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_30 : List St := (inpw_30.sublists.filter (okRoot 0x7fffffffffffffff 32 33 8)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_30 : checkNode 494262080 202719744 291542336 0x7fffffffffffffff 32 33 8 [(477218560,7)] inpw_30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_30 : (rs_30).all (fn_30 8) = true := by decide +kernel
lemma sub_30 : SubRefute 494262080 8 :=
  prove_submat chk_30 (ball_cons sub_29 (ball_nil)) ok_30
def inpw_31 : List W := [⟨896,0xf,0x33333,0xc,0x3333c,0,0,0⟩,⟨234881024,0xff0,0x44444,0xbb0,0x44bb4,0,0,0⟩,⟨15032385536,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨2181038208,0xf000,0x55555,0xa000,0x5a555,0,0,0⟩,⟨4362076416,0xf00f0,0x22222,0xd00d0,0xd22d2,0,0,0⟩,⟨8724152832,0xf0f,0x88888,0x707,0x88787,0,0,0⟩]
abbrev fn_31 (k : ℕ) (s : St) : Bool := !noptF 15267267456 6643778048 8623489408 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_31 : List St := (inpw_31.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_31 : checkNode 15267267456 6643778048 8623489408 0xfffff 0 0 5 [] inpw_31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_31 : (rs_31).all (fn_31 5) = true := by decide +kernel
lemma sub_31 : SubRefute 15267267456 5 :=
  prove_submat chk_31 (ball_nil) ok_31
def inpw_32 : List W := [⟨896,0x3f,0xc30c30c3,0x3c,0xc30c30fc,0,0,0⟩,⟨3670016,0xfc0,0x30c30c30c,0xcc0,0x30c30cccc,1,0,1⟩,⟨234881024,0xfff000,0x410410410,0xbef000,0x410bef410,0,0,0⟩,⟨15032385536,0xfff000000,0x820820820,0x7df000000,0x7df820820,0,0,0⟩,⟨2181562496,0x3f000000,0x555555555,0x2a000000,0x56a555555,0,0,0⟩,⟨4363124992,0xfc003ffc0,0x82082082,0xf4003df40,0xf420bdf42,0,0,0⟩,⟨8726249984,0xfc003f,0xa28a28a28,0x5c0017,0xa285e8a17,0,0,0⟩]
abbrev fn_32 (k : ℕ) (s : St) : Bool := !noptF 15270937472 6644826624 8626110848 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_32 : List St := (inpw_32.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_32 : checkNode 15270937472 6644826624 8626110848 0xfffffffff 32 32 6 [(15267267456,6)] inpw_32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_32 : (rs_32).all (fn_32 6) = true := by decide +kernel
lemma sub_32 : SubRefute 15270937472 6 :=
  prove_submat chk_32 (ball_cons sub_31 (ball_nil)) ok_32
def inpw_33 : List W := [⟨960,0x1ff,0x1c0e070381c0e07,0x1f8,0x1c0e070381c0ff8,0,0,0⟩,⟨3932160,0x7fffe00,0x6030180c0603018,0x79fce00,0x6030180c79fce18,0,0,0⟩,⟨251658240,0x1ffff8000000,0x180c06030180c060,0x19fcf8000000,0x180c19fcf980c060,0,0,0⟩,⟨16106127360,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0,0,0⟩,⟨1090781248,0x3fe00,0x28542a150a8542a1,0x2bc00,0x28542a150a86bca1,1,0,1⟩,⟨2181562496,0x3fe00000000000,0x128944a25128944a,0x36a00000000000,0x12b6a4a25128944a,0,0,0⟩,⟨4363124992,0x7fc0000ffffc0000,0x100804020100804,0x7ec0000fdfec0000,0x7ec0804fdfec0804,0,0,0⟩,⟨8726249984,0x1ff0000001ff,0x4422110884422110,0xef0000000ef,0x44220ef8844220ef,0,0,0⟩]
abbrev fn_33 (k : ℕ) (s : St) : Bool := !noptF 16361718720 6645088768 9716629952 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_33 : List St := (inpw_33.sublists.filter (okRoot 0x7fffffffffffffff 32 33 8)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_33 : checkNode 16361718720 6645088768 9716629952 0x7fffffffffffffff 32 33 8 [(15270937472,7)] inpw_33 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_33 : (rs_33).all (fn_33 8) = true := by decide +kernel
lemma sub_33 : SubRefute 16361718720 8 :=
  prove_submat chk_33 (ball_cons sub_32 (ball_nil)) ok_33
def inpw_34 : List W := [⟨1984,0xffff,0xf000f000f000f000f000f000f000f000f,0xfff0,0xf000f000f000f000f000f000f000ffff0,0,0,0⟩,⟨126976,0xffffffff0000,0x7000700070007000700070007000700070,0xff8fff8f0000,0x7000700070007000700070ff8fff8f0070,262144,0,262144⟩,⟨8126464,0xffffffff000000000000,0x38003800380038003800380038003800380,0xfc7ffc7f000000000000,0x380038003800380fc7ffc7f038003800380,64,0,64⟩,⟨520093696,0xffffffff00000000000000000000,0x1c001c001c001c001c001c001c001c001c00,0xe3ffe3ff00000000000000000000,0x1c001c00e3ffe3ff1c001c001c001c001c00,1,0,1⟩,⟨33285996544,0xffffffff0000000000000000000000000000,0xe000e000e000e000e000e000e000e000e000,0x1fff1fff0000000000000000000000000000,0x1fff1fffe000e000e000e000e000e000e000,4096,0,4096⟩,⟨1090785344,0xffff000000000000,0x241124112411241124112411241124112411,0xdbee000000000000,0x24112411241124112411dbee241124112411,64,0,64⟩,⟨2181570688,0xffff0000000000000000000000000000,0x8a208a208a208a208a208a208a208a208a2,0xf75d0000000000000000000000000000,0x8a2f75d08a208a208a208a208a208a208a2,4096,0,4096⟩,⟨4363141376,0xffff00000000ffffffff00000000ffff0000,0x400040004000400040004000400040004,0xfffb00000000fffbfffb00000000fffb0000,0xfffb00040004fffbfffb00040004fffb0004,0,0,0⟩,⟨8726282752,0xffff00000000000000000000ffff,0x414041404140414041404140414041404140,0xbebf00000000000000000000bebf,0x41404140bebf41404140414041404140bebf,0,0,0⟩,⟨17452565504,0xffff00000000,0x920892089208920892089208920892089208,0x6df700000000,0x9208920892089208920892086df792089208,262144,0,262144⟩]
abbrev fn_34 (k : ℕ) (s : St) : Bool := !noptF 33814345664 6645170688 27169174976 0xffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_34 : List St := (inpw_34.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff 8521760 8788064 10)).map (fun l => ⟨0, Nat.sub 8788064 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_34 : checkNode 33814345664 6645170688 27169174976 0xffffffffffffffffffffffffffffffffffff 8521760 8788064 10 [(33294251968,10),(32715696000,9),(494262080,9),(16361718720,9)] inpw_34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_34 : (rs_34).all (fn_34 10) = true := by decide +kernel
lemma sub_34 : SubRefute 33814345664 10 :=
  prove_submat chk_34 (ball_cons sub_25 (ball_cons sub_28 (ball_cons sub_30 (ball_cons sub_33 (ball_nil))))) ok_34
def inpw_35 : List W := [⟨14,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨896,0xf00,0x66666,0x900,0x66966,0,0,0⟩,⟨15032385536,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨2147483778,0xf000,0x33333,0xc000,0x3c333,0,0,0⟩,⟨4294967556,0xf000f,0x44444,0xb000b,0xb444b,0,0,0⟩,⟨8589935112,0xff0,0x88888,0x770,0x88778,0,0,0⟩]
abbrev fn_35 (k : ℕ) (s : St) : Bool := !noptF 15032386446 6442451468 8589934978 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_35 : List St := (inpw_35.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_35 : checkNode 15032386446 6442451468 8589934978 0xfffff 0 0 5 [] inpw_35 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_35 : (rs_35).all (fn_35 5) = true := by decide +kernel
lemma sub_35 : SubRefute 15032386446 5 :=
  prove_submat chk_35 (ball_nil) ok_35
def inpw_36 : List W := [⟨14,0xfff,0x41041041,0xfbe,0x41041fbe,0,0,0⟩,⟨896,0x3f000,0x186186186,0x39000,0x1861b9186,0,0,0⟩,⟨3670016,0xfc0000,0x618618618,0x9c0000,0x6189d8618,1,0,1⟩,⟨15032385536,0xfff000000,0x820820820,0x7df000000,0x7df820820,0,0,0⟩,⟨2148008066,0x3f000000,0x2cb2cb2cb,0x34000000,0x2f42cb2cb,0,0,0⟩,⟨4296016132,0xfc0fc003f,0x104104104,0xec0ec003b,0xec4ec413b,0,0,0⟩,⟨8592032264,0x3ffc0,0xc30c30c30,0xf3c0,0xc30c0f3f0,0,0,0⟩]
abbrev fn_36 (k : ℕ) (s : St) : Bool := !noptF 15036056462 6443500044 8592556418 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_36 : List St := (inpw_36.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_36 : checkNode 15036056462 6443500044 8592556418 0xfffffffff 32 32 6 [(15032386446,6)] inpw_36 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_36 : (rs_36).all (fn_36 6) = true := by decide +kernel
lemma sub_36 : SubRefute 15036056462 6 :=
  prove_submat chk_36 (ball_cons sub_35 (ball_nil)) ok_36
def inpw_37 : List W := [⟨15,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0,0,0⟩,⟨960,0x7fc0000,0x70381c0e070381c,0x78c0000,0x70381c0e78c381c,0,0,0⟩,⟨3932160,0x1ffff8000000,0x180c06030180c060,0x19fcf8000000,0x180c19fcf980c060,0,0,0⟩,⟨16106127360,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0,0,0⟩,⟨1074004033,0xff8000000,0x2150a8542a150a85,0xbd0000000,0x2150a85bd2150a85,1,0,1⟩,⟨2148008066,0x3fe00000000000,0xa8542a150a8542a,0x3aa00000000000,0xabaa2a150a8542a,0,0,0⟩,⟨4296016132,0x7fc01ff0000001ff,0x402010080402010,0x7bc01ef0000001ef,0x7bc21ef0804021ef,0,0,0⟩,⟨8592032264,0x7fffe00,0x5028140a05028140,0x2fd7e00,0x5028140a02fd7f40,0,0,0⟩]
abbrev fn_37 (k : ℕ) (s : St) : Bool := !noptF 16110060495 6443762188 9666298307 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_37 : List St := (inpw_37.sublists.filter (okRoot 0x7fffffffffffffff 32 33 8)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_37 : checkNode 16110060495 6443762188 9666298307 0x7fffffffffffffff 32 33 8 [(15036056462,7)] inpw_37 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_37 : (rs_37).all (fn_37 8) = true := by decide +kernel
lemma sub_37 : SubRefute 16110060495 8 :=
  prove_submat chk_37 (ball_cons sub_36 (ball_nil)) ok_37
def inpw_38 : List W := [⟨31,0xfffffffff,0x3003003003003003003003,0xffcffcffc,0x3003003003003ffcffcffc,0,0,0⟩,⟨1984,0xfff000000000,0x3c03c03c03c03c03c03c03c,0xfc3000000000,0x3c03c03c03cfc303c03c03c,0,0,0⟩,⟨8126464,0xffffff000000000000,0x1c01c01c01c01c01c01c01c0,0xe3fe3f000000000000,0x1c01c0e3fe3f1c01c01c01c0,0,0,0⟩,⟨33285996544,0xffffff000000000000000000,0xe00e00e00e00e00e00e00e00,0x1ff1ff000000000000000000,0x1ff1ffe00e00e00e00e00e00,0,0,0⟩,⟨1074004033,0xfff000000000000,0x205205205205205205205205,0xdfa000000000000,0x205205205dfa205205205205,0,0,0⟩,⟨2148008066,0xfff000000000000000000,0x4a04a04a04a04a04a04a04a,0xfb5000000000000000000,0x4afb504a04a04a04a04a04a,0,0,0⟩,⟨4296016132,0xfff000fff000000000000fff,0x10010010010010010010010,0xfef000fef000000000000fef,0xfef010fef010010010010fef,0,0,0⟩,⟨8592032264,0xfff000fff000,0x480480480480480480480480,0xb7f000b7f000,0x480480480480b7f480b7f480,0,0,0⟩,⟨17184064528,0xfff000000,0x920920920920920920920920,0x6df000000,0x9209209209209206df920920,1,0,1⟩]
abbrev fn_38 (k : ℕ) (s : St) : Bool := !noptF 33294125023 6443762204 26850362819 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_38 : List St := (inpw_38.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_38 : checkNode 33294125023 6443762204 26850362819 0xffffffffffffffffffffffff 32 32 9 [(16110060495,9)] inpw_38 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_38 : (rs_38).all (fn_38 9) = true := by decide +kernel
lemma sub_38 : SubRefute 33294125023 9 :=
  prove_submat chk_38 (ball_cons sub_37 (ball_nil)) ok_38
def inpw_39 : List W := [⟨11,0x3f,0x30c3,0x3c,0x30fc,0,0,0⟩,⟨2883584,0xfc0,0xc30c,0xcc0,0xcccc,0,0,0⟩,⟨11811160064,0x3f000,0x30c30,0xf000,0xfc30,0,0,0⟩,⟨1074003969,0xfc0,0x11451,0xb80,0x11b91,0,0,0⟩,⟨2148007938,0x3f000,0x6186,0x39000,0x39186,0,0,0⟩,⟨8592031752,0x3f,0x28a28,0x17,0x28a17,0,0,0⟩]
abbrev fn_39 (k : ℕ) (s : St) : Bool := !noptF 11814043659 2147745800 9666297859 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_39 : List St := (inpw_39.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_39 : checkNode 11814043659 2147745800 9666297859 0x3ffff 0 0 4 [] inpw_39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_39 : (rs_39).all (fn_39 4) = true := by decide +kernel
lemma sub_39 : SubRefute 11814043659 4 :=
  prove_submat chk_39 (ball_nil) ok_39
def inpw_40 : List W := [⟨27,0xffff,0x3030303,0xfcfc,0x303fcfc,0,0,0⟩,⟨7077888,0xff0000,0x1c1c1c1c,0xe30000,0x1ce31c1c,0,0,0⟩,⟨28991029248,0xff000000,0xe0e0e0e0,0x1f000000,0x1fe0e0e0,0,0,0⟩,⟨1074003969,0xff0000,0x21212121,0xde0000,0x21de2121,0,0,0⟩,⟨2148007938,0xff000000,0x6060606,0xf9000000,0xf9060606,0,0,0⟩,⟨8592031752,0xff,0x48484848,0xb7,0x484848b7,0,0,0⟩,⟨17184063504,0xff00,0x90909090,0x6f00,0x90906f90,1,0,1⟩]
abbrev fn_40 (k : ℕ) (s : St) : Bool := !noptF 28998107163 2147745816 26850361347 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_40 : List St := (inpw_40.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_40 : checkNode 28998107163 2147745816 26850361347 0xffffffff 32 32 5 [(11814043659,5)] inpw_40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_40 : (rs_40).all (fn_40 5) = true := by decide +kernel
lemma sub_40 : SubRefute 28998107163 5 :=
  prove_submat chk_40 (ball_cons sub_39 (ball_nil)) ok_40
def inpw_41 : List W := [⟨27,0x3fffff,0x300600c01803,0x3fe7fc,0x300600ffe7fc,0,0,0⟩,⟨110592,0x1ffc00000,0x1c0380700e01c,0x1f8c00000,0x1c039f8c0e01c,1,0,1⟩,⟨7077888,0xffe00000000,0xe01c0380700e0,0xe3e00000000,0xe0e3e380700e0,0,0,0⟩,⟨28991029248,0x7ff00000000000,0x700e01c0380700,0xff00000000000,0xffe01c0380700,0,0,0⟩,⟨1074008065,0xffe00000000,0x10520a41482905,0xdf400000000,0x105df441482905,0,0,0⟩,⟨2148016130,0x7ff00000000000,0x2a0540a81502a,0x7d500000000000,0x7d50540a81502a,0,0,0⟩,⟨8592064520,0x7ff,0x2504a094128250,0x5af,0x2504a0941285af,0,0,0⟩,⟨17184129040,0x1fffff800,0x48090120240480,0xdfdbf800,0x480900dfdbfc80,0,0,0⟩]
abbrev fn_41 (k : ℕ) (s : St) : Bool := !noptF 28998217755 2147811352 26850406403 0x7fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_41 : List St := (inpw_41.sublists.filter (okRoot 0x7fffffffffffff 32 33 7)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_41 : checkNode 28998217755 2147811352 26850406403 0x7fffffffffffff 32 33 7 [(28998107163,6)] inpw_41 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_41 : (rs_41).all (fn_41 7) = true := by decide +kernel
lemma sub_41 : SubRefute 28998217755 7 :=
  prove_submat chk_41 (ball_cons sub_40 (ball_nil)) ok_41
def inpw_42 : List W := [⟨31,0x1ffffffff,0x300600c0180300600c01803,0x1ff3fe7fc,0x300600c01803007ff3fe7fc,0,0,0⟩,⟨126976,0x7ffffe00000000,0x1c0380700e01c0380700e01c,0x7e3fc600000000,0x1c0380700e7e3fc60700e01c,0,0,0⟩,⟨8126464,0x1fffff80000000000000,0xe01c0380700e01c0380700e0,0x1c7f8f80000000000000,0xe01c1c7f8f8e01c0380700e0,0,0,0⟩,⟨33285996544,0x7ffffe0000000000000000000,0x700e01c0380700e01c0380700,0xff1fe0000000000000000000,0xff1ffc0380700e01c0380700,0,0,0⟩,⟨1074008065,0x3ff80000000000000,0x10520a4148290520a41482905,0x37d00000000000000,0x10520a4177d10520a41482905,0,0,0⟩,⟨2148016130,0xffe0000000000000000000,0x2a0540a81502a0540a81502a,0xfaa0000000000000000000,0x2afaa0a81502a0540a81502a,0,0,0⟩,⟨4296032260,0x7ff001ffc00000ffe000007ff,0x0,0x7ff001ffc00000ffe000007ff,0x7ff001ffc00000ffe000007ff,1,0,1⟩,⟨8592064520,0x3ff800,0x2504a0941282504a094128250,0x2d7800,0x2504a0941282504a0942d7a50,0,0,0⟩,⟨17184129040,0x7ff001ffc00000,0x4809012024048090120240480,0x37f000dfc00000,0x4809012024037f900dfe40480,0,0,0⟩]
abbrev fn_42 (k : ℕ) (s : St) : Bool := !noptF 33294250015 6443843612 26850406403 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_42 : List St := (inpw_42.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_42 : checkNode 33294250015 6443843612 26850406403 0x7ffffffffffffffffffffffff 32 32 8 [(28998217755,8)] inpw_42 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_42 : (rs_42).all (fn_42 8) = true := by decide +kernel
lemma sub_42 : SubRefute 33294250015 8 :=
  prove_submat chk_42 (ball_cons sub_41 (ball_nil)) ok_42
def inpw_43 : List W := [⟨14,0xfff,0x41041041,0xfbe,0x41041fbe,0,0,0⟩,⟨896,0x3f000,0x186186186,0x39000,0x1861b9186,0,0,0⟩,⟨57344,0xfc0000,0x618618618,0x9c0000,0x6189d8618,1,0,1⟩,⟨15032385536,0xfff000000,0x820820820,0x7df000000,0x7df820820,0,0,0⟩,⟨2147491970,0x3f000000,0x2cb2cb2cb,0x34000000,0x2f42cb2cb,0,0,0⟩,⟨4294983940,0xfc0fc003f,0x104104104,0xec0ec003b,0xec4ec413b,0,0,0⟩,⟨8589967880,0x3ffc0,0xc30c30c30,0xf3c0,0xc30c0f3f0,0,0,0⟩]
abbrev fn_43 (k : ℕ) (s : St) : Bool := !noptF 15032443790 6442467852 8589975938 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_43 : List St := (inpw_43.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_43 : checkNode 15032443790 6442467852 8589975938 0xfffffffff 32 32 6 [(15032386446,6)] inpw_43 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_43 : (rs_43).all (fn_43 6) = true := by decide +kernel
lemma sub_43 : SubRefute 15032443790 6 :=
  prove_submat chk_43 (ball_cons sub_35 (ball_nil)) ok_43
def inpw_44 : List W := [⟨30,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,0,0,0⟩,⟨1920,0xff000000,0xe0e0e0e0e0e0e0e,0xf1000000,0xe0e0e0ef10e0e0e,0,0,0⟩,⟨122880,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,0,0,0⟩,⟨32212254720,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,0,0,0⟩,⟨2147491970,0xff000000000000,0x1313131313131313,0xec000000000000,0x13ec131313131313,0,0,0⟩,⟨4294983940,0xff0000ff000000ff,0x404040404040404,0xfb0000fb000000fb,0xfb0404fb040404fb,0,0,0⟩,⟨8589967880,0xff00ff00,0x6060606060606060,0x9f009f00,0x606060609f609f60,0,0,0⟩,⟨17179935760,0xff0000ff0000,0x8888888888888888,0x770000770000,0x8888778888778888,1,0,1⟩]
abbrev fn_44 (k : ℕ) (s : St) : Bool := !noptF 32212379550 6442533404 25769846146 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_44 : List St := (inpw_44.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_44 : checkNode 32212379550 6442533404 25769846146 0xffffffffffffffff 32 32 7 [(15032443790,7)] inpw_44 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_44 : (rs_44).all (fn_44 7) = true := by decide +kernel
lemma sub_44 : SubRefute 32212379550 7 :=
  prove_submat chk_44 (ball_cons sub_43 (ball_nil)) ok_44
def inpw_45 : List W := [⟨30,0x1ffffffff,0x10020040080100200400801,0x1ffbff7fe,0x100200400801003ffbff7fe,0,0,0⟩,⟨1920,0xffe00000000,0xe01c0380700e01c0380700e,0xfe200000000,0xe01c0380700efe20380700e,0,0,0⟩,⟨122880,0x3fffff00000000000,0x300600c0180300600c018030,0x3e7fcf00000000000,0x300600c3e7fcf0600c018030,0,0,0⟩,⟨7864320,0x1ffc0000000000000000,0x1c0380700e01c0380700e01c0,0x18fc0000000000000000,0x1c03818fce01c0380700e01c0,1,0,1⟩,⟨32212254720,0x7ffffe0000000000000000000,0x600c0180300600c0180300600,0x1ff3fe0000000000000000000,0x1ff3ff80300600c0180300600,0,0,0⟩,⟨2148016258,0xffe0000000000000000000,0x530a614c298530a614c29853,0xf580000000000000000000,0x53f5814c298530a614c29853,0,0,0⟩,⟨4296032516,0x7ff001ffc007ff000000007ff,0x40080100200400801002004,0x7fb001fec007fb000000007fb,0x7fb009fec027fb008010027fb,0,0,0⟩,⟨8592065032,0xffe003ff800,0x2a0540a81502a0540a81502a0,0xabe002af800,0x2a0540a81502a0abea82afaa0,0,0,0⟩,⟨17184130064,0x3ff800001ffc00000,0x508a1142284508a1142284508,0x17b800000bdc00000,0x508a114217bd08a10bde84508,0,0,0⟩]
abbrev fn_45 (k : ℕ) (s : St) : Bool := !noptF 32220243870 6443581980 25776661890 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_45 : List St := (inpw_45.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_45 : checkNode 32220243870 6443581980 25776661890 0x7ffffffffffffffffffffffff 32 32 8 [(32212379550,8)] inpw_45 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_45 : (rs_45).all (fn_45 8) = true := by decide +kernel
lemma sub_45 : SubRefute 32220243870 8 :=
  prove_submat chk_45 (ball_cons sub_44 (ball_nil)) ok_45
def inpw_46 : List W := [⟨31,0x1fffffffffff,0x180030006000c00180030006000c0018003,0x1fff3ffe7ffc,0x180030006000c00180030007fff3ffe7ffc,64,0,64⟩,⟨1984,0xfffe00000000000,0x1e003c007800f001e003c007800f001e003c,0xff8600000000000,0x1e003c007800f001e003cff8600f001e003c,4096,0,4096⟩,⟨126976,0x3fffffff000000000000000,0xe001c0038007000e001c0038007000e001c0,0x3f1ffe3f000000000000000,0xe001c003800703f1ffe3f038007000e001c0,1,0,1⟩,⟨8126464,0xfffffffc0000000000000000000000,0x7000e001c0038007000e001c0038007000e00,0xe3ffc7fc0000000000000000000000,0x7000e00e3ffc7fc7000e001c0038007000e00,0,0,0⟩,⟨33285996544,0x3fffffff000000000000000000000000000000,0x38007000e001c0038007000e001c0038007000,0x7ff8fff000000000000000000000000000000,0x7ff8fffe001c0038007000e001c0038007000,0,0,0⟩,⟨1074008129,0x1fffc0000000000000000000000,0x8229045208a41148229045208a41148229045,0x1bee80000000000000000000000,0x8229045208bbee88229045208a41148229045,262144,0,262144⟩,⟨2148016258,0x7fff000000000000000000000000000000,0x145028a05140a28145028a05140a28145028a,0x7d75000000000000000000000000000000,0x1457d7505140a28145028a05140a28145028a,0,0,0⟩,⟨4296032516,0x3fff8000fffe00000007fff000000000007fff,0x80010002000400080010002000400080010,0x3ff78000ffde00000007fef000000000007fef,0x3ff78010ffde00400087fef002000400087fef,0,0,0⟩,⟨8592065032,0xfffe0003fff8000,0x128025004a00940128025004a0094012802500,0xb5fe0002d7f8000,0x128025004a0094012802500b5fe9402d7fa500,0,0,0⟩,⟨17184130064,0x3fff80000001fffc0000000,0x24104820904120824104820904120824104820,0x1bef80000000df7c0000000,0x2410482090412081befc8209040df7e4104820,0,0,0⟩]
abbrev fn_46 (k : ℕ) (s : St) : Bool := !noptF 33294251999 6443844124 26850407875 0x3fffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_46 : List St := (inpw_46.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 8521760 8788000 10)).map (fun l => ⟨0, Nat.sub 8788000 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_46 : checkNode 33294251999 6443844124 26850407875 0x3fffffffffffffffffffffffffffffffffffff 8521760 8788000 10 [(33294125023,10),(33294251968,10),(33294250015,9),(32220243870,9)] inpw_46 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_46 : (rs_46).all (fn_46 10) = true := by decide +kernel
lemma sub_46 : SubRefute 33294251999 10 :=
  prove_submat chk_46 (ball_cons sub_38 (ball_cons sub_25 (ball_cons sub_42 (ball_cons sub_45 (ball_nil))))) ok_46
def inpw_47 : List W := [⟨15,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,⟨3932160,0xfff000,0x30c30c30c,0xcf3000,0x30ccf330c,0,0,0⟩,⟨16106127360,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨1074003969,0x3f000,0x451451451,0x2e000,0x45146e451,0,0,0⟩,⟨2148007938,0x3f000000,0x186186186,0x39000000,0x1b9186186,0,0,0⟩,⟨4296015876,0xfc0fc003f,0x0,0xfc0fc003f,0xfc0fc003f,1,0,1⟩,⟨8592031752,0xfc0,0xa28a28a28,0x5c0,0xa28a285e8,0,0,0⟩]
abbrev fn_47 (k : ℕ) (s : St) : Bool := !noptF 16110059535 6443761676 9666297859 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_47 : List St := (inpw_47.sublists.filter (okRoot 0xfffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_47 : checkNode 16110059535 6443761676 9666297859 0xfffffffff 32 32 5 [(11814043659,5)] inpw_47 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_47 : (rs_47).all (fn_47 5) = true := by decide +kernel
lemma sub_47 : SubRefute 16110059535 5 :=
  prove_submat chk_47 (ball_cons sub_39 (ball_nil)) ok_47
def inpw_48 : List W := [⟨15,0xffff,0x303030303030303,0xfcfc,0x30303030303fcfc,0,0,0⟩,⟨3932160,0xffff0000,0xc0c0c0c0c0c0c0c,0xf3f30000,0xc0c0c0cf3f30c0c,0,0,0⟩,⟨251658240,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,1,0,1⟩,⟨16106127360,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,0,0,0⟩,⟨1090781185,0xff0000,0x5151515151515151,0xae0000,0x5151515151ae5151,0,0,0⟩,⟨2181562370,0xff000000000000,0x2626262626262626,0xd9000000000000,0x26d9262626262626,0,0,0⟩,⟨4363124740,0xff0000ffff0000ff,0x0,0xff0000ffff0000ff,0xff0000ffff0000ff,0,0,0⟩,⟨8726249480,0xff000000ff00,0x8888888888888888,0x770000007700,0x8888778888887788,0,0,0⟩]
abbrev fn_48 (k : ℕ) (s : St) : Bool := !noptF 16361717775 6645088268 9716629507 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_48 : List St := (inpw_48.sublists.filter (okRoot 0xffffffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_48 : checkNode 16361717775 6645088268 9716629507 0xffffffffffffffff 32 32 6 [(16110059535,6)] inpw_48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_48 : (rs_48).all (fn_48 6) = true := by decide +kernel
lemma sub_48 : SubRefute 16361717775 6 :=
  prove_submat chk_48 (ball_cons sub_47 (ball_nil)) ok_48
def inpw_49 : List W := [⟨832,0xf,0x33333,0xc,0x3333c,0,0,0⟩,⟨3407872,0xff0,0x44444,0xbb0,0x44bb4,0,0,0⟩,⟨218103808,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨17039424,0xf0,0x99999,0x60,0x99969,0,0,0⟩,⟨68157696,0xff00,0x22222,0xdd00,0x2dd22,0,0,0⟩,⟨136315392,0xf000f,0x44444,0xb000b,0xb444b,0,0,0⟩]
abbrev fn_49 (k : ℕ) (s : St) : Bool := !noptF 221512512 202637824 18874688 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_49 : List St := (inpw_49.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_49 : checkNode 221512512 202637824 18874688 0xfffff 0 0 5 [] inpw_49 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_49 : (rs_49).all (fn_49 5) = true := by decide +kernel
lemma sub_49 : SubRefute 221512512 5 :=
  prove_submat chk_49 (ball_nil) ok_49
def inpw_50 : List W := [⟨832,0x3f,0xc30c30c3,0x3c,0xc30c30fc,0,0,0⟩,⟨3407872,0x3ffc0,0x104104104,0x3bec0,0x10413bec4,0,0,0⟩,⟨218103808,0x3ffc0000,0x208208208,0x37dc0000,0x237dc8208,0,0,0⟩,⟨13958643712,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,1,0,1⟩,⟨1090781248,0xfc0,0x659659659,0x980,0x659659999,0,0,0⟩,⟨4363124992,0xfc0fff000,0x82082082,0xf40f7d000,0xf42f7d082,0,0,0⟩,⟨8726249984,0x3f00003f,0x924924924,0x1b00001b,0x91b92491b,0,0,0⟩]
abbrev fn_50 (k : ℕ) (s : St) : Bool := !noptF 14180156224 4497605120 9682551104 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_50 : List St := (inpw_50.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_50 : checkNode 14180156224 4497605120 9682551104 0xfffffffff 32 32 6 [(221512512,6)] inpw_50 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_50 : (rs_50).all (fn_50 6) = true := by decide +kernel
lemma sub_50 : SubRefute 14180156224 6 :=
  prove_submat chk_50 (ball_cons sub_49 (ball_nil)) ok_50
def inpw_51 : List W := [⟨13,0xff,0x11111,0xee,0x111ee,0,0,0⟩,⟨832,0xf00,0x66666,0x900,0x66966,0,0,0⟩,⟨3407872,0xff000,0x88888,0x77000,0x77888,0,0,0⟩,⟨262209,0xf000,0x33333,0xc000,0x3c333,0,0,0⟩,⟨1048836,0xf000f,0x44444,0xb000b,0xb444b,0,0,0⟩,⟨2097672,0xff0,0x88888,0x770,0x88778,0,0,0⟩]
abbrev fn_51 (k : ℕ) (s : St) : Bool := !noptF 3408717 1311244 2097473 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_51 : List St := (inpw_51.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_51 : checkNode 3408717 1311244 2097473 0xfffff 0 0 5 [] inpw_51 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_51 : (rs_51).all (fn_51 5) = true := by decide +kernel
lemma sub_51 : SubRefute 3408717 5 :=
  prove_submat chk_51 (ball_nil) ok_51
def inpw_52 : List W := [⟨13,0xfff,0x41041041,0xfbe,0x41041fbe,0,0,0⟩,⟨832,0x3f000,0x186186186,0x39000,0x1861b9186,0,0,0⟩,⟨3407872,0x3ffc0000,0x208208208,0x37dc0000,0x237dc8208,0,0,0⟩,⟨13958643712,0xfc0000000,0xc30c30c30,0x3c0000000,0x3f0c30c30,1,0,1⟩,⟨1074004033,0xfc0000,0x4d34d34d3,0xb00000,0x4d3b134d3,0,0,0⟩,⟨4296016132,0xfff00003f,0x104104104,0xefb00003b,0xefb10413b,0,0,0⟩,⟨8592032264,0x3ffc0,0xa28a28a28,0x175c0,0xa28a175e8,0,0,0⟩]
abbrev fn_52 (k : ℕ) (s : St) : Bool := !noptF 13962052429 4296278540 9665773889 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_52 : List St := (inpw_52.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_52 : checkNode 13962052429 4296278540 9665773889 0xfffffffff 32 32 6 [(3408717,6)] inpw_52 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_52 : (rs_52).all (fn_52 6) = true := by decide +kernel
lemma sub_52 : SubRefute 13962052429 6 :=
  prove_submat chk_52 (ball_cons sub_51 (ball_nil)) ok_52
def inpw_53 : List W := [⟨960,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨3932160,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨251658240,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨17039424,0x3f80,0x2142850a1,0x2f00,0x214286f21,0,0,0⟩,⟨34078848,0x0,0x4a952a54a,0x0,0x4a952a54a,1,0,1⟩,⟨68157696,0xfffc000,0x40810204,0xf7ec000,0x4f7ec204,0,0,0⟩,⟨136315392,0x7f000007f,0x102040810,0x6f000006f,0x6f204086f,0,0,0⟩]
abbrev fn_53 (k : ℕ) (s : St) : Bool := !noptF 255591360 202637824 52953536 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_53 : List St := (inpw_53.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_53 : checkNode 255591360 202637824 52953536 0x7ffffffff 32 32 6 [(221512512,6)] inpw_53 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_53 : (rs_53).all (fn_53 6) = true := by decide +kernel
lemma sub_53 : SubRefute 255591360 6 :=
  prove_submat chk_53 (ball_cons sub_49 (ball_nil)) ok_53
def inpw_54 : List W := [⟨15,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0,0,0⟩,⟨960,0x1fc000,0x1c3870e1c,0x18c000,0x1c398ce1c,0,0,0⟩,⟨3932160,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨262209,0xfe00000,0x50a14285,0xf400000,0x5f414285,0,0,0⟩,⟨524418,0x0,0x2a54a952a,0x0,0x2a54a952a,1,0,1⟩,⟨1048836,0x7f000007f,0x102040810,0x6f000006f,0x6f204086f,0,0,0⟩,⟨2097672,0x1fff80,0x408102040,0xfdf80,0x4080fdfc0,0,0,0⟩]
abbrev fn_54 (k : ℕ) (s : St) : Bool := !noptF 3933135 1311244 2621891 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_54 : List St := (inpw_54.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_54 : checkNode 3933135 1311244 2621891 0x7ffffffff 32 32 6 [(3408717,6)] inpw_54 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_54 : (rs_54).all (fn_54 6) = true := by decide +kernel
lemma sub_54 : SubRefute 3933135 6 :=
  prove_submat chk_54 (ball_cons sub_51 (ball_nil)) ok_54
def inpw_55 : List W := [⟨15,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0,0,0⟩,⟨960,0x1fc000,0x1c3870e1c,0x18c000,0x1c398ce1c,0,0,0⟩,⟨16106127360,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨1073741889,0x0,0x254a952a5,0x0,0x254a952a5,1,0,1⟩,⟨2147483778,0xfe00000,0xa142850a,0xea00000,0xaea2850a,0,0,0⟩,⟨4294967556,0x7f000007f,0x102040810,0x6f000006f,0x6f204086f,0,0,0⟩,⟨8589935112,0x1fff80,0x408102040,0xfdf80,0x4080fdfc0,0,0,0⟩]
abbrev fn_55 (k : ℕ) (s : St) : Bool := !noptF 16106128335 6442451468 9663676867 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_55 : List St := (inpw_55.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_55 : checkNode 16106128335 6442451468 9663676867 0x7ffffffff 32 32 6 [(15032386446,6)] inpw_55 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_55 : (rs_55).all (fn_55 6) = true := by decide +kernel
lemma sub_55 : SubRefute 16106128335 6 :=
  prove_submat chk_55 (ball_cons sub_35 (ball_nil)) ok_55
def inpw_56 : List W := [⟨960,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨251658240,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨16106127360,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨1090519104,0x0,0x2952a54a9,0x0,0x2952a54a9,1,0,1⟩,⟨2181038208,0xfe00000,0x122448912,0xda00000,0x12da48912,0,0,0⟩,⟨4362076416,0x7f0003f80,0x40810204,0x7b0003d80,0x7b0813d84,0,0,0⟩,⟨8724152832,0x1fc07f,0x408102040,0xfc03f,0x4080fe03f,0,0,0⟩]
abbrev fn_56 (k : ℕ) (s : St) : Bool := !noptF 16357786560 6643778048 9714008512 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_56 : List St := (inpw_56.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_56 : checkNode 16357786560 6643778048 9714008512 0x7ffffffff 32 32 6 [(15267267456,6)] inpw_56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_56 : (rs_56).all (fn_56 6) = true := by decide +kernel
lemma sub_56 : SubRefute 16357786560 6 :=
  prove_submat chk_56 (ball_cons sub_31 (ball_nil)) ok_56
def inpw_57 : List W := [⟨2883584,0x3f,0x30c3,0x3c,0x30fc,0,0,0⟩,⟨184549376,0xfc0,0xc30c,0xcc0,0xcccc,0,0,0⟩,⟨11811160064,0x3f000,0x30c30,0xf000,0xfc30,0,0,0⟩,⟨1090781184,0x3f,0x14514,0x2b,0x1452b,0,0,0⟩,⟨2181562368,0x3f000,0x9249,0x36000,0x36249,0,0,0⟩,⟨8726249472,0xfc0,0x228a2,0x740,0x22762,0,0,0⟩]
abbrev fn_57 (k : ℕ) (s : St) : Bool := !noptF 11998593024 2281963520 9716629504 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_57 : List St := (inpw_57.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_57 : checkNode 11998593024 2281963520 9716629504 0x3ffff 0 0 4 [] inpw_57 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_57 : (rs_57).all (fn_57 4) = true := by decide +kernel
lemma sub_57 : SubRefute 11998593024 4 :=
  prove_submat chk_57 (ball_nil) ok_57
def inpw_58 : List W := [⟨3932160,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,⟨251658240,0xfff000,0x30c30c30c,0xcf3000,0x30ccf330c,0,0,0⟩,⟨16106127360,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨1090781184,0x3f,0x514514514,0x2b,0x51451452b,0,0,0⟩,⟨2181562368,0x3f000000,0x249249249,0x36000000,0x276249249,0,0,0⟩,⟨4363124736,0xfc003ffc0,0x0,0xfc003ffc0,0xfc003ffc0,1,0,1⟩,⟨8726249472,0xfc0000,0x8a28a28a2,0x740000,0x8a27628a2,0,0,0⟩]
abbrev fn_58 (k : ℕ) (s : St) : Bool := !noptF 16361717760 6645088256 9716629504 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_58 : List St := (inpw_58.sublists.filter (okRoot 0xfffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_58 : checkNode 16361717760 6645088256 9716629504 0xfffffffff 32 32 5 [(11998593024,5)] inpw_58 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_58 : (rs_58).all (fn_58 5) = true := by decide +kernel
lemma sub_58 : SubRefute 16361717760 5 :=
  prove_submat chk_58 (ball_cons sub_57 (ball_nil)) ok_58
def inpw_59 : List W := [⟨448,0x0,0x70e1c387,0x0,0x70e1c387,0,0,0⟩,⟨1835008,0x3fff,0x81020408,0x3bf7,0x81023bf7,0,0,0⟩,⟨117440512,0x1fc000,0x3060c1830,0x13c000,0x30613d830,1,0,1⟩,⟨7516192768,0x7ffe00000,0x408102040,0x3f7e00000,0x3f7f02040,0,0,0⟩,⟨1090781248,0x7f,0x51a3468d1,0x2e,0x51a3468ae,0,0,0⟩,⟨2181562496,0xfe00000,0x2a54a952a,0xaa00000,0x2aaaa952a,0,0,0⟩,⟨4363124992,0x7f01fff80,0x40810204,0x7b01efd80,0x7b09efd84,0,0,0⟩]
abbrev fn_59 (k : ℕ) (s : St) : Bool := !noptF 7635468736 6510870528 1124598208 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_59 : List St := (inpw_59.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_59 : checkNode 7635468736 6510870528 1124598208 0x7ffffffff 32 32 5 [(7518028224,5)] inpw_59 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_59 : (rs_59).all (fn_59 5) = true := by decide +kernel
lemma sub_59 : SubRefute 7635468736 5 :=
  prove_submat chk_59 (ball_cons sub_16 (ball_nil)) ok_59
def inpw_60 : List W := [⟨7,0x7f,0x3060c183,0x7c,0x3060c1fc,1,0,1⟩,⟨448,0x0,0x1c3870e1c,0x0,0x1c3870e1c,0,0,0⟩,⟨1835008,0x1fff80,0x204081020,0x17ef80,0x20417efa0,0,0,0⟩,⟨7516192768,0x7ffe00000,0x408102040,0x3f7e00000,0x3f7f02040,0,0,0⟩,⟨1074004033,0x3f80,0x458b162c5,0x1d00,0x458b15d45,0,0,0⟩,⟨2148008066,0xfe00000,0x2a54a952a,0xaa00000,0x2aaaa952a,0,0,0⟩,⟨4296016132,0x7f01fc07f,0x102040810,0x6f01bc06f,0x6f21bc86f,0,0,0⟩]
abbrev fn_60 (k : ℕ) (s : St) : Bool := !noptF 7518028231 6443761668 1074266563 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_60 : List St := (inpw_60.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_60 : checkNode 7518028231 6443761668 1074266563 0x7ffffffff 32 32 5 [(7518028224,5)] inpw_60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_60 : (rs_60).all (fn_60 5) = true := by decide +kernel
lemma sub_60 : SubRefute 7518028231 5 :=
  prove_submat chk_60 (ball_cons sub_16 (ball_nil)) ok_60
def inpw_61 : List W := [⟨704,0xff,0x3030303,0xfc,0x30303fc,0,0,0⟩,⟨2883584,0xff00,0xc0c0c0c,0xf300,0xc0cf30c,0,0,0⟩,⟨184549376,0xff0000,0x30303030,0xcf0000,0x30cf3030,1,0,1⟩,⟨11811160064,0xff000000,0xc0c0c0c0,0x3f000000,0x3fc0c0c0,0,0,0⟩,⟨1090781248,0xff00,0x51515151,0xae00,0x5151ae51,0,0,0⟩,⟨2181562496,0xff000000,0x26262626,0xd9000000,0xd9262626,0,0,0⟩,⟨8726249984,0xff00ff,0x88888888,0x770077,0x88778877,0,0,0⟩]
abbrev fn_61 (k : ℕ) (s : St) : Bool := !noptF 11998593728 2281964032 9716629696 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_61 : List St := (inpw_61.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_61 : checkNode 11998593728 2281964032 9716629696 0xffffffff 32 32 5 [(11814044352,5)] inpw_61 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_61 : (rs_61).all (fn_61 5) = true := by decide +kernel
lemma sub_61 : SubRefute 11998593728 5 :=
  prove_submat chk_61 (ball_cons sub_23 (ball_nil)) ok_61
def inpw_62 : List W := [⟨11,0xff,0x3030303,0xfc,0x30303fc,0,0,0⟩,⟨2883584,0xff00,0xc0c0c0c,0xf300,0xc0cf30c,0,0,0⟩,⟨184549376,0xff0000,0x30303030,0xcf0000,0x30cf3030,1,0,1⟩,⟨11811160064,0xff000000,0xc0c0c0c0,0x3f000000,0x3fc0c0c0,0,0,0⟩,⟨1090781185,0xff00,0x51515151,0xae00,0x5151ae51,0,0,0⟩,⟨2181562370,0xff000000,0x26262626,0xd9000000,0xd9262626,0,0,0⟩,⟨8726249480,0xff00ff,0x88888888,0x770077,0x88778877,0,0,0⟩]
abbrev fn_62 (k : ℕ) (s : St) : Bool := !noptF 11998593035 2281963528 9716629507 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_62 : List St := (inpw_62.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_62 : checkNode 11998593035 2281963528 9716629507 0xffffffff 32 32 5 [(11814043659,5)] inpw_62 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_62 : (rs_62).all (fn_62 5) = true := by decide +kernel
lemma sub_62 : SubRefute 11998593035 5 :=
  prove_submat chk_62 (ball_cons sub_39 (ball_nil)) ok_62
def inpw_63 : List W := [⟨11,0xff,0x3030303,0xfc,0x30303fc,0,0,0⟩,⟨704,0xff00,0xc0c0c0c,0xf300,0xc0cf30c,1,0,1⟩,⟨2883584,0xff0000,0x30303030,0xcf0000,0x30cf3030,0,0,0⟩,⟨11811160064,0xff000000,0xc0c0c0c0,0x3f000000,0x3fc0c0c0,0,0,0⟩,⟨1074004033,0xff0000,0x45454545,0xba0000,0x45ba4545,0,0,0⟩,⟨2148008066,0xff000000,0x1a1a1a1a,0xe5000000,0xe51a1a1a,0,0,0⟩,⟨8592032264,0xffff,0xa0a0a0a0,0x5f5f,0xa0a05f5f,0,0,0⟩]
abbrev fn_63 (k : ℕ) (s : St) : Bool := !noptF 11814044363 2147746312 9666298051 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_63 : List St := (inpw_63.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_63 : checkNode 11814044363 2147746312 9666298051 0xffffffff 32 32 5 [(11814043659,5)] inpw_63 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_63 : (rs_63).all (fn_63 5) = true := by decide +kernel
lemma sub_63 : SubRefute 11814044363 5 :=
  prove_submat chk_63 (ball_cons sub_39 (ball_nil)) ok_63
def inpw_64 : List W := [⟨832,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨218103808,0x7fe0,0x21084,0x6f60,0x26f64,0,0,0⟩,⟨13958643712,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨1090519104,0x0,0x6b5ad,0x0,0x6b5ad,0,0,0⟩,⟨4362076416,0xf83e0,0x10842,0xe83a0,0xe8ba2,0,0,0⟩,⟨8724152832,0x7c1f,0x84210,0x3c0f,0x83e0f,0,0,0⟩]
abbrev fn_64 (k : ℕ) (s : St) : Bool := !noptF 14176748352 4496294400 9680453952 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_64 : List St := (inpw_64.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_64 : checkNode 14176748352 4496294400 9680453952 0xfffff 0 0 4 [] inpw_64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_64 : (rs_64).all (fn_64 4) = true := by decide +kernel
lemma sub_64 : SubRefute 14176748352 4 :=
  prove_submat chk_64 (ball_nil) ok_64
def inpw_65 : List W := [⟨13,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨832,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨13958643712,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨1073741889,0x0,0x5ad6b,0x0,0x5ad6b,0,0,0⟩,⟨4294967556,0xf801f,0x21084,0xd801b,0xd909b,0,0,0⟩,⟨8589935112,0x7fe0,0x84210,0x3de0,0x83df0,0,0,0⟩]
abbrev fn_65 (k : ℕ) (s : St) : Bool := !noptF 13958644557 4294967820 9663676737 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_65 : List St := (inpw_65.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_65 : checkNode 13958644557 4294967820 9663676737 0xfffff 0 0 4 [] inpw_65 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_65 : (rs_65).all (fn_65 4) = true := by decide +kernel
lemma sub_65 : SubRefute 13958644557 4 :=
  prove_submat chk_65 (ball_nil) ok_65
def inpw_66 : List W := [⟨896,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨3670016,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨234881024,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨34078848,0x0,0xad6b5,0x0,0xad6b5,0,0,0⟩,⟨68157696,0x7fe0,0x10842,0x77a0,0x177a2,0,0,0⟩,⟨136315392,0xf801f,0x42108,0xb8017,0xba117,0,0,0⟩]
abbrev fn_66 (k : ℕ) (s : St) : Bool := !noptF 238551936 202375680 36176256 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_66 : List St := (inpw_66.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_66 : checkNode 238551936 202375680 36176256 0xfffff 0 0 4 [] inpw_66 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_66 : (rs_66).all (fn_66 4) = true := by decide +kernel
lemma sub_66 : SubRefute 238551936 4 :=
  prove_submat chk_66 (ball_nil) ok_66
def inpw_67 : List W := [⟨15,0x3fffff,0x300600c0180300600c01803,0x3fe7fc,0x300600c0180300600ffe7fc,98104039940035124011978479182300507131766650125106282497,0,98104039940035124011978479182300507131766650125106282497⟩,⟨960,0x1ffc00000,0x1c0380700e01c0380700e01c,0x1f8c00000,0x1c0380700e01c039f8c0e01c,92771100025887397339391295880956176378630246400,0,92771100025887397339391295880956176378630246400⟩,⟨3932160,0x7ffffe00000000,0x600c0180300600c018030060,0x79ff3e00000000,0x600c01803079ff3e18030060,1556440783691923817617294930249864126450205688984502272,0,1556440783691923817617294930249864126450205688984502272⟩,⟨251658240,0x1fffff80000000000000,0x180300600c0180300600c0180,0x19ff3f80000000000000,0x1803019ff3f980300600c0180,1532875532741497309754084515435155578999381518584905792,0,1532875532741497309754084515435155578999381518584905792⟩,⟨16106127360,0x7ffffe0000000000000000000,0x600c0180300600c0180300600,0x1ff3fe0000000000000000000,0x1ff3ff80300600c0180300600,98079714615416887020025570655288542927975373536495665152,0,98079714615416887020025570655288542927975373536495665152⟩,⟨1090781249,0xffe00000000,0x28550aa1542a8550aa1542a85,0xaf400000000,0x28550aa1542a85af4a1542a85,98079714615439193125979839091561654756769478150902251520,0,98079714615439193125979839091561654756769478150902251520⟩,⟨2181562498,0xffe0000000000000000000,0x12a2544a89512a2544a89512a,0xdaa0000000000000000000,0x12adaa4a89512a2544a89512a,1556440783692266906005284158104874436568565963611439104,0,1556440783692266906005284158104874436568565963611439104⟩,⟨4363124996,0x7ff000003fffff000000007ff,0x100200400801002004008010,0x7ef000003f7fef000000007ef,0x7ef020043f7fef020040087ef,5938777649349499394751912140733257989224986050560,0,5938777649349499394751912140733257989224986050560⟩,⟨8726249992,0x1ffc00000001fffff800,0x4408811022044088110220440,0xefc00000000efddf800,0x440880efe20440880efddfc40,374144419156711147060144574458220852246260425424896,0,374144419156711147060144574458220852246260425424896⟩]
abbrev fn_67 (k : ℕ) (s : St) : Bool := !noptF 16361718735 6645088780 9716629955 0x7ffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 k s.ls s.pz s.ws
abbrev rs_67 : List St := (inpw_67.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3586915277363794924609455766279284645857031428931733563424 9)).map (fun l => ⟨0, Nat.sub 3586915277363794924609455766279284645857031428931733563424 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_67 : checkNode 16361718735 6645088780 9716629955 0x7ffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3586915277363794924609455766279284645857031428931733563424 9 [(16361718720,9),(16110060495,9),(16361717775,7),(15270937472,7),(14180156224,7),(15036056462,7),(13962052429,7),(16110060480,7),(255591360,7),(3933135,7),(16106128335,7),(16357786560,7),(16361717760,6),(16110059535,6),(7635468736,6),(7518028231,6),(11998593728,6),(11998593035,6),(11814044363,6),(221512512,6),(15267267456,6),(3408717,6),(15032386446,6),(13962052416,6),(15036056448,6),(11814043659,5),(11998593024,5),(11814044352,5),(7518028224,5),(14176748352,5),(13958644557,5),(238551936,5)] inpw_67 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_67 : (rs_67).all (fn_67 9) = true := by decide +kernel
lemma sub_67 : SubRefute 16361718735 9 :=
  prove_submat chk_67 (ball_cons sub_33 (ball_cons sub_37 (ball_cons sub_48 (ball_cons sub_32 (ball_cons sub_50 (ball_cons sub_36 (ball_cons sub_52 (ball_cons sub_7 (ball_cons sub_53 (ball_cons sub_54 (ball_cons sub_55 (ball_cons sub_56 (ball_cons sub_58 (ball_cons sub_47 (ball_cons sub_59 (ball_cons sub_60 (ball_cons sub_61 (ball_cons sub_62 (ball_cons sub_63 (ball_cons sub_49 (ball_cons sub_31 (ball_cons sub_51 (ball_cons sub_35 (ball_cons sub_6 (ball_cons sub_20 (ball_cons sub_39 (ball_cons sub_57 (ball_cons sub_23 (ball_cons sub_16 (ball_cons sub_64 (ball_cons sub_65 (ball_cons sub_66 (ball_nil))))))))))))))))))))))))))))))))) ok_67
def inpw_68 : List W := [⟨27,0x3fffff,0x300600c01803,0x3fe7fc,0x300600ffe7fc,0,0,0⟩,⟨7077888,0x1ffc00000,0x1c0380700e01c,0x1f8c00000,0x1c039f8c0e01c,0,0,0⟩,⟨452984832,0xffe00000000,0xe01c0380700e0,0xe3e00000000,0xe0e3e380700e0,1,0,1⟩,⟨28991029248,0x7ff00000000000,0x700e01c0380700,0xff00000000000,0xffe01c0380700,0,0,0⟩,⟨1090781185,0x1ffc00000,0x12124248490921,0x1b7800000,0x121243b7890921,0,0,0⟩,⟨2181562370,0x7ff00000000000,0x4608c11823046,0x7b900000000000,0x7b908c11823046,0,0,0⟩,⟨8726249480,0xffe000007ff,0x20841082104208,0xbee000005f7,0x208bee821045f7,0,0,0⟩,⟨17452498960,0x3ff800,0x49092124248490,0x1b7800,0x490921241b7c90,0,0,0⟩]
abbrev fn_68 (k : ℕ) (s : St) : Bool := !noptF 29451091995 2281963544 27169128451 0x7fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_68 : List St := (inpw_68.sublists.filter (okRoot 0x7fffffffffffff 32 33 7)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_68 : checkNode 29451091995 2281963544 27169128451 0x7fffffffffffff 32 33 7 [(28998107163,6)] inpw_68 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_68 : (rs_68).all (fn_68 7) = true := by decide +kernel
lemma sub_68 : SubRefute 29451091995 7 :=
  prove_submat chk_68 (ball_cons sub_40 (ball_nil)) ok_68
def inpw_69 : List W := [⟨31,0x1ffffffff,0x300600c0180300600c01803,0x1ff3fe7fc,0x300600c01803007ff3fe7fc,0,0,0⟩,⟨8126464,0x7ffffe00000000,0x1c0380700e01c0380700e01c,0x7e3fc600000000,0x1c0380700e7e3fc60700e01c,0,0,0⟩,⟨520093696,0x1fffff80000000000000,0xe01c0380700e01c0380700e0,0x1c7f8f80000000000000,0xe01c1c7f8f8e01c0380700e0,0,0,0⟩,⟨33285996544,0x7ffffe0000000000000000000,0x700e01c0380700e01c0380700,0xff1fe0000000000000000000,0xff1ffc0380700e01c0380700,0,0,0⟩,⟨1090781185,0xffe00000000,0x1212424849092124248490921,0xdbc00000000,0x12124248490921dbc48490921,0,0,0⟩,⟨2181562370,0xffe0000000000000000000,0x4608c1182304608c11823046,0xf720000000000000000000,0x46f721182304608c11823046,0,0,0⟩,⟨4363124740,0x7ff000003fffff000000007ff,0x0,0x7ff000003fffff000000007ff,0x7ff000003fffff000000007ff,1,0,1⟩,⟨8726249480,0x1ffc00000000003ff800,0x2084108210420841082104208,0x17dc00000000002fb800,0x2084117dd04208410822fba08,0,0,0⟩,⟨17452498960,0x1ffc00000,0x4909212424849092124248490,0xdbc00000,0x49092124248490920dbe48490,0,0,0⟩]
abbrev fn_69 (k : ℕ) (s : St) : Bool := !noptF 33814216735 6645088284 27169128451 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_69 : List St := (inpw_69.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_69 : checkNode 33814216735 6645088284 27169128451 0x7ffffffffffffffffffffffff 32 32 8 [(29451091995,8)] inpw_69 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_69 : (rs_69).all (fn_69 8) = true := by decide +kernel
lemma sub_69 : SubRefute 33814216735 8 :=
  prove_submat chk_69 (ball_cons sub_68 (ball_nil)) ok_69
def inpw_70 : List W := [⟨29,0x3ffff,0x41041041,0x3efbe,0x4107efbe,0,0,0⟩,⟨1856,0xfc0000,0x38e38e38e,0xc40000,0x38ec4e38e,0,0,0⟩,⟨7602176,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨262209,0x3f000000,0xc30c30c3,0x3c000000,0xfc0c30c3,0,0,0⟩,⟨1048836,0xfc000003f,0x104104104,0xec000003b,0xec410413b,0,0,0⟩,⟨2097672,0xfc0fc0,0x410410410,0xbc0bc0,0x410bd0bd0,0,0,0⟩,⟨4195344,0x3f000,0xa28a28a28,0x17000,0xa28a17a28,1,0,1⟩]
abbrev fn_70 (k : ℕ) (s : St) : Bool := !noptF 7604061 1311260 6292801 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_70 : List St := (inpw_70.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_70 : checkNode 7604061 1311260 6292801 0xfffffffff 32 32 6 [(3408717,6)] inpw_70 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_70 : (rs_70).all (fn_70 6) = true := by decide +kernel
lemma sub_70 : SubRefute 7604061 6 :=
  prove_submat chk_70 (ball_cons sub_51 (ball_nil)) ok_70
def inpw_71 : List W := [⟨29,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,0,0,0⟩,⟨1856,0xff000000,0xe0e0e0e0e0e0e0e,0xf1000000,0xe0e0e0ef10e0e0e,0,0,0⟩,⟨7602176,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,0,0,0⟩,⟨486539264,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,1,0,1⟩,⟨17039425,0xff00000000,0x4343434343434343,0xbc00000000,0x434343bc43434343,0,0,0⟩,⟨68157700,0xffff00000000ff,0x404040404040404,0xfbfb00000000fb,0x4fbfb04040404fb,0,0,0⟩,⟨136315400,0xff000000ff00ff00,0x1010101010101010,0xef000000ef00ef00,0xef101010ef10ef10,0,0,0⟩,⟨272630800,0xff0000,0xa8a8a8a8a8a8a8a8,0x570000,0xa8a8a8a8a857a8a8,0,0,0⟩]
abbrev fn_71 (k : ℕ) (s : St) : Bool := !noptF 494143325 202637852 291505473 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_71 : List St := (inpw_71.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_71 : checkNode 494143325 202637852 291505473 0xffffffffffffffff 32 32 7 [(7604061,7)] inpw_71 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_71 : (rs_71).all (fn_71 7) = true := by decide +kernel
lemma sub_71 : SubRefute 494143325 7 :=
  prove_submat chk_71 (ball_cons sub_70 (ball_nil)) ok_71
def inpw_72 : List W := [⟨31,0xfffffffff,0x3003003003003003003003,0xffcffcffc,0x3003003003003ffcffcffc,0,0,0⟩,⟨1984,0xfff000000000,0x3c03c03c03c03c03c03c03c,0xfc3000000000,0x3c03c03c03cfc303c03c03c,0,0,0⟩,⟨8126464,0xffffff000000000000,0x1c01c01c01c01c01c01c01c0,0xe3fe3f000000000000,0x1c01c0e3fe3f1c01c01c01c0,0,0,0⟩,⟨520093696,0xffffff000000000000000000,0xe00e00e00e00e00e00e00e00,0x1ff1ff000000000000000000,0x1ff1ffe00e00e00e00e00e00,0,0,0⟩,⟨17039425,0xfff000000000000,0x205205205205205205205205,0xdfa000000000000,0x205205205dfa205205205205,0,0,0⟩,⟨34078850,0x0,0x44a44a44a44a44a44a44a44a,0x0,0x44a44a44a44a44a44a44a44a,1,0,1⟩,⟨68157700,0xffffff000000000000fff,0x10010010010010010010010,0xfeffef000000000000fef,0x10feffef010010010010fef,0,0,0⟩,⟨136315400,0xfff000000000fff000fff000,0x80080080080080080080080,0xf7f000000000f7f000f7f000,0xf7f080080080f7f080f7f080,0,0,0⟩,⟨272630800,0xfff000000,0x920920920920920920920920,0x6df000000,0x9209209209209206df920920,0,0,0⟩]
abbrev fn_72 (k : ℕ) (s : St) : Bool := !noptF 528222175 202637852 325584323 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_72 : List St := (inpw_72.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_72 : checkNode 528222175 202637852 325584323 0xffffffffffffffffffffffff 32 32 8 [(494143325,8)] inpw_72 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_72 : (rs_72).all (fn_72 8) = true := by decide +kernel
lemma sub_72 : SubRefute 528222175 8 :=
  prove_submat chk_72 (ball_cons sub_71 (ball_nil)) ok_72
def inpw_73 : List W := [⟨31,0x1fffffffffff,0x180030006000c00180030006000c0018003,0x1fff3ffe7ffc,0x180030006000c00180030007fff3ffe7ffc,0,0,0⟩,⟨1984,0xfffe00000000000,0x1e003c007800f001e003c007800f001e003c,0xff8600000000000,0x1e003c007800f001e003cff8600f001e003c,4096,0,4096⟩,⟨8126464,0x3fffffff000000000000000,0xe001c0038007000e001c0038007000e001c0,0x3f1ffe3f000000000000000,0xe001c003800703f1ffe3f038007000e001c0,0,0,0⟩,⟨520093696,0xfffffffc0000000000000000000000,0x7000e001c0038007000e001c0038007000e00,0xe3ffc7fc0000000000000000000000,0x7000e00e3ffc7fc7000e001c0038007000e00,1,0,1⟩,⟨33285996544,0x3fffffff000000000000000000000000000000,0x38007000e001c0038007000e001c0038007000,0x7ff8fff000000000000000000000000000000,0x7ff8fffe001c0038007000e001c0038007000,262144,0,262144⟩,⟨1090781249,0x7fff000000000000000,0x9029205240a48149029205240a48149029205,0x6dfa000000000000000,0x9029205240a4814902edfa240a48149029205,0,0,0⟩,⟨2181562498,0x7fff000000000000000000000000000000,0x225044a08941128225044a08941128225044a,0x7bb5000000000000000000000000000000,0x2257bb508941128225044a08941128225044a,0,0,0⟩,⟨4363124996,0x3fff80000001fffffff8000000000000007fff,0x80010002000400080010002000400080010,0x3ff780000001ffbfff78000000000000007fef,0x3ff780100021ffbfff78010002000400087fef,0,0,0⟩,⟨8726249992,0xfffe00000000000fffe0003fff8000,0x10402080410082010402080410082010402080,0xbefe00000000000befe0002fbf8000,0x10402080befe82010402080befe8202fbfa080,0,0,0⟩,⟨17452499984,0x1fffc0000000,0x24904920924124824904920924124824904920,0xdb7c0000000,0x249049209241248249049209240db7e4904920,64,0,64⟩]
abbrev fn_73 (k : ℕ) (s : St) : Bool := !noptF 33814218719 6645088796 27169129923 0x3fffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_73 : List St := (inpw_73.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 8521760 8788000 10)).map (fun l => ⟨0, Nat.sub 8788000 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_73 : checkNode 33814218719 6645088796 27169129923 0x3fffffffffffffffffffffffffffffffffffff 8521760 8788000 10 [(33294125023,10),(16361718735,10),(33814216735,9),(528222175,9)] inpw_73 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_73 : (rs_73).all (fn_73 10) = true := by decide +kernel
lemma sub_73 : SubRefute 33814218719 10 :=
  prove_submat chk_73 (ball_cons sub_38 (ball_cons sub_67 (ball_cons sub_69 (ball_cons sub_72 (ball_nil))))) ok_73
def inpw_74 : List W := [⟨29,0x3fffffff,0x40100401004010040100401,0x3feffbfe,0x4010040100401007feffbfe,1,0,1⟩,⟨1856,0xffc0000000,0x380e0380e0380e0380e0380e,0xfc40000000,0x380e0380e0380efc40e0380e,0,0,0⟩,⟨118784,0xfffff0000000000,0xc0300c0300c0300c0300c030,0xf3fcf0000000000,0xc0300c030f3fcf0c0300c030,0,0,0⟩,⟨7602176,0xfffff000000000000000,0x300c0300c0300c0300c0300c0,0xcff3f000000000000000,0x300c0cff3f300c0300c0300c0,0,0,0⟩,⟨486539264,0xfffff00000000000000000000,0xc0300c0300c0300c0300c0300,0x3fcff00000000000000000000,0x3fcffc0300c0300c0300c0300,0,0,0⟩,⟨17043521,0x3ff000000000000000,0x44d1344d1344d1344d1344d13,0x2ec000000000000000,0x44d1344eec44d1344d1344d13,0,0,0⟩,⟨68174084,0x3ffffc00003ff00000003ff,0x100401004010040100401004,0x3fbfec00003fb00000003fb,0x13fbfec04013fb01004013fb,0,0,0⟩,⟨136348168,0xffc000000000000ffc00ffc00,0x1806018060180601806018060,0xe7c000000000000e7c00e7c00,0xe7c601806018060e7c60e7c60,0,0,0⟩,⟨272696336,0xffc00003ff00000,0xa2288a2288a2288a2288a2288,0x5dc000017700000,0xa2288a22885de88a2177a2288,0,0,0⟩]
abbrev fn_74 (k : ℕ) (s : St) : Bool := !noptF 494262109 202719772 291542337 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_74 : List St := (inpw_74.sublists.filter (okRoot 0xfffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_74 : checkNode 494262109 202719772 291542337 0xfffffffffffffffffffffffff 32 32 9 [(494262080,9)] inpw_74 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_74 : (rs_74).all (fn_74 9) = true := by decide +kernel
lemma sub_74 : SubRefute 494262109 9 :=
  prove_submat chk_74 (ball_cons sub_30 (ball_nil)) ok_74
def inpw_75 : List W := [⟨28,0xfff,0x0,0xfff,0xfff,1,0,1⟩,⟨1792,0xf000,0x33333333,0xc000,0x3333c333,0,0,0⟩,⟨114688,0xff0000,0x44444444,0xbb0000,0x44bb4444,0,0,0⟩,⟨469762048,0xff000000,0x88888888,0x77000000,0x77888888,0,0,0⟩,⟨67125508,0xf0f000f,0x11111111,0xe0e000e,0x1e1e111e,0,0,0⟩,⟨134251016,0xf000f0f0,0x44444444,0xb000b0b0,0xb444b4b4,0,0,0⟩,⟨268502032,0xf00f00,0xaaaaaaaa,0x500500,0xaa5aa5aa,0,0,0⟩]
abbrev fn_75 (k : ℕ) (s : St) : Bool := !noptF 469878556 201409052 268469504 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_75 : List St := (inpw_75.sublists.filter (okRoot 0xffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_75 : checkNode 469878556 201409052 268469504 0xffffffff 32 32 6 [(469878528,6)] inpw_75 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_75 : (rs_75).all (fn_75 6) = true := by decide +kernel
lemma sub_75 : SubRefute 469878556 6 :=
  prove_submat chk_75 (ball_cons sub_26 (ball_nil)) ok_75
def inpw_76 : List W := [⟨30,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,0,0,0⟩,⟨1920,0xff000000,0xe0e0e0e0e0e0e0e,0xf1000000,0xe0e0e0ef10e0e0e,0,0,0⟩,⟨122880,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,0,0,0⟩,⟨503316480,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,0,0,0⟩,⟨33562754,0x0,0x5353535353535353,0x0,0x5353535353535353,1,0,1⟩,⟨67125508,0xff00ff000000ff,0x404040404040404,0xfb00fb000000fb,0x4fb04fb040404fb,0,0,0⟩,⟨134251016,0xff000000ff00ff00,0x2020202020202020,0xdf000000df00df00,0xdf202020df20df20,0,0,0⟩,⟨268502032,0xff0000ff0000,0x8888888888888888,0x770000770000,0x8888778888778888,0,0,0⟩]
abbrev fn_76 (k : ℕ) (s : St) : Bool := !noptF 503441310 201409052 302032258 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_76 : List St := (inpw_76.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_76 : checkNode 503441310 201409052 302032258 0xffffffffffffffff 32 32 7 [(469878556,7)] inpw_76 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_76 : (rs_76).all (fn_76 7) = true := by decide +kernel
lemma sub_76 : SubRefute 503441310 7 :=
  prove_submat chk_76 (ball_cons sub_75 (ball_nil)) ok_76
def inpw_77 : List W := [⟨30,0x1ffffffff,0x10020040080100200400801,0x1ffbff7fe,0x100200400801003ffbff7fe,0,0,0⟩,⟨1920,0xffe00000000,0xe01c0380700e01c0380700e,0xfe200000000,0xe01c0380700efe20380700e,0,0,0⟩,⟨122880,0x3fffff00000000000,0x300600c0180300600c018030,0x3e7fcf00000000000,0x300600c3e7fcf0600c018030,0,0,0⟩,⟨7864320,0x1ffc0000000000000000,0x1c0380700e01c0380700e01c0,0x18fc0000000000000000,0x1c03818fce01c0380700e01c0,1,0,1⟩,⟨503316480,0x7ffffe0000000000000000000,0x600c0180300600c0180300600,0x1ff3fe0000000000000000000,0x1ff3ff80300600c0180300600,0,0,0⟩,⟨34087042,0x0,0x2534a694d29a534a694d29a53,0x0,0x2534a694d29a534a694d29a53,0,0,0⟩,⟨68174084,0xfffffc007ff000000007ff,0x40080100200400801002004,0xff7fec007fb000000007fb,0x4ff7fec027fb008010027fb,0,0,0⟩,⟨136348168,0x7ff00000000000ffe003ff800,0xa0140280500a0140280500a0,0x75f00000000000ebe003af800,0x75f140280500a0ebe283af8a0,0,0,0⟩,⟨272696336,0x3ff800001ffc00000,0x508a1142284508a1142284508,0x17b800000bdc00000,0x508a114217bd08a10bde84508,0,0,0⟩]
abbrev fn_77 (k : ℕ) (s : St) : Bool := !noptF 511305630 202457628 308848002 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_77 : List St := (inpw_77.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_77 : checkNode 511305630 202457628 308848002 0x7ffffffffffffffffffffffff 32 32 8 [(503441310,8)] inpw_77 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_77 : (rs_77).all (fn_77 8) = true := by decide +kernel
lemma sub_77 : SubRefute 511305630 8 :=
  prove_submat chk_77 (ball_cons sub_76 (ball_nil)) ok_77
def inpw_78 : List W := [⟨13,0xfff,0x41041041,0xfbe,0x41041fbe,0,0,0⟩,⟨832,0x3f000,0x186186186,0x39000,0x1861b9186,0,0,0⟩,⟨53248,0xfc0000,0x618618618,0x9c0000,0x6189d8618,1,0,1⟩,⟨3407872,0xfff000000,0x820820820,0x7df000000,0x7df820820,0,0,0⟩,⟨266305,0x3f000000,0x2cb2cb2cb,0x34000000,0x2f42cb2cb,0,0,0⟩,⟨1065220,0xfc0fc003f,0x104104104,0xec0ec003b,0xec4ec413b,0,0,0⟩,⟨2130440,0x3ffc0,0xc30c30c30,0xf3c0,0xc30c0f3f0,0,0,0⟩]
abbrev fn_78 (k : ℕ) (s : St) : Bool := !noptF 3461965 1327628 2134337 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_78 : List St := (inpw_78.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_78 : checkNode 3461965 1327628 2134337 0xfffffffff 32 32 6 [(3408717,6)] inpw_78 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_78 : (rs_78).all (fn_78 6) = true := by decide +kernel
lemma sub_78 : SubRefute 3461965 6 :=
  prove_submat chk_78 (ball_cons sub_51 (ball_nil)) ok_78
def inpw_79 : List W := [⟨29,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,0,0,0⟩,⟨1856,0xff000000,0xe0e0e0e0e0e0e0e,0xf1000000,0xe0e0e0ef10e0e0e,0,0,0⟩,⟨118784,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,0,0,0⟩,⟨7602176,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,0,0,0⟩,⟨266305,0xff000000000000,0x1313131313131313,0xec000000000000,0x13ec131313131313,0,0,0⟩,⟨1065220,0xff0000ff000000ff,0x404040404040404,0xfb0000fb000000fb,0xfb0404fb040404fb,0,0,0⟩,⟨2130440,0xff00ff00,0x6060606060606060,0x9f009f00,0x606060609f609f60,0,0,0⟩,⟨4260880,0xff0000ff0000,0x8888888888888888,0x770000770000,0x8888778888778888,1,0,1⟩]
abbrev fn_79 (k : ℕ) (s : St) : Bool := !noptF 7722845 1393180 6329665 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_79 : List St := (inpw_79.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_79 : checkNode 7722845 1393180 6329665 0xffffffffffffffff 32 32 7 [(3461965,7)] inpw_79 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_79 : (rs_79).all (fn_79 7) = true := by decide +kernel
lemma sub_79 : SubRefute 7722845 7 :=
  prove_submat chk_79 (ball_cons sub_78 (ball_nil)) ok_79
def inpw_80 : List W := [⟨31,0xfffffffff,0x3003003003003003003003,0xffcffcffc,0x3003003003003ffcffcffc,0,0,0⟩,⟨1984,0xfff000000000,0x3c03c03c03c03c03c03c03c,0xfc3000000000,0x3c03c03c03cfc303c03c03c,0,0,0⟩,⟨126976,0xffffff000000000000,0x1c01c01c01c01c01c01c01c0,0xe3fe3f000000000000,0x1c01c0e3fe3f1c01c01c01c0,0,0,0⟩,⟨8126464,0xffffff000000000000000000,0xe00e00e00e00e00e00e00e00,0x1ff1ff000000000000000000,0x1ff1ffe00e00e00e00e00e00,0,0,0⟩,⟨266305,0xfff000000000000000000,0x45045045045045045045045,0xfba000000000000000000,0x45fba045045045045045045,0,0,0⟩,⟨532610,0x0,0x28a28a28a28a28a28a28a28a,0x0,0x28a28a28a28a28a28a28a28a,1,0,1⟩,⟨1065220,0xfff000000fff000000000fff,0x10010010010010010010010,0xfef000000fef000000000fef,0xfef010010fef010010010fef,0,0,0⟩,⟨2130440,0xfff000fff000,0x500500500500500500500500,0xaff000aff000,0x500500500500aff500aff500,0,0,0⟩,⟨4260880,0xfff000000fff000000,0x820820820820820820820820,0x7df0000007df000000,0x8208207df8208207df820820,0,0,0⟩]
abbrev fn_80 (k : ℕ) (s : St) : Bool := !noptF 8255455 1393180 6862275 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_80 : List St := (inpw_80.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_80 : checkNode 8255455 1393180 6862275 0xffffffffffffffffffffffff 32 32 8 [(7722845,8)] inpw_80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_80 : (rs_80).all (fn_80 8) = true := by decide +kernel
lemma sub_80 : SubRefute 8255455 8 :=
  prove_submat chk_80 (ball_cons sub_79 (ball_nil)) ok_80
def inpw_81 : List W := [⟨25,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨1600,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨6553600,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨262209,0xf8000,0x18c63,0xe0000,0xe0c63,0,0,0⟩,⟨2097672,0x7c1f,0x42108,0x5c17,0x45d17,0,0,0⟩,⟨4195344,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_81 (k : ℕ) (s : St) : Bool := !noptF 6555225 262680 6292545 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_81 : List St := (inpw_81.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_81 : checkNode 6555225 262680 6292545 0xfffff 0 0 5 [] inpw_81 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_81 : (rs_81).all (fn_81 5) = true := by decide +kernel
lemma sub_81 : SubRefute 6555225 5 :=
  prove_submat chk_81 (ball_nil) ok_81
def inpw_82 : List W := [⟨25,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,⟨1600,0x1fc000,0x60c18306,0x1e4000,0x60de4306,0,0,0⟩,⟨102400,0xfe00000,0x183060c18,0xce00000,0x18ce60c18,1,0,1⟩,⟨6553600,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0,0,0⟩,⟨266305,0x7f0000000,0xb162c58b,0x740000000,0x74162c58b,0,0,0⟩,⟨2130440,0x1fc07f,0x3060c1830,0x13c04f,0x30613d84f,0,0,0⟩,⟨4260880,0xfe03f80,0x448912244,0x7601d80,0x447711dc4,0,0,0⟩]
abbrev fn_82 (k : ℕ) (s : St) : Bool := !noptF 6657625 328216 6329409 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_82 : List St := (inpw_82.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_82 : checkNode 6657625 328216 6329409 0x7ffffffff 32 32 6 [(6555225,6)] inpw_82 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_82 : (rs_82).all (fn_82 6) = true := by decide +kernel
lemma sub_82 : SubRefute 6657625 6 :=
  prove_submat chk_82 (ball_cons sub_81 (ball_nil)) ok_82
def inpw_83 : List W := [⟨27,0xfffffff,0xc003000c003000c003,0xfff3ffc,0xc003000c003fff3ffc,0,0,0⟩,⟨1728,0x3fff0000000,0x7001c007001c007001c,0x3fe30000000,0x7001c0073fe3007001c,0,0,0⟩,⟨110592,0xfffc0000000000,0x3800e003800e003800e0,0xfc7c0000000000,0x3800e0fc7c0e003800e0,0,0,0⟩,⟨7077888,0x3fff00000000000000,0x1c007001c007001c00700,0x38ff00000000000000,0x1c038ff1c007001c00700,0,0,0⟩,⟨452984832,0xfffc00000000000000000,0xe003800e003800e003800,0x1ffc00000000000000000,0x1fff800e003800e003800,1,0,1⟩,⟨17043521,0x3fff00000000000000,0x209482520948252094825,0x37da00000000000000,0x20977da20948252094825,0,0,0⟩,⟨34087042,0x0,0x452914a452914a452914a,0x0,0x452914a452914a452914a,1,0,1⟩,⟨136348168,0xfffc0000003fff0003fff,0xa002800a002800a00280,0xf5fc0000003d7f0003d7f,0xf5fc2800a03d7f0a03d7f,0,0,0⟩,⟨272696336,0xfffc000fffc000,0x904241090424109042410,0x6fbc0006fbc000,0x90424106fbe4106fbe410,0,0,0⟩]
abbrev fn_83 (k : ℕ) (s : St) : Bool := !noptF 460175067 134545944 325629123 0xfffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_83 : List St := (inpw_83.sublists.filter (okRoot 0xfffffffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_83 : checkNode 460175067 134545944 325629123 0xfffffffffffffffffffff 32 32 7 [(6657625,7)] inpw_83 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_83 : (rs_83).all (fn_83 7) = true := by decide +kernel
lemma sub_83 : SubRefute 460175067 7 :=
  prove_submat chk_83 (ball_cons sub_82 (ball_nil)) ok_83
def inpw_84 : List W := [⟨15,0xffffff,0x3003003003003003003003,0xffcffc,0x3003003003003003ffcffc,0,0,0⟩,⟨960,0xfff000000,0x1c01c01c01c01c01c01c01c,0xfe3000000,0x1c01c01c01c01cfe301c01c,0,0,0⟩,⟨61440,0xfff000000000,0xe00e00e00e00e00e00e00e0,0xf1f000000000,0xe00e00e00e0f1f0e00e00e0,0,0,0⟩,⟨3932160,0xffffff000000000000,0x300300300300300300300300,0xcffcff000000000000,0x300300cffcff300300300300,0,0,0⟩,⟨251658240,0xffffff000000000000000000,0xc00c00c00c00c00c00c00c00,0x3ff3ff000000000000000000,0x3ff3ffc00c00c00c00c00c00,1,0,1⟩,⟨17043521,0xfff000000000000,0x425425425425425425425425,0xbda000000000000,0x425425425bda425425425425,0,0,0⟩,⟨34087042,0x0,0x94a94a94a94a94a94a94a94a,0x0,0x94a94a94a94a94a94a94a94a,1,0,1⟩,⟨68174084,0xffffff000fff000000fff,0x10010010010010010010010,0xfeffef000fef000000fef,0x10feffef010fef010010fef,0,0,0⟩,⟨136348168,0xfff000000000000ffffff000,0x280280280280280280280280,0xd7f000000000000d7fd7f000,0xd7f280280280280d7fd7f280,0,0,0⟩]
abbrev fn_84 (k : ℕ) (s : St) : Bool := !noptF 255652815 202654220 52998595 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_84 : List St := (inpw_84.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_84 : checkNode 255652815 202654220 52998595 0xffffffffffffffffffffffff 32 32 7 [(3461965,7)] inpw_84 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_84 : (rs_84).all (fn_84 7) = true := by decide +kernel
lemma sub_84 : SubRefute 255652815 7 :=
  prove_submat chk_84 (ball_cons sub_78 (ball_nil)) ok_84
def inpw_85 : List W := [⟨25,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨102400,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨6553600,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨266241,0xf8000,0x18c63,0xe0000,0xe0c63,0,0,0⟩,⟨2129928,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨4259856,0x7fe0,0x84210,0x3de0,0x83df0,0,0,0⟩]
abbrev fn_85 (k : ℕ) (s : St) : Bool := !noptF 6656025 327704 6328321 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_85 : List St := (inpw_85.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_85 : checkNode 6656025 327704 6328321 0xfffff 0 0 5 [] inpw_85 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_85 : (rs_85).all (fn_85 5) = true := by decide +kernel
lemma sub_85 : SubRefute 6656025 5 :=
  prove_submat chk_85 (ball_nil) ok_85
def inpw_86 : List W := [⟨25,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,⟨102400,0x1fc000,0x60c18306,0x1e4000,0x60de4306,0,0,0⟩,⟨6553600,0xfe00000,0x183060c18,0xce00000,0x18ce60c18,0,0,0⟩,⟨419430400,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,1,0,1⟩,⟨17043457,0xfe00000,0x23468d1a3,0xb800000,0x23b88d1a3,0,0,0⟩,⟨136347656,0x7f000007f,0xc183060c,0x730000073,0x731830673,0,0,0⟩,⟨272695312,0x1fff80,0x50a142850,0xbd780,0x50a0bd7d0,0,0,0⟩]
abbrev fn_86 (k : ℕ) (s : St) : Bool := !noptF 426086425 134545432 291540993 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_86 : List St := (inpw_86.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_86 : checkNode 426086425 134545432 291540993 0x7ffffffff 32 32 6 [(6656025,6)] inpw_86 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_86 : (rs_86).all (fn_86 6) = true := by decide +kernel
lemma sub_86 : SubRefute 426086425 6 :=
  prove_submat chk_86 (ball_cons sub_85 (ball_nil)) ok_86
def inpw_87 : List W := [⟨29,0x1fffff,0x102040810204081,0x1fbf7e,0x1020408103fbf7e,0,0,0⟩,⟨118784,0x7ffe00000,0x60c183060c18306,0x79f200000,0x60c18379f218306,0,0,0⟩,⟨7602176,0x1fff800000000,0x183060c183060c18,0x19f3800000000,0x18319f3983060c18,0,0,0⟩,⟨486539264,0x7ffe000000000000,0x60c183060c183060,0x1f3e000000000000,0x1f3f83060c183060,0,0,0⟩,⟨17043457,0x3f800000000,0x23468d1a3468d1a3,0x2e000000000,0x23468ee23468d1a3,0,0,0⟩,⟨68173828,0xfffc000fe0007f,0x0,0xfffc000fe0007f,0xfffc000fe0007f,1,0,1⟩,⟨136347656,0x7f00000000003f80,0xc183060c183060c,0x7300000000003980,0x73183060c183398c,0,0,0⟩,⟨272695312,0x7f01fc000,0x50a142850a142850,0x2f00bc000,0x50a14282fa0be850,0,0,0⟩]
abbrev fn_87 (k : ℕ) (s : St) : Bool := !noptF 494260253 202719260 291540993 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_87 : List St := (inpw_87.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_87 : checkNode 494260253 202719260 291540993 0x7fffffffffffffff 32 32 7 [(426086425,7)] inpw_87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_87 : (rs_87).all (fn_87 7) = true := by decide +kernel
lemma sub_87 : SubRefute 494260253 7 :=
  prove_submat chk_87 (ball_cons sub_86 (ball_nil)) ok_87
def inpw_88 : List W := [⟨29,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,0,0,0⟩,⟨1856,0xff000000,0xe0e0e0e0e0e0e0e,0xf1000000,0xe0e0e0ef10e0e0e,0,0,0⟩,⟨118784,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,0,0,0⟩,⟨486539264,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,0,0,0⟩,⟨16781377,0x0,0x5353535353535353,0x0,0x5353535353535353,1,0,1⟩,⟨67125508,0xff00ff000000ff,0x404040404040404,0xfb00fb000000fb,0x4fb04fb040404fb,0,0,0⟩,⟨134251016,0xff000000ff00ff00,0x2020202020202020,0xdf000000df00df00,0xdf202020df20df20,0,0,0⟩,⟨268502032,0xff0000ff0000,0x8888888888888888,0x770000770000,0x8888778888778888,0,0,0⟩]
abbrev fn_88 (k : ℕ) (s : St) : Bool := !noptF 486659933 201409052 285250881 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_88 : List St := (inpw_88.sublists.filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_88 : checkNode 486659933 201409052 285250881 0xffffffffffffffff 32 32 7 [(469878556,7)] inpw_88 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_88 : (rs_88).all (fn_88 7) = true := by decide +kernel
lemma sub_88 : SubRefute 486659933 7 :=
  prove_submat chk_88 (ball_cons sub_75 (ball_nil)) ok_88
def inpw_89 : List W := [⟨28,0x7fff,0x0,0x7fff,0x7fff,1,0,1⟩,⟨1792,0xf8000,0xc6318c63,0xe0000,0xc63e0c63,0,0,0⟩,⟨114688,0x3ff00000,0x108421084,0x37b00000,0x137b21084,0,0,0⟩,⟨7340032,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0,0,0⟩,⟨1065220,0x7c1f0001f,0x42108421,0x781e0001e,0x783e0843e,0,0,0⟩,⟨2130440,0xf83e0,0x318c6318c,0x98260,0x318c9b26c,0,0,0⟩,⟨4260880,0x3e007c00,0x4a5294a52,0x1a003400,0x49b293652,0,0,0⟩]
abbrev fn_89 (k : ℕ) (s : St) : Bool := !noptF 7456540 1131036 6325504 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_89 : List St := (inpw_89.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_89 : checkNode 7456540 1131036 6325504 0x7ffffffff 32 32 6 [(7456512,6)] inpw_89 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_89 : (rs_89).all (fn_89 6) = true := by decide +kernel
lemma sub_89 : SubRefute 7456540 6 :=
  prove_submat chk_89 (ball_cons sub_22 (ball_nil)) ok_89
def inpw_90 : List W := [⟨30,0x7ffffff,0x40201008040201,0x7fbfdfe,0x4020100ffbfdfe,0,0,0⟩,⟨1920,0xff8000000,0x381c0e070381c0e,0xf88000000,0x381c0ef88381c0e,0,0,0⟩,⟨122880,0x3ffff000000000,0xc06030180c06030,0x39fcf000000000,0xc39fcf180c06030,0,0,0⟩,⟨7864320,0x7fc0000000000000,0x70381c0e070381c0,0xfc0000000000000,0xff81c0e070381c0,0,0,0⟩,⟨532610,0x0,0x14ca6532994ca653,0x0,0x14ca6532994ca653,1,0,1⟩,⟨1065220,0x7fc01ff0000001ff,0x100804020100804,0x7ec01fb0000001fb,0x7ec09fb0201009fb,0,0,0⟩,⟨2130440,0xff803fe00,0x28140a05028140a0,0xaf802be00,0x28140a0afa82bea0,0,0,0⟩,⟨4260880,0x3fe00007fc0000,0x4221108844221108,0x1ee00003dc0000,0x421ef08843de1108,0,0,0⟩]
abbrev fn_90 (k : ℕ) (s : St) : Bool := !noptF 7989150 1131036 6858114 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_90 : List St := (inpw_90.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_90 : checkNode 7989150 1131036 6858114 0x7fffffffffffffff 32 32 7 [(7456540,7)] inpw_90 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_90 : (rs_90).all (fn_90 7) = true := by decide +kernel
lemma sub_90 : SubRefute 7989150 7 :=
  prove_submat chk_90 (ball_cons sub_89 (ball_nil)) ok_90
def inpw_91 : List W := [⟨28,0x3ffff,0x0,0x3ffff,0x3ffff,1,0,1⟩,⟨1792,0xfc0000,0x30c30c30c30c3,0xf00000,0x30c30c3f030c3,0,0,0⟩,⟨114688,0xfff000000,0x4104104104104,0xefb000000,0x4104efb104104,0,0,0⟩,⟨7340032,0x3f000000000,0x18618618618618,0x27000000000,0x18627618618618,0,0,0⟩,⟨469762048,0x3ffc0000000000,0x20820820820820,0x1f7c0000000000,0x1f7e0820820820,0,0,0⟩,⟨68174084,0xfff03f00003f,0x1041041041041,0xfbe03e00003e,0x1fbe07e04107e,0,0,0⟩,⟨136348168,0x3f000000fc0fc0,0xc30c30c30c30c,0x33000000cc0cc0,0x3330c30ccccccc,0,0,0⟩,⟨272696336,0xfc003f000,0x32cb2cb2cb2cb2,0x34000d000,0x32cb2372c8dcb2,0,0,0⟩]
abbrev fn_91 (k : ℕ) (s : St) : Bool := !noptF 477218588 202457628 274760960 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_91 : List St := (inpw_91.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_91 : checkNode 477218588 202457628 274760960 0x3fffffffffffff 32 32 7 [(477218560,7)] inpw_91 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_91 : (rs_91).all (fn_91 7) = true := by decide +kernel
lemma sub_91 : SubRefute 477218588 7 :=
  prove_submat chk_91 (ball_cons sub_29 (ball_nil)) ok_91
def inpw_92 : List W := [⟨31,0x7ffffff,0x6030180c0603,0x7f3f9fc,0x60301ff3f9fc,0,0,0⟩,⟨1984,0xff8000000,0x783c1e0f0783c,0xe18000000,0x783ce18f0783c,0,0,0⟩,⟨8126464,0x3ffff000000000,0x381c0e070381c0,0x7e3f000000000,0x7e3fe070381c0,0,0,0⟩,⟨262209,0x1ff000000000,0xa05028140a05,0x1fa000000000,0xbfa028140a05,0,0,0⟩,⟨524418,0x0,0x944a25128944a,0x0,0x944a25128944a,1,0,1⟩,⟨1048836,0x3fe000000001ff,0x2010080402010,0x3de000000001ef,0x3de100804021ef,0,0,0⟩,⟨2097672,0xff803fe00,0x10080402010080,0xbf802fe00,0x10080bfa02fe80,0,0,0⟩,⟨4195344,0x7fc0000,0x24120904824120,0x37c0000,0x241209037e4120,0,0,0⟩]
abbrev fn_92 (k : ℕ) (s : St) : Bool := !noptF 8128479 1311260 6817219 0x3fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_92 : List St := (inpw_92.sublists.filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_92 : checkNode 8128479 1311260 6817219 0x3fffffffffffff 32 32 7 [(7604061,7)] inpw_92 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_92 : (rs_92).all (fn_92 7) = true := by decide +kernel
lemma sub_92 : SubRefute 8128479 7 :=
  prove_submat chk_92 (ball_cons sub_70 (ball_nil)) ok_92
def inpw_93 : List W := [⟨1792,0x1f,0x18c63,0x1c,0x18c7c,0,0,0⟩,⟨7340032,0x3e0,0x6318c,0x260,0x6326c,0,0,0⟩,⟨469762048,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨68157696,0x7fe0,0x8421,0x7bc0,0xfbc1,0,0,0⟩,⟨136315392,0xf801f,0x21084,0xd801b,0xd909b,0,0,0⟩,⟨272630784,0x0,0xd6b5a,0x0,0xd6b5a,0,0,0⟩]
abbrev fn_93 (k : ℕ) (s : St) : Bool := !noptF 477103872 202375680 274728192 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_93 : List St := (inpw_93.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_93 : checkNode 477103872 202375680 274728192 0xfffff 0 0 4 [] inpw_93 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_93 : (rs_93).all (fn_93 4) = true := by decide +kernel
lemma sub_93 : SubRefute 477103872 4 :=
  prove_submat chk_93 (ball_nil) ok_93
def inpw_94 : List W := [⟨28,0x7fff,0x0,0x7fff,0x7fff,1,0,1⟩,⟨1792,0xf8000,0xc6318c63,0xe0000,0xc63e0c63,0,0,0⟩,⟨7340032,0x1f00000,0x318c6318c,0x1300000,0x31936318c,0,0,0⟩,⟨469762048,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0,0,0⟩,⟨68157700,0x3ff0001f,0x42108421,0x3de0001e,0x7de0843e,0,0,0⟩,⟨136315400,0x7c00f83e0,0x108421084,0x6c00d8360,0x6c84d9364,0,0,0⟩,⟨272630800,0x7c00,0x6b5ad6b5a,0x1400,0x6b5ad175a,0,0,0⟩]
abbrev fn_94 (k : ℕ) (s : St) : Bool := !noptF 477103900 202375708 274728192 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_94 : List St := (inpw_94.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_94 : checkNode 477103900 202375708 274728192 0x7ffffffff 32 32 5 [(477103872,5)] inpw_94 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_94 : (rs_94).all (fn_94 5) = true := by decide +kernel
lemma sub_94 : SubRefute 477103900 5 :=
  prove_submat chk_94 (ball_cons sub_93 (ball_nil)) ok_94
def inpw_95 : List W := [⟨30,0x7ffffff,0x40201008040201,0x7fbfdfe,0x4020100ffbfdfe,0,0,0⟩,⟨1920,0xff8000000,0x381c0e070381c0e,0xf88000000,0x381c0ef88381c0e,0,0,0⟩,⟨7864320,0x1ff000000000,0x1c0e070381c0e070,0x18f000000000,0x1c0e18f381c0e070,0,0,0⟩,⟨503316480,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0,0,0⟩,⟨34078850,0x0,0x24d269349a4d2693,0x0,0x24d269349a4d2693,1,0,1⟩,⟨68157700,0x3ffff0000001ff,0x100804020100804,0x3f7fb0000001fb,0x13f7fb0201009fb,0,0,0⟩,⟨136315400,0x7fc0000ff803fe00,0x804020100804020,0x77c0000ef803be00,0x77c4020ef883be20,0,0,0⟩,⟨272630800,0x7fc0000,0x5229148a45229148,0x2dc0000,0x5229148a42de9148,0,0,0⟩]
abbrev fn_95 (k : ℕ) (s : St) : Bool := !noptF 511182750 202375708 308807042 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_95 : List St := (inpw_95.sublists.filter (okRoot 0x7fffffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_95 : checkNode 511182750 202375708 308807042 0x7fffffffffffffff 32 32 6 [(477103900,6)] inpw_95 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_95 : (rs_95).all (fn_95 6) = true := by decide +kernel
lemma sub_95 : SubRefute 511182750 6 :=
  prove_submat chk_95 (ball_cons sub_94 (ball_nil)) ok_95
def inpw_96 : List W := [⟨21,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨1344,0x0,0x739ce,0x0,0x739ce,0,0,0⟩,⟨5505024,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨262209,0x7c00,0x18c63,0x7000,0x1f063,0,0,0⟩,⟨1048836,0xf801f,0x21084,0xd801b,0xd909b,0,0,0⟩,⟨4195344,0x3e0,0xc6318,0xe0,0xc60f8,0,0,0⟩]
abbrev fn_96 (k : ℕ) (s : St) : Bool := !noptF 5506389 1310740 4195649 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_96 : List St := (inpw_96.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_96 : checkNode 5506389 1310740 4195649 0xfffff 0 0 4 [] inpw_96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_96 : (rs_96).all (fn_96 4) = true := by decide +kernel
lemma sub_96 : SubRefute 5506389 4 :=
  prove_submat chk_96 (ball_nil) ok_96
def inpw_97 : List W := [⟨21,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,⟨1344,0x0,0xe1c3870e,0x0,0xe1c3870e,0,0,0⟩,⟨5505024,0xfffc000,0x102040810,0xdfbc000,0x10dfbc810,0,0,0⟩,⟨352321536,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,1,0,1⟩,⟨17039425,0x1fc000,0x23468d1a3,0x170000,0x2347711a3,0,0,0⟩,⟨68157700,0x7ffe0007f,0x40810204,0x7bf60007b,0x7bf61027b,0,0,0⟩,⟨272630800,0x3f80,0x58b162c58,0x1380,0x58b1613d8,0,0,0⟩]
abbrev fn_97 (k : ℕ) (s : St) : Bool := !noptF 357827925 68419604 289408321 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_97 : List St := (inpw_97.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_97 : checkNode 357827925 68419604 289408321 0x7ffffffff 32 32 5 [(5506389,5)] inpw_97 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_97 : (rs_97).all (fn_97 5) = true := by decide +kernel
lemma sub_97 : SubRefute 357827925 5 :=
  prove_submat chk_97 (ball_cons sub_96 (ball_nil)) ok_97
def inpw_98 : List W := [⟨21,0xffff,0x1010101010101,0xfefe,0x101010101fefe,0,0,0⟩,⟨1344,0x0,0xe0e0e0e0e0e0e,0x0,0xe0e0e0e0e0e0e,0,0,0⟩,⟨86016,0xffff0000,0x10101010101010,0xefef0000,0x101010efef1010,1,0,1⟩,⟨5505024,0xffff00000000,0x20202020202020,0xdfdf00000000,0x20dfdf20202020,0,0,0⟩,⟨352321536,0xff000000000000,0xc0c0c0c0c0c0c0,0x3f000000000000,0x3fc0c0c0c0c0c0,0,0,0⟩,⟨17043521,0xff00000000,0x53535353535353,0xac00000000,0x5353ac53535353,0,0,0⟩,⟨68174084,0xffff0000ff00ff,0x4040404040404,0xfbfb0000fb00fb,0xfbfb0404fb04fb,0,0,0⟩,⟨272696336,0xff00ff00,0xa8a8a8a8a8a8a8,0x57005700,0xa8a8a857a857a8,0,0,0⟩]
abbrev fn_98 (k : ℕ) (s : St) : Bool := !noptF 357913941 68501524 289412417 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_98 : List St := (inpw_98.sublists.filter (okRoot 0xffffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_98 : checkNode 357913941 68501524 289412417 0xffffffffffffff 32 32 6 [(357827925,6)] inpw_98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_98 : (rs_98).all (fn_98 6) = true := by decide +kernel
lemma sub_98 : SubRefute 357913941 6 :=
  prove_submat chk_98 (ball_cons sub_97 (ball_nil)) ok_98
def inpw_99 : List W := [⟨832,0x3f,0xc30c30c3,0x3c,0xc30c30fc,0,0,0⟩,⟨53248,0xfc0,0x30c30c30c,0xcc0,0x30c30cccc,1,0,1⟩,⟨3407872,0xfff000,0x410410410,0xbef000,0x410bef410,0,0,0⟩,⟨218103808,0xfff000000,0x820820820,0x7df000000,0x7df820820,0,0,0⟩,⟨17043520,0x3f000,0x965965965,0x1a000,0x96595a965,0,0,0⟩,⟨68174080,0x3ffc0fc0,0x82082082,0x3df40f40,0xbdf42f42,0,0,0⟩,⟨136348160,0xfc000003f,0x618618618,0x9c0000027,0x9d8618627,0,0,0⟩]
abbrev fn_99 (k : ℕ) (s : St) : Bool := !noptF 221565760 202654208 18911552 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_99 : List St := (inpw_99.sublists.filter (okRoot 0xfffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_99 : checkNode 221565760 202654208 18911552 0xfffffffff 32 32 6 [(221512512,6)] inpw_99 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_99 : (rs_99).all (fn_99 6) = true := by decide +kernel
lemma sub_99 : SubRefute 221565760 6 :=
  prove_submat chk_99 (ball_cons sub_49 (ball_nil)) ok_99
def inpw_100 : List W := [⟨25,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨6553600,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨419430400,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨17039361,0x7c00,0x4a529,0x5800,0x4d929,0,0,0⟩,⟨136314888,0xf801f,0x10842,0xe801d,0xe885d,0,0,0⟩,⟨272629776,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_100 (k : ℕ) (s : St) : Bool := !noptF 425984025 134479896 291504129 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_100 : List St := (inpw_100.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_100 : checkNode 425984025 134479896 291504129 0xfffff 0 0 5 [] inpw_100 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_100 : (rs_100).all (fn_100 5) = true := by decide +kernel
lemma sub_100 : SubRefute 425984025 5 :=
  prove_submat chk_100 (ball_nil) ok_100
def inpw_101 : List W := [⟨29,0x7fff,0x42108421,0x7bde,0x4210fbde,0,0,0⟩,⟨7602176,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0,0,0⟩,⟨486539264,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨17039361,0xf8000,0x25294a529,0xb0000,0x2529b2529,0,0,0⟩,⟨68157444,0x3ff0001f,0x0,0x3ff0001f,0x3ff0001f,1,0,1⟩,⟨136314888,0x7c00003e0,0x84210842,0x7400003a0,0x744210ba2,0,0,0⟩,⟨272629776,0x7c00,0x5294a5294,0x2c00,0x5294a2e94,0,0,0⟩]
abbrev fn_101 (k : ℕ) (s : St) : Bool := !noptF 494141469 202637340 291504129 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_101 : List St := (inpw_101.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_101 : checkNode 494141469 202637340 291504129 0x7ffffffff 32 32 6 [(425984025,6)] inpw_101 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_101 : (rs_101).all (fn_101 6) = true := by decide +kernel
lemma sub_101 : SubRefute 494141469 6 :=
  prove_submat chk_101 (ball_cons sub_100 (ball_nil)) ok_101
def inpw_102 : List W := [⟨29,0x7fff,0x42108421,0x7bde,0x4210fbde,0,0,0⟩,⟨118784,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0,0,0⟩,⟨7602176,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨266241,0x3e000000,0xc6318c63,0x38000000,0xf8318c63,0,0,0⟩,⟨1064964,0x7c00f801f,0x0,0x7c00f801f,0x7c00f801f,1,0,1⟩,⟨2129928,0x3e0,0x318c6318c,0x260,0x318c6326c,0,0,0⟩,⟨4259856,0x1f07c00,0x421084210,0xf03c00,0x420f83e10,0,0,0⟩]
abbrev fn_102 (k : ℕ) (s : St) : Bool := !noptF 7720989 1392668 6328321 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_102 : List St := (inpw_102.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_102 : checkNode 7720989 1392668 6328321 0x7ffffffff 32 32 6 [(6656025,6)] inpw_102 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_102 : (rs_102).all (fn_102 6) = true := by decide +kernel
lemma sub_102 : SubRefute 7720989 6 :=
  prove_submat chk_102 (ball_cons sub_85 (ball_nil)) ok_102
def inpw_103 : List W := [⟨1920,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨122880,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨503316480,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨33562752,0x0,0x2952a54a9,0x0,0x2952a54a9,1,0,1⟩,⟨67125504,0xfe03f80,0x20408102,0xfa03e80,0x2fa0be82,0,0,0⟩,⟨134251008,0x7f000007f,0x102040810,0x6f000006f,0x6f204086f,0,0,0⟩,⟨268502016,0x1fc000,0x448912244,0xec000,0x4488ee244,0,0,0⟩]
abbrev fn_103 (k : ℕ) (s : St) : Bool := !noptF 503441280 201409024 302032256 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_103 : List St := (inpw_103.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_103 : checkNode 503441280 201409024 302032256 0x7ffffffff 32 32 6 [(469878528,6)] inpw_103 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_103 : (rs_103).all (fn_103 6) = true := by decide +kernel
lemma sub_103 : SubRefute 503441280 6 :=
  prove_submat chk_103 (ball_cons sub_26 (ball_nil)) ok_103
def inpw_104 : List W := [⟨1856,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨7602176,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨486539264,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨17039424,0x3f80,0x2142850a1,0x2f00,0x214286f21,0,0,0⟩,⟨68157696,0xfffc000,0x20408102,0xfbf4000,0x2fbf4102,0,0,0⟩,⟨136315392,0x7f000007f,0x81020408,0x770000077,0x771020477,0,0,0⟩,⟨272630784,0x0,0x54a952a54,0x0,0x54a952a54,1,0,1⟩]
abbrev fn_104 (k : ℕ) (s : St) : Bool := !noptF 494143296 202637824 291505472 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_104 : List St := (inpw_104.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_104 : checkNode 494143296 202637824 291505472 0x7ffffffff 32 32 6 [(221512512,6)] inpw_104 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_104 : (rs_104).all (fn_104 6) = true := by decide +kernel
lemma sub_104 : SubRefute 494143296 6 :=
  prove_submat chk_104 (ball_cons sub_49 (ball_nil)) ok_104
def inpw_105 : List W := [⟨1856,0x7f,0x70e1c387,0x78,0x70e1c3f8,0,0,0⟩,⟨118784,0x1fff80,0x183060c18,0x19f380,0x18319f398,0,0,0⟩,⟨486539264,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0,0,0⟩,⟨16781376,0x0,0x2952a54a9,0x0,0x2952a54a9,1,0,1⟩,⟨67125504,0xfe03f80,0x20408102,0xfa03e80,0x2fa0be82,0,0,0⟩,⟨134251008,0x7f000007f,0x102040810,0x6f000006f,0x6f204086f,0,0,0⟩,⟨268502016,0x1fc000,0x448912244,0xec000,0x4488ee244,0,0,0⟩]
abbrev fn_105 (k : ℕ) (s : St) : Bool := !noptF 486659904 201409024 285250880 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_105 : List St := (inpw_105.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_105 : checkNode 486659904 201409024 285250880 0x7ffffffff 32 32 6 [(469878528,6)] inpw_105 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_105 : (rs_105).all (fn_105 6) = true := by decide +kernel
lemma sub_105 : SubRefute 486659904 6 :=
  prove_submat chk_105 (ball_cons sub_26 (ball_nil)) ok_105
def inpw_106 : List W := [⟨31,0x1fffffffffff,0x180030006000c00180030006000c0018003,0x1fff3ffe7ffc,0x180030006000c00180030007fff3ffe7ffc,99636529543527967462369666404557970638303225710590820352,0,99636529543527967462369666404557970638303225710590820352⟩,⟨1984,0xfffe00000000000,0x1e003c007800f001e003c007800f001e003c,0xff8600000000000,0x1e003c007800f001e003cff8600f001e003c,92771100110957983999023203880078850121330065408,0,92771100110957983999023203880078850121330065408⟩,⟨126976,0x3fffffff000000000000000,0xe001c0038007000e001c0038007000e001c0,0x3f1ffe3f000000000000000,0xe001c003800703f1ffe3f038007000e001c0,1556440785119166064496925269199240896975894859338743808,0,1556440785119166064496925269199240896975894859338743808⟩,⟨8126464,0xfffffffc0000000000000000000000,0x7000e001c0038007000e001c0038007000e00,0xe3ffc7fc0000000000000000000000,0x7000e00e3ffc7fc7000e001c0038007000e00,98080094605842592969692942695676294060124312161656766464,0,98080094605842592969692942695676294060124312161656766464⟩,⟨520093696,0x3fffffff000000000000000000000000000000,0x38007000e001c0038007000e001c0038007000,0x7ff8fff000000000000000000000000000000,0x7ff8fffe001c0038007000e001c0038007000,91366506973391557970112242391530316509025931264,0,91366506973391557970112242391530316509025931264⟩,⟨17043521,0x1fffc0000000000000000000000,0x8229045208a41148229045208a41148229045,0x1bee80000000000000000000000,0x8229045208bbee88229045208a41148229045,379990448006779957268653038689859035053197224837184,0,379990448006779957268653038689859035053197224837184⟩,⟨34087042,0x0,0x1145228a45148a29145228a45148a29145228a,0x0,0x1145228a45148a29145228a45148a29145228a,99612216095083079868072668829279748650862170694586728449,0,99612216095083079868072668829279748650862170694586728449⟩,⟨68174084,0x7ffffffe00000007fff000000000007fff,0x80010002000400080010002000400080010,0x7fefffde00000007fef000000000007fef,0x87fefffde00400087fef002000400087fef,348534214318771221202361441661989664325632,0,348534214318771221202361441661989664325632⟩,⟨136348168,0x3fff8000000000000000000fffe0003fff8000,0x28005000a00140028005000a0014002800500,0x3d7f8000000000000000000f5fe0003d7f8000,0x3d7f85000a0014002800500f5fe1403d7f8500,79228162514264337593543950336,0,79228162514264337593543950336⟩,⟨272696336,0x3fff80000001fffc0000000,0x24104820904120824104820904120824104820,0x1bef80000000df7c0000000,0x2410482090412081befc8209040df7e4104820,23945242826029514741401686637797880624633083804516352,0,23945242826029514741401686637797880624633083804516352⟩]
abbrev fn_106 (k : ℕ) (s : St) : Bool := !noptF 528349151 202719772 325629379 0x3fffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 k s.ls s.pz s.ws
abbrev rs_106 : List St := (inpw_106.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881489313242105235115350581326081828189924366432 10)).map (fun l => ⟨0, Nat.sub 3487278741881489313242105235115350581326081828189924366432 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_106 : checkNode 528349151 202719772 325629379 0x3fffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3487278741881489313242105235115350581326081828189924366432 10 [(494262109,10),(511305630,9),(8255455,9),(528222175,9),(494262080,9),(460175067,8),(255652815,8),(7722845,8),(494143325,8),(494260253,8),(503441310,8),(486659933,8),(7989150,8),(477218588,8),(8128479,8),(511182750,7),(357913941,7),(477218560,7),(221565760,7),(7604061,7),(3461965,7),(426086425,7),(7722816,7),(6657625,7),(7456540,7),(494141469,7),(7720989,7),(469878556,7),(503441280,7),(255591360,7),(494143296,7),(486659904,7)] inpw_106 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_106 : (rs_106).all (fn_106 10) = true := by decide +kernel
lemma sub_106 : SubRefute 528349151 10 :=
  prove_submat chk_106 (ball_cons sub_74 (ball_cons sub_77 (ball_cons sub_80 (ball_cons sub_72 (ball_cons sub_30 (ball_cons sub_83 (ball_cons sub_84 (ball_cons sub_79 (ball_cons sub_71 (ball_cons sub_87 (ball_cons sub_76 (ball_cons sub_88 (ball_cons sub_90 (ball_cons sub_91 (ball_cons sub_92 (ball_cons sub_95 (ball_cons sub_98 (ball_cons sub_29 (ball_cons sub_99 (ball_cons sub_70 (ball_cons sub_78 (ball_cons sub_86 (ball_cons sub_4 (ball_cons sub_82 (ball_cons sub_89 (ball_cons sub_101 (ball_cons sub_102 (ball_cons sub_75 (ball_cons sub_103 (ball_cons sub_53 (ball_cons sub_104 (ball_cons sub_105 (ball_nil))))))))))))))))))))))))))))))))) ok_106
def inpw_107 : List W := [⟨31,0x3fffffffffffff,0xc00030000c00030000c00030000c00030000c00030000c0003,0x3fffcffff3fffc,0xc00030000c00030000c00030000c00030000ffffcffff3fffc,1,0,1⟩,⟨1984,0xffffc0000000000000,0xf0003c000f0003c000f0003c000f0003c000f0003c000f0003c,0xfff0c0000000000000,0xf0003c000f0003c000f0003c000f0003cfff0c003c000f0003c,0,0,0⟩,⟨126976,0xfffffffff000000000000000000,0x70001c00070001c00070001c00070001c00070001c00070001c0,0xff8fffe3f000000000000000000,0x70001c00070001c00070001c0ff8fffe3f0070001c00070001c0,4096,0,4096⟩,⟨8126464,0xfffffffff000000000000000000000000000,0x38000e00038000e00038000e00038000e00038000e00038000e00,0xfc7fff1ff000000000000000000000000000,0x38000e00038000e00fc7fff1ff038000e00038000e00038000e00,0,0,0⟩,⟨520093696,0xfffffffff000000000000000000000000000000000000,0x1c00070001c00070001c00070001c00070001c00070001c0007000,0xe3fff8fff000000000000000000000000000000000000,0x1c0007000e3fff8fff1c00070001c00070001c00070001c0007000,64,0,64⟩,⟨33285996544,0xfffffffff000000000000000000000000000000000000000000000,0xe00038000e00038000e00038000e00038000e00038000e00038000,0x1fffc7fff000000000000000000000000000000000000000000000,0x1fffc7fffe00038000e00038000e00038000e00038000e00038000,262144,0,262144⟩,⟨1090785345,0x3ffff000000000000000000000000000,0x241149045241149045241149045241149045241149045241149045,0x36fba000000000000000000000000000,0x241149045241149045241176fba241149045241149045241149045,0,0,0⟩,⟨2181570690,0x3ffff000000000000000000000000000000000000000000000,0x8a28228a08a28228a08a28228a08a28228a08a28228a08a28228a,0x3dd75000000000000000000000000000000000000000000000,0x8a2bdd7508a28228a08a28228a08a28228a08a28228a08a28228a,0,0,0⟩,⟨4363141380,0xffffc000000003ffffffffc000000003ffff00000000000003ffff,0x400010000400010000400010000400010000400010000400010,0xfffbc000000003ffeffffbc000000003ffef00000000000003ffef,0xfffbc001000043ffeffffbc001000043ffef00040001000043ffef,0,0,0⟩,⟨8726282760,0xffffc0000000000000000000000ffffc0000ffffc0000,0x414010500414010500414010500414010500414010500414010500,0xbebfc0000000000000000000000bebfc0000bebfc0000,0x414010500bebfd0500414010500414010500bebfd0500bebfd0500,0,0,0⟩,⟨17452565520,0xffffc000000003ffff000000000,0x920824820920824820920824820920824820920824820920824820,0x6df7c000000001b7df000000000,0x9208248209208248209208248206df7e482092081b7df920824820,0,0,0⟩]
abbrev fn_107 (k : ℕ) (s : St) : Bool := !noptF 33814345695 6645170716 27169174979 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_107 : List St := (inpw_107.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8521760 11)).map (fun l => ⟨0, Nat.sub 8521760 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_107 : checkNode 33814345695 6645170716 27169174979 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8521760 11 [(33814345664,11),(33294251999,11),(33814218719,11),(528349151,11)] inpw_107 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_107 : (rs_107).all (fn_107 11) = true := by decide +kernel
lemma sub_107 : SubRefute 33814345695 11 :=
  prove_submat chk_107 (ball_cons sub_34 (ball_cons sub_46 (ball_cons sub_73 (ball_cons sub_106 (ball_nil))))) ok_107
def inpw_108 : List W := [⟨19,0x3f,0x30c3,0x3c,0x30fc,0,0,0⟩,⟨4980736,0xfc0,0xc30c,0xcc0,0xcccc,0,0,0⟩,⟨20401094656,0x3f000,0x30c30,0xf000,0xfc30,0,0,0⟩,⟨1074003969,0xfc0,0x11451,0xb80,0x11b91,0,0,0⟩,⟨2148007938,0x3f000,0x6186,0x39000,0x39186,0,0,0⟩,⟨17184063504,0x3f,0x28a28,0x17,0x28a17,0,0,0⟩]
abbrev fn_108 (k : ℕ) (s : St) : Bool := !noptF 20406075411 2147745808 18258329603 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_108 : List St := (inpw_108.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_108 : checkNode 20406075411 2147745808 18258329603 0x3ffff 0 0 4 [] inpw_108 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_108 : (rs_108).all (fn_108 4) = true := by decide +kernel
lemma sub_108 : SubRefute 20406075411 4 :=
  prove_submat chk_108 (ball_nil) ok_108
def inpw_109 : List W := [⟨51,0xffff,0x3030303,0xfcfc,0x303fcfc,0,0,0⟩,⟨13369344,0xff0000,0x1c1c1c1c,0xe30000,0x1ce31c1c,0,0,0⟩,⟨54760833024,0xff000000,0xe0e0e0e0,0x1f000000,0x1fe0e0e0,0,0,0⟩,⟨1074003969,0xff0000,0x21212121,0xde0000,0x21de2121,0,0,0⟩,⟨2148007938,0xff000000,0x6060606,0xf9000000,0xf9060606,0,0,0⟩,⟨17184063504,0xff,0x48484848,0xb7,0x484848b7,0,0,0⟩,⟨34368127008,0xff00,0x90909090,0x6f00,0x90906f90,1,0,1⟩]
abbrev fn_109 (k : ℕ) (s : St) : Bool := !noptF 54774202419 2147745840 52626456579 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_109 : List St := (inpw_109.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_109 : checkNode 54774202419 2147745840 52626456579 0xffffffff 32 32 5 [(20406075411,5)] inpw_109 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_109 : (rs_109).all (fn_109 5) = true := by decide +kernel
lemma sub_109 : SubRefute 54774202419 5 :=
  prove_submat chk_109 (ball_cons sub_108 (ball_nil)) ok_109
def inpw_110 : List W := [⟨51,0x3fffff,0x300600c01803,0x3fe7fc,0x300600ffe7fc,0,0,0⟩,⟨208896,0x1ffc00000,0x1c0380700e01c,0x1f8c00000,0x1c039f8c0e01c,1,0,1⟩,⟨13369344,0xffe00000000,0xe01c0380700e0,0xe3e00000000,0xe0e3e380700e0,0,0,0⟩,⟨54760833024,0x7ff00000000000,0x700e01c0380700,0xff00000000000,0xffe01c0380700,0,0,0⟩,⟨1074008065,0xffe00000000,0x10520a41482905,0xdf400000000,0x105df441482905,0,0,0⟩,⟨2148016130,0x7ff00000000000,0x2a0540a81502a,0x7d500000000000,0x7d50540a81502a,0,0,0⟩,⟨17184129040,0x1ffc007ff,0x24048090120240,0x16fc005bf,0x2404816fd205bf,0,0,0⟩,⟨34368258080,0x3ff800,0x49092124248490,0x1b7800,0x490921241b7c90,0,0,0⟩]
abbrev fn_110 (k : ℕ) (s : St) : Bool := !noptF 54774411315 2147811376 52626599939 0x7fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_110 : List St := (inpw_110.sublists.filter (okRoot 0x7fffffffffffff 32 33 7)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_110 : checkNode 54774411315 2147811376 52626599939 0x7fffffffffffff 32 33 7 [(54774202419,6)] inpw_110 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_110 : (rs_110).all (fn_110 7) = true := by decide +kernel
lemma sub_110 : SubRefute 54774411315 7 :=
  prove_submat chk_110 (ball_cons sub_109 (ball_nil)) ok_110
def inpw_111 : List W := [⟨55,0x1ffffffff,0x300600c0180300600c01803,0x1ff3fe7fc,0x300600c01803007ff3fe7fc,0,0,0⟩,⟨225280,0x7ffffe00000000,0x1c0380700e01c0380700e01c,0x7e3fc600000000,0x1c0380700e7e3fc60700e01c,0,0,0⟩,⟨14417920,0x1fffff80000000000000,0xe01c0380700e01c0380700e0,0x1c7f8f80000000000000,0xe01c1c7f8f8e01c0380700e0,0,0,0⟩,⟨59055800320,0x7ffffe0000000000000000000,0x700e01c0380700e01c0380700,0xff1fe0000000000000000000,0xff1ffc0380700e01c0380700,0,0,0⟩,⟨1074008065,0x3ff80000000000000,0x10520a4148290520a41482905,0x37d00000000000000,0x10520a4177d10520a41482905,0,0,0⟩,⟨2148016130,0xffe0000000000000000000,0x2a0540a81502a0540a81502a,0xfaa0000000000000000000,0x2afaa0a81502a0540a81502a,0,0,0⟩,⟨4296032260,0x7ff001ffc00000ffe000007ff,0x0,0x7ff001ffc00000ffe000007ff,0x7ff001ffc00000ffe000007ff,1,0,1⟩,⟨17184129040,0x7ff000003ff800,0x2404809012024048090120240,0x5bf000002df800,0x240480901205bf480902dfa40,0,0,0⟩,⟨34368258080,0x1ffc00000,0x4909212424849092124248490,0xdbc00000,0x49092124248490920dbe48490,0,0,0⟩]
abbrev fn_111 (k : ℕ) (s : St) : Bool := !noptF 59070443575 6443843636 52626599939 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_111 : List St := (inpw_111.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_111 : checkNode 59070443575 6443843636 52626599939 0x7ffffffffffffffffffffffff 32 32 8 [(54774411315,8)] inpw_111 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_111 : (rs_111).all (fn_111 8) = true := by decide +kernel
lemma sub_111 : SubRefute 59070443575 8 :=
  prove_submat chk_111 (ball_cons sub_110 (ball_nil)) ok_111
def inpw_112 : List W := [⟨23,0xffffff,0x3003003003003003003003,0xffcffc,0x3003003003003003ffcffc,1,0,1⟩,⟨1472,0x0,0x3c03c03c03c03c03c03c03c,0x0,0x3c03c03c03c03c03c03c03c,0,0,0⟩,⟨94208,0xffffff000000,0xc00c00c00c00c00c00c00c0,0xf3ff3f000000,0xc00c00c00c0f3ff3f0c00c0,0,0,0⟩,⟨6029312,0xffffff000000000000,0x300300300300300300300300,0xcffcff000000000000,0x300300cffcff300300300300,0,0,0⟩,⟨24696061952,0xffffff000000000000000000,0xc00c00c00c00c00c00c00c00,0x3ff3ff000000000000000000,0x3ff3ffc00c00c00c00c00c00,0,0,0⟩,⟨1074008129,0xfff000000000000,0x445445445445445445445445,0xbba000000000000,0x445445445bba445445445445,0,0,0⟩,⟨2148016258,0xfff000000000000000000,0x18a18a18a18a18a18a18a18a,0xe75000000000000000000,0x18ae7518a18a18a18a18a18a,0,0,0⟩,⟨4296032516,0xfff000fff000000fff000fff,0x10010010010010010010010,0xfef000fef000000fef000fef,0xfef010fef010010fef010fef,0,0,0⟩,⟨17184130064,0xfff000fff000,0xa20a20a20a20a20a20a20a20,0x5df0005df000,0xa20a20a20a205dfa205dfa20,0,0,0⟩]
abbrev fn_112 (k : ℕ) (s : St) : Bool := !noptF 24702186967 6443843604 18258343363 0xffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_112 : List St := (inpw_112.sublists.filter (okRoot 0xffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_112 : checkNode 24702186967 6443843604 18258343363 0xffffffffffffffffffffffff 32 32 8 [(24702186944,8)] inpw_112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_112 : (rs_112).all (fn_112 8) = true := by decide +kernel
lemma sub_112 : SubRefute 24702186967 8 :=
  prove_submat chk_112 (ball_cons sub_11 (ball_nil)) ok_112
def inpw_113 : List W := [⟨35,0x3f,0x30c3,0x3c,0x30fc,0,0,0⟩,⟨9175040,0xfc0,0xc30c,0xcc0,0xcccc,0,0,0⟩,⟨37580963840,0x3f000,0x30c30,0xf000,0xfc30,0,0,0⟩,⟨1074003969,0xfc0,0x11451,0xb80,0x11b91,0,0,0⟩,⟨2148007938,0x3f000,0x6186,0x39000,0x39186,0,0,0⟩,⟨34368127008,0x3f,0x28a28,0x17,0x28a17,0,0,0⟩]
abbrev fn_113 (k : ℕ) (s : St) : Bool := !noptF 37590138915 2147745824 35442393091 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_113 : List St := (inpw_113.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_113 : checkNode 37590138915 2147745824 35442393091 0x3ffff 0 0 4 [] inpw_113 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_113 : (rs_113).all (fn_113 4) = true := by decide +kernel
lemma sub_113 : SubRefute 37590138915 4 :=
  prove_submat chk_113 (ball_nil) ok_113
def inpw_114 : List W := [⟨39,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,⟨10223616,0xfff000,0x30c30c30c,0xcf3000,0x30ccf330c,0,0,0⟩,⟨41875931136,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨1074003969,0x3f000,0x451451451,0x2e000,0x45146e451,0,0,0⟩,⟨2148007938,0x3f000000,0x186186186,0x39000000,0x1b9186186,0,0,0⟩,⟨4296015876,0xfc0fc003f,0x0,0xfc0fc003f,0xfc0fc003f,1,0,1⟩,⟨34368127008,0xfc0,0xa28a28a28,0x5c0,0xa28a285e8,0,0,0⟩]
abbrev fn_114 (k : ℕ) (s : St) : Bool := !noptF 41886154791 6443761700 35442393091 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_114 : List St := (inpw_114.sublists.filter (okRoot 0xfffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_114 : checkNode 41886154791 6443761700 35442393091 0xfffffffff 32 32 5 [(37590138915,5)] inpw_114 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_114 : (rs_114).all (fn_114 5) = true := by decide +kernel
lemma sub_114 : SubRefute 41886154791 5 :=
  prove_submat chk_114 (ball_cons sub_113 (ball_nil)) ok_114
def inpw_115 : List W := [⟨39,0xfffff,0xc0300c0300c03,0xff3fc,0xc0300c03ff3fc,0,0,0⟩,⟨2496,0x0,0xf03c0f03c0f03c,0x0,0xf03c0f03c0f03c,1,0,1⟩,⟨10223616,0xfffff00000,0x300c0300c0300c0,0xcff3f00000,0x300c0cff3f300c0,0,0,0⟩,⟨41875931136,0xfffff0000000000,0xc0300c0300c0300,0x3fcff0000000000,0x3fcffc0300c0300,0,0,0⟩,⟨1074004033,0x3ff00000,0x415054150541505,0x2fa00000,0x41505416fa41505,0,0,0⟩,⟨2148008066,0x3ff0000000000,0x1284a1284a1284a,0x3b50000000000,0x12bb51284a1284a,0,0,0⟩,⟨4296016132,0xffc00ffc00003ff,0x40100401004010,0xfbc00fbc00003ef,0xfbc10fbc10043ef,0,0,0⟩,⟨34368129056,0xffc00,0xa82a0a82a0a82a0,0x57c00,0xa82a0a82a057ea0,0,0,0⟩]
abbrev fn_115 (k : ℕ) (s : St) : Bool := !noptF 41886157287 6443761700 35442395587 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_115 : List St := (inpw_115.sublists.filter (okRoot 0xfffffffffffffff 32 33 7)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_115 : checkNode 41886157287 6443761700 35442395587 0xfffffffffffffff 32 33 7 [(41886154791,6)] inpw_115 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_115 : (rs_115).all (fn_115 7) = true := by decide +kernel
lemma sub_115 : SubRefute 41886157287 7 :=
  prove_submat chk_115 (ball_cons sub_114 (ball_nil)) ok_115
def inpw_116 : List W := [⟨55,0x7fffffffff,0xc006003001800c006003,0x7ff3ff9ffc,0xc006003001fff3ff9ffc,0,0,0⟩,⟨3520,0x0,0x1f00f807c03e01f00f807c,0x0,0x1f00f807c03e01f00f807c,0,0,0⟩,⟨14417920,0x1ffffff8000000000,0xe007003801c00e00700380,0x1c7fe3f8000000000,0xe00701c7fe3f8e00700380,0,0,0⟩,⟨59055800320,0x7fffffe0000000000000000,0x7003801c00e007003801c00,0xffc7fe0000000000000000,0xffc7ffc00e007003801c00,0,0,0⟩,⟨1074004033,0xfff8000000000,0x101480a405202901480a405,0xdfd0000000000,0x101480a405dfd101480a405,0,0,0⟩,⟨2148008066,0x3ffe0000000000000000,0x22811408a045022811408a,0x3eea0000000000000000,0x22beea08a045022811408a,0,0,0⟩,⟨4296016132,0x7ffc001fff0000000001fff,0x400200100080040020010,0x7fbc001fef0000000001fef,0x7fbc021fef0080040021fef,0,0,0⟩,⟨17184064528,0x3ffe000,0x24812409204902481240920,0x2dbe000,0x24812409204902482dbe920,1,0,1⟩,⟨34368129056,0x7ffc000000,0x49024812409204902481240,0x36fc000000,0x490248124092036fe481240,0,0,0⟩]
abbrev fn_116 (k : ℕ) (s : St) : Bool := !noptF 59070221815 6443761716 52626460099 0x7ffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_116 : List St := (inpw_116.sublists.filter (okRoot 0x7ffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_116 : checkNode 59070221815 6443761716 52626460099 0x7ffffffffffffffffffffff 32 32 8 [(41886157287,8)] inpw_116 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_116 : (rs_116).all (fn_116 8) = true := by decide +kernel
lemma sub_116 : SubRefute 59070221815 8 :=
  prove_submat chk_116 (ball_cons sub_115 (ball_nil)) ok_116
def inpw_117 : List W := [⟨49,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨200704,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨12845056,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨266241,0xf8000,0x18c63,0xe0000,0xe0c63,0,0,0⟩,⟨4259856,0x7c1f,0x42108,0x5c17,0x45d17,0,0,0⟩,⟨8519712,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_117 (k : ℕ) (s : St) : Bool := !noptF 13045809 327728 12718081 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_117 : List St := (inpw_117.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_117 : checkNode 13045809 327728 12718081 0xfffff 0 0 5 [] inpw_117 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_117 : (rs_117).all (fn_117 5) = true := by decide +kernel
lemma sub_117 : SubRefute 13045809 5 :=
  prove_submat chk_117 (ball_nil) ok_117
def inpw_118 : List W := [⟨53,0x7fff,0x42108421,0x7bde,0x4210fbde,0,0,0⟩,⟨217088,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0,0,0⟩,⟨13893632,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨266241,0x3e000000,0xc6318c63,0x38000000,0xf8318c63,0,0,0⟩,⟨1064964,0x7c00f801f,0x0,0x7c00f801f,0x7c00f801f,1,0,1⟩,⟨4259856,0x1f003e0,0x210842108,0x17002e0,0x2117422e8,0,0,0⟩,⟨8519712,0x7c00,0x5294a5294,0x2c00,0x5294a2e94,0,0,0⟩]
abbrev fn_118 (k : ℕ) (s : St) : Bool := !noptF 14110773 1392692 12718081 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_118 : List St := (inpw_118.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_118 : checkNode 14110773 1392692 12718081 0x7ffffffff 32 32 6 [(13045809,6)] inpw_118 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_118 : (rs_118).all (fn_118 6) = true := by decide +kernel
lemma sub_118 : SubRefute 14110773 6 :=
  prove_submat chk_118 (ball_cons sub_117 (ball_nil)) ok_118
def inpw_119 : List W := [⟨53,0x7ffffff,0x40201008040201,0x7fbfdfe,0x4020100ffbfdfe,0,0,0⟩,⟨3392,0x0,0x783c1e0f0783c1e,0x0,0x783c1e0f0783c1e,1,0,1⟩,⟨217088,0x1ffff8000000,0x180c06030180c060,0x19fcf8000000,0x180c19fcf980c060,0,0,0⟩,⟨13893632,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0,0,0⟩,⟨266305,0x3fe00000000000,0x8c46231188c4623,0x3b800000000000,0x8fb8231188c4623,0,0,0⟩,⟨1065220,0x7fc0000ff80001ff,0x100804020100804,0x7ec0000fd80001fb,0x7ec0804fd81009fb,0,0,0⟩,⟨4260880,0x1ff00003fe00,0x2211088442211088,0x17700002ee00,0x221117744222ee88,0,0,0⟩,⟨8521760,0x7fc0000,0x542a150a8542a150,0x2bc0000,0x542a150a82bea150,0,0,0⟩]
abbrev fn_119 (k : ℕ) (s : St) : Bool := !noptF 14114165 1392692 12721473 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_119 : List St := (inpw_119.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_119 : checkNode 14114165 1392692 12721473 0x7fffffffffffffff 32 32 7 [(14110773,7)] inpw_119 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_119 : (rs_119).all (fn_119 7) = true := by decide +kernel
lemma sub_119 : SubRefute 14114165 7 :=
  prove_submat chk_119 (ball_cons sub_118 (ball_nil)) ok_119
def inpw_120 : List W := [⟨50,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨204800,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨53687091200,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨2147491842,0xf8000,0x18c63,0xe0000,0xe0c63,0,0,0⟩,⟨17179934736,0x7c1f,0x42108,0x5c17,0x45d17,0,0,0⟩,⟨34359869472,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_120 (k : ℕ) (s : St) : Bool := !noptF 53687296050 2147549232 51539746818 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_120 : List St := (inpw_120.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_120 : checkNode 53687296050 2147549232 51539746818 0xfffff 0 0 5 [] inpw_120 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_120 : (rs_120).all (fn_120 5) = true := by decide +kernel
lemma sub_120 : SubRefute 53687296050 5 :=
  prove_submat chk_120 (ball_nil) ok_120
def inpw_121 : List W := [⟨54,0x7fff,0x42108421,0x7bde,0x4210fbde,0,0,0⟩,⟨221184,0x1ff8000,0x18c6318c6,0x19c8000,0x18d9c98c6,0,0,0⟩,⟨57982058496,0x7fe000000,0x6318c6318,0x1ce000000,0x1cf8c6318,0,0,0⟩,⟨2147491842,0x3e000000,0xc6318c63,0x38000000,0xf8318c63,0,0,0⟩,⟨4294983684,0x7c00f801f,0x0,0x7c00f801f,0x7c00f801f,1,0,1⟩,⟨17179934736,0x1f003e0,0x210842108,0x17002e0,0x2117422e8,0,0,0⟩,⟨34359869472,0x7c00,0x5294a5294,0x2c00,0x5294a2e94,0,0,0⟩]
abbrev fn_121 (k : ℕ) (s : St) : Bool := !noptF 57982279734 6442532916 51539746818 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_121 : List St := (inpw_121.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_121 : checkNode 57982279734 6442532916 51539746818 0x7ffffffff 32 32 6 [(53687296050,6)] inpw_121 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_121 : (rs_121).all (fn_121 6) = true := by decide +kernel
lemma sub_121 : SubRefute 57982279734 6 :=
  prove_submat chk_121 (ball_cons sub_120 (ball_nil)) ok_121
def inpw_122 : List W := [⟨54,0x7ffffff,0x40201008040201,0x7fbfdfe,0x4020100ffbfdfe,0,0,0⟩,⟨3456,0x0,0x783c1e0f0783c1e,0x0,0x783c1e0f0783c1e,1,0,1⟩,⟨221184,0x1ffff8000000,0x180c06030180c060,0x19fcf8000000,0x180c19fcf980c060,0,0,0⟩,⟨57982058496,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0,0,0⟩,⟨2147491970,0x3fe00000000000,0x8c46231188c4623,0x3b800000000000,0x8fb8231188c4623,0,0,0⟩,⟨4294983940,0x7fc0000ff80001ff,0x100804020100804,0x7ec0000fd80001fb,0x7ec0804fd81009fb,0,0,0⟩,⟨17179935760,0x1ff00003fe00,0x2211088442211088,0x17700002ee00,0x221117744222ee88,0,0,0⟩,⟨34359871520,0x7fc0000,0x542a150a8542a150,0x2bc0000,0x542a150a82bea150,0,0,0⟩]
abbrev fn_122 (k : ℕ) (s : St) : Bool := !noptF 57982283190 6442532916 51539750274 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_122 : List St := (inpw_122.sublists.filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_122 : checkNode 57982283190 6442532916 51539750274 0x7fffffffffffffff 32 32 7 [(57982279734,7)] inpw_122 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_122 : (rs_122).all (fn_122 7) = true := by decide +kernel
lemma sub_122 : SubRefute 57982283190 7 :=
  prove_submat chk_122 (ball_cons sub_121 (ball_nil)) ok_122
def inpw_123 : List W := [⟨23,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0,0,0⟩,⟨6029312,0xfff000,0x30c30c30c,0xcf3000,0x30ccf330c,0,0,0⟩,⟨24696061952,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0,0,0⟩,⟨1074003969,0x3f000,0x451451451,0x2e000,0x45146e451,0,0,0⟩,⟨2148007938,0x3f000000,0x186186186,0x39000000,0x1b9186186,0,0,0⟩,⟨4296015876,0xfc0fc003f,0x0,0xfc0fc003f,0xfc0fc003f,1,0,1⟩,⟨17184063504,0xfc0,0xa28a28a28,0x5c0,0xa28a285e8,0,0,0⟩]
abbrev fn_123 (k : ℕ) (s : St) : Bool := !noptF 24702091287 6443761684 18258329603 0xfffffffff 32 k s.ls s.pz s.ws
abbrev rs_123 : List St := (inpw_123.sublists.filter (okRoot 0xfffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_123 : checkNode 24702091287 6443761684 18258329603 0xfffffffff 32 32 5 [(20406075411,5)] inpw_123 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_123 : (rs_123).all (fn_123 5) = true := by decide +kernel
lemma sub_123 : SubRefute 24702091287 5 :=
  prove_submat chk_123 (ball_cons sub_108 (ball_nil)) ok_123
def inpw_124 : List W := [⟨23,0xfffff,0xc0300c0300c03,0xff3fc,0xc0300c03ff3fc,0,0,0⟩,⟨1472,0x0,0xf03c0f03c0f03c,0x0,0xf03c0f03c0f03c,1,0,1⟩,⟨6029312,0xfffff00000,0x300c0300c0300c0,0xcff3f00000,0x300c0cff3f300c0,0,0,0⟩,⟨24696061952,0xfffff0000000000,0xc0300c0300c0300,0x3fcff0000000000,0x3fcffc0300c0300,0,0,0⟩,⟨1074004033,0x3ff00000,0x415054150541505,0x2fa00000,0x41505416fa41505,0,0,0⟩,⟨2148008066,0x3ff0000000000,0x1284a1284a1284a,0x3b50000000000,0x12bb51284a1284a,0,0,0⟩,⟨4296016132,0xffc00ffc00003ff,0x40100401004010,0xfbc00fbc00003ef,0xfbc10fbc10043ef,0,0,0⟩,⟨17184064528,0xffc00,0xa82a0a82a0a82a0,0x57c00,0xa82a0a82a057ea0,0,0,0⟩]
abbrev fn_124 (k : ℕ) (s : St) : Bool := !noptF 24702092759 6443761684 18258331075 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_124 : List St := (inpw_124.sublists.filter (okRoot 0xfffffffffffffff 32 33 7)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_124 : checkNode 24702092759 6443761684 18258331075 0xfffffffffffffff 32 33 7 [(24702091287,6)] inpw_124 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_124 : (rs_124).all (fn_124 7) = true := by decide +kernel
lemma sub_124 : SubRefute 24702092759 7 :=
  prove_submat chk_124 (ball_cons sub_123 (ball_nil)) ok_124
def inpw_125 : List W := [⟨23,0xffff,0x303030303030303,0xfcfc,0x30303030303fcfc,0,0,0⟩,⟨94208,0xffff0000,0xc0c0c0c0c0c0c0c,0xf3f30000,0xc0c0c0cf3f30c0c,1,0,1⟩,⟨6029312,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,0,0,0⟩,⟨24696061952,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,0,0,0⟩,⟨1074008065,0xff00000000,0x4545454545454545,0xba00000000,0x454545ba45454545,0,0,0⟩,⟨2148016130,0xff000000000000,0x1a1a1a1a1a1a1a1a,0xe5000000000000,0x1ae51a1a1a1a1a1a,0,0,0⟩,⟨4296032260,0xff00ff0000ff00ff,0x0,0xff00ff0000ff00ff,0xff00ff0000ff00ff,0,0,0⟩,⟨17184129040,0xff00ff00,0xa0a0a0a0a0a0a0a0,0x5f005f00,0xa0a0a0a05fa05fa0,0,0,0⟩]
abbrev fn_125 (k : ℕ) (s : St) : Bool := !noptF 24702185495 6443843604 18258341891 0xffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_125 : List St := (inpw_125.sublists.filter (okRoot 0xffffffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_125 : checkNode 24702185495 6443843604 18258341891 0xffffffffffffffff 32 32 6 [(24702091287,6)] inpw_125 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_125 : (rs_125).all (fn_125 6) = true := by decide +kernel
lemma sub_125 : SubRefute 24702185495 6 :=
  prove_submat chk_125 (ball_cons sub_123 (ball_nil)) ok_125
def inpw_126 : List W := [⟨55,0xffffff,0x3030303030303,0xfcfcfc,0x3030303fcfcfc,0,0,0⟩,⟨14417920,0xffff000000,0x1c1c1c1c1c1c1c,0xe3e3000000,0x1c1ce3e31c1c1c,0,0,0⟩,⟨59055800320,0xffff0000000000,0xe0e0e0e0e0e0e0,0x1f1f0000000000,0x1f1fe0e0e0e0e0,0,0,0⟩,⟨1074003969,0xff000000,0x21212121212121,0xde000000,0x212121de212121,0,0,0⟩,⟨2148007938,0xff0000000000,0x6060606060606,0xf90000000000,0x6f90606060606,0,0,0⟩,⟨4296015876,0xff00ff000000ff,0x0,0xff00ff000000ff,0xff00ff000000ff,0,0,0⟩,⟨17184063504,0xff00,0x48484848484848,0xb700,0x4848484848b748,0,0,0⟩,⟨34368127008,0xff0000,0x90909090909090,0x6f0000,0x909090906f9090,1,0,1⟩]
abbrev fn_126 (k : ℕ) (s : St) : Bool := !noptF 59070218295 6443761716 52626456579 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_126 : List St := (inpw_126.sublists.filter (okRoot 0xffffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_126 : checkNode 59070218295 6443761716 52626456579 0xffffffffffffff 32 32 6 [(24702091287,6)] inpw_126 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_126 : (rs_126).all (fn_126 6) = true := by decide +kernel
lemma sub_126 : SubRefute 59070218295 6 :=
  prove_submat chk_126 (ball_cons sub_123 (ball_nil)) ok_126
def inpw_127 : List W := [⟨22,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨1408,0x0,0x739ce,0x0,0x739ce,0,0,0⟩,⟨23622320128,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨2147483778,0x7c00,0x18c63,0x7000,0x1f063,0,0,0⟩,⟨4294967556,0xf801f,0x21084,0xd801b,0xd909b,0,0,0⟩,⟨17179870224,0x3e0,0xc6318,0xe0,0xc60f8,0,0,0⟩]
abbrev fn_127 (k : ℕ) (s : St) : Bool := !noptF 23622321558 6442450964 17179870594 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_127 : List St := (inpw_127.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_127 : checkNode 23622321558 6442450964 17179870594 0xfffff 0 0 4 [] inpw_127 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_127 : (rs_127).all (fn_127 4) = true := by decide +kernel
lemma sub_127 : SubRefute 23622321558 4 :=
  prove_submat chk_127 (ball_nil) ok_127
def inpw_128 : List W := [⟨22,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,⟨1408,0x0,0xe1c3870e,0x0,0xe1c3870e,0,0,0⟩,⟨5767168,0x1fc000,0x3060c1830,0x13c000,0x30613d830,1,0,1⟩,⟨23622320128,0x7ffe00000,0x408102040,0x3f7e00000,0x3f7f02040,0,0,0⟩,⟨2148008066,0xfe00000,0x13264c993,0xd800000,0x13d84c993,0,0,0⟩,⟨4296016132,0x7f01fc07f,0x40810204,0x7b01ec07b,0x7b09ec27b,0,0,0⟩,⟨17184064528,0x3f80,0x68d1a3468,0xb80,0x68d1a0be8,0,0,0⟩]
abbrev fn_128 (k : ℕ) (s : St) : Bool := !noptF 23628088726 6443499540 17184589186 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_128 : List St := (inpw_128.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_128 : checkNode 23628088726 6443499540 17184589186 0x7ffffffff 32 32 5 [(23622321558,5)] inpw_128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_128 : (rs_128).all (fn_128 5) = true := by decide +kernel
lemma sub_128 : SubRefute 23628088726 5 :=
  prove_submat chk_128 (ball_cons sub_127 (ball_nil)) ok_128
def inpw_129 : List W := [⟨22,0xffff,0x1010101010101,0xfefe,0x101010101fefe,0,0,0⟩,⟨1408,0x0,0xe0e0e0e0e0e0e,0x0,0xe0e0e0e0e0e0e,0,0,0⟩,⟨90112,0xffff0000,0x10101010101010,0xefef0000,0x101010efef1010,1,0,1⟩,⟨5767168,0xff00000000,0x60606060606060,0x9f00000000,0x60609f60606060,0,0,0⟩,⟨23622320128,0xffff0000000000,0x80808080808080,0x7f7f0000000000,0x7f7f8080808080,0,0,0⟩,⟨2148016258,0xff0000000000,0x33333333333333,0xcc0000000000,0x33cc3333333333,0,0,0⟩,⟨4296032516,0xff00ff00ff00ff,0x4040404040404,0xfb00fb00fb00fb,0xfb04fb04fb04fb,0,0,0⟩,⟨17184130064,0xff00ff00,0xc8c8c8c8c8c8c8,0x37003700,0xc8c8c837c837c8,0,0,0⟩]
abbrev fn_129 (k : ℕ) (s : St) : Bool := !noptF 23628178838 6443581460 17184597378 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_129 : List St := (inpw_129.sublists.filter (okRoot 0xffffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_129 : checkNode 23628178838 6443581460 17184597378 0xffffffffffffff 32 32 6 [(23628088726,6)] inpw_129 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_129 : (rs_129).all (fn_129 6) = true := by decide +kernel
lemma sub_129 : SubRefute 23628178838 6 :=
  prove_submat chk_129 (ball_cons sub_128 (ball_nil)) ok_129
def inpw_130 : List W := [⟨21,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,⟨1344,0x0,0xe1c3870e,0x0,0xe1c3870e,0,0,0⟩,⟨5505024,0xfffc000,0x102040810,0xdfbc000,0x10dfbc810,0,0,0⟩,⟨22548578304,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,1,0,1⟩,⟨1074004033,0x1fc000,0x23468d1a3,0x170000,0x2347711a3,0,0,0⟩,⟨4296016132,0x7ffe0007f,0x40810204,0x7bf60007b,0x7bf61027b,0,0,0⟩,⟨17184064528,0x3f80,0x58b162c58,0x1380,0x58b1613d8,0,0,0⟩]
abbrev fn_130 (k : ℕ) (s : St) : Bool := !noptF 22554084693 4296278036 18257806657 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_130 : List St := (inpw_130.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_130 : checkNode 22554084693 4296278036 18257806657 0x7ffffffff 32 32 5 [(5506389,5)] inpw_130 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_130 : (rs_130).all (fn_130 5) = true := by decide +kernel
lemma sub_130 : SubRefute 22554084693 5 :=
  prove_submat chk_130 (ball_cons sub_96 (ball_nil)) ok_130
def inpw_131 : List W := [⟨21,0xffff,0x1010101010101,0xfefe,0x101010101fefe,0,0,0⟩,⟨1344,0x0,0xe0e0e0e0e0e0e,0x0,0xe0e0e0e0e0e0e,0,0,0⟩,⟨86016,0xffff0000,0x10101010101010,0xefef0000,0x101010efef1010,1,0,1⟩,⟨5505024,0xffff00000000,0x20202020202020,0xdfdf00000000,0x20dfdf20202020,0,0,0⟩,⟨22548578304,0xff000000000000,0xc0c0c0c0c0c0c0,0x3f000000000000,0x3fc0c0c0c0c0c0,0,0,0⟩,⟨1074008129,0xff00000000,0x53535353535353,0xac00000000,0x5353ac53535353,0,0,0⟩,⟨4296032516,0xffff0000ff00ff,0x4040404040404,0xfbfb0000fb00fb,0xfbfb0404fb04fb,0,0,0⟩,⟨17184130064,0xff00ff00,0xa8a8a8a8a8a8a8,0x57005700,0xa8a8a857a857a8,0,0,0⟩]
abbrev fn_131 (k : ℕ) (s : St) : Bool := !noptF 22554170709 4296359956 18257810753 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_131 : List St := (inpw_131.sublists.filter (okRoot 0xffffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_131 : checkNode 22554170709 4296359956 18257810753 0xffffffffffffff 32 32 6 [(22554084693,6)] inpw_131 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_131 : (rs_131).all (fn_131 6) = true := by decide +kernel
lemma sub_131 : SubRefute 22554170709 6 :=
  prove_submat chk_131 (ball_cons sub_130 (ball_nil)) ok_131
def inpw_132 : List W := [⟨53,0x3ffff,0x41041041,0x3efbe,0x4107efbe,0,0,0⟩,⟨217088,0x3ffc0000,0x186186186,0x39e40000,0x1b9e46186,0,0,0⟩,⟨56908316672,0xfc0000000,0xe38e38e38,0x1c0000000,0x1f8e38e38,0,0,0⟩,⟨1073745921,0x0,0x2cb2cb2cb,0x0,0x2cb2cb2cb,0,0,0⟩,⟨4294983684,0xfc0fc003f,0x0,0xfc0fc003f,0xfc0fc003f,0,0,0⟩,⟨17179934736,0x3f000fc0,0x410410410,0x2f000bc0,0x42f410bd0,0,0,0⟩,⟨34359869472,0x3f000,0x924924924,0x1b000,0x92491b924,0,0,0⟩]
abbrev fn_132 (k : ℕ) (s : St) : Bool := !noptF 56908533813 4295049268 52613484545 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_132 : List St := (inpw_132.sublists.filter (okRoot 0xfffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_132 : checkNode 56908533813 4295049268 52613484545 0xfffffffff 0 0 4 [] inpw_132 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_132 : (rs_132).all (fn_132 4) = true := by decide +kernel
lemma sub_132 : SubRefute 56908533813 4 :=
  prove_submat chk_132 (ball_nil) ok_132
def inpw_133 : List W := [⟨53,0x3fffffff,0x4010040100401,0x3feffbfe,0x401007feffbfe,0,0,0⟩,⟨3392,0x0,0x781e0781e0781e,0x0,0x781e0781e0781e,1,0,1⟩,⟨217088,0x3ffffc0000000,0x180601806018060,0x39fe7c0000000,0x1839fe7c6018060,0,0,0⟩,⟨56908316672,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0,0,0⟩,⟨1073745985,0x0,0x28ca328ca328ca3,0x0,0x28ca328ca328ca3,0,0,0⟩,⟨4294983940,0xffc00ffc00003ff,0x10040100401004,0xfec00fec00003fb,0xfec04fec04013fb,0,0,0⟩,⟨17179935760,0x3ff00000ffc00,0x421084210842108,0x2f700000bdc00,0x422f742108bdd08,0,0,0⟩,⟨34359871520,0x3ff00000,0x942509425094250,0x1af00000,0x94250941af94250,0,0,0⟩]
abbrev fn_133 (k : ℕ) (s : St) : Bool := !noptF 56908537205 4295049268 52613487937 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_133 : List St := (inpw_133.sublists.filter (okRoot 0xfffffffffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_133 : checkNode 56908537205 4295049268 52613487937 0xfffffffffffffff 32 32 5 [(56908533813,5)] inpw_133 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_133 : (rs_133).all (fn_133 5) = true := by decide +kernel
lemma sub_133 : SubRefute 56908537205 5 :=
  prove_submat chk_133 (ball_cons sub_132 (ball_nil)) ok_133
def inpw_134 : List W := [⟨54,0x3ffff,0x41041041,0x3efbe,0x4107efbe,0,0,0⟩,⟨221184,0x3ffc0000,0x186186186,0x39e40000,0x1b9e46186,0,0,0⟩,⟨14155776,0xfc0000000,0xe38e38e38,0x1c0000000,0x1f8e38e38,0,0,0⟩,⟨532482,0x0,0x2cb2cb2cb,0x0,0x2cb2cb2cb,0,0,0⟩,⟨1064964,0xfc0fc003f,0x0,0xfc0fc003f,0xfc0fc003f,0,0,0⟩,⟨4259856,0x3f000fc0,0x410410410,0x2f000bc0,0x42f410bd0,0,0,0⟩,⟨8519712,0x3f000,0x924924924,0x1b000,0x92491b924,0,0,0⟩]
abbrev fn_134 (k : ℕ) (s : St) : Bool := !noptF 14377014 1130548 13246466 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs_134 : List St := (inpw_134.sublists.filter (okRoot 0xfffffffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_134 : checkNode 14377014 1130548 13246466 0xfffffffff 0 0 4 [] inpw_134 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_134 : (rs_134).all (fn_134 4) = true := by decide +kernel
lemma sub_134 : SubRefute 14377014 4 :=
  prove_submat chk_134 (ball_nil) ok_134
def inpw_135 : List W := [⟨54,0x3fffffff,0x4010040100401,0x3feffbfe,0x401007feffbfe,0,0,0⟩,⟨3456,0x0,0x781e0781e0781e,0x0,0x781e0781e0781e,1,0,1⟩,⟨221184,0x3ffffc0000000,0x180601806018060,0x39fe7c0000000,0x1839fe7c6018060,0,0,0⟩,⟨14155776,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0,0,0⟩,⟨532610,0x0,0x28ca328ca328ca3,0x0,0x28ca328ca328ca3,0,0,0⟩,⟨1065220,0xffc00ffc00003ff,0x10040100401004,0xfec00fec00003fb,0xfec04fec04013fb,0,0,0⟩,⟨4260880,0x3ff00000ffc00,0x421084210842108,0x2f700000bdc00,0x422f742108bdd08,0,0,0⟩,⟨8521760,0x3ff00000,0x942509425094250,0x1af00000,0x94250941af94250,0,0,0⟩]
abbrev fn_135 (k : ℕ) (s : St) : Bool := !noptF 14380470 1130548 13249922 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_135 : List St := (inpw_135.sublists.filter (okRoot 0xfffffffffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_135 : checkNode 14380470 1130548 13249922 0xfffffffffffffff 32 32 5 [(14377014,5)] inpw_135 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_135 : (rs_135).all (fn_135 5) = true := by decide +kernel
lemma sub_135 : SubRefute 14380470 5 :=
  prove_submat chk_135 (ball_cons sub_134 (ball_nil)) ok_135
def inpw_136 : List W := [⟨55,0x3fffffff,0x300c0300c03,0x3fcff3fc,0x300ffcff3fc,0,0,0⟩,⟨3520,0x0,0x7c1f07c1f07c,0x0,0x7c1f07c1f07c,0,0,0⟩,⟨14417920,0x3ffffc0000000,0x380e0380e0380,0x7f1fc0000000,0x7f1ff80e0380,0,0,0⟩,⟨262209,0xffc0000000,0x50140501405,0xfe80000000,0x5fe80501405,0,0,0⟩,⟨524418,0x0,0x8a2288a2288a,0x0,0x8a2288a2288a,1,0,1⟩,⟨1048836,0x3ff00000003ff,0x100401004010,0x3ef00000003ef,0x3ef04010043ef,0,0,0⟩,⟨4195344,0xffc00,0x1204812048120,0xb7c00,0x12048120b7d20,0,0,0⟩,⟨8390688,0x3ff00000,0x2409024090240,0x1bf00000,0x240901bf90240,1,0,1⟩]
abbrev fn_136 (k : ℕ) (s : St) : Bool := !noptF 14421495 1310772 13110723 0x3ffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_136 : List St := (inpw_136.sublists.filter (okRoot 0x3ffffffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_136 : checkNode 14421495 1310772 13110723 0x3ffffffffffff 32 32 5 [(5506389,5)] inpw_136 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_136 : (rs_136).all (fn_136 5) = true := by decide +kernel
lemma sub_136 : SubRefute 14421495 5 :=
  prove_submat chk_136 (ball_cons sub_96 (ball_nil)) ok_136
def inpw_137 : List W := [⟨55,0x3fffffff,0x300c0300c03,0x3fcff3fc,0x300ffcff3fc,0,0,0⟩,⟨3520,0x0,0x7c1f07c1f07c,0x0,0x7c1f07c1f07c,0,0,0⟩,⟨59055800320,0x3ffffc0000000,0x380e0380e0380,0x7f1fc0000000,0x7f1ff80e0380,0,0,0⟩,⟨1073741889,0x0,0x852148521485,0x0,0x852148521485,1,0,1⟩,⟨2147483778,0xffc0000000,0xa0280a0280a,0xfd40000000,0xafd40a0280a,0,0,0⟩,⟨4294967556,0x3ff00000003ff,0x100401004010,0x3ef00000003ef,0x3ef04010043ef,0,0,0⟩,⟨17179870224,0xffc00,0x1204812048120,0xb7c00,0x12048120b7d20,0,0,0⟩,⟨34359740448,0x3ff00000,0x2409024090240,0x1bf00000,0x240901bf90240,1,0,1⟩]
abbrev fn_137 (k : ℕ) (s : St) : Bool := !noptF 59055803895 6442450996 52613352899 0x3ffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_137 : List St := (inpw_137.sublists.filter (okRoot 0x3ffffffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_137 : checkNode 59055803895 6442450996 52613352899 0x3ffffffffffff 32 32 5 [(23622321558,5)] inpw_137 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_137 : (rs_137).all (fn_137 5) = true := by decide +kernel
lemma sub_137 : SubRefute 59055803895 5 :=
  prove_submat chk_137 (ball_cons sub_127 (ball_nil)) ok_137
def inpw_138 : List W := [⟨38,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨2432,0x0,0x739ce,0x0,0x739ce,0,0,0⟩,⟨40802189312,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨2147483778,0x7c00,0x18c63,0x7000,0x1f063,0,0,0⟩,⟨4294967556,0xf801f,0x21084,0xd801b,0xd909b,0,0,0⟩,⟨34359740448,0x3e0,0xc6318,0xe0,0xc60f8,0,0,0⟩]
abbrev fn_138 (k : ℕ) (s : St) : Bool := !noptF 40802191782 6442450980 34359740802 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_138 : List St := (inpw_138.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_138 : checkNode 40802191782 6442450980 34359740802 0xfffff 0 0 4 [] inpw_138 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_138 : (rs_138).all (fn_138 4) = true := by decide +kernel
lemma sub_138 : SubRefute 40802191782 4 :=
  prove_submat chk_138 (ball_nil) ok_138
def inpw_139 : List W := [⟨38,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,⟨2432,0x0,0xe1c3870e,0x0,0xe1c3870e,0,0,0⟩,⟨155648,0x1fc000,0x3060c1830,0x13c000,0x30613d830,1,0,1⟩,⟨40802189312,0x7ffe00000,0x408102040,0x3f7e00000,0x3f7f02040,0,0,0⟩,⟨2147491970,0xfe00000,0x13264c993,0xd800000,0x13d84c993,0,0,0⟩,⟨4294983940,0x7f01fc07f,0x40810204,0x7b01ec07b,0x7b09ec27b,0,0,0⟩,⟨34359871520,0x3f80,0x68d1a3468,0xb80,0x68d1a0be8,0,0,0⟩]
abbrev fn_139 (k : ℕ) (s : St) : Bool := !noptF 40802347430 6442467364 34359880066 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_139 : List St := (inpw_139.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_139 : checkNode 40802347430 6442467364 34359880066 0x7ffffffff 32 32 5 [(40802191782,5)] inpw_139 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_139 : (rs_139).all (fn_139 5) = true := by decide +kernel
lemma sub_139 : SubRefute 40802347430 5 :=
  prove_submat chk_139 (ball_cons sub_138 (ball_nil)) ok_139
def inpw_140 : List W := [⟨37,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨2368,0x0,0x739ce,0x0,0x739ce,0,0,0⟩,⟨9699328,0xffc00,0x84210,0x7bc00,0x7be10,0,0,0⟩,⟨262209,0x7c00,0x18c63,0x7000,0x1f063,0,0,0⟩,⟨1048836,0xf801f,0x21084,0xd801b,0xd909b,0,0,0⟩,⟨8390688,0x3e0,0xc6318,0xe0,0xc60f8,0,0,0⟩]
abbrev fn_140 (k : ℕ) (s : St) : Bool := !noptF 9701733 1310756 8390977 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_140 : List St := (inpw_140.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_140 : checkNode 9701733 1310756 8390977 0xfffff 0 0 4 [] inpw_140 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_140 : (rs_140).all (fn_140 4) = true := by decide +kernel
lemma sub_140 : SubRefute 9701733 4 :=
  prove_submat chk_140 (ball_nil) ok_140
def inpw_141 : List W := [⟨37,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,⟨2368,0x0,0xe1c3870e,0x0,0xe1c3870e,0,0,0⟩,⟨151552,0x1fc000,0x3060c1830,0x13c000,0x30613d830,1,0,1⟩,⟨9699328,0x7ffe00000,0x408102040,0x3f7e00000,0x3f7f02040,0,0,0⟩,⟨266305,0xfe00000,0x13264c993,0xd800000,0x13d84c993,0,0,0⟩,⟨1065220,0x7f01fc07f,0x40810204,0x7b01ec07b,0x7b09ec27b,0,0,0⟩,⟨8521760,0x3f80,0x68d1a3468,0xb80,0x68d1a0be8,0,0,0⟩]
abbrev fn_141 (k : ℕ) (s : St) : Bool := !noptF 9853285 1327140 8526145 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_141 : List St := (inpw_141.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_141 : checkNode 9853285 1327140 8526145 0x7ffffffff 32 32 5 [(9701733,5)] inpw_141 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_141 : (rs_141).all (fn_141 5) = true := by decide +kernel
lemma sub_141 : SubRefute 9853285 5 :=
  prove_submat chk_141 (ball_cons sub_140 (ball_nil)) ok_141
def inpw_142 : List W := [⟨37,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,⟨2368,0x0,0xe1c3870e,0x0,0xe1c3870e,0,0,0⟩,⟨9699328,0xfffc000,0x102040810,0xdfbc000,0x10dfbc810,0,0,0⟩,⟨39728447488,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,1,0,1⟩,⟨1074004033,0x1fc000,0x23468d1a3,0x170000,0x2347711a3,0,0,0⟩,⟨4296016132,0x7ffe0007f,0x40810204,0x7bf60007b,0x7bf61027b,0,0,0⟩,⟨34368129056,0x3f80,0x58b162c58,0x1380,0x58b1613d8,0,0,0⟩]
abbrev fn_142 (k : ℕ) (s : St) : Bool := !noptF 39738149221 4296278052 35441871169 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_142 : List St := (inpw_142.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_142 : checkNode 39738149221 4296278052 35441871169 0x7ffffffff 32 32 5 [(9701733,5)] inpw_142 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_142 : (rs_142).all (fn_142 5) = true := by decide +kernel
lemma sub_142 : SubRefute 39738149221 5 :=
  prove_submat chk_142 (ball_cons sub_140 (ball_nil)) ok_142
def inpw_143 : List W := [⟨38,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,⟨2432,0x0,0xe1c3870e,0x0,0xe1c3870e,0,0,0⟩,⟨9961472,0x1fc000,0x3060c1830,0x13c000,0x30613d830,1,0,1⟩,⟨40802189312,0x7ffe00000,0x408102040,0x3f7e00000,0x3f7f02040,0,0,0⟩,⟨2148008066,0xfe00000,0x13264c993,0xd800000,0x13d84c993,0,0,0⟩,⟨4296016132,0x7f01fc07f,0x40810204,0x7b01ec07b,0x7b09ec27b,0,0,0⟩,⟨34368129056,0x3f80,0x68d1a3468,0xb80,0x68d1a0be8,0,0,0⟩]
abbrev fn_143 (k : ℕ) (s : St) : Bool := !noptF 40812153254 6443499556 34368653698 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_143 : List St := (inpw_143.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_143 : checkNode 40812153254 6443499556 34368653698 0x7ffffffff 32 32 5 [(40802191782,5)] inpw_143 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_143 : (rs_143).all (fn_143 5) = true := by decide +kernel
lemma sub_143 : SubRefute 40812153254 5 :=
  prove_submat chk_143 (ball_cons sub_138 (ball_nil)) ok_143
def inpw_144 : List W := [⟨55,0xffffffffffff,0x300030003000300030003000300030003,0xfffcfffcfffc,0x300030003000300030003fffcfffcfffc,98079714615439536130605695397532825838373769440904871936,0,98079714615439536130605695397532825838373769440904871936⟩,⟨3520,0x0,0x7c007c007c007c007c007c007c007c007c,0x0,0x7c007c007c007c007c007c007c007c007c,86420588913473316095001254530744844289,0,86420588913473316095001254530744844289⟩,⟨225280,0xffffffff000000000000,0x38003800380038003800380038003800380,0xfc7ffc7f000000000000,0x380038003800380fc7ffc7f038003800380,1556820865461476824802052052061155560120951555647082496,0,1556820865461476824802052052061155560120951555647082496⟩,⟨14417920,0xffffffff00000000000000000000,0x1c001c001c001c001c001c001c001c001c00,0xe3ffe3ff00000000000000000000,0x1c001c00e3ffe3ff1c001c001c001c001c00,5444518195254807316111460785997578502144,0,5444518195254807316111460785997578502144⟩,⟨59055800320,0xffffffff0000000000000000000000000000,0xe000e000e000e000e000e000e000e000e000,0x1fff1fff0000000000000000000000000000,0x1fff1fffe000e000e000e000e000e000e000,1427247692705965030908192209745272783551594496,0,1427247692705965030908192209745272783551594496⟩,⟨1074008129,0xffff00000000000000000000,0x208520852085208520852085208520852085,0xdf7a00000000000000000000,0x208520852085df7a20852085208520852085,1532869685285399463167005025697951281169717626604093440,0,1532869685285399463167005025697951281169717626604093440⟩,⟨2148016258,0xffff0000000000000000000000000000,0x50a050a050a050a050a050a050a050a050a,0xfaf50000000000000000000000000000,0x50afaf5050a050a050a050a050a050a050a,23951090282127274928012492495663708613962131759431680,0,23951090282127274928012492495663708613962131759431680⟩,⟨4296032516,0xffff0000ffff00000000ffff00000000ffff,0x1000100010001000100010001000100010,0xffef0000ffef00000000ffef00000000ffef,0xffef0010ffef00100010ffef00100010ffef,262144,0,262144⟩,⟨17184130064,0xffff00000000ffff0000,0x482048204820482048204820482048204820,0xb7df00000000b7df0000,0x4820482048204820b7df48204820b7df4820,99636155491879910777130438128307463254937114897251565568,0,99636155491879910777130438128307463254937114897251565568⟩,⟨34368260128,0xffff00000000,0x924092409240924092409240924092409240,0x6dbf00000000,0x9240924092409240924092406dbf92409240,98080094697209094583616452473554254778741975607773495360,0,98080094697209094583616452473554254778741975607773495360⟩]
abbrev fn_144 (k : ℕ) (s : St) : Bool := !noptF 59070447095 6443843636 52626603459 0xffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 k s.ls s.pz s.ws
abbrev rs_144 : List St := (inpw_144.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3586915277363817579334736813261504016502309406444949739617 10)).map (fun l => ⟨0, Nat.sub 3586915277363817579334736813261504016502309406444949739617 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_144 : checkNode 59070447095 6443843636 52626603459 0xffffffffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3586915277363817579334736813261504016502309406444949739617 10 [(59070443575,9),(24702186967,9),(59070221815,9),(54774411315,8),(14114165,8),(57982283190,8),(24702186944,8),(41886157287,8),(24702092759,8),(24702185495,7),(59070218295,7),(23628178838,7),(22554170709,7),(57982279734,7),(14110773,7),(56908537205,6),(14380470,6),(14421495,6),(59055803895,6),(41886154791,6),(24702185472,6),(24702091287,6),(40802347430,6),(23628178816,6),(22554170688,6),(9853285,6),(7518028231,6),(22554084693,6),(23628088726,6),(39738149221,6),(40812153254,6),(7518056896,6)] inpw_144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_144 : (rs_144).all (fn_144 10) = true := by decide +kernel
lemma sub_144 : SubRefute 59070447095 10 :=
  prove_submat chk_144 (ball_cons sub_111 (ball_cons sub_112 (ball_cons sub_116 (ball_cons sub_110 (ball_cons sub_119 (ball_cons sub_122 (ball_cons sub_11 (ball_cons sub_115 (ball_cons sub_124 (ball_cons sub_125 (ball_cons sub_126 (ball_cons sub_129 (ball_cons sub_131 (ball_cons sub_121 (ball_cons sub_118 (ball_cons sub_133 (ball_cons sub_135 (ball_cons sub_136 (ball_cons sub_137 (ball_cons sub_114 (ball_cons sub_10 (ball_cons sub_123 (ball_cons sub_139 (ball_cons sub_19 (ball_cons sub_15 (ball_cons sub_141 (ball_cons sub_60 (ball_cons sub_130 (ball_cons sub_128 (ball_cons sub_142 (ball_cons sub_143 (ball_cons sub_17 (ball_nil))))))))))))))))))))))))))))))))) ok_144
def inpw_145 : List W := [⟨27,0xfffffff,0xc003000c003000c003,0xfff3ffc,0xc003000c003fff3ffc,0,0,0⟩,⟨1728,0x3fff0000000,0x7001c007001c007001c,0x3fe30000000,0x7001c0073fe3007001c,1,0,1⟩,⟨110592,0xfffc0000000000,0x3800e003800e003800e0,0xfc7c0000000000,0x3800e0fc7c0e003800e0,0,0,0⟩,⟨7077888,0x3fff00000000000000,0x1c007001c007001c00700,0x38ff00000000000000,0x1c038ff1c007001c00700,0,0,0⟩,⟨28991029248,0xfffc00000000000000000,0xe003800e003800e003800,0x1ffc00000000000000000,0x1fff800e003800e003800,0,0,0⟩,⟨1074008129,0x3fff00000000000000,0x209482520948252094825,0x37da00000000000000,0x20977da20948252094825,0,0,0⟩,⟨2148016258,0xfffc00000000000000000,0x52814a052814a052814a,0xfad400000000000000000,0xfad414a052814a052814a,0,0,0⟩,⟨8592065032,0x3fff0003fff,0x4a012804a012804a01280,0x2d7f0002d7f,0x4a012804a02d7f4a02d7f,0,0,0⟩,⟨17184130064,0xfffc000fffc000,0x904241090424109042410,0x6fbc0006fbc000,0x90424106fbe4106fbe410,0,0,0⟩]
abbrev fn_145 (k : ℕ) (s : St) : Bool := !noptF 28998219483 2147811864 26850407619 0xfffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_145 : List St := (inpw_145.sublists.filter (okRoot 0xfffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_145 : checkNode 28998219483 2147811864 26850407619 0xfffffffffffffffffffff 32 32 8 [(28998217755,8)] inpw_145 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_145 : (rs_145).all (fn_145 8) = true := by decide +kernel
lemma sub_145 : SubRefute 28998219483 8 :=
  prove_submat chk_145 (ball_cons sub_41 (ball_nil)) ok_145
def inpw_146 : List W := [⟨26,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨1664,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨27917287424,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨2147483778,0xf8000,0x18c63,0xe0000,0xe0c63,0,0,0⟩,⟨8589935112,0x7c1f,0x42108,0x5c17,0x45d17,0,0,0⟩,⟨17179870224,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_146 (k : ℕ) (s : St) : Bool := !noptF 27917289114 2147484184 25769804930 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_146 : List St := (inpw_146.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_146 : checkNode 27917289114 2147484184 25769804930 0xfffff 0 0 5 [] inpw_146 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_146 : (rs_146).all (fn_146 5) = true := by decide +kernel
lemma sub_146 : SubRefute 27917289114 5 :=
  prove_submat chk_146 (ball_nil) ok_146
def inpw_147 : List W := [⟨26,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,⟨1664,0x1fc000,0x60c18306,0x1e4000,0x60de4306,0,0,0⟩,⟨106496,0xfe00000,0x183060c18,0xce00000,0x18ce60c18,1,0,1⟩,⟨27917287424,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0,0,0⟩,⟨2147491970,0x7f0000000,0xb162c58b,0x740000000,0x74162c58b,0,0,0⟩,⟨8589967880,0x1fc07f,0x3060c1830,0x13c04f,0x30613d84f,0,0,0⟩,⟨17179935760,0xfe03f80,0x448912244,0x7601d80,0x447711dc4,0,0,0⟩]
abbrev fn_147 (k : ℕ) (s : St) : Bool := !noptF 27917395610 2147549720 25769845890 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_147 : List St := (inpw_147.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_147 : checkNode 27917395610 2147549720 25769845890 0x7ffffffff 32 32 6 [(27917289114,6)] inpw_147 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_147 : (rs_147).all (fn_147 6) = true := by decide +kernel
lemma sub_147 : SubRefute 27917395610 6 :=
  prove_submat chk_147 (ball_cons sub_146 (ball_nil)) ok_147
def inpw_148 : List W := [⟨58,0x3fffffff,0x4010040100401,0x3feffbfe,0x401007feffbfe,0,0,0⟩,⟨3712,0xffc0000000,0x380e0380e0380e,0xfc40000000,0x380efc40e0380e,0,0,0⟩,⟨237568,0x3ff0000000000,0x1c0701c0701c070,0x38f0000000000,0x1c38f1c0701c070,0,0,0⟩,⟨62277025792,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0,0,0⟩,⟨2147491970,0xffc000000000000,0x4c1304c1304c13,0xfb0000000000000,0xfb01304c1304c13,0,0,0⟩,⟨8589967880,0xffc00003ff,0x280a0280a0280a0,0xd7c000035f,0x280a0d7ca02835f,0,0,0⟩,⟨17179935760,0x3ff00000ffc00,0x411044110441104,0x2fb00000bec00,0x412fb41104bed04,0,0,0⟩,⟨34359871520,0x3ff00000,0x922489224892248,0x1b700000,0x92248921b792248,1,0,1⟩]
abbrev fn_148 (k : ℕ) (s : St) : Bool := !noptF 62277267130 2147549752 60129717378 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_148 : List St := (inpw_148.sublists.filter (okRoot 0xfffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_148 : checkNode 62277267130 2147549752 60129717378 0xfffffffffffffff 32 32 7 [(27917395610,7)] inpw_148 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_148 : (rs_148).all (fn_148 7) = true := by decide +kernel
lemma sub_148 : SubRefute 62277267130 7 :=
  prove_submat chk_148 (ball_cons sub_147 (ball_nil)) ok_148
def inpw_149 : List W := [⟨59,0x3ffffffffff,0xc003000c003000c003,0x3ffcfff3ffc,0xc003000fffcfff3ffc,0,0,0⟩,⟨3776,0xfffc0000000000,0xf003c00f003c00f003c,0xff0c0000000000,0xf003cff0c03c00f003c,0,0,0⟩,⟨241664,0x3fff00000000000000,0xf003c00f003c00f003c0,0x3c3f00000000000000,0xf03c3f0f003c00f003c0,0,0,0⟩,⟨63350767616,0xfffc00000000000000000,0xf003c00f003c00f003c00,0xffc00000000000000000,0xfffc00f003c00f003c00,0,0,0⟩,⟨1073745985,0x0,0x111444511144451114445,0x0,0x111444511144451114445,1,0,1⟩,⟨2147491970,0xfffc00000000000000000,0x22808a022808a022808a,0xfdd400000000000000000,0xfdd408a022808a022808a,0,0,0⟩,⟨8589967880,0xfffc0000003fff,0x240090024009002400900,0xdbfc00000036ff,0x2400900dbfc90024036ff,0,0,0⟩,⟨17179935760,0x3fff0000000fffc000,0x404101040410104041010,0x2fef0000000bfbc000,0x4042fef4041010bfbd010,0,0,0⟩,⟨34359871520,0x3fff0000000,0x888222088822208882220,0x1ddf0000000,0x88822208881ddf8882220,0,0,0⟩]
abbrev fn_149 (k : ℕ) (s : St) : Bool := !noptF 63351013115 2147549752 61203463363 0xfffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_149 : List St := (inpw_149.sublists.filter (okRoot 0xfffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_149 : checkNode 63351013115 2147549752 61203463363 0xfffffffffffffffffffff 32 32 8 [(62277267130,8)] inpw_149 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_149 : (rs_149).all (fn_149 8) = true := by decide +kernel
lemma sub_149 : SubRefute 63351013115 8 :=
  prove_submat chk_149 (ball_cons sub_148 (ball_nil)) ok_149
def inpw_150 : List W := [⟨57,0x3fffffff,0x4010040100401,0x3feffbfe,0x401007feffbfe,0,0,0⟩,⟨3648,0xffc0000000,0x380e0380e0380e,0xfc40000000,0x380efc40e0380e,0,0,0⟩,⟨233472,0x3ff0000000000,0x1c0701c0701c070,0x38f0000000000,0x1c38f1c0701c070,0,0,0⟩,⟨14942208,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0,0,0⟩,⟨266305,0xffc000000000000,0x4c1304c1304c13,0xfb0000000000000,0xfb01304c1304c13,0,0,0⟩,⟨2130440,0xffc00003ff,0x280a0280a0280a0,0xd7c000035f,0x280a0d7ca02835f,0,0,0⟩,⟨4260880,0x3ff00000ffc00,0x411044110441104,0x2fb00000bec00,0x412fb41104bed04,0,0,0⟩,⟨8521760,0x3ff00000,0x922489224892248,0x1b700000,0x92248921b792248,1,0,1⟩]
abbrev fn_150 (k : ℕ) (s : St) : Bool := !noptF 15179385 328248 14851137 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_150 : List St := (inpw_150.sublists.filter (okRoot 0xfffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_150 : checkNode 15179385 328248 14851137 0xfffffffffffffff 32 32 7 [(6657625,7)] inpw_150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_150 : (rs_150).all (fn_150 7) = true := by decide +kernel
lemma sub_150 : SubRefute 15179385 7 :=
  prove_submat chk_150 (ball_cons sub_82 (ball_nil)) ok_150
def inpw_151 : List W := [⟨59,0x3ffffffffff,0xc003000c003000c003,0x3ffcfff3ffc,0xc003000fffcfff3ffc,0,0,0⟩,⟨3776,0xfffc0000000000,0xf003c00f003c00f003c,0xff0c0000000000,0xf003cff0c03c00f003c,0,0,0⟩,⟨241664,0x3fff00000000000000,0xf003c00f003c00f003c0,0x3c3f00000000000000,0xf03c3f0f003c00f003c0,0,0,0⟩,⟨15466496,0xfffc00000000000000000,0xf003c00f003c00f003c00,0xffc00000000000000000,0xfffc00f003c00f003c00,0,0,0⟩,⟨266305,0xfffc00000000000000000,0x11404501140450114045,0xfee800000000000000000,0xfee804501140450114045,0,0,0⟩,⟨532610,0x0,0x122848a122848a122848a,0x0,0x122848a122848a122848a,1,0,1⟩,⟨2130440,0xfffc0000003fff,0x240090024009002400900,0xdbfc00000036ff,0x2400900dbfc90024036ff,0,0,0⟩,⟨4260880,0x3fff0000000fffc000,0x404101040410104041010,0x2fef0000000bfbc000,0x4042fef4041010bfbd010,0,0,0⟩,⟨8521760,0x3fff0000000,0x888222088822208882220,0x1ddf0000000,0x88822208881ddf8882220,0,0,0⟩]
abbrev fn_151 (k : ℕ) (s : St) : Bool := !noptF 15711995 328248 15383747 0xfffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_151 : List St := (inpw_151.sublists.filter (okRoot 0xfffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_151 : checkNode 15711995 328248 15383747 0xfffffffffffffffffffff 32 32 8 [(15179385,8)] inpw_151 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_151 : (rs_151).all (fn_151 8) = true := by decide +kernel
lemma sub_151 : SubRefute 15711995 8 :=
  prove_submat chk_151 (ball_cons sub_150 (ball_nil)) ok_151
def inpw_152 : List W := [⟨27,0x3fffff,0x300600c01803,0x3fe7fc,0x300600ffe7fc,0,0,0⟩,⟨1728,0x1ffc00000,0x1c0380700e01c,0x1f8c00000,0x1c039f8c0e01c,1,0,1⟩,⟨7077888,0xffe00000000,0xe01c0380700e0,0xe3e00000000,0xe0e3e380700e0,0,0,0⟩,⟨28991029248,0x7ff00000000000,0x700e01c0380700,0xff00000000000,0xffe01c0380700,0,0,0⟩,⟨1074004033,0xffe00000000,0x10520a41482905,0xdf400000000,0x105df441482905,0,0,0⟩,⟨2148008066,0x7ff00000000000,0x2a0540a81502a,0x7d500000000000,0x7d50540a81502a,0,0,0⟩,⟨8592032264,0x1ffc007ff,0x24048090120240,0x16fc005bf,0x2404816fd205bf,0,0,0⟩,⟨17184064528,0x3ff800,0x49092124248490,0x1b7800,0x490921241b7c90,0,0,0⟩]
abbrev fn_152 (k : ℕ) (s : St) : Bool := !noptF 28998108891 2147746328 26850362563 0x7fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_152 : List St := (inpw_152.sublists.filter (okRoot 0x7fffffffffffff 32 33 7)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_152 : checkNode 28998108891 2147746328 26850362563 0x7fffffffffffff 32 33 7 [(28998107163,6)] inpw_152 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_152 : (rs_152).all (fn_152 7) = true := by decide +kernel
lemma sub_152 : SubRefute 28998108891 7 :=
  prove_submat chk_152 (ball_cons sub_40 (ball_nil)) ok_152
def inpw_153 : List W := [⟨43,0xffff,0x3030303,0xfcfc,0x303fcfc,0,0,0⟩,⟨11272192,0xff0000,0x1c1c1c1c,0xe30000,0x1ce31c1c,0,0,0⟩,⟨46170898432,0xff000000,0xe0e0e0e0,0x1f000000,0x1fe0e0e0,0,0,0⟩,⟨1074003969,0xff0000,0x21212121,0xde0000,0x21de2121,0,0,0⟩,⟨2148007938,0xff000000,0x6060606,0xf9000000,0xf9060606,0,0,0⟩,⟨8592031752,0xff,0x48484848,0xb7,0x484848b7,0,0,0⟩,⟨34368127008,0xff00,0x90909090,0x6f00,0x90906f90,1,0,1⟩]
abbrev fn_153 (k : ℕ) (s : St) : Bool := !noptF 46182170667 2147745832 44034424835 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_153 : List St := (inpw_153.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_153 : checkNode 46182170667 2147745832 44034424835 0xffffffff 32 32 5 [(11814043659,5)] inpw_153 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_153 : (rs_153).all (fn_153 5) = true := by decide +kernel
lemma sub_153 : SubRefute 46182170667 5 :=
  prove_submat chk_153 (ball_cons sub_39 (ball_nil)) ok_153
def inpw_154 : List W := [⟨43,0x3fffff,0x300600c01803,0x3fe7fc,0x300600ffe7fc,0,0,0⟩,⟨2752,0x1ffc00000,0x1c0380700e01c,0x1f8c00000,0x1c039f8c0e01c,1,0,1⟩,⟨11272192,0xffe00000000,0xe01c0380700e0,0xe3e00000000,0xe0e3e380700e0,0,0,0⟩,⟨46170898432,0x7ff00000000000,0x700e01c0380700,0xff00000000000,0xffe01c0380700,0,0,0⟩,⟨1074004033,0xffe00000000,0x10520a41482905,0xdf400000000,0x105df441482905,0,0,0⟩,⟨2148008066,0x7ff00000000000,0x2a0540a81502a,0x7d500000000000,0x7d50540a81502a,0,0,0⟩,⟨8592032264,0x1ffc007ff,0x24048090120240,0x16fc005bf,0x2404816fd205bf,0,0,0⟩,⟨34368129056,0x3ff800,0x49092124248490,0x1b7800,0x490921241b7c90,0,0,0⟩]
abbrev fn_154 (k : ℕ) (s : St) : Bool := !noptF 46182173419 2147746344 44034427075 0x7fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_154 : List St := (inpw_154.sublists.filter (okRoot 0x7fffffffffffff 32 33 7)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_154 : checkNode 46182173419 2147746344 44034427075 0x7fffffffffffff 32 33 7 [(46182170667,6)] inpw_154 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_154 : (rs_154).all (fn_154 7) = true := by decide +kernel
lemma sub_154 : SubRefute 46182173419 7 :=
  prove_submat chk_154 (ball_cons sub_153 (ball_nil)) ok_154
def inpw_155 : List W := [⟨26,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨106496,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨27917287424,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨2147491842,0xf8000,0x18c63,0xe0000,0xe0c63,0,0,0⟩,⟨8589967368,0x1f,0x6318c,0x13,0x63193,0,0,0⟩,⟨17179934736,0x7fe0,0x84210,0x3de0,0x83df0,0,0,0⟩]
abbrev fn_155 (k : ℕ) (s : St) : Bool := !noptF 27917393946 2147549208 25769844738 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_155 : List St := (inpw_155.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_155 : checkNode 27917393946 2147549208 25769844738 0xfffff 0 0 5 [] inpw_155 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_155 : (rs_155).all (fn_155 5) = true := by decide +kernel
lemma sub_155 : SubRefute 27917393946 5 :=
  prove_submat chk_155 (ball_nil) ok_155
def inpw_156 : List W := [⟨59,0x3fffffff,0x300c0300c03,0x3fcff3fc,0x300ffcff3fc,0,0,0⟩,⟨241664,0xffc0000000,0x3c0f03c0f03c,0xf0c0000000,0x3cf0c3c0f03c,0,0,0⟩,⟨63350767616,0x3ff0000000000,0x3c0f03c0f03c0,0x3f0000000000,0x3ff03c0f03c0,0,0,0⟩,⟨1073745921,0x0,0x451144511445,0x0,0x451144511445,1,0,1⟩,⟨2147491842,0x3ff0000000000,0xa0280a0280a,0x3f50000000000,0x3f50280a0280a,0,0,0⟩,⟨8589967368,0x3ff,0x902409024090,0x36f,0x90240902436f,0,0,0⟩,⟨17179934736,0xffc00ffc00,0x1004010040100,0xbfc00bfc00,0x100bfd00bfd00,0,0,0⟩,⟨34359869472,0x3ff00000,0x2208822088220,0x1df00000,0x220881df88220,1,0,1⟩]
abbrev fn_156 (k : ℕ) (s : St) : Bool := !noptF 63351009339 2147549240 61203460099 0x3ffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_156 : List St := (inpw_156.sublists.filter (okRoot 0x3ffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_156 : checkNode 63351009339 2147549240 61203460099 0x3ffffffffffff 32 32 6 [(27917393946,6)] inpw_156 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_156 : (rs_156).all (fn_156 6) = true := by decide +kernel
lemma sub_156 : SubRefute 63351009339 6 :=
  prove_submat chk_156 (ball_cons sub_155 (ball_nil)) ok_156
def inpw_157 : List W := [⟨59,0x3fffffff,0x300c0300c03,0x3fcff3fc,0x300ffcff3fc,0,0,0⟩,⟨3776,0xffc0000000,0x3c0f03c0f03c,0xf0c0000000,0x3cf0c3c0f03c,0,0,0⟩,⟨63350767616,0x3ff0000000000,0x3c0f03c0f03c0,0x3f0000000000,0x3ff03c0f03c0,0,0,0⟩,⟨1073741889,0x0,0x451144511445,0x0,0x451144511445,1,0,1⟩,⟨2147483778,0x3ff0000000000,0xa0280a0280a,0x3f50000000000,0x3f50280a0280a,0,0,0⟩,⟨8589935112,0xffc00003ff,0x802008020080,0xdfc000037f,0x80dfc802037f,0,0,0⟩,⟨17179870224,0xffc00,0x1104411044110,0xbbc00,0x11044110bbd10,0,0,0⟩,⟨34359740448,0x3ff00000,0x2208822088220,0x1df00000,0x220881df88220,1,0,1⟩]
abbrev fn_157 (k : ℕ) (s : St) : Bool := !noptF 63350771451 2147484216 61203287235 0x3ffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_157 : List St := (inpw_157.sublists.filter (okRoot 0x3ffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_157 : checkNode 63350771451 2147484216 61203287235 0x3ffffffffffff 32 32 6 [(27917289114,6)] inpw_157 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_157 : (rs_157).all (fn_157 6) = true := by decide +kernel
lemma sub_157 : SubRefute 63350771451 6 :=
  prove_submat chk_157 (ball_cons sub_146 (ball_nil)) ok_157
def inpw_158 : List W := [⟨59,0x3fffffff,0x300c0300c03,0x3fcff3fc,0x300ffcff3fc,0,0,0⟩,⟨241664,0xffc0000000,0x3c0f03c0f03c,0xf0c0000000,0x3cf0c3c0f03c,0,0,0⟩,⟨15466496,0x3ff0000000000,0x3c0f03c0f03c0,0x3f0000000000,0x3ff03c0f03c0,0,0,0⟩,⟨266241,0x3ff0000000000,0x50140501405,0x3fa0000000000,0x3fa0140501405,0,0,0⟩,⟨532482,0x0,0x4a1284a1284a,0x0,0x4a1284a1284a,1,0,1⟩,⟨2129928,0x3ff,0x902409024090,0x36f,0x90240902436f,0,0,0⟩,⟨4259856,0xffc00ffc00,0x1004010040100,0xbfc00bfc00,0x100bfd00bfd00,0,0,0⟩,⟨8519712,0x3ff00000,0x2208822088220,0x1df00000,0x220881df88220,1,0,1⟩]
abbrev fn_158 (k : ℕ) (s : St) : Bool := !noptF 15708219 327736 15380483 0x3ffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_158 : List St := (inpw_158.sublists.filter (okRoot 0x3ffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_158 : checkNode 15708219 327736 15380483 0x3ffffffffffff 32 32 6 [(6656025,6)] inpw_158 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_158 : (rs_158).all (fn_158 6) = true := by decide +kernel
lemma sub_158 : SubRefute 15708219 6 :=
  prove_submat chk_158 (ball_cons sub_85 (ball_nil)) ok_158
def inpw_159 : List W := [⟨59,0x3fffffff,0x300c0300c03,0x3fcff3fc,0x300ffcff3fc,0,0,0⟩,⟨3776,0xffc0000000,0x3c0f03c0f03c,0xf0c0000000,0x3cf0c3c0f03c,0,0,0⟩,⟨15466496,0x3ff0000000000,0x3c0f03c0f03c0,0x3f0000000000,0x3ff03c0f03c0,0,0,0⟩,⟨262209,0x3ff0000000000,0x50140501405,0x3fa0000000000,0x3fa0140501405,0,0,0⟩,⟨524418,0x0,0x4a1284a1284a,0x0,0x4a1284a1284a,1,0,1⟩,⟨2097672,0xffc00003ff,0x802008020080,0xdfc000037f,0x80dfc802037f,0,0,0⟩,⟨4195344,0xffc00,0x1104411044110,0xbbc00,0x11044110bbd10,0,0,0⟩,⟨8390688,0x3ff00000,0x2208822088220,0x1df00000,0x220881df88220,1,0,1⟩]
abbrev fn_159 (k : ℕ) (s : St) : Bool := !noptF 15470331 262712 15207619 0x3ffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_159 : List St := (inpw_159.sublists.filter (okRoot 0x3ffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_159 : checkNode 15470331 262712 15207619 0x3ffffffffffff 32 32 6 [(6555225,6)] inpw_159 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_159 : (rs_159).all (fn_159 6) = true := by decide +kernel
lemma sub_159 : SubRefute 15470331 6 :=
  prove_submat chk_159 (ball_cons sub_81 (ball_nil)) ok_159
def inpw_160 : List W := [⟨25,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨1600,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨102400,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨4161,0x0,0x5ad6b,0x0,0x5ad6b,0,0,0⟩,⟨33288,0x7c1f,0x84210,0x3c0f,0x83e0f,0,0,0⟩,⟨66576,0xf83e0,0x21084,0xd8360,0xd9364,0,0,0⟩]
abbrev fn_160 (k : ℕ) (s : St) : Bool := !noptF 104025 66072 37953 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_160 : List St := (inpw_160.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_160 : checkNode 104025 66072 37953 0xfffff 0 0 4 [] inpw_160 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_160 : (rs_160).all (fn_160 4) = true := by decide +kernel
lemma sub_160 : SubRefute 104025 4 :=
  prove_submat chk_160 (ball_nil) ok_160
def inpw_161 : List W := [⟨57,0x1fffff,0x10204081,0x1fbf7e,0x103fbf7e,0,0,0⟩,⟨3648,0xfe00000,0xe1c3870e,0xe200000,0xee23870e,0,0,0⟩,⟨233472,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0,0,0⟩,⟨4161,0x0,0x13264c993,0x0,0x13264c993,0,0,0⟩,⟨33288,0xfe0007f,0x204081020,0xbe0005f,0x20be8105f,0,0,0⟩,⟨66576,0x7f0003f80,0x40810204,0x7b0003d80,0x7b0813d84,0,0,0⟩,⟨133152,0x1fc000,0x489122448,0xdc000,0x4890de448,1,0,1⟩]
abbrev fn_161 (k : ℕ) (s : St) : Bool := !noptF 237177 66104 171073 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_161 : List St := (inpw_161.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_161 : checkNode 237177 66104 171073 0x7ffffffff 32 32 5 [(104025,5)] inpw_161 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_161 : (rs_161).all (fn_161 5) = true := by decide +kernel
lemma sub_161 : SubRefute 237177 5 :=
  prove_submat chk_161 (ball_cons sub_160 (ball_nil)) ok_161
def inpw_162 : List W := [⟨59,0x3fffffff,0x300c0300c03,0x3fcff3fc,0x300ffcff3fc,0,0,0⟩,⟨3776,0xffc0000000,0x3c0f03c0f03c,0xf0c0000000,0x3cf0c3c0f03c,0,0,0⟩,⟨241664,0x3ff0000000000,0x3c0f03c0f03c0,0x3f0000000000,0x3ff03c0f03c0,0,0,0⟩,⟨4161,0x0,0x451144511445,0x0,0x451144511445,0,0,0⟩,⟨8322,0x0,0x8a2288a2288a,0x0,0x8a2288a2288a,1,0,1⟩,⟨33288,0xffc00003ff,0x1004010040100,0xbfc00002ff,0x100bfd00402ff,0,0,0⟩,⟨66576,0x3ff00000ffc00,0x100401004010,0x3ef00000fbc00,0x3ef04010fbc10,0,0,0⟩,⟨133152,0x3ff00000,0x2208822088220,0x1df00000,0x220881df88220,0,0,0⟩]
abbrev fn_162 (k : ℕ) (s : St) : Bool := !noptF 245499 66104 179395 0x3ffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_162 : List St := (inpw_162.sublists.filter (okRoot 0x3ffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_162 : checkNode 245499 66104 179395 0x3ffffffffffff 32 32 6 [(237177,6)] inpw_162 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_162 : (rs_162).all (fn_162 6) = true := by decide +kernel
lemma sub_162 : SubRefute 245499 6 :=
  prove_submat chk_162 (ball_cons sub_161 (ball_nil)) ok_162
def inpw_163 : List W := [⟨26,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨1664,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨106496,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨8322,0x0,0x5ad6b,0x0,0x5ad6b,0,0,0⟩,⟨33288,0x7c1f,0x84210,0x3c0f,0x83e0f,0,0,0⟩,⟨66576,0xf83e0,0x21084,0xd8360,0xd9364,0,0,0⟩]
abbrev fn_163 (k : ℕ) (s : St) : Bool := !noptF 108186 66072 42114 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_163 : List St := (inpw_163.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_163 : checkNode 108186 66072 42114 0xfffff 0 0 4 [] inpw_163 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_163 : (rs_163).all (fn_163 4) = true := by decide +kernel
lemma sub_163 : SubRefute 108186 4 :=
  prove_submat chk_163 (ball_nil) ok_163
def inpw_164 : List W := [⟨58,0x1fffff,0x10204081,0x1fbf7e,0x103fbf7e,0,0,0⟩,⟨3712,0xfe00000,0xe1c3870e,0xe200000,0xee23870e,0,0,0⟩,⟨237568,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0,0,0⟩,⟨8322,0x0,0x13264c993,0x0,0x13264c993,0,0,0⟩,⟨33288,0xfe0007f,0x204081020,0xbe0005f,0x20be8105f,0,0,0⟩,⟨66576,0x7f0003f80,0x40810204,0x7b0003d80,0x7b0813d84,0,0,0⟩,⟨133152,0x1fc000,0x489122448,0xdc000,0x4890de448,1,0,1⟩]
abbrev fn_164 (k : ℕ) (s : St) : Bool := !noptF 241338 66104 175234 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_164 : List St := (inpw_164.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_164 : checkNode 241338 66104 175234 0x7ffffffff 32 32 5 [(108186,5)] inpw_164 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_164 : (rs_164).all (fn_164 5) = true := by decide +kernel
lemma sub_164 : SubRefute 241338 5 :=
  prove_submat chk_164 (ball_cons sub_163 (ball_nil)) ok_164
def inpw_165 : List W := [⟨19,0xff,0x3030303,0xfc,0x30303fc,0,0,0⟩,⟨77824,0xff00,0xc0c0c0c,0xf300,0xc0cf30c,1,0,1⟩,⟨4980736,0xff0000,0x30303030,0xcf0000,0x30cf3030,0,0,0⟩,⟨20401094656,0xff000000,0xc0c0c0c0,0x3f000000,0x3fc0c0c0,0,0,0⟩,⟨1074008065,0xff0000,0x45454545,0xba0000,0x45ba4545,0,0,0⟩,⟨2148016130,0xff000000,0x1a1a1a1a,0xe5000000,0xe51a1a1a,0,0,0⟩,⟨17184129040,0xffff,0xa0a0a0a0,0x5f5f,0xa0a05f5f,0,0,0⟩]
abbrev fn_165 (k : ℕ) (s : St) : Bool := !noptF 20406153235 2147811344 18258341891 0xffffffff 32 k s.ls s.pz s.ws
abbrev rs_165 : List St := (inpw_165.sublists.filter (okRoot 0xffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_165 : checkNode 20406153235 2147811344 18258341891 0xffffffff 32 32 5 [(20406075411,5)] inpw_165 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_165 : (rs_165).all (fn_165 5) = true := by decide +kernel
lemma sub_165 : SubRefute 20406153235 5 :=
  prove_submat chk_165 (ball_cons sub_108 (ball_nil)) ok_165
def inpw_166 : List W := [⟨41,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨2624,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨10747904,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨262209,0xf8000,0x18c63,0xe0000,0xe0c63,0,0,0⟩,⟨2097672,0x7c1f,0x42108,0x5c17,0x45d17,0,0,0⟩,⟨8390688,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_166 (k : ℕ) (s : St) : Bool := !noptF 10750569 262696 10487873 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_166 : List St := (inpw_166.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_166 : checkNode 10750569 262696 10487873 0xfffff 0 0 5 [] inpw_166 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_166 : (rs_166).all (fn_166 5) = true := by decide +kernel
lemma sub_166 : SubRefute 10750569 5 :=
  prove_submat chk_166 (ball_nil) ok_166
def inpw_167 : List W := [⟨42,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨2688,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨45097156608,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨2147483778,0xf8000,0x18c63,0xe0000,0xe0c63,0,0,0⟩,⟨8589935112,0x7c1f,0x42108,0x5c17,0x45d17,0,0,0⟩,⟨34359740448,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_167 (k : ℕ) (s : St) : Bool := !noptF 45097159338 2147484200 42949675138 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_167 : List St := (inpw_167.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_167 : checkNode 45097159338 2147484200 42949675138 0xfffff 0 0 5 [] inpw_167 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_167 : (rs_167).all (fn_167 5) = true := by decide +kernel
lemma sub_167 : SubRefute 45097159338 5 :=
  prove_submat chk_167 (ball_nil) ok_167
def inpw_168 : List W := [⟨59,0x3fffffffffffff,0x30000c00030000c00030000c0003,0x3fffcffff3fffc,0x30000c00030000ffffcffff3fffc,18014398509481984,0,18014398509481984⟩,⟨3776,0xffffc0000000000000,0x3c000f0003c000f0003c000f0003c,0xfff0c0000000000000,0x3c000f0003cfff0c003c000f0003c,1556440876463372376410547161908882588299158915320381440,0,1556440876463372376410547161908882588299158915320381440⟩,⟨241664,0x3ffff000000000000000000,0x3c000f0003c000f0003c000f0003c0,0x3fc3f000000000000000000,0x3c000f03fc3f00f0003c000f0003c0,98080094605865247694952890820839665657038130702805106688,0,98080094605865247694952890820839665657038130702805106688⟩,⟨15466496,0xffffc0000000000000000000000,0x3c000f0003c000f0003c000f0003c00,0xf0ffc0000000000000000000000,0x3c00f0ffc3c000f0003c000f0003c00,99636529543527962017851795670799838151648618943438913600,0,99636529543527962017851795670799838151648618943438913600⟩,⟨63350767616,0x3ffff000000000000000000000000000,0x3c000f0003c000f0003c000f0003c000,0x3fff000000000000000000000000000,0x3ffff0003c000f0003c000f0003c000,5938799950094697925375073326218465858180226486272,0,5938799950094697925375073326218465858180226486272⟩,⟨1074008129,0xffffc0000000000000000000000,0x4045101144045101144045101144045,0xefee80000000000000000000000,0x4045efee84045101144045101144045,99636529543527962017851471152226836836868103921177985024,0,99636529543527962017851471152226836836868103921177985024⟩,⟨2148016258,0x3ffff000000000000000000000000000,0x48a01228048a01228048a01228048a,0x3fb75000000000000000000000000000,0x3fb7501228048a01228048a01228048a,5938799950094697920304451275538613031599679471616,0,5938799950094697920304451275538613031599679471616⟩,⟨8592065032,0xffffc000000003ffff,0x8900224008900224008900224008900,0xddbfc00000000376ff,0x8900224008900ddbfc89002240376ff,23945334169881931684642477698280802119786845515546624,0,23945334169881931684642477698280802119786845515546624⟩,⟨17184130064,0x3ffff000000000ffffc0000,0x11010440411010440411010440411010,0x2efef000000000bbfbc0000,0x1101044042efef440411010bbfbd1010,98079714615439193125979839091561654756769478218547724288,0,98079714615439193125979839091561654756769478218547724288⟩,⟨34368260128,0x3ffff000000000,0x22220888822220888822220888822220,0x1dddf000000000,0x2222088882222088881dddf888822220,1532875532719191036316764170936845619237020643346087937,0,1532875532719191036316764170936845619237020643346087937⟩]
abbrev fn_168 (k : ℕ) (s : St) : Bool := !noptF 63366479611 2147811896 61218667715 0x3fffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 k s.ls s.pz s.ws
abbrev rs_168 : List St := (inpw_168.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3586915277363817579334736813181037913948759688576506665057 10)).map (fun l => ⟨0, Nat.sub 3586915277363817579334736813181037913948759688576506665057 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_168 : checkNode 63366479611 2147811896 61218667715 0x3fffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3586915277363817579334736813181037913948759688576506665057 10 [(28998219483,9),(63351013115,9),(15711995,9),(15179385,8),(62277267130,8),(28998108891,8),(46182173419,8),(28998217755,8),(54774411315,8),(28998219456,7),(63351009339,7),(63350771451,7),(15708219,7),(15470331,7),(245499,7),(27917395610,7),(6657625,7),(241338,6),(237177,6),(20406153235,6),(11814044363,6),(54774202419,6),(46182170667,6),(28998107163,6),(10750569,6),(6656025,6),(13045809,6),(6555225,6),(27917289114,6),(53687296050,6),(27917393946,6),(45097159338,6)] inpw_168 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_168 : (rs_168).all (fn_168 10) = true := by decide +kernel
lemma sub_168 : SubRefute 63366479611 10 :=
  prove_submat chk_168 (ball_cons sub_145 (ball_cons sub_149 (ball_cons sub_151 (ball_cons sub_150 (ball_cons sub_148 (ball_cons sub_152 (ball_cons sub_154 (ball_cons sub_41 (ball_cons sub_110 (ball_cons sub_13 (ball_cons sub_156 (ball_cons sub_157 (ball_cons sub_158 (ball_cons sub_159 (ball_cons sub_162 (ball_cons sub_147 (ball_cons sub_82 (ball_cons sub_164 (ball_cons sub_161 (ball_cons sub_165 (ball_cons sub_63 (ball_cons sub_109 (ball_cons sub_153 (ball_cons sub_40 (ball_cons sub_166 (ball_cons sub_85 (ball_cons sub_117 (ball_cons sub_81 (ball_cons sub_146 (ball_cons sub_120 (ball_cons sub_155 (ball_cons sub_167 (ball_nil))))))))))))))))))))))))))))))))) ok_168
def inpw_169 : List W := [⟨62,0xfffffffffff,0x10020040080100200400801,0xffdffbff7fe,0x100200400801ffdffbff7fe,0,0,0⟩,⟨3968,0x7ff00000000000,0x1e03c0780f01e03c0780f01e,0x7e100000000000,0x1e03c0780f7e103c0780f01e,0,0,0⟩,⟨253952,0x1fffff80000000000000,0xe01c0380700e01c0380700e0,0x1c7f8f80000000000000,0xe01c1c7f8f8e01c0380700e0,0,0,0⟩,⟨66571993088,0x7ffffe0000000000000000000,0x700e01c0380700e01c0380700,0xff1fe0000000000000000000,0xff1ffc0380700e01c0380700,0,0,0⟩,⟨2147491970,0xffe0000000000000000000,0x2304608c1182304608c11823,0xfb80000000000000000000,0x23fb808c1182304608c11823,0,0,0⟩,⟨4294983940,0x7ff000003ff800000000007ff,0x40080100200400801002004,0x7fb000003fd800000000007fb,0x7fb008013fd804008010027fb,0,0,0⟩,⟨8589967880,0x7ff000003ff800,0x140280500a0140280500a0140,0x6bf0000035f800,0x140280500a06bf2805035f940,0,0,0⟩,⟨17179935760,0x1ffc00000001ffc00000,0x2084108210420841082104208,0x17dc000000017dc00000,0x2084117dd042084117dd04208,0,0,0⟩,⟨34359871520,0xffe00000000,0x4909212424849092124248490,0x6de00000000,0x490921242484906df24248490,1,0,1⟩]
abbrev fn_169 (k : ℕ) (s : St) : Bool := !noptF 66572251070 6442533436 60129717634 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_169 : List St := (inpw_169.sublists.filter (okRoot 0x7ffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_169 : checkNode 66572251070 6442533436 60129717634 0x7ffffffffffffffffffffffff 32 32 8 [(32212379550,8)] inpw_169 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_169 : (rs_169).all (fn_169 8) = true := by decide +kernel
lemma sub_169 : SubRefute 66572251070 8 :=
  prove_submat chk_169 (ball_cons sub_44 (ball_nil)) ok_169
def inpw_170 : List W := [⟨63,0xfffffffffffffff,0x30006000c00180030006000c0018003,0xfff9fff3ffe7ffc,0x30006000c0018003fff9fff3ffe7ffc,0,0,0⟩,⟨4032,0x7fff000000000000000,0x7c00f801f003e007c00f801f003e007c,0x7f83000000000000000,0x7c00f801f003e7f8300f801f003e007c,0,0,0⟩,⟨258048,0x1fffffff8000000000000000000,0x7800f001e003c007800f001e003c00780,0x1e1ffc3f8000000000000000000,0x7800f01e1ffc3f87800f001e003c00780,0,0,0⟩,⟨67645734912,0x7ffffffe00000000000000000000000000,0x7800f001e003c007800f001e003c007800,0x7ff0ffe00000000000000000000000000,0x7ff0fffe003c007800f001e003c007800,0,0,0⟩,⟨1073745985,0x0,0x885110a22144428885110a22144428885,0x0,0x885110a22144428885110a22144428885,1,0,1⟩,⟨2147491970,0xfffe00000000000000000000000000,0x10a02140428085010a02140428085010a,0xfdea00000000000000000000000000,0x10afdea0428085010a02140428085010a,0,0,0⟩,⟨4294983940,0x7fff00000003fff8000000000000007fff,0x10002000400080010002000400080010,0x7fef00000003ff78000000000000007fef,0x7fef00200043ff78010002000400087fef,0,0,0⟩,⟨8589967880,0x7fff00000003fff8000,0x1200240048009001200240048009001200,0x6dff000000036ff8000,0x1200240048009006dff240048036ff9200,0,0,0⟩,⟨17179935760,0x1fffc00000000001fffc0000000,0x2020404080810102020404080810102020,0x17f7c000000000017f7c0000000,0x202040417f7d010202040417f7d0102020,0,0,0⟩,⟨34359871520,0xfffe00000000000,0x4440888111022204440888111022204440,0x777e00000000000,0x4440888111022204440777f11022204440,0,0,0⟩]
abbrev fn_170 (k : ℕ) (s : St) : Bool := !noptF 67645997055 6442533436 61203463619 0x7fffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_170 : List St := (inpw_170.sublists.filter (okRoot 0x7fffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_170 : checkNode 67645997055 6442533436 61203463619 0x7fffffffffffffffffffffffffffffffff 32 32 9 [(66572251070,9)] inpw_170 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_170 : (rs_170).all (fn_170 9) = true := by decide +kernel
lemma sub_170 : SubRefute 67645997055 9 :=
  prove_submat chk_170 (ball_cons sub_169 (ball_nil)) ok_170
def inpw_171 : List W := [⟨63,0xfffffffffffffffffff,0xc000180003000060000c000180003000060000c000180003,0xffff9ffff3fffe7fffc,0xc000180003000060000c000180003ffff9ffff3fffe7fffc,0,0,0⟩,⟨4032,0x7ffff0000000000000000000,0x1f0003e0007c000f8001f0003e0007c000f8001f0003e0007c,0x7ff830000000000000000000,0x1f0003e0007c000f8001f0003e7ff83000f8001f0003e0007c,0,0,0⟩,⟨258048,0x1fffffffff800000000000000000000000,0x1e0003c00078000f0001e0003c00078000f0001e0003c000780,0x1fe1fffc3f800000000000000000000000,0x1e0003c00078000f01fe1fffc3f8078000f0001e0003c000780,0,0,0⟩,⟨16515072,0x7ffffffffe000000000000000000000000000000000,0x1e0003c00078000f0001e0003c00078000f0001e0003c0007800,0x787fff0ffe000000000000000000000000000000000,0x1e0003c00787fff0ffe1e0003c00078000f0001e0003c0007800,262144,0,262144⟩,⟨67645734912,0x1fffffffff8000000000000000000000000000000000000000000,0x1e0003c00078000f0001e0003c00078000f0001e0003c00078000,0x1fffc3fff8000000000000000000000000000000000000000000,0x1fffc3ffff8000f0001e0003c00078000f0001e0003c00078000,0,0,0⟩,⟨1074008129,0xffffe000000000000000000000000000000000,0x202144042880851010a202144042880851010a20214404288085,0xefef4000000000000000000000000000000000,0x20214404288085efef4202144042880851010a20214404288085,0,0,0⟩,⟨2148016258,0x3ffff8000000000000000000000000000000000000000000,0x242804850090a012140242804850090a012140242804850090a,0x3fb7a8000000000000000000000000000000000000000000,0x242bfb7a8090a012140242804850090a012140242804850090a,0,0,0⟩,⟨4296032516,0x1ffffc00007ffff0000000003ffff80000000000000000007ffff,0x4000080001000020000400008000100002000040000800010,0x1fffbc00007ffef0000000003fff780000000000000000007ffef,0x1fffbc00087ffef0002000043fff780010000200004000087ffef,4096,0,4096⟩,⟨8592065032,0x7ffff0000000003ffff80000,0x4480089001120022400448008900112002240044800890011200,0x6edff000000000376ff80000,0x44800890011200224004480089006edff224004480376ff91200,64,0,64⟩,⟨17184130064,0x1ffffc00000000000001ffffc000000000,0x8808110102202044040880811010220204404088081101022020,0x177f7c0000000000000177f7c000000000,0x880811010220204404177f7d1010220204404177f7d101022020,0,0,0⟩,⟨34368260128,0xffffe00000000000000,0x11110222204444088881111022220444408888111102222044440,0x7777e00000000000000,0x11110222204444088881111022220444407777f11102222044440,1,0,1⟩]
abbrev fn_171 (k : ℕ) (s : St) : Bool := !noptF 67662512127 6443844156 61218667971 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_171 : List St := (inpw_171.sublists.filter (okRoot 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8783904 11)).map (fun l => ⟨0, Nat.sub 8783904 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_171 : checkNode 67662512127 6443844156 61218667971 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8783904 11 [(33294251999,11),(59070447095,11),(63366479611,11),(67645997055,10)] inpw_171 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_171 : (rs_171).all (fn_171 11) = true := by decide +kernel
lemma sub_171 : SubRefute 67662512127 11 :=
  prove_submat chk_171 (ball_cons sub_46 (ball_cons sub_144 (ball_cons sub_168 (ball_cons sub_170 (ball_nil))))) ok_171
def inpw_172 : List W := [⟨27,0xfffffff,0xc003000c003000c003,0xfff3ffc,0xc003000c003fff3ffc,0,0,0⟩,⟨110592,0x3fff0000000,0x7001c007001c007001c,0x3fe30000000,0x7001c0073fe3007001c,1,0,1⟩,⟨7077888,0xfffc0000000000,0x3800e003800e003800e0,0xfc7c0000000000,0x3800e0fc7c0e003800e0,0,0,0⟩,⟨452984832,0x3fff00000000000000,0x1c007001c007001c00700,0x38ff00000000000000,0x1c038ff1c007001c00700,0,0,0⟩,⟨28991029248,0xfffc00000000000000000,0xe003800e003800e003800,0x1ffc00000000000000000,0x1fff800e003800e003800,0,0,0⟩,⟨1090785281,0xfffc0000000000,0x241490524149052414905,0xdbe80000000000,0x2414905dbe89052414905,0,0,0⟩,⟨2181570562,0xfffc00000000000000000,0x8a822a08a822a08a822a,0xf75400000000000000000,0xf75422a08a822a08a822a,0,0,0⟩,⟨8726282248,0x3fff00000000003fff,0x414105041410504141050,0x2faf00000000002faf,0x4142faf41410504142faf,0,0,0⟩,⟨17452564496,0x3ffffffc000,0x920248092024809202480,0x1b7f6dfc000,0x92024809201b7f6dfe480,0,0,0⟩]
abbrev fn_172 (k : ℕ) (s : St) : Bool := !noptF 29451202587 2282029080 27169173507 0xfffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_172 : List St := (inpw_172.sublists.filter (okRoot 0xfffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_172 : checkNode 29451202587 2282029080 27169173507 0xfffffffffffffffffffff 32 32 8 [(29451091995,8)] inpw_172 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_172 : (rs_172).all (fn_172 8) = true := by decide +kernel
lemma sub_172 : SubRefute 29451202587 8 :=
  prove_submat chk_172 (ball_cons sub_68 (ball_nil)) ok_172
def inpw_173 : List W := [⟨57,0x3fffffff,0x4010040100401,0x3feffbfe,0x401007feffbfe,0,0,0⟩,⟨233472,0xffc0000000,0x380e0380e0380e,0xfc40000000,0x380efc40e0380e,0,0,0⟩,⟨14942208,0x3ff0000000000,0x1c0701c0701c070,0x38f0000000000,0x1c38f1c0701c070,0,0,0⟩,⟨956301312,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0,0,0⟩,⟨17043457,0x3ff0000000000,0x20c8320c8320c83,0x37c0000000000,0x20f7c20c8320c83,0,0,0⟩,⟨136347656,0xffc0000000003ff,0x50140501405014,0xfac0000000003eb,0xfac1405014053eb,0,0,0⟩,⟨272695312,0xffc00ffc00,0x481204812048120,0xb7c00b7c00,0x48120b7d20b7d20,0,0,0⟩,⟨545390624,0x3ff00000,0x922489224892248,0x1b700000,0x92248921b792248,1,0,1⟩]
abbrev fn_173 (k : ℕ) (s : St) : Bool := !noptF 971477049 134545464 836931585 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_173 : List St := (inpw_173.sublists.filter (okRoot 0xfffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_173 : checkNode 971477049 134545464 836931585 0xfffffffffffffff 32 32 7 [(426086425,7)] inpw_173 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_173 : (rs_173).all (fn_173 7) = true := by decide +kernel
lemma sub_173 : SubRefute 971477049 7 :=
  prove_submat chk_173 (ball_cons sub_86 (ball_nil)) ok_173
def inpw_174 : List W := [⟨59,0x3ffffffffff,0xc003000c003000c003,0x3ffcfff3ffc,0xc003000fffcfff3ffc,0,0,0⟩,⟨241664,0xfffc0000000000,0xf003c00f003c00f003c,0xff0c0000000000,0xf003cff0c03c00f003c,0,0,0⟩,⟨15466496,0x3fff00000000000000,0xf003c00f003c00f003c0,0x3c3f00000000000000,0xf03c3f0f003c00f003c0,0,0,0⟩,⟨989855744,0xfffc00000000000000000,0xf003c00f003c00f003c00,0xffc00000000000000000,0xfffc00f003c00f003c00,0,0,0⟩,⟨17043457,0x3fff00000000000000,0x101440510144051014405,0x3bfa00000000000000,0x1017bfa10144051014405,0,0,0⟩,⟨34086914,0x0,0x212884a212884a212884a,0x0,0x212884a212884a212884a,1,0,1⟩,⟨136347656,0xfffc00000000000003fff,0x24009002400900240090,0xfdbc00000000000003f6f,0xfdbc09002400900243f6f,0,0,0⟩,⟨272695312,0xfffc000fffc000,0x440110044011004401100,0xbbfc000bbfc000,0x4401100bbfd100bbfd100,0,0,0⟩,⟨545390624,0x3fff0000000,0x888222088822208882220,0x1ddf0000000,0x88822208881ddf8882220,0,0,0⟩]
abbrev fn_174 (k : ℕ) (s : St) : Bool := !noptF 1005563963 134545464 871018499 0xfffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_174 : List St := (inpw_174.sublists.filter (okRoot 0xfffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_174 : checkNode 1005563963 134545464 871018499 0xfffffffffffffffffffff 32 32 8 [(971477049,8)] inpw_174 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_174 : (rs_174).all (fn_174 8) = true := by decide +kernel
lemma sub_174 : SubRefute 1005563963 8 :=
  prove_submat chk_174 (ball_cons sub_173 (ball_nil)) ok_174
def inpw_175 : List W := [⟨26,0x3fff,0x10204081,0x3f7e,0x10207f7e,0,0,0⟩,⟨106496,0x1fc000,0x60c18306,0x1e4000,0x60de4306,0,0,0⟩,⟨436207616,0xfe00000,0x183060c18,0xce00000,0x18ce60c18,1,0,1⟩,⟨27917287424,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0,0,0⟩,⟨2181046274,0x7f0000000,0xb162c58b,0x740000000,0x74162c58b,0,0,0⟩,⟨8724185096,0xfe0007f,0x244891224,0xb60005b,0x24b69125b,0,0,0⟩,⟨17448370192,0x1fff80,0x50a142850,0xbd780,0x50a0bd7d0,0,0,0⟩]
abbrev fn_175 (k : ℕ) (s : St) : Bool := !noptF 28353601562 2281766936 26071834626 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_175 : List St := (inpw_175.sublists.filter (okRoot 0x7ffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_175 : checkNode 28353601562 2281766936 26071834626 0x7ffffffff 32 32 6 [(27917393946,6)] inpw_175 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_175 : (rs_175).all (fn_175 6) = true := by decide +kernel
lemma sub_175 : SubRefute 28353601562 6 :=
  prove_submat chk_175 (ball_cons sub_155 (ball_nil)) ok_175
def inpw_176 : List W := [⟨58,0x3fffffff,0x4010040100401,0x3feffbfe,0x401007feffbfe,0,0,0⟩,⟨237568,0xffc0000000,0x380e0380e0380e,0xfc40000000,0x380efc40e0380e,0,0,0⟩,⟨973078528,0x3ff0000000000,0x1c0701c0701c070,0x38f0000000000,0x1c38f1c0701c070,0,0,0⟩,⟨62277025792,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,0,0,0⟩,⟨2181046274,0xffc000000000000,0x4c1304c1304c13,0xfb0000000000000,0xfb01304c1304c13,0,0,0⟩,⟨8724185096,0x3ff00000003ff,0x210842108421084,0x37b000000037b,0x2137b210842137b,0,0,0⟩,⟨17448370192,0xffc00ffc00,0x481204812048120,0xb7c00b7c00,0x48120b7d20b7d20,0,0,0⟩,⟨34896740384,0x3ff00000,0x922489224892248,0x1b700000,0x92248921b792248,1,0,1⟩]
abbrev fn_176 (k : ℕ) (s : St) : Bool := !noptF 63250341946 2281766968 60968574978 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_176 : List St := (inpw_176.sublists.filter (okRoot 0xfffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_176 : checkNode 63250341946 2281766968 60968574978 0xfffffffffffffff 32 32 7 [(28353601562,7)] inpw_176 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_176 : (rs_176).all (fn_176 7) = true := by decide +kernel
lemma sub_176 : SubRefute 63250341946 7 :=
  prove_submat chk_176 (ball_cons sub_175 (ball_nil)) ok_176
def inpw_177 : List W := [⟨59,0x3ffffffffff,0xc003000c003000c003,0x3ffcfff3ffc,0xc003000fffcfff3ffc,0,0,0⟩,⟨241664,0xfffc0000000000,0xf003c00f003c00f003c,0xff0c0000000000,0xf003cff0c03c00f003c,0,0,0⟩,⟨989855744,0x3fff00000000000000,0xf003c00f003c00f003c0,0x3c3f00000000000000,0xf03c3f0f003c00f003c0,0,0,0⟩,⟨63350767616,0xfffc00000000000000000,0xf003c00f003c00f003c00,0xffc00000000000000000,0xfffc00f003c00f003c00,0,0,0⟩,⟨1090523137,0x0,0x111444511144451114445,0x0,0x111444511144451114445,1,0,1⟩,⟨2181046274,0xfffc00000000000000000,0x22808a022808a022808a,0xfdd400000000000000000,0xfdd408a022808a022808a,0,0,0⟩,⟨8724185096,0x3fff00000000003fff,0x204081020408102040810,0x37ef000000000037ef,0x20437ef204081020437ef,0,0,0⟩,⟨17448370192,0xfffc000fffc000,0x440110044011004401100,0xbbfc000bbfc000,0x4401100bbfd100bbfd100,0,0,0⟩,⟨34896740384,0x3fff0000000,0x888222088822208882220,0x1ddf0000000,0x88822208881ddf8882220,0,0,0⟩]
abbrev fn_177 (k : ℕ) (s : St) : Bool := !noptF 64340865083 2281766968 62059098115 0xfffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_177 : List St := (inpw_177.sublists.filter (okRoot 0xfffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_177 : checkNode 64340865083 2281766968 62059098115 0xfffffffffffffffffffff 32 32 8 [(63250341946,8)] inpw_177 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_177 : (rs_177).all (fn_177 8) = true := by decide +kernel
lemma sub_177 : SubRefute 64340865083 8 :=
  prove_submat chk_177 (ball_cons sub_176 (ball_nil)) ok_177
def inpw_178 : List W := [⟨43,0x3fffff,0x300600c01803,0x3fe7fc,0x300600ffe7fc,0,0,0⟩,⟨11272192,0x1ffc00000,0x1c0380700e01c,0x1f8c00000,0x1c039f8c0e01c,0,0,0⟩,⟨721420288,0xffe00000000,0xe01c0380700e0,0xe3e00000000,0xe0e3e380700e0,1,0,1⟩,⟨46170898432,0x7ff00000000000,0x700e01c0380700,0xff00000000000,0xffe01c0380700,0,0,0⟩,⟨1090781185,0x1ffc00000,0x12124248490921,0x1b7800000,0x121243b7890921,0,0,0⟩,⟨2181562370,0x7ff00000000000,0x4608c11823046,0x7b900000000000,0x7b908c11823046,0,0,0⟩,⟨8726249480,0xffe000007ff,0x20841082104208,0xbee000005f7,0x208bee821045f7,0,0,0⟩,⟨34904997920,0x3ff800,0x49092124248490,0x1b7800,0x490921241b7c90,0,0,0⟩]
abbrev fn_178 (k : ℕ) (s : St) : Bool := !noptF 46903590955 2281963560 44621627395 0x7fffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_178 : List St := (inpw_178.sublists.filter (okRoot 0x7fffffffffffff 32 33 7)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_178 : checkNode 46903590955 2281963560 44621627395 0x7fffffffffffff 32 33 7 [(46182170667,6)] inpw_178 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_178 : (rs_178).all (fn_178 7) = true := by decide +kernel
lemma sub_178 : SubRefute 46903590955 7 :=
  prove_submat chk_178 (ball_cons sub_153 (ball_nil)) ok_178
def inpw_179 : List W := [⟨102400,0x3f,0x30c3,0x3c,0x30fc,0,0,0⟩,⟨6553600,0xfc0,0xc30c,0xcc0,0xcccc,0,0,0⟩,⟨419430400,0x3f000,0x30c30,0xf000,0xfc30,0,0,0⟩,⟨17043456,0xfc0,0x11451,0xb80,0x11b91,0,0,0⟩,⟨136347648,0x3f000,0x6186,0x39000,0x39186,0,0,0⟩,⟨272695296,0x3f,0x28a28,0x17,0x28a17,0,0,0⟩]
abbrev fn_179 (k : ℕ) (s : St) : Bool := !noptF 426086400 134545408 291540992 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs_179 : List St := (inpw_179.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_179 : checkNode 426086400 134545408 291540992 0x3ffff 0 0 4 [] inpw_179 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_179 : (rs_179).all (fn_179 4) = true := by decide +kernel
lemma sub_179 : SubRefute 426086400 4 :=
  prove_submat chk_179 (ball_nil) ok_179
def inpw_180 : List W := [⟨110592,0xfff,0x7007007007,0xff8,0x7007007ff8,0,0,0⟩,⟨7077888,0xfff000,0x38038038038,0xfc7000,0x38038fc7038,0,0,0⟩,⟨452984832,0xfff000000,0x1c01c01c01c0,0xe3f000000,0x1c0e3f1c01c0,0,0,0⟩,⟨28991029248,0xfff000000000,0xe00e00e00e00,0x1ff000000000,0x1ffe00e00e00,1,0,1⟩,⟨1090785280,0xfff000,0x241241241241,0xdbe000,0x241241dbe241,0,0,0⟩,⟨2181570560,0xfff000000000,0x8a08a08a08a,0xf75000000000,0xf7508a08a08a,1,0,1⟩,⟨8726282240,0xfff000000,0x414414414414,0xbeb000000,0x414beb414414,0,0,0⟩,⟨17452564480,0xfff,0x920920920920,0x6df,0x9209209206df,0,0,0⟩]
abbrev fn_180 (k : ℕ) (s : St) : Bool := !noptF 29451202560 2282029056 27169173504 0xffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_180 : List St := (inpw_180.sublists.filter (okRoot 0xffffffffffff 32 33 6)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_180 : checkNode 29451202560 2282029056 27169173504 0xffffffffffff 32 33 6 [(426086400,5)] inpw_180 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_180 : (rs_180).all (fn_180 6) = true := by decide +kernel
lemma sub_180 : SubRefute 29451202560 6 :=
  prove_submat chk_180 (ball_cons sub_179 (ball_nil)) ok_180
def inpw_181 : List W := [⟨59,0x3fffffff,0x300c0300c03,0x3fcff3fc,0x300ffcff3fc,0,0,0⟩,⟨15466496,0xffc0000000,0x3c0f03c0f03c,0xf0c0000000,0x3cf0c3c0f03c,0,0,0⟩,⟨989855744,0x3ff0000000000,0x3c0f03c0f03c0,0x3f0000000000,0x3ff03c0f03c0,0,0,0⟩,⟨17039361,0xffc0000000,0x411044110441,0xef80000000,0x41ef84110441,0,0,0⟩,⟨34078722,0x0,0x862188621886,0x0,0x862188621886,1,0,1⟩,⟨136314888,0x3ff00000003ff,0x80200802008,0x3f700000003f7,0x3f702008023f7,0,0,0⟩,⟨272629776,0xffc00,0x1104411044110,0xbbc00,0x11044110bbd10,0,0,0⟩,⟨545259552,0x3ff00000,0x2208822088220,0x1df00000,0x220881df88220,1,0,1⟩]
abbrev fn_181 (k : ℕ) (s : St) : Bool := !noptF 1005322299 134479928 870842371 0x3ffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_181 : List St := (inpw_181.sublists.filter (okRoot 0x3ffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_181 : checkNode 1005322299 134479928 870842371 0x3ffffffffffff 32 32 6 [(425984025,6)] inpw_181 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_181 : (rs_181).all (fn_181 6) = true := by decide +kernel
lemma sub_181 : SubRefute 1005322299 6 :=
  prove_submat chk_181 (ball_cons sub_100 (ball_nil)) ok_181
def inpw_182 : List W := [⟨26,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨436207616,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨27917287424,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨2181038082,0xf8000,0x18c63,0xe0000,0xe0c63,0,0,0⟩,⟨8724152328,0x7c1f,0x42108,0x5c17,0x45d17,0,0,0⟩,⟨17448304656,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_182 (k : ℕ) (s : St) : Bool := !noptF 28353495066 2281701400 26071793666 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_182 : List St := (inpw_182.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_182 : checkNode 28353495066 2281701400 26071793666 0xfffff 0 0 5 [] inpw_182 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_182 : (rs_182).all (fn_182 5) = true := by decide +kernel
lemma sub_182 : SubRefute 28353495066 5 :=
  prove_submat chk_182 (ball_nil) ok_182
def inpw_183 : List W := [⟨59,0x3fffffff,0x300c0300c03,0x3fcff3fc,0x300ffcff3fc,0,0,0⟩,⟨989855744,0xffc0000000,0x3c0f03c0f03c,0xf0c0000000,0x3cf0c3c0f03c,0,0,0⟩,⟨63350767616,0x3ff0000000000,0x3c0f03c0f03c0,0x3f0000000000,0x3ff03c0f03c0,0,0,0⟩,⟨1090519041,0x0,0x451144511445,0x0,0x451144511445,1,0,1⟩,⟨2181038082,0x3ff0000000000,0xa0280a0280a,0x3f50000000000,0x3f50280a0280a,0,0,0⟩,⟨8724152328,0xffc00003ff,0x802008020080,0xdfc000037f,0x80dfc802037f,0,0,0⟩,⟨17448304656,0xffc00,0x1104411044110,0xbbc00,0x11044110bbd10,0,0,0⟩,⟨34896609312,0x3ff00000,0x2208822088220,0x1df00000,0x220881df88220,1,0,1⟩]
abbrev fn_183 (k : ℕ) (s : St) : Bool := !noptF 64340623419 2281701432 62058921987 0x3ffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_183 : List St := (inpw_183.sublists.filter (okRoot 0x3ffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_183 : checkNode 64340623419 2281701432 62058921987 0x3ffffffffffff 32 32 6 [(28353495066,6)] inpw_183 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_183 : (rs_183).all (fn_183 6) = true := by decide +kernel
lemma sub_183 : SubRefute 64340623419 6 :=
  prove_submat chk_183 (ball_cons sub_182 (ball_nil)) ok_183
def inpw_184 : List W := [⟨25,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨102400,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨419430400,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨16781313,0x0,0x5ad6b,0x0,0x5ad6b,0,0,0⟩,⟨134250504,0xf801f,0x21084,0xd801b,0xd909b,0,0,0⟩,⟨268501008,0x7fe0,0x84210,0x3de0,0x83df0,0,0,0⟩]
abbrev fn_184 (k : ℕ) (s : St) : Bool := !noptF 419532825 134283288 285249537 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_184 : List St := (inpw_184.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_184 : checkNode 419532825 134283288 285249537 0xfffff 0 0 4 [] inpw_184 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_184 : (rs_184).all (fn_184 4) = true := by decide +kernel
lemma sub_184 : SubRefute 419532825 4 :=
  prove_submat chk_184 (ball_nil) ok_184
def inpw_185 : List W := [⟨57,0x1fffff,0x10204081,0x1fbf7e,0x103fbf7e,0,0,0⟩,⟨233472,0xfe00000,0xe1c3870e,0xe200000,0xee23870e,0,0,0⟩,⟨956301312,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0,0,0⟩,⟨16781313,0x0,0x13264c993,0x0,0x13264c993,0,0,0⟩,⟨134250504,0x7f000007f,0x40810204,0x7b000007b,0x7b081027b,0,0,0⟩,⟨268501008,0xfe03f80,0x204081020,0xbe02f80,0x20be82fa0,0,0,0⟩,⟨537002016,0x1fc000,0x489122448,0xdc000,0x4890de448,1,0,1⟩]
abbrev fn_185 (k : ℕ) (s : St) : Bool := !noptF 956534841 134283320 822251521 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_185 : List St := (inpw_185.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_185 : checkNode 956534841 134283320 822251521 0x7ffffffff 32 32 5 [(419532825,5)] inpw_185 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_185 : (rs_185).all (fn_185 5) = true := by decide +kernel
lemma sub_185 : SubRefute 956534841 5 :=
  prove_submat chk_185 (ball_cons sub_184 (ball_nil)) ok_185
def inpw_186 : List W := [⟨59,0x3fffffff,0x300c0300c03,0x3fcff3fc,0x300ffcff3fc,0,0,0⟩,⟨241664,0xffc0000000,0x3c0f03c0f03c,0xf0c0000000,0x3cf0c3c0f03c,0,0,0⟩,⟨989855744,0x3ff0000000000,0x3c0f03c0f03c0,0x3f0000000000,0x3ff03c0f03c0,0,0,0⟩,⟨16781313,0x0,0x451144511445,0x0,0x451144511445,0,0,0⟩,⟨33562626,0x0,0x8a2288a2288a,0x0,0x8a2288a2288a,1,0,1⟩,⟨134250504,0x3ff00000003ff,0x100401004010,0x3ef00000003ef,0x3ef04010043ef,0,0,0⟩,⟨268501008,0xffc00ffc00,0x1004010040100,0xbfc00bfc00,0x100bfd00bfd00,0,0,0⟩,⟨537002016,0x3ff00000,0x2208822088220,0x1df00000,0x220881df88220,0,0,0⟩]
abbrev fn_186 (k : ℕ) (s : St) : Bool := !noptF 990097467 134283320 855814147 0x3ffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_186 : List St := (inpw_186.sublists.filter (okRoot 0x3ffffffffffff 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_186 : checkNode 990097467 134283320 855814147 0x3ffffffffffff 32 32 6 [(956534841,6)] inpw_186 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_186 : (rs_186).all (fn_186 6) = true := by decide +kernel
lemma sub_186 : SubRefute 990097467 6 :=
  prove_submat chk_186 (ball_cons sub_185 (ball_nil)) ok_186
def inpw_187 : List W := [⟨26,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨106496,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨436207616,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨33562626,0x0,0x5ad6b,0x0,0x5ad6b,0,0,0⟩,⟨134250504,0xf801f,0x21084,0xd801b,0xd909b,0,0,0⟩,⟨268501008,0x7fe0,0x84210,0x3de0,0x83df0,0,0,0⟩]
abbrev fn_187 (k : ℕ) (s : St) : Bool := !noptF 436314138 134283288 302030850 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_187 : List St := (inpw_187.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_187 : checkNode 436314138 134283288 302030850 0xfffff 0 0 4 [] inpw_187 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_187 : (rs_187).all (fn_187 4) = true := by decide +kernel
lemma sub_187 : SubRefute 436314138 4 :=
  prove_submat chk_187 (ball_nil) ok_187
def inpw_188 : List W := [⟨58,0x1fffff,0x10204081,0x1fbf7e,0x103fbf7e,0,0,0⟩,⟨237568,0xfe00000,0xe1c3870e,0xe200000,0xee23870e,0,0,0⟩,⟨973078528,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0,0,0⟩,⟨33562626,0x0,0x13264c993,0x0,0x13264c993,0,0,0⟩,⟨134250504,0x7f000007f,0x40810204,0x7b000007b,0x7b081027b,0,0,0⟩,⟨268501008,0xfe03f80,0x204081020,0xbe02f80,0x20be82fa0,0,0,0⟩,⟨537002016,0x1fc000,0x489122448,0xdc000,0x4890de448,1,0,1⟩]
abbrev fn_188 (k : ℕ) (s : St) : Bool := !noptF 973316154 134283320 839032834 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev rs_188 : List St := (inpw_188.sublists.filter (okRoot 0x7ffffffff 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_188 : checkNode 973316154 134283320 839032834 0x7ffffffff 32 32 5 [(436314138,5)] inpw_188 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_188 : (rs_188).all (fn_188 5) = true := by decide +kernel
lemma sub_188 : SubRefute 973316154 5 :=
  prove_submat chk_188 (ball_cons sub_187 (ball_nil)) ok_188
def inpw_189 : List W := [⟨41,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨10747904,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨687865856,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨17039361,0x7c00,0x4a529,0x5800,0x4d929,0,0,0⟩,⟨136314888,0xf801f,0x10842,0xe801d,0xe885d,0,0,0⟩,⟨545259552,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_189 (k : ℕ) (s : St) : Bool := !noptF 698613801 134479912 564133889 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_189 : List St := (inpw_189.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_189 : checkNode 698613801 134479912 564133889 0xfffff 0 0 5 [] inpw_189 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_189 : (rs_189).all (fn_189 5) = true := by decide +kernel
lemma sub_189 : SubRefute 698613801 5 :=
  prove_submat chk_189 (ball_nil) ok_189
def inpw_190 : List W := [⟨42,0x3ff,0x8421,0x3de,0x87de,0,0,0⟩,⟨704643072,0x7c00,0x318c6,0x6400,0x364c6,0,0,0⟩,⟨45097156608,0xf8000,0xc6318,0x38000,0x3e318,0,0,0⟩,⟨2181038082,0xf8000,0x18c63,0xe0000,0xe0c63,0,0,0⟩,⟨8724152328,0x7c1f,0x42108,0x5c17,0x45d17,0,0,0⟩,⟨34896609312,0x3e0,0xa5294,0x160,0xa5174,0,0,0⟩]
abbrev fn_190 (k : ℕ) (s : St) : Bool := !noptF 45801799722 2281701416 43520098306 0xfffff 0 k s.ls s.pz s.ws
abbrev rs_190 : List St := (inpw_190.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_190 : checkNode 45801799722 2281701416 43520098306 0xfffff 0 0 5 [] inpw_190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_190 : (rs_190).all (fn_190 5) = true := by decide +kernel
lemma sub_190 : SubRefute 45801799722 5 :=
  prove_submat chk_190 (ball_nil) ok_190
def inpw_191 : List W := [⟨59,0x3fffffffffffff,0x30000c00030000c00030000c0003,0x3fffcffff3fffc,0x30000c00030000ffffcffff3fffc,18014398509481984,0,18014398509481984⟩,⟨241664,0xffffc0000000000000,0x3c000f0003c000f0003c000f0003c,0xfff0c0000000000000,0x3c000f0003cfff0c003c000f0003c,1556440876463372292669183427459484825661010467115499520,0,1556440876463372292669183427459484825661010467115499520⟩,⟨15466496,0x3ffff000000000000000000,0x3c000f0003c000f0003c000f0003c0,0x3fc3f000000000000000000,0x3c000f03fc3f00f0003c000f0003c0,1556820774117624406529258825909905897828278428502331392,0,1556820774117624406529258825909905897828278428502331392⟩,⟨989855744,0xffffc0000000000000000000000,0x3c000f0003c000f0003c000f0003c00,0xf0ffc0000000000000000000000,0x3c00f0ffc3c000f0003c000f0003c00,98080094605865247693644432012488586864346749278384816128,0,98080094605865247693644432012488586864346749278384816128⟩,⟨63350767616,0x3ffff000000000000000000000000000,0x3c000f0003c000f0003c000f0003c000,0x3fff000000000000000000000000000,0x3ffff0003c000f0003c000f0003c000,98079714708210287706020462219963258472286198695163068480,0,98079714708210287706020462219963258472286198695163068480⟩,⟨1090785281,0x3ffff000000000000000000,0x4405110144405110144405110144405,0x3bbfa000000000000000000,0x440511017bbfa110144405110144405,1556820774117624406529253755287859939189013212993683456,0,1556820774117624406529253755287859939189013212993683456⟩,⟨2181570562,0x3ffff000000000000000000000000000,0x84a02128084a02128084a02128084a,0x3f7b5000000000000000000000000000,0x3f7b502128084a02128084a02128084a,98079714708210287706020137701390252436292122307863773184,0,98079714708210287706020137701390252436292122307863773184⟩,⟨8726282248,0xffffc000000000000000003ffff,0x8090202408090202408090202408090,0xdfdbc0000000000000000037f6f,0x8090dfdbc8090202408090202437f6f,374144441805990559909537679913448167346666874077184,0,374144441805990559909537679913448167346666874077184⟩,⟨17452564496,0xffffc0000ffffc0000,0x11100444011100444011100444011100,0xbbbfc0000bbbfc0000,0x11100444011100bbbfd1100bbbfd1100,1532495632209746637386878145680942515283953820324855808,0,1532495632209746637386878145680942515283953820324855808⟩,⟨34905128992,0x3ffff000000000,0x22220888822220888822220888822220,0x1dddf000000000,0x2222088882222088881dddf888822220,98103665705676713551084280599636401770004515092835598337,0,98103665705676713551084280599636401770004515092835598337⟩]
abbrev fn_191 (k : ℕ) (s : St) : Bool := !noptF 64356331579 2282029112 62074302467 0x3fffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 k s.ls s.pz s.ws
abbrev rs_191 : List St := (inpw_191.sublists.filter (okRoot 0x3fffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3586915277363817579334736813181037913948759688576506665057 10)).map (fun l => ⟨0, Nat.sub 3586915277363817579334736813181037913948759688576506665057 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_191 : checkNode 64356331579 2282029112 62074302467 0x3fffffffffffffffffffffffffffffff 3188369135434504514964210500676909925639291654330938165280 3586915277363817579334736813181037913948759688576506665057 10 [(29451202587,9),(1005563963,9),(64340865083,9),(63250341946,8),(971477049,8),(46903590955,8),(29451091995,8),(54774411315,8),(28998217755,8),(29451202560,7),(63351009339,7),(15708219,7),(1005322299,7),(64340623419,7),(990097467,7),(426086425,7),(28353601562,7),(956534841,6),(973316154,6),(28998107163,6),(11998593035,6),(20406153235,6),(46182170667,6),(54774202419,6),(13045809,6),(425984025,6),(698613801,6),(27917393946,6),(53687296050,6),(28353495066,6),(45801799722,6),(6656025,6)] inpw_191 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_191 : (rs_191).all (fn_191 10) = true := by decide +kernel
lemma sub_191 : SubRefute 64356331579 10 :=
  prove_submat chk_191 (ball_cons sub_172 (ball_cons sub_174 (ball_cons sub_177 (ball_cons sub_176 (ball_cons sub_173 (ball_cons sub_178 (ball_cons sub_68 (ball_cons sub_110 (ball_cons sub_41 (ball_cons sub_180 (ball_cons sub_156 (ball_cons sub_158 (ball_cons sub_181 (ball_cons sub_183 (ball_cons sub_186 (ball_cons sub_86 (ball_cons sub_175 (ball_cons sub_185 (ball_cons sub_188 (ball_cons sub_40 (ball_cons sub_62 (ball_cons sub_165 (ball_cons sub_153 (ball_cons sub_109 (ball_cons sub_117 (ball_cons sub_100 (ball_cons sub_189 (ball_cons sub_155 (ball_cons sub_120 (ball_cons sub_182 (ball_cons sub_190 (ball_cons sub_85 (ball_nil))))))))))))))))))))))))))))))))) ok_191
def inpw_192 : List W := [⟨63,0xffffffffffffffffff,0xc00030000c00030000c00030000c00030000c00030000c0003,0xffff3fffcffff3fffc,0xc00030000c00030000c00030000c0003ffff3fffcffff3fffc,0,0,0⟩,⟨258048,0xfffffffff000000000000000000,0xf0003c000f0003c000f0003c000f0003c000f0003c000f0003c,0xfff0fffc3000000000000000000,0xf0003c000f0003c000f0003cfff0fffc3000f0003c000f0003c,0,0,0⟩,⟨16515072,0xfffffffff000000000000000000000000000,0xf0003c000f0003c000f0003c000f0003c000f0003c000f0003c0,0xff0fffc3f000000000000000000000000000,0xf0003c000f0003c0ff0fffc3f00f0003c000f0003c000f0003c0,0,0,0⟩,⟨1056964608,0xfffffffff000000000000000000000000000000000000,0xf0003c000f0003c000f0003c000f0003c000f0003c000f0003c00,0xf0fffc3ff000000000000000000000000000000000000,0xf0003c00f0fffc3ff0f0003c000f0003c000f0003c000f0003c00,0,0,0⟩,⟨67645734912,0xfffffffff000000000000000000000000000000000000000000000,0xf0003c000f0003c000f0003c000f0003c000f0003c000f0003c000,0xfffc3fff000000000000000000000000000000000000000000000,0xfffc3ffff0003c000f0003c000f0003c000f0003c000f0003c000,0,0,0⟩,⟨1090785281,0x3ffff000000000000000000000000000,0x110144405110144405110144405110144405110144405110144405,0x3bbfa000000000000000000000000000,0x11014440511014440511017bbfa110144405110144405110144405,0,0,0⟩,⟨2181570562,0x3ffff000000000000000000000000000000000000000000000,0x2128084a02128084a02128084a02128084a02128084a02128084a,0x3f7b5000000000000000000000000000000000000000000000,0x212bf7b502128084a02128084a02128084a02128084a02128084a,0,0,0⟩,⟨4363141124,0xffffc000000003ffffffffc000000003ffff00000000000003ffff,0x0,0xffffc000000003ffffffffc000000003ffff00000000000003ffff,0xffffc000000003ffffffffc000000003ffff00000000000003ffff,1,0,1⟩,⟨8726282248,0xffffc0000000000000000000000000000000ffffc0000,0x202408090202408090202408090202408090202408090202408090,0xdfdbc0000000000000000000000000000000dfdbc0000,0x202408090dfdbc8090202408090202408090202408090dfdbc8090,0,0,0⟩,⟨17452564496,0xffffc000000003ffff000000000,0x444011100444011100444011100444011100444011100444011100,0xbbbfc000000002eeff000000000,0x444011100444011100444011100bbbfd110044402eeff444011100,0,0,0⟩,⟨34905128992,0xffffc0000000000000,0x888822220888822220888822220888822220888822220888822220,0x7777c0000000000000,0x8888222208888222208888222208888222207777e2220888822220,0,0,0⟩]
abbrev fn_192 (k : ℕ) (s : St) : Bool := !noptF 68719472703 6645170236 62074302467 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev rs_192 : List St := (inpw_192.sublists.filter (okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 11)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_192 : checkNode 68719472703 6645170236 62074302467 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 32 11 [(64356331579,11)] inpw_192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_192 : (rs_192).all (fn_192 11) = true := by decide +kernel
lemma sub_192 : SubRefute 68719472703 11 :=
  prove_submat chk_192 (ball_cons sub_191 (ball_nil)) ok_192
def inpw_193 : List W := [⟨63,0xfffffffffffffffffffffff,0x300000600000c0000180000300000600000c0000180000300000600000c00001800003,0xfffff9fffff3ffffe7ffffc,0x300000600000c0000180000300000600000c00001800003fffff9fffff3ffffe7ffffc,0,0,0⟩,⟨4032,0x7fffff00000000000000000000000,0x7c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c,0x7fff8300000000000000000000000,0x7c0000f80001f00003e00007c0000f80001f00003e7fff830000f80001f00003e00007c,4096,0,4096⟩,⟨258048,0x1fffffffffff80000000000000000000000000000,0x780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c0000780,0x1ffe1ffffc3f80000000000000000000000000000,0x780000f00001e00003c0000780000f01ffe1ffffc3f800780000f00001e00003c0000780,0,0,0⟩,⟨16515072,0x7ffffffffffe0000000000000000000000000000000000000000,0x780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c00007800,0x7f87ffff0ffe0000000000000000000000000000000000000000,0x780000f00001e00003c007f87ffff0ffe01e00003c0000780000f00001e00003c00007800,0,0,0⟩,⟨1056964608,0x1fffffffffff8000000000000000000000000000000000000000000000000000,0x780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c000078000,0x1e1ffffc3fff8000000000000000000000000000000000000000000000000000,0x780000f0001e1ffffc3fff8780000f00001e00003c0000780000f00001e00003c000078000,262208,0,262208⟩,⟨67645734912,0x7ffffffffffe000000000000000000000000000000000000000000000000000000000000000,0x780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c0000780000,0x7ffff0ffffe000000000000000000000000000000000000000000000000000000000000000,0x7ffff0fffffe00003c0000780000f00001e00003c0000780000f00001e00003c0000780000,0,0,0⟩,⟨1090785345,0xfffffe0000000000000000000000000000000000000000,0x8808511010a2202144404288808511010a2202144404288808511010a22021444042888085,0xeefef40000000000000000000000000000000000000000,0x8808511010a22021444042888085eefef42202144404288808511010a22021444042888085,0,0,0⟩,⟨2181570690,0xfffffe000000000000000000000000000000000000000000000000000000000000000,0x1090a0212140424280848501090a0212140424280848501090a0212140424280848501090a,0xfdedea000000000000000000000000000000000000000000000000000000000000000,0x1090afdedea0424280848501090a0212140424280848501090a0212140424280848501090a,0,0,0⟩,⟨4363141380,0x7fffff000000000003fffffffffff000000000003fffff800000000000000000000007fffff,0x10000020000040000080000100000200000400000800001000002000004000008000010,0x7fffef000000000003ffff7ffffef000000000003ffff7800000000000000000000007fffef,0x7fffef000020000043ffff7ffffef000020000043ffff7800010000020000040000087fffef,0,0,0⟩,⟨8726282760,0x1fffffc00000000000000000000000000007fffff000000000003fffff800000,0x101200202400404800809001012002024004048008090010120020240040480080900101200,0x1bfb7fc00000000000000000000000000006fedff0000000000037f6ff800000,0x101200202401bfb7fc80900101200202400404800809006fedff2024004048037f6ff901200,0,0,0⟩,⟨17452565520,0x1fffffc00000000000000001fffffc00000000000,0x222020444040888081110102220204440408880811101022202044404088808111010222020,0x1777f7c00000000000000001777f7c00000000000,0x22202044404088808111010222020444041777f7d11010222020444041777f7d11010222020,0,0,0⟩,⟨34905131040,0xfffffe00000000000000000,0x444440888881111102222204444408888811111022222044444088888111110222220444440,0x77777e00000000000000000,0x444440888881111102222204444408888811111022222044444077777f11110222220444440,262145,0,262145⟩]
abbrev fn_193 (k : ℕ) (s : St) : Bool := !noptF 68719476735 6645170748 62074305987 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev rs_193 : List St := (inpw_193.sublists.filter (okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8783904 12)).map (fun l => ⟨0, Nat.sub 8783904 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_193 : checkNode 68719476735 6645170748 62074305987 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 8783904 12 [(33814345695,12),(67662512127,12),(68719472703,12),(33294251999,11)] inpw_193 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_193 : (rs_193).all (fn_193 12) = true := by decide +kernel
lemma main_refute : SubRefute CELL_FULL 12 :=
  prove_submat chk_193 (ball_cons sub_107 (ball_cons sub_171 (ball_cons sub_192 (ball_cons sub_46 (ball_nil))))) ok_193

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 12)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (6645170748 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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

section Wit
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 6]⟩,
      ⟨GateOp.or, [1, 7]⟩,
      ⟨GateOp.or, [13, 4]⟩,
      ⟨GateOp.or, [13, 6]⟩,
      ⟨GateOp.or, [12, 8]⟩,
      ⟨GateOp.or, [5, 9]⟩,
      ⟨GateOp.and, [17, 14]⟩,
      ⟨GateOp.not, [15]⟩,
      ⟨GateOp.or, [19, 3]⟩,
      ⟨GateOp.and, [20, 16]⟩,
      ⟨GateOp.or, [21, 18]⟩,
      ⟨GateOp.and, [2, 10]⟩,
      ⟨GateOp.or, [23, 22]⟩], 24⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide

lemma oneNot : PEqualNP.NotBracket.notCount wit ≤ 1 := by decide

end Wit
end PEqualNP.Outside.V_meta_124810__k13_aux

theorem PEqualNP.Outside.V_meta_124810__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6645170748 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6645170748 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_124810__k13_aux.wit, PEqualNP.Outside.V_meta_124810__k13_aux.legal, PEqualNP.Outside.V_meta_124810__k13_aux.earlier, PEqualNP.Outside.V_meta_124810__k13_aux.oneNot, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124810__k13_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    (by omega) hr
